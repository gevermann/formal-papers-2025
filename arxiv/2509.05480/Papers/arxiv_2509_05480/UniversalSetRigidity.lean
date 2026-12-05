module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05480.KosinskiZwonekLempert
public import Papers.arxiv_2509_05480.WirtingerRigidity

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2509_05480.SlabRigidity
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

/-!
# Rigidity of Kobayashi Isometries for 2-Dimensional Lempert Manifolds and `D_{a,b}`

Proves the main rigidity theorem of `arXiv:2509.05480` (Theorem 2): any `C^1` Kobayashi metric
(or distance) isometry between connected `2`-dimensional Lempert manifolds admitting finite
minimal Carathéodory universal sets of cardinality `≥ 3` is either holomorphic or
anti-holomorphic, proved in Lean with standard Lean axioms.

Derives Corollary 3 for the Kosiński–Zwonek domains `D_{a,b}` when `|a|, |b|, 1` satisfy the
strict triangle inequality, together with a joint non-vacuity witness at `(a, b) = (1, 1)`, the
degenerate `a = b = 1 / 2` counterexample transported from the bidisc, and a remark on the
Gaussier–Seshadri Conjecture 1.

## Main declarations

- `Papers.arxiv_2509_05480.rigidity_of_kobayashiMetricIsometry_of_three_le_ncard`:
  Theorem 2 (`main.tex` L142–144) for `C^1` Kobayashi metric isometries.
- `Papers.arxiv_2509_05480.rigidity_of_kobayashiDistIsometry_of_three_le_ncard`:
  Theorem 2 (`main.tex` L142–144, L198) for `C^1` Kobayashi distance isometries.
- `Papers.arxiv_2509_05480.rigidity_isPseudoholomorphic_of_three_le_ncard`:
  almost-complex `(J_M, ±J_N)` formulation of Theorem 2 (`main.tex` L280).
- `Papers.arxiv_2509_05480.kzDomainOpens_rigidity_of_kobayashiMetricIsometry`,
  `Papers.arxiv_2509_05480.kzDomainOpens_rigidity_of_kobayashiDistIsometry`:
  Corollary 3 (`main.tex` L148–151) for `kzDomainOpens a b → kzDomainOpens c d`.
- `Papers.arxiv_2509_05480.kzDomainOpens_one_one_joint_witness`:
  non-vacuity witness at `a = b = 1`.
- `Papers.arxiv_2509_05480.kzDomainOpens_half_half_isometry_not_holomorphic_or_antiholomorphic`:
  degenerate boundary sharpness at `a = b = 1 / 2`.
- `Papers.arxiv_2509_05480.gaussierSeshadri_of_three_le_ncard`:
  context theorem connecting Theorem 2 to `Complex.GaussierSeshadriConjectureFor`.

## Source correspondence (`main.tex`)

- Conjecture 1 (`\label{conj_1}`, L125–127) and Section 4 (L341–343):
  `gaussierSeshadri_of_three_le_ncard`.
- Theorem 2 (L142–144, Section 2.1 L198, Section 3 proof L277–281):
  `rigidity_of_kobayashiMetricIsometry_of_three_le_ncard`,
  `rigidity_of_kobayashiDistIsometry_of_three_le_ncard`,
  `rigidity_isPseudoholomorphic_of_three_le_ncard`.
- Corollary 3 (L148–151) and Remark 4 (L156–158):
  `kzDomainOpens_rigidity_of_kobayashiMetricIsometry`,
  `kzDomainOpens_rigidity_of_kobayashiDistIsometry`,
  `kzDomainOpens_one_one_joint_witness`.
- Degenerate bidisc sharpness (L120, L138, L151):
  `kzDomainOpens_half_half_isometry_not_holomorphic_or_antiholomorphic`.

## Formalization Notes

None (uses the corrected denominator for `F₃` from `KosinskiZwonekDomain`).
-/

public section

namespace Papers.arxiv_2509_05480

open Complex Metric Set TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold

/-! ### Tangent differential bridge onto model spaces `E →ₗ[ℝ] E'` -/

section TangentBridge

private lemma gauge_iInter_comp_symm_eq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : M) {k : ℕ}
    (T : Fin k → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)) (V : TangentSpace 𝓘(ℂ, E) p) :
    gauge (⋂ i : Fin k,
        {u : E | ‖((T i).comp (tangentSpaceCastModel 𝓘(ℂ, E) p).symm.toLinearMap) u‖ < 1})
        (tangentSpaceCastModel 𝓘(ℂ, E) p V) =
      gauge (⋂ i : Fin k, {W : TangentSpace 𝓘(ℂ, E) p | ‖T i W‖ < 1}) V := by
  rw [gauge_def', gauge_def']
  congr 1

private lemma minimal_comp_symm_of_minimal {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : M) {k : ℕ}
    (T : Fin k → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ))
    (hmin : ∀ (m : ℕ) (S : Fin m → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {W | ‖S l W‖ ≤ 1}) = (⋂ i : Fin k, {W | ‖T i W‖ ≤ 1}) → k ≤ m) :
    ∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {u : E | ‖S l u‖ ≤ 1}) =
        (⋂ i : Fin k,
          {u : E | ‖((T i).comp (tangentSpaceCastModel 𝓘(ℂ, E) p).symm.toLinearMap) u‖ ≤ 1}) →
      k ≤ m := by
  intro m S hS
  refine hmin m (fun l ↦ (S l).comp (tangentSpaceCastModel 𝓘(ℂ, E) p).toLinearMap) ?_
  ext W
  have hmem := congrArg (fun A : Set E ↦ tangentSpaceCastModel 𝓘(ℂ, E) p W ∈ A) hS
  simpa [Set.mem_iInter, LinearMap.comp_apply] using hmem

end TangentBridge

/-! ### Main Rigidity Theorem (Theorem 2) -/

section MainTheorem

/-- **Main Theorem (Theorem 2, `arXiv:2509.05480`)**:
Let `M, N` be connected Hausdorff `2`-dimensional Lempert manifolds admitting finite minimal
Carathéodory universal sets `ℱM, ℱN` of cardinality at least `3`. Then every `C¹`-smooth
Kobayashi metric isometry `F : M → N` is either holomorphic (`MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F`)
or anti-holomorphic (`Complex.IsAntiholomorphic E M E' N F`). -/
theorem rigidity_of_kobayashiMetricIsometry_of_three_le_ncard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]
    (hdimM : Module.finrank ℂ E = 2) (hdimN : Module.finrank ℂ E' = 2)
    (hM : Complex.IsLempertManifold E M) (hN : Complex.IsLempertManifold E' N)
    {ℱM : Set (M → ℂ)} (hℱM_fin : ℱM.Finite)
    (hℱM_min : IsMinimalCaratheodoryUniversalSet E M ℱM) (hℱM_card : 3 ≤ ℱM.ncard)
    {ℱN : Set (N → ℂ)} (hℱN_fin : ℱN.Finite)
    (hℱN_min : IsMinimalCaratheodoryUniversalSet E' N ℱN) (hℱN_card : 3 ≤ ℱN.ncard)
    {F : M → N} (hF : Complex.IsKobayashiMetricIsometry E M E' N F) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F ∨ Complex.IsAntiholomorphic E M E' N F := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ E' := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hF_c1, hF_iso⟩ := Complex.isKobayashiMetricIsometry_iff.mp hF
  have hdich : ∀ p : M,
      (∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) p),
          ((tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm
              (c • (tangentSpaceCastModel 𝓘(ℝ, E) p v))))) =
            c • (tangentSpaceCastModel 𝓘(ℝ, E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v))) ∨
        (∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) p),
          ((tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm
              (c • (tangentSpaceCastModel 𝓘(ℝ, E) p v))))) =
            conj c •
              (tangentSpaceCastModel 𝓘(ℝ, E') (F p)
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v))) := by
    intro p
    obtain ⟨k₁, T₁, hk₁, hI₁_open, _, hmin₁⟩ :=
      exists_minimal_slab_rep_of_three_le_ncard hdimM hM hℱM_fin hℱM_min hℱM_card p
    obtain ⟨k₂, T₂, hk₂, hI₂_open, _, hmin₂⟩ :=
      exists_minimal_slab_rep_of_three_le_ncard hdimN hN hℱN_fin hℱN_min hℱN_card (F p)
    let c₁ := tangentSpaceCastModel 𝓘(ℂ, E) p
    let c₂ := tangentSpaceCastModel 𝓘(ℂ, E') (F p)
    let T₁' : Fin k₁ → (E →ₗ[ℂ] ℂ) := fun i ↦ (T₁ i).comp c₁.symm.toLinearMap
    let T₂' : Fin k₂ → (E' →ₗ[ℂ] ℂ) := fun j ↦ (T₂ j).comp c₂.symm.toLinearMap
    let dF : E →ₗ[ℝ] E' :=
      ((tangentSpaceCastModel 𝓘(ℝ, E') (F p)).toLinearMap).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p).toLinearMap.comp
          (tangentSpaceCastModel 𝓘(ℝ, E) p).symm.toLinearMap)
    have hgauge : ∀ u : E,
        gauge (⋂ i : Fin k₁, {y : E | ‖T₁' i y‖ < 1}) u =
          gauge (⋂ j : Fin k₂, {z : E' | ‖T₂' j z‖ < 1}) (dF u) := fun u ↦ by
      let V : TangentSpace 𝓘(ℂ, E) p := c₁.symm u
      let X : TangentSpace 𝓘(ℝ, E) p := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm u
      let V' : TangentSpace 𝓘(ℂ, E') (F p) :=
        RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (F p)).symm
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p X))
      have hV_eq : RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) p).symm X) = V := by
        apply c₁.injective
        change tangentSpaceCastModel 𝓘(ℂ, E) p _ = c₁ (c₁.symm u)
        rw [c₁.apply_symm_apply]
        simp [X]
      have hc₁V : c₁ V = u := c₁.apply_symm_apply u
      have hc₂V' : c₂ V' = dF u := by simp [c₂, V', dF, X]
      have hiso := hF_iso p X
      rw [hV_eq] at hiso
      calc gauge (⋂ i : Fin k₁, {y : E | ‖T₁' i y‖ < 1}) u
          = gauge (⋂ i : Fin k₁, {y : E | ‖T₁' i y‖ < 1}) (c₁ V) := by rw [hc₁V]
        _ = gauge (⋂ i : Fin k₁, {W | ‖T₁ i W‖ < 1}) V :=
            gauge_iInter_comp_symm_eq p T₁ V
        _ = Complex.kobayashiRoyden E M p V := by
            rw [← hI₁_open, Complex.gauge_kobayashiIndicatrix hM p V]
        _ = Complex.kobayashiRoyden E' N (F p) V' := hiso
        _ = gauge (⋂ j : Fin k₂, {W | ‖T₂ j W‖ < 1}) V' := by
            rw [← hI₂_open, Complex.gauge_kobayashiIndicatrix hN (F p) V']
        _ = gauge (⋂ j : Fin k₂, {z : E' | ‖T₂' j z‖ < 1}) (c₂ V') :=
            (gauge_iInter_comp_symm_eq (F p) T₂ V').symm
        _ = gauge (⋂ j : Fin k₂, {z : E' | ‖T₂' j z‖ < 1}) (dF u) := by rw [hc₂V']
    rcases map_smul_or_conj_of_gauge_iInter_lt_one_eq hdimM hdimN hk₁ hk₂
        (minimal_comp_symm_of_minimal p T₁ hmin₁)
        (minimal_comp_symm_of_minimal (F p) T₂ hmin₂) hgauge with hlin | hanti
    · left; intro c v
      simpa [dF] using hlin c (tangentSpaceCastModel 𝓘(ℝ, E) p v)
    · right; intro c v
      simpa [dF] using hanti c (tangentSpaceCastModel 𝓘(ℝ, E) p v)
  rcases mdifferentiable_or_mfderiv_antilinear_of_contMDiff_one hF_c1 hdich with hholo | hanti
  · exact Or.inl hholo
  · right
    rw [Complex.isAntiholomorphic_iff]
    intro p
    rw [Complex.isAntiholomorphicAt_iff]
    exact ⟨(hF_c1 p).mdifferentiableAt one_ne_zero,
      fun v ↦ by simpa [conj_I] using hanti p Complex.I v⟩

/-- **Theorem 2 for `C¹`-smooth Kobayashi distance isometries** (`main.tex` L142–144, L198):
every `C¹`-smooth Kobayashi distance isometry between connected Hausdorff `2`-dimensional Lempert
manifolds with finite minimal Carathéodory universal sets of cardinality `≥ 3` is holomorphic or
anti-holomorphic. -/
theorem rigidity_of_kobayashiDistIsometry_of_three_le_ncard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]
    (hdimM : Module.finrank ℂ E = 2) (hdimN : Module.finrank ℂ E' = 2)
    (hM : Complex.IsLempertManifold E M) (hN : Complex.IsLempertManifold E' N)
    {ℱM : Set (M → ℂ)} (hℱM_fin : ℱM.Finite)
    (hℱM_min : IsMinimalCaratheodoryUniversalSet E M ℱM) (hℱM_card : 3 ≤ ℱM.ncard)
    {ℱN : Set (N → ℂ)} (hℱN_fin : ℱN.Finite)
    (hℱN_min : IsMinimalCaratheodoryUniversalSet E' N ℱN) (hℱN_card : 3 ≤ ℱN.ncard)
    {F : M → N} (hF_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F)
    (hisom : Complex.IsKobayashiDistIsometry E M E' N F) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F ∨ Complex.IsAntiholomorphic E M E' N F :=
  rigidity_of_kobayashiMetricIsometry_of_three_le_ncard hdimM hdimN hM hN
    hℱM_fin hℱM_min hℱM_card hℱN_fin hℱN_min hℱN_card
    (Complex.isKobayashiMetricIsometry_of_isKobayashiDistIsometry hM hN hF_c1 hisom)

/-- **Almost-complex `(J_M, ±J_N)` formulation of Theorem 2** (`main.tex` L280) on smooth complex
manifolds: `F` is either holomorphic or `(ofComplexManifold E M, -ofComplexManifold E' N)`-
pseudoholomorphic. -/
theorem rigidity_isPseudoholomorphic_of_three_le_ncard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (hdimM : Module.finrank ℂ E = 2) (hdimN : Module.finrank ℂ E' = 2)
    (hM : Complex.IsLempertManifold E M) (hN : Complex.IsLempertManifold E' N)
    {ℱM : Set (M → ℂ)} (hℱM_fin : ℱM.Finite)
    (hℱM_min : IsMinimalCaratheodoryUniversalSet E M ℱM) (hℱM_card : 3 ≤ ℱM.ncard)
    {ℱN : Set (N → ℂ)} (hℱN_fin : ℱN.Finite)
    (hℱN_min : IsMinimalCaratheodoryUniversalSet E' N ℱN) (hℱN_card : 3 ≤ ℱN.ncard)
    {F : M → N} (hF : Complex.IsKobayashiMetricIsometry E M E' N F) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F ∨
      IsPseudoholomorphic (ofComplexManifold E M) (-ofComplexManifold E' N) F := by
  rcases rigidity_of_kobayashiMetricIsometry_of_three_le_ncard hdimM hdimN hM hN
      hℱM_fin hℱM_min hℱM_card hℱN_fin hℱN_min hℱN_card hF with hholo | hanti
  · exact Or.inl hholo
  · exact Or.inr (Complex.isAntiholomorphic_iff_isPseudoholomorphic.mp hanti)

end MainTheorem

/-! ### Corollary 3 for Kosiński–Zwonek Domains `D_{a,b}` -/

section CorollaryKZ

/-- **Corollary 3 (`arXiv:2509.05480`, `main.tex` L148–151)**:
Let `a, b, c, d : ℂ` satisfy `FormsTriangleSides ![a, b, 1]` and `FormsTriangleSides ![c, d, 1]`.
Every `C¹`-smooth Kobayashi metric isometry `f : kzDomainOpens a b → kzDomainOpens c d` is
holomorphic or anti-holomorphic. -/
theorem kzDomainOpens_rigidity_of_kobayashiMetricIsometry {a b c d : ℂ}
    (hab : FormsTriangleSides ![a, b, 1]) (hcd : FormsTriangleSides ![c, d, 1])
    {f : kzDomainOpens a b → kzDomainOpens c d}
    (hf : Complex.IsKobayashiMetricIsometry
      (Fin 2 → ℂ) (kzDomainOpens a b) (Fin 2 → ℂ) (kzDomainOpens c d) f) :
    MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) f ∨
      Complex.IsAntiholomorphic
        (Fin 2 → ℂ) (kzDomainOpens a b) (Fin 2 → ℂ) (kzDomainOpens c d) f := by
  have : ConnectedSpace (kzDomainOpens a b) := connectedSpace_kzDomainOpens hab
  have : ConnectedSpace (kzDomainOpens c d) := connectedSpace_kzDomainOpens hcd
  exact rigidity_of_kobayashiMetricIsometry_of_three_le_ncard
    (Module.finrank_fin_fun ℂ) (Module.finrank_fin_fun ℂ)
    (isLempertManifold_kzDomainOpens hab) (isLempertManifold_kzDomainOpens hcd)
    (finite_kzUniversalSet a b) (isMinimalCaratheodoryUniversalSet_kzUniversalSet hab)
    (by rw [ncard_kzUniversalSet hab])
    (finite_kzUniversalSet c d) (isMinimalCaratheodoryUniversalSet_kzUniversalSet hcd)
    (by rw [ncard_kzUniversalSet hcd]) hf

/-- **Corollary 3 (`C¹` Kobayashi distance isometry form)**:
under `FormsTriangleSides ![a, b, 1]` and `FormsTriangleSides ![c, d, 1]`, every `C¹`-smooth
Kobayashi distance isometry `f : kzDomainOpens a b → kzDomainOpens c d` is holomorphic or
anti-holomorphic. -/
theorem kzDomainOpens_rigidity_of_kobayashiDistIsometry {a b c d : ℂ}
    (hab : FormsTriangleSides ![a, b, 1]) (hcd : FormsTriangleSides ![c, d, 1])
    {f : kzDomainOpens a b → kzDomainOpens c d}
    (hf_c1 : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) 1 f)
    (hf : Complex.IsKobayashiDistIsometry
      (Fin 2 → ℂ) (kzDomainOpens a b) (Fin 2 → ℂ) (kzDomainOpens c d) f) :
    MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) f ∨
      Complex.IsAntiholomorphic
        (Fin 2 → ℂ) (kzDomainOpens a b) (Fin 2 → ℂ) (kzDomainOpens c d) f :=
  kzDomainOpens_rigidity_of_kobayashiMetricIsometry hab hcd
    (Complex.isKobayashiMetricIsometry_of_isKobayashiDistIsometry
      (isLempertManifold_kzDomainOpens hab) (isLempertManifold_kzDomainOpens hcd) hf_c1 hf)

end CorollaryKZ

/-! ### Non-Vacuity Witness (`a = b = 1`), Sharpness (`a = b = 1 / 2`), and Conjecture 1 -/

section NonVacuityAndSharpness

/-- **Non-vacuity witness (`a = b = 1`)**: all hypotheses of Theorem 2 and Corollary 3 hold
jointly on the concrete `2`-dimensional manifold `kzDomainOpens 1 1` with minimal `3`-element
universal set `kzUniversalSet 1 1` and identity Kobayashi metric and distance isometry `id`. -/
theorem kzDomainOpens_one_one_joint_witness :
    FormsTriangleSides ![1, 1, (1 : ℂ)] ∧
    Module.finrank ℂ (Fin 2 → ℂ) = 2 ∧
    ConnectedSpace (kzDomainOpens 1 1) ∧
    Complex.IsKobayashiHyperbolic (Fin 2 → ℂ) (kzDomainOpens 1 1) ∧
    Complex.IsLempertManifold (Fin 2 → ℂ) (kzDomainOpens 1 1) ∧
    (kzUniversalSet 1 1).Finite ∧
    IsMinimalCaratheodoryUniversalSet (Fin 2 → ℂ) (kzDomainOpens 1 1) (kzUniversalSet 1 1) ∧
    (kzUniversalSet 1 1).ncard = 3 ∧
    Complex.IsKobayashiMetricIsometry
      (Fin 2 → ℂ) (kzDomainOpens 1 1) (Fin 2 → ℂ) (kzDomainOpens 1 1) id ∧
    Complex.IsKobayashiDistIsometry
      (Fin 2 → ℂ) (kzDomainOpens 1 1) (Fin 2 → ℂ) (kzDomainOpens 1 1) id ∧
    (MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (id : kzDomainOpens 1 1 → _) ∨
      Complex.IsAntiholomorphic
        (Fin 2 → ℂ) (kzDomainOpens 1 1) (Fin 2 → ℂ) (kzDomainOpens 1 1) id) := by
  have htri : FormsTriangleSides ![1, 1, (1 : ℂ)] := by
    rw [formsTriangleSides_finThree_iff, formsTriangleSides_iff]
    norm_num
  have hmet : Complex.IsKobayashiMetricIsometry
      (Fin 2 → ℂ) (kzDomainOpens 1 1) (Fin 2 → ℂ) (kzDomainOpens 1 1) id := by
    rw [Complex.isKobayashiMetricIsometry_iff]
    refine ⟨contMDiff_id, fun z X ↦ ?_⟩
    simp [mfderiv_id]
  have hdist : Complex.IsKobayashiDistIsometry
      (Fin 2 → ℂ) (kzDomainOpens 1 1) (Fin 2 → ℂ) (kzDomainOpens 1 1) id := by
    rw [Complex.isKobayashiDistIsometry_iff]; intro z w; rfl
  exact ⟨htri, Module.finrank_fin_fun ℂ, connectedSpace_kzDomainOpens htri,
    isKobayashiHyperbolic_kzDomainOpens 1 1, isLempertManifold_kzDomainOpens htri,
    finite_kzUniversalSet 1 1, isMinimalCaratheodoryUniversalSet_kzUniversalSet htri,
    ncard_kzUniversalSet htri, hmet, hdist,
    kzDomainOpens_rigidity_of_kobayashiMetricIsometry htri htri hmet⟩

/-- **Boundary-sharpness counterexample at degenerate `(a, b) = (1 / 2, 1 / 2)`**
(`main.tex` L120, L138, L151): `FormsTriangleSides ![1 / 2, 1 / 2, 1]` fails (`|1/2| + |1/2| = 1`),
and `kzDomainOpens (1 / 2) (1 / 2)` (biholomorphic to `bidiscOpens`) is a connected, Kobayashi-
hyperbolic `2`-dimensional Lempert manifold biholomorphic to a product admitting a smooth (`C^∞`)
bijective Kobayashi distance and metric isometry that is neither holomorphic nor anti-holomorphic.
-/
theorem kzDomainOpens_half_half_isometry_not_holomorphic_or_antiholomorphic :
    ¬ FormsTriangleSides ![1 / 2, 1 / 2, (1 : ℂ)] ∧
    ConnectedSpace (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) ∧
    Complex.IsKobayashiHyperbolic (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) ∧
    Complex.IsLempertManifold (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) ∧
    Complex.IsBiholomorphicToProduct (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) ∧
    ∃ G : kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ) → kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ),
      Function.Bijective G ∧
      ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ G ∧
      Complex.IsKobayashiDistIsometry
        (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))
        (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) G ∧
      Complex.IsKobayashiMetricIsometry
        (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))
        (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) G ∧
      ¬ MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) G ∧
      ¬ Complex.IsAntiholomorphic
          (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))
          (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) G := by
  have hnot_tri : ¬ FormsTriangleSides ![1 / 2, 1 / 2, (1 : ℂ)] := by
    rw [formsTriangleSides_finThree_iff, formsTriangleSides_iff]
    norm_num
  let e := kzDomainOpens_half_half_diffeomorph_bidiscOpens
  have hconn : ConnectedSpace (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) :=
    Subtype.connectedSpace (s := (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ) : Set (Fin 2 → ℂ)))
      (by
        rw [coe_kzDomainOpens, kzDomainSet_half_half_eq_ball]
        exact ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : Fin 2 → ℂ) 1).isPreconnected⟩)
  have hlem : Complex.IsLempertManifold (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) :=
    Complex.isLempertManifold_of_diffeomorph e.symm Complex.isLempertManifold_bidiscOpens
  obtain ⟨_, _, hprod_bi, hbij_bi, hsm_bi, hdist_bi, _, hnot_holo_bi, hnot_anti_bi⟩ :=
    Complex.bidiscConjSecond_isometry_not_holomorphic_or_antiholomorphic
  have hprod : Complex.IsBiholomorphicToProduct (Fin 2 → ℂ)
      (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) := by
    rw [Complex.isBiholomorphicToProduct_iff] at hprod_bi ⊢
    rcases hprod_bi with ⟨E₁, M₁, E₂, M₂, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
      hr1, hr2, ⟨Φ⟩⟩
    exact ⟨E₁, M₁, E₂, M₂, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, hr1, hr2,
      ⟨e.trans Φ⟩⟩
  let G : kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ) → kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ) :=
    fun p ↦ e.symm (Complex.bidiscConjSecond (e p))
  have hG_bij : Function.Bijective G :=
    e.symm.toEquiv.bijective.comp (hbij_bi.comp e.toEquiv.bijective)
  have he1 : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e := by
    simpa using e.contMDiff.restrictScalars ℝ
  have he2 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ e.symm := by
    simpa using e.symm.contMDiff.restrictScalars ℝ
  have hG_sm : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ G :=
    he2.comp (hsm_bi.comp he1)
  have hG_dist : Complex.IsKobayashiDistIsometry
      (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))
      (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) G := by
    rw [Complex.isKobayashiDistIsometry_iff]
    intro z w
    dsimp only [G]
    rw [Complex.kobayashiManifoldDist_of_diffeomorph e.symm,
      ← Complex.isKobayashiDistIsometry_iff.mp hdist_bi (e z) (e w),
      Complex.kobayashiManifoldDist_of_diffeomorph e]
  have hG_met : Complex.IsKobayashiMetricIsometry
      (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))
      (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) G :=
    Complex.isKobayashiMetricIsometry_of_isKobayashiDistIsometry hlem hlem
      (hG_sm.of_le (by simp)) hG_dist
  have hconj_eq : (fun q ↦ e (G (e.symm q))) = Complex.bidiscConjSecond := by
    funext q; dsimp only [G]; simp
  have hG_not_holo : ¬ MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) G := fun hmd ↦ by
    apply hnot_holo_bi
    rw [← hconj_eq]
    intro q
    exact ((e.contMDiff.mdifferentiable (by simp)) (G (e.symm q))).comp q
      ((hmd (e.symm q)).comp q ((e.symm.contMDiff.mdifferentiable (by simp)) q))
  have hG_not_anti : ¬ Complex.IsAntiholomorphic
      (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))
      (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)) G := fun hanti ↦ by
    apply hnot_anti_bi
    rw [Complex.isAntiholomorphic_iff_isPseudoholomorphic, ← hconj_eq]
    have hG_J := Complex.isAntiholomorphic_iff_isPseudoholomorphic.mp hanti
    have he_J : IsPseudoholomorphic
        (ofComplexManifold (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ)))
        (ofComplexManifold (ℂ × ℂ) Complex.bidiscOpens) e :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr (e.contMDiff.mdifferentiable (by simp))
    have he_symm_J : IsPseudoholomorphic
        (ofComplexManifold (ℂ × ℂ) Complex.bidiscOpens)
        (ofComplexManifold (Fin 2 → ℂ) (kzDomainOpens (1 / 2 : ℂ) (1 / 2 : ℂ))) e.symm :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr (e.symm.contMDiff.mdifferentiable (by simp))
    exact (isPseudoholomorphic_neg_neg_iff.mpr he_J).comp (hG_J.comp he_symm_J)
  exact ⟨hnot_tri, hconn, isKobayashiHyperbolic_kzDomainOpens (1 / 2) (1 / 2), hlem, hprod,
    G, hG_bij, hG_sm, hG_dist, hG_met, hG_not_holo, hG_not_anti⟩

/-- **Relation to the Gaussier–Seshadri Conjecture (Conjecture 1, `main.tex` L125–127, L341–343)**:
under the hypotheses of Theorem 2 (`2`-dimensional connected Hausdorff Lempert manifolds with
finite minimal Carathéodory universal sets of cardinality `≥ 3`), every `C¹`-smooth Kobayashi
distance isometry satisfies the holomorphic/anti-holomorphic rigidity conclusion of
`Complex.GaussierSeshadriConjectureFor` without assuming non-productness or bijectivity. -/
theorem gaussierSeshadri_of_three_le_ncard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]
    (hdimM : Module.finrank ℂ E = 2) (hdimN : Module.finrank ℂ E' = 2)
    (hM : Complex.IsLempertManifold E M) (hN : Complex.IsLempertManifold E' N)
    {ℱM : Set (M → ℂ)} (hℱM_fin : ℱM.Finite)
    (hℱM_min : IsMinimalCaratheodoryUniversalSet E M ℱM) (hℱM_card : 3 ≤ ℱM.ncard)
    {ℱN : Set (N → ℂ)} (hℱN_fin : ℱN.Finite)
    (hℱN_min : IsMinimalCaratheodoryUniversalSet E' N ℱN) (hℱN_card : 3 ≤ ℱN.ncard) :
    ∀ f : M → N, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f →
      Complex.IsKobayashiDistIsometry E M E' N f →
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f ∨ Complex.IsAntiholomorphic E M E' N f :=
  fun _ hf_c1 hf_iso ↦ rigidity_of_kobayashiDistIsometry_of_three_le_ncard
    hdimM hdimN hM hN hℱM_fin hℱM_min hℱM_card hℱN_fin hℱN_min hℱN_card hf_c1 hf_iso

end NonVacuityAndSharpness

end Papers.arxiv_2509_05480
