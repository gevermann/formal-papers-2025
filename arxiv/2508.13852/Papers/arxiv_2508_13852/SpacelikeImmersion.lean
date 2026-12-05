module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Spacelike Isometric Immersions and Orthogonal Splitting (`arXiv:2508.13852`)

Smoothness and differentiability helpers along a map `ψ : S → N`, spacelike isometric
immersions `IsSpacelikeIsometricImmersion`, tangential projection `tanProj`, and orthogonal
splitting `w = w^⊤ + w^⊥` (`tanPart` and `norPart`).

## Main declarations

- `contMDiffAt_add_along`, `contMDiffAt_neg_along`, `contMDiffAt_sub_along`,
  `contMDiffAt_smul_along`, `mdifferentiableAt_add_along`, `mdifferentiableAt_smul_along`,
  `contMDiffAt_mfderiv_along`, `mdifferentiableAt_mfderiv_along`.
- `IsSpacelikeIsometricImmersion`, `tanProj`, `tanPart`, `norPart`,
  `apply_eq_inner_tanProj_add_apply_norPart`, `norPart_eq_self_iff`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section SubmanifoldBasics

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]

/-- Sum of two smooth vector fields along a map `ψ : S → N` is smooth. -/
theorem contMDiffAt_add_along {n : ℕ∞ω} {ψ : S → N} {p : S}
    {V₁ V₂ : Π q : S, TangentSpace I_N (ψ q)}
    (hV₁ : ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q)) p)
    (hV₂ : ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₂ q)) p) :
    ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q + V₂ q)) p := by
  rw [contMDiffAt_totalSpace_iff] at hV₁ hV₂ ⊢
  refine ⟨hV₁.1, (hV₁.2.add hV₂.2).congr_of_eventuallyEq ?_⟩
  set e := trivializationAt E_N (TangentSpace I_N) (ψ p)
  filter_upwards [hV₁.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E_N _ (ψ p)))] with q hq
  simpa only [Pi.add_apply] using (e.linear ℝ hq).1 (V₁ q) (V₂ q)

/-- Negation of a smooth vector field along a map `ψ : S → N` is smooth. -/
theorem contMDiffAt_neg_along {n : ℕ∞ω} {ψ : S → N} {p : S}
    {V : Π q : S, TangentSpace I_N (ψ q)}
    (hV : ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p) :
    ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (-V q)) p := by
  rw [contMDiffAt_totalSpace_iff] at hV ⊢
  refine ⟨hV.1, hV.2.neg.congr_of_eventuallyEq ?_⟩
  set e := trivializationAt E_N (TangentSpace I_N) (ψ p)
  filter_upwards [hV.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E_N _ (ψ p)))] with q hq
  simpa only [Pi.neg_apply] using (e.linear ℝ hq).map_neg (V q)

/-- Difference of two smooth vector fields along a map `ψ : S → N` is smooth. -/
theorem contMDiffAt_sub_along {n : ℕ∞ω} {ψ : S → N} {p : S}
    {V₁ V₂ : Π q : S, TangentSpace I_N (ψ q)}
    (hV₁ : ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q)) p)
    (hV₂ : ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₂ q)) p) :
    ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q - V₂ q)) p := by
  simpa only [sub_eq_add_neg] using contMDiffAt_add_along I_S hV₁ (contMDiffAt_neg_along I_S hV₂)

/-- Scalar product of a smooth function and a smooth vector field along `ψ : S → N` is smooth. -/
theorem contMDiffAt_smul_along {n : ℕ∞ω} {ψ : S → N} {p : S} {a : S → ℝ}
    {V : Π q : S, TangentSpace I_N (ψ q)}
    (ha : ContMDiffAt I_S 𝓘(ℝ) n a p)
    (hV : ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p) :
    ContMDiffAt I_S I_N.tangent n (fun q ↦ TotalSpace.mk' E_N (ψ q) (a q • V q)) p := by
  rw [contMDiffAt_totalSpace_iff] at hV ⊢
  refine ⟨hV.1, (ha.smul hV.2).congr_of_eventuallyEq ?_⟩
  set e := trivializationAt E_N (TangentSpace I_N) (ψ p)
  filter_upwards [hV.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E_N _ (ψ p)))] with q hq
  simpa only [Pi.smul_apply'] using (e.linear ℝ hq).2 (a q) (V q)

/-- Sum of two differentiable vector fields along `ψ : S → N` is differentiable. -/
theorem mdifferentiableAt_add_along {ψ : S → N} {p : S}
    {V₁ V₂ : Π q : S, TangentSpace I_N (ψ q)}
    (hV₁ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q)) p)
    (hV₂ : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₂ q)) p) :
    MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V₁ q + V₂ q)) p := by
  rw [mdifferentiableAt_totalSpace] at hV₁ hV₂ ⊢
  refine ⟨hV₁.1, (hV₁.2.add hV₂.2).congr_of_eventuallyEq ?_⟩
  set e := trivializationAt E_N (TangentSpace I_N) (ψ p)
  filter_upwards [hV₁.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E_N _ (ψ p)))] with q hq
  simpa only [Pi.add_apply] using (e.linear ℝ hq).1 (V₁ q) (V₂ q)

/-- Scalar product of a differentiable function and a differentiable vector field along `ψ` is
differentiable. -/
theorem mdifferentiableAt_smul_along {ψ : S → N} {p : S} {a : S → ℝ}
    {V : Π q : S, TangentSpace I_N (ψ q)}
    (ha : MDiffAt a p) (hV : MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (V q)) p) :
    MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (a q • V q)) p := by
  rw [mdifferentiableAt_totalSpace] at hV ⊢
  refine ⟨hV.1, (ha.smul hV.2).congr_of_eventuallyEq ?_⟩
  set e := trivializationAt E_N (TangentSpace I_N) (ψ p)
  filter_upwards [hV.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E_N _ (ψ p)))] with q hq
  simpa only [Pi.smul_apply'] using (e.linear ℝ hq).2 (a q) (V q)

section
variable [IsManifold I_S ∞ S]

/-- Pushforward `dψ(Y)` of a `C^n` tangent vector field `Y` along a `C^(n+1)` map `ψ` is
`C^n`. -/
theorem contMDiffAt_mfderiv_along {n : ℕ∞ω} {ψ : S → N} {p : S}
    (hψ : ContMDiffAt I_S I_N (n + 1) ψ p)
    {Y : Π q : S, TangentSpace I_S q}
    (hY : ContMDiffAt I_S I_S.tangent n (fun q ↦ TotalSpace.mk' E_S q (Y q)) p) :
    ContMDiffAt I_S I_N.tangent n
      (fun q ↦ TotalSpace.mk' E_N (ψ q) (mfderiv I_S I_N ψ q (Y q))) p :=
  ((hψ.contMDiffAt_tangentMap le_rfl).comp p hY).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Pushforward `dψ(Y)` of a differentiable tangent vector field `Y` along a `C^2` map `ψ` is
differentiable. -/
theorem mdifferentiableAt_mfderiv_along {ψ : S → N} {p : S}
    (hψ : ContMDiffAt I_S I_N 2 ψ p)
    {Y : Π q : S, TangentSpace I_S q} (hY : MDiffAt (T% Y) p) :
    MDiffAt (fun q ↦ TotalSpace.mk' E_N (ψ q) (mfderiv I_S I_N ψ q (Y q))) p := by
  set e := trivializationAt E_N (TangentSpace I_N) (ψ p)
  have hmem : ψ p ∈ (chartAt H_N (ψ p)).source := mem_chart_source H_N (ψ p)
  have hψ_diff : MDiffAt ψ p := hψ.mdifferentiableAt (by norm_num)
  have hchart : ContMDiffAt I_S 𝓘(ℝ, E_N) 2 (extChartAt I_N (ψ p) ∘ ψ) p :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem).comp p hψ
  have hmv : MDiffAt (fun q ↦ mvfderiv I_S (extChartAt I_N (ψ p) ∘ ψ) q (Y q)) p := by
    have : IsManifold I_S (minSmoothness ℝ 2) S := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply hchart (by simp) hY
  rw [mdifferentiableAt_totalSpace]
  refine ⟨hψ_diff, hmv.congr_of_eventuallyEq ?_⟩
  filter_upwards [hψ_diff.continuousAt.preimage_mem_nhds
      ((chartAt H_N (ψ p)).open_source.mem_nhds hmem),
    hψ.eventually_mdifferentiableAt (by norm_num)] with q hq1 hq2
  have hqb : ψ q ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hq1
  dsimp only [TotalSpace.mk']
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hqb,
    TangentBundle.continuousLinearMapAt_trivializationAt hq1]
  exact (mfderiv_comp_apply q (mdifferentiableAt_extChartAt hq1) hq2 (Y q)).symm

end

end SubmanifoldBasics

section IsometricImmersions

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  (g_amb : ContMDiffNondegenerateMetric (I := I_N) (M := N))

/-- A smooth **spacelike isometric immersion** `ψ : S → N` of a Riemannian manifold `S` into a
pseudo-Riemannian manifold `(N, g_amb)`: `ψ` is `C^∞` and `ψ^* g_amb = g_S`. -/
def IsSpacelikeIsometricImmersion (ψ : S → N) : Prop :=
  ContMDiff I_S I_N ∞ ψ ∧
    ∀ (p : S) (v w : TangentSpace I_S p),
      g_amb (ψ p) (mfderiv I_S I_N ψ p v) (mfderiv I_S I_N ψ p w) = inner ℝ v w

/-- Unfolding lemma for `IsSpacelikeIsometricImmersion`. -/
lemma isSpacelikeIsometricImmersion_def (ψ : S → N) :
    IsSpacelikeIsometricImmersion I_S g_amb ψ ↔
      ContMDiff I_S I_N ∞ ψ ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          g_amb (ψ p) (mfderiv I_S I_N ψ p v) (mfderiv I_S I_N ψ p w) = inner ℝ v w := by
  exact Iff.rfl

/-- Characterization of `IsSpacelikeIsometricImmersion`. -/
@[grind =]
lemma isSpacelikeIsometricImmersion_iff (ψ : S → N) :
    IsSpacelikeIsometricImmersion I_S g_amb ψ ↔
      ContMDiff I_S I_N ∞ ψ ∧
        ∀ (p : S) (v w : TangentSpace I_S p),
          g_amb (ψ p) (mfderiv I_S I_N ψ p v) (mfderiv I_S I_N ψ p w) = inner ℝ v w := by
  exact Iff.rfl

namespace IsSpacelikeIsometricImmersion

variable {I_S g_amb} {ψ : S → N}

theorem contMDiff (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) : ContMDiff I_S I_N ∞ ψ := hψ.1

theorem contMDiffAt (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) {n : ℕ∞ω} (hn : n ≤ ∞)
    (p : S) : ContMDiffAt I_S I_N n ψ p := (hψ.contMDiff p).of_le hn

theorem mdifferentiable (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) :
    MDifferentiable I_S I_N ψ := hψ.contMDiff.mdifferentiable (by simp)

theorem mdifferentiableAt (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S) :
    MDifferentiableAt I_S I_N ψ p := hψ.mdifferentiable p

theorem inner_mfderiv (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S)
    (v w : TangentSpace I_S p) :
    g_amb (ψ p) (mfderiv I_S I_N ψ p v) (mfderiv I_S I_N ψ p w) = inner ℝ v w := hψ.2 p v w

theorem injective_mfderiv (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S) :
    Injective (mfderiv I_S I_N ψ p) := fun v w hvw ↦ sub_eq_zero.mp <| by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← hψ.inner_mfderiv p (v - w) (v - w), map_sub, hvw, sub_self]
  simp only [map_zero]

theorem isSpacelikeAt_mfderiv (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) {p : S}
    {v : TangentSpace I_S p} (hv : v ≠ 0) :
    IsSpacelikeVector g_amb (ψ p) (mfderiv I_S I_N ψ p v) := by
  rw [isSpacelikeVector_iff, hψ.inner_mfderiv]
  exact real_inner_self_pos.mpr hv

end IsSpacelikeIsometricImmersion

variable [FiniteDimensional ℝ E_S]

/-- **Tangential projection** `tanProj I_S g_amb ψ p : T_{ψ(p)} N → T_p S` characterized by
`⟪tanProj w, v⟫_S = g_amb(w, dψ(v))`. -/
def tanProj (ψ : S → N) (p : S) :
    TangentSpace I_N (ψ p) →ₗ[ℝ] TangentSpace I_S p where
  toFun w := (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).symm
    ((g_amb (ψ p) w).comp (mfderiv I_S I_N ψ p))
  map_add' w₁ w₂ := by
    apply (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).injective; ext v; simp
  map_smul' c w := by
    apply (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).injective; ext v; simp

/-- Unfolding lemma for `tanProj`. -/
lemma tanProj_def (ψ : S → N) (p : S) (w : TangentSpace I_N (ψ p)) :
    tanProj I_S g_amb ψ p w =
      (InnerProductSpace.toDual ℝ (TangentSpace I_S p)).symm
        ((g_amb (ψ p) w).comp (mfderiv I_S I_N ψ p)) := by rfl

/-- Characteristic identity `⟪tanProj w, v⟫_S = g_amb(w, dψ(v))`. -/
@[simp, grind =]
lemma inner_tanProj_apply (ψ : S → N) (p : S)
    (w : TangentSpace I_N (ψ p)) (v : TangentSpace I_S p) :
    inner ℝ (tanProj I_S g_amb ψ p w) v = g_amb (ψ p) w (mfderiv I_S I_N ψ p v) := by
  rw [tanProj_def, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Characterization of `tanProj` via inner products with all tangent vectors of `S`. -/
lemma eq_tanProj_iff {ψ : S → N} {p : S} {w : TangentSpace I_N (ψ p)}
    {u : TangentSpace I_S p} :
    u = tanProj I_S g_amb ψ p w ↔
      ∀ v : TangentSpace I_S p, inner ℝ u v = g_amb (ψ p) w (mfderiv I_S I_N ψ p v) := by
  refine ⟨fun h v ↦ h ▸ inner_tanProj_apply I_S g_amb ψ p w v, fun h ↦ ?_⟩
  exact ext_inner_right ℝ fun v ↦ (h v).trans (inner_tanProj_apply I_S g_amb ψ p w v).symm

/-- **Tangential part** `w^⊤ = dψ(tanProj w) ∈ T_{ψ(p)} N`. -/
def tanPart (ψ : S → N) (p : S) :
    TangentSpace I_N (ψ p) →ₗ[ℝ] TangentSpace I_N (ψ p) :=
  (mfderiv I_S I_N ψ p).toLinearMap.comp (tanProj I_S g_amb ψ p)

/-- Unfolding lemma for `tanPart`. -/
lemma tanPart_def (ψ : S → N) (p : S) (w : TangentSpace I_N (ψ p)) :
    tanPart I_S g_amb ψ p w = mfderiv I_S I_N ψ p (tanProj I_S g_amb ψ p w) := by rfl

/-- **Normal part** `w^⊥ = w - w^⊤ ∈ T_{ψ(p)} N`. -/
def norPart (ψ : S → N) (p : S) :
    TangentSpace I_N (ψ p) →ₗ[ℝ] TangentSpace I_N (ψ p) :=
  LinearMap.id - tanPart I_S g_amb ψ p

/-- Unfolding lemma for `norPart`. -/
lemma norPart_def (ψ : S → N) (p : S) (w : TangentSpace I_N (ψ p)) :
    norPart I_S g_amb ψ p w = w - tanPart I_S g_amb ψ p w := by rfl

/-- Orthogonal decomposition `w^⊤ + w^⊥ = w`. -/
@[simp]
lemma tanPart_add_norPart (ψ : S → N) (p : S) (w : TangentSpace I_N (ψ p)) :
    tanPart I_S g_amb ψ p w + norPart I_S g_amb ψ p w = w := by rw [norPart_def]; abel

variable {I_S g_amb}

@[simp]
lemma tanProj_mfderiv {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (v : TangentSpace I_S p) :
    tanProj I_S g_amb ψ p (mfderiv I_S I_N ψ p v) = v := by
  symm; rw [eq_tanProj_iff]; intro w; exact (hψ.inner_mfderiv p v w).symm

@[simp]
lemma tanPart_mfderiv {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (v : TangentSpace I_S p) :
    tanPart I_S g_amb ψ p (mfderiv I_S I_N ψ p v) = mfderiv I_S I_N ψ p v := by
  rw [tanPart_def, tanProj_mfderiv hψ]

@[simp]
lemma norPart_mfderiv {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (v : TangentSpace I_S p) :
    norPart I_S g_amb ψ p (mfderiv I_S I_N ψ p v) = 0 := by
  rw [norPart_def, tanPart_mfderiv hψ, sub_self]

@[simp]
lemma apply_norPart_mfderiv_eq_zero {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w : TangentSpace I_N (ψ p)) (v : TangentSpace I_S p) :
    g_amb (ψ p) (norPart I_S g_amb ψ p w) (mfderiv I_S I_N ψ p v) = 0 := by
  rw [norPart_def, map_sub, sub_apply, tanPart_def, hψ.inner_mfderiv,
    inner_tanProj_apply, sub_self]

@[simp]
lemma apply_tanPart_norPart {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w z : TangentSpace I_N (ψ p)) :
    g_amb (ψ p) (tanPart I_S g_amb ψ p w) (norPart I_S g_amb ψ p z) = 0 := by
  rw [tanPart_def, g_amb.apply_comm, apply_norPart_mfderiv_eq_zero hψ]

@[simp]
lemma apply_norPart_tanPart {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w z : TangentSpace I_N (ψ p)) :
    g_amb (ψ p) (norPart I_S g_amb ψ p w) (tanPart I_S g_amb ψ p z) = 0 := by
  rw [tanPart_def, apply_norPart_mfderiv_eq_zero hψ]

/-- `g_amb (tanPart w) (tanPart z) = ⟪tanProj w, tanProj z⟫_S`. -/
lemma apply_tanPart_eq {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w z : TangentSpace I_N (ψ p)) :
    g_amb (ψ p) (tanPart I_S g_amb ψ p w) (tanPart I_S g_amb ψ p z) =
      inner ℝ (tanProj I_S g_amb ψ p w) (tanProj I_S g_amb ψ p z) := by
  rw [tanPart_def, tanPart_def, hψ.inner_mfderiv]

/-- `g_amb w z = ⟪tanProj w, tanProj z⟫_S + g_amb (norPart w) (norPart z)`. -/
lemma apply_eq_inner_tanProj_add_apply_norPart {ψ : S → N}
    (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ) (p : S) (w z : TangentSpace I_N (ψ p)) :
    g_amb (ψ p) w z =
      inner ℝ (tanProj I_S g_amb ψ p w) (tanProj I_S g_amb ψ p z) +
        g_amb (ψ p) (norPart I_S g_amb ψ p w) (norPart I_S g_amb ψ p z) := by
  conv_lhs => rw [← tanPart_add_norPart I_S g_amb ψ p w, ← tanPart_add_norPart I_S g_amb ψ p z]
  simp only [map_add, add_apply, apply_tanPart_norPart hψ,
    apply_norPart_tanPart hψ, apply_tanPart_eq hψ, add_zero, zero_add]

@[simp]
lemma tanProj_norPart {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w : TangentSpace I_N (ψ p)) :
    tanProj I_S g_amb ψ p (norPart I_S g_amb ψ p w) = 0 := by
  symm; rw [eq_tanProj_iff]; intro v; rw [inner_zero_left, apply_norPart_mfderiv_eq_zero hψ]

@[simp]
lemma tanProj_tanPart {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w : TangentSpace I_N (ψ p)) :
    tanProj I_S g_amb ψ p (tanPart I_S g_amb ψ p w) = tanProj I_S g_amb ψ p w := by
  rw [tanPart_def, tanProj_mfderiv hψ]

@[simp]
lemma norPart_norPart {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w : TangentSpace I_N (ψ p)) :
    norPart I_S g_amb ψ p (norPart I_S g_amb ψ p w) = norPart I_S g_amb ψ p w := by
  rw [norPart_def, tanPart_def, tanProj_norPart hψ, map_zero, sub_zero]

@[simp]
lemma norPart_tanPart {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w : TangentSpace I_N (ψ p)) :
    norPart I_S g_amb ψ p (tanPart I_S g_amb ψ p w) = 0 := by
  rw [norPart_def, tanPart_def, tanPart_mfderiv hψ, sub_self]

/-- Characterization of normal vectors `w^⊥ = w ↔ tanProj w = 0`. -/
lemma norPart_eq_self_iff {ψ : S → N} (hψ : IsSpacelikeIsometricImmersion I_S g_amb ψ)
    (p : S) (w : TangentSpace I_N (ψ p)) :
    norPart I_S g_amb ψ p w = w ↔ tanProj I_S g_amb ψ p w = 0 :=
  ⟨fun h ↦ h ▸ tanProj_norPart hψ p w,
    fun h ↦ by rw [norPart_def, tanPart_def, h, map_zero, sub_zero]⟩

/-- `tanProj w = 0 ↔ ∀ v, g_amb(w, dψ(v)) = 0`. -/
lemma tanProj_eq_zero_iff {ψ : S → N} (p : S) (w : TangentSpace I_N (ψ p)) :
    tanProj I_S g_amb ψ p w = 0 ↔
      ∀ v : TangentSpace I_S p, g_amb (ψ p) w (mfderiv I_S I_N ψ p v) = 0 := by
  rw [eq_comm, eq_tanProj_iff]; simp only [inner_zero_left, eq_comm]

/-- If `tanProj w = 0`, then `g_amb w (norPart z) = g_amb w z`. -/
lemma apply_norPart_eq_of_tanProj_eq_zero {ψ : S → N} (p : S)
    {w : TangentSpace I_N (ψ p)} (hw : tanProj I_S g_amb ψ p w = 0)
    (z : TangentSpace I_N (ψ p)) :
    g_amb (ψ p) w (norPart I_S g_amb ψ p z) = g_amb (ψ p) w z := by
  rw [norPart_def, map_sub, tanPart_def, (tanProj_eq_zero_iff p w).mp hw, sub_zero]

end IsometricImmersions

end Papers.arxiv_2508_13852

end
