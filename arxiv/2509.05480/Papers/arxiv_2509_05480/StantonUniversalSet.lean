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

public import PaperLib.Geometry.Complex.LempertManifold

import PaperLib.Geometry.Complex.KobayashiProductExamples
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2509_05480.SlabRigidity
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Carathéodory Universal Sets, Slab Indicatrices, and Two-Functional Exclusion

Carathéodory sets, Carathéodory universal sets, minimal Carathéodory universal sets, the finite
slab indicatrix representation on Lempert manifolds, and power-series exclusion of
`≤ 2`-functional closed indicatrices on `2`-dimensional Lempert manifolds with a finite minimal
Carathéodory universal set of cardinality `≥ 3`, proved in Lean with standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2509.05480`):

- Section 2.2 (lines 238–244): `IsCaratheodorySet`, `IsCaratheodoryUniversalSet`,
  `IsMinimalCaratheodoryUniversalSet`, `isMinimalCaratheodoryUniversalSet_of_minCard`.
- Section 2.2 (`\label{*}`, lines 247–253): `universalTangentFunctional`,
  `kobayashiIndicatrix_eq_iInter_universalTangentFunctional`,
  `closure_kobayashiIndicatrix_eq_iInter_universalTangentFunctional`.
- Section 1 & Section 2.2 (Stanton's characterization, `[Sta 1980]`, lines 138–144):
  `not_closure_kobayashiIndicatrix_eq_iInter_fin_le_two`,
  `exists_minimal_slab_rep_of_three_le_ncard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05480

open Complex Filter Function Metric Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

/-! ### C-sets, Carathéodory universal sets, and minimality -/

section CaratheodoryPair

variable (E N E' M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace N]
  [ChartedSpace E N] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M]
  [ChartedSpace E' M]

/-- A holomorphic injective map `ι : N → M` preserving `caratheodoryPoincareDist` and
`caratheodoryReiffen`. -/
def IsCaratheodorySet (ι : N → M) : Prop :=
  MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') ι ∧ Function.Injective ι ∧
    (∀ z w : N, Complex.caratheodoryPoincareDist E N z w =
      Complex.caratheodoryPoincareDist E' M (ι z) (ι w)) ∧
    ∀ (p : N) (X : TangentSpace 𝓘(ℂ, E) p), TauCeti.caratheodoryReiffen E N p X =
      TauCeti.caratheodoryReiffen E' M (ι p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') ι p X)

/-- Definitional unfolding of `IsCaratheodorySet`. -/
theorem isCaratheodorySet_def (ι : N → M) :
    IsCaratheodorySet E N E' M ι = (MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') ι ∧ Function.Injective ι ∧
      (∀ z w : N, Complex.caratheodoryPoincareDist E N z w =
        Complex.caratheodoryPoincareDist E' M (ι z) (ι w)) ∧
      ∀ (p : N) (X : TangentSpace 𝓘(ℂ, E) p), TauCeti.caratheodoryReiffen E N p X =
        TauCeti.caratheodoryReiffen E' M (ι p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') ι p X)) := by rfl

variable {E N E' M}

/-- Characterization of `IsCaratheodorySet`. -/
@[simp, grind =]
theorem isCaratheodorySet_iff {ι : N → M} :
    IsCaratheodorySet E N E' M ι ↔ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') ι ∧ Function.Injective ι ∧
      (∀ z w : N, Complex.caratheodoryPoincareDist E N z w =
        Complex.caratheodoryPoincareDist E' M (ι z) (ι w)) ∧
      ∀ (p : N) (X : TangentSpace 𝓘(ℂ, E) p), TauCeti.caratheodoryReiffen E N p X =
        TauCeti.caratheodoryReiffen E' M (ι p) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') ι p X) := by rfl

end CaratheodoryPair

section CaratheodoryUniversalSets

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A family `ℱ : Set (M → ℂ)` of holomorphic maps into the unit disc realizing
`caratheodoryPoincareDist` and `caratheodoryReiffen`. -/
def IsCaratheodoryUniversalSet (ℱ : Set (M → ℂ)) : Prop :=
  (∀ F ∈ ℱ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ z w : M, Complex.caratheodoryPoincareDist E M z w =
      sSup {d : ℝ≥0∞ | ∃ F ∈ ℱ, d = ENNReal.ofReal (TauCeti.hyperbolicDist (F z) (F w))}) ∧
    ∀ (p : M) (X : TangentSpace 𝓘(ℂ, E) p), TauCeti.caratheodoryReiffen E M p X =
      sSup {r : ℝ | ∃ F ∈ ℱ, r = ‖mvfderiv 𝓘(ℂ, E) F p X‖ / (1 - ‖F p‖ ^ 2)}

/-- Definitional unfolding of `IsCaratheodoryUniversalSet`. -/
theorem isCaratheodoryUniversalSet_def (ℱ : Set (M → ℂ)) :
    IsCaratheodoryUniversalSet E M ℱ =
      ((∀ F ∈ ℱ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) ∧
        (∀ z w : M, Complex.caratheodoryPoincareDist E M z w = sSup {d : ℝ≥0∞ |
          ∃ F ∈ ℱ, d = ENNReal.ofReal (TauCeti.hyperbolicDist (F z) (F w))}) ∧
        ∀ (p : M) (X : TangentSpace 𝓘(ℂ, E) p), TauCeti.caratheodoryReiffen E M p X =
          sSup {r : ℝ | ∃ F ∈ ℱ, r = ‖mvfderiv 𝓘(ℂ, E) F p X‖ / (1 - ‖F p‖ ^ 2)}) := by rfl

/-- A Carathéodory universal set `ℱ` is minimal if no proper subset is universal. -/
def IsMinimalCaratheodoryUniversalSet (ℱ : Set (M → ℂ)) : Prop :=
  IsCaratheodoryUniversalSet E M ℱ ∧ ∀ 𝒢 : Set (M → ℂ), 𝒢 ⊂ ℱ → ¬ IsCaratheodoryUniversalSet E M 𝒢

/-- Definitional unfolding of `IsMinimalCaratheodoryUniversalSet`. -/
theorem isMinimalCaratheodoryUniversalSet_def (ℱ : Set (M → ℂ)) :
    IsMinimalCaratheodoryUniversalSet E M ℱ = (IsCaratheodoryUniversalSet E M ℱ ∧
      ∀ 𝒢 : Set (M → ℂ), 𝒢 ⊂ ℱ → ¬ IsCaratheodoryUniversalSet E M 𝒢) := by rfl

/-- The normalized `ℂ`-linear tangent functional `X ↦ (1 - ‖F p‖^2)⁻¹ * F'(p) X`. -/
noncomputable def universalTangentFunctional (F : M → ℂ) (p : M) :
    TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ where
  toFun X := ((1 - ‖F p‖ ^ 2 : ℝ) : ℂ)⁻¹ * mvfderiv 𝓘(ℂ, E) F p X
  map_add' X Y := by rw [map_add, mul_add]
  map_smul' c X := by rw [map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional unfolding of `universalTangentFunctional`. -/
theorem universalTangentFunctional_def (F : M → ℂ) (p : M) :
    universalTangentFunctional E M F p =
      { toFun := fun X ↦ ((1 - ‖F p‖ ^ 2 : ℝ) : ℂ)⁻¹ * mvfderiv 𝓘(ℂ, E) F p X
        map_add' := fun X Y ↦ by rw [map_add, mul_add]
        map_smul' := fun c X ↦ by
          rw [map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring } := by rfl

variable {E M}

/-- Characterization of `IsCaratheodoryUniversalSet`. -/
@[simp, grind =]
theorem isCaratheodoryUniversalSet_iff {ℱ : Set (M → ℂ)} :
    IsCaratheodoryUniversalSet E M ℱ ↔
      (∀ F ∈ ℱ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) ∧
        (∀ z w : M, Complex.caratheodoryPoincareDist E M z w = sSup {d : ℝ≥0∞ |
          ∃ F ∈ ℱ, d = ENNReal.ofReal (TauCeti.hyperbolicDist (F z) (F w))}) ∧
        ∀ (p : M) (X : TangentSpace 𝓘(ℂ, E) p), TauCeti.caratheodoryReiffen E M p X =
          sSup {r : ℝ | ∃ F ∈ ℱ, r = ‖mvfderiv 𝓘(ℂ, E) F p X‖ / (1 - ‖F p‖ ^ 2)} := by rfl

/-- Characterization of `IsMinimalCaratheodoryUniversalSet`. -/
@[simp, grind =]
theorem isMinimalCaratheodoryUniversalSet_iff {ℱ : Set (M → ℂ)} :
    IsMinimalCaratheodoryUniversalSet E M ℱ ↔ IsCaratheodoryUniversalSet E M ℱ ∧
      ∀ 𝒢 : Set (M → ℂ), 𝒢 ⊂ ℱ → ¬ IsCaratheodoryUniversalSet E M 𝒢 := by rfl

/-- Any finite Carathéodory universal set of minimum cardinality is subset-minimal. -/
theorem isMinimalCaratheodoryUniversalSet_of_minCard {ℱ : Set (M → ℂ)} (hfin : ℱ.Finite)
    (huniv : IsCaratheodoryUniversalSet E M ℱ) (hcard : ∀ 𝒢 : Set (M → ℂ), 𝒢.Finite →
      IsCaratheodoryUniversalSet E M 𝒢 → ℱ.ncard ≤ 𝒢.ncard) :
    IsMinimalCaratheodoryUniversalSet E M ℱ := ⟨huniv, fun 𝒢 hss h𝒢 ↦ by
  have := Set.ncard_lt_ncard hss hfin; have := hcard 𝒢 (hfin.subset hss.subset) h𝒢; omega⟩

/-- Evaluation formula for `universalTangentFunctional`. -/
@[simp, grind =]
theorem universalTangentFunctional_apply (F : M → ℂ) (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    universalTangentFunctional E M F p X =
      ((1 - ‖F p‖ ^ 2 : ℝ) : ℂ)⁻¹ * mvfderiv 𝓘(ℂ, E) F p X := by rfl

/-- Norm of `universalTangentFunctional E M F p X` when `F p ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_universalTangentFunctional_apply {F : M → ℂ} {p : M}
    (hp : F p ∈ Metric.ball (0 : ℂ) 1) (X : TangentSpace 𝓘(ℂ, E) p) :
    ‖universalTangentFunctional E M F p X‖ = ‖mvfderiv 𝓘(ℂ, E) F p X‖ / (1 - ‖F p‖ ^ 2) := by
  have hpos := one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hp)
  rw [universalTangentFunctional_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, inv_mul_eq_div]

private lemma exists_eq_sSup_of_finite_nonempty {α : Type*} {s : Set α} (hs_fin : s.Finite)
    (hs_ne : s.Nonempty) (f : α → ℝ) : ∃ a₀ ∈ s, f a₀ = sSup {r : ℝ | ∃ a ∈ s, r = f a} ∧
      BddAbove {r : ℝ | ∃ a ∈ s, r = f a} := by
  have hS_eq : {r : ℝ | ∃ a ∈ s, r = f a} = f '' s := by ext r; simp [eq_comm]
  have hS_fin := hS_eq ▸ hs_fin.image f
  obtain ⟨_, hmT, hm⟩ := hS_fin.toFinset.exists_max_image id (by simpa [hS_eq] using hs_ne)
  obtain ⟨a₀, ha₀, rfl⟩ := hS_fin.mem_toFinset.mp hmT
  exact ⟨a₀, ha₀, (le_antisymm (csSup_le (hS_eq ▸ hs_ne.image f) fun y hy ↦
    hm y (hS_fin.mem_toFinset.mpr hy)) (le_csSup hS_fin.bddAbove ⟨a₀, ha₀, rfl⟩)).symm,
    hS_fin.bddAbove⟩

/-- On a Lempert manifold with a Carathéodory universal set `ℱ`, `kobayashiRoyden` equals the
supremum of `‖universalTangentFunctional E M F p X‖` over `F ∈ ℱ`. -/
theorem kobayashiRoyden_eq_sSup_universalTangentFunctional
    (hM : Complex.IsLempertManifold E M) {ℱ : Set (M → ℂ)}
    (hℱ : IsCaratheodoryUniversalSet E M ℱ) (p : M) (X : TangentSpace 𝓘(ℂ, E) p) :
    Complex.kobayashiRoyden E M p X =
      sSup {r : ℝ | ∃ F ∈ ℱ, r = ‖universalTangentFunctional E M F p X‖} := by
  rw [(Complex.isLempertManifold_iff.mp hM).2.2 p X, (isCaratheodoryUniversalSet_iff.mp hℱ).2.2]
  congr 1; ext r; constructor <;> rintro ⟨F, hF, rfl⟩ <;>
    exact ⟨F, hF, by rw [norm_universalTangentFunctional_apply ((hℱ.1 F hF).2 p)]⟩

/-- Slab intersection representation of `kobayashiIndicatrix E M p` for a finite nonempty
Carathéodory universal set `ℱ`. -/
theorem kobayashiIndicatrix_eq_iInter_universalTangentFunctional
    (hM : Complex.IsLempertManifold E M) {ℱ : Set (M → ℂ)}
    (hfin : ℱ.Finite) (hne : ℱ.Nonempty) (hℱ : IsCaratheodoryUniversalSet E M ℱ) (p : M) :
    Complex.kobayashiIndicatrix E M p =
      ⋂ F ∈ ℱ, {X : TangentSpace 𝓘(ℂ, E) p | ‖universalTangentFunctional E M F p X‖ < 1} := by
  ext X; obtain ⟨F₀, hF₀, hF₀_eq, hbdd⟩ := exists_eq_sSup_of_finite_nonempty hfin hne
    fun F ↦ ‖universalTangentFunctional E M F p X‖
  rw [Complex.mem_kobayashiIndicatrix_iff,
    kobayashiRoyden_eq_sSup_universalTangentFunctional hM hℱ p X, Set.mem_iInter₂]
  exact ⟨fun h F hF ↦ (le_csSup hbdd ⟨F, hF, rfl⟩).trans_lt h, fun hall ↦ hF₀_eq ▸ hall F₀ hF₀⟩

/-- Slab intersection representation of `closure (kobayashiIndicatrix E M p)` for a finite
nonempty Carathéodory universal set `ℱ`. -/
theorem closure_kobayashiIndicatrix_eq_iInter_universalTangentFunctional
    [IsManifold 𝓘(ℂ, E) 1 M] (hM : Complex.IsLempertManifold E M) {ℱ : Set (M → ℂ)}
    (hfin : ℱ.Finite) (hne : ℱ.Nonempty) (hℱ : IsCaratheodoryUniversalSet E M ℱ) (p : M) :
    closure (Complex.kobayashiIndicatrix E M p) =
      ⋂ F ∈ ℱ, {X : TangentSpace 𝓘(ℂ, E) p | ‖universalTangentFunctional E M F p X‖ ≤ 1} := by
  ext X; obtain ⟨_, _, _, hbdd⟩ := exists_eq_sSup_of_finite_nonempty hfin hne
    fun F ↦ ‖universalTangentFunctional E M F p X‖
  rw [Complex.closure_kobayashiIndicatrix hM p, Set.mem_ofPred_eq,
    kobayashiRoyden_eq_sSup_universalTangentFunctional hM hℱ p X, Set.mem_iInter₂]
  exact ⟨fun h F hF ↦ (le_csSup hbdd ⟨F, hF, rfl⟩).trans h, fun hall ↦ csSup_le
    (let ⟨F, hF⟩ := hne; ⟨_, F, hF, rfl⟩) (by rintro _ ⟨F, hF, rfl⟩; exact hall F hF)⟩

end CaratheodoryUniversalSets

/-! ### Power-series exclusion for `≤ 2` linear functionals -/

section TwoFunctionalExclusion

private lemma linearEquiv_pi_of_closure_eq_iInter_fin_two {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] (hdim : Module.finrank ℂ E = 2) (hM : Complex.IsLempertManifold E M)
    (p : M) {m : ℕ} (hm : m ≤ 2) (T : Fin m → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ))
    (heq : closure (Complex.kobayashiIndicatrix E M p) = ⋂ j : Fin m, {X | ‖T j X‖ ≤ 1}) :
    m = 2 ∧ Function.Bijective (LinearMap.pi T) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  let c := tangentSpaceCastModel 𝓘(ℂ, E) p
  have hbdd : Bornology.IsBounded (c '' closure (Complex.kobayashiIndicatrix E M p)) := by
    rw [show c '' closure (Complex.kobayashiIndicatrix E M p) =
        closure (c '' Complex.kobayashiIndicatrix E M p) from c.toHomeomorph.image_closure _]
    exact (Complex.isBounded_image_kobayashiIndicatrix hM p).1.closure
  have himg : c '' (⋂ j : Fin m, {X | ‖T j X‖ ≤ 1}) =
      ⋂ j : Fin m, {u : E | ‖((T j).comp c.symm.toLinearMap) u‖ ≤ 1} := by
    ext u; simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨X, hX, hXu⟩ j ↦ by simpa [← hXu] using hX j, fun h ↦ ⟨c.symm u, h, by simp⟩⟩
  rw [heq, himg, isBounded_iInter_norm_le_one_iff_iInf_ker_eq_bot] at hbdd
  have hinj : Function.Injective (LinearMap.pi T) := by
    have hinjE : Function.Injective (LinearMap.pi fun j ↦ (T j).comp c.symm.toLinearMap) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_pi]; exact hbdd
    exact (show LinearMap.pi T = (LinearMap.pi fun j ↦ (T j).comp c.symm.toLinearMap).comp
      c.toLinearMap from by ext X j; simp) ▸ hinjE.comp c.injective
  have hV_dim := c.toLinearEquiv.finrank_eq.trans hdim
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, E) p) := Module.finite_of_finrank_pos (by omega)
  have hle : 2 ≤ m := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [hV_dim, Module.finrank_fin_fun] at this
  exact ⟨by omega, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hV_dim, Module.finrank_fin_fun]; omega)).mp hinj⟩

private lemma norm_lt_one_of_kobayashiRoyden_lt_one {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    (hM : Complex.IsLempertManifold E M) {p : M} {X : TangentSpace 𝓘(ℂ, E) p}
    (f : TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)
    (hle : ∀ Y ∈ closure (Complex.kobayashiIndicatrix E M p), ‖f Y‖ ≤ 1)
    (hκ : Complex.kobayashiRoyden E M p X < 1) : ‖f X‖ < 1 := by
  let M₀ := max (Complex.kobayashiRoyden E M p X) (1 / 2)
  have hM₀_pos : 0 < M₀ := by positivity
  have hmem : ((M₀⁻¹ : ℝ) : ℂ) • X ∈ closure (Complex.kobayashiIndicatrix E M p) := by
    rw [Complex.closure_kobayashiIndicatrix hM p, Set.mem_ofPred_eq,
      Complex.kobayashiRoyden_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM₀_pos.le), inv_mul_le_iff₀ hM₀_pos, mul_one]
    exact le_max_left _ _
  have hnorm := hle _ hmem
  rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hM₀_pos.le), inv_mul_le_iff₀ hM₀_pos, mul_one] at hnorm
  exact hnorm.trans_lt (max_lt hκ (by norm_num))

private lemma kobayashiRoyden_eq_one_of_closure_eq_iInter_fin_two {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] (hM : Complex.IsLempertManifold E M) {p : M}
    {T : Fin 2 → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)}
    (heq : closure (Complex.kobayashiIndicatrix E M p) = ⋂ j : Fin 2, {X | ‖T j X‖ ≤ 1})
    {X : TangentSpace 𝓘(ℂ, E) p} (hmem : ∀ j : Fin 2, ‖T j X‖ ≤ 1)
    (hunit : ∃ j₀ : Fin 2, ‖T j₀ X‖ = 1) : Complex.kobayashiRoyden E M p X = 1 := by
  refine le_antisymm (by
    have hX := heq ▸ Set.mem_iInter.mpr hmem
    rwa [Complex.closure_kobayashiIndicatrix hM p] at hX) ?_
  by_contra hlt; push Not at hlt; obtain ⟨j₀, hj₀⟩ := hunit
  linarith [hj₀, norm_lt_one_of_kobayashiRoyden_lt_one hM (T j₀)
    (fun Y hY ↦ Set.mem_iInter.mp (heq ▸ hY) j₀) hlt]

private lemma norm_add_norm_le_one_of_forall_unit_norm_add_mul_le_one (a b : ℂ)
    (h : ∀ c : ℂ, ‖c‖ = 1 → ‖a + c * b‖ ≤ 1) : ‖a‖ + ‖b‖ ≤ 1 := by
  by_cases ha : a = 0; · simpa [ha] using h 1 norm_one
  by_cases hb : b = 0; · simpa [hb] using h 1 norm_one
  have ha' := norm_ne_zero_iff.mpr ha; have hb' := norm_ne_zero_iff.mpr hb
  let c : ℂ := (a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b)
  have hsum := h c (by simp [c, Complex.norm_real, ha', hb'])
  have hcb : c * b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
    dsimp only [c]; rw [Complex.ofReal_div]; field_simp [Complex.ofReal_ne_zero.mpr ha', hb]
  rw [hcb, show a + ((‖b‖ / ‖a‖ : ℝ) : ℂ) * a = ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) * a by
    push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hsum
  calc ‖a‖ + ‖b‖ = (1 + ‖b‖ / ‖a‖) * ‖a‖ := by field_simp [ha']
    _ ≤ 1 := hsum

private lemma exists_universal_functional_eq_smul_of_closure_eq_iInter_fin_two
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] (hM : Complex.IsLempertManifold E M)
    {ℱ : Set (M → ℂ)} (hfin : ℱ.Finite) (hne : ℱ.Nonempty)
    (hℱ : IsCaratheodoryUniversalSet E M ℱ) {p : M}
    {T : Fin 2 → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)} (hbij : Function.Bijective (LinearMap.pi T))
    (heq : closure (Complex.kobayashiIndicatrix E M p) = ⋂ j : Fin 2, {X | ‖T j X‖ ≤ 1}) :
    ∃ (e₀ e₁ : TangentSpace 𝓘(ℂ, E) p) (F₀ F₁ : M → ℂ) (u₀ u₁ : ℂ),
      (∀ j : Fin 2, T j e₀ = if j = 0 then 1 else 0) ∧
      (∀ j : Fin 2, T j e₁ = if j = 1 then 1 else 0) ∧ F₀ ∈ ℱ ∧ F₁ ∈ ℱ ∧
      ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ universalTangentFunctional E M F₀ p = u₀ • T 0 ∧
      universalTangentFunctional E M F₁ p = u₁ • T 1 := by
  let Φ : TangentSpace 𝓘(ℂ, E) p ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofBijective _ hbij
  let e₀ := Φ.symm ![1, 0]; let e₁ := Φ.symm ![0, 1]
  have he₀ : ∀ j : Fin 2, T j e₀ = if j = 0 then 1 else 0 := fun j ↦ by
    have h : T j e₀ = ![1, 0] j := congrFun (Φ.apply_symm_apply ![1, 0]) j
    fin_cases j <;> simpa using h
  have he₁ : ∀ j : Fin 2, T j e₁ = if j = 1 then 1 else 0 := fun j ↦ by
    have h : T j e₁ = ![0, 1] j := congrFun (Φ.apply_symm_apply ![0, 1]) j
    fin_cases j <;> simpa using h
  have hbasis : ∀ X, X = T 0 X • e₀ + T 1 X • e₁ := fun X ↦ Φ.injective <| by
    ext j; fin_cases j <;> simp [Φ, map_add, map_smul, he₀, he₁]
  have hcl_eq := closure_kobayashiIndicatrix_eq_iInter_universalTangentFunctional hM hfin hne hℱ p
  have hsum_le : ∀ F ∈ ℱ, ‖universalTangentFunctional E M F p e₀‖ +
      ‖universalTangentFunctional E M F p e₁‖ ≤ 1 := fun F hF ↦
    norm_add_norm_le_one_of_forall_unit_norm_add_mul_le_one _ _ fun c hc ↦ by
      have hmem : e₀ + c • e₁ ∈ ⋂ j : Fin 2, {X | ‖T j X‖ ≤ 1} := Set.mem_iInter.mpr fun j ↦ by
        change ‖T j (e₀ + c • e₁)‖ ≤ 1; fin_cases j <;> simp [he₀, he₁, hc]
      have hFmem : ‖universalTangentFunctional E M F p (e₀ + c • e₁)‖ ≤ 1 :=
        Set.mem_iInter₂.mp (hcl_eq ▸ heq.symm ▸ hmem) F hF
      simpa [map_add, map_smul] using hFmem
  have hex_max : ∀ X, Complex.kobayashiRoyden E M p X = 1 →
      ∃ F ∈ ℱ, ‖universalTangentFunctional E M F p X‖ = 1 := fun X hκ ↦
    let ⟨F, hF, hFeq, _⟩ := exists_eq_sSup_of_finite_nonempty hfin hne
      fun F ↦ ‖universalTangentFunctional E M F p X‖
    ⟨F, hF, hFeq.trans (kobayashiRoyden_eq_sSup_universalTangentFunctional hM hℱ p X ▸ hκ)⟩
  obtain ⟨F₀, hF₀, hF₀_norm⟩ := hex_max e₀ <| kobayashiRoyden_eq_one_of_closure_eq_iInter_fin_two
    hM heq (fun j ↦ by fin_cases j <;> simp [he₀]) ⟨0, by simp [he₀]⟩
  obtain ⟨F₁, hF₁, hF₁_norm⟩ := hex_max e₁ <| kobayashiRoyden_eq_one_of_closure_eq_iInter_fin_two
    hM heq (fun j ↦ by fin_cases j <;> simp [he₁]) ⟨1, by simp [he₁]⟩
  have h01 : universalTangentFunctional E M F₀ p e₁ = 0 :=
    norm_le_zero_iff.mp (by linarith [hsum_le F₀ hF₀, hF₀_norm])
  have h10 : universalTangentFunctional E M F₁ p e₀ = 0 :=
    norm_le_zero_iff.mp (by linarith [hsum_le F₁ hF₁, hF₁_norm])
  refine ⟨e₀, e₁, F₀, F₁, universalTangentFunctional E M F₀ p e₀,
    universalTangentFunctional E M F₁ p e₁, he₀, he₁, hF₀, hF₁, hF₀_norm, hF₁_norm, ?_, ?_⟩
  · ext X; conv_lhs => rw [hbasis X]
    simp [map_add, map_smul, LinearMap.smul_apply, h01, smul_eq_mul, mul_comm]
  · ext X; conv_lhs => rw [hbasis X]
    simp [map_add, map_smul, LinearMap.smul_apply, h10, smul_eq_mul, mul_comm]

private lemma one_sub_conj_mul_self (a : ℂ) :
    1 - starRingEnd ℂ a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj']; push_cast; rfl

private lemma mvfderiv_pi_apply {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] {G : M → ι → ℂ} {q : M}
    (hG : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G q) (X : TangentSpace 𝓘(ℂ, E) q) (k : ι) :
    mvfderiv 𝓘(ℂ, E) G q X k = mvfderiv 𝓘(ℂ, E) (fun x ↦ G x k) q X := by
  let P := ContinuousLinearMap.proj (R := ℂ) (ι := ι) (φ := fun _ ↦ ℂ) k
  have h := mvfderiv_comp_apply q P.differentiableAt.mdifferentiableAt hG X
  rw [mvfderiv_eq_fderiv, P.fderiv] at h; exact h.symm

private lemma norm_pair_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(![u, v] : Fin 2 → ℂ)‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    fin_cases k <;> simp [hu, hv]) (by simpa [hu] using norm_le_pi_norm ![u, v] 0)

private noncomputable def moebiusNorm (a u w : ℂ) : ℂ :=
  u⁻¹ * ((w - a) / (1 - starRingEnd ℂ a * w))

private lemma moebiusNorm_mem_ball {a u w : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : moebiusNorm a u w ∈ Metric.ball (0 : ℂ) 1 := by
  rw [moebiusNorm, mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul,
    ← mem_ball_zero_iff]
  exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hw

private lemma moebiusNorm_mdiff {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {F : M → ℂ} (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F)
    (hmaps : ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) (p : M) (u : ℂ) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun z ↦ moebiusNorm (F p) u (F z)) := fun z ↦
  (mdifferentiableAt_const (c := u⁻¹)).mul
    (((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps p))).differentiableAt
      (isOpen_ball.mem_nhds (hmaps z))).mdifferentiableAt.comp z (hF z))

private lemma moebiusNorm_hyperbolicDist {a u z w : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (moebiusNorm a u z) (moebiusNorm a u w) =
      TauCeti.hyperbolicDist z w := by
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def, moebiusNorm, moebiusNorm,
    TauCeti.pseudoHyperbolicExpr_const_mul (by simp [hu]),
    TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one ha hz hw]

private lemma mvfderiv_moebiusNorm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {F : M → ℂ} (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F)
    (hmaps : ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) {p q : M} (u : ℂ)
    (X : TangentSpace 𝓘(ℂ, E) q) : mvfderiv 𝓘(ℂ, E) (fun z ↦ moebiusNorm (F p) u (F z)) q X =
      (u⁻¹ * ((1 - starRingEnd ℂ (F p) * F p) / (1 - starRingEnd ℂ (F p) * F q) ^ 2)) *
        mvfderiv 𝓘(ℂ, E) F q X := by
  have hd := (TauCeti.hasDerivAt_unitDiscMoebiusFormula (F p) (F q)
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps q)).le (mem_ball_zero_iff.mp (hmaps p)))).const_mul u⁻¹
  have hch := mvfderiv_comp_apply q hd.differentiableAt.mdifferentiableAt (hF q) X
  change mvfderiv 𝓘(ℂ, E) ((fun y ↦ u⁻¹ * ((y - F p) / (1 - starRingEnd ℂ (F p) * y))) ∘ F)
    q X = _
  rw [hch, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]; rfl

private lemma norm_mvfderiv_moebiusNorm_div {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] {F : M → ℂ}
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F) (hmaps : ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1)
    {p q : M} {u : ℂ} (hu : ‖u‖ = 1) (X : TangentSpace 𝓘(ℂ, E) q) :
    ‖mvfderiv 𝓘(ℂ, E) (fun z ↦ moebiusNorm (F p) u (F z)) q X‖ /
      (1 - ‖moebiusNorm (F p) u (F q)‖ ^ 2) = ‖mvfderiv 𝓘(ℂ, E) F q X‖ / (1 - ‖F q‖ ^ 2) := by
  have ha := mem_ball_zero_iff.mp (hmaps p); have hw := mem_ball_zero_iff.mp (hmaps q)
  have ha_pos := one_sub_sq_norm_pos_of_norm_lt_one ha
  have hw_pos := one_sub_sq_norm_pos_of_norm_lt_one hw
  have hden := norm_ne_zero_iff.mpr
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le ha)
  rw [mvfderiv_moebiusNorm hF hmaps u X, norm_mul, norm_mul, norm_inv, hu, inv_one, one_mul,
    norm_div, norm_pow, one_sub_conj_mul_self, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le,
    show ‖moebiusNorm (F p) u (F q)‖ = TauCeti.pseudoHyperbolicExpr (F q) (F p) by
      rw [moebiusNorm, norm_mul, norm_inv, hu, inv_one, one_mul,
        TauCeti.pseudoHyperbolicExpr_def],
    Complex.one_sub_pseudoHyperbolicExpr_sq (hmaps p) (hmaps q)]
  field_simp [ha_pos.ne', hw_pos.ne', hden]

private lemma exists_holomorphic_factor_of_unit_pair {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] (hdim : Module.finrank ℂ E = 2)
    (hM : Complex.IsLempertManifold E M) {p : M}
    {T : Fin 2 → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)} (hbij : Function.Bijective (LinearMap.pi T))
    (heq : closure (Complex.kobayashiIndicatrix E M p) = ⋂ j : Fin 2, {X | ‖T j X‖ ≤ 1})
    {e₀ e₁ : TangentSpace 𝓘(ℂ, E) p} (he₀ : ∀ j : Fin 2, T j e₀ = if j = 0 then 1 else 0)
    (he₁ : ∀ j : Fin 2, T j e₁ = if j = 1 then 1 else 0) {F₀ F₁ : M → ℂ} {u₀ u₁ : ℂ}
    (hF₀_spec : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₀ ∧ ∀ z : M, F₀ z ∈ Metric.ball (0 : ℂ) 1)
    (hF₁_spec : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₁ ∧ ∀ z : M, F₁ z ∈ Metric.ball (0 : ℂ) 1)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hL₀ : universalTangentFunctional E M F₀ p = u₀ • T 0)
    (hL₁ : universalTangentFunctional E M F₁ p = u₁ • T 1) :
    ∃ G : M → Fin 2 → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin 2 → ℂ) G ∧
      (∀ z : M, G z ∈ Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      (∀ z : M, G z 0 = moebiusNorm (F₀ p) u₀ (F₀ z)) ∧
      (∀ z : M, G z 1 = moebiusNorm (F₁ p) u₁ (F₁ z)) ∧
      ∀ F : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F → (∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) →
        ∃ f_ext : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ f_ext (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
          MapsTo f_ext (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
          F = f_ext ∘ G := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : IsManifold 𝓘(ℂ, E) ω M := IsManifold.of_ne_zero (n := ω) one_ne_zero ‹_›
  let G : M → Fin 2 → ℂ := fun z ↦ ![moebiusNorm (F₀ p) u₀ (F₀ z), moebiusNorm (F₁ p) u₁ (F₁ z)]
  have hG_md : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin 2 → ℂ) G := fun z ↦
    mdifferentiableAt_pi_space.mpr fun k ↦ by
      fin_cases k <;> [exact moebiusNorm_mdiff hF₀_spec.1 hF₀_spec.2 p u₀ z;
        exact moebiusNorm_mdiff hF₁_spec.1 hF₁_spec.2 p u₁ z]
  have hG_ball : ∀ z : M, G z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := fun z ↦
    (mem_ball_zero_iff.trans (pi_norm_lt_iff zero_lt_one)).mpr fun k ↦ mem_ball_zero_iff.mp <| by
      fin_cases k
      · exact moebiusNorm_mem_ball (mem_ball_zero_iff.mp (hF₀_spec.2 p)) hu₀ (hF₀_spec.2 z)
      · exact moebiusNorm_mem_ball (mem_ball_zero_iff.mp (hF₁_spec.2 p)) hu₁ (hF₁_spec.2 z)
  have hGp : G p = 0 := by ext k; fin_cases k <;> simp [G, moebiusNorm]
  have hcomp_deriv : ∀ {F : M → ℂ} {u : ℂ} {t : TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ},
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F → (∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) → ‖u‖ = 1 →
      universalTangentFunctional E M F p = u • t →
      ∀ X, mvfderiv 𝓘(ℂ, E) (fun z ↦ moebiusNorm (F p) u (F z)) p X = t X :=
    fun {F u t} hF hmaps hu ht X ↦ by
      have ha := mem_ball_zero_iff.mp (hmaps p)
      have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
      have hL : ((1 - ‖F p‖ ^ 2 : ℝ) : ℂ)⁻¹ * mvfderiv 𝓘(ℂ, E) F p X = u * t X :=
        congrFun (congrArg DFunLike.coe ht) X
      rw [mvfderiv_moebiusNorm hF hmaps u X, sq, div_mul_cancel_left₀ hden, one_sub_conj_mul_self,
        mul_assoc, hL, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)),
        one_mul]
  have hG_deriv : ∀ (k : Fin 2) (X : TangentSpace 𝓘(ℂ, E) p),
      mvfderiv 𝓘(ℂ, E) (fun z ↦ G z k) p X = T k X := fun k X ↦ by
    fin_cases k <;> [exact hcomp_deriv hF₀_spec.1 hF₀_spec.2 hu₀ hL₀ X;
      exact hcomp_deriv hF₁_spec.1 hF₁_spec.2 hu₁ hL₁ X]
  let e := chartAt E p; let x₀ := e p; let g : E → Fin 2 → ℂ := G ∘ e.symm
  have hg_ana : AnalyticAt ℂ g x₀ := by simpa [g, e, x₀, extChartAt] using
    (TauCeti.contMDiffAt_omega_iff_analyticAt (I := 𝓘(ℂ, E)) (x := p)).mp (hG_md.contMDiff p)
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, E) p) := Module.finite_of_finrank_pos
    (by rw [(tangentSpaceCastModel 𝓘(ℂ, E) p).toLinearEquiv.finrank_eq.trans hdim]; norm_num)
  let L_equiv : E ≃L[ℂ] (Fin 2 → ℂ) := (tangentSpaceCastModel 𝓘(ℂ, E) p).symm.trans
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have hfderiv_g : fderiv ℂ g x₀ = (L_equiv : E →L[ℂ] (Fin 2 → ℂ)) := by
    rw [show fderiv ℂ g x₀ = mvfderiv 𝓘(ℂ, E) G p from TauCeti.fderiv_comp_chartAt_symm]
    ext u k; exact (mvfderiv_pi_apply (hG_md p) _ k).trans (hG_deriv k _)
  have hgx₀ : g x₀ = 0 := by dsimp [g, x₀]; rw [e.left_inv (mem_chart_source E p)]; exact hGp
  have hg_strict : HasStrictFDerivAt g (L_equiv : E →L[ℂ] (Fin 2 → ℂ)) x₀ :=
    hfderiv_g ▸ hg_ana.hasStrictFDerivAt
  let h_loc := hg_strict.localInverse g L_equiv x₀; let H := e.symm ∘ h_loc
  have hh0 : h_loc 0 = x₀ := by simpa [hgx₀] using hg_strict.localInverse_apply_image
  have hH0 : H 0 = p := by dsimp [H]; rw [hh0]; exact e.left_inv (mem_chart_source E p)
  have hh_ana : AnalyticAt ℂ h_loc 0 := hgx₀ ▸ hg_strict.analyticAt_localInverse hg_ana
  have hHG : ∀ᶠ z in 𝓝 p, H (G z) = z := by
    filter_upwards [e.open_source.mem_nhds (mem_chart_source E p),
      (e.continuousAt (mem_chart_source E p)).eventually hg_strict.eventually_left_inverse]
      with z hzs hzl
    simpa [H, h_loc, g, e.left_inv hzs] using congrArg e.symm hzl
  refine ⟨G, hG_md, hG_ball, fun _ ↦ rfl, fun _ ↦ rfl, fun F hF_md hF_ball ↦ ?_⟩
  obtain ⟨p_ser, r, hser⟩ := ((TauCeti.contMDiffAt_omega_iff_analyticAt (I := 𝓘(ℂ, E))
    (x := p)).mp (hF_md.contMDiff p)).comp_of_eq hh_ana hh0
  have hFH_eq : (F ∘ ↑(extChartAt 𝓘(ℂ, E) p).symm) ∘ h_loc = F ∘ H := rfl
  have hFγ_diff : ∀ {γ}, γ ∈ Complex.holomorphicDiscs E M →
      DifferentiableOn ℂ (F ∘ γ) (Metric.ball (0 : ℂ) 1) := fun {γ} hγ ζ hζ ↦
    (mdifferentiableAt_iff_differentiableAt.mp ((hF_md (γ ζ)).comp ζ
      ((Complex.mem_holomorphicDiscs_iff.mp hγ).mdifferentiableAt
        (isOpen_ball.mem_nhds hζ)))).differentiableWithinAt
  have hdiag_disc : ∀ {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 → ∃ γ ∈ Complex.holomorphicDiscs E M,
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, G (γ ζ) = ζ • ![u, v]) ∧
      ∀ᶠ ζ in 𝓝 (0 : ℂ), (F ∘ H) (ζ • ![u, v]) = F (γ ζ) := fun {u v} hu hv ↦ by
    let X : TangentSpace 𝓘(ℂ, E) p := u • e₀ + v • e₁
    have hTX : ∀ j : Fin 2, T j X = ![u, v] j := fun j ↦ by
      fin_cases j <;> simp [X, map_add, map_smul, he₀, he₁]
    have hκ := kobayashiRoyden_eq_one_of_closure_eq_iInter_fin_two hM heq (X := X)
      (fun j ↦ by fin_cases j <;> simp [hTX, hu, hv]) ⟨0, by simp [hTX, hu]⟩
    obtain ⟨γ, hγ_disc, hγ0, hγ_deriv⟩ :=
      Complex.exists_kobayashiRoyden_extremal_disc hM (p := p) (X := X) hκ
    have hγ_md := Complex.mem_holomorphicDiscs_iff.mp hγ_disc
    have hGγ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G (γ ζ) = ζ • ![u, v] := fun ζ hζ ↦ by
      ext k; let gk : ℂ → ℂ := fun z ↦ G (γ z) k
      have hgk_diff : DifferentiableOn ℂ gk (Metric.ball (0 : ℂ) 1) := fun z hz ↦
        (mdifferentiableAt_iff_differentiableAt.mp (((mdifferentiableAt_pi_space.mp (hG_md (γ z)))
          k).comp z (hγ_md.mdifferentiableAt (isOpen_ball.mem_nhds hz)))).differentiableWithinAt
      have hgk0 : gk 0 = 0 := by dsimp [gk]; rw [hγ0, hGp]; rfl
      have hgk_maps : MapsTo gk (Metric.ball (0 : ℂ) 1) (Metric.closedBall (gk 0) 1) :=
        fun z _ ↦ hgk0.symm ▸ ball_subset_closedBall (mem_ball_zero_iff.mpr
          ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (hG_ball (γ z))) k))
      have hderiv0 : deriv gk 0 = ![u, v] k := by
        let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm 1
        have h1 := mvfderiv_comp_apply 0 ((mdifferentiableAt_pi_space.mp (hG_md (γ 0))) k)
          (hγ_md.mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))) v₀
        have h2 : mvfderiv 𝓘(ℂ, ℂ) gk 0 v₀ = deriv gk 0 := by simp [mvfderiv_eq_fderiv, v₀]
        have h3 : ∀ (q : M) (hq : q = p) (w : TangentSpace 𝓘(ℂ, E) q), (hq ▸ w) = X →
            mvfderiv 𝓘(ℂ, E) (fun z ↦ G z k) q w = T k X := by
          rintro _ rfl _ rfl; exact hG_deriv k X
        rw [← h2]; change mvfderiv 𝓘(ℂ, ℂ) ((fun z ↦ G z k) ∘ γ) 0 v₀ = _
        rw [h1, ← Complex.holomorphicDiscDeriv_def]
        exact (h3 (γ 0) hγ0 (Complex.holomorphicDiscDeriv E M γ) hγ_deriv).trans (hTX k)
      have hdslope_eq : ‖dslope gk 0 0‖ = 1 / 1 := by
        rw [dslope_same, hderiv0, div_one]; fin_cases k <;> [exact hu; exact hv]
      simpa [gk, hgk0, dslope_same, hderiv0, smul_eq_mul] using
        Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hgk_diff hgk_maps
          (mem_ball_self zero_lt_one) hdslope_eq hζ
    have hev_HG : ∀ᶠ ζ in 𝓝 (0 : ℂ), H (G (γ ζ)) = γ ζ :=
      ((Complex.continuousOn_of_mem_holomorphicDiscs hγ_disc).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).eventually (by rwa [hγ0])
    refine ⟨γ, hγ_disc, hGγ, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hev_HG] with ζ hζ hHGζ
    change F (H (ζ • ![u, v])) = F (γ ζ); rw [← hGγ ζ hζ, hHGζ]
  have hp_diag : ∀ (m : ℕ) {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 →
      ‖p_ser m (fun _ ↦ ![u, v])‖ ≤ 1 := fun m {u v} hu hv ↦ by
    obtain ⟨γ, hγ_disc, _, hev_eq⟩ := hdiag_disc hu hv; let w₀ : Fin 2 → ℂ := ![u, v]
    have hw₀ := norm_pair_eq_one hu hv
    have hiter_le : ‖iteratedDeriv m (F ∘ γ) 0‖ ≤ m.factorial := by
      have ht : Tendsto (fun R : ℝ ↦ (m.factorial : ℝ) / R ^ m) (𝓝[<] 1)
          (𝓝 (m.factorial : ℝ)) := by
        simpa [Pi.div_def] using (tendsto_const_nhds (x := (m.factorial : ℝ))).div
          ((continuousWithinAt_id (s := Set.Iio (1 : ℝ)) (x := 1)).tendsto.pow m) (by simp)
      refine ge_of_tendsto ht ?_; filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R ⟨hR0, hR1⟩
      have hdc : DiffContOnCl ℂ (F ∘ γ) (Metric.ball 0 R) :=
        ⟨(hFγ_diff hγ_disc).mono (ball_subset_ball hR1.le), (hFγ_diff hγ_disc).continuousOn.mono
          (by simpa [closure_ball (0 : ℂ) hR0.ne'] using closedBall_subset_ball hR1)⟩
      simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR0 hdc
        fun z _ ↦ (mem_ball_zero_iff.mp (hF_ball (γ z))).le
    have hφ_fps : HasFPowerSeriesAt (fun ζ : ℂ ↦ (F ∘ H) (ζ • w₀))
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ p_ser n fun _ ↦ w₀) 0 := by
      rw [hasFPowerSeriesAt_iff]
      obtain ⟨δ, _, hδr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hser.r_pos
      have hw₀_e : ‖w₀‖ₑ = 1 := by rw [← ofReal_norm, hw₀, ENNReal.ofReal_one]
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (ENNReal.ofReal_pos.mp hδr.1))] with
        ζ hζ
      have hζ_eb : ζ • w₀ ∈ Metric.eball (0 : Fin 2 → ℂ) r := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_smul, hw₀_e, mul_one, ← ofReal_norm]
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr
          (mem_ball_zero_iff.mp hζ)).trans hδr.2
      have hsum := hser.hasSum hζ_eb; rw [hFH_eq, zero_add] at hsum; rw [zero_add]
      convert hsum using 1; ext n
      simp [FormalMultilinearSeries.coeff_ofScalars, ContinuousMultilinearMap.map_smul_univ]
    have hFγ_fps := ((hFγ_diff hγ_disc).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasFPowerSeriesAt
    have hcoeff := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
      (hφ_fps.eq_formalMultilinearSeries_of_eventually hFγ_fps hev_eq)) m
    change p_ser m (fun _ ↦ w₀) = iteratedDeriv m (F ∘ γ) 0 / m.factorial at hcoeff
    rw [hcoeff, norm_div, Complex.norm_natCast]; exact div_le_one_of_le₀ hiter_le (by positivity)
  have hdiff_cmm : ∀ n : ℕ, Differentiable ℂ (fun z : Fin 2 → ℂ ↦ p_ser n (fun _ ↦ z)) :=
    fun n z ↦ (HasFDerivAt.multilinear_comp (p_ser n) fun _ ↦ hasFDerivAt_id z).differentiableAt
  have hp_norm_le_pow : ∀ (m : ℕ) (w : Fin 2 → ℂ), ‖p_ser m (fun _ ↦ w)‖ ≤ ‖w‖ ^ m := by
    have hmax_unit : ∀ (ψ : ℂ → ℂ), Differentiable ℂ ψ →
        (∀ z : ℂ, ‖z‖ = 1 → ‖ψ z‖ ≤ 1) → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖ψ z‖ ≤ 1 := fun ψ hψ hfr z hz ↦
      Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := 1))
        hψ.diffContOnCl (fun v hv ↦ hfr v (by simpa [frontier_ball (0 : ℂ) one_ne_zero] using hv))
        (by simpa [closure_ball (0 : ℂ) one_ne_zero] using hz)
    have hp_unit : ∀ (m : ℕ) (w : Fin 2 → ℂ), ‖w‖ ≤ 1 → ‖p_ser m (fun _ ↦ w)‖ ≤ 1 := fun m w hw ↦
      have h1 : ∀ u : ℂ, ‖u‖ = 1 → ∀ z₂ : ℂ, ‖z₂‖ ≤ 1 → ‖p_ser m (fun _ ↦ ![u, z₂])‖ ≤ 1 :=
        fun u hu z₂ hz₂ ↦ hmax_unit _ ((hdiff_cmm m).comp (differentiable_pi.mpr fun k ↦ by
          fin_cases k <;> simp)) (fun v hv ↦ hp_diag m hu hv) z₂ hz₂
      have hwc := (pi_norm_le_iff_of_nonneg zero_le_one).mp hw
      (show w = ![w 0, w 1] from by ext k; fin_cases k <;> rfl) ▸ hmax_unit _
        ((hdiff_cmm m).comp (differentiable_pi.mpr fun k ↦ by fin_cases k <;> simp))
        (fun u hu ↦ h1 u hu (w 1) (hwc 1)) (w 0) (hwc 0)
    intro m w; by_cases hw0 : w = 0
    · subst hw0; rcases m with _ | m
      · simpa using hp_unit 0 0 (by simp)
      · simpa using congrArg norm ((p_ser (m + 1)).map_smul_univ (fun _ ↦ (0 : ℂ)) (fun _ ↦ 0))
    · have hw_pos := norm_pos_iff.mpr hw0; let c : ℂ := (‖w‖ : ℂ); let w₁ := c⁻¹ • w
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      have hw₁ : ‖w₁‖ ≤ 1 := by
        rw [norm_smul, norm_inv, show ‖c‖ = ‖w‖ by simp [c], inv_mul_cancel₀ hw_pos.ne']
      have h1 : p_ser m (fun _ ↦ w) = c ^ m • p_ser m (fun _ ↦ w₁) := by
        rw [show w = c • w₁ from by simp [w₁, smul_smul, mul_inv_cancel₀ hc]]
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (p_ser m).map_smul_univ (fun _ ↦ c) (fun _ ↦ w₁)
      rw [h1, smul_eq_mul, norm_mul, norm_pow, show ‖c‖ = ‖w‖ by simp [c]]
      exact mul_le_of_le_one_right (pow_nonneg hw_pos.le m) (hp_unit m w₁ hw₁)
  let f_ext : (Fin 2 → ℂ) → ℂ := fun w ↦ ∑' m : ℕ, p_ser m (fun _ ↦ w)
  have hf_ext_diff : DifferentiableOn ℂ f_ext (Metric.ball (0 : Fin 2 → ℂ) 1) := fun w hw ↦ by
    let R := (‖w‖ + 1) / 2; have hR0 : 0 ≤ R := by positivity
    have hwR : ‖w‖ < R := by dsimp [R]; linarith [mem_ball_zero_iff.mp hw]
    have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hw]
    have hunif := tendstoUniformlyOn_tsum_nat (f := fun m y ↦ p_ser m (fun _ ↦ y))
      (summable_geometric_of_lt_one hR0 hR1) fun m y hy ↦ (hp_norm_le_pow m y).trans
        (pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le m)
    exact ((TendstoUniformlyOn.differentiableOn hunif (Eventually.of_forall fun N ↦
      (Differentiable.fun_sum fun m _ ↦ hdiff_cmm m).differentiableOn) isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hwR))).differentiableWithinAt
  have hf_ext_eq_loc : ∀ᶠ w in 𝓝 (0 : Fin 2 → ℂ), f_ext w = (F ∘ H) w := by
    filter_upwards [Metric.eball_mem_nhds (0 : Fin 2 → ℂ) hser.r_pos] with w hw
    have hsum := hser.hasSum hw; rw [hFH_eq, zero_add] at hsum; exact hsum.tsum_eq
  have hf_ext_diag : ∀ {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 →
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖f_ext (ζ • ![u, v])‖ < 1 := fun {u v} hu hv ζ hζ ↦ by
    obtain ⟨γ, hγ_disc, _, hev_eq⟩ := hdiag_disc hu hv; have huv := norm_pair_eq_one hu hv
    have h1_diff : DifferentiableOn ℂ (fun z : ℂ ↦ f_ext (z • ![u, v]))
        (Metric.ball (0 : ℂ) 1) := fun z hz ↦ ((hf_ext_diff.differentiableAt (isOpen_ball.mem_nhds
      (by rw [mem_ball_zero_iff, norm_smul, huv, mul_one]; exact mem_ball_zero_iff.mp hz))).comp z
      ((differentiable_id : Differentiable ℂ fun z : ℂ ↦ z).smul_const
        ![u, v]).differentiableAt).differentiableWithinAt
    have hcont : ContinuousAt (fun z : ℂ ↦ z • ![u, v]) 0 :=
      ((continuous_id : Continuous fun z : ℂ ↦ z).smul continuous_const).continuousAt
    have hcont' : Tendsto (fun z : ℂ ↦ z • ![u, v]) (𝓝 (0 : ℂ)) (𝓝 (0 : Fin 2 → ℂ)) := by
      simpa using hcont.tendsto
    have hev1 : (fun z : ℂ ↦ f_ext (z • ![u, v])) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (F ∘ H) (z • ![u, v]) := Filter.Tendsto.eventually hcont' hf_ext_eq_loc
    have hpt := (h1_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((hFγ_diff hγ_disc).analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self zero_lt_one) (hev1.trans hev_eq) hζ
    dsimp only at hpt; rw [hpt]; exact mem_ball_zero_iff.mp (hF_ball (γ ζ))
  have hf_ext_ball : MapsTo f_ext (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    have haxis : ∀ {ϕ : ℂ → Fin 2 → ℂ}, Differentiable ℂ ϕ →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ϕ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1) →
        ∀ {r : ℝ}, 0 < r → r < 1 → (∀ z₀ : ℂ, ‖z₀‖ = r → ‖f_ext (ϕ z₀)‖ < 1) →
        ∀ z : ℂ, ‖z‖ ≤ r → ‖f_ext (ϕ z)‖ < 1 := fun {ϕ} hϕ hball {r} hr0 hr1 hfr z hz ↦ by
      have hdiff : DifferentiableOn ℂ (f_ext ∘ ϕ) (Metric.ball (0 : ℂ) 1) := fun w hw ↦
        ((hf_ext_diff.differentiableAt (isOpen_ball.mem_nhds (hball w hw))).comp w
          (hϕ w)).differentiableWithinAt
      obtain ⟨z₀, hz₀_fr, hz₀_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
        ⟨0, mem_ball_self hr0⟩ ⟨hdiff.mono (ball_subset_ball hr1.le), hdiff.continuousOn.mono
          (by simpa [closure_ball (0 : ℂ) hr0.ne'] using closedBall_subset_ball hr1)⟩
      exact (hz₀_max (by simpa [closure_ball (0 : ℂ) hr0.ne'] using hz)).trans_lt
        (hfr z₀ (by simpa [frontier_ball (0 : ℂ) hr0.ne'] using hz₀_fr))
    have hmem2 : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ![a, b] ∈ Metric.ball (0 : Fin 2 → ℂ) 1 :=
      fun a b ha hb ↦ (mem_ball_zero_iff.trans (pi_norm_lt_iff zero_lt_one)).mpr fun k ↦ by
        fin_cases k <;> assumption
    intro w hw; rw [mem_ball_zero_iff] at hw ⊢
    have hcomp := (pi_norm_lt_iff zero_lt_one).mp hw; let z₁ := w 0; let z₂ := w 1
    rw [show w = ![z₁, z₂] from by ext k; fin_cases k <;> rfl]
    by_cases hz0 : z₁ = 0 ∧ z₂ = 0
    · have h0 : (![0, 0] : Fin 2 → ℂ) = 0 := by ext k; fin_cases k <;> rfl
      simpa [hz0.1, hz0.2, h0, hf_ext_eq_loc.self_of_nhds, hH0] using
        mem_ball_zero_iff.mp (hF_ball p)
    · rcases le_total ‖z₁‖ ‖z₂‖ with h12 | h21
      · have hz₂ : z₂ ≠ 0 := fun h ↦ hz0 ⟨norm_le_zero_iff.mp (by simpa [h] using h12), h⟩
        refine haxis (ϕ := fun z ↦ ![z, z₂]) (differentiable_pi.mpr fun k ↦ by
          fin_cases k <;> simp) (fun z hz ↦ hmem2 z z₂ (mem_ball_zero_iff.mp hz) (hcomp 1))
          (norm_pos_iff.mpr hz₂) (hcomp 1) (fun z₀ hz₀ ↦ ?_) z₁ h12
        rw [show ![z₀, z₂] = z₂ • ![z₀ / z₂, 1] from by
          ext k; fin_cases k <;> simp [mul_div_cancel₀ _ hz₂]]
        exact hf_ext_diag (by rw [norm_div, hz₀, div_self (norm_ne_zero_iff.mpr hz₂)]) norm_one
          z₂ (mem_ball_zero_iff.mpr (hcomp 1))
      · have hz₁ : z₁ ≠ 0 := fun h ↦ hz0 ⟨h, norm_le_zero_iff.mp (by simpa [h] using h21)⟩
        refine haxis (ϕ := fun z ↦ ![z₁, z]) (differentiable_pi.mpr fun k ↦ by
          fin_cases k <;> simp) (fun z hz ↦ hmem2 z₁ z (hcomp 0) (mem_ball_zero_iff.mp hz))
          (norm_pos_iff.mpr hz₁) (hcomp 0) (fun z₀ hz₀ ↦ ?_) z₂ h21
        rw [show ![z₁, z₀] = z₁ • ![1, z₀ / z₁] from by
          ext k; fin_cases k <;> simp [mul_div_cancel₀ _ hz₁]]
        exact hf_ext_diag norm_one (by rw [norm_div, hz₀, div_self (norm_ne_zero_iff.mpr hz₁)])
          z₁ (mem_ball_zero_iff.mpr (hcomp 0))
  have hF_eq : F = f_ext ∘ G := by
    have hfG_md : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f_ext ∘ G) := fun z ↦
      ((hf_ext_diff.differentiableAt (isOpen_ball.mem_nhds (hG_ball z))).mdifferentiableAt).comp
        z (hG_md z)
    have hev_fg := (hG_md p).continuousAt.eventually (by simpa [hGp] using hf_ext_eq_loc)
    exact ContMDiff.eq_of_eventuallyEq hF_md.contMDiff hfG_md.contMDiff <| by
      filter_upwards [hev_fg, hHG] with z hfz hHGz; change F z = f_ext (G z); rw [hfz, hHGz]
  exact ⟨f_ext, hf_ext_diff, hf_ext_ball, hF_eq⟩

private lemma isCaratheodoryUniversalSet_pair_of_factors {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] {p : M}
    {F₀ F₁ : M → ℂ} {u₀ u₁ : ℂ}
    (hF₀_spec : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₀ ∧ ∀ z : M, F₀ z ∈ Metric.ball (0 : ℂ) 1)
    (hF₁_spec : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₁ ∧ ∀ z : M, F₁ z ∈ Metric.ball (0 : ℂ) 1)
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) {G : M → Fin 2 → ℂ}
    (hG_md : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin 2 → ℂ) G)
    (hG_ball : ∀ z : M, G z ∈ Metric.ball (0 : Fin 2 → ℂ) 1)
    (hG0 : ∀ z : M, G z 0 = moebiusNorm (F₀ p) u₀ (F₀ z))
    (hG1 : ∀ z : M, G z 1 = moebiusNorm (F₁ p) u₁ (F₁ z))
    (hfactor : ∀ F : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F →
      (∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1) → ∃ f_ext : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ
        f_ext (Metric.ball (0 : Fin 2 → ℂ) 1) ∧ MapsTo f_ext (Metric.ball (0 : Fin 2 → ℂ) 1)
          (Metric.ball (0 : ℂ) 1) ∧ F = f_ext ∘ G) :
    IsCaratheodoryUniversalSet E M ({F₀, F₁} : Set (M → ℂ)) := by
  let toProd : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) 0).prod (ContinuousLinearMap.proj (R := ℂ) 1)
  let fromProd : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
  have hfp_tp : ∀ w : Fin 2 → ℂ, fromProd (toProd w) = w := fun w ↦ by ext k; fin_cases k <;> rfl
  let Gprod : M → Complex.bidiscOpens := fun z ↦ ⟨toProd (G z), Complex.mem_bidiscOpens_iff.mpr <|
    let hc := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (hG_ball z)); ⟨hc 0, hc 1⟩⟩
  have hGprod_md : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) Gprod := fun z ↦
    TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.mp
      (toProd.differentiableAt.mdifferentiableAt.comp z (hG_md z))
  have hfrom_ball : ∀ y : Complex.bidiscOpens, fromProd y.1 ∈ Metric.ball (0 : Fin 2 → ℂ) 1 :=
    fun y ↦ (mem_ball_zero_iff.trans (pi_norm_lt_iff zero_lt_one)).mpr fun k ↦ by
      have hy := Complex.mem_bidiscOpens_iff.mp y.2; fin_cases k <;> [exact hy.1; exact hy.2]
  have hpair_mem : ∀ F ∈ ({F₀, F₁} : Set (M → ℂ)), MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧
      ∀ z : M, F z ∈ Metric.ball (0 : ℂ) 1 := by rintro F (rfl | rfl) <;> assumption
  have hpull : ∀ f_ext : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ f_ext (Metric.ball (0 : Fin 2 → ℂ) 1) →
      MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (fun y : Complex.bidiscOpens ↦ f_ext (fromProd y.1)) :=
    fun f_ext hf_diff y ↦ TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mpr
      (((hf_diff.differentiableAt (isOpen_ball.mem_nhds (hfrom_ball y))).comp y.1
        fromProd.differentiableAt).mdifferentiableAt)
  refine ⟨hpair_mem, fun z w ↦ le_antisymm ?_ ?_, fun q X ↦ le_antisymm ?_ ?_⟩
  · refine Complex.caratheodoryPoincareDist_le z w fun F hF_md hF_ball ↦ ?_
    obtain ⟨f_ext, hf_diff, hf_maps, rfl⟩ := hfactor F hF_md hF_ball
    have hle := Complex.le_caratheodoryPoincareDist (Gprod z) (Gprod w)
      (hpull f_ext hf_diff) (fun y ↦ hf_maps (hfrom_ball y))
    rw [congrArg f_ext (hfp_tp (G z)), congrArg f_ext (hfp_tp (G w)),
      (Complex.invariantDists_bidiscOpens (Gprod z) (Gprod w)).1] at hle
    refine hle.trans (max_le ?_ ?_)
    · change ENNReal.ofReal (TauCeti.hyperbolicDist (G z 0) (G w 0)) ≤ _
      rw [hG0 z, hG0 w, moebiusNorm_hyperbolicDist (mem_ball_zero_iff.mp (hF₀_spec.2 p)) hu₀
        (hF₀_spec.2 z) (hF₀_spec.2 w)]; exact le_sSup ⟨F₀, Or.inl rfl, rfl⟩
    · change ENNReal.ofReal (TauCeti.hyperbolicDist (G z 1) (G w 1)) ≤ _
      rw [hG1 z, hG1 w, moebiusNorm_hyperbolicDist (mem_ball_zero_iff.mp (hF₁_spec.2 p)) hu₁
        (hF₁_spec.2 z) (hF₁_spec.2 w)]; exact le_sSup ⟨F₁, Or.inr rfl, rfl⟩
  · exact sSup_le <| by
      rintro _ ⟨F, hF, rfl⟩; exact Complex.le_caratheodoryPoincareDist z w
        (hpair_mem F hF).1 (hpair_mem F hF).2
  · refine TauCeti.caratheodoryReiffen_le q X fun F hF_md hF_ball hFq ↦ ?_
    obtain ⟨f_ext, hf_diff, hf_maps, rfl⟩ := hfactor F hF_md hF_ball
    let f_b : Complex.bidiscOpens → ℂ := fun y ↦ f_ext (fromProd y.1)
    have hch := mvfderiv_comp_apply q (hpull f_ext hf_diff (Gprod q)) (hGprod_md q) X
    rw [show f_b ∘ Gprod = f_ext ∘ G from by ext x; simp [f_b, Gprod, hfp_tp]] at hch
    have hle := TauCeti.le_caratheodoryReiffen (Gprod q) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) Gprod q X)
      (hpull f_ext hf_diff) (fun y ↦ hf_maps (hfrom_ball y))
      (by simpa [f_b, Gprod, hfp_tp] using hFq)
    have htp : tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) (Gprod q)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) Gprod q X) = toProd (mvfderiv 𝓘(ℂ, E) G q X) :=
      (TauCeti.Manifold.mfderiv_subtype_val_comp_apply X).symm.trans
        (ContinuousLinearMap.mvfderiv_comp_apply toProd (hG_md q) X)
    rw [← hch, (Complex.invariantMetrics_bidiscOpens (Gprod q) _).1, htp] at hle
    have hbdd : BddAbove {r : ℝ | ∃ F ∈ ({F₀, F₁} : Set (M → ℂ)),
        r = ‖mvfderiv 𝓘(ℂ, E) F q X‖ / (1 - ‖F q‖ ^ 2)} :=
      ⟨max (‖mvfderiv 𝓘(ℂ, E) F₀ q X‖ / (1 - ‖F₀ q‖ ^ 2))
        (‖mvfderiv 𝓘(ℂ, E) F₁ q X‖ / (1 - ‖F₁ q‖ ^ 2)), by
        rintro _ ⟨F, rfl | rfl, rfl⟩ <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
    refine hle.trans (max_le ?_ ?_)
    · change ‖mvfderiv 𝓘(ℂ, E) G q X 0‖ / (1 - ‖G q 0‖ ^ 2) ≤ _
      rw [mvfderiv_pi_apply (hG_md q) X 0, show (fun x ↦ G x 0) = _ from funext hG0, hG0 q,
        norm_mvfderiv_moebiusNorm_div hF₀_spec.1 hF₀_spec.2 hu₀ X]
      exact le_csSup hbdd ⟨F₀, Or.inl rfl, rfl⟩
    · change ‖mvfderiv 𝓘(ℂ, E) G q X 1‖ / (1 - ‖G q 1‖ ^ 2) ≤ _
      rw [mvfderiv_pi_apply (hG_md q) X 1, show (fun x ↦ G x 1) = _ from funext hG1, hG1 q,
        norm_mvfderiv_moebiusNorm_div hF₁_spec.1 hF₁_spec.2 hu₁ X]
      exact le_csSup hbdd ⟨F₁, Or.inr rfl, rfl⟩
  · refine csSup_le ⟨_, F₀, Or.inl rfl, rfl⟩ ?_; rintro _ ⟨F, hF, rfl⟩
    have hFmd := (hpair_mem F hF).1; have hFball := (hpair_mem F hF).2
    rw [← norm_mvfderiv_moebiusNorm_div hFmd hFball (p := q) (u := 1) norm_one X]
    simpa [moebiusNorm] using TauCeti.le_caratheodoryReiffen q X
      (moebiusNorm_mdiff hFmd hFball q 1)
      (fun z ↦ moebiusNorm_mem_ball (mem_ball_zero_iff.mp (hFball q)) norm_one (hFball z))
      (by simp [moebiusNorm])

/-- On a connected Hausdorff `2`-dimensional Lempert manifold admitting a finite minimal
Carathéodory universal set `ℱ` of cardinality at least `3`, the closed Kobayashi indicatrix at any
point `p : M` cannot be defined by `m ≤ 2` `ℂ`-linear functionals. -/
theorem not_closure_kobayashiIndicatrix_eq_iInter_fin_le_two
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    (hdim : Module.finrank ℂ E = 2) (hM : Complex.IsLempertManifold E M)
    {ℱ : Set (M → ℂ)} (hfin : ℱ.Finite) (hmin : IsMinimalCaratheodoryUniversalSet E M ℱ)
    (hcard : 3 ≤ ℱ.ncard) (p : M) {m : ℕ} (hm : m ≤ 2)
    (T : Fin m → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)) :
    closure (Complex.kobayashiIndicatrix E M p) ≠
      ⋂ j : Fin m, {X : TangentSpace 𝓘(ℂ, E) p | ‖T j X‖ ≤ 1} := by
  intro heq
  obtain ⟨rfl, hbij⟩ := linearEquiv_pi_of_closure_eq_iInter_fin_two hdim hM p hm T heq
  have hne : ℱ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e₀, e₁, F₀, F₁, u₀, u₁, he₀, he₁, hF₀, hF₁, hu₀, hu₁, hL₀, hL₁⟩ :=
    exists_universal_functional_eq_smul_of_closure_eq_iInter_fin_two hM hfin hne hmin.1 hbij heq
  obtain ⟨G, hG_md, hG_ball, hG0, hG1, hfactor⟩ := exists_holomorphic_factor_of_unit_pair
    hdim hM hbij heq he₀ he₁ (hmin.1.1 F₀ hF₀) (hmin.1.1 F₁ hF₁) hu₀ hu₁ hL₀ hL₁
  have hpair_univ := isCaratheodoryUniversalSet_pair_of_factors
    (hmin.1.1 F₀ hF₀) (hmin.1.1 F₁ hF₁) hu₀ hu₁ hG_md hG_ball hG0 hG1 hfactor
  have hss : ({F₀, F₁} : Set (M → ℂ)) ⊂ ℱ := ssubset_iff_subset_ne.mpr
    ⟨Set.pair_subset hF₀ hF₁, fun heq_set ↦ by
      have : ℱ.ncard ≤ 2 := heq_set ▸ (Set.ncard_insert_le F₀ {F₁}).trans (by simp); omega⟩
  exact hmin.2 {F₀, F₁} hss hpair_univ

/-- At every point `p : M` of a connected Hausdorff `2`-dimensional Lempert manifold admitting a
finite minimal Carathéodory universal set of cardinality at least `3`, there exists a globally
minimal `k ≥ 3` and `T : Fin k → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)` representing both the open
and closed Kobayashi indicatrices at `p`. -/
theorem exists_minimal_slab_rep_of_three_le_ncard
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    (hdim : Module.finrank ℂ E = 2) (hM : Complex.IsLempertManifold E M)
    {ℱ : Set (M → ℂ)} (hfin : ℱ.Finite) (hmin : IsMinimalCaratheodoryUniversalSet E M ℱ)
    (hcard : 3 ≤ ℱ.ncard) (p : M) :
    ∃ (k : ℕ) (T : Fin k → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)),
      3 ≤ k ∧ Complex.kobayashiIndicatrix E M p = ⋂ i : Fin k, {X | ‖T i X‖ < 1} ∧
      closure (Complex.kobayashiIndicatrix E M p) = ⋂ i : Fin k, {X | ‖T i X‖ ≤ 1} ∧
      ∀ (m : ℕ) (S : Fin m → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ)),
        (⋂ l : Fin m, {X | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X | ‖T i X‖ ≤ 1}) → k ≤ m := by
  classical
  have hne : ℱ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let P : ℕ → Prop := fun m ↦ ∃ S : Fin m → (TangentSpace 𝓘(ℂ, E) p →ₗ[ℂ] ℂ),
    closure (Complex.kobayashiIndicatrix E M p) = ⋂ i : Fin m, {X | ‖S i X‖ ≤ 1}
  have hex : ∃ m, P m := by
    let e : Fin hfin.toFinset.card ≃ hfin.toFinset := hfin.toFinset.equivFin.symm
    refine ⟨hfin.toFinset.card, fun i ↦ universalTangentFunctional E M (e i).1 p, ?_⟩
    rw [closure_kobayashiIndicatrix_eq_iInter_universalTangentFunctional hM hfin hne hmin.1 p]
    ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ h (e i).1 (hfin.mem_toFinset.mp (e i).2),
      fun h F hF ↦ by simpa using h (e.symm ⟨F, hfin.mem_toFinset.mpr hF⟩)⟩
  let k := Nat.find hex; obtain ⟨T, hT_cl⟩ := Nat.find_spec hex
  have hk3 : 3 ≤ k := by_contra fun hlt ↦ not_closure_kobayashiIndicatrix_eq_iInter_fin_le_two
    hdim hM hfin hmin hcard p (Nat.lt_succ_iff.mp (not_le.mp hlt)) T hT_cl
  have hT_open : Complex.kobayashiIndicatrix E M p = ⋂ i : Fin k, {X | ‖T i X‖ < 1} := by
    ext X; rw [Complex.mem_kobayashiIndicatrix_iff, Set.mem_iInter]; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hκ i ↦ norm_lt_one_of_kobayashiRoyden_lt_one hM (T i)
        (fun Y hY ↦ Set.mem_iInter.mp (hT_cl ▸ hY) i) hκ, fun hlt ↦ ?_⟩
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let M₀ := max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖T i X‖) (1 / 2)
    have hM₀_pos : 0 < M₀ := by positivity
    have hmem : ((M₀⁻¹ : ℝ) : ℂ) • X ∈ ⋂ i : Fin k, {Y | ‖T i Y‖ ≤ 1} :=
      Set.mem_iInter.mpr fun i ↦ by
        change ‖T i (((M₀⁻¹ : ℝ) : ℂ) • X)‖ ≤ 1
        rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hM₀_pos.le), inv_mul_le_iff₀ hM₀_pos, mul_one]
        exact (Finset.le_sup' (fun j ↦ ‖T j X‖) (Finset.mem_univ i)).trans (le_max_left _ _)
    have hsc := Set.mem_ofPred_eq.mp ((Complex.closure_kobayashiIndicatrix hM p) ▸ (hT_cl ▸ hmem))
    rw [Complex.kobayashiRoyden_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM₀_pos.le), inv_mul_le_iff₀ hM₀_pos, mul_one] at hsc
    exact hsc.trans_lt (max_lt ((Finset.sup'_lt_iff _).mpr fun i _ ↦ hlt i) (by norm_num))
  exact ⟨k, T, hk3, hT_open, hT_cl, fun m S hS ↦ Nat.find_min' hex ⟨S, hT_cl.trans hS.symm⟩⟩

end TwoFunctionalExclusion

end Papers.arxiv_2509_05480
