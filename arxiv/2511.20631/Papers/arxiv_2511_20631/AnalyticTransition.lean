module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20631.Manifold

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Local Transition Map Lemmas for `arXiv:2511.20631`

Provides Jacobian-determinant and $p$-adic analyticity lemmas for locally identity or constant maps
on `Fin n → K`, used by overlapping-atlas and spectral witnesses.
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib Filter Topology

private theorem fderiv_id_pure {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    (z : Fin n → 𝕜) :
    fderiv 𝕜 (id : (Fin n → 𝕜) → (Fin n → 𝕜)) z = ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) :=
  fderiv_id

/-- If a local transition map `φ` agrees with `id` in a neighborhood of `z`, its Jacobian
determinant at `z` equals `1`. -/
theorem fderiv_det_eq_one_of_eventuallyEq_id (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {φ : (Fin n → K) → (Fin n → K)} {z : Fin n → K}
    (hev : φ =ᶠ[@nhds (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ ‹TopologicalSpace K›)) z] id) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    (fderiv K φ z).toMatrix'.det = 1 := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hid : ∀ (τPi : TopologicalSpace (Fin n → K)),
      (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toUniformSpace.toTopologicalSpace =
        τPi →
      @fderiv K _ (Fin n → K) _ _ τPi (Fin n → K) _ _ τPi id z =
        ContinuousLinearMap.id K (Fin n → K) := by rintro τPi rfl; exact fderiv_id_pure z
  have hfd := (fderiv_eq_of_eventuallyEq_normed K hev).trans
    (hid _ (LocalField.pi_normedTopologicalSpace_eq K n))
  dsimp only; rw [hfd]
  change (LinearMap.toMatrix' (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))).det = 1
  rw [LinearMap.toMatrix'_id, Matrix.det_one]

/-- Any map agreeing with `id` on an open set `s` in `Fin n → K` is $p$-adic analytic on `s`. -/
theorem isPadicAnalyticOn_of_eqOn_id (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {s : Set (Fin n → K)} (hs : IsOpen s) {f : (Fin n → K) → Fin n → K}
    (hf : ∀ z ∈ s, f z = z) : IsPadicAnalyticOn K n f s := by
  rw [isPadicAnalyticOn_def]
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  exact (analyticOnNhd_id (𝕜 := K)).congr (isOpen_normed_of_isOpen K hs) fun z hz ↦ (hf z hz).symm

/-- Constant functions on `Fin n → K` are locally $K$-analytic on any set `s`. -/
theorem analyticOnNhd_const_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (c : K) (s : Set (Fin n → K)) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    AnalyticOnNhd K (fun _ ↦ c) s := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  exact analyticOnNhd_const

end Papers.arxiv_2511_20631
