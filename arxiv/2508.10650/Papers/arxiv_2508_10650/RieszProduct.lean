module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CommutingProjection
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2508_10650.Basic
public import Papers.arxiv_2508_10650.SpectralStabilization

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.PSeries

/-!
# Alpay Product-of-Riesz Projections Theorem

Formalization of the Alpay Product-of-Riesz Projections Theorem from
Section 3 of Alpay and Kilictas (*The $\Phi$-Process: Operator--Algebraic Embeddings of
Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*,
`arXiv:2508.10650`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_10650.commute_resolvent_of_commute`,
  `Papers.arxiv_2508_10650.commute_rieszIntegral_of_commute`,
  `Papers.arxiv_2508_10650.commute_pointRieszProjection_of_commute`: commutation of resolvents,
  Dunford–Riesz contour integrals, and point Riesz projections for commuting bounded operators.
- `Papers.arxiv_2508_10650.isSimpleSpectralPole_one_toPMap_top_iff`,
  `Papers.arxiv_2508_10650.pointRieszProjection_one_eq_zero_of_mem_resolventSet`: characterization
  of simple spectral poles at `1` via `fixedSubmodule` and vanishing on the resolvent set.
- `Papers.arxiv_2508_10650.range_subsetProd`,
  `Papers.arxiv_2508_10650.alpay_product_riesz_projections`: commuting product-of-Riesz
  projections theorem identifying $\mathrm{Ran}(\prod_{i \in s} P_i)$ with
  $\bigcap_{i \in s} \mathrm{Fix}(T_i)$ for finite commuting families of simple-pole/resolvent
  operators.
- `Papers.arxiv_2508_10650.spectralPVM_singleton_one_eq_starProjection_of_isStarNormal`,
  `Papers.arxiv_2508_10650.isSimpleSpectralPole_one_of_isStarNormal`,
  `Papers.arxiv_2508_10650.pointRieszProjection_one_eq_spectralPVM_of_isStarNormal`: normal
  operator bridge identifying $E(\{1\})$, the orthogonal projection onto $\mathrm{Fix}(T)$, and
  the point Riesz projection at $1$ when $1$ is isolated in $\sigma(T)$.
- `Papers.arxiv_2508_10650.counterexample_nonSimplePole_riesz`,
  `Papers.arxiv_2508_10650.counterexample_infinite_rieszProduct_diverges`: counterexamples on
  $\mathbb{C}^2$ and $\ell^2(\mathbb{N})$ showing why simple poles and finiteness of the commuting
  family are necessary in `\label{thm:riesz}`.

## Source correspondence

- `\label{thm:riesz}`: `commute_resolvent_of_commute`, `commute_rieszIntegral_of_commute`,
  `commute_pointRieszProjection_of_commute`, `isSimpleSpectralPole_one_toPMap_top_iff`,
  `pointRieszProjection_one_eq_zero_of_mem_resolventSet`, `range_subsetProd`,
  `alpay_product_riesz_projections`,
  `spectralPVM_singleton_one_eq_starProjection_of_isStarNormal`,
  `isSimpleSpectralPole_one_of_isStarNormal`,
  `pointRieszProjection_one_eq_spectralPVM_of_isStarNormal`.

## Formalization Notes

- In `\label{thm:riesz}` (`arXiv:2508.10650v1`), $\mathrm{Ran}(P_i) = \mathrm{Fix}(T_i)$ fails if
  $1$ is not a simple pole (`counterexample_nonSimplePole_riesz`), and for an infinite pairwise
  commuting uniformly bounded family of operators on $\ell^2(\mathbb{N})$ with simple poles at
  $1$, finite products of the Riesz projections $P_k$ can diverge strongly and in norm
  (`counterexample_infinite_rieszProduct_diverges`). Restricting to finite families where $1$ is in
  the resolvent set or a simple spectral pole repairs `\label{thm:riesz}` cleanly
  (`alpay_product_riesz_projections`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section RieszProductTheorem

open Complex MeasureTheory Metric Set Topology TauCeti TauCeti.Contour
open scoped InnerProductSpace

section CommutationAndProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If two bounded operators $S, T$ commute, then their resolvents commute at every pair of
resolvent points $z \in \rho(S)$, $w \in \rho(T)$. -/
theorem commute_resolvent_of_commute {S T : E →L[ℂ] E} (hST : Commute S T) {z w : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ S) (hw : w ∈ _root_.resolventSet ℂ T) :
    Commute ((S.toLinearMap.toPMap ⊤).resolvent z) ((T.toLinearMap.toPMap ⊤).resolvent w) := by
  rw [ContinuousLinearMap.resolvent_toPMap_top S hz, ContinuousLinearMap.resolvent_toPMap_top T hw,
    _root_.spectrum.resolvent_eq hz, _root_.spectrum.resolvent_eq hw]
  have hcomm_sub : Commute (algebraMap ℂ (E →L[ℂ] E) z - S) (algebraMap ℂ (E →L[ℂ] E) w - T) := by
    have h1 : Commute (algebraMap ℂ (E →L[ℂ] E) z) (algebraMap ℂ (E →L[ℂ] E) w - T) :=
      Algebra.commute_algebraMap_left z _
    have h2 : Commute S (algebraMap ℂ (E →L[ℂ] E) w) := Algebra.commute_algebraMap_right w S
    exact h1.sub_left (h2.sub_right hST)
  have huv : hz.unit * hw.unit = hw.unit * hz.unit := Units.ext hcomm_sub.eq
  have hinv_comm : hz.unit⁻¹ * hw.unit⁻¹ = hw.unit⁻¹ * hz.unit⁻¹ := by
    calc hz.unit⁻¹ * hw.unit⁻¹
        = (hw.unit * hz.unit)⁻¹ := (mul_inv_rev hw.unit hz.unit).symm
      _ = (hz.unit * hw.unit)⁻¹ := by rw [huv]
      _ = hw.unit⁻¹ * hz.unit⁻¹ := mul_inv_rev hz.unit hw.unit
  change ((hz.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((hw.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) =
    ((hw.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((hz.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
  simpa only [Units.val_mul] using congrArg Units.val hinv_comm

/-- Commuting bounded operators have commuting Dunford–Riesz contour integrals. -/
theorem commute_rieszIntegral_of_commute [CompleteSpace E] {S T : E →L[ℂ] E} (hST : Commute S T)
    {φ ψ : ℂ → ℂ} {CS CT : Cycle}
    (hCS : CS.IsIn (S.toLinearMap.toPMap ⊤).resolventSet) (hφ : ContinuousOn φ (Cycle.trace CS))
    (hCT : CT.IsIn (T.toLinearMap.toPMap ⊤).resolventSet) (hψ : ContinuousOn ψ (Cycle.trace CT)) :
    Commute ((S.toLinearMap.toPMap ⊤).rieszIntegral φ CS)
      ((T.toLinearMap.toPMap ⊤).rieszIntegral ψ CT) := by
  let A := S.toLinearMap.toPMap ⊤
  let B := T.toLinearMap.toPMap ⊤
  have hcontA : ContinuousOn (fun s ↦ φ s • A.resolvent s) (Cycle.trace CS) :=
    hφ.smul (A.analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hCS))
  have hcontB : ContinuousOn (fun s ↦ ψ s • B.resolvent s) (Cycle.trace CT) :=
    hψ.smul (B.analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hCT))
  have hcomm_res : ∀ s ∈ Cycle.trace CS,
      Commute (A.resolvent s) (B.rieszIntegral ψ CT) := by
    intro s hs
    have hl := Cycle.integral_comp_comm (f := fun t ↦ ψ t • B.resolvent t)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontB hγ)
      (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (A.resolvent s))
    have hr := Cycle.integral_comp_comm (f := fun t ↦ ψ t • B.resolvent t)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontB hγ)
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (A.resolvent s))
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
    change A.resolvent s * B.rieszIntegral ψ CT = B.rieszIntegral ψ CT * A.resolvent s
    rw [LinearPMap.rieszIntegral_def, mul_smul_comm, smul_mul_assoc, ← hl, ← hr]
    congr 1
    refine Cycle.integral_congr fun t ht ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hs' : s ∈ _root_.resolventSet ℂ S :=
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff S s).mp (Cycle.isIn_iff.mp hCS hs)
    have ht' : t ∈ _root_.resolventSet ℂ T :=
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T t).mp (Cycle.isIn_iff.mp hCT ht)
    exact (commute_resolvent_of_commute hST hs' ht').eq
  have hl := Cycle.integral_comp_comm (f := fun s ↦ φ s • A.resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontA hγ)
    (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (B.rieszIntegral ψ CT))
  have hr := Cycle.integral_comp_comm (f := fun s ↦ φ s • A.resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontA hγ)
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (B.rieszIntegral ψ CT))
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  change A.rieszIntegral φ CS * B.rieszIntegral ψ CT =
    B.rieszIntegral ψ CT * A.rieszIntegral φ CS
  rw [LinearPMap.rieszIntegral_def, smul_mul_assoc, mul_smul_comm, ← hl, ← hr]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, (hcomm_res s hs).eq]

/-- Commuting bounded operators have commuting point Riesz projections at any complex scalars. -/
theorem commute_pointRieszProjection_of_commute [CompleteSpace E] {S T : E →L[ℂ] E}
    (hST : Commute S T) (s₀ t₀ : ℂ) :
    Commute ((S.toLinearMap.toPMap ⊤).pointRieszProjection s₀)
      ((T.toLinearMap.toPMap ⊤).pointRieszProjection t₀) := by
  let A := S.toLinearMap.toPMap ⊤
  let B := T.toLinearMap.toPMap ⊤
  by_cases hs : A.IsIsolatedSpectralPoint s₀
  · by_cases ht : B.IsIsolatedSpectralPoint t₀
    · obtain ⟨CS, hCS⟩ := hs.exists_isSpectralCycle
      obtain ⟨CT, hCT⟩ := ht.exists_isSpectralCycle
      rw [LinearPMap.pointRieszProjection_eq_rieszProjection hs hCS,
        LinearPMap.pointRieszProjection_eq_rieszProjection ht hCT,
        LinearPMap.rieszProjection_def, LinearPMap.rieszProjection_def]
      exact commute_rieszIntegral_of_commute hST hCS.isIn_resolventSet continuousOn_const
        hCT.isIn_resolventSet continuousOn_const
    · rw [LinearPMap.pointRieszProjection_def B t₀, dite_eq_right fun h ↦ (ht h).elim]
      exact Commute.zero_right _
  · rw [LinearPMap.pointRieszProjection_def A s₀, dite_eq_right fun h ↦ (hs h).elim]
    exact Commute.zero_left _

/-- Characterization of simple spectral poles at `1` for bounded operators via `fixedSubmodule`:
when `1` is isolated in `σ(T)`, `(T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1` holds if and
only if the range of `(T.toLinearMap.toPMap ⊤).pointRieszProjection 1` equals `fixedSubmodule T`.
-/
theorem isSimpleSpectralPole_one_toPMap_top_iff [CompleteSpace E] {T : E →L[ℂ] E}
    (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ↔
      LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap =
        fixedSubmodule T := by
  rw [LinearPMap.isSimpleSpectralPole_iff_range_eq_eigenspace hiso]
  have heig : Submodule.map (T.toLinearMap.toPMap ⊤).domain.subtype
      (LinearMap.ker ((1 : ℂ) • (T.toLinearMap.toPMap ⊤).domain.subtype -
        (T.toLinearMap.toPMap ⊤).toFun)) = fixedSubmodule T := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
      Submodule.coe_subtype, one_smul, mem_fixedSubmodule_iff]
    constructor
    · rintro ⟨⟨u, hu⟩, hker, rfl⟩
      exact (sub_eq_zero.mp hker).symm
    · intro hx
      refine ⟨⟨x, Submodule.mem_top⟩, ?_, rfl⟩
      exact sub_eq_zero.mpr hx.symm
  rw [heig]

/-- If `1 ∈ resolventSet ℂ T`, then `(T.toLinearMap.toPMap ⊤).pointRieszProjection 1 = 0`, which
is idempotent and has range equal to `fixedSubmodule T = ⊥`. -/
theorem pointRieszProjection_one_eq_zero_of_mem_resolventSet {T : E →L[ℂ] E}
    (h1 : (1 : ℂ) ∈ _root_.resolventSet ℂ T) :
    (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 = 0 ∧
      fixedSubmodule T = ⊥ := by
  have hnot_iso : ¬ (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1 := by
    intro hiso
    have hmem := hiso.mem_spectrum
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hmem
    exact hmem h1
  refine ⟨?_, ?_⟩
  · rw [LinearPMap.pointRieszProjection_def _ 1, dite_eq_right fun h ↦ (hnot_iso h).elim]
  · rw [eq_bot_iff]
    intro x hx
    rw [mem_fixedSubmodule_iff] at hx
    have hunit : (algebraMap ℂ (E →L[ℂ] E) 1 - T) x = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, one_smul,
        hx, sub_self]
    have hinv : ((h1.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
        (algebraMap ℂ (E →L[ℂ] E) 1 - T) = 1 := by
      simp
    have hx0 := congrArg (fun R : E →L[ℂ] E ↦ R x) hinv
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hunit, map_zero,
      one_apply_eq_self] at hx0
    exact hx0.symm

end CommutationAndProduct

section FiniteProductRange

/-- The range of a finite product of pairwise commuting idempotent operators on a module equals
the intersection of their individual ranges. -/
theorem range_subsetProd {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (P : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (P i) (P j))
    (s : Finset ι) (hidem : ∀ i ∈ s, IsIdempotentElem (P i)) :
    LinearMap.range (ContinuousLinearMap.subsetProd P hcomm s).toLinearMap =
      ⨅ i ∈ s, LinearMap.range (P i).toLinearMap := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun i hi ↦ ?_
    rintro y ⟨x, rfl⟩
    have hmul : P i * ContinuousLinearMap.subsetProd P hcomm s =
        ContinuousLinearMap.subsetProd P hcomm s :=
      ContinuousLinearMap.mul_subsetProd_of_mem hcomm hi (hidem i hi)
    refine ⟨ContinuousLinearMap.subsetProd P hcomm s x, ?_⟩
    exact DFunLike.congr_fun hmul x
  · induction s using Finset.cons_induction with
    | empty =>
      simp only [ContinuousLinearMap.subsetProd_empty, ContinuousLinearMap.toLinearMap_one,
        Finset.notMem_empty, iInf_false, iInf_top]
      rintro y _
      exact ⟨y, rfl⟩
    | cons a s ha ih =>
      intro y hy
      rw [ContinuousLinearMap.subsetProd_cons]
      have hy_a : y ∈ LinearMap.range (P a).toLinearMap := by
        have hle : (⨅ i ∈ Finset.cons a s ha, LinearMap.range (P i).toLinearMap) ≤
            LinearMap.range (P a).toLinearMap :=
          iInf₂_le a (Finset.mem_cons_self a s)
        exact hle hy
      have hy_s : y ∈ LinearMap.range (ContinuousLinearMap.subsetProd P hcomm s).toLinearMap := by
        refine ih (fun i hi ↦ hidem i (Finset.mem_cons_of_mem hi)) ?_
        have hsub : (⨅ i ∈ Finset.cons a s ha, LinearMap.range (P i).toLinearMap) ≤
            ⨅ i ∈ s, LinearMap.range (P i).toLinearMap :=
          le_iInf₂ fun i hi ↦ iInf₂_le i (Finset.mem_cons_of_mem hi)
        exact hsub hy
      have hPa : P a y = y := by
        rcases hy_a with ⟨u, rfl⟩
        exact DFunLike.congr_fun (hidem a (Finset.mem_cons_self a s)).eq u
      have hPs : ContinuousLinearMap.subsetProd P hcomm s y = y := by
        have hidem_s : IsIdempotentElem (ContinuousLinearMap.subsetProd P hcomm s) :=
          ContinuousLinearMap.isIdempotentElem_subsetProd hcomm
            fun i hi ↦ hidem i (Finset.mem_cons_of_mem hi)
        rcases hy_s with ⟨u, rfl⟩
        exact DFunLike.congr_fun hidem_s.eq u
      exact ⟨y, by change P a (ContinuousLinearMap.subsetProd P hcomm s y) = y; rw [hPs, hPa]⟩

/-- **Alpay Product-of-Riesz Projections Theorem (finite commuting family)**: for any finite
pairwise commuting family `(T i)_{i ∈ s}` of bounded operators on a complex Banach space `E` such
that for every `i ∈ s`, either `1 ∈ resolventSet ℂ (T i)` or `1` is a simple spectral pole of
`T i`, the point Riesz projections `P i := (T i.toLinearMap.toPMap ⊤).pointRieszProjection 1`
pairwise commute, their product `Π_{i ∈ s} P i` is idempotent, and
$\mathrm{Ran}(\prod_{i \in s} P_i) = \bigcap_{i \in s} \mathrm{Fix}(T_i)$. -/
theorem alpay_product_riesz_projections {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : ι → E →L[ℂ] E) (hcomm : ∀ i j, Commute (T i) (T j))
    (s : Finset ι)
    (hsimple : ∀ i ∈ s, (1 : ℂ) ∈ _root_.resolventSet ℂ (T i) ∨
      ((T i).toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1) :
    let P : ι → E →L[ℂ] E := fun i ↦ ((T i).toLinearMap.toPMap ⊤).pointRieszProjection 1
    let hcommP : ∀ i j, Commute (P i) (P j) :=
      fun i j ↦ commute_pointRieszProjection_of_commute (hcomm i j) 1 1
    IsIdempotentElem (ContinuousLinearMap.subsetProd P hcommP s) ∧
      LinearMap.range (ContinuousLinearMap.subsetProd P hcommP s).toLinearMap =
        ⨅ i ∈ s, fixedSubmodule (T i) := by
  intro P hcommP
  have hidem : ∀ i ∈ s, IsIdempotentElem (P i) := fun i hi ↦ by
    rcases hsimple i hi with hres | hsp
    · dsimp only [P]
      rw [(pointRieszProjection_one_eq_zero_of_mem_resolventSet hres).1]
      exact IsIdempotentElem.zero
    · exact LinearPMap.pointRieszProjection_mul_self hsp.isIsolated
  have hrange : ∀ i ∈ s, LinearMap.range (P i).toLinearMap = fixedSubmodule (T i) := fun i hi ↦ by
    rcases hsimple i hi with hres | hsp
    · obtain ⟨hP0, hfix0⟩ := pointRieszProjection_one_eq_zero_of_mem_resolventSet hres
      dsimp only [P]
      rw [hP0, hfix0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    · exact (isSimpleSpectralPole_one_toPMap_top_iff hsp.isIsolated).mp hsp
  refine ⟨ContinuousLinearMap.isIdempotentElem_subsetProd hcommP hidem, ?_⟩
  rw [range_subsetProd P hcommP s hidem]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun i hi ↦ ?_
    rw [← hrange i hi]
    exact iInf₂_le i hi
  · refine le_iInf₂ fun i hi ↦ ?_
    rw [hrange i hi]
    exact iInf₂_le i hi

end FiniteProductRange

section NormalBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unconditional normal-operator identification: for any bounded normal operator $T$ on a complex
Hilbert space, the spectral projection $E(\{1\})$ equals the orthogonal projection onto
$\mathrm{Fix}(T)$. -/
theorem spectralPVM_singleton_one_eq_starProjection_of_isStarNormal
    (T : H →L[ℂ] H) [IsStarNormal T] :
    T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1} (measurableSet_spectrum_eq_one T) =
      (fixedSubmodule T).starProjection := by
  let S : Set (spectrum ℂ T) := {x : spectrum ℂ T | x.1 = 1}
  let hS : MeasurableSet S := measurableSet_spectrum_eq_one T
  let P : H →L[ℂ] H := T.spectralPVM.proj S hS
  let gId : BoundedBorelFunction (spectrum ℂ T) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T))
  let gInd : BoundedBorelFunction (spectrum ℂ T) := BoundedBorelFunction.indicator S hS 1
  have hmul : gId * gInd = gInd := by
    ext x
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ S
    · have hx1 : x.1 = 1 := hx
      simp [hx, gId, hx1]
    · simp [hx]
  have hTP : T * P = P := by
    have hcalc : T.borelCalculus gId = T := ContinuousLinearMap.borelCalculus_restrict_id T
    have hind : T.borelCalculus gInd = P := T.borelCalculus_indicator hS
    rw [← hcalc, ← hind, ← map_mul, hmul]
  have hrange : ∀ ξ : H, P ξ ∈ fixedSubmodule T := fun ξ ↦ by
    rw [mem_fixedSubmodule_iff]
    change (T * P) ξ = P ξ
    rw [hTP]
  have hfix : ∀ η ∈ fixedSubmodule T, P η = η := fun η hη ↦ by
    rw [mem_fixedSubmodule_iff] at hη
    have hzero : T.spectralPVM.integral (1 - gId) η = 0 := by
      rw [ContinuousLinearMap.integral_spectralPVM, map_sub, map_one,
        ContinuousLinearMap.borelCalculus_restrict_id]
      simp [hη]
    have hae := (T.spectralPVM.integral_apply_eq_zero_iff (1 - gId) η).mp hzero
    have hae2 : ⇑(1 - gInd) =ᵐ[T.spectralPVM.diag η] 0 := by
      filter_upwards [hae] with x hx
      have hx' : 1 - x.1 = 0 := by
        simpa [Pi.zero_apply, gId] using hx
      have hxS : x ∈ S := (sub_eq_zero.mp hx').symm
      simp [gInd, hxS]
    have hPzero : T.spectralPVM.integral (1 - gInd) η = 0 :=
      (T.spectralPVM.integral_apply_eq_zero_iff (1 - gInd) η).mpr hae2
    rw [ContinuousLinearMap.integral_spectralPVM, map_sub, map_one,
      T.borelCalculus_indicator hS] at hPzero
    exact (sub_eq_zero.mp (by simpa using hPzero)).symm
  have hsymP : (P : H →ₗ[ℂ] H).IsSymmetric := (T.spectralPVM.isSelfAdjoint_proj S hS).isSymmetric
  refine ContinuousLinearMap.ext fun ξ ↦ Eq.symm ?_
  refine Submodule.eq_starProjection_of_mem_orthogonal (hrange ξ) ?_
  rw [Submodule.mem_orthogonal']
  intro η hη
  rw [inner_sub_left]
  change ⟪ξ, η⟫_ℂ - ⟪(P : H →ₗ[ℂ] H) ξ, η⟫_ℂ = 0
  rw [hsymP ξ η]
  change ⟪ξ, η⟫_ℂ - ⟪ξ, P η⟫_ℂ = 0
  rw [hfix η hη, sub_self]

private lemma isStarNormal_one_sub {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    IsStarNormal ((1 : H →L[ℂ] H) - T) where
  star_comm_self := by
    have h := hT.star_comm_self
    rw [commute_iff_eq] at h ⊢
    rw [star_sub, star_one]
    calc (1 - star T) * (1 - T)
        = 1 - T - star T + star T * T := by noncomm_ring
      _ = 1 - T - star T + T * star T := by rw [h]
      _ = (1 - T) * (1 - star T) := by noncomm_ring

private lemma norm_star_eq_norm_of_isStarNormal {N : H →L[ℂ] H} (hN : IsStarNormal N) (x : H) :
    ‖star N x‖ = ‖N x‖ := by
  have hsq : ‖star N x‖ ^ 2 = ‖N x‖ ^ 2 := by
    have h1 : ‖star N x‖ ^ 2 = RCLike.re ⟪x, (N * star N) x⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left N (N.adjoint x) x]
    have h2 : ‖N x‖ ^ 2 = RCLike.re ⟪x, (star N * N) x⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have hcomm := hN.star_comm_self.eq
    rw [h1, ← hcomm, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_pow_convexity_of_isStarNormal {N : H →L[ℂ] H} (hN : IsStarNormal N) (y : H) :
    ∀ m : ℕ, ‖N y‖ * ‖(N ^ m) y‖ ≤ ‖y‖ * ‖(N ^ (m + 1)) y‖
  | 0 => by simp [mul_comm]
  | m + 1 => by
    have hlog : ‖(N ^ (m + 1)) y‖ ^ 2 ≤ ‖(N ^ m) y‖ * ‖(N ^ (m + 2)) y‖ := by
      have hinner : ‖(N ^ (m + 1)) y‖ ^ 2 =
          RCLike.re ⟪(N ^ m) y, star N ((N ^ (m + 1)) y)⟫_ℂ := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, pow_succ',
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hcs : |RCLike.re ⟪(N ^ m) y, star N ((N ^ (m + 1)) y)⟫_ℂ| ≤
          ‖(N ^ m) y‖ * ‖star N ((N ^ (m + 1)) y)‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hnorm : ‖star N ((N ^ (m + 1)) y)‖ = ‖(N ^ (m + 2)) y‖ := by
        rw [norm_star_eq_norm_of_isStarNormal hN, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, ← pow_succ']
      have hle := hinner.trans_le ((le_abs_self _).trans hcs)
      rwa [hnorm] at hle
    by_cases hm : ‖(N ^ m) y‖ = 0
    · have hm0 : (N ^ m) y = 0 := norm_eq_zero.mp hm
      have hm1 : (N ^ (m + 1)) y = 0 := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hm0, map_zero]
      rw [hm1, norm_zero, mul_zero]
      positivity
    · have hm_pos : 0 < ‖(N ^ m) y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm)
      have hih := norm_pow_convexity_of_isStarNormal hN y m
      have hmul1 : ‖N y‖ * ‖(N ^ m) y‖ * ‖(N ^ (m + 1)) y‖ ≤
          ‖y‖ * ‖(N ^ (m + 1)) y‖ * ‖(N ^ (m + 1)) y‖ :=
        mul_le_mul_of_nonneg_right hih (norm_nonneg _)
      have hmul2 : ‖y‖ * (‖(N ^ (m + 1)) y‖ * ‖(N ^ (m + 1)) y‖) ≤
          ‖y‖ * (‖(N ^ m) y‖ * ‖(N ^ (m + 2)) y‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [sq] using hlog
      have hcomb : ‖(N ^ m) y‖ * (‖N y‖ * ‖(N ^ (m + 1)) y‖) ≤
          ‖(N ^ m) y‖ * (‖y‖ * ‖(N ^ (m + 2)) y‖) := by
        linarith
      exact le_of_mul_le_mul_left hcomb hm_pos

private lemma norm_apply_pow_le_of_isStarNormal {N : H →L[ℂ] H} (hN : IsStarNormal N) (y : H)
    (n : ℕ) :
    ‖N y‖ ^ (n + 1) ≤ ‖y‖ ^ n * ‖(N ^ (n + 1)) y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hconv := norm_pow_convexity_of_isStarNormal hN y (n + 1)
    calc ‖N y‖ ^ (n + 2)
        = ‖N y‖ ^ (n + 1) * ‖N y‖ := pow_succ _ _
      _ ≤ (‖y‖ ^ n * ‖(N ^ (n + 1)) y‖) * ‖N y‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = ‖y‖ ^ n * (‖N y‖ * ‖(N ^ (n + 1)) y‖) := by ring
      _ ≤ ‖y‖ ^ n * (‖y‖ * ‖(N ^ (n + 2)) y‖) :=
          mul_le_mul_of_nonneg_left hconv (pow_nonneg (norm_nonneg _) _)
      _ = ‖y‖ ^ (n + 1) * ‖(N ^ (n + 2)) y‖ := by rw [pow_succ]; ring

/-- If $T$ is normal on a complex Hilbert space and $1$ is isolated in $\sigma(T)$, then $1$ is
automatically a simple spectral pole of $T$ (`IsSimpleSpectralPole 1`). -/
theorem isSimpleSpectralPole_one_of_isStarNormal (T : H →L[ℂ] H) [hT : IsStarNormal T]
    (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 := by
  let A := T.toLinearMap.toPMap ⊤
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hP_eq : A.pointRieszProjection 1 = A.rieszProjection C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  let A_M := LinearPMap.spectralPartOnRange hC
  let M := LinearMap.range (A.rieszProjection C).toLinearMap
  have hM_closed : IsClosed (M : Set H) := LinearPMap.isClosed_range_rieszProjection hC
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let B : M →L[ℂ] M := 1 - A_M
  have hspec_AM : _root_.spectrum ℂ A_M = {1} := LinearPMap.spectrum_spectralPartOnRange hC
  have hspec_B : _root_.spectrum ℂ B = {0} := by
    ext z
    rw [_root_.spectrum.mem_iff, mem_singleton_iff]
    have hrew : algebraMap ℂ (M →L[ℂ] M) z - B =
        -(algebraMap ℂ (M →L[ℂ] M) (1 - z) - A_M) := by
      simp only [B, Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
      abel
    have hunit_neg : IsUnit (algebraMap ℂ (M →L[ℂ] M) z - B) ↔
        IsUnit (algebraMap ℂ (M →L[ℂ] M) (1 - z) - A_M) := by
      rw [hrew]
      exact ⟨fun h ↦ by simpa using h.neg, IsUnit.neg⟩
    have heq : (1 - z ∈ _root_.spectrum ℂ A_M) ↔ 1 - z = 1 := by
      rw [hspec_AM, mem_singleton_iff]
    rw [hunit_neg, ← _root_.spectrum.mem_iff, heq]
    constructor <;> intro h <;> linear_combination -h
  have hrad0 : spectralRadius ℂ B = 0 := by
    refine le_antisymm ?_ bot_le
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    rw [hspec_B, mem_singleton_iff] at hz
    subst hz
    simp
  have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B
  rw [hrad0] at hgelf
  have hnorm_rad : Filter.Tendsto (fun n : ℕ ↦ ‖B ^ n‖ ^ (1 / (n : ℝ))) Filter.atTop (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hgelf
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      ht.congr fun n ↦ ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  have hfix : ∀ u : M, ((1 : H →L[ℂ] H) - T) (u : H) = 0 := fun u ↦ by
    have hact : ∀ n : ℕ, (((1 : H →L[ℂ] H) - T) ^ n) (u : H) = ((B ^ n) u : H) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
        have hstep : (((1 : H →L[ℂ] H) - T) ((B ^ n) u : H)) = (B ((B ^ n) u) : H) := by
          change ((B ^ n) u : H) - T ((B ^ n) u : H) = ((B ^ n) u : H) - (A_M ((B ^ n) u) : H)
          rw [LinearPMap.coe_spectralPartOnRange_apply]
          rfl
        exact hstep
    by_contra hne
    let N : H →L[ℂ] H := 1 - T
    have hN : IsStarNormal N := isStarNormal_one_sub hT
    have hu0 : (u : H) ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    have hu_pos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hu0
    have hNu_pos : 0 < ‖N (u : H)‖ := norm_pos_iff.mpr hne
    let c : ℝ := ‖N (u : H)‖ / ‖(u : H)‖
    have hc_pos : 0 < c := div_pos hNu_pos hu_pos
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hnorm_rad) c hc_pos
    let n : ℕ := max K 1
    have hn_ge : K ≤ n := le_max_left K 1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    have hlt_c : ‖B ^ n‖ ^ (1 / (n : ℝ)) < c := by
      have h := hK n hn_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h
      exact h
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hpow_lt : ‖B ^ n‖ < c ^ n := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt_c hnR
      rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hnR.ne', Real.rpow_one,
        Real.rpow_natCast] at h
    have hconv := norm_apply_pow_le_of_isStarNormal hN (u : H) (n - 1)
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
    rw [hn_eq] at hconv
    have hle_B : ‖(N ^ n) (u : H)‖ ≤ ‖B ^ n‖ * ‖(u : H)‖ := by
      rw [hact n]
      exact (B ^ n).le_opNorm u
    have hle_tot : ‖N (u : H)‖ ^ n ≤ ‖(u : H)‖ ^ (n - 1) * (‖B ^ n‖ * ‖(u : H)‖) :=
      hconv.trans (mul_le_mul_of_nonneg_left hle_B (pow_nonneg (norm_nonneg _) _))
    have hu_pow_pos : 0 < ‖(u : H)‖ ^ n := pow_pos hu_pos n
    have hright_eq : ‖(u : H)‖ ^ (n - 1) * (‖B ^ n‖ * ‖(u : H)‖) = ‖B ^ n‖ * ‖(u : H)‖ ^ n := by
      calc ‖(u : H)‖ ^ (n - 1) * (‖B ^ n‖ * ‖(u : H)‖)
          = ‖B ^ n‖ * (‖(u : H)‖ ^ (n - 1) * ‖(u : H)‖) := by ring
        _ = ‖B ^ n‖ * ‖(u : H)‖ ^ n := by rw [← pow_succ, hn_eq]
    rw [hright_eq] at hle_tot
    have hc_le : c ^ n ≤ ‖B ^ n‖ := by
      rw [div_pow, div_le_iff₀ hu_pow_pos]
      exact hle_tot
    linarith
  refine ⟨hiso, fun x ↦ ?_⟩
  rw [hP_eq]
  have h1 := hfix ⟨A.rieszProjection C x, ⟨x, rfl⟩⟩
  have hx : A ⟨A.rieszProjection C x, Submodule.mem_top⟩ =
      (1 : ℂ) • A.rieszProjection C x := by
    rw [one_smul]
    change T (A.rieszProjection C x) = A.rieszProjection C x
    exact (sub_eq_zero.mp (by simpa using h1)).symm
  have hmem := A.mem_graph ⟨A.rieszProjection C x, Submodule.mem_top⟩
  rw [hx] at hmem
  exact hmem

/-- For a bounded normal operator $T$ with $1$ isolated in $\sigma(T)$, the point Riesz projection
at $1$ coincides with the spectral projection $E(\{1\})$ and the orthogonal projection onto
$\mathrm{Fix}(T)$. -/
theorem pointRieszProjection_one_eq_spectralPVM_of_isStarNormal (T : H →L[ℂ] H)
    [hT : IsStarNormal T] (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1) :
    (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 =
      T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1} (measurableSet_spectrum_eq_one T) := by
  rw [spectralPVM_singleton_one_eq_starProjection_of_isStarNormal T]
  let A := T.toLinearMap.toPMap ⊤
  have hsp : A.IsSimpleSpectralPole 1 := isSimpleSpectralPole_one_of_isStarNormal T hiso
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hP_eq : A.pointRieszProjection 1 = A.rieszProjection C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  have h1N : (1 : ℂ) ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).resolventSet := by
    by_contra hnot
    have hmem : (1 : ℂ) ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (LinearPMap.mem_spectrum_iff _ _).mpr hnot
    rw [LinearPMap.spectrum_spectralPartOnKer hC] at hmem
    exact hmem.2 (mem_singleton 1)
  have hN := isStarNormal_one_sub hT
  have hstar_fix : ∀ v ∈ fixedSubmodule T, star (1 - T) v = 0 := fun v hv ↦ by
    rw [mem_fixedSubmodule_iff] at hv
    have h0 : ‖(1 - T) v‖ = 0 := by simp [hv]
    exact norm_eq_zero.mp ((norm_star_eq_norm_of_isStarNormal hN v).trans h0)
  ext z
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [mem_fixedSubmodule_iff]
    have h := hsp.apply_pointRieszProjection z
    simpa [A] using h
  · rw [Submodule.mem_orthogonal']
    intro v hv
    have hker : z - A.pointRieszProjection 1 z ∈
        LinearMap.ker (A.rieszProjection C).toLinearMap := by
      change A.rieszProjection C (z - A.pointRieszProjection 1 z) = 0
      rw [map_sub, hP_eq, LinearPMap.rieszProjection_apply_idem hC, sub_self]
    let AN := LinearPMap.spectralPartOnKer hC.isIn_resolventSet
    let y : LinearMap.ker (A.rieszProjection C).toLinearMap :=
      ⟨z - A.pointRieszProjection 1 z, hker⟩
    let w : LinearMap.ker (A.rieszProjection C).toLinearMap := AN.resolvent 1 y
    have hw_dom : w ∈ AN.domain := LinearPMap.resolvent_mem_domain h1N y
    have hw_eq : (1 : ℂ) • (w : H) - A ⟨(w : H), (LinearPMap.mem_spectralPartOnKer_domain
        hC.isIn_resolventSet).mp hw_dom⟩ = z - A.pointRieszProjection 1 z := by
      have h := congrArg (fun u : LinearMap.ker (A.rieszProjection C).toLinearMap ↦ (u : H))
        (LinearPMap.smul_sub_apply_resolvent h1N y)
      rwa [Submodule.coe_sub, SetLike.val_smul, LinearPMap.coe_spectralPartOnKer_apply] at h
    have hTw : (1 - T) (w : H) = z - A.pointRieszProjection 1 z := by
      simpa [A, one_smul] using hw_eq
    calc ⟪z - A.pointRieszProjection 1 z, v⟫_ℂ
        = ⟪(1 - T) (w : H), v⟫_ℂ := by rw [hTw]
      _ = ⟪(w : H), star (1 - T) v⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = 0 := by rw [hstar_fix v hv, inner_zero_right]

/-- For a bounded normal operator $T$ with $1$ isolated in $\sigma(T)$ and any contractive
spectral filter $g$, the stage-$\omega$ limit of $g(T)^n \xi$ equals the point Riesz projection
$P_1 \xi$ and the spectral projection $E(\{1\}) \xi$. -/
theorem omegaLimit_borelCalculus_eq_pointRieszProjection_of_isStarNormal
    (T : H →L[ℂ] H) [IsStarNormal T]
    (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1)
    (g : BoundedBorelFunction (spectrum ℂ T))
    (hg_le : ∀ x, ‖g x‖ ≤ 1)
    (hg_one : ∀ h1 : (1 : ℂ) ∈ spectrum ℂ T, g ⟨1, h1⟩ = 1)
    (hg_lt : ∀ x : spectrum ℂ T, x.1 ≠ 1 → ‖g x‖ < 1) (ξ : H) :
    omegaLimit (fun v ↦ T.borelCalculus g v) ξ =
      (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 ξ ∧
      (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 ξ =
        T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1} (measurableSet_spectrum_eq_one T) ξ := by
  have h1 : omegaLimit (fun v ↦ T.borelCalculus g v) ξ =
      T.spectralPVM.proj {x : spectrum ℂ T | x.1 = 1} (measurableSet_spectrum_eq_one T) ξ := by
    refine omegaLimit_eq ?_
    have hpow : (fun n : ℕ ↦ (fun v ↦ T.borelCalculus g v)^[n] ξ) =
        fun n : ℕ ↦ ((T.borelCalculus g) ^ n) ξ := funext fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ih]
    rw [hpow]
    exact tendsto_borelCalculus_pow_of_norm_lt_one T g hg_le hg_one hg_lt ξ
  have h2 := DFunLike.congr_fun (pointRieszProjection_one_eq_spectralPVM_of_isStarNormal T hiso) ξ
  exact ⟨h1.trans h2.symm, h2⟩

end NormalBridge

section RieszErrataCounterexamples

open Complex TauCeti.Contour
open scoped InnerProductSpace

/-- Non-simple spectral pole counterexample: if $1$ is an isolated spectral point of $T$ that is not
a simple spectral pole, $\mathrm{Ran}(P_1) = \mathrm{Fix}(T)$ can fail. Specifically, for
$T = 1 + N$ on $\mathbb{C}^2$ with nilpotent Jordan block $N$, $\sigma(T) = \{1\}$ and
$P_1 = I$ ($\mathrm{Ran}(P_1) = \mathbb{C}^2$), whereas $\mathrm{Fix}(T) = \mathbb{C} e_0 \ne
\mathbb{C}^2$. -/
theorem counterexample_nonSimplePole_riesz :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1 ∧
      (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 = 1 ∧
      ¬ (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ∧
      LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap ≠
        fixedSubmodule T := by
  let N : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := LinearPMap.jordanTwoOp
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 + N
  have hres : ∀ {z : ℂ}, z ≠ 1 →
      LinearPMap.IsResolventAt (T.toLinearMap.toPMap ⊤) z
        ((z - 1)⁻¹ • (1 : _ →L[ℂ] _) + ((z - 1) ^ 2)⁻¹ • N) := fun {z} hz ↦ by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
    · change z • ((z - 1)⁻¹ • y + ((z - 1) ^ 2)⁻¹ • N y) -
        (((z - 1)⁻¹ • y + ((z - 1) ^ 2)⁻¹ • N y) +
          N ((z - 1)⁻¹ • y + ((z - 1) ^ 2)⁻¹ • N y)) = y
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          LinearPMap.jordanTwoOp_apply_zero, LinearPMap.jordanTwoOp_apply_one, mul_zero, add_zero,
          N]
        field_simp [hz1]; ring
      · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          LinearPMap.jordanTwoOp_apply_one, mul_zero, add_zero, N]
        field_simp [hz1]
    · change (z - 1)⁻¹ • (z • (x : EuclideanSpace ℂ (Fin 2)) -
          ((x : EuclideanSpace ℂ (Fin 2)) + N (x : EuclideanSpace ℂ (Fin 2)))) +
        ((z - 1) ^ 2)⁻¹ • N (z • (x : EuclideanSpace ℂ (Fin 2)) -
          ((x : EuclideanSpace ℂ (Fin 2)) + N (x : EuclideanSpace ℂ (Fin 2)))) =
        (x : EuclideanSpace ℂ (Fin 2))
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          LinearPMap.jordanTwoOp_apply_zero, LinearPMap.jordanTwoOp_apply_one, N]
        field_simp [hz1]; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          LinearPMap.jordanTwoOp_apply_one, mul_zero, add_zero, N]
        field_simp [hz1]
  have hspec : (T.toLinearMap.toPMap ⊤).spectrum = {1} := by
    ext z
    rw [LinearPMap.mem_spectrum_iff, mem_singleton_iff]
    constructor
    · intro hnot
      by_contra hz
      exact hnot (hres hz).mem_resolventSet
    · rintro rfl hmem
      have h0 : (⟨!₂[(1 : ℂ), 0], Submodule.mem_top⟩ : (T.toLinearMap.toPMap ⊤).domain) = 0 :=
        LinearPMap.eq_zero_of_apply_eq_smul hmem _
          (by ext i; fin_cases i <;> simp [T, N])
      have h1 := congrArg (fun u : (T.toLinearMap.toPMap ⊤).domain ↦
        (u : EuclideanSpace ℂ (Fin 2)) 0) h0
      norm_num at h1
  have hiso_ball : Metric.ball (1 : ℂ) 1 ∩ (T.toLinearMap.toPMap ⊤).spectrum = {1} := by
    rw [hspec]
    ext z
    simp [Metric.mem_ball]
  have hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1 :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨1, zero_lt_one, hiso_ball⟩
  have hP : (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 = 1 := by
    rw [LinearPMap.pointRieszProjection_eq_circleCycle hiso_ball (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num), LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
    have htr : ∀ s ∈ Cycle.trace (circleCycle 1 (1 / 2)), s ≠ 1 := by
      intro s hs h1
      subst h1
      rw [Cycle.trace_circleCycle, Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    let idOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s)
          (circleCycle 1 (1 / 2)) =
        Cycle.integral (fun s ↦ (s - 1)⁻¹ • idOp + ((s - 1) ^ 2)⁻¹ • N)
          (circleCycle 1 (1 / 2)) :=
      Cycle.integral_congr fun s hs ↦ by
        rw [one_smul, LinearPMap.resolvent_eq_of_isResolventAt (hres (htr s hs))]
    have hinv : ContinuousOn (fun s : ℂ ↦ (s - 1)⁻¹) (Cycle.trace (circleCycle 1 (1 / 2))) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.mpr (htr s hs)
    have hc1 : ContinuousOn (fun s ↦ (s - 1)⁻¹ • idOp)
        (Cycle.trace (circleCycle 1 (1 / 2))) := hinv.smul continuousOn_const
    have hinv2 : ContinuousOn (fun s ↦ ((s - 1) ^ 2)⁻¹)
        (Cycle.trace (circleCycle 1 (1 / 2))) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun s hs ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (htr s hs))
    have hc2 : ContinuousOn (fun s ↦ ((s - 1) ^ 2)⁻¹ • N)
        (Cycle.trace (circleCycle 1 (1 / 2))) := hinv2.smul continuousOn_const
    have hI1 : Cycle.integral (fun s ↦ (s - 1)⁻¹) (circleCycle 1 (1 / 2)) =
        2 * (Real.pi : ℂ) * Complex.I := by
      rw [Cycle.integral_circleCycle]
      exact circleIntegral.integral_sub_center_inv 1 (by norm_num)
    have hI2 : Cycle.integral (fun s ↦ ((s - 1) ^ 2)⁻¹) (circleCycle 1 (1 / 2)) = 0 := by
      have h := Cycle.cauchyIntegralFormula_deriv_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ))
        isOpen_univ (differentiableOn_const 1) (Cycle.isIn_iff.mpr (subset_univ _))
        (Cycle.isNullHomologous_univ _) (z := 1) (fun h ↦ htr 1 h rfl)
      simpa [deriv_const, one_div] using h
    rw [hcongr, Cycle.integral_add hc1 hc2, Cycle.integral_smul_const, Cycle.integral_smul_const,
      hI1, hI2, zero_smul, add_zero, smul_smul,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  have hnot_sp : ¬ (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 := by
    intro hsp
    have h0 := hsp.apply_pointRieszProjection !₂[0, 1]
    rw [hP] at h0
    have hcoord := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0
    simp [T, N] at hcoord
  have hrange_ne : LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap ≠
      fixedSubmodule T := by
    intro heq
    exact hnot_sp ((isSimpleSpectralPole_one_toPMap_top_iff hiso).mpr heq)
  exact ⟨T, hiso, hP, hnot_sp, hrange_ne⟩

private noncomputable def evalL2CLM (j : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) f j)

private lemma evalL2CLM_apply (j : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    evalL2CLM j f = f j := rfl

private noncomputable def twoBlockL2 (k : ℕ) (a b c d : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) +
    ((a - 1) • evalL2CLM (2 * k) + b • evalL2CLM (2 * k + 1)).smulRight
      (lp.single (2 : ENNReal) (2 * k) (1 : ℂ)) +
    (c • evalL2CLM (2 * k) + (d - 1) • evalL2CLM (2 * k + 1)).smulRight
      (lp.single (2 : ENNReal) (2 * k + 1) (1 : ℂ))

private lemma twoBlockL2_apply (k : ℕ) (a b c d : ℂ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    twoBlockL2 k a b c d f j =
      if j = 2 * k then a * f (2 * k) + b * f (2 * k + 1)
      else if j = 2 * k + 1 then c * f (2 * k) + d * f (2 * k + 1)
      else f j := by
  simp only [twoBlockL2, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, evalL2CLM_apply,
    smul_eq_mul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hj0 : j = 2 * k
  · subst hj0
    simp only [↓reduceIte, lp.single_apply, Pi.single_apply]
    split_ifs <;> first | omega | ring
  · by_cases hj1 : j = 2 * k + 1
    · subst hj1
      simp only [hj0, ↓reduceIte, lp.single_apply, Pi.single_apply]
      ring
    · simp [hj0, hj1]

private lemma twoBlockL2_mul_same (k : ℕ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    twoBlockL2 k a₁ b₁ c₁ d₁ * twoBlockL2 k a₂ b₂ c₂ d₂ =
      twoBlockL2 k (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun j ↦ ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  change twoBlockL2 k a₁ b₁ c₁ d₁ (twoBlockL2 k a₂ b₂ c₂ d₂ f) j = _
  by_cases hj0 : j = 2 * k
  · subst hj0
    simp only [twoBlockL2_apply]
    split_ifs <;> first | omega | ring
  · by_cases hj1 : j = 2 * k + 1
    · subst hj1
      simp only [twoBlockL2_apply]
      split_ifs; ring
    · simp only [twoBlockL2_apply, hj0, hj1, ↓reduceIte]

private lemma twoBlockL2_commute_of_ne {k m : ℕ} (hkm : k ≠ m) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    Commute (twoBlockL2 k a₁ b₁ c₁ d₁) (twoBlockL2 m a₂ b₂ c₂ d₂) := by
  rw [commute_iff_eq]
  refine ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun j ↦ ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change twoBlockL2 k a₁ b₁ c₁ d₁ (twoBlockL2 m a₂ b₂ c₂ d₂ f) j =
    twoBlockL2 m a₂ b₂ c₂ d₂ (twoBlockL2 k a₁ b₁ c₁ d₁ f) j
  by_cases hjk0 : j = 2 * k
  · subst hjk0
    simp only [twoBlockL2_apply]
    split_ifs <;> first | omega | ring
  · by_cases hjk1 : j = 2 * k + 1
    · subst hjk1
      simp only [twoBlockL2_apply]
      split_ifs <;> first | omega | ring
    · by_cases hjm0 : j = 2 * m
      · subst hjm0
        simp only [twoBlockL2_apply]
        split_ifs <;> first | omega | ring
      · by_cases hjm1 : j = 2 * m + 1
        · subst hjm1
          simp only [twoBlockL2_apply]
          split_ifs <;> first | omega | ring
        · simp [twoBlockL2_apply, hjk0, hjk1, hjm0, hjm1]

private noncomputable def rieszDivergentFamily (k : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  twoBlockL2 k 1 1 0 (1 - ((k + 2 : ℂ))⁻¹)

private noncomputable def rieszDivergentProj (k : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  twoBlockL2 k 1 (k + 2 : ℂ) 0 0

private lemma rieszDivergentFamily_commute (i j : ℕ) :
    Commute (rieszDivergentFamily i) (rieszDivergentFamily j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact twoBlockL2_commute_of_ne hij _ _ _ _ _ _ _ _

private lemma rieszDivergentProj_commute (i j : ℕ) :
    Commute (rieszDivergentProj i) (rieszDivergentProj j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact twoBlockL2_commute_of_ne hij _ _ _ _ _ _ _ _

private lemma norm_rieszDivergentFamily_le (k : ℕ) : ‖rieszDivergentFamily k‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  have h3 : ‖f (2 * k + 1)‖ ≤ ‖f‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) f (2 * k + 1)
  have hsing0 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ENNReal) (2 * k) (1 : ℂ)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  have hsing1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ENNReal) (2 * k + 1) (1 : ℂ)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  have hk2 : ‖((1 - ((k + 2 : ℂ))⁻¹) - 1)‖ ≤ 1 := by
    rw [sub_sub_cancel_left, norm_neg, norm_inv]
    have hge : (1 : ℝ) ≤ ‖(k + 2 : ℂ)‖ := by
      rw [show (k + 2 : ℂ) = ((k + 2 : ℕ) : ℂ) by norm_cast, Complex.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ k + 2)
    exact inv_le_one_of_one_le₀ hge
  have hterm1 : ‖f + f (2 * k + 1) • lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ENNReal) (2 * k) (1 : ℂ)‖ ≤
      ‖f‖ + ‖f (2 * k + 1)‖ * 1 := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, hsing0]
  have hterm2 : ‖(((1 - ((k + 2 : ℂ))⁻¹) - 1) * f (2 * k + 1)) •
      lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ENNReal) (2 * k + 1) (1 : ℂ)‖ ≤
      (‖((1 - ((k + 2 : ℂ))⁻¹) - 1)‖ * ‖f (2 * k + 1)‖) * 1 := by
    rw [norm_smul, norm_mul, hsing1]
  have hnorm_sum : ‖rieszDivergentFamily k f‖ ≤
      ‖f‖ + ‖f (2 * k + 1)‖ * 1 + (‖((1 - ((k + 2 : ℂ))⁻¹) - 1)‖ * ‖f (2 * k + 1)‖) * 1 := by
    simp only [rieszDivergentFamily, twoBlockL2, sub_self, zero_smul, zero_add,
      add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, evalL2CLM_apply, one_smul]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  nlinarith [norm_nonneg f, norm_nonneg (f (2 * k + 1)),
    norm_nonneg ((1 - ((k + 2 : ℂ))⁻¹) - 1)]

private lemma isResolventAt_rieszDivergentFamily {k : ℕ} {z : ℂ} (hz1 : z ≠ 1)
    (hzmu : z ≠ 1 - ((k + 2 : ℂ))⁻¹) :
    LinearPMap.IsResolventAt ((rieszDivergentFamily k).toLinearMap.toPMap ⊤) z
      ((z - 1)⁻¹ • rieszDivergentProj k +
        (z - (1 - ((k + 2 : ℂ))⁻¹))⁻¹ • (1 - rieszDivergentProj k)) := by
  let R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (z - 1)⁻¹ • twoBlockL2 k 1 ((z - (1 - ((k + 2 : ℂ))⁻¹))⁻¹) 0
      ((z - 1) * (z - (1 - ((k + 2 : ℂ))⁻¹))⁻¹)
  have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzmu_ne : z - (1 - ((k + 2 : ℂ))⁻¹) ≠ 0 := sub_ne_zero.mpr hzmu
  have hk_ne : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  have hden : (z - 1) * (k + 2 : ℂ) + 1 ≠ 0 := by
    intro h
    apply hzmu_ne
    calc z - (1 - ((k + 2 : ℂ))⁻¹)
        = ((z - 1) * (k + 2 : ℂ) + 1) / (k + 2 : ℂ) := by field_simp [hk_ne]; ring
      _ = 0 := by rw [h, zero_div]
  have hinv : (z - (1 - ((k + 2 : ℂ))⁻¹))⁻¹ = (k + 2 : ℂ) / ((z - 1) * (k + 2 : ℂ) + 1) := by
    field_simp [hk_ne, hden]
    ring
  have hReq :
      ((z - 1)⁻¹ • rieszDivergentProj k +
        (z - (1 - ((k + 2 : ℂ))⁻¹))⁻¹ • (1 - rieszDivergentProj k)) = R := by
    refine ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun j ↦ ?_
    simp only [R, rieszDivergentProj, add_apply, sub_apply, smul_apply, one_apply_eq_self,
      lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, twoBlockL2_apply, hinv]
    by_cases hj0 : j = 2 * k
    · subst hj0
      split_ifs <;> first | omega | (field_simp [hz1_ne, hden]; ring)
    · by_cases hj1 : j = 2 * k + 1
      · subst hj1
        split_ifs <;> first | omega | (field_simp [hz1_ne, hden]; ring)
      · simp only [hj0, ↓reduceIte, hj1]
        field_simp [hz1_ne, hden]
        ring
  rw [hReq]
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ lp.ext (funext fun j ↦ ?_),
      fun x ↦ lp.ext (funext fun j ↦ ?_)⟩
  · change z * R y j - rieszDivergentFamily k (R y) j = y j
    simp only [R, rieszDivergentFamily, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, twoBlockL2_apply, hinv]
    by_cases hj0 : j = 2 * k
    · subst hj0
      split_ifs <;> first | omega | (field_simp [hz1_ne, hden]; ring)
    · by_cases hj1 : j = 2 * k + 1
      · subst hj1
        split_ifs <;> first | omega | (field_simp [hz1_ne, hden]; ring)
      · simp only [hj0, ↓reduceIte, hj1]
        field_simp [hz1_ne]
  · change R (z • (x : lp (fun _ : ℕ ↦ ℂ) 2) -
        rieszDivergentFamily k (x : lp (fun _ : ℕ ↦ ℂ) 2)) j = (x : lp (fun _ : ℕ ↦ ℂ) 2) j
    simp only [R, rieszDivergentFamily, smul_apply, lp.coeFn_smul, lp.coeFn_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, twoBlockL2_apply, hinv]
    by_cases hj0 : j = 2 * k
    · subst hj0
      split_ifs <;> first | omega | (field_simp [hz1_ne, hden]; ring)
    · by_cases hj1 : j = 2 * k + 1
      · subst hj1
        split_ifs <;> first | omega | (field_simp [hz1_ne, hden]; ring)
      · simp only [hj0, ↓reduceIte, hj1]
        field_simp [hz1_ne]

private lemma resolvent_rieszDivergentFamily_eq {k : ℕ} {z : ℂ} (hz1 : z ≠ 1)
    (hzmu : z ≠ 1 - ((k + 2 : ℂ))⁻¹) :
    ((rieszDivergentFamily k).toLinearMap.toPMap ⊤).resolvent z =
      (z - 1)⁻¹ • rieszDivergentProj k +
        (z - (1 - ((k + 2 : ℂ))⁻¹))⁻¹ • (1 - rieszDivergentProj k) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_rieszDivergentFamily hz1 hzmu)

private lemma spectrum_rieszDivergentFamily (k : ℕ) :
    ((rieszDivergentFamily k).toLinearMap.toPMap ⊤).spectrum = {1, 1 - ((k + 2 : ℂ))⁻¹} := by
  let A := (rieszDivergentFamily k).toLinearMap.toPMap ⊤
  ext z
  rw [LinearPMap.mem_spectrum_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hnot
    by_contra hne
    rw [not_or] at hne
    exact hnot (isResolventAt_rieszDivergentFamily hne.1 hne.2).mem_resolventSet
  · rintro (rfl | rfl) hres
    · let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ENNReal) (2 * k) (1 : ℂ)
      have he0_eig : A ⟨e0, Submodule.mem_top⟩ = (1 : ℂ) • e0 := lp.ext <| funext fun j ↦ by
        rw [one_smul]
        change rieszDivergentFamily k e0 j = e0 j
        rw [rieszDivergentFamily, twoBlockL2_apply]
        by_cases hj0 : j = 2 * k
        · subst hj0; split_ifs <;> first | omega | simp [e0]
        · by_cases hj1 : j = 2 * k + 1
          · subst hj1; split_ifs <;> first | omega | simp [e0]
          · simp [hj0, hj1]
      have h0 := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨e0, Submodule.mem_top⟩ he0_eig
      have hcoord := congrArg (fun u : A.domain ↦ (u : lp (fun _ : ℕ ↦ ℂ) 2) (2 * k)) h0
      simp [e0] at hcoord
    · let v : lp (fun _ : ℕ ↦ ℂ) 2 :=
        (-(k + 2 : ℂ)) • lp.single (2 : ENNReal) (2 * k) (1 : ℂ) +
          lp.single (2 : ENNReal) (2 * k + 1) (1 : ℂ)
      have hv_eig : A ⟨v, Submodule.mem_top⟩ = (1 - ((k + 2 : ℂ))⁻¹) • v :=
        lp.ext <| funext fun j ↦ by
          have hk_ne : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
          change rieszDivergentFamily k v j = (1 - ((k + 2 : ℂ))⁻¹) * v j
          rw [rieszDivergentFamily, twoBlockL2_apply]
          by_cases hj0 : j = 2 * k
          · subst hj0
            simp only [↓reduceIte, v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, lp.single_apply, Pi.single_apply]
            split_ifs <;> first | omega | (field_simp [hk_ne]; ring)
          · by_cases hj1 : j = 2 * k + 1
            · subst hj1
              simp only [hj0, ↓reduceIte, v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
              split_ifs <;> first | omega | (field_simp [hk_ne]; ring)
            · simp only [v, hj0, hj1, ↓reduceIte, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_of_ne hj0,
                Pi.single_eq_of_ne hj1, mul_zero, add_zero]
      have h0 := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨v, Submodule.mem_top⟩ hv_eig
      have hcoord := congrArg (fun u : A.domain ↦ (u : lp (fun _ : ℕ ↦ ℂ) 2) (2 * k + 1)) h0
      simp only [v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, Pi.single_apply, lp.coeFn_zero, Pi.zero_apply,
        ZeroMemClass.coe_zero] at hcoord
      split_ifs at hcoord <;> first | omega | norm_num at hcoord

private lemma pointRieszProjection_rieszDivergentFamily (k : ℕ) :
    ((rieszDivergentFamily k).toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ∧
      ((rieszDivergentFamily k).toLinearMap.toPMap ⊤).pointRieszProjection 1 =
        rieszDivergentProj k := by
  let A := (rieszDivergentFamily k).toLinearMap.toPMap ⊤
  let μ : ℂ := 1 - ((k + 2 : ℂ))⁻¹
  let r : ℝ := ((k : ℝ) + 2)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hdist : dist (1 : ℂ) μ = r := by
    rw [dist_eq_norm, sub_sub_cancel, norm_inv]
    simp only [r, show (k + 2 : ℂ) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)]
  have hiso_ball : Metric.ball (1 : ℂ) r ∩ A.spectrum = {1} := by
    rw [spectrum_rieszDivergentFamily]
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · rw [dist_comm, hdist] at hz; exact (lt_irrefl r hz).elim
    · rintro rfl
      exact ⟨by simpa using hr, Or.inl rfl⟩
  have hiso : A.IsIsolatedSpectralPoint 1 :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, hiso_ball⟩
  set ρ := r / 2
  have hρ0 : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  have hP : A.pointRieszProjection 1 = rieszDivergentProj k := by
    rw [LinearPMap.pointRieszProjection_eq_circleCycle hiso_ball hρ0 hρr,
      LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
    have htr : ∀ s ∈ Cycle.trace (circleCycle 1 ρ), s ≠ 1 ∧ s ≠ μ := by
      intro s hs
      rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere] at hs
      refine ⟨fun h ↦ by linarith [(show dist s 1 = 0 by simp [h])], fun h ↦ ?_⟩
      subst h
      rw [dist_comm, hdist] at hs
      linarith
    have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • A.resolvent s) (circleCycle 1 ρ) =
        Cycle.integral (fun s ↦ (s - 1)⁻¹ • rieszDivergentProj k +
            (s - μ)⁻¹ • (1 - rieszDivergentProj k)) (circleCycle 1 ρ) :=
      Cycle.integral_congr fun s hs ↦ by
        rw [one_smul]
        exact resolvent_rieszDivergentFamily_eq (htr s hs).1 (htr s hs).2
    have hc1 : ContinuousOn (fun s ↦ (s - 1)⁻¹ • rieszDivergentProj k)
        (Cycle.trace (circleCycle 1 ρ)) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
        sub_ne_zero.mpr (htr s hs).1).smul continuousOn_const
    have hc2 : ContinuousOn (fun s ↦ (s - μ)⁻¹ • (1 - rieszDivergentProj k))
        (Cycle.trace (circleCycle 1 ρ)) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
        sub_ne_zero.mpr (htr s hs).2).smul continuousOn_const
    have hI0 : Cycle.integral (fun s ↦ (s - 1)⁻¹) (circleCycle 1 ρ) =
        2 * (Real.pi : ℂ) * Complex.I := by
      rw [Cycle.integral_circleCycle]
      exact circleIntegral.integral_sub_center_inv 1 hρ0.ne'
    have hI1 : Cycle.integral (fun s ↦ (s - μ)⁻¹) (circleCycle 1 ρ) = 0 := by
      have h := Cycle.windingNumber_eq_integral_of_not_mem_trace (circleCycle 1 ρ)
        (fun h ↦ (htr μ h).2 rfl)
      rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
        (by rw [dist_comm, hdist]; exact hρr)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left
        (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
    rw [hcongr, Cycle.integral_add hc1 hc2, Cycle.integral_smul_const, Cycle.integral_smul_const,
      hI0, hI1, zero_smul, add_zero, smul_smul,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  refine ⟨⟨hiso, fun x ↦ ?_⟩, hP⟩
  rw [hP]
  have hmul : rieszDivergentFamily k * rieszDivergentProj k = rieszDivergentProj k := by
    rw [rieszDivergentFamily, rieszDivergentProj, twoBlockL2_mul_same]
    congr 1 <;> ring
  have hx : A ⟨rieszDivergentProj k x, Submodule.mem_top⟩ =
      (1 : ℂ) • rieszDivergentProj k x := by
    rw [one_smul]
    change rieszDivergentFamily k (rieszDivergentProj k x) = rieszDivergentProj k x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def]
    exact DFunLike.congr_fun hmul x
  have hmem := A.mem_graph ⟨rieszDivergentProj k x, Submodule.mem_top⟩
  rw [hx] at hmem
  exact hmem

private lemma subsetProd_rieszDivergentProj_apply (N : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    ContinuousLinearMap.subsetProd rieszDivergentProj rieszDivergentProj_commute
        (Finset.range N) x j =
      if j / 2 < N then
        if j % 2 = 0 then x (2 * (j / 2)) + ((j / 2 : ℕ) + 2 : ℂ) * x (2 * (j / 2) + 1)
        else 0
      else x j := by
  revert j
  induction N with
  | zero => intro j; simp
  | succ N ih =>
    intro j
    rw [Finset.range_add_one, ContinuousLinearMap.subsetProd_insert _ _ _
      Finset.notMem_range_self, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      rieszDivergentProj, twoBlockL2_apply]
    by_cases hj0 : j = 2 * N
    · subst hj0
      have hmod : (2 * N) % 2 = 0 := by omega
      have hdiv : (2 * N) / 2 = N := by omega
      have hnot1 : ¬ (2 * N + 1) / 2 < N := by omega
      rw [ih (2 * N), ih (2 * N + 1)]
      simp [hmod, hdiv, hnot1]
    · by_cases hj1 : j = 2 * N + 1
      · subst hj1
        have hdiv : (2 * N + 1) / 2 = N := by omega
        simp [hdiv]
      · have hiff : j / 2 < N + 1 ↔ j / 2 < N := by omega
        rw [ih j]
        simp [hj0, hj1, hiff]

private noncomputable def divergentL2TestVec : lp (fun _ : ℕ ↦ ℂ) 2 where
  val j := if j % 2 = 0 then 0 else ((j / 2 : ℕ) + 2 : ℂ)⁻¹
  property := by
    change Memℓp (fun j : ℕ ↦ if j % 2 = 0 then (0 : ℂ) else ((j / 2 : ℕ) + 2 : ℂ)⁻¹) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    have hcomp : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j / 2 : ℕ) + 2 : ℝ) ^ 2) := by
      have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
        have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
          simp
        exact (summable_nat_add_iff 2).mpr h2 |>.congr fun k ↦ by
          simp only [Nat.cast_add, Nat.cast_ofNat]
      have heven : Summable (fun k : ℕ ↦ (1 : ℝ) / (((2 * k) / 2 : ℕ) + 2 : ℝ) ^ 2) :=
        hbase.congr fun k ↦ by simp [Nat.mul_div_right k zero_lt_two]
      have hodd : Summable (fun k : ℕ ↦ (1 : ℝ) / (((2 * k + 1) / 2 : ℕ) + 2 : ℝ) ^ 2) :=
        hbase.congr fun k ↦ by simp [show (2 * k + 1) / 2 = k by omega]
      exact Summable.even_add_odd heven hodd
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hcomp
    simp only [ENNReal.toReal_ofNat]
    split_ifs
    · simp only [norm_zero, Real.rpow_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact div_nonneg zero_le_one (by positivity)
    · have hpos : (0 : ℝ) < (j / 2 : ℕ) + 2 := by positivity
      rw [show (((j / 2 : ℕ) + 2 : ℂ) : ℂ) = (((j / 2 : ℕ) + 2 : ℝ) : ℂ) by push_cast; ring,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, Real.rpow_two, inv_pow, one_div]

/-- Infinite commuting family counterexample: on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N})$, there exists a uniformly bounded ($\|T_k\| \le 3$) pairwise commuting
sequence of operators $(T_k)_{k \in \mathbb{N}}$, each having a simple spectral pole at $1$ with
point Riesz projection $P_k$, such that the finite products $\prod_{k < N} P_k$ diverge strongly
on a vector $x \in \ell^2(\mathbb{N})$ and in operator norm ($\|\prod_{k < N} P_k\| \ge \sqrt{N}$).
-/
theorem counterexample_infinite_rieszProduct_diverges :
    ∃ (T : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hcomm : ∀ i j, Commute (T i) (T j)),
      (∀ k, ‖T k‖ ≤ 3) ∧
      (∀ k, ((T k).toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1) ∧
      ∃ x : lp (fun _ : ℕ ↦ ℂ) 2,
        let P : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
          fun k ↦ ((T k).toLinearMap.toPMap ⊤).pointRieszProjection 1
        let hP : ∀ i j, Commute (P i) (P j) :=
          fun i j ↦ commute_pointRieszProjection_of_commute (hcomm i j) 1 1
        Filter.Tendsto (fun N : ℕ ↦ ‖ContinuousLinearMap.subsetProd P hP (Finset.range N) x‖)
          Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun N : ℕ ↦ ‖ContinuousLinearMap.subsetProd P hP (Finset.range N)‖)
          Filter.atTop Filter.atTop := by
  refine ⟨rieszDivergentFamily, rieszDivergentFamily_commute, norm_rieszDivergentFamily_le,
    fun k ↦ (pointRieszProjection_rieszDivergentFamily k).1, divergentL2TestVec, ?_⟩
  intro P hP
  have hPeval : ∀ k, P k = rieszDivergentProj k :=
    fun k ↦ (pointRieszProjection_rieszDivergentFamily k).2
  have hprod_eq : ∀ N : ℕ, ContinuousLinearMap.subsetProd P hP (Finset.range N) =
      ContinuousLinearMap.subsetProd rieszDivergentProj rieszDivergentProj_commute
        (Finset.range N) := fun N ↦ by
    refine Finset.noncommProd_congr rfl (fun k _ ↦ hPeval k) _
  have hval : ∀ N k : ℕ, k < N →
      ContinuousLinearMap.subsetProd P hP (Finset.range N) divergentL2TestVec (2 * k) = 1 :=
    fun N k hk ↦ by
      rw [hprod_eq N, subsetProd_rieszDivergentProj_apply]
      have hdiv : (2 * k) / 2 = k := by omega
      have hmod : (2 * k) % 2 = 0 := by omega
      have hx0 : divergentL2TestVec (2 * k) = 0 := by
        simp [divergentL2TestVec, hmod]
      have hx1 : divergentL2TestVec (2 * k + 1) = ((k : ℂ) + 2)⁻¹ := by
        have hdiv1 : (2 * k + 1) / 2 = k := by omega
        change (if (2 * k + 1) % 2 = 0 then (0 : ℂ) else (((2 * k + 1) / 2 : ℕ) + 2 : ℂ)⁻¹) = _
        simp [hdiv1]
      have hk_ne : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
      simp only [hdiv, hk, ↓reduceIte, hmod, hx0, hx1, zero_add]
      exact mul_inv_cancel₀ hk_ne
  have hnorm_sq : ∀ N : ℕ,
      (N : ℝ) ≤ ‖ContinuousLinearMap.subsetProd P hP (Finset.range N) divergentL2TestVec‖ ^ 2 :=
    fun N ↦ by
      let y := ContinuousLinearMap.subsetProd P hP (Finset.range N) divergentL2TestVec
      have hsum_le : ∑ j ∈ Finset.image (fun k : ℕ ↦ 2 * k) (Finset.range N), ‖y j‖ ^ 2 ≤
          ‖y‖ ^ 2 := by
        have htsum := (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) y).ge
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at htsum
        have hs : Summable (fun j : ℕ ↦ ‖y j‖ ^ 2) := by
          simpa using (lp.memℓp y).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        exact (hs.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans htsum
      have hsum_eq : ∑ j ∈ Finset.image (fun k : ℕ ↦ 2 * k) (Finset.range N), ‖y j‖ ^ 2 =
          (N : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        calc ∑ k ∈ Finset.range N, ‖y (2 * k)‖ ^ 2
            = ∑ k ∈ Finset.range N, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [hval N k (Finset.mem_range.mp hk), norm_one, one_pow]
          _ = (N : ℝ) := by simp
      linarith
  have hx_tend : Filter.Tendsto
      (fun N : ℕ ↦ ‖ContinuousLinearMap.subsetProd P hP (Finset.range N) divergentL2TestVec‖)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro C
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max C 0 ^ 2)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hsq : max C 0 ^ 2 ≤
        ‖ContinuousLinearMap.subsetProd P hP (Finset.range N) divergentL2TestVec‖ ^ 2 :=
      hN₀.le.trans (le_trans (Nat.cast_le.mpr hN) (hnorm_sq N))
    have hnorm := (sq_le_sq₀ (le_max_right C 0) (norm_nonneg _)).mp hsq
    exact (le_max_left C 0).trans hnorm
  have hnorm_tend : Filter.Tendsto
      (fun N : ℕ ↦ ‖ContinuousLinearMap.subsetProd P hP (Finset.range N)‖)
      Filter.atTop Filter.atTop := by
    by_cases hzero : divergentL2TestVec = 0
    · exfalso
      have h := hnorm_sq 1
      simp only [hzero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Nat.cast_one] at h
      linarith
    · have hx_pos : 0 < ‖divergentL2TestVec‖ := norm_pos_iff.mpr hzero
      have hbound : ∀ N : ℕ,
          ‖ContinuousLinearMap.subsetProd P hP (Finset.range N) divergentL2TestVec‖ /
            ‖divergentL2TestVec‖ ≤
            ‖ContinuousLinearMap.subsetProd P hP (Finset.range N)‖ := fun N ↦
        (div_le_iff₀ hx_pos).mpr (ContinuousLinearMap.le_opNorm _ _)
      exact Filter.tendsto_atTop_mono hbound (hx_tend.atTop_div_const hx_pos)
  exact ⟨hx_tend, hnorm_tend⟩

end RieszErrataCounterexamples

end RieszProductTheorem

end Papers.arxiv_2508_10650
