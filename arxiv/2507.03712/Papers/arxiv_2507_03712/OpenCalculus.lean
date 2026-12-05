module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Open-Domain Calculus, Index Reduction, Smoothness, and Secant Continuity

Open-domain chain rules, index-reduction equivalences on `IsOpen U`, `ContDiffOn` regularity of the
index-1 and index-2 algebraic right-hand sides `index1ZDot` and `index2ZDot`, open-domain secant
identities and continuity, terminal-time differentiability of the Hessenberg secant operator along
piecewise-linear BDF-1 interpolants, and Hessenberg-to-index-1 reduction.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology

/-! ### 1. Open-Domain Chain Rules and Reduced-ODE Equivalences -/

section OpenChainRules
variable {n m k : ℕ}

private noncomputable def daeLiftFstCLM (n m : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0

private noncomputable def daeCompFstCLM (n m : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] E) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) E).flip (daeLiftFstCLM n m)

private noncomputable def daeEvalTimeCLM (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] E) →L[ℝ] E :=
  ContinuousLinearMap.apply ℝ E (0, 0, 1)

private theorem hessenbergFDerivY_eq_on_open
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp : p ∈ U) :
    hessenbergFDerivY g p.1 p.2.2 =
      daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
          g q.1 q.2.2) p) := by
  have hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g q.1 q.2.2) p :=
    (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, p.2.1, p.2.2))
      (daeLiftFstCLM n m) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (p.2.1, p.2.2) p.1)
  rw [hessenbergFDerivY_def]
  exact (hdiff.hasFDerivAt.comp p.1 hin).fderiv

private theorem hessenbergFDerivT_eq_on_open
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp : p ∈ U) :
    hessenbergFDerivT g p.1 p.2.2 =
      daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
          g q.1 q.2.2) p) := by
  have hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g q.1 q.2.2) p :=
    (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hin : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, (1 : ℝ)) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  rw [hessenbergFDerivT_def]
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2.2 hin).deriv

private theorem fderiv_snd_zero_of_const_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → E}
    {y : EuclideanSpace ℝ (Fin n)} {z z' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (y, z, t))
    (hconst : ∀ s : ℝ, Ψ (y, z + s • z', t) = Ψ (y, z, t)) :
    fderiv ℝ Ψ (y, z, t) (0, z', 0) = 0 := by
  have hin : HasDerivAt (fun s : ℝ ↦ (y, z + s • z', t)) (0, z', (0 : ℝ)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ z + s • z')
        ((0 : EuclideanSpace ℝ (Fin m)) + (1 : ℝ) • z') 0 :=
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const z')
    rw [zero_add, one_smul] at h2
    exact (hasDerivAt_const (0 : ℝ) y).prodMk (h2.prodMk (hasDerivAt_const (0 : ℝ) t))
  have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ (y, z, t)) (y, z + (0 : ℝ) • z', t) := by
    simpa using hΨ.hasFDerivAt
  have hc : (Ψ ∘ fun s : ℝ ↦ (y, z + s • z', t)) = fun _ ↦ Ψ (y, z, t) := funext hconst
  have hd0 := (hΨ0.comp_hasDerivAt (0 : ℝ) hin).deriv
  rw [hc, deriv_const] at hd0
  exact hd0.symm

private theorem eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : ℝ → E} {φ' : E} (hzero : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s = 0) (hd : HasDerivAt φ φ' t) :
    φ' = 0 := by
  have hu := uniqueDiffOn_Icc hT t ht
  rw [← hd.hasDerivWithinAt.derivWithin hu, ((hasDerivWithinAt_const t (Set.Icc 0 T) (0 : E)).congr
    (fun s hs ↦ hzero s hs) (hzero t ht)).derivWithin hu]

private theorem eq_zero_on_Icc_of_hasDerivAt_zero_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {φ : ℝ → E} (h0 : φ 0 = 0)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt φ 0 s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, φ t = 0 := fun t ht ↦ by
  have hdiff : DifferentiableOn ℝ φ (Set.Icc 0 T) :=
    fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
  have hfderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, fderivWithin ℝ φ (Set.Icc 0 T) s = 0 := fun s hs ↦ by
    have hfw : HasFDerivWithinAt φ (0 : ℝ →L[ℝ] E) (Set.Icc 0 T) s := by
      simpa using (hd s hs).hasFDerivAt.hasFDerivWithinAt
    exact hfw.fderivWithin (uniqueDiffOn_Icc hT s hs)
  rw [Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) T) hdiff hfderiv ht
    ⟨le_rfl, hT.le⟩, h0]

/-- Open-domain chain rule for `t ↦ F (y t) (z t) t` at a point `(y t, z t, t) ∈ U`. -/
theorem hasDerivAt_comp_dae_on
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    {y' : EuclideanSpace ℝ (Fin n)} {z' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (htU : (y t, z t, t) ∈ U) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ F (y s) (z s) s)
      (daeFDerivY F (y t) (z t) t y' + daeFDerivZ F (y t) (z t) t z' +
        daeFDerivT F (y t) (z t) t) t := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (y t, z t, t)) (y t, z t, t) :=
    ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds htU)).hasFDerivAt
  let D := fderiv ℝ Φ (y t, z t, t)
  have hin₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, z t, t))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) (y t) :=
    (hasFDerivAt_id (y t)).prodMk (hasFDerivAt_const (z t, t) (y t))
  have hin₂ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ (y t, v, t))
      ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0)) (z t) :=
    (hasFDerivAt_const (y t) (z t)).prodMk
      ((hasFDerivAt_id (z t)).prodMk (hasFDerivAt_const t (z t)))
  have hin₃ : HasDerivAt (fun s : ℝ ↦ (y t, z t, s)) (0, 0, (1 : ℝ)) t :=
    (hasDerivAt_const t (y t)).prodMk ((hasDerivAt_const t (z t)).prodMk (hasDerivAt_id t))
  have hy_eq : daeFDerivY F (y t) (z t) t y' = D (y', 0, 0) := by
    rw [daeFDerivY_def]; exact DFunLike.congr_fun (hΦ.comp (y t) hin₁).fderiv y'
  have hz_eq : daeFDerivZ F (y t) (z t) t z' = D (0, z', 0) := by
    rw [daeFDerivZ_def]; exact DFunLike.congr_fun (hΦ.comp (z t) hin₂).fderiv z'
  have ht_eq : daeFDerivT F (y t) (z t) t = D (0, 0, 1) := by
    rw [daeFDerivT_def]; exact (hΦ.comp_hasDerivAt t hin₃).deriv
  have hcurve : HasDerivAt (fun s : ℝ ↦ (y s, z s, s)) (y', z', (1 : ℝ)) t :=
    hy.prodMk (hz.prodMk (hasDerivAt_id t))
  have hsum : D (y', z', 1) = D (y', 0, 0) + D (0, z', 0) + D (0, 0, 1) := by
    rw [← D.map_add, ← D.map_add]; congr 1; simp
  rw [hy_eq, hz_eq, ht_eq, ← hsum]
  exact hΦ.comp_hasDerivAt t hcurve

/-- Along a differentiable solution of `IsSemiExplicitDAESol` remaining in an open set `U` where
`g` is `C^1` and `g_z` is invertible, `\dot{z}(t) = index1ZDot f g (y t) (z t) t`. -/
theorem deriv_z_eq_index1ZDot_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (htU : (y t, z t, t) ∈ U) (hy : DifferentiableAt ℝ y t) (hz : DifferentiableAt ℝ z t)
    (hsol : IsSemiExplicitDAESol f g T y z) (hunit : IsUnit (daeFDerivZ g (y t) (z t) t)) :
    deriv z t = index1ZDot f g (y t) (z t) t := by
  have hd := hasDerivAt_comp_dae_on hU hg htU hy.hasDerivAt hz.hasDerivAt
  have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_open hT ht (fun s hs ↦ (hsol s hs).2) hd
  rw [(hsol t ht).1] at hzero
  have heq : daeFDerivZ g (y t) (z t) t (deriv z t) =
      -(daeFDerivY g (y t) (z t) t (f (y t) (z t) t) + daeFDerivT g (y t) (z t) t) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm, add_left_comm] using hzero)
  have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) (deriv z t)
  change Ring.inverse (daeFDerivZ g (y t) (z t) t) (daeFDerivZ g (y t) (z t) t (deriv z t)) =
    deriv z t at hinv
  rw [← hinv, heq, map_neg, ← index1ZDot_def]

/-- Open-domain equivalence between a semi-explicit index-1 DAE and its index-reduced ODE system
for trajectories `(y t, z t, t) ∈ U`. -/
theorem isSemiExplicitDAESol_iff_reducedODE_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {T : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t)) :
    IsSemiExplicitDAESol f g T y z ↔
      IsConsistentIndex1IC g (y 0) (z 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          deriv y t = f (y t) (z t) t ∧ deriv z t = index1ZDot f g (y t) (z t) t := by
  refine ⟨fun hsol ↦ ⟨(hsol 0 ⟨le_rfl, hT.le⟩).2, fun t ht ↦
    ⟨(hsol t ht).1,
      deriv_z_eq_index1ZDot_on hU hT ht hg (hmem t ht) (hy t ht) (hz t ht) hsol (hunit t ht)⟩⟩,
    fun ⟨hic, hode⟩ ↦ ?_⟩
  have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, g (y t) (z t) t = 0 := by
    refine eq_zero_on_Icc_of_hasDerivAt_zero_open hT hic fun s hs ↦ ?_
    have hd := hasDerivAt_comp_dae_on hU hg (hmem s hs) (hy s hs).hasDerivAt (hz s hs).hasDerivAt
    rw [(hode s hs).1, (hode s hs).2, index1ZDot_def, map_neg] at hd
    have hmul := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hunit s hs))
      (daeFDerivY g (y s) (z s) s (f (y s) (z s) s) + daeFDerivT g (y s) (z s) s)
    change daeFDerivZ g (y s) (z s) s (Ring.inverse (daeFDerivZ g (y s) (z s) s)
        (daeFDerivY g (y s) (z s) s (f (y s) (z s) s) + daeFDerivT g (y s) (z s) s)) =
      daeFDerivY g (y s) (z s) s (f (y s) (z s) s) + daeFDerivT g (y s) (z s) s at hmul
    rw [hmul] at hd; convert hd using 1; abel
  exact fun t ht ↦ ⟨(hode t ht).1, hg_zero t ht⟩

/-- Open-domain first-order chain rule for `t ↦ g (y t) t` at `(y t, z t, t) ∈ U`. -/
theorem hasDerivAt_comp_hessenberg_on
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    {y' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (htU : (y t, z t, t) ∈ U) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ g (y s) s)
      (hessenbergFDerivY g (y t) t y' + hessenbergFDerivT g (y t) t) t := by
  have hd := hasDerivAt_comp_dae_on (F := fun u (_ : EuclideanSpace ℝ (Fin m)) s ↦ g u s)
    (z := fun _ ↦ z t) hU hg htU hy (hasDerivAt_const t (z t))
  simpa [daeFDerivY_def, daeFDerivZ_def, daeFDerivT_def, hessenbergFDerivY_def,
    hessenbergFDerivT_def] using hd

/-- Open-domain hidden constraint `g_y(y(t), t) f(y(t), z(t), t) + g_t(y(t), t) = 0` along a
Hessenberg DAE solution in `U`. -/
theorem hessenberg_hidden_constraint_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {T : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hsol : IsHessenbergDAESol f g T y z) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      hessenbergFDerivY g (y t) t (f (y t) (z t) t) + hessenbergFDerivT g (y t) t = 0 :=
  fun t ht ↦ by
    have hd := hasDerivAt_comp_hessenberg_on hU hg (hmem t ht) (hy t ht).hasDerivAt
    rw [(hsol t ht).1] at hd
    exact eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_open hT ht (fun s hs ↦ (hsol s hs).2) hd

/-- Open-domain second-order chain rule for the Hessenberg hidden-constraint expression. -/
theorem hasDerivAt_hessenberg_hidden_lhs_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    (hg : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    {z' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (htU : (y t, z t, t) ∈ U)
    (hy : HasDerivAt y (f (y t) (z t) t) t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ hessenbergFDerivY g (y s) s (f (y s) (z s) s) + hessenbergFDerivT g (y s) s)
      ((hessenbergFDerivYY g (y t) t (f (y t) (z t) t)) (f (y t) (z t) t) +
        (hessenbergFDerivY g (y t) t) (daeFDerivY f (y t) (z t) t (f (y t) (z t) t)) +
        (hessenbergFDerivY g (y t) t) (daeFDerivZ f (y t) (z t) t z') +
        (2 : ℝ) • (hessenbergFDerivYT g (y t) t (f (y t) (z t) t)) +
        (hessenbergFDerivY g (y t) t) (daeFDerivT f (y t) (z t) t) +
        hessenbergFDerivTT g (y t) t) t := by
  let Φg : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ g p.1 p.2.2
  have hg1 : ContDiffOn ℝ 1 Φg U := hg.of_le (by norm_num)
  have hΦg'_cd : ContDiffAt ℝ 1 (fderiv ℝ Φg) (y t, z t, t) :=
    (hg.contDiffAt (hU.mem_nhds htU)).fderiv_right (m := 1) (by norm_num)
  have hΦg'_diff : DifferentiableAt ℝ (fderiv ℝ Φg) (y t, z t, t) :=
    hΦg'_cd.differentiableAt one_ne_zero
  have hgy_cd : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        hessenbergFDerivY g p.1 p.2.2) (y t, z t, t) :=
    ((daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))).contDiff.contDiffAt.comp (y t, z t, t)
      hΦg'_cd).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds htU) fun _ hp ↦
        hessenbergFDerivY_eq_on_open hU hg1 hp)
  have hgt_cd : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        hessenbergFDerivT g p.1 p.2.2) (y t, z t, t) :=
    ((daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))).contDiff.contDiffAt.comp
      (y t, z t, t) hΦg'_cd).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds htU) fun _ hp ↦
        hessenbergFDerivT_eq_on_open hU hg1 hp)
  have hin₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, z t, t))
      (daeLiftFstCLM n m) (y t) :=
    (hasFDerivAt_id (y t)).prodMk (hasFDerivAt_const (z t, t) (y t))
  have hin₃ : HasDerivAt (fun s : ℝ ↦ (y t, z t, s)) (0, 0, (1 : ℝ)) t :=
    (hasDerivAt_const t (y t)).prodMk ((hasDerivAt_const t (z t)).prodMk (hasDerivAt_id t))
  have hcurve : HasDerivAt (fun s : ℝ ↦ (y s, z s, s))
      (f (y t) (z t) t, z', (1 : ℝ)) t := hy.prodMk (hz.prodMk (hasDerivAt_id t))
  have hgy_deriv : HasDerivAt (fun s ↦ hessenbergFDerivY g (y s) s)
      (hessenbergFDerivYY g (y t) t (f (y t) (z t) t) + hessenbergFDerivYT g (y t) t) t := by
    let ΨY := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      hessenbergFDerivY g p.1 p.2.2
    have hΨY : HasFDerivAt ΨY (fderiv ℝ ΨY (y t, z t, t)) (y t, z t, t) :=
      (hgy_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hYY : hessenbergFDerivYY g (y t) t (f (y t) (z t) t) =
        fderiv ℝ ΨY (y t, z t, t) (f (y t) (z t) t, 0, 0) := by
      rw [hessenbergFDerivYY_def]
      exact DFunLike.congr_fun (hΨY.comp (y t) hin₁).fderiv (f (y t) (z t) t)
    have hYT : hessenbergFDerivYT g (y t) t = fderiv ℝ ΨY (y t, z t, t) (0, 0, 1) := by
      rw [hessenbergFDerivYT_def]; exact (hΨY.comp_hasDerivAt t hin₃).deriv
    have hΨY_z : fderiv ℝ ΨY (y t, z t, t) (0, z', 0) = 0 :=
      fderiv_snd_zero_of_const_snd (hgy_cd.differentiableAt one_ne_zero) fun _ ↦ rfl
    have hsum : fderiv ℝ ΨY (y t, z t, t) (f (y t) (z t) t, z', 1) =
        fderiv ℝ ΨY (y t, z t, t) (f (y t) (z t) t, 0, 0) +
          fderiv ℝ ΨY (y t, z t, t) (0, 0, 1) := by
      have hvec : (f (y t) (z t) t, z', (1 : ℝ)) =
          (f (y t) (z t) t, 0, 0) + (0, z', 0) + (0, 0, 1) := by simp
      rw [hvec, map_add, map_add, hΨY_z, add_zero]
    rw [hYY, hYT, ← hsum]
    exact hΨY.comp_hasDerivAt t hcurve
  have hgt_deriv : HasDerivAt (fun s ↦ hessenbergFDerivT g (y s) s)
      (hessenbergFDerivYT g (y t) t (f (y t) (z t) t) + hessenbergFDerivTT g (y t) t) t := by
    let ΨT := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      hessenbergFDerivT g p.1 p.2.2
    have hΨT : HasFDerivAt ΨT (fderiv ℝ ΨT (y t, z t, t)) (y t, z t, t) :=
      (hgt_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hTY : fderiv ℝ ΨT (y t, z t, t) (f (y t) (z t) t, 0, 0) =
        hessenbergFDerivYT g (y t) t (f (y t) (z t) t) := by
      have hlhs : fderiv ℝ (fun u ↦ hessenbergFDerivT g u t) (y t) =
          (daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))).comp
            ((fderiv ℝ (fderiv ℝ Φg) (y t, z t, t)).comp (daeLiftFstCLM n m)) := by
        have hev : (fun u ↦ hessenbergFDerivT g u t) =ᶠ[𝓝 (y t)]
            fun u ↦ daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))
              (fderiv ℝ Φg (u, z t, t)) := by
          filter_upwards [hin₁.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with u hu
          exact hessenbergFDerivT_eq_on_open hU hg1 hu
        rw [hev.fderiv_eq]
        exact ((daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp
          (y t) (hΦg'_diff.hasFDerivAt.comp (y t) hin₁)).fderiv
      have hrhs : hessenbergFDerivYT g (y t) t =
          daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))
            (fderiv ℝ (fderiv ℝ Φg) (y t, z t, t) (0, 0, 1)) := by
        have hev : (fun s ↦ hessenbergFDerivY g (y t) s) =ᶠ[𝓝 t]
            fun s ↦ daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))
              (fderiv ℝ Φg (y t, z t, s)) := by
          filter_upwards [hin₃.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with s hs
          exact hessenbergFDerivY_eq_on_open hU hg1 hs
        rw [hessenbergFDerivYT_def, hev.deriv_eq]
        exact ((daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp_hasDerivAt t
          (hΦg'_diff.hasFDerivAt.comp_hasDerivAt t hin₃)).deriv
      have hcomp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ΨT (u, z t, t))
          ((fderiv ℝ ΨT (y t, z t, t)).comp (daeLiftFstCLM n m)) (y t) := by
        simpa [Function.comp_def] using hΨT.comp (y t) hin₁
      have heq1 : fderiv ℝ ΨT (y t, z t, t) (f (y t) (z t) t, 0, 0) =
          fderiv ℝ (fun u ↦ hessenbergFDerivT g u t) (y t) (f (y t) (z t) t) :=
        (DFunLike.congr_fun hcomp.fderiv (f (y t) (z t) t)).symm
      rw [heq1, hlhs, hrhs]
      change fderiv ℝ (fderiv ℝ Φg) (y t, z t, t) (f (y t) (z t) t, 0, 0) (0, 0, 1) =
        fderiv ℝ (fderiv ℝ Φg) (y t, z t, t) (0, 0, 1) (f (y t) (z t) t, 0, 0)
      exact ((hg.contDiffAt (hU.mem_nhds htU)).isSymmSndFDerivAt (by simp)).eq
        (f (y t) (z t) t, 0, 0) (0, 0, 1)
    have hTT : hessenbergFDerivTT g (y t) t = fderiv ℝ ΨT (y t, z t, t) (0, 0, 1) := by
      rw [hessenbergFDerivTT_def]; exact (hΨT.comp_hasDerivAt t hin₃).deriv
    have hΨT_z : fderiv ℝ ΨT (y t, z t, t) (0, z', 0) = 0 :=
      fderiv_snd_zero_of_const_snd (hgt_cd.differentiableAt one_ne_zero) fun _ ↦ rfl
    have hsum : fderiv ℝ ΨT (y t, z t, t) (f (y t) (z t) t, z', 1) =
        fderiv ℝ ΨT (y t, z t, t) (f (y t) (z t) t, 0, 0) +
          fderiv ℝ ΨT (y t, z t, t) (0, 0, 1) := by
      have hvec : (f (y t) (z t) t, z', (1 : ℝ)) =
          (f (y t) (z t) t, 0, 0) + (0, z', 0) + (0, 0, 1) := by simp
      rw [hvec, map_add, map_add, hΨT_z, add_zero]
    rw [← hTY, hTT, ← hsum]
    exact hΨT.comp_hasDerivAt t hcurve
  have hcomb := (hgy_deriv.clm_apply (hasDerivAt_comp_dae_on hU hf htU hy hz)).add hgt_deriv
  convert hcomb using 1; simp only [add_apply, map_add, two_smul]; abel

/-- Open-domain equivalence between a Hessenberg index-2 DAE and its index-reduced ODE system for
trajectories `(y t, z t, t) ∈ U`. -/
theorem isHessenbergDAESol_iff_reducedODE_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    (hg : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) :
    IsHessenbergDAESol f g T y z ↔
      IsConsistentIndex2IC f g (y 0) (z 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          deriv y t = f (y t) (z t) t ∧ deriv z t = index2ZDot f g (y t) (z t) t := by
  have hg1 : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U :=
    hg.of_le (by norm_num)
  refine ⟨fun hsol ↦ ⟨⟨(hsol 0 ⟨le_rfl, hT.le⟩).2,
    hessenberg_hidden_constraint_on hU hT hg1 hmem hy hsol 0 ⟨le_rfl, hT.le⟩⟩,
    fun t ht ↦ ?_⟩, fun ⟨⟨hg0, hhid0⟩, hode⟩ ↦ ?_⟩
  · refine ⟨(hsol t ht).1, ?_⟩
    have hy_t : HasDerivAt y (f (y t) (z t) t) t := by
      rw [← (hsol t ht).1]; exact (hy t ht).hasDerivAt
    have hd := hasDerivAt_hessenberg_hidden_lhs_on hU hf hg (hmem t ht) hy_t (hz t ht).hasDerivAt
    have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_open hT ht
      (hessenberg_hidden_constraint_on hU hT hg1 hmem hy hsol) hd
    let M := (hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)
    let rhs := (hessenbergFDerivYY g (y t) t (f (y t) (z t) t)) (f (y t) (z t) t) +
      (hessenbergFDerivY g (y t) t) (daeFDerivY f (y t) (z t) t (f (y t) (z t) t)) +
      (2 : ℝ) • (hessenbergFDerivYT g (y t) t (f (y t) (z t) t)) +
      (hessenbergFDerivY g (y t) t) (daeFDerivT f (y t) (z t) t) + hessenbergFDerivTT g (y t) t
    have heq : M (deriv z t) = -rhs := by
      refine eq_neg_of_add_eq_zero_left ?_
      change hessenbergFDerivY g (y t) t (daeFDerivZ f (y t) (z t) t (deriv z t)) + rhs = 0
      dsimp only [rhs]; rw [← hzero]; abel
    have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel M (hunit t ht)) (deriv z t)
    change Ring.inverse M (M (deriv z t)) = deriv z t at hinv
    rw [← hinv, heq, map_neg]; rfl
  · have hhid_zero : ∀ t ∈ Set.Icc (0 : ℝ) T,
        hessenbergFDerivY g (y t) t (f (y t) (z t) t) + hessenbergFDerivT g (y t) t = 0 := by
      refine eq_zero_on_Icc_of_hasDerivAt_zero_open hT hhid0 fun s hs ↦ ?_
      have hy_s : HasDerivAt y (f (y s) (z s) s) s := by
        rw [← (hode s hs).1]; exact (hy s hs).hasDerivAt
      have hd := hasDerivAt_hessenberg_hidden_lhs_on hU hf hg (hmem s hs) hy_s (hz s hs).hasDerivAt
      let M := (hessenbergFDerivY g (y s) s).comp (daeFDerivZ f (y s) (z s) s)
      let rhs := (hessenbergFDerivYY g (y s) s (f (y s) (z s) s)) (f (y s) (z s) s) +
        (hessenbergFDerivY g (y s) s) (daeFDerivY f (y s) (z s) s (f (y s) (z s) s)) +
        (2 : ℝ) • (hessenbergFDerivYT g (y s) s (f (y s) (z s) s)) +
        (hessenbergFDerivY g (y s) s) (daeFDerivT f (y s) (z s) s) + hessenbergFDerivTT g (y s) s
      have hM : hessenbergFDerivY g (y s) s (daeFDerivZ f (y s) (z s) s (deriv z s)) = -rhs := by
        change M (deriv z s) = -rhs; rw [(hode s hs).2, index2ZDot_def, map_neg]
        have hmul := DFunLike.congr_fun (Ring.mul_inverse_cancel M (hunit s hs)) rhs
        change M (Ring.inverse M rhs) = rhs at hmul; rw [hmul]
      rw [hM] at hd; convert hd using 1; dsimp only [rhs]; abel
    have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, g (y t) t = 0 := by
      refine eq_zero_on_Icc_of_hasDerivAt_zero_open hT hg0 fun s hs ↦ ?_
      have hd := hasDerivAt_comp_hessenberg_on hU hg1 (hmem s hs) (hy s hs).hasDerivAt
      rwa [(hode s hs).1, hhid_zero s hs] at hd
    exact fun t ht ↦ ⟨(hode t ht).1, hg_zero t ht⟩

end OpenChainRules

/-! ### 2. Open-Domain Smoothness of `index1ZDot` and `index2ZDot` -/

section OpenSmoothness
variable {n m k : ℕ}

private theorem contDiffAt_daeFDerivY_of_open
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      daeFDerivY F p.1 p.2.1 p.2.2) p₀ := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have heq : ∀ p ∈ U, daeFDerivY F p.1 p.2.1 p.2.2 =
      daeCompFstCLM n m (EuclideanSpace ℝ (Fin k)) (fderiv ℝ Φ p) :=
    fun p hp ↦ by
      have hdiff : DifferentiableAt ℝ Φ p :=
        ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
      have hin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, p.2.1, p.2.2))
          (daeLiftFstCLM n m) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (p.2.1, p.2.2) p.1)
      rw [daeFDerivY_def]; exact (hdiff.hasFDerivAt.comp p.1 hin).fderiv
  have hΦ' := (hF.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (m := 1) (by norm_num)
  exact ((daeCompFstCLM n m (EuclideanSpace ℝ (Fin k))).contDiff.contDiffAt.comp p₀
    hΦ').congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)

private theorem contDiffAt_daeFDerivZ_of_open
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      daeFDerivZ F p.1 p.2.1 p.2.2) p₀ := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  let ιZ : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0)
  let cZ : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
      (EuclideanSpace ℝ (Fin k))).flip ιZ
  have heq : ∀ p ∈ U, daeFDerivZ F p.1 p.2.1 p.2.2 = cZ (fderiv ℝ Φ p) := fun p hp ↦ by
    have hdiff : DifferentiableAt ℝ Φ p :=
      ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
    have hin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ (p.1, v, p.2.2)) ιZ p.2.1 :=
      (hasFDerivAt_const p.1 p.2.1).prodMk
        ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1))
    rw [daeFDerivZ_def]; exact (hdiff.hasFDerivAt.comp p.2.1 hin).fderiv
  have hΦ' := (hF.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (m := 1) (by norm_num)
  exact (cZ.contDiff.contDiffAt.comp p₀ hΦ').congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)

private theorem contDiffAt_daeFDerivT_of_open
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      daeFDerivT F p.1 p.2.1 p.2.2) p₀ := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have heq : ∀ p ∈ U, daeFDerivT F p.1 p.2.1 p.2.2 =
      daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin k)) (fderiv ℝ Φ p) :=
    fun p hp ↦ by
      have hdiff : DifferentiableAt ℝ Φ p :=
        ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
      have hin : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, (1 : ℝ)) p.2.2 :=
        (hasDerivAt_const p.2.2 p.1).prodMk
          ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
      rw [daeFDerivT_def]; exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2.2 hin).deriv
  have hΦ' := (hF.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (m := 1) (by norm_num)
  exact ((daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin k))).contDiff.contDiffAt.comp p₀
    hΦ').congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)

private theorem contDiffAt_hessenbergFDerivY_of_open
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      hessenbergFDerivY g p.1 p.2.2) p₀ :=
  contDiffAt_daeFDerivY_of_open (F := fun u (_ : EuclideanSpace ℝ (Fin m)) s ↦ g u s) hU hg hp₀

private theorem contDiffAt_hessenbergFDerivYY_of_open
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 3
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      hessenbergFDerivYY g p.1 p.2.2) p₀ := by
  let Φg : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ g p.1 p.2.2
  let cYY := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (daeCompFstCLM n m (EuclideanSpace ℝ (Fin m)))).comp
    (daeCompFstCLM n m ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin m)))
  have heq : ∀ p ∈ U, hessenbergFDerivYY g p.1 p.2.2 = cYY (fderiv ℝ (fderiv ℝ Φg) p) :=
    fun p hp ↦ by
      have hdiff' : DifferentiableAt ℝ (fderiv ℝ Φg) p :=
        (((hg.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 2) (by norm_num)).differentiableAt
          (by norm_num))
      have hin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, p.2.1, p.2.2))
          (daeLiftFstCLM n m) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (p.2.1, p.2.2) p.1)
      have hev : (fun u ↦ hessenbergFDerivY g u p.2.2) =ᶠ[𝓝 p.1]
          fun u ↦ daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))
            (fderiv ℝ Φg (u, p.2.1, p.2.2)) := by
        filter_upwards [hin.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with u hu
        exact hessenbergFDerivY_eq_on_open hU (hg.of_le (by norm_num)) hu
      rw [hessenbergFDerivYY_def, hev.fderiv_eq]
      exact ((daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp p.1
        (hdiff'.hasFDerivAt.comp p.1 hin)).fderiv
  have hΦg'' := ((hg.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (m := 2)
    (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact (cYY.contDiff.contDiffAt.comp p₀ hΦg'').congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)

private theorem contDiffAt_hessenbergFDerivYT_of_open
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 3
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      hessenbergFDerivYT g p.1 p.2.2) p₀ := by
  let Φg : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ g p.1 p.2.2
  let cYT := (daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))).comp
    (daeEvalTimeCLM (n := n) (m := m)
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin m)))
  have heq : ∀ p ∈ U, hessenbergFDerivYT g p.1 p.2.2 = cYT (fderiv ℝ (fderiv ℝ Φg) p) :=
    fun p hp ↦ by
      have hdiff' : DifferentiableAt ℝ (fderiv ℝ Φg) p :=
        (((hg.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 2) (by norm_num)).differentiableAt
          (by norm_num))
      have hin : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, (1 : ℝ)) p.2.2 :=
        (hasDerivAt_const p.2.2 p.1).prodMk
          ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
      have hev : (fun s ↦ hessenbergFDerivY g p.1 s) =ᶠ[𝓝 p.2.2]
          fun s ↦ daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))
            (fderiv ℝ Φg (p.1, p.2.1, s)) := by
        filter_upwards [hin.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with s hs
        exact hessenbergFDerivY_eq_on_open hU (hg.of_le (by norm_num)) hs
      rw [hessenbergFDerivYT_def, hev.deriv_eq]
      exact ((daeCompFstCLM n m (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp_hasDerivAt p.2.2
        (hdiff'.hasFDerivAt.comp_hasDerivAt p.2.2 hin)).deriv
  have hΦg'' := ((hg.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (m := 2)
    (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact (cYT.contDiff.contDiffAt.comp p₀ hΦg'').congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)

private theorem contDiffAt_hessenbergFDerivTT_of_open
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 3
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ} (hp₀ : p₀ ∈ U) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      hessenbergFDerivTT g p.1 p.2.2) p₀ := by
  let Φg : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ g p.1 p.2.2
  let cTT := (daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))).comp
    (daeEvalTimeCLM (n := n) (m := m)
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin m)))
  have heq : ∀ p ∈ U, hessenbergFDerivTT g p.1 p.2.2 = cTT (fderiv ℝ (fderiv ℝ Φg) p) :=
    fun p hp ↦ by
      have hdiff' : DifferentiableAt ℝ (fderiv ℝ Φg) p :=
        (((hg.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 2) (by norm_num)).differentiableAt
          (by norm_num))
      have hin : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, (1 : ℝ)) p.2.2 :=
        (hasDerivAt_const p.2.2 p.1).prodMk
          ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
      have hev : (fun s ↦ hessenbergFDerivT g p.1 s) =ᶠ[𝓝 p.2.2]
          fun s ↦ daeEvalTimeCLM (n := n) (m := m) (EuclideanSpace ℝ (Fin m))
            (fderiv ℝ Φg (p.1, p.2.1, s)) := by
        filter_upwards [hin.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with s hs
        exact hessenbergFDerivT_eq_on_open hU (hg.of_le (by norm_num)) hs
      rw [hessenbergFDerivTT_def, hev.deriv_eq]
      exact ((daeEvalTimeCLM (n := n) (m :=
        m) (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp_hasDerivAt
        p.2.2 (hdiff'.hasFDerivAt.comp_hasDerivAt p.2.2 hin)).deriv
  have hΦg'' := ((hg.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (m := 2)
    (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact (cTT.contDiff.contDiffAt.comp p₀ hΦg'').congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)

private theorem contDiffAt_ringInverse_of_isUnit {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x₀ : X} {f : X → E →L[ℝ] E} (hf : ContDiffAt ℝ 1 f x₀) (hu : IsUnit (f x₀)) :
    ContDiffAt ℝ 1 (fun p ↦ Ring.inverse (f p)) x₀ := by
  have hinv_at : ContDiffAt ℝ 1 (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (f x₀) := by
    rw [← hu.unit_spec]
    exact contDiffAt_ringInverse ℝ hu.unit
  exact hinv_at.comp x₀ hf

/-- Open-domain `C^1` regularity of `index1ZDot` when `f` is `C^1`, `g` is `C^2`, and `g_z` is
invertible on `U`. -/
theorem contDiffOn_index1ZDot
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    (hg : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) U)
    (hunit : ∀ p ∈ U, IsUnit (daeFDerivZ g p.1 p.2.1 p.2.2)) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index1ZDot f g p.1 p.2.1 p.2.2) U := by
  rw [hU.contDiffOn_iff]
  intro p₀ hp₀
  have hgy := contDiffAt_daeFDerivY_of_open hU hg hp₀
  have hgz := contDiffAt_daeFDerivZ_of_open hU hg hp₀
  have hgt := contDiffAt_daeFDerivT_of_open hU hg hp₀
  have hf₀ := hf.contDiffAt (hU.mem_nhds hp₀)
  have hinv := contDiffAt_ringInverse_of_isUnit hgz (hunit p₀ hp₀)
  have hrhs := (hgy.clm_apply hf₀).add hgt
  simpa [index1ZDot_def] using (hinv.clm_apply hrhs).neg

/-- Open-domain `C^1` regularity of `index2ZDot` when `f` is `C^2`, `g` is `C^3`, and `g_y ∘ f_z`
is invertible on `U`. -/
theorem contDiffOn_index2ZDot
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    (hg : ContDiffOn ℝ 3
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    (hunit : ∀ p ∈ U,
      IsUnit ((hessenbergFDerivY g p.1 p.2.2).comp (daeFDerivZ f p.1 p.2.1 p.2.2))) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index2ZDot f g p.1 p.2.1 p.2.2) U := by
  rw [hU.contDiffOn_iff]
  intro p₀ hp₀
  have hg2 : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U :=
    hg.of_le (by norm_num)
  have hgy := contDiffAt_hessenbergFDerivY_of_open hU hg2 hp₀
  have hgyy := contDiffAt_hessenbergFDerivYY_of_open hU hg hp₀
  have hgyt := contDiffAt_hessenbergFDerivYT_of_open hU hg hp₀
  have hgtt := contDiffAt_hessenbergFDerivTT_of_open hU hg hp₀
  have hf₀ := (hf.contDiffAt (hU.mem_nhds hp₀)).of_le (m := 1) (by norm_num)
  have hfy := contDiffAt_daeFDerivY_of_open hU hf hp₀
  have hfz := contDiffAt_daeFDerivZ_of_open hU hf hp₀
  have hft := contDiffAt_daeFDerivT_of_open hU hf hp₀
  have hM : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      (hessenbergFDerivY g p.1 p.2.2).comp (daeFDerivZ f p.1 p.2.1 p.2.2)) p₀ :=
    hgy.clm_comp hfz
  have hinv := contDiffAt_ringInverse_of_isUnit hM (hunit p₀ hp₀)
  have hrhs := (((((hgyy.clm_apply hf₀).clm_apply hf₀).add
    (hgy.clm_apply (hfy.clm_apply hf₀))).add
    ((contDiffAt_const (c := (2 : ℝ))).smul (hgyt.clm_apply hf₀))).add
    (hgy.clm_apply hft)).add hgtt
  simpa [index2ZDot_def] using (hinv.clm_apply hrhs).neg

end OpenSmoothness

/-! ### 3. Open-Domain Secant Identities, Continuity, and BDF-1 Differentiability -/

section OpenSecants
variable {n m k : ℕ}

private theorem continuousOn_parametric_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → E}
    (hK : ContinuousOn (Function.uncurry K) (S ×ˢ Set.uIcc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..b, K t s) S := by
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.uIcc a b := fun s ↦ by
    rw [Set.uIcc_of_le hab]
    exact ⟨le_max_left a _, max_le hab (min_le_left b s)⟩
  have hclamp_eq : ∀ s ∈ Set.uIcc a b, clamp s = s := fun s hs ↦ by
    rw [Set.uIcc_of_le hab] at hs
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hcont_sub : Continuous (fun p : S × ℝ ↦ K p.1.1 (clamp p.2)) :=
    hK.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hclamp_cont.comp continuous_snd)) fun p ↦ ⟨p.1.2, hclamp_mem p.2⟩
  have hcont_int : Continuous (fun t : S ↦ ∫ s in a..b, K t.1 (clamp s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_sub a b
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont_int.congr fun t ↦ ?_
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [hclamp_eq s hs]

private theorem continuousOn_secantSeg {T : ℝ}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ (secantPoint (y q.1) (Y q.1) q.2, secantPoint (z q.1) (Z q.1) q.2, q.1))
      (Set.Icc 0 T ×ˢ Set.uIcc 0 1) := by
  have hfst : ContinuousOn (fun q : ℝ × ℝ ↦ q.1) (Set.Icc 0 T ×ˢ Set.uIcc 0 1) :=
    continuousOn_fst
  have hsnd : ContinuousOn (fun q : ℝ × ℝ ↦ q.2) (Set.Icc 0 T ×ˢ Set.uIcc 0 1) :=
    continuousOn_snd
  have hmap1 : Set.MapsTo (fun q : ℝ × ℝ ↦ q.1) (Set.Icc 0 T ×ˢ Set.uIcc 0 1) (Set.Icc 0 T) :=
    fun _ hq ↦ hq.1
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ secantPoint (y q.1) (Y q.1) q.2)
      (Set.Icc 0 T ×ˢ Set.uIcc 0 1) := by
    simp_rw [secantPoint_def]
    exact (hsnd.smul (hy.comp hfst hmap1)).add
      ((continuousOn_const.sub hsnd).smul (hY.comp hfst hmap1))
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ secantPoint (z q.1) (Z q.1) q.2)
      (Set.Icc 0 T ×ˢ Set.uIcc 0 1) := by
    simp_rw [secantPoint_def]
    exact (hsnd.smul (hz.comp hfst hmap1)).add
      ((continuousOn_const.sub hsnd).smul (hZ.comp hfst hmap1))
  exact h1.prodMk (h2.prodMk hfst)

/-- Exact two-state secant identity on an open domain `U` containing the line segment between
`(y(t), z(t), t)` and `(Y(t), Z(t), t)`. -/
theorem secantBarFst_add_secantBarSnd_apply_sub_on
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) :
    secantBarFst F y Y z Z t (y t - Y t) + secantBarSnd F y Y z Z t (z t - Z t) =
      F (y t) (z t) t - F (Y t) (Z t) t := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) :=
    fun u v ↦ F u v t
  let ι : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).prod
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).prod 0)
  let cIn : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin k)) →L[ℝ]
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
      (EuclideanSpace ℝ (Fin k))).flip ι
  have hΦ_diff : ∀ p ∈ U, DifferentiableAt ℝ Φ p :=
    fun p hp ↦ ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp))
  have hφ_eq : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      (q.1, q.2, t) ∈ U → fderiv ℝ (Function.uncurry φ) q = cIn (fderiv ℝ Φ (q.1, q.2, t)) :=
    fun q hq ↦ by
      have hin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (w.1, w.2, t)) ι q :=
        (hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).prodMk (hasFDerivAt_const t q))
      exact ((hΦ_diff (q.1, q.2, t) hq).hasFDerivAt.comp q hin).fderiv
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (Function.uncurry φ)
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s) := fun s hs ↦ by
    have hin : DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ (w.1, w.2, t))
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s) :=
      differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const t))
    exact (hΦ_diff _ (hseg s hs)).comp (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s) hin
  have hpath : ContinuousOn
      (fun s : ℝ ↦ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)) (Set.Icc 0 1) :=
    ((continuous_secantPoint (y t) (Y t)).prodMk
      ((continuous_secantPoint (z t) (Z t)).prodMk continuous_const)).continuousOn
  have hcont : ContinuousOn
      (fun s ↦ fderiv ℝ (Function.uncurry φ)
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s)) (Set.Icc 0 1) := by
    refine (cIn.continuous.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp hpath hseg)).congr fun s hs ↦ ?_
    exact hφ_eq (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s) (hseg s hs)
  rw [secantBarFst_def, secantBarSnd_def]
  exact secantFDerivFst_add_secantFDerivSnd_apply_sub hdiff hcont

/-- Continuity of `secantBarFst F y Y z Z` on `[0, T]` when the secant segments stay in an open
set `U` on which `F` is `C^1`. -/
theorem continuousOn_secantBarFst_on
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) :
    ContinuousOn (secantBarFst F y Y z Z) (Set.Icc 0 T) := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  let ιY : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0
  let cY : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
      (EuclideanSpace ℝ (Fin k))).flip ιY
  have hΦ_diff : ∀ p ∈ U, DifferentiableAt ℝ Φ p :=
    fun p hp ↦ ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp))
  let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    fun q ↦ (secantPoint (y q.1) (Y q.1) q.2, secantPoint (z q.1) (Z q.1) q.2, q.1)
  have hγ_maps : Set.MapsTo γ (Set.Icc 0 T ×ˢ Set.uIcc 0 1) U := by
    intro q hq; rw [Set.uIcc_of_le zero_le_one] at hq; exact hseg q.1 hq.1 q.2 hq.2
  have hkern : ContinuousOn (Function.uncurry fun t s ↦
      fderiv ℝ (fun u ↦ F u (secantPoint (z t) (Z t) s) t) (secantPoint (y t) (Y t) s))
      (Set.Icc 0 T ×ˢ Set.uIcc 0 1) := by
    refine (cY.continuous.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp
        (continuousOn_secantSeg hy hY hz hZ) hγ_maps)).congr fun q hq ↦ ?_
    have hin : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, secantPoint (z q.1) (Z q.1) q.2, q.1)) ιY
        (secantPoint (y q.1) (Y q.1) q.2) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact ((hΦ_diff (γ q) (hγ_maps hq)).hasFDerivAt.comp
      (secantPoint (y q.1) (Y q.1) q.2) hin).fderiv
  exact (continuousOn_parametric_intervalIntegral_of_continuousOn zero_le_one hkern).congr
    fun t _ ↦ by rw [secantBarFst_def, secantFDerivFst_def]

/-- Continuity of `secantBarSnd F y Y z Z` on `[0, T]` when the secant segments stay in an open
set `U` on which `F` is `C^1`. -/
theorem continuousOn_secantBarSnd_on
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) :
    ContinuousOn (secantBarSnd F y Y z Z) (Set.Icc 0 T) := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  let ιZ : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0)
  let cZ : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
      (EuclideanSpace ℝ (Fin k))).flip ιZ
  have hΦ_diff : ∀ p ∈ U, DifferentiableAt ℝ Φ p :=
    fun p hp ↦ ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp))
  let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    fun q ↦ (secantPoint (y q.1) (Y q.1) q.2, secantPoint (z q.1) (Z q.1) q.2, q.1)
  have hγ_maps : Set.MapsTo γ (Set.Icc 0 T ×ˢ Set.uIcc 0 1) U := by
    intro q hq; rw [Set.uIcc_of_le zero_le_one] at hq; exact hseg q.1 hq.1 q.2 hq.2
  have hkern : ContinuousOn (Function.uncurry fun t s ↦
      fderiv ℝ (fun v ↦ F (secantPoint (y t) (Y t) s) v t) (secantPoint (z t) (Z t) s))
      (Set.Icc 0 T ×ˢ Set.uIcc 0 1) := by
    refine (cZ.continuous.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp
        (continuousOn_secantSeg hy hY hz hZ) hγ_maps)).congr fun q hq ↦ ?_
    have hin : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin m) ↦ (secantPoint (y q.1) (Y q.1) q.2, v, q.1)) ιZ
        (secantPoint (z q.1) (Z q.1) q.2) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    exact ((hΦ_diff (γ q) (hγ_maps hq)).hasFDerivAt.comp
      (secantPoint (z q.1) (Z q.1) q.2) hin).fderiv
  exact (continuousOn_parametric_intervalIntegral_of_continuousOn zero_le_one hkern).congr
    fun t _ ↦ by rw [secantBarSnd_def, secantFDerivSnd_def]

/-- Continuity of `secantBarHessenberg g y Y` on `[0, T]` when the secant segments stay in an
open set `U` on which `g` is `C^1`. -/
theorem continuousOn_secantBarHessenberg_on
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) U)
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ U) :
    ContinuousOn (secantBarHessenberg g y Y) (Set.Icc 0 T) := by
  let π : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ :=
    fun p ↦ (p.1, p.2.2)
  have hπ_cd : ContDiff ℝ 1 π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hU' : IsOpen (π ⁻¹' U) := hU.preimage hπ_cd.continuous
  have hg' : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ ↦ g p.1 p.2.2)
      (π ⁻¹' U) :=
    hg.comp hπ_cd.contDiffOn (fun _ hp ↦ hp)
  have hcont := continuousOn_secantBarFst_on
    (F := fun u (_ : EuclideanSpace ℝ (Fin 0)) s ↦ g u s) hU' hg' hy hY
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 0))))
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 0))))
    (fun t ht s hs ↦ hseg t ht s hs)
  refine hcont.congr fun t _ ↦ ?_
  rw [secantBarFst_def, secantBarHessenberg_def, secantFDerivFst_const_snd]

/-- Convexity preserves membership of the joint secant segment `(secantPoint (y t) (Y t) s,
secantPoint (z t) (Z t) s, t)` in `U` for all `s ∈ [0, 1]`. -/
theorem secantSegment_mem_of_convex
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : Convex ℝ U)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hyz : (y t, z t, t) ∈ U) (hYZ : (Y t, Z t, t) ∈ U) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U := by
  intro s hs
  have hmem := hU hyz hYZ hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  have heq : s • (y t, z t, t) + (1 - s) • (Y t, Z t, t) =
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change s * t + (1 - s) * t = t
    ring
  rwa [heq] at hmem

/-- Uniform tube lemma along a continuous trajectory in an open set `U`: for any continuous
`(y, z)` with `(y(t), z(t), t) ∈ U` on `[0, T]`, sufficiently small `L^∞` perturbations `(Y, Z)`
keep the entire joint secant segment inside `U`. -/
theorem exists_pos_secantSegment_mem_of_mem_Icc
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U) :
    ∃ δ > 0, ∀ (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖Y t - y t‖ < δ ∧ ‖Z t - z t‖ < δ) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    fun t ↦ (y t, z t, t)
  have hK : IsCompact (γ '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hy.prodMk (hz.prodMk continuousOn_id))
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU
    (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)
  refine ⟨δ, hδ, fun Y Z hYZ t ht s hs ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨γ t, Set.mem_image_of_mem γ ht, ?_⟩
  have hle₁ : ‖secantPoint (y t) (Y t) s - y t‖ ≤ ‖Y t - y t‖ := by
    have hsub : secantPoint (y t) (Y t) s - y t = (1 - s) • (Y t - y t) := by
      rw [secantPoint_def]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hs.1)
  have hle₂ : ‖secantPoint (z t) (Z t) s - z t‖ ≤ ‖Z t - z t‖ := by
    have hsub : secantPoint (z t) (Z t) s - z t = (1 - s) • (Z t - z t) := by
      rw [secantPoint_def]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hs.1)
  simp only [γ, Prod.dist_eq, dist_self, max_lt_iff]
  simp only [dist_eq_norm]
  exact ⟨hle₁.trans_lt (hYZ t ht).1, hle₂.trans_lt (hYZ t ht).2, hδ⟩

/-- Open-domain differentiability of `t ↦ secantBarHessenberg g y (bdf1Interp T YNodes) t` at the
terminal endpoint `t = T` (`0 < T`, `0 < N`). -/
theorem differentiableAt_secantBarHessenberg_bdf1_on
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hg : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContDiff ℝ 1 y)
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y T) (bdf1Interp T YNodes T) s, T) ∈ U) :
    DifferentiableAt ℝ (fun t ↦ secantBarHessenberg g y (bdf1Interp T YNodes) t) T := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let nodes : Fin (m' + 2) → ℝ := fun k ↦ uniformNode 0 T (m' + 1) k
  let a := nodes (Fin.last m').castSucc
  let b := nodes (Fin.last (m' + 1))
  have hmono := strictMono_uniformNode hT (Nat.succ_pos m')
  have hb_eq : b = T := by
    dsimp only [b, nodes]; rw [Fin.val_last]; exact uniformNode_self 0 T (Nat.succ_ne_zero m')
  have ha_lt_T : a < T := hb_eq ▸ hmono (Fin.castSucc_lt_last (Fin.last m'))
  let Y_aff : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    YNodes (Fin.last m').castSucc +
      ((t - a) / (b - a)) • (YNodes (Fin.last (m' + 1)) - YNodes (Fin.last m').castSucc)
  have hY_eq : ∀ t : ℝ, a < t → bdf1Interp T YNodes t = Y_aff t := fun t ht ↦ by
    rw [bdf1Interp_def, piecewiseLinearInterp_succ]
    simp only [nodes, a, b, Y_aff, not_le.mpr ht, ↓reduceIte]
  have hev : (fun t ↦ secantBarHessenberg g y (bdf1Interp T YNodes) t) =ᶠ[𝓝 T]
      fun t ↦ secantBarHessenberg g y Y_aff t := by
    filter_upwards [isOpen_Ioi.mem_nhds ha_lt_T] with t ht
    rw [secantBarHessenberg_def, secantBarHessenberg_def, hY_eq t ht]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  let π : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ :=
    fun p ↦ (p.1, p.2.2)
  let ι : EuclideanSpace ℝ (Fin n) × ℝ →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    fun p ↦ (p.1, 0, p.2)
  have hπ_cd : ContDiff ℝ 2 π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hι_cd : ContDiff ℝ 1 ι := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hU' : IsOpen (π ⁻¹' U) := hU.preimage hπ_cd.continuous
  have hg' : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2)
      (π ⁻¹' U) :=
    hg.comp hπ_cd.contDiffOn (fun _ hp ↦ hp)
  have hgy_cd : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ hessenbergFDerivY g p.1 p.2) U := by
    rw [hU.contDiffOn_iff]
    intro p₀ hp₀
    exact (contDiffAt_hessenbergFDerivY_of_open
      (g := g) hU' hg' hp₀).comp p₀ hι_cd.contDiffAt
  have hquot : ContDiff ℝ 1 (fun t : ℝ ↦ (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  have hY_aff_cd : ContDiff ℝ 1 Y_aff :=
    contDiff_const.add (hquot.smul contDiff_const)
  let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q ↦ (secantPoint (y q.1) (Y_aff q.1) q.2, q.1)
  have hpath_cd : ContDiff ℝ 1 γ := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ secantPoint (y q.1) (Y_aff q.1) q.2) := by
      simp_rw [secantPoint_def]
      exact (contDiff_snd.smul (hy.comp contDiff_fst)).add
        ((contDiff_const.sub contDiff_snd).smul (hY_aff_cd.comp contDiff_fst))
    exact h1.prodMk contDiff_fst
  have hpre_open : IsOpen (γ ⁻¹' U) := hU.preimage hpath_cd.continuous
  have hsub_prod : {T} ×ˢ Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' U := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    change γ (t, s) ∈ U
    dsimp only [γ]
    rw [← hY_eq t ha_lt_T]
    exact hseg s hs
  have hnhds : γ ⁻¹' U ∈ 𝓝 T ×ˢ 𝓝ˢ (Set.Icc (0 : ℝ) 1) := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq isCompact_Icc]
    exact hpre_open.mem_nhdsSet.mpr hsub_prod
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hnhds
  have hmaps : Set.MapsTo γ (u ×ˢ Set.uIcc (0 : ℝ) 1) U := fun q hq ↦
    huv ⟨hq.1, subset_of_mem_nhdsSet hv
      (by simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hq.2)⟩
  have hkern_cd : ContDiffOn ℝ 1 (Function.uncurry fun t s ↦
      fderiv ℝ (fun u ↦ g u t) (secantPoint (y t) (Y_aff t) s)) (u ×ˢ Set.uIcc (0 : ℝ) 1) :=
    hgy_cd.comp hpath_cd.contDiffOn hmaps
  have hhd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := T)
    (a := (0 : ℝ)) (b := 1) hu hkern_cd
  simpa only [secantBarHessenberg_def, secantFDeriv_def] using hhd.differentiableAt

/-- Differentiability of `t ↦ secantBarHessenberg g y (bdf1Interp T YNodes) t` at the terminal
endpoint `t = T` (`0 < T`, `0 < N`). -/
theorem differentiableAt_secantBarHessenberg_bdf1
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContDiff ℝ 1 y)
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun t ↦ secantBarHessenberg g y (bdf1Interp T YNodes) t) T :=
  differentiableAt_secantBarHessenberg_bdf1_on isOpen_univ hT hN hg.contDiffOn hy YNodes
    fun _ _ ↦ Set.mem_univ _

/-- Exact single-state Hessenberg secant identity on an open domain `U` containing the secant
segment between `(y(t), t)` and `(Y(t), t)`. -/
theorem secantBarHessenberg_apply_sub_on
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) U)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (secantPoint (y t) (Y t) s, t) ∈ U) :
    secantBarHessenberg g y Y t (y t - Y t) = g (y t) t - g (Y t) t := by
  let π : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦ (p.1, p.2.2)
  have hπ_cd : ContDiff ℝ 1 π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hg' : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ ↦ g p.1 p.2.2)
      (π ⁻¹' U) := hg.comp hπ_cd.contDiffOn (fun _ hp ↦ hp)
  have h := secantBarFst_add_secantBarSnd_apply_sub_on
    (F := fun u (_ : EuclideanSpace ℝ (Fin 0)) s ↦ g u s) (hU.preimage hπ_cd.continuous) hg'
    (y := y) (Y := Y) (z := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)))
    (Z := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0))) hseg
  rw [secantBarFst_def, secantFDerivFst_const_snd, ← secantBarHessenberg_def,
    sub_self, map_zero, add_zero] at h
  exact h

private theorem norm_intervalIntegral_sub_const_lt_on {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {h : ℝ → G} {c : G} {ε : ℝ} (hε : 0 < ε)
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h s - c‖ ≤ ε / 2) :
    ‖(∫ s in (0 : ℝ)..1, h s) - c‖ < ε := by
  have hi : IntervalIntegrable h volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have heq : (∫ s in (0 : ℝ)..1, h s) - (∫ _ in (0 : ℝ)..1, c) = ∫ s in (0 : ℝ)..1, (h s - c) :=
    (intervalIntegral.integral_sub hi intervalIntegrable_const).symm
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at heq; rw [heq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε / 2)
    fun s hs ↦ by rw [Set.uIoc_of_le zero_le_one] at hs; exact hbound s ⟨hs.1.le, hs.2⟩
  linarith [show |(1 : ℝ) - 0| = 1 by norm_num]

/-- Uniform compact-interval approximation of `secantBarFst` and `secantBarSnd` on an open domain
`U` containing `(Y t, Z t, t)` for all `t ∈ [0, T]`. -/
theorem exists_pos_forall_mem_Icc_norm_secantBar_sub_lt_on
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin n)} {Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (Y t, Z t, t) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖secantBarFst F y Y z Z t - daeFDerivY F (Y t) (Z t) t‖ < ε ∧
          ‖secantBarSnd F y Y z Z t - daeFDerivZ F (Y t) (Z t) t‖ < ε) := by
  obtain ⟨δ₁, hδ₁, hseg_mem⟩ := exists_pos_secantSegment_mem_of_mem_Icc hU hY hZ hmem
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have hΦ_diff : ∀ p ∈ U, DifferentiableAt ℝ Φ p :=
    fun p hp ↦ (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  let ι₁ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0
  let ι₂ : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0)
  let D₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    fun p ↦ (fderiv ℝ Φ p).comp ι₁
  let D₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    fun p ↦ (fderiv ℝ Φ p).comp ι₂
  have hD₁_eq : ∀ {u v t}, (u, v, t) ∈ U → fderiv ℝ (fun u' ↦ F u' v t) u = D₁ (u, v, t) :=
    fun {u v t} hp ↦ by
      have hin : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin n) ↦ (u', v, t)) ι₁ u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const (v, t) u)
      exact ((hΦ_diff (u, v, t) hp).hasFDerivAt.comp u hin).fderiv
  have hD₂_eq : ∀ {u v t}, (u, v, t) ∈ U → fderiv ℝ (fun v' ↦ F u v' t) v = D₂ (u, v, t) :=
    fun {u v t} hp ↦ by
      have hin : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin m) ↦ (u, v', t)) ι₂ v :=
        (hasFDerivAt_const u v).prodMk
          ((hasFDerivAt_id v).prodMk (hasFDerivAt_const t v))
      exact ((hΦ_diff (u, v, t) hp).hasFDerivAt.comp v hin).fderiv
  let c₁ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
    (EuclideanSpace ℝ (Fin k))).flip ι₁
  let c₂ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
    (EuclideanSpace ℝ (Fin k))).flip ι₂
  have hΦ'_cont : ContinuousOn (fderiv ℝ Φ) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hD₁_cont : ContinuousOn D₁ U := c₁.continuous.comp_continuousOn hΦ'_cont
  have hD₂_cont : ContinuousOn D₂ U := c₂.continuous.comp_continuousOn hΦ'_cont
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ := fun t ↦ (Y t, Z t, t)
  have hK : IsCompact (γ '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hY.prodMk (hZ.prodMk continuousOn_id))
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt (fun p ↦ (D₁ p, D₂ p))
      (fun p hp ↦ by
        rcases hp with ⟨t, ht, rfl⟩
        exact (hD₁_cont.prodMk hD₂_cont).continuousAt (hU.mem_nhds (hmem t ht)))
      (Metric.dist_mem_uniformity (half_pos hε)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y z hyz ↦ ?_⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U := by
    intro t ht s hs
    have hyz₁ : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖y r - Y r‖ < δ₁ ∧ ‖z r - Z r‖ < δ₁ := fun r hr ↦
      ⟨(hyz r hr).1.trans_le (min_le_left _ _), (hyz r hr).2.trans_le (min_le_left _ _)⟩
    have hpt := hseg_mem y z hyz₁ t ht (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
    have h1 : secantPoint (Y t) (y t) (1 - s) = secantPoint (y t) (Y t) s := by
      rw [secantPoint_def, secantPoint_def, sub_sub_cancel, add_comm]
    have h2 : secantPoint (Z t) (z t) (1 - s) = secantPoint (z t) (Z t) s := by
      rw [secantPoint_def, secantPoint_def, sub_sub_cancel, add_comm]
    rwa [h1, h2] at hpt
  refine ⟨hseg, fun t ht ↦ ?_⟩
  obtain ⟨hy_lt, hz_lt⟩ := hyz t ht
  let σ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    fun s ↦ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)
  have hσ_cont : Continuous σ :=
    (continuous_secantPoint (y t) (Y t)).prodMk
      ((continuous_secantPoint (z t) (Z t)).prodMk continuous_const)
  have hσ_maps : Set.MapsTo σ (Set.Icc 0 1) U := fun s hs ↦ hseg t ht s hs
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖D₁ (σ s) - D₁ (γ t)‖ ≤ ε / 2 ∧ ‖D₂ (σ s) - D₂ (γ t)‖ ≤ ε / 2 := fun s hs ↦ by
    have hdist : dist (γ t) (σ s) < δ₂ := by
      simp only [γ, σ, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by rw [dist_comm, dist_eq_norm]
                exact (norm_secantPoint_sub_right_le (y t) (Y t) hs).trans_lt
                  (hy_lt.trans_le (min_le_right _ _)),
             by rw [dist_comm, dist_eq_norm]
                exact (norm_secantPoint_sub_right_le (z t) (Z t) hs).trans_lt
                  (hz_lt.trans_le (min_le_right _ _)), hδ₂⟩
    have hd := hδ₂_prop hdist (Set.mem_image_of_mem γ ht)
    change dist (D₁ (γ t), D₂ (γ t)) (D₁ (σ s), D₂ (σ s)) < ε / 2 at hd
    rw [Prod.dist_eq, max_lt_iff] at hd
    have hd1 := hd.1; have hd2 := hd.2
    rw [dist_comm, dist_eq_norm] at hd1 hd2; exact ⟨hd1.le, hd2.le⟩
  have hfst_eq : secantBarFst F y Y z Z t = ∫ s in (0 : ℝ)..1, D₁ (σ s) := by
    rw [secantBarFst_def, secantFDerivFst_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact hD₁_eq (hseg t ht s hs)
  have hsnd_eq : secantBarSnd F y Y z Z t = ∫ s in (0 : ℝ)..1, D₂ (σ s) := by
    rw [secantBarSnd_def, secantFDerivSnd_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact hD₂_eq (hseg t ht s hs)
  rw [hfst_eq, hsnd_eq, daeFDerivY_def, daeFDerivZ_def, hD₁_eq (hmem t ht), hD₂_eq (hmem t ht)]
  exact ⟨norm_intervalIntegral_sub_const_lt_on hε (hD₁_cont.comp hσ_cont.continuousOn hσ_maps)
      fun s hs ↦ (hpt s hs).1,
    norm_intervalIntegral_sub_const_lt_on hε (hD₂_cont.comp hσ_cont.continuousOn hσ_maps)
      fun s hs ↦ (hpt s hs).2⟩

/-- Uniform compact-interval approximation of `secantBarHessenberg` on an open domain `U`
containing `(Y t, t)` for all `t ∈ [0, T]`. -/
theorem exists_pos_forall_mem_Icc_norm_secantBarHessenberg_sub_lt_on
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) U)
    {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin n)} (hY : ContinuousOn Y (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (Y t, t) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1, (secantPoint (y t) (Y t) s, t) ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖secantBarHessenberg g y Y t - hessenbergFDerivY g (Y t) t‖ < ε) := by
  let π : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦ (p.1, p.2.2)
  have hπ_cd : ContDiff ℝ 1 π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hg' : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ ↦ g p.1 p.2.2)
      (π ⁻¹' U) := hg.comp hπ_cd.contDiffOn (fun _ hp ↦ hp)
  obtain ⟨δ, hδ, happrox⟩ := exists_pos_forall_mem_Icc_norm_secantBar_sub_lt_on
    (F := fun u (_ : EuclideanSpace ℝ (Fin 0)) s ↦ g u s) (hU.preimage hπ_cd.continuous) hg' hY
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 0)))) hmem hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have h := happrox y (fun _ ↦ 0) fun t ht ↦ ⟨hy t ht, by simpa using hδ⟩
  refine ⟨h.1, fun t ht ↦ ?_⟩
  simpa only [secantBarFst_def, secantFDerivFst_const_snd, ← secantBarHessenberg_def,
    daeFDerivY_def, ← hessenbergFDerivY_def] using (h.2 t ht).1

end OpenSecants

/-! ### 4. Hessenberg-to-Index-1 Reduction -/

section HessenbergToIndex1
variable {n m : ℕ}

/-- Hidden algebraic constraint `g_y(y, t) f(y, z, t) + g_t(y, t)` obtained by differentiating
the Hessenberg index-2 constraint `g(y, t) = 0` once with respect to time. -/
noncomputable def hessenbergHiddenG
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  hessenbergFDerivY g y t (f y z t) + hessenbergFDerivT g y t

/-- Definitional formula for `hessenbergHiddenG`. -/
theorem hessenbergHiddenG_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hessenbergHiddenG f g y z t =
      hessenbergFDerivY g y t (f y z t) + hessenbergFDerivT g y t := rfl

/-- Partial Fréchet derivative with respect to `z` of the Hessenberg hidden constraint
`g_y(y, t) f(y, z, t) + g_t(y, t)` on an open domain `U`. -/
theorem daeFDerivZ_hessenbergHidden_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    {y : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (htU : (y, z, t) ∈ U) :
    daeFDerivZ (fun u v s ↦ hessenbergFDerivY g u s (f u v s) + hessenbergFDerivT g u s)
        y z t =
      (hessenbergFDerivY g y t).comp (daeFDerivZ f y z t) := by
  let Φf : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ f p.1 p.2.1 p.2.2
  have hΦf : DifferentiableAt ℝ Φf (y, z, t) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds htU)
  have hin : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ (y, v, t)) z :=
    (differentiableAt_const (c := y)).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const (c := t)))
  have hfz : DifferentiableAt ℝ (fun v ↦ f y v t) z :=
    (hΦf.comp z hin : DifferentiableAt ℝ (Φf ∘ fun v : EuclideanSpace ℝ (Fin m) ↦ (y, v, t)) z)
  have hd := ((hessenbergFDerivY g y t).hasFDerivAt.comp z hfz.hasFDerivAt).add_const
    (hessenbergFDerivT g y t)
  rw [daeFDerivZ_def, daeFDerivZ_def]
  exact hd.fderiv

/-- Invertibility equivalence for the algebraic Jacobian of the Hessenberg hidden-constraint
index-1 reformulation on an open domain `U`. -/
theorem isUnit_daeFDerivZ_hessenbergHidden_iff_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    {y : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (htU : (y, z, t) ∈ U) :
    IsUnit (daeFDerivZ
      (fun u v s ↦ hessenbergFDerivY g u s (f u v s) + hessenbergFDerivT g u s) y z t) ↔
      IsUnit ((hessenbergFDerivY g y t).comp (daeFDerivZ f y z t)) := by
  rw [daeFDerivZ_hessenbergHidden_on hU hf htU]

/-- Equivalence of the index-1 algebraic right-hand side `index1ZDot` for the Hessenberg hidden
constraint with `index2ZDot` on an open domain `U`. -/
theorem index1ZDot_hessenbergHidden_eq_index2ZDot_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    (hg : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {y : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (htU : (y, z, t) ∈ U) :
    index1ZDot f (fun u v s ↦ hessenbergFDerivY g u s (f u v s) + hessenbergFDerivT g u s)
        y z t =
      index2ZDot f g y z t := by
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m) :=
    fun u v s ↦ hessenbergFDerivY g u s (f u v s) + hessenbergFDerivT g u s
  let ΦG : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ G p.1 p.2.1 p.2.2
  have hgy_at : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        hessenbergFDerivY g p.1 p.2.2) (y, z, t) :=
    contDiffAt_hessenbergFDerivY_of_open hU hg htU
  have hgt_at : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        hessenbergFDerivT g p.1 p.2.2) (y, z, t) :=
    contDiffAt_daeFDerivT_of_open (F := fun u (_ : EuclideanSpace ℝ (Fin m)) s ↦ g u s)
      hU hg htU
  have hΦG_at : ContDiffAt ℝ 1 ΦG (y, z, t) :=
    (hgy_at.clm_apply (hf.contDiffAt (hU.mem_nhds htU))).add hgt_at
  obtain ⟨V, hV_nhds, hV_cd⟩ := hΦG_at.contDiffOn le_rfl (by simp)
  obtain ⟨V₀, hV₀V, hV₀, htV₀⟩ := mem_nhds_iff.mp hV_nhds
  let y_c : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y + (s - t) • f y z t
  let z_c : ℝ → EuclideanSpace ℝ (Fin m) := fun _ ↦ z
  have hy_ct : y_c t = y := by simp [y_c]
  have hy_c : HasDerivAt y_c (f y z t) t := by
    simpa [y_c] using (((hasDerivAt_id t).sub_const t).smul_const (f y z t)).const_add y
  have hz_c : HasDerivAt z_c 0 t := hasDerivAt_const t z
  have htV₀' : (y_c t, z_c t, t) ∈ V₀ := by simpa [hy_ct, z_c] using htV₀
  have htU' : (y_c t, z_c t, t) ∈ U := by simpa [hy_ct, z_c] using htU
  have hy_c' : HasDerivAt y_c (f (y_c t) (z_c t) t) t := by simpa [hy_ct, z_c] using hy_c
  have hd1 := hasDerivAt_comp_dae_on hV₀ (hV_cd.mono hV₀V) htV₀' hy_c' hz_c
  have hd2 := hasDerivAt_hessenberg_hidden_lhs_on hU hf hg htU' hy_c' hz_c
  have hrhs : daeFDerivY G y z t (f y z t) + daeFDerivT G y z t =
      (hessenbergFDerivYY g y t (f y z t)) (f y z t) +
        (hessenbergFDerivY g y t) (daeFDerivY f y z t (f y z t)) +
        (2 : ℝ) • (hessenbergFDerivYT g y t (f y z t)) +
        (hessenbergFDerivY g y t) (daeFDerivT f y z t) +
        hessenbergFDerivTT g y t := by
    have hu := hd1.unique hd2
    simp only [hy_ct, z_c, map_zero, add_zero] at hu
    rw [hu]
  rw [index1ZDot_def, index2ZDot_def, daeFDerivZ_hessenbergHidden_on hU hf htU, hrhs]

/-- Open-domain equivalence between a Hessenberg index-2 DAE solution `(y, z)` in `U` and a
semi-explicit index-1 solution with the differentiated hidden constraint `hessenbergHiddenG f g`
together with initial consistency `g (y 0) 0 = 0`. -/
theorem isHessenbergDAESol_iff_hiddenIndex1_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {T : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t) :
    IsHessenbergDAESol f g T y z ↔
      g (y 0) 0 = 0 ∧ IsSemiExplicitDAESol f (hessenbergHiddenG f g) T y z := by
  refine ⟨fun hsol ↦ ⟨(hsol 0 ⟨le_rfl, hT.le⟩).2, fun t ht ↦ ?_⟩, fun ⟨hg0, hsemi⟩ ↦ ?_⟩
  · refine ⟨(hsol t ht).1, ?_⟩
    rw [hessenbergHiddenG_def]
    exact hessenberg_hidden_constraint_on hU hT hg hmem hy hsol t ht
  · have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, g (y t) t = 0 := by
      refine eq_zero_on_Icc_of_hasDerivAt_zero_open hT hg0 fun s hs ↦ ?_
      have hd := hasDerivAt_comp_hessenberg_on hU hg (hmem s hs) (hy s hs).hasDerivAt
      have hhid := (hsemi s hs).2
      rw [hessenbergHiddenG_def] at hhid
      rwa [(hsemi s hs).1, hhid] at hd
    exact fun t ht ↦ ⟨(hsemi t ht).1, hg_zero t ht⟩

end HessenbergToIndex1

end Papers.arxiv_2507_03712
