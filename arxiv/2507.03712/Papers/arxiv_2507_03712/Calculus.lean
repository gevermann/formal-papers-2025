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

public import Papers.arxiv_2507_03712.OpenCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Calculus, Index Reduction, Discretization, QoI Linearity, and Secant Operators

Chain rules for semi-explicit and Hessenberg index-2 DAEs, symmetry of mixed partial derivatives,
index-reduction equivalences with the index-reduced ODE system, uniform BDF-1 discretization and
piecewise-linear interpolation lemmas, QoI difference and linearity identities, and
integral-averaged
secant linearization properties.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology

/-! ### 1. Chain Rules and Mixed Partial Derivatives -/

section PartialDerivatives
variable {n m k : ℕ}

/-- Chain rule for `t ↦ F (y t) (z t) t` decomposing its time derivative into `daeFDerivY`,
`daeFDerivZ`, and `daeFDerivT`. -/
theorem hasDerivAt_comp_dae
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    {y' : EuclideanSpace ℝ (Fin n)} {z' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ F (y s) (z s) s)
      (daeFDerivY F (y t) (z t) t y' + daeFDerivZ F (y t) (z t) t z' +
        daeFDerivT F (y t) (z t) t) t := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (y t, z t, t)) (y t, z t, t) :=
    (hF.differentiable one_ne_zero (y t, z t, t)).hasFDerivAt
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

/-- First-order chain rule for `t ↦ g (y t) t` decomposing its derivative into `hessenbergFDerivY`
and `hessenbergFDerivT`. -/
theorem hasDerivAt_comp_hessenberg {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {y' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ g (y s) s)
      (hessenbergFDerivY g (y t) t y' + hessenbergFDerivT g (y t) t) t := by
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) → ℝ → EuclideanSpace ℝ (Fin m) :=
    fun u _ s ↦ g u s
  have hG : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) × ℝ ↦ F₀ p.1 p.2.1 p.2.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have h := hasDerivAt_comp_dae (F := F₀) hG hy (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 0)))
  simpa [F₀, daeFDerivY_def, daeFDerivZ_def, daeFDerivT_def, hessenbergFDerivY_def,
    hessenbergFDerivT_def] using h

private theorem hessenbergFDerivY_eq_comp_inl
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : Differentiable ℝ (Function.uncurry g)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hessenbergFDerivY g y t =
      (fderiv ℝ (Function.uncurry g) (y, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
  rw [hessenbergFDerivY_def]
  have hin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  exact ((hg (y, t)).hasFDerivAt.comp y hin).fderiv

private theorem hessenbergFDerivT_eq_apply_inr
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : Differentiable ℝ (Function.uncurry g)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hessenbergFDerivT g y t = fderiv ℝ (Function.uncurry g) (y, t) (0, 1) := by
  rw [hessenbergFDerivT_def]
  have hin : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, (1 : ℝ)) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  exact ((hg (y, t)).hasFDerivAt.comp_hasDerivAt t hin).deriv

/-- Symmetry of mixed partial derivatives `\partial_y g_t = g_{yt}` for a `C^2` Hessenberg
constraint `g(y, t)`. -/
theorem fderiv_hessenbergFDerivT_eq_hessenbergFDerivYT
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (y v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fderiv ℝ (fun u ↦ hessenbergFDerivT g u t) y v = hessenbergFDerivYT g y t v := by
  let G := Function.uncurry g
  have hG_diff : Differentiable ℝ G := (hg.of_le (by norm_num)).differentiable one_ne_zero
  have hG'_diff : DifferentiableAt ℝ (fderiv ℝ G) (y, t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (y, t)
  let ιY := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let cY : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin m))).flip ιY
  let ev01 : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (0, 1)
  have hT_eq : (fun u ↦ hessenbergFDerivT g u t) = fun u ↦ ev01 (fderiv ℝ G (u, t)) := by
    ext u i; rw [hessenbergFDerivT_eq_apply_inr hG_diff]; rfl
  have hY_eq : (fun s ↦ hessenbergFDerivY g y s) = fun s ↦ cY (fderiv ℝ G (y, s)) := by
    ext s w i; rw [hessenbergFDerivY_eq_comp_inl hG_diff]; rfl
  have hinY : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, t)) ιY y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have hinT : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, (1 : ℝ)) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have hlhs : fderiv ℝ (fun u ↦ hessenbergFDerivT g u t) y =
      ev01.comp ((fderiv ℝ (fderiv ℝ G) (y, t)).comp ιY) := by
    rw [hT_eq]; exact (ev01.hasFDerivAt.comp y (hG'_diff.hasFDerivAt.comp y hinY)).fderiv
  have hrhs : hessenbergFDerivYT g y t = cY (fderiv ℝ (fderiv ℝ G) (y, t) (0, 1)) := by
    rw [hessenbergFDerivYT_def, hY_eq]
    exact (cY.hasFDerivAt.comp_hasDerivAt t (hG'_diff.hasFDerivAt.comp_hasDerivAt t hinT)).deriv
  rw [hlhs, hrhs]
  change fderiv ℝ (fderiv ℝ G) (y, t) (v, 0) (0, 1) = fderiv ℝ (fderiv ℝ G) (y, t) (0, 1) (v, 0)
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, 1)

/-- Second-order chain rule for the Hessenberg hidden-constraint expression
`t ↦ g_y(y(t), t) f(y(t), z(t), t) + g_t(y(t), t)`. -/
theorem hasDerivAt_hessenberg_hidden_lhs
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    {z' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hy : HasDerivAt y (f (y t) (z t) t) t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ hessenbergFDerivY g (y s) s (f (y s) (z s) s) + hessenbergFDerivT g (y s) s)
      ((hessenbergFDerivYY g (y t) t (f (y t) (z t) t)) (f (y t) (z t) t) +
        (hessenbergFDerivY g (y t) t) (daeFDerivY f (y t) (z t) t (f (y t) (z t) t)) +
        (hessenbergFDerivY g (y t) t) (daeFDerivZ f (y t) (z t) t z') +
        (2 : ℝ) • (hessenbergFDerivYT g (y t) t (f (y t) (z t) t)) +
        (hessenbergFDerivY g (y t) t) (daeFDerivT f (y t) (z t) t) +
        hessenbergFDerivTT g (y t) t) t := by
  let G := Function.uncurry g
  have hG_diff : Differentiable ℝ G := (hg.of_le (by norm_num)).differentiable one_ne_zero
  have hG'_cd : ContDiff ℝ 1 (fderiv ℝ G) := hg.fderiv_right (m := 1) (by norm_num)
  let ιY := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let cY : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin m))).flip ιY
  let ev01 : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (0, 1)
  have hgy_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ hessenbergFDerivY g p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ hessenbergFDerivY g p.1 p.2) =
        fun p ↦ cY (fderiv ℝ G p) := by
      ext p w i; rw [hessenbergFDerivY_eq_comp_inl hG_diff]; rfl
    rw [heq]; exact cY.contDiff.comp hG'_cd
  have hgt_cd : ContDiff ℝ 1 (Function.uncurry (hessenbergFDerivT g)) := by
    have heq : Function.uncurry (hessenbergFDerivT g) = fun p ↦ ev01 (fderiv ℝ G p) := by
      ext p i; change hessenbergFDerivT g p.1 p.2 i = _
      rw [hessenbergFDerivT_eq_apply_inr hG_diff]; rfl
    rw [heq]; exact ev01.contDiff.comp hG'_cd
  have hgy_deriv : HasDerivAt (fun s ↦ hessenbergFDerivY g (y s) s)
      (hessenbergFDerivYY g (y t) t (f (y t) (z t) t) + hessenbergFDerivYT g (y t) t) t := by
    let ΦY := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ hessenbergFDerivY g p.1 p.2
    have hΦY : HasFDerivAt ΦY (fderiv ℝ ΦY (y t, t)) (y t, t) :=
      (hgy_cd.differentiable one_ne_zero (y t, t)).hasFDerivAt
    have hin₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, t)) ιY (y t) :=
      (hasFDerivAt_id (y t)).prodMk (hasFDerivAt_const t (y t))
    have hin₂ : HasDerivAt (fun s : ℝ ↦ (y t, s)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t (y t)).prodMk (hasDerivAt_id t)
    have hYY : hessenbergFDerivYY g (y t) t (f (y t) (z t) t) =
        fderiv ℝ ΦY (y t, t) (f (y t) (z t) t, 0) := by
      rw [hessenbergFDerivYY_def]
      exact DFunLike.congr_fun (hΦY.comp (y t) hin₁).fderiv (f (y t) (z t) t)
    have hYT : hessenbergFDerivYT g (y t) t = fderiv ℝ ΦY (y t, t) (0, 1) := by
      rw [hessenbergFDerivYT_def]; exact (hΦY.comp_hasDerivAt t hin₂).deriv
    have hsum : fderiv ℝ ΦY (y t, t) (f (y t) (z t) t, 1) =
        fderiv ℝ ΦY (y t, t) (f (y t) (z t) t, 0) + fderiv ℝ ΦY (y t, t) (0, 1) := by
      rw [← (fderiv ℝ ΦY (y t, t)).map_add]; congr 1; simp
    have hcurve : HasDerivAt (fun s : ℝ ↦ (y s, s)) (f (y t) (z t) t, (1 : ℝ)) t :=
      hy.prodMk (hasDerivAt_id t)
    rw [hYY, hYT, ← hsum]
    exact HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (y s, s)) t hΦY hcurve
  have hcomb : HasDerivAt
      (fun s ↦ hessenbergFDerivY g (y s) s (f (y s) (z s) s) + hessenbergFDerivT g (y s) s)
      (((hessenbergFDerivYY g (y t) t (f (y t) (z t) t) + hessenbergFDerivYT g (y t) t)
          (f (y t) (z t) t) +
        hessenbergFDerivY g (y t) t
          (daeFDerivY f (y t) (z t) t (f (y t) (z t) t) +
            daeFDerivZ f (y t) (z t) t z' + daeFDerivT f (y t) (z t) t)) +
        (hessenbergFDerivY (hessenbergFDerivT g) (y t) t (f (y t) (z t) t) +
          hessenbergFDerivT (hessenbergFDerivT g) (y t) t)) t :=
    (hgy_deriv.clm_apply (hasDerivAt_comp_dae hf hy hz)).add (hasDerivAt_comp_hessenberg hgt_cd hy)
  have hsymm := fderiv_hessenbergFDerivT_eq_hessenbergFDerivYT hg (y t) (f (y t) (z t) t) t
  rw [hessenbergFDerivY_apply (hessenbergFDerivT g), hsymm,
    hessenbergFDerivT_def (hessenbergFDerivT g), ← hessenbergFDerivTT_def] at hcomb
  convert hcomb using 1; simp only [add_apply, map_add, two_smul]; abel

/-- Euclidean coordinate expansion of the quadratic Hessian contraction
`((hessenbergFDerivYY g y t v) v) i` into
`\sum_{j,k} (\partial^2 g_i / \partial y_j \partial y_k) v_j v_k`. -/
theorem hessenbergFDerivYY_apply_self_coord
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hg : ContDiff ℝ 2 (fun u ↦ g u t))
    (y v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((hessenbergFDerivYY g y t v) v) i =
      ∑ j : Fin n, ∑ k : Fin n,
        (fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ g w t i) u (EuclideanSpace.single k 1)) y
          (EuclideanSpace.single j 1)) * v j * v k := by
  have hv_sum : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  let πi : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hg1 : Differentiable ℝ (fun w ↦ g w t) := (hg.of_le (by norm_num)).differentiable one_ne_zero
  have hg'_diff : DifferentiableAt ℝ (fun u ↦ hessenbergFDerivY g u t) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have hcoord : ∀ (j k : Fin n),
      ((hessenbergFDerivYY g y t (EuclideanSpace.single j 1)) (EuclideanSpace.single k 1)) i =
        fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ g w t i) u (EuclideanSpace.single k 1)) y
          (EuclideanSpace.single j 1) := fun j k ↦ by
    let ek := EuclideanSpace.single k (1 : ℝ)
    let L_ik : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
      πi.comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) ek)
    have h1 : (fun u ↦ fderiv ℝ (fun w ↦ g w t i) u ek) =
        fun u ↦ L_ik (hessenbergFDerivY g u t) := by
      ext u
      have hp : fderiv ℝ (fun w ↦ πi (g w t)) u = πi.comp (fderiv ℝ (fun w ↦ g w t) u) :=
        (πi.hasFDerivAt.comp u (hg1 u).hasFDerivAt).fderiv
      change fderiv ℝ (fun w ↦ πi (g w t)) u ek = _; rw [hp]; rfl
    rw [h1]
    exact (DFunLike.congr_fun (L_ik.hasFDerivAt.comp y hg'_diff.hasFDerivAt).fderiv
      (EuclideanSpace.single j 1)).symm
  have h_outer : hessenbergFDerivYY g y t v =
      ∑ j : Fin n, v j • hessenbergFDerivYY g y t (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]; simp_rw [map_smul]
  have h_inner : ∀ j : Fin n, hessenbergFDerivYY g y t (EuclideanSpace.single j 1) v =
      ∑ k : Fin n, v k • (hessenbergFDerivYY g y t (EuclideanSpace.single j 1))
        (EuclideanSpace.single k 1) := fun j ↦ by
    conv_lhs => rw [hv_sum]
    rw [map_sum]; simp_rw [map_smul]
  change πi ((hessenbergFDerivYY g y t v) v) = _
  rw [h_outer, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change πi (v j • ((hessenbergFDerivYY g y t (EuclideanSpace.single j 1)) v)) = _
  rw [map_smul, h_inner j, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change v j * (v k *
      ((hessenbergFDerivYY g y t (EuclideanSpace.single j 1)) (EuclideanSpace.single k 1)) i) = _
  rw [hcoord j k]; ring

end PartialDerivatives

/-! ### 2. Index Reduction and Equivalence with the Reduced ODE -/

section PrimalDAEs
variable {n m : ℕ}

private theorem eq_zero_of_hasDerivAt_of_eq_zero_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : ℝ → E} {φ' : E} (hzero : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s = 0) (hd : HasDerivAt φ φ' t) :
    φ' = 0 := by
  have hu := uniqueDiffOn_Icc hT t ht
  rw [← hd.hasDerivWithinAt.derivWithin hu, ((hasDerivWithinAt_const t (Set.Icc 0 T) (0 : E)).congr
    (fun s hs ↦ hzero s hs) (hzero t ht)).derivWithin hu]

private theorem eq_zero_on_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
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

/-- Every solution of `IsSemiExplicitDAESol` on `[0, T]` (`0 ≤ T`) has consistent index-1 initial
values at `t = 0`. -/
theorem IsSemiExplicitDAESol.isConsistentIndex1IC
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsSemiExplicitDAESol f g T y z) (hT : 0 ≤ T) :
    IsConsistentIndex1IC g (y 0) (z 0) :=
  (hsol 0 ⟨le_rfl, hT⟩).2

/-- Along any differentiable solution `(y, z)` of a semi-explicit index-1 DAE on `[0, T]` (`0 < T`)
with invertible `g_z`, the algebraic state satisfies `\dot{z}(t) = index1ZDot f g (y t) (z t) t`. -/
theorem deriv_z_eq_index1ZDot
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : DifferentiableAt ℝ y t) (hz : DifferentiableAt ℝ z t)
    (hsol : IsSemiExplicitDAESol f g T y z) (hunit : IsUnit (daeFDerivZ g (y t) (z t) t)) :
    deriv z t = index1ZDot f g (y t) (z t) t := by
  have hd := hasDerivAt_comp_dae hg hy.hasDerivAt hz.hasDerivAt
  have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc hT ht (fun s hs ↦ (hsol s hs).2) hd
  rw [(hsol t ht).1] at hzero
  have heq : daeFDerivZ g (y t) (z t) t (deriv z t) =
      -(daeFDerivY g (y t) (z t) t (f (y t) (z t) t) + daeFDerivT g (y t) (z t) t) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm, add_left_comm] using hzero)
  have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) (deriv z t)
  change Ring.inverse (daeFDerivZ g (y t) (z t) t) (daeFDerivZ g (y t) (z t) t (deriv z t)) =
    deriv z t at hinv
  rw [← hinv, heq, map_neg, ← index1ZDot_def]

/-- Exact equivalence between the semi-explicit index-1 DAE and its index-reduced ODE system under
consistent initial values and invertibility of `g_z` along `[0, T]`. -/
theorem isSemiExplicitDAESol_iff_reducedODE
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T)
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t)) :
    IsSemiExplicitDAESol f g T y z ↔
      IsConsistentIndex1IC g (y 0) (z 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          deriv y t = f (y t) (z t) t ∧ deriv z t = index1ZDot f g (y t) (z t) t := by
  refine ⟨fun hsol ↦ ⟨hsol.isConsistentIndex1IC hT.le, fun t ht ↦
    ⟨(hsol t ht).1, deriv_z_eq_index1ZDot hT ht hg (hy t ht) (hz t ht) hsol (hunit t ht)⟩⟩,
    fun ⟨hic, hode⟩ ↦ ?_⟩
  have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, g (y t) (z t) t = 0 := by
    refine eq_zero_on_Icc_of_hasDerivAt_zero hT hic fun s hs ↦ ?_
    have hd := hasDerivAt_comp_dae hg (hy s hs).hasDerivAt (hz s hs).hasDerivAt
    rw [(hode s hs).1, (hode s hs).2, index1ZDot_def, map_neg] at hd
    have hmul := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hunit s hs))
      (daeFDerivY g (y s) (z s) s (f (y s) (z s) s) + daeFDerivT g (y s) (z s) s)
    change daeFDerivZ g (y s) (z s) s (Ring.inverse (daeFDerivZ g (y s) (z s) s)
        (daeFDerivY g (y s) (z s) s (f (y s) (z s) s) + daeFDerivT g (y s) (z s) s)) =
      daeFDerivY g (y s) (z s) s (f (y s) (z s) s) + daeFDerivT g (y s) (z s) s at hmul
    rw [hmul] at hd; convert hd using 1; abel
  exact fun t ht ↦ ⟨(hode t ht).1, hg_zero t ht⟩

/-- Hidden constraint `g_y(y(t), t) f(y(t), z(t), t) + g_t(y(t), t) = 0` satisfied along every
differentiable Hessenberg DAE trajectory on `[0, T]` (`0 < T`). -/
theorem hessenberg_hidden_constraint
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hsol : IsHessenbergDAESol f g T y z) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      hessenbergFDerivY g (y t) t (f (y t) (z t) t) + hessenbergFDerivT g (y t) t = 0 :=
  fun t ht ↦ by
    have hd := hasDerivAt_comp_hessenberg hg (hy t ht).hasDerivAt
    rw [(hsol t ht).1] at hd
    exact eq_zero_of_hasDerivAt_of_eq_zero_on_Icc hT ht (fun s hs ↦ (hsol s hs).2) hd

/-- Every differentiable solution of `IsHessenbergDAESol` on `[0, T]` (`0 < T`) satisfies both
explicit and hidden initial consistency conditions at `t = 0`. -/
theorem IsHessenbergDAESol.isConsistentIndex2IC
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHessenbergDAESol f g T y z) (hT : 0 < T)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t) :
    IsConsistentIndex2IC f g (y 0) (z 0) :=
  ⟨(hsol 0 ⟨le_rfl, hT.le⟩).2, hessenberg_hidden_constraint hT hg hy hsol 0 ⟨le_rfl, hT.le⟩⟩

/-- Along any differentiable solution `(y, z)` of a Hessenberg index-2 DAE on `[0, T]` (`0 < T`)
with invertible `g_y ∘ f_z`, the algebraic state satisfies
`\dot{z}(t) = index2ZDot f g (y t) (z t) t`. -/
theorem deriv_z_eq_index2ZDot
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z t)
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) :
    deriv z t = index2ZDot f g (y t) (z t) t := by
  have hy_t : HasDerivAt y (f (y t) (z t) t) t := by
    rw [← (hsol t ht).1]; exact (hy t ht).hasDerivAt
  have hd := hasDerivAt_hessenberg_hidden_lhs hf hg hy_t hz.hasDerivAt
  have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc hT ht
    (hessenberg_hidden_constraint hT (hg.of_le (by norm_num)) hy hsol) hd
  let M := (hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)
  let rhs := (hessenbergFDerivYY g (y t) t (f (y t) (z t) t)) (f (y t) (z t) t) +
    (hessenbergFDerivY g (y t) t) (daeFDerivY f (y t) (z t) t (f (y t) (z t) t)) +
    (2 : ℝ) • (hessenbergFDerivYT g (y t) t (f (y t) (z t) t)) +
    (hessenbergFDerivY g (y t) t) (daeFDerivT f (y t) (z t) t) + hessenbergFDerivTT g (y t) t
  have heq : M (deriv z t) = -rhs := by
    refine eq_neg_of_add_eq_zero_left ?_
    change hessenbergFDerivY g (y t) t (daeFDerivZ f (y t) (z t) t (deriv z t)) + rhs = 0
    dsimp only [rhs]; rw [← hzero]; abel
  have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel M hunit) (deriv z t)
  change Ring.inverse M (M (deriv z t)) = deriv z t at hinv
  rw [← hinv, heq, map_neg]; rfl

/-- Exact equivalence between the Hessenberg index-2 DAE and its index-reduced ODE system under
index-2 initial consistency and invertibility of `g_y ∘ f_z` along `[0, T]`. -/
theorem isHessenbergDAESol_iff_reducedODE
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) :
    IsHessenbergDAESol f g T y z ↔
      IsConsistentIndex2IC f g (y 0) (z 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          deriv y t = f (y t) (z t) t ∧ deriv z t = index2ZDot f g (y t) (z t) t := by
  refine ⟨fun hsol ↦ ⟨hsol.isConsistentIndex2IC hT (hg.of_le (by norm_num)) hy, fun t ht ↦
    ⟨(hsol t ht).1, deriv_z_eq_index2ZDot hT ht hf hg hy (hz t ht) hsol (hunit t ht)⟩⟩,
    fun ⟨⟨hg0, hhid0⟩, hode⟩ ↦ ?_⟩
  have hhid_zero : ∀ t ∈ Set.Icc (0 : ℝ) T,
      hessenbergFDerivY g (y t) t (f (y t) (z t) t) + hessenbergFDerivT g (y t) t = 0 := by
    refine eq_zero_on_Icc_of_hasDerivAt_zero hT hhid0 fun s hs ↦ ?_
    have hy_s : HasDerivAt y (f (y s) (z s) s) s := by
      rw [← (hode s hs).1]; exact (hy s hs).hasDerivAt
    have hd := hasDerivAt_hessenberg_hidden_lhs hf hg hy_s (hz s hs).hasDerivAt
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
    refine eq_zero_on_Icc_of_hasDerivAt_zero hT hg0 fun s hs ↦ ?_
    have hd := hasDerivAt_comp_hessenberg (hg.of_le (by norm_num)) (hy s hs).hasDerivAt
    rwa [(hode s hs).1, hhid_zero s hs] at hd
  exact fun t ht ↦ ⟨(hode t ht).1, hg_zero t ht⟩

/-- Exact equivalence between a Hessenberg index-2 DAE solution on `[0, T]` (`0 < T`) and a
semi-explicit index-1 DAE solution with the differentiated hidden constraint `hessenbergHiddenG`
together with the explicit initial condition `g (y 0) 0 = 0`. -/
theorem isHessenbergDAESol_iff_hiddenIndex1
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t) :
    IsHessenbergDAESol f g T y z ↔
      g (y 0) 0 = 0 ∧ IsSemiExplicitDAESol f (hessenbergHiddenG f g) T y z := by
  refine ⟨fun hsol ↦ ⟨(hsol 0 ⟨le_rfl, hT.le⟩).2, fun t ht ↦ ⟨(hsol t ht).1, ?_⟩⟩,
    fun ⟨hg0, hsemi⟩ ↦ ?_⟩
  · rw [hessenbergHiddenG_def]
    exact hessenberg_hidden_constraint hT hg hy hsol t ht
  · have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, g (y t) t = 0 := by
      refine eq_zero_on_Icc_of_hasDerivAt_zero hT hg0 fun s hs ↦ ?_
      have hd := hasDerivAt_comp_hessenberg hg (hy s hs).hasDerivAt
      rw [(hsemi s hs).1] at hd
      have hhid := (hsemi s hs).2
      rw [hessenbergHiddenG_def] at hhid
      rwa [hhid] at hd
    exact fun t ht ↦ ⟨(hsemi t ht).1, hg_zero t ht⟩

end PrimalDAEs

/-! ### 3. Uniform Grid Refinement and Piecewise-Linear BDF-1 Interpolation -/

/-- Invariance of uniform grid nodes under simultaneous refinement `(N, k) ↦ (r * N, r * k)`
(`r ≠ 0`). -/
theorem uniformNode_mul_left (t₀ T : ℝ) {r : ℕ} (hr : r ≠ 0) (N k : ℕ) :
    uniformNode t₀ T (r * N) (r * k) = uniformNode t₀ T N k := by
  rw [uniformNode_def, uniformNode_def, Nat.cast_mul, Nat.cast_mul]
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  congr 1
  calc
    (r : ℝ) * (k : ℝ) * ((T - t₀) / ((r : ℝ) * (N : ℝ)))
        = (k : ℝ) * (((r : ℝ) * (T - t₀)) / ((r : ℝ) * (N : ℝ))) := by ring
    _ = (k : ℝ) * ((T - t₀) / (N : ℝ)) := by rw [mul_div_mul_left _ _ hr']

section BDF1InterpModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact nodal evaluation `bdf1Interp T vals (uniformNode 0 T N k) = vals k` (`0 < T`, `0 < N`). -/
theorem bdf1Interp_apply_node {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (vals : Fin (N + 1) → E) (k : Fin (N + 1)) :
    bdf1Interp T vals (uniformNode 0 T N k) = vals k :=
  piecewiseLinearInterp_apply_node (strictMono_uniformNode hT hN) vals k

/-- Initial-time nodal value `bdf1Interp T vals 0 = vals 0` (`0 < T`, `0 < N`). -/
theorem bdf1Interp_zero {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (vals : Fin (N + 1) → E) :
    bdf1Interp T vals 0 = vals 0 := by simpa using bdf1Interp_apply_node hT hN vals 0

/-- Terminal-time nodal value `bdf1Interp T vals T = vals (Fin.last N)` (`0 < T`, `0 < N`). -/
theorem bdf1Interp_terminal {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (vals : Fin (N + 1) → E) :
    bdf1Interp T vals T = vals (Fin.last N) := by
  have h := bdf1Interp_apply_node hT hN vals (Fin.last N)
  rwa [Fin.val_last, uniformNode_self 0 T hN.ne'] at h

end BDF1InterpModule

section BDF1InterpNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global continuity of `bdf1Interp T vals` when `0 < T` and `0 < N`. -/
theorem continuous_bdf1Interp {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (vals : Fin (N + 1) → E) : Continuous (bdf1Interp T vals) :=
  continuous_piecewiseLinearInterp (strictMono_uniformNode hT hN) vals

/-- Constant derivative of `bdf1Interp T vals` on each open subinterval `(t_k, t_{k+1})`. -/
theorem hasDerivAt_bdf1Interp_of_mem_Ioo {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (vals : Fin (N + 1) → E) (k : Fin N)
    {t : ℝ} (ht : t ∈ Set.Ioo (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ)) :
    HasDerivAt (bdf1Interp T vals) ((T / (N : ℝ))⁻¹ • (vals k.succ - vals k.castSucc)) t := by
  have hd := hasDerivAt_piecewiseLinearInterp_of_mem_Ioo (strictMono_uniformNode hT hN) vals k ht
  have hstep : uniformNode 0 T N k.succ - uniformNode 0 T N k.castSucc = T / (N : ℝ) := by
    simp [Fin.val_succ, Fin.val_castSucc]
  rwa [← bdf1Interp_def, hstep] at hd

/-- Derivative of `bdf1Interp T vals` at the terminal time `t = T` for `N = m' + 1` (`0 < T`). -/
theorem hasDerivAt_bdf1Interp_terminal {T : ℝ} {m' : ℕ} (hT : 0 < T) (vals : Fin (m' + 2) → E) :
    HasDerivAt (bdf1Interp T vals) ((T / ((m' + 1 : ℕ) : ℝ))⁻¹ •
      (vals (Fin.last (m' + 1)) - vals (Fin.last m').castSucc)) T := by
  let nodes : Fin (m' + 2) → ℝ := fun k ↦ uniformNode 0 T (m' + 1) k
  let a := nodes (Fin.last m').castSucc
  let b := nodes (Fin.last (m' + 1))
  have hmono := strictMono_uniformNode hT (Nat.succ_pos m')
  have hb_eq : b = T := by
    dsimp only [b, nodes]; rw [Fin.val_last]; exact uniformNode_self 0 T (Nat.succ_ne_zero m')
  have ha_lt_T : a < T := hb_eq ▸ hmono (Fin.castSucc_lt_last (Fin.last m'))
  have hev : bdf1Interp T vals =ᶠ[𝓝 T] fun s : ℝ ↦
      vals (Fin.last m').castSucc +
        ((s - a) / (b - a)) • (vals (Fin.last (m' + 1)) - vals (Fin.last m').castSucc) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha_lt_T] with s hs
    rw [bdf1Interp_def, piecewiseLinearInterp_succ]
    simp only [nodes, a, b, not_le.mpr hs, ↓reduceIte]
  have hmul : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a)) ((b - a)⁻¹) T := by
    simp_rw [div_eq_mul_inv]
    simpa [one_mul] using ((hasDerivAt_id T).sub_const a).mul_const (b - a)⁻¹
  have hlin := (hmul.smul_const
    (vals (Fin.last (m' + 1)) - vals (Fin.last m').castSucc)).const_add
    (vals (Fin.last m').castSucc)
  have hstep : b - a = T / ((m' + 1 : ℕ) : ℝ) := by
    dsimp only [a, b, nodes]; rw [Fin.val_last, Fin.val_castSucc, Fin.val_last]
    simpa using uniformNode_succ_sub 0 T (m' + 1) m'
  rw [← hstep]; exact hlin.congr_of_eventuallyEq hev

/-- Explicit formula for `deriv (bdf1Interp T vals) T` at `N = m' + 1` (`0 < T`). -/
theorem deriv_bdf1Interp_terminal {T : ℝ} {m' : ℕ} (hT : 0 < T) (vals : Fin (m' + 2) → E) :
    deriv (bdf1Interp T vals) T =
      (T / ((m' + 1 : ℕ) : ℝ))⁻¹ • (vals (Fin.last (m' + 1)) - vals (Fin.last m').castSucc) :=
  (hasDerivAt_bdf1Interp_terminal hT vals).deriv

/-- Differentiability of `bdf1Interp T vals` at the terminal endpoint `t = T` (`0 < T`, `0 < N`). -/
theorem differentiableAt_bdf1Interp_terminal {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (vals : Fin (N + 1) → E) : DifferentiableAt ℝ (bdf1Interp T vals) T := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact (hasDerivAt_bdf1Interp_terminal hT vals).differentiableAt

end BDF1InterpNormed

/-- Piecewise `C^1` regularity of `bdf1Interp T vals` on each closed subinterval
`[t_k, t_{k+1}]` with constant derivative on `(t_k, t_{k+1})` (`0 < T`, `0 < N`). -/
theorem bdf1Interp_piecewise_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (vals : Fin (N + 1) → E) :
    ∀ k : Fin N, ∃ dY : ℝ → E,
      ContinuousOn dY (Set.Icc (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ)) ∧
      ∀ t ∈ Set.Ioo (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ),
        HasDerivAt (bdf1Interp T vals) (dY t) t := fun k ↦
  ⟨fun _ ↦ (T / (N : ℝ))⁻¹ • (vals k.succ - vals k.castSucc), continuousOn_const,
    fun _ ht ↦ hasDerivAt_bdf1Interp_of_mem_Ioo hT hN vals k ht⟩

/-- Exact satisfaction of the algebraic constraint `g(Y(T), Z(T), T) = 0` at the terminal time for
any BDF-1 chain (`0 < T`, `0 < N`). -/
theorem IsBDF1Chain.terminal_constraint_eq_zero {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m)}
    (hchain : IsBDF1Chain f g T YNodes ZNodes) (hT : 0 < T) (hN : 0 < N) :
    g (bdf1Interp T YNodes T) (bdf1Interp T ZNodes T) T = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [bdf1Interp_terminal hT hN, bdf1Interp_terminal hT hN]
  have hk := (hchain (Fin.last m')).2
  rwa [Fin.succ_last, Fin.val_last, uniformNode_self 0 T hN.ne'] at hk

/-- Exact satisfaction of the Hessenberg constraint `g(Y(T), T) = 0` at the terminal time for any
Hessenberg BDF-1 chain (`0 < T`, `0 < N`). -/
theorem IsBDF1HessenbergChain.terminal_constraint_eq_zero {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m)}
    (hchain : IsBDF1HessenbergChain f g T YNodes ZNodes) (hT : 0 < T) (hN : 0 < N) :
    g (bdf1Interp T YNodes T) T = 0 :=
  IsBDF1Chain.terminal_constraint_eq_zero (g := fun u _ t ↦ g u t) (ZNodes := ZNodes) hchain hT hN

/-! ### 4. Quantities of Interest Identities -/

/-- Under interval integrability of the individual pairings, `qoiInterval` subtraction equals
`qoiIntervalError`. -/
theorem qoiInterval_sub_eq_qoiIntervalError {n m : ℕ} {T : ℝ}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : IntervalIntegrable (fun t ↦ inner ℝ (y t) (ψy t)) volume 0 T)
    (hY : IntervalIntegrable (fun t ↦ inner ℝ (Y t) (ψy t)) volume 0 T)
    (hz : IntervalIntegrable (fun t ↦ inner ℝ (z t) (ψz t)) volume 0 T)
    (hZ : IntervalIntegrable (fun t ↦ inner ℝ (Z t) (ψz t)) volume 0 T) :
    qoiInterval T ψy ψz y z - qoiInterval T ψy ψz Y Z = qoiIntervalError T ψy ψz y Y z Z := by
  rw [qoiInterval_def, qoiInterval_def, qoiIntervalError_def,
    l2TimeInner_sub_left hy hY, l2TimeInner_sub_left hz hZ]
  ring

/-- Linearity of `qoiIntervalError` in the differential weight `ψy`. -/
theorem qoiIntervalError_add_left {n m : ℕ} (T : ℝ)
    {ψy₁ ψy₂ : ℝ → EuclideanSpace ℝ (Fin n)} (ψz : ℝ → EuclideanSpace ℝ (Fin m))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} (z Z : ℝ → EuclideanSpace ℝ (Fin m))
    (h₁ : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy₁ t)) volume 0 T)
    (h₂ : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy₂ t)) volume 0 T) :
    qoiIntervalError T (fun t ↦ ψy₁ t + ψy₂ t) ψz y Y z Z =
      qoiIntervalError T ψy₁ ψz y Y z Z + qoiIntervalError T ψy₂ (fun _ ↦ 0) y Y z Z := by
  rw [qoiIntervalError_def, qoiIntervalError_def, qoiIntervalError_zero_ψz,
    l2TimeInner_add_right h₁ h₂]
  ring

/-- Linearity of `qoiTerminalError` in the differential terminal weight `ζy`. -/
theorem qoiTerminalError_add_left {n m : ℕ} (T : ℝ)
    (ζy₁ ζy₂ : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminalError T (ζy₁ + ζy₂) ζz y Y z Z =
      qoiTerminalError T ζy₁ ζz y Y z Z + qoiTerminalError T ζy₂ 0 y Y z Z := by
  rw [qoiTerminalError_def, qoiTerminalError_def, qoiTerminalError_zero_ζz, inner_add_right]
  ring

/-! ### 5. Secant Linearization Identities and Symmetries -/

section SecantOperatorsProps
variable {n m k : ℕ}

@[simp] theorem secantBarFst_const_snd (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    secantBarFst (fun u (_ : EuclideanSpace ℝ (Fin k)) s ↦ g u s) y Y z Z t =
      secantBarHessenberg g y Y t := by
  rw [secantBarFst_def, secantBarHessenberg_def, secantFDerivFst_const_snd]

@[simp] theorem secantBarSnd_const_snd (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin k))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarSnd (fun u (_ : EuclideanSpace ℝ (Fin m)) s ↦ g u s) y Y z Z t = 0 := by
  rw [secantBarSnd_def, secantFDerivSnd_const_snd]

@[simp, grind =] theorem secantBarFst_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarFst F Y Y Z Z t = daeFDerivY F (Y t) (Z t) t := by
  rw [secantBarFst_def, secantFDerivFst_self, daeFDerivY_def]

@[simp, grind =] theorem secantBarSnd_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarSnd F Y Y Z Z t = daeFDerivZ F (Y t) (Z t) t := by
  rw [secantBarSnd_def, secantFDerivSnd_self, daeFDerivZ_def]

@[simp, grind =] theorem secantBarHessenberg_self
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    secantBarHessenberg g Y Y t = hessenbergFDerivY g (Y t) t := by
  rw [secantBarHessenberg_def, secantFDeriv_self, hessenbergFDerivY_def]

/-- Exact two-state secant identity `\bar{F}_y(t)(y(t) - Y(t)) + \bar{F}_z(t)(z(t) - Z(t)) =
F(y(t), z(t), t) - F(Y(t), Z(t), t)`. -/
theorem secantBarFst_add_secantBarSnd_apply_sub_of_contDiff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {t : ℝ} (hF : ContDiff ℝ 1 (Function.uncurry (fun u v ↦ F u v t)))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    secantBarFst F y Y z Z t (y t - Y t) + secantBarSnd F y Y z Z t (z t - Z t) =
      F (y t) (z t) t - F (Y t) (Z t) t := by
  rw [secantBarFst_def, secantBarSnd_def]
  exact secantFDerivFst_add_secantFDerivSnd_apply_sub_of_contDiff hF (y t) (Y t) (z t) (Z t)

/-- Exact single-state Hessenberg secant identity
`\bar{g}_y(t)(y(t) - Y(t)) = g(y(t), t) - g(Y(t), t)`. -/
theorem secantBarHessenberg_apply_sub_of_contDiff
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hg : ContDiff ℝ 1 (fun u ↦ g u t)) (y Y : ℝ → EuclideanSpace ℝ (Fin n)) :
    secantBarHessenberg g y Y t (y t - Y t) = g (y t) t - g (Y t) t := by
  rw [secantBarHessenberg_def]; exact secantFDeriv_apply_sub_of_contDiff hg (y t) (Y t)

private theorem secantPoint_one_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y Y : E) (s : ℝ) : secantPoint Y y (1 - s) = secantPoint y Y s := by
  rw [secantPoint_def, secantPoint_def, sub_sub_cancel, add_comm]

/-- Symmetry of `secantBarSnd` under swapping `(y, z)` and `(Y, Z)`. -/
theorem secantBarSnd_comm
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarSnd F Y y Z z t = secantBarSnd F y Y z Z t := by
  rw [secantBarSnd_def, secantBarSnd_def, secantFDerivSnd_def, secantFDerivSnd_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ fderiv ℝ (fun v ↦ F (secantPoint (Y t) (y t) s) v t) (secantPoint (Z t) (z t) s))
    (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [secantPoint_one_sub]

/-- Symmetry of `secantBarHessenberg` under swapping `y` and `Y`. -/
theorem secantBarHessenberg_comm
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    secantBarHessenberg g Y y t = secantBarHessenberg g y Y t := by
  rw [secantBarHessenberg_def, secantBarHessenberg_def, secantFDeriv_def, secantFDeriv_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ fderiv ℝ (fun u ↦ g u t) (secantPoint (Y t) (y t) s)) (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [secantPoint_one_sub]

end SecantOperatorsProps

end Papers.arxiv_2507_03712
