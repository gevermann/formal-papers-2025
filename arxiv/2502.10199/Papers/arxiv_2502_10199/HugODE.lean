module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2502_10199.ProjectorDeriv
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous-Time Hug ODE, Theorem 3, Proposition 4, and Geodesic Reduction

Formalization of Section 3.2 (`\eqref{eq:odebis1}`–`\eqref{eq:odebis3}`, Theorem 3
`\label{th:odebis}`, Proposition 4 `\label{prop:components}`, `\eqref{eq:ode2}`–`\eqref{eq:ode3}`),
Section 3.4 Example 1 (`v_⊥(0) = 0` constrained geodesic reduction, lines 489–495), and
Sections 5.3–5.4 of Andrieu and Sanz-Serna ("On the unconventional Hug integrator",
`arXiv:2502.10199`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section DefinitionsAndSmoothness

variable {m n : ℕ}

/-- Velocity right-hand side of the continuous-time Hug ODE (`\eqref{eq:odebis2}`):
`F_v(x, v) = (N'_∥(x)[(T(x) - N(x)) v] - N'_⊥(x)[(T(x) - N(x)) v]) v`. -/
def hugODEVelRHS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let w := (tangentProj f x - normalProj f x) v
  (normalProjDerivPar f x w - normalProjDerivPerp f x w) v

/-- Full state-space vector field `F(x, v) = (T(x) v, F_v(x, v))` on `ℝⁿ × ℝⁿ`
(`\eqref{eq:odebis1}`–`\eqref{eq:odebis2}`). -/
def hugODERHS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (tangentProj f p.1 p.2, hugODEVelRHS f p.1 p.2)

theorem hugODEVelRHS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    hugODEVelRHS f x v =
      (normalProjDerivPar f x ((tangentProj f x - normalProj f x) v) -
        normalProjDerivPerp f x ((tangentProj f x - normalProj f x) v)) v := rfl

theorem hugODERHS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    hugODERHS f (x, v) = (tangentProj f x v, hugODEVelRHS f x v) := rfl

/-- Equivalent split-component form `\eqref{eq:odebis3}` (`§3.2`, line 385): with `v_∥ = T(x) v`
and `v_⊥ = N(x) v`,
`F_v(x, v) = N'_∥(x)[v_∥ - v_⊥] v_⊥ - N'_⊥(x)[v_∥ - v_⊥] v_∥`. -/
theorem hugODEVelRHS_eq_components
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    let vpar := tangentProj f x v
    let vperp := normalProj f x v
    hugODEVelRHS f x v =
      normalProjDerivPar f x (vpar - vperp) vperp -
        normalProjDerivPerp f x (vpar - vperp) vpar := by
  intro vpar vperp
  rw [hugODEVelRHS_def]
  have hw : (tangentProj f x - normalProj f x) v = vpar - vperp := rfl
  have hv : v = vpar + vperp := (tangentProj_apply_add_normalProj_apply f x v).symm
  rw [hw]
  conv_lhs => rw [hv]
  rw [sub_apply, map_add, map_add, normalProjDerivPar_apply_tangentProj hx,
    normalProjDerivPerp_apply_normalProj, zero_add, add_zero]

/-- Solution predicate for the continuous-time Hug ODE `\eqref{eq:odebis1}`–`\eqref{eq:odebis2}`
on a time set `s : Set ℝ`. -/
def IsHugODESolutionOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (s : Set ℝ) (x v : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ s,
    HasDerivAt x (tangentProj f (x t) (v t)) t ∧
    HasDerivAt v (hugODEVelRHS f (x t) (v t)) t

/-- Global solution predicate for the continuous-time Hug ODE on all of `ℝ`. -/
def IsHugODESolution (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsHugODESolutionOn f Set.univ x v

theorem IsHugODESolutionOn.hasDerivAt_prod
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ (x r, v r)) (hugODERHS f (x t, v t)) t :=
  (hsol t ht).1.prodMk (hsol t ht).2

/-- Explicit circular trajectory producer for `IsHugODESolutionOn` on the unit circle level set of
`gaussianLogDensity 1 1` (`§3.4`, isotropic case `a = b = 1`):
`x(t) = [cos(c t), sin(c t)]ᵀ`, `v(t) = [-c sin(c t), c cos(c t)]ᵀ`. -/
theorem isHugODESolutionOn_circle (s : Set ℝ) (c : ℝ) :
    IsHugODESolutionOn (gaussianLogDensity 1 1) s
      (fun t ↦ WithLp.toLp 2 ![Real.cos (c * t), Real.sin (c * t)])
      (fun t ↦ WithLp.toLp 2 ![-c * Real.sin (c * t), c * Real.cos (c * t)]) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.cos (c * t), Real.sin (c * t)]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![-c * Real.sin (c * t), c * Real.cos (c * t)]
  intro t _
  have hx_ne : x t ≠ 0 := by
    intro h0
    have h00 : x t 0 = 0 := by rw [h0]; rfl
    have h01 : x t 1 = 0 := by rw [h0]; rfl
    have hsq := Real.cos_sq_add_sin_sq (c * t)
    change Real.cos (c * t) = 0 at h00
    change Real.sin (c * t) = 0 at h01
    rw [h00, h01] at hsq
    norm_num at hsq
  have hrank : HasFullRowRankAt (gaussianLogDensity 1 1) (x t) :=
    hasFullRowRankAt_gaussianLogDensity zero_lt_one zero_lt_one hx_ne
  have hv_mem : v t ∈ tangentSubspace (gaussianLogDensity 1 1) (x t) := by
    rw [mem_tangentSubspace_iff]
    ext i
    fin_cases i
    change fderiv ℝ (gaussianLogDensity 1 1) (x t) (v t) 0 = 0
    rw [fderiv_gaussianLogDensity_apply]
    change -2 * 1 * Real.cos (c * t) * (-c * Real.sin (c * t)) -
      2 * 1 * Real.sin (c * t) * (c * Real.cos (c * t)) = 0
    ring
  have htan : tangentProj (gaussianLogDensity 1 1) (x t) (v t) = v t :=
    (mem_tangentSubspace_iff_tangentProj_eq_self _ _ _).mp hv_mem
  have hnorm : normalProj (gaussianLogDensity 1 1) (x t) (v t) = 0 :=
    (mem_tangentSubspace_iff_normalProj_eq_zero _ _ _).mp hv_mem
  have hct : HasDerivAt (fun r : ℝ ↦ c * r) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  refine ⟨?_, ?_⟩
  · rw [htan]
    have h0 : HasDerivAt (fun r : ℝ ↦ Real.cos (c * r)) (-Real.sin (c * t) * c) t :=
      (Real.hasDerivAt_cos (c * t)).comp t hct
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (c * r)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t hct
    have hvec := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hfun :
        ((fun r ↦ Real.cos (c * r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          fun r ↦ Real.sin (c * r) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = x := by
      ext r i
      fin_cases i <;> simp [x, EuclideanSpace.single]
    rw [hfun] at hvec
    refine hvec.congr_deriv ?_
    ext i
    fin_cases i
    · simp [v, EuclideanSpace.single]; ring
    · simp [v, EuclideanSpace.single]; ring
  · have hpar0 : normalProjDerivPar (gaussianLogDensity 1 1) (x t) (v t) (v t) = 0 :=
      normalProjDerivPar_apply_of_mem_tangentSubspace hrank hv_mem
    have hperp : normalProjDerivPerp (gaussianLogDensity 1 1) (x t) (v t) (v t) =
        c ^ 2 • x t := by
      rw [normalProjDerivPerp_gaussianLogDensity zero_lt_one zero_lt_one hx_ne (v t) (v t)]
      have hx0 : x t 0 = Real.cos (c * t) := rfl
      have hx1 : x t 1 = Real.sin (c * t) := rfl
      have hv0 : v t 0 = -c * Real.sin (c * t) := rfl
      have hv1 : v t 1 = c * Real.cos (c * t) := rfl
      have hden : (1 : ℝ) ^ 2 * x t 0 ^ 2 + (1 : ℝ) ^ 2 * x t 1 ^ 2 = 1 := by
        rw [hx0, hx1]
        simp
      have hcross : v t 1 * x t 0 - v t 0 * x t 1 = c := by
        rw [hx0, hx1, hv0, hv1]
        calc c * Real.cos (c * t) * Real.cos (c * t) - -c * Real.sin (c * t) * Real.sin (c * t)
            = c * (Real.cos (c * t) ^ 2 + Real.sin (c * t) ^ 2) := by ring
          _ = c := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hdot : -1 * x t 1 * v t 0 + 1 * x t 0 * v t 1 = c := by
        rw [hx0, hx1, hv0, hv1]
        calc -1 * Real.sin (c * t) * (-c * Real.sin (c * t)) +
              1 * Real.cos (c * t) * (c * Real.cos (c * t))
            = c * (Real.cos (c * t) ^ 2 + Real.sin (c * t) ^ 2) := by ring
          _ = c := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hden, hcross, hdot]
      ext i
      fin_cases i
      · change (1 * 1 * (c / 1 ^ 2) * c) * (1 * Real.cos (c * t)) = c ^ 2 * Real.cos (c * t)
        ring
      · change (1 * 1 * (c / 1 ^ 2) * c) * (1 * Real.sin (c * t)) = c ^ 2 * Real.sin (c * t)
        ring
    have hrhs : hugODEVelRHS (gaussianLogDensity 1 1) (x t) (v t) = -(c ^ 2 • x t) := by
      rw [hugODEVelRHS_def, sub_apply, sub_apply, htan, hnorm, sub_zero, hpar0, hperp, zero_sub]
    rw [hrhs]
    have h0 : HasDerivAt (fun r : ℝ ↦ -c * Real.sin (c * r)) (-c * (Real.cos (c * t) * c)) t :=
      ((Real.hasDerivAt_sin (c * t)).comp t hct).const_mul (-c)
    have h1 : HasDerivAt (fun r : ℝ ↦ c * Real.cos (c * r)) (c * (-Real.sin (c * t) * c)) t :=
      ((Real.hasDerivAt_cos (c * t)).comp t hct).const_mul c
    have hvec := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hfun :
        ((fun r ↦ (-c * Real.sin (c * r)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          fun r ↦ (c * Real.cos (c * r)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = v := by
      ext r i
      fin_cases i <;> simp [v, EuclideanSpace.single]
    rw [hfun] at hvec
    refine hvec.congr_deriv ?_
    ext i
    fin_cases i
    · simp [x, EuclideanSpace.single]; ring
    · simp [x, EuclideanSpace.single]; ring

/-- Factorization `F_v(x, v) = R(x) (N'(x)[(T(x) - N(x)) v] v)` under full row rank
(`§3.1`–`§3.2`). -/
theorem hugODEVelRHS_eq_hugReflect_normalProjDeriv
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    hugODEVelRHS f x v =
      hugReflect f x (normalProjDeriv f x ((tangentProj f x - normalProj f x) v) v) := by
  rw [hugODEVelRHS_def, sub_apply, normalProjDeriv_apply, add_apply,
    hugReflect_eq_tangentProj_sub_normalProj, map_add]
  simp only [sub_apply, tangentProj_apply_normalProjDerivPerp hx,
    normalProj_apply_normalProjDerivPerp hx, tangentProj_apply_normalProjDerivPar,
    normalProj_apply_normalProjDerivPar]
  abel

/-- On `{x | HasFullRowRankAt f x}`, `F_v(x, v) = R(x) (Df_N(x)[(T(x) - N(x)) v] v)` where
`Df_N = fderiv ℝ (normalProj f)`. -/
theorem hugODEVelRHS_eq_hugReflect_fderiv_normalProj
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    hugODEVelRHS f x v =
      hugReflect f x (fderiv ℝ (normalProj f) x ((tangentProj f x - normalProj f x) v) v) := by
  rw [hugODEVelRHS_eq_hugReflect_normalProjDeriv hx, (hasFDerivAt_normalProj hf hx).fderiv]

/-- Regularity of the Hug ODE vector field (`§3.2`–`§3.3`): when `f` is `C^{k+2}`, `hugODERHS f`
is `C^k` on `{p | HasFullRowRankAt f p.1}`. -/
theorem contDiffOn_hugODERHS {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ (k + 2) f) :
    ContDiffOn ℝ k (hugODERHS f)
      ({x | HasFullRowRankAt f x} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | HasFullRowRankAt f x}
  let Dom := U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
  have h1_le_k2 : (1 : WithTop ℕ∞) ≤ k + 2 :=
    le_add_of_nonneg_of_le zero_le (by norm_num)
  have h2_le_k2 : (2 : WithTop ℕ∞) ≤ k + 2 :=
    le_add_of_nonneg_of_le zero_le le_rfl
  have hopen : IsOpen U :=
    isOpen_hasFullRowRankAt (hf.of_le h1_le_k2)
  have hk1 : (k + 1 : WithTop ℕ∞) + 1 = k + 2 := by
    rw [add_assoc]
    norm_num
  have hN_k1 : ContDiffOn ℝ (k + 1) (normalProj f) U :=
    contDiffOn_normalProj (k := k + 1) (hk1 ▸ hf)
  have hN_k : ContDiffOn ℝ k (normalProj f) U :=
    hN_k1.of_le (by exact_mod_cast le_self_add)
  have hT_k : ContDiffOn ℝ k (tangentProj f) U :=
    contDiffOn_const.sub hN_k
  have hR_k : ContDiffOn ℝ k (hugReflect f) U :=
    contDiffOn_const.sub (hN_k.const_smul (2 : ℝ))
  have hdN_k : ContDiffOn ℝ k (fderiv ℝ (normalProj f)) U :=
    hN_k1.fderiv_of_isOpen hopen le_rfl
  have hfst_comp :
      ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1) Dom :=
    contDiff_fst.contDiffOn
  have hsnd_comp :
      ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2) Dom :=
    contDiff_snd.contDiffOn
  have hN_dom : ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      normalProj f p.1) Dom :=
    hN_k.comp hfst_comp (fun _ hp ↦ hp.1)
  have hT_dom : ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      tangentProj f p.1) Dom :=
    hT_k.comp hfst_comp (fun _ hp ↦ hp.1)
  have hR_dom : ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hugReflect f p.1) Dom :=
    hR_k.comp hfst_comp (fun _ hp ↦ hp.1)
  have hdN_dom : ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (normalProj f) p.1) Dom :=
    hdN_k.comp hfst_comp (fun _ hp ↦ hp.1)
  have hpos_rhs : ContDiffOn ℝ k
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ tangentProj f p.1 p.2) Dom :=
    hT_dom.clm_apply hsnd_comp
  have hw_dom : ContDiffOn ℝ k
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (tangentProj f p.1 - normalProj f p.1) p.2) Dom :=
    (hT_dom.sub hN_dom).clm_apply hsnd_comp
  have hvel_rhs : ContDiffOn ℝ k
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        hugReflect f p.1 (fderiv ℝ (normalProj f) p.1
          ((tangentProj f p.1 - normalProj f p.1) p.2) p.2)) Dom :=
    hR_dom.clm_apply ((hdN_dom.clm_apply hw_dom).clm_apply hsnd_comp)
  refine (hpos_rhs.prodMk hvel_rhs).congr fun p hp ↦ ?_
  rw [hugODERHS_def, hugODEVelRHS_eq_hugReflect_fderiv_normalProj
    (hf.of_le h2_le_k2) hp.1 p.2]

end DefinitionsAndSmoothness

section Theorem3AndProposition4

variable {m n : ℕ}

private def velBilin (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let diffL : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (normalProjDeriv f x).comp (tangentProj f x - normalProj f x)
  let reflL : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (hugReflect f x)
  reflL.comp diffL

private lemma velBilin_apply_self
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (u : EuclideanSpace ℝ (Fin n)) :
    velBilin f x u u = hugODEVelRHS f x u :=
  (hugODEVelRHS_eq_hugReflect_normalProjDeriv hx u).symm

private lemma hasFDerivAt_hugODEVelRHS
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hugODEVelRHS f x)
      ((velBilin f x).flip v + velBilin f x v) v := by
  have heq : hugODEVelRHS f x = fun u ↦ velBilin f x u u :=
    funext fun u ↦ (velBilin_apply_self hx u).symm
  rw [heq]
  refine (((ContinuousLinearMap.hasFDerivAt (velBilin f x) (x := v)).clm_apply
    (hasFDerivAt_id v))).congr_fderiv ?_
  ext u
  simp [add_comm]

/-- **Theorem 3, Item 1 (`\label{th:odebis}`, `\eqref{eq:div}`–`\eqref{eq:divv}`)**: the Hug ODE
vector field on `ℝⁿ × ℝⁿ` is divergence-free (`div_{(x,v)} F(x, v) = 0`) at every full-row-rank
point `(x, v)`. -/
theorem divergence_hugODERHS_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {x : EuclideanSpace ℝ (Fin n)} (hx : HasFullRowRankAt f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n,
        ⟪EuclideanSpace.single j 1,
          fderiv ℝ (fun y ↦ (hugODERHS f (y, v)).1) x (EuclideanSpace.single j 1)⟫_ℝ) +
      (∑ j : Fin n,
        ⟪EuclideanSpace.single j 1,
          fderiv ℝ (fun u ↦ (hugODERHS f (x, u)).2) v (EuclideanSpace.single j 1)⟫_ℝ) = 0 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j 1
  -- Position divergence: `div_x(T(x) v) = - ∑ j, ⟪e_j, N'(x)[e_j] v⟫` (`\eqref{eq:divx}`).
  have hpos_fderiv : fderiv ℝ (fun y ↦ (hugODERHS f (y, v)).1) x =
      (-normalProjDeriv f x).flip v := by
    have h1 : HasFDerivAt (fun y ↦ tangentProj f y v)
        ((-normalProjDeriv f x).flip v) x :=
      ((hasFDerivAt_tangentProj hf hx).clm_apply (hasFDerivAt_const v x)).congr_fderiv
        (by ext u; simp)
    exact h1.fderiv
  have hdivx :
      (∑ j : Fin n,
        ⟪e j, fderiv ℝ (fun y ↦ (hugODERHS f (y, v)).1) x (e j)⟫_ℝ) =
      -(∑ j : Fin n, ⟪e j, normalProjDeriv f x (e j) v⟫_ℝ) := by
    rw [hpos_fderiv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, neg_apply, normalProjDeriv_apply, add_apply,
      inner_add_right, inner_neg_right]
  -- Velocity divergence (`\eqref{eq:divv}`):
  -- `div_v(B(v, v)) = ∑ j, ⟪e_j, B(e_j, v)⟫ + ∑ j, ⟪e_j, B(v, e_j)⟫`.
  have hvel_fderiv : fderiv ℝ (fun u ↦ (hugODERHS f (x, u)).2) v =
      (velBilin f x).flip v + velBilin f x v :=
    (hasFDerivAt_hugODEVelRHS hx v).fderiv
  have hdivv_split :
      (∑ j : Fin n,
        ⟪e j, fderiv ℝ (fun u ↦ (hugODERHS f (x, u)).2) v (e j)⟫_ℝ) =
      (∑ j : Fin n, ⟪e j, velBilin f x (e j) v⟫_ℝ) +
      (∑ j : Fin n, ⟪e j, velBilin f x v (e j)⟫_ℝ) := by
    rw [hvel_fderiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_apply, ContinuousLinearMap.flip_apply, inner_add_right]
  -- Second velocity sum vanishes because `R(x) N'(x)[w]` is skew-adjoint (`\eqref{eq:nprimetwo}`).
  have hskew_sum : (∑ j : Fin n, ⟪e j, velBilin f x v (e j)⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrew : velBilin f x v (e j) =
        normalProjDerivPar f x ((tangentProj f x - normalProj f x) v) (e j) -
        normalProjDerivPerp f x ((tangentProj f x - normalProj f x) v) (e j) := by
      dsimp only [velBilin]
      simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        normalProjDeriv_apply, add_apply, hugReflect_eq_tangentProj_sub_normalProj, sub_apply,
        map_add, tangentProj_apply_normalProjDerivPerp hx, normalProj_apply_normalProjDerivPerp hx,
        tangentProj_apply_normalProjDerivPar, normalProj_apply_normalProjDerivPar]
      abel
    rw [hrew, inner_sub_right,
      real_inner_comm (normalProjDerivPar f x ((tangentProj f x - normalProj f x) v) (e j)) (e j),
      inner_normalProjDerivPar_left, sub_self]
  -- First velocity sum equals `∑ k, ⟪e_k, N'(x)[e_k] v⟫` by orthogonal invariance
  -- (`\eqref{eq:divsimilarity}`).
  have hsim_sum :
      (∑ j : Fin n, ⟪e j, velBilin f x (e j) v⟫_ℝ) =
      ∑ k : Fin n, ⟪e k, normalProjDeriv f x (e k) v⟫_ℝ := by
    let R := hugReflect f x
    have hterm : ∀ j : Fin n,
        ⟪e j, velBilin f x (e j) v⟫_ℝ = ⟪R (e j), normalProjDeriv f x (R (e j)) v⟫_ℝ := by
      intro j
      have hv1 : velBilin f x (e j) v = R (normalProjDeriv f x (R (e j)) v) := by
        dsimp only [velBilin, R]
        rw [hugReflect_eq_tangentProj_sub_normalProj]
        rfl
      rw [hv1, ← ContinuousLinearMap.adjoint_inner_left, adjoint_hugReflect]
    simp_rw [hterm]
    have hbasis_expand : ∀ u : EuclideanSpace ℝ (Fin n),
        u = ∑ k : Fin n, ⟪e k, u⟫_ℝ • e k := by
      intro u
      ext i
      simp [e, PiLp.inner_apply, EuclideanSpace.single, Pi.single_apply, Finset.sum_ite_eq']
    have hortho_coeff : ∀ k l : Fin n,
        (∑ j : Fin n, ⟪e k, R (e j)⟫_ℝ * ⟪e l, R (e j)⟫_ℝ) = if k = l then 1 else 0 := by
      intro k l
      have hR_adj_k : ∀ j : Fin n, ⟪e k, R (e j)⟫_ℝ = ⟪R (e k), e j⟫_ℝ := by
        intro j
        rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_hugReflect]
      have hR_adj_l : ∀ j : Fin n, ⟪e l, R (e j)⟫_ℝ = ⟪R (e l), e j⟫_ℝ := by
        intro j
        rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_hugReflect]
      simp_rw [hR_adj_k, hR_adj_l]
      have hinner : ⟪R (e k), R (e l)⟫_ℝ = ∑ j : Fin n, ⟪R (e k), e j⟫_ℝ * ⟪R (e l), e j⟫_ℝ := by
        conv_lhs =>
          rhs
          rw [hbasis_expand (R (e l))]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, mul_comm, real_inner_comm (e j) (R (e l))]
      rw [← hinner, inner_hugReflect]
      simp [e, PiLp.inner_apply, EuclideanSpace.single, eq_comm]
    calc (∑ j : Fin n, ⟪R (e j), normalProjDeriv f x (R (e j)) v⟫_ℝ)
        = ∑ j : Fin n,
            ⟪∑ l : Fin n, ⟪e l, R (e j)⟫_ℝ • e l,
              normalProjDeriv f x (∑ k : Fin n, ⟪e k, R (e j)⟫_ℝ • e k) v⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hbasis_expand (R (e j))]
      _ = ∑ k : Fin n, ∑ l : Fin n,
            (∑ j : Fin n, ⟪e k, R (e j)⟫_ℝ * ⟪e l, R (e j)⟫_ℝ) *
              ⟪e l, normalProjDeriv f x (e k) v⟫_ℝ := by
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ k : Fin n, ⟪e k, normalProjDeriv f x (e k) v⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [hortho_coeff]
  rw [hdivx, hdivv_split, hskew_sum, hsim_sum]
  ring

/-- **Theorem 3, Item 2 (`\label{th:odebis}`, lines 394 & 827–829)**: the continuous-time Hug ODE
is time-reversible: if `(x(t), v(t))` is a solution on `s`, then `(x(-t), -v(-t))` is a solution
on `{t | -t ∈ s}`. -/
theorem isHugODESolutionOn_timeReversal
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v) :
    IsHugODESolutionOn f {t | -t ∈ s} (fun t ↦ x (-t)) (fun t ↦ -v (-t)) := by
  intro t ht
  obtain ⟨hx, hv⟩ := hsol (-t) ht
  have hneg_id : HasDerivAt (fun r : ℝ ↦ -r) (-1) t :=
    (hasDerivAt_id t).neg.congr_deriv (by norm_num)
  refine ⟨?_, ?_⟩
  · refine (hx.scomp t hneg_id).congr_deriv ?_
    simp [map_neg]
  · refine ((hv.scomp t hneg_id).neg).congr_deriv ?_
    have hpar_neg : ∀ w z,
        normalProjDerivPar f (x (-t)) (-w) z = -normalProjDerivPar f (x (-t)) w z := by
      intro w z
      refine ext_inner_right ℝ fun y ↦ ?_
      simp only [inner_neg_left, inner_neg_right, inner_normalProjDerivPar_left,
        normalProjDerivPerp_apply, map_neg, neg_apply]
    have hperp_neg : ∀ w z,
        normalProjDerivPerp f (x (-t)) (-w) z = -normalProjDerivPerp f (x (-t)) w z := by
      intro w z
      simp only [normalProjDerivPerp_apply, map_neg, neg_apply]
    have hquad : hugODEVelRHS f (x (-t)) (-v (-t)) = hugODEVelRHS f (x (-t)) (v (-t)) := by
      rw [hugODEVelRHS_def, hugODEVelRHS_def]
      simp only [sub_apply, map_neg, hpar_neg, hperp_neg]
      abel
    rw [hquad, neg_smul, one_smul, neg_neg]

/-- **Theorem 3, Item 3a (`\label{th:odebis}`, lines 395 & 831–839)**: along any solution of the
Hug ODE at full-row-rank points, `(d/dt) ‖v(t)‖² = 0`. -/
theorem hasDerivAt_norm_sq_hugODESolution
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v)
    (hrank : ∀ t ∈ s, HasFullRowRankAt f (x t))
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ ‖v r‖ ^ 2) 0 t := by
  obtain ⟨_, hv⟩ := hsol t ht
  have hinner : (fun r ↦ ‖v r‖ ^ 2) = fun r ↦ ⟪v r, v r⟫_ℝ :=
    funext fun r ↦ (real_inner_self_eq_norm_sq (v r)).symm
  rw [hinner]
  refine (HasDerivAt.inner (𝕜 := ℝ) hv hv).congr_deriv ?_
  rw [hugODEVelRHS_eq_components (hrank t ht) (v t)]
  let vpar := tangentProj f (x t) (v t)
  let vperp := normalProj f (x t) (v t)
  let w := vpar - vperp
  have hv_split : v t = vpar + vperp := (tangentProj_apply_add_normalProj_apply f (x t) (v t)).symm
  have h1 : ⟪v t, normalProjDerivPar f (x t) w vperp⟫_ℝ =
      ⟪vpar, normalProjDerivPar f (x t) w vperp⟫_ℝ := by
    conv_lhs => rw [hv_split]
    rw [inner_add_left, real_inner_comm ((normalProjDerivPar f (x t) w) vperp) vperp,
      (mem_normalSubspace_iff f (x t) vperp).mp (normalProj_apply_mem_normalSubspace _ _ _) _
        (normalProjDerivPar_apply_mem_tangentSubspace w vperp), add_zero]
  have h2 : ⟪v t, normalProjDerivPerp f (x t) w vpar⟫_ℝ =
      ⟪vperp, normalProjDerivPerp f (x t) w vpar⟫_ℝ := by
    conv_lhs => rw [hv_split]
    rw [inner_add_left,
      (mem_normalSubspace_iff f (x t) _).mp
        (normalProjDerivPerp_apply_mem_normalSubspace (hrank t ht) w vpar) vpar
        (tangentProj_apply_mem_tangentSubspace _ _ _), zero_add]
  have h3 : ⟪normalProjDerivPar f (x t) w vperp - normalProjDerivPerp f (x t) w vpar, v t⟫_ℝ =
      ⟪v t, normalProjDerivPar f (x t) w vperp - normalProjDerivPerp f (x t) w vpar⟫_ℝ :=
    real_inner_comm _ _
  rw [h3, inner_sub_right, h1, h2, inner_normalProjDerivPar_right,
    real_inner_comm ((normalProjDerivPerp f (x t) w) vpar) vperp]
  ring

private lemma eq_of_convex_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → E} (hg : ∀ r ∈ I, HasDerivAt g 0 r)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ := by
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  · have hsub : Set.Icc (min t₀ t) (max t₀ t) ⊆ I := by
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact hI.ordConnected.out ht₀ ht
      · rw [min_eq_right hle, max_eq_left hle]
        exact hI.ordConnected.out ht ht₀
    have hud : UniqueDiffOn ℝ (Set.Icc (min t₀ t) (max t₀ t)) :=
      uniqueDiffOn_Icc (min_lt_max.mpr hne.symm)
    exact (convex_Icc (min t₀ t) (max t₀ t)).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hg r (hsub hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        have hgr : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ (0 : E)) r :=
          hg r (hsub hr)
        rw [hgr.differentiableAt.fderivWithin (hud r hr), hgr.fderiv]
        simp)
      Set.right_mem_uIcc Set.left_mem_uIcc

/-- **Theorem 3, Item 3b (`\label{th:odebis}`)**: Euclidean speed `‖v(t)‖` is constant on every
convex interval `I ⊆ s`. -/
theorem norm_hugODESolution_eq_initial
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s I : Set ℝ} (hI : Convex ℝ I) (hIs : I ⊆ s)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v)
    (hrank : ∀ t ∈ s, HasFullRowRankAt f (x t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    ‖v t‖ = ‖v t₀‖ := by
  have hconst := eq_of_convex_hasDerivAt_zero hI
    (fun r hr ↦ hasDerivAt_norm_sq_hugODESolution hsol hrank (hIs hr)) ht₀ ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- **Theorem 3, Item 4a (`\label{th:odebis}`, lines 396 & 841–845)**: along any solution of the
Hug ODE (`f` `C¹`), `(d/dt)(f(x(t))) = 0`. -/
theorem hasDerivAt_comp_hugODESolution
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) {s : Set ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ f (x r)) 0 t := by
  obtain ⟨hx, _⟩ := hsol t ht
  have hdf := ((hf.differentiable one_ne_zero).differentiableAt (x := x t)).hasFDerivAt
  refine (hdf.comp_hasDerivAt t hx).congr_deriv ?_
  exact fderiv_tangentProj_apply f (x t) (v t)

/-- **Theorem 3, Item 4b (`\label{th:odebis}`)**: `x(t)` remains on the level manifold
`ℳ(f(x(t₀)))` for all `t` in any convex interval `I ⊆ s`. -/
theorem comp_hugODESolution_eq_initial
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) {s I : Set ℝ} (hI : Convex ℝ I) (hIs : I ⊆ s)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    f (x t) = f (x t₀) :=
  eq_of_convex_hasDerivAt_zero hI
    (fun _ hr ↦ hasDerivAt_comp_hugODESolution hf hsol (hIs hr)) ht₀ ht

/-- **Proposition 4, Equation `\eqref{eq:ode2}` (`\label{prop:components}`, lines 406 & 848–856)**:
along a solution `(x(t), v(t))` of the Hug ODE (`f` `C²`), the tangential velocity component
`v_∥(t) = T(x(t)) v(t)` satisfies
`(d/dt) v_∥ = -N'_∥(x)[v_⊥] v_⊥ - N'_⊥(x)[v_∥] v_∥`. -/
theorem hasDerivAt_tangentProj_hugODESolution
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {s : Set ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v)
    (hrank : ∀ t ∈ s, HasFullRowRankAt f (x t))
    {t : ℝ} (ht : t ∈ s) :
    let vpar := tangentProj f (x t) (v t)
    let vperp := normalProj f (x t) (v t)
    HasDerivAt (fun r ↦ tangentProj f (x r) (v r))
      (-normalProjDerivPar f (x t) vperp vperp - normalProjDerivPerp f (x t) vpar vpar) t := by
  intro vpar vperp
  obtain ⟨hx, hv⟩ := hsol t ht
  have hT_deriv : HasDerivAt (fun r ↦ tangentProj f (x r)) (-normalProjDeriv f (x t) vpar) t :=
    (hasFDerivAt_tangentProj hf (hrank t ht)).comp_hasDerivAt t hx
  have hprod := hT_deriv.clm_apply hv
  refine hprod.congr_deriv ?_
  rw [hugODEVelRHS_eq_components (hrank t ht) (v t)]
  have hv_split : v t = vpar + vperp := (tangentProj_apply_add_normalProj_apply f (x t) (v t)).symm
  have h1 : (-normalProjDeriv f (x t) vpar) (v t) =
      -normalProjDerivPerp f (x t) vpar vpar - normalProjDerivPar f (x t) vpar vperp := by
    rw [hv_split, neg_apply, normalProjDeriv_apply, add_apply, map_add, map_add,
      normalProjDerivPerp_apply_normalProj, normalProjDerivPar_apply_tangentProj (hrank t ht)]
    abel
  have h2 : tangentProj f (x t)
      (normalProjDerivPar f (x t) (vpar - vperp) vperp -
        normalProjDerivPerp f (x t) (vpar - vperp) vpar) =
      normalProjDerivPar f (x t) vpar vperp - normalProjDerivPar f (x t) vperp vperp := by
    have hsub_par : normalProjDerivPar f (x t) (vpar - vperp) vperp =
        normalProjDerivPar f (x t) vpar vperp - normalProjDerivPar f (x t) vperp vperp := by
      refine ext_inner_right ℝ fun y ↦ ?_
      simp only [inner_sub_left, inner_sub_right, inner_normalProjDerivPar_left,
        normalProjDerivPerp_apply, map_sub, sub_apply]
    rw [map_sub, tangentProj_apply_normalProjDerivPar,
      tangentProj_apply_normalProjDerivPerp (hrank t ht), sub_zero, hsub_par]
  rw [h1, h2]
  abel

/-- **Proposition 4, Equation `\eqref{eq:ode3}` (`\label{prop:components}`, lines 409 & 857)**:
along a solution `(x(t), v(t))` of the Hug ODE (`f` `C²`), the normal velocity component
`v_⊥(t) = N(x(t)) v(t)` satisfies
`(d/dt) v_⊥ = N'_∥(x)[v_∥] v_⊥ + N'_⊥(x)[v_⊥] v_∥`. -/
theorem hasDerivAt_normalProj_hugODESolution
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {s : Set ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f s x v)
    (hrank : ∀ t ∈ s, HasFullRowRankAt f (x t))
    {t : ℝ} (ht : t ∈ s) :
    let vpar := tangentProj f (x t) (v t)
    let vperp := normalProj f (x t) (v t)
    HasDerivAt (fun r ↦ normalProj f (x r) (v r))
      (normalProjDerivPar f (x t) vpar vperp + normalProjDerivPerp f (x t) vperp vpar) t := by
  intro vpar vperp
  obtain ⟨_, hv⟩ := hsol t ht
  have htan := hasDerivAt_tangentProj_hugODESolution hf hsol hrank ht
  have heq : (fun r ↦ normalProj f (x r) (v r)) =
      fun r ↦ v r - tangentProj f (x r) (v r) := by
    ext r
    rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel]
  rw [heq]
  refine (hv.sub htan).congr_deriv ?_
  rw [hugODEVelRHS_eq_components (hrank t ht) (v t)]
  have hsub_par : normalProjDerivPar f (x t) (vpar - vperp) vperp =
      normalProjDerivPar f (x t) vpar vperp - normalProjDerivPar f (x t) vperp vperp := by
    refine ext_inner_right ℝ fun y ↦ ?_
    simp only [inner_sub_left, inner_sub_right, inner_normalProjDerivPar_left,
      normalProjDerivPerp_apply, map_sub, sub_apply]
  have hsub_perp : normalProjDerivPerp f (x t) (vpar - vperp) vpar =
      normalProjDerivPerp f (x t) vpar vpar - normalProjDerivPerp f (x t) vperp vpar := by
    simp only [normalProjDerivPerp_apply, map_sub, sub_apply]
  rw [hsub_par, hsub_perp]
  abel

/-- **Section 3.4, Example 1 (`v_⊥(0) = 0` invariance, line 489)**: if `(x(t), v(t))` solves the
Hug ODE on `[0, T]` (`f` `C³`) and `v_⊥(0) = N(x(0)) v(0) = 0`, then `v_⊥(t) = 0` for all
`t ∈ [0, T]`. -/
theorem normalProj_hugODESolution_eq_zero_of_initial
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 3 f) {T : ℝ} (_hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t))
    (hinit : normalProj f (x 0) (v 0) = 0) :
    ∀ t ∈ Set.Icc 0 T, normalProj f (x t) (v t) = 0 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  let vperp : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ normalProj f (x t) (v t)
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).2.continuousAt.continuousWithinAt
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hdN_cont : ContinuousOn (fderiv ℝ (normalProj f)) {y | HasFullRowRankAt f y} :=
    (contDiffOn_normalProj (k := 1) (hf.of_le (by norm_num))).fderiv_of_isOpen hopen
      (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1) |>.continuousOn
  have hT_cont : ContinuousOn (tangentProj f) {y | HasFullRowRankAt f y} :=
    (contDiffOn_tangentProj (k := 0) (hf.of_le (by norm_num))).continuousOn
  have hdN_x : ContinuousOn (fun t ↦ fderiv ℝ (normalProj f) (x t)) (Set.Icc 0 T) :=
    hdN_cont.comp hx_cont hrank
  have hT_x : ContinuousOn (fun t ↦ tangentProj f (x t)) (Set.Icc 0 T) :=
    hT_cont.comp hx_cont hrank
  have hvpar_x : ContinuousOn (fun t ↦ tangentProj f (x t) (v t)) (Set.Icc 0 T) :=
    hT_x.clm_apply hv_cont
  have hNp_x : ContinuousOn (fun t ↦ normalProjDeriv f (x t)) (Set.Icc 0 T) :=
    hdN_x.congr fun t ht ↦ ((hasFDerivAt_normalProj hf2 (hrank t ht)).fderiv).symm
  obtain ⟨KT, hKT⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hT_x)).bddAbove
  obtain ⟨KN, hKN⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hNp_x)).bddAbove
  obtain ⟨Kv, hKv⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hvpar_x)).bddAbove
  let C : ℝ := (2 * max KT 0 + 1) * max KN 0 * max Kv 0
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := vperp) (a := 0) (b := T) (δ := ‖vperp 0‖) (K := C) (ε := 0)
    (fun t ht ↦
      (hasDerivAt_normalProj_hugODESolution hf2 hsol hrank ht).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hasDerivAt_normalProj_hugODESolution hf2 hsol hrank
        (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    le_rfl
    (fun t ht ↦ by
      have ht' := Set.Ico_subset_Icc_self ht
      have hKT' : ‖tangentProj f (x t)‖ ≤ max KT 0 :=
        le_trans (hKT ⟨t, ht', rfl⟩) (le_max_left KT 0)
      have hKN' : ‖normalProjDeriv f (x t)‖ ≤ max KN 0 :=
        le_trans (hKN ⟨t, ht', rfl⟩) (le_max_left KN 0)
      have hKv' : ‖tangentProj f (x t) (v t)‖ ≤ max Kv 0 :=
        le_trans (hKv ⟨t, ht', rfl⟩) (le_max_left Kv 0)
      let vpar := tangentProj f (x t) (v t)
      have hpar_eq : normalProjDerivPar f (x t) vpar (vperp t) =
          tangentProj f (x t) (normalProjDeriv f (x t) vpar (vperp t)) := by
        rw [normalProjDeriv_apply, add_apply, map_add,
          tangentProj_apply_normalProjDerivPerp (hrank t ht'),
          tangentProj_apply_normalProjDerivPar, zero_add]
      have hperp_eq : normalProjDerivPerp f (x t) (vperp t) vpar =
          normalProjDeriv f (x t) (vperp t) vpar -
            tangentProj f (x t) (normalProjDeriv f (x t) (vperp t) vpar) := by
        rw [normalProjDeriv_apply, add_apply, map_add,
          tangentProj_apply_normalProjDerivPerp (hrank t ht'),
          tangentProj_apply_normalProjDerivPar, zero_add, add_sub_cancel_right]
      have hpar_le : ‖normalProjDerivPar f (x t) vpar (vperp t)‖ ≤
          max KT 0 * max KN 0 * max Kv 0 * ‖vperp t‖ := by
        rw [hpar_eq]
        calc ‖tangentProj f (x t) (normalProjDeriv f (x t) vpar (vperp t))‖
            ≤ ‖tangentProj f (x t)‖ * ‖normalProjDeriv f (x t) vpar (vperp t)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖tangentProj f (x t)‖ * (‖normalProjDeriv f (x t)‖ * ‖vpar‖ * ‖vperp t‖) := by
              gcongr
              exact ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ max KT 0 * (max KN 0 * max Kv 0 * ‖vperp t‖) := by gcongr
          _ = max KT 0 * max KN 0 * max Kv 0 * ‖vperp t‖ := by ring
      have hperp_le : ‖normalProjDerivPerp f (x t) (vperp t) vpar‖ ≤
          (max KN 0 + max KT 0 * max KN 0) * max Kv 0 * ‖vperp t‖ := by
        rw [hperp_eq]
        calc ‖normalProjDeriv f (x t) (vperp t) vpar -
                tangentProj f (x t) (normalProjDeriv f (x t) (vperp t) vpar)‖
            ≤ ‖normalProjDeriv f (x t) (vperp t) vpar‖ +
                ‖tangentProj f (x t) (normalProjDeriv f (x t) (vperp t) vpar)‖ :=
              norm_sub_le _ _
          _ ≤ ‖normalProjDeriv f (x t)‖ * ‖vperp t‖ * ‖vpar‖ +
                ‖tangentProj f (x t)‖ * (‖normalProjDeriv f (x t)‖ * ‖vperp t‖ * ‖vpar‖) := by
              gcongr
              · exact ContinuousLinearMap.le_opNorm₂ _ _ _
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ _ _ _) (norm_nonneg _))
          _ ≤ max KN 0 * ‖vperp t‖ * max Kv 0 +
                max KT 0 * (max KN 0 * ‖vperp t‖ * max Kv 0) := by gcongr
          _ = (max KN 0 + max KT 0 * max KN 0) * max Kv 0 * ‖vperp t‖ := by ring
      calc ‖normalProjDerivPar f (x t) vpar (vperp t) +
              normalProjDerivPerp f (x t) (vperp t) vpar‖
          ≤ ‖normalProjDerivPar f (x t) vpar (vperp t)‖ +
              ‖normalProjDerivPerp f (x t) (vperp t) vpar‖ := norm_add_le _ _
        _ ≤ max KT 0 * max KN 0 * max Kv 0 * ‖vperp t‖ +
              (max KN 0 + max KT 0 * max KN 0) * max Kv 0 * ‖vperp t‖ :=
            add_le_add hpar_le hperp_le
        _ = C * ‖vperp t‖ + 0 := by
            dsimp only [C]
            ring)
  intro t ht
  have hb := hgronwall t ht
  have hv0 : vperp 0 = 0 := hinit
  rw [hv0, norm_zero, gronwallBound_ε0_δ0] at hb
  exact norm_le_zero_iff.mp hb

/-- **Section 3.4, Example 1 (`\label{subsec:worked-out-example}`, lines 490–494)**: when
`v_⊥(0) = 0`, the Hug ODE reduces to the constrained geodesic equations
`dx/dt = v`, `dv/dt = -N'_⊥(x)[v] v`. -/
theorem geodesic_reduction_of_normalProj_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 3 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t))
    (hinit : normalProj f (x 0) (v 0) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    tangentProj f (x t) (v t) = v t ∧
      HasDerivAt x (v t) t ∧
      HasDerivAt v (-normalProjDerivPerp f (x t) (v t) (v t)) t := by
  have hvperp0 : normalProj f (x t) (v t) = 0 :=
    normalProj_hugODESolution_eq_zero_of_initial hf hT hsol hrank hinit t ht
  have hvpar_eq : tangentProj f (x t) (v t) = v t := by
    rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply, hvperp0, sub_zero]
  obtain ⟨hx, hv⟩ := hsol t ht
  refine ⟨hvpar_eq, hvpar_eq ▸ hx, ?_⟩
  refine hv.congr_deriv ?_
  rw [hugODEVelRHS_eq_components (hrank t ht) (v t), hvpar_eq, hvperp0, sub_zero, map_zero,
    zero_sub]

end Theorem3AndProposition4

end Papers.arxiv_2502_10199
