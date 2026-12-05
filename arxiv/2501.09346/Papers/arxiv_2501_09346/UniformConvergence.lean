module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Wei Chou, Ying-Chieh Lin, Naoki Tsuge,
   "Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems",
   arXiv:2501.09346, https://arxiv.org/abs/2501.09346. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_09346/README.md.
-/

public import Papers.arxiv_2501_09346.RecurrentLemma
public import Papers.arxiv_2501_09346.TransportCharacteristics

/-!
# Step 3: Uniform Convergence of Picard Iterates (`arXiv:2501.09346`)

This module formalizes **Step 3** of the proof of Theorem 0.1 (`main.tex` lines 202–233) under
standard Lean axioms:

1. **Step 3 notations (`main.tex` Eq. `\label{notations}`, lines 203–207)**: successive differences
   `picardDiffU` ($\mathfrak{u}^{\nu+1} = u^{(\nu+1)} - u^{(\nu)}$) and along-iterate coefficients
   `iterLam` ($\lambda^\nu_i$) and `iterH` ($h^\nu_i$).
2. **Difference PDE and characteristic derivative (`main.tex` Eq. `\label{diff-u-2}`, lines
   208–217)**: establishes the semilinear difference equation (`picardDiffU_pde`) and the
   characteristic ODE `hasDerivWithinAt_picardDiffU_along_charCurve` along the characteristic curve
   of the previous iterate.
3. **Slice supremum $Z_\nu(\tau)$ and recurrent inequality (`main.tex` Eq. `\label{Z_ineq}`, lines
   218–231)**: defines `picardSliceDiffSup`, proves its nonnegativity, initial vanishing,
   continuity on $[0, T]$ (`continuousOn_picardSliceDiffSup`), and the integral recurrent
   inequality `picardSliceDiffSup_recurrent_le`.
4. **Uniform convergence on $\mathcal{D}_{\Lambda, T}$ (`main.tex` lines 232–233)**: applies
   `uniform_tail_bound_of_recurrent` to prove `step3_uniform_convergence`, yielding a continuous
   uniform limit $u_{\lim}$ on $\mathcal{D}_{\Lambda, T}$ satisfying $u_{\lim}(x, 0) = \bar{u}(x)$
   and $\|u_{\lim}(p)\| \le C_0 + 1$.
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2501_09346

/-! ## 1. Step 3 Notations (`main.tex` Eq. `\label{notations}`, lines 203–207) -/

/-- Successive difference $\mathfrak{u}^{\nu+1} := u^{(\nu+1)} - u^{(\nu)}$ of the Picard iterates
(`main.tex` Eq. `\label{notations}`, line 205). -/
noncomputable def picardDiffU {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (p : ℝ × ℝ) : Fin n → ℝ :=
  picardU a b Λ T lam h uBar (ν + 1) p - picardU a b Λ T lam h uBar ν p

/-- Defining equality for `picardDiffU`. -/
theorem picardDiffU_def {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (p : ℝ × ℝ) :
    picardDiffU a b Λ T lam h uBar ν p =
      picardU a b Λ T lam h uBar (ν + 1) p - picardU a b Λ T lam h uBar ν p := by rfl

/-- Componentwise evaluation of `picardDiffU`. -/
@[simp, grind =]
theorem picardDiffU_apply {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (p : ℝ × ℝ) (i : Fin n) :
    picardDiffU a b Λ T lam h uBar ν p i =
      picardU a b Λ T lam h uBar (ν + 1) p i - picardU a b Λ T lam h uBar ν p i := by rfl

/-- At $t = 0$ with $0 \le T$, every Picard iterate equals the initial data $\bar{u}(x)$. -/
theorem picardU_zero_time {n : ℕ} {a b Λ T : ℝ} (hT : 0 ≤ T)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (x : ℝ) :
    picardU a b Λ T lam h uBar ν (x, 0) = uBar x := by
  cases ν with
  | zero =>
    rw [picardU_def]
  | succ m =>
    rw [picardU_def]
    ext i
    simp [semilinearSol_def, charCurve_self a b Λ lam _ _ i x ⟨le_rfl, hT⟩]

/-- At $t = 0$ with $0 \le T$, every successive Picard difference vanishes:
$\mathfrak{u}^{\nu+1}(x, 0) = 0$. -/
@[simp, grind =]
theorem picardDiffU_zero {n : ℕ} {a b Λ T : ℝ} (hT : 0 ≤ T)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (x : ℝ) :
    picardDiffU a b Λ T lam h uBar ν (x, 0) = 0 := by
  rw [picardDiffU_def, picardU_zero_time hT, picardU_zero_time hT, sub_self]

/-- Along-iterate characteristic speed $\lambda^\nu_i(x, t) = \lambda_i(x, t, u^{(\nu)}(x, t))$
(`main.tex` Eq. `\label{notations}`, line 205). -/
noncomputable def iterLam {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (i : Fin n) (p : ℝ × ℝ) : ℝ :=
  lam i p.1 p.2 (picardU a b Λ T lam h uBar ν p)

/-- Defining equality for `iterLam`. -/
theorem iterLam_def {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (i : Fin n) (p : ℝ × ℝ) :
    iterLam a b Λ T lam h uBar ν i p = lam i p.1 p.2 (picardU a b Λ T lam h uBar ν p) := by rfl

/-- Along-iterate source term $h^\nu_i(x, t) = h_i(x, t, u^{(\nu)}(x, t))$
(`main.tex` Eq. `\label{notations}`, line 206). -/
noncomputable def iterH {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (i : Fin n) (p : ℝ × ℝ) : ℝ :=
  h p.1 p.2 (picardU a b Λ T lam h uBar ν p) i

/-- Defining equality for `iterH`. -/
theorem iterH_def {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (i : Fin n) (p : ℝ × ℝ) :
    iterH a b Λ T lam h uBar ν i p = h p.1 p.2 (picardU a b Λ T lam h uBar ν p) i := by rfl

/-! ## Private Calculus Helpers -/

/-- One-dimensional Fundamental Theorem of Calculus on a closed interval $[\alpha, \beta]$ from
continuous `HasDerivWithinAt`. -/
private theorem sub_eq_integral_Icc_of_hasDerivWithinAt {α β x₁ x₂ : ℝ} {f f' : ℝ → ℝ}
    (hx₁ : x₁ ∈ Icc α β) (hx₂ : x₂ ∈ Icc α β) (hf' : ContinuousOn f' (Icc α β))
    (hderiv : ∀ y ∈ Icc α β, HasDerivWithinAt f (f' y) (Icc α β) y) :
    f x₂ - f x₁ = ∫ y in x₁..x₂, f' y := by
  have hstep : ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, u ≤ v → f v - f u = ∫ y in u..v, f' y := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ Icc α β := Icc_subset_Icc hu.1 hv.2
    have hfc : ContinuousOn f (Icc u v) :=
      ContinuousOn.mono (fun y hy ↦ (hderiv y hy).continuousWithinAt) hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hfc
      (fun y hy ↦ (hderiv y (hsub (Ioo_subset_Icc_self hy))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hu.1 hy.1) (lt_of_lt_of_le hy.2 hv.2)))
      ((hf'.mono hsub).intervalIntegrable_of_Icc huv)
    exact hftc.symm
  rcases le_total x₁ x₂ with h | h
  · exact hstep x₁ hx₁ x₂ hx₂ h
  · have hrev := hstep x₂ hx₂ x₁ hx₁ h
    have hsymm : ∫ y in x₁..x₂, f' y = -∫ y in x₂..x₁, f' y := integral_symm x₂ x₁
    linarith

/-- Two-dimensional Fréchet differentiability `HasFDerivWithinAt` on `domainD a b Λ T` from
`ContDiffOn ℝ 1` and continuous partial derivatives `(ux, ut)`. -/
private theorem hasFDerivWithinAt_of_partials_domainD {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hu_c1 : ContDiffOn ℝ 1 u (domainD a b Λ T))
    (hux : ContinuousOn ux (domainD a b Λ T))
    (hut : ContinuousOn ut (domainD a b Λ T))
    (hps : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ u (y, p.2) j) (ux p j) (sliceX a b Λ p.2) p.1 ∧
      HasDerivWithinAt (fun s ↦ u (p.1, s) j) (ut p j) (Icc 0 p.2) p.2)
    {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) :
    HasFDerivWithinAt u (partialsCLM ux ut p) (domainD a b Λ T) p := by
  have h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ j : Fin n,
      u (x', r.2) j - u r j = ∫ y in r.1..x', ux (y, r.2) j := by
    intro r hr x' hx' j
    have hr_mem := mem_domainD_iff.mp hr
    have hc_sl : ContinuousOn (fun y ↦ ux (y, r.2) j) (Icc (a + Λ * r.2) (b - Λ * r.2)) :=
      ((continuous_apply j).comp_continuousOn hux).comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩
    exact sub_eq_integral_Icc_of_hasDerivWithinAt (f := fun y ↦ u (y, r.2) j)
      hr_mem.2 (mem_sliceX_iff.mp hx') hc_sl fun y hy ↦ by
        rw [← sliceX_def]
        exact (hps (y, r.2) (mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩) j).1
  have h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ j : Fin n,
      u r j - u (r.1, s) j = ∫ τ in s..r.2, ut (r.1, τ) j := by
    intro r hr s hs j
    have hu_seg : ContinuousOn (fun τ ↦ u (r.1, τ) j) (Icc s r.2) :=
      ((continuous_apply j).comp_continuousOn hu_c1.continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hτ.1, hτ.2⟩
    have hut_seg : ContinuousOn (fun τ ↦ ut (r.1, τ) j) (Icc s r.2) :=
      ((continuous_apply j).comp_continuousOn hut).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hτ.1, hτ.2⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hu_seg (fun w hw ↦ ?_)
      (hut_seg.intervalIntegrable_of_Icc hs.2)).symm
    have hw_Icc : w ∈ Icc 0 r.2 := ⟨hs.1.trans hw.1.le, hw.2.le⟩
    have hw_dom := mem_domainD_of_time_le hΛ hr hw_Icc
    have hdiff_u : DifferentiableWithinAt ℝ u (domainD a b Λ T) (r.1, w) :=
      (hu_c1.differentiableOn one_ne_zero) (r.1, w) hw_dom
    have hseg_maps : MapsTo (fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) (domainD a b Λ T) :=
      fun τ hτ ↦ mem_domainD_of_time_le hΛ hr hτ
    have hseg_diff : DifferentiableWithinAt ℝ (fun τ : ℝ ↦ u (r.1, τ) j) (Icc 0 r.2) w := by
      have h1 : DifferentiableWithinAt ℝ (u ∘ fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) w :=
        DifferentiableWithinAt.comp w hdiff_u
          ((differentiableWithinAt_const r.1).prodMk differentiableWithinAt_id) hseg_maps
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        j).differentiableAt.comp_differentiableWithinAt w h1
    have hd_all := hseg_diff.hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hs.1 hw.1) hw.2)
    have hd_left1 : HasDerivWithinAt (fun τ ↦ u (r.1, τ) j)
        (derivWithin (fun τ ↦ u (r.1, τ) j) (Icc 0 r.2) w) (Icc 0 w) w :=
      hd_all.hasDerivWithinAt
    have hd_left2 : HasDerivWithinAt (fun τ ↦ u (r.1, τ) j) (ut (r.1, w) j) (Icc 0 w) w :=
      (hps (r.1, w) hw_dom j).2
    have huniq := uniqueDiffOn_Icc (lt_of_le_of_lt hs.1 hw.1) w
      ⟨(lt_of_le_of_lt hs.1 hw.1).le, le_rfl⟩
    have hderiv_eq := (hd_left1.derivWithin huniq).symm.trans (hd_left2.derivWithin huniq)
    exact hd_all.congr_deriv hderiv_eq
  exact hasFDerivWithinAt_domainD_of_integrals hΛ hux hut h_horiz h_vert hp

/-! ## 2. Difference PDE and Characteristic Derivative (`main.tex` lines 208–217) -/

/-- Difference PDE for successive Picard iterates (`main.tex` line 211):
$\mathfrak{u}^{\nu+2}_{i, t} + \lambda^{\nu+1}_i \mathfrak{u}^{\nu+2}_{i, x} =
h^{\nu+1}_i - h^\nu_i - (\lambda^{\nu+1}_i - \lambda^\nu_i) u^{(\nu+1)}_{i, x}$. -/
theorem picardDiffU_pde {n : ℕ} {a b Λ T C₁ C₂ : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n,
      |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (ν : ℕ) {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (i : Fin n) :
    (picardUt a b Λ T lam h uBar (ν + 2) p i - picardUt a b Λ T lam h uBar (ν + 1) p i) +
      iterLam a b Λ T lam h uBar (ν + 1) i p *
        (picardUx a b Λ T lam h uBar (ν + 2) p i - picardUx a b Λ T lam h uBar (ν + 1) p i) =
      iterH a b Λ T lam h uBar (ν + 1) i p - iterH a b Λ T lam h uBar ν i p -
        (iterLam a b Λ T lam h uBar (ν + 1) i p - iterLam a b Λ T lam h uBar ν i p) *
          picardUx a b Λ T lam h uBar (ν + 1) p i := by
  have hsol2 := (step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 (ν + 1)).2.2.2.2.2.2.2
  have hsol1 := (step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 ν).2.2.2.2.2.2.2
  rw [isSemilinearIterateSolutionOn_def] at hsol2 hsol1
  have hpde2 := hsol2.2.2.2.2.2 p hp i
  have hpde1 := hsol1.2.2.2.2.2 p hp i
  rw [iterLam_def, iterLam_def, iterH_def, iterH_def]
  linarith

/-- Characteristic derivative identity for successive Picard differences (`main.tex` Eq.
`\label{diff-u-2}`, line 216): along the characteristic curve
$\gamma(s) = x^{(\nu+1)}_i(s; x, t)$ of the $(\nu+1)$-st iterate,
$\frac{d}{d\tau}\bigl\{\mathfrak{u}^{\nu+2}_i(\gamma(\tau), \tau)\bigr\} =
h^{\nu+1}_i - h^\nu_i - (\lambda^{\nu+1}_i - \lambda^\nu_i) u^{(\nu+1)}_{i, x}$. -/
theorem hasDerivWithinAt_picardDiffU_along_charCurve {n : ℕ} {a b Λ T C₁ C₂ : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n,
      |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (ν : ℕ) {x t τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (i : Fin n) (hτ : τ ∈ Icc 0 t) :
    let γ := charCurve a b Λ T lam (picardU a b Λ T lam h uBar (ν + 1))
      (picardUx a b Λ T lam h uBar (ν + 1)) i x t
    HasDerivWithinAt (fun s ↦ picardDiffU a b Λ T lam h uBar (ν + 1) (γ s, s) i)
      (iterH a b Λ T lam h uBar (ν + 1) i (γ τ, τ) - iterH a b Λ T lam h uBar ν i (γ τ, τ) -
        (iterLam a b Λ T lam h uBar (ν + 1) i (γ τ, τ) -
          iterLam a b Λ T lam h uBar ν i (γ τ, τ)) *
          picardUx a b Λ T lam h uBar (ν + 1) (γ τ, τ) i)
      (Icc 0 t) τ := by
  intro γ
  have h2 := step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 (ν + 2)
  have h1 := step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 (ν + 1)
  rcases h2 with ⟨hu2_c1, hux2_c, hut2_c, _, hps2, _, _, _⟩
  rcases h1 with ⟨hu1_c1, hux1_c, hut1_c, _, hps1, hu1_b, _, _⟩
  have hux1_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ picardU a b Λ T lam h uBar (ν + 1) (y, p.2) j)
        (picardUx a b Λ T lam h uBar (ν + 1) p j) (sliceX a b Λ p.2) p.1 :=
    fun p hp' j ↦ (hps1 p hp' j).1
  have hlam_b1 : ∀ p ∈ domainD a b Λ T,
      |lam i p.1 p.2 (picardU a b Λ T lam h uBar (ν + 1) p)| ≤ Λ := fun p hp' ↦ by
    have hq : (p.1, p.2, picardU a b Λ T lam h uBar (ν + 1) p) ∈
        compactBox a b (constC0 a b uBar) := by
      rw [mem_compactBox_iff]
      have ht := (mem_domainD_iff.mp hp').1
      exact ⟨fst_mem_Icc_of_mem_domainD hΛ.le hp', ⟨ht.1, ht.2.trans hT1⟩, hu1_b p hp'⟩
    exact hlb _ hq i
  have hγm : MapsTo (fun s ↦ (γ s, s)) (Icc 0 t) (domainD a b Λ T) :=
    fun s hs ↦ charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) hu1_c1.continuousOn hux1_c
      hux1_d hlam_b1 hp hs
  have hγd : HasDerivWithinAt γ (iterLam a b Λ T lam h uBar (ν + 1) i (γ τ, τ)) (Icc 0 t) τ :=
    hasDerivAt_charCurve_time hΛ.le hΛT.le (hlam1 i) hu1_c1.continuousOn hux1_c
      hux1_d hlam_b1 hp hτ
  have hf2 := hasFDerivWithinAt_of_partials_domainD hΛ.le hu2_c1 hux2_c hut2_c hps2 (hγm hτ)
  have hf1 := hasFDerivWithinAt_of_partials_domainD hΛ.le hu1_c1 hux1_c hut1_c hps1 (hγm hτ)
  have hd2 := hasDerivWithinAt_along_curve_domainD hf2 hγd hγm i
  have hd1 := hasDerivWithinAt_along_curve_domainD hf1 hγd hγm i
  have hpde := picardDiffU_pde hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 ν (hγm hτ) i
  refine (hd2.sub hd1).congr_deriv ?_
  linarith

/-! ## 3. Slice Supremum $Z_\nu(\tau)$ and Recurrent Inequality (`main.tex` lines 218–231) -/

/-- Slice supremum $Z_\nu(\tau) := \sup_{x \in [a + \Lambda \tau, b - \Lambda \tau]}
\|\mathfrak{u}^{\nu+1}(x, \tau)\|$ (`main.tex` line 225). -/
noncomputable def picardSliceDiffSup {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (τ : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖picardDiffU a b Λ T lam h uBar ν (x, τ)‖) '' sliceX a b Λ τ)

/-- Defining equality for `picardSliceDiffSup`. -/
theorem picardSliceDiffSup_def {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (τ : ℝ) :
    picardSliceDiffSup a b Λ T lam h uBar ν τ =
      sSup ((fun x ↦ ‖picardDiffU a b Λ T lam h uBar ν (x, τ)‖) '' sliceX a b Λ τ) := by rfl

/-- Pointwise bound $\|\mathfrak{u}^{\nu+1}(p)\| \le Z_\nu(p_2)$ for $p \in \mathcal{D}_{\Lambda,
T}$ when $\mathfrak{u}^{\nu+1}$ is continuous on $\mathcal{D}_{\Lambda, T}$. -/
theorem norm_picardDiffU_le_picardSliceDiffSup {n : ℕ} {a b Λ T : ℝ}
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} {ν : ℕ}
    (hcont : ContinuousOn (picardDiffU a b Λ T lam h uBar ν) (domainD a b Λ T))
    {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) :
    ‖picardDiffU a b Λ T lam h uBar ν p‖ ≤
      picardSliceDiffSup a b Λ T lam h uBar ν p.2 := by
  rw [picardSliceDiffSup_def]
  have hp_mem := mem_domainD_iff.mp hp
  have hslice_cont : ContinuousOn (fun x ↦ ‖picardDiffU a b Λ T lam h uBar ν (x, p.2)‖)
      (sliceX a b Λ p.2) :=
    (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ mem_domainD_iff.mpr ⟨hp_mem.1, mem_sliceX_iff.mp hx⟩).norm
  have hbdd : BddAbove
      ((fun x ↦ ‖picardDiffU a b Λ T lam h uBar ν (x, p.2)‖) '' sliceX a b Λ p.2) :=
    ((isCompact_sliceX a b Λ p.2).image_of_continuousOn hslice_cont).bddAbove
  exact le_csSup hbdd ⟨p.1, mem_sliceX_iff.mpr hp_mem.2, rfl⟩

/-- Nonnegativity of `picardSliceDiffSup`. -/
theorem picardSliceDiffSup_nonneg {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) (τ : ℝ) :
    0 ≤ picardSliceDiffSup a b Λ T lam h uBar ν τ := by
  rw [picardSliceDiffSup_def]
  exact Real.sSup_nonneg fun y hy ↦ by
    rcases hy with ⟨x, _, rfl⟩
    exact norm_nonneg _

/-- Initial vanishing $Z_\nu(0) = 0$ (`main.tex` Eq. `\label{Z_ineq}`, line 230). -/
@[simp, grind =]
theorem picardSliceDiffSup_zero {n : ℕ} {a b Λ T : ℝ} (hT : 0 ≤ T)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) :
    picardSliceDiffSup a b Λ T lam h uBar ν 0 = 0 := by
  refine le_antisymm ?_ (picardSliceDiffSup_nonneg a b Λ T lam h uBar ν 0)
  rw [picardSliceDiffSup_def]
  exact Real.sSup_le (fun y hy ↦ by
    rcases hy with ⟨x, _, rfl⟩
    simp [picardDiffU_zero hT]) le_rfl

/-- Clamping a point $x_1 \in \mathrm{sliceX}\;a\;b\;\Lambda\;\tau_1$ onto
$\mathrm{sliceX}\;a\;b\;\Lambda\;\tau_2$ moves it by at most $\Lambda |\tau_1 - \tau_2|$. -/
private theorem abs_sub_clamp_sliceX_le {a b Λ T τ₁ τ₂ x₁ : ℝ}
    (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a)
    (hτ₂ : τ₂ ∈ Icc 0 T) (hx₁ : x₁ ∈ sliceX a b Λ τ₁) :
    let x₂ := max (a + Λ * τ₂) (min (b - Λ * τ₂) x₁)
    x₂ ∈ sliceX a b Λ τ₂ ∧ |x₁ - x₂| ≤ Λ * |τ₁ - τ₂| := by
  intro x₂
  have hαβ : a + Λ * τ₂ ≤ b - Λ * τ₂ := by nlinarith [hτ₂.1, hτ₂.2]
  have hx₂_mem : x₂ ∈ sliceX a b Λ τ₂ := by
    rw [mem_sliceX_iff]
    exact ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩
  rw [mem_sliceX_iff] at hx₁
  refine ⟨hx₂_mem, ?_⟩
  rcases lt_or_ge x₁ (a + Λ * τ₂) with hlt_l | hge_l
  · have hx₂_eq : x₂ = a + Λ * τ₂ := by
      dsimp only [x₂]
      rw [min_eq_right (hlt_l.le.trans hαβ), max_eq_left hlt_l.le]
    rw [hx₂_eq, abs_of_neg (by linarith)]
    have h1 : τ₂ - τ₁ ≤ |τ₁ - τ₂| := by
      rw [abs_sub_comm]
      exact le_abs_self (τ₂ - τ₁)
    nlinarith
  · rcases lt_or_ge (b - Λ * τ₂) x₁ with hlt_r | hle_r
    · have hx₂_eq : x₂ = b - Λ * τ₂ := by
        dsimp only [x₂]
        rw [min_eq_left hlt_r.le, max_eq_right hαβ]
      rw [hx₂_eq, abs_of_pos (by linarith)]
      have h1 : τ₂ - τ₁ ≤ |τ₁ - τ₂| := by
        rw [abs_sub_comm]
        exact le_abs_self (τ₂ - τ₁)
      nlinarith
    · have hx₂_eq : x₂ = x₁ := by
        dsimp only [x₂]
        rw [min_eq_right hle_r, max_eq_right hge_l]
      rw [hx₂_eq, sub_self, abs_zero]
      exact mul_nonneg hΛ (abs_nonneg _)

/-- Continuity of the slice supremum $Z_\nu$ on $[0, T]$. -/
theorem continuousOn_picardSliceDiffSup {n : ℕ} {a b Λ T : ℝ}
    (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} {ν : ℕ}
    (hcont : ContinuousOn (picardDiffU a b Λ T lam h uBar ν) (domainD a b Λ T)) :
    ContinuousOn (picardSliceDiffSup a b Λ T lam h uBar ν) (Icc 0 T) := by
  let g := picardDiffU a b Λ T lam h uBar ν
  let Z := picardSliceDiffSup a b Λ T lam h uBar ν
  have hunif : UniformContinuousOn g (domainD a b Λ T) :=
    (isCompact_domainD hΛ).uniformContinuousOn_of_continuous hcont
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  rcases Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁_pos, hδ₁⟩
  let δ : ℝ := δ₁ / (Λ + 1)
  have hδ_pos : 0 < δ := div_pos hδ₁_pos (by linarith)
  refine ⟨δ, hδ_pos, fun τ hτ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hone_side : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc 0 T → s₂ ∈ Icc 0 T → |s₁ - s₂| < δ →
      Z s₁ ≤ Z s₂ + ε / 2 := by
    intro s₁ s₂ hs₁ hs₂ hs_lt
    have hne : ((fun x ↦ ‖g (x, s₁)‖) '' sliceX a b Λ s₁).Nonempty :=
      (nonempty_sliceX_of_mem_Icc hΛ hΛT hs₁).image _
    refine csSup_le hne ?_
    rintro _ ⟨x₁, hx₁, rfl⟩
    let x₂ : ℝ := max (a + Λ * s₂) (min (b - Λ * s₂) x₁)
    rcases abs_sub_clamp_sliceX_le hΛ hΛT hs₂ hx₁ with ⟨hx₂_mem, hx_dist⟩
    have hp₁ : (x₁, s₁) ∈ domainD a b Λ T := mem_domainD_iff.mpr ⟨hs₁, mem_sliceX_iff.mp hx₁⟩
    have hp₂ : (x₂, s₂) ∈ domainD a b Λ T :=
      mem_domainD_iff.mpr ⟨hs₂, mem_sliceX_iff.mp hx₂_mem⟩
    have hp_dist : dist (x₁, s₁) (x₂, s₂) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |x₁ - x₂| ≤ (Λ + 1) * |s₁ - s₂| := by nlinarith [abs_nonneg (s₁ - s₂)]
      have h2 : |s₁ - s₂| ≤ (Λ + 1) * |s₁ - s₂| := by nlinarith [abs_nonneg (s₁ - s₂)]
      have h3 : (Λ + 1) * |s₁ - s₂| < δ₁ := by
        calc (Λ + 1) * |s₁ - s₂| < (Λ + 1) * δ := mul_lt_mul_of_pos_left hs_lt (by linarith)
          _ = δ₁ := mul_div_cancel₀ δ₁ (by linarith)
      exact max_lt (lt_of_le_of_lt h1 h3) (lt_of_le_of_lt h2 h3)
    have hgd := hδ₁ (x₁, s₁) hp₁ (x₂, s₂) hp₂ hp_dist
    rw [dist_eq_norm] at hgd
    have htri : ‖g (x₁, s₁)‖ ≤ ‖g (x₂, s₂)‖ + ‖g (x₁, s₁) - g (x₂, s₂)‖ := by
      simpa only [add_sub_cancel] using norm_add_le (g (x₂, s₂)) (g (x₁, s₁) - g (x₂, s₂))
    have hle_Z : ‖g (x₂, s₂)‖ ≤ Z s₂ := norm_picardDiffU_le_picardSliceDiffSup hcont hp₂
    linarith
  have h1 := hone_side hτ hτ₀ hdist
  have h2 := hone_side hτ₀ hτ (by rwa [abs_sub_comm])
  rw [abs_lt]
  constructor <;> linarith

/-- Recurrent integral inequality for the slice supremum $Z_\nu(\tau)$ (`main.tex` Eq.
`\label{Z_ineq}`, line 230): with $C_4 = n \bar{Y}(T)$ and $\beta = C_3 n (1 + C_4)$, for all
$\nu \ge 1$ and $\tau \in [0, T]$,
$Z_\nu(\tau) \le \int_0^\tau \beta Z_{\nu-1}(\eta)\,d\eta$. -/
theorem picardSliceDiffSup_recurrent_le {n : ℕ} {a b Λ T C₁ C₂ C₃ : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n,
      |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (hC3 : ∀ q₁ ∈ compactBox a b (constC0 a b uBar),
      ∀ q₂ ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |lam i q₁.1 q₁.2.1 q₁.2.2 - lam i q₂.1 q₂.2.1 q₂.2.2| ≤ C₃ * ‖q₁ - q₂‖ ∧
      |h q₁.1 q₁.2.1 q₁.2.2 i - h q₂.1 q₂.2.1 q₂.2.2 i| ≤ C₃ * ‖q₁ - q₂‖)
    {ν : ℕ} (hν : 1 ≤ ν) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    let C₄ := (n : ℝ) * majorantYBar n C₁ C₂ T
    let β := C₃ * (n : ℝ) * (1 + C₄)
    picardSliceDiffSup a b Λ T lam h uBar ν τ ≤
      ∫ η in (0 : ℝ)..τ, β * picardSliceDiffSup a b Λ T lam h uBar (ν - 1) η := by
  intro C₄ β
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : ν ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_one]
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hYT_nonneg : 0 ≤ majorantYBar n C₁ C₂ T := majorantYBar_nonneg hn hC₁ hC₂ hT0.le hT_lt
  have hC₄_nonneg : 0 ≤ C₄ := by positivity
  have hβ_nonneg : 0 ≤ β := by positivity
  have hm1 := step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 (m + 1)
  have hm0 := step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 m
  rcases hm1 with ⟨hu1_c1, hux1_c, _, _, hps1, hu1_b, hder1, _⟩
  rcases hm0 with ⟨hu0_c1, _, _, _, _, hu0_b, _, _⟩
  have hdiff_cont : ContinuousOn (picardDiffU a b Λ T lam h uBar m) (domainD a b Λ T) :=
    hu1_c1.continuousOn.sub hu0_c1.continuousOn
  have hZm_cont : ContinuousOn (picardSliceDiffSup a b Λ T lam h uBar m) (Icc 0 T) :=
    continuousOn_picardSliceDiffSup hΛ.le hΛT.le hdiff_cont
  have hβZ_int : IntervalIntegrable
      (fun η ↦ β * picardSliceDiffSup a b Λ T lam h uBar m η) volume 0 τ :=
    ((continuousOn_const.mul hZm_cont).mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc
      hτ.1
  have hrhs_nonneg : 0 ≤ ∫ η in (0 : ℝ)..τ, β * picardSliceDiffSup a b Λ T lam h uBar m η :=
    integral_nonneg hτ.1 fun η _ ↦ mul_nonneg hβ_nonneg (picardSliceDiffSup_nonneg ..)
  have hux1_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ picardU a b Λ T lam h uBar (m + 1) (y, p.2) j)
        (picardUx a b Λ T lam h uBar (m + 1) p j) (sliceX a b Λ p.2) p.1 :=
    fun p hp' j ↦ (hps1 p hp' j).1
  have hbm : ∀ p ∈ domainD a b Λ T,
      (p.1, p.2, picardU a b Λ T lam h uBar (m + 1) p) ∈ compactBox a b (constC0 a b uBar) ∧
      (p.1, p.2, picardU a b Λ T lam h uBar m p) ∈ compactBox a b (constC0 a b uBar) := by
    intro p hp'
    have ht' := (mem_domainD_iff.mp hp').1
    have hx' := fst_mem_Icc_of_mem_domainD hΛ.le hp'
    exact ⟨mem_compactBox_iff.mpr ⟨hx', ⟨ht'.1, ht'.2.trans hT1⟩, hu1_b p hp'⟩,
      mem_compactBox_iff.mpr ⟨hx', ⟨ht'.1, ht'.2.trans hT1⟩, hu0_b p hp'⟩⟩
  rw [picardSliceDiffSup_def]
  have hne : ((fun x ↦ ‖picardDiffU a b Λ T lam h uBar (m + 1) (x, τ)‖) ''
      sliceX a b Λ τ).Nonempty :=
    (nonempty_sliceX_of_mem_Icc hΛ.le hΛT.le hτ).image _
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hp : (x, τ) ∈ domainD a b Λ T := mem_domainD_iff.mpr ⟨hτ, mem_sliceX_iff.mp hx⟩
  refine (pi_norm_le_iff_of_nonneg hrhs_nonneg).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  let γ : ℝ → ℝ := charCurve a b Λ T lam (picardU a b Λ T lam h uBar (m + 1))
    (picardUx a b Λ T lam h uBar (m + 1)) i x τ
  let f' : ℝ → ℝ := fun s ↦
    iterH a b Λ T lam h uBar (m + 1) i (γ s, s) - iterH a b Λ T lam h uBar m i (γ s, s) -
      (iterLam a b Λ T lam h uBar (m + 1) i (γ s, s) -
        iterLam a b Λ T lam h uBar m i (γ s, s)) *
        picardUx a b Λ T lam h uBar (m + 1) (γ s, s) i
  have hlam_b1 : ∀ p ∈ domainD a b Λ T,
      |lam i p.1 p.2 (picardU a b Λ T lam h uBar (m + 1) p)| ≤ Λ :=
    fun p hp' ↦ hlb _ (hbm p hp').1 i
  have hγm : MapsTo (fun s ↦ (γ s, s)) (Icc 0 τ) (domainD a b Λ T) :=
    fun s hs ↦ charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) hu1_c1.continuousOn hux1_c
      hux1_d hlam_b1 hp hs
  have hγc : ContinuousOn γ (Icc 0 τ) := fun s hs ↦
    (hasDerivAt_charCurve_time hΛ.le hΛT.le (hlam1 i) hu1_c1.continuousOn hux1_c
      hux1_d hlam_b1 hp hs).continuousWithinAt
  have hγpair_c : ContinuousOn (fun s ↦ (γ s, s)) (Icc 0 τ) := hγc.prodMk continuousOn_id
  have hf'_c : ContinuousOn f' (Icc 0 τ) := by
    have he1 : ContinuousOn
        (fun s ↦ (γ s, s, picardU a b Λ T lam h uBar (m + 1) (γ s, s))) (Icc 0 τ) :=
      hγc.prodMk (continuousOn_id.prodMk (hu1_c1.continuousOn.comp hγpair_c hγm))
    have he0 : ContinuousOn
        (fun s ↦ (γ s, s, picardU a b Λ T lam h uBar m (γ s, s))) (Icc 0 τ) :=
      hγc.prodMk (continuousOn_id.prodMk (hu0_c1.continuousOn.comp hγpair_c hγm))
    have hh_c1 : ContinuousOn (fun s ↦ iterH a b Λ T lam h uBar (m + 1) i (γ s, s)) (Icc 0 τ) :=
      ((hh1 i).continuous.comp_continuousOn he1).congr fun _ _ ↦ by
        simp [iterH_def, uncurry3_apply]
    have hh_c0 : ContinuousOn (fun s ↦ iterH a b Λ T lam h uBar m i (γ s, s)) (Icc 0 τ) :=
      ((hh1 i).continuous.comp_continuousOn he0).congr fun _ _ ↦ by
        simp [iterH_def, uncurry3_apply]
    have hl_c1 : ContinuousOn (fun s ↦ iterLam a b Λ T lam h uBar (m + 1) i (γ s, s)) (Icc 0 τ) :=
      ((hlam1 i).continuous.comp_continuousOn he1).congr fun _ _ ↦ by
        simp [iterLam_def, uncurry3_apply]
    have hl_c0 : ContinuousOn (fun s ↦ iterLam a b Λ T lam h uBar m i (γ s, s)) (Icc 0 τ) :=
      ((hlam1 i).continuous.comp_continuousOn he0).congr fun _ _ ↦ by
        simp [iterLam_def, uncurry3_apply]
    have hux_c1 : ContinuousOn (fun s ↦ picardUx a b Λ T lam h uBar (m + 1) (γ s, s) i) (Icc 0 τ) :=
      ((continuous_apply i).comp_continuousOn hux1_c).comp hγpair_c hγm
    exact (hh_c1.sub hh_c0).sub ((hl_c1.sub hl_c0).mul hux_c1)
  have hftc := sub_eq_integral_Icc_of_hasDerivWithinAt
    (f := fun s ↦ picardDiffU a b Λ T lam h uBar (m + 1) (γ s, s) i)
    ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hf'_c fun s hs ↦
      hasDerivWithinAt_picardDiffU_along_charCurve hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
        hlam1 hh1 huB1 hlb huBC1 hC2 m hp i hs
  have hγτ : γ τ = x := charCurve_self a b Λ lam _ _ i x hτ
  have hf0 : picardDiffU a b Λ T lam h uBar (m + 1) (γ 0, 0) i = 0 := by
    rw [picardDiffU_zero hT0.le]
    rfl
  rw [hγτ, hf0, sub_zero] at hftc
  rw [hftc, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hτ.1 (Eventually.of_forall fun η hη ↦ ?_) hβZ_int
  have hη_Icc : η ∈ Icc 0 τ := ⟨hη.1.le, hη.2⟩
  have hq : (γ η, η) ∈ domainD a b Λ T := hγm hη_Icc
  rcases hbm (γ η, η) hq with ⟨hq1, hq0⟩
  rcases hC3 _ hq1 _ hq0 i with ⟨hlam_lip, hh_lip⟩
  have hq_norm : ‖(γ η, η, picardU a b Λ T lam h uBar (m + 1) (γ η, η)) -
      (γ η, η, picardU a b Λ T lam h uBar m (γ η, η))‖ =
      ‖picardDiffU a b Λ T lam h uBar m (γ η, η)‖ := by
    simp [Prod.norm_def, picardDiffU_def]
  rw [hq_norm] at hlam_lip hh_lip
  have hZ_le := norm_picardDiffU_le_picardSliceDiffSup hdiff_cont hq
  have hZ_nonneg := picardSliceDiffSup_nonneg a b Λ T lam h uBar m η
  have hux_le : |picardUx a b Λ T lam h uBar (m + 1) (γ η, η) i| ≤ C₄ := by
    have h1 := (abs_apply_le_norm_and_vecL1Norm
      (picardUx a b Λ T lam h uBar (m + 1) (γ η, η)) i).1.trans (hder1 (γ η, η) hq).1
    have h2 : majorantYBar n C₁ C₂ η ≤ majorantYBar n C₁ C₂ T :=
      majorantYBar_mono hn hC₁ hC₂ (hη.2.trans hτ.2) hT_lt
    have h3 : majorantYBar n C₁ C₂ T ≤ C₄ := by
      dsimp only [C₄]
      nlinarith
    exact (h1.trans h2).trans h3
  rw [Real.norm_eq_abs]
  have htri : |f' η| ≤
      |iterH a b Λ T lam h uBar (m + 1) i (γ η, η) - iterH a b Λ T lam h uBar m i (γ η, η)| +
      |iterLam a b Λ T lam h uBar (m + 1) i (γ η, η) -
        iterLam a b Λ T lam h uBar m i (γ η, η)| *
        |picardUx a b Λ T lam h uBar (m + 1) (γ η, η) i| := by
    dsimp only [f']
    exact (abs_sub _ _).trans (by rw [abs_mul])
  have hh_b : |iterH a b Λ T lam h uBar (m + 1) i (γ η, η) -
      iterH a b Λ T lam h uBar m i (γ η, η)| ≤
      C₃ * picardSliceDiffSup a b Λ T lam h uBar m η := by
    rw [iterH_def, iterH_def]
    exact hh_lip.trans (mul_le_mul_of_nonneg_left hZ_le hC₃)
  have hl_b : |iterLam a b Λ T lam h uBar (m + 1) i (γ η, η) -
      iterLam a b Λ T lam h uBar m i (γ η, η)| ≤
      C₃ * picardSliceDiffSup a b Λ T lam h uBar m η := by
    rw [iterLam_def, iterLam_def]
    exact hlam_lip.trans (mul_le_mul_of_nonneg_left hZ_le hC₃)
  have hprod : |iterLam a b Λ T lam h uBar (m + 1) i (γ η, η) -
      iterLam a b Λ T lam h uBar m i (γ η, η)| *
      |picardUx a b Λ T lam h uBar (m + 1) (γ η, η) i| ≤
      (C₃ * picardSliceDiffSup a b Λ T lam h uBar m η) * C₄ :=
    mul_le_mul hl_b hux_le (abs_nonneg _) (mul_nonneg hC₃ hZ_nonneg)
  have hstep1 : |f' η| ≤ C₃ * (1 + C₄) * picardSliceDiffSup a b Λ T lam h uBar m η := by
    nlinarith
  have hstep2 : C₃ * (1 + C₄) * picardSliceDiffSup a b Λ T lam h uBar m η ≤
      β * picardSliceDiffSup a b Λ T lam h uBar m η := by
    dsimp only [β]
    have hnonneg : 0 ≤ C₃ * (1 + C₄) * picardSliceDiffSup a b Λ T lam h uBar m η := by positivity
    nlinarith
  exact hstep1.trans hstep2

/-! ## 4. Step 3 Uniform Convergence of $u^{(\nu)}$ on $\mathcal{D}_{\Lambda, T}$ (`main.tex`
lines 232–233) -/

/-- **Step 3 uniform convergence of Picard iterates** (`main.tex` lines 202–233):
the Picard iteration sequence $u^{(\nu)}$ converges uniformly on $\mathcal{D}_{\Lambda, T}$ to a
continuous limit function $u_{\lim}$ satisfying the initial condition $u_{\lim}(x, 0) = \bar{u}(x)$
for all $x \in [a, b]$ and the uniform bound $\|u_{\lim}(p)\| \le C_0 + 1$ for all
$p \in \mathcal{D}_{\Lambda, T}$. -/
theorem step3_uniform_convergence {n : ℕ} {a b Λ T C₁ C₂ C₃ : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n,
      |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ +
        |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (hC3 : ∀ q₁ ∈ compactBox a b (constC0 a b uBar),
      ∀ q₂ ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |lam i q₁.1 q₁.2.1 q₁.2.2 - lam i q₂.1 q₂.2.1 q₂.2.2| ≤ C₃ * ‖q₁ - q₂‖ ∧
      |h q₁.1 q₁.2.1 q₁.2.2 i - h q₂.1 q₂.2.1 q₂.2.2 i| ≤ C₃ * ‖q₁ - q₂‖) :
    ∃ uLim : ℝ × ℝ → (Fin n → ℝ),
      TendstoUniformlyOn (picardU a b Λ T lam h uBar) uLim atTop (domainD a b Λ T) ∧
      ContinuousOn uLim (domainD a b Λ T) ∧
      (∀ x ∈ Icc a b, uLim (x, 0) = uBar x) ∧
      (∀ p ∈ domainD a b Λ T, ‖uLim p‖ ≤ constC0 a b uBar + 1) := by
  let u := picardU a b Λ T lam h uBar
  let Z := picardSliceDiffSup a b Λ T lam h uBar
  let C₄ : ℝ := (n : ℝ) * majorantYBar n C₁ C₂ T
  let β : ℝ := C₃ * (n : ℝ) * (1 + C₄)
  let ZBar : ℝ := 2 * (constC0 a b uBar + 1)
  have hC0_nonneg : 0 ≤ constC0 a b uBar :=
    (norm_uBar_le_constC0 hab.le huB1.continuous.continuousOn).1
  have hYT_nonneg : 0 ≤ majorantYBar n C₁ C₂ T := majorantYBar_nonneg hn hC₁ hC₂ hT0.le hT_lt
  have hβ_nonneg : 0 ≤ β := by positivity
  have hZBar_nonneg : 0 ≤ ZBar := by positivity
  have hu_step := fun ν ↦ step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 ν
  have hu_cont : ∀ ν, ContinuousOn (u ν) (domainD a b Λ T) :=
    fun ν ↦ (hu_step ν).1.continuousOn
  have hdiff_cont : ∀ ν, ContinuousOn (picardDiffU a b Λ T lam h uBar ν) (domainD a b Λ T) :=
    fun ν ↦ (hu_cont (ν + 1)).sub (hu_cont ν)
  have hZ_cont : ∀ ν, ContinuousOn (Z ν) (Icc 0 T) :=
    fun ν ↦ continuousOn_picardSliceDiffSup hΛ.le hΛT.le (hdiff_cont ν)
  have hZ0 : ∀ τ ∈ Icc 0 T, Z 0 τ ≤ ZBar * Real.exp (0 * τ) := by
    intro τ hτ
    rw [zero_mul, Real.exp_zero, mul_one]
    dsimp only [Z]
    rw [picardSliceDiffSup_def]
    refine Real.sSup_le (fun y hy ↦ ?_) hZBar_nonneg
    rcases hy with ⟨x, hx, rfl⟩
    have hp : (x, τ) ∈ domainD a b Λ T := mem_domainD_iff.mpr ⟨hτ, mem_sliceX_iff.mp hx⟩
    dsimp only
    rw [picardDiffU_def]
    have h1 := (hu_step 1).2.2.2.2.2.1 (x, τ) hp
    have h0 := (hu_step 0).2.2.2.2.2.1 (x, τ) hp
    calc ‖u 1 (x, τ) - u 0 (x, τ)‖ ≤ ‖u 1 (x, τ)‖ + ‖u 0 (x, τ)‖ := norm_sub_le _ _
      _ ≤ ZBar := by dsimp only [ZBar]; linarith
  have hrec : ∀ ν ≥ 1, ∀ τ ∈ Icc 0 T,
      Z ν τ ≤ ∫ η in (0 : ℝ)..τ, (0 * Z ν η + β * Z (ν - 1) η) := by
    intro ν hν τ hτ
    simpa only [zero_mul, zero_add] using
      picardSliceDiffSup_recurrent_le hn hab hΛ hC₁ hC₂ hC₃ hT0 hT1 hT_lt hΛT hTi
        hlam1 hh1 huB1 hlb huBC1 hC2 hC3 hν hτ
  have hu_diff : ∀ ν, ∀ p ∈ domainD a b Λ T, ‖u (ν + 2) p - u (ν + 1) p‖ ≤ Z (ν + 1) p.2 :=
    fun ν p hp ↦ norm_picardDiffU_le_picardSliceDiffSup (hdiff_cont (ν + 1)) hp
  rcases uniform_tail_bound_of_recurrent (a := a) (b := b) (Λ := Λ) (u := fun k ↦ u (k + 1))
      hT0.le le_rfl hβ_nonneg hZBar_nonneg hZ_cont (fun ν τ _ ↦ picardSliceDiffSup_nonneg ..)
      hZ0 hrec hu_diff with ⟨_, _, uLim, h_unif_shift, h_eps_shift, h_cont_imp⟩
  have h_unif : TendstoUniformlyOn u uLim atTop (domainD a b Λ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases h_eps_shift ε hε with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun ν hν p hp ↦ ?_⟩
    have hsub : ν - 1 + 1 = ν := by omega
    rw [dist_comm, dist_eq_norm, ← hsub]
    exact hN (ν - 1) (by omega) p hp
  have h_cont : ContinuousOn uLim (domainD a b Λ T) :=
    h_cont_imp fun k ↦ hu_cont (k + 1)
  have h_init : ∀ x ∈ Icc a b, uLim (x, 0) = uBar x := by
    intro x hx
    have hx_dom : (x, (0 : ℝ)) ∈ domainD a b Λ T := (mem_domainD_zero_iff hT0.le).mpr hx
    have htend : Tendsto (fun ν ↦ u ν (x, 0)) atTop (𝓝 (uLim (x, 0))) :=
      h_unif.tendsto_at hx_dom
    have hconst : (fun ν ↦ u ν (x, 0)) = fun _ ↦ uBar x :=
      funext fun ν ↦ picardU_zero_time hT0.le lam h uBar ν x
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have h_bound : ∀ p ∈ domainD a b Λ T, ‖uLim p‖ ≤ constC0 a b uBar + 1 := by
    intro p hp
    have htend : Tendsto (fun ν ↦ ‖u ν p‖) atTop (𝓝 ‖uLim p‖) :=
      (h_unif.tendsto_at hp).norm
    exact le_of_tendsto htend (Eventually.of_forall fun ν ↦ (hu_step ν).2.2.2.2.2.1 p hp)
  exact ⟨uLim, h_unif, h_cont, h_init, h_bound⟩

end Papers.arxiv_2501_09346
