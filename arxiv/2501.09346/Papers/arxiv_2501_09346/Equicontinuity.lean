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

public import Papers.arxiv_2501_09346.TransportCharacteristics

/-!
# Step 4: Uniform Equicontinuity of Spatial Derivatives (`arXiv:2501.09346`)

This module formalizes Step 4 of the proof of Theorem 0.1 in Shih-Wei Chou, Ying-Chieh Lin, and
Naoki Tsuge, *"Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems"*
(`arXiv:2501.09346`, `main.tex` lines 266–398) under standard Lean axioms:

1. **Uniform Lipschitz continuity of $u^{(\nu)}$** (`constC5`, `norm_picardU_sub_le`,
   Eq. `\label{equi_u}`).
2. **Rescaled characteristic separation bound** (`rescaledTime`, `constC6`,
   `hasDerivWithinAt_backward_charCurve_sub`, `abs_lam_backward_sub_le`,
   `charCurve_rescaled_separation_le`, Eqs. `\label{characteristics-2}`–`\label{x-diff-1}`).
3. **Convex-subdivision oscillation scaling lemma** (`oscillation_mul_le_of_convex`,
   Eq. `\label{equi_nu_2}`).
4. **Characteristic difference decomposition $I_1 + I_2 = J_1 + \dots + J_8 + I_2$ and Grönwall
   induction** (`constC7`, `constC11`, `uxCharRhs_sub_eq_sum_J`, `equiHorizon`,
   `step4_equicontinuity_picardUx`, Eqs. `\label{bar_u}`–`\label{est2}`).
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2501_09346

/-! ## Private Calculus Helpers -/

/-- Continuity of `dotVec` on $(\mathrm{Fin}\, n \to \mathbb{R}) \times
(\mathrm{Fin}\, n \to \mathbb{R})$. -/
private theorem continuous_dotVec {n : ℕ} :
    Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotVec q.1 q.2) := by
  have heq : (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotVec q.1 q.2) =
      fun q ↦ ∑ j : Fin n, q.1 j * q.2 j := funext fun q ↦ dotVec_def q.1 q.2
  rw [heq]
  have : ∀ j : Fin n, Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 j * q.2 j) :=
    fun j ↦ ((continuous_apply j).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)
  fun_prop

/-- 1D Fundamental Theorem of Calculus on a closed interval $[\alpha, \beta]$ from
`HasDerivWithinAt` and continuous derivative. -/
private theorem sub_eq_integral_Icc {α β x₁ x₂ : ℝ} {f f' : ℝ → ℝ}
    (hx₁ : x₁ ∈ Icc α β) (hx₂ : x₂ ∈ Icc α β) (hf' : ContinuousOn f' (Icc α β))
    (hderiv : ∀ y ∈ Icc α β, HasDerivWithinAt f (f' y) (Icc α β) y) :
    f x₂ - f x₁ = ∫ y in x₁..x₂, f' y := by
  have hstep : ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, u ≤ v → f v - f u = ∫ y in u..v, f' y := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ Icc α β := Icc_subset_Icc hu.1 hv.2
    have hfc : ContinuousOn f (Icc u v) :=
      ContinuousOn.mono (fun y hy ↦ (hderiv y hy).continuousWithinAt) hsub
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hfc
      (fun y hy ↦ (hderiv y (hsub (Ioo_subset_Icc_self hy))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hu.1 hy.1) (lt_of_lt_of_le hy.2 hv.2)))
      ((hf'.mono hsub).intervalIntegrable_of_Icc huv)).symm
  rcases le_total x₁ x₂ with h | h
  · exact hstep x₁ hx₁ x₂ hx₂ h
  · have hrev := hstep x₂ hx₂ x₁ hx₁ h
    have hsymm : ∫ y in x₁..x₂, f' y = -∫ y in x₂..x₁, f' y := integral_symm x₂ x₁
    linarith

/-- Horizontal and vertical 1D FTC integral identities on `domainD a b Λ T` from $C^1$ regularity
and one-sided/slice partial derivatives. -/
private theorem horiz_vert_integrals_of_partials {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hu_c1 : ContDiffOn ℝ 1 u (domainD a b Λ T))
    (hux : ContinuousOn ux (domainD a b Λ T)) (hut : ContinuousOn ut (domainD a b Λ T))
    (hps : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ u (y, p.2) j) (ux p j) (sliceX a b Λ p.2) p.1 ∧
      HasDerivWithinAt (fun s ↦ u (p.1, s) j) (ut p j) (Icc 0 p.2) p.2) :
    (∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ j : Fin n,
      u (x', r.2) j - u r j = ∫ y in r.1..x', ux (y, r.2) j) ∧
    (∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ j : Fin n,
      u r j - u (r.1, s) j = ∫ τ in s..r.2, ut (r.1, τ) j) := by
  refine ⟨?_, ?_⟩
  · intro r hr x' hx' j
    have hr_mem := mem_domainD_iff.mp hr
    have hc_sl : ContinuousOn (fun y ↦ ux (y, r.2) j) (Icc (a + Λ * r.2) (b - Λ * r.2)) :=
      ((continuous_apply j).comp_continuousOn hux).comp
        (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩
    exact sub_eq_integral_Icc (f := fun y ↦ u (y, r.2) j) hr_mem.2 (mem_sliceX_iff.mp hx') hc_sl
      fun y hy ↦ by rw [← sliceX_def]; exact (hps (y, r.2) (mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩) j).1
  · intro r hr s hs j
    have hu_seg : ContinuousOn (fun τ ↦ u (r.1, τ) j) (Icc s r.2) :=
      ((continuous_apply j).comp_continuousOn hu_c1.continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hτ.1, hτ.2⟩
    have hut_seg : ContinuousOn (fun τ ↦ ut (r.1, τ) j) (Icc s r.2) :=
      ((continuous_apply j).comp_continuousOn hut).comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hτ.1, hτ.2⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hu_seg (fun w hw ↦ ?_)
      (hut_seg.intervalIntegrable_of_Icc hs.2)).symm
    have hw_dom := mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hw.1.le, hw.2.le⟩
    have hdiff_u := (hu_c1.differentiableOn one_ne_zero) (r.1, w) hw_dom
    have hseg_maps : MapsTo (fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) (domainD a b Λ T) :=
      fun τ hτ ↦ mem_domainD_of_time_le hΛ hr hτ
    have hseg_diff : DifferentiableWithinAt ℝ (fun τ : ℝ ↦ u (r.1, τ) j) (Icc 0 r.2) w := by
      have h1 : DifferentiableWithinAt ℝ (u ∘ fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) w :=
        DifferentiableWithinAt.comp w hdiff_u
          (differentiableWithinAt_const r.1 |>.prodMk differentiableWithinAt_id) hseg_maps
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        j).differentiableAt.comp_differentiableWithinAt w h1
    have hd_all :=
      hseg_diff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hs.1 hw.1) hw.2)
    have hd_left1 : HasDerivWithinAt (fun τ ↦ u (r.1, τ) j)
        (derivWithin (fun τ ↦ u (r.1, τ) j) (Icc 0 r.2) w) (Icc 0 w) w := hd_all.hasDerivWithinAt
    have hd_left2 : HasDerivWithinAt (fun τ ↦ u (r.1, τ) j) (ut (r.1, w) j) (Icc 0 w) w :=
      (hps (r.1, w) hw_dom j).2
    have huniq :=
      uniqueDiffOn_Icc (lt_of_le_of_lt hs.1 hw.1) w ⟨(lt_of_le_of_lt hs.1 hw.1).le, le_rfl⟩
    exact hd_all.congr_deriv
      ((hd_left1.derivWithin huniq).symm.trans (hd_left2.derivWithin huniq))

/-- Elementary bound $\exp(1/4) \le 4/3$ from $1 - 1/4 \le \exp(-1/4)$. -/
private theorem exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at h2
  linarith

/-! ## 1. Uniform Lipschitz Continuity of $u^{(\nu)}$ -/

/-- Uniform Lipschitz constant $C_5 = 2 (n \bar{Y}(T) + 1)$ for the Picard iterates $u^{(\nu)}$
on $\mathcal{D}_{\Lambda, T}$ (`main.tex` lines 266–271, Eq. `\label{equi_u}`). -/
noncomputable def constC5 (n : ℕ) (C₁ C₂ T : ℝ) : ℝ :=
  2 * ((n : ℝ) * majorantYBar n C₁ C₂ T + 1)

/-- Defining equality for `constC5`. -/
theorem constC5_def (n : ℕ) (C₁ C₂ T : ℝ) :
    constC5 n C₁ C₂ T = 2 * ((n : ℝ) * majorantYBar n C₁ C₂ T + 1) := by rfl

/-- Positivity of `constC5` on $[0, T_{\max})$. -/
theorem constC5_pos {n : ℕ} (hn : 0 < n) {C₁ C₂ T : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hT0 : 0 ≤ T) (hT_lt : T < majorantBlowUpTime n C₁ C₂) : 0 < constC5 n C₁ C₂ T := by
  rw [constC5_def]
  have hY : 0 ≤ majorantYBar n C₁ C₂ T := majorantYBar_nonneg hn hC₁ hC₂ hT0 hT_lt
  positivity

/-- Monotonicity of `constC5` in the time horizon $T < T_{\max}$. -/
theorem constC5_mono {n : ℕ} (hn : 0 < n) {C₁ C₂ s t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hst : s ≤ t) (ht : t < majorantBlowUpTime n C₁ C₂) :
    constC5 n C₁ C₂ s ≤ constC5 n C₁ C₂ t := by
  rw [constC5_def, constC5_def]
  have hY := majorantYBar_mono hn hC₁ hC₂ hst ht
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  nlinarith

/-- Uniform Lipschitz bound on $u^{(\nu)}$ over $\mathcal{D}_{\Lambda, T}$ (`main.tex` lines
266–271, Eq. `\label{equi_u}`): under the Step 2 hypotheses,
$\|u^{(\nu)}(p) - u^{(\nu)}(q)\| \le C_5 \|p - q\|$ for all $\nu \in \mathbb{N}$ and
$p, q \in \mathcal{D}_{\Lambda, T}$. -/
theorem norm_picardU_sub_le {n : ℕ} {a b Λ T C₁ C₂ : ℝ} (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hT_lt : T < majorantBlowUpTime n C₁ C₂) (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n, |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (ν : ℕ) {p q : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (hq : q ∈ domainD a b Λ T) :
    ‖picardU a b Λ T lam h uBar ν p - picardU a b Λ T lam h uBar ν q‖ ≤
      constC5 n C₁ C₂ T * ‖p - q‖ := by
  rcases step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1
    hC2 ν with ⟨hu_c1, hux_c, hut_c, _, hps, _, hdb, _⟩
  rcases horiz_vert_integrals_of_partials hΛ.le hu_c1 hux_c hut_c hps with ⟨h_horiz, h_vert⟩
  let M : ℝ := (n : ℝ) * majorantYBar n C₁ C₂ T + 1
  have hYT : 0 ≤ majorantYBar n C₁ C₂ T := majorantYBar_nonneg hn hC₁ hC₂ hT0.le hT_lt
  have hM0 : 0 ≤ M := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hMx : ∀ r ∈ domainD a b Λ T, ‖picardUx a b Λ T lam h uBar ν r‖ ≤ M := fun r hr ↦ by
    have h1 := (hdb r hr).1
    have h2 := majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hr).1.2 hT_lt
    dsimp only [M]; nlinarith
  have hMt : ∀ r ∈ domainD a b Λ T, ‖picardUt a b Λ T lam h uBar ν r‖ ≤ M := fun r hr ↦ by
    have h1 := (hdb r hr).2.1
    have h2 := majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hr).1.2 hT_lt
    dsimp only [M]; nlinarith
  have hlip := (norm_sub_le_of_integrals_domainD hΛ.le hux_c hut_c h_horiz h_vert hM0 hM0
    hMx hMt hq hp).2
  have hM2 : M + M = constC5 n C₁ C₂ T := by rw [constC5_def]; dsimp only [M]; ring
  rw [hM2] at hlip
  exact hlip

/-- Strict form of Eq. `\label{equi_u}`: if $\|p - q\| < \delta_1$, then
$\|u^{(\nu)}(p) - u^{(\nu)}(q)\| < C_5 \delta_1$. -/
theorem norm_picardU_sub_lt {n : ℕ} {a b Λ T C₁ C₂ δ₁ : ℝ} (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hT_lt : T < majorantBlowUpTime n C₁ C₂) (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n, |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (ν : ℕ) {p q : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (hq : q ∈ domainD a b Λ T)
    (hpq : ‖p - q‖ < δ₁) :
    ‖picardU a b Λ T lam h uBar ν p - picardU a b Λ T lam h uBar ν q‖ <
      constC5 n C₁ C₂ T * δ₁ :=
  (norm_picardU_sub_le hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1 hC2 ν
    hp hq).trans_lt (mul_lt_mul_of_pos_left hpq (constC5_pos hn hC₁ hC₂ hT0.le hT_lt))

/-! ## 2. Rescaled Characteristic Separation Bound (`\label{characteristics-2}`–`\label{x-diff-1}`)
-/

/-- Rescaled time parameter $\tau'(\tau) = \frac{t'}{t} \tau$ mapping $[0, t]$ onto $[0, t']$
(`main.tex` line 284). -/
noncomputable def rescaledTime (t t' τ : ℝ) : ℝ :=
  (t' / t) * τ

/-- Defining equality for `rescaledTime`. -/
theorem rescaledTime_def (t t' τ : ℝ) :
    rescaledTime t t' τ = (t' / t) * τ := by rfl

/-- At $\tau = 0$, `rescaledTime t t' 0 = 0`. -/
@[simp, grind =]
theorem rescaledTime_zero (t t' : ℝ) : rescaledTime t t' 0 = 0 := by
  simp [rescaledTime_def]

/-- At $\tau = t \ne 0$, `rescaledTime t t' t = t'`. -/
theorem rescaledTime_self {t : ℝ} (ht : t ≠ 0) (t' : ℝ) : rescaledTime t t' t = t' := by
  rw [rescaledTime_def, div_mul_cancel₀ t' ht]

/-- For $0 < t$, $0 \le t'$, and $\tau \in [0, t]$, the rescaled time $\tau'(\tau)$ lies
in $[0, t']$. -/
theorem rescaledTime_mem_Icc {t t' τ : ℝ} (ht : 0 < t) (ht'0 : 0 ≤ t')
    (hτ : τ ∈ Icc 0 t) : rescaledTime t t' τ ∈ Icc 0 t' := by
  rw [rescaledTime_def]
  have hτ0 : 0 ≤ τ := hτ.1
  refine ⟨by positivity, ?_⟩
  calc (t' / t) * τ ≤ (t' / t) * t := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
    _ = t' := div_mul_cancel₀ t' ht.ne'

/-- For $0 < t$ and $\tau \in [0, t]$, $|\tau - \tau'(\tau)| \le |t - t'|$. -/
theorem abs_sub_rescaledTime_le {t t' τ : ℝ} (ht : 0 < t) (hτ : τ ∈ Icc 0 t) :
    |τ - rescaledTime t t' τ| ≤ |t - t'| := by
  rw [rescaledTime_def]
  have heq : τ - (t' / t) * τ = (t - t') * (τ / t) := by
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hτ.1 ht.le)]
  have hdiv : τ / t ≤ 1 := (div_le_one ht).mpr hτ.2
  calc |t - t'| * (τ / t) ≤ |t - t'| * 1 := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ = |t - t'| := mul_one _

/-- Separation constant
$C_6 = (1 + \Lambda + C_3(1 + C_5)) \exp(C_3(1 + C_5)) + 1$ for rescaled characteristic curves
(`main.tex` Eq. `\label{x-diff-1}`). -/
noncomputable def constC6 (n : ℕ) (Λ C₁ C₂ C₃ T : ℝ) : ℝ :=
  (1 + Λ + C₃ * (1 + constC5 n C₁ C₂ T)) * Real.exp (C₃ * (1 + constC5 n C₁ C₂ T)) + 1

/-- Defining equality for `constC6`. -/
theorem constC6_def (n : ℕ) (Λ C₁ C₂ C₃ T : ℝ) :
    constC6 n Λ C₁ C₂ C₃ T =
      (1 + Λ + C₃ * (1 + constC5 n C₁ C₂ T)) * Real.exp (C₃ * (1 + constC5 n C₁ C₂ T)) + 1 := by
  rfl

/-- Lower bound $1 \le C_6$ (in particular $0 < C_6$). -/
theorem one_le_constC6 {n : ℕ} (hn : 0 < n) {Λ C₁ C₂ C₃ T : ℝ} (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hT0 : 0 ≤ T) (hT_lt : T < majorantBlowUpTime n C₁ C₂) :
    1 ≤ constC6 n Λ C₁ C₂ C₃ T := by
  rw [constC6_def]
  have hC5 : 0 < constC5 n C₁ C₂ T := constC5_pos hn hC₁ hC₂ hT0 hT_lt
  have hprod : 0 ≤ (1 + Λ + C₃ * (1 + constC5 n C₁ C₂ T)) *
      Real.exp (C₃ * (1 + constC5 n C₁ C₂ T)) := by positivity
  linarith

/-- Monotonicity of `constC6` in the time horizon $T < T_{\max}$. -/
theorem constC6_mono {n : ℕ} (hn : 0 < n) {Λ C₁ C₂ C₃ s t : ℝ} (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht : t < majorantBlowUpTime n C₁ C₂) :
    constC6 n Λ C₁ C₂ C₃ s ≤ constC6 n Λ C₁ C₂ C₃ t := by
  rw [constC6_def, constC6_def]
  have hC5s : 0 < constC5 n C₁ C₂ s := constC5_pos hn hC₁ hC₂ hs0 (lt_of_le_of_lt hst ht)
  have hC5_le := constC5_mono hn hC₁ hC₂ hst ht
  have hC5t : 0 ≤ constC5 n C₁ C₂ t := hC5s.le.trans hC5_le
  have harg : C₃ * (1 + constC5 n C₁ C₂ s) ≤ C₃ * (1 + constC5 n C₁ C₂ t) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₃
  have hfac : 1 + Λ + C₃ * (1 + constC5 n C₁ C₂ s) ≤ 1 + Λ + C₃ * (1 + constC5 n C₁ C₂ t) := by
    linarith
  have hexp := Real.exp_le_exp.mpr harg
  have hmul := mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)
  linarith

/-- Backward characteristic derivatives (`main.tex` Eqs. `\label{characteristics-2}`): for
$y(\sigma) = x_i(t - \sigma)$ and
$y'(\sigma) = x'_i(t - \sigma)$ with $0 < t$ and $0 \le t' \le t$,
- $y'(\sigma) = -\lambda_i$,
- $(y')'(\sigma) = -\frac{t'}{t}\lambda'_i$,
- $(y - y')'(\sigma) = (\lambda'_i - \lambda_i) + \frac{t' - t}{t}\lambda'_i$. -/
theorem hasDerivWithinAt_backward_charCurve_sub {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    (hΛT : 2 * Λ * T ≤ b - a) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n}
    (hlam1 : ContDiff ℝ 1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T))
    (huxP : ContinuousOn uxP (domainD a b Λ T))
    (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1)
    (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2 (uP p)| ≤ Λ)
    {x t x' t' σ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hq : (x', t') ∈ domainD a b Λ T)
    (ht : 0 < t) (ht'0 : 0 ≤ t') (hσ : σ ∈ Icc 0 t) :
    let y := fun s ↦ charCurve a b Λ T lam uP uxP i x t (t - s)
    let y' := fun s ↦ charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' (t - s))
    let L := lam i (y σ) (t - σ) (uP (y σ, t - σ))
    let L' := lam i (y' σ) (t' - (t' / t) * σ) (uP (y' σ, t' - (t' / t) * σ))
    HasDerivWithinAt y (-L) (Icc 0 t) σ ∧
    HasDerivWithinAt y' (-(t' / t) * L') (Icc 0 t) σ ∧
    HasDerivWithinAt (fun s ↦ y s - y' s) ((L' - L) + ((t' - t) / t) * L') (Icc 0 t) σ := by
  intro y y' L L'
  have hts_mem : t - σ ∈ Icc 0 t := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hτ'_eq : ∀ s : ℝ, rescaledTime t t' (t - s) = t' - (t' / t) * s := fun s ↦ by
    rw [rescaledTime_def]
    field_simp [ht.ne']
  have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ t - s) (-1) (Icc 0 t) σ :=
    ((hasDerivAt_id σ).const_sub t).hasDerivWithinAt
  have hmaps_sub : MapsTo (fun s : ℝ ↦ t - s) (Icc 0 t) (Icc 0 t) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd_γ := hasDerivAt_charCurve_time hΛ hΛT hlam1 huP huxP hux_d hlam_b hp hts_mem
  have hdy : HasDerivWithinAt y (-L) (Icc 0 t) σ := by
    have hcomp := hd_γ.comp σ hd_sub hmaps_sub
    refine hcomp.congr_deriv ?_
    dsimp only [y, L]
    ring
  have hd_rsc : HasDerivWithinAt (fun s : ℝ ↦ rescaledTime t t' (t - s)) (-(t' / t))
      (Icc 0 t) σ := by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ t' - (t' / t) * s) (-(t' / t * 1)) (Icc 0 t) σ :=
      (((hasDerivAt_id σ).const_mul (t' / t)).const_sub t').hasDerivWithinAt
    refine (h1.congr (fun s _ ↦ hτ'_eq s) (hτ'_eq σ)).congr_deriv ?_
    ring
  have hmaps_rsc : MapsTo (fun s : ℝ ↦ rescaledTime t t' (t - s)) (Icc 0 t) (Icc 0 t') :=
    fun s hs ↦ rescaledTime_mem_Icc ht ht'0 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd_γ' := hasDerivAt_charCurve_time hΛ hΛT hlam1 huP huxP hux_d hlam_b hq (hmaps_rsc hσ)
  have hdy' : HasDerivWithinAt y' (-(t' / t) * L') (Icc 0 t) σ := by
    have hcomp := hd_γ'.comp σ hd_rsc hmaps_rsc
    refine hcomp.congr_deriv ?_
    dsimp only [y', L']
    rw [hτ'_eq σ]
    ring
  refine ⟨hdy, hdy', (hdy.sub hdy').congr_deriv ?_⟩
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [ht_ne]
  ring

/-- Speed difference bound (`main.tex` Eq. `\label{lambda-diff}`, line 293):
$|\lambda'_i - \lambda_i| \le C_3 (1 + C_5) (|y(\sigma) - y'(\sigma)| + |t - t'|)$. -/
theorem abs_lam_backward_sub_le {n : ℕ} {a b Λ T C₀ C₁ C₂ C₃ : ℝ} (hn : 0 < n) (hΛ : 0 ≤ Λ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n}
    (huP_b : ∀ p ∈ domainD a b Λ T, ‖uP p‖ ≤ C₀ + 1)
    (huP_lip : ∀ p ∈ domainD a b Λ T, ∀ q ∈ domainD a b Λ T,
      ‖uP p - uP q‖ ≤ constC5 n C₁ C₂ T * ‖p - q‖)
    (hlam_lip : ∀ p ∈ compactBox a b C₀, ∀ q ∈ compactBox a b C₀,
      |lam i p.1 p.2.1 p.2.2 - lam i q.1 q.2.1 q.2.2| ≤ C₃ * ‖p - q‖)
    {t t' σ y₁ y₂ : ℝ} (ht : 0 < t) (hσ : σ ∈ Icc 0 t)
    (hp₁ : (y₁, t - σ) ∈ domainD a b Λ T)
    (hp₂ : (y₂, rescaledTime t t' (t - σ)) ∈ domainD a b Λ T) :
    |lam i y₂ (rescaledTime t t' (t - σ)) (uP (y₂, rescaledTime t t' (t - σ))) -
        lam i y₁ (t - σ) (uP (y₁, t - σ))| ≤
      C₃ * (1 + constC5 n C₁ C₂ T) * (|y₁ - y₂| + |t - t'|) := by
  let τ₁ := t - σ
  let τ₂ := rescaledTime t t' (t - σ)
  have hmem₁ : (y₁, τ₁, uP (y₁, τ₁)) ∈ compactBox a b C₀ := by
    rw [mem_compactBox_iff]
    exact ⟨fst_mem_Icc_of_mem_domainD hΛ hp₁,
      ⟨(mem_domainD_iff.mp hp₁).1.1, (mem_domainD_iff.mp hp₁).1.2.trans hT1⟩, huP_b _ hp₁⟩
  have hmem₂ : (y₂, τ₂, uP (y₂, τ₂)) ∈ compactBox a b C₀ := by
    rw [mem_compactBox_iff]
    exact ⟨fst_mem_Icc_of_mem_domainD hΛ hp₂,
      ⟨(mem_domainD_iff.mp hp₂).1.1, (mem_domainD_iff.mp hp₂).1.2.trans hT1⟩, huP_b _ hp₂⟩
  have hlip := hlam_lip _ hmem₂ _ hmem₁
  have hτ_diff : |τ₂ - τ₁| ≤ |t - t'| := by
    rw [abs_sub_comm]
    exact abs_sub_rescaledTime_le ht ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h2d : ‖(y₂, τ₂) - (y₁, τ₁)‖ ≤ |y₁ - y₂| + |t - t'| := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_sub_comm y₂ y₁]
    exact max_le (by linarith [abs_nonneg (t - t')])
      (hτ_diff.trans (by linarith [abs_nonneg (y₁ - y₂)]))
  have hu_diff : ‖uP (y₂, τ₂) - uP (y₁, τ₁)‖ ≤
      constC5 n C₁ C₂ T * (|y₁ - y₂| + |t - t'|) :=
    (huP_lip _ hp₂ _ hp₁).trans
      (mul_le_mul_of_nonneg_left h2d (constC5_pos hn hC₁ hC₂ hT0 hT_lt).le)
  have hC5_pos : 0 < constC5 n C₁ C₂ T := constC5_pos hn hC₁ hC₂ hT0 hT_lt
  have h3d : ‖(y₂, τ₂, uP (y₂, τ₂)) - (y₁, τ₁, uP (y₁, τ₁))‖ ≤
      (1 + constC5 n C₁ C₂ T) * (|y₁ - y₂| + |t - t'|) := by
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_sub_comm y₂ y₁]
    have hd0 : 0 ≤ |y₁ - y₂| + |t - t'| := by positivity
    refine max_le (by nlinarith [abs_nonneg (y₁ - y₂), abs_nonneg (t - t')])
      (max_le (by nlinarith [hτ_diff, abs_nonneg (y₁ - y₂)]) (by nlinarith [hu_diff]))
  calc |lam i y₂ τ₂ (uP (y₂, τ₂)) - lam i y₁ τ₁ (uP (y₁, τ₁))|
    _ ≤ C₃ * ‖(y₂, τ₂, uP (y₂, τ₂)) - (y₁, τ₁, uP (y₁, τ₁))‖ := hlip
    _ ≤ C₃ * ((1 + constC5 n C₁ C₂ T) * (|y₁ - y₂| + |t - t'|)) :=
        mul_le_mul_of_nonneg_left h3d hC₃
    _ = C₃ * (1 + constC5 n C₁ C₂ T) * (|y₁ - y₂| + |t - t'|) := by ring

/-- Rescaled characteristic separation bound (`main.tex` Eq. `\label{x-diff-1}`, line 298):
for $p = (x, t), q = (x', t') \in \mathcal{D}_{\Lambda, T}$ with $0 < t$ and $0 \le t' \le t$,
and all $\tau \in [0, t]$,
$\|(x_i(\tau), \tau) - (x'_i(\tau), \tau'(\tau))\| \le C_6 \|p - q\|$. -/
theorem charCurve_rescaled_separation_le {n : ℕ} {a b Λ T C₁ C₂ C₃ : ℝ} (hn : 0 < n) (hab : a < b)
    (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hT_lt : T < majorantBlowUpTime n C₁ C₂) (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) (huB1 : ContDiff ℝ 1 uBar)
    (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ)
    (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n, |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁)
    (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧
      ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂)
    (hlam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar), ∀ q ∈ compactBox a b (constC0 a b uBar),
      ∀ i : Fin n, |lam i p.1 p.2.1 p.2.2 - lam i q.1 q.2.1 q.2.2| ≤ C₃ * ‖p - q‖)
    (ν : ℕ) (i : Fin n) {x t x' t' τ : ℝ}
    (hp : (x, t) ∈ domainD a b Λ T) (hq : (x', t') ∈ domainD a b Λ T)
    (ht : 0 < t) (ht'0 : 0 ≤ t') (hτ : τ ∈ Icc 0 t) :
    let uP := picardU a b Λ T lam h uBar ν
    let uxP := picardUx a b Λ T lam h uBar ν
    ‖(charCurve a b Λ T lam uP uxP i x t τ, τ) -
        (charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' τ), rescaledTime t t' τ)‖ ≤
      constC6 n Λ C₁ C₂ C₃ T * ‖(x, t) - (x', t')‖ := by
  intro uP uxP
  rcases step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1
    hC2 ν with ⟨huP_c1, huxP_c, _, _, hpsP, huP_b, _, _⟩
  have huP_c : ContinuousOn uP (domainD a b Λ T) := huP_c1.continuousOn
  have huxP_d : ∀ r ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ uP (y, r.2) j) (uxP r j) (sliceX a b Λ r.2) r.1 :=
    fun r hr j ↦ (hpsP r hr j).1
  have hlam_b : ∀ r ∈ domainD a b Λ T, |lam i r.1 r.2 (uP r)| ≤ Λ := fun r hr ↦ by
    have hbox : (r.1, r.2, uP r) ∈ compactBox a b (constC0 a b uBar) := by
      rw [mem_compactBox_iff]
      exact ⟨fst_mem_Icc_of_mem_domainD hΛ.le hr,
        ⟨(mem_domainD_iff.mp hr).1.1, (mem_domainD_iff.mp hr).1.2.trans hT1⟩, huP_b r hr⟩
    exact hlb _ hbox i
  have huP_lip : ∀ r₁ ∈ domainD a b Λ T, ∀ r₂ ∈ domainD a b Λ T,
      ‖uP r₁ - uP r₂‖ ≤ constC5 n C₁ C₂ T * ‖r₁ - r₂‖ :=
    fun r₁ hr₁ r₂ hr₂ ↦ norm_picardU_sub_le hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1
      huB1 hlb huBC1 hC2 ν hr₁ hr₂
  let y : ℝ → ℝ := fun s ↦ charCurve a b Λ T lam uP uxP i x t (t - s)
  let y' : ℝ → ℝ := fun s ↦ charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' (t - s))
  let L : ℝ → ℝ := fun s ↦ lam i (y s) (t - s) (uP (y s, t - s))
  let L' : ℝ → ℝ := fun s ↦
    lam i (y' s) (rescaledTime t t' (t - s)) (uP (y' s, rescaledTime t t' (t - s)))
  let g : ℝ → ℝ := fun s ↦ (L' s - L s) + ((t' - t) / t) * L' s
  have hτ'_eq : ∀ s : ℝ, rescaledTime t t' (t - s) = t' - (t' / t) * s := fun s ↦ by
    rw [rescaledTime_def]
    field_simp [ht.ne']
  have hderiv_sub : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun σ ↦ y σ - y' σ) (g s) (Icc 0 t) s := by
    intro s hs
    have hd := (hasDerivWithinAt_backward_charCurve_sub hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d
      hlam_b hp hq ht ht'0 hs).2.2
    refine hd.congr_deriv ?_
    dsimp only [g, L, L']
    rw [← hτ'_eq s]
  have hy_c : ContinuousOn y (Icc 0 t) := fun s hs ↦
    (hasDerivWithinAt_backward_charCurve_sub hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d
      hlam_b hp hq ht ht'0 hs).1.continuousWithinAt
  have hy'_c : ContinuousOn y' (Icc 0 t) := fun s hs ↦
    (hasDerivWithinAt_backward_charCurve_sub hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d
      hlam_b hp hq ht ht'0 hs).2.1.continuousWithinAt
  have hym : MapsTo (fun s ↦ (y s, t - s)) (Icc 0 t) (domainD a b Λ T) := fun s hs ↦
    charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d hlam_b hp
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hy'm : MapsTo (fun s ↦ (y' s, rescaledTime t t' (t - s))) (Icc 0 t) (domainD a b Λ T) :=
    fun s hs ↦ charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d hlam_b hq
      (rescaledTime_mem_Icc ht ht'0 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hLc : ContinuousOn L (Icc 0 t) := by
    have hcurve : ContinuousOn (fun s ↦ (y s, t - s, uP (y s, t - s))) (Icc 0 t) :=
      hy_c.prodMk ((continuousOn_const.sub continuousOn_id).prodMk
        (huP_c.comp (hy_c.prodMk (continuousOn_const.sub continuousOn_id)) hym))
    exact ((hlam1 i).continuous.comp_continuousOn hcurve).congr fun _ _ ↦ by simp [L]
  have hL'c : ContinuousOn L' (Icc 0 t) := by
    have hrsc_c : ContinuousOn (fun s ↦ rescaledTime t t' (t - s)) (Icc 0 t) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    have hcurve : ContinuousOn
        (fun s ↦ (y' s, rescaledTime t t' (t - s), uP (y' s, rescaledTime t t' (t - s))))
        (Icc 0 t) :=
      hy'_c.prodMk (hrsc_c.prodMk (huP_c.comp (hy'_c.prodMk hrsc_c) hy'm))
    exact ((hlam1 i).continuous.comp_continuousOn hcurve).congr fun _ _ ↦ by simp [L']
  have hgc : ContinuousOn g (Icc 0 t) := (hL'c.sub hLc).add (continuousOn_const.mul hL'c)
  let φ : ℝ → ℝ := fun s ↦ |y s - y' s|
  have hφc : ContinuousOn φ (Icc 0 t) := (hy_c.sub hy'_c).abs
  let C₈ : ℝ := C₃ * (1 + constC5 n C₁ C₂ T)
  have hC5_pos : 0 < constC5 n C₁ C₂ T := constC5_pos hn hC₁ hC₂ hT0.le hT_lt
  have hC8_nonneg : 0 ≤ C₈ := by positivity
  have hdx : |x - x'| ≤ ‖(x, t) - (x', t')‖ := le_max_left |x - x'| |t - t'|
  have hdt : |t - t'| ≤ ‖(x, t) - (x', t')‖ := le_max_right |x - x'| |t - t'|
  have ht_le_1 : t ≤ 1 := (mem_domainD_iff.mp hp).1.2.trans hT1
  have hgron_hyp : ∀ r ∈ Icc 0 t,
      φ r ≤ (1 + Λ + C₈) * ‖(x, t) - (x', t')‖ + C₈ * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc le_rfl hr.2
    have hftc := sub_eq_integral_Icc (f := fun σ ↦ y σ - y' σ) (f' := g)
      ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ (hgc.mono hsub) (fun s hs ↦ (hderiv_sub s (hsub hs)).mono hsub)
    have h0 : y 0 - y' 0 = x - x' := by
      dsimp only [y, y']
      rw [sub_zero, rescaledTime_self ht.ne',
        charCurve_self a b Λ lam uP uxP i x (mem_domainD_iff.mp hp).1,
        charCurve_self a b Λ lam uP uxP i x' (mem_domainD_iff.mp hq).1]
    have hgb : ∀ s ∈ Icc 0 r, |g s| ≤ C₈ * |t - t'| + (|t - t'| / t) * Λ + C₈ * φ s := by
      intro s hs
      have hs_t : s ∈ Icc 0 t := hsub hs
      have hlam_diff := abs_lam_backward_sub_le hn hΛ.le hC₁ hC₂ hC₃ hT0.le hT1 hT_lt huP_b
        huP_lip (fun p₁ hp₁ p₂ hp₂ ↦ hlam_lip p₁ hp₁ p₂ hp₂ i) ht hs_t (hym hs_t) (hy'm hs_t)
      have hL'_le : |L' s| ≤ Λ := hlam_b _ (hy'm hs_t)
      have htri := abs_add_le (L' s - L s) (((t' - t) / t) * L' s)
      rw [abs_mul, abs_div, abs_of_pos ht, abs_sub_comm t' t] at htri
      have hmul_le : (|t - t'| / t) * |L' s| ≤ (|t - t'| / t) * Λ :=
        mul_le_mul_of_nonneg_left hL'_le (by positivity)
      dsimp only [g, C₈, φ]
      linarith
    have hint_rhs : IntervalIntegrable
        (fun s ↦ C₈ * |t - t'| + (|t - t'| / t) * Λ + C₈ * φ s) volume 0 r :=
      intervalIntegrable_const.add ((hφc.mono hsub).intervalIntegrable_of_Icc hr.1 |>.const_mul C₈)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le hr.1
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hgb s ⟨hs.1.le, hs.2⟩) hint_rhs
    have hsplit : (∫ s in (0 : ℝ)..r, (C₈ * |t - t'| + (|t - t'| / t) * Λ + C₈ * φ s)) =
        r * (C₈ * |t - t'| + (|t - t'| / t) * Λ) + C₈ * ∫ s in (0 : ℝ)..r, φ s := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hφc.mono hsub).intervalIntegrable_of_Icc hr.1 |>.const_mul C₈),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    have htri : φ r ≤ |y 0 - y' 0| + |y r - y' r - (y 0 - y' 0)| := by
      simpa only [φ, add_sub_cancel] using abs_add_le (y 0 - y' 0) (y r - y' r - (y 0 - y' 0))
    rw [hftc, h0, ← Real.norm_eq_abs (∫ s in (0 : ℝ)..r, g s)] at htri
    have hr1 : r ≤ 1 := hr.2.trans ht_le_1
    have hr_C8 : r * (C₈ * |t - t'|) ≤ C₈ * |t - t'| := by
      have : 0 ≤ C₈ * |t - t'| := by positivity
      nlinarith
    have hr_Λ : r * ((|t - t'| / t) * Λ) ≤ Λ * |t - t'| := by
      have heq : r * ((|t - t'| / t) * Λ) = (r / t) * (Λ * |t - t'|) := by ring
      rw [heq]
      have hrt : r / t ≤ 1 := (div_le_one ht).mpr hr.2
      have : 0 ≤ Λ * |t - t'| := by positivity
      nlinarith
    have hconst_le : |x - x'| + r * (C₈ * |t - t'| + (|t - t'| / t) * Λ) ≤
        (1 + Λ + C₈) * ‖(x, t) - (x', t')‖ := by
      nlinarith [hdx, hdt, hr_C8, hr_Λ, hΛ.le, hC8_nonneg]
    linarith [htri, hint_le, hsplit, hconst_le]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφc hC8_nonneg hgron_hyp (t - τ)
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hφ_τ : |charCurve a b Λ T lam uP uxP i x t τ -
      charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' τ)| ≤
      (1 + Λ + C₈) * Real.exp C₈ * ‖(x, t) - (x', t')‖ := by
    have hsub_eq : t - (t - τ) = τ := by ring
    dsimp only [φ, y, y'] at hgron
    rw [hsub_eq, sub_zero] at hgron
    have hexp_le : Real.exp (C₈ * (t - τ)) ≤ Real.exp C₈ := by
      refine Real.exp_le_exp.mpr ?_
      have : t - τ ≤ 1 := by linarith [hτ.1, ht_le_1]
      nlinarith
    calc |charCurve a b Λ T lam uP uxP i x t τ -
            charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' τ)|
      _ ≤ (1 + Λ + C₈) * ‖(x, t) - (x', t')‖ * Real.exp (C₈ * (t - τ)) := hgron
      _ ≤ (1 + Λ + C₈) * ‖(x, t) - (x', t')‖ * Real.exp C₈ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (1 + Λ + C₈) * Real.exp C₈ * ‖(x, t) - (x', t')‖ := by ring
  have hτ_diff : |τ - rescaledTime t t' τ| ≤ ‖(x, t) - (x', t')‖ :=
    (abs_sub_rescaledTime_le ht hτ).trans hdt
  have hC6_eq : constC6 n Λ C₁ C₂ C₃ T = (1 + Λ + C₈) * Real.exp C₈ + 1 := by
    rw [constC6_def]
  rw [Prod.norm_def, hC6_eq]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  have hprod_nn : 0 ≤ (1 + Λ + C₈) * Real.exp C₈ := by positivity
  exact max_le (by nlinarith [hφ_τ, norm_nonneg ((x, t) - (x', t'))])
    (by nlinarith [hτ_diff, norm_nonneg ((x, t) - (x', t'))])

/-! ## 3. Convex-Subdivision Oscillation Scaling Lemma -/

/-- Convex-subdivision oscillation scaling (`main.tex` lines 313–319, Eq. `\label{equi_nu_2}`):
if $S$ is convex and $f$ has oscillation at most $\varepsilon$ on pairs in $S$ at distance at most
$\delta > 0$, then on pairs at distance at most $K \delta$, $f$ has oscillation at most
$(\lfloor K \rfloor + 1) \varepsilon$. -/
theorem oscillation_mul_le_of_convex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : Convex ℝ S) {f : E → F} {δ ε K : ℝ}
    (hδ : 0 < δ) (hf : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ ≤ δ → ‖f p - f q‖ ≤ ε)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ ≤ K * δ) :
    ‖f p - f q‖ ≤ ((Nat.floor K : ℝ) + 1) * ε := by
  let M : ℕ := Nat.floor K + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hK_lt_M : K < (M : ℝ) := by
    dsimp only [M]
    push_cast
    exact Nat.lt_floor_add_one K
  let pts : ℕ → E := fun k ↦
    (1 - (k : ℝ) / (M : ℝ)) • p + ((k : ℝ) / (M : ℝ)) • q
  have hpts_mem : ∀ k ≤ M, pts k ∈ S := fun k hk ↦ by
    have hk_le : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hk)
    exact hS hp hq (by linarith) (by positivity) (by ring)
  have hpts_0 : pts 0 = p := by
    simp [pts]
  have hpts_M : pts M = q := by
    simp [pts]
  have htelescope : f p - f q = ∑ k ∈ Finset.range M, (f (pts k) - f (pts (k + 1))) := by
    rw [Finset.sum_range_sub' (fun k ↦ f (pts k)) M, hpts_0, hpts_M]
  have hstep : ∀ k ∈ Finset.range M, ‖f (pts k) - f (pts (k + 1))‖ ≤ ε := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hdiff : pts k - pts (k + 1) = (1 / (M : ℝ)) • (p - q) := by
      dsimp only [pts]
      have h1 : (1 - (k : ℝ) / (M : ℝ)) - (1 - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
        push_cast
        ring
      have h2 : ((k : ℝ) / (M : ℝ)) - (((k + 1 : ℕ) : ℝ) / (M : ℝ)) = -(1 / (M : ℝ)) := by
        push_cast
        ring
      rw [add_sub_add_comm, ← sub_smul, ← sub_smul, h1, h2, neg_smul, smul_sub, sub_eq_add_neg]
    have hnorm : ‖pts k - pts (k + 1)‖ ≤ δ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / (M : ℝ)) * ‖p - q‖
        _ ≤ (1 / (M : ℝ)) * (K * δ) := mul_le_mul_of_nonneg_left hpq (by positivity)
        _ = (K / (M : ℝ)) * δ := by ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hK_lt_M.le) hδ.le
        _ = δ := one_mul δ
    exact hf (pts k) (hpts_mem k hk_lt.le) (pts (k + 1)) (hpts_mem (k + 1) hk_lt) hnorm
  calc ‖f p - f q‖
    _ = ‖∑ k ∈ Finset.range M, (f (pts k) - f (pts (k + 1)))‖ := by rw [htelescope]
    _ ≤ ∑ k ∈ Finset.range M, ‖f (pts k) - f (pts (k + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range M, ε := Finset.sum_le_sum hstep
    _ = ((Nat.floor K : ℝ) + 1) * ε := by
        simp [M]

/-! ## 4. Characteristic Difference Decomposition $I_1 + I_2 = J_1 + \dots + J_8 + I_2$ and Grönwall
Induction (`\label{bar_u}`–`\label{est2}`) -/

/-- Uniform bound constant $C_7 = C_2 (1 + n \bar{Y}(T))^2$ for the characteristic ODE right-hand
side and $|I_2|$ (`main.tex` Eq. `\label{I2-est}`). -/
noncomputable def constC7 (n : ℕ) (C₁ C₂ T : ℝ) : ℝ :=
  C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ T) ^ 2

/-- Defining equality for `constC7`. -/
theorem constC7_def (n : ℕ) (C₁ C₂ T : ℝ) :
    constC7 n C₁ C₂ T = C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ T) ^ 2 := by rfl

/-- Uniform Grönwall coefficient $C_{11} = C_2 (1 + n \bar{Y}(T))$ bounding $|J_5| + |J_8|$
(`main.tex` Eq. `\label{est2}`). -/
noncomputable def constC11 (n : ℕ) (C₁ C₂ T : ℝ) : ℝ :=
  C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ T)

/-- Defining equality for `constC11`. -/
theorem constC11_def (n : ℕ) (C₁ C₂ T : ℝ) :
    constC11 n C₁ C₂ T = C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ T) := by rfl

/-- Right-hand side of the characteristic ODE (`main.tex` Eq. `\label{v_eq_x}`) for
$v^{\nu+1}_i = u^{(\nu+1)}_{i, x}$ evaluated at a space-time point $r \in \mathbb{R}^2$. -/
noncomputable def uxCharRhs {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uP uxP v : ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (r : ℝ × ℝ) : ℝ :=
  (partialX (fun y s u ↦ h y s u i) r.1 r.2 (uP r) +
    dotVec (partialU (fun y s u ↦ h y s u i) r.1 r.2 (uP r)) (uxP r)) -
  (partialX (lam i) r.1 r.2 (uP r) +
    dotVec (partialU (lam i) r.1 r.2 (uP r)) (uxP r)) * v r i

/-- Defining equality for `uxCharRhs`. -/
theorem uxCharRhs_def {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uP uxP v : ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (r : ℝ × ℝ) :
    uxCharRhs lam h uP uxP v i r =
      (partialX (fun y s u ↦ h y s u i) r.1 r.2 (uP r) +
        dotVec (partialU (fun y s u ↦ h y s u i) r.1 r.2 (uP r)) (uxP r)) -
      (partialX (lam i) r.1 r.2 (uP r) +
        dotVec (partialU (lam i) r.1 r.2 (uP r)) (uxP r)) * v r i := by rfl

/-- Exact algebraic decomposition $I_1 = J_1 + J_2 + J_3 + J_4 + J_5 + J_6 + J_7 + J_8$
(`main.tex` lines 363–379, Eq. `\label{I1}`). -/
theorem uxCharRhs_sub_eq_sum_J {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uP uxP v : ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (r r' : ℝ × ℝ) :
    let hx := fun p : ℝ × ℝ ↦ partialX (fun y s u ↦ h y s u i) p.1 p.2 (uP p)
    let hu := fun p : ℝ × ℝ ↦ partialU (fun y s u ↦ h y s u i) p.1 p.2 (uP p)
    let lx := fun p : ℝ × ℝ ↦ partialX (lam i) p.1 p.2 (uP p)
    let lu := fun p : ℝ × ℝ ↦ partialU (lam i) p.1 p.2 (uP p)
    let J₁ := hx r - hx r'
    let J₂ := dotVec (hu r - hu r') (uxP r)
    let J₃ := dotVec (hu r') (uxP r - uxP r')
    let J₄ := -(lx r - lx r') * v r i
    let J₅ := -lx r' * (v r i - v r' i)
    let J₆ := -dotVec (lu r - lu r') (uxP r) * v r i
    let J₇ := -dotVec (lu r') (uxP r - uxP r') * v r i
    let J₈ := -dotVec (lu r') (uxP r') * (v r i - v r' i)
    uxCharRhs lam h uP uxP v i r - uxCharRhs lam h uP uxP v i r' =
      J₁ + J₂ + J₃ + J₄ + J₅ + J₆ + J₇ + J₈ := by
  intro hx hu lx lu J₁ J₂ J₃ J₄ J₅ J₆ J₇ J₈
  rw [uxCharRhs_def, uxCharRhs_def]
  have h1 := dotVec_sub_dotVec (hu r) (hu r') (uxP r) (uxP r')
  have h2 := dotVec_sub_dotVec (lu r) (lu r') (uxP r) (uxP r')
  dsimp only [J₁, J₂, J₃, J₄, J₅, J₆, J₇, J₈, hx, hu, lx, lu] at h1 h2 ⊢
  linear_combination h1 - v r i * h2

/-- Pointwise bound $|\mathrm{uxCharRhs}\; r'| \le C_7$ on $\mathcal{D}_{\Lambda, T}$
(used for Eq. `\label{I2-est}`). -/
private theorem abs_uxCharRhs_le {n : ℕ} {C₁ C₂ T : ℝ} (hn : 0 < n) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hT0 : 0 ≤ T) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uP uxP v : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} {r' : ℝ × ℝ}
    (hhx : |partialX (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')| ≤ C₂)
    (h_hu_lx : ‖partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')‖ +
      |partialX (lam i) r'.1 r'.2 (uP r')| ≤ C₂)
    (hlu : ‖partialU (lam i) r'.1 r'.2 (uP r')‖ ≤ C₂)
    (huxP : ‖uxP r'‖ ≤ majorantYBar n C₁ C₂ T)
    (hv : |v r' i| ≤ majorantYBar n C₁ C₂ T) :
    |uxCharRhs lam h uP uxP v i r'| ≤ constC7 n C₁ C₂ T := by
  let Y := majorantYBar n C₁ C₂ T
  have hY0 : 0 ≤ Y := majorantYBar_nonneg hn hC₁ hC₂ hT0 hT_lt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hY_le_nY : Y ≤ (n : ℝ) * Y := by nlinarith
  have hdot_h : |dotVec (partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')) (uxP r')| ≤
      ‖partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')‖ * ((n : ℝ) * Y) :=
    (abs_dotVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huxP (by positivity)) (norm_nonneg _))
  have hdot_l : |dotVec (partialU (lam i) r'.1 r'.2 (uP r')) (uxP r')| ≤
      ‖partialU (lam i) r'.1 r'.2 (uP r')‖ * ((n : ℝ) * Y) :=
    (abs_dotVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huxP (by positivity)) (norm_nonneg _))
  rw [uxCharRhs_def, constC7_def]
  have htri1 := abs_sub (partialX (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r') +
    dotVec (partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')) (uxP r'))
    ((partialX (lam i) r'.1 r'.2 (uP r') +
      dotVec (partialU (lam i) r'.1 r'.2 (uP r')) (uxP r')) * v r' i)
  rw [abs_mul] at htri1
  have htri2 := abs_add_le (partialX (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r'))
    (dotVec (partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')) (uxP r'))
  have htri3 := abs_add_le (partialX (lam i) r'.1 r'.2 (uP r'))
    (dotVec (partialU (lam i) r'.1 r'.2 (uP r')) (uxP r'))
  have hprod : (|partialX (lam i) r'.1 r'.2 (uP r')| +
      |dotVec (partialU (lam i) r'.1 r'.2 (uP r')) (uxP r')|) * |v r' i| ≤
      (|partialX (lam i) r'.1 r'.2 (uP r')| + C₂ * ((n : ℝ) * Y)) * ((n : ℝ) * Y) := by
    refine mul_le_mul (add_le_add le_rfl (hdot_l.trans (mul_le_mul_of_nonneg_right hlu
      (by positivity)))) (hv.trans hY_le_nY) (abs_nonneg _) (by positivity)
  have hmid : ‖partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')‖ * ((n : ℝ) * Y) +
      |partialX (lam i) r'.1 r'.2 (uP r')| * ((n : ℝ) * Y) ≤ 2 * C₂ * ((n : ℝ) * Y) := by
    have : 0 ≤ (n : ℝ) * Y := by positivity
    nlinarith
  have htri3' := mul_le_mul_of_nonneg_right htri3 (abs_nonneg (v r' i))
  have hprod_exp : (|partialX (lam i) r'.1 r'.2 (uP r')| + C₂ * ((n : ℝ) * Y)) * ((n : ℝ) * Y) =
      |partialX (lam i) r'.1 r'.2 (uP r')| * ((n : ℝ) * Y) + C₂ * ((n : ℝ) * Y) ^ 2 := by ring
  have hexp : C₂ * (1 + (n : ℝ) * Y) ^ 2 =
      C₂ + 2 * C₂ * ((n : ℝ) * Y) + C₂ * ((n : ℝ) * Y) ^ 2 := by ring
  change _ ≤ C₂ * (1 + (n : ℝ) * Y) ^ 2
  linarith [htri1, htri2, htri3', hdot_h, hprod, hprod_exp, hmid, hexp, hhx]

/-- At $t = 0$, `semilinearUx` recovers the initial spatial derivative $\bar{u}'_i(y)$. -/
private theorem semilinearUx_zero {n : ℕ} {a b Λ T : ℝ} (hT : 0 ≤ T)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ))
    (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (y : ℝ) (i : Fin n) :
    semilinearUx a b Λ T lam h uBar uP uxP (y, 0) i = deriv (fun z ↦ uBar z i) y := by
  rw [semilinearUx_def]
  simp [charCurve_self a b Λ lam uP uxP i y ⟨le_rfl, hT⟩, charJacobian_self]

/-- Pointwise estimates on $J_1, \dots, J_8$ (`main.tex` Eqs. `\label{est1}`–`\label{est2}`):
bounds $|J_1| + |J_2| + |J_4| + |J_6| \le C_9 \delta_2$, $|J_3| + |J_7| \le C_{10} \varepsilon$,
$|J_5| + |J_8| \le C_{11} |v_i(r) - v_i(r')|$, and their sum $|I_1|$. -/
private theorem step4_J_bounds {n : ℕ} {a b Λ T C₀ C₁ C₂ C₃ L_der δ₂ ε : ℝ}
    (hn : 0 < n) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hL : 0 ≤ L_der)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hδ₂ : 0 ≤ δ₂) (hε : 0 ≤ ε)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uP uxP v : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} {r r' : ℝ × ℝ}
    (hlam1 : ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    (hC2_r' : ‖partialU (fun x t u ↦ h x t u i) r'.1 r'.2 (uP r')‖ +
        |partialX (lam i) r'.1 r'.2 (uP r')| ≤ C₂ ∧
      ‖partialU (lam i) r'.1 r'.2 (uP r')‖ ≤ C₂)
    (hflam_lip : ∀ p ∈ compactBox a b C₀, ∀ q ∈ compactBox a b C₀,
      ‖fderiv ℝ (uncurry3 (lam i)) p - fderiv ℝ (uncurry3 (lam i)) q‖ ≤ L_der * ‖p - q‖)
    (hfh_lip : ∀ p ∈ compactBox a b C₀, ∀ q ∈ compactBox a b C₀,
      ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p -
        fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) q‖ ≤ L_der * ‖p - q‖)
    (hr : r ∈ domainD a b Λ T) (hr' : r' ∈ domainD a b Λ T)
    (huP_r : ‖uP r‖ ≤ C₀ + 1) (huP_r' : ‖uP r'‖ ≤ C₀ + 1)
    (huP_lip : ‖uP r - uP r'‖ ≤ constC5 n C₁ C₂ T * ‖r - r'‖)
    (hrr' : ‖r - r'‖ ≤ constC6 n Λ C₁ C₂ C₃ T * δ₂)
    (huxP_r : ‖uxP r‖ ≤ majorantYBar n C₁ C₂ T) (huxP_r' : ‖uxP r'‖ ≤ majorantYBar n C₁ C₂ T)
    (hv_r : |v r i| ≤ majorantYBar n C₁ C₂ T)
    (huxP_diff : ‖uxP r - uxP r'‖ ≤ ((Nat.floor (constC6 n Λ C₁ C₂ C₃ T) : ℝ) + 1) * ε) :
    let Y := majorantYBar n C₁ C₂ T
    let C₅ := constC5 n C₁ C₂ T
    let C₆ := constC6 n Λ C₁ C₂ C₃ T
    let C₉ := L_der * (1 + C₅) * C₆ * (1 + (n : ℝ) * Y) ^ 2
    let C₁₀ := C₂ * (n : ℝ) * (1 + Y) * ((Nat.floor C₆ : ℝ) + 1)
    |uxCharRhs lam h uP uxP v i r - uxCharRhs lam h uP uxP v i r'| ≤
      C₉ * δ₂ + C₁₀ * ε + constC11 n C₁ C₂ T * |v r i - v r' i| := by
  intro Y C₅ C₆ C₉ C₁₀
  have hY0 : 0 ≤ Y := majorantYBar_nonneg hn hC₁ hC₂ hT0 hT_lt
  have hC5_pos : 0 < C₅ := constC5_pos hn hC₁ hC₂ hT0 hT_lt
  have hC6_pos : 0 < C₆ := lt_of_lt_of_le zero_lt_one (one_le_constC6 hn hΛ hC₁ hC₂ hC₃ hT0 hT_lt)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hY_le_nY : Y ≤ (n : ℝ) * Y := by nlinarith
  have hbox_r : (r.1, r.2, uP r) ∈ compactBox a b C₀ := by
    rw [mem_compactBox_iff]
    exact ⟨fst_mem_Icc_of_mem_domainD hΛ hr,
      ⟨(mem_domainD_iff.mp hr).1.1, (mem_domainD_iff.mp hr).1.2.trans hT1⟩, huP_r⟩
  have hbox_r' : (r'.1, r'.2, uP r') ∈ compactBox a b C₀ := by
    rw [mem_compactBox_iff]
    exact ⟨fst_mem_Icc_of_mem_domainD hΛ hr',
      ⟨(mem_domainD_iff.mp hr').1.1, (mem_domainD_iff.mp hr').1.2.trans hT1⟩, huP_r'⟩
  have h3d : ‖(r.1, r.2, uP r) - (r'.1, r'.2, uP r')‖ ≤ (1 + C₅) * C₆ * δ₂ := by
    have h1 : |r.1 - r'.1| ≤ C₆ * δ₂ := (le_max_left |r.1 - r'.1| |r.2 - r'.2|).trans hrr'
    have h2 : |r.2 - r'.2| ≤ C₆ * δ₂ := (le_max_right |r.1 - r'.1| |r.2 - r'.2|).trans hrr'
    have h3 : ‖uP r - uP r'‖ ≤ C₅ * (C₆ * δ₂) :=
      huP_lip.trans (mul_le_mul_of_nonneg_left hrr' hC5_pos.le)
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have hC6δ : 0 ≤ C₆ * δ₂ := by positivity
    exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
  let D : ℝ := L_der * ((1 + C₅) * C₆ * δ₂)
  have hD0 : 0 ≤ D := by positivity
  have h_dhx : |partialX (fun y s u ↦ h y s u i) r.1 r.2 (uP r) -
      partialX (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')| ≤ D :=
    (abs_partialX_sub_le hh1 (r.1, r.2, uP r) (r'.1, r'.2, uP r')).trans
      ((hfh_lip _ hbox_r _ hbox_r').trans (mul_le_mul_of_nonneg_left h3d hL))
  have h_dhu : ‖partialU (fun y s u ↦ h y s u i) r.1 r.2 (uP r) -
      partialU (fun y s u ↦ h y s u i) r'.1 r'.2 (uP r')‖ ≤ D :=
    (norm_partialU_sub_le hh1 (r.1, r.2, uP r) (r'.1, r'.2, uP r')).trans
      ((hfh_lip _ hbox_r _ hbox_r').trans (mul_le_mul_of_nonneg_left h3d hL))
  have h_dlx : |partialX (lam i) r.1 r.2 (uP r) - partialX (lam i) r'.1 r'.2 (uP r')| ≤ D :=
    (abs_partialX_sub_le hlam1 (r.1, r.2, uP r) (r'.1, r'.2, uP r')).trans
      ((hflam_lip _ hbox_r _ hbox_r').trans (mul_le_mul_of_nonneg_left h3d hL))
  have h_dlu : ‖partialU (lam i) r.1 r.2 (uP r) - partialU (lam i) r'.1 r'.2 (uP r')‖ ≤ D :=
    (norm_partialU_sub_le hlam1 (r.1, r.2, uP r) (r'.1, r'.2, uP r')).trans
      ((hflam_lip _ hbox_r _ hbox_r').trans (mul_le_mul_of_nonneg_left h3d hL))
  have hhu_r' : ‖partialU (fun x t u ↦ h x t u i) r'.1 r'.2 (uP r')‖ ≤ C₂ := by
    linarith [hC2_r'.1, abs_nonneg (partialX (lam i) r'.1 r'.2 (uP r'))]
  have hlx_r' : |partialX (lam i) r'.1 r'.2 (uP r')| ≤ C₂ := by
    linarith [hC2_r'.1, norm_nonneg (partialU (fun x t u ↦ h x t u i) r'.1 r'.2 (uP r'))]
  have hlu_r' : ‖partialU (lam i) r'.1 r'.2 (uP r')‖ ≤ C₂ := hC2_r'.2
  let hx := fun p : ℝ × ℝ ↦ partialX (fun y s u ↦ h y s u i) p.1 p.2 (uP p)
  let hu := fun p : ℝ × ℝ ↦ partialU (fun y s u ↦ h y s u i) p.1 p.2 (uP p)
  let lx := fun p : ℝ × ℝ ↦ partialX (lam i) p.1 p.2 (uP p)
  let lu := fun p : ℝ × ℝ ↦ partialU (lam i) p.1 p.2 (uP p)
  let J₁ := hx r - hx r'
  let J₂ := dotVec (hu r - hu r') (uxP r)
  let J₃ := dotVec (hu r') (uxP r - uxP r')
  let J₄ := -(lx r - lx r') * v r i
  let J₅ := -lx r' * (v r i - v r' i)
  let J₆ := -dotVec (lu r - lu r') (uxP r) * v r i
  let J₇ := -dotVec (lu r') (uxP r - uxP r') * v r i
  let J₈ := -dotVec (lu r') (uxP r') * (v r i - v r' i)
  have hJ1 : |J₁| ≤ D := h_dhx
  have hJ2 : |J₂| ≤ D * ((n : ℝ) * Y) :=
    (abs_dotVec_le _ _).trans (mul_le_mul h_dhu (mul_le_mul_of_nonneg_left huxP_r (by positivity))
      (by positivity) hD0)
  have hJ4 : |J₄| ≤ D * ((n : ℝ) * Y) := by
    dsimp only [J₄]
    rw [abs_mul, abs_neg]
    exact mul_le_mul h_dlx (hv_r.trans hY_le_nY) (abs_nonneg _) hD0
  have hJ6 : |J₆| ≤ D * ((n : ℝ) * Y) ^ 2 := by
    dsimp only [J₆]; rw [abs_mul, abs_neg]
    have hdot : |dotVec (lu r - lu r') (uxP r)| ≤ D * ((n : ℝ) * Y) :=
      (abs_dotVec_le _ _).trans (mul_le_mul h_dlu
        (mul_le_mul_of_nonneg_left huxP_r (by positivity)) (by positivity) hD0)
    have hmul := mul_le_mul hdot (hv_r.trans hY_le_nY) (abs_nonneg _) (by positivity)
    linarith [show D * ((n : ℝ) * Y) * ((n : ℝ) * Y) = D * ((n : ℝ) * Y) ^ 2 by ring]
  have hJ1246 : |J₁| + |J₂| + |J₄| + |J₆| ≤ C₉ * δ₂ := by
    have heq : D + D * ((n : ℝ) * Y) + D * ((n : ℝ) * Y) + D * ((n : ℝ) * Y) ^ 2 = C₉ * δ₂ := by
      dsimp only [D, C₉]; ring
    linarith
  have hJ3 : |J₃| ≤ C₂ * ((n : ℝ) * (((Nat.floor C₆ : ℝ) + 1) * ε)) :=
    (abs_dotVec_le _ _).trans (mul_le_mul hhu_r'
      (mul_le_mul_of_nonneg_left huxP_diff (by positivity)) (by positivity) hC₂.le)
  have hJ7 : |J₇| ≤ C₂ * ((n : ℝ) * (((Nat.floor C₆ : ℝ) + 1) * ε)) * Y := by
    dsimp only [J₇]; rw [abs_mul, abs_neg]
    have hdot : |dotVec (lu r') (uxP r - uxP r')| ≤
        C₂ * ((n : ℝ) * (((Nat.floor C₆ : ℝ) + 1) * ε)) :=
      (abs_dotVec_le _ _).trans (mul_le_mul hlu_r'
        (mul_le_mul_of_nonneg_left huxP_diff (by positivity)) (by positivity) hC₂.le)
    exact mul_le_mul hdot hv_r (abs_nonneg _) (by positivity)
  have hJ37 : |J₃| + |J₇| ≤ C₁₀ * ε := by
    have heq : C₂ * ((n : ℝ) * (((Nat.floor C₆ : ℝ) + 1) * ε)) +
        C₂ * ((n : ℝ) * (((Nat.floor C₆ : ℝ) + 1) * ε)) * Y = C₁₀ * ε := by
      dsimp only [C₁₀]; ring
    linarith
  have hJ5 : |J₅| ≤ C₂ * |v r i - v r' i| := by
    dsimp only [J₅]; rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hlx_r' (abs_nonneg _)
  have hJ8 : |J₈| ≤ C₂ * ((n : ℝ) * Y) * |v r i - v r' i| := by
    dsimp only [J₈]; rw [abs_mul, abs_neg]
    have hdot : |dotVec (lu r') (uxP r')| ≤ C₂ * ((n : ℝ) * Y) :=
      (abs_dotVec_le _ _).trans (mul_le_mul hlu_r'
        (mul_le_mul_of_nonneg_left huxP_r' (by positivity)) (by positivity) hC₂.le)
    exact mul_le_mul_of_nonneg_right hdot (abs_nonneg _)
  have hJ58 : |J₅| + |J₈| ≤ constC11 n C₁ C₂ T * |v r i - v r' i| := by
    rw [constC11_def]
    linarith [show C₂ * |v r i - v r' i| + C₂ * ((n : ℝ) * Y) * |v r i - v r' i| =
      C₂ * (1 + (n : ℝ) * Y) * |v r i - v r' i| by ring]
  rw [uxCharRhs_sub_eq_sum_J lam h uP uxP v i r r']
  have htri : |J₁ + J₂ + J₃ + J₄ + J₅ + J₆ + J₇ + J₈| ≤
      |J₁| + |J₂| + |J₃| + |J₄| + |J₅| + |J₆| + |J₇| + |J₈| := by
    linarith [abs_add_le (J₁ + J₂ + J₃ + J₄ + J₅ + J₆ + J₇) J₈,
      abs_add_le (J₁ + J₂ + J₃ + J₄ + J₅ + J₆) J₇, abs_add_le (J₁ + J₂ + J₃ + J₄ + J₅) J₆,
      abs_add_le (J₁ + J₂ + J₃ + J₄) J₅, abs_add_le (J₁ + J₂ + J₃) J₄,
      abs_add_le (J₁ + J₂) J₃, abs_add_le J₁ J₂]
  linarith

/-- Characteristic ODE for the rescaled difference $w^{\nu+1}_i(\tau) =
v^{\nu+1}_i(P(\tau)) - v^{\nu+1}_i(P'(\tau))$ (`main.tex` Eq. `\label{w_eq}`):
$\frac{d}{d\tau} w^{\nu+1}_i(\tau) = I_1(\tau) + I_2(\tau)$ on $[0, t]$. -/
private theorem hasDerivWithinAt_ux_diff_along_rescaled_char {n : ℕ} {a b Λ T : ℝ}
    (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {uBar : ℝ → (Fin n → ℝ)}
    {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n}
    (hlam1 : ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn uxP (domainD a b Λ T))
    (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1)
    (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2 (uP p)| ≤ Λ)
    {x t x' t' τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hq : (x', t') ∈ domainD a b Λ T)
    (ht : 0 < t) (ht'0 : 0 ≤ t') (hτ : τ ∈ Icc 0 t) :
    let v := semilinearUx a b Λ T lam h uBar uP uxP
    let P := fun s ↦ (charCurve a b Λ T lam uP uxP i x t s, s)
    let P' := fun s ↦ (charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' s),
      rescaledTime t t' s)
    HasDerivWithinAt (fun s ↦ v (P s) i - v (P' s) i)
      ((uxCharRhs lam h uP uxP v i (P τ) - uxCharRhs lam h uP uxP v i (P' τ)) +
        ((t - t') / t) * uxCharRhs lam h uP uxP v i (P' τ)) (Icc 0 t) τ := by
  intro v P P'
  have hd1 : HasDerivWithinAt (fun s ↦ v (P s) i) (uxCharRhs lam h uP uxP v i (P τ))
      (Icc 0 t) τ :=
    hasDerivWithinAt_semilinearUx_along_charCurve hΛ hΛT hlam1 hh1 huP huxP hux_d hlam_b hp hτ
  have hd_rsc : HasDerivWithinAt (rescaledTime t t') (t' / t) (Icc 0 t) τ := by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ (t' / t) * s) ((t' / t) * 1) (Icc 0 t) τ :=
      ((hasDerivAt_id τ).const_mul (t' / t)).hasDerivWithinAt
    refine (h1.congr (fun s _ ↦ (rescaledTime_def t t' s).symm)
      (rescaledTime_def t t' τ).symm).congr_deriv ?_
    ring
  have hmaps : MapsTo (rescaledTime t t') (Icc 0 t) (Icc 0 t') :=
    fun s hs ↦ rescaledTime_mem_Icc ht ht'0 hs
  have hd2_raw := hasDerivWithinAt_semilinearUx_along_charCurve (uBar := uBar) hΛ hΛT hlam1 hh1
    huP huxP hux_d hlam_b hq (hmaps hτ)
  have hd2 : HasDerivWithinAt (fun s ↦ v (P' s) i)
      ((t' / t) * uxCharRhs lam h uP uxP v i (P' τ)) (Icc 0 t) τ := by
    have hcomp := hd2_raw.comp τ hd_rsc hmaps
    refine hcomp.congr_deriv ?_
    rw [uxCharRhs_def]
    ring
  refine (hd1.sub hd2).congr_deriv ?_
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [ht_ne]
  ring

/-- Short-time equicontinuity horizon $T_{\mathrm{equi}} > 0$ depending only on
$n, \Lambda, C_1, C_2, C_3$ (`main.tex` lines 300, 312, 396). -/
noncomputable def equiHorizon (n : ℕ) (Λ C₁ C₂ C₃ : ℝ) : ℝ :=
  let T_ref := min 1 (majorantBlowUpTime n C₁ C₂ / 2)
  let Y_ref := majorantYBar n C₁ C₂ T_ref
  let C₆_ref := constC6 n Λ C₁ C₂ C₃ T_ref
  let C₁₀_ref := C₂ * (n : ℝ) * (1 + Y_ref) * ((Nat.floor C₆_ref : ℝ) + 1)
  let C₁₁_ref := constC11 n C₁ C₂ T_ref
  min T_ref (min (1 / (4 * (C₁₁_ref + 1))) (1 / (8 * (C₁₀_ref + 1))))

/-- Defining equality for `equiHorizon`. -/
theorem equiHorizon_def (n : ℕ) (Λ C₁ C₂ C₃ : ℝ) :
    equiHorizon n Λ C₁ C₂ C₃ =
      let T_ref := min 1 (majorantBlowUpTime n C₁ C₂ / 2)
      let Y_ref := majorantYBar n C₁ C₂ T_ref
      let C₆_ref := constC6 n Λ C₁ C₂ C₃ T_ref
      let C₁₀_ref := C₂ * (n : ℝ) * (1 + Y_ref) * ((Nat.floor C₆_ref : ℝ) + 1)
      let C₁₁_ref := constC11 n C₁ C₂ T_ref
      min T_ref (min (1 / (4 * (C₁₁_ref + 1))) (1 / (8 * (C₁₀_ref + 1)))) := by rfl

/-- Positivity of `equiHorizon` for $n \ge 1$, $C_1 \ge 0$, $C_2 > 0$. -/
theorem equiHorizon_pos {n : ℕ} (hn : 0 < n) (Λ : ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (C₃ : ℝ) :
    0 < equiHorizon n Λ C₁ C₂ C₃ := by
  rw [equiHorizon_def]
  have hTmax : 0 < majorantBlowUpTime n C₁ C₂ := majorantBlowUpTime_pos hn hC₁ hC₂
  let T_ref : ℝ := min 1 (majorantBlowUpTime n C₁ C₂ / 2)
  have hTref_pos : 0 < T_ref := lt_min zero_lt_one (by linarith)
  have hTref_lt : T_ref < majorantBlowUpTime n C₁ C₂ :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hYref : 0 ≤ majorantYBar n C₁ C₂ T_ref :=
    majorantYBar_nonneg hn hC₁ hC₂ hTref_pos.le hTref_lt
  have hC11 : 0 ≤ constC11 n C₁ C₂ T_ref := by
    rw [constC11_def]
    positivity
  have hC10 : 0 ≤ C₂ * (n : ℝ) * (1 + majorantYBar n C₁ C₂ T_ref) *
      ((Nat.floor (constC6 n Λ C₁ C₂ C₃ T_ref) : ℝ) + 1) := by positivity
  refine lt_min hTref_pos (lt_min ?_ ?_) <;> positivity

/-- Short-time smallness bounds implied by $T \le \mathrm{equiHorizon}\; n\; \Lambda\; C_1\; C_2\;
C_3$: $C_{11}(T) T \le 1/4$ and $T C_{10}(T) \le 1/8$. -/
private theorem equiHorizon_smallness {n : ℕ} {Λ C₁ C₂ C₃ T : ℝ} (hn : 0 < n) (hΛ : 0 ≤ Λ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hT0 : 0 ≤ T)
    (hT_eq : T ≤ equiHorizon n Λ C₁ C₂ C₃) :
    let Y := majorantYBar n C₁ C₂ T
    let C₆ := constC6 n Λ C₁ C₂ C₃ T
    let C₁₀ := C₂ * (n : ℝ) * (1 + Y) * ((Nat.floor C₆ : ℝ) + 1)
    constC11 n C₁ C₂ T * T ≤ 1 / 4 ∧ T * C₁₀ ≤ 1 / 8 := by
  intro Y C₆ C₁₀
  rw [equiHorizon_def] at hT_eq
  let T_ref : ℝ := min 1 (majorantBlowUpTime n C₁ C₂ / 2)
  have hTmax : 0 < majorantBlowUpTime n C₁ C₂ := majorantBlowUpTime_pos hn hC₁ hC₂
  have hTref_lt : T_ref < majorantBlowUpTime n C₁ C₂ :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hT_le_ref : T ≤ T_ref := hT_eq.trans (min_le_left _ _)
  have hT_le_11 : T ≤ 1 / (4 * (constC11 n C₁ C₂ T_ref + 1)) :=
    hT_eq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_le_10 : T ≤ 1 / (8 * (C₂ * (n : ℝ) * (1 + majorantYBar n C₁ C₂ T_ref) *
      ((Nat.floor (constC6 n Λ C₁ C₂ C₃ T_ref) : ℝ) + 1) + 1)) :=
    hT_eq.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hY0 : 0 ≤ Y := majorantYBar_nonneg hn hC₁ hC₂ hT0 (lt_of_le_of_lt hT_le_ref hTref_lt)
  have hY_le : Y ≤ majorantYBar n C₁ C₂ T_ref :=
    majorantYBar_mono hn hC₁ hC₂ hT_le_ref hTref_lt
  have hC6_le : C₆ ≤ constC6 n Λ C₁ C₂ C₃ T_ref :=
    constC6_mono hn hΛ hC₁ hC₂ hC₃ hT0 hT_le_ref hTref_lt
  have hfl_le : (Nat.floor C₆ : ℝ) + 1 ≤ (Nat.floor (constC6 n Λ C₁ C₂ C₃ T_ref) : ℝ) + 1 := by
    have hnat : Nat.floor C₆ ≤ Nat.floor (constC6 n Λ C₁ C₂ C₃ T_ref) := Nat.floor_mono hC6_le
    exact_mod_cast Nat.add_le_add_right hnat 1
  have hYref0 : 0 ≤ majorantYBar n C₁ C₂ T_ref := hY0.trans hY_le
  have hC11_le : constC11 n C₁ C₂ T ≤ constC11 n C₁ C₂ T_ref := by
    rw [constC11_def, constC11_def]
    dsimp only [Y] at hY_le
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC₂.le
  have hC11_ref_nn : 0 ≤ constC11 n C₁ C₂ T_ref := by
    rw [constC11_def]
    positivity
  let C₁₀_ref : ℝ := C₂ * (n : ℝ) * (1 + majorantYBar n C₁ C₂ T_ref) *
    ((Nat.floor (constC6 n Λ C₁ C₂ C₃ T_ref) : ℝ) + 1)
  have hC10_le : C₁₀ ≤ C₁₀_ref := by
    dsimp only [C₁₀, C₁₀_ref]
    have h1 : C₂ * (n : ℝ) * (1 + Y) ≤ C₂ * (n : ℝ) * (1 + majorantYBar n C₁ C₂ T_ref) := by
      have : 0 ≤ C₂ * (n : ℝ) := by positivity
      nlinarith
    exact mul_le_mul h1 hfl_le (by positivity) (by positivity)
  have hC10_ref_nn : 0 ≤ C₁₀_ref := by
    dsimp only [C₁₀_ref]
    positivity
  refine ⟨?_, ?_⟩
  · have hpos : 0 < constC11 n C₁ C₂ T_ref + 1 := by linarith
    have h1 : constC11 n C₁ C₂ T * T ≤ (constC11 n C₁ C₂ T_ref + 1) *
        (1 / (4 * (constC11 n C₁ C₂ T_ref + 1))) :=
      mul_le_mul (by linarith) hT_le_11 hT0 hpos.le
    refine h1.trans_eq ?_
    field_simp [hpos.ne']
  · have hpos : 0 < C₁₀_ref + 1 := by linarith
    have h1 : T * C₁₀ ≤ (1 / (8 * (C₁₀_ref + 1))) * (C₁₀_ref + 1) :=
      mul_le_mul hT_le_10 (by linarith) (by positivity) (by positivity)
    refine h1.trans_eq ?_
    field_simp [hpos.ne']

/-- Single inductive step $\nu \mapsto \nu + 1$ of Step 4 (`main.tex` lines 320–397):
under the induction hypothesis $\|u^{(\nu)}_x(p) - u^{(\nu)}_x(q)\| \le \varepsilon_0$ whenever
$\|p - q\| \le \delta_2$, the same modulus holds for $u^{(\nu+1)}_x$. -/
private theorem step4_inductive_step {n : ℕ} {a b Λ T C₁ C₂ C₃ L_der ε₀ δ₃ δ₂ : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hL : 0 ≤ L_der) (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    (hT_eq : T ≤ equiHorizon n Λ C₁ C₂ C₃) (hε₀ : 0 < ε₀) (hδ₂ : 0 < δ₂)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {uBar : ℝ → (Fin n → ℝ)}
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
    (hlam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |lam i p.1 p.2.1 p.2.2 - lam i q.1 q.2.1 q.2.2| ≤ C₃ * ‖p - q‖)
    (hflam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      ‖fderiv ℝ (uncurry3 (lam i)) p - fderiv ℝ (uncurry3 (lam i)) q‖ ≤ L_der * ‖p - q‖)
    (hfh_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p -
        fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) q‖ ≤ L_der * ‖p - q‖)
    (huBar_unif : ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, |y₁ - y₂| ≤ δ₃ →
      ∀ i : Fin n, |deriv (fun z ↦ uBar z i) y₁ - deriv (fun z ↦ uBar z i) y₂| ≤ ε₀ / 2)
    (hδ₂_1 : constC6 n Λ C₁ C₂ C₃ T * δ₂ ≤ δ₃)
    (hδ₂_2 : (constC7 n C₁ C₂ T + L_der * (1 + constC5 n C₁ C₂ T) *
      constC6 n Λ C₁ C₂ C₃ T * (1 + (n : ℝ) * majorantYBar n C₁ C₂ T) ^ 2 + 1) * δ₂ ≤ ε₀ / 8)
    (ν : ℕ)
    (ih : ∀ p ∈ domainD a b Λ T, ∀ q ∈ domainD a b Λ T, ‖p - q‖ ≤ δ₂ →
      ‖picardUx a b Λ T lam h uBar ν p - picardUx a b Λ T lam h uBar ν q‖ ≤ ε₀) :
    ∀ p ∈ domainD a b Λ T, ∀ q ∈ domainD a b Λ T, ‖p - q‖ ≤ δ₂ →
      ‖picardUx a b Λ T lam h uBar (ν + 1) p - picardUx a b Λ T lam h uBar (ν + 1) q‖ ≤ ε₀ := by
  let uP := picardU a b Λ T lam h uBar ν
  let uxP := picardUx a b Λ T lam h uBar ν
  let v := picardUx a b Λ T lam h uBar (ν + 1)
  have hv_eq : v = semilinearUx a b Λ T lam h uBar uP uxP :=
    picardUx_def a b Λ T lam h uBar (ν + 1)
  rcases step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1
    hC2 ν with ⟨huP_c1, huxP_c, _, _, hpsP, huP_b, hdbP, _⟩
  rcases step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1
    hC2 (ν + 1) with ⟨_, hv_c, _, _, _, _, hdbV, _⟩
  have huP_c : ContinuousOn uP (domainD a b Λ T) := huP_c1.continuousOn
  have huxP_d : ∀ r ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ uP (y, r.2) j) (uxP r j) (sliceX a b Λ r.2) r.1 :=
    fun r hr j ↦ (hpsP r hr j).1
  have hbox_uP : ∀ r ∈ domainD a b Λ T, (r.1, r.2, uP r) ∈ compactBox a b (constC0 a b uBar) :=
    fun r hr ↦ by
      rw [mem_compactBox_iff]
      exact ⟨fst_mem_Icc_of_mem_domainD hΛ.le hr,
        ⟨(mem_domainD_iff.mp hr).1.1, (mem_domainD_iff.mp hr).1.2.trans hT1⟩, huP_b r hr⟩
  have hlam_b : ∀ i : Fin n, ∀ r ∈ domainD a b Λ T, |lam i r.1 r.2 (uP r)| ≤ Λ :=
    fun i r hr ↦ hlb _ (hbox_uP r hr) i
  let Y := majorantYBar n C₁ C₂ T
  let C₅ := constC5 n C₁ C₂ T
  let C₆ := constC6 n Λ C₁ C₂ C₃ T
  let C₇ := constC7 n C₁ C₂ T
  let C₉ := L_der * (1 + C₅) * C₆ * (1 + (n : ℝ) * Y) ^ 2
  let C₁₀ := C₂ * (n : ℝ) * (1 + Y) * ((Nat.floor C₆ : ℝ) + 1)
  let C₁₁ := constC11 n C₁ C₂ T
  have hY0 : 0 ≤ Y := majorantYBar_nonneg hn hC₁ hC₂ hT0.le hT_lt
  have hC5_pos : 0 < C₅ := constC5_pos hn hC₁ hC₂ hT0.le hT_lt
  have hC6_ge1 : 1 ≤ C₆ := one_le_constC6 hn hΛ.le hC₁ hC₂ hC₃ hT0.le hT_lt
  have hC9_nn : 0 ≤ C₉ := by
    have : 0 ≤ C₆ := by linarith
    positivity
  have hC11_nn : 0 ≤ C₁₁ := by
    dsimp only [C₁₁]
    rw [constC11_def]
    positivity
  rcases equiHorizon_smallness hn hΛ.le hC₁ hC₂ hC₃ hT0.le hT_eq with ⟨hC11T, hTC10⟩
  have hordered : ∀ {x t x' t' : ℝ}, (x, t) ∈ domainD a b Λ T → (x', t') ∈ domainD a b Λ T →
      t' ≤ t → ‖(x, t) - (x', t')‖ ≤ δ₂ → ‖v (x, t) - v (x', t')‖ ≤ ε₀ := by
    intro x t x' t' hp hq ht't hpq
    have ht_mem := (mem_domainD_iff.mp hp).1
    have ht'_mem := (mem_domainD_iff.mp hq).1
    rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
    · have ht0' : t = 0 := ht0.symm
      have ht'0' : t' = 0 := le_antisymm (ht't.trans ht0'.le) ht'_mem.1
      subst ht0'; subst ht'0'
      refine pi_norm_le_iff_of_nonneg hε₀.le |>.mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, hv_eq, semilinearUx_zero hT0.le,
        semilinearUx_zero hT0.le]
      have hx_ab := fst_mem_Icc_of_mem_domainD hΛ.le hp
      have hx'_ab := fst_mem_Icc_of_mem_domainD hΛ.le hq
      have hxx' : |x - x'| ≤ δ₃ := by
        have h1 : |x - x'| ≤ δ₂ := (le_max_left |x - x'| |(0 : ℝ) - 0|).trans hpq
        nlinarith [hC6_ge1, hδ₂_1]
      exact (huBar_unif x hx_ab x' hx'_ab hxx' i).trans (by linarith)
    · refine pi_norm_le_iff_of_nonneg hε₀.le |>.mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      let P : ℝ → ℝ × ℝ := fun s ↦ (charCurve a b Λ T lam uP uxP i x t s, s)
      let P' : ℝ → ℝ × ℝ := fun s ↦
        (charCurve a b Λ T lam uP uxP i x' t' (rescaledTime t t' s), rescaledTime t t' s)
      let w : ℝ → ℝ := fun s ↦ v (P s) i - v (P' s) i
      let I₁ : ℝ → ℝ := fun s ↦
        uxCharRhs lam h uP uxP v i (P s) - uxCharRhs lam h uP uxP v i (P' s)
      let I₂ : ℝ → ℝ := fun s ↦ ((t - t') / t) * uxCharRhs lam h uP uxP v i (P' s)
      have hPm : MapsTo P (Icc 0 t) (domainD a b Λ T) := fun s hs ↦
        charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d (hlam_b i) hp hs
      have hP'm : MapsTo P' (Icc 0 t) (domainD a b Λ T) := fun s hs ↦
        charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d (hlam_b i) hq
          (rescaledTime_mem_Icc ht_pos ht'_mem.1 hs)
      have hPc : ContinuousOn P (Icc 0 t) := by
        have h1 : ContinuousOn (charCurve a b Λ T lam uP uxP i x t) (Icc 0 t) := fun s hs ↦
          (hasDerivAt_charCurve_time hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d (hlam_b i) hp
            hs).continuousWithinAt
        exact h1.prodMk continuousOn_id
      have hP'c : ContinuousOn P' (Icc 0 t) := by
        have hrsc_c : ContinuousOn (rescaledTime t t') (Icc 0 t) :=
          (continuous_const.mul continuous_id).continuousOn
        have hmaps : MapsTo (rescaledTime t t') (Icc 0 t) (Icc 0 t') :=
          fun s hs ↦ rescaledTime_mem_Icc ht_pos ht'_mem.1 hs
        have hγ'c : ContinuousOn (charCurve a b Λ T lam uP uxP i x' t') (Icc 0 t') := fun s hs ↦
          (hasDerivAt_charCurve_time hΛ.le hΛT.le (hlam1 i) huP_c huxP_c huxP_d (hlam_b i) hq
            hs).continuousWithinAt
        exact (hγ'c.comp hrsc_c hmaps).prodMk hrsc_c
      have hwc : ContinuousOn w (Icc 0 t) :=
        (((continuous_apply i).comp_continuousOn hv_c).comp hPc hPm).sub
          (((continuous_apply i).comp_continuousOn hv_c).comp hP'c hP'm)
      have hrhs_c : ContinuousOn (uxCharRhs lam h uP uxP v i) (domainD a b Λ T) := by
        have hemb : ContinuousOn (fun r : ℝ × ℝ ↦ (r.1, r.2, uP r)) (domainD a b Λ T) :=
          continuousOn_fst.prodMk (continuousOn_snd.prodMk huP_c)
        have h1 : ContinuousOn (fun r : ℝ × ℝ ↦
            partialX (fun y s u ↦ h y s u i) r.1 r.2 (uP r)) (domainD a b Λ T) :=
          (continuous_partialX (hh1 i)).comp_continuousOn hemb
        have h2 : ContinuousOn (fun r : ℝ × ℝ ↦
            dotVec (partialU (fun y s u ↦ h y s u i) r.1 r.2 (uP r)) (uxP r)) (domainD a b Λ T) :=
          continuous_dotVec.comp_continuousOn
            (((continuous_partialU (hh1 i)).comp_continuousOn hemb).prodMk huxP_c)
        have h3 : ContinuousOn (fun r : ℝ × ℝ ↦ partialX (lam i) r.1 r.2 (uP r))
            (domainD a b Λ T) :=
          (continuous_partialX (hlam1 i)).comp_continuousOn hemb
        have h4 : ContinuousOn (fun r : ℝ × ℝ ↦
            dotVec (partialU (lam i) r.1 r.2 (uP r)) (uxP r)) (domainD a b Λ T) :=
          continuous_dotVec.comp_continuousOn
            (((continuous_partialU (hlam1 i)).comp_continuousOn hemb).prodMk huxP_c)
        have h5 : ContinuousOn (fun r : ℝ × ℝ ↦ v r i) (domainD a b Λ T) :=
          (continuous_apply i).comp_continuousOn hv_c
        exact ((h1.add h2).sub ((h3.add h4).mul h5)).congr
          fun r _ ↦ uxCharRhs_def lam h uP uxP v i r
      have hI12c : ContinuousOn (fun s ↦ I₁ s + I₂ s) (Icc 0 t) :=
        ((hrhs_c.comp hPc hPm).sub (hrhs_c.comp hP'c hP'm)).add
          (continuousOn_const.mul (hrhs_c.comp hP'c hP'm))
      have hw_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt w (I₁ s + I₂ s) (Icc 0 t) s := fun s hs ↦ by
        dsimp only [w, I₁, I₂, P, P']
        rw [hv_eq]
        exact hasDerivWithinAt_ux_diff_along_rescaled_char (uBar := uBar) hΛ.le hΛT.le
          (hlam1 i) (hh1 i) huP_c huxP_c huxP_d (hlam_b i) hp hq ht_pos ht'_mem.1 hs
      have hP_sep : ∀ s ∈ Icc 0 t, ‖P s - P' s‖ ≤ C₆ * δ₂ := fun s hs ↦ by
        have hsep := charCurve_rescaled_separation_le hn hab hΛ hC₁ hC₂ hC₃ hT0 hT1 hT_lt hΛT hTi
          hlam1 hh1 huB1 hlb huBC1 hC2 hlam_lip ν i hp hq ht_pos ht'_mem.1 hs
        exact hsep.trans (mul_le_mul_of_nonneg_left hpq (by linarith))
      have hw0 : |w 0| ≤ ε₀ / 2 := by
        have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht_pos.le⟩
        have hP0 : (P 0).1 ∈ Icc a b := fst_mem_Icc_of_mem_domainD hΛ.le (hPm h0_mem)
        have hP'0 : (P' 0).1 ∈ Icc a b := fst_mem_Icc_of_mem_domainD hΛ.le (hP'm h0_mem)
        have hdist0 : |(P 0).1 - (P' 0).1| ≤ δ₃ :=
          ((le_max_left _ _).trans (hP_sep 0 h0_mem)).trans hδ₂_1
        have hw0_eq : w 0 = deriv (fun z ↦ uBar z i) (P 0).1 -
            deriv (fun z ↦ uBar z i) (P' 0).1 := by
          dsimp only [w, P, P']
          rw [rescaledTime_zero, hv_eq, semilinearUx_zero hT0.le, semilinearUx_zero hT0.le]
        rw [hw0_eq]
        exact huBar_unif _ hP0 _ hP'0 hdist0 i
      have hdt : |t - t'| ≤ δ₂ := (le_max_right |x - x'| |t - t'|).trans hpq
      have hgron_hyp : ∀ τ ∈ Icc 0 t,
          |w τ| ≤ (3 / 4) * ε₀ + C₁₁ * ∫ s in (0 : ℝ)..τ, |w s| := by
        intro τ hτ
        have hsub : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc le_rfl hτ.2
        have hftc := sub_eq_integral_Icc ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ (hI12c.mono hsub)
          fun s hs ↦ (hw_deriv s (hsub hs)).mono hsub
        have hI_bound : ∀ s ∈ Icc 0 τ,
            |I₁ s + I₂ s| ≤ C₉ * δ₂ + C₁₀ * ε₀ + (|t - t'| / t) * C₇ + C₁₁ * |w s| := by
          intro s hs
          have hs_t : s ∈ Icc 0 t := hsub hs
          have hPs := hPm hs_t
          have hP's := hP'm hs_t
          have huxP_Ps : ‖uxP (P s)‖ ≤ Y := (hdbP _ hPs).1.trans
            (majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hPs).1.2 hT_lt)
          have huxP_P's : ‖uxP (P' s)‖ ≤ Y := (hdbP _ hP's).1.trans
            (majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hP's).1.2 hT_lt)
          have hv_Ps : |v (P s) i| ≤ Y := (abs_apply_le_norm_and_vecL1Norm _ i).1.trans
            ((hdbV _ hPs).1.trans
              (majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hPs).1.2 hT_lt))
          have hv_P's : |v (P' s) i| ≤ Y := (abs_apply_le_norm_and_vecL1Norm _ i).1.trans
            ((hdbV _ hP's).1.trans
              (majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hP's).1.2 hT_lt))
          have huxP_osc : ‖uxP (P s) - uxP (P' s)‖ ≤ ((Nat.floor C₆ : ℝ) + 1) * ε₀ :=
            oscillation_mul_le_of_convex (convex_domainD a b Λ T) hδ₂ ih hPs hP's (hP_sep s hs_t)
          have huP_lip_s : ‖uP (P s) - uP (P' s)‖ ≤ C₅ * ‖P s - P' s‖ :=
            norm_picardU_sub_le hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1
              hC2 ν hPs hP's
          rcases hC2 _ (hbox_uP _ hP's) i with ⟨h_hx', _, h_hu_lx', _, h_lu'⟩
          have hI1_le : |I₁ s| ≤ C₉ * δ₂ + C₁₀ * ε₀ + C₁₁ * |w s| :=
            step4_J_bounds hn hΛ.le hC₁ hC₂ hC₃ hL hT0.le hT1 hT_lt hδ₂.le hε₀.le (hlam1 i)
              (hh1 i) ⟨h_hu_lx', h_lu'⟩ (fun p₁ hp₁ p₂ hp₂ ↦ hflam_lip p₁ hp₁ p₂ hp₂ i)
              (fun p₁ hp₁ p₂ hp₂ ↦ hfh_lip p₁ hp₁ p₂ hp₂ i) hPs hP's (huP_b _ hPs) (huP_b _ hP's)
              huP_lip_s (hP_sep s hs_t) huxP_Ps huxP_P's hv_Ps huxP_osc
          have hI2_le : |I₂ s| ≤ (|t - t'| / t) * C₇ := by
            dsimp only [I₂]
            rw [abs_mul, abs_div, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left
              (abs_uxCharRhs_le hn hC₁ hC₂ hT0.le hT_lt h_hx' h_hu_lx' h_lu' huxP_P's hv_P's)
              (by positivity)
          exact (abs_add_le (I₁ s) (I₂ s)).trans (by linarith)
        have hint_rhs : IntervalIntegrable
            (fun s ↦ C₉ * δ₂ + C₁₀ * ε₀ + (|t - t'| / t) * C₇ + C₁₁ * |w s|) volume 0 τ :=
          intervalIntegrable_const.add
            ((hwc.abs.mono hsub).intervalIntegrable_of_Icc hτ.1 |>.const_mul C₁₁)
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le hτ.1
          (Filter.Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs]; exact hI_bound s ⟨hs.1.le, hs.2⟩) hint_rhs
        have hsplit : (∫ s in (0 : ℝ)..τ,
              (C₉ * δ₂ + C₁₀ * ε₀ + (|t - t'| / t) * C₇ + C₁₁ * |w s|)) =
            τ * (C₉ * δ₂ + C₁₀ * ε₀ + (|t - t'| / t) * C₇) + C₁₁ * ∫ s in (0 : ℝ)..τ, |w s| := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hwc.abs.mono hsub).intervalIntegrable_of_Icc hτ.1 |>.const_mul C₁₁),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul]
        have htri : |w τ| ≤ |w 0| + |w τ - w 0| := by
          simpa only [add_sub_cancel] using abs_add_le (w 0) (w τ - w 0)
        rw [hftc, ← Real.norm_eq_abs (∫ s in (0 : ℝ)..τ, (I₁ s + I₂ s))] at htri
        have hτ_le_T : τ ≤ T := hτ.2.trans ht_mem.2
        have hC7_nn : 0 ≤ C₇ := by
          dsimp only [C₇]
          rw [constC7_def]
          positivity
        have hC10_nn : 0 ≤ C₁₀ := by positivity
        have hterm_C9 : τ * (C₉ * δ₂) ≤ C₉ * δ₂ := by
          have h1 : τ ≤ 1 := hτ_le_T.trans hT1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (mul_nonneg hC9_nn hδ₂.le)
        have hterm_C10 : τ * (C₁₀ * ε₀) ≤ (1 / 8) * ε₀ := by
          have h1 : τ * C₁₀ ≤ 1 / 8 :=
            (mul_le_mul_of_nonneg_right hτ_le_T hC10_nn).trans hTC10
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hε₀.le
        have hterm_C7 : τ * ((|t - t'| / t) * C₇) ≤ C₇ * δ₂ := by
          have heq : τ * ((|t - t'| / t) * C₇) = (τ / t) * (C₇ * |t - t'|) := by ring
          rw [heq]
          have hdiv : τ / t ≤ 1 := (div_le_one ht_pos).mpr hτ.2
          have h1 : C₇ * |t - t'| ≤ C₇ * δ₂ := mul_le_mul_of_nonneg_left hdt hC7_nn
          calc (τ / t) * (C₇ * |t - t'|) ≤ 1 * (C₇ * |t - t'|) :=
                mul_le_mul_of_nonneg_right hdiv (mul_nonneg hC7_nn (abs_nonneg _))
            _ = C₇ * |t - t'| := one_mul _
            _ ≤ C₇ * δ₂ := h1
        have hterm_δ₂ : (C₇ + C₉) * δ₂ ≤ ε₀ / 8 :=
          (mul_le_mul_of_nonneg_right (by linarith : C₇ + C₉ ≤ C₇ + C₉ + 1) hδ₂.le).trans hδ₂_2
        have hsum_τ : τ * (C₉ * δ₂ + C₁₀ * ε₀ + (|t - t'| / t) * C₇) ≤
            (C₇ + C₉) * δ₂ + (1 / 8) * ε₀ := by
          have hexp : τ * (C₉ * δ₂ + C₁₀ * ε₀ + (|t - t'| / t) * C₇) =
              τ * (C₉ * δ₂) + τ * (C₁₀ * ε₀) + τ * ((|t - t'| / t) * C₇) := by ring
          linarith only [hexp, hterm_C9, hterm_C10, hterm_C7]
        linarith only [htri, hint_le, hsplit, hw0, hsum_τ, hterm_δ₂]
      have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hwc.abs hC11_nn hgron_hyp t
        ⟨ht_pos.le, le_rfl⟩
      have hwt_eq : w t = v (x, t) i - v (x', t') i := by
        dsimp only [w, P, P']
        rw [rescaledTime_self ht_pos.ne', charCurve_self a b Λ lam uP uxP i x ht_mem,
          charCurve_self a b Λ lam uP uxP i x' ht'_mem]
      rw [hwt_eq, sub_zero] at hgron
      have hexp_le : Real.exp (C₁₁ * t) ≤ 4 / 3 := by
        have harg : C₁₁ * t ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ht_mem.2 hC11_nn).trans hC11T
        exact (Real.exp_le_exp.mpr harg).trans exp_quarter_le
      calc |v (x, t) i - v (x', t') i|
        _ ≤ (3 / 4) * ε₀ * Real.exp (C₁₁ * t) := hgron
        _ ≤ (3 / 4) * ε₀ * (4 / 3) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = ε₀ := by ring
  intro p hp q hq hpq
  rcases le_total q.2 p.2 with hqp | hpq'
  · exact hordered hp hq hqp hpq
  · rw [norm_sub_rev] at hpq ⊢
    exact hordered hq hp hpq' hpq

/-- **Step 4 uniform equicontinuity of spatial derivatives** (`main.tex` lines 266–398):
for any short-time horizon $T \in (0, \mathrm{equiHorizon}\; n\; \Lambda\; C_1\; C_2\; C_3]$
satisfying the Step 2 conditions, the Picard spatial derivative family
$\{u^{(\nu)}_x\}_{\nu \in \mathbb{N}}$ is uniformly equicontinuous on $\mathcal{D}_{\Lambda, T}$. -/
theorem step4_equicontinuity_picardUx {n : ℕ} {a b Λ T C₁ C₂ C₃ L_der : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hL : 0 ≤ L_der) (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    (hT_eq : T ≤ equiHorizon n Λ C₁ C₂ C₃)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {uBar : ℝ → (Fin n → ℝ)}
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
    (hlam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |lam i p.1 p.2.1 p.2.2 - lam i q.1 q.2.1 q.2.2| ≤ C₃ * ‖p - q‖)
    (hflam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      ‖fderiv ℝ (uncurry3 (lam i)) p - fderiv ℝ (uncurry3 (lam i)) q‖ ≤ L_der * ‖p - q‖)
    (hfh_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p -
        fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) q‖ ≤ L_der * ‖p - q‖) :
    ∀ ε > 0, ∃ δ > 0, ∀ ν : ℕ, ∀ p ∈ domainD a b Λ T, ∀ q ∈ domainD a b Λ T,
      ‖p - q‖ < δ →
        ‖picardUx a b Λ T lam h uBar ν p - picardUx a b Λ T lam h uBar ν q‖ < ε := by
  intro ε hε
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  let uBar' : ℝ → (Fin n → ℝ) := fun x i ↦ deriv (fun y ↦ uBar y i) x
  have huBar'_cont : Continuous uBar' := by
    refine continuous_pi fun i ↦ ?_
    have heq : (fun x ↦ deriv (fun y ↦ uBar y i) x) = fun x ↦ fderiv ℝ uBar x 1 i := funext fun x ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt x
        (huB1.differentiable one_ne_zero x).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    exact (continuous_apply i).comp
      ((huB1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have huBar'_unif : UniformContinuousOn uBar' (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous huBar'_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huBar'_unif (ε₀ / 2) (half_pos hε₀) with
    ⟨δ₃_raw, hδ₃_raw_pos, hδ₃_raw⟩
  let δ₃ : ℝ := δ₃_raw / 2
  have hδ₃_pos : 0 < δ₃ := half_pos hδ₃_raw_pos
  have huBar_mod : ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, |y₁ - y₂| ≤ δ₃ →
      ∀ i : Fin n, |deriv (fun z ↦ uBar z i) y₁ - deriv (fun z ↦ uBar z i) y₂| ≤ ε₀ / 2 := by
    intro y₁ hy₁ y₂ hy₂ hdist i
    have hlt : dist y₁ y₂ < δ₃_raw := by
      rw [Real.dist_eq]
      dsimp only [δ₃] at hdist
      linarith
    have h1 := (hδ₃_raw y₁ hy₁ y₂ hy₂ hlt).le
    rw [dist_eq_norm] at h1
    exact (abs_apply_le_norm_and_vecL1Norm (uBar' y₁ - uBar' y₂) i).1.trans h1
  let C₆ : ℝ := constC6 n Λ C₁ C₂ C₃ T
  let K_δ : ℝ := constC7 n C₁ C₂ T + L_der * (1 + constC5 n C₁ C₂ T) * C₆ *
    (1 + (n : ℝ) * majorantYBar n C₁ C₂ T) ^ 2 + 1
  have hY0 : 0 ≤ majorantYBar n C₁ C₂ T := majorantYBar_nonneg hn hC₁ hC₂ hT0.le hT_lt
  have hC5_pos : 0 < constC5 n C₁ C₂ T := constC5_pos hn hC₁ hC₂ hT0.le hT_lt
  have hC6_ge1 : 1 ≤ C₆ := one_le_constC6 hn hΛ.le hC₁ hC₂ hC₃ hT0.le hT_lt
  have hC6_pos : 0 < C₆ := lt_of_lt_of_le zero_lt_one hC6_ge1
  have hC7_nn : 0 ≤ constC7 n C₁ C₂ T := by
    rw [constC7_def]
    positivity
  have hKδ_pos : 0 < K_δ := by
    dsimp only [K_δ]
    have : 0 ≤ L_der * (1 + constC5 n C₁ C₂ T) * C₆ *
        (1 + (n : ℝ) * majorantYBar n C₁ C₂ T) ^ 2 := by positivity
    linarith
  let δ₂ : ℝ := min (δ₃ / C₆) (ε₀ / (8 * K_δ))
  have hδ₂_pos : 0 < δ₂ := lt_min (div_pos hδ₃_pos hC6_pos) (by positivity)
  have hδ₂_1 : C₆ * δ₂ ≤ δ₃ := by
    have hle : δ₂ ≤ δ₃ / C₆ := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle hC6_pos.le
    simpa only [mul_div_cancel₀ δ₃ hC6_pos.ne'] using hmul
  have hδ₂_2 : K_δ * δ₂ ≤ ε₀ / 8 := by
    have hle : δ₂ ≤ ε₀ / (8 * K_δ) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hKδ_pos.le
    refine hmul.trans_eq ?_
    field_simp [hKδ_pos.ne']
  have hind : ∀ ν : ℕ, ∀ p ∈ domainD a b Λ T, ∀ q ∈ domainD a b Λ T, ‖p - q‖ ≤ δ₂ →
      ‖picardUx a b Λ T lam h uBar ν p - picardUx a b Λ T lam h uBar ν q‖ ≤ ε₀ := by
    intro ν
    induction ν with
    | zero =>
      intro p hp q hq hpq
      rw [picardUx_def]
      refine pi_norm_le_iff_of_nonneg hε₀.le |>.mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hp1 : p.1 ∈ Icc a b := fst_mem_Icc_of_mem_domainD hΛ.le hp
      have hq1 : q.1 ∈ Icc a b := fst_mem_Icc_of_mem_domainD hΛ.le hq
      have hdist : |p.1 - q.1| ≤ δ₃ := by
        have h1 : |p.1 - q.1| ≤ δ₂ := (le_max_left |p.1 - q.1| |p.2 - q.2|).trans hpq
        nlinarith [hC6_ge1, hδ₂_1]
      exact (huBar_mod p.1 hp1 q.1 hq1 hdist i).trans (by linarith)
    | succ m ih =>
      exact step4_inductive_step hn hab hΛ hC₁ hC₂ hC₃ hL hT0 hT1 hT_lt hΛT hTi hT_eq hε₀ hδ₂_pos
        hlam1 hh1 huB1 hlb huBC1 hC2 hlam_lip hflam_lip hfh_lip huBar_mod hδ₂_1 hδ₂_2 m ih
  refine ⟨δ₂, hδ₂_pos, fun ν p hp q hq hpq ↦ ?_⟩
  exact (hind ν p hp q hq hpq.le).trans_lt (by dsimp only [ε₀]; linarith)

end Papers.arxiv_2501_09346
