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

public import Papers.arxiv_2501_09346.UniformConvergence
public import Papers.arxiv_2501_09346.Equicontinuity
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Step 5: Local Existence, Uniqueness, and Theorem 0.1 (`arXiv:2501.09346`)

This module completes the proof of Theorem 0.1 in Shih-Wei Chou, Ying-Chieh Lin, and Naoki Tsuge,
*"Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems"* (`arXiv:2501.09346`,
`main.tex` lines 89–96 and 399–424) under standard Lean axioms:

1. **Arzelà–Ascoli subsequence extraction**
   (`exists_subseq_tendstoUniformlyOn_of_bounded_equicontinuous`, `main.tex` lines 404–408, Eq.
   `\label{u_x,u_t}`).
2. **Uniform convergence of time derivatives and classical solution verification**
   (`step5_classical_solution_of_subseq`, `main.tex` lines 409–422, Eqs. `\label{lim_u^nu_t}`).
3. **Unconditional uniqueness of classical solutions on $\mathcal{D}_{\Lambda, T}$**
   (`classical_solution_unique_on_domainD`, `main.tex` line 423), proved directly via
   characteristics of the constructed solution and Grönwall's inequality.
4. **Headline Theorem 0.1** (`local_existence`, `main.tex` lines 89–96).
5. **Non-vacuity witness** (`exists_quasilinear_hyperbolic_witness`): an explicit genuinely
   nonlinear $2 \times 2$ strictly hyperbolic system satisfying `AssumptionA` and admitting a
   unique local classical solution.
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2501_09346

/-! ## Private Calculus and Compactness Helpers -/

/-- One-dimensional Fundamental Theorem of Calculus on a closed interval $[\alpha, \beta]$ from
continuous `HasDerivWithinAt`. -/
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
and continuous partial derivatives $(u_x, u_t)$. -/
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
      fun y hy ↦ by
        rw [← sliceX_def]
        exact (hps (y, r.2) (mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩) j).1
  · intro r hr s hs j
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
    have hw_dom := mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hw.1.le, hw.2.le⟩
    have hdiff_u := (hu_c1.differentiableOn one_ne_zero) (r.1, w) hw_dom
    have hseg_maps : MapsTo (fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) (domainD a b Λ T) :=
      fun τ hτ ↦ mem_domainD_of_time_le hΛ hr hτ
    have hseg_diff : DifferentiableWithinAt ℝ (fun τ : ℝ ↦ u (r.1, τ) j) (Icc 0 r.2) w := by
      have h1 : DifferentiableWithinAt ℝ (u ∘ fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) w :=
        DifferentiableWithinAt.comp w hdiff_u
          ((differentiableWithinAt_const r.1).prodMk differentiableWithinAt_id) hseg_maps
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

/-- Joint 2D Fréchet differentiability `HasFDerivWithinAt` on `domainD a b Λ T` from
`ContDiffOn ℝ 1` and continuous partial derivatives $(u_x, u_t)$. -/
private theorem hasFDerivWithinAt_of_partials_domainD {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hu_c1 : ContDiffOn ℝ 1 u (domainD a b Λ T))
    (hux : ContinuousOn ux (domainD a b Λ T)) (hut : ContinuousOn ut (domainD a b Λ T))
    (hps : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ u (y, p.2) j) (ux p j) (sliceX a b Λ p.2) p.1 ∧
      HasDerivWithinAt (fun s ↦ u (p.1, s) j) (ut p j) (Icc 0 p.2) p.2)
    {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) :
    HasFDerivWithinAt u (partialsCLM ux ut p) (domainD a b Λ T) p := by
  rcases horiz_vert_integrals_of_partials hΛ hu_c1 hux hut hps with ⟨h_horiz, h_vert⟩
  exact hasFDerivWithinAt_domainD_of_integrals hΛ hux hut h_horiz h_vert hp

/-- Uniform convergence of continuous functions on `uIcc α β` commutes with `intervalIntegral`. -/
private theorem tendsto_intervalIntegral_of_tendstoUniformlyOn {α β : ℝ}
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ k : ℕ, ContinuousOn (F k) (uIcc α β)) (hf : ContinuousOn f (uIcc α β))
    (hunif : TendstoUniformlyOn F f atTop (uIcc α β)) :
    Tendsto (fun k ↦ ∫ y in α..β, F k y) atTop (𝓝 (∫ y in α..β, f y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (|β - α| + 1)
  have hδ : 0 < δ := by positivity
  rcases Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hF k).intervalIntegrable hf.intervalIntegrable]
  have hbound : ∀ y ∈ uIoc α β, ‖F k y - f y‖ ≤ δ := fun y hy ↦ by
    have hdist := (hN k hk y (uIoc_subset_uIcc hy)).le
    rwa [dist_comm, dist_eq_norm] at hdist
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlt : δ * |β - α| < ε := by
    have h1 : |β - α| < |β - α| + 1 := lt_add_one _
    have h2 : δ * |β - α| < δ * (|β - α| + 1) := mul_lt_mul_of_pos_left h1 hδ
    have h3 : δ * (|β - α| + 1) = ε := by
      dsimp only [δ]
      field_simp [show |β - α| + 1 ≠ 0 by positivity]
    linarith
  exact hint.trans_lt hlt

/-- Clamping $x_1 \in \mathrm{sliceX}\;a\;b\;\Lambda\;\tau_1$ onto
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

/-- Continuity of the spatial-slice supremum $\tau \mapsto \sup_{x \in \mathrm{sliceX}\;a\;b\;
\Lambda\;\tau} \|g(x, \tau)\|$ on $[0, T]$ for any continuous $g$ on $\mathcal{D}_{\Lambda, T}$. -/
private theorem continuousOn_sliceSup {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    (hΛT : 2 * Λ * T ≤ b - a) {g : ℝ × ℝ → (Fin n → ℝ)}
    (hcont : ContinuousOn g (domainD a b Λ T)) :
    ContinuousOn (fun τ ↦ sSup ((fun x ↦ ‖g (x, τ)‖) '' sliceX a b Λ τ)) (Icc 0 T) := by
  let D : ℝ → ℝ := fun τ ↦ sSup ((fun x ↦ ‖g (x, τ)‖) '' sliceX a b Λ τ)
  have hle_D : ∀ {p : ℝ × ℝ}, p ∈ domainD a b Λ T → ‖g p‖ ≤ D p.2 := fun {p} hp ↦ by
    have hp_mem := mem_domainD_iff.mp hp
    have hsc : ContinuousOn (fun x ↦ ‖g (x, p.2)‖) (sliceX a b Λ p.2) :=
      (hcont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ mem_domainD_iff.mpr ⟨hp_mem.1, mem_sliceX_iff.mp hx⟩).norm
    exact le_csSup ((isCompact_sliceX a b Λ p.2).image_of_continuousOn hsc).bddAbove
      ⟨p.1, mem_sliceX_iff.mpr hp_mem.2, rfl⟩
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
      D s₁ ≤ D s₂ + ε / 2 := by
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
    have hle := hle_D hp₂
    linarith
  have h1 := hone_side hτ hτ₀ hdist
  have h2 := hone_side hτ₀ hτ (by rwa [abs_sub_comm])
  rw [abs_lt]
  constructor <;> linarith

/-- Uniform Lipschitz constant on a compact set for a finite family of locally Lipschitz maps. -/
private theorem exists_lipschitz_bound_on_compact {α E : Type*}
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup E] {K : Set α} (hK : IsCompact K)
    {n : ℕ} {g : Fin n → α → E} (hg : ∀ i, LocallyLipschitz (g i)) :
    ∃ L ≥ 0, ∀ p ∈ K, ∀ q ∈ K, ∀ i : Fin n, ‖g i p - g i q‖ ≤ L * ‖p - q‖ := by
  have hlip : ∀ i : Fin n, ∃ Ki : ℝ≥0, LipschitzOnWith Ki (g i) K := fun i ↦
    (hg i).locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  choose K_fn hK_fn using hlip
  let L : ℝ := ∑ j : Fin n, (K_fn j : ℝ)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ (K_fn j).coe_nonneg
  refine ⟨L, hL0, fun p hp q hq i ↦ ?_⟩
  have hKi := (lipschitzOnWith_iff_norm_sub_le.mp (hK_fn i)) hp hq
  have hle : (K_fn i : ℝ) ≤ L :=
    Finset.single_le_sum (fun j _ ↦ (K_fn j).coe_nonneg) (Finset.mem_univ i)
  exact hKi.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg (p - q)))

/-! ## 1. Arzelà–Ascoli Subsequence Extraction (`main.tex` lines 404–408, Eq. `\label{u_x,u_t}`) -/

/-- **Arzelà–Ascoli subsequence extraction on a compact subset of $\mathbb{R}^2$** (`main.tex`
lines 404–408, Eq. `\label{u_x,u_t}`): every uniformly bounded and uniformly equicontinuous
sequence of continuous maps $F_\nu : \mathbb{R}^2 \to \mathbb{R}^n$ on a compact set $K$ admits a
strictly increasing subsequence converging uniformly on $K$ to a continuous limit $G$. -/
theorem exists_subseq_tendstoUniformlyOn_of_bounded_equicontinuous {n : ℕ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {F : ℕ → ℝ × ℝ → (Fin n → ℝ)}
    (hcont : ∀ ν : ℕ, ContinuousOn (F ν) K)
    (hbdd : ∃ M : ℝ, ∀ ν : ℕ, ∀ p ∈ K, ‖F ν p‖ ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ ν : ℕ, ∀ p ∈ K, ∀ q ∈ K,
      ‖p - q‖ < δ → ‖F ν p - F ν q‖ < ε) :
    ∃ (φ : ℕ → ℕ) (G : ℝ × ℝ → (Fin n → ℝ)),
      StrictMono φ ∧ ContinuousOn G K ∧
      TendstoUniformlyOn (fun k ↦ F (φ k)) G atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases hbdd with ⟨M, hM⟩
  let f : ℕ → BoundedContinuousFunction K (Fin n → ℝ) := fun ν ↦
    BoundedContinuousFunction.mkOfCompact ⟨K.domRestrict (F ν), (hcont ν).domRestrict⟩
  let A : Set (BoundedContinuousFunction K (Fin n → ℝ)) := Set.range f
  let S : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) (max M 0)
  have hin_s : ∀ g : BoundedContinuousFunction K (Fin n → ℝ), ∀ x : K, g ∈ A → g x ∈ S := by
    rintro _ x ⟨ν, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM ν x.1 x.2).trans (le_max_left M 0)
  have hEq :
      Equicontinuous (fun (g : A) (x : K) ↦ (g : BoundedContinuousFunction K (Fin n → ℝ)) x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    rcases hequi ε hε with ⟨δ, hδ, hδ_est⟩
    refine ⟨δ, hδ, fun y hy ⟨g, hg⟩ ↦ ?_⟩
    rcases hg with ⟨ν, rfl⟩
    have hnorm_lt : ‖x.1 - y.1‖ < δ := by
      rw [norm_sub_rev]
      simpa only [Subtype.dist_eq, dist_eq_norm] using hy
    have hval := hδ_est ν x.1 x.2 y.1 y.2 hnorm_lt
    change dist (F ν x.1) (F ν y.1) < ε
    rwa [dist_eq_norm]
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli S (isCompact_closedBall _ _) A hin_s hEq
  rcases hcomp.tendsto_subseq (fun ν ↦ subset_closure ⟨ν, rfl⟩) with
    ⟨g, _, φ, hφ_mono, hg_tend⟩
  let G : ℝ × ℝ → (Fin n → ℝ) := fun p ↦ if hp : p ∈ K then g ⟨p, hp⟩ else 0
  have hG_cont : ContinuousOn G K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : K.domRestrict G = g := by
      ext ⟨p, hp⟩ i
      change (if h : p ∈ K then g ⟨p, h⟩ else 0) i = g ⟨p, hp⟩ i
      split_ifs
      rfl
    rw [hres]
    exact g.continuous
  have hG_unif : TendstoUniformlyOn (fun k ↦ F (φ k)) G atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hg_tend ε hε with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk p hp ↦ ?_⟩
    have hgp : G p = g ⟨p, hp⟩ := by
      change (if h : p ∈ K then g ⟨p, h⟩ else 0) = g ⟨p, hp⟩
      split_ifs
      rfl
    have hfp : F (φ k) p = f (φ k) ⟨p, hp⟩ := rfl
    rw [hgp, hfp, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨p, hp⟩).trans_lt (hN k hk)
  exact ⟨φ, G, hφ_mono, hG_cont, hG_unif⟩

/-! ## 2. Step 5: Convergence of $u^{(\nu_k)}_t$ and Classical Solution Verification
(`main.tex` lines 409–422, Eqs. `\label{lim_u^nu_t}`) -/

/-- **Step 5 classical solution verification** (`main.tex` lines 409–422, Eqs.
`\label{lim_u^nu_t}`): given the uniform limit $u$ of the Picard iterates $u^{(\nu)}$ and a
subsequence $u^{(\varphi(k)+1)}_x \to u_x$ converging uniformly on $\mathcal{D}_{\Lambda, T}$,
the time derivatives $u^{(\varphi(k)+1)}_t$ converge uniformly on $\mathcal{D}_{\Lambda, T}$ to
$u_t = h(\cdot, u) - A(\cdot, u) u_x$, and $u$ is a classical solution of (1)–(2) on
$\mathcal{D}_{\Lambda, T}$. -/
theorem step5_classical_solution_of_subseq {n : ℕ} {a b Λ T C₁ C₂ C₃ : ℝ}
    (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁ C₂)
    (hΛT : 2 * Λ * T < b - a)
    (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1)
    {A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    (hAdiag : ∀ x t u, A x t u = diagMatrix lam x t u)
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
    {u ux : ℝ × ℝ → (Fin n → ℝ)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hu_unif : TendstoUniformlyOn (picardU a b Λ T lam h uBar) u atTop (domainD a b Λ T))
    (hu_cont : ContinuousOn u (domainD a b Λ T))
    (hu_init : ∀ x ∈ Icc a b, u (x, 0) = uBar x)
    (hu_bound : ∀ p ∈ domainD a b Λ T, ‖u p‖ ≤ constC0 a b uBar + 1)
    (hux_cont : ContinuousOn ux (domainD a b Λ T))
    (hux_unif : TendstoUniformlyOn (fun k ↦ picardUx a b Λ T lam h uBar (φ k + 1))
      ux atTop (domainD a b Λ T)) :
    let ut : ℝ × ℝ → (Fin n → ℝ) := fun p i ↦ h p.1 p.2 (u p) i - lam i p.1 p.2 (u p) * ux p i
    ContinuousOn ut (domainD a b Λ T) ∧
    TendstoUniformlyOn (fun k ↦ picardUt a b Λ T lam h uBar (φ k + 1)) ut atTop
      (domainD a b Λ T) ∧
    IsClassicalSolutionOn a b Λ T A h uBar u := by
  intro ut
  have hstep := fun ν ↦ step2_inductive_bounds hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi
    hlam1 hh1 huB1 hlb huBC1 hC2 ν
  have hut_cont : ContinuousOn ut (domainD a b Λ T) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hcurve : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, u p)) (domainD a b Λ T) :=
      continuousOn_fst.prodMk (continuousOn_snd.prodMk hu_cont)
    have hh_c : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2 (u p) i) (domainD a b Λ T) :=
      ((hh1 i).continuous.comp_continuousOn hcurve).congr fun _ _ ↦ by simp [uncurry3_apply]
    have hlam_c : ContinuousOn (fun p : ℝ × ℝ ↦ lam i p.1 p.2 (u p)) (domainD a b Λ T) :=
      ((hlam1 i).continuous.comp_continuousOn hcurve).congr fun _ _ ↦ by simp [uncurry3_apply]
    exact hh_c.sub (hlam_c.mul ((continuous_apply i).comp_continuousOn hux_cont))
  have hut_unif : TendstoUniformlyOn (fun k ↦ picardUt a b Λ T lam h uBar (φ k + 1))
      ut atTop (domainD a b Λ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let Y : ℝ := majorantYBar n C₁ C₂ T
    have hY0 : 0 ≤ Y := majorantYBar_nonneg hn hC₁ hC₂ hT0.le hT_lt
    let K₁ : ℝ := C₃ * (1 + Y) + 1
    have hK₁ : 0 < K₁ := by positivity
    have hε₁ : 0 < ε / (4 * K₁) := by positivity
    have hε₂ : 0 < ε / (4 * Λ) := by positivity
    have hu_sub : TendstoUniformlyOn (fun k ↦ picardU a b Λ T lam h uBar (φ k))
        u atTop (domainD a b Λ T) :=
      Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦
        hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu_unif δ hδ)
    rcases Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu_sub _ hε₁) with
      ⟨N₁, hN₁⟩
    rcases Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hux_unif _ hε₂) with
      ⟨N₂, hN₂⟩
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun k hk p hp ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hle_half : ‖picardUt a b Λ T lam h uBar (φ k + 1) p - ut p‖ ≤ ε / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hsol := (hstep (φ k)).2.2.2.2.2.2.2
      rw [isSemilinearIterateSolutionOn_def] at hsol
      have hpde := hsol.2.2.2.2.2 p hp i
      have hut_eq : picardUt a b Λ T lam h uBar (φ k + 1) p i =
          h p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) i -
            lam i p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) *
              picardUx a b Λ T lam h uBar (φ k + 1) p i := by linarith
      have hbox_u : (p.1, p.2, u p) ∈ compactBox a b (constC0 a b uBar) := by
        rw [mem_compactBox_iff]
        have ht := (mem_domainD_iff.mp hp).1
        exact ⟨fst_mem_Icc_of_mem_domainD hΛ.le hp, ⟨ht.1, ht.2.trans hT1⟩, hu_bound p hp⟩
      have hbox_k : (p.1, p.2, picardU a b Λ T lam h uBar (φ k) p) ∈
          compactBox a b (constC0 a b uBar) := by
        rw [mem_compactBox_iff]
        have ht := (mem_domainD_iff.mp hp).1
        exact ⟨fst_mem_Icc_of_mem_domainD hΛ.le hp, ⟨ht.1, ht.2.trans hT1⟩,
          (hstep (φ k)).2.2.2.2.2.1 p hp⟩
      rcases hC3 _ hbox_k _ hbox_u i with ⟨hlam_lip, hh_lip⟩
      have h3d : ‖(p.1, p.2, picardU a b Λ T lam h uBar (φ k) p) - (p.1, p.2, u p)‖ =
          ‖picardU a b Λ T lam h uBar (φ k) p - u p‖ := by
        simp [Prod.norm_def]
      rw [h3d] at hlam_lip hh_lip
      have hu_lt : ‖picardU a b Λ T lam h uBar (φ k) p - u p‖ ≤ ε / (4 * K₁) := by
        have hd := (hN₁ k (le_trans (le_max_left N₁ N₂) hk) p hp).le
        rwa [dist_comm, dist_eq_norm] at hd
      have hux_lt : ‖picardUx a b Λ T lam h uBar (φ k + 1) p - ux p‖ ≤ ε / (4 * Λ) := by
        have hd := (hN₂ k (le_trans (le_max_right N₁ N₂) hk) p hp).le
        rwa [dist_comm, dist_eq_norm] at hd
      have hux_b : |picardUx a b Λ T lam h uBar (φ k + 1) p i| ≤ Y := by
        have h1 := (abs_apply_le_norm_and_vecL1Norm
          (picardUx a b Λ T lam h uBar (φ k + 1) p) i).1.trans
          ((hstep (φ k + 1)).2.2.2.2.2.2.1 p hp).1
        exact h1.trans (majorantYBar_mono hn hC₁ hC₂ (mem_domainD_iff.mp hp).1.2 hT_lt)
      have hlam_b : |lam i p.1 p.2 (u p)| ≤ Λ := hlb _ hbox_u i
      have hux_comp : |picardUx a b Λ T lam h uBar (φ k + 1) p i - ux p i| ≤ ε / (4 * Λ) :=
        (abs_apply_le_norm_and_vecL1Norm _ i).1.trans hux_lt
      have hsplit : picardUt a b Λ T lam h uBar (φ k + 1) p i - ut p i =
          (h p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) i - h p.1 p.2 (u p) i) -
          (lam i p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) - lam i p.1 p.2 (u p)) *
            picardUx a b Λ T lam h uBar (φ k + 1) p i -
          lam i p.1 p.2 (u p) * (picardUx a b Λ T lam h uBar (φ k + 1) p i - ux p i) := by
        rw [hut_eq]; dsimp only [ut]; ring
      rw [hsplit]
      have htri : |h p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) i - h p.1 p.2 (u p) i -
          (lam i p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) - lam i p.1 p.2 (u p)) *
            picardUx a b Λ T lam h uBar (φ k + 1) p i -
          lam i p.1 p.2 (u p) * (picardUx a b Λ T lam h uBar (φ k + 1) p i - ux p i)| ≤
          |h p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) i - h p.1 p.2 (u p) i| +
          |lam i p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) - lam i p.1 p.2 (u p)| *
            |picardUx a b Λ T lam h uBar (φ k + 1) p i| +
          |lam i p.1 p.2 (u p)| * |picardUx a b Λ T lam h uBar (φ k + 1) p i - ux p i| := by
        let dH : ℝ := h p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) i - h p.1 p.2 (u p) i
        let dL : ℝ :=
          lam i p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) - lam i p.1 p.2 (u p)
        let uxK : ℝ := picardUx a b Λ T lam h uBar (φ k + 1) p i
        let lU : ℝ := lam i p.1 p.2 (u p)
        let dUx : ℝ := picardUx a b Λ T lam h uBar (φ k + 1) p i - ux p i
        have h1 : |dH - dL * uxK - lU * dUx| ≤ |dH - dL * uxK| + |lU * dUx| := abs_sub _ _
        have h2 : |dH - dL * uxK| ≤ |dH| + |dL * uxK| := abs_sub _ _
        rw [abs_mul] at h1 h2
        change |dH - dL * uxK - lU * dUx| ≤ |dH| + |dL| * |uxK| + |lU| * |dUx|
        linarith
      have hb1 : |h p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) i - h p.1 p.2 (u p) i| ≤
          C₃ * (ε / (4 * K₁)) :=
        hh_lip.trans (mul_le_mul_of_nonneg_left hu_lt hC₃)
      have hb2 : |lam i p.1 p.2 (picardU a b Λ T lam h uBar (φ k) p) - lam i p.1 p.2 (u p)| *
          |picardUx a b Λ T lam h uBar (φ k + 1) p i| ≤ C₃ * (ε / (4 * K₁)) * Y :=
        mul_le_mul (hlam_lip.trans (mul_le_mul_of_nonneg_left hu_lt hC₃)) hux_b
          (abs_nonneg _) (by positivity)
      have hb3 : |lam i p.1 p.2 (u p)| * |picardUx a b Λ T lam h uBar (φ k + 1) p i - ux p i| ≤
          ε / 4 := by
        have hm := mul_le_mul hlam_b hux_comp (abs_nonneg _) hΛ.le
        refine hm.trans_eq ?_
        field_simp [hΛ.ne']
      have hb12 : C₃ * (ε / (4 * K₁)) + C₃ * (ε / (4 * K₁)) * Y ≤ ε / 4 := by
        have heq : C₃ * (ε / (4 * K₁)) + C₃ * (ε / (4 * K₁)) * Y =
            (C₃ * (1 + Y)) * (ε / (4 * K₁)) := by ring
        rw [heq]
        have hle : (C₃ * (1 + Y)) * (ε / (4 * K₁)) ≤ K₁ * (ε / (4 * K₁)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) hε₁.le
        refine hle.trans_eq ?_
        field_simp [hK₁.ne']
      linarith
    linarith
  have hφ_succ_top : Tendsto (fun k ↦ φ k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  have hu_sub_succ : TendstoUniformlyOn (fun k ↦ picardU a b Λ T lam h uBar (φ k + 1))
      u atTop (domainD a b Λ T) :=
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦
      hφ_succ_top.eventually (Metric.tendstoUniformlyOn_iff.mp hu_unif δ hδ)
  have h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ i : Fin n,
      u (x', r.2) i - u r i = ∫ y in r.1..x', ux (y, r.2) i := by
    intro r hr x' hx' i
    have hr_mem := mem_domainD_iff.mp hr
    have hr'_dom : (x', r.2) ∈ domainD a b Λ T :=
      mem_domainD_iff.mpr ⟨hr_mem.1, mem_sliceX_iff.mp hx'⟩
    have hseg_maps : MapsTo (fun y : ℝ ↦ (y, r.2)) (uIcc r.1 x') (domainD a b Λ T) := fun y hy ↦ by
      have hsub : uIcc r.1 x' ⊆ sliceX a b Λ r.2 :=
        (convex_sliceX a b Λ r.2).ordConnected.uIcc_subset (mem_sliceX_iff.mpr hr_mem.2) hx'
      exact mem_domainD_iff.mpr ⟨hr_mem.1, mem_sliceX_iff.mp (hsub hy)⟩
    have hEq_k : ∀ k : ℕ,
        picardU a b Λ T lam h uBar (φ k + 1) (x', r.2) i -
          picardU a b Λ T lam h uBar (φ k + 1) r i =
        ∫ y in r.1..x', picardUx a b Λ T lam h uBar (φ k + 1) (y, r.2) i := fun k ↦ by
      rcases hstep (φ k + 1) with ⟨hu_c1, hux_c, hut_c, _, hps, _, _, _⟩
      exact (horiz_vert_integrals_of_partials hΛ.le hu_c1 hux_c hut_c hps).1 r hr x' hx' i
    have hlhs : Tendsto (fun k ↦ picardU a b Λ T lam h uBar (φ k + 1) (x', r.2) i -
        picardU a b Λ T lam h uBar (φ k + 1) r i) atTop (𝓝 (u (x', r.2) i - u r i)) :=
      (((continuous_apply i).tendsto _).comp (hu_sub_succ.tendsto_at hr'_dom)).sub
        (((continuous_apply i).tendsto _).comp (hu_sub_succ.tendsto_at hr))
    have hux_seg_unif : TendstoUniformlyOn
        (fun k y ↦ picardUx a b Λ T lam h uBar (φ k + 1) (y, r.2) i)
        (fun y ↦ ux (y, r.2) i) atTop (uIcc r.1 x') := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hux_unif ε hε] with k hk y hy
      have h1 := hk (y, r.2) (hseg_maps hy)
      rw [dist_eq_norm] at h1 ⊢
      exact (abs_apply_le_norm_and_vecL1Norm _ i).1.trans_lt h1
    have hux_k_c : ∀ k, ContinuousOn (fun y ↦ picardUx a b Λ T lam h uBar (φ k + 1) (y, r.2) i)
        (uIcc r.1 x') := fun k ↦
      ((continuous_apply i).comp_continuousOn (hstep (φ k + 1)).2.1).comp
        (continuousOn_id.prodMk continuousOn_const) hseg_maps
    have hux_c : ContinuousOn (fun y ↦ ux (y, r.2) i) (uIcc r.1 x') :=
      ((continuous_apply i).comp_continuousOn hux_cont).comp
        (continuousOn_id.prodMk continuousOn_const) hseg_maps
    have hrhs := tendsto_intervalIntegral_of_tendstoUniformlyOn hux_k_c hux_c hux_seg_unif
    exact tendsto_nhds_unique (hlhs.congr hEq_k) hrhs
  have h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ i : Fin n,
      u r i - u (r.1, s) i = ∫ τ in s..r.2, ut (r.1, τ) i := by
    intro r hr s hs i
    have hrs_dom : (r.1, s) ∈ domainD a b Λ T := mem_domainD_of_time_le hΛ.le hr hs
    have hseg_maps : MapsTo (fun τ : ℝ ↦ (r.1, τ)) (uIcc s r.2) (domainD a b Λ T) := by
      rw [uIcc_of_le hs.2]
      exact fun τ hτ ↦ mem_domainD_of_time_le hΛ.le hr ⟨hs.1.trans hτ.1, hτ.2⟩
    have hEq_k : ∀ k : ℕ,
        picardU a b Λ T lam h uBar (φ k + 1) r i -
          picardU a b Λ T lam h uBar (φ k + 1) (r.1, s) i =
        ∫ τ in s..r.2, picardUt a b Λ T lam h uBar (φ k + 1) (r.1, τ) i := fun k ↦ by
      rcases hstep (φ k + 1) with ⟨hu_c1, hux_c, hut_c, _, hps, _, _, _⟩
      exact (horiz_vert_integrals_of_partials hΛ.le hu_c1 hux_c hut_c hps).2 r hr s hs i
    have hlhs : Tendsto (fun k ↦ picardU a b Λ T lam h uBar (φ k + 1) r i -
        picardU a b Λ T lam h uBar (φ k + 1) (r.1, s) i) atTop (𝓝 (u r i - u (r.1, s) i)) :=
      (((continuous_apply i).tendsto _).comp (hu_sub_succ.tendsto_at hr)).sub
        (((continuous_apply i).tendsto _).comp (hu_sub_succ.tendsto_at hrs_dom))
    have hut_seg_unif : TendstoUniformlyOn
        (fun k τ ↦ picardUt a b Λ T lam h uBar (φ k + 1) (r.1, τ) i)
        (fun τ ↦ ut (r.1, τ) i) atTop (uIcc s r.2) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hut_unif ε hε] with k hk τ hτ
      have h1 := hk (r.1, τ) (hseg_maps hτ)
      rw [dist_eq_norm] at h1 ⊢
      exact (abs_apply_le_norm_and_vecL1Norm _ i).1.trans_lt h1
    have hut_k_c : ∀ k, ContinuousOn (fun τ ↦ picardUt a b Λ T lam h uBar (φ k + 1) (r.1, τ) i)
        (uIcc s r.2) := fun k ↦
      ((continuous_apply i).comp_continuousOn (hstep (φ k + 1)).2.2.1).comp
        (continuousOn_const.prodMk continuousOn_id) hseg_maps
    have hut_c : ContinuousOn (fun τ ↦ ut (r.1, τ) i) (uIcc s r.2) :=
      ((continuous_apply i).comp_continuousOn hut_cont).comp
        (continuousOn_const.prodMk continuousOn_id) hseg_maps
    have hrhs := tendsto_intervalIntegral_of_tendstoUniformlyOn hut_k_c hut_c hut_seg_unif
    exact tendsto_nhds_unique (hlhs.congr hEq_k) hrhs
  have hu_c1 : ContDiffOn ℝ 1 u (domainD a b Λ T) :=
    contDiffOn_one_domainD_of_integrals hΛ.le hT0 hΛT hux_cont hut_cont h_horiz h_vert
  have hps : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
      HasDerivWithinAt (fun y ↦ u (y, p.2) i) (ux p i) (sliceX a b Λ p.2) p.1 ∧
      HasDerivWithinAt (fun s ↦ u (p.1, s) i) (ut p i) (Icc 0 p.2) p.2 := fun p hp i ↦
    ⟨hasDerivWithinAt_sliceX_of_integral hux_cont hp i (fun x' hx' ↦ h_horiz p hp x' hx' i),
      hasDerivWithinAt_time_of_integral hΛ.le hut_cont hp i (fun s hs ↦ h_vert p hp s hs i)⟩
  have hpde : ∀ p ∈ domainD a b Λ T,
      ut p + (A p.1 p.2 (u p)).mulVec (ux p) = h p.1 p.2 (u p) := by
    intro p _
    ext i
    rw [Pi.add_apply, hAdiag, diagMatrix_mulVec_apply]
    dsimp only [ut]
    ring
  refine ⟨hut_cont, hut_unif, ?_⟩
  rw [isClassicalSolutionOn_def]
  exact ⟨hu_c1, hu_init, ux, ut, hux_cont, hut_cont, hps, hpde⟩

/-! ## 3. Uniqueness of Classical Solutions on $\mathcal{D}_{\Lambda, T}$ (`main.tex` line 423) -/

/-- **Uniqueness of classical solutions on $\mathcal{D}_{\Lambda, T}$** (`main.tex` line 423):
if $u$ and $v$ are any two classical solutions of (1)–(2) on $\mathcal{D}_{\Lambda, T}$ and the
characteristic speeds along $u$ satisfy $|\lambda_i(x, t, u(x, t))| \le \Lambda$ throughout
$\mathcal{D}_{\Lambda, T}$, then $v = u$ everywhere on $\mathcal{D}_{\Lambda, T}$. -/
theorem classical_solution_unique_on_domainD {n : ℕ} {a b Λ T : ℝ}
    (hΛ : 0 < Λ) (hΛT : 2 * Λ * T < b - a)
    {A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hAdiag : ∀ x t u, A x t u = diagMatrix lam x t u)
    (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)))
    (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)))
    {u v : ℝ × ℝ → (Fin n → ℝ)}
    (hu : IsClassicalSolutionOn a b Λ T A h uBar u)
    (hv : IsClassicalSolutionOn a b Λ T A h uBar v)
    (hlam_u : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n, |lam i p.1 p.2 (u p)| ≤ Λ) :
    ∀ p ∈ domainD a b Λ T, v p = u p := by
  rw [isClassicalSolutionOn_def] at hu hv
  rcases hu with ⟨hu_c1, hu_init, ux, ut, hux_c, hut_c, hps_u, hpde_u⟩
  rcases hv with ⟨hv_c1, hv_init, vx, vt, hvx_c, hvt_c, hps_v, hpde_v⟩
  have hD_comp : IsCompact (domainD a b Λ T) := isCompact_domainD hΛ.le
  rcases hD_comp.exists_bound_of_continuousOn hu_c1.continuousOn with ⟨Ru, hRu⟩
  rcases hD_comp.exists_bound_of_continuousOn hv_c1.continuousOn with ⟨Rv, hRv⟩
  rcases hD_comp.exists_bound_of_continuousOn hvx_c with ⟨Mv, hMv⟩
  let R : ℝ := max (max Ru Rv) 0
  let M : ℝ := max Mv 0
  have hM0 : 0 ≤ M := le_max_right Mv 0
  have hRu' : ∀ p ∈ domainD a b Λ T, ‖u p‖ ≤ R := fun p hp ↦
    (hRu p hp).trans ((le_max_left Ru Rv).trans (le_max_left _ 0))
  have hRv' : ∀ p ∈ domainD a b Λ T, ‖v p‖ ≤ R := fun p hp ↦
    (hRv p hp).trans ((le_max_right Ru Rv).trans (le_max_left _ 0))
  have hMv' : ∀ p ∈ domainD a b Λ T, ‖vx p‖ ≤ M := fun p hp ↦
    (hMv p hp).trans (le_max_left Mv 0)
  let B : Set (ℝ × ℝ × (Fin n → ℝ)) :=
    Icc a b ×ˢ (Icc 0 T ×ˢ Metric.closedBall (0 : Fin n → ℝ) R)
  have hB_comp : IsCompact B :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 R))
  rcases exists_lipschitz_bound_on_compact hB_comp (g := fun i ↦ uncurry3 (lam i))
    (fun i ↦ (hlam1 i).locallyLipschitz) with ⟨L₁, hL₁, hLip_lam⟩
  rcases exists_lipschitz_bound_on_compact hB_comp
    (g := fun i ↦ uncurry3 (fun x t w ↦ h x t w i))
    (fun i ↦ (hh1 i).locallyLipschitz) with ⟨L₂, hL₂, hLip_h⟩
  let L : ℝ := max L₁ L₂
  have hL0 : 0 ≤ L := hL₁.trans (le_max_left L₁ L₂)
  let K : ℝ := L * (1 + M)
  have hK0 : 0 ≤ K := by positivity
  let w : ℝ × ℝ → (Fin n → ℝ) := fun p ↦ u p - v p
  have hw_cont : ContinuousOn w (domainD a b Λ T) := hu_c1.continuousOn.sub hv_c1.continuousOn
  let D : ℝ → ℝ := fun τ ↦ sSup ((fun x ↦ ‖w (x, τ)‖) '' sliceX a b Λ τ)
  have hD_cont : ContinuousOn D (Icc 0 T) := continuousOn_sliceSup hΛ.le hΛT.le hw_cont
  have hD_nonneg : ∀ τ : ℝ, 0 ≤ D τ := fun τ ↦ Real.sSup_nonneg fun y hy ↦ by
    rcases hy with ⟨x, _, rfl⟩; exact norm_nonneg _
  have hw_le_D : ∀ {p : ℝ × ℝ}, p ∈ domainD a b Λ T → ‖w p‖ ≤ D p.2 := fun {p} hp ↦ by
    have hp_mem := mem_domainD_iff.mp hp
    have hsc : ContinuousOn (fun x ↦ ‖w (x, p.2)‖) (sliceX a b Λ p.2) :=
      (hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ mem_domainD_iff.mpr ⟨hp_mem.1, mem_sliceX_iff.mp hx⟩).norm
    exact le_csSup ((isCompact_sliceX a b Λ p.2).image_of_continuousOn hsc).bddAbove
      ⟨p.1, mem_sliceX_iff.mpr hp_mem.2, rfl⟩
  have hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
      HasDerivWithinAt (fun y ↦ u (y, p.2) j) (ux p j) (sliceX a b Λ p.2) p.1 :=
    fun p hp j ↦ (hps_u p hp j).1
  have hgron_hyp : ∀ t ∈ Icc 0 T, D t ≤ 0 + K * ∫ τ in (0 : ℝ)..t, D τ := by
    intro t ht
    rw [zero_add]
    have hD_int : IntervalIntegrable D volume 0 t :=
      (hD_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hrhs_nn : 0 ≤ K * ∫ τ in (0 : ℝ)..t, D τ :=
      mul_nonneg hK0 (integral_nonneg ht.1 fun τ _ ↦ hD_nonneg τ)
    have hne : ((fun x ↦ ‖w (x, t)‖) '' sliceX a b Λ t).Nonempty :=
      (nonempty_sliceX_of_mem_Icc hΛ.le hΛT.le ht).image _
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hp : (x, t) ∈ domainD a b Λ T := mem_domainD_iff.mpr ⟨ht, mem_sliceX_iff.mp hx⟩
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    let γ : ℝ → ℝ := charCurve a b Λ T lam u ux i x t
    have hγm : MapsTo (fun s ↦ (γ s, s)) (Icc 0 t) (domainD a b Λ T) := fun s hs ↦
      charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) hu_c1.continuousOn hux_c hux_d
        (fun r hr ↦ hlam_u r hr i) hp hs
    have hγd : ∀ τ ∈ Icc 0 t, HasDerivWithinAt γ (lam i (γ τ) τ (u (γ τ, τ))) (Icc 0 t) τ :=
      fun τ hτ ↦ hasDerivAt_charCurve_time hΛ.le hΛT.le (hlam1 i) hu_c1.continuousOn hux_c hux_d
        (fun r hr ↦ hlam_u r hr i) hp hτ
    have hγc : ContinuousOn γ (Icc 0 t) := fun τ hτ ↦ (hγd τ hτ).continuousWithinAt
    have hγpair_c : ContinuousOn (fun s ↦ (γ s, s)) (Icc 0 t) := hγc.prodMk continuousOn_id
    let f' : ℝ → ℝ := fun τ ↦
      (h (γ τ) τ (u (γ τ, τ)) i - h (γ τ) τ (v (γ τ, τ)) i) -
        (lam i (γ τ) τ (u (γ τ, τ)) - lam i (γ τ) τ (v (γ τ, τ))) * vx (γ τ, τ) i
    have hderiv_w : ∀ τ ∈ Icc 0 t,
        HasDerivWithinAt (fun s ↦ w (γ s, s) i) (f' τ) (Icc 0 t) τ := fun τ hτ ↦ by
      have hf_u := hasFDerivWithinAt_of_partials_domainD hΛ.le hu_c1 hux_c hut_c hps_u (hγm hτ)
      have hf_v := hasFDerivWithinAt_of_partials_domainD hΛ.le hv_c1 hvx_c hvt_c hps_v (hγm hτ)
      have hd_u := hasDerivWithinAt_along_curve_domainD hf_u (hγd τ hτ) hγm i
      have hd_v := hasDerivWithinAt_along_curve_domainD hf_v (hγd τ hτ) hγm i
      have hu_eq := congr_fun (hpde_u (γ τ, τ) (hγm hτ)) i
      have hv_eq := congr_fun (hpde_v (γ τ, τ) (hγm hτ)) i
      rw [Pi.add_apply, hAdiag, diagMatrix_mulVec_apply] at hu_eq hv_eq
      refine (hd_u.sub hd_v).congr_deriv ?_
      dsimp only [f']
      linarith
    have hf'_c : ContinuousOn f' (Icc 0 t) := by
      have heu : ContinuousOn (fun s ↦ (γ s, s, u (γ s, s))) (Icc 0 t) :=
        hγc.prodMk (continuousOn_id.prodMk (hu_c1.continuousOn.comp hγpair_c hγm))
      have hev : ContinuousOn (fun s ↦ (γ s, s, v (γ s, s))) (Icc 0 t) :=
        hγc.prodMk (continuousOn_id.prodMk (hv_c1.continuousOn.comp hγpair_c hγm))
      have hhu : ContinuousOn (fun s ↦ h (γ s) s (u (γ s, s)) i) (Icc 0 t) :=
        ((hh1 i).continuous.comp_continuousOn heu).congr fun _ _ ↦ by simp [uncurry3_apply]
      have hhv : ContinuousOn (fun s ↦ h (γ s) s (v (γ s, s)) i) (Icc 0 t) :=
        ((hh1 i).continuous.comp_continuousOn hev).congr fun _ _ ↦ by simp [uncurry3_apply]
      have hlu : ContinuousOn (fun s ↦ lam i (γ s) s (u (γ s, s))) (Icc 0 t) :=
        ((hlam1 i).continuous.comp_continuousOn heu).congr fun _ _ ↦ by simp [uncurry3_apply]
      have hlv : ContinuousOn (fun s ↦ lam i (γ s) s (v (γ s, s))) (Icc 0 t) :=
        ((hlam1 i).continuous.comp_continuousOn hev).congr fun _ _ ↦ by simp [uncurry3_apply]
      have hvx_seg : ContinuousOn (fun s ↦ vx (γ s, s) i) (Icc 0 t) :=
        ((continuous_apply i).comp_continuousOn hvx_c).comp hγpair_c hγm
      exact (hhu.sub hhv).sub ((hlu.sub hlv).mul hvx_seg)
    have hftc := sub_eq_integral_Icc (f := fun s ↦ w (γ s, s) i) (f' := f')
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ hf'_c hderiv_w
    have hγt : γ t = x := charCurve_self a b Λ lam u ux i x ht
    have hγ0_ab : γ 0 ∈ Icc a b := fst_mem_Icc_of_mem_domainD hΛ.le (hγm ⟨le_rfl, ht.1⟩)
    have hw0 : w (γ 0, 0) i = 0 := by
      dsimp only [w]
      rw [Pi.sub_apply, hu_init (γ 0) hγ0_ab, hv_init (γ 0) hγ0_ab, sub_self]
    rw [hγt, hw0, sub_zero] at hftc
    rw [hftc, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_) (hD_int.const_mul K)
    have hτ_Icc : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2⟩
    have hr : (γ τ, τ) ∈ domainD a b Λ T := hγm hτ_Icc
    have hr_mem := mem_domainD_iff.mp hr
    have hbu : (γ τ, τ, u (γ τ, τ)) ∈ B :=
      ⟨fst_mem_Icc_of_mem_domainD hΛ.le hr, hr_mem.1, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hRu' _ hr⟩
    have hbv : (γ τ, τ, v (γ τ, τ)) ∈ B :=
      ⟨fst_mem_Icc_of_mem_domainD hΛ.le hr, hr_mem.1, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hRv' _ hr⟩
    have h3d : ‖(γ τ, τ, u (γ τ, τ)) - (γ τ, τ, v (γ τ, τ))‖ = ‖w (γ τ, τ)‖ := by
      simp [Prod.norm_def, w]
    have hh_lip : |h (γ τ) τ (u (γ τ, τ)) i - h (γ τ) τ (v (γ τ, τ)) i| ≤ L * ‖w (γ τ, τ)‖ := by
      have h1 := hLip_h _ hbu _ hbv i
      rw [uncurry3_apply, uncurry3_apply, Real.norm_eq_abs, h3d] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (norm_nonneg _))
    have hlam_lip : |lam i (γ τ) τ (u (γ τ, τ)) - lam i (γ τ) τ (v (γ τ, τ))| ≤
        L * ‖w (γ τ, τ)‖ := by
      have h1 := hLip_lam _ hbu _ hbv i
      rw [uncurry3_apply, uncurry3_apply, Real.norm_eq_abs, h3d] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (norm_nonneg _))
    have hvx_le : |vx (γ τ, τ) i| ≤ M :=
      (abs_apply_le_norm_and_vecL1Norm (vx (γ τ, τ)) i).1.trans (hMv' _ hr)
    have hw_D : ‖w (γ τ, τ)‖ ≤ D τ := hw_le_D hr
    rw [Real.norm_eq_abs]
    have htri : |f' τ| ≤ |h (γ τ) τ (u (γ τ, τ)) i - h (γ τ) τ (v (γ τ, τ)) i| +
        |lam i (γ τ) τ (u (γ τ, τ)) - lam i (γ τ) τ (v (γ τ, τ))| * |vx (γ τ, τ) i| := by
      dsimp only [f']
      exact (abs_sub _ _).trans (by rw [abs_mul])
    have hmul : |lam i (γ τ) τ (u (γ τ, τ)) - lam i (γ τ) τ (v (γ τ, τ))| * |vx (γ τ, τ) i| ≤
        L * ‖w (γ τ, τ)‖ * M :=
      mul_le_mul hlam_lip hvx_le (abs_nonneg _) (mul_nonneg hL0 (norm_nonneg _))
    have hKw : |f' τ| ≤ K * ‖w (γ τ, τ)‖ := by
      dsimp only [K]
      nlinarith
    exact hKw.trans (mul_le_mul_of_nonneg_left hw_D hK0)
  intro p hp
  have hD_le := TauCeti.le_mul_exp_of_le_add_mul_integral hD_cont hK0 hgron_hyp p.2
    (mem_domainD_iff.mp hp).1
  rw [zero_mul] at hD_le
  have hw0 : ‖w p‖ ≤ 0 := (hw_le_D hp).trans hD_le
  have hwnorm : ‖u p - v p‖ = 0 := le_antisymm hw0 (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hwnorm)).symm

/-! ## 4. Headline Theorem 0.1 (`main.tex` lines 89–96) -/

/-- **Theorem 0.1** (`main.tex` lines 89–96):
Suppose that $A$, $h$, and $\bar{u}$ satisfy Assumption (A). Then there exist constants
$\Lambda, T > 0$ (with $2 \Lambda T < b - a$) and a continuously differentiable function
$u : \mathbb{R} \times \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$ which is the unique
classical solution of the quasilinear hyperbolic Cauchy problem (1)–(2) on the trapezoidal domain
of determinacy $\mathcal{D}_{\Lambda, T}$. -/
theorem local_existence {n : ℕ} {a b : ℝ}
    {A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)}
    (hA : AssumptionA a b A h uBar) :
    ∃ Λ > 0, ∃ T > 0, 2 * Λ * T < b - a ∧
      ∃ u : ℝ × ℝ → (Fin n → ℝ),
        IsClassicalSolutionOn a b Λ T A h uBar u ∧
        ∀ v : ℝ × ℝ → (Fin n → ℝ),
          IsClassicalSolutionOn a b Λ T A h uBar v →
          ∀ p ∈ domainD a b Λ T, v p = u p := by
  have hA_raw := hA
  rw [assumptionA_def] at hA_raw
  rcases hA_raw with ⟨hn, hab, huB1, _⟩
  rcases exists_step1_constants hA with
    ⟨lam, Λ, C₁, C₂, C₃, L_der, hΛ, hC₁, hC₂, hC₃, hL_der, hAdiag, hlam1, hh1, hlb, _,
      huBC1_raw, hC2, hLip⟩
  have huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n,
      |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
      |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁ :=
    fun x hx i ↦ ⟨(huBC1_raw x hx i).2.1, (huBC1_raw x hx i).2.2⟩
  have hC3_pair : ∀ q₁ ∈ compactBox a b (constC0 a b uBar),
      ∀ q₂ ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |lam i q₁.1 q₁.2.1 q₁.2.2 - lam i q₂.1 q₂.2.1 q₂.2.2| ≤ C₃ * ‖q₁ - q₂‖ ∧
      |h q₁.1 q₁.2.1 q₁.2.2 i - h q₂.1 q₂.2.1 q₂.2.2 i| ≤ C₃ * ‖q₁ - q₂‖ :=
    fun q₁ hq₁ q₂ hq₂ i ↦ ⟨(hLip q₁ hq₁ q₂ hq₂ i).1, (hLip q₁ hq₁ q₂ hq₂ i).2.1⟩
  have hlam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      |lam i p.1 p.2.1 p.2.2 - lam i q.1 q.2.1 q.2.2| ≤ C₃ * ‖p - q‖ :=
    fun p hp q hq i ↦ (hLip p hp q hq i).1
  have hflam_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      ‖fderiv ℝ (uncurry3 (lam i)) p - fderiv ℝ (uncurry3 (lam i)) q‖ ≤ L_der * ‖p - q‖ :=
    fun p hp q hq i ↦ (hLip p hp q hq i).2.2.1
  have hfh_lip : ∀ p ∈ compactBox a b (constC0 a b uBar),
      ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
      ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p -
        fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) q‖ ≤ L_der * ‖p - q‖ :=
    fun p hp q hq i ↦ (hLip p hp q hq i).2.2.2
  rcases exists_shortTime_horizon hn hab hΛ hC₁.le hC₂ with
    ⟨T₀, hT₀_pos, hT₀_le1, hT₀_lt, hΛT₀, hTi₀⟩
  let T : ℝ := min T₀ (equiHorizon n Λ C₁ C₂ C₃)
  have hT_pos : 0 < T := lt_min hT₀_pos (equiHorizon_pos hn Λ hC₁.le hC₂ C₃)
  have hT_le_T₀ : T ≤ T₀ := min_le_left _ _
  have hT_eq : T ≤ equiHorizon n Λ C₁ C₂ C₃ := min_le_right _ _
  have hT1 : T ≤ 1 := hT_le_T₀.trans hT₀_le1
  have hT_lt : T < majorantBlowUpTime n C₁ C₂ := lt_of_le_of_lt hT_le_T₀ hT₀_lt
  have hΛT : 2 * Λ * T < b - a := by nlinarith
  have hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1 :=
    fun t ht ↦ hTi₀ t ⟨ht.1, ht.2.trans hT_le_T₀⟩
  rcases step3_uniform_convergence hn hab hΛ hC₁.le hC₂ hC₃.le hT_pos hT1 hT_lt hΛT hTi
      hlam1 hh1 huB1 hlb huBC1 hC2 hC3_pair with
    ⟨u, hu_unif, hu_cont, hu_init, hu_bound⟩
  have hequi_all := step4_equicontinuity_picardUx hn hab hΛ hC₁.le hC₂ hC₃.le hL_der.le
    hT_pos hT1 hT_lt hΛT hTi hT_eq hlam1 hh1 huB1 hlb huBC1 hC2 hlam_lip hflam_lip hfh_lip
  have hF_cont : ∀ k : ℕ, ContinuousOn (picardUx a b Λ T lam h uBar (k + 1)) (domainD a b Λ T) :=
    fun k ↦ (step2_inductive_bounds hn hab hΛ hC₁.le hC₂ hT_pos hT1 hT_lt hΛT hTi
      hlam1 hh1 huB1 hlb huBC1 hC2 (k + 1)).2.1
  have hF_bdd : ∃ M : ℝ, ∀ k : ℕ, ∀ p ∈ domainD a b Λ T,
      ‖picardUx a b Λ T lam h uBar (k + 1) p‖ ≤ M := by
    refine ⟨majorantYBar n C₁ C₂ T, fun k p hp ↦ ?_⟩
    have h1 := ((step2_inductive_bounds hn hab hΛ hC₁.le hC₂ hT_pos hT1 hT_lt hΛT hTi
      hlam1 hh1 huB1 hlb huBC1 hC2 (k + 1)).2.2.2.2.2.2.1 p hp).1
    exact h1.trans (majorantYBar_mono hn hC₁.le hC₂ (mem_domainD_iff.mp hp).1.2 hT_lt)
  have hF_equi : ∀ ε > 0, ∃ δ > 0, ∀ k : ℕ, ∀ p ∈ domainD a b Λ T, ∀ q ∈ domainD a b Λ T,
      ‖p - q‖ < δ →
        ‖picardUx a b Λ T lam h uBar (k + 1) p - picardUx a b Λ T lam h uBar (k + 1) q‖ < ε := by
    intro ε hε
    rcases hequi_all ε hε with ⟨δ, hδ, hδ_est⟩
    exact ⟨δ, hδ, fun k p hp q hq hpq ↦ hδ_est (k + 1) p hp q hq hpq⟩
  rcases exists_subseq_tendstoUniformlyOn_of_bounded_equicontinuous (isCompact_domainD hΛ.le)
      hF_cont hF_bdd hF_equi with ⟨φ, ux, hφ, hux_cont, hux_unif⟩
  have hsol : IsClassicalSolutionOn a b Λ T A h uBar u :=
    (step5_classical_solution_of_subseq hn hab hΛ hC₁.le hC₂ hC₃.le hT_pos hT1 hT_lt hΛT hTi
      hAdiag hlam1 hh1 huB1 hlb huBC1 hC2 hC3_pair hφ hu_unif hu_cont hu_init hu_bound
      hux_cont hux_unif).2.2
  have hlam_u : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n, |lam i p.1 p.2 (u p)| ≤ Λ := fun p hp i ↦ by
    have hbox : (p.1, p.2, u p) ∈ compactBox a b (constC0 a b uBar) := by
      rw [mem_compactBox_iff]
      have ht := (mem_domainD_iff.mp hp).1
      exact ⟨fst_mem_Icc_of_mem_domainD hΛ.le hp, ⟨ht.1, ht.2.trans hT1⟩, hu_bound p hp⟩
    exact hlb _ hbox i
  have huniq : ∀ v : ℝ × ℝ → (Fin n → ℝ), IsClassicalSolutionOn a b Λ T A h uBar v →
      ∀ p ∈ domainD a b Λ T, v p = u p := fun v hv ↦
    classical_solution_unique_on_domainD hΛ hΛT hAdiag hlam1 hh1 hsol hv hlam_u
  exact ⟨Λ, hΛ, T, hT_pos, hΛT, u, hsol, huniq⟩

/-! ## 5. Non-Vacuity Witness (`exists_quasilinear_hyperbolic_witness`) -/

/-- Non-vacuity witness showing that `AssumptionA` is satisfied by a genuinely nonlinear
$2 \times 2$ strictly hyperbolic quasilinear system on $[0, 1]$, namely
$\lambda_0(x, t, u) = u_0^2 + 1$, $\lambda_1(x, t, u) = -u_1^2 - 1$,
$h(x, t, u) = (u_0 u_1, x + t)$, and $\bar{u}(x) = (x, 1 - x)$, to which `local_existence`
applies. -/
theorem exists_quasilinear_hyperbolic_witness :
    ∃ (A : ℝ → ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (h : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (uBar : ℝ → (Fin 2 → ℝ)),
      AssumptionA (0 : ℝ) 1 A h uBar ∧
      (∃ u₁ u₂ : Fin 2 → ℝ, A 0 0 u₁ ≠ A 0 0 u₂) ∧
      (∃ Λ > 0, ∃ T > 0, 2 * Λ * T < (1 : ℝ) - 0 ∧
        ∃ u : ℝ × ℝ → (Fin 2 → ℝ),
          IsClassicalSolutionOn (0 : ℝ) 1 Λ T A h uBar u ∧
          ∀ v : ℝ × ℝ → (Fin 2 → ℝ),
            IsClassicalSolutionOn (0 : ℝ) 1 Λ T A h uBar v →
            ∀ p ∈ domainD (0 : ℝ) 1 Λ T, v p = u p) := by
  let lam : Fin 2 → ℝ → ℝ → (Fin 2 → ℝ) → ℝ :=
    fun i _ _ u ↦ if i = 0 then (u 0) ^ 2 + 1 else -((u 1) ^ 2) - 1
  let A : ℝ → ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := diagMatrix lam
  let h : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x t u i ↦ if i = 0 then u 0 * u 1 else x + t
  let uBar : ℝ → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then x else 1 - x
  have hproj : ∀ j : Fin 2, ContDiff ℝ 2 (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ p.2.2 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff).comp
      (contDiff_snd.comp contDiff_snd)
  have hlam2 : ∀ i : Fin 2, ContDiff ℝ 2 (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ lam i p.1 p.2.1 p.2.2) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i))
    · have h0 : (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ lam 0 p.1 p.2.1 p.2.2) =
          fun p ↦ p.2.2 0 • p.2.2 0 + 1 := by
        ext p; change (p.2.2 0) ^ 2 + 1 = p.2.2 0 • p.2.2 0 + 1; rw [smul_eq_mul, sq]
      rw [h0]
      exact ((hproj 0).smul (hproj 0)).add contDiff_const
    · have h1 : (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ lam (Fin.succ 0) p.1 p.2.1 p.2.2) =
          fun p ↦ -(p.2.2 1 • p.2.2 1) - 1 := by
        ext p; change -((p.2.2 1) ^ 2) - 1 = -(p.2.2 1 • p.2.2 1) - 1; rw [smul_eq_mul, sq]
      rw [h1]
      exact (((hproj 1).smul (hproj 1)).neg).sub contDiff_const
  have hh2 : ∀ i : Fin 2,
      ContDiff ℝ 2 (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ h p.1 p.2.1 p.2.2 i) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i))
    · have h0 : (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ h p.1 p.2.1 p.2.2 0) =
          fun p ↦ p.2.2 0 • p.2.2 1 := by
        ext p; change p.2.2 0 * p.2.2 1 = p.2.2 0 • p.2.2 1; rw [smul_eq_mul]
      rw [h0]
      exact (hproj 0).smul (hproj 1)
    · have h1 : (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ h p.1 p.2.1 p.2.2 (Fin.succ 0)) =
          fun p ↦ p.1 + p.2.1 := rfl
      rw [h1]
      exact contDiff_fst.add (contDiff_fst.comp contDiff_snd)
  have huB1 : ContDiff ℝ 1 uBar := by
    refine contDiff_pi.mpr (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i)))
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hA : AssumptionA (0 : ℝ) 1 A h uBar := by
    rw [assumptionA_def]
    refine ⟨by norm_num, by norm_num, huB1, lam, fun _ _ _ ↦ rfl, ?_,
      fun i ↦ (hlam2 i).of_le (by norm_num),
      fun i ↦ (hh2 i).of_le (by norm_num),
      fun i ↦ ((hlam2 i).fderiv_right (by norm_num)).locallyLipschitz,
      fun i ↦ ((hh2 i).fderiv_right (by norm_num)).locallyLipschitz⟩
    intro x _ t _ u
    refine Fin.cases (Fin.cases (fun _ ↦ rfl) (Fin.cases (fun hij ↦ ?_) (fun j ↦ Fin.elim0 j)))
      (Fin.cases (Fin.cases (fun hij ↦ ?_) (Fin.cases (fun _ ↦ rfl) (fun j ↦ Fin.elim0 j)))
        (fun i ↦ Fin.elim0 i))
    · exfalso
      have heq : (u 0) ^ 2 + 1 = -((u 1) ^ 2) - 1 := hij
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    · exfalso
      have heq : -((u 1) ^ 2) - 1 = (u 0) ^ 2 + 1 := hij
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hnonlin : ∃ u₁ u₂ : Fin 2 → ℝ, A 0 0 u₁ ≠ A 0 0 u₂ := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun heq ↦ ?_⟩
    have h00 := congr_fun (congr_fun heq 0) 0
    simp only [A, diagMatrix_def, Matrix.diagonal_apply_eq, lam, ↓reduceIte] at h00
    norm_num at h00
  exact ⟨A, h, uBar, hA, hnonlin, local_existence hA⟩

end Papers.arxiv_2501_09346
