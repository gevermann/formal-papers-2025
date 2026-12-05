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

public import Papers.arxiv_2501_09346.TrapezoidCalculus
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.IntegratingFactor
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Characteristic Flows and Step 2 Induction (`arXiv:2501.09346`)
Formalizes Step 2 of Theorem 0.1 (`main.tex` lines 148–201) under standard Lean axioms. -/

public section

open Set Filter Topology MeasureTheory intervalIntegral ODE Function Real Metric
open scoped Matrix BigOperators NNReal
namespace Papers.arxiv_2501_09346
/-- Global $C^1$ tangent-line extension of $g : \mathbb{R} \to \mathbb{R}$ from $[\alpha,\beta]$. -/
noncomputable def extC1 (α β : ℝ) (g g' : ℝ → ℝ) (x : ℝ) : ℝ := if x < α then g α + g' α * (x - α)
    else if β < x then g β + g' β * (x - β) else g x
/-- Defining equality for `extC1`. -/
theorem extC1_def (α β : ℝ) (g g' : ℝ → ℝ) (x : ℝ) : extC1 α β g g' x = if x < α then g α + g' α *
    (x - α) else if β < x then g β + g' β * (x - β) else g x := by rfl
/-- On $[\alpha, \beta]$, `extC1 α β g g'` coincides with $g$. -/
theorem extC1_eq_of_mem {α β x : ℝ} (g g' : ℝ → ℝ) (hx : x ∈ Icc α β) : extC1 α β g g' x = g x :=
    by
  rw [extC1_def]; split_ifs with h1 h2 <;> first | rfl | linarith [hx.1, hx.2]
/-- For $\alpha \le \beta$ and $x \le \alpha$, `extC1 α β g g' x = g α + g' α * (x - α)`. -/
private theorem extC1_eq_left {α β x : ℝ} (hαβ : α ≤ β) (g g' : ℝ → ℝ) (hx : x ≤ α) : extC1 α β g
    g' x = g α + g' α * (x - α) := by
  rw [extC1_def]; split_ifs with h1 h2 <;>
    first | rfl | linarith | (rw [le_antisymm hx (not_lt.mp h1)]; ring)
/-- For $\alpha \le \beta$ and $x \ge \beta$, `extC1 α β g g' x = g β + g' β * (x - β)`. -/
private theorem extC1_eq_right {α β x : ℝ} (hαβ : α ≤ β) (g g' : ℝ → ℝ) (hx : β ≤ x) : extC1 α β g
    g' x = g β + g' β * (x - β) := by
  rw [extC1_def]; split_ifs with h1 h2 <;>
    first | rfl | linarith | (rw [le_antisymm (not_lt.mp h2) hx]; ring)
/-- Every $x \in \mathbb{R}$ has derivative `g' (projIcc α β hαβ x)` for `extC1 α β g g'`. -/
theorem hasDerivAt_extC1 {α β : ℝ} (hαβ : α ≤ β) {g g' : ℝ → ℝ} (hg : ∀ x ∈ Icc α β,
    HasDerivWithinAt g (g' x) (Icc α β) x) (x : ℝ) : HasDerivAt (extC1 α β g g') (g' (projIcc α β
    hαβ x)) x := by
  have hll : ∀ z : ℝ, HasDerivAt (fun y ↦ g α + g' α * (y - α)) (g' α) z := fun z ↦
    ((((hasDerivAt_id' z).sub_const α).const_mul (g' α)).const_add (g α)).congr_deriv (mul_one _);
    have hrl : ∀ z : ℝ, HasDerivAt (fun y ↦ g β + g' β * (y - β)) (g' β) z := fun z ↦
    ((((hasDerivAt_id' z).sub_const β).const_mul (g' β)).const_add (g β)).congr_deriv (mul_one _);
    rcases lt_or_ge x α with hlt_a | hge_a
  · have hproj : (projIcc α β hαβ x : ℝ) = α :=
      (by rw [coe_projIcc, min_eq_right (hlt_a.le.trans hαβ), max_eq_left hlt_a.le]); rw [hproj];
      refine (hll x).congr_of_eventuallyEq ?_; filter_upwards [Iio_mem_nhds hlt_a] with y hy; exact
      extC1_eq_left hαβ g g' hy.le
  · rcases lt_or_ge β x with hlt_b | hle_b
    · have hproj : (projIcc α β hαβ x : ℝ) = β :=
        (by rw [coe_projIcc, min_eq_left hlt_b.le, max_eq_right hαβ]); rw [hproj]; refine (hrl
        x).congr_of_eventuallyEq ?_; filter_upwards [Ioi_mem_nhds hlt_b] with y hy; exact
        extC1_eq_right hαβ g g' hy.le
    · have hx_mem : x ∈ Icc α β := ⟨hge_a, hle_b⟩; have hproj : (projIcc α β hαβ x : ℝ) = x :=
        congrArg Subtype.val (projIcc_of_mem hαβ hx_mem); rw [hproj]; have hd_Icc :
        HasDerivWithinAt (extC1 α β g g') (g' x) (Icc α β) x := (hg x hx_mem).congr (fun y hy ↦
        extC1_eq_of_mem g g' hy) (extC1_eq_of_mem g g' hx_mem); rcases eq_or_lt_of_le hαβ with
        hα_eq_β | hα_lt_β
      · subst hα_eq_β; have h_all : ∀ y : ℝ, extC1 α α g g' y = g α + g' α * (y - α) := fun y ↦
          (le_total y α).elim (extC1_eq_left le_rfl g g') (extC1_eq_right le_rfl g g'); have hx_eq
          := le_antisymm hx_mem.2 hx_mem.1; rw [hx_eq]; exact (hll α).congr_of_eventuallyEq
          (Eventually.of_forall h_all)
      · rcases eq_or_lt_of_le hge_a with hα_eq_x | hα_lt_x
        · rw [← hα_eq_x] at hd_Icc ⊢; have hd_Iic : HasDerivWithinAt (extC1 α β g g') (g' α) (Iic
            α) α := (hll α).hasDerivWithinAt.congr (fun y hy ↦ extC1_eq_left hαβ g g' hy)
            (extC1_eq_left hαβ g g' le_rfl); have hd_Ici : HasDerivWithinAt (extC1 α β g g') (g' α)
            (Ici α) α := (by
            refine hd_Icc.mono_of_mem_nhdsWithin ?_; filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Iio_mem_nhds hα_lt_β)] with y hy1 hy2; exact ⟨hy1, hy2.le⟩); rw
            [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := α)]; exact hd_Iic.union hd_Ici
        · rcases eq_or_lt_of_le hle_b with hx_eq_β | hx_lt_β
          · rw [hx_eq_β] at hd_Icc ⊢; have hd_Ici : HasDerivWithinAt (extC1 α β g g') (g' β) (Ici
              β) β := (hrl β).hasDerivWithinAt.congr (fun y hy ↦ extC1_eq_right hαβ g g' hy)
              (extC1_eq_right hαβ g g' le_rfl); have hd_Iic : HasDerivWithinAt (extC1 α β g g') (g'
              β) (Iic β) β := (by
              refine hd_Icc.mono_of_mem_nhdsWithin ?_; filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Ioi_mem_nhds hα_lt_β)] with y hy1 hy2; exact ⟨hy2.le, hy1⟩); rw
              [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := β)]; exact hd_Iic.union hd_Ici
          · exact hd_Icc.hasDerivAt (Icc_mem_nhds hα_lt_x hx_lt_β)
/-- `extC1 α β g g'` is $C^1$ on $\mathbb{R}$ when $g'$ is continuous on $[\alpha, \beta]$. -/
theorem contDiff_one_extC1 {α β : ℝ} (hαβ : α ≤ β) {g g' : ℝ → ℝ} (hg' : ContinuousOn g' (Icc α β))
    (hg : ∀ x ∈ Icc α β, HasDerivWithinAt g (g' x) (Icc α β) x) : ContDiff ℝ 1 (extC1 α β g g') ∧ ∀
    x : ℝ, deriv (extC1 α β g g') x = g' (projIcc α β hαβ x) := by
  have hderiv := fun x ↦ (hasDerivAt_extC1 hαβ hg x).deriv; refine ⟨contDiff_one_iff_deriv.mpr ⟨fun
    x ↦ (hasDerivAt_extC1 hαβ hg x).differentiableAt, ?_⟩, hderiv⟩; have heq := funext hderiv; rw
    [heq]; exact hg'.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hαβ)))
    fun x ↦ (projIcc α β hαβ x).2
/-- Global Lipschitz bound for `extC1 α β g g'` when $|g'(x)| \le K$ on $[\alpha, \beta]$. -/
theorem abs_extC1_sub_le {α β K : ℝ} (hαβ : α ≤ β) {g g' : ℝ → ℝ} (hg : ∀ x ∈ Icc α β,
    HasDerivWithinAt g (g' x) (Icc α β) x) (hK : ∀ x ∈ Icc α β, |g' x| ≤ K) (x y : ℝ) : |extC1 α β
    g g' x - extC1 α β g g' y| ≤ K * |x - y| := by
  have hdiff := fun z ↦ (hasDerivAt_extC1 hαβ hg z).differentiableAt; have hbound : ∀ z : ℝ, ‖deriv
    (extC1 α β g g') z‖ ≤ K := fun z ↦
    (by rw [norm_eq_abs, (hasDerivAt_extC1 hαβ hg z).deriv]; exact hK _ (projIcc α β hαβ z).2);
    simpa only [norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff
    z) (fun z _ ↦ hbound z) (mem_univ y) (mem_univ x)
/-- If $z \in \mathrm{uIcc}\; u\; v$, then $|z - u| \le |v - u|$. -/
private theorem abs_sub_left_le_uIcc {u v z : ℝ} (hz : z ∈ uIcc u v) : |z - u| ≤ |v - u| := by
  rcases le_total u v with h | h
  · rw [uIcc_of_le h] at hz; rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr
      h)]; linarith [hz.2]
  · rw [uIcc_of_ge h] at hz; rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr
      h)]; linarith [hz.1]
/-- Spatial derivative of a 1D nonautonomous ODE flow `x ↦ nonautFlow F a b t₀ x t`. -/
theorem hasDerivAt_nonautFlow_init_real {F F_x : ℝ → ℝ → ℝ} {a b K t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) (hFc : ContinuousOn (uncurry F) (Icc a b ×ˢ univ)) (hFxc : ContinuousOn
    (uncurry F_x) (Icc a b ×ˢ univ)) (hFd : ∀ s ∈ Icc a b, ∀ x : ℝ, HasDerivAt (F s) (F_x s x) x)
    (hFxb : ∀ s ∈ Icc a b, ∀ x : ℝ, |F_x s x| ≤ K) (x₀ : ℝ) : HasDerivAt (fun x ↦ nonautFlow F a b
    t₀ x t) (Real.exp (∫ s in t₀..t, F_x s (nonautFlow F a b t₀ x₀ s))) x₀ := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hFxb t₀ ht₀ x₀); have hab := ht₀.1.trans ht₀.2; have
    hFlip : ∀ s ∈ Icc a b, ∀ x y : ℝ, ‖F s x - F s y‖ ≤ K * ‖x - y‖ := fun s hs x y ↦ (by
    simpa only [norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ (hFd s
      hs z).differentiableAt) (fun z _ ↦
      (by rw [norm_eq_abs, (hFd s hs z).deriv]; exact hFxb s hs z)) (mem_univ y) (mem_univ x)); let
    Φ : ℝ → ℝ → ℝ := fun x s ↦ nonautFlow F a b t₀ x s; have hΦc : ∀ x : ℝ, ContinuousOn (Φ x) (Icc
    a b) := fun x ↦ continuousOn_nonautFlow ht₀ hFc hFlip x; let g : ℝ → ℝ := fun s ↦ F_x s (Φ x₀
    s); have hgc : ContinuousOn g (Icc a b) := hFxc.comp (continuousOn_id.prodMk (hΦc x₀)) fun s hs
    ↦ ⟨hs, mem_univ _⟩; let J : ℝ → ℝ := forwardIntegratingFactor t₀ g 0 1; have hJ_eq : ∀ s : ℝ, J
    s = Real.exp (∫ ξ in t₀..s, g ξ) := fun s ↦ (by simp [J]); have hJc : ContinuousOn J (Icc a b)
    := continuousOn_forwardIntegratingFactor ordConnected_Icc ht₀ hgc continuousOn_const 1; let Δ :
    ℝ → ℝ → ℝ := fun x s ↦ Φ x s - Φ x₀ s - (x - x₀) * J s; let R : ℝ → ℝ → ℝ := fun x τ ↦ F τ (Φ x
    τ) - F τ (Φ x₀ τ) - g τ * (Φ x τ - Φ x₀ τ); have hΔ_eq : ∀ x : ℝ, Δ x t = ∫ τ in t₀..t,
    Real.exp (∫ ξ in τ..t, g ξ) * R x τ := fun x ↦ (by
    have hsab := uIcc_subset_Icc ht₀ ht; have hRc : ContinuousOn (R x) (Icc a b) := (by
      have h1 : ContinuousOn (fun τ ↦ F τ (Φ x τ)) (Icc a b) := hFc.comp (continuousOn_id.prodMk
        (hΦc x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩; have h2 : ContinuousOn (fun τ ↦ F τ (Φ x₀ τ)) (Icc a
        b) := hFc.comp (continuousOn_id.prodMk (hΦc x₀)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩; exact (h1.sub
        h2).sub (hgc.mul ((hΦc x).sub (hΦc x₀)))); have hΔc : ContinuousOn (Δ x) (Icc a b) := ((hΦc
      x).sub (hΦc x₀)).sub (continuousOn_const.mul hJc); have hΔi : ∀ s ∈ uIcc t₀ t, Δ x s = 0 + ∫
      τ in t₀..s, (g τ * Δ x τ + R x τ) := fun s hs ↦ (by
      have hs_ab := hsab hs; have hsub_s := uIcc_subset_Icc ht₀ hs_ab; have hΦx :=
        nonautFlow_eq_integral ht₀ hFc hFlip x hs_ab; have hΦx₀ := nonautFlow_eq_integral ht₀ hFc
        hFlip x₀ hs_ab; have hJs := forwardIntegratingFactor_integralEq_uIcc (h := (0 : ℝ → ℝ))
        (hgc.mono hsub_s).intervalIntegrable (intervalIntegrable_const (c := (0 : ℝ))) 1 s
        right_mem_uIcc; have hint1 : IntervalIntegrable (fun τ ↦ F τ (Φ x τ)) volume t₀ s :=
        ((hFc.comp (continuousOn_id.prodMk (hΦc x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono
        hsub_s).intervalIntegrable; have hint2 : IntervalIntegrable (fun τ ↦ F τ (Φ x₀ τ)) volume
        t₀ s := ((hFc.comp (continuousOn_id.prodMk (hΦc x₀)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono
        hsub_s).intervalIntegrable; have hintJ : IntervalIntegrable (fun τ ↦ g τ * J τ) volume t₀ s
        := ((hgc.mul hJc).mono hsub_s).intervalIntegrable; have hcomb : (∫ τ in t₀..s, F τ (Φ x τ))
        - (∫ τ in t₀..s, F τ (Φ x₀ τ)) - (x - x₀) * (∫ τ in t₀..s, g τ * J τ) = ∫ τ in t₀..s, (g τ
        * Δ x τ + R x τ) := (by
        rw [← intervalIntegral.integral_const_mul, ← integral_sub hint1 hint2, ← integral_sub
          (hint1.sub hint2) (hintJ.const_mul (x - x₀))]; refine integral_congr fun τ _ ↦ ?_; dsimp
          only [Δ, R]; ring); dsimp only [Δ, Φ]; have hJs' : J s = 1 + ∫ τ in t₀..s, g τ * J τ :=
        (by simpa only [Pi.zero_apply, add_zero] using hJs); rw [hΦx, hΦx₀, hJs']; linarith
        [hcomb]); have hsol := eq_forwardIntegratingFactor_of_integralEq_uIcc (hgc.mono
      hsab).intervalIntegrable (hRc.mono hsab).intervalIntegrable ((hgc.mul hΔc).mono
      hsab).intervalIntegrable hΔi t right_mem_uIcc; simpa only [forwardIntegratingFactor_apply,
      zero_mul, zero_add] using hsol); rw [← hJ_eq t, hasDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]; intro c hc; let E_K : ℝ := Real.exp (K * (b - a)); have hEK0 : 0 <
    E_K := Real.exp_pos _; let T_len : ℝ := b - a + 1; have hT0 : 0 < T_len := (by linarith); let ε
    : ℝ := c / (T_len * E_K * E_K); have hε0 : 0 < ε := (by positivity); let G : Icc a b × ℝ → ℝ :=
    fun p ↦ F_x p.1.1 p.2; have hGc : Continuous G := hFxc.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun p ↦ ⟨p.1.2, mem_univ
    _⟩; let γ₀ : Icc a b → ℝ := fun τ ↦ Φ x₀ τ.1; have hγ0c : Continuous γ₀ := (hΦc
    x₀).comp_continuous continuous_subtype_val fun τ ↦ τ.2; have hct : IsCompact (range fun τ : Icc
    a b ↦ (τ, γ₀ τ)) := isCompact_range (continuous_id.prodMk hγ0c); obtain ⟨δ₁, hδ10, hδ₁⟩ :=
    mem_uniformity_dist.mp <| hct.uniformContinuousAt_of_continuousAt G (fun _ _ ↦
    hGc.continuousAt) (dist_mem_uniformity hε0); let δ : ℝ := δ₁ / E_K; have hδ0 : 0 < δ := div_pos
    hδ10 hEK0; filter_upwards [ball_mem_nhds x₀ hδ0] with x hx; rw [mem_ball, Real.dist_eq] at hx;
    have hΔ_rewrite : Φ x t - Φ x₀ t - (x - x₀) • J t = Δ x t := (by simp [Δ, smul_eq_mul]); rw
    [hΔ_rewrite, hΔ_eq x, norm_eq_abs, ← norm_eq_abs]; have hRb : ∀ τ ∈ uIcc t₀ t, ‖Real.exp (∫ ξ
    in τ..t, g ξ) * R x τ‖ ≤ E_K * (ε * E_K * |x - x₀|) := fun τ hτ ↦ (by
    have hτ_ab : τ ∈ Icc a b := uIcc_subset_Icc ht₀ ht hτ; have hexp : Real.exp (∫ ξ in τ..t, g ξ)
      ≤ E_K := (by
      refine Real.exp_le_exp.mpr ?_; have habs : |∫ ξ in τ..t, g ξ| ≤ K * |t - τ| := (by
        rw [← norm_eq_abs]; exact norm_integral_le_of_norm_le_const fun ξ hξ ↦
          (by rw [norm_eq_abs]; exact hFxb ξ (uIcc_subset_Icc hτ_ab ht (uIoc_subset_uIcc hξ)) _));
        have hlen : |t - τ| ≤ b - a :=
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hτ_ab.1, hτ_ab.2]); exact
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hlen hK))); have hΦd : |Φ x τ
      - Φ x₀ τ| ≤ |x - x₀| * E_K := (by
      have hd := dist_nonautFlow_self_le ht₀ hτ_ab hFc hFlip x x₀; rw [Real.dist_eq, Real.dist_eq]
        at hd; have hlen : |τ - t₀| ≤ b - a :=
        (by rw [abs_le]; constructor <;> linarith [ht₀.1, ht₀.2, hτ_ab.1, hτ_ab.2]); exact hd.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hK))
        (abs_nonneg _))); have hΦ_lt : |Φ x τ - Φ x₀ τ| < δ₁ := hΦd.trans_lt
      ((mul_lt_mul_of_pos_right hx hEK0).trans_eq (div_mul_cancel₀ δ₁ hEK0.ne')); have hR_le : |R x
      τ| ≤ ε * |Φ x τ - Φ x₀ τ| := (by
      let φ : ℝ → ℝ := fun y ↦ F τ y - g τ * y; have hφd : ∀ z : ℝ, HasDerivAt φ (F_x τ z - g τ) z
        := fun z ↦ ((hFd τ hτ_ab z).sub ((hasDerivAt_id' z).const_mul (g τ))).congr_deriv
        (by ring); have hφb : ∀ z ∈ uIcc (Φ x₀ τ) (Φ x τ), ‖deriv φ z‖ ≤ ε := fun z hz ↦ (by
        rw [norm_eq_abs, (hφd z).deriv]; have hz_lt := (abs_sub_left_le_uIcc hz).trans_lt hΦ_lt;
          have hpair : dist ((⟨τ, hτ_ab⟩ : Icc a b), γ₀ ⟨τ, hτ_ab⟩) ((⟨τ, hτ_ab⟩ : Icc a b), z) <
          δ₁ := (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_sub_comm]; exact
            hz_lt); have hlt : dist (G (⟨τ, hτ_ab⟩, γ₀ ⟨τ, hτ_ab⟩)) (G (⟨τ, hτ_ab⟩, z)) < ε := hδ₁
          hpair (mem_range_self (f := fun r : Icc a b ↦ (r, γ₀ r)) ⟨τ, hτ_ab⟩); rw [Real.dist_eq,
          abs_sub_comm] at hlt; exact hlt.le); have hcu : Convex ℝ (uIcc (Φ x₀ τ) (Φ x τ)) :=
        convex_Icc _ _; have hmvt := hcu.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ (hφd
        z).differentiableAt) hφb left_mem_uIcc right_mem_uIcc; have heq_R : φ (Φ x τ) - φ (Φ x₀ τ)
        = R x τ := (by dsimp only [φ, R]; ring); simpa only [heq_R, norm_eq_abs] using hmvt); rw
      [norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; refine mul_le_mul hexp (hR_le.trans ?_)
      (abs_nonneg _) hEK0.le; exact (mul_le_mul_of_nonneg_left hΦd hε0.le).trans_eq (by ring));
    have hint_le := norm_integral_le_of_norm_le_const (fun τ hτ ↦ hRb τ (uIoc_subset_uIcc hτ));
    have hlen : |t - t₀| ≤ T_len := (by
    have h1 : |t - t₀| ≤ b - a :=
      (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]); linarith); refine
    (hint_le.trans (mul_le_mul_of_nonneg_left hlen (by positivity))).trans_eq ?_; have h1 : E_K *
    (ε * E_K * |x - x₀|) * T_len = (T_len * E_K * E_K) * ε * |x - x₀| := (by ring); rw [h1,
    norm_eq_abs]; dsimp only [ε]; rw [mul_div_cancel₀ c (by positivity)]
/-- Initial-time derivative of the 1D ODE flow `u ↦ nonautFlow F a b u x₀ t`. -/
private theorem hasDerivWithinAt_flow_initTime {F F_x : ℝ → ℝ → ℝ} {a b K t₀ t : ℝ} (ht₀ : t₀ ∈ Icc
    a b) (ht : t ∈ Icc a b) (hFc : ContinuousOn (uncurry F) (Icc a b ×ˢ univ)) (hFxc : ContinuousOn
    (uncurry F_x) (Icc a b ×ˢ univ)) (hFd : ∀ s ∈ Icc a b, ∀ x : ℝ, HasDerivAt (F s) (F_x s x) x)
    (hFxb : ∀ s ∈ Icc a b, ∀ x : ℝ, |F_x s x| ≤ K) (x₀ : ℝ) : HasDerivWithinAt (fun u ↦ nonautFlow
    F a b u x₀ t) (-F t₀ x₀ * Real.exp (∫ s in t₀..t, F_x s (nonautFlow F a b t₀ x₀ s))) (Icc a b)
    t₀ := by
  have hFlip : ∀ s ∈ Icc a b, ∀ x y : ℝ, ‖F s x - F s y‖ ≤ K * ‖x - y‖ := fun s hs x y ↦ (by
    simpa only [norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ (hFd s
      hs z).differentiableAt) (fun z _ ↦
      (by rw [norm_eq_abs, (hFd s hs z).deriv]; exact hFxb s hs z)) (mem_univ y) (mem_univ x));
    have hdx := hasDerivAt_nonautFlow_init_real ht₀ ht hFc hFxc hFd hFxb x₀; have hdt :=
    ODE.hasDerivWithinAt_nonautFlow_initTime ht₀ ht hFc hFlip hdx.differentiableAt; refine
    hdt.congr_deriv ?_; rw [hdx.hasFDerivAt.fderiv]; simp [smul_eq_mul]
/-- Joint continuity of `(x, t₀, s) ↦ nonautFlow F a b t₀ x s` on $\mathbb{R} \times [a, b]^2$. -/
private theorem continuousOn_nonautFlow_joint {F : ℝ → ℝ → ℝ} {a b K : ℝ} (hFc : ContinuousOn
    (uncurry F) (Icc a b ×ˢ univ)) (hFlip : ∀ s ∈ Icc a b, ∀ x y : ℝ, ‖F s x - F s y‖ ≤ K * ‖x -
    y‖) : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ nonautFlow F a b p.2.1 p.1 p.2.2) (univ ×ˢ (Icc a b ×ˢ
    Icc a b)) := by
  intro q hq; rcases q with ⟨x₂, t₂, s₂⟩; have ht₂ : t₂ ∈ Icc a b := hq.2.1; have hs₂ : s₂ ∈ Icc a
    b := hq.2.2; have hab := ht₂.1.trans ht₂.2; let K' : ℝ := max K 0; have hK' : 0 ≤ K' :=
    le_max_right K 0; have hFlip' : ∀ s ∈ Icc a b, ∀ x y : ℝ, ‖F s x - F s y‖ ≤ K' * ‖x - y‖ := fun
    s hs x y ↦ (hFlip s hs x y).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg
    _)); let E_K : ℝ := Real.exp (K' * (b - a)); have hγ2c : ContinuousOn (nonautFlow F a b t₂ x₂)
    (Icc a b) := continuousOn_nonautFlow ht₂ hFc hFlip x₂; let U : ℝ × ℝ × ℝ → ℝ := fun p ↦ |p.1 -
    x₂| * E_K + |x₂ - nonautFlow F a b t₂ x₂ p.2.1| * E_K + |nonautFlow F a b t₂ x₂ p.2.2 -
    nonautFlow F a b t₂ x₂ s₂|; have hUc : ContinuousWithinAt U (univ ×ˢ (Icc a b ×ˢ Icc a b)) (x₂,
    t₂, s₂) := (by
    have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ |p.1 - x₂| * E_K) (univ ×ˢ (Icc a b ×ˢ Icc a b)) :=
      ((continuous_fst.sub continuous_const).abs.mul continuous_const).continuousOn; have h2 :
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ |x₂ - nonautFlow F a b t₂ x₂ p.2.1| * E_K) (univ ×ˢ (Icc a
      b ×ˢ Icc a b)) := (by
      have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ nonautFlow F a b t₂ x₂ p.2.1) (univ ×ˢ (Icc a b
        ×ˢ Icc a b)) := hγ2c.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp ↦
        hp.2.1; exact ((continuousOn_const.sub hc).abs.mul continuousOn_const)); have h3 :
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ |nonautFlow F a b t₂ x₂ p.2.2 - nonautFlow F a b t₂ x₂ s₂|)
      (univ ×ˢ (Icc a b ×ˢ Icc a b)) := (by
      have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ nonautFlow F a b t₂ x₂ p.2.2) (univ ×ˢ (Icc a b
        ×ˢ Icc a b)) := hγ2c.comp (continuous_snd.comp continuous_snd).continuousOn fun p hp ↦
        hp.2.2; exact (hc.sub continuousOn_const).abs); exact ((h1.add h2).add h3) (x₂, t₂, s₂)
      hq); have hU0 : U (x₂, t₂, s₂) = 0 := (by simp [U, nonautFlow_init F ht₂ x₂]); have hbound :
    ∀ p ∈ univ ×ˢ (Icc a b ×ˢ Icc a b), dist (nonautFlow F a b p.2.1 p.1 p.2.2) (nonautFlow F a b
    t₂ x₂ s₂) ≤ U p := (by
    rintro ⟨x₁, t₁, s₁⟩ ⟨_, ht₁, hs₁⟩; rw [Real.dist_eq]; have hlen1 : |s₁ - t₁| ≤ b - a :=
      (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, ht₁.1, ht₁.2]); have hd1 :
      |nonautFlow F a b t₁ x₁ s₁ - nonautFlow F a b t₁ x₂ s₁| ≤ |x₁ - x₂| * E_K := (by
      have hd := dist_nonautFlow_self_le ht₁ hs₁ hFc hFlip' x₁ x₂; rw [Real.dist_eq, Real.dist_eq]
        at hd; exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hlen1 hK')) (abs_nonneg _))); have hd2 : |nonautFlow F a b t₁ x₂
      s₁ - nonautFlow F a b t₂ x₂ s₁| ≤ |x₂ - nonautFlow F a b t₂ x₂ t₁| * E_K := (by
      have hcomp := nonautFlow_comp ht₂ ht₁ hs₁ hFc hFlip' x₂; rw [← hcomp]; have hd :=
        dist_nonautFlow_self_le ht₁ hs₁ hFc hFlip' x₂ (nonautFlow F a b t₂ x₂ t₁); rw
        [Real.dist_eq, Real.dist_eq] at hd; exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen1 hK')) (abs_nonneg _))); have htri1 :=
      abs_sub_le (nonautFlow F a b t₁ x₁ s₁) (nonautFlow F a b t₁ x₂ s₁) (nonautFlow F a b t₂ x₂
      s₂); have htri2 := abs_sub_le (nonautFlow F a b t₁ x₂ s₁) (nonautFlow F a b t₂ x₂ s₁)
      (nonautFlow F a b t₂ x₂ s₂); dsimp only [U]; linarith); rw [ContinuousWithinAt,
    tendsto_iff_dist_tendsto_zero]; refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hbound)) ?_; simpa only [hU0] using
    hUc.tendsto
/-- Continuity of a parametric interval integral `p ↦ ∫ τ in a_fn p..b_fn p, f p τ`. -/
private theorem continuousOn_param_integral {P : Type*} [TopologicalSpace P] {S : Set P} {T : ℝ}
    (hT : 0 ≤ T) {a_fn b_fn : P → ℝ} {f : P → ℝ → ℝ} (ha : ContinuousOn a_fn S) (hb : ContinuousOn
    b_fn S) (ha_mem : MapsTo a_fn S (Icc 0 T)) (hb_mem : MapsTo b_fn S (Icc 0 T)) (hf :
    ContinuousOn (uncurry f) (S ×ˢ Icc 0 T)) : ContinuousOn (fun p ↦ ∫ τ in a_fn p..b_fn p, f p τ)
    S := by
  rw [continuousOn_iff_continuous_domRestrict]; let g : S → ℝ → ℝ := fun p τ ↦ f p.1 (projIcc 0 T
    hT τ); have hgc : Continuous (uncurry g) := hf.comp_continuous ((continuous_subtype_val.comp
    continuous_fst).prodMk (continuous_subtype_val.comp ((continuous_projIcc (h := hT)).comp
    continuous_snd))) fun q ↦ ⟨q.1.2, (projIcc 0 T hT q.2).2⟩; have hac : Continuous (S.domRestrict
    a_fn) := continuousOn_iff_continuous_domRestrict.mp ha; have hbc : Continuous (S.domRestrict
    b_fn) := continuousOn_iff_continuous_domRestrict.mp hb; have h1 : Continuous (fun p : S ↦ ∫ τ
    in (0 : ℝ)..b_fn p.1, g p τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hgc hbc; have h2 :
    Continuous (fun p : S ↦ ∫ τ in (0 : ℝ)..a_fn p.1, g p τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hgc hac; refine (h1.sub
    h2).congr fun p ↦ ?_; have hg_p : Continuous (g p) := hgc.comp (continuous_const.prodMk
    continuous_id); have hsplit := integral_add_adjacent_intervals (hg_p.intervalIntegrable (μ :=
    volume) 0 (a_fn p.1)) (hg_p.intervalIntegrable (μ := volume) (a_fn p.1) (b_fn p.1)); have
    hcongr : ∫ τ in a_fn p.1..b_fn p.1, g p τ = ∫ τ in a_fn p.1..b_fn p.1, f p.1 τ :=
    integral_congr fun τ hτ ↦ (by
    have hτ_mem : τ ∈ Icc 0 T := uIcc_subset_Icc (ha_mem p.2) (hb_mem p.2) hτ; have hproj :=
      congrArg Subtype.val (projIcc_of_mem hT hτ_mem); simp [g, hproj]); dsimp only
    [domRestrict_apply, Pi.sub_apply]; linarith [hsplit, hcongr]
/-- Differentiation under the integral sign on a compact interval $[\alpha, \beta]$. -/
private theorem hasDerivWithinAt_integral_Icc {α β t x : ℝ} (ht : 0 ≤ t) {ψ ψ' : ℝ → ℝ → ℝ} (hx : x
    ∈ Icc α β) (hψ : ContinuousOn (uncurry ψ) (Icc α β ×ˢ Icc 0 t)) (hψ' : ContinuousOn (uncurry
    ψ') (Icc α β ×ˢ Icc 0 t)) (hderiv : ∀ y ∈ Icc α β, ∀ τ ∈ Icc 0 t, HasDerivWithinAt (fun z ↦ ψ z
    τ) (ψ' y τ) (Icc α β) y) : HasDerivWithinAt (fun y ↦ ∫ τ in (0 : ℝ)..t, ψ y τ) (∫ τ in (0 :
    ℝ)..t, ψ' x τ) (Icc α β) x := by
  have hψc : ∀ y ∈ Icc α β, ContinuousOn (ψ y) (Icc 0 t) := fun y hy ↦ hψ.comp
    (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hy, hτ⟩; have hψ'c : ∀ y ∈ Icc α β,
    ContinuousOn (ψ' y) (Icc 0 t) := fun y hy ↦ hψ'.comp (continuousOn_const.prodMk
    continuousOn_id) fun τ hτ ↦ ⟨hy, hτ⟩; rw [hasDerivWithinAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]; intro c hc; let ε : ℝ := c / (t + 1); have hε0 : 0 < ε := div_pos
    hc (by linarith); have hK : IsCompact (Icc α β ×ˢ Icc 0 t) := isCompact_Icc.prod isCompact_Icc;
    have hunif : UniformContinuousOn (uncurry ψ') (Icc α β ×ˢ Icc 0 t) :=
    hK.uniformContinuousOn_of_continuous hψ'; rcases uniformContinuousOn_iff.mp hunif ε hε0 with
    ⟨δ, hδ0, hδ⟩; filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x hδ0)]
    with y hy hy_dist; rw [mem_ball, Real.dist_eq] at hy_dist; have hus := (convex_Icc α
    β).ordConnected.uIcc_subset hx hy; have hint_y : IntervalIntegrable (ψ y) volume 0 t := (hψc y
    hy).intervalIntegrable_of_Icc ht; have hint_x : IntervalIntegrable (ψ x) volume 0 t := (hψc x
    hx).intervalIntegrable_of_Icc ht; have hint_x' : IntervalIntegrable (ψ' x) volume 0 t := (hψ'c
    x hx).intervalIntegrable_of_Icc ht; have hcomb : (∫ τ in (0 : ℝ)..t, ψ y τ) - (∫ τ in (0 :
    ℝ)..t, ψ x τ) - (y - x) • (∫ τ in (0 : ℝ)..t, ψ' x τ) = ∫ τ in (0 : ℝ)..t, (ψ y τ - ψ x τ - (y
    - x) * ψ' x τ) := (by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, ← integral_sub hint_y hint_x, ←
      integral_sub (hint_y.sub hint_x) (hint_x'.const_mul (y - x))]); rw [hcomb]; have hbound : ∀ τ
    ∈ Icc 0 t, ‖ψ y τ - ψ x τ - (y - x) * ψ' x τ‖ ≤ ε * |y - x| := fun τ hτ ↦ (by
    let φ : ℝ → ℝ := fun z ↦ ψ z τ - z * ψ' x τ; have hφd : ∀ z ∈ uIcc x y, HasDerivWithinAt φ (ψ'
      z τ - ψ' x τ) (uIcc x y) z := fun z hz ↦ (((hderiv z (hus hz) τ hτ).mono hus).sub
      (((hasDerivAt_id' z).hasDerivWithinAt (s := uIcc x y)).mul_const (ψ' x τ))).congr_deriv
      (by ring); have hφb : ∀ z ∈ uIcc x y, ‖ψ' z τ - ψ' x τ‖ ≤ ε := fun z hz ↦ (by
      have hz_lt := (abs_sub_left_le_uIcc hz).trans_lt hy_dist; have hdl : dist (z, τ) (x, τ) < δ
        := (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hz_lt);
        have hlt := hδ (z, τ) ⟨hus hz, hτ⟩ (x, τ) ⟨hx, hτ⟩ hdl; rw [Real.dist_eq, ← norm_eq_abs]
        at hlt; exact hlt.le); have hconv : Convex ℝ (uIcc x y) := convex_Icc _ _; have hmvt :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz ↦ hφd z hz) hφb left_mem_uIcc
      right_mem_uIcc; have heq : φ y - φ x = ψ y τ - ψ x τ - (y - x) * ψ' x τ :=
      (by dsimp only [φ]; ring); simpa only [heq, norm_eq_abs] using hmvt); have hint_le :=
    norm_integral_le_of_norm_le_const fun τ hτ ↦ (by
    have hτ' : τ ∈ Icc 0 t := (by rw [← uIcc_of_le ht]; exact uIoc_subset_uIcc hτ); exact hbound τ
      hτ'); rw [sub_zero, abs_of_nonneg ht] at hint_le; rw [norm_eq_abs]; refine (hint_le.trans
    (mul_le_mul_of_nonneg_left (by linarith : t ≤ t + 1) (by positivity))).trans_eq ?_; have h1 : ε
    * |y - x| * (t + 1) = (ε * (t + 1)) * |y - x| := (by ring); rw [h1]; dsimp only [ε]; rw
    [div_mul_cancel₀ c (by linarith), norm_eq_abs]
/-- Compact time triangle $\{(u, \tau) \in \mathbb{R}^2 : 0 \le \tau \le u \le t\}$. -/
private def timeTri (t : ℝ) : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ t}
/-- Compactness of `timeTri t`. -/
private theorem isCompact_timeTri (t : ℝ) : IsCompact (timeTri t) := by
  have hclosed : IsClosed (timeTri t) := (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst
    continuous_const)); refine ((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod (isCompact_Icc (a :=
    (0 : ℝ)) (b := t))).of_isClosed_subset hclosed ?_; rintro ⟨u, τ⟩ ⟨h1, h2, h3⟩; exact ⟨⟨h1.trans
    h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
/-- Variable-upper-limit Leibniz rule on the compact time triangle `timeTri t`. -/
private theorem hasDerivWithinAt_integral_tri {t r : ℝ} (hr : r ∈ Icc 0 t) {ψ ψ' : ℝ → ℝ → ℝ} (hψ :
    ContinuousOn (uncurry ψ) (timeTri t)) (hψ' : ContinuousOn (uncurry ψ') (timeTri t)) (hderiv : ∀
    τ ∈ Icc 0 t, ∀ u ∈ Icc τ t, HasDerivWithinAt (fun v ↦ ψ v τ) (ψ' u τ) (Icc τ t) u) :
    HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, ψ s τ) (ψ r r + ∫ τ in (0 : ℝ)..r, ψ' r τ) (Icc 0
    t) r := by
  have ht := hr.1.trans hr.2; have hψs : ∀ s ∈ Icc 0 t, ContinuousOn (ψ s) (Icc 0 s) := fun s hs ↦
    hψ.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hτ.1, hτ.2, hs.2⟩; have hψ's :
    ∀ s ∈ Icc 0 t, ContinuousOn (ψ' s) (Icc 0 s) := fun s hs ↦ hψ'.comp (continuousOn_const.prodMk
    continuousOn_id) fun τ hτ ↦ ⟨hτ.1, hτ.2, hs.2⟩; have hK : IsCompact (timeTri t) :=
    isCompact_timeTri t; obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hψ'; let M : ℝ := max
    M₀ 0 + 1; have hM0 : 0 < M := (by positivity); have hψ'b : ∀ q ∈ timeTri t, |ψ' q.1 q.2| ≤ M :=
    fun q hq ↦ (by
    have h1 := hM₀ q hq; rw [norm_eq_abs] at h1; exact h1.trans ((le_max_left M₀ 0).trans
      (by linarith))); rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc;
    let ε : ℝ := c / (t + 2); have hε0 : 0 < ε := div_pos hc (by linarith); rcases
    uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hψ) ε hε0 with ⟨δ₁, hδ10,
    hδ₁⟩; rcases uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hψ') ε hε0 with
    ⟨δ₂, hδ20, hδ₂⟩; let δ : ℝ := min (min δ₁ δ₂) (ε / M); have hδ0 : 0 < δ := lt_min (lt_min hδ10
    hδ20) (div_pos hε0 hM0); filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds
    r hδ0)] with s hs hs_dist; rw [mem_ball, Real.dist_eq] at hs_dist; have hs_δ₁ : |s - r| < δ₁ :=
    lt_of_lt_of_le hs_dist ((min_le_left _ _).trans (min_le_left _ _)); have hs_δ₂ : |s - r| < δ₂
    := lt_of_lt_of_le hs_dist ((min_le_left _ _).trans (min_le_right _ _)); have hs_M :=
    hs_dist.le.trans (min_le_right _ _); have hmvt : ∀ τ ∈ Icc 0 (min r s), |ψ s τ - ψ r τ - (s -
    r) * ψ' r τ| ≤ ε * |s - r| := fun τ hτ ↦ (by
    have hτ_t : τ ∈ Icc 0 t := ⟨hτ.1, hτ.2.trans ((min_le_left r s).trans hr.2)⟩; have hus :=
      ordConnected_Icc.uIcc_subset ⟨hτ.2.trans (min_le_left r s), hr.2⟩ ⟨hτ.2.trans (min_le_right r
      s), hs.2⟩; let φ : ℝ → ℝ := fun u ↦ ψ u τ - u * ψ' r τ; have hφd : ∀ u ∈ uIcc r s,
      HasDerivWithinAt φ (ψ' u τ - ψ' r τ) (uIcc r s) u := fun u hu ↦ (((hderiv τ hτ_t u (hus
      hu)).mono hus).sub (((hasDerivAt_id' u).hasDerivWithinAt (s := uIcc r s)).mul_const (ψ' r
      τ))).congr_deriv (by ring); have hφb : ∀ u ∈ uIcc r s, ‖ψ' u τ - ψ' r τ‖ ≤ ε := fun u hu ↦
      (by
      have hu_sub := hus hu; have hu_lt := (abs_sub_left_le_uIcc hu).trans_lt hs_δ₂; have hdl :
        dist (u, τ) (r, τ) < δ₂ :=
        (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hu_lt); have
        hlt := hδ₂ (u, τ) ⟨hτ.1, hu_sub.1, hu_sub.2⟩ (r, τ) ⟨hτ.1, hτ.2.trans (min_le_left r s),
        hr.2⟩ hdl; rw [Real.dist_eq, ← norm_eq_abs] at hlt; exact hlt.le); have hconv : Convex ℝ
      (uIcc r s) := convex_Icc _ _; have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ hφd u hu) hφb left_mem_uIcc right_mem_uIcc; have heq : φ s - φ r = ψ s τ - ψ r τ
      - (s - r) * ψ' r τ := (by dsimp only [φ]; ring); simpa only [heq, norm_eq_abs] using hmvt);
    rcases le_total r s with hrs | hsr
  · have hsrs : Icc 0 r ⊆ Icc 0 s := Icc_subset_Icc le_rfl hrs; have his0r : IntervalIntegrable (ψ
      s) volume 0 r := ((hψs s hs).mono hsrs).intervalIntegrable_of_Icc hr.1; have hisrs :
      IntervalIntegrable (ψ s) volume r s := ((hψs s hs).mono (Icc_subset_Icc hr.1
      le_rfl)).intervalIntegrable_of_Icc hrs; have hir0r : IntervalIntegrable (ψ r) volume 0 r :=
      (hψs r hr).intervalIntegrable_of_Icc hr.1; have hir'0r : IntervalIntegrable (ψ' r) volume 0 r
      := (hψ's r hr).intervalIntegrable_of_Icc hr.1; have hdec : (∫ τ in (0 : ℝ)..s, ψ s τ) - (∫ τ
      in (0 : ℝ)..r, ψ r τ) - (s - r) • (ψ r r + ∫ τ in (0 : ℝ)..r, ψ' r τ) = (∫ τ in (0 : ℝ)..r,
      (ψ s τ - ψ r τ - (s - r) * ψ' r τ)) + (∫ τ in r..s, (ψ s τ - ψ r r)) := (by
      have hsplit := integral_add_adjacent_intervals his0r hisrs; have h1 : (∫ τ in (0 : ℝ)..r, (ψ
        s τ - ψ r τ - (s - r) * ψ' r τ)) = (∫ τ in (0 : ℝ)..r, ψ s τ) - (∫ τ in (0 : ℝ)..r, ψ r τ)
        - (s - r) * (∫ τ in (0 : ℝ)..r, ψ' r τ) := (by
        rw [integral_sub (his0r.sub hir0r) (hir'0r.const_mul (s - r)), integral_sub his0r hir0r,
          intervalIntegral.integral_const_mul]); have h2 : (∫ τ in r..s, (ψ s τ - ψ r r)) = (∫ τ in
        r..s, ψ s τ) - (s - r) * ψ r r := (by
        rw [integral_sub hisrs intervalIntegrable_const, intervalIntegral.integral_const,
          smul_eq_mul]); rw [smul_eq_mul, h1, h2]; linarith [hsplit]); have hb1 : ‖∫ τ in (0 :
      ℝ)..r, (ψ s τ - ψ r τ - (s - r) * ψ' r τ)‖ ≤ ε * |s - r| * r := (by
      have hle := norm_integral_le_of_norm_le_const (C := ε * |s - r|) fun τ hτ ↦ (by
        have hτ' : τ ∈ Icc 0 (min r s) :=
          (by rw [min_eq_left hrs, ← uIcc_of_le hr.1]; exact uIoc_subset_uIcc hτ); rw
          [norm_eq_abs]; exact hmvt τ hτ'); simpa only [sub_zero, abs_of_nonneg hr.1] using hle);
      have hb2 : ‖∫ τ in r..s, (ψ s τ - ψ r r)‖ ≤ ε * |s - r| := (by
      refine norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_; have hτ_rs : τ ∈ Icc r s :=
        (by rw [← uIcc_of_le hrs]; exact uIoc_subset_uIcc hτ); have hdl : dist (s, τ) (r, r) < δ₁
        := (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs),
          abs_of_nonneg (sub_nonneg.mpr hτ_rs.1)]; have hsr_lt : s - r < δ₁ :=
          (by simpa only [abs_of_nonneg (sub_nonneg.mpr hrs)] using hs_δ₁); exact max_lt hsr_lt
          (lt_of_le_of_lt (by linarith [hτ_rs.2]) hsr_lt)); have hlt := hδ₁ (s, τ) ⟨hr.1.trans
        hτ_rs.1, hτ_rs.2, hs.2⟩ (r, r) ⟨hr.1, le_rfl, hr.2⟩ hdl; rw [Real.dist_eq, ← norm_eq_abs]
        at hlt; exact hlt.le); rw [hdec, norm_eq_abs (s - r)]; have h1 := (norm_add_le _ _).trans
      (add_le_add hb1 hb2); have h2 : ε * |s - r| * r ≤ ε * |s - r| * t :=
      mul_le_mul_of_nonneg_left hr.2 (by positivity); have h3 : 0 ≤ ε * |s - r| := (by positivity);
      have h4 : ε * |s - r| * t + 2 * (ε * |s - r|) = (ε * (t + 2)) * |s - r| := (by ring); have h5
      : (ε * (t + 2)) * |s - r| = c * |s - r| :=
      (by dsimp only [ε]; rw [div_mul_cancel₀ c (by linarith)]); linarith
  · have hssr : Icc 0 s ⊆ Icc 0 r := Icc_subset_Icc le_rfl hsr; have his0s : IntervalIntegrable (ψ
      s) volume 0 s := (hψs s hs).intervalIntegrable_of_Icc hs.1; have hir0s : IntervalIntegrable
      (ψ r) volume 0 s := ((hψs r hr).mono hssr).intervalIntegrable_of_Icc hs.1; have hirsr :
      IntervalIntegrable (ψ r) volume s r := ((hψs r hr).mono (Icc_subset_Icc hs.1
      le_rfl)).intervalIntegrable_of_Icc hsr; have hir'0s : IntervalIntegrable (ψ' r) volume 0 s :=
      ((hψ's r hr).mono hssr).intervalIntegrable_of_Icc hs.1; have hir'sr : IntervalIntegrable (ψ'
      r) volume s r := ((hψ's r hr).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc
      hsr; have hdec : (∫ τ in (0 : ℝ)..s, ψ s τ) - (∫ τ in (0 : ℝ)..r, ψ r τ) - (s - r) • (ψ r r +
      ∫ τ in (0 : ℝ)..r, ψ' r τ) = (∫ τ in (0 : ℝ)..s, (ψ s τ - ψ r τ - (s - r) * ψ' r τ)) - (∫ τ
      in s..r, (ψ r τ - ψ r r)) - (s - r) * (∫ τ in s..r, ψ' r τ) := (by
      have hspr := integral_add_adjacent_intervals hir0s hirsr; have hspr' :=
        integral_add_adjacent_intervals hir'0s hir'sr; have h1 : (∫ τ in (0 : ℝ)..s, (ψ s τ - ψ r τ
        - (s - r) * ψ' r τ)) = (∫ τ in (0 : ℝ)..s, ψ s τ) - (∫ τ in (0 : ℝ)..s, ψ r τ) - (s - r) *
        (∫ τ in (0 : ℝ)..s, ψ' r τ) := (by
        rw [integral_sub (his0s.sub hir0s) (hir'0s.const_mul (s - r)), integral_sub his0s hir0s,
          intervalIntegral.integral_const_mul]); have h2 : (∫ τ in s..r, (ψ r τ - ψ r r)) = (∫ τ in
        s..r, ψ r τ) - (r - s) * ψ r r := (by
        rw [integral_sub hirsr intervalIntegrable_const, intervalIntegral.integral_const,
          smul_eq_mul]); rw [smul_eq_mul, h1, h2, ← hspr, ← hspr']; ring); have hb1 : ‖∫ τ in (0 :
      ℝ)..s, (ψ s τ - ψ r τ - (s - r) * ψ' r τ)‖ ≤ ε * |s - r| * s := (by
      have hle := norm_integral_le_of_norm_le_const (C := ε * |s - r|) fun τ hτ ↦ (by
        have hτ' : τ ∈ Icc 0 (min r s) :=
          (by rw [min_eq_right hsr, ← uIcc_of_le hs.1]; exact uIoc_subset_uIcc hτ); rw
          [norm_eq_abs]; exact hmvt τ hτ'); simpa only [sub_zero, abs_of_nonneg hs.1] using hle);
      have hb2 : ‖∫ τ in s..r, (ψ r τ - ψ r r)‖ ≤ ε * |s - r| := (by
      have hle := norm_integral_le_of_norm_le_const (C := ε) fun τ hτ ↦ (by
        have hτ_sr : τ ∈ Icc s r := (by rw [← uIcc_of_le hsr]; exact uIoc_subset_uIcc hτ); have hdl
          : dist (r, τ) (r, r) < δ₁ := (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_of_nonpos
            (sub_nonpos.mpr hτ_sr.2)]; have hle_sr : -(τ - r) ≤ |s - r| :=
            (by rw [abs_of_nonpos (sub_nonpos.mpr hsr)]; linarith [hτ_sr.1]); exact lt_of_le_of_lt
            hle_sr hs_δ₁); have hlt := hδ₁ (r, τ) ⟨hs.1.trans hτ_sr.1, hτ_sr.2, hr.2⟩ (r, r) ⟨hr.1,
          le_rfl, hr.2⟩ hdl; rw [Real.dist_eq, ← norm_eq_abs] at hlt; exact hlt.le); rw
        [abs_sub_comm r s] at hle; exact hle); have hb3 : ‖(s - r) * (∫ τ in s..r, ψ' r τ)‖ ≤ ε *
      |s - r| := (by
      have hle := norm_integral_le_of_norm_le_const (C := M) fun τ hτ ↦ (by
        have hτ_sr : τ ∈ Icc s r := (by rw [← uIcc_of_le hsr]; exact uIoc_subset_uIcc hτ); rw
          [norm_eq_abs]; exact hψ'b (r, τ) ⟨hs.1.trans hτ_sr.1, hτ_sr.2, hr.2⟩); rw [abs_sub_comm r
        s] at hle; rw [norm_mul, norm_eq_abs (s - r)]; have h1 := mul_le_mul_of_nonneg_left hle
        (abs_nonneg (s - r)); have h2 : |s - r| * (M * |s - r|) = (M * |s - r|) * |s - r| :=
        (by ring); have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_M hM0.le)
        (abs_nonneg (s - r)); rw [mul_div_cancel₀ ε hM0.ne'] at h3; linarith); rw [hdec,
      norm_eq_abs (s - r)]; have h1 := ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _)
      _)).trans (add_le_add (add_le_add hb1 hb2) hb3); have h2 : ε * |s - r| * s ≤ ε * |s - r| * t
      := mul_le_mul_of_nonneg_left hs.2 (by positivity); have h4 : ε * |s - r| * t + ε * |s - r| +
      ε * |s - r| = (ε * (t + 2)) * |s - r| := (by ring); have h5 : (ε * (t + 2)) * |s - r| = c *
      |s - r| := (by dsimp only [ε]; rw [div_mul_cancel₀ c (by linarith)]); linarith
/-- Characteristic speed $\lambda_i(x, t, u^{(\nu-1)}(x, t))$ of the $i$-th family. -/
noncomputable def charSpeed {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP : ℝ × ℝ → (Fin n →
    ℝ)) (i : Fin n) (t x : ℝ) : ℝ := lam i x t (uP (x, t))
/-- Defining equality for `charSpeed`. -/
theorem charSpeed_def {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP : ℝ × ℝ → (Fin n → ℝ)) (i
    : Fin n) (t x : ℝ) : charSpeed lam uP i t x = lam i x t (uP (x, t)) := by rfl
/-- Total spatial derivative $\lambda_{i,x} + \lambda_{i,u} \cdot u^{(\nu-1)}_x$. -/
noncomputable def charSpeedDerivX {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP : ℝ × ℝ →
    (Fin n → ℝ)) (i : Fin n) (t x : ℝ) : ℝ := partialX (lam i) x t (uP (x, t)) + dotVec (partialU
    (lam i) x t (uP (x, t))) (uxP (x, t))
/-- Defining equality for `charSpeedDerivX`. -/
theorem charSpeedDerivX_def {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP : ℝ × ℝ → (Fin
    n → ℝ)) (i : Fin n) (t x : ℝ) : charSpeedDerivX lam uP uxP i t x = partialX (lam i) x t (uP (x,
    t)) + dotVec (partialU (lam i) x t (uP (x, t))) (uxP (x, t)) := by rfl
/-- Spatial $C^1$ tangent-line extension of `charSpeed` from `sliceX a b Λ t` to $\mathbb{R}$. -/
noncomputable def extCharSpeed {n : ℕ} (a b Λ : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP
    : ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (t x : ℝ) : ℝ := extC1 (a + Λ * t) (b - Λ * t) (charSpeed
    lam uP i t) (charSpeedDerivX lam uP uxP i t) x
/-- Defining equality for `extCharSpeed`. -/
theorem extCharSpeed_def {n : ℕ} (a b Λ : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP : ℝ ×
    ℝ → (Fin n → ℝ)) (i : Fin n) (t x : ℝ) : extCharSpeed a b Λ lam uP uxP i t x = extC1 (a + Λ *
    t) (b - Λ * t) (charSpeed lam uP i t) (charSpeedDerivX lam uP uxP i t) x := by rfl
/-- The $i$-th characteristic curve $x^{(\nu-1)}_i(\tau; x, t)$ passing through $(x, t)$. -/
noncomputable def charCurve {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP :
    ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (x t τ : ℝ) : ℝ := nonautFlow (extCharSpeed a b Λ lam uP uxP
    i) 0 T t x τ
/-- Defining equality for `charCurve`. -/
theorem charCurve_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP : ℝ × ℝ
    → (Fin n → ℝ)) (i : Fin n) (x t τ : ℝ) : charCurve a b Λ T lam uP uxP i x t τ = nonautFlow
    (extCharSpeed a b Λ lam uP uxP i) 0 T t x τ := by rfl
/-- Initial condition $x^{(\nu-1)}_i(t; x, t) = x$ at $\tau = t \in [0, T]$. -/
@[simp, grind =]
theorem charCurve_self {n : ℕ} (a b Λ : ℝ) {T : ℝ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP
    : ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) : charCurve a b Λ T lam
    uP uxP i x t t = x := by
  rw [charCurve_def]; exact nonautFlow_init _ ht x
/-- Spatial Jacobian $\partial_x x^{(\nu-1)}_i(\tau; x, t)$ along the characteristic flow. -/
noncomputable def charJacobian {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP
    uxP : ℝ × ℝ → (Fin n → ℝ)) (i : Fin n) (x t τ : ℝ) : ℝ := Real.exp (∫ s in t..τ,
    charSpeedDerivX lam uP uxP i s (charCurve a b Λ T lam uP uxP i x t s))
/-- Defining equality for `charJacobian`. -/
theorem charJacobian_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP : ℝ
    × ℝ → (Fin n → ℝ)) (i : Fin n) (x t τ : ℝ) : charJacobian a b Λ T lam uP uxP i x t τ = Real.exp
    (∫ s in t..τ, charSpeedDerivX lam uP uxP i s (charCurve a b Λ T lam uP uxP i x t s)) := by
  rfl
/-- At $\tau = t$, `charJacobian` equals $1$. -/
@[simp, grind =]
theorem charJacobian_self {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (uP uxP : ℝ
    × ℝ → (Fin n → ℝ)) (i : Fin n) (x t : ℝ) : charJacobian a b Λ T lam uP uxP i x t t = 1 := by
  simp [charJacobian_def]
/-- Clamping representation of `extC1 α β g g'` via `max α (min β x)`. -/
private theorem extC1_eq_clamp {α β : ℝ} (hαβ : α ≤ β) (g g' : ℝ → ℝ) (x : ℝ) :
    let y := max α (min β x); extC1 α β g g' x = g y + g' y * (x - y) := by
  intro y; rw [extC1_def]; split_ifs with h1 h2
  · have hy : y = α := (by dsimp only [y]; rw [min_eq_right (h1.le.trans hαβ), max_eq_left h1.le]);
      rw [hy]
  · have hy : y = β := (by dsimp only [y]; rw [min_eq_left h2.le, max_eq_right hαβ]); rw [hy]
  · have hy : y = x :=
      (by dsimp only [y]; rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]); rw [hy];
      ring
/-- Distance to $[\alpha, \beta]$ containing $[x - r, x + r]$ is at most $\max(0, |z-x|-r)$. -/
private theorem abs_sub_clamp_le {α β x r z : ℝ} (hr : 0 ≤ r) (hα : α ≤ x - r) (hβ : x + r ≤ β) :
    |z - max α (min β z)| ≤ max 0 (|z - x| - r) := by
  rcases lt_or_ge z α with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1.le]; refine le_trans ?_ (le_max_right 0 _); rw
      [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · rcases lt_or_ge β z with h2 | h2
    · rw [min_eq_left h2.le, max_eq_right (by linarith)]; refine le_trans ?_ (le_max_right 0 _); rw
        [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact le_max_left 0 _
/-- Continuity of `dotVec` on $(\mathrm{Fin}\, n \to \mathbb{R})^2$. -/
private theorem continuous_dotVec {n : ℕ} : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotVec
    q.1 q.2) := by
  have heq : (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotVec q.1 q.2) = fun q ↦ ∑ j : Fin n, q.1 j *
    q.2 j := funext fun q ↦ dotVec_def q.1 q.2; rw [heq]; have : ∀ j : Fin n, Continuous (fun q :
    (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 j * q.2 j) := fun j ↦ ((continuous_apply j).comp
    continuous_fst).mul ((continuous_apply j).comp continuous_snd); fun_prop
/-- Regularity, derivative, and global Lipschitz package for `extCharSpeed` on $[0, T]$. -/
private theorem extCharSpeed_props {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 :
    ContDiff ℝ 1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn
    uxP (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦
    uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) : ContinuousOn (fun p : ℝ × ℝ ↦ charSpeed lam
    uP i p.2 p.1) (domainD a b Λ T) ∧ ContinuousOn (fun p : ℝ × ℝ ↦ charSpeedDerivX lam uP uxP i
    p.2 p.1) (domainD a b Λ T) ∧ ContinuousOn (uncurry (extCharSpeed a b Λ lam uP uxP i)) (Icc 0 T
    ×ˢ univ) ∧ ContinuousOn (uncurry (fun s x ↦ charSpeedDerivX lam uP uxP i s (max (a + Λ * s)
    (min (b - Λ * s) x)))) (Icc 0 T ×ˢ univ) ∧ (∀ s ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt (extCharSpeed a
    b Λ lam uP uxP i s) (charSpeedDerivX lam uP uxP i s (max (a + Λ * s) (min (b - Λ * s) x))) x) ∧
    ∃ K ≥ 0, (∀ p ∈ domainD a b Λ T, |charSpeedDerivX lam uP uxP i p.2 p.1| ≤ K) ∧ (∀ s ∈ Icc 0 T,
    ∀ x : ℝ, |charSpeedDerivX lam uP uxP i s (max (a + Λ * s) (min (b - Λ * s) x))| ≤ K) ∧ (∀ s ∈
    Icc 0 T, ∀ x y : ℝ, ‖extCharSpeed a b Λ lam uP uxP i s x - extCharSpeed a b Λ lam uP uxP i s y‖
    ≤ K * ‖x - y‖) := by
  have hslice : ∀ s ∈ Icc 0 T, a + Λ * s ≤ b - Λ * s := fun s hs ↦ (by nlinarith [hs.1, hs.2]);
    have hemb : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, uP p)) (domainD a b Λ T) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk huP); have hcsc : ContinuousOn (fun p : ℝ × ℝ
    ↦ charSpeed lam uP i p.2 p.1) (domainD a b Λ T) := (hlam1.continuous.comp_continuousOn
    hemb).congr fun p _ ↦ (by simp [charSpeed_def]); have hcsdc : ContinuousOn (fun p : ℝ × ℝ ↦
    charSpeedDerivX lam uP uxP i p.2 p.1) (domainD a b Λ T) := (by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ partialX (lam i) p.1 p.2 (uP p)) (domainD a b Λ T) :=
      (continuous_partialX hlam1).comp_continuousOn hemb; have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
      dotVec (partialU (lam i) p.1 p.2 (uP p)) (uxP p)) (domainD a b Λ T) := (by
      have hpU : ContinuousOn (fun p : ℝ × ℝ ↦ partialU (lam i) p.1 p.2 (uP p)) (domainD a b Λ T)
        := (continuous_partialU hlam1).comp_continuousOn hemb; exact
        continuous_dotVec.comp_continuousOn (hpU.prodMk huxP)); exact h1.add h2); let cM : ℝ × ℝ →
    ℝ × ℝ := fun q ↦ (max (a + Λ * q.1) (min (b - Λ * q.1) q.2), q.1); have hcMc : Continuous cM :=
    (by
    have h1 : Continuous (fun q : ℝ × ℝ ↦ a + Λ * q.1) := continuous_const.add
      (continuous_const.mul continuous_fst); have h2 : Continuous (fun q : ℝ × ℝ ↦ b - Λ * q.1) :=
      continuous_const.sub (continuous_const.mul continuous_fst); exact (h1.max (h2.min
      continuous_snd)).prodMk continuous_fst); have hcMm : MapsTo cM (Icc 0 T ×ˢ univ) (domainD a b
    Λ T) := (by
    rintro ⟨s, x⟩ ⟨hs, _⟩; have hαβ := hslice s hs; rw [mem_domainD_iff]; refine ⟨hs, ⟨le_max_left
      _ _, max_le hαβ (min_le_left _ _)⟩⟩); have hFxc : ContinuousOn (uncurry (fun s x ↦
    charSpeedDerivX lam uP uxP i s (max (a + Λ * s) (min (b - Λ * s) x)))) (Icc 0 T ×ˢ univ) :=
    hcsdc.comp hcMc.continuousOn hcMm; have hFc : ContinuousOn (uncurry (extCharSpeed a b Λ lam uP
    uxP i)) (Icc 0 T ×ˢ univ) := (by
    have hcs_clamp : ContinuousOn (fun q : ℝ × ℝ ↦ charSpeed lam uP i q.1 (max (a + Λ * q.1) (min
      (b - Λ * q.1) q.2))) (Icc 0 T ×ˢ univ) := hcsc.comp hcMc.continuousOn hcMm; have hdiff :
      ContinuousOn (fun q : ℝ × ℝ ↦ q.2 - max (a + Λ * q.1) (min (b - Λ * q.1) q.2)) (Icc 0 T ×ˢ
      univ) := continuousOn_snd.sub (continuous_fst.comp hcMc).continuousOn; refine (hcs_clamp.add
      (hFxc.mul hdiff)).congr ?_; rintro ⟨s, x⟩ ⟨hs, _⟩; exact extC1_eq_clamp (hslice s hs)
      (charSpeed lam uP i s) (charSpeedDerivX lam uP uxP i s) x); have hsld : ∀ s ∈ Icc 0 T, ∀ x ∈
    Icc (a + Λ * s) (b - Λ * s), HasDerivWithinAt (charSpeed lam uP i s) (charSpeedDerivX lam uP
    uxP i s x) (Icc (a + Λ * s) (b - Λ * s)) x := (by
    intro s hs x hx; rw [← sliceX_def]; exact hasDerivWithinAt_partialX_comp hlam1 s fun j ↦ hux_d
      (x, s) (mem_domainD_iff.mpr ⟨hs, hx⟩) j); have hFd : ∀ s ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt
    (extCharSpeed a b Λ lam uP uxP i s) (charSpeedDerivX lam uP uxP i s (max (a + Λ * s) (min (b -
    Λ * s) x))) x := (by
    intro s hs x; have hd := hasDerivAt_extC1 (hslice s hs) (hsld s hs) x; rw [coe_projIcc] at hd;
      exact hd); obtain ⟨K₀, hK₀⟩ := (isCompact_domainD hΛ).exists_bound_of_continuousOn hcsdc; let
    K : ℝ := max K₀ 0; have hK0 := le_max_right K₀ 0; have hKd : ∀ p ∈ domainD a b Λ T,
    |charSpeedDerivX lam uP uxP i p.2 p.1| ≤ K := fun p hp ↦
    (by have h1 := hK₀ p hp; rw [norm_eq_abs] at h1; exact h1.trans (le_max_left K₀ 0)); have hKc
    := fun s hs x ↦ hKd (cM (s, x)) (hcMm ⟨hs, mem_univ x⟩); have hKl : ∀ s ∈ Icc 0 T, ∀ x y : ℝ,
    ‖extCharSpeed a b Λ lam uP uxP i s x - extCharSpeed a b Λ lam uP uxP i s y‖ ≤ K * ‖x - y‖ :=
    (by
    intro s hs x y; rw [norm_eq_abs, norm_eq_abs, extCharSpeed_def, extCharSpeed_def]; exact
      abs_extC1_sub_le (hslice s hs) (hsld s hs) (fun z hz ↦ hKd (z, s) (mem_domainD_iff.mpr ⟨hs,
      hz⟩)) x y); exact ⟨hcsc, hcsdc, hFc, hFxc, hFd, K, hK0, hKd, hKc, hKl⟩
/-- Domain-of-determinacy trapping for `charCurve` (`main.tex` Step 2(a)). -/
theorem charCurve_mem_sliceX {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a) {lam :
    Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff ℝ
    1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn uxP
    (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP
    (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2
    (uP p)| ≤ Λ) {x t τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hτ : τ ∈ Icc 0 t) : charCurve a b Λ T
    lam uP uxP i x t τ ∈ sliceX a b Λ τ ∧ |charCurve a b Λ T lam uP uxP i x t τ - x| ≤ Λ * (t - τ)
    := by
  rcases extCharSpeed_props hΛ hΛT hlam1 huP huxP hux_d with ⟨_, _, hFc, _, _, K, hK0, hKd, _,
    hKl⟩; have hp_mem := mem_domainD_iff.mp hp; have ht := hp_mem.1; let F := extCharSpeed a b Λ
    lam uP uxP i; let γ : ℝ → ℝ := charCurve a b Λ T lam uP uxP i x t; have hγc : ContinuousOn γ
    (Icc 0 T) := continuousOn_nonautFlow ht hFc hKl x; let dS : ℝ → ℝ := fun s ↦ |γ s - max (a + Λ
    * s) (min (b - Λ * s) (γ s))|; have hdSc : ContinuousOn dS (Icc 0 T) := (by
    have hmap : Continuous (fun q : ℝ × ℝ ↦ |q.2 - max (a + Λ * q.1) (min (b - Λ * q.1) q.2)|) :=
      (continuous_snd.sub ((continuous_const.add (continuous_const.mul continuous_fst)).max
      ((continuous_const.sub (continuous_const.mul continuous_fst)).min continuous_snd))).abs;
      exact hmap.comp_continuousOn (continuousOn_id.prodMk hγc)); have hFb : ∀ s ∈ Icc 0 T, |F s (γ
    s)| ≤ Λ + K * dS s := fun s hs ↦ (by
    have hαβ : a + Λ * s ≤ b - Λ * s := (by nlinarith [hs.1, hs.2]); let y : ℝ := max (a + Λ * s)
      (min (b - Λ * s) (γ s)); have hy_dom : (y, s) ∈ domainD a b Λ T := mem_domainD_iff.mpr ⟨hs,
      ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩⟩; have hclamp := extC1_eq_clamp hαβ
      (charSpeed lam uP i s) (charSpeedDerivX lam uP uxP i s) (γ s); change F s (γ s) = charSpeed
      lam uP i s y + charSpeedDerivX lam uP uxP i s y * (γ s - y) at hclamp; rw [hclamp]; have h1
      := abs_add_le (charSpeed lam uP i s y) (charSpeedDerivX lam uP uxP i s y * (γ s - y)); rw
      [abs_mul] at h1; exact h1.trans (add_le_add (hlam_b (y, s) hy_dom)
      (mul_le_mul_of_nonneg_right (hKd (y, s) hy_dom) (abs_nonneg _)))); have hγd : ∀ s ∈ Icc 0 t,
    |γ s - x| ≤ Λ * (t - s) + K * ∫ r in s..t, dS r := fun s hs ↦ (by
    have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩; have hsub_st := uIcc_subset_Icc hs_T ht;
      have hγ_int := nonautFlow_eq_integral ht hFc hKl x hs_T; change γ s = x + ∫ r in t..s, F r (γ
      r) at hγ_int; have hγ_sub : γ s - x = -∫ r in s..t, F r (γ r) := (by
      have hsymm : ∫ r in t..s, F r (γ r) = -∫ r in s..t, F r (γ r) := integral_symm s t;
        linarith); have hFi : IntervalIntegrable (fun r ↦ F r (γ r)) volume s t := ((hFc.comp
      (continuousOn_id.prodMk hγc) fun r hr ↦ ⟨hr, mem_univ _⟩).mono hsub_st).intervalIntegrable;
      have hri : IntervalIntegrable (fun r ↦ Λ + K * dS r) volume s t :=
      intervalIntegrable_const.add ((hdSc.mono hsub_st).intervalIntegrable.const_mul K); have hle
      := norm_integral_le_of_norm_le hs.2 (Eventually.of_forall fun r hr ↦
      (by rw [norm_eq_abs]; exact hFb r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩)) hri; rw [hγ_sub,
      abs_neg, ← norm_eq_abs]; refine hle.trans_eq ?_; rw [integral_add intervalIntegrable_const
      ((hdSc.mono hsub_st).intervalIntegrable.const_mul K), intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (t - s) Λ, intervalIntegral.integral_const_mul]); let φ : ℝ → ℝ := fun
    σ ↦ dS (t - σ); have hφc : ContinuousOn φ (Icc 0 t) := hdSc.comp (continuousOn_const.sub
    continuousOn_id) fun σ hσ ↦ ⟨by linarith [hσ.2], by linarith [hσ.1, ht.2]⟩; have hφg : ∀ σ ∈
    Icc 0 t, φ σ ≤ 0 + K * ∫ r in (0 : ℝ)..σ, φ r := fun σ hσ ↦ (by
    have hs : t - σ ∈ Icc 0 t := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩; have h1 := hγd (t - σ)
      hs; have hnonneg : 0 ≤ K * ∫ r in (t - σ)..t, dS r := mul_nonneg hK0 (integral_nonneg hs.2
      fun r _ ↦ abs_nonneg _); have h2 : max 0 (|γ (t - σ) - x| - Λ * (t - (t - σ))) ≤ K * ∫ r in
      (t - σ)..t, dS r := max_le hnonneg (by linarith); have hclamp_le : dS (t - σ) ≤ max 0 (|γ (t
      - σ) - x| - Λ * (t - (t - σ))) := abs_sub_clamp_le (by nlinarith [hσ.1])
      (by linarith [hp_mem.2.1]) (by linarith [hp_mem.2.2]); have hcomp_int : ∫ r in (0 : ℝ)..σ, φ
      r = ∫ r in (t - σ)..t, dS r := (by
      have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := σ) dS t; simpa only
        [φ, sub_zero] using hsub); rw [zero_add, hcomp_int]; exact hclamp_le.trans h2); have hd0 :
    ∀ r ∈ Icc 0 t, dS r = 0 := fun r hr ↦ (by
    have hσ_mem : t - r ∈ Icc 0 t := ⟨by linarith [hr.2], by linarith [hr.1]⟩; have hgr :=
      TauCeti.le_mul_exp_of_le_add_mul_integral hφc hK0 hφg (t - r) hσ_mem; have hle : dS r ≤ 0 :=
      (by simpa only [φ, sub_sub_cancel, zero_mul] using hgr); exact le_antisymm hle (abs_nonneg
      _)); have hms : γ τ ∈ sliceX a b Λ τ := (by
    have heq : γ τ = max (a + Λ * τ) (min (b - Λ * τ) (γ τ)) := sub_eq_zero.mp (abs_eq_zero.mp (hd0
      τ hτ)); have hαβ : a + Λ * τ ≤ b - Λ * τ := (by nlinarith [hτ.1, hτ.2, ht.2]); rw [heq,
      mem_sliceX_iff]; exact ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩); have hdiff_τ : |γ τ
    - x| ≤ Λ * (t - τ) := (by
    have h1 := hγd τ hτ; have hint_zero : ∫ r in τ..t, dS r = 0 := (by
      have hcongr : ∫ r in τ..t, dS r = ∫ _ in τ..t, (0 : ℝ) := integral_congr fun r hr ↦
        (by rw [uIcc_of_le hτ.2] at hr; exact hd0 r ⟨hτ.1.trans hr.1, hr.2⟩); rw [hcongr,
        intervalIntegral.integral_zero]); rw [hint_zero, mul_zero, add_zero] at h1; exact h1);
    exact ⟨hms, hdiff_τ⟩
/-- Space-time invariance: `(charCurve ... τ, τ) ∈ domainD` for $\tau \in [0, t]$. -/
theorem charCurve_mem_domainD {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a) {lam :
    Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff ℝ
    1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn uxP
    (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP
    (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2
    (uP p)| ≤ Λ) {x t τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hτ : τ ∈ Icc 0 t) : (charCurve a b Λ
    T lam uP uxP i x t τ, τ) ∈ domainD a b Λ T := by
  have hp_mem := mem_domainD_iff.mp hp; have hslice := (charCurve_mem_sliceX hΛ hΛT hlam1 huP huxP
    hux_d hlam_b hp hτ).1; exact mem_domainD_iff.mpr ⟨⟨hτ.1, hτ.2.trans hp_mem.1.2⟩,
    mem_sliceX_iff.mp hslice⟩
/-- Characteristic ODE (`main.tex` Eq. (13) `\label{characteristics-1}`). -/
theorem hasDerivAt_charCurve_time {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a) {lam
    : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff
    ℝ 1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn uxP
    (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP
    (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2
    (uP p)| ≤ Λ) {x t τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hτ : τ ∈ Icc 0 t) : HasDerivWithinAt
    (charCurve a b Λ T lam uP uxP i x t) (lam i (charCurve a b Λ T lam uP uxP i x t τ) τ (uP
    (charCurve a b Λ T lam uP uxP i x t τ, τ))) (Icc 0 t) τ := by
  rcases extCharSpeed_props hΛ hΛT hlam1 huP huxP hux_d with ⟨_, _, hFc, _, _, K, _, _, _, hKl⟩;
    have hp_mem := mem_domainD_iff.mp hp; have ht := hp_mem.1; have hτ_T : τ ∈ Icc 0 T := ⟨hτ.1,
    hτ.2.trans ht.2⟩; have hd := (ODE.hasDerivWithinAt_nonautFlow ht hFc hKl x hτ_T).mono
    (Icc_subset_Icc le_rfl ht.2); have hmem := (charCurve_mem_sliceX hΛ hΛT hlam1 huP huxP hux_d
    hlam_b hp hτ).1; have heq : extCharSpeed a b Λ lam uP uxP i τ (charCurve a b Λ T lam uP uxP i x
    t τ) = lam i (charCurve a b Λ T lam uP uxP i x t τ) τ (uP (charCurve a b Λ T lam uP uxP i x t
    τ, τ)) := extC1_eq_of_mem _ _ (mem_sliceX_iff.mp hmem); exact hd.congr_deriv heq
/-- Cocycle property for `charCurve` via `nonautFlow_comp`. -/
theorem charCurve_comp {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a) {lam : Fin n →
    ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff ℝ 1
    (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn uxP (domainD
    a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP (y, p.2) j)
    (uxP p j) (sliceX a b Λ p.2) p.1) {x t s τ : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hτ : τ ∈
    Icc 0 T) : charCurve a b Λ T lam uP uxP i (charCurve a b Λ T lam uP uxP i x t s) s τ =
    charCurve a b Λ T lam uP uxP i x t τ := by
  rcases extCharSpeed_props hΛ hΛT hlam1 huP huxP hux_d with ⟨_, _, hFc, _, _, K, _, _, _, hKl⟩;
    exact nonautFlow_comp ht hs hτ hFc hKl x
/-- Spatial and initial-time derivatives of `charCurve` at $(x, t) \in \mathcal{D}_{\Lambda, T}$. -/
private theorem hasDeriv_charCurve_init {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b -
    a) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 :
    ContDiff ℝ 1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn
    uxP (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦
    uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1
    p.2 (uP p)| ≤ Λ) {x t τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hτ : τ ∈ Icc 0 t) : HasDerivAt
    (fun y ↦ charCurve a b Λ T lam uP uxP i y t τ) (charJacobian a b Λ T lam uP uxP i x t τ) x ∧
    HasDerivWithinAt (fun r ↦ charCurve a b Λ T lam uP uxP i x r τ) (-lam i x t (uP (x, t)) *
    charJacobian a b Λ T lam uP uxP i x t τ) (Icc 0 T) t := by
  rcases extCharSpeed_props hΛ hΛT hlam1 huP huxP hux_d with ⟨_, _, hFc, hFxc, hFd, K, _, _, hKc,
    _⟩; have hp_mem := mem_domainD_iff.mp hp; have ht := hp_mem.1; have hτ_T : τ ∈ Icc 0 T :=
    ⟨hτ.1, hτ.2.trans ht.2⟩; let F := extCharSpeed a b Λ lam uP uxP i; let F_x : ℝ → ℝ → ℝ := fun s
    z ↦ charSpeedDerivX lam uP uxP i s (max (a + Λ * s) (min (b - Λ * s) z)); have hJ_eq : Real.exp
    (∫ s in t..τ, F_x s (nonautFlow F 0 T t x s)) = charJacobian a b Λ T lam uP uxP i x t τ := (by
    rw [charJacobian_def]; refine congrArg Real.exp (integral_congr fun s hs ↦ ?_); rw [uIcc_comm,
      uIcc_of_le hτ.2] at hs; have hs_0t : s ∈ Icc 0 t := ⟨hτ.1.trans hs.1, hs.2⟩; have hmem :=
      (charCurve_mem_sliceX hΛ hΛT hlam1 huP huxP hux_d hlam_b hp hs_0t).1; rw [mem_sliceX_iff]
      at hmem; have hclamp : max (a + Λ * s) (min (b - Λ * s) (charCurve a b Λ T lam uP uxP i x t
      s)) = charCurve a b Λ T lam uP uxP i x t s :=
      (by rw [min_eq_right hmem.2, max_eq_right hmem.1]); dsimp only [F_x]; rw [← charCurve_def,
      hclamp]); have hFx_eq : extCharSpeed a b Λ lam uP uxP i t x = lam i x t (uP (x, t)) :=
    extC1_eq_of_mem _ _ hp_mem.2; have hdx := (hasDerivAt_nonautFlow_init_real ht hτ_T hFc hFxc hFd
    hKc x).congr_deriv hJ_eq; have hdt := (hasDerivWithinAt_flow_initTime ht hτ_T hFc hFxc hFd hKc
    x).congr_deriv (by
      rw [hFx_eq, hJ_eq])
  exact ⟨hdx, hdt⟩
/-- 1D Fundamental Theorem of Calculus on $[\alpha, \beta]$ from continuous `HasDerivWithinAt`. -/
private theorem sub_eq_integral_Icc {α β x₁ x₂ : ℝ} {f f' : ℝ → ℝ} (hx₁ : x₁ ∈ Icc α β) (hx₂ : x₂ ∈
    Icc α β) (hf' : ContinuousOn f' (Icc α β)) (hderiv : ∀ y ∈ Icc α β, HasDerivWithinAt f (f' y)
    (Icc α β) y) : f x₂ - f x₁ = ∫ y in x₁..x₂, f' y := by
  have hstep : ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, u ≤ v → f v - f u = ∫ y in u..v, f' y := (by
    intro u hu v hv huv; have hsub : Icc u v ⊆ Icc α β := Icc_subset_Icc hu.1 hv.2; have hfc :
      ContinuousOn f (Icc u v) := ContinuousOn.mono (fun y hy ↦ (hderiv y hy).continuousWithinAt)
      hsub; have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hfc (fun y hy ↦
      (hderiv y (hsub (Ioo_subset_Icc_self hy))).hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hu.1
      hy.1) (lt_of_lt_of_le hy.2 hv.2))) ((hf'.mono hsub).intervalIntegrable_of_Icc huv); exact
      hftc.symm); rcases le_total x₁ x₂ with h | h
  · exact hstep x₁ hx₁ x₂ hx₂ h
  · have hrev := hstep x₂ hx₂ x₁ hx₁ h; have hsymm : ∫ y in x₁..x₂, f' y = -∫ y in x₂..x₁, f' y :=
      integral_symm x₂ x₁; linarith
/-! ## 4. Explicit Classical Solution to `(4)_\nu` and Characteristic ODEs -/
/-- Explicit solution $u^{(\nu)}(x, t)$ of the decoupled semilinear transport problem. -/
noncomputable def semilinearSol {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h :
    ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (p :
    ℝ × ℝ) (i : Fin n) : ℝ := uBar (charCurve a b Λ T lam uP uxP i p.1 p.2 0) i + ∫ τ in (0 :
    ℝ)..p.2, h (charCurve a b Λ T lam uP uxP i p.1 p.2 τ) τ (uP (charCurve a b Λ T lam uP uxP i p.1
    p.2 τ, τ)) i
/-- Defining equality for `semilinearSol`. -/
theorem semilinearSol_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ
    → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ ×
    ℝ) (i : Fin n) : semilinearSol a b Λ T lam h uBar uP uxP p i = uBar (charCurve a b Λ T lam uP
    uxP i p.1 p.2 0) i + ∫ τ in (0 : ℝ)..p.2, h (charCurve a b Λ T lam uP uxP i p.1 p.2 τ) τ (uP
    (charCurve a b Λ T lam uP uxP i p.1 p.2 τ, τ)) i := by rfl
/-- Total spatial derivative $(h_{i,x} + h_{i,u} \cdot u^{(\nu-1)}_x)(x, t)$ of the source. -/
private noncomputable def srcDX {n : ℕ} (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (uP uxP : ℝ × ℝ →
    (Fin n → ℝ)) (i : Fin n) (t x : ℝ) : ℝ := partialX (fun y s u ↦ h y s u i) x t (uP (x, t)) +
    dotVec (partialU (fun y s u ↦ h y s u i) x t (uP (x, t))) (uxP (x, t))
/-- Spatial derivative $\mathfrak{v}_i(x, t) = u^{(\nu)}_{i, x}(x, t)$ of `semilinearSol`. -/
noncomputable def semilinearUx {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ
    → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ
    × ℝ) (i : Fin n) : ℝ := deriv (fun y ↦ uBar y i) (charCurve a b Λ T lam uP uxP i p.1 p.2 0) *
    charJacobian a b Λ T lam uP uxP i p.1 p.2 0 + ∫ τ in (0 : ℝ)..p.2, (partialX (fun x t u ↦ h x t
    u i) (charCurve a b Λ T lam uP uxP i p.1 p.2 τ) τ (uP (charCurve a b Λ T lam uP uxP i p.1 p.2
    τ, τ)) + dotVec (partialU (fun x t u ↦ h x t u i) (charCurve a b Λ T lam uP uxP i p.1 p.2 τ) τ
    (uP (charCurve a b Λ T lam uP uxP i p.1 p.2 τ, τ))) (uxP (charCurve a b Λ T lam uP uxP i p.1
    p.2 τ, τ))) * charJacobian a b Λ T lam uP uxP i p.1 p.2 τ
/-- Defining equality for `semilinearUx`. -/
theorem semilinearUx_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ →
    (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ × ℝ)
    (i : Fin n) : semilinearUx a b Λ T lam h uBar uP uxP p i = deriv (fun y ↦ uBar y i) (charCurve
    a b Λ T lam uP uxP i p.1 p.2 0) * charJacobian a b Λ T lam uP uxP i p.1 p.2 0 + ∫ τ in (0 :
    ℝ)..p.2, (partialX (fun x t u ↦ h x t u i) (charCurve a b Λ T lam uP uxP i p.1 p.2 τ) τ (uP
    (charCurve a b Λ T lam uP uxP i p.1 p.2 τ, τ)) + dotVec (partialU (fun x t u ↦ h x t u i)
    (charCurve a b Λ T lam uP uxP i p.1 p.2 τ) τ (uP (charCurve a b Λ T lam uP uxP i p.1 p.2 τ,
    τ))) (uxP (charCurve a b Λ T lam uP uxP i p.1 p.2 τ, τ))) * charJacobian a b Λ T lam uP uxP i
    p.1 p.2 τ := by rfl
/-- Temporal derivative $\mathfrak{w}_i(x, t) = u^{(\nu)}_{i, t}(x, t)$ of `semilinearSol`. -/
noncomputable def semilinearUt {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ
    → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ
    × ℝ) (i : Fin n) : ℝ := h p.1 p.2 (uP p) i - lam i p.1 p.2 (uP p) * semilinearUx a b Λ T lam h
    uBar uP uxP p i
/-- Defining equality for `semilinearUt`. -/
theorem semilinearUt_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ →
    (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (uP uxP : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ × ℝ)
    (i : Fin n) : semilinearUt a b Λ T lam h uBar uP uxP p i = h p.1 p.2 (uP p) i - lam i p.1 p.2
    (uP p) * semilinearUx a b Λ T lam h uBar uP uxP p i := by rfl
/-- Joint continuity of `charCurve`, `charJacobian`, and the clamped space-time curve. -/
private theorem continuousOn_charCurve_jac {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hΛT : 2
    * Λ * T ≤ b - a) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i :
    Fin n} (hlam1 : ContDiff ℝ 1 (uncurry3 (lam i))) (huP : ContinuousOn uP (domainD a b Λ T))
    (huxP : ContinuousOn uxP (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
    HasDerivWithinAt (fun y ↦ uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) (hlam_b : ∀ p ∈
    domainD a b Λ T, |lam i p.1 p.2 (uP p)| ≤ Λ) : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ charCurve a
    b Λ T lam uP uxP i q.1.1 q.1.2 q.2) (domainD a b Λ T ×ˢ Icc 0 T) ∧ ContinuousOn (fun q : (ℝ ×
    ℝ) × ℝ ↦ charJacobian a b Λ T lam uP uxP i q.1.1 q.1.2 (max 0 (min q.1.2 q.2))) (domainD a b Λ
    T ×ˢ Icc 0 T) ∧ ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (charCurve a b Λ T lam uP uxP i q.1.1 q.1.2
    (max 0 (min q.1.2 q.2)), max 0 (min q.1.2 q.2))) (domainD a b Λ T ×ˢ Icc 0 T) ∧ MapsTo (fun q :
    (ℝ × ℝ) × ℝ ↦ (charCurve a b Λ T lam uP uxP i q.1.1 q.1.2 (max 0 (min q.1.2 q.2)), max 0 (min
    q.1.2 q.2))) (domainD a b Λ T ×ˢ Icc 0 T) (domainD a b Λ T) := by
  rcases extCharSpeed_props hΛ hΛT hlam1 huP huxP hux_d with ⟨_, hcsdc, hFc, _, _, K, _, _, _,
    hKl⟩; have hccj : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ charCurve a b Λ T lam uP uxP i q.1.1
    q.1.2 q.2) (domainD a b Λ T ×ˢ Icc 0 T) := (by
    have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) := (continuous_fst.comp
      continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd); have
      hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) (domainD a b Λ T ×ˢ Icc 0 T) (univ
      ×ˢ (Icc 0 T ×ˢ Icc 0 T)) := fun q hq ↦ ⟨mem_univ _, (mem_domainD_iff.mp hq.1).1, hq.2⟩; exact
      (continuousOn_nonautFlow_joint hFc hKl).comp hmap.continuousOn hmaps); let τc : (ℝ × ℝ) × ℝ →
    ℝ := fun q ↦ max 0 (min q.1.2 q.2); have hτcc : Continuous τc := continuous_const.max
    ((continuous_snd.comp continuous_fst).min continuous_snd); have hτcm : ∀ q ∈ domainD a b Λ T ×ˢ
    Icc 0 T, τc q ∈ Icc 0 q.1.2 := fun q hq ↦ (by
    have ht0 : 0 ≤ q.1.2 := (mem_domainD_iff.mp hq.1).1.1; exact ⟨le_max_left _ _, max_le ht0
      (min_le_left _ _)⟩); have htrc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (charCurve a b Λ T lam
    uP uxP i q.1.1 q.1.2 (τc q), τc q)) (domainD a b Λ T ×ˢ Icc 0 T) := (by
    have hcc_clamp : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ charCurve a b Λ T lam uP uxP i q.1.1 q.1.2
      (τc q)) (domainD a b Λ T ×ˢ Icc 0 T) := hccj.comp (continuous_fst.prodMk hτcc).continuousOn
      fun q hq ↦ ⟨hq.1, (hτcm q hq).1, (hτcm q hq).2.trans (mem_domainD_iff.mp hq.1).1.2⟩; exact
      hcc_clamp.prodMk hτcc.continuousOn); have htrmp : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ (charCurve a
    b Λ T lam uP uxP i q.1.1 q.1.2 (τc q), τc q)) (domainD a b Λ T ×ˢ Icc 0 T) (domainD a b Λ T) :=
    fun q hq ↦ charCurve_mem_domainD hΛ hΛT hlam1 huP huxP hux_d hlam_b hq.1 (hτcm q hq); have hJc
    : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ charJacobian a b Λ T lam uP uxP i q.1.1 q.1.2 (τc q))
    (domainD a b Λ T ×ˢ Icc 0 T) := (by
    let f_int : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun q s ↦ charSpeedDerivX lam uP uxP i (max 0 (min q.1.2
      s)) (charCurve a b Λ T lam uP uxP i q.1.1 q.1.2 (max 0 (min q.1.2 s))); have hfc :
      ContinuousOn (uncurry f_int) ((domainD a b Λ T ×ˢ Icc 0 T) ×ˢ Icc 0 T) := (by
      have hproj : ContinuousOn (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ (r.1.1, r.2)) ((domainD a b Λ T ×ˢ Icc
        0 T) ×ˢ Icc 0 T) := (continuous_fst.comp continuous_fst).continuousOn.prodMk
        continuousOn_snd; have hpm : MapsTo (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ (r.1.1, r.2)) ((domainD a
        b Λ T ×ˢ Icc 0 T) ×ˢ Icc 0 T) (domainD a b Λ T ×ˢ Icc 0 T) := fun r hr ↦ ⟨hr.1.1, hr.2⟩;
        exact hcsdc.comp (htrc.comp hproj hpm) (htrmp.comp hpm)); have hint_cont :=
      continuousOn_param_integral (S := domainD a b Λ T ×ˢ Icc 0 T) hT (a_fn := fun q : (ℝ × ℝ) × ℝ
      ↦ q.1.2) (b_fn := τc) (f := f_int) (continuous_snd.comp continuous_fst).continuousOn
      hτcc.continuousOn (fun q hq ↦ (mem_domainD_iff.mp hq.1).1) (fun q hq ↦ ⟨(hτcm q hq).1, (hτcm
      q hq).2.trans (mem_domainD_iff.mp hq.1).1.2⟩) hfc; refine
      (Real.continuous_exp.comp_continuousOn hint_cont).congr fun q hq ↦ ?_; rw [charJacobian_def];
      refine congrArg Real.exp (integral_congr fun s hs ↦ ?_); have hτq := hτcm q hq; rw
      [uIcc_comm, uIcc_of_le hτq.2] at hs; have hs_clamp : max 0 (min q.1.2 s) = s :=
      (by rw [min_eq_right hs.2, max_eq_right (hτq.1.trans hs.1)]); dsimp only [f_int]; rw
      [hs_clamp]); exact ⟨hccj, hJc, htrc, htrmp⟩
/-- `semilinearSol` is a classical $C^1$ solution of the decoupled semilinear problem `(4)_\nu`. -/
theorem isSemilinearIterateSolutionOn_semilinearSol {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 < T)
    (hΛT : 2 * Λ * T < b - a) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) →
    (Fin n → ℝ)} {uBar : ℝ → (Fin n → ℝ)} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} (hlam1 : ∀ i : Fin n,
    ContDiff ℝ 1 (uncurry3 (lam i))) (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t
    u i))) (huB1 : ContDiff ℝ 1 uBar) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP :
    ContinuousOn uxP (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
    HasDerivWithinAt (fun y ↦ uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1) (hlam_b : ∀ p ∈
    domainD a b Λ T, ∀ i : Fin n, |lam i p.1 p.2 (uP p)| ≤ Λ) : IsSemilinearIterateSolutionOn a b Λ
    T lam h uBar uP (semilinearSol a b Λ T lam h uBar uP uxP) (semilinearUx a b Λ T lam h uBar uP
    uxP) (semilinearUt a b Λ T lam h uBar uP uxP) := by
  let cc := charCurve a b Λ T lam uP uxP; let cJ := charJacobian a b Λ T lam uP uxP; let uC :=
    semilinearSol a b Λ T lam h uBar uP uxP; let uxC := semilinearUx a b Λ T lam h uBar uP uxP; let
    utC := semilinearUt a b Λ T lam h uBar uP uxP; have hd_uB : ∀ i : Fin n, ∀ x : ℝ, HasDerivAt
    (fun y ↦ uBar y i) (deriv (fun y ↦ uBar y i) x) x := fun i x ↦ (by
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivAt x (huB1.differentiable one_ne_zero x).hasFDerivAt.hasDerivAt;
      exact hd.congr_deriv hd.deriv.symm); have hc_uB : ∀ i : Fin n, Continuous (fun x ↦ deriv (fun
    y ↦ uBar y i) x) := (by
    intro i; have heq : (fun x ↦ deriv (fun y ↦ uBar y i) x) = fun x ↦ fderiv ℝ uBar x 1 i :=
      funext fun x ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivAt x (huB1.differentiable one_ne_zero
      x).hasFDerivAt.hasDerivAt).deriv; rw [heq]; exact (continuous_apply i).comp
      ((huB1.continuous_fderiv one_ne_zero).clm_apply continuous_const)); have hed : ContinuousOn
    (fun p : ℝ × ℝ ↦ (p.1, p.2, uP p)) (domainD a b Λ T) := continuousOn_fst.prodMk
    (continuousOn_snd.prodMk huP); have hh_dom : ∀ i : Fin n, ContinuousOn (fun p : ℝ × ℝ ↦ h p.1
    p.2 (uP p) i) (domainD a b Λ T) := fun i ↦ ((hh1 i).continuous.comp_continuousOn hed).congr fun
    _ _ ↦ (by simp [uncurry3_apply]); have hlam_dom : ∀ i : Fin n, ContinuousOn (fun p : ℝ × ℝ ↦
    lam i p.1 p.2 (uP p)) (domainD a b Λ T) := fun i ↦ ((hlam1 i).continuous.comp_continuousOn
    hed).congr fun _ _ ↦ (by simp [uncurry3_apply]); have hsdc : ∀ i : Fin n, ContinuousOn (fun p :
    ℝ × ℝ ↦ srcDX h uP uxP i p.2 p.1) (domainD a b Λ T) := fun i ↦ (by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ partialX (fun x t u ↦ h x t u i) p.1 p.2 (uP p))
      (domainD a b Λ T) := (continuous_partialX (hh1 i)).comp_continuousOn hed; have h2 :
      ContinuousOn (fun p : ℝ × ℝ ↦ dotVec (partialU (fun x t u ↦ h x t u i) p.1 p.2 (uP p)) (uxP
      p)) (domainD a b Λ T) := (by
      have hpU : ContinuousOn (fun p : ℝ × ℝ ↦ partialU (fun x t u ↦ h x t u i) p.1 p.2 (uP p))
        (domainD a b Λ T) := (continuous_partialU (hh1 i)).comp_continuousOn hed; exact
        continuous_dotVec.comp_continuousOn (hpU.prodMk huxP)); exact h1.add h2); have huxC_c :
    ContinuousOn uxC (domainD a b Λ T) := (by
    refine continuousOn_pi.mpr fun i ↦ ?_; rcases continuousOn_charCurve_jac hΛ hT.le hΛT.le (hlam1
      i) huP huxP hux_d (fun p hp ↦ hlam_b p hp i) with ⟨hccj, hJc, htrc, htrmp⟩; have h0_map :
      ContinuousOn (fun p : ℝ × ℝ ↦ (p, (0 : ℝ))) (domainD a b Λ T) := continuousOn_id.prodMk
      continuousOn_const; have h0m : MapsTo (fun p : ℝ × ℝ ↦ (p, (0 : ℝ))) (domainD a b Λ T)
      (domainD a b Λ T ×ˢ Icc 0 T) := fun p hp ↦ ⟨hp, ⟨le_rfl, hT.le⟩⟩; have hterm1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun y ↦ uBar y i) (cc i p.1 p.2 0) * cJ i p.1 p.2 0) (domainD a b Λ
      T) := (by
      have hcc0 := hccj.comp h0_map h0m; have hJ0 : ContinuousOn (fun p : ℝ × ℝ ↦ cJ i p.1 p.2 0)
        (domainD a b Λ T) := (hJc.comp h0_map h0m).congr fun p hp ↦ (by
        have ht0 := (mem_domainD_iff.mp hp).1.1; dsimp only [Function.comp_apply]; rw [min_eq_right
          ht0, max_eq_left le_rfl]); exact ((hc_uB i).comp_continuousOn hcc0).mul hJ0); let f_ux :
      (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦ srcDX h uP uxP i (max 0 (min p.2 τ)) (cc i p.1 p.2 (max 0 (min
      p.2 τ))) * cJ i p.1 p.2 (max 0 (min p.2 τ)); have hf_ux_cont : ContinuousOn (uncurry f_ux)
      (domainD a b Λ T ×ˢ Icc 0 T) := ((hsdc i).comp htrc htrmp).mul hJc; have hterm2 :=
      continuousOn_param_integral (S := domainD a b Λ T) hT.le (a_fn := fun _ : ℝ × ℝ ↦ (0 : ℝ))
      (b_fn := fun p : ℝ × ℝ ↦ p.2) (f := f_ux) continuousOn_const continuousOn_snd (fun _ _ ↦
      ⟨le_rfl, hT.le⟩) (fun p hp ↦ (mem_domainD_iff.mp hp).1) hf_ux_cont; refine (hterm1.add
      hterm2).congr fun p hp ↦ ?_; dsimp only [uxC]; rw [semilinearUx_def]; refine congrArg (_ + ·)
      (integral_congr fun τ hτ ↦ ?_); have ht0 := (mem_domainD_iff.mp hp).1.1; rw [uIcc_of_le ht0]
      at hτ; have hclamp : max 0 (min p.2 τ) = τ := (by rw [min_eq_right hτ.2, max_eq_right hτ.1]);
      dsimp only [f_ux, srcDX]; rw [hclamp]); have hutC_c := continuousOn_pi.mpr fun i ↦ (hh_dom
    i).sub ((hlam_dom i).mul ((continuous_apply i).comp_continuousOn huxC_c)); have hinit : ∀ x ∈
    Icc a b, uC (x, 0) = uBar x := fun x _ ↦
    (by ext i; simp [uC, semilinearSol_def, charCurve_self a b Λ lam uP uxP i x ⟨le_rfl, hT.le⟩]);
    have hpde : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n, utC p i + lam i p.1 p.2 (uP p) * uxC p i = h
    p.1 p.2 (uP p) i := fun p _ i ↦ (by dsimp only [utC, semilinearUt]; ring); have hdt_all : ∀ p ∈
    domainD a b Λ T, ∀ i : Fin n, ∀ r ∈ Icc 0 p.2, HasDerivWithinAt (fun s ↦ uC (p.1, s) i) (utC
    (p.1, r) i) (Icc 0 p.2) r := by
    intro ⟨x, t⟩ hp i r hr; have ht := (mem_domainD_iff.mp hp).1; have hr_dom :=
      mem_domainD_of_time_le hΛ hp hr; have hr_T := (mem_domainD_iff.mp hr_dom).1; rcases
      continuousOn_charCurve_jac hΛ hT.le hΛT.le (hlam1 i) huP huxP hux_d (fun q hq ↦ hlam_b q hq
      i) with ⟨_, hJc, htrc, htrmp⟩; have hd1 : HasDerivWithinAt (fun s ↦ uBar (cc i x s 0) i)
      (deriv (fun y ↦ uBar y i) (cc i x r 0) * (-lam i x r (uP (x, r)) * cJ i x r 0)) (Icc 0 t) r
      := (hd_uB i _).comp_hasDerivWithinAt r (((hasDeriv_charCurve_init hΛ hΛT.le (hlam1 i) huP
      huxP hux_d (fun q hq ↦ hlam_b q hq i) hr_dom ⟨le_rfl, hr.1⟩).2).mono (Icc_subset_Icc le_rfl
      ht.2)); let ψ : ℝ → ℝ → ℝ := fun s τ ↦ h (cc i x s τ) τ (uP (cc i x s τ, τ)) i; let ψ' : ℝ →
      ℝ → ℝ := fun s τ ↦ -lam i x s (uP (x, s)) * (srcDX h uP uxP i τ (cc i x s τ) * cJ i x s τ);
      have htre : ContinuousOn (fun q : ℝ × ℝ ↦ ((x, q.1), q.2)) (timeTri t) :=
      (continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd; have htrm : MapsTo (fun
      q : ℝ × ℝ ↦ ((x, q.1), q.2)) (timeTri t) (domainD a b Λ T ×ˢ Icc 0 T) := fun q hq ↦
      ⟨mem_domainD_of_time_le hΛ hp ⟨hq.1.trans hq.2.1, hq.2.2⟩, ⟨hq.1, (hq.2.1.trans hq.2.2).trans
      ht.2⟩⟩; have hclt : ∀ q ∈ timeTri t, max 0 (min q.1 q.2) = q.2 := fun q hq ↦
      (by rw [min_eq_right hq.2.1, max_eq_right hq.1]); have hψc : ContinuousOn (uncurry ψ)
      (timeTri t) := (by
      refine ((hh_dom i).comp (htrc.comp htre htrm) (htrmp.comp htrm)).congr fun q hq ↦ ?_; dsimp
        only [uncurry, ψ, Function.comp_apply]; rw [hclt q hq]); have hψ'c : ContinuousOn (uncurry
      ψ') (timeTri t) := (by
      have hlam_tri : ContinuousOn (fun q : ℝ × ℝ ↦ -lam i x q.1 (uP (x, q.1))) (timeTri t) :=
        (hlam_dom i).neg.comp (continuousOn_const.prodMk continuousOn_fst) fun q hq ↦
        mem_domainD_of_time_le hΛ hp ⟨hq.1.trans hq.2.1, hq.2.2⟩; have h1 := (hsdc i).comp
        (htrc.comp htre htrm) (htrmp.comp htrm); have h2 := hJc.comp htre htrm; refine
        (hlam_tri.mul (h1.mul h2)).congr fun q hq ↦ ?_; change ψ' q.1 q.2 = -lam i x q.1 (uP (x,
        q.1)) * (srcDX h uP uxP i (max 0 (min q.1 q.2)) (cc i x q.1 (max 0 (min q.1 q.2))) * cJ i x
        q.1 (max 0 (min q.1 q.2))); dsimp only [ψ']; rw [hclt q hq]); have hψd : ∀ τ ∈ Icc 0 t, ∀ u
      ∈ Icc τ t, HasDerivWithinAt (fun v ↦ ψ v τ) (ψ' u τ) (Icc τ t) u := fun τ hτ u hu ↦ (by
      have hu_dom := mem_domainD_of_time_le hΛ hp ⟨hτ.1.trans hu.1, hu.2⟩; have hτ_u : τ ∈ Icc 0 u
        := ⟨hτ.1, hu.1⟩; have hcc_u := ((hasDeriv_charCurve_init hΛ hΛT.le (hlam1 i) huP huxP hux_d
        (fun q hq ↦ hlam_b q hq i) hu_dom hτ_u).2).mono (Icc_subset_Icc hτ.1 ht.2); have hccm :
        MapsTo (fun v ↦ cc i x v τ) (Icc τ t) (sliceX a b Λ τ) := fun v hv ↦ (charCurve_mem_sliceX
        hΛ hΛT.le (hlam1 i) huP huxP hux_d (fun q hq ↦ hlam_b q hq i) (mem_domainD_of_time_le hΛ hp
        ⟨hτ.1.trans hv.1, hv.2⟩) ⟨hτ.1, hv.1⟩).1; have hγ_dom : (cc i x u τ, τ) ∈ domainD a b Λ T
        := charCurve_mem_domainD hΛ hΛT.le (hlam1 i) huP huxP hux_d (fun q hq ↦ hlam_b q hq i)
        hu_dom hτ_u; have hh_slice := hasDerivWithinAt_partialX_comp (hh1 i) τ (fun j ↦ hux_d _
        hγ_dom j); refine (hh_slice.comp u hcc_u hccm).congr_deriv ?_; dsimp only [ψ', srcDX];
        ring); have hd2 := hasDerivWithinAt_integral_tri hr hψc hψ'c hψd; refine (hd1.add
      hd2).congr_deriv ?_; have hψ_rr : ψ r r = h x r (uP (x, r)) i :=
      (by simp [ψ, cc, charCurve_self a b Λ lam uP uxP i x hr_T]); have hint_pull : ∫ τ in (0 :
      ℝ)..r, ψ' r τ = -lam i x r (uP (x, r)) * ∫ τ in (0 : ℝ)..r, srcDX h uP uxP i τ (cc i x r τ) *
      cJ i x r τ := (by dsimp only [ψ']; exact intervalIntegral.integral_const_mul _ _); rw [hψ_rr,
      hint_pull]; dsimp only [utC, semilinearUt, uxC, semilinearUx, srcDX]; ring
  have hps : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n, HasDerivWithinAt (fun y ↦ uC (y, p.2) i) (uxC p i)
    (sliceX a b Λ p.2) p.1 ∧ HasDerivWithinAt (fun s ↦ uC (p.1, s) i) (utC p i) (Icc 0 p.2) p.2 :=
    by
    intro ⟨x, t⟩ hp i; have hp_mem := mem_domainD_iff.mp hp; have ht := hp_mem.1; have hx :=
      hp_mem.2; rcases continuousOn_charCurve_jac hΛ hT.le hΛT.le (hlam1 i) huP huxP hux_d (fun q
      hq ↦ hlam_b q hq i) with ⟨_, hJc, htrc, htrmp⟩; have hdx_slice : HasDerivWithinAt (fun y ↦ uC
      (y, t) i) (uxC (x, t) i) (sliceX a b Λ t) x := (by
      rw [sliceX_def]; have hd1 : HasDerivWithinAt (fun y ↦ uBar (cc i y t 0) i) (deriv (fun y ↦
        uBar y i) (cc i x t 0) * cJ i x t 0) (Icc (a + Λ * t) (b - Λ * t)) x := ((hd_uB i _).comp x
        ((hasDeriv_charCurve_init hΛ hΛT.le (hlam1 i) huP huxP hux_d (fun q hq ↦ hlam_b q hq i) hp
        ⟨le_rfl, ht.1⟩).1)).hasDerivWithinAt; let ψ : ℝ → ℝ → ℝ := fun y τ ↦ h (cc i y t τ) τ (uP
        (cc i y t τ, τ)) i; let ψ' : ℝ → ℝ → ℝ := fun y τ ↦ srcDX h uP uxP i τ (cc i y t τ) * cJ i
        y t τ; have hsle : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1, t), q.2)) (Icc (a + Λ * t) (b - Λ *
        t) ×ˢ Icc 0 t) := (continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd;
        have hslm : MapsTo (fun q : ℝ × ℝ ↦ ((q.1, t), q.2)) (Icc (a + Λ * t) (b - Λ * t) ×ˢ Icc 0
        t) (domainD a b Λ T ×ˢ Icc 0 T) := fun q hq ↦ ⟨mem_domainD_iff.mpr ⟨ht, hq.1⟩, ⟨hq.2.1,
        hq.2.2.trans ht.2⟩⟩; have hcle : ∀ q ∈ Icc (a + Λ * t) (b - Λ * t) ×ˢ Icc 0 t, max 0 (min t
        q.2) = q.2 := fun q hq ↦ (by rw [min_eq_right hq.2.2, max_eq_right hq.2.1]); have hψc :
        ContinuousOn (uncurry ψ) (Icc (a + Λ * t) (b - Λ * t) ×ˢ Icc 0 t) := (by
        refine ((hh_dom i).comp (htrc.comp hsle hslm) (htrmp.comp hslm)).congr fun q hq ↦ ?_; dsimp
          only [uncurry, ψ, Function.comp_apply]; rw [hcle q hq]); have hψ'c : ContinuousOn
        (uncurry ψ') (Icc (a + Λ * t) (b - Λ * t) ×ˢ Icc 0 t) := (by
        have h1 := (hsdc i).comp (htrc.comp hsle hslm) (htrmp.comp hslm); have h2 := hJc.comp hsle
          hslm; refine (h1.mul h2).congr fun q hq ↦ ?_; change ψ' q.1 q.2 = srcDX h uP uxP i (max 0
          (min t q.2)) (cc i q.1 t (max 0 (min t q.2))) * cJ i q.1 t (max 0 (min t q.2)); dsimp
          only [ψ']; rw [hcle q hq]); have hψd : ∀ y ∈ Icc (a + Λ * t) (b - Λ * t), ∀ τ ∈ Icc 0 t,
        HasDerivWithinAt (fun z ↦ ψ z τ) (ψ' y τ) (Icc (a + Λ * t) (b - Λ * t)) y := fun y hy τ hτ
        ↦ (by
        have hy_dom : (y, t) ∈ domainD a b Λ T := mem_domainD_iff.mpr ⟨ht, hy⟩; have hcc_y :
          HasDerivWithinAt (fun z ↦ cc i z t τ) (cJ i y t τ) (Icc (a + Λ * t) (b - Λ * t)) y :=
          (hasDeriv_charCurve_init hΛ hΛT.le (hlam1 i) huP huxP hux_d (fun q hq ↦ hlam_b q hq i)
          hy_dom hτ).1.hasDerivWithinAt; have hccm : MapsTo (fun z ↦ cc i z t τ) (Icc (a + Λ * t)
          (b - Λ * t)) (sliceX a b Λ τ) := fun z hz ↦ (charCurve_mem_sliceX hΛ hΛT.le (hlam1 i) huP
          huxP hux_d (fun q hq ↦ hlam_b q hq i) (mem_domainD_iff (p := (z, t)).mpr ⟨ht, hz⟩) hτ).1;
          have hγ_dom : (cc i y t τ, τ) ∈ domainD a b Λ T := charCurve_mem_domainD hΛ hΛT.le (hlam1
          i) huP huxP hux_d (fun q hq ↦ hlam_b q hq i) hy_dom hτ; have hh_slice :=
          hasDerivWithinAt_partialX_comp (hh1 i) τ (fun j ↦ hux_d _ hγ_dom j); exact hh_slice.comp
          y hcc_y hccm); have hd2 := hasDerivWithinAt_integral_Icc ht.1 hx hψc hψ'c hψd; exact
        hd1.add hd2); exact ⟨hdx_slice, hdt_all (x, t) hp i t ⟨ht.1, le_rfl⟩⟩
  have h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ i : Fin n, uC (x', r.2) i - uC r
    i = ∫ y in r.1..x', uxC (y, r.2) i := (by
    intro r hr x' hx' i; have hr_mem := mem_domainD_iff.mp hr; have hc_sl : ContinuousOn (fun y ↦
      uxC (y, r.2) i) (Icc (a + Λ * r.2) (b - Λ * r.2)) := ((continuous_apply i).comp_continuousOn
      huxC_c).comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ mem_domainD_iff.mpr
      ⟨hr_mem.1, hy⟩; exact sub_eq_integral_Icc (f := fun y ↦ uC (y, r.2) i) hr_mem.2
      (mem_sliceX_iff.mp hx') hc_sl fun y hy ↦
      (by rw [← sliceX_def]; exact (hps (y, r.2) (mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩) i).1)); have
    h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ i : Fin n, uC r i - uC (r.1, s) i = ∫ τ in
    s..r.2, utC (r.1, τ) i := (by
    intro r hr s hs i; have hr_mem := mem_domainD_iff.mp hr; have hc_sg : ContinuousOn (fun τ ↦ utC
      (r.1, τ) i) (Icc 0 r.2) := ((continuous_apply i).comp_continuousOn hutC_c).comp
      (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ mem_domainD_of_time_le hΛ hr hτ; exact
      sub_eq_integral_Icc hs ⟨hr_mem.1.1, le_rfl⟩ hc_sg (hdt_all r hr i)); have huC1 :=
    contDiffOn_one_domainD_of_integrals hΛ hT hΛT huxC_c hutC_c h_horiz h_vert; rw
    [isSemilinearIterateSolutionOn_def]; exact ⟨huC1, huxC_c, hutC_c, hinit, hps, hpde⟩
/-- Integrating-factor formula for `semilinearUx` along a characteristic curve. -/
private theorem ux_along_char_eq_fif {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a)
    {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {uBar : ℝ →
    (Fin n → ℝ)} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff ℝ 1 (uncurry3 (lam
    i))) (huP : ContinuousOn uP (domainD a b Λ T)) (huxP : ContinuousOn uxP (domainD a b Λ T))
    (hux_d : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP (y, p.2) j) (uxP p j)
    (sliceX a b Λ p.2) p.1) {x t τ : ℝ} (hp : (x, t) ∈ domainD a b Λ T) (hτ : τ ∈ Icc 0 t) :
    let γ := charCurve a b Λ T lam uP uxP i x t; semilinearUx a b Λ T lam h uBar uP uxP (γ τ, τ) i
      = forwardIntegratingFactor 0 (fun s ↦ -charSpeedDerivX lam uP uxP i s (γ s)) (fun s ↦ srcDX h
      uP uxP i s (γ s)) (deriv (fun y ↦ uBar y i) (γ 0)) τ := by
  intro γ; have ht := (mem_domainD_iff.mp hp).1; have hτ_T : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans
    ht.2⟩; have h0_T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩; have hJ_along : ∀ s ∈ Icc 0
    τ, charJacobian a b Λ T lam uP uxP i (γ τ) τ s = Real.exp (∫ ξ in s..τ, -charSpeedDerivX lam uP
    uxP i ξ (γ ξ)) := fun s hs ↦ (by
    have hs_T : s ∈ Icc 0 T := ⟨hs.1, (hs.2.trans hτ.2).trans ht.2⟩; rw [charJacobian_def,
      intervalIntegral.integral_neg, ← integral_symm s τ]; refine congrArg Real.exp (integral_congr
      fun ξ hξ ↦ ?_); have hξ_T : ξ ∈ Icc 0 T := uIcc_subset_Icc hτ_T hs_T hξ; dsimp only [γ]; rw
      [charCurve_comp hΛ hΛT hlam1 huP huxP hux_d ht hτ_T hξ_T]); rw [semilinearUx_def,
    forwardIntegratingFactor_apply]; dsimp only [γ] at hJ_along ⊢; rw [charCurve_comp hΛ hΛT hlam1
    huP huxP hux_d ht hτ_T h0_T, hJ_along 0 ⟨le_rfl, hτ.1⟩]; refine congrArg (_ + ·)
    (integral_congr fun s hs ↦ ?_); rw [uIcc_of_le hτ.1] at hs; have hs_T : s ∈ Icc 0 T := ⟨hs.1,
    (hs.2.trans hτ.2).trans ht.2⟩; rw [charCurve_comp hΛ hΛT hlam1 huP huxP hux_d ht hτ_T hs_T,
    hJ_along s hs]; dsimp only [srcDX]; ring
/-- Broad-solution characteristic ODE for $\mathfrak{v}_i = u^{(\nu)}_{i, x}$. -/
theorem hasDerivWithinAt_semilinearUx_along_charCurve {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 *
    Λ * T ≤ b - a) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} {uP uxP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff ℝ 1
    (uncurry3 (lam i))) (hh1 : ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) (huP : ContinuousOn
    uP (domainD a b Λ T)) (huxP : ContinuousOn uxP (domainD a b Λ T)) (hux_d : ∀ p ∈ domainD a b Λ
    T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1)
    (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2 (uP p)| ≤ Λ) {x t τ : ℝ} (hp : (x, t) ∈ domainD
    a b Λ T) (hτ : τ ∈ Icc 0 t) :
    let γ := charCurve a b Λ T lam uP uxP i x t; let v := semilinearUx a b Λ T lam h uBar uP uxP;
      HasDerivWithinAt (fun s ↦ v (γ s, s) i) ((partialX (fun y s u ↦ h y s u i) (γ τ) τ (uP (γ τ,
      τ)) + dotVec (partialU (fun y s u ↦ h y s u i) (γ τ) τ (uP (γ τ, τ))) (uxP (γ τ, τ))) -
      (partialX (lam i) (γ τ) τ (uP (γ τ, τ)) + dotVec (partialU (lam i) (γ τ) τ (uP (γ τ, τ)))
      (uxP (γ τ, τ))) * v (γ τ, τ) i) (Icc 0 t) τ := by
  intro γ v; rcases extCharSpeed_props hΛ hΛT hlam1 huP huxP hux_d with ⟨_, hcsdc, hFc, _, _, K, _,
    _, _, hKl⟩; have ht : t ∈ Icc 0 T := (mem_domainD_iff.mp hp).1; have hγc : ContinuousOn γ (Icc
    0 t) := (continuousOn_nonautFlow ht hFc hKl x).mono (Icc_subset_Icc le_rfl ht.2); have hγm :
    MapsTo (fun s ↦ (γ s, s)) (Icc 0 t) (domainD a b Λ T) := fun s hs ↦ charCurve_mem_domainD hΛ
    hΛT hlam1 huP huxP hux_d hlam_b hp hs; have hed : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, uP
    p)) (domainD a b Λ T) := continuousOn_fst.prodMk (continuousOn_snd.prodMk huP); have hsdc :
    ContinuousOn (fun p : ℝ × ℝ ↦ srcDX h uP uxP i p.2 p.1) (domainD a b Λ T) :=
    ((continuous_partialX hh1).comp_continuousOn hed).add (continuous_dotVec.comp_continuousOn
    (((continuous_partialU hh1).comp_continuousOn hed).prodMk huxP)); let g_fn : ℝ → ℝ := fun s ↦
    -charSpeedDerivX lam uP uxP i s (γ s); let f_fn : ℝ → ℝ := fun s ↦ srcDX h uP uxP i s (γ s);
    have hgc : ContinuousOn g_fn (Icc 0 t) := (hcsdc.comp (hγc.prodMk continuousOn_id) hγm).neg;
    have hfc : ContinuousOn f_fn (Icc 0 t) := hsdc.comp (hγc.prodMk continuousOn_id) hγm; have
    h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, hτ.1.trans hτ.2⟩; have hd :=
    hasDerivWithinAt_forwardIntegratingFactor ordConnected_Icc h0_mem hτ hgc hfc (deriv (fun y ↦
    uBar y i) (γ 0)); have heq : ∀ s ∈ Icc 0 t, v (γ s, s) i = forwardIntegratingFactor 0 g_fn f_fn
    (deriv (fun y ↦ uBar y i) (γ 0)) s := fun s hs ↦ ux_along_char_eq_fif hΛ hΛT hlam1 huP huxP
    hux_d hp hs; refine (hd.congr heq (heq τ hτ)).congr_deriv ?_; rw [← heq τ hτ]; dsimp only
    [g_fn, f_fn, charSpeedDerivX, srcDX]; ring
/-- Horizontal and vertical FTC integral identities and 2D `HasFDerivWithinAt` on `domainD`. -/
private theorem ftc_and_fderiv_of_partials {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) {u ux ut : ℝ × ℝ →
    (Fin n → ℝ)} (hu_c1 : ContDiffOn ℝ 1 u (domainD a b Λ T)) (hux : ContinuousOn ux (domainD a b Λ
    T)) (hut : ContinuousOn ut (domainD a b Λ T)) (hps : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n,
    HasDerivWithinAt (fun y ↦ u (y, p.2) j) (ux p j) (sliceX a b Λ p.2) p.1 ∧ HasDerivWithinAt (fun
    s ↦ u (p.1, s) j) (ut p j) (Icc 0 p.2) p.2) : (∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2,
    ∀ j : Fin n, u (x', r.2) j - u r j = ∫ y in r.1..x', ux (y, r.2) j) ∧ (∀ r ∈ domainD a b Λ T, ∀
    s ∈ Icc 0 r.2, ∀ j : Fin n, u r j - u (r.1, s) j = ∫ τ in s..r.2, ut (r.1, τ) j) ∧ (∀ p ∈
    domainD a b Λ T, HasFDerivWithinAt u (partialsCLM ux ut p) (domainD a b Λ T) p) := by
  have h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ j : Fin n, u (x', r.2) j - u r j
    = ∫ y in r.1..x', ux (y, r.2) j := (by
    intro r hr x' hx' j; have hr_mem := mem_domainD_iff.mp hr; have hc_sl : ContinuousOn (fun y ↦
      ux (y, r.2) j) (Icc (a + Λ * r.2) (b - Λ * r.2)) := ((continuous_apply j).comp_continuousOn
      hux).comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ mem_domainD_iff.mpr
      ⟨hr_mem.1, hy⟩; exact sub_eq_integral_Icc (f := fun y ↦ u (y, r.2) j) hr_mem.2
      (mem_sliceX_iff.mp hx') hc_sl fun y hy ↦
      (by rw [← sliceX_def]; exact (hps (y, r.2) (mem_domainD_iff.mpr ⟨hr_mem.1, hy⟩) j).1)); have
    h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ j : Fin n, u r j - u (r.1, s) j = ∫ τ in
    s..r.2, ut (r.1, τ) j := (by
    intro r hr s hs j; have hu_seg : ContinuousOn (fun τ ↦ u (r.1, τ) j) (Icc s r.2) :=
      ((continuous_apply j).comp_continuousOn hu_c1.continuousOn).comp (continuousOn_const.prodMk
      continuousOn_id) fun τ hτ ↦ mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hτ.1, hτ.2⟩; have
      hut_seg : ContinuousOn (fun τ ↦ ut (r.1, τ) j) (Icc s r.2) := ((continuous_apply
      j).comp_continuousOn hut).comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦
      mem_domainD_of_time_le hΛ hr ⟨hs.1.trans hτ.1, hτ.2⟩; refine
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hu_seg (fun w hw ↦ ?_)
      (hut_seg.intervalIntegrable_of_Icc hs.2)).symm; have hw_Icc : w ∈ Icc 0 r.2 := ⟨hs.1.trans
      hw.1.le, hw.2.le⟩; have hw_dom := mem_domainD_of_time_le hΛ hr hw_Icc; have hdiff_u :
      DifferentiableWithinAt ℝ u (domainD a b Λ T) (r.1, w) := (hu_c1.differentiableOn one_ne_zero)
      (r.1, w) hw_dom; have hseg_maps : MapsTo (fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) (domainD a b Λ T)
      := fun τ hτ ↦ mem_domainD_of_time_le hΛ hr hτ; have hseg_diff : DifferentiableWithinAt ℝ (fun
      τ : ℝ ↦ u (r.1, τ) j) (Icc 0 r.2) w := (by
      have h1 : DifferentiableWithinAt ℝ (u ∘ fun τ : ℝ ↦ (r.1, τ)) (Icc 0 r.2) w :=
        DifferentiableWithinAt.comp w hdiff_u (differentiableWithinAt_const r.1 |>.prodMk
        differentiableWithinAt_id) hseg_maps; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _
        : Fin n ↦ ℝ) j).differentiableAt.comp_differentiableWithinAt w h1); have hd_all :=
      hseg_diff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hs.1 hw.1) hw.2); have
      hd_left1 : HasDerivWithinAt (fun τ ↦ u (r.1, τ) j) (derivWithin (fun τ ↦ u (r.1, τ) j) (Icc 0
      r.2) w) (Icc 0 w) w := hd_all.hasDerivWithinAt; have hd_left2 : HasDerivWithinAt (fun τ ↦ u
      (r.1, τ) j) (ut (r.1, w) j) (Icc 0 w) w := (hps (r.1, w) hw_dom j).2; have huniq :=
      uniqueDiffOn_Icc (lt_of_le_of_lt hs.1 hw.1) w ⟨(lt_of_le_of_lt hs.1 hw.1).le, le_rfl⟩; have
      hderiv_eq := (hd_left1.derivWithin huniq).symm.trans (hd_left2.derivWithin huniq); exact
      hd_all.congr_deriv hderiv_eq); exact ⟨h_horiz, h_vert, fun p hp ↦
    hasFDerivWithinAt_domainD_of_integrals hΛ hux hut h_horiz h_vert hp⟩
/-- Linearity of `dotVec` in its second argument under scaling and addition. -/
private theorem dotVec_mul_add {n : ℕ} (v w₁ w₂ : Fin n → ℝ) (c : ℝ) : dotVec v (fun j ↦ w₁ j * c +
    w₂ j) = dotVec v w₁ * c + dotVec v w₂ := by
  simp only [dotVec_def, Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun
    j _ ↦ (by ring)
/-- Chain rule for `s ↦ f (γ s) s (u (γ s, s))` along a space-time curve. -/
private theorem hasDerivWithinAt_uncurry3_curve {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ} (hf :
    ContDiff ℝ 1 (uncurry3 f)) {γ : ℝ → ℝ} {u : ℝ × ℝ → (Fin n → ℝ)} {γ' τ : ℝ} {u' : Fin n → ℝ} {S
    : Set ℝ} (hγ : HasDerivWithinAt γ γ' S τ) (hu : ∀ j : Fin n, HasDerivWithinAt (fun s ↦ u (γ s,
    s) j) (u' j) S τ) : HasDerivWithinAt (fun s ↦ f (γ s) s (u (γ s, s))) (partialX f (γ τ) τ (u (γ
    τ, τ)) * γ' + partialT f (γ τ) τ (u (γ τ, τ)) + dotVec (partialU f (γ τ) τ (u (γ τ, τ))) u') S
    τ := by
  have hu_fderiv : HasFDerivWithinAt (fun s ↦ u (γ s, s)) (ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.toSpanSingleton ℝ (u' j)) S τ := hasFDerivWithinAt_pi'.mpr fun j ↦ (hu
    j).hasFDerivWithinAt; have hcurve : HasDerivWithinAt (fun s ↦ (γ s, s, u (γ s, s))) (γ', 1, u')
    S τ := (by
    have h1 := (hγ.hasFDerivWithinAt.prodMk ((hasDerivWithinAt_id τ S).hasFDerivWithinAt.prodMk
      hu_fderiv)).hasDerivWithinAt; refine h1.congr_deriv ?_; ext <;> simp); have hcomp :=
    (hf.differentiable one_ne_zero (γ τ, τ, u (γ τ, τ))).hasFDerivAt.comp_hasDerivWithinAt (f :=
    fun s ↦ (γ s, s, u (γ s, s))) τ hcurve; have hcomp' : HasDerivWithinAt (fun s ↦ f (γ s) s (u (γ
    s, s))) (fderiv ℝ (uncurry3 f) (γ τ, τ, u (γ τ, τ)) (γ', 1, u')) S τ := hcomp.congr (fun _ _ ↦
    by simp) (by simp); refine hcomp'.congr_deriv ?_; rw [fderiv_uncurry3_apply hf (γ τ) τ (u (γ τ,
    τ)) γ' 1 u']; ring
/-- Broad-solution characteristic ODE for $\mathfrak{w}_i = u^{(\nu)}_{i, t}$. -/
theorem hasDerivWithinAt_semilinearUt_along_charCurve {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 *
    Λ * T ≤ b - a) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} {uP uxP utP : ℝ × ℝ → (Fin n → ℝ)} {i : Fin n} (hlam1 : ContDiff ℝ 1
    (uncurry3 (lam i))) (hh1 : ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) (huP1 : ContDiffOn
    ℝ 1 uP (domainD a b Λ T)) (huxP : ContinuousOn uxP (domainD a b Λ T)) (hutP : ContinuousOn utP
    (domainD a b Λ T)) (hpartP : ∀ p ∈ domainD a b Λ T, ∀ j : Fin n, HasDerivWithinAt (fun y ↦ uP
    (y, p.2) j) (uxP p j) (sliceX a b Λ p.2) p.1 ∧ HasDerivWithinAt (fun s ↦ uP (p.1, s) j) (utP p
    j) (Icc 0 p.2) p.2) (hlam_b : ∀ p ∈ domainD a b Λ T, |lam i p.1 p.2 (uP p)| ≤ Λ) {x t τ : ℝ}
    (hp : (x, t) ∈ domainD a b Λ T) (hτ : τ ∈ Icc 0 t) :
    let γ := charCurve a b Λ T lam uP uxP i x t; let v := semilinearUx a b Λ T lam h uBar uP uxP
    let w := semilinearUt a b Λ T lam h uBar uP uxP; HasDerivWithinAt (fun s ↦ w (γ s, s) i)
      ((partialT (fun y s u ↦ h y s u i) (γ τ) τ (uP (γ τ, τ)) + dotVec (partialU (fun y s u ↦ h y
      s u i) (γ τ) τ (uP (γ τ, τ))) (utP (γ τ, τ))) - (partialT (lam i) (γ τ) τ (uP (γ τ, τ)) +
      dotVec (partialU (lam i) (γ τ) τ (uP (γ τ, τ))) (utP (γ τ, τ))) * v (γ τ, τ) i) (Icc 0 t) τ
      := by
  intro γ v w; have huP : ContinuousOn uP (domainD a b Λ T) := huP1.continuousOn; have hux_d := fun
    p hp j ↦ (hpartP p hp j).1; have hγm : MapsTo (fun s ↦ (γ s, s)) (Icc 0 t) (domainD a b Λ T) :=
    fun s hs ↦ charCurve_mem_domainD hΛ hΛT hlam1 huP huxP hux_d hlam_b hp hs; have hγ_deriv :
    HasDerivWithinAt γ (lam i (γ τ) τ (uP (γ τ, τ))) (Icc 0 t) τ := hasDerivAt_charCurve_time hΛ
    hΛT hlam1 huP huxP hux_d hlam_b hp hτ; have hfderiv_u := (ftc_and_fderiv_of_partials hΛ huP1
    huxP hutP hpartP).2.2 (γ τ, τ) (hγm hτ); have hu_curve := fun j ↦
    hasDerivWithinAt_along_curve_domainD hfderiv_u hγ_deriv hγm j; have hd_h :=
    hasDerivWithinAt_uncurry3_curve hh1 hγ_deriv hu_curve; have hd_lam :=
    hasDerivWithinAt_uncurry3_curve hlam1 hγ_deriv hu_curve; have hd_v :=
    hasDerivWithinAt_semilinearUx_along_charCurve (uBar := uBar) hΛ hΛT hlam1 hh1 huP huxP hux_d
    hlam_b hp hτ; refine (hd_h.sub (hd_lam.mul hd_v)).congr_deriv ?_; rw [dotVec_mul_add,
    dotVec_mul_add]; ring
mutual
/-- Picard iteration sequence $u^{(\nu)}(x, t)$ (`main.tex` lines 99–105, 148–167). -/
noncomputable def picardU {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ
    → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) : ℕ → ℝ × ℝ → (Fin n → ℝ)
  | 0 => fun p ↦ uBar p.1
  | ν + 1 => semilinearSol a b Λ T lam h uBar (picardU a b Λ T lam h uBar ν) (picardUx a b Λ T lam
      h uBar ν)
/-- Spatial partial derivative sequence $u^{(\nu)}_x(x, t)$ of the Picard iterates. -/
noncomputable def picardUx {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ
    → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) : ℕ → ℝ × ℝ → (Fin n → ℝ)
  | 0 => fun p i ↦ deriv (fun y ↦ uBar y i) p.1
  | ν + 1 => semilinearUx a b Λ T lam h uBar (picardU a b Λ T lam h uBar ν) (picardUx a b Λ T lam h
      uBar ν)
end
/-- Defining equation for `picardU`. -/
theorem picardU_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ → (Fin
    n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) : picardU a b Λ T lam h uBar ν = match ν
    with
      | 0 => fun p ↦ uBar p.1
      | m + 1 => semilinearSol a b Λ T lam h uBar (picardU a b Λ T lam h uBar m) (picardUx a b Λ T
          lam h uBar m) := by cases ν <;> simp [picardU]
/-- Defining equation for `picardUx`. -/
theorem picardUx_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ →
    (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) : picardUx a b Λ T lam h uBar ν =
    match ν with
      | 0 => fun p i ↦ deriv (fun y ↦ uBar y i) p.1
      | m + 1 => semilinearUx a b Λ T lam h uBar (picardU a b Λ T lam h uBar m) (picardUx a b Λ T
          lam h uBar m) := by cases ν <;> simp [picardUx]
/-- Temporal partial derivative sequence $u^{(\nu)}_t(x, t)$ of the Picard iterates. -/
noncomputable def picardUt {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ
    → (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) : ℕ → ℝ × ℝ → (Fin n → ℝ)
  | 0 => fun _ _ ↦ 0
  | ν + 1 => semilinearUt a b Λ T lam h uBar (picardU a b Λ T lam h uBar ν) (picardUx a b Λ T lam h
      uBar ν)
/-- Defining equation for `picardUt`. -/
theorem picardUt_def {n : ℕ} (a b Λ T : ℝ) (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (h : ℝ → ℝ →
    (Fin n → ℝ) → (Fin n → ℝ)) (uBar : ℝ → (Fin n → ℝ)) (ν : ℕ) : picardUt a b Λ T lam h uBar ν =
    match ν with
      | 0 => fun _ _ ↦ 0
      | m + 1 => semilinearUt a b Λ T lam h uBar (picardU a b Λ T lam h uBar m) (picardUx a b Λ T
          lam h uBar m) := by cases ν <;> rfl
/-- Pointwise algebraic Riccati majorant bound along a characteristic (`main.tex` line 198). -/
private theorem riccati_char_rhs_bound {n : ℕ} (hn : 0 < n) {C₂ Y Ymax V h_d l_d : ℝ} {h_u l_u u_d
    : Fin n → ℝ} (hC₂ : 0 ≤ C₂) (hY : 0 ≤ Y) (hYYmax : Y ≤ Ymax) (hh_d : |h_d| ≤ C₂) (h_hu_ld :
    ‖h_u‖ + |l_d| ≤ C₂) (hl_u : ‖l_u‖ ≤ C₂) (hu_d : ‖u_d‖ ≤ Y) : |(h_d + dotVec h_u u_d) - (l_d +
    dotVec l_u u_d) * V| ≤ C₂ * (1 + (n : ℝ) * Y) ^ 2 + (C₂ * (1 + (n : ℝ) * Ymax)) * max 0 (|V| -
    Y) ∧ (|V| ≤ Y → |(h_d + dotVec h_u u_d) - (l_d + dotVec l_u u_d) * V| ≤ C₂ * (1 + (n : ℝ) * Y)
    ^ 2) := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); have hY_le_nY : Y ≤ (n : ℝ) * Y :=
    (by nlinarith); have hdot_h : |dotVec h_u u_d| ≤ ‖h_u‖ * ((n : ℝ) * Y) := (abs_dotVec_le _
    _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_d (by positivity))
    (norm_nonneg _)); have hdot_l : |dotVec l_u u_d| ≤ ‖l_u‖ * ((n : ℝ) * Y) := (abs_dotVec_le _
    _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_d (by positivity))
    (norm_nonneg _)); let A := |h_d| + ‖h_u‖ * ((n : ℝ) * Y); let B := |l_d| + ‖l_u‖ * ((n : ℝ) *
    Y); have hB0 : 0 ≤ B := (by positivity); have hstep1 : |(h_d + dotVec h_u u_d) - (l_d + dotVec
    l_u u_d) * V| ≤ A + B * |V| := (by
    have htri1 := abs_sub_le (h_d + dotVec h_u u_d) 0 ((l_d + dotVec l_u u_d) * V); rw [sub_zero,
      zero_sub, abs_neg, abs_mul] at htri1; have htri2 := abs_add_le h_d (dotVec h_u u_d); have
      htri3 := abs_add_le l_d (dotVec l_u u_d); dsimp only [A, B]; nlinarith [abs_nonneg V]); have
    hAB_riccati : A + B * Y ≤ C₂ * (1 + (n : ℝ) * Y) ^ 2 := (by
    dsimp only [A, B]; have h1 : |l_d| * Y ≤ |l_d| * ((n : ℝ) * Y) := mul_le_mul_of_nonneg_left
      hY_le_nY (abs_nonneg _); have h2 : (‖h_u‖ + |l_d|) * ((n : ℝ) * Y) ≤ 2 * C₂ * ((n : ℝ) * Y)
      := (by have : 0 ≤ (n : ℝ) * Y := (by positivity); nlinarith); have h3 : ‖l_u‖ * ((n : ℝ) * Y)
      * Y ≤ C₂ * ((n : ℝ) * Y) ^ 2 := (by
      have : ‖l_u‖ * ((n : ℝ) * Y) * Y ≤ C₂ * ((n : ℝ) * Y) * ((n : ℝ) * Y) := mul_le_mul
        (mul_le_mul_of_nonneg_right hl_u (by positivity)) hY_le_nY hY (by positivity); linarith);
      linarith); have hB_le : B ≤ C₂ * (1 + (n : ℝ) * Ymax) := (by
    dsimp only [B]; have hld : |l_d| ≤ C₂ := (by linarith [norm_nonneg h_u]); have : ‖l_u‖ * ((n :
      ℝ) * Y) ≤ C₂ * ((n : ℝ) * Ymax) := mul_le_mul hl_u (mul_le_mul_of_nonneg_left hYYmax
      (by positivity)) (by positivity) hC₂; linarith); refine ⟨?_, fun hVY ↦ ?_⟩
  · have hV_split : |V| ≤ Y + max 0 (|V| - Y) :=
      (by have : |V| - Y ≤ max 0 (|V| - Y) := le_max_right 0 _; linarith); have h1 := hstep1.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV_split hB0)); rw [mul_add, ← add_assoc]
      at h1; exact h1.trans (add_le_add hAB_riccati (mul_le_mul_of_nonneg_right hB_le (le_max_left
      0 _)))
  · exact hstep1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hVY hB0)).trans hAB_riccati)
/-- Single-step Riccati comparison bound for `(uP, uxP, utP) ↦ (uC, uxC, utC)`. -/
private theorem step2_riccati_step {n : ℕ} {a b Λ T C₁ C₂ : ℝ} (hn : 0 < n) (hab : a < b) (hΛ : 0 <
    Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n
    C₁ C₂) (hΛT : 2 * Λ * T < b - a) (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) *
    majorantYBar n C₁ C₂ s) ≤ 1) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) →
    (Fin n → ℝ)} {uBar : ℝ → (Fin n → ℝ)} {uP uxP utP : ℝ × ℝ → (Fin n → ℝ)} (hlam1 : ∀ i : Fin n,
    ContDiff ℝ 1 (uncurry3 (lam i))) (hh1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t
    u i))) (huB1 : ContDiff ℝ 1 uBar) (hlb : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
    |lam i q.1 q.2.1 q.2.2| ≤ Λ) (huBC1 : ∀ x ∈ Icc a b, ∀ i : Fin n, |deriv (fun y ↦ uBar y i) x|
    ≤ C₁ ∧ |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁) (hC2 : ∀ q ∈
    compactBox a b (constC0 a b uBar), ∀ i : Fin n, |partialX (fun x t u ↦ h x t u i) q.1 q.2.1
    q.2.2| ≤ C₂ ∧ |partialT (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧ ‖partialU (fun x t u ↦
    h x t u i) q.1 q.2.1 q.2.2‖ + |partialX (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧ ‖partialU (fun x t u ↦
    h x t u i) q.1 q.2.1 q.2.2‖ + |partialT (lam i) q.1 q.2.1 q.2.2| ≤ C₂ ∧ ‖partialU (lam i) q.1
    q.2.1 q.2.2‖ ≤ C₂) (huP1 : ContDiffOn ℝ 1 uP (domainD a b Λ T)) (huxP_c : ContinuousOn uxP
    (domainD a b Λ T)) (hutP_c : ContinuousOn utP (domainD a b Λ T)) (hinP : ∀ x ∈ Icc a b, uP (x,
    0) = uBar x) (hpartP : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n, HasDerivWithinAt (fun y ↦ uP (y,
    p.2) i) (uxP p i) (sliceX a b Λ p.2) p.1 ∧ HasDerivWithinAt (fun s ↦ uP (p.1, s) i) (utP p i)
    (Icc 0 p.2) p.2) (huP_b : ∀ p ∈ domainD a b Λ T, ‖uP p‖ ≤ constC0 a b uBar + 1) (huxP_b : ∀ p ∈
    domainD a b Λ T, ‖uxP p‖ ≤ majorantYBar n C₁ C₂ p.2) (hutP_b : ∀ p ∈ domainD a b Λ T, ‖utP p‖ ≤
    majorantYBar n C₁ C₂ p.2) :
    let uC := semilinearSol a b Λ T lam h uBar uP uxP
    let uxC := semilinearUx a b Λ T lam h uBar uP uxP
    let utC := semilinearUt a b Λ T lam h uBar uP uxP; IsSemilinearIterateSolutionOn a b Λ T lam h
      uBar uP uC uxC utC ∧ (∀ p ∈ domainD a b Λ T, ‖uC p‖ ≤ constC0 a b uBar + 1) ∧ (∀ p ∈ domainD
      a b Λ T, ‖uxC p‖ ≤ majorantYBar n C₁ C₂ p.2 ∧ ‖utC p‖ ≤ majorantYBar n C₁ C₂ p.2) := by
  intro uC uxC utC; have hn_one : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); have hbm : ∀ p ∈
    domainD a b Λ T, (p.1, p.2, uP p) ∈ compactBox a b (constC0 a b uBar) := fun p hp ↦ (by
    rw [mem_compactBox_iff]; have ht := (mem_domainD_iff.mp hp).1; exact
      ⟨fst_mem_Icc_of_mem_domainD hΛ.le hp, ⟨ht.1, ht.2.trans hT1⟩, huP_b p hp⟩); have hlam_b : ∀ p
    ∈ domainD a b Λ T, ∀ i : Fin n, |lam i p.1 p.2 (uP p)| ≤ Λ := fun p hp i ↦ hlb (p.1, p.2, uP p)
    (hbm p hp) i; have hux_d := fun p hp j ↦ (hpartP p hp j).1; have hsol :=
    isSemilinearIterateSolutionOn_semilinearSol hΛ.le hT0 hΛT hlam1 hh1 huB1 huP1.continuousOn
    huxP_c hux_d hlam_b; rcases isSemilinearIterateSolutionOn_def a b Λ T lam h uBar uP uC uxC utC
    ▸ hsol with ⟨huC1, huxC_c, hutC_c, hinC, hpartC, _⟩; have hder_b : ∀ p ∈ domainD a b Λ T, ‖uxC
    p‖ ≤ majorantYBar n C₁ C₂ p.2 ∧ ‖utC p‖ ≤ majorantYBar n C₁ C₂ p.2 := by
    rintro ⟨x, t⟩ hp; have ht := (mem_domainD_iff.mp hp).1; have hYt_nonneg := majorantYBar_nonneg
      hn hC₁ hC₂ ht.1 (lt_of_le_of_lt ht.2 hT_lt); have hcomp_i : ∀ i : Fin n, |uxC (x, t) i| ≤
      majorantYBar n C₁ C₂ t ∧ |utC (x, t) i| ≤ majorantYBar n C₁ C₂ t := fun i ↦ by
      let γ : ℝ → ℝ := charCurve a b Λ T lam uP uxP i x t; rcases extCharSpeed_props hΛ.le hΛT.le
        (hlam1 i) huP1.continuousOn huxP_c hux_d with ⟨_, _, hFc, _, _, K_lip, _, _, _, hKl⟩; have
        hγc : ContinuousOn γ (Icc 0 t) := (continuousOn_nonautFlow ht hFc hKl x).mono
        (Icc_subset_Icc le_rfl ht.2); have hγm : MapsTo (fun s ↦ (γ s, s)) (Icc 0 t) (domainD a b Λ
        T) := fun s hs ↦ charCurve_mem_domainD hΛ.le hΛT.le (hlam1 i) huP1.continuousOn huxP_c
        hux_d (fun q hq ↦ hlam_b q hq i) hp hs; have hγ0_mem : γ 0 ∈ Icc a b :=
        fst_mem_Icc_of_mem_domainD hΛ.le (hγm ⟨le_rfl, ht.1⟩); let V : ℝ → ℝ := fun s ↦ uxC (γ s,
        s) i; let W : ℝ → ℝ := fun s ↦ utC (γ s, s) i; let Y : ℝ → ℝ := majorantYBar n C₁ C₂; have
        hVc : ContinuousOn V (Icc 0 t) := ((continuous_apply i).comp_continuousOn huxC_c).comp
        (hγc.prodMk continuousOn_id) hγm; have hWc : ContinuousOn W (Icc 0 t) := ((continuous_apply
        i).comp_continuousOn hutC_c).comp (hγc.prodMk continuousOn_id) hγm; have hYc : ContinuousOn
        Y (Icc 0 t) := (continuousOn_majorantYBar hn hC₁ hC₂ hT_lt).mono (Icc_subset_Icc le_rfl
        ht.2); have hY2c : ContinuousOn (fun s ↦ C₂ * (1 + (n : ℝ) * Y s) ^ 2) (Icc 0 t) :=
        continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hYc)).pow 2); have
        hV0_eq : V 0 = deriv (fun y ↦ uBar y i) (γ 0) := (by
        have h0 := ux_along_char_eq_fif (h := h) (uBar := uBar) hΛ.le hΛT.le (hlam1 i)
          huP1.continuousOn huxP_c hux_d hp ⟨le_rfl, ht.1⟩; simpa only [V, uxC,
          ODE.forwardIntegratingFactor_init] using h0); have hV0_le : |V 0| ≤ C₁ :=
        (by rw [hV0_eq]; exact (huBC1 (γ 0) hγ0_mem i).1); have hW0_le : |W 0| ≤ C₁ := (by
        have hW0_eq : W 0 = h (γ 0) 0 (uBar (γ 0)) i - lam i (γ 0) 0 (uBar (γ 0)) * deriv (fun y ↦
          uBar y i) (γ 0) := (by
          change semilinearUt a b Λ T lam h uBar uP uxP (γ 0, 0) i = _; rw [semilinearUt_def];
            dsimp only; rw [hinP (γ 0) hγ0_mem, ← hV0_eq]); rw [hW0_eq]; exact (huBC1 (γ 0) hγ0_mem
          i).2); let V' : ℝ → ℝ := fun s ↦ (partialX (fun y r u ↦ h y r u i) (γ s) s (uP (γ s, s))
        + dotVec (partialU (fun y r u ↦ h y r u i) (γ s) s (uP (γ s, s))) (uxP (γ s, s))) -
        (partialX (lam i) (γ s) s (uP (γ s, s)) + dotVec (partialU (lam i) (γ s) s (uP (γ s, s)))
        (uxP (γ s, s))) * V s; let W' : ℝ → ℝ := fun s ↦ (partialT (fun y r u ↦ h y r u i) (γ s) s
        (uP (γ s, s)) + dotVec (partialU (fun y r u ↦ h y r u i) (γ s) s (uP (γ s, s))) (utP (γ s,
        s))) - (partialT (lam i) (γ s) s (uP (γ s, s)) + dotVec (partialU (lam i) (γ s) s (uP (γ s,
        s))) (utP (γ s, s))) * V s; have heγ : ContinuousOn (fun s ↦ (γ s, s, uP (γ s, s))) (Icc 0
        t) := hγc.prodMk (continuousOn_id.prodMk (huP1.continuousOn.comp (hγc.prodMk
        continuousOn_id) hγm)); have hV'c : ContinuousOn V' (Icc 0 t) := (((continuous_partialX
        (hh1 i)).comp_continuousOn heγ).add (continuous_dotVec.comp_continuousOn
        (((continuous_partialU (hh1 i)).comp_continuousOn heγ).prodMk (huxP_c.comp (hγc.prodMk
        continuousOn_id) hγm)))).sub ((((continuous_partialX (hlam1 i)).comp_continuousOn heγ).add
        (continuous_dotVec.comp_continuousOn (((continuous_partialU (hlam1 i)).comp_continuousOn
        heγ).prodMk (huxP_c.comp (hγc.prodMk continuousOn_id) hγm)))).mul hVc); have hW'c :
        ContinuousOn W' (Icc 0 t) := (((continuous_partialT (hh1 i)).comp_continuousOn heγ).add
        (continuous_dotVec.comp_continuousOn (((continuous_partialU (hh1 i)).comp_continuousOn
        heγ).prodMk (hutP_c.comp (hγc.prodMk continuousOn_id) hγm)))).sub ((((continuous_partialT
        (hlam1 i)).comp_continuousOn heγ).add (continuous_dotVec.comp_continuousOn
        (((continuous_partialU (hlam1 i)).comp_continuousOn heγ).prodMk (hutP_c.comp (hγc.prodMk
        continuousOn_id) hγm)))).mul hVc); let Bc : ℝ := C₂ * (1 + (n : ℝ) * Y t); have hB0 : 0 ≤
        Bc := (by positivity); have hV'b : ∀ s ∈ Icc 0 t, |V' s| ≤ C₂ * (1 + (n : ℝ) * Y s) ^ 2 +
        Bc * max 0 (|V s| - Y s) := fun s hs ↦ (by
        have hs_dom := hγm hs; rcases hC2 _ (hbm (γ s, s) hs_dom) i with ⟨h_hx, _, h_hu_lx, _,
          h_lu⟩; have hYs0 := majorantYBar_nonneg hn hC₁ hC₂ hs.1 (lt_of_le_of_lt (hs.2.trans ht.2)
          hT_lt); have hYs_le_Yt := majorantYBar_mono hn hC₁ hC₂ hs.2 (lt_of_le_of_lt ht.2 hT_lt);
          exact (riccati_char_rhs_bound hn hC₂.le hYs0 hYs_le_Yt h_hx h_hu_lx h_lu (huxP_b (γ s, s)
          hs_dom)).1); let φ : ℝ → ℝ := fun τ ↦ max 0 (|V τ| - Y τ); have hφc : ContinuousOn φ (Icc
        0 t) := continuousOn_const.sup (hVc.abs.sub hYc); have hφg : ∀ τ ∈ Icc 0 t, φ τ ≤ 0 + Bc *
        ∫ s in (0 : ℝ)..τ, φ s := fun τ hτ ↦ (by
        have hsub_τ : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc le_rfl hτ.2; have hV_ftc :=
          sub_eq_integral_Icc ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ (hV'c.mono hsub_τ) fun s hs ↦
          (hasDerivWithinAt_semilinearUx_along_charCurve hΛ.le hΛT.le (hlam1 i) (hh1 i)
          huP1.continuousOn huxP_c hux_d (fun q hq ↦ hlam_b q hq i) hp (hsub_τ hs)).mono hsub_τ;
          have hint1 : IntervalIntegrable (fun s ↦ C₂ * (1 + (n : ℝ) * Y s) ^ 2) volume 0 τ :=
          (hY2c.mono hsub_τ).intervalIntegrable_of_Icc hτ.1; have hint2 : IntervalIntegrable (fun s
          ↦ Bc * φ s) volume 0 τ := ((continuousOn_const.mul hφc).mono
          hsub_τ).intervalIntegrable_of_Icc hτ.1; have hint_le := norm_integral_le_of_norm_le (f :=
          V') (g := fun s ↦ C₂ * (1 + (n : ℝ) * Y s) ^ 2 + Bc * φ s) hτ.1 (Eventually.of_forall fun
          s hs ↦ (by rw [norm_eq_abs]; exact hV'b s ⟨hs.1.le, hs.2.trans hτ.2⟩)) (hint1.add hint2);
          have hY_eq := majorantYBar_eq_add_integral hn hC₁ hC₂ hT_lt ⟨hτ.1, hτ.2.trans ht.2⟩; have
          hsplit_int : (∫ s in (0 : ℝ)..τ, (C₂ * (1 + (n : ℝ) * Y s) ^ 2 + Bc * φ s)) = (∫ s in (0
          : ℝ)..τ, C₂ * (1 + (n : ℝ) * Y s) ^ 2) + Bc * ∫ s in (0 : ℝ)..τ, φ s :=
          (by rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul Bc φ]); have hVτ_le
          : |V τ| ≤ Y τ + Bc * ∫ s in (0 : ℝ)..τ, φ s := (by
          have htri : |V τ| ≤ |V 0| + |V τ - V 0| :=
            (by simpa only [add_sub_cancel] using abs_add_le (V 0) (V τ - V 0)); rw [hV_ftc, ←
            norm_eq_abs (∫ s in (0 : ℝ)..τ, V' s)] at htri; linarith [htri, hV0_le, hint_le,
            hsplit_int, hY_eq]); have hnonneg : 0 ≤ Bc * ∫ s in (0 : ℝ)..τ, φ s := mul_nonneg hB0
          (integral_nonneg hτ.1 fun s _ ↦ le_max_left 0 _); rw [zero_add]; exact max_le hnonneg
          (by linarith)); have hV_le_Y : ∀ τ ∈ Icc 0 t, |V τ| ≤ Y τ := fun τ hτ ↦ (by
        have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφc hB0 hφg τ hτ; have hφ_le : φ τ ≤
          0 := (by simpa only [zero_mul] using hgr); have hsub := (le_max_right 0 _).trans hφ_le;
          linarith); have hVt : |uxC (x, t) i| ≤ majorantYBar n C₁ C₂ t := (by
        have h1 := hV_le_Y t ⟨ht.1, le_rfl⟩; simpa only [V, γ, charCurve_self a b Λ lam uP uxP i x
          ht, Y] using h1); have hW'b : ∀ s ∈ Icc 0 t, |W' s| ≤ C₂ * (1 + (n : ℝ) * Y s) ^ 2 := fun
        s hs ↦ (by
        have hs_dom := hγm hs; rcases hC2 _ (hbm (γ s, s) hs_dom) i with ⟨_, h_ht, _, h_hu_lt,
          h_lu⟩; have hYs0 := majorantYBar_nonneg hn hC₁ hC₂ hs.1 (lt_of_le_of_lt (hs.2.trans ht.2)
          hT_lt); exact (riccati_char_rhs_bound hn hC₂.le hYs0 le_rfl h_ht h_hu_lt h_lu (hutP_b (γ
          s, s) hs_dom)).2 (hV_le_Y s hs)); have hW_ftc := sub_eq_integral_Icc ⟨le_rfl, ht.1⟩
        ⟨ht.1, le_rfl⟩ hW'c fun s hs ↦ hasDerivWithinAt_semilinearUt_along_charCurve hΛ.le hΛT.le
        (hlam1 i) (hh1 i) huP1 huxP_c hutP_c hpartP (fun q hq ↦ hlam_b q hq i) hp hs; have
        hW_int_le := norm_integral_le_of_norm_le (f := W') (g := fun s ↦ C₂ * (1 + (n : ℝ) * Y s) ^
        2) ht.1 (Eventually.of_forall fun s hs ↦
        (by rw [norm_eq_abs]; exact hW'b s ⟨hs.1.le, hs.2⟩)) (hY2c.intervalIntegrable_of_Icc (μ :=
        volume) ht.1); have hYt_eq := majorantYBar_eq_add_integral hn hC₁ hC₂ hT_lt ht; have hWt :
        |utC (x, t) i| ≤ majorantYBar n C₁ C₂ t := (by
        have htri : |W t| ≤ |W 0| + |W t - W 0| :=
          (by simpa only [add_sub_cancel] using abs_add_le (W 0) (W t - W 0)); rw [hW_ftc, ←
          norm_eq_abs (∫ s in (0 : ℝ)..t, W' s)] at htri; have hle : |W t| ≤ majorantYBar n C₁ C₂ t
          := (by linarith [htri, hW0_le, hW_int_le, hYt_eq]); simpa only [W, γ, charCurve_self a b
          Λ lam uP uxP i x ht] using hle); exact ⟨hVt, hWt⟩
    exact ⟨pi_norm_le_iff_of_nonneg hYt_nonneg |>.mpr fun i ↦ (hcomp_i i).1,
      pi_norm_le_iff_of_nonneg hYt_nonneg |>.mpr fun i ↦ (hcomp_i i).2⟩
  have huC_b : ∀ p ∈ domainD a b Λ T, ‖uC p‖ ≤ constC0 a b uBar + 1 := (by
    rintro ⟨x, t⟩ hp; have ht := (mem_domainD_iff.mp hp).1; have hx_ab :=
      fst_mem_Icc_of_mem_domainD hΛ.le hp; rcases norm_uBar_le_constC0 hab.le
      huB1.continuous.continuousOn with ⟨hC0_nonneg, hC0⟩; have h_vert :=
      (ftc_and_fderiv_of_partials hΛ.le huC1 huxC_c hutC_c hpartC).2.1 (x, t) hp 0 ⟨le_rfl, ht.1⟩;
      refine pi_norm_le_iff_of_nonneg (by linarith) |>.mpr fun i ↦ ?_; rw [norm_eq_abs]; have
      hftc_i := h_vert i; rw [hinC x hx_ab] at hftc_i; have htri : |uC (x, t) i| ≤ |uBar x i| + |uC
      (x, t) i - uBar x i| :=
      (by simpa only [add_sub_cancel] using abs_add_le (uBar x i) (uC (x, t) i - uBar x i)); have
      hu0_le := (abs_apply_le_norm_and_vecL1Norm (uBar x) i).1.trans (hC0 x hx_ab); have hY_int :
      IntervalIntegrable (fun s ↦ (n : ℝ) * majorantYBar n C₁ C₂ s) volume 0 t :=
      ((continuousOn_const.mul (continuousOn_majorantYBar hn hC₁ hC₂ hT_lt)).mono (Icc_subset_Icc
      le_rfl ht.2)).intervalIntegrable_of_Icc ht.1; have hint_le := norm_integral_le_of_norm_le (f
      := fun s ↦ utC (x, s) i) (g := fun s ↦ (n : ℝ) * majorantYBar n C₁ C₂ s) ht.1
      (Eventually.of_forall fun s hs ↦ (by
      have hs_dom := mem_domainD_of_time_le hΛ.le hp ⟨hs.1.le, hs.2⟩; have hYs0 :=
        majorantYBar_nonneg hn hC₁ hC₂ hs.1.le (lt_of_le_of_lt (hs.2.trans ht.2) hT_lt); have h1 :=
        (abs_apply_le_norm_and_vecL1Norm (utC (x, s)) i).1.trans (hder_b (x, s) hs_dom).2; rw
        [norm_eq_abs]; nlinarith)) hY_int; rw [hftc_i, ← norm_eq_abs (∫ τ in (0 : ℝ)..t, utC (x, τ)
      i)] at htri; linarith [htri, hu0_le, hint_le, hTi t ht]); exact ⟨hsol, huC_b, hder_b⟩
/-- **Step 2 inductive bounds** (`main.tex` lines 148–201, Eqs. `(6)_\nu` and `(10)_\nu`). -/
theorem step2_inductive_bounds {n : ℕ} {a b Λ T C₁ C₂ : ℝ} (hn : 0 < n) (hab : a < b) (hΛ : 0 < Λ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hT0 : 0 < T) (hT1 : T ≤ 1) (hT_lt : T < majorantBlowUpTime n C₁
    C₂) (hΛT : 2 * Λ * T < b - a) (hTi : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar
    n C₁ C₂ s) ≤ 1) {lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} (hlam1 : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i))) (hh1 : ∀ i :
    Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) (huB1 : ContDiff ℝ 1 uBar) (hlb : ∀ q ∈
    compactBox a b (constC0 a b uBar), ∀ i : Fin n, |lam i q.1 q.2.1 q.2.2| ≤ Λ) (huBC1 : ∀ x ∈ Icc
    a b, ∀ i : Fin n, |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧ |h x 0 (uBar x) i - lam i x 0 (uBar x) *
    deriv (fun y ↦ uBar y i) x| ≤ C₁) (hC2 : ∀ q ∈ compactBox a b (constC0 a b uBar), ∀ i : Fin n,
    |partialX (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2| ≤ C₂ ∧ |partialT (fun x t u ↦ h x t u i) q.1
    q.2.1 q.2.2| ≤ C₂ ∧ ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialX (lam i) q.1
    q.2.1 q.2.2| ≤ C₂ ∧ ‖partialU (fun x t u ↦ h x t u i) q.1 q.2.1 q.2.2‖ + |partialT (lam i) q.1
    q.2.1 q.2.2| ≤ C₂ ∧ ‖partialU (lam i) q.1 q.2.1 q.2.2‖ ≤ C₂) (ν : ℕ) :
    let u := picardU a b Λ T lam h uBar; let ux := picardUx a b Λ T lam h uBar
    let ut := picardUt a b Λ T lam h uBar; ContDiffOn ℝ 1 (u ν) (domainD a b Λ T) ∧ ContinuousOn
      (ux ν) (domainD a b Λ T) ∧ ContinuousOn (ut ν) (domainD a b Λ T) ∧ (∀ x ∈ Icc a b, u ν (x, 0)
      = uBar x) ∧ (∀ p ∈ domainD a b Λ T, ∀ i : Fin n, HasDerivWithinAt (fun y ↦ u ν (y, p.2) i)
      (ux ν p i) (sliceX a b Λ p.2) p.1 ∧ HasDerivWithinAt (fun s ↦ u ν (p.1, s) i) (ut ν p i) (Icc
      0 p.2) p.2) ∧ (∀ p ∈ domainD a b Λ T, ‖u ν p‖ ≤ constC0 a b uBar + 1) ∧ (∀ p ∈ domainD a b Λ
      T, ‖ux ν p‖ ≤ majorantYBar n C₁ C₂ p.2 ∧ ‖ut ν p‖ ≤ majorantYBar n C₁ C₂ p.2 ∧ vecL1Norm (ux
      ν p) ≤ (n : ℝ) * majorantYBar n C₁ C₂ p.2 ∧ vecL1Norm (ut ν p) ≤ (n : ℝ) * majorantYBar n C₁
      C₂ p.2) ∧ IsSemilinearIterateSolutionOn a b Λ T lam h uBar (u ν) (u (ν + 1)) (ux (ν + 1)) (ut
      (ν + 1)) := by
  let u := picardU a b Λ T lam h uBar; let ux := picardUx a b Λ T lam h uBar; let ut := picardUt a
    b Λ T lam h uBar; let P : ℕ → Prop := fun m ↦ ContDiffOn ℝ 1 (u m) (domainD a b Λ T) ∧
    ContinuousOn (ux m) (domainD a b Λ T) ∧ ContinuousOn (ut m) (domainD a b Λ T) ∧ (∀ x ∈ Icc a b,
    u m (x, 0) = uBar x) ∧ (∀ p ∈ domainD a b Λ T, ∀ i : Fin n, HasDerivWithinAt (fun y ↦ u m (y,
    p.2) i) (ux m p i) (sliceX a b Λ p.2) p.1 ∧ HasDerivWithinAt (fun s ↦ u m (p.1, s) i) (ut m p
    i) (Icc 0 p.2) p.2) ∧ (∀ p ∈ domainD a b Λ T, ‖u m p‖ ≤ constC0 a b uBar + 1) ∧ (∀ p ∈ domainD
    a b Λ T, ‖ux m p‖ ≤ majorantYBar n C₁ C₂ p.2 ∧ ‖ut m p‖ ≤ majorantYBar n C₁ C₂ p.2); have hnext
    : ∀ m : ℕ, P m → IsSemilinearIterateSolutionOn a b Λ T lam h uBar (u m) (u (m + 1)) (ux (m +
    1)) (ut (m + 1)) ∧ P (m + 1) := (by
    intro m ⟨hum_c1, huxm_cont, hutm_cont, hinitm, hpm', humb, hdmb⟩; have hstep :=
      step2_riccati_step hn hab hΛ hC₁ hC₂ hT0 hT1 hT_lt hΛT hTi hlam1 hh1 huB1 hlb huBC1 hC2
      hum_c1 huxm_cont hutm_cont hinitm hpm' humb (fun p hp ↦ (hdmb p hp).1) (fun p hp ↦ (hdmb p
      hp).2); have hu_succ : u (m + 1) = semilinearSol a b Λ T lam h uBar (u m) (ux m) :=
      picardU_def a b Λ T lam h uBar (m + 1); have hux_succ : ux (m + 1) = semilinearUx a b Λ T lam
      h uBar (u m) (ux m) := picardUx_def a b Λ T lam h uBar (m + 1); have hut_succ : ut (m + 1) =
      semilinearUt a b Λ T lam h uBar (u m) (ux m) := picardUt_def a b Λ T lam h uBar (m + 1); rw
      [← hu_succ, ← hux_succ, ← hut_succ] at hstep; rcases hstep with ⟨hss, husb, hdsb⟩; rcases
      isSemilinearIterateSolutionOn_def a b Λ T lam h uBar (u m) (u (m + 1)) (ux (m + 1)) (ut (m +
      1)) ▸ hss with ⟨hu_c1, hux_cont, hut_cont, hinit, hps, _⟩; exact ⟨hss, hu_c1, hux_cont,
      hut_cont, hinit, hps, husb, hdsb⟩); have hcore : ∀ m : ℕ, P m := by
    intro m; induction m with
    | zero =>
      have hu0_eq : u 0 = fun p : ℝ × ℝ ↦ uBar p.1 := picardU_def a b Λ T lam h uBar 0; have
        hux0_eq : ux 0 = fun (p : ℝ × ℝ) (i : Fin n) ↦ deriv (fun y ↦ uBar y i) p.1 := picardUx_def
        a b Λ T lam h uBar 0; have hut0_eq : ut 0 = fun (_ : ℝ × ℝ) (_ : Fin n) ↦ (0 : ℝ) :=
        picardUt_def a b Λ T lam h uBar 0; have hu0_c1 : ContDiffOn ℝ 1 (u 0) (domainD a b Λ T) :=
        (by rw [hu0_eq]; exact (huB1.comp contDiff_fst).contDiffOn); have hux0_cont : ContinuousOn
        (ux 0) (domainD a b Λ T) := (by
        rw [hux0_eq]; refine continuousOn_pi.mpr fun i ↦ ?_; have heq : (fun p : ℝ × ℝ ↦ deriv (fun
          y ↦ uBar y i) p.1) = fun p ↦ fderiv ℝ uBar p.1 1 i := funext fun p ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          i).hasFDerivAt.comp_hasDerivAt p.1 (huB1.differentiable one_ne_zero
          p.1).hasFDerivAt.hasDerivAt).deriv; rw [heq]; exact ((continuous_apply i).comp
          (((huB1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
          continuous_const)).continuousOn); have hut0_cont : ContinuousOn (ut 0) (domainD a b Λ T)
        := (by rw [hut0_eq]; exact continuousOn_const); have hinit0 : ∀ x ∈ Icc a b, u 0 (x, 0) =
        uBar x := fun x _ ↦ (by rw [hu0_eq]); have hp0 : ∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
        HasDerivWithinAt (fun y ↦ u 0 (y, p.2) i) (ux 0 p i) (sliceX a b Λ p.2) p.1 ∧
        HasDerivWithinAt (fun s ↦ u 0 (p.1, s) i) (ut 0 p i) (Icc 0 p.2) p.2 := (by
        intro p _ i; rw [hu0_eq, hux0_eq, hut0_eq]; have hd_x := (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt p.1 (huB1.differentiable
          one_ne_zero p.1).hasFDerivAt.hasDerivAt; refine ⟨(hd_x.congr_deriv
          hd_x.deriv.symm).hasDerivWithinAt, hasDerivWithinAt_const p.2 (Icc 0 p.2) (uBar p.1 i)⟩);
        have hu0b : ∀ p ∈ domainD a b Λ T, ‖u 0 p‖ ≤ constC0 a b uBar + 1 := fun p hp ↦ (by
        rw [hu0_eq]; have hx := fst_mem_Icc_of_mem_domainD hΛ.le hp; have hle :=
          (norm_uBar_le_constC0 hab.le huB1.continuous.continuousOn).2 p.1 hx; linarith); have hd0b
        : ∀ p ∈ domainD a b Λ T, ‖ux 0 p‖ ≤ majorantYBar n C₁ C₂ p.2 ∧ ‖ut 0 p‖ ≤ majorantYBar n C₁
        C₂ p.2 := fun p hp ↦ (by
        rw [hux0_eq, hut0_eq]; have ht := (mem_domainD_iff.mp hp).1; have hx :=
          fst_mem_Icc_of_mem_domainD hΛ.le hp; have hYC1 := le_majorantYBar hn hC₁ hC₂ ht.1
          (lt_of_le_of_lt ht.2 hT_lt); have hY0 := hC₁.trans hYC1; refine ⟨pi_norm_le_iff_of_nonneg
          hY0 |>.mpr fun i ↦ ?_, pi_norm_le_iff_of_nonneg hY0 |>.mpr fun _ ↦
          (by simpa only [norm_eq_abs, abs_zero] using hY0)⟩; rw [norm_eq_abs]; exact (huBC1 p.1 hx
          i).1.trans hYC1); exact ⟨hu0_c1, hux0_cont, hut0_cont, hinit0, hp0, hu0b, hd0b⟩
    | succ m ih => exact (hnext m ih).2
  rcases hcore ν with ⟨hu_c1, hux_cont, hut_cont, hinit, hps, hu_bound, hdb⟩; refine ⟨hu_c1,
    hux_cont, hut_cont, hinit, hps, hu_bound, fun p hp ↦ ?_, (hnext ν (hcore ν)).1⟩; rcases hdb p
    hp with ⟨h1, h2⟩; exact ⟨h1, h2, (vecL1Norm_le_nat_mul_norm _).trans (mul_le_mul_of_nonneg_left
    h1 (by positivity)), (vecL1Norm_le_nat_mul_norm _).trans (mul_le_mul_of_nonneg_left h2
    (by positivity))⟩
end Papers.arxiv_2501_09346
