module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.WindowBound

/-!
# $B$-Step Expected Error Contraction and Initial Prefix Bound

This module combines the one-step expected error recursion `(eq:w_des)` with Lemma 3
(`\label{lem:sumA}`) to derive the $B$-step expected error contraction inequality
(`\label{eq:des_w_B}`) and the initial prefix error bound before the first full window in
`arXiv:2509.01172v1`, Section 3.

## Main declarations

* `wError_window_descent`: $B$-step expected error contraction inequality (`\label{eq:des_w_B}`).
* `wError_prefix_le`: initial prefix error bound before completing the first length-`B` window.

## Source correspondence

* `\label{eq:des_w_B}` & `\label{thm:asyn-spd}` (`main_cdc.tex` ll. 664–667, 695):
  `wError_window_descent`, `wError_prefix_le`.

## Formalization notes

* Uses the repaired quadratic step constant `cTotalRep` incorporating the missing factor `2` in
  `(eq:w_des)` and the repaired Lemma 3 constants `c3Rep`, `c4Rep`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### $B$-Step Expected Error Contraction (`\label{eq:des_w_B}`) and Prefix Bound -/

section WindowContraction

private lemma ae_Z_support_all {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {P : Measure Ω}
    {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (hZ_law : ∀ k i, HasLaw (fun ω ↦ Z ω k i) (𝒟 i) P) :
    ∀ᵐ ω ∂P, ∀ s : ℕ, ∀ i : Fin n, Z ω s i ∈ (𝒟 i).support := by
  have hsingle : ∀ s : ℕ, ∀ i : Fin n, ∀ᵐ ω ∂P, Z ω s i ∈ (𝒟 i).support := fun s i ↦ by
    have hmap := (hZ_law s i).map_eq
    have hae : ∀ᵐ z ∂(P.map (fun ω ↦ Z ω s i)), z ∈ (𝒟 i).support := by
      rw [hmap]
      exact Measure.support_mem_ae
    exact ae_of_ae_map (hZ_law s i).aemeasurable hae
  rw [eventually_countable_forall]
  intro s
  rw [eventually_all]
  exact hsingle s

/-- **$B$-Step Expected Error Contraction (`\label{eq:des_w_B}`, repaired)**: under A1–A6,
`IsAsynPDFiltration`, `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, $\Lambda \subseteq \mathbb{R}_+^m$, and
non-increasing nonnegative step sizes satisfying the window variation and delay ratio bounds,
`𝔼[Δ^{k₀+B}] ≤ (1 - p μ γ_{k₀+1}) 𝔼[Δ^{k₀}] + 𝒞_tot γ_{k₀+1}²`. -/
theorem wError_window_descent {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M c_step r_delay : ℝ}
    (hυ : 0 ≤ υ) (hc_step : 0 ≤ c_step) (hr_delay : 0 ≤ r_delay)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} (hγ_anti : Antitone fun s ↦ γ (s + 1)) (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (k₀ : ℕ)
    (hγ_var : γ (k₀ + 1) - γ (k₀ + B) ≤ c_step * γ (k₀ + 1) ^ 2)
    (hγ_del : γ ((k₀ - 2 * tauBar) + 1) ≤ r_delay * γ (k₀ + 1)) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    (∫ ω, wError (θ ω (k₀ + B)) (lam ω (k₀ + B)) θStar lamStar ∂P) ≤
      (1 - (p : ℝ) * strongMonoModulus υ μ_f * γ (k₀ + 1)) *
        (∫ ω, wError (θ ω k₀) (lam ω k₀) θStar lamStar ∂P) +
      cTotalRep m n p B tauBar c_step r_delay (maxVarSq σ) (maxSmooth L_f) D D_Λ M υ
        (consSmoothNorm L_g)
        (gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ) * γ (k₀ + 1) ^ 2 := by
  dsimp only
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  set μ := strongMonoModulus υ μ_f
  set L_rep := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
  set M_P := primalGradBound m n M D_Λ
  set c12 := (n : ℝ) * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ
  have hγ0 : 0 ≤ γ (k₀ + 1) := hγ_nonneg k₀
  have hstep : ∀ s ∈ Finset.Ico k₀ (k₀ + B),
      (∫ ω, wError (θ ω (s + 1)) (lam ω (s + 1)) θStar lamStar ∂P) -
        (∫ ω, wError (θ ω s) (lam ω s) θStar lamStar ∂P) ≤
      -(∫ ω, 2 * γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
        a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (θ ω) (lam ω) s) ∂P) +
      c12 * γ (k₀ + 1) ^ 2 := fun s hs ↦ by
    have hdes := wError_one_step_descent hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd
      hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hθ₀ hlam₀ (hγ_nonneg s) (k := s)
    dsimp only at hdes
    have hmul_int : (∫ ω, 2 * γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
        a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (θ ω) (lam ω) s) ∂P) =
        2 * γ (s + 1) * ∫ ω, a1Term υ gradf gradg g θStar lamStar
            (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) s ∂P :=
      integral_const_mul _ _
    have hc12_nonneg : 0 ≤ c12 := by
      have h1 := c1Rep_nonneg m n (maxVarSq_nonneg σ) (maxSmooth L_f) D M D_Λ
      have h2 := c2Rep_nonneg m M D υ
      positivity
    have hγ_sq : γ (s + 1) ^ 2 ≤ γ (k₀ + 1) ^ 2 :=
      pow_le_pow_left₀ (hγ_nonneg s) (hγ_anti (Finset.mem_Ico.mp hs).1) 2
    rw [hmul_int]
    have hc_le : c12 * γ (s + 1) ^ 2 ≤ c12 * γ (k₀ + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hγ_sq hc12_nonneg
    dsimp only [c12] at hc_le
    linarith
  have hsum_steps := Finset.sum_le_sum hstep
  rw [Finset.sum_Ico_sub (fun s ↦ ∫ ω, wError (θ ω s) (lam ω s) θStar lamStar ∂P)
    (Nat.le_add_right k₀ B)] at hsum_steps
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    show k₀ + B - k₀ = B by omega, nsmul_eq_mul] at hsum_steps
  have hint_s : ∀ s ∈ Finset.Ico k₀ (k₀ + B),
      Integrable (fun ω ↦ 2 * γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
        a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (θ ω) (lam ω) s)) P := fun s _ ↦ by
    have hi1 := integrable_a1Term hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hA2 hA1 hA3
      h_filt hθ₀ hlam₀ hθStar hlamStar γ s
    have hi2 := integrable_a2Term hn hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hA2 hA1 hA3
      h_filt hθ₀ hlam₀ hθStar hlamStar γ s
    exact (hi1.add hi2).const_mul _
  have hsum_int : (∑ s ∈ Finset.Ico k₀ (k₀ + B),
      -(∫ ω, 2 * γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
        a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (θ ω) (lam ω) s) ∂P)) =
      ∫ ω, 2 * (-(∑ s ∈ Finset.Ico k₀ (k₀ + B),
        γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) s))) ∂P := by
    simp_rw [← integral_neg]
    refine (integral_finsetSum (Finset.Ico k₀ (k₀ + B)) fun s hs ↦ (hint_s s hs).neg).symm.trans ?_
    congr 1
    funext ω
    simp only [Pi.neg_apply, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have h_ae_bd : ∀ᵐ ω ∂P,
      2 * (-(∑ s ∈ Finset.Ico k₀ (k₀ + B),
        γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) s))) ≤
      2 * (-(p : ℝ) * μ * γ (k₀ + 1) * wError (θ ω k₀) (lam ω k₀) θStar lamStar +
        (c3Rep n p B c_step D M M_P L_rep +
          c4Rep m p tauBar r_delay D D_Λ M M_P (consSmoothNorm L_g)) * γ (k₀ + 1) ^ 2) := by
    filter_upwards [ae_Z_support_all h_filt.2.2.2.2.2.2.2.1] with ω hZ_all
    have hlem3 := window_a1Term_add_a2Term_sum_le hn hυ hc_step hr_delay hC_ne hC_cl hC_cv
      hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd hA2 hA1 hA3 h_filt.2.2.2.2.2.2.2.2.2.2 hθStar hlamStar
      (hA6 ω) (hA5 ω) (Z ω) (hθ₀ ω) (hlam₀ ω) hγ_anti hγ_nonneg k₀ hγ_var hγ_del
      (fun s _ i ↦ hZ_all s i)
    dsimp only at hlem3
    exact mul_le_mul_of_nonneg_left hlem3 zero_le_two
  have hint_lhs : Integrable (fun ω ↦
      2 * (-(∑ s ∈ Finset.Ico k₀ (k₀ + B),
        γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) s)))) P := by
    have heq : (fun ω ↦ 2 * (-(∑ s ∈ Finset.Ico k₀ (k₀ + B),
        γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
          a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
            (τP ω) (τS ω) (θ ω) (lam ω) s)))) =
        fun ω ↦ ∑ s ∈ Finset.Ico k₀ (k₀ + B),
          -(2 * γ (s + 1) * (a1Term υ gradf gradg g θStar lamStar
            (activePrimal ω s) (activeDual ω s) (θ ω s) (lam ω s) +
            a2Term υ gradf gradg g θStar lamStar (activePrimal ω) (activeDual ω)
              (τP ω) (τS ω) (θ ω) (lam ω) s)) := by
      funext ω
      simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [heq]
    exact integrable_finsetSum _ fun s hs ↦ (hint_s s hs).neg
  have hw_k₀_int : Integrable (fun ω ↦ wError (θ ω k₀) (lam ω k₀) θStar lamStar) P :=
    integrable_wError hn hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hA1 hA3
      h_filt hθ₀ hlam₀ hθStar hlamStar γ k₀
  have hint_rhs : Integrable (fun ω ↦
      2 * (-(p : ℝ) * μ * γ (k₀ + 1) * wError (θ ω k₀) (lam ω k₀) θStar lamStar +
        (c3Rep n p B c_step D M M_P L_rep +
          c4Rep m p tauBar r_delay D D_Λ M M_P (consSmoothNorm L_g)) * γ (k₀ + 1) ^ 2)) P :=
    ((hw_k₀_int.const_mul _).add (integrable_const _)).const_mul 2
  have h_exp_bd := integral_mono_ae hint_lhs hint_rhs h_ae_bd
  have h_rhs_eval : (∫ ω, 2 * (-(p : ℝ) * μ * γ (k₀ + 1) *
        wError (θ ω k₀) (lam ω k₀) θStar lamStar +
        (c3Rep n p B c_step D M M_P L_rep +
          c4Rep m p tauBar r_delay D D_Λ M M_P (consSmoothNorm L_g)) * γ (k₀ + 1) ^ 2) ∂P) =
      -2 * (p : ℝ) * μ * γ (k₀ + 1) * (∫ ω, wError (θ ω k₀) (lam ω k₀) θStar lamStar ∂P) +
        2 * (c3Rep n p B c_step D M M_P L_rep +
          c4Rep m p tauBar r_delay D D_Λ M M_P (consSmoothNorm L_g)) * γ (k₀ + 1) ^ 2 := by
    rw [integral_const_mul, integral_add (hw_k₀_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rw [hsum_int] at hsum_steps
  rw [h_rhs_eval] at h_exp_bd
  rw [cTotalRep_def]
  dsimp only
  have h_final : (∫ ω, wError (θ ω (k₀ + B)) (lam ω (k₀ + B)) θStar lamStar ∂P) ≤
      (1 - 2 * (p : ℝ) * μ * γ (k₀ + 1)) *
        (∫ ω, wError (θ ω k₀) (lam ω k₀) θStar lamStar ∂P) +
      ((B : ℝ) * c12 + 2 * (c3Rep n p B c_step D M M_P L_rep +
        c4Rep m p tauBar r_delay D D_Λ M M_P (consSmoothNorm L_g))) * γ (k₀ + 1) ^ 2 := by
    dsimp only [c12] at hsum_steps
    linarith
  have h_pμ : 0 ≤ (p : ℝ) * μ * γ (k₀ + 1) *
      (∫ ω, wError (θ ω k₀) (lam ω k₀) θStar lamStar ∂P) := by
    have hμ_nn : 0 ≤ μ := le_min hυ (le_of_lt (minStrongConv_pos hn fun i ↦ (hA2 i).2.1))
    have hw_nn : 0 ≤ ∫ ω, wError (θ ω k₀) (lam ω k₀) θStar lamStar ∂P :=
      integral_nonneg fun ω ↦ wError_nonneg _ _ _ _
    positivity
  linarith

/-- Initial prefix bound for `r ≤ B` steps from `0`:
`𝔼[Δ^r] ≤ 𝔼[Δ^0] + B * (2 * (n * (M_P + M) + 2 * M) * D * γ 1 +
(n * 𝒞_{1,rep} + 𝒞_{2,rep}) * γ 1 ^ 2)`. -/
theorem wError_prefix_le {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} (hγ_anti : Antitone fun s ↦ γ (s + 1)) (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    {r B : ℕ} (hrB : r ≤ B) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    (∫ ω, wError (θ ω r) (lam ω r) θStar lamStar ∂P) ≤
      (∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
        (B : ℝ) * (2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D * γ 1 +
          (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) * γ 1 ^ 2) := by
  dsimp only
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  set A_rem := 2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D
  set B_rem := n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ
  have hγ1 : 0 ≤ γ 1 := hγ_nonneg 0
  have hD_Λ : 0 ≤ D_Λ := (norm_nonneg lamStar).trans (hΛ_bd lamStar hlamStar)
  have hA_nn : 0 ≤ A_rem := by
    have hD := hA1.1.le
    have hM := hA1.2.1.le
    have hMP := primalGradBound_nonneg m n hM hD_Λ
    positivity
  have hB_nn : 0 ≤ B_rem := by
    have h1 := c1Rep_nonneg m n (maxVarSq_nonneg σ) (maxSmooth L_f) D M D_Λ
    have h2 := c2Rep_nonneg m M D υ
    positivity
  have hstep : ∀ s ∈ Finset.Ico 0 r,
      (∫ ω, wError (θ ω (s + 1)) (lam ω (s + 1)) θStar lamStar ∂P) -
        (∫ ω, wError (θ ω s) (lam ω s) θStar lamStar ∂P) ≤
      A_rem * γ 1 + B_rem * γ 1 ^ 2 := fun s _ ↦ by
    have hrem := wError_one_step_remainder_le hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd
      hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hθ₀ hlam₀ (hγ_nonneg s) (k := s)
    dsimp only at hrem
    have hγ_le : γ (s + 1) ≤ γ 1 := hγ_anti (Nat.zero_le s)
    have hγ_sq : γ (s + 1) ^ 2 ≤ γ 1 ^ 2 := pow_le_pow_left₀ (hγ_nonneg s) hγ_le 2
    have h1 : A_rem * γ (s + 1) ≤ A_rem * γ 1 := mul_le_mul_of_nonneg_left hγ_le hA_nn
    have h2 : B_rem * γ (s + 1) ^ 2 ≤ B_rem * γ 1 ^ 2 := mul_le_mul_of_nonneg_left hγ_sq hB_nn
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_Ico_sub (fun s ↦ ∫ ω, wError (θ ω s) (lam ω s) θStar lamStar ∂P) (Nat.zero_le r),
    Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul] at hsum
  have hr_le : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hrB
  have h0 : (∫ ω, wError (θ ω 0) (lam ω 0) θStar lamStar ∂P) =
      ∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P := by
    congr 1; funext ω
    simp only [θ, lam, asynPDPrimal_zero, asynPDDual_zero]
  rw [h0] at hsum
  have h_rbd : (r : ℝ) * (A_rem * γ 1 + B_rem * γ 1 ^ 2) ≤
      (B : ℝ) * (A_rem * γ 1 + B_rem * γ 1 ^ 2) :=
    mul_le_mul_of_nonneg_right hr_le (by positivity)
  linarith

/-- Pointwise strong-monotonicity diameter bound
`μ² * wError θ lam θStar lamStar ≤ 4 * (n + 1) * M²` under A1–A3 and unbiasedness. -/
theorem mul_sq_wError_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D M : ℝ} (hυ : 0 ≤ υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θ θStar : PrimalVec n d} (hθ : θ ∈ productSet C) (hθStar : θStar ∈ productSet C)
    {lam lamStar : DualVec m} (hlam : lam ∈ Λ) (hlamStar : lamStar ∈ Λ) :
    strongMonoModulus υ μ_f ^ 2 * wError θ lam θStar lamStar ≤ 4 * (n + 1 : ℝ) * M ^ 2 := by
  let w : PrimalDualVec n d m := WithLp.toLp 2 (θ, lam)
  let wStar : PrimalDualVec n d m := WithLp.toLp 2 (θStar, lamStar)
  have hw : w ∈ primalDualSet C Λ := ⟨hθ, hlam⟩
  have hwStar : wStar ∈ primalDualSet C Λ := ⟨hθStar, hlamStar⟩
  set μ := strongMonoModulus υ μ_f
  have hμ_nn : 0 ≤ μ := le_min hυ (le_of_lt (minStrongConv_pos hn fun i ↦ (hA2 i).2.1))
  have hw_eq : wError θ lam θStar lamStar = ‖w - wStar‖ ^ 2 := by
    rw [wError_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [hw_eq]
  have hphi_sq : ∀ v : PrimalDualVec n d m, v ∈ primalDualSet C Λ →
      ‖primalDualGradMap υ gradf gradg g v‖ ^ 2 ≤ (n + 1 : ℝ) * M ^ 2 := fun v hv ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hp : ∑ i : Fin n, ‖(primalDualGradMap υ gradf gradg g v).fst i‖ ^ 2 ≤
        (n : ℝ) * M ^ 2 := by
      calc ∑ i : Fin n, ‖(primalDualGradMap υ gradf gradg g v).fst i‖ ^ 2
          ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [primalDualGradMap_fst]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_gradPrimalL_le hA1 h_unbiased hv.1 hv.2 i) 2
        _ = (n : ℝ) * M ^ 2 := by simp [nsmul_eq_mul]
    have hd : ‖(primalDualGradMap υ gradf gradg g v).snd‖ ^ 2 ≤ M ^ 2 := by
      rw [primalDualGradMap_snd, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradDualL_le hA1 hv.1 hv.2) 2
    linarith
  have hdiff_sq : ‖primalDualGradMap υ gradf gradg g w -
      primalDualGradMap υ gradf gradg g wStar‖ ^ 2 ≤ 4 * (n + 1 : ℝ) * M ^ 2 := by
    have htri := norm_sub_le (primalDualGradMap υ gradf gradg g w)
      (primalDualGradMap υ gradf gradg g wStar)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h1 := hphi_sq w hw
    have h2 := hphi_sq wStar hwStar
    nlinarith [sq_nonneg (‖primalDualGradMap υ gradf gradg g w‖ -
      ‖primalDualGradMap υ gradf gradg g wStar‖)]
  by_cases h0 : ‖w - wStar‖ = 0
  · rw [h0, zero_pow two_ne_zero, mul_zero]; positivity
  · have hpos : 0 < ‖w - wStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsm := (isStronglyMonotoneOperatorOn_primalDualGradMap hn υ hΛ_nonneg hA2 hA3
      w hw wStar hwStar).trans (real_inner_le_norm _ _)
    have hlin : μ * ‖w - wStar‖ ≤
        ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g wStar‖ := by
      nlinarith
    calc μ ^ 2 * ‖w - wStar‖ ^ 2 = (μ * ‖w - wStar‖) ^ 2 := by ring
      _ ≤ ‖primalDualGradMap υ gradf gradg g w -
            primalDualGradMap υ gradf gradg g wStar‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hμ_nn hpos.le) hlin 2
      _ ≤ 4 * (n + 1 : ℝ) * M ^ 2 := hdiff_sq

/-- Domination `(p * μ)² * (4 * (n + 1) * M² / μ²) ≤ 𝒞_tot` when `p ≤ B`, `0 < μ`, `0 ≤ c_step`,
`0 ≤ r_delay`, `0 ≤ D_Λ`. -/
theorem four_mul_sq_le_cTotalRep (m n : ℕ) {p B : ℕ} (hpB : p ≤ B) (tauBar : ℕ)
    {c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep : ℝ}
    (hc : 0 ≤ c_step) (hr : 0 ≤ r_delay) (hσ : 0 ≤ σ_max_sq)
    (hD : 0 ≤ D) (hD_Λ : 0 ≤ D_Λ) (hM : 0 ≤ M) (hLg : 0 ≤ L_g_norm) (hL : 0 ≤ L_rep) :
    4 * (p : ℝ) ^ 2 * (n + 1 : ℝ) * M ^ 2 ≤
      cTotalRep m n p B tauBar c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep := by
  rw [cTotalRep_def]
  dsimp only
  set M_P := primalGradBound m n M D_Λ
  have hMP_ge : M ≤ M_P := le_primalGradBound m n hM hD_Λ
  have hMP : 0 ≤ M_P := hM.trans hMP_ge
  have hpB_r : (p : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hpB
  have h1 := c1Rep_nonneg m n hσ L_max D M D_Λ
  have h2 := c2Rep_nonneg m M D υ
  have h4 := c4Rep_nonneg m p tauBar hr hD hD_Λ hM hMP hLg
  have hs := stepNormBound_nonneg n M_P M
  have hc3_ge : 2 * (p : ℝ) ^ 2 * (n + 1 : ℝ) * M ^ 2 ≤ c3Rep n p B c_step D M M_P L_rep := by
    rw [c3Rep_def]
    have ht1 : 0 ≤ 2 * (p : ℝ) * (n + 1 : ℝ) * c_step * D * M := by positivity
    have ht2 : 0 ≤ (p : ℝ) * (n + 1 : ℝ) * (B : ℝ) * D * stepNormBound n M_P M * L_rep := by
      positivity
    have ht3 : 2 * (p : ℝ) ^ 2 * (n + 1 : ℝ) * M ^ 2 ≤
        2 * (p : ℝ) * (B : ℝ) * M * ((n : ℝ) * M_P + M) := by
      have hm1 : (n : ℝ) * M + M ≤ (n : ℝ) * M_P + M := by gcongr
      calc 2 * (p : ℝ) ^ 2 * (n + 1 : ℝ) * M ^ 2
          = (2 * (p : ℝ) * M) * (p : ℝ) * ((n : ℝ) * M + M) := by ring
        _ ≤ (2 * (p : ℝ) * M) * (B : ℝ) * ((n : ℝ) * M_P + M) := by gcongr
        _ = 2 * (p : ℝ) * (B : ℝ) * M * ((n : ℝ) * M_P + M) := by ring
    linarith
  have hB_part : 0 ≤ (B : ℝ) * ((n : ℝ) * c1Rep m n σ_max_sq L_max D M D_Λ + c2Rep m M D υ) := by
    positivity
  linarith

end WindowContraction

end Papers.arxiv_2509_01172
