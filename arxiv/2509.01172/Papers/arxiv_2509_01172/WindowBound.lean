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

public import Papers.arxiv_2509_01172.OneStepDescent

/-!
# Window Inner-Product Bounds (Lemma 3)

This module defines the repaired Lemma 3 and Theorem 1 constants `c3Rep`, `c4Rep`, `cTotalRep`
(`\label{eq:def_C34}`, `\label{eq:thm}`) and proves Lemma 3 (`\label{lem:sumA}`) bounding the
window-aggregated inner-product sums of $A_1^t$ and $A_2^t$ over `Finset.Ico k₀ (k₀ + B)` in
`arXiv:2509.01172v1`, Section 3 and Appendix C.

## Main declarations

* `stepNormBound`, `c3Rep`, `c4Rep`, `cTotalRep`: repaired Lemma 3 and Theorem 1 constants
  (`\label{eq:def_C34}`, `\label{eq:thm}`).
* `window_a1Term_sum_le`, `window_a2Term_sum_le`, `window_a1Term_add_a2Term_sum_le`: repaired
  Lemma 3 (`\label{lem:sumA}`) window inner-product bounds over `Finset.Ico k₀ (k₀ + B)`.

## Source correspondence

* `\label{lem:sumA}` & `\label{eq:def_C34}` (`main_cdc.tex` ll. 670–683, 878–1145):
  `c3Rep`, `c4Rep`, `window_a1Term_sum_le`, `window_a2Term_sum_le`,
  `window_a1Term_add_a2Term_sum_le`.
* `\label{thm:asyn-spd}` (`main_cdc.tex` l. 593): `cTotalRep`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Repaired Constants $\mathcal{C}_{3,\mathrm{rep}}$, $\mathcal{C}_{4,\mathrm{rep}}$,
$\mathcal{C}_{\mathrm{tot}}$ -/

section WindowConstants

/-- Euclidean one-step joint displacement bound `√(n * M_P² + M²)`. -/
noncomputable def stepNormBound (n : ℕ) (M_P M : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) * M_P ^ 2 + M ^ 2)

/-- Definitional unfolding of `stepNormBound`. -/
theorem stepNormBound_def (n : ℕ) (M_P M : ℝ) :
    stepNormBound n M_P M = Real.sqrt ((n : ℝ) * M_P ^ 2 + M ^ 2) := rfl

/-- Nonnegativity of `stepNormBound`. -/
theorem stepNormBound_nonneg (n : ℕ) (M_P M : ℝ) : 0 ≤ stepNormBound n M_P M :=
  Real.sqrt_nonneg _

/-- Repaired Lemma 3 constant `𝒞_{3,rep}` bounding the monotone-window residual
`-∑ (A₁^t - p μ Δ)`. -/
noncomputable def c3Rep (n p B : ℕ) (c_step D M M_P L_rep : ℝ) : ℝ :=
  2 * (p : ℝ) * (n + 1 : ℝ) * c_step * D * M +
    (p : ℝ) * (n + 1 : ℝ) * (B : ℝ) * D * stepNormBound n M_P M * L_rep +
    2 * (p : ℝ) * (B : ℝ) * M * ((n : ℝ) * M_P + M)

/-- Definitional unfolding of `c3Rep`. -/
theorem c3Rep_def (n p B : ℕ) (c_step D M M_P L_rep : ℝ) :
    c3Rep n p B c_step D M M_P L_rep =
      2 * (p : ℝ) * (n + 1 : ℝ) * c_step * D * M +
        (p : ℝ) * (n + 1 : ℝ) * (B : ℝ) * D * stepNormBound n M_P M * L_rep +
        2 * (p : ℝ) * (B : ℝ) * M * ((n : ℝ) * M_P + M) := rfl

/-- Nonnegativity of `c3Rep` for nonnegative parameters. -/
theorem c3Rep_nonneg (n p B : ℕ) {c_step D M M_P L_rep : ℝ}
    (hc : 0 ≤ c_step) (hD : 0 ≤ D) (hM : 0 ≤ M) (hMP : 0 ≤ M_P) (hL : 0 ≤ L_rep) :
    0 ≤ c3Rep n p B c_step D M M_P L_rep := by
  rw [c3Rep_def]
  have hs := stepNormBound_nonneg n M_P M
  positivity

/-- Repaired Lemma 3 constant `𝒞_{4,rep}` bounding the delayed-gradient discrepancy `-∑ A₂^t`. -/
noncomputable def c4Rep (m p tauBar : ℕ) (r_delay D D_Λ M M_P L_g_norm : ℝ) : ℝ :=
  (p : ℝ) * (tauBar : ℝ) * r_delay * D *
    (Real.sqrt m * M ^ 2 + 2 * D_Λ * L_g_norm * M_P + Real.sqrt m * M * M_P)

/-- Definitional unfolding of `c4Rep`. -/
theorem c4Rep_def (m p tauBar : ℕ) (r_delay D D_Λ M M_P L_g_norm : ℝ) :
    c4Rep m p tauBar r_delay D D_Λ M M_P L_g_norm =
      (p : ℝ) * (tauBar : ℝ) * r_delay * D *
        (Real.sqrt m * M ^ 2 + 2 * D_Λ * L_g_norm * M_P + Real.sqrt m * M * M_P) := rfl

/-- Nonnegativity of `c4Rep` for nonnegative parameters. -/
theorem c4Rep_nonneg (m p tauBar : ℕ) {r_delay D D_Λ M M_P L_g_norm : ℝ}
    (hr : 0 ≤ r_delay) (hD : 0 ≤ D) (hD_Λ : 0 ≤ D_Λ)
    (hM : 0 ≤ M) (hMP : 0 ≤ M_P) (hLg : 0 ≤ L_g_norm) :
    0 ≤ c4Rep m p tauBar r_delay D D_Λ M M_P L_g_norm := by
  rw [c4Rep_def]
  positivity

/-- Repaired total Theorem 1 quadratic step constant
`𝒞_tot = B * (n * 𝒞_{1,rep} + 𝒞_{2,rep}) + 2 * (𝒞_{3,rep} + 𝒞_{4,rep})`. -/
noncomputable def cTotalRep (m n p B tauBar : ℕ)
    (c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep : ℝ) : ℝ :=
  let M_P := primalGradBound m n M D_Λ
  (B : ℝ) * ((n : ℝ) * c1Rep m n σ_max_sq L_max D M D_Λ + c2Rep m M D υ) +
    2 * (c3Rep n p B c_step D M M_P L_rep + c4Rep m p tauBar r_delay D D_Λ M M_P L_g_norm)

/-- Definitional unfolding of `cTotalRep`. -/
theorem cTotalRep_def (m n p B tauBar : ℕ)
    (c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep : ℝ) :
    cTotalRep m n p B tauBar c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep =
      let M_P := primalGradBound m n M D_Λ
      (B : ℝ) * ((n : ℝ) * c1Rep m n σ_max_sq L_max D M D_Λ + c2Rep m M D υ) +
        2 * (c3Rep n p B c_step D M M_P L_rep +
          c4Rep m p tauBar r_delay D D_Λ M M_P L_g_norm) := rfl

/-- Nonnegativity of `cTotalRep`. -/
theorem cTotalRep_nonneg (m n p B tauBar : ℕ)
    {c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep : ℝ}
    (hc : 0 ≤ c_step) (hr : 0 ≤ r_delay) (hσ : 0 ≤ σ_max_sq)
    (hD : 0 ≤ D) (hD_Λ : 0 ≤ D_Λ) (hM : 0 ≤ M) (hLg : 0 ≤ L_g_norm) (hL : 0 ≤ L_rep) :
    0 ≤ cTotalRep m n p B tauBar c_step r_delay σ_max_sq L_max D D_Λ M υ L_g_norm L_rep := by
  rw [cTotalRep_def]
  dsimp only
  have h1 := c1Rep_nonneg m n hσ L_max D M D_Λ
  have h2 := c2Rep_nonneg m M D υ
  have hMP := primalGradBound_nonneg m n hM hD_Λ
  have h3 := c3Rep_nonneg n p B hc hD hM hMP hL
  have h4 := c4Rep_nonneg m p tauBar hr hD hD_Λ hM hMP hLg
  positivity

end WindowConstants

/-! ### Pathwise Trajectory Displacement Bounds Across Windows and Delays -/

section TrajectoryDisplacements

private lemma norm_primal_interval_sub_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {γ : ℕ → ℝ} (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {a b T : ℕ} (hab : a ≤ b) (hbT : b ≤ T)
    (hZ_supp : ∀ s < T, ∀ i : Fin n, Z s i ∈ (𝒟 i).support) (i : Fin n) :
    ‖asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ b i -
        asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ a i‖ ≤
      ∑ s ∈ Finset.Ico a b, γ (s + 1) * primalGradBound m n M D_Λ := by
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  have htel : θ b i - θ a i = ∑ s ∈ Finset.Ico a b, (θ (s + 1) i - θ s i) :=
    (Finset.sum_Ico_sub (fun s ↦ θ s i) hab).symm
  rw [htel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
  have hs_lt : s < T := lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hbT
  exact norm_asynPDPrimal_succ_sub_le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_bd hA1
    activePrimal activeDual τP τS Z hθ₀ hlam₀ (hγ_nonneg s) i (hZ_supp s hs_lt i)

private lemma norm_dual_interval_sub_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {γ : ℕ → ℝ} (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {a b : ℕ} (hab : a ≤ b) :
    ‖asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ b -
        asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ a‖ ≤
      ∑ s ∈ Finset.Ico a b, γ (s + 1) * M := by
  set lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  have htel : lam b - lam a = ∑ s ∈ Finset.Ico a b, (lam (s + 1) - lam s) :=
    (Finset.sum_Ico_sub lam hab).symm
  rw [htel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  exact norm_asynPDDual_succ_sub_le hC_ne hC_cl hC_cv hΛ_ne hΛ_cl hΛ_cv hA1
    activePrimal activeDual τP τS Z hθ₀ hlam₀ (hγ_nonneg s)

private lemma norm_joint_succ_sub_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {γ : ℕ → ℝ} (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    (s : ℕ) (hZ_supp : ∀ i : Fin n, Z s i ∈ (𝒟 i).support) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    let w := fun t : ℕ ↦ (WithLp.toLp 2 (θ t, lam t) : PrimalDualVec n d m)
    ‖w (s + 1) - w s‖ ≤ γ (s + 1) * stepNormBound n (primalGradBound m n M D_Λ) M := by
  dsimp only
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set M_P := primalGradBound m n M D_Λ
  have hsq : ‖(WithLp.toLp 2 (θ (s + 1), lam (s + 1)) : PrimalDualVec n d m) -
      WithLp.toLp 2 (θ s, lam s)‖ ^ 2 ≤
      (γ (s + 1) * stepNormBound n M_P M) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_pow, stepNormBound_def,
      Real.sq_sqrt (by positivity)]
    have hpr : ∑ i : Fin n, ‖θ (s + 1) i - θ s i‖ ^ 2 ≤
        (n : ℝ) * (γ (s + 1) * M_P) ^ 2 := by
      calc ∑ i : Fin n, ‖θ (s + 1) i - θ s i‖ ^ 2
          ≤ ∑ _i : Fin n, (γ (s + 1) * M_P) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have h1 := norm_asynPDPrimal_succ_sub_le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_bd
                hA1 activePrimal activeDual τP τS Z hθ₀ hlam₀ (hγ_nonneg s) i (hZ_supp i)
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (n : ℝ) * (γ (s + 1) * M_P) ^ 2 := by
              simp [nsmul_eq_mul]
    have hdu : ‖lam (s + 1) - lam s‖ ^ 2 ≤ (γ (s + 1) * M) ^ 2 := by
      have h2 := norm_asynPDDual_succ_sub_le hC_ne hC_cl hC_cv ⟨lam₀, hlam₀⟩ hΛ_cl hΛ_cv
        hA1 activePrimal activeDual τP τS Z hθ₀ hlam₀ (hγ_nonneg s)
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc (∑ i : Fin n, ‖θ (s + 1) i - θ s i‖ ^ 2) + ‖lam (s + 1) - lam s‖ ^ 2
        ≤ (n : ℝ) * (γ (s + 1) * M_P) ^ 2 + (γ (s + 1) * M) ^ 2 := add_le_add hpr hdu
      _ = γ (s + 1) ^ 2 * ((n : ℝ) * M_P ^ 2 + M ^ 2) := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (hγ_nonneg s) (stepNormBound_nonneg n M_P M))

end TrajectoryDisplacements

/-! ### Repaired Lemma 3 (`\label{lem:sumA}`) Window Inner-Product Bounds -/

section Lemma3

private lemma sum_indicator_const_le {α : Type*} (s : Finset α) (P : α → Prop)
    {c B : ℝ} (hc : 0 ≤ c)
    (hcnt : (∑ t ∈ s, @ite ℕ (P t) (Classical.propDecidable _) 1 0) ≤ B) :
    (∑ t ∈ s, (@ite ℝ (P t) (Classical.propDecidable _) 1 0) * c) ≤ B * c := by
  have hcast : (∑ t ∈ s, (@ite ℝ (P t) (Classical.propDecidable _) 1 0)) ≤ B := by
    have heq : (∑ t ∈ s, (@ite ℝ (P t) (Classical.propDecidable _) 1 0)) =
        ((∑ t ∈ s, @ite ℕ (P t) (Classical.propDecidable _) 1 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : P t
      · simp [h]
      · simp [h]
    rw [heq]
    exact_mod_cast hcnt
  calc ∑ t ∈ s, (@ite ℝ (P t) (Classical.propDecidable _) 1 0) * c
      = (∑ t ∈ s, (@ite ℝ (P t) (Classical.propDecidable _) 1 0)) * c := by
          rw [Finset.sum_mul]
    _ ≤ B * c := mul_le_mul_of_nonneg_right hcast hc

/-- **Lemma 3, Part 1 (`\label{lem:sumA}`, repaired)**: under A1–A3, A6,
`∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, $\Lambda \subseteq \mathbb{R}_+^m$, non-increasing nonnegative step sizes
with window variation `γ (k₀ + 1) - γ (k₀ + B) ≤ c_step * γ (k₀ + 1) ^ 2`, and
`Z s i ∈ supp(𝒟 i)` for `s < k₀ + B`, the monotone-window sum satisfies
`-∑_{t ∈ [k₀, k₀ + B)} γ_{t+1} A₁^t ≤ -p μ γ_{k₀+1} Δ^{k₀} + 𝒞_{3,rep} γ_{k₀+1}²`. -/
theorem window_a1Term_sum_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M c_step : ℝ} (hυ : 0 ≤ υ) (hc_step : 0 ≤ c_step)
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
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {p B : ℕ} (hA6 : IsBoundedExecWindow activePrimal activeDual p B)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {γ : ℕ → ℝ} (hγ_anti : Antitone fun s ↦ γ (s + 1)) (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (k₀ : ℕ) (hγ_var : γ (k₀ + 1) - γ (k₀ + B) ≤ c_step * γ (k₀ + 1) ^ 2)
    (hZ_supp : ∀ s < k₀ + B, ∀ i : Fin n, Z s i ∈ (𝒟 i).support) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀;
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀;
    -(∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * a1Term υ gradf gradg g θStar lamStar
          (activePrimal t) (activeDual t) (θ t) (lam t)) ≤
      -(p : ℝ) * strongMonoModulus υ μ_f * γ (k₀ + 1) * wError (θ k₀) (lam k₀) θStar lamStar +
        c3Rep n p B c_step D M (primalGradBound m n M D_Λ)
          (gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ) * γ (k₀ + 1) ^ 2 := by
  dsimp only
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set w := fun t : ℕ ↦ (WithLp.toLp 2 (θ t, lam t) : PrimalDualVec n d m)
  set wStar : PrimalDualVec n d m := WithLp.toLp 2 (θStar, lamStar)
  set μ := strongMonoModulus υ μ_f
  set L_rep := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
  set M_P := primalGradBound m n M D_Λ
  have hθ_mem : ∀ t, θ t ∈ productSet C := asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv hθ₀
  have hlam_mem : ∀ t, lam t ∈ Λ := asynPDDual_mem ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hlam₀
  have hw_mem : ∀ t, w t ∈ primalDualSet C Λ := fun t ↦ ⟨hθ_mem t, hlam_mem t⟩
  have hwStar_mem : wStar ∈ primalDualSet C Λ := ⟨hθStar, hlamStar⟩
  have hD : 0 ≤ D := hA1.1.le
  have hD_Λ : 0 ≤ D_Λ := (norm_nonneg lamStar).trans (hΛ_bd lamStar hlamStar)
  have hM : 0 ≤ M := hA1.2.1.le
  have hMP : 0 ≤ M_P := primalGradBound_nonneg m n hM hD_Λ
  have hL_rep : 0 ≤ L_rep := gradMapLipRep_nonneg _ _ _ _ _ _
  have hγ0 : 0 ≤ γ (k₀ + 1) := hγ_nonneg k₀
  have hB_pos : 0 < B := lt_of_lt_of_le hA6.1 hA6.2.1
  let dgp : ℕ → Fin n → EuclideanSpace ℝ (Fin d) := fun t i ↦
    gradPrimalL gradf gradg (θ t) (lam t) i - gradPrimalL gradf gradg θStar lamStar i
  let dgd : ℕ → DualVec m := fun t ↦
    -gradDualL υ g (θ t) (lam t) + gradDualL υ g θStar lamStar
  -- Bound on D11 via strong monotonicity (Lemma 1) and A6 window counts
  have hD11 : (p : ℝ) * μ * γ (k₀ + 1) * wError (θ k₀) (lam k₀) θStar lamStar ≤
      (∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ)) := by
    have hpr_sum : (∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)) =
        (p : ℝ) * γ (k₀ + 1) * ∑ i : Fin n, ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcnt : ∀ i : Fin n,
          (∑ t ∈ Finset.Ico k₀ (k₀ + B),
            @ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) = (p : ℝ) := fun i ↦ by
        have hnat := (hA6.2.2 k₀).1 i
        have hcast : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
            @ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) =
            ((∑ t ∈ Finset.Ico k₀ (k₀ + B),
              @ite ℕ (activePrimal t i) (Classical.propDecidable _) 1 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : activePrimal t i <;> simp [h]
        rw [hcast, hnat]
      simp_rw [hcnt, ← Finset.mul_sum]
      ring
    have hdu_sum : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ)) =
        (p : ℝ) * γ (k₀ + 1) * ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hnat := (hA6.2.2 k₀).2
      have hcast : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
          @ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) =
          ((∑ t ∈ Finset.Ico k₀ (k₀ + B),
            @ite ℕ (activeDual t) (Classical.propDecidable _) 1 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : activeDual t <;> simp [h]
      rw [hcast, hnat]
      ring
    rw [hpr_sum, hdu_sum, ← mul_add]
    have hmono := isStronglyMonotoneOperatorOn_primalDualGradMap hn υ hΛ_nonneg hA2 hA3
      (w k₀) (hw_mem k₀) wStar hwStar_mem
    have hpair : ⟪primalDualGradMap υ gradf gradg g (w k₀) -
          primalDualGradMap υ gradf gradg g wStar, w k₀ - wStar⟫_ℝ =
        (∑ i : Fin n, ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ) +
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ := by
      rw [WithLp.prod_inner_apply, PiLp.inner_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm]
        rfl
      · rw [real_inner_comm]
        congr 1
        simp only [dgd, WithLp.ofLp_sub, primalDualGradMap_def, Prod.snd_sub]
        abel
    have hnorm_eq : ‖w k₀ - wStar‖ ^ 2 = wError (θ k₀) (lam k₀) θStar lamStar := by
      rw [WithLp.prod_norm_sq_eq_of_L2, wError_def]
      rfl
    rw [hpair, hnorm_eq] at hmono
    calc (p : ℝ) * μ * γ (k₀ + 1) * wError (θ k₀) (lam k₀) θStar lamStar
        = (p : ℝ) * γ (k₀ + 1) * (μ * wError (θ k₀) (lam k₀) θStar lamStar) := by ring
      _ ≤ (p : ℝ) * γ (k₀ + 1) *
            ((∑ i : Fin n, ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ) +
              ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  -- Bound on D12 via step-size variation hγ_var
  have hD12 : |((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ)))| ≤
      2 * (p : ℝ) * (n + 1 : ℝ) * c_step * D * M * γ (k₀ + 1) ^ 2 := by
    have hdgp_bd : ∀ i : Fin n, ‖dgp k₀ i‖ ≤ 2 * M := fun i ↦ by
      have h1 := norm_gradPrimalL_le hA1 h_unbiased (hθ_mem k₀) (hlam_mem k₀) i
      have h2 := norm_gradPrimalL_le hA1 h_unbiased hθStar hlamStar i
      exact (norm_sub_le _ _).trans (by linarith)
    have hdgd_bd : ‖dgd k₀‖ ≤ 2 * M := by
      have h1 := norm_gradDualL_le hA1 (hθ_mem k₀) (hlam_mem k₀)
      have h2 := norm_gradDualL_le hA1 hθStar hlamStar
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
    have hγ_diff : ∀ t ∈ Finset.Ico k₀ (k₀ + B),
        |γ (t + 1) - γ (k₀ + 1)| ≤ c_step * γ (k₀ + 1) ^ 2 := fun t ht ↦ by
      rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
      have hle1 : γ (t + 1) ≤ γ (k₀ + 1) := hγ_anti ht1
      have hle2 : γ (k₀ + B) ≤ γ (t + 1) := by
        have ht_le : t ≤ k₀ + B - 1 := Nat.le_sub_one_of_lt ht2
        have hstep : γ ((k₀ + B - 1) + 1) ≤ γ (t + 1) := hγ_anti ht_le
        rwa [Nat.sub_add_cancel (by omega)] at hstep
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      linarith
    refine (abs_add_le _ _).trans ?_
    have hs1 : |∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)| ≤
        (n : ℝ) * ((p : ℝ) * (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M)))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin n, |∑ t ∈ Finset.Ico k₀ (k₀ + B),
              (γ (t + 1) - γ (k₀ + 1)) *
                ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                  ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)|
          ≤ ∑ _i : Fin n, (p : ℝ) * (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M))) :=
            Finset.sum_le_sum fun i _ ↦ by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hθ_bd : ‖θ k₀ i - θStar i‖ ≤ D :=
                (PiLp.norm_apply_le (θ k₀ - θStar) i).trans (hA1.2.2.1 _ (hθ_mem k₀) θStar hθStar)
              have hsum_le : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                  |(γ (t + 1) - γ (k₀ + 1)) *
                    ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                      ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)| ≤
                  ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                    (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                      (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M))) :=
                Finset.sum_le_sum fun t ht ↦ by
                  by_cases hact : activePrimal t i
                  · simp only [hact, ite_true, one_mul, abs_mul]
                    exact mul_le_mul (hγ_diff t ht)
                      ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul hθ_bd (hdgp_bd i) (norm_nonneg _) hD))
                      (abs_nonneg _) (by positivity)
                  · simp [hact]
              exact hsum_le.trans ((sum_indicator_const_le _ _ (by positivity)
                (Nat.cast_le.mpr (le_of_eq ((hA6.2.2 k₀).1 i)))).trans_eq (by ring))
        _ = (n : ℝ) * ((p : ℝ) * (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M)))) := by
            simp [nsmul_eq_mul]
    have hs2 : |∑ t ∈ Finset.Ico k₀ (k₀ + B),
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ)| ≤
        (p : ℝ) * (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hlam_bd : ‖lam k₀ - lamStar‖ ≤ D := hA1.2.2.2.1 _ (hlam_mem k₀) lamStar hlamStar
      have hsum_le : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
          |(γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ)| ≤
          ∑ t ∈ Finset.Ico k₀ (k₀ + B),
            (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
              (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M))) :=
        Finset.sum_le_sum fun t ht ↦ by
          by_cases hact : activeDual t
          · simp only [hact, ite_true, one_mul, abs_mul]
            exact mul_le_mul (hγ_diff t ht)
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul hlam_bd hdgd_bd (norm_nonneg _) hD))
              (abs_nonneg _) (by positivity)
          · simp [hact]
      exact hsum_le.trans ((sum_indicator_const_le _ _ (by positivity)
        (Nat.cast_le.mpr (le_of_eq (hA6.2.2 k₀).2))).trans_eq (by ring))
    calc _ ≤ (n : ℝ) * ((p : ℝ) * (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M)))) +
            (p : ℝ) * (c_step * γ (k₀ + 1) ^ 2 * (D * (2 * M))) := add_le_add hs1 hs2
      _ = 2 * (p : ℝ) * (n + 1 : ℝ) * c_step * D * M * γ (k₀ + 1) ^ 2 := by ring
  -- Bound on D2 via window displacement bounds
  have hD2 : |((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam t - lam k₀, dgd t⟫_ℝ)))| ≤
      2 * (p : ℝ) * (B : ℝ) * M * ((n : ℝ) * M_P + M) * γ (k₀ + 1) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    have hs1 : |∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ)| ≤
        (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * ((B : ℝ) * M_P * γ (k₀ + 1) * (2 * M)))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin n, |∑ t ∈ Finset.Ico k₀ (k₀ + B),
              γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ)|
          ≤ ∑ _i : Fin n,
              (p : ℝ) * (γ (k₀ + 1) * ((B : ℝ) * M_P * γ (k₀ + 1) * (2 * M))) :=
            Finset.sum_le_sum fun i _ ↦ by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hsum_le : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                  |γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                    ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ)| ≤
                  ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                    (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                      (γ (k₀ + 1) * ((B : ℝ) * M_P * γ (k₀ + 1) * (2 * M))) :=
                Finset.sum_le_sum fun t ht ↦ by
                  rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
                  have hθ_step : ‖θ t i - θ k₀ i‖ ≤ (B : ℝ) * M_P * γ (k₀ + 1) := by
                    have h1 := norm_primal_interval_sub_le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_bd
                      hA1 hγ_nonneg activePrimal activeDual τP τS Z hθ₀ hlam₀
                      ht1 (le_of_lt ht2) hZ_supp i
                    have h2 : ∑ s ∈ Finset.Ico k₀ t, γ (s + 1) * M_P ≤
                        ∑ _s ∈ Finset.Ico k₀ t, γ (k₀ + 1) * M_P :=
                      Finset.sum_le_sum fun s hs ↦
                        mul_le_mul_of_nonneg_right (hγ_anti (Finset.mem_Ico.mp hs).1) hMP
                    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
                    have hlen : ((t - k₀ : ℕ) : ℝ) ≤ (B : ℝ) := by
                      exact_mod_cast (by omega : t - k₀ ≤ B)
                    calc ‖θ t i - θ k₀ i‖
                        ≤ ((t - k₀ : ℕ) : ℝ) * (γ (k₀ + 1) * M_P) := h1.trans h2
                      _ ≤ (B : ℝ) * (γ (k₀ + 1) * M_P) :=
                          mul_le_mul_of_nonneg_right hlen (by positivity)
                      _ = (B : ℝ) * M_P * γ (k₀ + 1) := by ring
                  have hgrad_bd : ‖dgp t i‖ ≤ 2 * M := by
                    have h1 := norm_gradPrimalL_le hA1 h_unbiased (hθ_mem t) (hlam_mem t) i
                    have h2 := norm_gradPrimalL_le hA1 h_unbiased hθStar hlamStar i
                    exact (norm_sub_le _ _).trans (by linarith)
                  by_cases hact : activePrimal t i
                  · simp only [hact, ite_true, one_mul, abs_mul]
                    rw [abs_of_nonneg (hγ_nonneg t)]
                    exact mul_le_mul (hγ_anti ht1)
                      ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul hθ_step hgrad_bd (norm_nonneg _) (by positivity)))
                      (abs_nonneg _) hγ0
                  · simp [hact]
              exact hsum_le.trans ((sum_indicator_const_le _ _ (by positivity)
                (Nat.cast_le.mpr (le_of_eq ((hA6.2.2 k₀).1 i)))).trans_eq (by ring))
        _ = (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * ((B : ℝ) * M_P * γ (k₀ + 1) * (2 * M)))) := by
            simp [nsmul_eq_mul]
    have hs2 : |∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam t - lam k₀, dgd t⟫_ℝ)| ≤
        (p : ℝ) * (γ (k₀ + 1) * ((B : ℝ) * M * γ (k₀ + 1) * (2 * M))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_le : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
          |γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ⟪lam t - lam k₀, dgd t⟫_ℝ)| ≤
          ∑ t ∈ Finset.Ico k₀ (k₀ + B),
            (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
              (γ (k₀ + 1) * ((B : ℝ) * M * γ (k₀ + 1) * (2 * M))) :=
        Finset.sum_le_sum fun t ht ↦ by
          rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
          have hlam_step : ‖lam t - lam k₀‖ ≤ (B : ℝ) * M * γ (k₀ + 1) := by
            have h1 := norm_dual_interval_sub_le hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv
              hA1 hγ_nonneg activePrimal activeDual τP τS Z hθ₀ hlam₀ ht1
            have h2 : ∑ s ∈ Finset.Ico k₀ t, γ (s + 1) * M ≤
                ∑ _s ∈ Finset.Ico k₀ t, γ (k₀ + 1) * M :=
              Finset.sum_le_sum fun s hs ↦
                mul_le_mul_of_nonneg_right (hγ_anti (Finset.mem_Ico.mp hs).1) hM
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
            have hlen : ((t - k₀ : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : t - k₀ ≤ B)
            calc ‖lam t - lam k₀‖
                ≤ ((t - k₀ : ℕ) : ℝ) * (γ (k₀ + 1) * M) := h1.trans h2
              _ ≤ (B : ℝ) * (γ (k₀ + 1) * M) :=
                  mul_le_mul_of_nonneg_right hlen (by positivity)
              _ = (B : ℝ) * M * γ (k₀ + 1) := by ring
          have hgrad_bd : ‖dgd t‖ ≤ 2 * M := by
            have h1 := norm_gradDualL_le hA1 (hθ_mem t) (hlam_mem t)
            have h2 := norm_gradDualL_le hA1 hθStar hlamStar
            exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
          by_cases hact : activeDual t
          · simp only [hact, ite_true, one_mul, abs_mul]
            rw [abs_of_nonneg (hγ_nonneg t)]
            exact mul_le_mul (hγ_anti ht1)
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul hlam_step hgrad_bd (norm_nonneg _) (by positivity)))
              (abs_nonneg _) hγ0
          · simp [hact]
      exact hsum_le.trans ((sum_indicator_const_le _ _ (by positivity)
        (Nat.cast_le.mpr (le_of_eq (hA6.2.2 k₀).2))).trans_eq (by ring))
    calc _ ≤ (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * ((B : ℝ) * M_P * γ (k₀ + 1) * (2 * M)))) +
            (p : ℝ) * (γ (k₀ + 1) * ((B : ℝ) * M * γ (k₀ + 1) * (2 * M))) := add_le_add hs1 hs2
      _ = 2 * (p : ℝ) * (B : ℝ) * M * ((n : ℝ) * M_P + M) * γ (k₀ + 1) ^ 2 := by ring
  -- Bound on D3 via Lemma 1 Lipschitz continuity of Φ
  have hD3 : |((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ)))| ≤
      (p : ℝ) * (n + 1 : ℝ) * (B : ℝ) * D * stepNormBound n M_P M * L_rep * γ (k₀ + 1) ^ 2 := by
    have hstep_nn : 0 ≤ stepNormBound n M_P M := stepNormBound_nonneg n M_P M
    have hphi_lip : ∀ t ∈ Finset.Ico k₀ (k₀ + B),
        ‖primalDualGradMap υ gradf gradg g (w t) -
          primalDualGradMap υ gradf gradg g (w k₀)‖ ≤
        (B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1) := fun t ht ↦ by
      rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
      have hlip := lipschitzOn_primalDualGradMap hn hυ hD_Λ hC_cv hΛ_bd hA2 hA3 hA1
        (w t) (hw_mem t) (w k₀) (hw_mem k₀)
      have hw_diff : ‖w t - w k₀‖ ≤ (B : ℝ) * stepNormBound n M_P M * γ (k₀ + 1) := by
        have htel : w t - w k₀ = ∑ s ∈ Finset.Ico k₀ t, (w (s + 1) - w s) :=
          (Finset.sum_Ico_sub w ht1).symm
        rw [htel]
        have hsum : ∑ s ∈ Finset.Ico k₀ t, ‖w (s + 1) - w s‖ ≤
            ∑ _s ∈ Finset.Ico k₀ t, γ (k₀ + 1) * stepNormBound n M_P M :=
          Finset.sum_le_sum fun s hs ↦ by
            have hs_lt : s < k₀ + B := lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 (le_of_lt ht2)
            exact (norm_joint_succ_sub_le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_bd hA1
              hγ_nonneg activePrimal activeDual τP τS Z hθ₀ hlam₀ s (hZ_supp s hs_lt)).trans
              (mul_le_mul_of_nonneg_right (hγ_anti (Finset.mem_Ico.mp hs).1) hstep_nn)
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
        have hlen : ((t - k₀ : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : t - k₀ ≤ B)
        calc ‖∑ s ∈ Finset.Ico k₀ t, (w (s + 1) - w s)‖
            ≤ ∑ s ∈ Finset.Ico k₀ t, ‖w (s + 1) - w s‖ := norm_sum_le _ _
          _ ≤ ((t - k₀ : ℕ) : ℝ) * (γ (k₀ + 1) * stepNormBound n M_P M) := hsum
          _ ≤ (B : ℝ) * (γ (k₀ + 1) * stepNormBound n M_P M) :=
              mul_le_mul_of_nonneg_right hlen (mul_nonneg hγ0 hstep_nn)
          _ = (B : ℝ) * stepNormBound n M_P M * γ (k₀ + 1) := by ring
      calc ‖primalDualGradMap υ gradf gradg g (w t) -
              primalDualGradMap υ gradf gradg g (w k₀)‖
          ≤ L_rep * ‖w t - w k₀‖ := hlip
        _ ≤ L_rep * ((B : ℝ) * stepNormBound n M_P M * γ (k₀ + 1)) :=
            mul_le_mul_of_nonneg_left hw_diff hL_rep
        _ = (B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1) := by ring
    refine (abs_add_le _ _).trans ?_
    have hconst_nn : 0 ≤ γ (k₀ + 1) * (D *
        ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1))) :=
      mul_nonneg hγ0 (mul_nonneg hD (mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg B) hstep_nn) hL_rep) hγ0))
    have hs1 : |∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ)| ≤
        (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * (D *
          ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1))))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin n, |∑ t ∈ Finset.Ico k₀ (k₀ + B),
              γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ)|
          ≤ ∑ _i : Fin n, (p : ℝ) * (γ (k₀ + 1) * (D *
              ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1)))) :=
            Finset.sum_le_sum fun i _ ↦ by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hθ_bd : ‖θ k₀ i - θStar i‖ ≤ D :=
                (PiLp.norm_apply_le (θ k₀ - θStar) i).trans (hA1.2.2.1 _ (hθ_mem k₀) θStar hθStar)
              have hsum_le : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                  |γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                    ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ)| ≤
                  ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                    (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                      (γ (k₀ + 1) * (D *
                        ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1)))) :=
                Finset.sum_le_sum fun t ht ↦ by
                  have hdiff_eq : dgp t i - dgp k₀ i =
                      ((primalDualGradMap υ gradf gradg g (w t) -
                        primalDualGradMap υ gradf gradg g (w k₀)).fst) i := by
                    simp only [dgp, WithLp.sub_fst, PiLp.sub_apply, primalDualGradMap_fst]
                    abel
                  have hcoord : ‖dgp t i - dgp k₀ i‖ ≤
                      (B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1) := by
                    rw [hdiff_eq]
                    exact ((PiLp.norm_apply_le _ i).trans (WithLp.norm_fst_le _ _)).trans
                      (hphi_lip t ht)
                  by_cases hact : activePrimal t i
                  · simp only [hact, ite_true, one_mul, abs_mul]
                    rw [abs_of_nonneg (hγ_nonneg t)]
                    exact mul_le_mul (hγ_anti (Finset.mem_Ico.mp ht).1)
                      ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul hθ_bd hcoord (norm_nonneg _) hD))
                      (abs_nonneg _) hγ0
                  · simp [hact]
              exact hsum_le.trans ((sum_indicator_const_le _ _ hconst_nn
                (Nat.cast_le.mpr (le_of_eq ((hA6.2.2 k₀).1 i)))).trans_eq (by ring))
        _ = (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * (D *
              ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1))))) := by
            simp [nsmul_eq_mul]
    have hs2 : |∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ)| ≤
        (p : ℝ) * (γ (k₀ + 1) * (D *
          ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1)))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hlam_bd : ‖lam k₀ - lamStar‖ ≤ D := hA1.2.2.2.1 _ (hlam_mem k₀) lamStar hlamStar
      have hsum_le : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
          |γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ)| ≤
          ∑ t ∈ Finset.Ico k₀ (k₀ + B),
            (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
              (γ (k₀ + 1) * (D *
                ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1)))) :=
        Finset.sum_le_sum fun t ht ↦ by
          have hdiff_eq : dgd t - dgd k₀ =
              (primalDualGradMap υ gradf gradg g (w t) -
                primalDualGradMap υ gradf gradg g (w k₀)).snd := by
            simp only [dgd, WithLp.sub_snd, primalDualGradMap_snd]
            abel
          have hcoord : ‖dgd t - dgd k₀‖ ≤
              (B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1) := by
            rw [hdiff_eq]
            exact (WithLp.norm_snd_le _ _).trans (hphi_lip t ht)
          by_cases hact : activeDual t
          · simp only [hact, ite_true, one_mul, abs_mul]
            rw [abs_of_nonneg (hγ_nonneg t)]
            exact mul_le_mul (hγ_anti (Finset.mem_Ico.mp ht).1)
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul hlam_bd hcoord (norm_nonneg _) hD))
              (abs_nonneg _) hγ0
          · simp [hact]
      exact hsum_le.trans ((sum_indicator_const_le _ _ hconst_nn
        (Nat.cast_le.mpr (le_of_eq (hA6.2.2 k₀).2))).trans_eq (by ring))
    calc _ ≤ (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * (D *
              ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1))))) +
            (p : ℝ) * (γ (k₀ + 1) * (D *
              ((B : ℝ) * stepNormBound n M_P M * L_rep * γ (k₀ + 1)))) := add_le_add hs1 hs2
      _ = (p : ℝ) * (n + 1 : ℝ) * (B : ℝ) * D * stepNormBound n M_P M * L_rep *
            γ (k₀ + 1) ^ 2 := by ring
  -- Combine ∑ γ_{t+1} A₁^t = D₁₁ + D₁₂ + D₂ + D₃
  have hsplit : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * a1Term υ gradf gradg g θStar lamStar
          (activePrimal t) (activeDual t) (θ t) (lam t)) =
      ((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ))) +
      ((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ))) +
      ((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam t - lam k₀, dgd t⟫_ℝ))) +
      ((∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ)) +
      (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ))) := by
    simp_rw [a1Term_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.Ico k₀ (k₀ + B)) (t := Finset.univ)]
    have hpr_term : ∀ i : Fin n, ∀ t : ℕ,
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ t i - θStar i, dgp t i⟫_ℝ) =
        γ (k₀ + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ) +
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ) +
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ) +
        γ (t + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ) := fun i t ↦ by
      have hip : ⟪θ t i - θStar i, dgp t i⟫_ℝ =
          ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ +
          ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ +
          ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ := by
        calc ⟪θ t i - θStar i, dgp t i⟫_ℝ
            = ⟪(θ k₀ i - θStar i) + (θ t i - θ k₀ i), dgp t i⟫_ℝ := by
                congr 1; abel
          _ = ⟪θ k₀ i - θStar i, dgp t i⟫_ℝ + ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ :=
                inner_add_left _ _ _
          _ = ⟪θ k₀ i - θStar i, dgp k₀ i + (dgp t i - dgp k₀ i)⟫_ℝ +
                ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ := by
                congr 2; abel
          _ = ⟪θ k₀ i - θStar i, dgp k₀ i⟫_ℝ +
                ⟪θ t i - θ k₀ i, dgp t i⟫_ℝ +
                ⟪θ k₀ i - θStar i, dgp t i - dgp k₀ i⟫_ℝ := by
                rw [inner_add_right]; ring
      rw [hip]; ring
    have hdu_term : ∀ t : ℕ,
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam t - lamStar, dgd t⟫_ℝ) =
        γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ) +
        (γ (t + 1) - γ (k₀ + 1)) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ) +
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam t - lam k₀, dgd t⟫_ℝ) +
        γ (t + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ) := fun t ↦ by
      have hip : ⟪lam t - lamStar, dgd t⟫_ℝ =
          ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ +
          ⟪lam t - lam k₀, dgd t⟫_ℝ +
          ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ := by
        calc ⟪lam t - lamStar, dgd t⟫_ℝ
            = ⟪(lam k₀ - lamStar) + (lam t - lam k₀), dgd t⟫_ℝ := by
                congr 1; abel
          _ = ⟪lam k₀ - lamStar, dgd t⟫_ℝ + ⟪lam t - lam k₀, dgd t⟫_ℝ :=
                inner_add_left _ _ _
          _ = ⟪lam k₀ - lamStar, dgd k₀ + (dgd t - dgd k₀)⟫_ℝ +
                ⟪lam t - lam k₀, dgd t⟫_ℝ := by
                congr 2; abel
          _ = ⟪lam k₀ - lamStar, dgd k₀⟫_ℝ +
                ⟪lam t - lam k₀, dgd t⟫_ℝ +
                ⟪lam k₀ - lamStar, dgd t - dgd k₀⟫_ℝ := by
                rw [inner_add_right]; ring
      rw [hip]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ hpr_term i t,
      Finset.sum_congr rfl fun t _ ↦ hdu_term t]
    simp only [Finset.sum_add_distrib]
    ring
  have h12 := (neg_le_abs _).trans hD12
  have h2 := (neg_le_abs _).trans hD2
  have h3 := (neg_le_abs _).trans hD3
  rw [hsplit, c3Rep_def]
  linarith

/-- **Lemma 3, Part 2 (`\label{lem:sumA}`, repaired)**: under A1, A3, A5–A6,
`∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, non-increasing nonnegative step sizes with delay ratio
`γ ((k₀ - 2 * tauBar) + 1) ≤ r_delay * γ (k₀ + 1)`, and `Z s i ∈ supp(𝒟 i)` for
`s < k₀ + B`, the delayed-gradient discrepancy sum satisfies
`-∑_{t ∈ [k₀, k₀ + B)} γ_{t+1} A₂^t ≤ 𝒞_{4,rep} γ_{k₀+1}²`. -/
theorem window_a2Term_sum_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M r_delay : ℝ} (hr_delay : 0 ≤ r_delay)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {p B : ℕ} (hA6 : IsBoundedExecWindow activePrimal activeDual p B)
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {tauBar : ℕ}
    (hA5 : IsBoundedAsynDelay τP τS tauBar)
    (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {γ : ℕ → ℝ} (hγ_anti : Antitone fun s ↦ γ (s + 1)) (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (k₀ : ℕ) (hγ_del : γ ((k₀ - 2 * tauBar) + 1) ≤ r_delay * γ (k₀ + 1))
    (hZ_supp : ∀ s < k₀ + B, ∀ i : Fin n, Z s i ∈ (𝒟 i).support) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀;
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀;
    -(∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * a2Term υ gradf gradg g θStar lamStar
          activePrimal activeDual τP τS θ lam t) ≤
      c4Rep m p tauBar r_delay D D_Λ M (primalGradBound m n M D_Λ)
        (consSmoothNorm L_g) * γ (k₀ + 1) ^ 2 := by
  dsimp only
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set M_P := primalGradBound m n M D_Λ
  set Lg := consSmoothNorm L_g
  have hθ_mem : ∀ t, θ t ∈ productSet C := asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv hθ₀
  have hlam_mem : ∀ t, lam t ∈ Λ := asynPDDual_mem ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv hlam₀
  have hD : 0 ≤ D := hA1.1.le
  have hD_Λ : 0 ≤ D_Λ := (norm_nonneg lamStar).trans (hΛ_bd lamStar hlamStar)
  have hM : 0 ≤ M := hA1.2.1.le
  have hMP : 0 ≤ M_P := primalGradBound_nonneg m n hM hD_Λ
  have hLg : 0 ≤ Lg := consSmoothNorm_nonneg L_g
  have hγ0 : 0 ≤ γ (k₀ + 1) := hγ_nonneg k₀
  have hS_conv : Convex ℝ (avgPrimal '' productSet C) := by
    let avgLM : PrimalVec n d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := avgPrimal
        map_add' := avgPrimal_add
        map_smul' := fun c x ↦ avgPrimal_smul c x }
    exact (convex_productSet hC_cv).linear_image avgLM
  have hS_grad : ∀ j, ∀ x ∈ avgPrimal '' productSet C, HasGradientAt (g j) (gradg j x) x := by
    rintro j _ ⟨x, hx, rfl⟩
    exact (hA3 j).2.2.1 _ (avgPrimal_mem_convexHull hn hx)
  have hS_bd : ∀ x ∈ avgPrimal '' productSet C, ∀ j, ‖gradg j x‖ ≤ M := by
    rintro _ ⟨x, hx, rfl⟩ j
    exact hA1.2.2.2.2.1 x hx j
  -- Delayed primal & dual drift bounds for any t ∈ [k₀, k₀ + B)
  have hlam_del : ∀ t ∈ Finset.Ico k₀ (k₀ + B),
      ‖lam (t - τS t) - lam t‖ ≤ (tauBar : ℝ) * r_delay * M * γ (k₀ + 1) := fun t ht ↦ by
    rcases Finset.mem_Ico.mp ht with ⟨ht1, _⟩
    have hsub : t - τS t ≤ t := Nat.sub_le t (τS t)
    have h1 := norm_dual_interval_sub_le hC_ne hC_cl hC_cv ⟨lamStar, hlamStar⟩ hΛ_cl hΛ_cv
      hA1 hγ_nonneg activePrimal activeDual τP τS Z hθ₀ hlam₀ hsub
    have h2 : ∑ s ∈ Finset.Ico (t - τS t) t, γ (s + 1) * M ≤
        ∑ _s ∈ Finset.Ico (t - τS t) t, r_delay * γ (k₀ + 1) * M :=
      Finset.sum_le_sum fun s hs ↦ by
        have hs1 : k₀ - 2 * tauBar ≤ s := by
          have hτ := (hA5.2 t).2
          have hlow := (Finset.mem_Ico.mp hs).1
          omega
        exact mul_le_mul_of_nonneg_right ((hγ_anti hs1).trans hγ_del) hM
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
    have hlen : ((t - (t - τS t) : ℕ) : ℝ) ≤ (tauBar : ℝ) := by
      have hτ := (hA5.2 t).2
      exact_mod_cast (by omega : t - (t - τS t) ≤ tauBar)
    calc ‖lam (t - τS t) - lam t‖
        = ‖lam t - lam (t - τS t)‖ := norm_sub_rev _ _
      _ ≤ ((t - (t - τS t) : ℕ) : ℝ) * (r_delay * γ (k₀ + 1) * M) := h1.trans h2
      _ ≤ (tauBar : ℝ) * (r_delay * γ (k₀ + 1) * M) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (tauBar : ℝ) * r_delay * M * γ (k₀ + 1) := by ring
  have hbuf_single : ∀ t ∈ Finset.Ico k₀ (k₀ + B),
      ‖serverBufAvg θ τP t - avgPrimal (θ t)‖ ≤ (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1) :=
    fun t ht ↦ by
      rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
      simp only [serverBufAvg_def, avgPrimal_def]
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hsum : ‖∑ r : Fin n, (serverBuf θ τP t r - θ t r)‖ ≤
          (n : ℝ) * ((tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ r : Fin n, ‖serverBuf θ τP t r - θ t r‖
            ≤ ∑ _r : Fin n, ((tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) :=
              Finset.sum_le_sum fun r _ ↦ by
                rw [serverBuf_apply]
                have hsub : t - τP t r ≤ t := Nat.sub_le t (τP t r)
                have h1 := norm_primal_interval_sub_le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_bd
                  hA1 hγ_nonneg activePrimal activeDual τP τS Z hθ₀ hlam₀
                  hsub (le_of_lt ht2) hZ_supp r
                have h2 : ∑ s ∈ Finset.Ico (t - τP t r) t, γ (s + 1) * M_P ≤
                    ∑ _s ∈ Finset.Ico (t - τP t r) t, r_delay * γ (k₀ + 1) * M_P :=
                  Finset.sum_le_sum fun s hs ↦ by
                    have hs1 : k₀ - 2 * tauBar ≤ s := by
                      have hτ := (hA5.2 t).1 r
                      have hlow := (Finset.mem_Ico.mp hs).1
                      omega
                    exact mul_le_mul_of_nonneg_right ((hγ_anti hs1).trans hγ_del) hMP
                simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
                have hlen : ((t - (t - τP t r) : ℕ) : ℝ) ≤ (tauBar : ℝ) := by
                  have hτ := (hA5.2 t).1 r
                  exact_mod_cast (by omega : t - (t - τP t r) ≤ tauBar)
                calc ‖θ (t - τP t r) r - θ t r‖
                    = ‖θ t r - θ (t - τP t r) r‖ := norm_sub_rev _ _
                  _ ≤ ((t - (t - τP t r) : ℕ) : ℝ) * (r_delay * γ (k₀ + 1) * M_P) := h1.trans h2
                  _ ≤ (tauBar : ℝ) * (r_delay * γ (k₀ + 1) * M_P) :=
                      mul_le_mul_of_nonneg_right hlen (by positivity)
                  _ = (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1) := by ring
          _ = (n : ℝ) * ((tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) := by
              simp [nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      calc (n : ℝ)⁻¹ * ‖∑ r : Fin n, (serverBuf θ τP t r - θ t r)‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1))) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1) := by field_simp [hn_ne]
  have hbuf_double : ∀ t ∈ Finset.Ico k₀ (k₀ + B),
      ‖serverBufAvg θ τP (t - τS t) - avgPrimal (θ t)‖ ≤
        2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1) := fun t ht ↦ by
    rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
    set s₀ := t - τS t
    simp only [serverBufAvg_def, avgPrimal_def]
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : ‖∑ r : Fin n, (serverBuf θ τP s₀ r - θ t r)‖ ≤
        (n : ℝ) * (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r : Fin n, ‖serverBuf θ τP s₀ r - θ t r‖
          ≤ ∑ _r : Fin n, (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) :=
            Finset.sum_le_sum fun r _ ↦ by
              rw [serverBuf_apply]
              have hsub : s₀ - τP s₀ r ≤ t := Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
              have h1 := norm_primal_interval_sub_le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_bd
                hA1 hγ_nonneg activePrimal activeDual τP τS Z hθ₀ hlam₀
                hsub (le_of_lt ht2) hZ_supp r
              have h2 : ∑ s ∈ Finset.Ico (s₀ - τP s₀ r) t, γ (s + 1) * M_P ≤
                  ∑ _s ∈ Finset.Ico (s₀ - τP s₀ r) t, r_delay * γ (k₀ + 1) * M_P :=
                Finset.sum_le_sum fun s hs ↦ by
                  have hs1 : k₀ - 2 * tauBar ≤ s := by
                    have hτ1 := (hA5.2 t).2
                    have hτ2 := (hA5.2 s₀).1 r
                    have hlow := (Finset.mem_Ico.mp hs).1
                    omega
                  exact mul_le_mul_of_nonneg_right ((hγ_anti hs1).trans hγ_del) hMP
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
              have hlen : ((t - (s₀ - τP s₀ r) : ℕ) : ℝ) ≤ 2 * (tauBar : ℝ) := by
                have hτ1 := (hA5.2 t).2
                have hτ2 := (hA5.2 s₀).1 r
                exact_mod_cast (by omega : t - (s₀ - τP s₀ r) ≤ 2 * tauBar)
              calc ‖θ (s₀ - τP s₀ r) r - θ t r‖
                  = ‖θ t r - θ (s₀ - τP s₀ r) r‖ := norm_sub_rev _ _
                _ ≤ ((t - (s₀ - τP s₀ r) : ℕ) : ℝ) * (r_delay * γ (k₀ + 1) * M_P) := h1.trans h2
                _ ≤ (2 * (tauBar : ℝ)) * (r_delay * γ (k₀ + 1) * M_P) :=
                    mul_le_mul_of_nonneg_right hlen (by positivity)
                _ = 2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1) := by ring
        _ = (n : ℝ) * (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) := by
            simp [nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc (n : ℝ)⁻¹ * ‖∑ r : Fin n, (serverBuf θ τP s₀ r - θ t r)‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1))) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1) := by field_simp [hn_ne]
  -- Pointwise A2 bound for t ∈ [k₀, k₀ + B)
  have ha2_pt : ∀ t ∈ Finset.Ico k₀ (k₀ + B),
      |a2Term υ gradf gradg g θStar lamStar activePrimal activeDual τP τS θ lam t| ≤
        (∑ i : Fin n, (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
            ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
              (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)))) +
          (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1)) := fun t ht ↦ by
    rw [a2Term_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hθ_bd : ‖θ t i - θStar i‖ ≤ D :=
        (PiLp.norm_apply_le (θ t - θStar) i).trans (hA1.2.2.1 _ (hθ_mem t) θStar hθStar)
      have hdiff_bd : ‖delayedPrimalGrad gradf gradg θ lam τP τS t i -
          gradPrimalL gradf gradg (θ t) (lam t) i‖ ≤
          (n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay *
            (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)) := by
        rw [delayedPrimalGrad_def, gradPrimalL_def, add_sub_add_left_eq_sub, ← smul_sub,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        set s₀ := t - τS t
        have hsplit : jacMul gradg (serverBufAvg θ τP s₀) (lam s₀) -
            jacMul gradg (avgPrimal (θ t)) (lam t) =
            jacMul gradg (serverBufAvg θ τP s₀) (lam s₀ - lam t) +
            (jacMul gradg (serverBufAvg θ τP s₀) (lam t) -
              jacMul gradg (avgPrimal (θ t)) (lam t)) := by
          rw [← jacMul_sub_dual]; abel
        have hbuf_s₀ := serverBuf_mem_productSet hθ_mem τP s₀
        have h1 : ‖jacMul gradg (serverBufAvg θ τP s₀) (lam s₀ - lam t)‖ ≤
            Real.sqrt m * M * ((tauBar : ℝ) * r_delay * M * γ (k₀ + 1)) := by
          have hj := norm_jacMul_le (hA1.2.2.2.2.1 _ hbuf_s₀) (lam s₀ - lam t)
          exact hj.trans (mul_le_mul_of_nonneg_left (hlam_del t ht) (by positivity))
        have h2 : ‖jacMul gradg (serverBufAvg θ τP s₀) (lam t) -
            jacMul gradg (avgPrimal (θ t)) (lam t)‖ ≤
            Lg * D_Λ * (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) := by
          have havg1 := serverBufAvg_mem_convexHull hn hθ_mem τP s₀
          have havg2 := avgPrimal_mem_convexHull hn (hθ_mem t)
          have hj := norm_jacMul_sub_le (x := serverBufAvg θ τP s₀) (y := avgPrimal (θ t))
            (fun j ↦ (hA3 j).2.2.2 _ havg1 _ havg2) (lam t)
          have hlam_bd : ‖lam t‖ ≤ D_Λ := hΛ_bd _ (hlam_mem t)
          calc ‖jacMul gradg (serverBufAvg θ τP s₀) (lam t) -
                  jacMul gradg (avgPrimal (θ t)) (lam t)‖
              ≤ Lg * ‖lam t‖ * ‖serverBufAvg θ τP s₀ - avgPrimal (θ t)‖ := hj
            _ ≤ Lg * D_Λ * (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) := by
                gcongr; exact hbuf_double t ht
        have htot : ‖jacMul gradg (serverBufAvg θ τP s₀) (lam s₀) -
            jacMul gradg (avgPrimal (θ t)) (lam t)‖ ≤
            (tauBar : ℝ) * r_delay * (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1) := by
          rw [hsplit]
          calc _ ≤ Real.sqrt m * M * ((tauBar : ℝ) * r_delay * M * γ (k₀ + 1)) +
                  Lg * D_Λ * (2 * (tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) :=
                (norm_add_le _ _).trans (add_le_add h1 h2)
            _ = (tauBar : ℝ) * r_delay *
                  (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1) := by ring
        exact mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (Nat.cast_nonneg n))
      by_cases hact : activePrimal t i
      · simp only [hact, ite_true, one_mul]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hθ_bd hdiff_bd (norm_nonneg _) hD)).trans_eq (by ring)
      · simp [hact]
    · have hlam_bd : ‖lam t - lamStar‖ ≤ D := hA1.2.2.2.1 _ (hlam_mem t) lamStar hlamStar
      have hdiff_bd : ‖-delayedDualGrad υ g θ lam τP t + gradDualL υ g (θ t) (lam t)‖ ≤
          (tauBar : ℝ) * r_delay * (Real.sqrt m * M * M_P) * γ (k₀ + 1) := by
        rw [delayedDualGrad_def, gradDualL_def,
          show -(gVec g (serverBufAvg θ τP t) - υ • lam t) +
            (gVec g (avgPrimal (θ t)) - υ • lam t) =
            gVec g (avgPrimal (θ t)) - gVec g (serverBufAvg θ τP t) by abel]
        have hg := norm_gVec_sub_le hS_conv hM hS_grad hS_bd
          ⟨serverBuf θ τP t, serverBuf_mem_productSet hθ_mem τP t, rfl⟩ ⟨θ t, hθ_mem t, rfl⟩
        calc ‖gVec g (avgPrimal (θ t)) - gVec g (serverBufAvg θ τP t)‖
            = ‖gVec g (avgPrimal (serverBuf θ τP t)) - gVec g (avgPrimal (θ t))‖ :=
              norm_sub_rev _ _
          _ ≤ Real.sqrt m * M * ‖avgPrimal (serverBuf θ τP t) - avgPrimal (θ t)‖ := hg
          _ ≤ Real.sqrt m * M * ((tauBar : ℝ) * r_delay * M_P * γ (k₀ + 1)) :=
              mul_le_mul_of_nonneg_left (hbuf_single t ht) (by positivity)
          _ = (tauBar : ℝ) * r_delay * (Real.sqrt m * M * M_P) * γ (k₀ + 1) := by ring
      by_cases hact : activeDual t
      · simp only [hact, ite_true, one_mul]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hlam_bd hdiff_bd (norm_nonneg _) hD)).trans_eq (by ring)
      · simp [hact]
  -- Sum over t ∈ [k₀, k₀ + B) and cancel n * n⁻¹ = 1
  have htot_abs : |∑ t ∈ Finset.Ico k₀ (k₀ + B),
      γ (t + 1) * a2Term υ gradf gradg g θStar lamStar activePrimal activeDual τP τS θ lam t| ≤
      c4Rep m p tauBar r_delay D D_Λ M M_P Lg * γ (k₀ + 1) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum1 : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        |γ (t + 1) * a2Term υ gradf gradg g θStar lamStar activePrimal activeDual τP τS θ lam t| ≤
        ∑ t ∈ Finset.Ico k₀ (k₀ + B),
          γ (k₀ + 1) * ((∑ i : Fin n, (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
              ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
                (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)))) +
            (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
              ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1))) :=
      Finset.sum_le_sum fun t ht ↦ by
        rw [abs_mul, abs_of_nonneg (hγ_nonneg t)]
        exact mul_le_mul (hγ_anti (Finset.mem_Ico.mp ht).1) (ha2_pt t ht) (abs_nonneg _) hγ0
    have hpr_part : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * (∑ i : Fin n, (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
          ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
            (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)))) ≤
        (p : ℝ) * (γ (k₀ + 1) * ((tauBar : ℝ) * r_delay * D *
          (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      calc ∑ i : Fin n, ∑ t ∈ Finset.Ico k₀ (k₀ + B),
              γ (k₀ + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
                  (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1))))
          ≤ ∑ _i : Fin n, (p : ℝ) * (γ (k₀ + 1) * ((n : ℝ)⁻¹ *
              ((tauBar : ℝ) * r_delay * D *
                (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)))) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hre : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
                  γ (k₀ + 1) * ((@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                    ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
                      (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1))))) =
                  ∑ t ∈ Finset.Ico k₀ (k₀ + B),
                    (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
                      (γ (k₀ + 1) * ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
                        (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)))) :=
                Finset.sum_congr rfl fun t _ ↦ by ring
              rw [hre]
              exact sum_indicator_const_le _ _ (by positivity)
                (Nat.cast_le.mpr (le_of_eq ((hA6.2.2 k₀).1 i)))
        _ = (n : ℝ) * ((p : ℝ) * (γ (k₀ + 1) * ((n : ℝ)⁻¹ *
              ((tauBar : ℝ) * r_delay * D *
                (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1))))) := by
            simp [nsmul_eq_mul]
        _ = (p : ℝ) * (γ (k₀ + 1) * ((tauBar : ℝ) * r_delay * D *
              (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1))) := by
            field_simp [hn_ne]
    have hdu_part : ∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
          ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1))) ≤
        (p : ℝ) * (γ (k₀ + 1) *
          ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1))) := by
      have hre : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
          γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1)))) =
          ∑ t ∈ Finset.Ico k₀ (k₀ + B),
            (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
              (γ (k₀ + 1) * ((tauBar : ℝ) * r_delay * D *
                (Real.sqrt m * M * M_P) * γ (k₀ + 1))) :=
        Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hre]
      exact sum_indicator_const_le _ _ (by positivity)
        (Nat.cast_le.mpr (le_of_eq (hA6.2.2 k₀).2))
    have hsum_split : (∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (k₀ + 1) * ((∑ i : Fin n, (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
            ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
              (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1)))) +
          (@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1)))) =
        (∑ t ∈ Finset.Ico k₀ (k₀ + B),
          γ (k₀ + 1) * (∑ i : Fin n, (@ite ℝ (activePrimal t i) (Classical.propDecidable _) 1 0) *
            ((n : ℝ)⁻¹ * ((tauBar : ℝ) * r_delay * D *
              (Real.sqrt m * M ^ 2 + 2 * D_Λ * Lg * M_P) * γ (k₀ + 1))))) +
        (∑ t ∈ Finset.Ico k₀ (k₀ + B),
          γ (k₀ + 1) * ((@ite ℝ (activeDual t) (Classical.propDecidable _) 1 0) *
            ((tauBar : ℝ) * r_delay * D * (Real.sqrt m * M * M_P) * γ (k₀ + 1)))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    calc _ ≤ _ := hsum1
      _ = _ := hsum_split
      _ ≤ _ := add_le_add hpr_part hdu_part
      _ = c4Rep m p tauBar r_delay D D_Λ M M_P Lg * γ (k₀ + 1) ^ 2 := by
          rw [c4Rep_def]; ring
  exact (neg_le_abs _).trans htot_abs

/-- **Lemma 3 Combined (`\label{lem:sumA}`, repaired)**: pathwise window inner-product bound
`-∑_{t ∈ [k₀, k₀ + B)} γ_{t+1} (A₁^t + A₂^t) ≤ -p μ γ_{k₀+1} Δ^{k₀} +
(𝒞_{3,rep} + 𝒞_{4,rep}) γ_{k₀+1}²`. -/
theorem window_a1Term_add_a2Term_sum_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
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
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θStar : PrimalVec n d} (hθStar : θStar ∈ productSet C)
    {lamStar : DualVec m} (hlamStar : lamStar ∈ Λ)
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {p B : ℕ} (hA6 : IsBoundedExecWindow activePrimal activeDual p B)
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {tauBar : ℕ}
    (hA5 : IsBoundedAsynDelay τP τS tauBar)
    (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {γ : ℕ → ℝ} (hγ_anti : Antitone fun s ↦ γ (s + 1)) (hγ_nonneg : ∀ s, 0 ≤ γ (s + 1))
    (k₀ : ℕ)
    (hγ_var : γ (k₀ + 1) - γ (k₀ + B) ≤ c_step * γ (k₀ + 1) ^ 2)
    (hγ_del : γ ((k₀ - 2 * tauBar) + 1) ≤ r_delay * γ (k₀ + 1))
    (hZ_supp : ∀ s < k₀ + B, ∀ i : Fin n, Z s i ∈ (𝒟 i).support) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀;
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀;
    -(∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * (a1Term υ gradf gradg g θStar lamStar
          (activePrimal t) (activeDual t) (θ t) (lam t) +
          a2Term υ gradf gradg g θStar lamStar activePrimal activeDual τP τS θ lam t)) ≤
      -(p : ℝ) * strongMonoModulus υ μ_f * γ (k₀ + 1) * wError (θ k₀) (lam k₀) θStar lamStar +
        (c3Rep n p B c_step D M (primalGradBound m n M D_Λ)
          (gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ) +
          c4Rep m p tauBar r_delay D D_Λ M (primalGradBound m n M D_Λ) (consSmoothNorm L_g)) *
        γ (k₀ + 1) ^ 2 := by
  dsimp only
  have h1 := window_a1Term_sum_le hn hυ hc_step hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd
    hA2 hA1 hA3 h_unbiased hθStar hlamStar hA6 τP τS Z hθ₀ hlam₀ hγ_anti hγ_nonneg
    k₀ hγ_var hZ_supp
  have h2 := window_a2Term_sum_le (gradf := gradf) hn hr_delay hC_ne hC_cl hC_cv
    hΛ_cl hΛ_cv hΛ_bd hA1 hA3 hθStar hlamStar hA6 hA5 Z hθ₀ hlam₀ hγ_anti hγ_nonneg
    k₀ hγ_del hZ_supp
  have hsum_eq : -(∑ t ∈ Finset.Ico k₀ (k₀ + B),
      γ (t + 1) * (a1Term υ gradf gradg g θStar lamStar
        (activePrimal t) (activeDual t)
        (asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ t)
        (asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ t) +
        a2Term υ gradf gradg g θStar lamStar activePrimal activeDual τP τS
          (asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀)
          (asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀) t)) =
      -(∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * a1Term υ gradf gradg g θStar lamStar
          (activePrimal t) (activeDual t)
          (asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ t)
          (asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ t)) +
      -(∑ t ∈ Finset.Ico k₀ (k₀ + B),
        γ (t + 1) * a2Term υ gradf gradg g θStar lamStar activePrimal activeDual τP τS
          (asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀)
          (asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀) t) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [hsum_eq]
  linarith

end Lemma3

end Papers.arxiv_2509_01172
