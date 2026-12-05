module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
   Tyler Weames, Henry Wolkowicz, "A necessary condition for the guarantee of the
   superiorization method", arXiv:2502.03867, https://arxiv.org/abs/2502.03867. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
Tyler Weames, and Henry Wolkowicz, "A necessary condition for the guarantee of the
superiorization method", arXiv:2502.03867 (v1), https://arxiv.org/abs/2502.03867. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2502_03867/README.md.
-/

public import PaperLib.Optimization.FirstOrder.StringAveraging
public import Papers.arxiv_2502_03867.Defs

/-!
# DSAP Perturbation Resilience and Fejér Monotonicity of Superiorized DSAP

This module formalizes Subsection 3.2 of Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames,
and Henry Wolkowicz, *A necessary condition for the guarantee of the superiorization method*
(`arXiv:2502.03867v1`), establishing `Fin m` specializations of Dynamic String-Averaging
Projections (DSAP), Polyak-ball subgradient descent estimates, and the Censor–Zaslavski
convergence-versus-Fejér-monotonicity dichotomy for superiorized DSAP trajectories:

- **`Fin m` DSAP specializations and perturbed convergence**
  (`parallelStringSet_fin_mem_boundedStringPairs`,
  `cyclicString_fin_mem_boundedStringPairs`,
  `boundedStringPairs_fin_nonempty`, `dsap_fin_perturbed_tendsto`,
  `dsap_fin_tendsto`, `dsap_fin_tendsto_and_bpr`): nonemptiness of
  `boundedStringPairs (Fin m) Δ qBar` for `Δ ∈ (0, 1 / m)` and `m ≤ qBar`, strong norm convergence
  of perturbed and unperturbed DSAP orbits across `m` nonempty closed convex sets under
  Bauschke–Borwein bounded regularity, and stationary iterate convergence with bounded perturbation
  resilience.
- **Polyak subgradient ball descent and inner-loop telescoping**
  (`inner_subgradDirection_lt_neg_min`,
  `norm_add_subgradDirection_sub_sq_lt`,
  `norm_add_subgradDirection_sub_sq_le`,
  `IsSuperiorizedProcess.norm_yInner_sub_sq_le`,
  `IsSuperiorizedProcess.eventually_fejer_of_tendsto_notMem`): quantitative negative
  inner-product and squared-distance contraction bounds for unit negative subgradient steps under
  local Lipschitz continuity around a reference point `x`, inner-loop telescoping across subgradient
  steps, and eventual outer-step Fejér contraction whenever a superiorized orbit converges to a
  feasible point outside `constrainedMinSet C φ`.
- **Superiorized DSAP dichotomy, strict Fejér monotonicity, and concrete `Fin 2` witnesses**
  (`IsSuperiorizedDSAP.dichotomy`,
  `IsSuperiorizedDSAP.dichotomy_tailSum`,
  `IsSuperiorizedDSAP.strictFejerMonotone`, `superiorizedDSAP_dichotomy`,
  `superiorizedDSAP_dichotomy_tailSum`,
  `superiorizedDSAP_strictFejerMonotone`,
  `exists_superiorizedDSAP_and_dichotomy`,
  `superiorizedDSAP_dichotomy_finiteDimensional`,
  `exists_finTwo_superiorizedDSAP_dichotomy_witnesses`): strong norm convergence of
  superiorized DSAP trajectories to `yStar ∈ ⋂ i, Cfam i` together with the exclusive alternative
  between `yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ` and eventual quantitative (hence strict)
  Fejér monotonicity with respect to `Cstar`, stated first for finite nonempty index types `ι` and
  specialized to `Fin m` and finite-dimensional Hilbert spaces, together with concrete `Fin 2`
  trajectories realizing both alternatives.

## Main declarations

- `parallelStringSet_fin_mem_boundedStringPairs`,
  `cyclicString_fin_mem_boundedStringPairs`,
  `boundedStringPairs_fin_nonempty`, `dsap_fin_perturbed_tendsto`,
  `dsap_fin_tendsto`, `dsap_fin_tendsto_and_bpr`.
- `inner_subgradDirection_lt_neg_min`,
  `norm_add_subgradDirection_sub_sq_lt`,
  `norm_add_subgradDirection_sub_sq_le`,
  `IsSuperiorizedProcess.norm_yInner_sub_sq_le`,
  `IsSuperiorizedProcess.eventually_fejer_of_tendsto_notMem`.
- `IsSuperiorizedDSAP.dichotomy`, `IsSuperiorizedDSAP.dichotomy_tailSum`,
  `IsSuperiorizedDSAP.strictFejerMonotone`, `superiorizedDSAP_dichotomy`,
  `superiorizedDSAP_dichotomy_tailSum`,
  `superiorizedDSAP_strictFejerMonotone`,
  `exists_superiorizedDSAP_and_dichotomy`,
  `superiorizedDSAP_dichotomy_finiteDimensional`,
  `exists_finTwo_superiorizedDSAP_dichotomy_witnesses`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.03867v1`):

- Subsection 3.2: `parallelStringSet_fin_mem_boundedStringPairs`,
  `cyclicString_fin_mem_boundedStringPairs`,
  `boundedStringPairs_fin_nonempty`, `dsap_fin_perturbed_tendsto`,
  `dsap_fin_tendsto`, `dsap_fin_tendsto_and_bpr`.
- Subsection 3.2:
  `inner_subgradDirection_lt_neg_min`,
  `norm_add_subgradDirection_sub_sq_lt`,
  `norm_add_subgradDirection_sub_sq_le`,
  `IsSuperiorizedProcess.norm_yInner_sub_sq_le`,
  `IsSuperiorizedProcess.eventually_fejer_of_tendsto_notMem`,
  `IsSuperiorizedDSAP.dichotomy`, `IsSuperiorizedDSAP.dichotomy_tailSum`,
  `IsSuperiorizedDSAP.strictFejerMonotone`, `superiorizedDSAP_dichotomy`,
  `superiorizedDSAP_dichotomy_tailSum`,
  `superiorizedDSAP_strictFejerMonotone`,
  `exists_superiorizedDSAP_and_dichotomy`,
  `superiorizedDSAP_dichotomy_finiteDimensional`,
  `exists_finTwo_superiorizedDSAP_dichotomy_witnesses`.

## Formalization Notes

- In `arXiv:2502.03867v1`, `\label{thm:fejer}` (line 631) and the immediately following strict
  Fejér-monotonicity remark (line 637) write the inner step-size sum with lower index `n = 1`
  (`\sum_{n=1}^{N_k - 1} \beta_{k,n}`) rather than `n = 0` as in the cited result of Censor and
  Zaslavski (`\sum_{n=0}^{N_k - 1} \beta_{k,n}`). When `N_k = 1` (permitted by
  `\label{alg:super-process}`), `\sum_{n=1}^{0} \beta_{k,n} = 0`, so `c_0 \sum_{n=1}^{N_k - 1}
  \beta_{k,n} > 0` on line 637 vanishes, as witnessed on genuine `Fin 2` carriers in
  `exists_finTwo_superiorizedDSAP_dichotomy_witnesses`; both the sharp `n = 0` bound
  (`superiorizedDSAP_dichotomy`), its literal `n = 1` consequence
  (`superiorizedDSAP_dichotomy_tailSum`), and unconditional strict Fejér monotonicity
  for all `1 ≤ Nseq k` (`superiorizedDSAP_strictFejerMonotone`) are proved here.
-/

@[expose] public section

open Bornology Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2502_03867

open Optimization

/-! ### `Fin m` DSAP Specializations and Perturbed Convergence -/

section FinDSAP

/-- Over `Fin m` (`m ≠ 0`), the parallel Cimmino string-weight pair belongs to
`boundedStringPairs (Fin m) Δ qBar` whenever `Δ ≤ 1 / (m : ℝ)` and `1 ≤ qBar`. -/
theorem parallelStringSet_fin_mem_boundedStringPairs {m : ℕ} [NeZero m] {Δ : ℝ} {qBar : ℕ}
    (hΔ : Δ ≤ 1 / (m : ℝ)) (hqBar : 1 ≤ qBar) :
    (parallelStringSet (Fin m), uniformStringWeight (parallelStringSet (Fin m))) ∈
      boundedStringPairs (Fin m) Δ qBar :=
  parallelStringSet_mem_boundedStringPairs (by simpa using hΔ) hqBar

/-- Over `Fin m` (`m ≠ 0`), the singleton cyclic Kaczmarz string-weight pair belongs to
`boundedStringPairs (Fin m) Δ qBar` whenever `Δ ≤ 1` and `m ≤ qBar`. -/
theorem cyclicString_fin_mem_boundedStringPairs {m : ℕ} [NeZero m] {Δ : ℝ} {qBar : ℕ}
    (hΔ : Δ ≤ 1) (hqBar : m ≤ qBar) :
    ({cyclicString (Equiv.refl (Fin m))}, fun _ ↦ (1 : ℝ)) ∈
      boundedStringPairs (Fin m) Δ qBar :=
  cyclicString_mem_boundedStringPairs (Equiv.refl (Fin m)) hΔ hqBar

/-- For every nonzero `m : ℕ`, lower weight bound `Δ ∈ Set.Ioo 0 (1 / (m : ℝ))`, and length bound
`m ≤ qBar`, the uniform string-weight class `boundedStringPairs (Fin m) Δ qBar` is nonempty. -/
theorem boundedStringPairs_fin_nonempty {m : ℕ} [NeZero m] {Δ : ℝ} {qBar : ℕ}
    (hΔ : Δ ∈ Set.Ioo 0 (1 / (m : ℝ))) (hqBar : m ≤ qBar) :
    (boundedStringPairs (Fin m) Δ qBar).Nonempty := by
  have hm_one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hΔ_le_one : Δ ≤ 1 := hΔ.2.le.trans (div_le_one_of_le₀ hm_one (Nat.cast_nonneg m))
  exact ⟨({cyclicString (Equiv.refl (Fin m))}, fun _ ↦ (1 : ℝ)),
    cyclicString_fin_mem_boundedStringPairs hΔ_le_one hqBar⟩

section FinDSAPConvergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {m : ℕ} [NeZero m]

/-- Strong norm convergence of perturbed Dynamic String-Averaging Projections over `Fin m`: for a
boundedly regular family `Cfam : Fin m → Set X` of nonempty closed convex subsets of a complete
real inner product space with nonempty intersection `⋂ i, Cfam i`, lower weight bound `0 < Δ`,
string-weight sequence `(Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar`, and bounded perturbation
`(β, v)`, every sequence satisfying `y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + β k • v k)`
converges in norm to some `yStar ∈ ⋂ i, Cfam i`. -/
theorem dsap_fin_perturbed_tendsto {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {β : ℕ → ℝ} {v y : ℕ → X} (hPert : IsBoundedPerturbation β v)
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + β k • v k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) :=
  dsap_perturbed_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar hPert hy

/-- Strong norm convergence of unperturbed variable-string DSAP orbits over `Fin m` to a point of
`⋂ i, Cfam i` under Bauschke–Borwein bounded regularity. -/
theorem dsap_fin_tendsto {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {x : ℕ → X} (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)) :
    ∃ xStar ∈ ⋂ i, Cfam i, Filter.Tendsto x Filter.atTop (nhds xStar) :=
  dsap_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar hx

/-- For any stationary string-weight pair `(Ω, w) ∈ boundedStringPairs (Fin m) Δ qBar` (`0 < Δ`)
and boundedly regular family `Cfam : Fin m → Set X` of nonempty closed convex sets with nonempty
intersection, all unperturbed orbits `(stringAvgProj Cfam Ω w)^[k] x₀` converge in norm to points
of `⋂ i, Cfam i` and `stringAvgProj Cfam Ω w` is bounded perturbation resilient with respect to
`⋂ i, Cfam i`. -/
theorem dsap_fin_tendsto_and_bpr {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : Finset (List (Fin m))} {w : List (Fin m) → ℝ}
    (hMstar : (Ω, w) ∈ boundedStringPairs (Fin m) Δ qBar) :
    (∀ x₀ : X, ∃ xStar ∈ ⋂ i, Cfam i,
        Filter.Tendsto (fun k ↦ (stringAvgProj Cfam Ω w)^[k] x₀) Filter.atTop (nhds xStar)) ∧
      IsBoundedPerturbationResilient (⋂ i, Cfam i) (stringAvgProj Cfam Ω w) :=
  ⟨tendsto_iterate_stringAvgProj hC_ne hC_closed hC_conv hInter hReg hΔ hMstar,
    isBoundedPerturbationResilient_stringAvgProj hC_ne hC_closed hC_conv hInter hReg hΔ hMstar⟩

end FinDSAPConvergence

end FinDSAP

/-! ### Polyak Subgradient Ball Descent and Inner-Loop Telescoping -/

section SubgradBallDescent

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Polyak-ball subgradient inner-product bound**: if `φ : X → ℝ` satisfies the local Lipschitz
bound `|φ x - φ y| ≤ Lbar * ‖x - y‖` on the open ball `‖x - y‖ < r₀` (`0 < r₀`, `0 < Lbar`),
`φ x + δ₁ < φ z` (`0 < δ₁`), and `s ∈ hilbertSubdiff φ z`, then
`⟪subgradDirection φ z s, z - x⟫_ℝ < -min (r₀ / 2) (δ₁ / (2 * Lbar))`. -/
theorem inner_subgradDirection_lt_neg_min {φ : X → ℝ} {x z s : X} {r₀ Lbar δ₁ : ℝ}
    (hr₀ : 0 < r₀) (hLbar : 0 < Lbar) (hδ₁ : 0 < δ₁)
    (hlip : ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    (hgap : φ x + δ₁ < φ z) (hs : s ∈ hilbertSubdiff φ z) :
    ⟪subgradDirection φ z s, z - x⟫_ℝ < -min (r₀ / 2) (δ₁ / (2 * Lbar)) := by
  set ρ : ℝ := min (r₀ / 2) (δ₁ / (2 * Lbar))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr₀) (div_pos hδ₁ (mul_pos two_pos hLbar))
  have h0_notMem : (0 : X) ∉ hilbertSubdiff φ z :=
    not_zero_mem_hilbertSubdiff_of_lt (show φ x < φ z by linarith)
  have hs_ne : s ≠ 0 := ne_zero_of_mem_hilbertSubdiff_of_zero_notMem hs h0_notMem
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  let u : X := x + (ρ * ‖s‖⁻¹) • s
  have hxu_norm : ‖x - u‖ = ρ := by
    rw [show x - u = -((ρ * ‖s‖⁻¹) • s) by simp [u], norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ_pos (inv_pos.mpr hs_norm_pos)), mul_assoc,
      inv_mul_cancel₀ hs_norm_pos.ne', mul_one]
  have hxu_lt : ‖x - u‖ < r₀ := by
    rw [hxu_norm]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hφ_lip : |φ x - φ u| ≤ Lbar * ρ := hxu_norm ▸ hlip u hxu_lt
  have hLρ_le : Lbar * ρ ≤ δ₁ / 2 :=
    calc Lbar * ρ
        ≤ Lbar * (δ₁ / (2 * Lbar)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLbar.le
      _ = δ₁ / 2 := by
          rw [mul_comm (2 : ℝ) Lbar, ← div_div, mul_div_assoc', mul_div_cancel₀ _ hLbar.ne']
  have hux_le : φ u - φ x ≤ |φ x - φ u| := by
    rw [abs_sub_comm]
    exact le_abs_self (φ u - φ x)
  have hφu_lt : φ u < φ z := by linarith
  have hsub : φ z + ⟪s, u - z⟫_ℝ ≤ φ u := mem_hilbertSubdiff_iff.mp hs u
  have hinner_uz : ⟪s, u - z⟫_ℝ = ⟪s, x - z⟫_ℝ + ρ * ‖s‖ := by
    rw [show u - z = (x - z) + (ρ * ‖s‖⁻¹) • s by dsimp [u]; abel, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    have hcancel : ρ * ‖s‖⁻¹ * ‖s‖ ^ 2 = ρ * ‖s‖ := by
      rw [sq, ← mul_assoc, mul_assoc ρ, inv_mul_cancel₀ hs_norm_pos.ne', mul_one]
    rw [hcancel]
  have hinner_xz : ⟪s, x - z⟫_ℝ < -(ρ * ‖s‖) := by linarith
  have hdir_inner : ⟪subgradDirection φ z s, z - x⟫_ℝ = ‖s‖⁻¹ * ⟪s, x - z⟫_ℝ := by
    rw [subgradDirection_of_zero_notMem h0_notMem, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, show z - x = -(x - z) by abel, inner_neg_right, mul_neg, neg_neg]
  rw [hdir_inner]
  calc ‖s‖⁻¹ * ⟪s, x - z⟫_ℝ
      < ‖s‖⁻¹ * (-(ρ * ‖s‖)) := mul_lt_mul_of_pos_left hinner_xz (inv_pos.mpr hs_norm_pos)
    _ = -ρ := by
        rw [mul_neg, ← mul_assoc, mul_comm ‖s‖⁻¹ ρ, mul_assoc,
          inv_mul_cancel₀ hs_norm_pos.ne', mul_one]

/-- **Strict single-step Polyak-ball subgradient descent**: under local Lipschitz continuity of `φ`
on `‖x - y‖ < r₀` (`0 < r₀`, `0 < Lbar`), objective gap `φ x + δ₁ < φ z` (`0 < δ₁`), subgradient
`s ∈ hilbertSubdiff φ z`, and step size `0 < β ≤ min (r₀ / 2) (δ₁ / (2 * Lbar))`,
`‖(z + β • subgradDirection φ z s) - x‖ ^ 2 < ‖z - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * β`. -/
theorem norm_add_subgradDirection_sub_sq_lt {φ : X → ℝ} {x z s : X} {r₀ Lbar δ₁ β : ℝ}
    (hr₀ : 0 < r₀) (hLbar : 0 < Lbar) (hδ₁ : 0 < δ₁)
    (hlip : ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    (hgap : φ x + δ₁ < φ z) (hs : s ∈ hilbertSubdiff φ z)
    (hbeta_pos : 0 < β) (hbeta_le : β ≤ min (r₀ / 2) (δ₁ / (2 * Lbar))) :
    ‖(z + β • subgradDirection φ z s) - x‖ ^ 2 <
      ‖z - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * β := by
  set ρ : ℝ := min (r₀ / 2) (δ₁ / (2 * Lbar))
  set d : X := subgradDirection φ z s
  have hinner : ⟪d, z - x⟫_ℝ < -ρ :=
    inner_subgradDirection_lt_neg_min hr₀ hLbar hδ₁ hlip hgap hs
  have h0_notMem : (0 : X) ∉ hilbertSubdiff φ z :=
    not_zero_mem_hilbertSubdiff_of_lt (show φ x < φ z by linarith)
  have hd_norm : ‖d‖ = 1 := norm_subgradDirection_eq_one hs h0_notMem
  have hexp : ‖(z + β • d) - x‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * β * ⟪d, z - x⟫_ℝ + β ^ 2 := by
    rw [show (z + β • d) - x = (z - x) + β • d by abel, norm_add_sq_real,
      inner_smul_right, real_inner_comm (z - x) d, norm_smul, Real.norm_eq_abs,
      abs_of_pos hbeta_pos, hd_norm, mul_one]
    ring
  rw [hexp]
  have hterm1 : 2 * β * ⟪d, z - x⟫_ℝ < -2 * ρ * β := by nlinarith
  have hterm2 : β ^ 2 ≤ ρ * β := by nlinarith
  linarith

/-- **Single-step Polyak-ball subgradient descent**: under local Lipschitz continuity of `φ` on
`‖x - y‖ < r₀` (`0 < r₀`, `0 < Lbar`), objective gap `φ x + δ₁ < φ z` (`0 < δ₁`), subgradient
`s ∈ hilbertSubdiff φ z`, and step size `0 < β ≤ min (r₀ / 2) (δ₁ / (2 * Lbar))`,
`‖(z + β • subgradDirection φ z s) - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * β`. -/
theorem norm_add_subgradDirection_sub_sq_le {φ : X → ℝ} {x z s : X} {r₀ Lbar δ₁ β : ℝ}
    (hr₀ : 0 < r₀) (hLbar : 0 < Lbar) (hδ₁ : 0 < δ₁)
    (hlip : ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    (hgap : φ x + δ₁ < φ z) (hs : s ∈ hilbertSubdiff φ z)
    (hbeta_pos : 0 < β) (hbeta_le : β ≤ min (r₀ / 2) (δ₁ / (2 * Lbar))) :
    ‖(z + β • subgradDirection φ z s) - x‖ ^ 2 ≤
      ‖z - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * β :=
  (norm_add_subgradDirection_sub_sq_lt hr₀ hLbar hδ₁ hlip hgap hs hbeta_pos hbeta_le).le

/-- **Inner-loop telescoping Fejér descent**: along any `IsSuperiorizedProcess`, if `φ` is locally
`Lbar`-Lipschitz on `‖x - u‖ < r₀` (`0 < r₀`, `0 < Lbar`) around `x : X` and at outer step `k`
every inner index `n < q` (`q ≤ Nseq k`) satisfies `φ x + δ₁ < φ (yInner k n)` (`0 < δ₁`) and
`β k n ≤ min (r₀ / 2) (δ₁ / (2 * Lbar))`, then
`‖yInner k q - x‖ ^ 2 ≤ ‖y k - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * ∑ n ∈ range q, β k n`. -/
theorem IsSuperiorizedProcess.norm_yInner_sub_sq_le {φ : X → ℝ} {A : ℕ → X → X}
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedProcess φ A N Nseq β yInner s v y)
    {x : X} {r₀ Lbar δ₁ : ℝ} (hr₀ : 0 < r₀) (hLbar : 0 < Lbar) (hδ₁ : 0 < δ₁)
    (hlip : ∀ u : X, ‖x - u‖ < r₀ → |φ x - φ u| ≤ Lbar * ‖x - u‖)
    {k q : ℕ} (hq : q ≤ Nseq k)
    (hgap : ∀ n < q, φ x + δ₁ < φ (yInner k n))
    (hbeta_le : ∀ n < q, β k n ≤ min (r₀ / 2) (δ₁ / (2 * Lbar))) :
    ‖yInner k q - x‖ ^ 2 ≤
      ‖y k - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * ∑ n ∈ Finset.range q, β k n := by
  induction q with
  | zero => simp [hSup.yInner_zero k]
  | succ n ih =>
    have hn_lt : n < Nseq k := Nat.lt_of_succ_le hq
    have hprev := ih hn_lt.le (fun j hj ↦ hgap j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hbeta_le j (Nat.lt_succ_of_lt hj))
    have hstep :
        ‖yInner k (n + 1) - x‖ ^ 2 ≤
          ‖yInner k n - x‖ ^ 2 - min (r₀ / 2) (δ₁ / (2 * Lbar)) * β k n := by
      rw [hSup.yInner_succ hn_lt, hSup.dir_eq hn_lt]
      exact norm_add_subgradDirection_sub_sq_le hr₀ hLbar hδ₁ hlip
        (hgap n (Nat.lt_succ_self n)) (hSup.subgrad_mem hn_lt) (hSup.beta_pos hn_lt)
        (hbeta_le n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- **Eventual outer-step Fejér contraction off `constrainedMinSet`**: if `φ : X → ℝ` is
continuous, `Cstar ⊆ constrainedMinSet C φ` is nonempty, `φ` satisfies the local `Lbar`-Lipschitz
condition of radius `r₀ ∈ Set.Ioc 0 1` (`1 ≤ Lbar`) around every `x ∈ Cstar`, each outer operator
`A k` is nonexpansive toward `C`, and a trajectory `y` of `IsSuperiorizedProcess` converges to a
feasible point `yStar ∈ C` with `yStar ∉ constrainedMinSet C φ`, then there exist `k₀ : ℕ` and
`c₀ ∈ Set.Ioo (0 : ℝ) 1` such that for all `x ∈ Cstar` and `k ≥ k₀`,
`‖y (k + 1) - x‖ ^ 2 ≤ ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n`. -/
theorem IsSuperiorizedProcess.eventually_fejer_of_tendsto_notMem {φ : X → ℝ} {A : ℕ → X → X}
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (hphi_cont : Continuous φ)
    {C Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet C φ) (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ u : X, ‖x - u‖ < r₀ → |φ x - φ u| ≤ Lbar * ‖x - u‖)
    (hnonexp : ∀ k (u : X), ∀ z ∈ C, ‖A k u - z‖ ≤ ‖u - z‖)
    {yStar : X} (hy_mem : yStar ∈ C) (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hy_notMin : yStar ∉ constrainedMinSet C φ) :
    ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
      ‖y (k + 1) - x‖ ^ 2 ≤ ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n := by
  obtain ⟨x₀, hx₀_star⟩ := hCstar_ne
  have hx₀_min : x₀ ∈ constrainedMinSet C φ := hCstar_sub hx₀_star
  have hlt_yStar : φ x₀ < φ yStar :=
    lt_of_mem_constrainedMinSet_of_notMem hx₀_min hy_mem hy_notMin
  set δ₁ : ℝ := (φ yStar - φ x₀) / 2
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr hlt_yStar |> half_pos
  have hLbar_pos : 0 < Lbar := zero_lt_one.trans_le hLbar
  set c₀ : ℝ := min (r₀ / 2) (δ₁ / (2 * Lbar))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hr₀.1) (div_pos hδ₁_pos (mul_pos two_pos hLbar_pos))
  have hc₀_lt_one : c₀ < 1 := by
    have hle_half : c₀ ≤ 1 / 2 :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_right hr₀.2 two_pos.le)
    linarith
  obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousAt_iff.mp hphi_cont.continuousAt δ₁ hδ₁_pos
  set S : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n
  have hS_zero : Tendsto S atTop (𝓝 0) := hSup.summable_sum_beta.tendsto_atTop_zero
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hy_lim (η / 2) (half_pos hη_pos)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp ((tendsto_order.mp hS_zero).2 (η / 2) (half_pos hη_pos))
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.mp ((tendsto_order.mp hS_zero).2 c₀ hc₀_pos)
  refine ⟨max (max k₁ k₂) k₃, c₀, ⟨hc₀_pos, hc₀_lt_one⟩, fun x hx k hk ↦ ?_⟩
  have hk_ge₁ : k₁ ≤ k := (le_max_left k₁ k₂).trans ((le_max_left _ k₃).trans hk)
  have hk_ge₂ : k₂ ≤ k := (le_max_right k₁ k₂).trans ((le_max_left _ k₃).trans hk)
  have hk_ge₃ : k₃ ≤ k := (le_max_right _ k₃).trans hk
  have hx_min : x ∈ constrainedMinSet C φ := hCstar_sub hx
  have hφx_eq : φ x = φ x₀ := apply_eq_of_mem_constrainedMinSet hx_min hx₀_min
  have hgap : ∀ n < Nseq k, φ x + δ₁ < φ (yInner k n) := fun n hn ↦ by
    have hsub_sum : ∑ j ∈ Finset.range n, β k j ≤ S k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn.le) fun j hj _ ↦
        hSup.beta_nonneg (Finset.mem_range.mp hj)
    have hdist_yk : ‖yInner k n - y k‖ ≤ S k := (hSup.norm_yInner_sub_le hn.le).trans hsub_sum
    have hyk_near : ‖y k - yStar‖ < η / 2 := by
      simpa [dist_eq_norm] using hk₁ k hk_ge₁
    have hS_near : S k < η / 2 := hk₂ k hk_ge₂
    have hdist_yStar : dist (yInner k n) yStar < η := by
      rw [dist_eq_norm]
      calc ‖yInner k n - yStar‖
          ≤ ‖yInner k n - y k‖ + ‖y k - yStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < η / 2 + η / 2 := by linarith
        _ = η := add_halves η
    have hφ_near : |φ (yInner k n) - φ yStar| < δ₁ := by
      simpa [Real.dist_eq] using hη_cont hdist_yStar
    have hlow : φ yStar - φ (yInner k n) ≤ |φ (yInner k n) - φ yStar| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hδ₁_def : φ x₀ + δ₁ = φ yStar - δ₁ := by dsimp [δ₁]; ring
    linarith
  have hβ_le : ∀ n < Nseq k, β k n ≤ c₀ := fun n hn ↦ by
    have hle_S : β k n ≤ S k :=
      Finset.single_le_sum (fun j hj ↦ hSup.beta_nonneg (Finset.mem_range.mp hj))
        (Finset.mem_range.mpr hn)
    exact hle_S.trans (hk₃ k hk_ge₃).le
  have hinner_sq :=
    hSup.norm_yInner_sub_sq_le hr₀.1 hLbar_pos hδ₁_pos (hlip x hx) le_rfl hgap hβ_le
  have hx_C : x ∈ C := constrainedMinSet_subset C φ hx_min
  have hout_le : ‖y (k + 1) - x‖ ≤ ‖yInner k (Nseq k) - x‖ := by
    rw [hSup.outer_succ k]
    exact hnonexp k (yInner k (Nseq k)) x hx_C
  have hout_sq : ‖y (k + 1) - x‖ ^ 2 ≤ ‖yInner k (Nseq k) - x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hout_le 2
  exact hout_sq.trans hinner_sq

end SubgradBallDescent

/-! ### Superiorized DSAP Dichotomy and Strict Fejér Monotonicity -/

section SuperiorizedDSAPDichotomy

section GeneralFiniteIndex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- **Censor–Zaslavski convergence-versus-Fejér-monotonicity dichotomy for superiorized DSAP** over
a finite nonempty index type `ι`: for a boundedly regular family `Cfam : ι → Set X` of nonempty
closed convex sets, continuous `φ : X → ℝ`, nonempty `Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ`
around which `φ` is locally `Lbar`-Lipschitz on balls of radius `r₀ ∈ Set.Ioc 0 1` (`1 ≤ Lbar`),
and `(Ω k, w k) ∈ boundedStringPairs ι Δ qBar` (`0 < Δ`), every superiorized DSAP trajectory `y`
converges in norm to some `yStar ∈ ⋂ i, Cfam i` for which exclusively either
`yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ` or `yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ` with
eventual quantitative Fejér contraction
`‖y (k + 1) - x‖ ^ 2 ≤ ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n`. -/
theorem IsSuperiorizedDSAP.dichotomy {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ u : X, ‖x - u‖ < r₀ → |φ x - φ u| ≤ Lbar * ‖x - u‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧
      Xor (yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
        (yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
            ‖y (k + 1) - x‖ ^ 2 ≤
              ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n) := by
  have hInter : (⋂ i, Cfam i).Nonempty :=
    hCstar_ne.mono (hCstar_sub.trans (constrainedMinSet_subset _ _))
  obtain ⟨yStar, hy_mem, hy_lim⟩ :=
    hSup.exists_mem_iInter_and_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar
  refine ⟨yStar, hy_mem, hy_lim, ?_⟩
  by_cases hy_min : yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ
  · exact Or.inl ⟨hy_min, fun h2 ↦ h2.1 hy_min⟩
  · have hnonexp : ∀ k (u : X), ∀ z ∈ ⋂ i, Cfam i,
        ‖stringAvgProj Cfam (Ω k) (w k) u - z‖ ≤ ‖u - z‖ := fun k u z hz ↦ by
      have hw := (mem_boundedStringPairs_iff.mp (hMstar k)).isAdmissibleStringWeights
      simpa [hw.stringAvgProj_eq_self_of_mem_iInter hz] using
        hw.norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv u z
    have hfejer :=
      hSup.isSuperiorizedProcess.eventually_fejer_of_tendsto_notMem hphi_cont hCstar_sub hCstar_ne
        hr₀ hLbar hlip hnonexp hy_mem hy_lim hy_min
    exact Or.inr ⟨⟨hy_min, hfejer⟩, hy_min⟩

/-- Tail-sum corollary of `IsSuperiorizedDSAP.dichotomy` replacing the full inner
step-size sum `∑ n ∈ Finset.range (Nseq k), β k n` by the `n ≥ 1` tail sum
`∑ n ∈ Finset.Ico 1 (Nseq k), β k n`. -/
theorem IsSuperiorizedDSAP.dichotomy_tailSum {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ u : X, ‖x - u‖ < r₀ → |φ x - φ u| ≤ Lbar * ‖x - u‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧
      Xor (yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
        (yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
            ‖y (k + 1) - x‖ ^ 2 ≤
              ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.Ico 1 (Nseq k), β k n) := by
  obtain ⟨yStar, hy_mem, hy_lim, hxor⟩ :=
    hSup.dichotomy hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub hCstar_ne hr₀ hLbar hlip
      hΔ hMstar
  refine ⟨yStar, hy_mem, hy_lim, ?_⟩
  rcases hxor with ⟨hy_min, _⟩ | ⟨⟨hy_notMin, k₀, c₀, hc₀, hfejer⟩, _⟩
  · exact Or.inl ⟨hy_min, fun h2 ↦ h2.1 hy_min⟩
  · refine Or.inr ⟨⟨hy_notMin, k₀, c₀, hc₀, fun x hx k hk ↦ ?_⟩, hy_notMin⟩
    have hsub : Finset.Ico 1 (Nseq k) ⊆ Finset.range (Nseq k) := fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    have hsum_le :
        ∑ n ∈ Finset.Ico 1 (Nseq k), β k n ≤ ∑ n ∈ Finset.range (Nseq k), β k n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
        hSup.isSuperiorizedProcess.beta_nonneg (Finset.mem_range.mp hn)
    have hmul_le :
        c₀ * ∑ n ∈ Finset.Ico 1 (Nseq k), β k n ≤
          c₀ * ∑ n ∈ Finset.range (Nseq k), β k n :=
      mul_le_mul_of_nonneg_left hsum_le hc₀.1.le
    linarith [hfejer x hx k hk]

/-- **Eventual strict Fejér monotonicity of superiorized DSAP** over a finite nonempty index type
`ι`: if a superiorized DSAP trajectory `y` converges to `yStar` with
`yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ`, then eventually `‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2`
simultaneously for all `x ∈ Cstar`. -/
theorem IsSuperiorizedDSAP.strictFejerMonotone {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ u : X, ‖x - u‖ < r₀ → |φ x - φ u| ≤ Lbar * ‖x - u‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hy_notMin : yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ) :
    ∃ k₀ : ℕ, ∀ x ∈ Cstar, ∀ k ≥ k₀, ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2 := by
  obtain ⟨yStar', _, hy_lim', hxor⟩ :=
    hSup.dichotomy hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub hCstar_ne hr₀ hLbar hlip
      hΔ hMstar
  have heq : yStar = yStar' := tendsto_nhds_unique hy_lim hy_lim'
  subst heq
  rcases hxor with ⟨hy_min, _⟩ | ⟨⟨_, k₀, c₀, hc₀, hfejer⟩, _⟩
  · exact False.elim (hy_notMin hy_min)
  · refine ⟨k₀, fun x hx k hk ↦ ?_⟩
    have hpos : 0 < c₀ * ∑ n ∈ Finset.range (Nseq k), β k n :=
      mul_pos hc₀.1 (hSup.isSuperiorizedProcess.sum_beta_pos k)
    linarith [hfejer x hx k hk]

end GeneralFiniteIndex

section FinSpecialization

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {m : ℕ} [NeZero m]

/-- **Censor–Zaslavski dichotomy for superiorized DSAP over `Fin m`**: for a boundedly regular
family `Cfam : Fin m → Set X` of nonempty closed convex sets in a complete real inner product
space, continuous `φ : X → ℝ`, nonempty `Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ` around which
`φ` is locally `Lbar`-Lipschitz on balls of radius `r₀ ∈ Set.Ioc 0 1` (`1 ≤ Lbar`), and
`(Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar` (`0 < Δ`), every superiorized DSAP trajectory `y`
converges in norm to some `yStar ∈ ⋂ i, Cfam i` such that exclusively either
`yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ` or `yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ` with
eventual quantitative Fejér contraction
`‖y (k + 1) - x‖ ^ 2 ≤ ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n`. -/
theorem superiorizedDSAP_dichotomy {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    {φ : X → ℝ} (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧
      Xor (yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
        (yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
            ‖y (k + 1) - x‖ ^ 2 ≤
              ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n) :=
  hSup.dichotomy hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub hCstar_ne hr₀ hLbar hlip
    hΔ hMstar

/-- Tail-sum version of `superiorizedDSAP_dichotomy` with the `n ≥ 1` step-size sum
`∑ n ∈ Finset.Ico 1 (Nseq k), β k n`. -/
theorem superiorizedDSAP_dichotomy_tailSum {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    {φ : X → ℝ} (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧
      Xor (yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
        (yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
            ‖y (k + 1) - x‖ ^ 2 ≤
              ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.Ico 1 (Nseq k), β k n) :=
  hSup.dichotomy_tailSum hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub hCstar_ne hr₀ hLbar
    hlip hΔ hMstar

/-- **Strict Fejér monotonicity of superiorized DSAP over `Fin m`** when the limit `yStar` lies
outside `constrainedMinSet (⋂ i, Cfam i) φ`: there exists `k₀ : ℕ` such that
`‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2` for every `x ∈ Cstar` and every `k ≥ k₀`. -/
theorem superiorizedDSAP_strictFejerMonotone {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    {φ : X → ℝ} (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hy_notMin : yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ) :
    ∃ k₀ : ℕ, ∀ x ∈ Cstar, ∀ k ≥ k₀, ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2 :=
  hSup.strictFejerMonotone hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub hCstar_ne hr₀ hLbar
    hlip hΔ hMstar hy_lim hy_notMin

/-- **Constructive existence and convergence-versus-Fejér dichotomy for superiorized DSAP**: for
any continuous convex objective `φ : X → ℝ` on a complete real inner product space, admissible
inner-loop counts `Nseq` and summable step sizes `β`, and initial point `y₀ : X`, there exists a
superiorized DSAP trajectory starting at `y₀` that converges in norm to `yStar ∈ ⋂ i, Cfam i` and
satisfies the Censor–Zaslavski dichotomy. -/
theorem exists_superiorizedDSAP_and_dichotomy {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    {φ : X → ℝ} (hphi_conv : ConvexOn ℝ Set.univ φ) (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {N : ℕ} {Nseq : ℕ → ℕ} (hN : ∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ N)
    {β : ℕ → ℕ → ℝ} (hβ : ∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1)
    (hsum : Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n)) (y₀ : X) :
    ∃ yInner s v y, y 0 = y₀ ∧
      IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y ∧
      ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧
        Xor (yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
          (yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
            ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n) := by
  obtain ⟨yInner, s, v, y, hy₀, hSup⟩ :=
    exists_isSuperiorizedDSAP hphi_conv hphi_cont Cfam Ω w hN hβ hsum y₀
  exact ⟨yInner, s, v, y, hy₀, hSup,
    superiorizedDSAP_dichotomy hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub hCstar_ne hr₀
      hLbar hlip hΔ hMstar hSup⟩

end FinSpecialization

/-- **Finite-dimensional superiorized DSAP dichotomy over `Fin m`**: in a finite-dimensional real
inner product space, bounded regularity holds automatically for closed convex sets with nonempty
intersection, yielding strong convergence and the Censor–Zaslavski dichotomy without assuming
bounded regularity separately. -/
theorem superiorizedDSAP_dichotomy_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {φ : X → ℝ} (hphi_cont : Continuous φ)
    {Cstar : Set X} (hCstar_sub : Cstar ⊆ constrainedMinSet (⋂ i, Cfam i) φ)
    (hCstar_ne : Cstar.Nonempty)
    {r₀ Lbar : ℝ} (hr₀ : r₀ ∈ Set.Ioc 0 1) (hLbar : 1 ≤ Lbar)
    (hlip : ∀ x ∈ Cstar, ∀ y : X, ‖x - y‖ < r₀ → |φ x - φ y| ≤ Lbar * ‖x - y‖)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧
      Xor (yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
        (yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Cstar, ∀ k ≥ k₀,
            ‖y (k + 1) - x‖ ^ 2 ≤
              ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (Nseq k), β k n) := by
  have hInter : (⋂ i, Cfam i).Nonempty :=
    hCstar_ne.mono (hCstar_sub.trans (constrainedMinSet_subset _ _))
  exact superiorizedDSAP_dichotomy (fun i ↦ hInter.mono (Set.iInter_subset Cfam i)) hC_closed
    hC_conv (isBoundedlyRegularFamily_finiteDimensional hC_closed hInter) hphi_cont hCstar_sub
    hCstar_ne hr₀ hLbar hlip hΔ hMstar hSup

/-- **Intended-domain `Fin 2` witness for both alternatives of the superiorized DSAP dichotomy and
`N_k = 1` tail-sum vanishing**: over two distinct closed intervals `Cfam 0 = [0, 10]` and
`Cfam 1 = [0, 20]` in `ℝ` with `φ(t) = t ^ 2`, `Cstar = {0}`, `N = 1`, `Nseq k = 1`, and
`β k n = 2 ^ (-(k + 1))`, every standing and local hypothesis of
`exists_superiorizedDSAP_and_dichotomy` holds; starting from `y₀ = 0` realizes the
optimal-limit alternative `yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ`, whereas starting from
`y₀ = 10` realizes the strict Fejér-monotone non-optimal alternative
`yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ` while `c₀ * ∑ n ∈ Finset.Ico 1 (Nseq k), β k n = 0` for
all `k` and `c₀`. -/
theorem exists_finTwo_superiorizedDSAP_dichotomy_witnesses :
    ∃ (Cfam : Fin 2 → Set ℝ) (φ : ℝ → ℝ) (Ω : ℕ → Finset (List (Fin 2)))
      (w : ℕ → List (Fin 2) → ℝ) (Nseq : ℕ → ℕ) (β : ℕ → ℕ → ℝ),
      Cfam 0 ≠ Cfam 1 ∧
      (∀ i, (Cfam i).Nonempty ∧ IsClosed (Cfam i) ∧ Convex ℝ (Cfam i)) ∧
      IsBoundedlyRegularFamily Cfam ∧
      ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧
      ({0} : Set ℝ) ⊆ constrainedMinSet (⋂ i, Cfam i) φ ∧
      (∀ x ∈ ({0} : Set ℝ), ∀ y : ℝ, ‖x - y‖ < 1 → |φ x - φ y| ≤ 1 * ‖x - y‖) ∧
      (∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin 2) (1 / 4) 2) ∧
      (∃ yInner₁ s₁ v₁ y₁ yStar₁, y₁ 0 = 0 ∧
        IsSuperiorizedDSAP φ Cfam Ω w 1 Nseq β yInner₁ s₁ v₁ y₁ ∧
        Filter.Tendsto y₁ Filter.atTop (nhds yStar₁) ∧
        yStar₁ ∈ constrainedMinSet (⋂ i, Cfam i) φ) ∧
      (∃ yInner₂ s₂ v₂ y₂ yStar₂, y₂ 0 = 10 ∧
        IsSuperiorizedDSAP φ Cfam Ω w 1 Nseq β yInner₂ s₂ v₂ y₂ ∧
        Filter.Tendsto y₂ Filter.atTop (nhds yStar₂) ∧
        yStar₂ ∈ ⋂ i, Cfam i ∧
        yStar₂ ∉ constrainedMinSet (⋂ i, Cfam i) φ ∧
        (∃ k₀ : ℕ, ∀ k ≥ k₀, ‖y₂ (k + 1) - 0‖ ^ 2 < ‖y₂ k - 0‖ ^ 2) ∧
        ∀ (k : ℕ) (c₀ : ℝ), c₀ * ∑ n ∈ Finset.Ico 1 (Nseq k), β k n = 0) := by
  let Cfam : Fin 2 → Set ℝ := fun i ↦ Set.Icc (0 : ℝ) (10 * ((i : ℝ) + 1))
  let φ : ℝ → ℝ := fun t ↦ t ^ 2
  let Ω : ℕ → Finset (List (Fin 2)) := fun _ ↦ parallelStringSet (Fin 2)
  let w : ℕ → List (Fin 2) → ℝ := fun _ ↦ uniformStringWeight (parallelStringSet (Fin 2))
  let Nseq : ℕ → ℕ := fun _ ↦ 1
  let β : ℕ → ℕ → ℝ := fun k _ ↦ (2⁻¹ : ℝ) ^ (k + 1)
  have h0_mem : (0 : ℝ) ∈ ⋂ i, Cfam i :=
    Set.mem_iInter.mpr fun i ↦ ⟨le_rfl, by positivity⟩
  have h10_mem : (10 : ℝ) ∈ ⋂ i, Cfam i :=
    Set.mem_iInter.mpr fun i ↦ ⟨by norm_num, by
      have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i
      change (10 : ℝ) ≤ 10 * ((i : ℝ) + 1); linarith⟩
  have hC_ne : ∀ i, (Cfam i).Nonempty := fun i ↦ ⟨0, Set.mem_iInter.mp h0_mem i⟩
  have hC_closed : ∀ i, IsClosed (Cfam i) := fun _ ↦ isClosed_Icc
  have hC_conv : ∀ i, Convex ℝ (Cfam i) := fun _ ↦ convex_Icc _ _
  have hReg : IsBoundedlyRegularFamily Cfam :=
    isBoundedlyRegularFamily_finiteDimensional hC_closed ⟨0, h0_mem⟩
  have hphi_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2
    have hb_eq : b = 1 - a := by linarith
    have hdiff : a * x ^ 2 + (1 - a) * y ^ 2 - (a * x + (1 - a) * y) ^ 2 =
        a * (1 - a) * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ a * (1 - a) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha (hb_eq ▸ hb)) (sq_nonneg (x - y))
    rw [hb_eq]
    linarith
  have hphi_cont : Continuous φ := continuous_pow 2
  have h0_min : (0 : ℝ) ∈ constrainedMinSet (⋂ i, Cfam i) φ :=
    mem_constrainedMinSet_iff.mpr ⟨h0_mem, fun y _ ↦ by
      change (0 : ℝ) ^ 2 ≤ y ^ 2; nlinarith [sq_nonneg y]⟩
  have hCstar_sub : ({0} : Set ℝ) ⊆ constrainedMinSet (⋂ i, Cfam i) φ :=
    Set.singleton_subset_iff.mpr h0_min
  have hlip : ∀ x ∈ ({0} : Set ℝ), ∀ y : ℝ, ‖x - y‖ < 1 → |φ x - φ y| ≤ 1 * ‖x - y‖ := by
    intro x hx y hy
    rw [Set.mem_singleton_iff] at hx; subst hx
    simp only [φ, Real.norm_eq_abs, zero_sub, abs_neg, one_mul] at hy ⊢
    rw [zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg y), ← sq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg y) hy.le
  have hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin 2) (1 / 4) 2 := fun _ ↦
    parallelStringSet_fin_mem_boundedStringPairs (by norm_num) (by decide)
  have hN : ∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ 1 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hβ : ∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1 := fun k _ _ ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hsum : Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n) := by
    have heq : (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n) =
        fun k ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ k := by
      ext k; simp [Nseq, β, pow_succ']
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hne01 : Cfam 0 ≠ Cfam 1 := by
    intro heq
    have h15 : (15 : ℝ) ∈ Cfam 1 := by simp [Cfam]; norm_num
    rw [← heq] at h15
    simp [Cfam] at h15
    linarith
  -- Trajectory 1: stationary optimal trajectory starting at `y₀ = 0` (`0 ∈ hilbertSubdiff φ 0`).
  have h0_subdiff : (0 : ℝ) ∈ hilbertSubdiff φ 0 :=
    mem_hilbertSubdiff_iff.mpr fun y ↦ by simp [φ, sq_nonneg y]
  have hy₁_sup : IsSuperiorizedDSAP φ Cfam Ω w 1 Nseq β
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) := by
    refine isSuperiorizedDSAP_iff.mpr <| isSuperiorizedProcess_iff.mpr
      ⟨hN, hβ, hsum, fun _ ↦ rfl, fun _ _ _ ↦ h0_subdiff,
        fun _ _ _ ↦ (subgradDirection_of_zero_mem h0_subdiff 0).symm,
        fun _ _ _ ↦ by simp, fun k ↦ ?_⟩
    exact ((mem_boundedStringPairs_iff.mp (hMstar k)).isAdmissibleStringWeights
      |>.stringAvgProj_eq_self_of_mem_iInter h0_mem).symm
  -- Trajectory 2: trajectory starting at `y₀ = 10`, staying in `[9, 11]` hence away from `{0}`.
  obtain ⟨yInner₂, s₂, v₂, y₂, hy₂₀, hSup₂, yStar₂, hyStar₂_mem, hy₂_lim, _⟩ :=
    exists_superiorizedDSAP_and_dichotomy hC_ne hC_closed hC_conv hReg hphi_conv hphi_cont
      hCstar_sub (Set.singleton_nonempty 0) ⟨zero_lt_one, le_rfl⟩ le_rfl hlip (by norm_num)
      hMstar hN hβ hsum 10
  have hy₂_dist : ∀ k, ‖y₂ k - 10‖ ≤ 1 - (2⁻¹ : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [hy₂₀]
    | succ k ih =>
      have hw_adm := (mem_boundedStringPairs_iff.mp (hMstar k)).isAdmissibleStringWeights
      have hout : ‖y₂ (k + 1) - 10‖ ≤ ‖yInner₂ k 1 - 10‖ := by
        rw [hSup₂.outer_succ k, show Nseq k = 1 from rfl]
        simpa [hw_adm.stringAvgProj_eq_self_of_mem_iInter h10_mem] using
          hw_adm.norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv (yInner₂ k 1) 10
      have hstep : ‖yInner₂ k 1 - y₂ k‖ ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
        simpa [Nseq, β] using hSup₂.isSuperiorizedProcess.norm_yInner_sub_le (k := k) (n := 1)
          le_rfl
      have htri : ‖yInner₂ k 1 - 10‖ ≤ ‖yInner₂ k 1 - y₂ k‖ + ‖y₂ k - 10‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hgeom : (2⁻¹ : ℝ) ^ (k + 1) + (1 - (2⁻¹ : ℝ) ^ k) = 1 - (2⁻¹ : ℝ) ^ (k + 1) := by
        ring
      linarith
  have hy₂_le_one : ∀ k, ‖y₂ k - 10‖ ≤ 1 := fun k ↦
    (hy₂_dist k).trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k])
  have hyStar₂_le_one : ‖yStar₂ - 10‖ ≤ 1 :=
    le_of_tendsto (((continuous_id.sub continuous_const).norm.tendsto yStar₂).comp hy₂_lim)
      (Eventually.of_forall hy₂_le_one)
  have hyStar₂_notMin : yStar₂ ∉ constrainedMinSet (⋂ i, Cfam i) φ := by
    intro hmem
    have hle : yStar₂ ^ 2 ≤ 0 := by
      simpa [φ] using (mem_constrainedMinSet_iff.mp hmem).2 0 h0_mem
    have hy0 : yStar₂ = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    rw [hy0] at hyStar₂_le_one
    norm_num at hyStar₂_le_one
  obtain ⟨k₀, hk₀⟩ :=
    superiorizedDSAP_strictFejerMonotone hC_ne hC_closed hC_conv hReg hphi_cont hCstar_sub
      (Set.singleton_nonempty 0) ⟨zero_lt_one, le_rfl⟩ le_rfl hlip (by norm_num) hMstar hSup₂
      hy₂_lim hyStar₂_notMin
  exact ⟨Cfam, φ, Ω, w, Nseq, β, hne01, fun i ↦ ⟨hC_ne i, hC_closed i, hC_conv i⟩, hReg,
    hphi_conv, hphi_cont, hCstar_sub, hlip, hMstar,
    ⟨_, _, _, _, 0, rfl, hy₁_sup, tendsto_const_nhds, h0_min⟩,
    ⟨yInner₂, s₂, v₂, y₂, yStar₂, hy₂₀, hSup₂, hy₂_lim, hyStar₂_mem, hyStar₂_notMin,
      ⟨k₀, fun k hk ↦ hk₀ 0 (Set.mem_singleton 0) k hk⟩,
      fun k c₀ ↦ by simp [Nseq]⟩⟩

end SuperiorizedDSAPDichotomy

end Papers.arxiv_2502_03867
