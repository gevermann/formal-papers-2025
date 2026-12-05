module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_04898.DynamicalSystem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adversarial Training with GANs and Variational Norm Representation

Formalization of Appendix A.3 (`\label{sec:GanTrain}`,
`Content/Appendix/A_3.tex`, lines 1–30) of Ross et al.,
*When do World Models Successfully Learn Dynamical Systems?* (`arXiv:2507.04898`).

## Main declarations

- **Dual norm (`A_3.tex` line 2)**: `Papers.arxiv_2507_04898.unitDirection`,
  `Papers.arxiv_2507_04898.stdUnitVec`, `Papers.arxiv_2507_04898.norm_eq_iSup_sphere`,
  `Papers.arxiv_2507_04898.norm_sub_eq_iSup_sphere`.
- **Adversarial $L^1$ risk & variational form (`A_3.tex` lines 7–15)**:
  `Papers.arxiv_2507_04898.advTimeGrid`, `Papers.arxiv_2507_04898.advRiskG`,
  `Papers.arxiv_2507_04898.advVariationalObj`,
  `Papers.arxiv_2507_04898.adversarialMaximizer`,
  `Papers.arxiv_2507_04898.advVariationalObj_le_advRiskG`,
  `Papers.arxiv_2507_04898.advVariationalObj_adversarialMaximizer_eq`,
  `Papers.arxiv_2507_04898.exists_continuous_autoregressive_agreeing`,
  `Papers.arxiv_2507_04898.advRiskG_eq_iSup_advVariationalObj`,
  `Papers.arxiv_2507_04898.advVariationalObj_eq_sub_inner`.
- **Empirical min-max (`A_3.tex` lines 17–27)**:
  `Papers.arxiv_2507_04898.empAdvVariationalObj`,
  `Papers.arxiv_2507_04898.integral_empAdvVariationalObj_eq`,
  `Papers.arxiv_2507_04898.isMinOn_empAdvVariationalObj_iff`.
- **Non-observability sharpness witness (`A_3.tex` line 13)**:
  `Papers.arxiv_2507_04898.nonobsDomain`, `Papers.arxiv_2507_04898.nonobsField`,
  `Papers.arxiv_2507_04898.nonobsOutput`, `Papers.arxiv_2507_04898.nonobsMeasure`,
  `Papers.arxiv_2507_04898.nonobsPredictor`,
  `Papers.arxiv_2507_04898.not_exists_autoregressive_nonobs`,
  `Papers.arxiv_2507_04898.advVariationalObj_nonobs_eq_zero`,
  `Papers.arxiv_2507_04898.iSup_advVariationalObj_nonobs_lt_advRiskG`.

## Source correspondence & errata

* Corresponds to `Content/Appendix/A_3.tex` (`\label{sec:GanTrain}`, lines 1–30) in
  `arXiv:2507.04898`.
* Statement notes in `A_3.tex` (`arXiv:2507.04898`):
  1. Line 10 writes $\sup_{v_g : \mathcal{Y}^{\times k} \to \mathbb{R}^m}$ without repeating
     $\|v_g(\cdot)\| = 1$ (from lines 9 and 13); without a norm bound the supremum is unbounded
     above whenever risk is positive
     (`Papers.arxiv_2507_04898.advVariationalObj_unbounded_of_no_norm_bound`).
  2. Lines 19–20 write the sum over $\Gamma_T \setminus (\Gamma_{k\Delta} \cup \{T\})$ (cardinality
     $T/\Delta - k - 1$) with prefactor $1/(N(T/\Delta - k))$ (matching $\Gamma_T \setminus
     (\Gamma_{\Delta(k-1)} \cup \{T\})$ of cardinality $T/\Delta - k$,
     `Papers.arxiv_2507_04898.card_advTimeGrid_eq`), and omit $(j)$ on $x_0$ in the second dot
     product on line 20. Using $\Gamma_T \setminus (\Gamma_{\Delta(k-1)} \cup \{T\})$ and
     $x_0^{(j)}$ gives unbiasedness `Papers.arxiv_2507_04898.integral_empAdvVariationalObj_eq`.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2507_04898

/-! ### 1. Cauchy–Schwarz dual norm representation (`A_3.tex` line 2) -/

section DualNorm

/-- Explicit unit-direction selector `‖u‖⁻¹ • u` for `u ≠ 0` and fallback `e₀` at `u = 0`. -/
noncomputable def unitDirection {m : ℕ} (u e₀ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  exact if u = 0 then e₀ else ‖u‖⁻¹ • u
theorem unitDirection_def {m : ℕ} (u e₀ : EuclideanSpace ℝ (Fin m)) :
    unitDirection u e₀ = by
      classical
      exact if u = 0 then e₀ else ‖u‖⁻¹ • u := rfl
@[simp] theorem unitDirection_zero {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m)) :
    unitDirection 0 e₀ = e₀ := by
  rw [unitDirection_def, ite_eq_left_iff]; intro h; exact False.elim (h rfl)
theorem unitDirection_of_ne_zero {m : ℕ} {u : EuclideanSpace ℝ (Fin m)}
    (e₀ : EuclideanSpace ℝ (Fin m)) (hu : u ≠ 0) : unitDirection u e₀ = ‖u‖⁻¹ • u := by
  rw [unitDirection_def, ite_eq_right_iff]; intro h; exact False.elim (hu h)

/-- `unitDirection u e₀` has unit norm whenever `‖e₀‖ = 1`. -/
theorem norm_unitDirection {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) {e₀ : EuclideanSpace ℝ (Fin m)}
    (he₀ : ‖e₀‖ = 1) : ‖unitDirection u e₀‖ = 1 := by
  by_cases hu : u = 0
  · subst hu; simp [he₀]
  · rw [unitDirection_of_ne_zero e₀ hu, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- `unitDirection u e₀` attains the Cauchy–Schwarz upper bound `‖u‖` against `u`. -/
@[simp] theorem inner_unitDirection_self {m : ℕ} (u e₀ : EuclideanSpace ℝ (Fin m)) :
    ⟪unitDirection u e₀, u⟫_ℝ = ‖u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [unitDirection_of_ne_zero e₀ hu, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]

/-- Measurability of `u ↦ unitDirection u e₀` on `EuclideanSpace ℝ (Fin m)`. -/
theorem measurable_unitDirection {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun u : EuclideanSpace ℝ (Fin m) ↦ unitDirection u e₀) := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin m) ↦ unitDirection u e₀) =
      (fun u ↦ if u ∈ ({0} : Set (EuclideanSpace ℝ (Fin m))) then e₀ else ‖u‖⁻¹ • u) := by
    funext u; by_cases hu : u = 0
    · subst hu; simp
    · rw [unitDirection_of_ne_zero e₀ hu]
      exact (ite_eq_right_iff.mpr fun hmem ↦ False.elim (hu (by simpa using hmem))).symm
  rw [hfun]; exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_norm.inv.smul measurable_id)

/-- Canonical first standard basis unit vector in `EuclideanSpace ℝ (Fin m)` when `1 ≤ m`. -/
noncomputable def stdUnitVec (m : ℕ) (hm : 1 ≤ m) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
theorem stdUnitVec_def (m : ℕ) (hm : 1 ≤ m) :
    stdUnitVec m hm = EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) := rfl
@[simp] theorem norm_stdUnitVec (m : ℕ) (hm : 1 ≤ m) : ‖stdUnitVec m hm‖ = 1 := by
  rw [stdUnitVec_def, EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- Dual norm representation on `EuclideanSpace ℝ (Fin m)` for `1 ≤ m`. -/
theorem norm_eq_iSup_sphere {m : ℕ} (hm : 1 ≤ m) (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ = ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ⟪v.1, u⟫_ℝ := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ⟨⟨stdUnitVec m hm, mem_sphere_zero_iff_norm.mpr (norm_stdUnitVec m hm)⟩⟩
  have hle : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ⟪v.1, u⟫_ℝ ≤ ‖u‖ := fun v ↦ by
    simpa [mem_sphere_zero_iff_norm.mp v.2] using real_inner_le_norm v.1 u
  have hbdd : BddAbove (Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      ⟪v.1, u⟫_ℝ) := ⟨‖u‖, by rintro _ ⟨v, rfl⟩; exact hle v⟩
  refine le_antisymm ?_ (ciSup_le hle)
  let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := ⟨unitDirection u (stdUnitVec m hm),
    mem_sphere_zero_iff_norm.mpr (norm_unitDirection u (norm_stdUnitVec m hm))⟩
  calc ‖u‖ = ⟪v₀.1, u⟫_ℝ := (inner_unitDirection_self u (stdUnitVec m hm)).symm
    _ ≤ _ := le_ciSup hbdd v₀

/-- **Cauchy–Schwarz dual representation of `‖a - b‖` (`A_3.tex` line 2)**:
for `1 ≤ m` and any `a, b : EuclideanSpace ℝ (Fin m)`,
`‖a - b‖ = ⨆ v : Metric.sphere 0 1, ⟪v.1, a - b⟫_ℝ`. -/
theorem norm_sub_eq_iSup_sphere {m : ℕ} (hm : 1 ≤ m) (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a - b‖ = ⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ⟪v.1, a - b⟫_ℝ :=
  norm_eq_iSup_sphere hm (a - b)

end DualNorm

/-! ### 2. Adversarial $L^1$ risk, variational formulation, and pointwise maximizer -/

section TimeGrid

/-- Time index set `Γ_T \ (Γ_{Δ(k - 1)} ∪ {T})` for `T = M * Δ` (`A_3.tex` line 8). -/
def advTimeGrid (k M : ℕ) (Δ : ℝ) : Set ℝ := observabilityGrid Δ ((M : ℝ) * Δ) \
    (observabilityGrid Δ (((k : ℝ) - 1) * Δ) ∪ {(M : ℝ) * Δ})

theorem advTimeGrid_def (k M : ℕ) (Δ : ℝ) : advTimeGrid k M Δ = observabilityGrid Δ ((M : ℝ) * Δ) \
    (observabilityGrid Δ (((k : ℝ) - 1) * Δ) ∪ {(M : ℝ) * Δ}) := rfl

@[simp] theorem mem_advTimeGrid_iff {k M : ℕ} {Δ t : ℝ} : t ∈ advTimeGrid k M Δ ↔
    t ∈ observabilityGrid Δ ((M : ℝ) * Δ) ∧
      t ∉ observabilityGrid Δ (((k : ℝ) - 1) * Δ) ∧ t ≠ (M : ℝ) * Δ := by
  simp only [advTimeGrid_def, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or]

theorem advTimeGrid_eq_image {k : ℕ} (hk : 1 ≤ k) (M : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    advTimeGrid k M Δ = ↑((Finset.Ico k M).image fun j : ℕ ↦ (j : ℝ) * Δ) := by
  ext t; rw [mem_advTimeGrid_iff, mem_observabilityGrid_mul_iff hΔ M,
    mem_observabilityGrid_pred_mul_iff hk hΔ, Finset.coe_image, Set.mem_image]
  constructor
  · rintro ⟨⟨j, hjM, rfl⟩, hnotk, hneM⟩
    have hkj : k ≤ j := by by_contra hlt; exact hnotk ⟨⟨j, by omega⟩, rfl⟩
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr
      ⟨hkj, lt_of_le_of_ne hjM fun heq ↦ hneM (by rw [heq])⟩), rfl⟩
  · rintro ⟨j, hj, rfl⟩; rw [Finset.mem_coe, Finset.mem_Ico] at hj
    refine ⟨⟨j, hj.2.le, rfl⟩, ?_, ?_⟩
    · rintro ⟨j', hj'⟩; have := Nat.cast_injective (mul_right_cancel₀ hΔ.ne' hj'); omega
    · intro heq; have := Nat.cast_injective (mul_right_cancel₀ hΔ.ne' heq); omega

theorem finite_advTimeGrid (k M : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : (advTimeGrid k M Δ).Finite := by
  refine ((Finset.range (M + 1)).image fun j : ℕ ↦ (j : ℝ) * Δ).finite_toSet.subset ?_
  intro t ht; rw [mem_advTimeGrid_iff, mem_observabilityGrid_mul_iff hΔ M] at ht
  rcases ht.1 with ⟨j, hjM, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))

theorem nonempty_advTimeGrid {k M : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M) {Δ : ℝ} (hΔ : 0 < Δ) :
    (advTimeGrid k M Δ).Nonempty := by
  rw [advTimeGrid_eq_image hk M hΔ]; exact ⟨(k : ℝ) * Δ, Finset.mem_coe.mpr
    (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))⟩

private lemma card_image_Ico_mul (k M : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ((Finset.Ico k M).image fun j : ℕ ↦ (j : ℝ) * Δ).card = M - k := by
  rw [Finset.card_image_of_injective _ fun a b hab ↦
    Nat.cast_injective (mul_right_cancel₀ hΔ.ne' hab), Nat.card_Ico]

/-- Cardinality of `advTimeGrid k M Δ` is `M - k = T / Δ - k`, matching `A_3.tex` line 19. -/
theorem card_advTimeGrid_eq {k : ℕ} (hk : 1 ≤ k) (M : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (advTimeGrid k M Δ).ncard = M - k := by
  rw [advTimeGrid_eq_image hk M hΔ, Set.ncard_coe_finset, card_image_Ico_mul k M hΔ]

/-- Cast cardinality of `advTimeGrid k M Δ` equals `T / Δ - k` when `T = M * Δ` (`A_3.tex` 19). -/
theorem ncard_advTimeGrid_cast_eq_div_sub {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) {Δ T : ℝ}
    (hΔ : 0 < Δ) (hT : T = (M : ℝ) * Δ) :
    ((advTimeGrid k M Δ).ncard : ℝ) = T / Δ - (k : ℝ) := by
  rw [card_advTimeGrid_eq hk M hΔ, Nat.cast_sub hkM, hT, mul_div_cancel_right₀ _ hΔ.ne']

/-- Uniform probability measure on `advTimeGrid k M Δ` when `1 ≤ k`, `0 < Δ`, `k + 1 ≤ M`. -/
theorem isProbabilityMeasure_uniformOn_advTimeGrid {k M : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M)
    {Δ : ℝ} (hΔ : 0 < Δ) : IsProbabilityMeasure (uniformOn (advTimeGrid k M Δ)) :=
  isProbabilityMeasure_uniformOn (finite_advTimeGrid k M hΔ) (nonempty_advTimeGrid hk hkM hΔ)

/-- Expectation against `uniformOn (advTimeGrid k M Δ)` equals the average over
`Finset.Ico k M`. -/
theorem integral_uniformOn_advTimeGrid {k M : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M)
    {Δ : ℝ} (hΔ : 0 < Δ) (F : ℝ → ℝ) :
    ∫ t, F t ∂uniformOn (advTimeGrid k M Δ) =
      ((M - k : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k M, F ((j : ℝ) * Δ) := by
  let S : Finset ℝ := (Finset.Ico k M).image fun j : ℕ ↦ (j : ℝ) * Δ
  have hgrid : advTimeGrid k M Δ = (S : Set ℝ) := advTimeGrid_eq_image hk M hΔ
  have : IsProbabilityMeasure (uniformOn (S : Set ℝ)) := by
    rw [← hgrid]; exact isProbabilityMeasure_uniformOn_advTimeGrid hk hkM hΔ
  have hcompl : uniformOn (S : Set ℝ) (S : Set ℝ)ᶜ = 0 :=
    (prob_compl_eq_zero_iff S.measurableSet).mpr
      (uniformOn_self S.finite_toSet (by rw [← hgrid]; exact nonempty_advTimeGrid hk hkM hΔ))
  have hset := setIntegral_finset S (IntegrableOn.finset (s := S) (f := F)
    (μ := uniformOn (S : Set ℝ)))
  rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)] at hset; rw [hgrid, hset]
  have hterm : ∀ t ∈ S, (uniformOn (S : Set ℝ)).real {t} • F t = ((M - k : ℕ) : ℝ)⁻¹ * F t :=
    fun t ht ↦ by rw [smul_eq_mul, measureReal_def, ← Finset.coe_singleton t,
      uniformOn_apply_finset (s := S) (t := {t}),
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr ht), Finset.card_singleton,
      Nat.cast_one, card_image_Ico_mul k M hΔ, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_natCast, one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_image]
  intro a _ b _ hab; exact Nat.cast_injective (mul_right_cancel₀ hΔ.ne' hab)

end TimeGrid

section AdversarialDefs
variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (μ : Measure (EuclideanSpace ℝ (Fin n))) (k M : ℕ) (Δ : ℝ)

/-- Modified adversarial $L^1$ autoregressive risk `\mathcal{L}^v_{g, T}(\eta_g)` (`A_3.tex` 8). -/
noncomputable def advRiskG (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    ℝ := ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
  ‖η_g (measurementSeq f hf h k Δ p.2 p.1) - tokenizedOutput f hf h (p.2 + Δ) p.1‖
  ∂(μ.prod (uniformOn (advTimeGrid k M Δ)))

theorem advRiskG_def (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    advRiskG f hf h μ k M Δ η_g = ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      ‖η_g (measurementSeq f hf h k Δ p.2 p.1) - tokenizedOutput f hf h (p.2 + Δ) p.1‖
      ∂(μ.prod (uniformOn (advTimeGrid k M Δ))) := rfl
theorem advRiskG_nonneg (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ advRiskG f hf h μ k M Δ η_g := integral_nonneg fun _ ↦ norm_nonneg _

/-- Variational adversarial inner-product objective (`A_3.tex` lines 10 & 15). -/
noncomputable def advVariationalObj
    (η_g v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, ⟪v_g (measurementSeq f hf h k Δ p.2 p.1),
      η_g (measurementSeq f hf h k Δ p.2 p.1) - tokenizedOutput f hf h (p.2 + Δ) p.1⟫_ℝ
    ∂(μ.prod (uniformOn (advTimeGrid k M Δ)))
theorem advVariationalObj_def
    (η_g v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    advVariationalObj f hf h μ k M Δ η_g v_g = ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      ⟪v_g (measurementSeq f hf h k Δ p.2 p.1),
        η_g (measurementSeq f hf h k Δ p.2 p.1) - tokenizedOutput f hf h (p.2 + Δ) p.1⟫_ℝ
      ∂(μ.prod (uniformOn (advTimeGrid k M Δ))) := rfl

/-- Pointwise dual-norm integral identity (`A_3.tex` line 9). -/
theorem advRiskG_eq_integral_iSup_sphere (hm : 1 ≤ m)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    advRiskG f hf h μ k M Δ η_g = ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      (⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ⟪v.1,
        η_g (measurementSeq f hf h k Δ p.2 p.1) - tokenizedOutput f hf h (p.2 + Δ) p.1⟫_ℝ)
      ∂(μ.prod (uniformOn (advTimeGrid k M Δ))) := by
  rw [advRiskG_def]; congr 1; funext p; exact norm_sub_eq_iSup_sphere hm _ _

/-- Explicit pointwise unit-norm critic maximizer `v_g(z) = norm(η_g(z) - g(z))`
(`A_3.tex` line 13). -/
noncomputable def adversarialMaximizer {k m : ℕ}
    (η_g g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (e₀ : EuclideanSpace ℝ (Fin m)) (z : Fin k → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := unitDirection (η_g z - g z) e₀
theorem adversarialMaximizer_def {k m : ℕ}
    (η_g g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (e₀ : EuclideanSpace ℝ (Fin m)) :
    adversarialMaximizer η_g g e₀ = fun z ↦ unitDirection (η_g z - g z) e₀ := rfl
@[simp] theorem adversarialMaximizer_apply {k m : ℕ}
    (η_g g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (e₀ : EuclideanSpace ℝ (Fin m)) (z : Fin k → EuclideanSpace ℝ (Fin m)) :
    adversarialMaximizer η_g g e₀ z = unitDirection (η_g z - g z) e₀ := rfl
theorem norm_adversarialMaximizer {k m : ℕ}
    (η_g g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    {e₀ : EuclideanSpace ℝ (Fin m)} (he₀ : ‖e₀‖ = 1) (z : Fin k → EuclideanSpace ℝ (Fin m)) :
    ‖adversarialMaximizer η_g g e₀ z‖ = 1 := norm_unitDirection (η_g z - g z) he₀
theorem measurable_adversarialMaximizer {k m : ℕ}
    {η_g g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hη : Measurable η_g) (hg : Measurable g) (e₀ : EuclideanSpace ℝ (Fin m)) :
    Measurable (adversarialMaximizer η_g g e₀) := (measurable_unitDirection e₀).comp (hη.sub hg)

end AdversarialDefs

section AdversarialTheory

variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} [hX : IsCompactSmoothDomain X ν]
  {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith L f)
  (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ContinuousOn h X)
  {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)

include hX hf htan hh in
private lemma continuousOn_tokenizedOutput_prod
    (s : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (hs : Continuous s) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ tokenizedOutput f hf h (s p) p.1)
      (X ×ˢ Set.univ) :=
  hh.comp ((continuous_flow f hf).comp (hs.prodMk continuous_fst)).continuousOn fun p hp ↦
    flow_mem_of_tangential hf htan hp.1 (s p)

include hX hf htan hh in
private lemma continuousOn_measurementSeq_prod (k : ℕ) (Δ : ℝ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ measurementSeq f hf h k Δ p.2 p.1)
      (X ×ˢ Set.univ) :=
  continuousOn_pi.mpr fun j ↦ continuousOn_tokenizedOutput_prod hf htan hh
    (fun p ↦ p.2 - (((k : ℝ) - 1 - (j.1 : ℝ)) * Δ)) (continuous_snd.sub continuous_const)

include hX hf htan hh in
private lemma continuousOn_advDiff_prod (k : ℕ) (Δ : ℝ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        η_g (measurementSeq f hf h k Δ p.2 p.1) - tokenizedOutput f hf h (p.2 + Δ) p.1)
      (X ×ˢ Set.univ) :=
  (hη.continuousOn.comp (continuousOn_measurementSeq_prod hf htan hh k Δ)
    (Set.mapsTo_univ _ _)).sub (continuousOn_tokenizedOutput_prod hf htan hh (fun p ↦ p.2 + Δ)
      (continuous_snd.add continuous_const))

private lemma prod_measure_compl_eq_zero' {S : Finset ℝ} {νm : Measure ℝ}
    [IsProbabilityMeasure νm] (hνS : νm (S : Set ℝ) = 1)
    (hXm : MeasurableSet X) (hμX' : μ X = 1) : (μ.prod νm) (X ×ˢ (S : Set ℝ))ᶜ = 0 := by
  have hcompl : (X ×ˢ (S : Set ℝ))ᶜ = (Xᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (S : Set ℝ)ᶜ) := by
    ext ⟨x, t⟩; simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ,
      and_true, true_and]; tauto
  rw [hcompl]; exact measure_union_null
    (by rw [Measure.prod_prod, (prob_compl_eq_zero_iff hXm).mpr hμX', zero_mul])
    (by rw [Measure.prod_prod, (prob_compl_eq_zero_iff S.measurableSet).mpr hνS, mul_zero])

omit hX in
private lemma exists_advGrid_finset_restrict (hXc : IsCompact X) (hμX' : μ X = 1) (k M : ℕ)
    (Δ : ℝ) (hfin : (advTimeGrid k M Δ).Finite) (hne : (advTimeGrid k M Δ).Nonempty) :
    (μ.prod (uniformOn (advTimeGrid k M Δ))).restrict (X ×ˢ (hfin.toFinset : Set ℝ)) =
      μ.prod (uniformOn (advTimeGrid k M Δ)) := by
  have : IsProbabilityMeasure (uniformOn (advTimeGrid k M Δ)) :=
    isProbabilityMeasure_uniformOn hfin hne
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (prod_measure_compl_eq_zero'
    (by rw [hfin.coe_toFinset]; exact uniformOn_self hfin hne) hXc.isClosed.measurableSet hμX'))

omit hX in
private lemma aestronglyMeasurable_of_continuousOn_advGrid {β : Type*}
    [MetricSpace β] [SecondCountableTopology β] (hXc : IsCompact X) (hμX' : μ X = 1)
    (k M : ℕ) (Δ : ℝ) {G : EuclideanSpace ℝ (Fin n) × ℝ → β}
    (hG : ContinuousOn G (X ×ˢ Set.univ)) :
    AEStronglyMeasurable G (μ.prod (uniformOn (advTimeGrid k M Δ))) := by
  by_cases hfin : (advTimeGrid k M Δ).Finite
  · by_cases hne : (advTimeGrid k M Δ).Nonempty
    · rw [← exists_advGrid_finset_restrict hXc hμX' k M Δ hfin hne]
      exact (hG.mono (Set.prod_mono_right (Set.subset_univ _))).aestronglyMeasurable
        (hXc.isClosed.measurableSet.prod hfin.toFinset.measurableSet)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, uniformOn_empty_meas, Measure.prod_zero]
      exact aestronglyMeasurable_zero_measure G
  · rw [uniformOn_eq_zero.mpr (Or.inl hfin), Measure.prod_zero]
    exact aestronglyMeasurable_zero_measure G

omit hX in
private lemma integrable_of_continuousOn_advGrid (hXc : IsCompact X) (hμX' : μ X = 1)
    (k M : ℕ) (Δ : ℝ) {G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hG : ContinuousOn G (X ×ˢ Set.univ)) :
    Integrable G (μ.prod (uniformOn (advTimeGrid k M Δ))) := by
  by_cases hfin : (advTimeGrid k M Δ).Finite
  · by_cases hne : (advTimeGrid k M Δ).Nonempty
    · have : IsProbabilityMeasure (uniformOn (advTimeGrid k M Δ)) :=
        isProbabilityMeasure_uniformOn hfin hne
      have hintOn := (hG.mono (Set.prod_mono_right (Set.subset_univ _))).integrableOn_compact
        (μ := μ.prod (uniformOn (advTimeGrid k M Δ)))
        (hXc.prod hfin.toFinset.finite_toSet.isCompact)
      rwa [IntegrableOn, exists_advGrid_finset_restrict hXc hμX' k M Δ hfin hne] at hintOn
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, uniformOn_empty_meas, Measure.prod_zero]
      exact integrable_zero_measure
  · rw [uniformOn_eq_zero.mpr (Or.inl hfin), Measure.prod_zero]; exact integrable_zero_measure

include hX hf htan hh hμX in
private lemma integrable_advInner_of_continuousOn (k M : ℕ) (Δ : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (X ×ˢ Set.univ))
    {v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hv_meas : Measurable v_g) {C : ℝ} (hv_bound : ∀ z, ‖v_g z‖ ≤ C) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪v_g (measurementSeq f hf h k Δ p.2 p.1), F p⟫_ℝ)
      (μ.prod (uniformOn (advTimeGrid k M Δ))) := by
  have hint_F := integrable_of_continuousOn_advGrid hX.isCompact hμX k M Δ hF.norm
  have hae_seq := aestronglyMeasurable_of_continuousOn_advGrid hX.isCompact hμX k M Δ
    (continuousOn_measurementSeq_prod hf htan hh k Δ)
  have hae_F := aestronglyMeasurable_of_continuousOn_advGrid hX.isCompact hμX k M Δ hF
  refine (hint_F.const_mul C).mono' ((hv_meas.comp_aemeasurable
    hae_seq.aemeasurable).aestronglyMeasurable.inner hae_F) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hv_bound _) (norm_nonneg _))

include hX hf htan hh hμX in
private lemma integrable_advVariational_slice (k : ℕ) (Δ t : ℝ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g)
    {v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hv_meas : Measurable v_g) {C : ℝ} (hv_bound : ∀ z, ‖v_g z‖ ≤ C) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v_g (measurementSeq f hf h k Δ t x),
        η_g (measurementSeq f hf h k Δ t x) - tokenizedOutput f hf h (t + Δ) x⟫_ℝ) μ := by
  have hrestrict : μ.restrict X = μ := Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.mpr ((prob_compl_eq_zero_iff hX.isClosed.measurableSet).mpr hμX))
  have hcont_diff := (hη.comp_continuousOn (continuousOn_measurementSeq hf htan hh k Δ t)).sub
    (continuousOn_tokenizedOutput hf htan hh (t + Δ))
  have hint_norm : Integrable (fun x ↦ ‖η_g (measurementSeq f hf h k Δ t x) -
      tokenizedOutput f hf h (t + Δ) x‖) μ := by
    have h1 := hcont_diff.norm.integrableOn_compact (μ := μ) hX.isCompact
    rwa [IntegrableOn, hrestrict] at h1
  have hae_seq : AEMeasurable (fun x ↦ measurementSeq f hf h k Δ t x) μ := by
    rw [← hrestrict]; exact (continuousOn_measurementSeq hf htan hh k Δ t).aemeasurable
      hX.isClosed.measurableSet
  have hae_diff : AEStronglyMeasurable (fun x ↦ η_g (measurementSeq f hf h k Δ t x) -
      tokenizedOutput f hf h (t + Δ) x) μ := by
    rw [← hrestrict]; exact hcont_diff.aestronglyMeasurable hX.isClosed.measurableSet
  refine (hint_norm.const_mul C).mono' ((hv_meas.comp_aemeasurable
    hae_seq).aestronglyMeasurable.inner hae_diff) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hv_bound _) (norm_nonneg _))

include hX hf htan hh hμX in
/-- **Weak duality / Cauchy–Schwarz upper bound (`A_3.tex` lines 9–10)**:
for any measurable critic `v_g` with `∀ z, ‖v_g z‖ ≤ 1`,
`advVariationalObj ... η_g v_g ≤ advRiskG ... η_g`. -/
theorem advVariationalObj_le_advRiskG {k M : ℕ} {Δ : ℝ}
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g)
    {v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hv_meas : Measurable v_g) (hv_norm : ∀ z, ‖v_g z‖ ≤ 1) :
    advVariationalObj f hf h μ k M Δ η_g v_g ≤ advRiskG f hf h μ k M Δ η_g := by
  have hdiff := continuousOn_advDiff_prod hf htan hh k Δ hη
  refine integral_mono (integrable_advInner_of_continuousOn hf htan hh hμX k M Δ hdiff hv_meas
    (C := 1) hv_norm) (integrable_of_continuousOn_advGrid hX.isCompact hμX k M Δ hdiff.norm)
    fun p ↦ ?_
  calc ⟪v_g (measurementSeq f hf h k Δ p.2 p.1), η_g (measurementSeq f hf h k Δ p.2 p.1) -
        tokenizedOutput f hf h (p.2 + Δ) p.1⟫_ℝ
      ≤ ‖v_g (measurementSeq f hf h k Δ p.2 p.1)‖ * ‖η_g (measurementSeq f hf h k Δ p.2 p.1) -
        tokenizedOutput f hf h (p.2 + Δ) p.1‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖η_g (measurementSeq f hf h k Δ p.2 p.1) -
        tokenizedOutput f hf h (p.2 + Δ) p.1‖ := mul_le_mul_of_nonneg_right (hv_norm _)
          (norm_nonneg _)
    _ = _ := one_mul _

omit hX in
private lemma advVariationalObj_adversarialMaximizer_eq_of_traj {k M : ℕ} {Δ : ℝ}
    (hXm : MeasurableSet X) (hμX' : μ X = 1)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_traj : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (e₀ : EuclideanSpace ℝ (Fin m)) :
    advVariationalObj f hf h μ k M Δ η_g (adversarialMaximizer η_g g e₀) =
      advRiskG f hf h μ k M Δ η_g := by
  have hcompl_prod : (μ.prod (uniformOn (advTimeGrid k M Δ))) (X ×ˢ Set.univ)ᶜ = 0 := by
    have hset : (X ×ˢ (Set.univ : Set ℝ))ᶜ = Xᶜ ×ˢ Set.univ := by ext ⟨x, t⟩; simp
    rw [hset, Measure.prod_prod, (prob_compl_eq_zero_iff hXm).mpr hμX', zero_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hcompl_prod] with p hp
  rw [adversarialMaximizer_apply, hg_traj p.1 hp.1 p.2, inner_unitDirection_self]

include hX hf htan hh in
/-- **Continuous autoregressive upgrade (`A_3.tex` line 13 / Section 3.1)**:
if any map `g` satisfies `IsAutoregressiveDynamics` on `X` with `ContinuousOn h X`, Tietze
extension yields a continuous map `g'` agreeing with `g` along trajectories in `X`. -/
theorem exists_continuous_autoregressive_agreeing {k : ℕ} {Δ : ℝ}
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg : IsAutoregressiveDynamics f hf h X k Δ g) :
    ∃ g' : C(Fin k → EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m)),
      ∀ x₀ ∈ X, ∀ t : ℝ,
        g' (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀ := by
  by_cases hXne : X.Nonempty
  · let K : Set (Fin k → EuclideanSpace ℝ (Fin m)) := trajHistoryMap f hf h k Δ '' X
    let Φ : ↥X → ↥K := fun x ↦ ⟨trajHistoryMap f hf h k Δ x.1, x.1, x.2, rfl⟩
    have hΦ_cont : Continuous Φ := (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_trajHistoryMap hf htan hh k Δ)).subtype_mk _
    have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX.isCompact
    have hΦ_quot := hΦ_cont.isClosedMap.isQuotientMap hΦ_cont
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    have hcomp_cont : Continuous ((fun y : ↥K ↦ g y.1) ∘ Φ) := by
      have hfun : ((fun y : ↥K ↦ g y.1) ∘ Φ) =
          fun x : ↥X ↦ tokenizedOutput f hf h ((k : ℝ) * Δ) x.1 := by
        ext x; dsimp only [Function.comp_apply, Φ]
        rw [trajHistoryMap_eq_measurementSeq, hg.2.2.2 x.1 x.2 (((k : ℝ) - 1) * Δ),
          show (((k : ℝ) - 1) * Δ + Δ) = (k : ℝ) * Δ by ring]
      rw [hfun]; exact continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_tokenizedOutput hf htan hh ((k : ℝ) * Δ))
    let g₀ : C(↥K, EuclideanSpace ℝ (Fin m)) :=
      ⟨fun y ↦ g y.1, hΦ_quot.continuous_iff.mpr hcomp_cont⟩
    obtain ⟨g', hg'⟩ := g₀.exists_extension
      (isClosed_trajHistoryMap_image hf htan hh k Δ).isClosedEmbedding_subtypeVal
    refine ⟨g', fun x₀ hx₀ t ↦ ?_⟩
    have hval := DFunLike.congr_fun hg'
      ⟨measurementSeq f hf h k Δ t x₀, measurementSeq_mem_trajHistoryMap_image hf htan h k Δ t hx₀⟩
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, g₀] at hval
    rw [hval, hg.2.2.2 x₀ hx₀ t]
  · refine ⟨ContinuousMap.const _ 0, fun x₀ hx₀ _ ↦ False.elim (hXne ⟨x₀, hx₀⟩)⟩

include hX hf htan hh hμX in
/-- **Variational norm representation (`A_3.tex` lines 8–13)**:
under `IsAutoregressiveDynamics f hf h X k Δ g` and `1 ≤ m`, `advRiskG ... η_g` equals
`⨆ v_g, advVariationalObj ... η_g v_g.1` over measurable unit-norm critics `v_g`. -/
theorem advRiskG_eq_iSup_advVariationalObj (hm : 1 ≤ m) {k M : ℕ} {Δ : ℝ}
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg : IsAutoregressiveDynamics f hf h X k Δ g)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g) :
    advRiskG f hf h μ k M Δ η_g =
      ⨆ v_g : {v : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) //
          Measurable v ∧ ∀ z, ‖v z‖ = 1}, advVariationalObj f hf h μ k M Δ η_g v_g.1 := by
  obtain ⟨g', hg'⟩ := exists_continuous_autoregressive_agreeing hf htan hh hg
  let vStar : {v : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) //
      Measurable v ∧ ∀ z, ‖v z‖ = 1} := ⟨adversarialMaximizer η_g g' (stdUnitVec m hm),
    measurable_adversarialMaximizer hη.measurable g'.continuous.measurable _,
    norm_adversarialMaximizer η_g g' (norm_stdUnitVec m hm)⟩
  have : Nonempty {v : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) //
      Measurable v ∧ ∀ z, ‖v z‖ = 1} := ⟨vStar⟩
  have hbdd : BddAbove (Set.range fun v_g :
      {v : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) //
        Measurable v ∧ ∀ z, ‖v z‖ = 1} ↦ advVariationalObj f hf h μ k M Δ η_g v_g.1) := by
    refine ⟨advRiskG f hf h μ k M Δ η_g, ?_⟩; rintro _ ⟨v_g, rfl⟩
    exact advVariationalObj_le_advRiskG hf htan hh hμX hη v_g.2.1 fun z ↦ (v_g.2.2 z).le
  refine le_antisymm ?_ (ciSup_le fun v_g ↦
    advVariationalObj_le_advRiskG hf htan hh hμX hη v_g.2.1 fun z ↦ (v_g.2.2 z).le)
  exact (advVariationalObj_adversarialMaximizer_eq_of_traj hf hX.isClosed.measurableSet hμX hg'
    η_g (stdUnitVec m hm)).symm.trans_le (le_ciSup hbdd vStar)

include hX hf htan hh hμX in
/-- **Difference-of-inner-products splitting (`A_3.tex` line 15)**:
`advVariationalObj` splits as `E[⟪v_g(y_seq), η_g(y_seq)⟫] - E[⟪v_g(y_seq), y(t + Δ)⟫]`. -/
theorem advVariationalObj_eq_sub_inner {k M : ℕ} {Δ : ℝ}
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g)
    {v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hv_meas : Measurable v_g) {C : ℝ} (hv_bound : ∀ z, ‖v_g z‖ ≤ C) :
    advVariationalObj f hf h μ k M Δ η_g v_g =
      (∫ p : EuclideanSpace ℝ (Fin n) × ℝ, ⟪v_g (measurementSeq f hf h k Δ p.2 p.1),
          η_g (measurementSeq f hf h k Δ p.2 p.1)⟫_ℝ ∂(μ.prod (uniformOn (advTimeGrid k M Δ)))) -
        (∫ p : EuclideanSpace ℝ (Fin n) × ℝ, ⟪v_g (measurementSeq f hf h k Δ p.2 p.1),
          tokenizedOutput f hf h (p.2 + Δ) p.1⟫_ℝ ∂(μ.prod (uniformOn (advTimeGrid k M Δ)))) := by
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪v_g (measurementSeq f hf h k Δ p.2 p.1), η_g (measurementSeq f hf h k Δ p.2 p.1)⟫_ℝ)
      (μ.prod (uniformOn (advTimeGrid k M Δ))) := by
    simpa only [Function.comp_apply] using integrable_advInner_of_continuousOn hf htan hh hμX k M Δ
      (hη.continuousOn.comp (continuousOn_measurementSeq_prod hf htan hh k Δ)
        (Set.mapsTo_univ _ _)) hv_meas hv_bound
  have hint2 := integrable_advInner_of_continuousOn hf htan hh hμX k M Δ
    (continuousOn_tokenizedOutput_prod hf htan hh (fun p ↦ p.2 + Δ)
      (continuous_snd.add continuous_const)) hv_meas hv_bound
  rw [advVariationalObj_def, ← integral_sub hint1 hint2]; congr 1; funext p; rw [inner_sub_right]

include hX hf htan hh hμX in
/-- Product-integral expansion of `advVariationalObj` over `Finset.Ico k M`. -/
theorem advVariationalObj_eq_sum {k M : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M) {Δ : ℝ} (hΔ : 0 < Δ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g)
    {v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hv_meas : Measurable v_g) {C : ℝ} (hv_bound : ∀ z, ‖v_g z‖ ≤ C) :
    advVariationalObj f hf h μ k M Δ η_g v_g = ((M - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k M,
        ∫ x : EuclideanSpace ℝ (Fin n), ⟪v_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x),
          η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x) -
            tokenizedOutput f hf h (((l : ℝ) * Δ) + Δ) x⟫_ℝ ∂μ := by
  have hint := integrable_advInner_of_continuousOn hf htan hh hμX k M Δ
    (continuousOn_advDiff_prod hf htan hh k Δ hη) hv_meas hv_bound
  have : IsProbabilityMeasure (uniformOn (advTimeGrid k M Δ)) :=
    isProbabilityMeasure_uniformOn_advTimeGrid hk hkM hΔ
  rw [advVariationalObj_def, integral_prod _ hint]
  have hinner : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∫ t : ℝ, ⟪v_g (measurementSeq f hf h k Δ t x),
      η_g (measurementSeq f hf h k Δ t x) - tokenizedOutput f hf h (t + Δ) x⟫_ℝ
      ∂uniformOn (advTimeGrid k M Δ)) = fun x ↦ ((M - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k M,
      ⟪v_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x), η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ)
        x) - tokenizedOutput f hf h (((l : ℝ) * Δ) + Δ) x⟫_ℝ :=
    funext fun x ↦ integral_uniformOn_advTimeGrid hk hkM hΔ _
  rw [hinner, integral_const_mul, integral_finsetSum]
  intro l _; exact integrable_advVariational_slice hf htan hh hμX k Δ ((l : ℝ) * Δ) hη
    hv_meas hv_bound

end AdversarialTheory

section AdversarialMaximizerTheorems

/-- **Attainment of equality by `adversarialMaximizer` (`A_3.tex` line 13)**:
whenever `IsAutoregressiveDynamics f hf h X k Δ g`, evaluating `advVariationalObj` at
`adversarialMaximizer η_g g e₀` equals `advRiskG`. -/
theorem advVariationalObj_adversarialMaximizer_eq {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsClosed X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith L f)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k M : ℕ} {Δ : ℝ} {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg : IsAutoregressiveDynamics f hf h X k Δ g)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (e₀ : EuclideanSpace ℝ (Fin m)) :
    advVariationalObj f hf h μ k M Δ η_g (adversarialMaximizer η_g g e₀) =
      advRiskG f hf h μ k M Δ η_g :=
  advVariationalObj_adversarialMaximizer_eq_of_traj hf hXc.measurableSet hμX hg.2.2.2 η_g e₀

/-- **Unboundedness without norm constraint (`A_3.tex` line 10 erratum witness)**:
if `0 < advRiskG ... η_g` and `IsAutoregressiveDynamics f hf h X k Δ g` with `1 ≤ m`, then without
restricting `‖v_g‖ ≤ 1`, critics achieve arbitrarily large variational objective. -/
theorem advVariationalObj_unbounded_of_no_norm_bound {n m : ℕ} (hm : 1 ≤ m)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsClosed X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith L f)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k M : ℕ} {Δ : ℝ} {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg : IsAutoregressiveDynamics f hf h X k Δ g)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hrisk : 0 < advRiskG f hf h μ k M Δ η_g) (R : ℝ) :
    ∃ v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
      R < advVariationalObj f hf h μ k M Δ η_g v_g := by
  let c : ℝ := (max 0 R + 1) / advRiskG f hf h μ k M Δ η_g
  refine ⟨fun z ↦ c • adversarialMaximizer η_g g (stdUnitVec m hm) z, ?_⟩
  rw [show advVariationalObj f hf h μ k M Δ η_g
      (fun z ↦ c • adversarialMaximizer η_g g (stdUnitVec m hm) z) = c * advRiskG f hf h μ k M Δ
      η_g by rw [advVariationalObj_def]; simp_rw [real_inner_smul_left, integral_const_mul,
        ← advVariationalObj_def, advVariationalObj_adversarialMaximizer_eq hXc hf hμX hg η_g
          (stdUnitVec m hm)], div_mul_cancel₀ _ hrisk.ne']
  linarith [le_max_right 0 R]

end AdversarialMaximizerTheorems

/-! ### 3. Empirical adversarial min-max objective and unbiasedness (`A_3.tex` lines 17–27) -/

section EmpiricalRisk

section EmpiricalDefs

variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (k M : ℕ) (Δ : ℝ)

/-- Empirical adversarial variational objective `\hat{\mathcal{L}}^v_{g, N, T}(\eta_g, \eta_g^v)`
(`A_3.tex` lines 19–20) over `N` sampled initial states `x₀` and `t ∈ advTimeGrid k M Δ`. -/
noncomputable def empAdvVariationalObj
    (η_g v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((N : ℝ) * ((M - k : ℕ) : ℝ))⁻¹ * ∑ j : Fin N, ∑ l ∈ Finset.Ico k M,
    (⟪v_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (x₀ j)),
      η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (x₀ j))⟫_ℝ -
     ⟪v_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (x₀ j)),
      tokenizedOutput f hf h (((l : ℝ) * Δ) + Δ) (x₀ j)⟫_ℝ)

theorem empAdvVariationalObj_def
    (η_g v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    empAdvVariationalObj f hf h k M Δ η_g v_g N x₀ = ((N : ℝ) * ((M - k : ℕ) : ℝ))⁻¹ *
      ∑ j : Fin N, ∑ l ∈ Finset.Ico k M, (⟪v_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ)
        (x₀ j)), η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (x₀ j))⟫_ℝ - ⟪v_g (measurementSeq
        f hf h k Δ ((l : ℝ) * Δ) (x₀ j)), tokenizedOutput f hf h (((l : ℝ) * Δ) + Δ)
        (x₀ j)⟫_ℝ) := rfl
theorem empAdvVariationalObj_eq_sum_inner_sub
    (η_g v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    empAdvVariationalObj f hf h k M Δ η_g v_g N x₀ = ((N : ℝ) * ((M - k : ℕ) : ℝ))⁻¹ *
      ∑ j : Fin N, ∑ l ∈ Finset.Ico k M, ⟪v_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (x₀ j)),
        η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (x₀ j)) -
          tokenizedOutput f hf h (((l : ℝ) * Δ) + Δ) (x₀ j)⟫_ℝ := by
  simp only [empAdvVariationalObj_def, inner_sub_right]

/-- **Empirical min-max characterization (`A_3.tex` lines 25–26)**:
when `v_opt η ∈ H_v` maximizes `empAdvVariationalObj ... η · N x₀` over `H_v` for every
`η ∈ H_g`, minimizing `empAdvVariationalObj ... η (v_opt η) N x₀` over `H_g` equals
minimizing the adversarial supremum `⨆ v : ↥H_v, empAdvVariationalObj ... η v.1 N x₀`. -/
theorem isMinOn_empAdvVariationalObj_iff (N : ℕ) (x₀ : Fin N → EuclideanSpace ℝ (Fin n))
    {H_g H_v : Set ((Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))}
    (v_opt : ((Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) →
      ((Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)))
    (hv_mem : ∀ η ∈ H_g, v_opt η ∈ H_v) (hv_max : ∀ η ∈ H_g,
      IsMaxOn (fun v ↦ empAdvVariationalObj f hf h k M Δ η v N x₀) H_v (v_opt η))
    {η_hat : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη_mem : η_hat ∈ H_g) :
    IsMinOn (fun η ↦ empAdvVariationalObj f hf h k M Δ η (v_opt η) N x₀) H_g η_hat ↔
      IsMinOn (fun η ↦ ⨆ v : ↥H_v, empAdvVariationalObj f hf h k M Δ η v.1 N x₀) H_g η_hat := by
  have heq : ∀ η ∈ H_g, (⨆ v : ↥H_v, empAdvVariationalObj f hf h k M Δ η v.1 N x₀) =
      empAdvVariationalObj f hf h k M Δ η (v_opt η) N x₀ := fun η hη ↦ by
    have : Nonempty ↥H_v := ⟨⟨v_opt η, hv_mem η hη⟩⟩
    have hbdd : BddAbove (Set.range fun v : ↥H_v ↦ empAdvVariationalObj f hf h k M Δ η v.1 N x₀) :=
      ⟨_, by rintro _ ⟨v, rfl⟩; exact hv_max η hη v.2⟩
    exact le_antisymm (ciSup_le fun v ↦ hv_max η hη v.2) (le_ciSup hbdd ⟨v_opt η, hv_mem η hη⟩)
  refine ⟨fun hmin η hη ↦ ?_, fun hmin η hη ↦ ?_⟩
  · have h1 := hmin hη; dsimp only [Set.mem_ofPred_eq] at h1 ⊢; rwa [heq η_hat hη_mem, heq η hη]
  · have h1 := hmin hη; dsimp only [Set.mem_ofPred_eq] at h1 ⊢; rwa [← heq η_hat hη_mem, ← heq η hη]

end EmpiricalDefs

/-- **Unbiasedness of `empAdvVariationalObj` under i.i.d. sampling (`A_3.tex` lines 17–21)**:
under `Measure.infinitePi (fun _ : Fin N ↦ μ)`, the expectation of `empAdvVariationalObj` equals
`advVariationalObj`. -/
theorem integral_empAdvVariationalObj_eq {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [IsCompactSmoothDomain X ν] {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ContinuousOn h X)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k M N : ℕ} (hk : 1 ≤ k) (hkM : k + 1 ≤ M) (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 0 < Δ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη : Continuous η_g)
    {v_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hv_meas : Measurable v_g) {C : ℝ} (hv_bound : ∀ z, ‖v_g z‖ ≤ C) :
    ∫ x₀ : Fin N → EuclideanSpace ℝ (Fin n), empAdvVariationalObj f hf h k M Δ η_g v_g N x₀
        ∂(Measure.infinitePi fun _ : Fin N ↦ μ) = advVariationalObj f hf h μ k M Δ η_g v_g := by
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun l x ↦ ⟪v_g (measurementSeq f hf h k Δ
    ((l : ℝ) * Δ) x), η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x) -
      tokenizedOutput f hf h (((l : ℝ) * Δ) + Δ) x⟫_ℝ
  have hφ_int : ∀ l, Integrable (φ l) μ := fun l ↦
    integrable_advVariational_slice hf htan hh hμX k Δ ((l : ℝ) * Δ) hη hv_meas hv_bound
  have heval := fun j : Fin N ↦ measurePreserving_eval_infinitePi (fun _ : Fin N ↦ μ) j
  have hφ_comp_int : ∀ j l, Integrable (fun x₀ : Fin N → EuclideanSpace ℝ (Fin n) ↦
      φ l (x₀ j)) (Measure.infinitePi fun _ : Fin N ↦ μ) :=
    fun j l ↦ (heval j).integrable_comp_of_integrable (hφ_int l)
  have hsum_eq : ∀ j : Fin N, ∫ x₀, ∑ l ∈ Finset.Ico k M, φ l (x₀ j)
      ∂(Measure.infinitePi fun _ : Fin N ↦ μ) = ∑ l ∈ Finset.Ico k M, ∫ x, φ l x ∂μ := fun j ↦ by
    rw [integral_finsetSum _ fun l _ ↦ hφ_comp_int j l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; conv_rhs => rw [← (heval j).map_eq]
    rw [integral_map (measurable_pi_apply j).aemeasurable
      (by rw [(heval j).map_eq]; exact (hφ_int l).aestronglyMeasurable)]
  rw [show (fun x₀ : Fin N → EuclideanSpace ℝ (Fin n) ↦ empAdvVariationalObj f hf h k M Δ η_g v_g
      N x₀) = fun x₀ ↦ ((N : ℝ) * ((M - k : ℕ) : ℝ))⁻¹ *
      ∑ j : Fin N, ∑ l ∈ Finset.Ico k M, φ l (x₀ j) from
    funext fun x₀ ↦ empAdvVariationalObj_eq_sum_inner_sub f hf h k M Δ η_g v_g N x₀,
    integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
      hφ_comp_int j l]
  simp_rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [advVariationalObj_eq_sum hf htan hh hμX hk hkM hΔ hη hv_meas hv_bound]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [φ]
  rw [mul_inv_rev, mul_assoc, ← mul_assoc ((N : ℝ)⁻¹), inv_mul_cancel₀ hN_ne, one_mul]

end EmpiricalRisk

/-! ### 4. Sharpness / non-observability witness (`A_3.tex` line 13) -/

section NonObservabilityWitness

/-- Compact smooth state domain `[-1, 1]` inside `EuclideanSpace ℝ (Fin 1)`. -/
def nonobsDomain : Set (EuclideanSpace ℝ (Fin 1)) := {x | |x.ofLp 0| ≤ 1}
theorem nonobsDomain_def : nonobsDomain = {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1} := rfl
instance instIsCompactSmoothDomainNonobsDomain : IsCompactSmoothDomain nonobsDomain id :=
  instIsCompactSmoothDomainAbsLeOneFinOne

/-- Vector field `f(x) = max 0 (1 - x²)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def nonobsField (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![max 0 (1 - (x.ofLp 0) ^ 2)]
@[simp] theorem nonobsField_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    (nonobsField x).ofLp 0 = max 0 (1 - (x.ofLp 0) ^ 2) := rfl

private lemma norm_finOne_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
  rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]

private lemma max_zero_one_sub_sq_eq (a : ℝ) : max 0 (1 - a ^ 2) = 1 - (min 1 |a|) ^ 2 := by
  by_cases ha : |a| ≤ 1
  · rw [min_eq_right ha, max_eq_right (sub_nonneg.mpr (by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2)), sq_abs]
  · push Not at ha; rw [min_eq_left ha.le, one_pow, sub_self, max_eq_left (sub_nonpos.mpr
      (by simpa [sq_abs] using (one_lt_pow₀ ha two_ne_zero).le))]

/-- `nonobsField` is globally `2`-Lipschitz on `EuclideanSpace ℝ (Fin 1)`. -/
theorem lipschitzWith_nonobsField : LipschitzWith 2 nonobsField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, norm_finOne_eq_abs, norm_finOne_eq_abs]
  simp only [PiLp.sub_apply, nonobsField_apply_zero, max_zero_one_sub_sq_eq]
  set u := min 1 |x.ofLp 0|; set v := min 1 |y.ofLp 0|
  have huv : |u - v| ≤ |x.ofLp 0 - y.ofLp 0| := (abs_abs_sub_abs_le _ _).trans' <| by
    rcases le_total 1 |x.ofLp 0| with hx | hx <;> rcases le_total 1 |y.ofLp 0| with hy | hy
    · simp [u, v, min_eq_left hx, min_eq_left hy]
    · rw [show u = 1 from min_eq_left hx, show v = |y.ofLp 0| from min_eq_right hy,
        abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
    · rw [show u = |x.ofLp 0| from min_eq_right hx, show v = 1 from min_eq_left hy,
        abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
    · simp [u, v, min_eq_right hx, min_eq_right hy]
  have hsum : |u + v| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min zero_le_one (abs_nonneg _))
      (le_min zero_le_one (abs_nonneg _)))]
    linarith [min_le_left (1 : ℝ) |x.ofLp 0|, min_le_left (1 : ℝ) |y.ofLp 0|]
  rw [show |(1 - u ^ 2) - (1 - v ^ 2)| = |u + v| * |u - v| by
    rw [show (1 - u ^ 2) - (1 - v ^ 2) = -(u + v) * (u - v) by ring, abs_mul, abs_neg]]
  exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans
    (by simpa only [NNReal.coe_ofNat] using mul_le_mul_of_nonneg_left huv (by norm_num))

theorem nonobsField_tangential : ∀ x ∈ frontier nonobsDomain, ⟪nonobsField x, id x⟫_ℝ = 0 := by
  intro x hx
  have hdom : nonobsDomain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext z; rw [nonobsDomain_def, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      norm_finOne_eq_abs]
  rw [hdom, frontier_closedBall _ one_ne_zero, Metric.mem_sphere, dist_zero_right,
    norm_finOne_eq_abs] at hx
  have hfx : nonobsField x = 0 := by ext i; fin_cases i; simp [nonobsField_apply_zero,
    show (x.ofLp 0) ^ 2 = 1 by rw [← sq_abs, hx, one_pow]]
  rw [hfx, inner_zero_left]

/-- Output map `h(x) = x²` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def nonobsOutput (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(x.ofLp 0) ^ 2]
@[simp] theorem nonobsOutput_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    (nonobsOutput x).ofLp 0 = (x.ofLp 0) ^ 2 := rfl

theorem continuous_nonobsOutput : Continuous nonobsOutput := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).continuous
  exact e.continuous.comp (continuous_pi fun i ↦ by fin_cases i; exact hc.pow 2)

private noncomputable def nonobsCurve (c t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(Real.exp (2 * (t + c)) - 1) / (Real.exp (2 * (t + c)) + 1)]

private lemma flow_nonobsField_curve (c t : ℝ) :
    flow nonobsField lipschitzWith_nonobsField t (nonobsCurve c 0) = nonobsCurve c t := by
  have heq := ODE.eq_globalSolution nonobsField lipschitzWith_nonobsField (γ := nonobsCurve c)
    fun s ↦ by
      let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
      let u : ℝ → ℝ := fun r ↦ Real.exp (2 * (r + c))
      have hu_pos : 0 < u s := Real.exp_pos _
      have hu_deriv : HasDerivAt u (2 * u s) s := by
        simpa [u, mul_comm] using (((hasDerivAt_id s).add_const c).const_mul 2).exp
      have hpi : HasDerivAt (fun r : ℝ ↦ ![(u r - 1) / (u r + 1)])
          ![(((2 * u s) * (u s + 1) - (u s - 1) * (2 * u s)) / (u s + 1) ^ 2)] s :=
        hasDerivAt_pi.mpr fun i ↦ by
          fin_cases i; exact (hu_deriv.sub_const 1).div (hu_deriv.add_const 1) (by positivity)
      refine (e.hasFDerivAt.comp_hasDerivAt s hpi).congr_deriv ?_; ext i; fin_cases i
      have hval : 1 - ((u s - 1) / (u s + 1)) ^ 2 =
          ((2 * u s) * (u s + 1) - (u s - 1) * (2 * u s)) / (u s + 1) ^ 2 := by field_simp; ring
      change (((2 * u s) * (u s + 1) - (u s - 1) * (2 * u s)) / (u s + 1) ^ 2) =
        max 0 (1 - ((u s - 1) / (u s + 1)) ^ 2)
      rw [max_eq_right (hval ▸ by
        rw [show (2 * u s) * (u s + 1) - (u s - 1) * (2 * u s) = 4 * u s by ring]; positivity),
        hval]
  exact (congrFun heq t).symm

/-- Concrete step size `Δ = (log 2) / 2 > 0` for the non-observability witness. -/
noncomputable def nonobsStep : ℝ := Real.log 2 / 2
theorem nonobsStep_pos : 0 < nonobsStep := div_pos (Real.log_pos (by norm_num)) (by norm_num)
/-- First initial state witness `-3 / 5` in `nonobsDomain`. -/
noncomputable def nonobsX1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-3 / 5]
/-- Second initial state witness `0` in `nonobsDomain`. -/
noncomputable def nonobsX2 : EuclideanSpace ℝ (Fin 1) := 0
theorem nonobsX1_mem : nonobsX1 ∈ nonobsDomain := by
  rw [nonobsDomain_def, Set.mem_ofPred_eq]; change |(-3 / 5 : ℝ)| ≤ 1; norm_num
theorem nonobsX2_mem : nonobsX2 ∈ nonobsDomain := by
  rw [nonobsDomain_def, Set.mem_ofPred_eq]; change |(0 : ℝ)| ≤ 1; norm_num

/-- Two-point probability measure `(1/2) δ_{-3/5} + (1/2) δ_0` supported on `nonobsDomain`. -/
noncomputable def nonobsMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac nonobsX1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac nonobsX2
theorem isProbabilityMeasure_nonobsMeasure : IsProbabilityMeasure nonobsMeasure :=
  ⟨by simp [nonobsMeasure, ENNReal.inv_two_add_inv_two]⟩
instance instIsProbabilityMeasureNonobsMeasure : IsProbabilityMeasure nonobsMeasure :=
  isProbabilityMeasure_nonobsMeasure
theorem nonobsMeasure_domain : nonobsMeasure nonobsDomain = 1 := by
  have hmeas := instIsCompactSmoothDomainNonobsDomain.isClosed.measurableSet
  simp [nonobsMeasure, Measure.dirac_apply' _ hmeas, nonobsX1_mem, nonobsX2_mem,
    ENNReal.inv_two_add_inv_two]

/-- Constant predictor `η_g ≡ 9 / 50` midway between `y(2Δ; x₁) = 0` and `y(2Δ; x₂) = 9 / 25`. -/
noncomputable def nonobsPredictor : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 ![9 / 50]
theorem continuous_nonobsPredictor : Continuous nonobsPredictor := continuous_const

private lemma flow_nonobs_eval {c t a val : ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ = WithLp.toLp 2 ![a]) (hexp0 : Real.exp (2 * (0 + c)) = (1 + a) / (1 - a))
    (ha1 : 1 - a ≠ 0) (hexp : Real.exp (2 * (t + c)) = val) :
    flow nonobsField lipschitzWith_nonobsField t x₀ = WithLp.toLp 2 ![(val - 1) / (val + 1)] := by
  have hcurve : nonobsCurve c 0 = x₀ := by
    rw [hx₀]; ext i; rw [Fin.eq_zero i]
    change (Real.exp (2 * (0 + c)) - 1) / (Real.exp (2 * (0 + c)) + 1) = ![a] 0
    rw [hexp0]; simp only [Matrix.cons_val_zero]; field_simp; ring
  rw [← hcurve, flow_nonobsField_curve]; ext i; rw [Fin.eq_zero i]
  change (Real.exp (2 * (t + c)) - 1) / (Real.exp (2 * (t + c)) + 1) = _; rw [hexp]; rfl

private lemma exp_nonobs_x1 :
    Real.exp (2 * (0 + -2 * nonobsStep)) = (1 + -3 / 5) / (1 - -3 / 5) := by
  rw [nonobsStep, show 2 * (0 + -2 * (Real.log 2 / 2)) = -(2 * Real.log 2) by ring,
    Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num

private lemma flow_nonobs_x1_two_step :
    flow nonobsField lipschitzWith_nonobsField (nonobsStep + nonobsStep) nonobsX1 = 0 :=
  (flow_nonobs_eval rfl exp_nonobs_x1 (by norm_num) (by rw [show 2 * (nonobsStep + nonobsStep +
    -2 * nonobsStep) = 0 by ring, Real.exp_zero])).trans (by ext i; rw [Fin.eq_zero i]; norm_num)

private lemma flow_nonobs_x2_two_step : flow nonobsField lipschitzWith_nonobsField
    (nonobsStep + nonobsStep) nonobsX2 = WithLp.toLp 2 ![3 / 5] :=
  (flow_nonobs_eval (c := 0) (a := 0) (by ext i; simp [nonobsX2]) (by simp) (by norm_num) (by
    rw [nonobsStep, show 2 * (Real.log 2 / 2 + Real.log 2 / 2 + 0) = 2 * Real.log 2 by ring,
      two_mul, Real.exp_add, Real.exp_log (by norm_num)])).trans
    (by ext i; rw [Fin.eq_zero i]; norm_num)

private lemma nonobs_seq_eq : measurementSeq nonobsField lipschitzWith_nonobsField nonobsOutput 1
    nonobsStep nonobsStep nonobsX1 = measurementSeq nonobsField lipschitzWith_nonobsField
    nonobsOutput 1 nonobsStep nonobsStep nonobsX2 := by
  have hx1s : flow nonobsField lipschitzWith_nonobsField nonobsStep nonobsX1 =
      WithLp.toLp 2 ![-1 / 3] := (flow_nonobs_eval rfl exp_nonobs_x1 (by norm_num) (by
    rw [nonobsStep, show 2 * (Real.log 2 / 2 + -2 * (Real.log 2 / 2)) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)])).trans (by ext i; rw [Fin.eq_zero i]; norm_num)
  have hx2s : flow nonobsField lipschitzWith_nonobsField nonobsStep nonobsX2 =
      WithLp.toLp 2 ![1 / 3] := (flow_nonobs_eval (c := 0) (a := 0) (by ext i; simp [nonobsX2])
    (by simp) (by norm_num) (by rw [nonobsStep, show 2 * (Real.log 2 / 2 + 0) = Real.log 2 by ring,
      Real.exp_log (by norm_num)])).trans (by ext i; rw [Fin.eq_zero i]; norm_num)
  funext j; fin_cases j; simp only [measurementSeq_apply, Nat.cast_one, Nat.cast_zero, sub_self,
    zero_mul, sub_zero, tokenizedOutput_def, hx1s, hx2s]
  ext i; rw [Fin.eq_zero i]; simp [nonobsOutput_apply_zero]; norm_num

private lemma nonobs_diff_x1 : nonobsPredictor (measurementSeq nonobsField lipschitzWith_nonobsField
    nonobsOutput 1 nonobsStep nonobsStep nonobsX1) - tokenizedOutput nonobsField
    lipschitzWith_nonobsField nonobsOutput (nonobsStep + nonobsStep) nonobsX1 =
    WithLp.toLp 2 ![9 / 50] := by
  ext i; rw [Fin.eq_zero i]
  simp [nonobsPredictor, tokenizedOutput_def, flow_nonobs_x1_two_step, nonobsOutput_apply_zero]

private lemma nonobs_diff_x2 : nonobsPredictor (measurementSeq nonobsField lipschitzWith_nonobsField
    nonobsOutput 1 nonobsStep nonobsStep nonobsX2) - tokenizedOutput nonobsField
    lipschitzWith_nonobsField nonobsOutput (nonobsStep + nonobsStep) nonobsX2 =
    -(WithLp.toLp 2 ![9 / 50] : EuclideanSpace ℝ (Fin 1)) := by
  ext i; rw [Fin.eq_zero i]; simp only [PiLp.sub_apply, PiLp.neg_apply, nonobsPredictor,
    tokenizedOutput_def, flow_nonobs_x2_two_step]
  change (9 / 50 : ℝ) - (3 / 5 : ℝ) ^ 2 = -(9 / 50 : ℝ); norm_num

/-- The concrete `Fin 1` system has no autoregressive dynamics `g`. -/
theorem not_exists_autoregressive_nonobs :
    ¬ ∃ g : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1),
      IsAutoregressiveDynamics nonobsField lipschitzWith_nonobsField nonobsOutput
        nonobsDomain 1 nonobsStep g := by
  rintro ⟨g, _, _, _, hg⟩
  have h1 := hg nonobsX1 nonobsX1_mem nonobsStep
  rw [nonobs_seq_eq, hg nonobsX2 nonobsX2_mem nonobsStep] at h1
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h1
  simp only [tokenizedOutput_def, flow_nonobs_x1_two_step, flow_nonobs_x2_two_step,
    nonobsOutput_apply_zero] at hcomp; simp at hcomp

private lemma integral_nonobsMeasure (F : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, F x ∂nonobsMeasure = (2 : ℝ)⁻¹ * F nonobsX1 + (2 : ℝ)⁻¹ * F nonobsX2 := by
  rw [nonobsMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]

private lemma integral_uniformOn_nonobsTime (F : ℝ → ℝ) :
    ∫ t, F t ∂uniformOn (advTimeGrid 1 2 nonobsStep) = F nonobsStep := by
  rw [integral_uniformOn_advTimeGrid (k := 1) (M := 2) le_rfl (by omega) nonobsStep_pos,
    Nat.Ico_succ_singleton]; simp

private instance instProbNonobsTime :
    IsProbabilityMeasure (uniformOn (advTimeGrid 1 2 nonobsStep)) :=
  isProbabilityMeasure_uniformOn_advTimeGrid (k := 1) (M := 2) le_rfl (by omega) nonobsStep_pos

private lemma integrable_nonobs_prod (F : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) :
    Integrable F (nonobsMeasure.prod (uniformOn (advTimeGrid 1 2 nonobsStep))) := by
  have hgrid : advTimeGrid 1 2 nonobsStep = {nonobsStep} := by
    rw [advTimeGrid_eq_image (k := 1) le_rfl 2 nonobsStep_pos, Nat.Ico_succ_singleton]; simp
  let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := {nonobsX1, nonobsX2}
  have hm1 : nonobsMeasure S₀ = 1 := by simp [S₀, nonobsMeasure, Measure.dirac_apply' _
    ((Set.finite_singleton _).insert _).measurableSet, ENNReal.inv_two_add_inv_two]
  have hm2 : uniformOn (advTimeGrid 1 2 nonobsStep) (({nonobsStep} : Finset ℝ) : Set ℝ) = 1 := by
    rw [hgrid, Finset.coe_singleton]
    exact uniformOn_self (Set.finite_singleton _) (Set.singleton_nonempty _)
  have hint_on := IntegrableOn.of_finite (μ := nonobsMeasure.prod
    (uniformOn (advTimeGrid 1 2 nonobsStep))) (f := F) (s := S₀ ×ˢ (({nonobsStep} : Finset ℝ) :
    Set ℝ)) (((Set.finite_singleton nonobsX2).insert nonobsX1).prod (Finset.finite_toSet _))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (prod_measure_compl_eq_zero'
    (μ := nonobsMeasure) (X := S₀) (S := {nonobsStep}) hm2
    ((Set.finite_singleton _).insert _).measurableSet hm1))] at hint_on

/-- For ANY critic `v_g`, the variational objective on the non-observable witness vanishes. -/
theorem advVariationalObj_nonobs_eq_zero
    (v_g : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) :
    advVariationalObj nonobsField lipschitzWith_nonobsField nonobsOutput nonobsMeasure 1 2
        nonobsStep nonobsPredictor v_g = 0 := by
  rw [advVariationalObj_def, integral_prod _ (integrable_nonobs_prod _)]
  simp_rw [integral_uniformOn_nonobsTime]
  rw [integral_nonobsMeasure, nonobs_diff_x1, nonobs_diff_x2, nonobs_seq_eq, inner_neg_right]; ring

/-- **Strict gap without observability (`A_3.tex` line 13 remark)**:
for the concrete non-observable `Fin 1` system, `⨆ v_g, advVariationalObj ... v_g.1 = 0`,
whereas `advRiskG ... = 9 / 50 > 0`. -/
theorem iSup_advVariationalObj_nonobs_lt_advRiskG :
    (⨆ v_g : {v : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) //
        Measurable v ∧ ∀ z, ‖v z‖ = 1}, advVariationalObj nonobsField lipschitzWith_nonobsField
        nonobsOutput nonobsMeasure 1 2 nonobsStep nonobsPredictor v_g.1) < advRiskG nonobsField
        lipschitzWith_nonobsField nonobsOutput nonobsMeasure 1 2 nonobsStep nonobsPredictor ∧
      advRiskG nonobsField lipschitzWith_nonobsField nonobsOutput nonobsMeasure 1 2
        nonobsStep nonobsPredictor = 9 / 50 := by
  have hrisk_eq : advRiskG nonobsField lipschitzWith_nonobsField nonobsOutput nonobsMeasure 1 2
      nonobsStep nonobsPredictor = 9 / 50 := by
    rw [advRiskG_def, integral_prod _ (integrable_nonobs_prod _)]
    simp_rw [integral_uniformOn_nonobsTime]
    rw [integral_nonobsMeasure, nonobs_diff_x1, nonobs_diff_x2, norm_neg, norm_finOne_eq_abs]
    change (2 : ℝ)⁻¹ * |(9 / 50 : ℝ)| + (2 : ℝ)⁻¹ * |(9 / 50 : ℝ)| = 9 / 50; norm_num
  have : Nonempty {v : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) //
      Measurable v ∧ ∀ z, ‖v z‖ = 1} :=
    ⟨⟨fun _ ↦ stdUnitVec 1 le_rfl, measurable_const, fun _ ↦ norm_stdUnitVec 1 le_rfl⟩⟩
  rw [hrisk_eq, show (⨆ v_g : {v : (Fin 1 → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) // Measurable v ∧ ∀ z, ‖v z‖ = 1}, advVariationalObj nonobsField
      lipschitzWith_nonobsField nonobsOutput nonobsMeasure 1 2 nonobsStep nonobsPredictor v_g.1) =
      0 by simp only [advVariationalObj_nonobs_eq_zero, ciSup_const]]
  exact ⟨by norm_num, rfl⟩

end NonObservabilityWitness

end Papers.arxiv_2507_04898

end
