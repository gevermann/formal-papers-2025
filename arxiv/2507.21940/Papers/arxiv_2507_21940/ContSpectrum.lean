module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.GrowthRates
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/-!
# Continuous-Time Dynamical Subspaces and Extended Spectral Theorem

This module develops dynamical stable and unstable subspaces, uniqueness and local constancy of
invariant dichotomy projections on arbitrary real normed spaces, and the finite-dimensional
extended spectral decomposition theorem in $[-\infty, +\infty]$ for continuous-time invertible
whole-line evolution families `IsInvertibleWholeLineEvol Φ` and continuous-time growth rates
`IsContGrowthRate μ`.

## Main declarations

- `contStableSubspace`, `contUnstableSubspace`, `contStableSubspace_mono`,
  `contUnstableSubspace_anti`, `contStableSubspace_map`, `contStableSubspace_eq_range_proj`,
  `contUnstableSubspace_eq_ker_proj`, `contDichotomyProj_eq_of_dichotomy`: dynamical
  characterization of invariant subspaces and uniqueness of dichotomy projections for
  $(\mu, \gamma)$-shifted continuous-time systems (without finite-dimensionality assumptions).
- `contResolventProj`, `contResolventProj_top`, `contResolventProj_bot`,
  `contResolventProj_coe_spec`, `contResolventProj_coe_eq_of_dichotomy`,
  `isOpen_contFiniteResolvent`, `isClosed_contFiniteSpectrum`,
  `exists_ball_contResolventProj_eq`, `contResolventProj_eq_on_connected`: canonical resolvent
  projections on $[-\infty, +\infty]$, topological openness of the finite resolvent set, and
  constancy of projections on connected subsets of the finite resolvent set.
- `contStableFinrank`, `monotone_contStableFinrank`, `contStableFinrank_le`,
  `Icc_subset_contFiniteResolvent_of_finrank_eq`, `contResolventProj_eq_id_iff`,
  `contResolventProj_eq_zero_iff`, `contResolventProj_eq_iff_Icc_subset`,
  `contRange_lt_and_ker_gt_of_not_Icc_subset`, `exists_contExtendedSpectrum_decomposition`:
  finite-dimensional continuous-time extended spectral decomposition theorem into
  $1 \le m \le \dim E$ disjoint closed intervals in $[-\infty, +\infty]$, resolvent-gap
  characterization of equal projections, and strict subspace inclusions across distinct gaps.

## Source correspondence

Corresponds to the continuous-time formulation of Section 2.2 (Spectral Theorem,
`manuscript.tex`, lines 358–417) of `arXiv:2507.21940`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Dynamical subspaces and uniqueness of dichotomy projections -/

section ContinuousSpectralTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-bounded continuous-time subspace `S_{μ,γ}(s)` at time `s : ℝ`. -/
noncomputable def contStableSubspace (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ s : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ t : ℝ, s ≤ t → ‖shiftedEvol Φ μ γ t s v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun t ht ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg c)⟩

/-- Carrier description of `contStableSubspace`. -/
lemma contStableSubspace_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ s : ℝ) :
    (contStableSubspace Φ μ γ s : Set E) =
      {v : E | ∃ C : ℝ, ∀ t : ℝ, s ≤ t → ‖shiftedEvol Φ μ γ t s v‖ ≤ C} := rfl

/-- Membership characterization for `contStableSubspace`. -/
@[simp, grind =]
lemma mem_contStableSubspace_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ s : ℝ} {v : E} :
    v ∈ contStableSubspace Φ μ γ s ↔
      ∃ C : ℝ, ∀ t : ℝ, s ≤ t → ‖shiftedEvol Φ μ γ t s v‖ ≤ C := Iff.rfl

/-- Backward-bounded continuous-time subspace `U_{μ,γ}(s)` at time `s : ℝ`. -/
noncomputable def contUnstableSubspace (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ s : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ t : ℝ, t ≤ s → ‖shiftedEvol Φ μ γ t s v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun t ht ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg c)⟩

/-- Carrier description of `contUnstableSubspace`. -/
lemma contUnstableSubspace_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ s : ℝ) :
    (contUnstableSubspace Φ μ γ s : Set E) =
      {v : E | ∃ C : ℝ, ∀ t : ℝ, t ≤ s → ‖shiftedEvol Φ μ γ t s v‖ ≤ C} := rfl

/-- Membership characterization for `contUnstableSubspace`. -/
@[simp, grind =]
lemma mem_contUnstableSubspace_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ s : ℝ} {v : E} :
    v ∈ contUnstableSubspace Φ μ γ s ↔
      ∃ C : ℝ, ∀ t : ℝ, t ≤ s → ‖shiftedEvol Φ μ γ t s v‖ ≤ C := Iff.rfl

/-- Monotonicity of `contStableSubspace` in `γ`. -/
theorem contStableSubspace_mono (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (s : ℝ) :
    contStableSubspace Φ μ γ₁ s ≤ contStableSubspace Φ μ γ₂ s := by
  rintro v ⟨C, hC⟩; refine ⟨C, fun t hst ↦ ?_⟩
  rw [shiftedEvol_eq_smul_cont Φ hμ γ₂ γ₁ t s, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos t s).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    (hμ.one_le_div hst) (sub_nonpos.mpr hle))).trans (hC t hst)

/-- Antitonicity of `contUnstableSubspace` in `γ`. -/
theorem contUnstableSubspace_anti (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (s : ℝ) :
    contUnstableSubspace Φ μ γ₂ s ≤ contUnstableSubspace Φ μ γ₁ s := by
  rintro v ⟨C, hC⟩; refine ⟨C, fun t hts ↦ ?_⟩
  rw [shiftedEvol_eq_smul_cont Φ hμ γ₁ γ₂ t s, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos t s).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (hμ.div_pos t s).le
    (hμ.div_le_one hts) (sub_nonneg.mpr hle))).trans (hC t hts)

/-- Invariance of `contStableSubspace` under the evolution operator `Φ t s`. -/
lemma contStableSubspace_map {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) (γ t s : ℝ) :
    Submodule.map (Φ t s : E →ₗ[ℝ] E) (contStableSubspace Φ μ γ s) =
      contStableSubspace Φ μ γ t := by
  have hsub : ∀ u w : ℝ, Submodule.map (Φ u w : E →ₗ[ℝ] E)
      (contStableSubspace Φ μ γ w) ≤ contStableSubspace Φ μ γ u := by
    rintro u w _ ⟨v, ⟨C, hC⟩, rfl⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc u w) (hΦ.continuous w v).continuousOn
    set c := (μ w / μ u) ^ (-γ); set r₀ := μ (min u w) / μ w
    have hc : 0 ≤ c := Real.rpow_nonneg (hμ.div_pos w u).le _
    have hr₀ : 0 < r₀ := hμ.div_pos _ w
    refine ⟨c * max C (max 1 (r₀ ^ (-γ)) * max 0 M), fun τ hτ ↦ ?_⟩
    have hrel : shiftedEvol Φ μ γ τ u (Φ u w v) = c • shiftedEvol Φ μ γ τ w v := by
      simp only [c, shiftedEvol_apply, hΦ.comp_apply τ u w v, smul_smul]
      rw [show μ τ / μ u = (μ w / μ u) * (μ τ / μ w) by
          field_simp [hμ.ne_zero w, hμ.ne_zero u],
        Real.mul_rpow (hμ.div_pos w u).le (hμ.div_pos τ w).le]
    rw [ContinuousLinearMap.coe_coe, hrel, norm_smul, Real.norm_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ((le_or_gt w τ).elim (fun h ↦ (hC τ h).trans
      (le_max_left _ _)) fun hτw ↦ ?_) hc
    have hle₀ : r₀ ≤ μ τ / μ w := div_le_div_of_nonneg_right
      (hμ.le_of_le ((min_le_left u w).trans hτ)) (hμ.pos w).le
    have hr : (μ τ / μ w) ^ (-γ) ≤ max 1 (r₀ ^ (-γ)) := (le_or_gt 0 (-γ)).elim
      (fun hp ↦ (Real.rpow_le_one (hr₀.trans_le hle₀).le (hμ.div_le_one hτw.le) hp).trans
        (le_max_left _ _))
      (fun hp ↦ (Real.rpow_le_rpow_of_nonpos hr₀ hle₀ hp.le).trans (le_max_right _ _))
    rw [shiftedEvol_apply, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos τ w).le _)]
    exact (mul_le_mul hr ((hM τ ⟨hτ, hτw.le⟩).trans (le_max_right 0 M)) (norm_nonneg _)
      (le_max_of_le_left zero_le_one)).trans (le_max_right _ _)
  exact le_antisymm (hsub t s)
    fun v hv ↦ ⟨Φ s t v, hsub s t ⟨v, hv, rfl⟩, hΦ.comp_symm_apply t s v⟩

private lemma idempotent_apply_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (x : E) :
    P (P x) = P x := DFunLike.congr_fun hP.eq x

private lemma eq_of_isIdempotentElem_range_ker {P₁ P₂ : E →L[ℝ] E}
    (h₁ : IsIdempotentElem P₁) (h₂ : IsIdempotentElem P₂)
    (hr : LinearMap.range (P₁ : E →ₗ[ℝ] E) = LinearMap.range (P₂ : E →ₗ[ℝ] E))
    (hk : LinearMap.ker (P₁ : E →ₗ[ℝ] E) = LinearMap.ker (P₂ : E →ₗ[ℝ] E)) : P₁ = P₂ := by
  ext x; obtain ⟨y, hy⟩ : P₁ x ∈ LinearMap.range (P₂ : E →ₗ[ℝ] E) := hr ▸ ⟨x, rfl⟩
  change P₂ y = P₁ x at hy
  have h0 : P₂ (x - P₁ x) = 0 := by
    change x - P₁ x ∈ LinearMap.ker (P₂ : E →ₗ[ℝ] E); rw [← hk]
    change P₁ (x - P₁ x) = 0; simp [idempotent_apply_self h₁ x]
  rw [map_sub, ← hy, idempotent_apply_self h₂ y, hy, sub_eq_zero] at h0; exact h0.symm

/-- Dynamical characterization `S_{μ,γ}(s) = range P(s)`. -/
theorem contStableSubspace_eq_range_proj {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {P : ℝ → E →L[ℝ] E} {γ K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) P μ K α β) (s : ℝ) :
    contStableSubspace Φ μ γ s = LinearMap.range (P s : E →ₗ[ℝ] E) := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  ext v; simp only [mem_contStableSubspace_iff, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨v, (sub_eq_zero.mp ?_).symm⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hbw : ∀ t : ℝ, s ≤ t → ‖(ContinuousLinearMap.id ℝ E - P s) v‖ ≤
        (K * μ s ^ β * max 0 C) * (μ t) ^ (-β) := fun t hst ↦ by
      have hcw : ((shiftedEvol Φ μ γ s t).comp
          (ContinuousLinearMap.id ℝ E - P t)) (shiftedEvol Φ μ γ t s v) =
          (ContinuousLinearMap.id ℝ E - P s) v := by
        have hc := DFunLike.congr_fun (hcomm t s) v
        simp only [ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply] at hc ⊢
        rw [hc, ← map_sub (shiftedEvol Φ μ γ t s), shiftedEvol_comp_symm_apply_cont hΦ hμ γ s t]
      have hb := hbwd s t hst
      rw [Real.div_rpow (hμ.pos s).le (hμ.pos t).le, div_eq_mul_inv,
        ← Real.rpow_neg (hμ.pos t).le] at hb
      have hKμ : 0 ≤ K * (μ s ^ β * μ t ^ (-β)) := mul_nonneg (by linarith)
        (mul_nonneg (Real.rpow_nonneg (hμ.pos s).le _) (Real.rpow_nonneg (hμ.pos t).le _))
      calc
        ‖(ContinuousLinearMap.id ℝ E - P s) v‖ = ‖((shiftedEvol Φ μ γ s t).comp
            (ContinuousLinearMap.id ℝ E - P t)) (shiftedEvol Φ μ γ t s v)‖ := by
          rw [hcw]
        _ ≤ ‖(shiftedEvol Φ μ γ s t).comp (ContinuousLinearMap.id ℝ E - P t)‖ *
            ‖shiftedEvol Φ μ γ t s v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * (μ s ^ β * μ t ^ (-β))) * max 0 C :=
          mul_le_mul hb ((hC t hst).trans (le_max_right 0 C)) (norm_nonneg _) hKμ
        _ = (K * μ s ^ β * max 0 C) * (μ t) ^ (-β) := by ring
    have htend : Tendsto (fun t : ℝ ↦ (K * μ s ^ β * max 0 C) * (μ t) ^ (-β)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun t : ℝ ↦ Real.log (μ t)) atTop atTop :=
        Real.tendsto_log_atTop.comp hμ.tendsto_atTop
      have h0 : Tendsto (fun t : ℝ ↦ (μ t) ^ (-β)) atTop (𝓝 0) := by
        have hexp := Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg
          (neg_lt_zero.mpr hβ) hlog)
        exact hexp.congr fun t ↦ (Real.rpow_def_of_pos (hμ.pos t) (-β)).symm
      simpa only [mul_zero] using h0.const_mul (K * μ s ^ β * max 0 C)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend ((eventually_ge_atTop s).mono hbw))
  · subst hx; refine ⟨K * ‖P s x‖, fun t hst ↦ ?_⟩
    have h1 : ‖shiftedEvol Φ μ γ t s (P s x)‖ ≤ (K * (μ t / μ s) ^ α) * ‖P s x‖ := by
      rw [show shiftedEvol Φ μ γ t s (P s x) =
        ((shiftedEvol Φ μ γ t s).comp (P s)) (P s x) by
        simp [idempotent_apply_self (hidem s) x]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hfwd t s hst) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div hst) hα.le)) (norm_nonneg _))

/-- Dynamical characterization `U_{μ,γ}(s) = ker P(s)`. -/
theorem contUnstableSubspace_eq_ker_proj {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {P : ℝ → E →L[ℝ] E} {γ K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) P μ K α β) (s : ℝ) :
    contUnstableSubspace Φ μ γ s = LinearMap.ker (P s : E →ₗ[ℝ] E) := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  ext v; simp only [mem_contUnstableSubspace_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hPv ↦ ⟨K * ‖v‖, fun t hts ↦ ?_⟩⟩
  · have hbp : ∀ t : ℝ, t ≤ s → ‖P s v‖ ≤ (K * μ s ^ α * max 0 C) * (μ t) ^ (-α) :=
        fun t hts ↦ by
      have hcz : ((shiftedEvol Φ μ γ s t).comp (P t))
          (shiftedEvol Φ μ γ t s v) = P s v := by
        have hc := DFunLike.congr_fun (hcomm t s) v
        simp only [ContinuousLinearMap.comp_apply] at hc ⊢
        rw [hc]; exact shiftedEvol_comp_symm_apply_cont hΦ hμ γ s t (P s v)
      have hf := hfwd s t hts
      rw [Real.div_rpow (hμ.pos s).le (hμ.pos t).le, div_eq_mul_inv,
        ← Real.rpow_neg (hμ.pos t).le] at hf
      have hKμ : 0 ≤ K * (μ s ^ α * μ t ^ (-α)) := mul_nonneg (by linarith)
        (mul_nonneg (Real.rpow_nonneg (hμ.pos s).le _) (Real.rpow_nonneg (hμ.pos t).le _))
      calc
        ‖P s v‖ = ‖((shiftedEvol Φ μ γ s t).comp (P t))
            (shiftedEvol Φ μ γ t s v)‖ := by rw [hcz]
        _ ≤ ‖(shiftedEvol Φ μ γ s t).comp (P t)‖ *
            ‖shiftedEvol Φ μ γ t s v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * (μ s ^ α * μ t ^ (-α))) * max 0 C :=
          mul_le_mul hf ((hC t hts).trans (le_max_right 0 C)) (norm_nonneg _) hKμ
        _ = (K * μ s ^ α * max 0 C) * (μ t) ^ (-α) := by ring
    have htend : Tendsto (fun t : ℝ ↦ (K * μ s ^ α * max 0 C) * (μ t) ^ (-α))
        atBot (𝓝 0) := by
      have hpos_α : 0 < -α := neg_pos.mpr hα
      have hlog : Tendsto (fun t : ℝ ↦ Real.log (μ t)) atBot atBot :=
        Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hμ.tendsto_atBot (Eventually.of_forall hμ.pos))
      have h0 : Tendsto (fun t : ℝ ↦ (μ t) ^ (-α)) atBot (𝓝 0) := by
        have hexp := Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hpos_α hlog)
        exact hexp.congr fun t ↦ (Real.rpow_def_of_pos (hμ.pos t) (-α)).symm
      simpa only [mul_zero] using h0.const_mul (K * μ s ^ α * max 0 C)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend ((eventually_le_atBot s).mono hbp))
  · have h1 : ‖shiftedEvol Φ μ γ t s v‖ ≤ (K * (μ t / μ s) ^ β) * ‖v‖ := by
      rw [show shiftedEvol Φ μ γ t s v =
        ((shiftedEvol Φ μ γ t s).comp (ContinuousLinearMap.id ℝ E - P s)) v by
        simp [hPv]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbwd t s hts) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one (hμ.div_pos t s).le (hμ.div_le_one hts) hβ.le)) (norm_nonneg _))

/-- Uniqueness of the invariant projection witnessing `HasContUniformZMuDichotomyWith` for any
`(μ, γ)`-shifted continuous-time system. -/
theorem contDichotomyProj_eq_of_dichotomy {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {P₁ P₂ : ℝ → E →L[ℝ] E} {γ K₁ α₁ β₁ K₂ α₂ β₂ : ℝ}
    (h₁ : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) P₁ μ K₁ α₁ β₁)
    (h₂ : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) P₂ μ K₂ α₂ β₂) :
    P₁ = P₂ :=
  funext fun s ↦ eq_of_isIdempotentElem_range_ker
    ((hasContUniformZMuDichotomyWith_iff.mp h₁).2.2.2.1 s)
    ((hasContUniformZMuDichotomyWith_iff.mp h₂).2.2.2.1 s)
    (by rw [← contStableSubspace_eq_range_proj hΦ hμ h₁ s,
      contStableSubspace_eq_range_proj hΦ hμ h₂ s])
    (by rw [← contUnstableSubspace_eq_ker_proj hΦ hμ h₁ s,
      contUnstableSubspace_eq_ker_proj hΦ hμ h₂ s])

/-- Canonical resolvent projection `P_γ : ℝ → E →L[ℝ] E` on `contExtendedResolvent Φ μ`,
returning `id` at `⊤`, `0` at `⊥`, and the unique dichotomy projector at finite `γ ∈ ℝ`. -/
noncomputable def contResolventProj (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    EReal → ℝ → E →L[ℝ] E
  | ⊥ => 0
  | ⊤ => fun _ ↦ ContinuousLinearMap.id ℝ E
  | (r : ℝ) => by
    classical
    exact if h : HasContUniformZMuDichotomy (shiftedEvol Φ μ r) μ then
      (hasContUniformZMuDichotomy_iff.mp h).choose
    else 0

/-- At `⊤`, `contResolventProj` is the identity projection family. -/
@[simp, grind =]
lemma contResolventProj_top (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    contResolventProj Φ μ ⊤ = fun _ ↦ ContinuousLinearMap.id ℝ E := rfl

/-- At `⊥`, `contResolventProj` is the zero projection family. -/
@[simp, grind =]
lemma contResolventProj_bot (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    contResolventProj Φ μ ⊥ = 0 := rfl

/-- For `r ∈ contFiniteResolvent Φ μ`, `contResolventProj Φ μ (r : EReal)` witnesses a
continuous-time uniform `μ`-dichotomy of `shiftedEvol Φ μ r`. -/
lemma contResolventProj_coe_spec {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ contFiniteResolvent Φ μ) :
    ∃ K α β : ℝ, HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
      (contResolventProj Φ μ (r : EReal)) μ K α β := by
  classical
  have h := hasContUniformZMuDichotomy_iff.mp (mem_contFiniteResolvent_iff.mp hr)
  have heq : contResolventProj Φ μ (r : EReal) = h.choose := by
    change (if h' : HasContUniformZMuDichotomy (shiftedEvol Φ μ r) μ then
      (hasContUniformZMuDichotomy_iff.mp h').choose else 0) = h.choose
    rw [dite_eq_left_of_eq_true (eq_true (mem_contFiniteResolvent_iff.mp hr))]
  rw [heq]; exact h.choose_spec

/-- Any invariant projection witnessing `HasContUniformZMuDichotomyWith` at `r` coincides with
`contResolventProj Φ μ (r : EReal)`. -/
lemma contResolventProj_coe_eq_of_dichotomy {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {P : ℝ → E →L[ℝ] E} {r K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r) P μ K α β) :
    contResolventProj Φ μ (r : EReal) = P :=
  let ⟨_, _, _, hd'⟩ := contResolventProj_coe_spec
    (mem_contFiniteResolvent_iff.mpr ⟨P, K, α, β, hd⟩)
  contDichotomyProj_eq_of_dichotomy hΦ hμ hd' hd

/-- `contFiniteResolvent Φ μ` is open in `ℝ`. -/
theorem isOpen_contFiniteResolvent (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) : IsOpen (contFiniteResolvent Φ μ) :=
  Metric.isOpen_iff.mpr fun γ₀ hγ₀ ↦ by
    obtain ⟨P, K, α, β, hd⟩ :=
      hasContUniformZMuDichotomy_iff.mp (mem_contFiniteResolvent_iff.mp hγ₀)
    have hα : α < 0 := hd.2.1
    have hβ : 0 < β := hd.2.2.1
    exact ⟨min (-α) β, lt_min (neg_pos.mpr hα) hβ, fun γ hγ ↦
      mem_contFiniteResolvent_iff.mpr ⟨P, K, α + γ₀ - γ, β + γ₀ - γ,
        hd.shifted_of_abs_sub_lt hμ (by simpa [Real.dist_eq] using hγ)⟩⟩

/-- `contFiniteSpectrum Φ μ` is closed in `ℝ`. -/
theorem isClosed_contFiniteSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) : IsClosed (contFiniteSpectrum Φ μ) :=
  (contFiniteSpectrum_eq_compl Φ μ).symm ▸
    (isOpen_contFiniteResolvent Φ hμ).isClosed_compl

/-- Local constancy of `contResolventProj` on a small ball around `γ₀ ∈ contFiniteResolvent Φ μ`. -/
lemma exists_ball_contResolventProj_eq {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {γ₀ : ℝ} (hγ₀ : γ₀ ∈ contFiniteResolvent Φ μ) :
    ∃ δ > 0, ∀ γ : ℝ, |γ - γ₀| < δ → γ ∈ contFiniteResolvent Φ μ ∧
      contResolventProj Φ μ (γ : EReal) = contResolventProj Φ μ (γ₀ : EReal) := by
  obtain ⟨K, α, β, hd₀⟩ := contResolventProj_coe_spec hγ₀
  have hα : α < 0 := hd₀.2.1
  have hβ : 0 < β := hd₀.2.2.1
  refine ⟨min (-α) β, lt_min (neg_pos.mpr hα) hβ, fun γ hdist ↦ ?_⟩
  have hd := hd₀.shifted_of_abs_sub_lt hμ hdist
  exact ⟨mem_contFiniteResolvent_iff.mpr ⟨_, _, _, _, hd⟩,
    contResolventProj_coe_eq_of_dichotomy hΦ hμ hd⟩

/-- Constancy of `contResolventProj` on any preconnected subset of `contFiniteResolvent Φ μ`. -/
theorem contResolventProj_eq_on_connected {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {S : Set ℝ} (hS : IsPreconnected S) (hsub : S ⊆ contFiniteResolvent Φ μ)
    {γ₁ γ₂ : ℝ} (h₁ : γ₁ ∈ S) (h₂ : γ₂ ∈ S) :
    contResolventProj Φ μ (γ₁ : EReal) = contResolventProj Φ μ (γ₂ : EReal) := by
  set ρ := contFiniteResolvent Φ μ
  set P₀ := contResolventProj Φ μ (γ₁ : EReal)
  have hA : IsOpen {γ ∈ ρ | contResolventProj Φ μ (γ : EReal) = P₀} :=
    Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, heq₀⟩ ↦
      let ⟨δ, hδ, hb⟩ := exists_ball_contResolventProj_eq hΦ hμ hρ₀
      ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
        ⟨hρ, heq.trans heq₀⟩⟩
  have hB : IsOpen {γ ∈ ρ | contResolventProj Φ μ (γ : EReal) ≠ P₀} :=
    Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, hne₀⟩ ↦
      let ⟨δ, hδ, hb⟩ := exists_ball_contResolventProj_eq hΦ hμ hρ₀
      ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
        ⟨hρ, heq.symm ▸ hne₀⟩⟩
  by_contra hne
  obtain ⟨_, -, hA', hB'⟩ := hS _ _ hA hB
    (fun γ hγ ↦ (em _).imp (fun h ↦ ⟨hsub hγ, h⟩) (fun h ↦ ⟨hsub hγ, h⟩))
    ⟨γ₁, h₁, hsub h₁, rfl⟩ ⟨γ₂, h₂, hsub h₂, Ne.symm hne⟩
  exact hB'.2 hA'.2

end ContinuousSpectralTheory

/-! ### 2. Finite-dimensional spectral decomposition and gap properties -/

section FiniteDimensionalContinuousSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dimension of the continuous-time stable subspace `S_{μ,γ}(0)` at time `0`. -/
noncomputable def contStableFinrank (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ : ℝ) : ℕ := Module.finrank ℝ (contStableSubspace Φ μ γ 0)

/-- Definitional unfolding of `contStableFinrank`. -/
lemma contStableFinrank_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ : ℝ) :
    contStableFinrank Φ μ γ = Module.finrank ℝ (contStableSubspace Φ μ γ 0) := rfl

private lemma finrank_range_contResolventProj_eq {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {r : ℝ} (hr : r ∈ contFiniteResolvent Φ μ) (s : ℝ) :
    Module.finrank ℝ (LinearMap.range (contResolventProj Φ μ (r : EReal) s : E →ₗ[ℝ] E)) =
      contStableFinrank Φ μ r := by
  obtain ⟨_, _, _, hd⟩ := contResolventProj_coe_spec hr
  rw [← contStableSubspace_eq_range_proj hΦ hμ hd s,
    ← contStableSubspace_map hΦ hμ r s 0, contStableFinrank_def]
  exact ((LinearEquiv.ofBijective (Φ s 0 : E →ₗ[ℝ] E) (hΦ.bijective s 0)).submoduleMap
    (contStableSubspace Φ μ r 0)).finrank_eq.symm

private lemma isOpen_contStableFinrank_level {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    (k : ℕ) :
    IsOpen {r ∈ contFiniteResolvent Φ μ | contStableFinrank Φ μ r = k} :=
  Metric.isOpen_iff.mpr fun r₀ ⟨hρ₀, hdim₀⟩ ↦
    let ⟨δ, hδ, hb⟩ := exists_ball_contResolventProj_eq hΦ hμ hρ₀
    ⟨δ, hδ, fun r hr ↦ let ⟨hρ, heq⟩ := hb r (by simpa [Real.dist_eq] using hr)
      ⟨hρ, by rw [← finrank_range_contResolventProj_eq hΦ hμ hρ 0, heq,
        finrank_range_contResolventProj_eq hΦ hμ hρ₀ 0, hdim₀]⟩⟩

/-- Monotonicity of `γ ↦ dim S_{μ,γ}(0)` in finite dimensions. -/
theorem monotone_contStableFinrank [FiniteDimensional ℝ E] (Φ : ℝ → ℝ → E →L[ℝ] E)
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) : Monotone (contStableFinrank Φ μ) :=
  fun _ _ hle ↦ Submodule.finrank_mono (contStableSubspace_mono Φ hμ hle 0)

/-- Upper bound `contStableFinrank Φ μ γ ≤ dim E` in finite dimensions. -/
lemma contStableFinrank_le [FiniteDimensional ℝ E] (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) (γ : ℝ) : contStableFinrank Φ μ γ ≤ Module.finrank ℝ E :=
  Submodule.finrank_le _

/-- Gap-filling theorem: if `γ₁ ≤ γ₂` lie in `contFiniteResolvent Φ μ` with the same
stable dimension, then `[γ₁, γ₂] ⊆ contFiniteResolvent Φ μ`. -/
theorem Icc_subset_contFiniteResolvent_of_finrank_eq [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h₁ : γ₁ ∈ contFiniteResolvent Φ μ) (h₂ : γ₂ ∈ contFiniteResolvent Φ μ)
    (hdim : contStableFinrank Φ μ γ₁ = contStableFinrank Φ μ γ₂) :
    Icc γ₁ γ₂ ⊆ contFiniteResolvent Φ μ := by
  obtain ⟨K₁, α₁, β₁, hd₁⟩ := contResolventProj_coe_spec h₁
  obtain ⟨K₂, α₂, β₂, hd₂⟩ := contResolventProj_coe_spec h₂
  have hP_eq : contResolventProj Φ μ (γ₁ : EReal) =
      contResolventProj Φ μ (γ₂ : EReal) := funext fun s ↦
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker
      (contResolventProj Φ μ (γ₁ : EReal) s : E →ₗ[ℝ] E)
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker
      (contResolventProj Φ μ (γ₂ : EReal) s : E →ₗ[ℝ] E)
    have hfr₁ := finrank_range_contResolventProj_eq hΦ hμ h₁ s
    have hfr₂ := finrank_range_contResolventProj_eq hΦ hμ h₂ s
    eq_of_isIdempotentElem_range_ker
      ((hasContUniformZMuDichotomyWith_iff.mp hd₁).2.2.2.1 s)
      ((hasContUniformZMuDichotomyWith_iff.mp hd₂).2.2.2.1 s)
      (Submodule.eq_of_le_of_finrank_eq
        (by rw [← contStableSubspace_eq_range_proj hΦ hμ hd₁ s,
          ← contStableSubspace_eq_range_proj hΦ hμ hd₂ s]
            exact contStableSubspace_mono Φ hμ hle s) (by omega))
      (Submodule.eq_of_le_of_finrank_eq
        (by rw [← contUnstableSubspace_eq_ker_proj hΦ hμ hd₂ s,
          ← contUnstableSubspace_eq_ker_proj hΦ hμ hd₁ s]
            exact contUnstableSubspace_anti Φ hμ hle s) (by omega)).symm
  rw [← hP_eq] at hd₂
  rcases hasContUniformZMuDichotomyWith_iff.mp hd₁ with ⟨hK₁, hα₁, -, hidem₁, hcomm₁, hfwd₁, -⟩
  rcases hasContUniformZMuDichotomyWith_iff.mp hd₂ with ⟨hK₂, -, hβ₂, -, -, -, hbwd₂⟩
  have hbd : ∀ (γ₀ γ t s K₀ p : ℝ) (Q : E →L[ℝ] E), (μ t / μ s) ^ (γ₀ - γ) ≤ 1 →
      K₀ ≤ max K₁ K₂ →
      ‖(shiftedEvol Φ μ γ₀ t s).comp Q‖ ≤ K₀ * (μ t / μ s) ^ p →
      ‖(shiftedEvol Φ μ γ t s).comp Q‖ ≤ max K₁ K₂ * (μ t / μ s) ^ p :=
      fun γ₀ γ t s K₀ p Q hr hK hQ ↦ by
    have hdiv := (hμ.div_pos t s).le
    rw [shiftedEvol_eq_smul_cont Φ hμ γ γ₀ t s, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv _)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hQ).trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hdiv _))
  intro γ ⟨hγ₁, hγ₂⟩
  exact mem_contFiniteResolvent_iff.mpr ⟨_, max K₁ K₂, α₁, β₂,
    hasContUniformZMuDichotomyWith_iff.mpr ⟨hK₁.trans (le_max_left _ _), hα₁, hβ₂, hidem₁,
      fun t s ↦ by rw [shiftedEvol_eq_smul_cont Φ hμ γ γ₁ t s,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm₁ t s],
      fun t s hst ↦ hbd γ₁ γ t s K₁ α₁ _ (Real.rpow_le_one_of_one_le_of_nonpos
        (hμ.one_le_div hst) (sub_nonpos.mpr hγ₁)) (le_max_left _ _) (hfwd₁ t s hst),
      fun t s hts ↦ hbd γ₂ γ t s K₂ β₂ _ (Real.rpow_le_one (hμ.div_pos t s).le
        (hμ.div_le_one hts) (sub_nonneg.mpr hγ₂)) (le_max_right _ _) (hbwd₂ t s hts)⟩⟩

private lemma exists_shift_mem_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ δ > 0, x - δ ∈ U ∧ x + δ ∈ U :=
  let ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
  ⟨ε / 2, half_pos hε,
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε),
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε)⟩

/-- Characterization of when the finite resolvent projection equals the identity. -/
theorem contResolventProj_eq_id_iff [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {r : ℝ} (hr : r ∈ contFiniteResolvent Φ μ) :
    contResolventProj Φ μ (r : EReal) = (fun _ ↦ ContinuousLinearMap.id ℝ E) ↔
      contStableFinrank Φ μ r = Module.finrank ℝ E := by
  constructor
  · intro h
    rw [← finrank_range_contResolventProj_eq hΦ hμ hr 0, h]
    change Module.finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) = Module.finrank ℝ E
    rw [LinearMap.range_id, finrank_top]
  · intro hdim
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    have hr0 : LinearMap.range (contResolventProj Φ μ (r : EReal) 0 : E →ₗ[ℝ] E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_range_contResolventProj_eq hΦ hμ hr 0).trans hdim)
    have hP0 : contResolventProj Φ μ (r : EReal) 0 = ContinuousLinearMap.id ℝ E := by
      ext x
      have hx : x ∈ LinearMap.range (contResolventProj Φ μ (r : EReal) 0 : E →ₗ[ℝ] E) := by
        rw [hr0]; trivial
      rcases hx with ⟨y, hy⟩
      have hidem := (hasContUniformZMuDichotomyWith_iff.mp hd).2.2.2.1 0
      change contResolventProj Φ μ (r : EReal) 0 y = x at hy
      rw [← hy, idempotent_apply_self hidem y, hy]; rfl
    ext s v
    have hcomm := DFunLike.congr_fun
      ((hasContUniformZMuDichotomyWith_iff.mp hd).2.2.2.2.1 s 0) (Φ 0 s v)
    simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, map_smul, hP0,
      ContinuousLinearMap.id_apply, hΦ.comp_symm_apply s 0 v] at hcomm
    have hc : (μ s / μ 0) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos s 0) _).ne'
    exact smul_right_injective E hc hcomm

/-- Characterization of when the finite resolvent projection vanishes identically. -/
theorem contResolventProj_eq_zero_iff [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {r : ℝ} (hr : r ∈ contFiniteResolvent Φ μ) :
    contResolventProj Φ μ (r : EReal) = 0 ↔ contStableFinrank Φ μ r = 0 := by
  constructor
  · intro h
    rw [← finrank_range_contResolventProj_eq hΦ hμ hr 0, h]
    simp
  · intro hdim
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    have hr0 : LinearMap.range (contResolventProj Φ μ (r : EReal) 0 : E →ₗ[ℝ] E) = ⊥ :=
      Submodule.finrank_eq_zero.mp
        ((finrank_range_contResolventProj_eq hΦ hμ hr 0).trans hdim)
    have hP0 : contResolventProj Φ μ (r : EReal) 0 = 0 := by
      ext x
      have hx : contResolventProj Φ μ (r : EReal) 0 x ∈ (⊥ : Submodule ℝ E) :=
        hr0 ▸ LinearMap.mem_range_self _ x
      simpa using hx
    ext s v
    have hcomm := DFunLike.congr_fun
      ((hasContUniformZMuDichotomyWith_iff.mp hd).2.2.2.2.1 s 0) (Φ 0 s v)
    simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, map_smul, hP0,
      zero_apply, hΦ.comp_symm_apply s 0 v] at hcomm
    have hcomm' : (μ s / μ 0) ^ (-r) • (contResolventProj Φ μ (r : EReal) s) v =
        (μ s / μ 0) ^ (-r) • ((0 : ℝ → E →L[ℝ] E) s v) := by
      simpa using hcomm
    have hc : (μ s / μ 0) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos s 0) _).ne'
    exact smul_right_injective E hc hcomm'

private lemma dichotomy_zero_of_le {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {r a K α β : ℝ} (har : a ≤ r)
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r) 0 μ K α β) :
    HasContUniformZMuDichotomyWith (shiftedEvol Φ μ a) 0 μ K (-1) β := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
  refine hasContUniformZMuDichotomyWith_zero hμ hK hβ fun t s hts ↦ ?_
  have hle : (μ t / μ s) ^ (r - a) ≤ 1 :=
    Real.rpow_le_one (hμ.div_pos t s).le (hμ.div_le_one hts) (sub_nonneg.mpr har)
  have hdiv : (μ t / μ s) ^ (r - a) * (K * (μ t / μ s) ^ β) ≤ K * (μ t / μ s) ^ β := by
    simpa using mul_le_mul_of_nonneg_right hle
      (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos t s).le _))
  have h1 := norm_shiftedEvol_comp_le_cont hμ (γ := a) (Q := ContinuousLinearMap.id ℝ E)
    (by simpa using hbwd t s hts)
  have h2 : ‖shiftedEvol Φ μ a t s‖ ≤ K * (μ t / μ s) ^ (β + (r - a)) := by
    simpa [add_sub_assoc] using h1
  rw [Real.rpow_add (hμ.div_pos t s)] at h2
  exact h2.trans (le_of_eq_of_le (by ring) hdiv)

private lemma dichotomy_id_of_le {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {r b K α β : ℝ} (hrb : r ≤ b)
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    HasContUniformZMuDichotomyWith (shiftedEvol Φ μ b)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α 1 := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
  refine hasContUniformZMuDichotomyWith_id hμ hK hα fun t s hst ↦ ?_
  have hle : (μ t / μ s) ^ (r - b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div hst) (sub_nonpos.mpr hrb)
  have hdiv : (μ t / μ s) ^ (r - b) * (K * (μ t / μ s) ^ α) ≤ K * (μ t / μ s) ^ α := by
    simpa using mul_le_mul_of_nonneg_right hle
      (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos t s).le _))
  have h1 := norm_shiftedEvol_comp_le_cont hμ (γ := b) (Q := ContinuousLinearMap.id ℝ E)
    (by simpa using hfwd t s hst)
  have h2 : ‖shiftedEvol Φ μ b t s‖ ≤ K * (μ t / μ s) ^ (α + (r - b)) := by
    simpa [add_sub_assoc] using h1
  rw [Real.rpow_add (hμ.div_pos t s)] at h2
  exact h2.trans (le_of_eq_of_le (by ring) hdiv)

/-- Extended gap-constancy theorem: for `γ, ζ ∈ contExtendedResolvent Φ μ` with `γ < ζ`,
`contResolventProj Φ μ ζ = contResolventProj Φ μ γ` iff `[γ, ζ] ⊆ contExtendedResolvent Φ μ`. -/
theorem contResolventProj_eq_iff_Icc_subset [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {γ ζ : EReal}
    (hγ : γ ∈ contExtendedResolvent Φ μ) (hζ : ζ ∈ contExtendedResolvent Φ μ) (hlt : γ < ζ) :
    contResolventProj Φ μ ζ = contResolventProj Φ μ γ ↔
      Icc γ ζ ⊆ contExtendedResolvent Φ μ := by
  have hid_ne_zero : (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ E) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (by simpa using DFunLike.congr_fun h0 v)
  have hIcc_coe_top : ∀ r : ℝ, r ∈ contFiniteResolvent Φ μ →
      contResolventProj Φ μ (r : EReal) = (fun _ ↦ ContinuousLinearMap.id ℝ E) →
      Icc (r : EReal) ⊤ ⊆ contExtendedResolvent Φ μ := fun r hr heq x hx ↦ by
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    rw [heq] at hd
    exact Ici_subset_contExtendedResolvent_of_id hμ hd hx.1
  have hIcc_bot_coe : ∀ r : ℝ, r ∈ contFiniteResolvent Φ μ →
      contResolventProj Φ μ (r : EReal) = 0 →
      Icc ⊥ (r : EReal) ⊆ contExtendedResolvent Φ μ := fun r hr heq x hx ↦ by
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    rw [heq] at hd
    exact Iic_subset_contExtendedResolvent_of_zero hμ hd hx.2
  cases γ with
  | bot =>
    cases ζ with
    | bot => exact absurd hlt (lt_irrefl ⊥)
    | top =>
      refine ⟨fun h ↦ by
        simp only [contResolventProj_top, contResolventProj_bot] at h
        exact absurd h hid_ne_zero,
        fun hsub ↦ ?_⟩
      exfalso
      obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hasContExtendedDichotomy_bot_iff.mp
        (mem_contExtendedResolvent_iff.mp hγ)
      obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hasContExtendedDichotomy_top_iff.mp
        (mem_contExtendedResolvent_iff.mp hζ)
      set a := min r₁ (min r₂ 0)
      set b := max r₁ (max r₂ 0)
      have hab : a ≤ b := ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      have hsub' : Icc a b ⊆ contFiniteResolvent Φ μ := fun x _ ↦
        hsub (show (x : EReal) ∈ Icc ⊥ ⊤ from ⟨bot_le, le_top⟩)
      have hPeq := contResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      have hPa : contResolventProj Φ μ (a : EReal) = 0 :=
        contResolventProj_coe_eq_of_dichotomy hΦ hμ
          (dichotomy_zero_of_le hμ (min_le_left r₁ _) hd₁)
      have hPb : contResolventProj Φ μ (b : EReal) =
          (fun _ ↦ ContinuousLinearMap.id ℝ E) :=
        contResolventProj_coe_eq_of_dichotomy hΦ hμ
          (dichotomy_id_of_le hμ ((le_max_left _ _).trans (le_max_right _ _)) hd₂)
      exact hid_ne_zero (hPb.symm.trans (hPeq.symm.trans hPa))
    | coe z =>
      constructor
      · intro h
        rw [contResolventProj_bot] at h
        exact hIcc_bot_coe z hζ h
      · intro hsub
        obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hasContExtendedDichotomy_bot_iff.mp
          (mem_contExtendedResolvent_iff.mp hγ)
        set a := min r₁ z
        have haz : a ≤ z := min_le_right _ _
        have har : a ≤ r₁ := min_le_left _ _
        have hsub' : Icc a z ⊆ contFiniteResolvent Φ μ := fun x ⟨_, hx2⟩ ↦
          hsub ⟨bot_le, EReal.coe_le_coe_iff.mpr hx2⟩
        have hPeq := contResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
          (left_mem_Icc.mpr haz) (right_mem_Icc.mpr haz)
        have hPa : contResolventProj Φ μ (a : EReal) = 0 :=
          contResolventProj_coe_eq_of_dichotomy hΦ hμ (dichotomy_zero_of_le hμ har hd₁)
        rw [contResolventProj_bot, ← hPeq, hPa]
  | top => exact absurd hlt (not_lt.mpr le_top)
  | coe g =>
    cases ζ with
    | bot => exact absurd hlt (not_lt.mpr bot_le)
    | top =>
      constructor
      · intro h
        rw [contResolventProj_top] at h
        exact hIcc_coe_top g hγ h.symm
      · intro hsub
        obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hasContExtendedDichotomy_top_iff.mp
          (mem_contExtendedResolvent_iff.mp hζ)
        set b := max g r₂
        have hgb : g ≤ b := le_max_left _ _
        have hrb : r₂ ≤ b := le_max_right _ _
        have hsub' : Icc g b ⊆ contFiniteResolvent Φ μ := fun x ⟨hx1, _⟩ ↦
          hsub ⟨EReal.coe_le_coe_iff.mpr hx1, le_top⟩
        have hPeq := contResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
          (left_mem_Icc.mpr hgb) (right_mem_Icc.mpr hgb)
        have hPb : contResolventProj Φ μ (b : EReal) =
            (fun _ ↦ ContinuousLinearMap.id ℝ E) :=
          contResolventProj_coe_eq_of_dichotomy hΦ hμ (dichotomy_id_of_le hμ hrb hd₂)
        rw [contResolventProj_top, hPeq, hPb]
    | coe z =>
      have hgz : g ≤ z := (EReal.coe_lt_coe_iff.mp hlt).le
      constructor
      · intro h
        have hdim : contStableFinrank Φ μ g = contStableFinrank Φ μ z := by
          rw [← finrank_range_contResolventProj_eq hΦ hμ hγ 0, ← h,
            finrank_range_contResolventProj_eq hΦ hμ hζ 0]
        intro x hx
        cases x with
        | bot => exact absurd hx.1 (not_le.mpr (EReal.bot_lt_coe g))
        | top => exact absurd hx.2 (not_le.mpr (EReal.coe_lt_top z))
        | coe y =>
          exact Icc_subset_contFiniteResolvent_of_finrank_eq hΦ hμ hgz hγ hζ hdim
            ⟨EReal.coe_le_coe_iff.mp hx.1, EReal.coe_le_coe_iff.mp hx.2⟩
      · intro hsub
        have hsub' : Icc g z ⊆ contFiniteResolvent Φ μ := fun y ⟨hy1, hy2⟩ ↦
          hsub ⟨EReal.coe_le_coe_iff.mpr hy1, EReal.coe_le_coe_iff.mpr hy2⟩
        exact (contResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
          (left_mem_Icc.mpr hgz) (right_mem_Icc.mpr hgz)).symm

/-- Strict inclusion of stable ranges and unstable kernels across distinct spectral gaps:
if `γ < ζ` lie in `contExtendedResolvent Φ μ` and `¬ [γ, ζ] ⊆ contExtendedResolvent Φ μ`, then
`range (P_γ s) < range (P_ζ s)` and `ker (P_ζ s) < ker (P_γ s)` for every `s : ℝ`. -/
theorem contRange_lt_and_ker_gt_of_not_Icc_subset [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {γ ζ : EReal}
    (hγ : γ ∈ contExtendedResolvent Φ μ) (hζ : ζ ∈ contExtendedResolvent Φ μ) (hlt : γ < ζ)
    (hnot : ¬ Icc γ ζ ⊆ contExtendedResolvent Φ μ) (s : ℝ) :
    LinearMap.range (contResolventProj Φ μ γ s : E →ₗ[ℝ] E) <
        LinearMap.range (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E) ∧
      LinearMap.ker (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E) <
        LinearMap.ker (contResolventProj Φ μ γ s : E →ₗ[ℝ] E) := by
  have hPne : contResolventProj Φ μ ζ ≠ contResolventProj Φ μ γ := fun h ↦
    hnot ((contResolventProj_eq_iff_Icc_subset hΦ hμ hγ hζ hlt).mp h)
  have hle_rk : ∀ (g z : EReal), g ∈ contExtendedResolvent Φ μ → z ∈ contExtendedResolvent Φ μ →
      g ≤ z →
      LinearMap.range (contResolventProj Φ μ g s : E →ₗ[ℝ] E) ≤
        LinearMap.range (contResolventProj Φ μ z s : E →ₗ[ℝ] E) ∧
      LinearMap.ker (contResolventProj Φ μ z s : E →ₗ[ℝ] E) ≤
        LinearMap.ker (contResolventProj Φ μ g s : E →ₗ[ℝ] E) := by
    intro g z hg hz hgz
    cases g with
    | bot =>
      simp only [contResolventProj_bot, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero,
        LinearMap.range_zero, LinearMap.ker_zero]
      exact ⟨bot_le, le_top⟩
    | top =>
      have hz_top : z = ⊤ := top_unique hgz
      subst hz_top; exact ⟨le_rfl, le_rfl⟩
    | coe g' =>
      cases z with
      | bot => exact absurd hgz (not_le.mpr (EReal.bot_lt_coe g'))
      | top =>
        simp only [contResolventProj_top]
        change LinearMap.range _ ≤ LinearMap.range (LinearMap.id : E →ₗ[ℝ] E) ∧
          LinearMap.ker (LinearMap.id : E →ₗ[ℝ] E) ≤ LinearMap.ker _
        rw [LinearMap.range_id, LinearMap.ker_id]; exact ⟨le_top, bot_le⟩
      | coe z' =>
        have hg'z' : g' ≤ z' := EReal.coe_le_coe_iff.mp hgz
        obtain ⟨_, _, _, hd_g⟩ := contResolventProj_coe_spec hg
        obtain ⟨_, _, _, hd_z⟩ := contResolventProj_coe_spec hz
        rw [← contStableSubspace_eq_range_proj hΦ hμ hd_g s,
          ← contStableSubspace_eq_range_proj hΦ hμ hd_z s,
          ← contUnstableSubspace_eq_ker_proj hΦ hμ hd_g s,
          ← contUnstableSubspace_eq_ker_proj hΦ hμ hd_z s]
        exact ⟨contStableSubspace_mono Φ hμ hg'z' s, contUnstableSubspace_anti Φ hμ hg'z' s⟩
  have ⟨hRle, hKle⟩ := hle_rk γ ζ hγ hζ hlt.le
  have hidem_of_mem : ∀ w ∈ contExtendedResolvent Φ μ,
      IsIdempotentElem (contResolventProj Φ μ w s) := fun w hw ↦ by
    cases w with
    | bot => simp [IsIdempotentElem]
    | top => rw [contResolventProj_top]; exact ContinuousLinearMap.id_comp _
    | coe w' =>
      obtain ⟨_, _, _, hdw⟩ := contResolventProj_coe_spec hw
      exact (hasContUniformZMuDichotomyWith_iff.mp hdw).2.2.2.1 s
  have hcomm_of_mem : ∀ w ∈ contExtendedResolvent Φ μ, ∀ t u : ℝ,
      (contResolventProj Φ μ w t).comp (Φ t u) =
        (Φ t u).comp (contResolventProj Φ μ w u) := fun w hw t u ↦ by
    cases w with
    | bot => simp
    | top => simp
    | coe w' =>
      obtain ⟨_, _, _, hdw⟩ := contResolventProj_coe_spec hw
      have hc := (hasContUniformZMuDichotomyWith_iff.mp hdw).2.2.2.2.1 t u
      ext x
      have hx := DFunLike.congr_fun hc x
      simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, map_smul] at hx ⊢
      have hne : (μ t / μ u) ^ (-w') ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos t u) _).ne'
      exact smul_right_injective E hne hx
  have hneq_s : contResolventProj Φ μ γ s ≠ contResolventProj Φ μ ζ s := by
    intro heq
    apply hPne
    ext t x
    have hcγ := DFunLike.congr_fun (hcomm_of_mem γ hγ t s) (Φ s t x)
    have hcζ := DFunLike.congr_fun (hcomm_of_mem ζ hζ t s) (Φ s t x)
    simp only [ContinuousLinearMap.comp_apply, hΦ.comp_symm_apply t s x] at hcγ hcζ
    rw [hcζ, hcγ, heq]
  have hRne : LinearMap.range (contResolventProj Φ μ γ s : E →ₗ[ℝ] E) ≠
      LinearMap.range (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E) := by
    intro hReq
    have hfr1 := LinearMap.finrank_range_add_finrank_ker
      (contResolventProj Φ μ γ s : E →ₗ[ℝ] E)
    have hfr2 := LinearMap.finrank_range_add_finrank_ker
      (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E)
    have hKeq : LinearMap.ker (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E) =
        LinearMap.ker (contResolventProj Φ μ γ s : E →ₗ[ℝ] E) :=
      Submodule.eq_of_le_of_finrank_eq hKle (by rw [hReq] at hfr1; omega)
    exact hneq_s (eq_of_isIdempotentElem_range_ker (hidem_of_mem γ hγ) (hidem_of_mem ζ hζ)
      hReq hKeq.symm)
  have hKne : LinearMap.ker (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E) ≠
      LinearMap.ker (contResolventProj Φ μ γ s : E →ₗ[ℝ] E) := by
    intro hKeq
    have hfr1 := LinearMap.finrank_range_add_finrank_ker
      (contResolventProj Φ μ γ s : E →ₗ[ℝ] E)
    have hfr2 := LinearMap.finrank_range_add_finrank_ker
      (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E)
    have hReq : LinearMap.range (contResolventProj Φ μ γ s : E →ₗ[ℝ] E) =
        LinearMap.range (contResolventProj Φ μ ζ s : E →ₗ[ℝ] E) :=
      Submodule.eq_of_le_of_finrank_eq hRle (by rw [hKeq] at hfr2; omega)
    exact hRne hReq
  exact ⟨lt_of_le_of_ne hRle hRne, lt_of_le_of_ne hKle hKne⟩

/-- Finite-dimensional continuous-time extended spectral decomposition theorem:
`contExtendedSpectrum Φ μ` decomposes into `1 ≤ m ≤ dim E` disjoint closed intervals in
`EReal` (`[-∞, +∞]`). -/
theorem exists_contExtendedSpectrum_decomposition [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) :
    ∃ (m : ℕ) (a_end b_end : Fin m → EReal), 1 ≤ m ∧ m ≤ Module.finrank ℝ E ∧
      (∀ i : Fin m, a_end i ≤ b_end i) ∧
      (∀ i j : Fin m, i < j → b_end i < a_end j) ∧
      contExtendedSpectrum Φ μ = ⋃ i : Fin m, Icc (a_end i) (b_end i) := by
  classical
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  set ρ := contFiniteResolvent Φ μ
  set f := contStableFinrank Φ μ
  have hf_mono : Monotone f := monotone_contStableFinrank Φ hμ
  have hf_le : ∀ x, f x ≤ d := contStableFinrank_le Φ μ
  have hopen : ∀ k, IsOpen {x ∈ ρ | f x = k} := isOpen_contStableFinrank_level hΦ hμ
  have hconv : ∀ k, OrdConnected {x ∈ ρ | f x = k} := fun _ ↦
    ⟨fun _ hx _ hy _ hz ↦ ⟨Icc_subset_contFiniteResolvent_of_finrank_eq hΦ hμ
      (hz.1.trans hz.2) hx.1 hy.1 (hx.2.trans hy.2.symm) hz,
      le_antisymm ((hf_mono hz.2).trans_eq hy.2) (hx.2.symm.trans_le (hf_mono hz.1))⟩⟩
  set U : ℕ → Set ℝ := fun k ↦ {x ∈ ρ | f x = k}
  have hU_lt : ∀ {k₁ k₂}, k₁ < k₂ → ∀ x ∈ U k₁, ∀ y ∈ U k₂, x < y := fun _ x hx y hy ↦ by
    by_contra hnot; have := hf_mono (not_lt.mp hnot); rw [hx.2, hy.2] at this; omega
  have hbot_iff : (⊥ : EReal) ∈ contExtendedResolvent Φ μ ↔ (U 0).Nonempty := by
    constructor
    · intro h
      obtain ⟨r, K, α, β, hd⟩ := hasContExtendedDichotomy_bot_iff.mp
        (mem_contExtendedResolvent_iff.mp h)
      have hr : r ∈ ρ := mem_contFiniteResolvent_iff.mpr ⟨0, K, α, β, hd⟩
      exact ⟨r, hr, (contResolventProj_eq_zero_iff hΦ hμ hr).mp
        (contResolventProj_coe_eq_of_dichotomy hΦ hμ hd)⟩
    · rintro ⟨r, hr, hr0⟩
      obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
      rw [(contResolventProj_eq_zero_iff hΦ hμ hr).mpr hr0] at hd
      exact mem_contExtendedResolvent_iff.mpr
        (hasContExtendedDichotomy_bot_iff.mpr ⟨r, K, α, β, hd⟩)
  have htop_iff : (⊤ : EReal) ∈ contExtendedResolvent Φ μ ↔ (U d).Nonempty := by
    constructor
    · intro h
      obtain ⟨r, K, α, β, hd⟩ := hasContExtendedDichotomy_top_iff.mp
        (mem_contExtendedResolvent_iff.mp h)
      have hr : r ∈ ρ := mem_contFiniteResolvent_iff.mpr
        ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, K, α, β, hd⟩
      exact ⟨r, hr, (contResolventProj_eq_id_iff hΦ hμ hr).mp
        (contResolventProj_coe_eq_of_dichotomy hΦ hμ hd)⟩
    · rintro ⟨r, hr, hrd⟩
      obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
      rw [(contResolventProj_eq_id_iff hΦ hμ hr).mpr hrd] at hd
      exact mem_contExtendedResolvent_iff.mpr
        (hasContExtendedDichotomy_top_iff.mpr ⟨r, K, α, β, hd⟩)
  have hU0_not_bddBelow : (U 0).Nonempty → ¬ BddBelow (U 0) := fun ⟨r, hr, hr0⟩ ⟨B, hB⟩ ↦ by
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    rw [(contResolventProj_eq_zero_iff hΦ hμ hr).mpr hr0] at hd
    have hx : min r (B - 1) ∈ U 0 :=
      ⟨Iic_subset_contExtendedResolvent_of_zero hμ hd (EReal.coe_le_coe_iff.mpr (min_le_left _ _)),
        le_antisymm (by simpa only [hr0] using hf_mono (min_le_left r (B - 1))) (Nat.zero_le _)⟩
    linarith [hB hx, min_le_right r (B - 1)]
  have hUd_not_bddAbove : (U d).Nonempty → ¬ BddAbove (U d) := fun ⟨r, hr, hrd⟩ ⟨B, hB⟩ ↦ by
    obtain ⟨K, α, β, hd⟩ := contResolventProj_coe_spec hr
    rw [(contResolventProj_eq_id_iff hΦ hμ hr).mpr hrd] at hd
    have hx : max r (B + 1) ∈ U d :=
      ⟨Ici_subset_contExtendedResolvent_of_id hμ hd (EReal.coe_le_coe_iff.mpr (le_max_left _ _)),
        le_antisymm (hf_le _) (by simpa only [hrd] using hf_mono (le_max_left r (B + 1)))⟩
    linarith [hB hx, le_max_right r (B + 1)]
  set S : Finset ℕ := (Finset.range (d + 1)).filter (fun k ↦ (U k).Nonempty)
  set T : Finset ℕ := insert 0 (insert d S)
  have h0T : 0 ∈ T := Finset.mem_insert_self _ _
  have hdT : d ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hT_sub : T ⊆ Finset.range (d + 1) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact Finset.mem_range.mpr (Nat.succ_pos d)
    · rcases Finset.mem_insert.mp hk1 with rfl | hk2
      · exact Finset.mem_range.mpr (Nat.lt_succ_self d)
      · exact (Finset.mem_filter.mp hk2).1
  have hT_ge : 2 ≤ T.card := by
    simpa [Finset.card_pair hd_pos.ne'.symm] using
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0T, Finset.singleton_subset_iff.mpr hdT⟩)
  have hT_le : T.card ≤ d + 1 :=
    (Finset.card_le_card hT_sub).trans_eq (Finset.card_range (d + 1))
  set m := T.card - 1
  have hTcard : T.card = m + 1 := by omega
  let ks : Fin (m + 1) ↪o ℕ := T.orderEmbOfFin hTcard
  have hks_mem : ∀ j, ks j ∈ T := Finset.orderEmbOfFin_mem T hTcard
  have hks_surj : ∀ k ∈ T, ∃ j : Fin (m + 1), ks j = k := fun k hk ↦ by
    change k ∈ Set.range ks; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hk
  have hks_zero : ks 0 = 0 :=
    let ⟨j, _⟩ := hks_surj 0 h0T; have := ks.monotone (Fin.zero_le j); by omega
  have hks_last : ks (Fin.last m) = d :=
    let ⟨j, _⟩ := hks_surj d hdT; have := ks.monotone (Fin.le_last j)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hT_sub (hks_mem (Fin.last m))))
    by omega
  have hmemS_iff : ∀ k, k ∈ S ↔ (U k).Nonempty := fun k ↦
    ⟨fun hk ↦ (Finset.mem_filter.mp hk).2, fun hne ↦ by
      obtain ⟨x, hx⟩ := hne
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hx.2 ▸ hf_le x)), ⟨x, hx⟩⟩⟩
  have hks_memS_of_pos_lt : ∀ j : Fin (m + 1), 0 < j → j < Fin.last m → ks j ∈ S :=
    fun j hj0 hjl ↦ by
    have h0_lt : 0 < ks j := hks_zero ▸ ks.strictMono hj0
    have h_lt_d : ks j < d := hks_last ▸ ks.strictMono hjl
    rcases Finset.mem_insert.mp (hks_mem j) with h0' | h1'
    · omega
    · rcases Finset.mem_insert.mp h1' with hd' | hS'
      · omega
      · exact hS'
  set E_set : ℕ → Set EReal := fun k ↦ (fun r : ℝ ↦ (r : EReal)) '' U k
  let a_end : Fin m → EReal := fun i ↦ sSup (E_set (ks i.castSucc))
  let b_end : Fin m → EReal := fun i ↦ sInf (E_set (ks i.succ))
  have ha_le_b : ∀ i : Fin m, a_end i ≤ b_end i := fun i ↦ by
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le
  have hb_lt_a : ∀ i j : Fin m, i < j → b_end i < a_end j := fun i j hij ↦ by
    have hij_succ : i.succ ≤ j.castSucc := hij
    have hjS : ks i.succ ∈ S :=
      hks_memS_of_pos_lt i.succ (Fin.succ_pos i) (lt_of_le_of_lt hij_succ (Fin.castSucc_lt_last j))
    obtain ⟨x₀, hx₀⟩ := (hmemS_iff _).mp hjS
    obtain ⟨δ, hδ, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks i.succ)) hx₀
    have h1 : b_end i ≤ ((x₀ - δ : ℝ) : EReal) := sInf_le ⟨x₀ - δ, hm, rfl⟩
    have h2 : ((x₀ + δ : ℝ) : EReal) ≤ a_end j := by
      rcases hij_succ.eq_or_lt with hEq | hlt
      · exact le_sSup ⟨x₀ + δ, hEq ▸ hp, rfl⟩
      · have hjS2 : ks j.castSucc ∈ S :=
          hks_memS_of_pos_lt j.castSucc (lt_of_lt_of_le (Fin.succ_pos i) hij_succ)
            (Fin.castSucc_lt_last j)
        obtain ⟨y₀, hy₀⟩ := (hmemS_iff _).mp hjS2
        exact (EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono hlt) _ hp _ hy₀).le).trans
          (le_sSup ⟨y₀, hy₀, rfl⟩)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h2)
  refine ⟨m, a_end, b_end, by omega, by omega, ha_le_b, hb_lt_a, ?_⟩
  ext γ; constructor
  · intro hγ
    cases γ with
    | bot =>
      rw [mem_contExtendedSpectrum_iff, ← mem_contExtendedResolvent_iff, hbot_iff] at hγ
      have hm_pos : 0 < m := by omega
      refine mem_iUnion.mpr ⟨⟨0, hm_pos⟩, ?_, bot_le⟩
      have hE0 : E_set (ks (⟨0, hm_pos⟩ : Fin m).castSucc) = ∅ := by
        change E_set (ks 0) = ∅
        rw [hks_zero]
        exact image_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ hγ ⟨x, hx⟩)
      change a_end ⟨0, hm_pos⟩ ≤ ⊥
      rw [show a_end ⟨0, hm_pos⟩ = sSup (E_set (ks (⟨0, hm_pos⟩ : Fin m).castSucc)) from rfl, hE0,
        sSup_empty]
    | top =>
      rw [mem_contExtendedSpectrum_iff, ← mem_contExtendedResolvent_iff, htop_iff] at hγ
      have hm_pos : 0 < m := by omega
      set ilast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
      have hsucc_last : ilast.succ = Fin.last m := Fin.ext (by simp [ilast]; omega)
      refine mem_iUnion.mpr ⟨ilast, le_top, ?_⟩
      have hEd : E_set (ks ilast.succ) = ∅ := by
        rw [hsucc_last, hks_last]
        exact image_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ hγ ⟨x, hx⟩)
      change ⊤ ≤ b_end ilast
      rw [show b_end ilast = sInf (E_set (ks ilast.succ)) from rfl, hEd, sInf_empty]
    | coe x =>
      have hxρ : x ∉ ρ := hγ
      by_contra hnot
      simp only [mem_iUnion, mem_Icc, not_exists, not_and_or, not_le] at hnot
      have ha_all : ∀ i : Fin m, (x : EReal) < a_end i ∨ b_end i < (x : EReal) := hnot
      have hreach : ∀ j : Fin (m + 1), j ≠ 0 ∨ (U 0).Nonempty →
          ∃ y ∈ U (ks j), y ≤ x := by
        intro j
        induction j using Fin.induction with
        | zero =>
          rintro (habs | hne0)
          · exact absurd rfl habs
          · have hnb : ¬ BddBelow (U 0) := hU0_not_bddBelow hne0
            rw [not_bddBelow_iff] at hnb
            obtain ⟨y, hy, hyx⟩ := hnb x
            exact ⟨y, hks_zero.symm ▸ hy, hyx.le⟩
        | succ i ih =>
          intro _
          have hb_lt : b_end i < (x : EReal) := by
            rcases ha_all i with hlt_a | hlt_b
            · exfalso
              have hi_cond : i.castSucc ≠ 0 ∨ (U 0).Nonempty := by
                by_cases h0eq : i.castSucc = 0
                · right
                  by_contra h0empty
                  have hE0 : E_set (ks i.castSucc) = ∅ := by
                    rw [h0eq, hks_zero]
                    exact image_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun w hw ↦
                      h0empty ⟨w, hw⟩)
                  have ha_bot : a_end i = ⊥ := by
                    change sSup (E_set (ks i.castSucc)) = ⊥
                    rw [hE0, sSup_empty]
                  rw [ha_bot] at hlt_a
                  exact not_lt_of_ge bot_le hlt_a
                · exact Or.inl h0eq
              obtain ⟨y, hy, hyx⟩ := ih hi_cond
              have hlt_sup : (x : EReal) < sSup (E_set (ks i.castSucc)) := hlt_a
              have hex : ∃ z ∈ U (ks i.castSucc), x < z := by
                by_contra hnone; push Not at hnone
                have hsup_le : sSup (E_set (ks i.castSucc)) ≤ (x : EReal) := by
                  refine sSup_le ?_
                  rintro _ ⟨z, hz, rfl⟩
                  exact EReal.coe_le_coe_iff.mpr (hnone z hz)
                exact (lt_irrefl (x : EReal)) (hlt_sup.trans_le hsup_le)
              obtain ⟨z, hz, hxz⟩ := hex
              exact hxρ ((hconv (ks i.castSucc)).out hy hz ⟨hyx, hxz.le⟩).1
            · exact hlt_b
          have hex : ∃ z ∈ U (ks i.succ), z < x := by
            by_contra hnone; push Not at hnone
            have hle_inf : (x : EReal) ≤ sInf (E_set (ks i.succ)) := by
              refine le_sInf ?_
              rintro _ ⟨z, hz, rfl⟩
              exact EReal.coe_le_coe_iff.mpr (hnone z hz)
            have hlt_inf : sInf (E_set (ks i.succ)) < (x : EReal) := hb_lt
            have : sInf (E_set (ks i.succ)) < sInf (E_set (ks i.succ)) :=
              hlt_inf.trans_le hle_inf
            exact (lt_irrefl _) this
          obtain ⟨z, hz, hzx⟩ := hex
          exact ⟨z, hz, hzx.le⟩
      have hm_pos : 0 < m := by omega
      have hlast_ne : Fin.last m ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      obtain ⟨y, hy, hyx⟩ := hreach (Fin.last m) (Or.inl hlast_ne)
      rw [hks_last] at hy
      have hnbd : ¬ BddAbove (U d) := hUd_not_bddAbove ⟨y, hy⟩
      rw [not_bddAbove_iff] at hnbd
      obtain ⟨z, hz, hxz⟩ := hnbd x
      exact hxρ ((hconv d).out hy hz ⟨hyx, hxz.le⟩).1
  · intro hmem hρ
    obtain ⟨i, ha_le, hb_le⟩ := mem_iUnion.mp hmem
    cases γ with
    | bot =>
      have hne0 : (U 0).Nonempty := hbot_iff.mp hρ
      obtain ⟨y, hy⟩ := hne0
      have hi_nonempty : (E_set (ks i.castSucc)).Nonempty := by
        by_cases h0eq : i.castSucc = 0
        · exact ⟨(y : EReal), y, by simpa [h0eq, hks_zero] using hy, rfl⟩
        · have h0lt : 0 < i.castSucc := Fin.pos_of_ne_zero h0eq
          have hjS := hks_memS_of_pos_lt i.castSucc h0lt (Fin.castSucc_lt_last i)
          obtain ⟨z, hz⟩ := (hmemS_iff _).mp hjS
          exact ⟨(z : EReal), z, hz, rfl⟩
      obtain ⟨_, w, hw, rfl⟩ := hi_nonempty
      have hlt : (⊥ : EReal) < a_end i := (EReal.bot_lt_coe w).trans_le (le_sSup ⟨w, hw, rfl⟩)
      exact absurd ha_le (not_le.mpr hlt)
    | top =>
      have hned : (U d).Nonempty := htop_iff.mp hρ
      obtain ⟨y, hy⟩ := hned
      have hsucc_nonempty : (E_set (ks i.succ)).Nonempty := by
        by_cases hlast : i.succ = Fin.last m
        · exact ⟨(y : EReal), y, by simpa [hlast, hks_last] using hy, rfl⟩
        · have hjS := hks_memS_of_pos_lt i.succ (Fin.succ_pos i)
            (lt_of_le_of_ne (Fin.le_last i.succ) hlast)
          obtain ⟨z, hz⟩ := (hmemS_iff _).mp hjS
          exact ⟨(z : EReal), z, hz, rfl⟩
      obtain ⟨_, w, hw, rfl⟩ := hsucc_nonempty
      have hlt : b_end i < ⊤ := (sInf_le (Set.mem_image_of_mem _ hw)).trans_lt (EReal.coe_lt_top w)
      exact absurd hb_le (not_le.mpr hlt)
    | coe x =>
      have hxρ : x ∈ ρ := hρ
      have hfxS : f x ∈ S := (hmemS_iff (f x)).mpr ⟨x, hxρ, rfl⟩
      have hfxT : f x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfxS)
      obtain ⟨j, hj⟩ := hks_surj (f x) hfxT
      obtain ⟨δ, hδ, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks j)) ⟨hxρ, hj.symm⟩
      by_cases hji : j ≤ i.castSucc
      · have hle_sup : ((x + δ : ℝ) : EReal) ≤ a_end i := by
          rcases hji.eq_or_lt with hEq | hlt
          · exact le_sSup ⟨x + δ, hEq ▸ hp, rfl⟩
          · have hjS := hks_memS_of_pos_lt i.castSucc (lt_of_le_of_lt (Fin.zero_le _) hlt)
              (Fin.castSucc_lt_last i)
            obtain ⟨y₀, hy₀⟩ := (hmemS_iff _).mp hjS
            exact (EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono hlt) _ hp _ hy₀).le).trans
              (le_sSup ⟨y₀, hy₀, rfl⟩)
        have hcontr : x + δ ≤ x := EReal.coe_le_coe_iff.mp (hle_sup.trans ha_le)
        linarith
      · have hij : i.succ ≤ j := by
          have : i.1 < j.1 := not_le.mp hji; change i.1 + 1 ≤ j.1; omega
        have hinf_le : b_end i ≤ ((x - δ : ℝ) : EReal) := by
          rcases hij.eq_or_lt with hEq | hlt
          · exact sInf_le ⟨x - δ, hEq ▸ hm, rfl⟩
          · have hjS := hks_memS_of_pos_lt i.succ (Fin.succ_pos i)
              (hlt.trans_le (Fin.le_last j))
            obtain ⟨y₀, hy₀⟩ := (hmemS_iff _).mp hjS
            exact (sInf_le (Set.mem_image_of_mem _ hy₀)).trans
              (EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono hlt) _ hy₀ _ hm).le)
        have hcontr : x ≤ x - δ := EReal.coe_le_coe_iff.mp (hb_le.trans hinf_le)
        linarith

end FiniteDimensionalContinuousSpectrum

end Papers.arxiv_2507_21940
