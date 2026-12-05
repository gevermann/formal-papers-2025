module

public import Papers.arxiv_2506_10354.Defs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2506_10354.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Convex Upper Risk Bound and $\ell_p$-Ball Specialization ($p \in (1, 2)$)

Establishes the convex MLE upper risk bound via local Gaussian width (`prop:convex-upper`),
the pointwise projection risk bound (`lem:pointwise-risk-bound`), the Gaussian Poincaré
second-to-first moment comparison (`lem:second-to-first`), and the $\ell_p$-ball specialization
for $p \in (1, 2)$ (`lem:upper-bound-p-in-(0,1)`).

## Main declarations

- `Papers.«arxiv-2506.10354».localPhi`
- `Papers.«arxiv-2506.10354».pointwise_mleProj_norm_sq_le`, `mleRisk_le_pointwise_bound`
- `Papers.«arxiv-2506.10354».integral_abs_inner_stdGaussian`, `second_moment_localSupremum_le`
- `Papers.«arxiv-2506.10354».localPhi_second_moment_le`, `localPhi_moment_comparison`
- `Papers.«arxiv-2506.10354».mleRisk_le_convex_upper`
- `Papers.«arxiv-2506.10354».mleRisk_unitLpBall_le_of_one_lt_lt_two`,
  `mleRisk_unitLpBall_le_of_mem_Icc`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
Section 4.1 (`prop:convex-upper`), Section 4.3.1 (`lem:upper-bound-p-in-(0,1)`),
and Appendix A.1–A.2 (`lem:pointwise-risk-bound`, `lem:second-to-first`).
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise Nat
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

open Convex (lpNorm lpNorm_nonneg lpNorm_two_eq lpNorm_ofReal_rpow_eq_sum)

public section

/-! ### Symmetry, Scaling, Lipschitz Continuity, and Integrability of `localSupremum` -/

/-- The localized supremum functional
$\Phi_\varepsilon(\xi) = \sup_{\Delta \in \varepsilon \mathsf{B}_2^d \cap 2 \overline{\Theta}}
\langle \Delta, \xi \rangle$. -/
noncomputable def localPhi {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  localSupremum
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ ((2 : ℝ) • symmetral Θ)) ξ

lemma localPhi_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    localPhi Θ ε = fun ξ ↦ localSupremum
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ ((2 : ℝ) • symmetral Θ)) ξ := by
  rfl

@[simp]
lemma localPhi_apply {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    localPhi Θ ε ξ = localSupremum
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ ((2 : ℝ) • symmetral Θ)) ξ := by
  rfl

lemma neg_symmetral {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    -symmetral Θ = symmetral Θ := by
  ext x; simp only [Set.mem_neg, mem_symmetral_iff]; constructor
  · rintro ⟨u, hu, v, hv, h⟩
    exact ⟨v, hv, u, hu, by rw [← neg_neg x, h, ← smul_neg, neg_sub]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, by rw [← smul_neg, neg_sub]⟩

lemma two_smul_symmetral {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    (2 : ℝ) • symmetral Θ = Θ - Θ := by
  rw [symmetral_def, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

private lemma neg_two_smul_symmetral {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    -((2 : ℝ) • symmetral Θ) = (2 : ℝ) • symmetral Θ := by
  simp only [two_smul_symmetral]; ext x; simp only [Set.mem_neg, Set.mem_sub]; constructor
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨v, hv, u, hu, by rw [← neg_sub u v, h, neg_neg]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, (neg_sub u v).symm⟩

lemma zero_mem_symmetral {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (hne : Θ.Nonempty) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ symmetral Θ :=
  let ⟨θ, hθ⟩ := hne; mem_symmetral_iff.mpr ⟨θ, hθ, θ, hθ, by simp⟩

private lemma neg_closedBall_zero {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) :
    -Metric.closedBall (0 : E) ε = Metric.closedBall (0 : E) ε := by
  ext x; simp [Metric.mem_closedBall, dist_zero_right]

lemma closedBall_two_mul_inter_two_smul_symmetral {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ε) ∩ ((2 : ℝ) • symmetral Θ) =
      (2 : ℝ) • (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ) := by
  ext x; simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
  constructor
  · rintro ⟨hx, ⟨y, hy, rfl⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hx; exact ⟨y, ⟨by linarith, hy⟩, rfl⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; exact ⟨by linarith, ⟨y, hy2, rfl⟩⟩

private lemma bddAbove_inner_of_subset {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hT : T ⊆ Metric.closedBall 0 R) (ξ : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun t ↦ ⟪t, ξ⟫) '' T) :=
  ⟨R * ‖ξ‖, fun _ ⟨t, ht, h⟩ ↦ h ▸ (real_inner_le_norm t ξ).trans (mul_le_mul_of_nonneg_right
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht) (norm_nonneg ξ))⟩

lemma abs_inner_le_localSupremum_of_neg_eq {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hneg : -T = T) {R : ℝ} (hT : T ⊆ Metric.closedBall 0 R) {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ T) (ξ : EuclideanSpace ℝ (Fin d)) :
    |⟪t, ξ⟫| ≤ localSupremum T ξ := by
  rw [localSupremum_def]; have hbdd := bddAbove_inner_of_subset hT ξ
  rcases le_total 0 ⟪t, ξ⟫ with hpos | hneg_in
  · rw [abs_of_nonneg hpos]; exact le_csSup hbdd ⟨t, ht, rfl⟩
  · rw [abs_of_nonpos hneg_in, ← inner_neg_left]
    exact le_csSup hbdd ⟨-t, hneg ▸ Set.neg_mem_neg.mpr ht, rfl⟩

lemma localSupremum_nonneg_of_zero_mem {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T) {R : ℝ} (hT : T ⊆ Metric.closedBall 0 R)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ localSupremum T ξ :=
  localSupremum_def T ξ ▸
    (by simpa using le_csSup (bddAbove_inner_of_subset hT ξ) ⟨0, h0, inner_zero_left ξ⟩)

private lemma localPhi_eq_zero_of_neg {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) {ε : ℝ}
    (hε : ε < 0) : localPhi Θ ε = 0 := by
  ext ξ; simp [localPhi_apply, localSupremum_def, Metric.closedBall_eq_empty.mpr hε]

private lemma localPhi_empty {d : ℕ} (ε : ℝ) :
    localPhi (∅ : Set (EuclideanSpace ℝ (Fin d))) ε = 0 := by
  ext ξ; simp [localPhi_apply, localSupremum_def, symmetral_def]

lemma localPhi_nonneg {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ localPhi Θ ε ξ := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [localPhi_eq_zero_of_neg Θ hε]; simp
  · rcases Θ.eq_empty_or_nonempty with rfl | hne
    · rw [localPhi_empty ε]; simp
    · exact localPhi_apply Θ ε ξ ▸ localSupremum_nonneg_of_zero_mem
        (T := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ ((2 : ℝ) • symmetral Θ))
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hε,
          ⟨0, zero_mem_symmetral hne, by simp⟩⟩ Set.inter_subset_left ξ

lemma localSupremum_smul_of_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (T : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    localSupremum (c • T) ξ = c * localSupremum T ξ := by
  have himg : (fun t ↦ ⟪t, ξ⟫) '' (c • T) = c • ((fun t ↦ ⟪t, ξ⟫) '' T) := by
    ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨⟪u, ξ⟫, ⟨u, hu, rfl⟩, by simp [inner_smul_left]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨c • u, ⟨u, hu, rfl⟩, by simp [inner_smul_left]⟩
  rw [localSupremum_def, localSupremum_def, himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

lemma lipschitzWith_localSupremum_of_subset_closedBall {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 ≤ R) (hT : T ⊆ Metric.closedBall 0 R) :
    LipschitzWith ⟨R, hR⟩ (localSupremum T) := by
  refine LipschitzWith.of_dist_le_mul fun ξ ξ' ↦ ?_
  change |localSupremum T ξ - localSupremum T ξ'| ≤ R * dist ξ ξ'
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [localSupremum_def, Set.image_empty, Real.sSup_empty, sub_self, abs_zero]
    positivity
  · have hstep : ∀ x y : EuclideanSpace ℝ (Fin d),
        localSupremum T x - localSupremum T y ≤ R * dist x y := fun x y ↦ by
      rw [sub_le_iff_le_add', localSupremum_def]
      refine csSup_le (hne.image _) fun _ ⟨t, ht, hte⟩ ↦ ?_
      have htn : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht
      linarith [hte, show ⟪t, x⟫ = ⟪t, y⟫ + ⟪t, x - y⟫ by rw [← inner_add_right, add_sub_cancel],
        localSupremum_def T y ▸ le_csSup (bddAbove_inner_of_subset hT y) ⟨t, ht, rfl⟩,
        dist_eq_norm x y ▸ (real_inner_le_norm t (x - y)).trans
          (mul_le_mul_of_nonneg_right htn (norm_nonneg _))]
    have h' := hstep ξ' ξ; rw [dist_comm] at h'; exact abs_le.mpr ⟨by linarith, hstep ξ ξ'⟩

private lemma memLp_of_lipschitzWith_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp f p (stdGaussian E) := by
  refine ((memLp_const |f 0|).add
    ((ProbabilityTheory.IsGaussian.memLp_id (stdGaussian E) p hp).norm.const_mul (K : ℝ))).mono'
    hf.continuous.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hlip : |f ξ - f 0| ≤ (K : ℝ) * ‖ξ‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul ξ 0
  dsimp only [Pi.add_apply, id_eq]; rw [Real.norm_eq_abs]
  linarith [show |f ξ| ≤ |f 0| + |f ξ - f 0| by
    simpa [add_sub_cancel] using abs_add_le (f 0) (f ξ - f 0)]

private lemma integrable_norm_stdGaussian (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ((ProbabilityTheory.IsGaussian.memLp_id (stdGaussian _) 1 ENNReal.one_ne_top).integrable
    le_rfl).norm

lemma lipschitzWith_localPhi {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith ⟨ε, hε⟩ (localPhi Θ ε) :=
  lipschitzWith_localSupremum_of_subset_closedBall hε Set.inter_subset_left

lemma memLp_two_localPhi {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    MemLp (localPhi Θ ε) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [localPhi_eq_zero_of_neg Θ hε]; exact MemLp.zero
  · exact memLp_of_lipschitzWith_stdGaussian (lipschitzWith_localPhi Θ hε) 2 ENNReal.ofNat_ne_top

/-! ### Pointwise Risk Bound and Lemma `lem:pointwise-risk-bound` -/

/-- Pointwise squared-error inequality for the convex MLE (`eqn:desired-bound`):
for closed convex $\Theta$, $\theta \in \Theta$, and $\varepsilon > 0$,
$\|\Pi_\Theta(\theta + \sigma \xi) - \theta\|_2^2 \le
\max(\varepsilon^2, \sigma^2 (\Phi_\varepsilon(\xi) / \varepsilon)^2)$. -/
theorem pointwise_mleProj_norm_sq_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (σ : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖mleProj Θ (θ + σ • ξ) - θ‖ ^ 2 ≤ max (ε ^ 2) (σ ^ 2 * (localPhi Θ ε ξ / ε) ^ 2) := by
  set Δhat : EuclideanSpace ℝ (Fin d) := mleProj Θ (θ + σ • ξ) - θ
  by_cases hle : ‖Δhat‖ ≤ ε
  · exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  · rw [not_le] at hle
    have hΔpos : 0 < ‖Δhat‖ := lt_trans hε hle
    set α : ℝ := ε / ‖Δhat‖
    have hα_pos : 0 < α := div_pos hε hΔpos
    have hvar : ‖Δhat‖ ^ 2 ≤ σ * ⟪Δhat, ξ⟫ := by
      have hv := inner_sub_mleProj_le_zero ⟨θ, hθ⟩ hcl hconv (θ + σ • ξ) hθ
      rw [show (θ + σ • ξ) - mleProj Θ (θ + σ • ξ) = σ • ξ - Δhat by dsimp [Δhat]; abel,
        show θ - mleProj Θ (θ + σ • ξ) = -Δhat by dsimp [Δhat]; abel, inner_neg_right,
        inner_sub_left, real_inner_self_eq_norm_sq, inner_smul_left, conj_trivial,
        real_inner_comm] at hv
      linarith
    have hαΔ_ball : α • Δhat ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hα_pos.le]
      dsimp [α]; rw [div_mul_cancel₀ _ hΔpos.ne']
    have hαΔ_sym : α • Δhat ∈ (2 : ℝ) • symmetral Θ := by
      rw [two_smul_symmetral]
      have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Θ - Θ := ⟨θ, hθ, θ, hθ, sub_self θ⟩
      have hΔ : Δhat ∈ Θ - Θ := ⟨mleProj Θ (θ + σ • ξ), mleProj_mem ⟨θ, hθ⟩ hcl _, θ, hθ, rfl⟩
      simpa [smul_zero, zero_add] using (hconv.sub hconv) h0 hΔ
        (sub_nonneg.mpr ((div_lt_one hΔpos).mpr hle).le) hα_pos.le (by ring)
    have habs_le : |⟪α • Δhat, ξ⟫| ≤ localPhi Θ ε ξ :=
      localPhi_apply Θ ε ξ ▸ abs_inner_le_localSupremum_of_neg_eq
        (by rw [Set.inter_neg, neg_closedBall_zero, neg_two_smul_symmetral])
        Set.inter_subset_left ⟨hαΔ_ball, hαΔ_sym⟩ ξ
    have hstep : ‖Δhat‖ ^ 2 ≤ (|σ| / α) * localPhi Θ ε ξ := calc
      ‖Δhat‖ ^ 2 ≤ (σ / α) * ⟪α • Δhat, ξ⟫ := by
          rw [inner_smul_left, conj_trivial]; exact hvar.trans_eq (by field_simp [hα_pos.ne'])
      _ ≤ |σ / α| * |⟪α • Δhat, ξ⟫| := (le_abs_self _).trans (by rw [abs_mul])
      _ = (|σ| / α) * |⟪α • Δhat, ξ⟫| := by rw [abs_div, abs_of_pos hα_pos]
      _ ≤ (|σ| / α) * localPhi Θ ε ξ :=
          mul_le_mul_of_nonneg_left habs_le (div_nonneg (abs_nonneg σ) hα_pos.le)
    have hΔeq : ‖Δhat‖ = ε / α := by dsimp [α]; field_simp [hε.ne', hΔpos.ne']
    have hid : σ ^ 2 * (localPhi Θ ε ξ / ε) ^ 2 -
        (2 * ((|σ| / α) * localPhi Θ ε ξ) - (ε / α) ^ 2) =
        (|σ| * localPhi Θ ε ξ / ε - ε / α) ^ 2 := by
      rw [← sq_abs σ]; field_simp [hε.ne', hα_pos.ne']; ring
    exact le_max_of_le_right
      (by nlinarith [hstep, hΔeq, hid, sq_nonneg (|σ| * localPhi Θ ε ξ / ε - ε / α)])

/-- **Lemma `lem:pointwise-risk-bound`**: for closed convex $\Theta \subset \mathbb{R}^d$ and
$\varepsilon > 0$, $\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma) \le \varepsilon^2 +
\frac{\sigma^2}{\varepsilon^2} \mathbb{E}[\Phi_\varepsilon(\xi)^2]$. -/
theorem mleRisk_le_pointwise_bound {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mleRisk Θ σ ≤
      ENNReal.ofReal (ε ^ 2 + (σ ^ 2 / ε ^ 2) *
        ∫ ξ, (localPhi Θ ε ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  rw [mleRisk_def, supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_
  rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj Θ) θ σ]
  have hint_sq := (memLp_two_localPhi Θ ε).integrable_sq
  have hint_rhs : Integrable (fun ξ ↦ ε ^ 2 + (σ ^ 2 / ε ^ 2) * (localPhi Θ ε ξ) ^ 2) μ :=
    (integrable_const _).add (hint_sq.const_mul _)
  calc ∫⁻ ξ, ENNReal.ofReal (‖mleProj Θ (θ + σ • ξ) - θ‖ ^ 2) ∂μ
      ≤ ∫⁻ ξ, ENNReal.ofReal (ε ^ 2 + (σ ^ 2 / ε ^ 2) * (localPhi Θ ε ξ) ^ 2) ∂μ :=
        lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal <| by
          have hpt := pointwise_mleProj_norm_sq_le hcl hconv hθ σ hε ξ
          rw [show σ ^ 2 * (localPhi Θ ε ξ / ε) ^ 2 = (σ ^ 2 / ε ^ 2) * (localPhi Θ ε ξ) ^ 2
            by ring] at hpt
          exact hpt.trans (max_le (le_add_of_nonneg_right (by positivity))
            (le_add_of_nonneg_left (sq_nonneg ε)))
    _ = ENNReal.ofReal (ε ^ 2 + (σ ^ 2 / ε ^ 2) * ∫ ξ, (localPhi Θ ε ξ) ^ 2 ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun _ ↦ by positivity),
          integral_add (integrable_const _) (hint_sq.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul]

/-! ### Moment Comparison via Gaussian Poincaré Inequality (`lem:second-to-first`) -/

/-- Exact first absolute moment of a linear functional of a standard Gaussian vector:
$\mathbb{E}[|\langle t, \xi \rangle|] = \sqrt{2 / \pi} \|t\|_2$. -/
theorem integral_abs_inner_stdGaussian (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, |⟪t, ξ⟫| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = Real.sqrt (2 / Real.pi) * ‖t‖ := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let L : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ t j
  have hS1 : (L * L.transpose).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin d)).mul_mul_conjTranspose_same L
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one (n := Fin d)) L 0
  rw [ProbabilityTheory.multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one] at haff
  have heval : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (L * L.transpose))
      (gaussianReal 0 ⟨‖t‖ ^ 2, sq_nonneg _⟩) := by
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) hS1 (i := 0)
    have hS1_entry : (L * L.transpose) 0 0 = ‖t‖ ^ 2 := by
      rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [L, Real.norm_eq_abs, sq]
    have hnn : ((L * L.transpose) 0 0).toNNReal = ⟨‖t‖ ^ 2, sq_nonneg _⟩ :=
      Subtype.ext (by simp [hS1_entry, Real.coe_toNNReal _ (sq_nonneg _)])
    simpa only [PiLp.zero_apply, hnn] using hmp
  have hmap_eq : μ.map (fun ξ ↦ ⟪t, ξ⟫) = gaussianReal 0 ⟨‖t‖ ^ 2, sq_nonneg _⟩ := by
    have hL_apply : ∀ ξ : EuclideanSpace ℝ (Fin d), (L.toEuclideanLin ξ) 0 = ⟪t, ξ⟫ := fun ξ ↦ by
      change (L.mulVec ξ.ofLp) 0 = ⟪t, ξ⟫; rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [L, mul_comm]
    rw [show (fun ξ ↦ ⟪t, ξ⟫) = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) ∘
        (fun ξ ↦ L.toEuclideanLin ξ + 0) from funext fun ξ ↦ by simp [hL_apply],
      ← Measure.map_map (by fun_prop) (by fun_prop), haff, heval.map_eq]
  calc ∫ ξ, |⟪t, ξ⟫| ∂μ = ∫ x : ℝ, |x| ∂(μ.map (fun ξ ↦ ⟪t, ξ⟫)) :=
        (integral_map (by fun_prop) continuous_abs.aestronglyMeasurable).symm
    _ = Real.sqrt (2 * (‖t‖ ^ 2) / Real.pi) := by
        rw [hmap_eq]; exact TauCeti.Probability.integral_abs_gaussianReal ⟨‖t‖ ^ 2, sq_nonneg _⟩
    _ = Real.sqrt (2 / Real.pi) * ‖t‖ := by
        rw [show 2 * ‖t‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖t‖ ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg t)]

/-- Second-to-first moment comparison for the supremum of a Gaussian process over any nonempty
bounded symmetric set $T \subset \mathbb{R}^d$:
$w(T)^2 \le \mathbb{E}[(\sup_{t \in T} \langle t, \xi \rangle)^2] \le
(1 + \frac{\pi}{2}) w(T)^2$. -/
theorem second_moment_localSupremum_le {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hne : T.Nonempty) (hbd : Bornology.IsBounded T) (hneg : -T = T) :
    gaussianWidthSet T ^ 2 ≤
        ∫ ξ, (localSupremum T ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ ξ, (localSupremum T ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        (1 + Real.pi / 2) * gaussianWidthSet T ^ 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hrad_ne : setRad T ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (setRad_def T ▸
    iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ht))
  have hsub : T ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (setRad T).toReal :=
    fun t ht ↦ Metric.mem_closedBall.mpr ((dist_zero_right t).symm ▸
      (ENNReal.ofReal_le_iff_le_toReal hrad_ne).mp (setRad_def T ▸
        le_iSup₂ (f := fun x (_ : x ∈ T) ↦ ENNReal.ofReal ‖x‖) t ht))
  have hlip := lipschitzWith_localSupremum_of_subset_closedBall ENNReal.toReal_nonneg hsub
  have hmem := memLp_of_lipschitzWith_stdGaussian hlip 2 ENNReal.ofNat_ne_top
  have hvar_eq : variance (localSupremum T) μ =
      (∫ ξ, (localSupremum T ξ) ^ 2 ∂μ) - gaussianWidthSet T ^ 2 :=
    gaussianWidthSet_eq_integral_localSupremum T ▸ ProbabilityTheory.variance_eq_sub hmem
  have hvar_nn := ProbabilityTheory.variance_nonneg (localSupremum T) μ
  have hvar_le : variance (localSupremum T) μ ≤ (setRad T).toReal ^ 2 :=
    ((TauCeti.Probability.poincareInequality_stdGaussian
      (EuclideanSpace ℝ (Fin d))).variance_le_of_lipschitzWith zero_le_one hlip hmem).trans_eq
      (by rw [one_mul]; rfl)
  have hrad_le_width : Real.sqrt (2 / Real.pi) * (setRad T).toReal ≤ gaussianWidthSet T := by
    have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have ht_le : ∀ t ∈ T, Real.sqrt (2 / Real.pi) * ‖t‖ ≤ gaussianWidthSet T := fun t ht ↦ by
      have hint_abs : Integrable (fun ξ ↦ |⟪t, ξ⟫|) μ :=
        ((integrable_norm_stdGaussian d).const_mul ‖t‖).mono' (by fun_prop) (.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact abs_real_inner_le_norm t ξ)
      rw [← integral_abs_inner_stdGaussian d t, gaussianWidthSet_eq_integral_localSupremum]
      exact integral_mono hint_abs (hmem.integrable (by norm_num))
        (abs_inner_le_localSupremum_of_neg_eq hneg hsub ht)
    have htoReal := (ENNReal.toReal_le_toReal hrad_ne ENNReal.ofReal_ne_top).mpr (setRad_def T ▸
      iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal ((le_div_iff₀' hsqrt_pos).mpr (ht_le t ht)))
    have hw_nn : 0 ≤ gaussianWidthSet T := by
      obtain ⟨t, ht⟩ := hne
      rw [gaussianWidthSet_eq_integral_localSupremum]
      exact integral_nonneg fun ξ ↦
        (abs_nonneg _).trans (abs_inner_le_localSupremum_of_neg_eq hneg hsub ht ξ)
    rw [ENNReal.toReal_ofReal (div_nonneg hw_nn hsqrt_pos.le)] at htoReal
    exact (le_div_iff₀' hsqrt_pos).mp htoReal
  have hrad_sq_le : (setRad T).toReal ^ 2 ≤ (Real.pi / 2) * gaussianWidthSet T ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hrad_le_width 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    rwa [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
      one_mul] at hmul
  constructor <;> linarith

/-- Squared moment comparison (`lem:second-to-first`) for $\Phi_\varepsilon$:
$\mathbb{E}[\Phi_\varepsilon]^2 \le \mathbb{E}[\Phi_\varepsilon^2] \le
(1 + \frac{\pi}{2}) \mathbb{E}[\Phi_\varepsilon]^2$. -/
theorem localPhi_second_moment_le {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    (∫ ξ, localPhi Θ ε ξ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ^ 2 ≤
        ∫ ξ, (localPhi Θ ε ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ ξ, (localPhi Θ ε ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        (1 + Real.pi / 2) *
          (∫ ξ, localPhi Θ ε ξ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ^ 2 := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [localPhi_eq_zero_of_neg Θ hε]; simp
  · rcases Θ.eq_empty_or_nonempty with rfl | hne
    · rw [localPhi_empty ε]; simp
    · have h := second_moment_localSupremum_le
        (T := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ ((2 : ℝ) • symmetral Θ))
        ⟨0, by simpa [Metric.mem_closedBall, dist_zero_right] using hε,
          ⟨0, zero_mem_symmetral hne, by simp⟩⟩
        (Metric.isBounded_closedBall.subset Set.inter_subset_left)
        (by rw [Set.inter_neg, neg_closedBall_zero, neg_two_smul_symmetral])
      rw [gaussianWidthSet_eq_integral_localSupremum] at h
      simpa only [localPhi_apply] using h

/-- **Lemma `lem:second-to-first`**: moment comparison for $\Phi_\varepsilon$,
$\|\Phi_\varepsilon\|_{L^1} \le \|\Phi_\varepsilon\|_{L^2} \le
\sqrt{1 + \frac{\pi}{2}} \, \|\Phi_\varepsilon\|_{L^1}$. -/
theorem localPhi_moment_comparison {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    ∫ ξ, |localPhi Θ ε ξ| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        Real.sqrt (∫ ξ, (localPhi Θ ε ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      Real.sqrt (∫ ξ, (localPhi Θ ε ξ) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
        Real.sqrt (1 + Real.pi / 2) *
          ∫ ξ, |localPhi Θ ε ξ| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [show (fun ξ ↦ |localPhi Θ ε ξ|) = localPhi Θ ε from
    funext fun ξ ↦ abs_of_nonneg (localPhi_nonneg Θ ε ξ)]
  obtain ⟨h1, h2⟩ := localPhi_second_moment_le Θ ε
  have hl1_nn : 0 ≤ ∫ ξ, localPhi Θ ε ξ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integral_nonneg (localPhi_nonneg Θ ε)
  exact ⟨(Real.sqrt_sq hl1_nn).symm.trans_le (Real.sqrt_le_sqrt h1),
    (Real.sqrt_le_sqrt h2).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hl1_nn])⟩

/-! ### Proposition `prop:convex-upper` -/

/-- Noise-dimension bound (`eqn:convex-upper-bound-2`): for closed convex
$\Theta \subset \mathbb{R}^d$, $\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma) \le \sigma^2 d$. -/
theorem mleRisk_le_noise_dim_of_convex {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (σ : ℝ) :
    mleRisk Θ σ ≤ ENNReal.ofReal (σ ^ 2 * (d : ℝ)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  rw [mleRisk_def, supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_
  rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj Θ) θ σ]
  have hlip := mleProj_lipschitzWith_one ⟨θ, hθ⟩ hcl hconv
  calc ∫⁻ ξ, ENNReal.ofReal (‖mleProj Θ (θ + σ • ξ) - θ‖ ^ 2) ∂μ
      ≤ ∫⁻ ξ, ENNReal.ofReal (σ ^ 2 * ‖ξ‖ ^ 2) ∂μ :=
        lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal <| by
          have h1 : ‖mleProj Θ (θ + σ • ξ) - θ‖ ≤ ‖σ • ξ‖ := by
            simpa [mleProj_eq_self_of_mem hcl hθ, dist_eq_norm] using
              hlip.dist_le_mul (θ + σ • ξ) θ
          simpa [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
            pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ENNReal.ofReal (σ ^ 2) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (sq_nonneg σ)]
        exact lintegral_const_mul _ ((continuous_norm.pow 2).measurable.ennreal_ofReal)
    _ = ENNReal.ofReal (σ ^ 2 * (d : ℝ)) := by
        rw [lintegral_ofReal_norm_sq_stdGaussian, ← ENNReal.ofReal_natCast d,
          ← ENNReal.ofReal_mul (sq_nonneg σ)]

/-- Symmetral radius bound (`eqn:convex-upper-bound-3`): for closed $\Theta \subset \mathbb{R}^d$,
$\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma) \le 4 \, \mathrm{rad}(\overline{\Theta})^2$. -/
theorem mleRisk_le_four_mul_setRad_symmetral_sq {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (σ : ℝ) :
    mleRisk Θ σ ≤ ENNReal.ofReal 4 * setRad (symmetral Θ) ^ 2 := by
  rw [mleRisk_def, supRisk_def]; refine iSup₂_le fun θ hθ ↦ ?_; rw [estimatorRisk_def]
  refine (lintegral_mono fun y ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hmem : (2⁻¹ : ℝ) • (mleProj Θ y - θ) ∈ symmetral Θ :=
    mem_symmetral_iff.mpr ⟨mleProj Θ y, mleProj_mem ⟨θ, hθ⟩ hcl y, θ, hθ, rfl⟩
  have hle : ENNReal.ofReal ‖(2⁻¹ : ℝ) • (mleProj Θ y - θ)‖ ≤ setRad (symmetral Θ) :=
    setRad_def (symmetral Θ) ▸
      le_iSup₂ (f := fun x (_ : x ∈ symmetral Θ) ↦ ENNReal.ofReal ‖x‖) _ hmem
  have heq : ENNReal.ofReal (‖mleProj Θ y - θ‖ ^ 2) =
      ENNReal.ofReal 4 * ENNReal.ofReal ‖(2⁻¹ : ℝ) • (mleProj Θ y - θ)‖ ^ 2 := by
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
      norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 1; ring
  exact heq ▸ mul_le_mul_right (pow_le_pow_left' hle 2) _

/-- Variational complexity bound (`eqn:convex-upper-bound-1`): for closed convex
$\Theta \subset \mathbb{R}^d$, $\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma) \le
4 \, [\varepsilon_\star(\Theta, \sigma)]^2$. -/
theorem mleRisk_le_four_mul_epsStarSq {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (σ : ℝ) :
    mleRisk Θ σ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (epsStarSq Θ σ) := by
  let S : Set ℝ := {v : ℝ | ∃ ε > 0, v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
    gaussianWidthSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ) ^ 2}
  have hS_ne : S.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hS_bd : ∀ v ∈ S, mleRisk Θ σ ≤ ENNReal.ofReal (4 * v) := by
    rintro v ⟨ε, hε, rfl⟩
    let w := gaussianWidthSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ)
    have hpt := mleRisk_le_pointwise_bound hcl hconv σ (by positivity : 0 < 2 * ε)
    have hmom := (localPhi_second_moment_le Θ (2 * ε)).2
    have hphi : ∫ ξ, localPhi Θ (2 * ε) ξ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 2 * w := by
      rw [← gaussianWidthSet_smul_of_nonneg (by norm_num),
        ← closedBall_two_mul_inter_two_smul_symmetral, gaussianWidthSet_eq_integral_localSupremum]
      simp only [localPhi_apply]
    rw [hphi] at hmom
    have h1 : (σ ^ 2 / (2 * ε) ^ 2) * ((1 + Real.pi / 2) * (2 * w) ^ 2) =
        (1 + Real.pi / 2) * ((σ ^ 2 / ε ^ 2) * w ^ 2) := by field_simp [hε.ne']
    have h2 : (1 + Real.pi / 2) * ((σ ^ 2 / ε ^ 2) * w ^ 2) ≤ 4 * ((σ ^ 2 / ε ^ 2) * w ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (by positivity)
    exact hpt.trans (ENNReal.ofReal_le_ofReal (by
      linarith [mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ σ ^ 2 / (2 * ε) ^ 2)]))
  have hne_top : mleRisk Θ σ ≠ ⊤ :=
    let ⟨v₀, hv₀⟩ := hS_ne; ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hS_bd v₀ hv₀)
  have hcsInf : (mleRisk Θ σ).toReal / 4 ≤ epsStarSq Θ σ := by
    rw [epsStarSq_def]; refine le_csInf hS_ne fun v hv ↦ ?_
    have hv_nn : 0 ≤ v := by rcases hv with ⟨ε, _, rfl⟩; positivity
    have hle_r := (ENNReal.toReal_le_toReal hne_top ENNReal.ofReal_ne_top).mpr (hS_bd v hv)
    rw [ENNReal.toReal_ofReal (by positivity)] at hle_r; linarith
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_toReal hne_top).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Proposition `prop:convex-upper`**: for any closed convex set $\Theta \subset \mathbb{R}^d$,
$\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma) \le
4 \min\{\sigma^2 d, \, \mathrm{rad}(\overline{\Theta})^2, \,
[\varepsilon_\star(\Theta, \sigma)]^2\}$. -/
theorem mleRisk_le_convex_upper {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (σ : ℝ) :
    mleRisk Θ σ ≤ ENNReal.ofReal 4 * min (ENNReal.ofReal (σ ^ 2 * (d : ℝ)))
      (min (setRad (symmetral Θ) ^ 2) (ENNReal.ofReal (epsStarSq Θ σ))) := by
  have h1 : mleRisk Θ σ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (σ ^ 2 * (d : ℝ)) :=
    (mleRisk_le_noise_dim_of_convex hcl hconv σ).trans (le_mul_of_one_le_left bot_le
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)))
  rw [mul_min_of_nonneg _ _ zero_le, mul_min_of_nonneg _ _ zero_le]
  exact le_min h1 (le_min (mleRisk_le_four_mul_setRad_symmetral_sq hcl σ)
    (mleRisk_le_four_mul_epsStarSq hcl hconv σ))

/-! ### Specialization to $\ell_p$ Balls for $p \in (1, 2)$ (`lem:upper-bound-p-in-(0,1)`) -/

private lemma doubleFactorial_two_mul_sub_one_le (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) ≤ (2 * (m : ℝ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k
    · norm_num
    · have h2 := ih.trans (pow_le_pow_left₀ (by positivity)
        (by push_cast; linarith : 2 * ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ)) (k + 1))
      rw [show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (k + 1) - 1 + 2 = 2 * (k + 1) + 1 by omega, Nat.cast_mul, pow_succ']
      exact mul_le_mul (by push_cast; linarith) h2 (by positivity) (by positivity)

/-- Standard Gaussian $L^q$-moment bound for $q \ge 1$:
$\mathbb{E}_{Z \sim \mathsf{N}(0, 1)}[|Z|^q] \le (\sqrt{2 q})^q$. -/
theorem integral_abs_rpow_gaussianReal_le {q : ℝ} (hq : 1 ≤ q) :
    ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) ≤ Real.sqrt (2 * q) ^ q := by
  let γ := gaussianReal (0 : ℝ) 1
  have hq_pos : 0 < q := by linarith
  let m : ℕ := Nat.ceil (q / 2)
  have hm_ge : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hq_le_2m : q ≤ 2 * (m : ℝ) := by linarith [Nat.le_ceil (q / 2)]
  have h2m_le_2q : 2 * (m : ℝ) ≤ 2 * q := by
    rcases le_or_gt q 2 with hq2 | hq2
    · have hm1 : m = 1 := le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith)) hm_ge
      rw [hm1]; norm_num; linarith
    · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ q / 2)]
  have hint_2m : Integrable (fun t : ℝ ↦ t ^ (2 * m)) γ := by
    refine ((memLp_id_gaussianReal' (2 * m : ℕ) (ENNReal.natCast_ne_top _)).integrable_norm_rpow
      (by positivity) (ENNReal.natCast_ne_top _)).congr (.of_forall fun t ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, pow_mul,
      sq_abs]
  have hint_q : Integrable (fun t : ℝ ↦ |t| ^ q) γ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal q)
        ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top
  let r : ℝ := (2 * (m : ℝ)) / q
  have hcomp : (fun t : ℝ ↦ (|t| ^ q) ^ r) = fun t : ℝ ↦ t ^ (2 * m) := funext fun t ↦ by
    dsimp [r]; rw [← Real.rpow_mul (abs_nonneg t), mul_div_cancel₀ _ hq_pos.ne',
      show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hjensen := (convexOn_rpow ((one_le_div hq_pos).mpr hq_le_2m)).map_integral_le
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousOn isClosed_Ici
    (.of_forall fun t ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg t) _)) hint_q
    (hint_2m.congr (.of_forall fun t ↦ by
      dsimp only [Function.comp_def]; rw [← congrFun hcomp t]))
  change (∫ t : ℝ, |t| ^ q ∂γ) ^ r ≤ ∫ t : ℝ, (|t| ^ q) ^ r ∂γ at hjensen
  rw [hcomp, show ∫ t : ℝ, t ^ (2 * m) ∂γ = ((2 * m - 1 : ℕ)‼ : ℝ) from by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m] at hjensen
  have hint_nn : 0 ≤ ∫ t : ℝ, |t| ^ q ∂γ :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg t) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _)
    (hjensen.trans (doubleFactorial_two_mul_sub_one_le m))
    (div_nonneg hq_pos.le (by positivity) : 0 ≤ q / (2 * (m : ℝ)))
  rw [← Real.rpow_mul hint_nn, show r * (q / (2 * (m : ℝ))) = 1 by dsimp [r]; field_simp,
    Real.rpow_one, ← Real.rpow_natCast (2 * (m : ℝ)) m, ← Real.rpow_mul (by positivity),
    show (m : ℝ) * (q / (2 * (m : ℝ))) = (1 / 2) * q by
      field_simp [(Nat.cast_pos.mpr hm_ge).ne'],
    Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow] at hpow
  exact hpow.trans
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h2m_le_2q) hq_pos.le)

private lemma lpNorm_le_d_rpow_mul_norm {d : ℕ} {q : ℝ} (hq : 0 < q)
    (ξ : EuclideanSpace ℝ (Fin d)) : lpNorm (ENNReal.ofReal q) ξ ≤ (d : ℝ) ^ q⁻¹ * ‖ξ‖ := by
  refine (lpNorm_le_d_rpow_mul_lpNorm_top (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top ξ).trans ?_
  rw [ENNReal.toReal_ofReal hq.le]
  exact mul_le_mul_of_nonneg_left
    (by simpa [lpNorm_two_eq] using lpNorm_top_le_lpNorm (p := 2) (by norm_num) ξ)
    (Real.rpow_nonneg (Nat.cast_nonneg d) _)

private lemma integrable_lpNorm_stdGaussian {d : ℕ} {q : ℝ} (hq : 0 < q) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ lpNorm (ENNReal.ofReal q) ξ)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ((integrable_norm_stdGaussian d).const_mul ((d : ℝ) ^ q⁻¹)).mono'
    (continuous_lpNorm (ENNReal.ofReal_pos.mpr hq).ne').aestronglyMeasurable
    (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg _ _)]
      exact lpNorm_le_d_rpow_mul_norm hq ξ)

private lemma integral_abs_rpow_coord_stdGaussian {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (i : Fin d) :
    (∫ ξ : EuclideanSpace ℝ (Fin d), |ξ i| ^ q ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) := by
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin d))) (Matrix.PosSemidef.one (n := Fin d)) (i := i)
  rw [ProbabilityTheory.multivariateGaussian_zero_one] at hmp
  simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at hmp
  rw [← hmp.map_eq, integral_map (by fun_prop)
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hq).aestronglyMeasurable)]

/-- Expected dual $\ell_q$ norm of a standard Gaussian vector for $q \ge 1$:
$\mathbb{E}[\|\xi\|_q] \le \sqrt{2 q} \, d^{1/q}$. -/
theorem integral_lpNorm_stdGaussian_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), lpNorm (ENNReal.ofReal q) ξ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ Real.sqrt (2 * q) * (d : ℝ) ^ q⁻¹ := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hint_norm_q : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ q) μ := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      (ProbabilityTheory.IsGaussian.memLp_id μ (ENNReal.ofReal q)
        ENNReal.ofReal_ne_top).integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hint_lp_q : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      lpNorm (ENNReal.ofReal q) ξ ^ q) μ :=
    (hint_norm_q.const_mul (((d : ℝ) ^ q⁻¹) ^ q)).mono'
      ((continuous_lpNorm hq0).rpow_const (fun _ ↦ Or.inr hq_pos.le)).aestronglyMeasurable
      (.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _),
          ← Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) (norm_nonneg ξ)]
        exact Real.rpow_le_rpow (lpNorm_nonneg _ _)
          (lpNorm_le_d_rpow_mul_norm hq_pos ξ) hq_pos.le)
  have hjensen := (convexOn_rpow hq).map_integral_le
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousOn isClosed_Ici
    (.of_forall fun ξ ↦ Set.mem_Ici.mpr (lpNorm_nonneg _ _))
    (integrable_lpNorm_stdGaussian (d := d) hq_pos) hint_lp_q
  have hsum_eq : (∫ ξ : EuclideanSpace ℝ (Fin d), lpNorm (ENNReal.ofReal q) ξ ^ q ∂μ) =
      (d : ℝ) * ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) := by
    simp_rw [lpNorm_ofReal_rpow_eq_sum hq_pos]
    have hint_coord : ∀ i : Fin d, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ |ξ i| ^ q) μ :=
      fun i ↦ hint_norm_q.mono' (by fun_prop) (.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _)
          (by simpa [lpNorm_two_eq] using abs_le_lpNorm (p := 2) (by norm_num) ξ i)
          hq_pos.le)
    rw [integral_finsetSum _ fun i _ ↦ hint_coord i]
    dsimp only [μ]
    simp_rw [integral_abs_rpow_coord_stdGaussian hq_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hint_lp_nn : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), lpNorm (ENNReal.ofReal q) ξ ∂μ :=
    integral_nonneg fun _ ↦ lpNorm_nonneg _ _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_lp_nn q) (hjensen.trans (hsum_eq ▸
    mul_le_mul_of_nonneg_left (integral_abs_rpow_gaussianReal_le hq) (Nat.cast_nonneg d)))
    (inv_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul hint_lp_nn, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    ← Real.rpow_mul (Real.sqrt_nonneg _), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one, mul_comm]
    at hrpow

/-- Global convex upper bound for the unit $\ell_p$ ball when $p \in (1, 2)$:
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le
12 \min\{1, \, \sigma \sqrt{q} \, d^{1/q}\}$ where $q = p / (p - 1)$. -/
theorem mleRisk_unitLpBall_le_of_one_lt_lt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal
        (12 * min 1 (σ * Real.sqrt (holderConjReal p) * (d : ℝ) ^ (holderConjReal p)⁻¹)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := unitLpBall d (ENNReal.ofReal p)
  let q : ℝ := holderConjReal p
  have hp1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1.le
  have hp2_e : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2.le
  have hΘ : Θ = lpBall d (ENNReal.ofReal p) 1 := unitLpBall_def _ _
  have hcl : IsClosed Θ := hΘ ▸ isClosed_lpBall d (ENNReal.ofReal p) 1
  have hconv : Convex ℝ Θ := hΘ ▸ convex_lpBall d hp1_e 1
  have hsym : symmetral Θ = Θ := hΘ ▸ symmetral_lpBall d hp1_e 1
  have hrad : setRad (symmetral Θ) = 1 := by
    rw [hsym]
    exact setRad_unitLpBall_of_le_two hd (ENNReal.ofReal_pos.mpr (by linarith)).ne' hp2_e
  have hq_pos : 0 < q := by linarith [two_lt_holderConjReal hp1 hp2]
  let W : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), lpNorm (ENNReal.ofReal q) ξ ∂μ
  have hint_lp := integrable_lpNorm_stdGaussian (d := d) hq_pos
  have hW_pos : 0 < W := by
    let i0 : Fin d := ⟨0, by omega⟩
    have hint_coord : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ |ξ i0|) μ :=
      (integrable_norm_stdGaussian d).mono' (by fun_prop) (.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        simpa [lpNorm_two_eq] using abs_le_lpNorm (p := 2) (by norm_num) ξ i0)
    have hpos : 0 < ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
      rw [TauCeti.Probability.integral_abs_gaussianReal]; positivity
    have hcoord := integral_abs_rpow_coord_stdGaussian (d := d) (q := 1) zero_le_one i0
    simp only [Real.rpow_one] at hcoord
    exact (hcoord ▸ hpos).trans_le (integral_mono hint_coord hint_lp
      (fun ξ ↦ abs_le_lpNorm (ENNReal.ofReal_pos.mpr hq_pos).ne' ξ i0))
  let ε₀ : ℝ := Real.sqrt (σ * W)
  have hε₀ : 0 < ε₀ := Real.sqrt_pos.mpr (mul_pos hσ hW_pos)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε₀ ∩ symmetral Θ
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ B :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hε₀.le,
      zero_mem_symmetral ⟨0, zero_mem_unitLpBall _⟩⟩
  have hwidth_le : gaussianWidthSet B ≤ W := by
    rw [gaussianWidthSet_eq_integral_localSupremum]
    refine integral_mono ((memLp_of_lipschitzWith_stdGaussian
      (lipschitzWith_localSupremum_of_subset_closedBall hε₀.le Set.inter_subset_left)
      1 ENNReal.one_ne_top).integrable le_rfl) hint_lp fun ξ ↦ ?_
    rw [localSupremum_def]; refine csSup_le (Set.Nonempty.image _ ⟨0, h0_mem⟩) ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; rw [hsym, mem_unitLpBall_iff] at hx
    exact (inner_le_lpNorm_mul_lpNorm hp1 x ξ).trans
      ((mul_le_mul_of_nonneg_right hx (lpNorm_nonneg _ _)).trans_eq (one_mul _))
  have heps_le : epsStarSq Θ σ ≤ 2 * σ * W := by
    have hbdd : BddBelow {v : ℝ | ∃ ε > 0, v = ε ^ 2 + (σ ^ 2 / ε ^ 2) * gaussianWidthSet
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ) ^ 2} :=
      ⟨0, fun _ ⟨_, _, hv⟩ ↦ by rw [hv]; positivity⟩
    have hw_nn : 0 ≤ gaussianWidthSet B := by
      rw [gaussianWidthSet_eq_integral_localSupremum]
      exact integral_nonneg (localSupremum_nonneg_of_zero_mem h0_mem Set.inter_subset_left)
    have hw_sq := pow_le_pow_left₀ hw_nn hwidth_le 2
    rw [epsStarSq_def]
    refine (csInf_le hbdd ⟨ε₀, hε₀, rfl⟩).trans ((add_le_add_right (mul_le_mul_of_nonneg_left
      hw_sq (by positivity : 0 ≤ σ ^ 2 / ε₀ ^ 2)) (ε₀ ^ 2)).trans_eq ?_)
    rw [Real.sq_sqrt (mul_pos hσ hW_pos).le]; field_simp [hσ.ne', hW_pos.ne']; ring
  have hW_bound := integral_lpNorm_stdGaussian_le (d := d)
    (by linarith [two_lt_holderConjReal hp1 hp2] : 1 ≤ q)
  have heps_final : 4 * epsStarSq Θ σ ≤ 12 * (σ * Real.sqrt q * (d : ℝ) ^ q⁻¹) := by
    have h8 : 8 * Real.sqrt 2 ≤ 12 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc 4 * epsStarSq Θ σ ≤ 4 * (2 * σ * W) := by linarith
      _ ≤ 4 * (2 * σ * (Real.sqrt (2 * q) * (d : ℝ) ^ q⁻¹)) := by gcongr
      _ = (8 * Real.sqrt 2) * (σ * Real.sqrt q * (d : ℝ) ^ q⁻¹) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 12 * (σ * Real.sqrt q * (d : ℝ) ^ q⁻¹) := mul_le_mul_of_nonneg_right h8 (by positivity)
  have h4_min : ENNReal.ofReal 4 * min 1 (ENNReal.ofReal (epsStarSq Θ σ)) ≤
      ENNReal.ofReal (12 * min 1 (σ * Real.sqrt q * (d : ℝ) ^ q⁻¹)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
    simpa only [mul_one] using min_le_min (by norm_num) heps_final
  refine (mleRisk_le_convex_upper hcl hconv σ).trans ((mul_le_mul_right ?_ _).trans h4_min)
  rw [hrad, one_pow]; exact min_le_right _ _

/-- **Lemma `lem:upper-bound-p-in-(0,1)`** (note $p \in (1, 2)$ in `main.tex`):
for $p \in (1, 2)$ and $\sigma \in [d^{-1/p}, (1 + \log d)^{-1/2}]$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \le
12 \min\{1, \, \sigma \sqrt{q} \, d^{1/q}\}$. -/
theorem mleRisk_unitLpBall_le_of_mem_Icc {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (1 / (d : ℝ) ^ (1 / p)) (1 / Real.sqrt (1 + Real.log (d : ℝ)))) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal
        (12 * min 1 (σ * Real.sqrt (holderConjReal p) * (d : ℝ) ^ (holderConjReal p)⁻¹)) :=
  mleRisk_unitLpBall_le_of_one_lt_lt_two hd hp1 hp2
    (lt_of_lt_of_le (div_pos one_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)) hσ.1)

end

end Papers.arxiv_2506_10354
