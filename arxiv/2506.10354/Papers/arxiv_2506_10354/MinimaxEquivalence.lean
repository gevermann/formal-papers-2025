module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2506_10354.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Trivial Diameter Lower Bound and Local Packing Minimax Equivalence

Establishes the two-point diameter minimax lower bound (`lem:trivial-lower-bound`), convexity
monotonicity of local Euclidean packing numbers, and minimax rate equivalence between local
packing entropy and `minimaxMSE` (`lem:equivalent-versions-of-the-minimax-rate`) with explicit
constants (including $C_2 = 128991$ at $(c_1, c_2, c_3) = (16, \sqrt{8}, 2)$).

## Main declarations

- `Papers.«arxiv-2506.10354».minimaxMSE_ge_trivial`,
  `Papers.«arxiv-2506.10354».minimaxMSE_ge_trivial_of_isBounded`
- `Papers.«arxiv-2506.10354».packingNumber_local_ne_top`,
  `Papers.«arxiv-2506.10354».packingNumber_local_mono`
- `Papers.«arxiv-2506.10354».sq_le_minimaxMSE_of_packing_ge`,
  `Papers.«arxiv-2506.10354».sq_le_minimaxMSE_of_iSup_packing_ge`,
  `Papers.«arxiv-2506.10354».sq_le_minimaxMSE_128991`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`), Appendix B.2
(`sec:proof-of-variance-convex-MLE`, `lem:trivial-lower-bound`,
`lem:equivalent-versions-of-the-minimax-rate`, and `eqn:case-delta-large`).
-/

open scoped ENNReal NNReal

namespace Papers.arxiv_2506_10354

public section

/-! ### Trivial Two-Point Diameter Lower Bound (`lem:trivial-lower-bound`) -/

private lemma minimaxMSE_ge_trivial_pair {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) {σ : ℝ} (hσ : 0 < σ)
    {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Θ) (hb : b ∈ Θ) :
    ENNReal.ofReal (1 / 16 : ℝ) * min (ENNReal.ofReal (σ ^ 2)) (edist a b ^ 2) ≤
      minimaxMSE Θ σ := by
  set α : ℝ := min σ ‖a - b‖
  have hα_nn : 0 ≤ α := le_min hσ.le (norm_nonneg _)
  have hα_le_σ : α ≤ σ := min_le_left _ _
  have hα_le_norm : α ≤ ‖b - a‖ := by
    rw [norm_sub_rev]
    exact min_le_right _ _
  let c : ℝ := if a = b then 0 else α / ‖b - a‖
  have hc0 : 0 ≤ c := by
    dsimp [c]
    split_ifs
    · exact le_rfl
    · exact div_nonneg hα_nn (norm_nonneg _)
  have hc1 : c ≤ 1 := by
    dsimp [c]
    split_ifs with hab
    · exact zero_le_one
    · have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
      exact (div_le_one hpos).mpr hα_le_norm
  let s : EuclideanSpace ℝ (Fin d) := (1 - c) • a + c • b
  have hsΘ : s ∈ Θ := hconv ha hb (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
  have hdiff : a - s = -(c • (b - a)) := by
    dsimp [s]
    module
  have hnorm : ‖a - s‖ = α := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    dsimp [c]
    split_ifs with hab
    · subst hab
      simp [α, min_eq_right hσ.le]
    · have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
      exact div_mul_cancel₀ α hne
  have hpin := le_cam_pinsker_minimaxMSE ha hsΘ hσ
  rw [hnorm] at hpin
  have hsqrt : Real.sqrt (α ^ 2 / (4 * σ ^ 2)) ≤ 1 / 2 := by
    have hdiv : α ^ 2 / (4 * σ ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
      have hsq : α ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hα_nn hα_le_σ 2
      have h4σ : 0 < 4 * σ ^ 2 := by positivity
      rw [div_le_iff₀ h4σ]
      linarith
    calc Real.sqrt (α ^ 2 / (4 * σ ^ 2))
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have h16 : (1 / 16 : ℝ) * α ^ 2 ≤
      (α ^ 2 / 8) * (1 - Real.sqrt (α ^ 2 / (4 * σ ^ 2))) := by
    nlinarith [sq_nonneg α]
  have hαsq : α ^ 2 = min (σ ^ 2) (‖a - b‖ ^ 2) := by
    rcases le_total σ ‖a - b‖ with h | h
    · have hmin : α = σ := min_eq_left h
      have hsq : σ ^ 2 ≤ ‖a - b‖ ^ 2 := pow_le_pow_left₀ hσ.le h 2
      rw [hmin, min_eq_left hsq]
    · have hmin : α = ‖a - b‖ := min_eq_right h
      have hsq : ‖a - b‖ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [hmin, min_eq_right hsq]
  have heq : ENNReal.ofReal ((1 / 16 : ℝ) * α ^ 2) =
      ENNReal.ofReal (1 / 16 : ℝ) * min (ENNReal.ofReal (σ ^ 2)) (edist a b ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), hαsq, ENNReal.ofReal_min, edist_dist, dist_eq_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact heq ▸ (ENNReal.ofReal_le_ofReal h16).trans hpin

/-- **Lemma `lem:trivial-lower-bound`** (extended-diameter form): for every $\sigma > 0$ and
every convex set $\Theta \subset \mathbb{R}^d$ (bounded or unbounded),
$\mathcal{M}(\Theta, \sigma) \ge \frac{1}{16} \min\{\sigma^2, \mathrm{diam}(\Theta)^2\}$. -/
theorem minimaxMSE_ge_trivial {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal (1 / 16 : ℝ) * min (ENNReal.ofReal (σ ^ 2)) (Metric.ediam Θ ^ 2) ≤
      minimaxMSE Θ σ := by
  have hinv : ENNReal.ofReal (1 / 16 : ℝ) = (16 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hinv, ENNReal.inv_mul_le_iff (by norm_num) (by simp)]
  rcases le_or_gt (ENNReal.ofReal (σ ^ 2)) (16 * minimaxMSE Θ σ) with hσle | hlt
  · exact (min_le_left _ _).trans hσle
  · have htop : 16 * minimaxMSE Θ σ ≠ ⊤ := hlt.ne_top
    have hdiam :
        Metric.ediam Θ ≤ ENNReal.ofReal (Real.sqrt ((16 * minimaxMSE Θ σ).toReal)) := by
      refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
      have hpair := minimaxMSE_ge_trivial_pair hconv hσ ha hb
      rw [hinv, ENNReal.inv_mul_le_iff (by norm_num) (by simp)] at hpair
      have hed : edist a b ^ 2 ≤ 16 * minimaxMSE Θ σ := by
        rcases min_le_iff.mp hpair with h1 | h2
        · exact absurd h1 hlt.not_ge
        · exact h2
      have hsq : dist a b ^ 2 ≤ (16 * minimaxMSE Θ σ).toReal := by
        rw [dist_edist]
        have h' := ENNReal.toReal_mono htop hed
        rwa [ENNReal.toReal_pow] at h'
      exact Real.le_sqrt_of_sq_le hsq
    have hdiam2 : Metric.ediam Θ ^ 2 ≤ 16 * minimaxMSE Θ σ := by
      calc Metric.ediam Θ ^ 2
          ≤ ENNReal.ofReal (Real.sqrt ((16 * minimaxMSE Θ σ).toReal)) ^ 2 :=
            pow_le_pow_left' hdiam 2
        _ = ENNReal.ofReal (Real.sqrt ((16 * minimaxMSE Θ σ).toReal) ^ 2) := by
            rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
        _ = ENNReal.ofReal ((16 * minimaxMSE Θ σ).toReal) := by
            rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        _ = 16 * minimaxMSE Θ σ := ENNReal.ofReal_toReal htop
    exact (min_le_right _ _).trans hdiam2

/-- **Lemma `lem:trivial-lower-bound`** (bounded `Metric.diam` form): for every $\sigma > 0$ and
every bounded convex set $\Theta \subset \mathbb{R}^d$,
$\frac{1}{16} \min\{\sigma^2, \mathrm{diam}(\Theta)^2\} \le \mathcal{M}(\Theta, \sigma)$. -/
theorem minimaxMSE_ge_trivial_of_isBounded {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) (hbd : Bornology.IsBounded Θ) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 16 : ℝ) * min (σ ^ 2) (Metric.diam Θ ^ 2)) ≤ minimaxMSE Θ σ := by
  have hed : Metric.ediam Θ = ENNReal.ofReal (Metric.diam Θ) := by
    rw [Metric.diam, ENNReal.ofReal_toReal hbd.ediam_ne_top]
  have h := minimaxMSE_ge_trivial hconv hσ
  rwa [hed, ← ENNReal.ofReal_pow Metric.diam_nonneg, ← ENNReal.ofReal_min,
    ← ENNReal.ofReal_mul (by norm_num)] at h

/-! ### Local Packing & Minimax Equivalence (`lem:equivalent-versions-of-the-minimax-rate`) -/

/-- The local packing number of $\Theta \cap \overline{B}(\mu, r)$ at any positive scale
$\tau > 0$ is finite. -/
lemma packingNumber_local_ne_top {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d)) {τ : ℝ≥0} (hτ : 0 < τ) (r : ℝ) :
    Metric.packingNumber τ (Θ ∩ Metric.closedBall μ r) ≠ ⊤ := by
  let rNN : ℝ≥0 := ⟨max r 0, le_max_right _ _⟩
  have hsub : Θ ∩ Metric.closedBall μ r ⊆ Metric.closedBall μ rNN :=
    Set.inter_subset_right.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))
  have hbd := TauCeti.packingNumber_le_of_subset_closedBall hτ.ne' hsub
  have hfin : (1 + 2 * (rNN : ℝ≥0∞) / τ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≠ ⊤ :=
    ENNReal.pow_ne_top (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, hτ.ne'])
  exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top hfin hbd)

private lemma packingNumber_local_toNat_le {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d)) {δ c₂ c₃ : ℝ} (hδ : 0 < δ) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) :
    ((Metric.packingNumber (⟨δ / c₂, by positivity⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat : ℝ) ≤
      (1 + 2 * c₂ * c₃) ^ d := by
  let τ : ℝ≥0 := ⟨δ / c₂, by positivity⟩
  let r : ℝ≥0 := ⟨c₃ * δ, mul_nonneg hc₃ hδ.le⟩
  have hτ : 0 < τ := by exact_mod_cast div_pos hδ hc₂
  have hne : Metric.packingNumber τ (Θ ∩ Metric.closedBall μ r) ≠ ⊤ :=
    packingNumber_local_ne_top Θ μ hτ r
  obtain ⟨S, hSsub, hSfin, hSsep, hScard⟩ := Metric.exists_set_encard_eq_packingNumber hne
  have hSfin_card : (S.encard).toNat = hSfin.toFinset.card := by
    rw [hSfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  have hle := TauCeti.card_le_of_isSeparated_of_subset_closedBall hτ.ne'
    (by rwa [hSfin.coe_toFinset])
    (by rw [hSfin.coe_toFinset]; exact hSsub.trans Set.inter_subset_right)
  rw [finrank_euclideanSpace_fin] at hle
  have hcard_eq : (Metric.packingNumber τ (Θ ∩ Metric.closedBall μ r)).toNat =
      hSfin.toFinset.card := by
    rw [← hScard, hSfin_card]
  have hratio : (1 + 2 * (r : ℝ) / (τ : ℝ) : ℝ) = 1 + 2 * c₂ * c₃ := by
    change 1 + 2 * (c₃ * δ) / (δ / c₂) = 1 + 2 * c₂ * c₃
    field_simp [hδ.ne', hc₂.ne']
  rw [show (⟨δ / c₂, by positivity⟩ : ℝ≥0) = τ from rfl,
    show c₃ * δ = (r : ℝ) from rfl, hcard_eq]
  exact hratio ▸ hle

/-- Convexity monotonicity of local packing numbers: for convex $\Theta$, $\mu \in \Theta$, and
$0 < \delta \le \delta'$, scaling toward $\mu$ embeds any $(\delta'/c_2)$-separated subset of
$\Theta \cap \overline{B}(\mu, c_3 \delta')$ into a $(\delta/c_2)$-separated subset of
$\Theta \cap \overline{B}(\mu, c_3 \delta)$. -/
theorem packingNumber_local_mono {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Θ)
    {δ δ' c₂ : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (hc₂ : 0 < c₂) (c₃ : ℝ) :
    Metric.packingNumber (⟨δ' / c₂, div_nonneg (hδ.le.trans hδδ') hc₂.le⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (c₃ * δ')) ≤
      Metric.packingNumber (⟨δ / c₂, by positivity⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (c₃ * δ)) := by
  have hδ' : 0 < δ' := lt_of_lt_of_le hδ hδδ'
  let τ : ℝ≥0 := ⟨δ / c₂, by positivity⟩
  let τ' : ℝ≥0 := ⟨δ' / c₂, div_nonneg (hδ.le.trans hδδ') hc₂.le⟩
  have hτ' : 0 < τ' := by exact_mod_cast div_pos hδ' hc₂
  have hne' : Metric.packingNumber τ' (Θ ∩ Metric.closedBall μ (c₃ * δ')) ≠ ⊤ :=
    packingNumber_local_ne_top Θ μ hτ' (c₃ * δ')
  obtain ⟨S, hSsub, _, hSsep, hScard⟩ := Metric.exists_set_encard_eq_packingNumber hne'
  let α : ℝ := δ / δ'
  have hα0 : 0 < α := div_pos hδ hδ'
  have hα1 : α ≤ 1 := (div_le_one hδ').mpr hδδ'
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (1 - α) • μ + α • x
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have h1 : α • x = α • y := by
      simpa [φ] using congrArg (fun z ↦ z - (1 - α) • μ) hxy
    exact smul_right_injective _ hα0.ne' h1
  have hφ_sub : φ '' S ⊆ Θ ∩ Metric.closedBall μ (c₃ * δ) := by
    rintro _ ⟨x, hxS, rfl⟩
    have hx := hSsub hxS
    refine ⟨hconv hμ hx.1 (sub_nonneg.mpr hα1) hα0.le (sub_add_cancel 1 α), ?_⟩
    have hx2 := hx.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hx2 ⊢
    have hdiff : φ x - μ = α • (x - μ) := by
      dsimp [φ]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
    calc α * ‖x - μ‖ ≤ α * (c₃ * δ') := mul_le_mul_of_nonneg_left hx2 hα0.le
      _ = c₃ * δ := by dsimp [α]; field_simp [hδ'.ne']
  have hφ_sep : Metric.IsSeparated τ (φ '' S) := by
    rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg φ h)
    have hsep := hSsep hxS hyS hxy
    dsimp only at hsep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)] at hsep
    have hdiff : φ x - φ y = α • (x - y) := by
      dsimp [φ]
      module
    have hdist_φ : (τ : ℝ) < dist (φ x) (φ y) := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hα0, ← dist_eq_norm]
      have hτ_eq : (τ : ℝ) = α * (τ' : ℝ) := by
        change δ / c₂ = (δ / δ') * (δ' / c₂)
        field_simp [hδ'.ne', hc₂.ne']
      rw [hτ_eq]
      exact mul_lt_mul_of_pos_left hsep hα0
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt (NNReal.coe_nonneg τ) hdist_φ)).mpr hdist_φ
  calc Metric.packingNumber (⟨δ' / c₂, div_nonneg (hδ.le.trans hδδ') hc₂.le⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (c₃ * δ'))
      = S.encard := hScard.symm
    _ = (φ '' S).encard := (hφ_inj.encard_image S).symm
    _ ≤ Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ)) :=
        hφ_sep.encard_le_packingNumber hφ_sub

private lemma fano_packing_branch {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d)}
    {σ δ c₁ c₂ c₃ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS5 : 5 ≤ S.card)
    (hSsub : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Θ ∩ Metric.closedBall μ (δ / Real.sqrt c₁))
    (hSsep : Metric.IsSeparated (ENNReal.ofReal (δ / (c₂ * c₃ * Real.sqrt c₁)))
      (S : Set (EuclideanSpace ℝ (Fin d))))
    (hlogM : δ ^ 2 / (c₁ * σ ^ 2) ≤ Real.log (S.card : ℝ)) :
    δ ^ 2 ≤ (4 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 / 2 - Real.log 2 / Real.log 5)) *
      (minimaxMSE Θ σ).toReal := by
  have hS2 : 2 ≤ S.card := by omega
  have hc₁_pos : 0 < c₁ := by linarith
  let δsep : ℝ := δ / (c₂ * c₃ * Real.sqrt c₁)
  have hδsep : 0 ≤ δsep := by positivity
  have hsep' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δsep ≤ ‖u - v‖ := by
    intro u hu v hv huv
    have h := hSsep hu hv huv
    dsimp only at h
    rw [edist_dist, dist_eq_norm] at h
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr (sub_ne_zero.mpr huv))).mp h |>.le
  have hkl : ∀ u ∈ S, ‖u - μ‖ ^ 2 / (2 * σ ^ 2) ≤ (1 / 2 : ℝ) * Real.log (S.card : ℝ) := by
    intro u hu
    have hu_ball : ‖u - μ‖ ≤ δ / Real.sqrt c₁ := by
      have hm := (hSsub hu).2
      rwa [Metric.mem_closedBall, dist_eq_norm] at hm
    have hsq : ‖u - μ‖ ^ 2 ≤ δ ^ 2 / c₁ := by
      calc ‖u - μ‖ ^ 2 ≤ (δ / Real.sqrt c₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_ball 2
        _ = δ ^ 2 / c₁ := by rw [div_pow, Real.sq_sqrt hc₁_pos.le]
    calc ‖u - μ‖ ^ 2 / (2 * σ ^ 2)
        ≤ (δ ^ 2 / c₁) / (2 * σ ^ 2) := by gcongr
      _ = (1 / 2 : ℝ) * (δ ^ 2 / (c₁ * σ ^ 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.log (S.card : ℝ) := by gcongr
  have hfano := fano_minimaxMSE hS2 (hSsub.trans Set.inter_subset_left) hδsep hsep' μ hσ hkl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlogS : Real.log 5 ≤ Real.log (S.card : ℝ) := by
    refine Real.log_le_log (by norm_num) ?_
    exact_mod_cast hS5
  have hfrac_le : Real.log 2 / Real.log (S.card : ℝ) ≤ Real.log 2 / Real.log 5 :=
    div_le_div_of_nonneg_left hlog2.le hlog5 hlogS
  have h1sub : 1 / 2 - Real.log 2 / Real.log 5 ≤
      1 - ((1 / 2 : ℝ) * Real.log (S.card : ℝ) + Real.log 2) / Real.log (S.card : ℝ) := by
    have hne : Real.log (S.card : ℝ) ≠ 0 := (lt_of_lt_of_le hlog5 hlogS).ne'
    have heq : 1 - ((1 / 2 : ℝ) * Real.log (S.card : ℝ) + Real.log 2) / Real.log (S.card : ℝ) =
        1 / 2 - Real.log 2 / Real.log (S.card : ℝ) := by
      field_simp [hne]
      ring
    linarith
  have hpos_const : 0 < 1 / 2 - Real.log 2 / Real.log 5 := by
    have h45 : Real.log (2 ^ 2 : ℝ) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at h45
    have : Real.log 2 / Real.log 5 < 1 / 2 := (div_lt_iff₀ hlog5).mpr (by linarith)
    linarith
  have hmin_top : minimaxMSE Θ σ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxMSE_le_noise_dim Θ σ)
  have hreal : (δsep ^ 2 / 4) * (1 / 2 - Real.log 2 / Real.log 5) ≤
      (minimaxMSE Θ σ).toReal := by
    have hmono := mul_le_mul_of_nonneg_left h1sub (by positivity : 0 ≤ δsep ^ 2 / 4)
    refine hmono.trans ?_
    exact ENNReal.ofReal_le_iff_le_toReal hmin_top |>.mp hfano
  have hδsep_sq : δsep ^ 2 / 4 = δ ^ 2 / (4 * c₂ ^ 2 * c₃ ^ 2 * c₁) := by
    dsimp [δsep]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc₁_pos.le]
    ring
  rw [hδsep_sq] at hreal
  have hden : 0 < 4 * c₂ ^ 2 * c₃ ^ 2 * c₁ := by positivity
  have hreal2 : δ ^ 2 / (4 * c₂ ^ 2 * c₃ ^ 2 * c₁) ≤
      (minimaxMSE Θ σ).toReal / (1 / 2 - Real.log 2 / Real.log 5) :=
    (le_div_iff₀ hpos_const).mpr hreal
  calc
    δ ^ 2 = (4 * c₂ ^ 2 * c₃ ^ 2 * c₁) * (δ ^ 2 / (4 * c₂ ^ 2 * c₃ ^ 2 * c₁)) := by
      field_simp [hden.ne']
    _ ≤ (4 * c₂ ^ 2 * c₃ ^ 2 * c₁) *
        ((minimaxMSE Θ σ).toReal / (1 / 2 - Real.log 2 / Real.log 5)) :=
      mul_le_mul_of_nonneg_left hreal2 hden.le
    _ = (4 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 / 2 - Real.log 2 / Real.log 5)) *
        (minimaxMSE Θ σ).toReal := by
      ring

private lemma bh_packing_branch {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d)}
    {σ δ c₁ c₂ c₃ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS2 : 2 ≤ S.card) (hS4 : S.card ≤ 4)
    (hSsub : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Θ ∩ Metric.closedBall μ (δ / Real.sqrt c₁))
    (hSsep : Metric.IsSeparated (ENNReal.ofReal (δ / (c₂ * c₃ * Real.sqrt c₁)))
      (S : Set (EuclideanSpace ℝ (Fin d))))
    (hlogM : δ ^ 2 / (c₁ * σ ^ 2) ≤ Real.log (S.card : ℝ)) :
    δ ^ 2 ≤ (8 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 - Real.sqrt (15 / 16))) *
      (minimaxMSE Θ σ).toReal := by
  have hc₁_pos : 0 < c₁ := by linarith
  obtain ⟨η, hη, η', hη', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hηΘ : η ∈ Θ := (hSsub hη).1
  have hη'Θ : η' ∈ Θ := (hSsub hη').1
  have hsep : δ / (c₂ * c₃ * Real.sqrt c₁) ≤ ‖η - η'‖ := by
    have h := hSsep hη hη' hne
    dsimp only at h
    rw [edist_dist, dist_eq_norm] at h
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp h |>.le
  have htri : ‖η - η'‖ ≤ 2 * (δ / Real.sqrt c₁) := by
    have h1 : ‖η - μ‖ ≤ δ / Real.sqrt c₁ := by
      have hm := (hSsub hη).2
      rwa [Metric.mem_closedBall, dist_eq_norm] at hm
    have h2 : ‖η' - μ‖ ≤ δ / Real.sqrt c₁ := by
      have hm := (hSsub hη').2
      rwa [Metric.mem_closedBall, dist_eq_norm] at hm
    calc ‖η - η'‖ = ‖(η - μ) - (η' - μ)‖ := by congr 1; abel
      _ ≤ ‖η - μ‖ + ‖η' - μ‖ := norm_sub_le _ _
      _ ≤ 2 * (δ / Real.sqrt c₁) := by linarith
  have hexp : (1 / 16 : ℝ) ≤ Real.exp (-(‖η - η'‖ ^ 2 / (2 * σ ^ 2))) := by
    have hkl_le : ‖η - η'‖ ^ 2 / (2 * σ ^ 2) ≤ 2 * Real.log (S.card : ℝ) := by
      have hsq : ‖η - η'‖ ^ 2 ≤ 4 * (δ ^ 2 / c₁) := by
        calc ‖η - η'‖ ^ 2 ≤ (2 * (δ / Real.sqrt c₁)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 * (δ ^ 2 / c₁) := by rw [mul_pow, div_pow, Real.sq_sqrt hc₁_pos.le]; ring
      calc ‖η - η'‖ ^ 2 / (2 * σ ^ 2)
          ≤ (4 * (δ ^ 2 / c₁)) / (2 * σ ^ 2) := by gcongr
        _ = 2 * (δ ^ 2 / (c₁ * σ ^ 2)) := by ring
        _ ≤ 2 * Real.log (S.card : ℝ) := by gcongr
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    have hlog_pow : -(2 * Real.log (S.card : ℝ)) = Real.log (((S.card : ℝ) ^ 2)⁻¹) := by
      rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    have h16 : (1 / 16 : ℝ) ≤ ((S.card : ℝ) ^ 2)⁻¹ := by
      have hle4 : (S.card : ℝ) ≤ 4 := by exact_mod_cast hS4
      have hsq16 : (S.card : ℝ) ^ 2 ≤ 16 := by nlinarith
      rw [one_div]
      exact (inv_anti₀ (by positivity) hsq16).trans_eq (by norm_num)
    calc (1 / 16 : ℝ) ≤ ((S.card : ℝ) ^ 2)⁻¹ := h16
      _ = Real.exp (Real.log (((S.card : ℝ) ^ 2)⁻¹)) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (-(2 * Real.log (S.card : ℝ))) := by rw [hlog_pow]
      _ ≤ Real.exp (-(‖η - η'‖ ^ 2 / (2 * σ ^ 2))) := Real.exp_le_exp.mpr (neg_le_neg hkl_le)
  have hsqrt_le : Real.sqrt (1 - Real.exp (-(‖η - η'‖ ^ 2 / (2 * σ ^ 2)))) ≤
      Real.sqrt (15 / 16) := by
    refine Real.sqrt_le_sqrt ?_
    linarith
  have h15_pos : 0 < 1 - Real.sqrt (15 / 16 : ℝ) := by
    have hlt : Real.sqrt (15 / 16 : ℝ) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      norm_num
    linarith
  have hbh := le_cam_bretagnolleHuber_minimaxMSE hηΘ hη'Θ hσ
  have hmin_top : minimaxMSE Θ σ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxMSE_le_noise_dim Θ σ)
  have hreal : (δ ^ 2 / (8 * c₂ ^ 2 * c₃ ^ 2 * c₁)) * (1 - Real.sqrt (15 / 16)) ≤
      (minimaxMSE Θ σ).toReal := by
    have hsq_sep : δ ^ 2 / (8 * c₂ ^ 2 * c₃ ^ 2 * c₁) ≤ ‖η - η'‖ ^ 2 / 8 := by
      have hsq : (δ / (c₂ * c₃ * Real.sqrt c₁)) ^ 2 ≤ ‖η - η'‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsep 2
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc₁_pos.le] at hsq
      have hsq8 : δ ^ 2 / (8 * c₂ ^ 2 * c₃ ^ 2 * c₁) = (δ ^ 2 / (c₂ ^ 2 * c₃ ^ 2 * c₁)) / 8 := by
        ring
      linarith
    have hmul := mul_le_mul hsq_sep (by linarith : 1 - Real.sqrt (15 / 16) ≤
      1 - Real.sqrt (1 - Real.exp (-(‖η - η'‖ ^ 2 / (2 * σ ^ 2))))) h15_pos.le (by positivity)
    exact hmul.trans ((ENNReal.ofReal_le_iff_le_toReal hmin_top).mp hbh)
  have hden : 0 < 8 * c₂ ^ 2 * c₃ ^ 2 * c₁ := by positivity
  have hreal2 : δ ^ 2 / (8 * c₂ ^ 2 * c₃ ^ 2 * c₁) ≤
      (minimaxMSE Θ σ).toReal / (1 - Real.sqrt (15 / 16)) :=
    (le_div_iff₀ h15_pos).mpr hreal
  calc
    δ ^ 2 = (8 * c₂ ^ 2 * c₃ ^ 2 * c₁) * (δ ^ 2 / (8 * c₂ ^ 2 * c₃ ^ 2 * c₁)) := by
      field_simp [hden.ne']
    _ ≤ (8 * c₂ ^ 2 * c₃ ^ 2 * c₁) *
        ((minimaxMSE Θ σ).toReal / (1 - Real.sqrt (15 / 16))) :=
      mul_le_mul_of_nonneg_left hreal2 hden.le
    _ = (8 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 - Real.sqrt (15 / 16))) *
        (minimaxMSE Θ σ).toReal := by
      ring

/-- **Lemma `lem:equivalent-versions-of-the-minimax-rate`** (witnessed form):
for convex $\Theta \subset \mathbb{R}^d$, $\sigma > 0$, $\delta > 0$, and constants
$c_1, c_2, c_3 > 1$, if there is $\mu \in \Theta$ with
$\frac{\delta^2}{c_1 \sigma^2} \le
\log M(\frac{\delta}{c_2}, \Theta \cap \overline{B}(\mu, c_3 \delta))$,
then $\delta^2 \le c_4(c_1, c_2, c_3) \, \mathcal{M}(\Theta, \sigma)$. -/
theorem sq_le_minimaxMSE_of_packing_ge {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) {σ δ c₁ c₂ c₃ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    (hpack : ∃ μ ∈ Θ, δ ^ 2 / (c₁ * σ ^ 2) ≤
      Real.log ((Metric.packingNumber (⟨δ / c₂, by positivity⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat : ℝ)) :
    δ ^ 2 ≤ max (4 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 / 2 - Real.log 2 / Real.log 5))
        (8 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 - Real.sqrt (15 / 16))) *
      (minimaxMSE Θ σ).toReal := by
  obtain ⟨μ, hμ, hpackμ⟩ := hpack
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  have hc₃_pos : 0 < c₃ := by linarith
  let δ' : ℝ := δ / (c₃ * Real.sqrt c₁)
  have hδ' : 0 < δ' := by positivity
  have hδ'le : δ' ≤ δ := by
    have hge1 : 1 ≤ c₃ * Real.sqrt c₁ := by
      have hs1 : 1 ≤ Real.sqrt c₁ := Real.one_le_sqrt.mpr hc₁.le
      nlinarith
    exact div_le_self hδ.le hge1
  have hmono := packingNumber_local_mono hconv hμ hδ' hδ'le hc₂_pos c₃
  let τ : ℝ≥0 := ⟨δ / c₂, by positivity⟩
  let τ' : ℝ≥0 := ⟨δ' / c₂, by positivity⟩
  have hτ' : 0 < τ' := by exact_mod_cast div_pos hδ' hc₂_pos
  have hne' : Metric.packingNumber τ' (Θ ∩ Metric.closedBall μ (c₃ * δ')) ≠ ⊤ :=
    packingNumber_local_ne_top Θ μ hτ' (c₃ * δ')
  have hτ : 0 < τ := by
    change (0 : ℝ) < δ / c₂
    positivity
  have hne : Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ)) ≠ ⊤ :=
    packingNumber_local_ne_top Θ μ hτ (c₃ * δ)
  have htoNat : (Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat ≤
      (Metric.packingNumber τ' (Θ ∩ Metric.closedBall μ (c₃ * δ'))).toNat :=
    ENat.toNat_le_toNat hmono hne'
  have hpos1 : 1 ≤ (Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat := by
    have h1 : 1 ≤ Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ)) := by
      rw [Order.one_le_iff_pos, Metric.packingNumber_pos_iff]
      exact ⟨μ, hμ, Metric.mem_closedBall_self (by positivity)⟩
    exact (ENat.toNat_le_toNat h1 hne).trans_eq' (by simp)
  have hlog_mono : Real.log ((Metric.packingNumber τ
        (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat : ℝ) ≤
      Real.log ((Metric.packingNumber τ' (Θ ∩ Metric.closedBall μ (c₃ * δ'))).toNat : ℝ) := by
    refine Real.log_le_log (Nat.cast_pos.mpr hpos1) ?_
    exact Nat.cast_le.mpr htoNat
  have hτ'_eq : τ' = ⟨δ / (c₂ * c₃ * Real.sqrt c₁), by positivity⟩ := by
    ext
    change (δ / (c₃ * Real.sqrt c₁)) / c₂ = δ / (c₂ * c₃ * Real.sqrt c₁)
    ring
  have hr_eq : c₃ * δ' = δ / Real.sqrt c₁ := by
    dsimp [δ']
    field_simp [hc₃_pos.ne']
  obtain ⟨Sset, hSsub, hSfin, hSsep, hScard⟩ := Metric.exists_set_encard_eq_packingNumber hne'
  let S : Finset (EuclideanSpace ℝ (Fin d)) := hSfin.toFinset
  have hScard_eq :
      S.card = (Metric.packingNumber τ' (Θ ∩ Metric.closedBall μ (c₃ * δ'))).toNat := by
    have h := congrArg ENat.toNat hScard
    rw [hSfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast] at h
    exact h
  have hlogM : δ ^ 2 / (c₁ * σ ^ 2) ≤ Real.log (S.card : ℝ) := by
    rw [hScard_eq]
    exact hpackμ.trans hlog_mono
  have hS_not_le1 : ¬ S.card ≤ 1 := by
    intro hle1
    have hcard_pos : 1 ≤ S.card := by
      rw [hScard_eq]
      exact hpos1.trans htoNat
    have hcard1 : S.card = 1 := by omega
    rw [hcard1, Nat.cast_one, Real.log_one] at hlogM
    have hpos_lhs : 0 < δ ^ 2 / (c₁ * σ ^ 2) := by positivity
    linarith
  have hS2 : 2 ≤ S.card := by omega
  have hSsub' : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Θ ∩ Metric.closedBall μ (δ / Real.sqrt c₁) := by
    simpa [S, hr_eq] using hSsub
  have hτ'_ofReal : (τ' : ℝ≥0∞) = ENNReal.ofReal (δ / (c₂ * c₃ * Real.sqrt c₁)) := by
    rw [← ENNReal.ofReal_coe_nnreal, hτ'_eq]
    rfl
  have hSsep' : Metric.IsSeparated (ENNReal.ofReal (δ / (c₂ * c₃ * Real.sqrt c₁)))
      (S : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa [S, hτ'_ofReal] using hSsep
  have hmin_nn : 0 ≤ (minimaxMSE Θ σ).toReal := ENNReal.toReal_nonneg
  by_cases hS5 : 5 ≤ S.card
  · exact (fano_packing_branch hσ hδ hc₁ hc₂ hc₃ hS5 hSsub' hSsep' hlogM).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hmin_nn)
  · exact (bh_packing_branch hσ hδ hc₁ hc₂ hc₃ hS2 (by omega) hSsub' hSsep' hlogM).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hmin_nn)

/-- **Lemma `lem:equivalent-versions-of-the-minimax-rate`** (supremum form matching `main.tex`):
for convex $\Theta \subset \mathbb{R}^d$, $\sigma > 0$, $\delta > 0$, and $c_1, c_2, c_3 > 1$,
if $\frac{\delta^2}{c_1 \sigma^2} \le \sup_{\mu \in \Theta}
\log M(\frac{\delta}{c_2}, \Theta \cap \overline{B}(\mu, c_3 \delta))$,
then $\delta^2 \le c_4(c_1, c_2, c_3) \, \mathcal{M}(\Theta, \sigma)$. -/
theorem sq_le_minimaxMSE_of_iSup_packing_ge {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) {σ δ c₁ c₂ c₃ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hc₃ : 1 < c₃)
    (hpack : δ ^ 2 / (c₁ * σ ^ 2) ≤ ⨆ μ ∈ Θ,
      Real.log ((Metric.packingNumber (⟨δ / c₂, by positivity⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat : ℝ)) :
    δ ^ 2 ≤ max (4 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 / 2 - Real.log 2 / Real.log 5))
        (8 * c₂ ^ 2 * c₃ ^ 2 * c₁ / (1 - Real.sqrt (15 / 16))) *
      (minimaxMSE Θ σ).toReal := by
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  have hc₃_pos : 0 < c₃ := by linarith
  have hpos_lhs : 0 < δ ^ 2 / (c₁ * σ ^ 2) := by positivity
  let τ : ℝ≥0 := ⟨δ / c₂, by positivity⟩
  have hneΘ : Θ.Nonempty := by
    by_contra hmt
    rw [Set.not_nonempty_iff_eq_empty] at hmt
    subst hmt
    have hzero : (⨆ μ : EuclideanSpace ℝ (Fin d), ⨆ (_ : μ ∈ (∅ : Set _)),
        Real.log ((Metric.packingNumber τ
          (∅ ∩ Metric.closedBall μ (c₃ * δ))).toNat : ℝ)) = 0 := by
      simp
    linarith
  let N : EuclideanSpace ℝ (Fin d) → ℕ := fun μ ↦
    (Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ))).toNat
  let S : Set ℕ := {n : ℕ | ∃ μ ∈ Θ, N μ = n}
  have hS_ne : S.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := hneΘ
    exact ⟨N μ₀, μ₀, hμ₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Nat.floor ((1 + 2 * c₂ * c₃) ^ d), ?_⟩
    rintro n ⟨μ, _, rfl⟩
    exact Nat.le_floor (packingNumber_local_toNat_le Θ μ hδ hc₂_pos hc₃_pos.le)
  obtain ⟨μmax, hμmax, hNmax⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hN_pos : ∀ μ ∈ Θ, 1 ≤ N μ := fun μ hμ ↦ by
    have hτ : 0 < τ := by
      change (0 : ℝ) < δ / c₂
      positivity
    have hne := packingNumber_local_ne_top Θ μ hτ (c₃ * δ)
    have h1 : 1 ≤ Metric.packingNumber τ (Θ ∩ Metric.closedBall μ (c₃ * δ)) := by
      rw [Order.one_le_iff_pos, Metric.packingNumber_pos_iff]
      exact ⟨μ, hμ, Metric.mem_closedBall_self (by positivity)⟩
    exact (ENat.toNat_le_toNat h1 hne).trans_eq' (by simp)
  have hlog_le : ∀ μ : EuclideanSpace ℝ (Fin d),
      (⨆ (_ : μ ∈ Θ), Real.log (N μ : ℝ)) ≤ Real.log (N μmax : ℝ) := fun μ ↦ by
    by_cases hμ : μ ∈ Θ
    · have hle_sup : N μ ≤ sSup S := le_csSup hS_bdd ⟨μ, hμ, rfl⟩
      rw [← hNmax] at hle_sup
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (hN_pos μ hμ)) (Nat.cast_le.mpr hle_sup)
      simpa [hμ] using hlog
    · have hlog0 : 0 ≤ Real.log (N μmax : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (hN_pos μmax hμmax))
      simpa [hμ] using hlog0
  have hiSup_le : (⨆ μ ∈ Θ, Real.log (N μ : ℝ)) ≤ Real.log (N μmax : ℝ) :=
    ciSup_le hlog_le
  exact sq_le_minimaxMSE_of_packing_ge hconv hσ hδ hc₁ hc₂ hc₃
    ⟨μmax, hμmax, hpack.trans hiSup_le⟩

/-- Explicit constant specialization of `lem:equivalent-versions-of-the-minimax-rate` for
$(c_1, c_2, c_3) = (16, \sqrt{8}, 2)$, yielding constant $128991$ as in `eqn:case-delta-large`. -/
theorem sq_le_minimaxMSE_128991 {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Θ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hpack : ∃ μ ∈ Θ, δ ^ 2 / (16 * σ ^ 2) ≤
      Real.log ((Metric.packingNumber (⟨δ / Real.sqrt 8, by positivity⟩ : ℝ≥0)
        (Θ ∩ Metric.closedBall μ (2 * δ))).toNat : ℝ)) :
    δ ^ 2 ≤ 128991 * (minimaxMSE Θ σ).toReal := by
  have hc₁ : (1 : ℝ) < 16 := by norm_num
  have hc₂ : (1 : ℝ) < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hc₃ : (1 : ℝ) < 2 := by norm_num
  have hmain := sq_le_minimaxMSE_of_packing_ge hconv hσ hδ hc₁ hc₂ hc₃ hpack
  have hconst1 : 4 * (Real.sqrt 8) ^ 2 * 2 ^ 2 * 16 / (1 / 2 - Real.log 2 / Real.log 5) ≤
      128991 := by
    rw [Real.sq_sqrt (by norm_num)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hpow : Real.log ((2 : ℝ) ^ 16) < Real.log ((5 : ℝ) ^ 7) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    have hratio : Real.log 2 / Real.log 5 < 7 / 16 :=
      (div_lt_div_iff₀ hlog5 (by norm_num)).mpr (by push_cast at hpow; linarith)
    have hden_ge : (1 / 16 : ℝ) ≤ 1 / 2 - Real.log 2 / Real.log 5 := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hconst2 : 8 * (Real.sqrt 8) ^ 2 * 2 ^ 2 * 16 / (1 - Real.sqrt (15 / 16)) ≤ 128991 := by
    rw [Real.sq_sqrt (by norm_num)]
    have h15_lt : Real.sqrt (15 / 16 : ℝ) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num
    have hden_pos : 0 < 1 - Real.sqrt (15 / 16 : ℝ) := by linarith
    have hsqrt_15 : Real.sqrt (15 / 16 : ℝ) = Real.sqrt 15 / 4 := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h15_sq : 128991 * Real.sqrt 15 ≤ 499580 := by
      have hsq : (128991 * Real.sqrt 15) ^ 2 ≤ 499580 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    rw [div_le_iff₀ hden_pos, hsqrt_15]
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right (max_le hconst1 hconst2) ENNReal.toReal_nonneg)

end

end Papers.arxiv_2506_10354
