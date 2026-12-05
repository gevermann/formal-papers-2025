module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-Space Power Barrier and Coordinate-Scaled Fractional Helpers

Formalizes the half-space power barrier $z(x) = (x_N)_+^\mu$ (`halfSpacePow`) from Galise–Ishii
(`arXiv:2501.08657`), together with shared 1D integral/asymptotic helpers used in
`FractionalTorsion1D`:

* `Papers.«arxiv-2501.08657».halfSpacePow`, `Papers.«arxiv-2501.08657».halfSpacePowConst`:
  growth-space membership, smoothness on $\mathbb{R}^N_+$, exact directional evaluation, and the
  Bucur–Valdinoci Lemma 2.4 dual representation (`halfSpacePowConst_eq`).
* `Papers.«arxiv-2501.08657».prop_0801prop1`, `Papers.«arxiv-2501.08657».remark_139eq1`:
  Proposition `0801prop1` (supersolution property for $\mu \in (0, s]$) and Remark `139eq1`
  ($\mathcal{I}^+_k (x_N)_+^\mu = 0$ for $1 \le k < N$).

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Integral FTC, asymptotic, and coordinate-profile helpers -/

section Helpers

lemma integral_Ioo_eq_sub {f f' : ℝ → ℝ} {a b L₀ L₁ : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hi : IntegrableOn f' (Ioo a b))
    (hL₀ : Tendsto f (𝓝[>] a) (𝓝 L₀)) (hL₁ : Tendsto f (𝓝[<] b) (𝓝 L₁)) :
    ∫ x in Ioo a b, f' x = L₁ - L₀ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hi) hL₀ hL₁

lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

lemma integral_Ioi_rpow_neg_sub_one {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    ∫ τ in Ioi a, τ ^ (-1 - p) = a ^ (-p) / p := by
  have hd : ∀ τ ∈ Ioi a, HasDerivAt (fun x : ℝ ↦ -(x ^ (-p) / p)) (τ ^ (-1 - p)) τ :=
    fun τ hτ ↦ (((Real.hasDerivAt_rpow_const (Or.inl (ha.trans hτ).ne') (p := -p)).div_const
      p).neg).congr_deriv (by rw [show -p - 1 = -1 - p by ring]; field_simp [hp.ne'])
  have hcont : ContinuousAt (fun x : ℝ ↦ -(x ^ (-p) / p)) a :=
    ((continuousAt_id.rpow_const (Or.inl ha.ne')).div_const p).neg
  have htend : Tendsto (fun x : ℝ ↦ -(x ^ (-p) / p)) atTop (𝓝 0) := by
    simpa only [zero_div, neg_zero] using ((_root_.tendsto_rpow_neg_atTop hp).div_const p).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd
    (integrableOn_Ioi_rpow_of_lt (a := -1 - p) (by linarith) ha) htend]
  ring

lemma integral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioo a c)) :
    ∫ x in Ioo a c, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioo b c, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hab hbc,
    setIntegral_union (disjoint_left.2 fun _ (h₁ : _ ∈ Ioc a b) (h₂ : _ ∈ Ioc b c) ↦
      not_lt_of_ge h₁.2 h₂.1) measurableSet_Ioc
      ((hf.mono_set (Ioo_subset_Ioo le_rfl hbc)).congr_set_ae Ioo_ae_eq_Ioc.symm)
      ((hf.mono_set (Ioo_subset_Ioo hab le_rfl)).congr_set_ae Ioo_ae_eq_Ioc.symm)]

lemma integral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a)) :
    ∫ x in Ioi a, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioi b, f x := by
  rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union
    (disjoint_left.2 fun _ (h₁ : _ ∈ Ioc a b) (h₂ : _ ∈ Ioi b) ↦ not_lt_of_ge h₁.2 h₂)
    measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hab)),
    integral_Ioc_eq_integral_Ioo]

private lemma tendsto_setIntegral_cut {f : ℝ → ℝ} {S : ℝ → Set ℝ} {A : Set ℝ}
    (hA : MeasurableSet A) (hf : IntegrableOn f A)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MeasurableSet (S ε)) (hsub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S ε ⊆ A)
    (hmem : ∀ x ∈ A, ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ∈ S ε) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S ε, f x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in A, f x)) :=
  (tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (hS.mono fun _ h ↦ hf.aestronglyMeasurable.indicator h)
    (Eventually.of_forall fun ε ↦ ae_restrict_of_forall_mem hA fun x _ ↦ by
      by_cases hx : x ∈ S ε <;> simp [hx])
    hf.norm (ae_restrict_of_forall_mem hA fun x hx ↦ Tendsto.congr'
      ((hmem x hx).mono fun ε hε ↦ (indicator_of_mem hε f).symm) tendsto_const_nhds)).congr'
    ((hS.and hsub).mono fun ε ⟨hm, hε⟩ ↦ by
      rw [setIntegral_indicator hm, inter_eq_self_of_subset_right hε])

lemma tendsto_Ioi_cut {f δ : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hδ0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ δ ε) (hδ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (δ ε), f x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioi (0 : ℝ), f x)) :=
  tendsto_setIntegral_cut measurableSet_Ioi hf (Eventually.of_forall fun _ ↦ measurableSet_Ioi)
    (hδ0.mono fun _ h ↦ Ioi_subset_Ioi h)
    fun _ hx ↦ (hδ.eventually (Iio_mem_nhds hx)).mono fun _ ↦ id

lemma tendsto_Ioo_cut {f δ : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hδ0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ δ ε) (hδ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioo (δ ε) 1, f x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, f x)) :=
  tendsto_setIntegral_cut measurableSet_Ioo hf (Eventually.of_forall fun _ ↦ measurableSet_Ioo)
    (hδ0.mono fun _ h ↦ Ioo_subset_Ioo h le_rfl)
    fun _ hx ↦ (hδ.eventually (Iio_mem_nhds hx.1)).mono fun _ h ↦ ⟨h, hx.2⟩

lemma integral_image_eq_of_eqOn {φ φ' f g : ℝ → ℝ} {S T : Set ℝ}
    (hS : MeasurableSet S) (him : φ '' S = T)
    (hd : ∀ x ∈ S, HasDerivWithinAt φ (φ' x) S x) (hinj : InjOn φ S)
    (hpt : ∀ x ∈ S, |φ' x| • f (φ x) = g x) :
    ∫ x in S, g x = ∫ y in T, f y := by
  rw [← him, integral_image_eq_integral_abs_deriv_smul hS hd hinj]
  exact (setIntegral_congr_fun hS hpt).symm

private lemma one_add_rpow_le (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    (1 + u) ^ α ≤ max 1 (2 ^ α) * u ^ α := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  rcases le_or_gt α 0 with h | h
  · exact (Real.rpow_le_rpow_of_nonpos hu0 (by linarith) h).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hu0.le α) (le_max_left _ _))
  · exact ((Real.rpow_le_rpow (by positivity) (by linarith) h.le).trans_eq
      (Real.mul_rpow two_pos.le hu0.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu0.le α))

private lemma abs_one_add_rpow_sub_one_le (α : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(1 + u) ^ α - 1| ≤ |α| * max 1 (2 ^ (α - 1)) * u := by
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖α * (1 + t) ^ (α - 1)‖ ≤ |α| * max 1 (2 ^ (α - 1)) :=
    fun t ht ↦ by
      have hb : (1 + t) ^ (α - 1) ≤ max 1 (2 ^ (α - 1)) := by
        rcases le_or_gt (α - 1) 0 with h | h
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [ht.1]) h).trans
            (by rw [Real.one_rpow]; exact le_max_left _ _)
        · exact (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) h.le).trans
            (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  simpa [Real.norm_eq_abs, Real.norm_of_nonneg hu0] using
    (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (((hasDerivAt_id' t).const_add 1).rpow_const
        (Or.inl (by linarith [ht.1]))).congr_deriv (by ring) |>.hasDerivWithinAt)
      hbd (left_mem_Icc.mpr zero_le_one) ⟨hu0, hu1⟩

lemma hasDerivAt_div_rpow {num : ℝ → ℝ} {num' s y : ℝ} (hs : s ≠ 0) (hy : 0 < y)
    (hnum : HasDerivAt num num' y) :
    HasDerivAt (fun x : ℝ ↦ num x / (2 * s * x ^ (2 * s)))
      (num' / (2 * s * y ^ (2 * s)) - num y / y ^ (1 + 2 * s)) y := by
  have dden : HasDerivAt (fun x : ℝ ↦ 2 * s * x ^ (2 * s)) (4 * s ^ 2 * y ^ (2 * s - 1)) y :=
    ((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := 2 * s)).const_mul (2 * s)).congr_deriv
      (by ring)
  refine (hnum.div dden (by positivity)).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne', Real.rpow_add hy, Real.rpow_one]
  field_simp [hs, hy.ne', (Real.rpow_pos_of_pos hy (2 * s)).ne']; ring

lemma tendsto_lastCoord_quad_div_rpow {u : EuclideanSpace ℝ (Fin 1) → ℝ} {t₀ s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hu : ContDiffAt ℝ 2 u (t₀ • eLast 1)) :
    Tendsto (fun ε : ℝ ↦ (u ((t₀ + ε) • eLast 1) + u ((t₀ - ε) • eLast 1) -
      2 * u (t₀ • eLast 1)) / (2 * s * ε ^ (2 * s))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, M, hr, _, hq⟩ := hasQuadDiffAt_of_contDiffAt hu
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
    (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 - 2 * s)).const_mul ((2 * s)⁻¹ * M))
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hε0 : 0 < ε := hε.1
  have hq' := hq (ε • eLast 1) (by
    rw [norm_smul, Real.norm_of_nonneg hε0.le, norm_eLast one_pos, mul_one]; exact hε.2)
  rw [norm_smul, Real.norm_of_nonneg hε0.le, norm_eLast one_pos, mul_one,
    ← add_smul, ← sub_smul] at hq'
  have hden : 0 < 2 * s * ε ^ (2 * s) := mul_pos (by linarith) (Real.rpow_pos_of_pos hε0 _)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  refine (div_le_div_of_nonneg_right hq' hden.le).trans_eq ?_
  rw [← Real.rpow_two ε, Real.rpow_sub hε0]; field_simp [hs₀.ne', (Real.rpow_pos_of_pos hε0 _).ne']

lemma rpow_one_sub_sq_mul {u s : ℝ} (hu : 0 < u) :
    u * (u ^ 2) ^ (-s) = u ^ (1 - 2 * s) := by
  rw [← Real.rpow_two u, ← Real.rpow_mul hu.le]
  nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; congr 1; ring

/-- Directional fractional operator on a last-coordinate profile $x \mapsto \varphi(x_N)$ vanishes
whenever $\xi_N = 0$. -/
theorem dirFracOp_comp_lastCoord_eq_zero {N : ℕ} (s : ℝ) {ξ : EuclideanSpace ℝ (Fin N)}
    (hξ : lastCoord ξ = 0) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ (fun y ↦ φ (lastCoord y)) x = 0 := by
  have heq : EqOn (secondDiffIntegrand s ξ (fun y ↦ φ (lastCoord y)) x) (fun _ ↦ 0) (Ioi 0) :=
    fun τ _ ↦ by
      rw [secondDiffIntegrand_def, lastCoord_add, lastCoord_sub, lastCoord_smul, hξ,
        mul_zero, add_zero, sub_zero, show φ (lastCoord x) + φ (lastCoord x) -
          2 * φ (lastCoord x) = 0 by ring, zero_div]
  rw [dirFracOp_def, setIntegral_congr_fun measurableSet_Ioi heq, integral_zero, mul_zero]

/-- Directional fractional operator on a last-coordinate profile $x \mapsto \varphi(x_N)$ scales
by $|\xi_N|^{2s}$. -/
theorem dirFracOp_comp_lastCoord {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (hs₀ : 0 < s) :
    dirFracOp s ξ (fun y ↦ φ (lastCoord y)) x =
      |lastCoord ξ| ^ (2 * s) * (fracConst s * ∫ τ in Ioi (0 : ℝ),
        (φ (lastCoord x + τ) + φ (lastCoord x - τ) - 2 * φ (lastCoord x)) / τ ^ (1 + 2 * s)) := by
  rcases eq_or_ne (lastCoord ξ) 0 with h0 | hne
  · rw [dirFracOp_comp_lastCoord_eq_zero s h0 φ x, h0, abs_zero,
      Real.zero_rpow (by linarith : 2 * s ≠ 0), zero_mul]
  · wlog hpos : 0 < lastCoord ξ with H
    · have hneg : 0 < lastCoord (-ξ) := by
        rw [show -ξ = (-1 : ℝ) • ξ by simp, lastCoord_smul]
        linarith [lt_of_le_of_ne (not_lt.mp hpos) hne]
      have hres := H s (-ξ) φ x hs₀ hneg.ne' hneg
      rwa [dirFracOp_neg_dir, show -ξ = (-1 : ℝ) • ξ by simp, lastCoord_smul, neg_one_mul,
        abs_neg] at hres
    set c : ℝ := lastCoord ξ
    have hcongr : EqOn (secondDiffIntegrand s ξ (fun y ↦ φ (lastCoord y)) x)
        (fun τ : ℝ ↦ c ^ (1 + 2 * s) * ((φ (lastCoord x + c * τ) + φ (lastCoord x - c * τ) -
          2 * φ (lastCoord x)) / (c * τ) ^ (1 + 2 * s))) (Ioi 0) := fun τ (hτ : 0 < τ) ↦ by
      dsimp only; rw [secondDiffIntegrand_def, lastCoord_add, lastCoord_sub, lastCoord_smul,
        show τ * lastCoord ξ = c * τ by dsimp only [c]; ring, Real.mul_rpow hpos.le hτ.le]
      field_simp [(Real.rpow_pos_of_pos hpos _).ne', (Real.rpow_pos_of_pos hτ _).ne']
    have hsub := integral_comp_mul_left_Ioi (fun u : ℝ ↦
      (φ (lastCoord x + u) + φ (lastCoord x - u) - 2 * φ (lastCoord x)) / u ^ (1 + 2 * s)) 0 hpos
    simp only [mul_zero, smul_eq_mul] at hsub
    have hpow : c ^ (1 + 2 * s) * c⁻¹ = c ^ (2 * s) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
    rw [dirFracOp_def, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      hsub, abs_of_pos hpos, ← hpow]; ring

end Helpers

/-! ### Half-space power barrier $z(x) = (x_N)_+^\mu$ -/

section HalfSpacePow

/-- The half-space power barrier $z(x) = (x_N)_+^\mu$. -/
@[expose] def halfSpacePow {N : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (max (lastCoord x) 0) ^ μ

theorem halfSpacePow_def {N : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    halfSpacePow μ x = (max (lastCoord x) 0) ^ μ := rfl

@[simp] theorem halfSpacePow_of_mem {N : ℕ} (μ : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) : halfSpacePow μ x = (lastCoord x) ^ μ := by
  rw [halfSpacePow_def, max_eq_left (mem_halfSpacePos_iff.1 hx).le]

@[simp] theorem halfSpacePow_of_notMem {N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ halfSpacePos N) : halfSpacePow μ x = 0 := by
  rw [halfSpacePow_def, max_eq_right (not_lt.1 (mem_halfSpacePos_iff.not.1 hx)),
    Real.zero_rpow hμ.ne']

theorem halfSpacePow_nonneg {N : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ halfSpacePow μ x := Real.rpow_nonneg (le_max_right _ _) _

theorem halfSpacePow_pos_of_mem {N : ℕ} (μ : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) : 0 < halfSpacePow μ x := by
  rw [halfSpacePow_of_mem μ hx]; exact Real.rpow_pos_of_pos (mem_halfSpacePos_iff.1 hx) _

theorem continuous_halfSpacePow {N : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    Continuous (halfSpacePow (N := N) μ) :=
  ((continuous_lastCoord N).max continuous_const).rpow_const fun _ ↦ Or.inr hμ.le

theorem lowerSemicontinuousOn_halfSpacePow {N : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    LowerSemicontinuousOn (halfSpacePow (N := N) μ) (halfSpacePos N) :=
  (continuous_halfSpacePow hμ).lowerSemicontinuous.lowerSemicontinuousOn _

/-- The 1D barrier constant $c_{s,\mu} = \int_0^\infty ((1+\tau)^\mu + (1-\tau)_+^\mu - 2) /
\tau^{1 + 2s} d\tau$. -/
@[expose] def halfSpacePowConst (s μ : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), ((1 + τ) ^ μ + (max (1 - τ) 0) ^ μ - 2) / τ ^ (1 + 2 * s)

theorem halfSpacePowConst_def (s μ : ℝ) :
    halfSpacePowConst s μ =
      ∫ τ in Ioi (0 : ℝ), ((1 + τ) ^ μ + (max (1 - τ) 0) ^ μ - 2) / τ ^ (1 + 2 * s) := rfl

theorem memGrowthSpace_halfSpacePow {N : ℕ} {s μ : ℝ} (_hs₀ : 0 < s) (_hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ < 2 * s) : MemGrowthSpace s (halfSpacePow (N := N) μ) := by
  refine ⟨fun x _ ξ _ ↦ ((continuous_halfSpacePow hμ₀).comp
      (continuous_const.add (continuous_id.smul continuous_const))).measurable,
    μ, ⟨hμ₀.le, hμs⟩, 1, zero_lt_one, fun x ↦ ?_⟩
  rw [one_mul, abs_of_nonneg (halfSpacePow_nonneg μ x), halfSpacePow_def]
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le ((le_abs_self _).trans
    ((abs_lastCoord_le_norm x).trans (by linarith))) (by linarith [norm_nonneg x])) hμ₀.le

theorem contDiffAt_halfSpacePow {N : ℕ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) : ContDiffAt ℝ 2 (halfSpacePow (N := N) μ) x := by
  have hclm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord y) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ lastCoord y) = lastCoordCLM N from
      funext fun y ↦ (lastCoordCLM_apply y).symm]
    exact (lastCoordCLM N).contDiff.contDiffAt
  refine (hclm.rpow_const_of_ne (p := μ) (mem_halfSpacePos_iff.1 hx).ne').congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_halfSpacePos N).mem_nhds hx] with y hy; exact halfSpacePow_of_mem μ hy

theorem integrableOn_halfSpacePowConst {s μ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ < 2 * s) :
    IntegrableOn
      (fun τ : ℝ ↦ ((1 + τ) ^ μ + (max (1 - τ) 0) ^ μ - 2) / τ ^ (1 + 2 * s)) (Ioi 0) := by
  have he : eLast 1 ∈ halfSpacePos 1 := eLast_mem_halfSpacePos zero_lt_one
  obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpacePow (μ := μ) he)
  refine (integrableOn_secondDiffIntegrand hs₀ hs₁
    (memGrowthSpace_halfSpacePow (N := 1) hs₀ hs₁ hμ₀ hμs) he hq
    (norm_eLast zero_lt_one)).congr_fun (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  rw [secondDiffIntegrand_def, halfSpacePow_def, halfSpacePow_def, halfSpacePow_def,
    lastCoord_add, lastCoord_sub, lastCoord_smul, lastCoord_eLast zero_lt_one, mul_one,
    max_eq_left (by linarith : 0 ≤ 1 + τ), max_eq_left zero_le_one, Real.one_rpow, mul_one]

theorem dirFracOp_halfSpacePow_eq {N : ℕ} (_hN : 0 < N) {s μ : ℝ} (hs₀ : 0 < s) (_hs₁ : s < 1)
    (_hμ₀ : 0 < μ) (_hμs : μ < 2 * s) {ξ : EuclideanSpace ℝ (Fin N)} (_hξ : ‖ξ‖ = 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N) :
    dirFracOp s ξ (halfSpacePow μ) x =
      fracConst s * |lastCoord ξ| ^ (2 * s) * (lastCoord x) ^ (μ - 2 * s) *
        halfSpacePowConst s μ := by
  have hx0 : 0 < lastCoord x := mem_halfSpacePos_iff.1 hx
  rw [funext (halfSpacePow_def (N := N) μ),
    dirFracOp_comp_lastCoord s ξ (fun t : ℝ ↦ (max t 0) ^ μ) x hs₀]
  have hcongr : EqOn (fun τ : ℝ ↦ ((max (lastCoord x + τ) 0) ^ μ + (max (lastCoord x - τ) 0) ^ μ -
        2 * (max (lastCoord x) 0) ^ μ) / τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ (lastCoord x) ^ (μ - (1 + 2 * s)) * (((1 + (lastCoord x)⁻¹ * τ) ^ μ +
        (max (1 - (lastCoord x)⁻¹ * τ) 0) ^ μ - 2) / ((lastCoord x)⁻¹ * τ) ^ (1 + 2 * s)))
      (Ioi 0) := fun τ (hτ : 0 < τ) ↦ by
    have hm1 : max (lastCoord x + τ) 0 = lastCoord x * (1 + (lastCoord x)⁻¹ * τ) := by
      rw [show lastCoord x + τ = lastCoord x * (1 + (lastCoord x)⁻¹ * τ) by field_simp [hx0.ne']]
      exact max_eq_left (by positivity)
    have hm2 : max (lastCoord x - τ) 0 = lastCoord x * max (1 - (lastCoord x)⁻¹ * τ) 0 := by
      rw [show lastCoord x - τ = lastCoord x * (1 - (lastCoord x)⁻¹ * τ) by field_simp [hx0.ne']]
      simpa [mul_zero] using (mul_max_of_nonneg _ 0 hx0.le).symm
    dsimp only; rw [hm1, hm2, max_eq_left hx0.le, Real.mul_rpow hx0.le (by positivity),
      Real.mul_rpow hx0.le (le_max_right _ _), Real.mul_rpow (inv_nonneg.2 hx0.le) hτ.le,
      Real.inv_rpow hx0.le, Real.rpow_sub hx0]
    field_simp [(Real.rpow_pos_of_pos hx0 μ).ne', (Real.rpow_pos_of_pos hx0 (1 + 2 * s)).ne',
      (Real.rpow_pos_of_pos hτ (1 + 2 * s)).ne']
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ ((1 + u) ^ μ + (max (1 - u) 0) ^ μ - 2) / u ^ (1 + 2 * s)) 0 (inv_pos.2 hx0)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsub,
    ← halfSpacePowConst_def, show |lastCoord ξ| ^ (2 * s) * (fracConst s *
      ((lastCoord x) ^ (μ - (1 + 2 * s)) * (lastCoord x * halfSpacePowConst s μ))) =
      fracConst s * |lastCoord ξ| ^ (2 * s) * ((lastCoord x) ^ (μ - (1 + 2 * s)) * lastCoord x) *
        halfSpacePowConst s μ by ring,
    show (lastCoord x) ^ (μ - (1 + 2 * s)) * lastCoord x = (lastCoord x) ^ (μ - 2 * s) by
      rw [← Real.rpow_add_one hx0.ne']; congr 1; ring]

theorem integrableOn_halfSpacePowConst_dual {s μ : ℝ} (_hs₀ : 0 < s) (hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ < 2 * s) :
    IntegrableOn
      (fun u : ℝ ↦ ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s)) (Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s)
  have hg_m : AEStronglyMeasurable g volume := by fun_prop
  have hsmall : IntegrableOn g (Ioo 0 1) := by
    let M : ℝ := |μ - 1| * max 1 (2 ^ (μ - 2)) + |2 * s - μ - 1| * max 1 (2 ^ (2 * s - μ - 2))
    refine (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1 - 2 * s)
      (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul M).mono' hg_m.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
    have hb1 := abs_one_add_rpow_sub_one_le (μ - 1) hu.1.le hu.2.le
    have hb2 := abs_one_add_rpow_sub_one_le (2 * s - μ - 1) hu.1.le hu.2.le
    rw [Real.norm_eq_abs]; dsimp only [g]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    have hnum : |(1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)| ≤ M * u := by
      rw [show (1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1) =
        ((1 + u) ^ (μ - 1) - 1) - ((1 + u) ^ (2 * s - μ - 1) - 1) by ring]
      refine (abs_sub _ _).trans ?_; dsimp only [M]; ring_nf at hb1 hb2 ⊢; linarith
    refine (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu.1.le _)).trans_eq ?_
    rw [mul_div_assoc]; nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_sub hu.1]
  have hlarge : IntegrableOn g (Ici 1) := by
    let C₁ : ℝ := max 1 (2 ^ (μ - 1)); let C₂ : ℝ := max 1 (2 ^ (2 * s - μ - 1))
    refine (((((integrableOn_Ioi_rpow_of_lt (a := μ - 1 - 2 * s) (by linarith)
        one_pos).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C₁).add
      (((integrableOn_Ioi_rpow_of_lt (a := -μ - 1) (by linarith)
        one_pos).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C₂))).mono' hg_m.restrict
      (ae_restrict_of_forall_mem measurableSet_Ici fun u hu ↦ ?_)
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    rw [Real.norm_eq_abs]; dsimp only [g]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    have hnum : |(1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)| ≤
        C₁ * u ^ (μ - 1) + C₂ * u ^ (2 * s - μ - 1) := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact add_le_add (one_add_rpow_le (μ - 1) hu) (one_add_rpow_le (2 * s - μ - 1) hu))
    refine (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)).trans_eq ?_
    rw [add_div, mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hu0, ← Real.rpow_sub hu0]
    congr 3; ring
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]; exact hsmall.union hlarge

private lemma integrableOn_one_add_rpow_div_Ioi {s μ a : ℝ} (hμs : μ < 2 * s) (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (μ - 1) / τ ^ (2 * s)) (Ioi a) := by
  have hmid : IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (μ - 1) / τ ^ (2 * s)) (Icc a (max a 1)) :=
    ContinuousOn.integrableOn_Icc (ContinuousOn.div ((continuousOn_const.add
      continuousOn_id).rpow_const fun τ hτ ↦ Or.inl (by dsimp; linarith [ha, hτ.1]))
      (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (lt_of_lt_of_le ha hτ.1).ne')
      fun τ hτ ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hτ.1) _).ne')
  have htail : IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (μ - 1) / τ ^ (2 * s)) (Ioi (max a 1)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := μ - 1 - 2 * s) (by linarith)
      (zero_lt_one.trans_le (le_max_right _ _))).const_mul (max 1 (2 ^ (μ - 1)))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
    have hτ0 : 0 < τ := zero_lt_one.trans_le ((le_max_right a 1).trans hτ.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hτ0.le _))]
    refine (div_le_div_of_nonneg_right (one_add_rpow_le (μ - 1) ((le_max_right a 1).trans hτ.le))
      (Real.rpow_nonneg hτ0.le _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hτ0]
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a 1)]
  exact (hmid.mono_set Ioc_subset_Icc_self).union htail

private lemma halfSpacePowConst_eps_identity {s μ ε : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ < 2 * s) (hε : 0 < ε) (hε1 : ε < 1) :
    ∫ τ in Ioi ε, ((1 + τ) ^ μ + (max (1 - τ) 0) ^ μ - 2) / τ ^ (1 + 2 * s) =
      ((1 + ε) ^ μ + (1 - ε) ^ μ - 2) / (2 * s * ε ^ (2 * s)) +
      (μ / (2 * s)) * (∫ τ in Ioo ε (ε / (1 - ε)), (1 + τ) ^ (μ - 1) / τ ^ (2 * s)) +
      (μ / (2 * s)) * ∫ u in Ioi (ε / (1 - ε)),
        ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s) := by
  let f : ℝ → ℝ := fun τ ↦ ((1 + τ) ^ μ + (max (1 - τ) 0) ^ μ - 2) / τ ^ (1 + 2 * s)
  let g : ℝ → ℝ := fun u ↦ ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s)
  let h₁ : ℝ → ℝ := fun τ ↦ (1 + τ) ^ (μ - 1) / τ ^ (2 * s)
  let h₂ : ℝ → ℝ := fun τ ↦ (1 - τ) ^ (μ - 1) / τ ^ (2 * s)
  let k₂ : ℝ → ℝ := fun u ↦ (1 + u) ^ (2 * s - μ - 1) / u ^ (2 * s)
  let F₁ : ℝ → ℝ := fun τ ↦ -((1 + τ) ^ μ + (1 - τ) ^ μ - 2) / (2 * s * τ ^ (2 * s))
  let F₂ : ℝ → ℝ := fun τ ↦ -((1 + τ) ^ μ - 2) / (2 * s * τ ^ (2 * s))
  have hf_int := integrableOn_halfSpacePowConst hs₀ hs₁ hμ₀ hμs
  have hh₁_int := integrableOn_one_add_rpow_div_Ioi hμs hε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hδ_lt : ε < ε / (1 - ε) := (lt_div_iff₀ h1ε).mpr (by nlinarith)
  have hIBP2 : (∫ τ in Ioi (1 : ℝ), f τ) - (μ / (2 * s)) * ∫ τ in Ioi (1 : ℝ), h₁ τ =
      ((2 : ℝ) ^ μ - 2) / (2 * s) := by
    have hF₂_d : ∀ τ ∈ Ioi (1 : ℝ), HasDerivAt F₂ (f τ - (μ / (2 * s)) * h₁ τ) τ := fun τ hτ ↦ by
      have hτ0 : 0 < τ := by linarith [mem_Ioi.1 hτ]
      have d1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ μ) (μ * (1 + τ) ^ (μ - 1)) τ :=
        (((hasDerivAt_id' τ).const_add 1).rpow_const (Or.inl (by linarith))).congr_deriv (by ring)
      refine (hasDerivAt_div_rpow hs₀.ne' hτ0 (d1.sub_const 2).neg).congr_deriv ?_
      dsimp only [f, h₁, Pi.neg_apply, Pi.sub_apply]
      rw [max_eq_right (by linarith [mem_Ioi.1 hτ] : 1 - τ ≤ 0), Real.zero_rpow hμ₀.ne',
        add_zero, Real.rpow_add hτ0, Real.rpow_one]
      field_simp [hs₀.ne', hτ0.ne', (Real.rpow_pos_of_pos hτ0 (2 * s)).ne']; ring
    have hL₁ : Tendsto F₂ atTop (𝓝 0) := by
      have hlim : Tendsto (fun x : ℝ ↦
          (2 * s)⁻¹ * ((2 ^ μ) * x ^ (-(2 * s - μ)) + 2 * x ^ (-(2 * s)))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (((_root_.tendsto_rpow_neg_atTop (show 0 < 2 * s - μ by linarith)).const_mul (2 ^ μ)).add
            ((_root_.tendsto_rpow_neg_atTop (show 0 < 2 * s by linarith)).const_mul 2)).const_mul
            (2 * s)⁻¹
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with τ (hτ : 1 ≤ τ)
      have hτ0 : 0 < τ := by linarith
      have hnum : |(1 + τ) ^ μ - 2| ≤ 2 ^ μ * τ ^ μ + 2 := (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_two]
        linarith [(Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 + τ by positivity)
          (by linarith : 1 + τ ≤ 2 * τ) hμ₀.le).trans_eq (Real.mul_rpow two_pos.le hτ0.le)])
      rw [Real.norm_eq_abs]; dsimp only [F₂]
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * s * τ ^ (2 * s))]
      refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
      rw [show -(2 * s - μ) = μ - 2 * s by ring, Real.rpow_sub hτ0, Real.rpow_neg hτ0.le (2 * s)]
      field_simp [hs₀.ne', (Real.rpow_pos_of_pos hτ0 (2 * s)).ne']
    have hF₂_c : ContinuousAt F₂ 1 :=
      (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
        continuousAt_const).neg.div
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero)))
        (by positivity)
    have hid := integral_Ioi_of_hasDerivAt_of_tendsto hF₂_c.continuousWithinAt hF₂_d
      ((hf_int.mono_set (Ioi_subset_Ioi zero_le_one)).sub
        ((integrableOn_one_add_rpow_div_Ioi hμs one_pos).const_mul _)) hL₁
    rw [integral_sub (f := f) (g := fun τ ↦ (μ / (2 * s)) * h₁ τ)
        (hf_int.mono_set (Ioi_subset_Ioi zero_le_one))
        ((integrableOn_one_add_rpow_div_Ioi hμs one_pos).const_mul _), integral_const_mul] at hid
    rw [hid, show F₂ 1 = -((2 : ℝ) ^ μ - 2) / (2 * s) by
      dsimp only [F₂]; rw [one_add_one_eq_two, Real.one_rpow, mul_one]]; ring
  have hh₂_int : IntegrableOn h₂ (Ioo ε 1) := by
    have hbase : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (μ - 1)) (Ioo 0 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨zero_lt_one, hμ₀⟩).congr_fun
        (fun τ _ ↦ by simp) measurableSet_Ioo
    refine ((hbase.mono_set (Ioo_subset_Ioo hε.le le_rfl)).const_mul (ε ^ (-(2 * s)))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    have hτ0 : 0 < τ := hε.trans hτ.1
    rw [Real.norm_eq_abs]; dsimp only [h₂]
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
      (Real.rpow_nonneg hτ0.le _)), div_eq_mul_inv, mul_comm _ (τ ^ (2 * s))⁻¹,
      ← Real.rpow_neg hτ0.le (2 * s)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε hτ.1.le (by linarith))
      (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
  have hIBP1 : (∫ τ in Ioo ε 1, f τ) - (μ / (2 * s)) *
        ((∫ τ in Ioo ε 1, h₁ τ) - ∫ τ in Ioo ε 1, h₂ τ) =
      -((2 : ℝ) ^ μ - 2) / (2 * s) - F₁ ε := by
    have hF₁_d : ∀ τ ∈ Ioo ε 1, HasDerivAt F₁ (f τ - (μ / (2 * s)) * (h₁ τ - h₂ τ)) τ :=
      fun τ hτ ↦ by
        have h1m : 0 < 1 - τ := sub_pos.mpr hτ.2; have hτ0 : 0 < τ := hε.trans hτ.1
        have d1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ μ) (μ * (1 + τ) ^ (μ - 1)) τ :=
          (((hasDerivAt_id' τ).const_add 1).rpow_const (Or.inl (by linarith))).congr_deriv
            (by ring)
        have d2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ μ) (-μ * (1 - τ) ^ (μ - 1)) τ :=
          (((hasDerivAt_id' τ).const_sub 1).rpow_const (Or.inl h1m.ne')).congr_deriv (by ring)
        refine (hasDerivAt_div_rpow hs₀.ne' hτ0 ((d1.add d2).sub_const 2).neg).congr_deriv ?_
        dsimp only [f, h₁, h₂, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
        rw [max_eq_left h1m.le, Real.rpow_add hτ0, Real.rpow_one]
        field_simp [hs₀.ne', hτ0.ne', (Real.rpow_pos_of_pos hτ0 (2 * s)).ne']; ring
    have hc_eps : ContinuousAt F₁ ε := by
      have : 0 < 1 + ε := by linarith
      have : 1 - ε ≠ 0 := h1ε.ne'
      have : ε ≠ 0 := hε.ne'
      have : 2 * s * ε ^ (2 * s) ≠ 0 := by positivity
      fun_prop (disch := assumption)
    have hc_one : ContinuousAt F₁ 1 := by
      have hne : 2 * s * (1 : ℝ) ^ (2 * s) ≠ 0 := by positivity
      refine ((((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).add
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hμ₀.le))).sub
        continuousAt_const).neg.div
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))) hne
    have hF1_one : F₁ 1 = -((2 : ℝ) ^ μ - 2) / (2 * s) := by
      dsimp only [F₁]; rw [one_add_one_eq_two, sub_self, Real.zero_rpow hμ₀.ne', add_zero,
        Real.one_rpow, mul_one]
    have hid := integral_Ioo_eq_sub hε1 hF₁_d
      ((hf_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le))).sub
        (((hh₁_int.mono_set Ioo_subset_Ioi_self).sub hh₂_int).const_mul _))
      hc_eps.continuousWithinAt.tendsto (hF1_one ▸ hc_one.continuousWithinAt.tendsto)
    rwa [integral_sub (f := f) (g := fun τ ↦ (μ / (2 * s)) * (h₁ τ - h₂ τ))
      (hf_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le)))
      (((hh₁_int.mono_set Ioo_subset_Ioi_self).sub hh₂_int).const_mul _),
      integral_const_mul (μ / (2 * s)) (fun τ ↦ h₁ τ - h₂ τ),
      integral_sub (hh₁_int.mono_set Ioo_subset_Ioi_self) hh₂_int] at hid
  let ψ : ℝ → ℝ := fun u ↦ u / (1 + u)
  have hψ_im : ψ '' Ioi (ε / (1 - ε)) = Ioo ε 1 := by
    ext τ; simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨fun ⟨u, hu, he⟩ ↦ he ▸ ⟨(lt_div_iff₀ (by
        linarith [(div_pos hε h1ε).trans hu])).2 (by linarith [(div_lt_iff₀ h1ε).mp hu]),
      (div_lt_one (by linarith [(div_pos hε h1ε).trans hu])).2 (by linarith)⟩, fun ⟨hετ, hτ1⟩ ↦ ?_⟩
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
    refine ⟨τ / (1 - τ), ?_, by dsimp only [ψ]; field_simp [h1τ.ne']; ring⟩
    rw [lt_div_iff₀ h1τ, div_mul_eq_mul_div, div_lt_iff₀ h1ε]; nlinarith
  have hψ_d : ∀ u ∈ Ioi (ε / (1 - ε)),
      HasDerivWithinAt ψ (((1 + u) ^ 2)⁻¹) (Ioi (ε / (1 - ε))) u := fun u hu ↦ by
    have hu0 : 0 < u := (div_pos hε h1ε).trans hu
    refine (((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 1)
      (by linarith)).congr_deriv ?_).hasDerivWithinAt
    field_simp [show 1 + u ≠ 0 by linarith]; ring
  have hψ_inj : InjOn ψ (Ioi (ε / (1 - ε))) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h1 : 0 < 1 + u₁ := by linarith [(div_pos hε h1ε).trans hu₁]
    have h2 : 0 < 1 + u₂ := by linarith [(div_pos hε h1ε).trans hu₂]
    dsimp only [ψ] at heq; rw [div_eq_div_iff h1.ne' h2.ne'] at heq; linarith
  have hψ_pt : ∀ u ∈ Ioi (ε / (1 - ε)), |((1 + u) ^ 2)⁻¹| • h₂ (ψ u) = k₂ u := fun u hu ↦ by
    have hu0 : 0 < u := (div_pos hε h1ε).trans hu; have h1u : 0 < 1 + u := by linarith
    rw [smul_eq_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos h1u))]; dsimp only [ψ, h₂, k₂]
    rw [show 1 - u / (1 + u) = (1 + u)⁻¹ by field_simp [h1u.ne']; ring, Real.inv_rpow h1u.le,
      Real.div_rpow hu0.le h1u.le, ← Real.rpow_neg h1u.le, ← Real.rpow_two (1 + u),
      ← Real.rpow_neg h1u.le, show (1 + u) ^ (2 * s - μ - 1) =
        (1 + u) ^ (-2 : ℝ) * (1 + u) ^ (-(μ - 1)) * (1 + u) ^ (2 * s) by
        rw [← Real.rpow_add h1u, ← Real.rpow_add h1u]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hu0 (2 * s)).ne', (Real.rpow_pos_of_pos h1u (2 * s)).ne']
  have hk₂_int : IntegrableOn k₂ (Ioi (ε / (1 - ε))) := by
    have hi := hh₂_int
    rw [← hψ_im, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ_d
      hψ_inj] at hi
    exact hi.congr_fun hψ_pt measurableSet_Ioi
  have hψ_eq : ∫ τ in Ioo ε 1, h₂ τ = ∫ u in Ioi (ε / (1 - ε)), k₂ u :=
    (integral_image_eq_of_eqOn measurableSet_Ioi hψ_im hψ_d hψ_inj hψ_pt).symm
  have hg_split : (∫ u in Ioi (ε / (1 - ε)), h₁ u) - ∫ u in Ioi (ε / (1 - ε)), k₂ u =
      ∫ u in Ioi (ε / (1 - ε)), g u := by
    rw [← integral_sub (integrableOn_one_add_rpow_div_Ioi hμs (div_pos hε h1ε)) hk₂_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [h₁, k₂, g]; ring
  rw [integral_Ioi_split hε1.le (hf_int.mono_set (Ioi_subset_Ioi hε.le)),
    show ∫ τ in Ioo ε 1, f τ = -((2 : ℝ) ^ μ - 2) / (2 * s) - F₁ ε +
      (μ / (2 * s)) * ((∫ τ in Ioo ε 1, h₁ τ) - ∫ τ in Ioo ε 1, h₂ τ) by linarith [hIBP1],
    show ∫ τ in Ioi 1, f τ = ((2 : ℝ) ^ μ - 2) / (2 * s) + (μ / (2 * s)) *
      ∫ τ in Ioi 1, h₁ τ by linarith [hIBP2],
    show -((2 : ℝ) ^ μ - 2) / (2 * s) - F₁ ε +
      (μ / (2 * s)) * ((∫ τ in Ioo ε 1, h₁ τ) - ∫ τ in Ioo ε 1, h₂ τ) +
      (((2 : ℝ) ^ μ - 2) / (2 * s) + (μ / (2 * s)) * ∫ τ in Ioi 1, h₁ τ) =
      -F₁ ε + (μ / (2 * s)) * ((∫ τ in Ioo ε 1, h₁ τ) + (∫ τ in Ioi 1, h₁ τ) -
        ∫ τ in Ioo ε 1, h₂ τ) by ring,
    ← integral_Ioi_split hε1.le hh₁_int, hψ_eq, integral_Ioi_split hδ_lt.le hh₁_int,
    show (∫ τ in Ioo ε (ε / (1 - ε)), h₁ τ) + (∫ x in Ioi (ε / (1 - ε)), h₁ x) -
      ∫ u in Ioi (ε / (1 - ε)), k₂ u = (∫ τ in Ioo ε (ε / (1 - ε)), h₁ τ) +
        ((∫ u in Ioi (ε / (1 - ε)), h₁ u) - ∫ u in Ioi (ε / (1 - ε)), k₂ u) by ring,
    hg_split]
  simp only [h₁, g, show -F₁ ε = ((1 + ε) ^ μ + (1 - ε) ^ μ - 2) / (2 * s * ε ^ (2 * s)) by
    dsimp only [F₁]; ring]; ring

/-- The `[BV, Lemma 2.4]` dual integral representation of `halfSpacePowConst s μ` for
$0 < \mu < 2s < 2$. -/
theorem halfSpacePowConst_eq {s μ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ < 2 * s) :
    halfSpacePowConst s μ = (μ / (2 * s)) * ∫ u in Ioi (0 : ℝ),
        ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s) := by
  let f : ℝ → ℝ := fun τ ↦ ((1 + τ) ^ μ + (max (1 - τ) 0) ^ μ - 2) / τ ^ (1 + 2 * s)
  let g : ℝ → ℝ := fun u ↦ ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s)
  let h₁ : ℝ → ℝ := fun τ ↦ (1 + τ) ^ (μ - 1) / τ ^ (2 * s)
  have hlim_LHS : Tendsto (fun ε : ℝ ↦ ∫ τ in Ioi ε, f τ) (𝓝[>] (0 : ℝ))
      (𝓝 (halfSpacePowConst s μ)) := by
    rw [halfSpacePowConst_def]
    exact tendsto_Ioi_cut (integrableOn_halfSpacePowConst hs₀ hs₁ hμ₀ hμs)
      (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h.le) continuousWithinAt_id.tendsto
  have hlim_F₁ : Tendsto (fun ε : ℝ ↦ ((1 + ε) ^ μ + (1 - ε) ^ μ - 2) / (2 * s * ε ^ (2 * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq := tendsto_lastCoord_quad_div_rpow (u := halfSpacePow (N := 1) μ) (t₀ := 1) hs₀ hs₁
      (contDiffAt_halfSpacePow (by
        simp only [mem_halfSpacePos_iff, lastCoord_smul, lastCoord_eLast one_pos, mul_one]
        exact one_pos))
    refine hq.congr' (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      fun ε hε ↦ ?_)
    simp only [halfSpacePow_def, lastCoord_smul, lastCoord_eLast one_pos, mul_one,
      max_eq_left (by linarith [hε.1] : 0 ≤ 1 + ε),
      max_eq_left (by linarith [hε.2] : 0 ≤ 1 - ε),
      max_eq_left zero_le_one, Real.one_rpow]
  have hlim_err :
      Tendsto (fun ε : ℝ ↦ ∫ τ in Ioo ε (ε / (1 - ε)), h₁ τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let C₀ : ℝ := max 1 (2 ^ (μ - 1)); have hC₀ : 0 ≤ C₀ := le_trans zero_le_one (le_max_left _ _)
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
      (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 - 2 * s)).const_mul (2 * C₀))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hδ_lt : ε < ε / (1 - ε) :=
      (lt_div_iff₀ (by linarith [hε.2])).mpr (by nlinarith [hε.1, hε.2])
    have hδ_le : ε / (1 - ε) ≤ 2 * ε :=
      (div_le_iff₀ (by linarith [hε.2])).mpr (by nlinarith [hε.1, hε.2])
    have hpt : ∀ τ ∈ Ioo ε (ε / (1 - ε)), ‖h₁ τ‖ ≤ C₀ * ε ^ (-(2 * s)) := fun τ hτ ↦ by
      have hτ0 : 0 < τ := hε.1.trans hτ.1
      have hnum : (1 + τ) ^ (μ - 1) ≤ C₀ := by
        rcases le_or_gt (μ - 1) 0 with h | h
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) h).trans (by simp [C₀])
        · exact (Real.rpow_le_rpow (by linarith) (by linarith [hτ.2.trans_le hδ_le, hε.2])
            h.le).trans (le_max_right _ _)
      rw [Real.norm_eq_abs]; dsimp only [h₁]
      rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg hτ0.le _)), div_eq_mul_inv, ← Real.rpow_neg hτ0.le (2 * s)]
      exact mul_le_mul hnum
        (Real.rpow_le_rpow_of_nonpos hε.1 hτ.1.le (show -(2 * s) ≤ 0 by linarith))
        (Real.rpow_nonneg hτ0.le _) hC₀
    have hni := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top hpt
    rw [Real.volume_real_Ioo_of_le hδ_lt.le] at hni
    have hlen : ε / (1 - ε) - ε ≤ 2 * ε ^ 2 := by
      rw [show ε / (1 - ε) - ε = ε ^ 2 / (1 - ε) by
        field_simp [(by linarith [hε.2] : 1 - ε ≠ 0)]; ring, div_le_iff₀ (by linarith [hε.2])]
      nlinarith [sq_nonneg ε, hε.2]
    refine hni.trans ((mul_le_mul_of_nonneg_left hlen (mul_nonneg hC₀
      (Real.rpow_nonneg hε.1.le _))).trans_eq ?_)
    rw [← Real.rpow_two ε, mul_left_comm, mul_assoc C₀, ← Real.rpow_add hε.1]; ring_nf
  have hlim_dual : Tendsto (fun ε : ℝ ↦ ∫ u in Ioi (ε / (1 - ε)), g u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in Ioi (0 : ℝ), g u)) :=
    tendsto_Ioi_cut (integrableOn_halfSpacePowConst_dual hs₀ hs₁ hμ₀ hμs)
      (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun _ hε ↦
        div_nonneg hε.1.le (by linarith [hε.2]))
      (by
        have h : Tendsto (fun ε : ℝ ↦ ε / (1 - ε)) (𝓝[>] 0) (𝓝 (0 / (1 - 0))) :=
          (tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)).mono_left
            nhdsWithin_le_nhds
        simpa only [sub_zero, zero_div] using h)
  have hlim_RHS : Tendsto (fun ε : ℝ ↦ ∫ τ in Ioi ε, f τ) (𝓝[>] (0 : ℝ))
      (𝓝 ((μ / (2 * s)) * ∫ u in Ioi (0 : ℝ), g u)) := by
    have hcomb := (hlim_F₁.add (hlim_err.const_mul (μ / (2 * s)))).add
      (hlim_dual.const_mul (μ / (2 * s)))
    rw [mul_zero, add_zero, zero_add] at hcomb
    exact hcomb.congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
      (halfSpacePowConst_eps_identity hs₀ hs₁ hμ₀ hμs hε.1 hε.2).symm)
  exact tendsto_nhds_unique hlim_LHS hlim_RHS

theorem halfSpacePowConst_neg {s μ : ℝ} (hμ₀ : 0 < μ) (hμs : μ < s) (hs₁ : s < 1) :
    halfSpacePowConst s μ < 0 := by
  have hs₀ : 0 < s := hμ₀.trans hμs
  rw [halfSpacePowConst_eq hs₀ hs₁ hμ₀ (by linarith)]
  have hint : IntegrableOn
      (fun u : ℝ ↦ ((1 + u) ^ (2 * s - μ - 1) - (1 + u) ^ (μ - 1)) / u ^ (2 * s)) (Ioi 0) :=
    (integrableOn_halfSpacePowConst_dual hs₀ hs₁ hμ₀ (by linarith)).neg.congr_fun
      (fun u _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have hpos_int : 0 < ∫ u in Ioi (0 : ℝ),
      ((1 + u) ^ (2 * s - μ - 1) - (1 + u) ^ (μ - 1)) / u ^ (2 * s) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hsupp : Function.support
          (fun u : ℝ ↦ ((1 + u) ^ (2 * s - μ - 1) - (1 + u) ^ (μ - 1)) / u ^ (2 * s)) ∩
          Ioi 0 = Ioi 0 := by
        ext u; simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
        exact fun hu ↦ (div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by linarith)
          (by linarith))) (Real.rpow_pos_of_pos hu _)).ne'
      rw [hsupp]; exact isOpen_Ioi.measure_pos volume nonempty_Ioi
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
        div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith))) (Real.rpow_nonneg hu.le _)
  have hneg_int : ∫ u in Ioi (0 : ℝ),
      ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s) < 0 := by
    rw [show (fun u : ℝ ↦ ((1 + u) ^ (μ - 1) - (1 + u) ^ (2 * s - μ - 1)) / u ^ (2 * s)) =
      fun u : ℝ ↦ -(((1 + u) ^ (2 * s - μ - 1) - (1 + u) ^ (μ - 1)) / u ^ (2 * s)) from
        funext fun u ↦ by ring, integral_neg]; linarith
  exact mul_neg_of_pos_of_neg (div_pos hμ₀ (by linarith)) hneg_int

theorem halfSpacePowConst_eq_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    halfSpacePowConst s s = 0 := by
  rw [halfSpacePowConst_eq hs₀ hs₁ hs₀ (by linarith)]
  have hzero : EqOn (fun u : ℝ ↦ ((1 + u) ^ (s - 1) - (1 + u) ^ (2 * s - s - 1)) / u ^ (2 * s))
      (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 0) := fun u _ ↦ by
    dsimp only; rw [show 2 * s - s - 1 = s - 1 by ring, sub_self, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, mul_zero]

theorem halfSpacePowConst_nonpos {s μ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ ≤ s) : halfSpacePowConst s μ ≤ 0 :=
  hμs.eq_or_lt.elim (fun h ↦ h ▸ (halfSpacePowConst_eq_zero hs₀ hs₁).le)
    fun h ↦ (halfSpacePowConst_neg hμ₀ h hs₁).le

theorem dirFracOp_halfSpacePow_nonpos {N : ℕ} (hN : 0 < N) {s μ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hμ₀ : 0 < μ) (hμs : μ ≤ s) {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N) :
    dirFracOp s ξ (halfSpacePow μ) x ≤ 0 := by
  rw [dirFracOp_halfSpacePow_eq hN hs₀ hs₁ hμ₀ (by linarith) hξ hx]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (fracConst_pos hs₀ hs₁).le
    (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (mem_halfSpacePos_iff.1 hx).le _))
    (halfSpacePowConst_nonpos hs₀ hs₁ hμ₀ hμs)

theorem dirFracOp_halfSpacePow_eLast {N : ℕ} (hN : 0 < N) {s μ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hμ₀ : 0 < μ) (hμs : μ < 2 * s) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) :
    dirFracOp s (eLast N) (halfSpacePow μ) x =
      fracConst s * halfSpacePowConst s μ * (lastCoord x) ^ (μ - 2 * s) := by
  rw [dirFracOp_halfSpacePow_eq hN hs₀ hs₁ hμ₀ hμs (norm_eLast hN) hx, lastCoord_eLast hN,
    abs_one, Real.one_rpow, mul_one]; ring

theorem dirFracOp_halfSpacePow_eq_eLast {N : ℕ} (hN : 0 < N) {s μ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hμ₀ : 0 < μ) (hμs : μ < 2 * s) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) :
    dirFracOp s (eLast N) (halfSpacePow μ) x =
      fracConst s * halfSpacePowConst s μ * (halfSpacePow μ x) ^ (1 - 2 * s / μ) := by
  rw [dirFracOp_halfSpacePow_eLast hN hs₀ hs₁ hμ₀ hμs hx, halfSpacePow_of_mem μ hx,
    ← Real.rpow_mul (mem_halfSpacePos_iff.1 hx).le]
  congr 2; field_simp [hμ₀.ne']

theorem truncFracOp_halfSpacePow_nonpos {N : ℕ} (hN : 0 < N) (op : TruncLapKind)
    (hkN : op.rank ≤ N) {s μ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hμ₀ : 0 < μ)
    (hμs : μ ≤ s) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N) :
    truncFracOp op s (halfSpacePow μ) x ≤ 0 := by
  cases op with
  | min k =>
    rw [truncFracOp_min]
    let ξ₀ := TauCeti.finiteOrthonormalFrame.standard ℝ hkN
    obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpacePow (μ := μ) hx)
    refine (truncFracOpMin_le_frameSumOp hs₀ hs₁
      (memGrowthSpace_halfSpacePow hs₀ hs₁ hμ₀ (by linarith)) hx hq ξ₀).trans ?_
    rw [frameSumOp_def]
    exact Finset.sum_nonpos fun i _ ↦
      dirFracOp_halfSpacePow_nonpos hN hs₀ hs₁ hμ₀ hμs (norm_frameVec ξ₀ i) hx
  | max k =>
    rw [truncFracOp_max]
    exact truncFracOpMax_le hkN fun ξ ↦ by
      rw [frameSumOp_def]
      exact Finset.sum_nonpos fun i _ ↦
        dirFracOp_halfSpacePow_nonpos hN hs₀ hs₁ hμ₀ hμs (norm_frameVec ξ i) hx

/-- Proposition `\ref{0801prop1}` (`main.tex:631-640`): for $\mu \in (0, s]$,
$z(x) = (x_N)_+^\mu$ satisfies $\mathcal{I}_\xi z(x) \le 0$ on $\mathbb{R}^N_+$ for every
unit direction $\xi \in \mathbb{S}^{N-1}$, and is a viscosity supersolution of $\mathcal{I} z = 0$
in $\mathbb{R}^N_+$. -/
theorem prop_0801prop1 {N : ℕ} (hN : 1 ≤ N) {s μ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hμ₀ : 0 < μ) (hμs : μ ≤ s) :
    (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → ∀ x ∈ halfSpacePos N,
      dirFracOp s ξ (halfSpacePow μ) x ≤ 0) ∧
    ∀ op : TruncLapKind, op.rank ≤ N →
      IsViscositySupersol op s (halfSpacePos N) (fun _ _ ↦ 0) (halfSpacePow μ) := by
  refine ⟨fun ξ hξ x hx ↦ dirFracOp_halfSpacePow_nonpos hN hs₀ hs₁ hμ₀ hμs hξ hx, fun op hkN ↦ ?_⟩
  refine isViscositySupersol_of_classical op hkN hs₀ hs₁
    (memGrowthSpace_halfSpacePow hs₀ hs₁ hμ₀ (by linarith))
    (lowerSemicontinuousOn_halfSpacePow hμ₀) (fun x hx ↦ contDiffAt_halfSpacePow hx) fun x hx ↦ ?_
  rw [add_zero]; exact truncFracOp_halfSpacePow_nonpos hN op hkN hs₀ hs₁ hμ₀ hμs hx

/-- Remark `\ref{139eq1}` (`main.tex:1783-1802`): for $1 \le k < N$ and $\mu \in (0, s]$,
$\mathcal{I}^+_k (x_N)_+^\mu = 0$ in $\mathbb{R}^N_+$, so $(x_N)_+^\mu$ is never a supersolution
of $\mathcal{I}^+_k u + u^p = 0$ in $\mathbb{R}^N_+$. -/
theorem remark_139eq1 {k N : ℕ} (_hk : 1 ≤ k) (hkN : k < N) {s μ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hμ₀ : 0 < μ) (hμs : μ ≤ s) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) :
    truncFracOpMax k s (halfSpacePow μ) x = 0 ∧
    ∀ p : ℝ, 0 < truncFracOpMax k s (halfSpacePow μ) x + (halfSpacePow μ x) ^ p := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hkN
  have hle : truncFracOpMax k s (halfSpacePow μ) x ≤ 0 := by
    simpa [truncFracOp_max] using
      truncFracOp_halfSpacePow_nonpos hN (.max k) hkN.le hs₀ hs₁ hμ₀ hμs hx
  have hge : 0 ≤ truncFracOpMax k s (halfSpacePow μ) x := by
    let ξ₀ := TauCeti.finiteOrthonormalFrame.standard ℝ hkN.le
    obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt (contDiffAt_halfSpacePow (μ := μ) hx)
    have hsum_zero : frameSumOp s ξ₀ (halfSpacePow μ) x = 0 := by
      rw [frameSumOp_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hlc : lastCoord (frameVec ξ₀ i) = 0 := by
        rw [lastCoord_apply hN, frameVec_def]
        change (ξ₀ : Fin k → Fin N → ℝ) i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = 0
        rw [TauCeti.finiteOrthonormalFrame.coe_standard]
        exact Pi.single_eq_of_ne (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) 1
      rw [dirFracOp_halfSpacePow_eq hN hs₀ hs₁ hμ₀ (by linarith) (norm_frameVec ξ₀ i) hx,
        hlc, abs_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0), mul_zero, zero_mul, zero_mul]
    rw [← hsum_zero]
    exact frameSumOp_le_truncFracOpMax hs₀ hs₁
      (memGrowthSpace_halfSpacePow hs₀ hs₁ hμ₀ (by linarith)) hx hq ξ₀
  have heq : truncFracOpMax k s (halfSpacePow μ) x = 0 := le_antisymm hle hge
  refine ⟨heq, fun p ↦ ?_⟩
  rw [heq, zero_add]; exact Real.rpow_pos_of_pos (halfSpacePow_pos_of_mem μ hx) p

end HalfSpacePow

end Papers.arxiv_2501_08657
