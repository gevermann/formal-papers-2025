module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Basic

import Mathlib.Basic.Real.Basic

/-!
# Vague Convergence Equivalence `\eqref{vague2}` on $\mathbb{R}_+$

This module completes the characterization of vague convergence on $\mathbb{R}_+ = (0, \infty]$
from Section 2 (`\eqref{vague2}`, `main.tex:236-239`), proving the
reverse implication from tail convergence $\tau_n([t, \infty]) \to \nu([t, \infty])$ ($t > 0$) to
vague convergence $\tau_n \to \nu$ and combining it with `tendsto_measure_tailSet_of_vague_tendsto`
into both the closed-tail $[t, \infty]$ and half-open $[t, \infty)$ equivalences under
non-atomicity.

## Main declarations

- `Papers.«arxiv-2503.02473».tendsto_vague_of_tendsto_tailSet`: reverse implication of
  `\eqref{vague2}` via uniform continuity on compact tail intervals $[t, \infty]$ and finite
  tail-bin approximation.
- `Papers.«arxiv-2503.02473».tendsto_vague_iff_tendsto_tailSet_of_nullSingleton`: full
  `\eqref{vague2}` equivalence on $[t, \infty]$ for non-atomic limit measures.
- `Papers.«arxiv-2503.02473».tendsto_vague_iff_tendsto_Ico_top_of_nullSingleton`: half-open
  $[t, \infty)$ form of `\eqref{vague2}` when measures have no atom at $+\infty$.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

section VagueEquivalence

open RPlus

private lemma integral_sub_le_of_finite_tail_bins {ν γ : Measure RPlus}
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts γ]
    {t : ℝ} (ht : 0 < t) {f : C_c(RPlus, ℝ)}
    (hsupp : tsupport f ⊆ tailSet t ht) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, |f x| ≤ M)
    {N : ℕ} (hN : 0 < N) {osc : ℝ}
    (hosc : ∀ x y : RPlus, x ∈ tailSet t ht → y ∈ tailSet t ht →
      dist x y ≤ t⁻¹ / (N : ℝ) → |f x - f y| ≤ osc)
    {η : ℝ} (hη : 0 ≤ η)
    (htail : ∀ k : Fin N,
      let tk := ((1 - (k.1 : ℝ) / (N : ℝ)) * t⁻¹)⁻¹
      ∃ htk : 0 < tk, |ν.real (tailSet tk htk) - γ.real (tailSet tk htk)| ≤ η) :
    |∫ x, f x ∂ν - ∫ x, f x ∂γ| ≤
      (ν.real (tailSet t ht) + γ.real (tailSet t ht)) * osc + 2 * (N : ℝ) * M * η := by
  let u : ℕ → ℝ := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) * t⁻¹
  let tval : Fin N → ℝ := fun k ↦ (u k.1)⁻¹
  have htval_pos (k : Fin N) : 0 < tval k :=
    inv_pos.mpr (mul_pos (sub_pos.mpr
      ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr k.2))) (inv_pos.mpr ht))
  have htval_ge (k : Fin N) : t ≤ tval k := by
    dsimp [tval, u]
    rw [mul_inv, inv_inv]
    have hk_nn : 0 ≤ (k.1 : ℝ) / (N : ℝ) := by positivity
    have h1 : 1 ≤ (1 - (k.1 : ℝ) / (N : ℝ))⁻¹ :=
      (one_le_inv₀ (sub_pos.mpr
        ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr k.2)))).mpr (by linarith)
    nlinarith [ht.le]
  let bin : Fin N → Set RPlus := fun k ↦
    if hk : k.1 + 1 < N then
      tailSet (tval k) (htval_pos k) \ tailSet (tval ⟨k.1 + 1, hk⟩) (htval_pos _)
    else tailSet (tval k) (htval_pos k)
  have hbin_meas (k : Fin N) : MeasurableSet (bin k) := by
    dsimp [bin]; split_ifs
    · exact (measurableSet_tailSet _).diff (measurableSet_tailSet _)
    · exact measurableSet_tailSet _
  have hbin_sub (k : Fin N) : bin k ⊆ tailSet t ht := by
    intro x hx
    have hmem_k : x ∈ tailSet (tval k) (htval_pos k) := by
      dsimp [bin] at hx; split_ifs at hx
      · exact hx.1
      · exact hx
    rw [mem_tailSet] at hmem_k ⊢
    exact (ENNReal.ofReal_le_ofReal (htval_ge k)).trans hmem_k
  have htail_k (k : Fin N) :
      |ν.real (tailSet (tval k) (htval_pos k)) - γ.real (tailSet (tval k) (htval_pos k))| ≤
        η := by
    obtain ⟨_, htk⟩ := htail k
    exact htk
  have hbin_err (k : Fin N) : |ν.real (bin k) - γ.real (bin k)| ≤ 2 * η := by
    dsimp [bin]
    split_ifs with hk
    · have hsub_set : tailSet (tval ⟨k.1 + 1, hk⟩) (htval_pos _) ⊆
          tailSet (tval k) (htval_pos k) := by
        intro x hx
        rw [mem_tailSet] at hx ⊢
        refine (ENNReal.ofReal_le_ofReal ?_).trans hx
        dsimp [tval, u]
        rw [mul_inv, inv_inv, mul_inv, inv_inv]
        refine mul_le_mul_of_nonneg_right ?_ ht.le
        refine inv_anti₀ (sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hN)).mpr
          (Nat.cast_lt.mpr hk))) ?_
        have hle : (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)
        linarith
      have hν_k : ν (tailSet (tval k) (htval_pos k)) ≠ ⊤ :=
        (isCompact_tailSet _).measure_lt_top.ne
      have hγ_k : γ (tailSet (tval k) (htval_pos k)) ≠ ⊤ :=
        (isCompact_tailSet _).measure_lt_top.ne
      rw [measureReal_sdiff hsub_set (measurableSet_tailSet _) hν_k,
        measureReal_sdiff hsub_set (measurableSet_tailSet _) hγ_k]
      have h1 := htail_k k
      have h2 := htail_k ⟨k.1 + 1, hk⟩
      let S₁ := tailSet (tval k) (htval_pos k)
      let S₂ := tailSet (tval ⟨k.1 + 1, hk⟩) (htval_pos _)
      have hsplit : (ν.real S₁ - ν.real S₂) - (γ.real S₁ - γ.real S₂) =
          (ν.real S₁ - γ.real S₁) - (ν.real S₂ - γ.real S₂) := by ring
      rw [hsplit]
      linarith [abs_sub (ν.real S₁ - γ.real S₁) (ν.real S₂ - γ.real S₂)]
    · linarith [htail_k k]
  let step : RPlus → ℝ := fun x ↦
    ∑ k : Fin N, f (ofReal (htval_pos k)) * (bin k).indicator 1 x
  have h_inv_tail (m : ℕ) (hm : m < N) (x : RPlus) :
      x ∈ tailSet (tval ⟨m, hm⟩) (htval_pos ⟨m, hm⟩) ↔ (invToReal x : ℝ) ≤ u m := by
    have h1 : x ∈ tailSet (tval ⟨m, hm⟩) (htval_pos ⟨m, hm⟩) ↔
        invToReal x ∈ invToReal '' tailSet (tval ⟨m, hm⟩) (htval_pos ⟨m, hm⟩) :=
      ⟨fun h ↦ mem_image_of_mem _ h, fun ⟨w, hw, hwz⟩ ↦ invToReal_injective hwz ▸ hw⟩
    rw [image_invToReal_tailSet] at h1
    have h_inv : (tval ⟨m, hm⟩)⁻¹ = u m := inv_inv _
    rwa [h_inv] at h1
  have hstep_close (x : RPlus) :
      |f x - step x| ≤ (tailSet t ht).indicator (fun _ ↦ osc) x := by
    by_cases hx : x ∈ tailSet t ht
    · rw [indicator_of_mem hx]
      have hx_inv : (invToReal x : ℝ) ≤ t⁻¹ := by
        have hmem : invToReal x ∈ invToReal '' tailSet t ht := mem_image_of_mem _ hx
        rwa [image_invToReal_tailSet] at hmem
      let r_inv := (invToReal x : ℝ)
      let idx := min (N - 1) (Nat.floor ((t⁻¹ - r_inv) * (N : ℝ) / t⁻¹))
      have hidx_lt : idx < N := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
      have hk₀_mem : x ∈ bin ⟨idx, hidx_lt⟩ := by
        have hle_u : r_inv ≤ u idx := by
          dsimp [u]
          have hidx_le : (idx : ℝ) ≤ (t⁻¹ - r_inv) * (N : ℝ) / t⁻¹ :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans
              (Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hx_inv) hN_pos.le)
                htinv_pos.le))
          have h1 : (idx : ℝ) / (N : ℝ) ≤ (t⁻¹ - r_inv) / t⁻¹ := by
            rw [div_le_div_iff₀ hN_pos htinv_pos]
            have h2 := (le_div_iff₀ htinv_pos).mp hidx_le
            nlinarith
          have h2 : (t⁻¹ - r_inv) / t⁻¹ = 1 - r_inv / t⁻¹ := by field_simp [htinv_pos.ne']
          have h5 : r_inv / t⁻¹ ≤ 1 - (idx : ℝ) / (N : ℝ) := by linarith
          calc r_inv = (r_inv / t⁻¹) * t⁻¹ := by field_simp [htinv_pos.ne']
            _ ≤ (1 - (idx : ℝ) / (N : ℝ)) * t⁻¹ := mul_le_mul_of_nonneg_right h5 htinv_pos.le
        dsimp [bin]
        split_ifs with hk_last
        · refine ⟨(h_inv_tail idx hidx_lt x).mpr hle_u, ?_⟩
          rw [h_inv_tail (idx + 1) hk_last x, not_le]
          have heq_min : idx = Nat.floor ((t⁻¹ - r_inv) * (N : ℝ) / t⁻¹) := by
            have hlt_sub : idx < N - 1 := by omega
            dsimp [idx] at hlt_sub ⊢; exact min_eq_right (by omega)
          have hlt_floor : (t⁻¹ - r_inv) * (N : ℝ) / t⁻¹ < ((idx + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add_one, heq_min]; exact Nat.lt_floor_add_one _
          dsimp [u]
          have h1 : (t⁻¹ - r_inv) / t⁻¹ < ((idx + 1 : ℕ) : ℝ) / (N : ℝ) := by
            rw [div_lt_div_iff₀ htinv_pos hN_pos]
            have h2 := (div_lt_iff₀ htinv_pos).mp hlt_floor
            nlinarith
          have h2 : (t⁻¹ - r_inv) / t⁻¹ = 1 - r_inv / t⁻¹ := by field_simp [htinv_pos.ne']
          have h3 : 1 - ((idx + 1 : ℕ) : ℝ) / (N : ℝ) < r_inv / t⁻¹ := by linarith
          calc (1 - ((idx + 1 : ℕ) : ℝ) / (N : ℝ)) * t⁻¹
              < (r_inv / t⁻¹) * t⁻¹ := mul_lt_mul_of_pos_right h3 htinv_pos
            _ = r_inv := by field_simp [htinv_pos.ne']
        · exact (h_inv_tail idx hidx_lt x).mpr hle_u
      have hk₀_uniq (k : Fin N) (hk : x ∈ bin k) : k = ⟨idx, hidx_lt⟩ := by
        ext; by_contra hne
        have h_ord (a b : Fin N) (hab : a.1 < b.1) (ha_in : x ∈ bin a) (hb_in : x ∈ bin b) :
            False := by
          have ha_lt : a.1 + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.2
          have h1 : u (a.1 + 1) < r_inv := by
            dsimp [bin] at ha_in
            rw [dite_eq_left ha_lt, Set.mem_sdiff, h_inv_tail (a.1 + 1) ha_lt x, not_le] at ha_in
            exact ha_in.2
          have h2 : r_inv ≤ u b.1 := by
            have hb_top : x ∈ tailSet (tval b) (htval_pos b) := by
              dsimp [bin] at hb_in; split_ifs at hb_in
              · exact hb_in.1
              · exact hb_in
            exact (h_inv_tail b.1 b.2 x).mp hb_top
          have h3 : u b.1 ≤ u (a.1 + 1) := by
            dsimp [u]
            refine mul_le_mul_of_nonneg_right ?_ htinv_pos.le
            have hle : ((a.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (b.1 : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hab))
                (Nat.cast_nonneg _)
            linarith
          linarith
        rcases lt_trichotomy k.1 idx with hlt | heq | hgt
        · exact h_ord k ⟨idx, hidx_lt⟩ hlt hk hk₀_mem
        · exact hne heq
        · exact h_ord ⟨idx, hidx_lt⟩ k hgt hk₀_mem hk
      have hstep_x : step x = f (ofReal (htval_pos ⟨idx, hidx_lt⟩)) := by
        dsimp [step]
        rw [Finset.sum_eq_single ⟨idx, hidx_lt⟩]
        · simp [hk₀_mem]
        · intro k _ hkne
          have hnot : x ∉ bin k := fun hm ↦ hkne (hk₀_uniq k hm)
          simp [hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hstep_x]
      have hdist_le : dist x (ofReal (htval_pos ⟨idx, hidx_lt⟩)) ≤ t⁻¹ / (N : ℝ) := by
        rw [dist_eq, val_ofReal, ← ENNReal.ofReal_inv_of_pos (htval_pos ⟨idx, hidx_lt⟩),
          ENNReal.toReal_ofReal (inv_nonneg.mpr (htval_pos ⟨idx, hidx_lt⟩).le)]
        have h_u_eq : (tval ⟨idx, hidx_lt⟩)⁻¹ = u idx := inv_inv _
        rw [h_u_eq]
        have hx_le_u : x.val⁻¹.toReal ≤ u idx := by
          have hmem : x ∈ tailSet (tval ⟨idx, hidx_lt⟩) (htval_pos ⟨idx, hidx_lt⟩) := by
            dsimp [bin] at hk₀_mem; split_ifs at hk₀_mem
            · exact hk₀_mem.1
            · exact hk₀_mem
          exact (h_inv_tail idx hidx_lt x).mp hmem
        rw [abs_of_nonpos (sub_nonpos.mpr hx_le_u), neg_sub]
        have hu_le : u idx ≤ t⁻¹ / (N : ℝ) + x.val⁻¹.toReal := by
          by_cases hk_last : idx + 1 < N
          · have hnot_in : x ∉ tailSet (tval ⟨idx + 1, hk_last⟩) (htval_pos _) := by
              dsimp [bin] at hk₀_mem
              rw [dite_eq_left hk_last] at hk₀_mem
              exact hk₀_mem.2
            rw [h_inv_tail (idx + 1) hk_last x, not_le] at hnot_in
            have hdiff_u : u idx - u (idx + 1) = t⁻¹ / (N : ℝ) := by
              dsimp [u]; push_cast; field_simp [hN_pos.ne']; ring
            have hxr : (invToReal x : ℝ) = x.val⁻¹.toReal := rfl
            linarith
          · have hk_eq : idx + 1 = N := by omega
            have hu_eq' : u idx = t⁻¹ / (N : ℝ) := by
              dsimp [u]
              have hk_cast : (idx : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hk_eq
              have hk_sub : (N : ℝ) - (idx : ℝ) = 1 := by linarith
              calc (1 - (idx : ℝ) / (N : ℝ)) * t⁻¹
                  = (((N : ℝ) - (idx : ℝ)) / (N : ℝ)) * t⁻¹ := by field_simp [hN_pos.ne']
                _ = (1 / (N : ℝ)) * t⁻¹ := by rw [hk_sub]
                _ = t⁻¹ / (N : ℝ) := by ring
            have hx_nn : 0 ≤ x.val⁻¹.toReal := ENNReal.toReal_nonneg
            linarith
        linarith
      have hpt_mem : ofReal (htval_pos ⟨idx, hidx_lt⟩) ∈ tailSet t ht := by
        rw [ofReal_mem_tailSet_iff]; exact htval_ge ⟨idx, hidx_lt⟩
      exact hosc x _ hx hpt_mem hdist_le
    · rw [indicator_of_notMem hx]
      have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)
      have hstep0 : step x = 0 := by
        dsimp [step]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : x ∉ bin k := fun hm ↦ hx (hbin_sub k hm)
        simp [hnot]
      rw [hfx0, hstep0, sub_self, abs_zero]
  have h_int_step (μ : Measure RPlus) [IsFiniteMeasureOnCompacts μ] :
      ∫ x, step x ∂μ = ∑ k : Fin N, f (ofReal (htval_pos k)) * μ.real (bin k) := by
    have hintk (k : Fin N) :
        Integrable (fun x ↦ f (ofReal (htval_pos k)) * (bin k).indicator 1 x) μ :=
      ((integrable_indicator_iff (hbin_meas k)).mpr (integrableOn_const
        (hs := ((isCompact_tailSet ht).measure_lt_top.trans_le'
          (measure_mono (hbin_sub k))).ne))).const_mul _
    dsimp [step]
    rw [integral_finsetSum _ fun k _ ↦ hintk k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one (hbin_meas k)]
  have h_step_diff : |∫ x, step x ∂ν - ∫ x, step x ∂γ| ≤ 2 * (N : ℝ) * M * η := by
    rw [h_int_step ν, h_int_step γ, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin N, (f (ofReal (htval_pos k)) * ν.real (bin k) -
          f (ofReal (htval_pos k)) * γ.real (bin k))|
        ≤ ∑ k : Fin N, |f (ofReal (htval_pos k)) * ν.real (bin k) -
            f (ofReal (htval_pos k)) * γ.real (bin k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (M * (2 * η)) := Finset.sum_le_sum fun k _ ↦ by
          rw [← mul_sub, abs_mul]; exact mul_le_mul (hbound _) (hbin_err k) (abs_nonneg _) hM
      _ = 2 * (N : ℝ) * M * η := by simp; ring
  have h_approx (μ : Measure RPlus) [IsFiniteMeasureOnCompacts μ] :
      |∫ x, f x ∂μ - ∫ x, step x ∂μ| ≤ μ.real (tailSet t ht) * osc := by
    have hf_int : Integrable f μ :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hs_int : Integrable step μ := by
      dsimp [step]
      refine integrable_finsetSum _ fun k _ ↦ ((integrable_indicator_iff (hbin_meas k)).mpr
        (integrableOn_const (hs := ((isCompact_tailSet ht).measure_lt_top.trans_le'
          (measure_mono (hbin_sub k))).ne))).const_mul _
    have hind_int : Integrable ((tailSet t ht).indicator (fun _ ↦ osc)) μ :=
      (integrable_indicator_iff (measurableSet_tailSet ht)).mpr
        (integrableOn_const (hs := (isCompact_tailSet ht).measure_lt_top.ne))
    rw [← integral_sub hf_int hs_int]
    calc |∫ x, (f x - step x) ∂μ|
        ≤ ∫ x, |f x - step x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (tailSet t ht).indicator (fun _ ↦ osc) x ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hind_int
            (ae_of_all _ hstep_close)
      _ = μ.real (tailSet t ht) * osc := by
          rw [integral_indicator_const _ (measurableSet_tailSet ht), smul_eq_mul]
  have h1 := h_approx ν
  have h2 := h_approx γ
  rw [abs_sub_comm (∫ x, f x ∂γ)] at h2
  linarith [abs_sub_le (∫ x, f x ∂ν) (∫ x, step x ∂ν) (∫ x, f x ∂γ),
    abs_sub_le (∫ x, step x ∂ν) (∫ x, step x ∂γ) (∫ x, f x ∂γ)]

/-- **Reverse implication in `\eqref{vague2}`** (`main.tex:236-239`):
if $\tau_n([t, \infty]) \to \nu([t, \infty])$ for every $t > 0$, then $\tau_n \to \nu$ vaguely in
`LocallyFiniteMeasure RPlus`. -/
theorem tendsto_vague_of_tendsto_tailSet {τ : ℕ → LocallyFiniteMeasure RPlus}
    {ν : LocallyFiniteMeasure RPlus}
    (htail : ∀ (t : ℝ) (ht : 0 < t),
      Tendsto (fun n ↦ (τ n : Measure RPlus) (tailSet t ht)) atTop
        (𝓝 ((ν : Measure RPlus) (tailSet t ht)))) :
    Tendsto τ atTop (𝓝 ν) := by
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  obtain ⟨t, ht, hsupp⟩ := exists_pos_subset_tailSet_of_isCompact f.hasCompactSupport
  have hK : IsCompact (tailSet t ht) := isCompact_tailSet ht
  obtain ⟨M₀, hM₀⟩ := (hK.image (continuous_abs.comp f.continuous)).bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hbound (x : RPlus) : |f x| ≤ M := by
    by_cases hx : x ∈ tailSet t ht
    · exact (hM₀ (mem_image_of_mem _ hx)).trans (le_max_left M₀ 1)
    · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)
      rw [h0, abs_zero]; exact hM_pos.le
  have h_ucont : UniformContinuousOn f (tailSet t ht) :=
    hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_ν : ℝ := (ν : Measure RPlus).real (tailSet t ht)
  have hC_nn : 0 ≤ C_ν := measureReal_nonneg
  let osc : ℝ := (ε / 4) / (2 * C_ν + 1)
  have hosc_pos : 0 < osc := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_ucont osc hosc_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (t⁻¹ / δ)
  have hN_pos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have hnn : 0 ≤ t⁻¹ / δ := by positivity
    linarith
  let η : ℝ := min 1 ((ε / 4) / (2 * (N : ℝ) * M))
  have hη_pos : 0 < η := by positivity
  have h_real_tail (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n ↦ (τ n : Measure RPlus).real (tailSet s hs)) atTop
        (𝓝 ((ν : Measure RPlus).real (tailSet s hs))) :=
    (ENNReal.tendsto_toReal (isCompact_tailSet hs).measure_lt_top.ne).comp (htail s hs)
  have h_t_close : ∀ᶠ n : ℕ in atTop,
      |(τ n : Measure RPlus).real (tailSet t ht) - C_ν| < 1 :=
    (Metric.tendsto_nhds.mp (h_real_tail t ht) 1 zero_lt_one).mono fun _ h ↦ by
      simpa [Real.dist_eq, C_ν] using h
  have h_fin_close : ∀ᶠ n : ℕ in atTop, ∀ k : Fin N,
      let tk := ((1 - (k.1 : ℝ) / (N : ℝ)) * t⁻¹)⁻¹
      ∃ htk : 0 < tk,
        |(τ n : Measure RPlus).real (tailSet tk htk) -
          (ν : Measure RPlus).real (tailSet tk htk)| < η := by
    rw [eventually_all]
    intro k
    have htk : 0 < ((1 - (k.1 : ℝ) / (N : ℝ)) * t⁻¹)⁻¹ :=
      inv_pos.mpr (mul_pos (sub_pos.mpr
        ((div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_lt.mpr k.2))) (inv_pos.mpr ht))
    exact (Metric.tendsto_nhds.mp (h_real_tail _ htk) η hη_pos).mono fun n hn ↦
      ⟨htk, by simpa [Real.dist_eq] using hn⟩
  filter_upwards [h_t_close, h_fin_close] with n ht_n hk_n
  have hosc_bound (x y : RPlus) (hx : x ∈ tailSet t ht) (hy : y ∈ tailSet t ht)
      (hdist : dist x y ≤ t⁻¹ / (N : ℝ)) : |f x - f y| ≤ osc := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hlt_δ : t⁻¹ / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_posR]; linarith [(div_lt_iff₀ hδ_pos).mp hN]
    exact (hδ x hx y hy (lt_of_le_of_lt hdist hlt_δ)).le
  have h_est := integral_sub_le_of_finite_tail_bins ht hsupp hM_pos.le hbound hN_pos hosc_bound
    hη_pos.le (fun k ↦ by obtain ⟨htk, hk⟩ := hk_n k; exact ⟨htk, hk.le⟩)
  have hτ_le : (τ n : Measure RPlus).real (tailSet t ht) ≤ C_ν + 1 := by
    linarith [(abs_lt.mp ht_n).2]
  have hterm1 : ((τ n : Measure RPlus).real (tailSet t ht) + C_ν) * osc ≤ ε / 4 := by
    have hle1 : ((τ n : Measure RPlus).real (tailSet t ht) + C_ν) * osc ≤
        (2 * C_ν + 1) * osc :=
      mul_le_mul_of_nonneg_right (by linarith) hosc_pos.le
    have heq1 : (2 * C_ν + 1) * osc = ε / 4 :=
      mul_div_cancel₀ (ε / 4) (by positivity : 2 * C_ν + 1 ≠ 0)
    linarith
  have hterm2 : 2 * (N : ℝ) * M * η ≤ ε / 4 := by
    have hη_le : η ≤ (ε / 4) / (2 * (N : ℝ) * M) := min_le_right _ _
    have hNM_pos : 0 < 2 * (N : ℝ) * M := by positivity
    have h1 := mul_le_mul_of_nonneg_left hη_le hNM_pos.le
    rw [mul_div_cancel₀ _ hNM_pos.ne'] at h1
    exact h1
  rw [Real.dist_eq]
  change |∫ x, f x ∂(τ n : Measure RPlus) - ∫ x, f x ∂(ν : Measure RPlus)| < ε
  linarith

/-- **Full `\eqref{vague2}` equivalence** (`main.tex:236-239`):
for a non-atomic limit measure `ν : LocallyFiniteMeasure RPlus`, vague convergence $\tau_n \to \nu$
is equivalent to $\tau_n([t, \infty]) \to \nu([t, \infty])$ for every $t > 0$. -/
theorem tendsto_vague_iff_tendsto_tailSet_of_nullSingleton
    (τ : ℕ → LocallyFiniteMeasure RPlus) (ν : LocallyFiniteMeasure RPlus)
    [NullSingletonClass (ν : Measure RPlus)] :
    Tendsto τ atTop (𝓝 ν) ↔
      ∀ (t : ℝ) (ht : 0 < t),
        Tendsto (fun n ↦ (τ n : Measure RPlus) (tailSet t ht)) atTop
          (𝓝 ((ν : Measure RPlus) (tailSet t ht))) :=
  ⟨fun hvague t ht ↦ tendsto_measure_tailSet_of_vague_tendsto hvague t ht,
    fun htail ↦ tendsto_vague_of_tendsto_tailSet htail⟩

/-- **Half-open `[t, ∞)` form of `\eqref{vague2}`** (`main.tex:226,238`): under the standing
assumption that $\tau_n(\{+\infty\}) = \nu(\{+\infty\}) = 0$ and $\nu$ is non-atomic, vague
convergence $\tau_n \to \nu$ is equivalent to $\tau_n([t, \infty)) \to \nu([t, \infty))$ for every
$t > 0$. -/
theorem tendsto_vague_iff_tendsto_Ico_top_of_nullSingleton
    (τ : ℕ → LocallyFiniteMeasure RPlus) (ν : LocallyFiniteMeasure RPlus)
    [NullSingletonClass (ν : Measure RPlus)]
    (hτ_top : ∀ n, (τ n : Measure RPlus) {top} = 0)
    (hν_top : (ν : Measure RPlus) {top} = 0) :
    Tendsto τ atTop (𝓝 ν) ↔
      ∀ (t : ℝ) (ht : 0 < t),
        Tendsto (fun n ↦ (τ n : Measure RPlus) (tailSet t ht \ {top})) atTop
          (𝓝 ((ν : Measure RPlus) (tailSet t ht \ {top}))) := by
  have hmeas_eq (μ : Measure RPlus) (hμ : μ {top} = 0) (t : ℝ) (ht : 0 < t) :
      μ (tailSet t ht \ {top}) = μ (tailSet t ht) :=
    measure_sdiff_null hμ
  rw [tendsto_vague_iff_tendsto_tailSet_of_nullSingleton τ ν]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa only [hmeas_eq _ hν_top t ht, hmeas_eq _ (hτ_top _) t ht] using h t ht
  · simpa only [hmeas_eq _ hν_top t ht, hmeas_eq _ (hτ_top _) t ht] using h t ht

end VagueEquivalence

end Papers.arxiv_2503_02473
