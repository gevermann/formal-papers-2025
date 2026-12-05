module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignUnit

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2501_11652.KernelReduction

/-!
# General-`T` Structure, Periodicity, and Discontinuities of `\overline{H}_{m, M}`

Formalization of the structural results at the start of Section 5.4 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, compiled lines 1969–1984 and 2007):

- Endpoint periodicity `\overline{H}_{m, M}(t, T) = \overline{H}_{m, M}(t, -T)` on `(-T, T]`,
  parameter-variation identity `\overline{H}_{m, M} = \overline{G}_m - M ∫ \overline{G}_m
  \overline{H}_{m, M}`, and extension of bounds from `[-T, T]^2 \ D_t` to `[-T, T]^2`.
- Integer `s`-discontinuities (Remark 5.20, lines 1978–1980): lateral limits
  `reflPieceGreenSndBreakLeft`, jump formula, and existence of nonzero jumps.
- Diagonal branch `\overline{q}(s)` for arbitrary `T > 0`: lateral limits (`qBarLeftLimit`,
  `qBarBreakLeft`) and endpoint periodicity `\overline{q}(T) = \overline{q}(-T)`.

Verified under standard Lean axioms. Source discrepancies: none in lines 1969–1984.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

private lemma ae_ne_const (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]

private lemma finite_reflBreakSet_local (T : ℝ) : (reflBreakSet T).Finite :=
  (Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset fun _ hx ↦
    let ⟨k, hk⟩ := mem_reflBreakSet.mp hx; ⟨k, hk.symm⟩

private lemma finite_reflBreakSetAt_local (T t : ℝ) : (reflBreakSetAt T t).Finite :=
  (finite_reflBreakSet_local T).union
    ((Set.finite_singleton t).union (Set.finite_singleton (-t)))

private lemma compl_finite_mem_nhdsWithin_Ioi {S : Set ℝ} (hS : S.Finite) (s : ℝ) :
    Sᶜ ∈ 𝓝[>] s := by
  have ho : IsOpen (S \ {s})ᶜ := (hS.subset Set.sdiff_subset).isClosed.isOpen_compl
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds fun h ↦ h.2 rfl),
    self_mem_nhdsWithin] with x hx1 hx2 hxS
  exact hx1 ⟨hxS, ne_of_gt hx2⟩

private lemma volume_pieceInterval_eq_zero_of_not_Ioo {T : ℝ} {k : PieceIndex T}
    (hk : (k.1 : ℝ) ∉ Ioo (-T) T) : volume (pieceInterval T k.1) = 0 := by
  have hcc := pieceIndex_coe_mem_Icc k
  let k0 : ℤ := k.1; change volume (pieceInterval T k0) = 0
  rcases eq_or_lt_of_le hcc.1 with hleft | hlt1
  · have hkn : k0 ≤ 0 := by exact_mod_cast (by linarith [hcc.2] : (k0 : ℝ) ≤ 0)
    let N : ℕ := (-k0).toNat; have hkN : k0 = -(N : ℤ) := by omega
    have hcast : (k0 : ℝ) = -(N : ℝ) := by exact_mod_cast hkN
    rw [show T = (N : ℝ) by linarith, hkN]; exact volume_pieceInterval_neg_natCast N
  · have hright : (k0 : ℝ) = T := le_antisymm hcc.2 (not_lt.mp fun hlt2 ↦ hk ⟨hlt1, hlt2⟩)
    have hkp : 0 ≤ k0 := by exact_mod_cast (by linarith [hcc.1, hcc.2] : (0 : ℝ) ≤ k0)
    let N : ℕ := k0.toNat; have hkN : k0 = (N : ℤ) := by omega
    have hcast : (k0 : ℝ) = (N : ℝ) := by exact_mod_cast hkN
    rw [show T = (N : ℝ) by linarith, hkN]; exact volume_pieceInterval_natCast N

private lemma pieceMatrix_inv_col_of_not_Ioo {T m M : ℝ}
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) {j : PieceIndex T}
    (hj : (j.1 : ℝ) ∉ Ioo (-T) T) (i : PieceIndex T) :
    (pieceMatrix T M (reflGreen T m))⁻¹ i j = if i = j then 1 else 0 := by
  have hvol := volume_pieceInterval_eq_zero_of_not_Ioo hj
  have hcol : ∀ k, pieceMatrix T M (reflGreen T m) k j = if k = j then 1 else 0 := fun k ↦ by
    rw [pieceMatrix_apply, setIntegral_measure_zero _ hvol, mul_zero, add_zero]
  have hmul : ((pieceMatrix T M (reflGreen T m))⁻¹ * pieceMatrix T M (reflGreen T m)) i j =
      if i = j then 1 else 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
  rwa [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk ↦ by rw [hcol k]; simp [hk])
    (fun h ↦ absurd (Finset.mem_univ j) h), hcol j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    mul_one] at hmul

private lemma setIntegral_pieceInterval_period_fst {T m : ℝ} (i : PieceIndex T) :
    ∫ r in pieceInterval T i.1, reflGreen T m T r =
      ∫ r in pieceInterval T i.1, reflGreen T m (-T) r := by
  refine setIntegral_congr_ae (measurableSet_pieceInterval T i.1) ?_
  filter_upwards [ae_ne_const (-T), ae_ne_const T] with r hr1 hr2 hr
  have hm := pieceInterval_subset_Icc T i.1 hr
  exact reflGreen_period_fst ⟨hm.1.lt_of_ne' hr1, hm.2.lt_of_ne hr2⟩

private lemma continuous_setIntegral_pieceInterval_reflGreen_local
    (T m : ℝ) (i : PieceIndex T) :
    Continuous (fun t ↦ ∫ r in pieceInterval T i.1, reflGreen T m t r) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1 / |Real.sin (m * T)|)
    (Eventually.of_forall fun _ ↦ ((measurable_reflGreen T m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs]; exact abs_reflGreen_le T m t r)
    (integrableOn_const ((measure_mono (pieceInterval_subset_Icc T i.1)).trans_lt
      measure_Icc_lt_top).ne) ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_const t₀)] with r hr
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [reflGreen_of_lt hlt]
    exact (by simp only [reflGreenLower_def]; fun_prop :
      ContinuousAt (fun t ↦ reflGreenLower T m t r) t₀).tendsto.congr' (by
        filter_upwards [Ioi_mem_nhds hlt] with t ht; exact (reflGreen_of_lt ht).symm)
  · rw [reflGreen_of_le hgt.le]
    exact (by simp only [reflGreenUpper_def]; fun_prop :
      ContinuousAt (fun t ↦ reflGreenUpper T m t r) t₀).tendsto.congr' (by
        filter_upwards [Iio_mem_nhds hgt] with t (ht : t < r); exact (reflGreen_of_le ht.le).symm)

private lemma continuousAt_reflGreen_snd_of_ne_local {T m j t : ℝ} (hne : t ≠ j) :
    ContinuousAt (reflGreen T m j) t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (by simp only [reflGreenLower_def]; fun_prop :
      Continuous (fun s ↦ reflGreenLower T m j s)).continuousAt.congr (by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < j); exact (reflGreen_of_lt hs).symm)
  · exact (by simp only [reflGreenUpper_def]; fun_prop :
      Continuous (fun s ↦ reflGreenUpper T m j s)).continuousAt.congr (by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : j < s); exact (reflGreen_of_le hs.le).symm)

private lemma tendsto_reflGreen_snd_right_general (T m u s₀ : ℝ) :
    Tendsto (reflGreen T m u) (𝓝[>] s₀) (𝓝 (reflGreen T m u s₀)) := by
  by_cases h : u = s₀
  · subst h; simpa only [reflGreen_of_le le_rfl] using tendsto_reflGreen_snd_right T m u
  · exact (continuousAt_reflGreen_snd_of_ne_local (Ne.symm h)).tendsto.mono_left
      nhdsWithin_le_nhds

private lemma tendsto_reflGreen_snd_left_general (T m u s₀ : ℝ) :
    Tendsto (reflGreen T m u) (𝓝[<] s₀)
      (𝓝 (if u = s₀ then reflGreenLower T m u s₀ else reflGreen T m u s₀)) := by
  by_cases h : u = s₀
  · subst h; simp only [↓reduceIte]; exact tendsto_reflGreen_snd_left T m u
  · simp only [h, ↓reduceIte]
    exact (continuousAt_reflGreen_snd_of_ne_local (Ne.symm h)).tendsto.mono_left
      nhdsWithin_le_nhds

/-! ### 1. Endpoint periodicity, variation formula, and bound extension -/

private lemma reflGreenUpper_T_T_eq_reflGreenLower_T_neg_T {T : ℝ} (hT : 0 ≤ T) (m : ℝ) :
    reflGreenUpper T m T T = reflGreenLower T m T (-T) := by
  rw [reflGreenUpper_def, reflGreenLower_def, show T + T = 2 * T by ring,
    abs_of_nonneg (by linarith), show T + -T = 0 by ring, abs_zero, sub_zero,
    show T - T + T = T by ring, show m * (T - 2 * T) = -(m * T) by ring,
    show m * (0 - T) = -(m * T) by ring, Real.cos_neg, Real.sin_neg]
  ring

private lemma reflGreenUpper_T_T_eq_neg_T_neg_T {T : ℝ} (hT : 0 ≤ T) (m : ℝ) :
    reflGreenUpper T m T T = reflGreenUpper T m (-T) (-T) := by
  rw [reflGreenUpper_def, reflGreenUpper_def, show T + T = 2 * T by ring,
    show (-T : ℝ) + -T = -(2 * T) by ring, abs_neg, abs_of_nonneg (by linarith),
    show T - T + T = T by ring, show T - -T + -T = T by ring]

/-- Endpoint periodicity of `\overline{H}_{m, M}` in `s` on `(-T, T]` (`0 < T`, `det A ≠ 0`):
`\overline{H}_{m, M}(t, T) = \overline{H}_{m, M}(t, -T)` for all `t ∈ (-T, T]`. -/
theorem reflPieceGreen_period_snd_Ioc {T m M t : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (ht : t ∈ Ioc (-T) T) :
    reflPieceGreen T m M t T = reflPieceGreen T m M t (-T) := by
  rcases eq_or_lt_of_le ht.2 with htT | hlt
  · rw [htT, reflPieceGreen_eq_sum_pieceInterval hT.le, reflPieceGreen_eq_sum_pieceInterval hT.le,
      reflGreen_of_le le_rfl, reflGreen_of_lt (by linarith : -T < T),
      reflGreenUpper_T_T_eq_reflGreenLower_T_neg_T hT.le]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j.1 : ℝ) ∈ Ioo (-T) T
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [reflGreen_period_snd hj]
    · have hvol := volume_pieceInterval_eq_zero_of_not_Ioo hj
      have h0 : ∀ s : ℝ, ∑ i : PieceIndex T, reflGreen T m j.1 s *
          (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m T r = 0 := fun s ↦
        Finset.sum_eq_zero fun i _ ↦ by
          rw [pieceMatrix_inv_col_of_not_Ioo hdet hj i]
          split_ifs with hij
          · subst hij; rw [setIntegral_measure_zero _ hvol, mul_zero]
          · simp
      rw [h0 T, h0 (-T)]
  · exact reflPieceGreen_period_snd hT hdet ⟨ht.1, hlt⟩

/-- Exact variation identity with reference parameter `M₁ = 0`:
`\overline{H}_{m, M}(t, s) = \overline{G}_m(t, s) - M ∫_{-T}^T \overline{G}_m(t, r)
\overline{H}_{m, M}([r], s) dr` for all `0 ≤ T`, `det A ≠ 0`, and `t, s : ℝ`. -/
theorem reflPieceGreen_eq_reflGreen_sub_integral {T m M : ℝ} (hT : 0 ≤ T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (t s : ℝ) :
    reflPieceGreen T m M t s = reflGreen T m t s -
      M * ∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M (truncZero r) s := by
  have hG_int : IntegrableOn (reflGreen T m t) (Icc (-T) T) :=
    (integrableOn_const (C := 1 / |Real.sin (m * T)|) measure_Icc_lt_top.ne).mono'
      ((measurable_reflGreen T m).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
      (Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_reflGreen_le T m t r)
  rw [intervalIntegral_mul_truncZero hT (v := fun k : ℤ ↦ reflPieceGreen T m M k s) hG_int,
    reflPieceGreen_eq_sum_pieceInterval hT]
  have hcol : ∀ k : PieceIndex T, reflPieceGreen T m M k.1 s =
      ∑ j : PieceIndex T, (pieceMatrix T M (reflGreen T m))⁻¹ k j * reflGreen T m j.1 s :=
    fun k ↦ combinedKernel_apply_index hT hdet k s
  congr 2; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcol i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right-continuity of `s ↦ reflPieceGreen T m M t s` at every point `s₀ ∈ ℝ`. -/
theorem tendsto_reflPieceGreen_snd_right_general {T : ℝ} (hT : 0 ≤ T) (m M t s₀ : ℝ) :
    Tendsto (reflPieceGreen T m M t) (𝓝[>] s₀) (𝓝 (reflPieceGreen T m M t s₀)) := by
  have hfn : reflPieceGreen T m M t = fun s ↦ reflGreen T m t s - M * ∑ j : PieceIndex T,
      ∑ i : PieceIndex T, reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r :=
    funext fun s ↦ reflPieceGreen_eq_sum_pieceInterval hT m M t s
  rw [hfn]
  exact (tendsto_reflGreen_snd_right_general T m t s₀).sub (tendsto_const_nhds.mul
    (tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun _ _ ↦
      ((tendsto_reflGreen_snd_right_general T m j.1 s₀).mul tendsto_const_nhds).mul
        tendsto_const_nhds))

private lemma tendsto_reflPieceGreen_fst_at_neg_T_right_of_T {T : ℝ} (hT : 0 < T) (m M : ℝ) :
    Tendsto (fun t ↦ reflPieceGreen T m M t T) (𝓝[>] (-T)) (𝓝 (reflPieceGreen T m M (-T) T)) := by
  let F : ℝ → ℝ := fun t ↦ reflGreenUpper T m t T - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    reflGreen T m j.1 T * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
      ∫ r in pieceInterval T i.1, reflGreen T m t r
  have hFc : Continuous F :=
    ((continuous_reflGreenUpper T m).comp (continuous_id.prodMk continuous_const)).sub
      (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (continuous_setIntegral_pieceInterval_reflGreen_local T m i)))
  have hFeq : ∀ t ≤ T, reflPieceGreen T m M t T = F t := fun t ht ↦ by
    simp only [F, reflPieceGreen_eq_sum_pieceInterval hT.le, reflGreen_of_le ht]
  rw [hFeq (-T) (by linarith)]
  refine (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (-T : ℝ) < T))] with t ht
  exact (hFeq t ht.le).symm

private lemma reflPieceGreen_closedProp_of_off_breakSet {T m M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    {P : ℝ → Prop} (hP_closed : ∀ {a : ℝ} {f : Filter ℝ} {φ : ℝ → ℝ},
      Tendsto φ f (𝓝 a) → f.NeBot → (∀ᶠ x in f, P (φ x)) → P a)
    (hoff : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      P (reflPieceGreen T m M t s)) :
    ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, P (reflPieceGreen T m M t s) := by
  have hhalf : ∀ t ∈ Icc (-T) T, ∀ s ∈ Ico (-T) T, P (reflPieceGreen T m M t s) :=
    fun t ht s hs ↦ by
      refine hP_closed (tendsto_reflPieceGreen_snd_right_general hT.le m M t s) inferInstance ?_
      filter_upwards [compl_finite_mem_nhdsWithin_Ioi (finite_reflBreakSetAt_local T t) s,
        nhdsWithin_le_nhds (Iio_mem_nhds hs.2), self_mem_nhdsWithin] with x hx1 hx2 hx3
      exact hoff t ht x ⟨hs.1.trans hx3.le, hx2.le⟩ hx1
  have hIoc : ∀ t ∈ Ioc (-T) T, P (reflPieceGreen T m M t T) := fun t ht ↦ by
    rw [reflPieceGreen_period_snd_Ioc hT hdet ht]
    exact hhalf t ⟨ht.1.le, ht.2⟩ (-T) ⟨le_rfl, by linarith⟩
  intro t ht s hs
  rcases eq_or_lt_of_le hs.2 with hsT | hlt
  · rw [hsT]
    rcases eq_or_lt_of_le ht.1 with htnT | ht_gt
    · rw [← htnT]
      refine hP_closed (tendsto_reflPieceGreen_fst_at_neg_T_right_of_T hT m M) inferInstance ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (-T : ℝ) < T)),
        self_mem_nhdsWithin] with x hx1 hx2
      exact hIoc x ⟨hx2, hx1.le⟩
    · exact hIoc t ⟨ht_gt, ht.2⟩
  · exact hhalf t ht s ⟨hs.1, hlt⟩

/-- Extending a lower bound `c ≤ \overline{H}_{m, M}(t, s)` from `[-T, T]^2 \ D_t` to all of
`[-T, T]^2` for arbitrary `T > 0`. -/
theorem reflPieceGreen_ge_of_off_breakSet_general {T m M c : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hge : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      c ≤ reflPieceGreen T m M t s) :
    ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, c ≤ reflPieceGreen T m M t s :=
  reflPieceGreen_closedProp_of_off_breakSet hT hdet
    (fun hlim _ hev ↦ ge_of_tendsto hlim hev) hge

/-- Extending an upper bound `\overline{H}_{m, M}(t, s) ≤ c` from `[-T, T]^2 \ D_t` to all of
`[-T, T]^2` for arbitrary `T > 0`. -/
theorem reflPieceGreen_le_of_off_breakSet_general {T m M c : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hle : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      reflPieceGreen T m M t s ≤ c) :
    ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, reflPieceGreen T m M t s ≤ c :=
  reflPieceGreen_closedProp_of_off_breakSet hT hdet
    (fun hlim _ hev ↦ le_of_tendsto hlim hev) hle

/-! ### 2. Integer `s`-discontinuities (Remark at lines 1978–1980) -/

/-- Left lateral limit `\overline{H}_{m, M}(t, n⁻) = \lim_{s → n⁻} \overline{H}_{m, M}(t, s)`
at an integer breakpoint `n ∈ D`. -/
@[expose] noncomputable def reflPieceGreenSndBreakLeft (T m M t : ℝ) (n : PieceIndex T) : ℝ :=
  (if t = (n.1 : ℝ) then reflGreenLower T m t t else reflGreen T m t n.1) -
    M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      (if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1) *
        (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r

/-- Definitional unfolding of `reflPieceGreenSndBreakLeft`. -/
theorem reflPieceGreenSndBreakLeft_def (T m M t : ℝ) (n : PieceIndex T) :
    reflPieceGreenSndBreakLeft T m M t n =
      (if t = (n.1 : ℝ) then reflGreenLower T m t t else reflGreen T m t n.1) -
        M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
          (if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1) *
            (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m t r := rfl

/-- Left lateral limit in `s` at an integer breakpoint `n : PieceIndex T`:
`\overline{H}_{m, M}(t, s) → reflPieceGreenSndBreakLeft T m M t n` as `s → n⁻`. -/
theorem tendsto_reflPieceGreen_snd_break_left {T : ℝ} (hT : 0 ≤ T) (m M t : ℝ) (n : PieceIndex T) :
    Tendsto (reflPieceGreen T m M t) (𝓝[<] (n.1 : ℝ))
      (𝓝 (reflPieceGreenSndBreakLeft T m M t n)) := by
  have hhead : Tendsto (reflGreen T m t) (𝓝[<] (n.1 : ℝ))
      (𝓝 (if t = (n.1 : ℝ) then reflGreenLower T m t t else reflGreen T m t n.1)) := by
    by_cases ht : t = (n.1 : ℝ)
    · simp only [ht, ↓reduceIte]; exact tendsto_reflGreen_snd_left T m n.1
    · simp only [ht, ↓reduceIte]
      exact (continuousAt_reflGreen_snd_of_ne_local fun h ↦ ht h.symm).tendsto.mono_left
        nhdsWithin_le_nhds
  have hj_lim : ∀ j : PieceIndex T, Tendsto (reflGreen T m j.1) (𝓝[<] (n.1 : ℝ))
      (𝓝 (if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1)) := fun j ↦ by
    by_cases hj : j = n
    · subst hj; simp only [↓reduceIte]; exact tendsto_reflGreen_snd_left T m j.1
    · simp only [hj, ↓reduceIte]
      exact (continuousAt_reflGreen_snd_of_ne_local fun h ↦
        hj (Subtype.ext (Int.cast_inj.mp h.symm))).tendsto.mono_left nhdsWithin_le_nhds
  have hfn : reflPieceGreen T m M t = fun s ↦ reflGreen T m t s - M * ∑ j : PieceIndex T,
      ∑ i : PieceIndex T, reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r :=
    funext fun s ↦ reflPieceGreen_eq_sum_pieceInterval hT m M t s
  rw [hfn, reflPieceGreenSndBreakLeft_def]
  exact hhead.sub (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_finsetSum Finset.univ fun _ _ ↦
      ((hj_lim j).mul tendsto_const_nhds).mul tendsto_const_nhds))

/-- Right lateral limit in `s` at an integer breakpoint `n : PieceIndex T`:
`\overline{H}_{m, M}(t, s) → \overline{H}_{m, M}(t, n)` as `s → n⁺`. -/
theorem tendsto_reflPieceGreen_snd_break_right {T : ℝ} (hT : 0 ≤ T) (m M t : ℝ)
    (n : PieceIndex T) :
    Tendsto (reflPieceGreen T m M t) (𝓝[>] (n.1 : ℝ)) (𝓝 (reflPieceGreen T m M t n.1)) :=
  tendsto_reflPieceGreen_snd_right_general hT m M t n.1

/-- Jump formula at an integer breakpoint `n : PieceIndex T`:
`\overline{H}_{m, M}(t, n⁻) - \overline{H}_{m, M}(t, n⁺) =
(if t = n then 1 else 0) - M ∑_i (A⁻¹)_{i, n} ∫_{pieceInterval T i} \overline{G}_m(t, r) dr`. -/
theorem reflPieceGreenSndBreakLeft_sub {T : ℝ} (hT : 0 ≤ T) {m M t : ℝ}
    (hsin : Real.sin (m * T) ≠ 0) (n : PieceIndex T) :
    reflPieceGreenSndBreakLeft T m M t n - reflPieceGreen T m M t n.1 =
      (if t = (n.1 : ℝ) then (1 : ℝ) else 0) - M * ∑ i : PieceIndex T,
        (pieceMatrix T M (reflGreen T m))⁻¹ i n *
          ∫ r in pieceInterval T i.1, reflGreen T m t r := by
  rw [reflPieceGreenSndBreakLeft_def, reflPieceGreen_eq_sum_pieceInterval hT]
  have hhead : (if t = (n.1 : ℝ) then reflGreenLower T m t t else reflGreen T m t n.1) -
      reflGreen T m t n.1 = if t = (n.1 : ℝ) then (1 : ℝ) else 0 := by
    split_ifs with h
    · rw [h, reflGreen_of_le le_rfl]; exact reflGreenLower_sub_reflGreenUpper_diag hsin n.1
    · exact sub_self _
  have hdiff : ∀ j : PieceIndex T,
      ((if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1) -
        reflGreen T m j.1 n.1) = if j = n then (1 : ℝ) else 0 := fun j ↦ by
    split_ifs with h
    · rw [h, reflGreen_of_le le_rfl]; exact reflGreenLower_sub_reflGreenUpper_diag hsin n.1
    · exact sub_self _
  have hsum : (∑ j : PieceIndex T, ∑ i : PieceIndex T,
        (if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1) *
          (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r) -
      (∑ j : PieceIndex T, ∑ i : PieceIndex T,
        reflGreen T m j.1 n.1 *
          (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r) =
      ∑ i : PieceIndex T, (pieceMatrix T M (reflGreen T m))⁻¹ i n *
        ∫ r in pieceInterval T i.1, reflGreen T m t r := by
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    have hinner : ∀ j : PieceIndex T, (∑ i : PieceIndex T,
          ((if j = n then reflGreenLower T m j.1 j.1 else reflGreen T m j.1 n.1) -
            reflGreen T m j.1 n.1) *
            (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m t r) =
        if j = n then ∑ i : PieceIndex T, (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r else 0 := fun j ↦ by
      simp_rw [hdiff j]; split_ifs <;> simp
    simp_rw [hinner]; simp
  linear_combination hhead - M * hsum

/-- Evaluation of the integer `s`-jump at grid points `t = l`:
`\overline{H}_{m, M}(l, n⁻) - \overline{H}_{m, M}(l, n⁺) = (A⁻¹)_{l, n}`. -/
theorem reflPieceGreenSndBreakLeft_sub_at_index {T : ℝ} (hT : 0 ≤ T) {m M : ℝ}
    (hsin : Real.sin (m * T) ≠ 0) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (l n : PieceIndex T) :
    reflPieceGreenSndBreakLeft T m M l.1 n - reflPieceGreen T m M l.1 n.1 =
      (pieceMatrix T M (reflGreen T m))⁻¹ l n := by
  rw [reflPieceGreenSndBreakLeft_sub hT hsin n]
  have hmul : (pieceMatrix T M (reflGreen T m) * (pieceMatrix T M (reflGreen T m))⁻¹) l n =
      if l = n then (1 : ℝ) else 0 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
  rw [Matrix.mul_apply] at hmul
  have hexp : ∑ i : PieceIndex T, pieceMatrix T M (reflGreen T m) l i *
        (pieceMatrix T M (reflGreen T m))⁻¹ i n =
      (pieceMatrix T M (reflGreen T m))⁻¹ l n + M * ∑ i : PieceIndex T,
        (pieceMatrix T M (reflGreen T m))⁻¹ i n *
          ∫ r in pieceInterval T i.1, reflGreen T m l.1 r := by
    simp_rw [pieceMatrix_apply, add_mul, Finset.sum_add_distrib]
    congr 1; · simp [ite_mul]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hite : (if (l.1 : ℝ) = (n.1 : ℝ) then (1 : ℝ) else 0) = if l = n then 1 else 0 := by
    by_cases h : l = n
    · simp [h]
    · have hcoe : (l.1 : ℝ) ≠ (n.1 : ℝ) := fun heq ↦ h (Subtype.ext (Int.cast_inj.mp heq))
      simp [h, hcoe]
  linarith

/-- Non-triviality of integer `s`-discontinuities: for every interior
integer `n ∈ (-T, T)`, `s ↦ \overline{H}_{m, M}(t, s)` has a nonzero jump at `s = n` for some
`t ∈ (-T, T)`. -/
theorem exists_reflPieceGreen_snd_break_jump_ne_zero {T m M : ℝ} (hT : 0 < T)
    (hsin : Real.sin (m * T) ≠ 0) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (n : PieceIndex T) (hn : (n.1 : ℝ) ∈ Ioo (-T) T) :
    ∃ t ∈ Ioo (-T) T, reflPieceGreenSndBreakLeft T m M t n ≠ reflPieceGreen T m M t n.1 := by
  by_cases hdiag : (pieceMatrix T M (reflGreen T m))⁻¹ n n ≠ 0
  · refine ⟨n.1, hn, fun heq ↦ hdiag ?_⟩
    rw [← reflPieceGreenSndBreakLeft_sub_at_index hT.le hsin hdet n n, heq, sub_self]
  · have hcol_ne : ∃ l : PieceIndex T, (pieceMatrix T M (reflGreen T m))⁻¹ l n ≠ 0 := by
      by_contra hall; push Not at hall
      have hmul : (pieceMatrix T M (reflGreen T m) * (pieceMatrix T M (reflGreen T m))⁻¹) n n =
          (1 : ℝ) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at hmul
      simp only [hall, mul_zero, Finset.sum_const_zero] at hmul; exact zero_ne_one hmul
    rcases hcol_ne with ⟨l, hl⟩
    have hl_ne : l ≠ n := fun h ↦ hdiag (h ▸ hl)
    have hcoe_ne : (l.1 : ℝ) ≠ (n.1 : ℝ) := fun h ↦ hl_ne (Subtype.ext (Int.cast_inj.mp h))
    let φ : ℝ → ℝ := fun t ↦ -M * ∑ i : PieceIndex T,
      (pieceMatrix T M (reflGreen T m))⁻¹ i n * ∫ r in pieceInterval T i.1, reflGreen T m t r
    have hφ_c : Continuous φ := continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_setIntegral_pieceInterval_reflGreen_local T m i))
    have hφ_eq : ∀ t ≠ (n.1 : ℝ),
        reflPieceGreenSndBreakLeft T m M t n - reflPieceGreen T m M t n.1 = φ t := fun t ht ↦ by
      rw [reflPieceGreenSndBreakLeft_sub hT.le hsin n,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      simp only [φ]; ring
    have hφ_l : φ (l.1 : ℝ) ≠ 0 := by
      rwa [← hφ_eq l.1 hcoe_ne, reflPieceGreenSndBreakLeft_sub_at_index hT.le hsin hdet l n]
    have hmem_l : (l.1 : ℝ) ∈ Icc (-T) T := pieceIndex_coe_mem_Icc l
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (((hφ_c.continuousAt : ContinuousAt φ (l.1 : ℝ)).eventually_ne hφ_l).and
        (isOpen_ne.mem_nhds hcoe_ne : {y : ℝ | y ≠ (n.1 : ℝ)} ∈ 𝓝 (l.1 : ℝ)))
    rcases lt_or_gt_of_ne hcoe_ne with hln | hnl
    · let t := (l.1 + min T (min (n.1 : ℝ) (l.1 + δ))) / 2
      have ht_def : t = (l.1 + min T (min (n.1 : ℝ) (l.1 + δ))) / 2 := rfl
      have hmin_gt : (l.1 : ℝ) < min T (min (n.1 : ℝ) (l.1 + δ)) :=
        lt_min (hln.trans hn.2) (lt_min hln (by linarith))
      have hmin_le1 : min T (min (n.1 : ℝ) (l.1 + δ)) ≤ T := min_le_left _ _
      have hmin_le2 : min T (min (n.1 : ℝ) (l.1 + δ)) ≤ l.1 + δ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have ht_oo : t ∈ Ioo (-T) T := ⟨by linarith [hmem_l.1], by linarith⟩
      have ht_dist : dist t (l.1 : ℝ) < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have ht_mem := hball (Metric.mem_ball.mpr ht_dist)
      exact ⟨t, ht_oo, sub_ne_zero.mp ((hφ_eq t ht_mem.2).symm ▸ ht_mem.1)⟩
    · let t := (max (-T) (max (n.1 : ℝ) (l.1 - δ)) + l.1) / 2
      have ht_def : t = (max (-T) (max (n.1 : ℝ) (l.1 - δ)) + l.1) / 2 := rfl
      have hmax_lt : max (-T) (max (n.1 : ℝ) (l.1 - δ)) < (l.1 : ℝ) :=
        max_lt (hn.1.trans hnl) (max_lt hnl (by linarith))
      have hmax_ge1 : -T ≤ max (-T) (max (n.1 : ℝ) (l.1 - δ)) := le_max_left _ _
      have hmax_ge2 : l.1 - δ ≤ max (-T) (max (n.1 : ℝ) (l.1 - δ)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have ht_oo : t ∈ Ioo (-T) T := ⟨by linarith, by linarith [hmem_l.2]⟩
      have ht_dist : dist t (l.1 : ℝ) < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have ht_mem := hball (Metric.mem_ball.mpr ht_dist)
      exact ⟨t, ht_oo, sub_ne_zero.mp ((hφ_eq t ht_mem.2).symm ▸ ht_mem.1)⟩

/-! ### 3. Diagonal branch `\overline{q}`: lateral limits and periodicity -/

/-- Left lateral limit `\overline{q}(b^-) = \lim_{s → b^-} \overline{q}(s)` (`T ≥ 0`). -/
@[expose] noncomputable def qBarLeftLimit (T m M b : ℝ) : ℝ :=
  reflGreenUpper T m b b - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    (if (j.1 : ℝ) = b then reflGreenLower T m j.1 b else reflGreen T m j.1 b) *
      (pieceMatrix T M (reflGreen T m))⁻¹ i j * ∫ r in pieceInterval T i.1, reflGreen T m b r

/-- Definitional unfolding of `qBarLeftLimit`. -/
theorem qBarLeftLimit_def (T m M b : ℝ) : qBarLeftLimit T m M b =
    reflGreenUpper T m b b - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      (if (j.1 : ℝ) = b then reflGreenLower T m j.1 b else reflGreen T m j.1 b) *
        (pieceMatrix T M (reflGreen T m))⁻¹ i j * ∫ r in pieceInterval T i.1, reflGreen T m b r :=
  rfl

/-- Left lateral limit `\overline{q}(n^-)` at an integer breakpoint `n : PieceIndex T`. -/
@[expose] noncomputable def qBarBreakLeft (T m M : ℝ) (n : PieceIndex T) : ℝ :=
  qBarLeftLimit T m M n.1

/-- Definitional unfolding of `qBarBreakLeft`. -/
theorem qBarBreakLeft_def (T m M : ℝ) (n : PieceIndex T) :
    qBarBreakLeft T m M n = qBarLeftLimit T m M n.1 := rfl

private lemma qBar_eq_sum_pieceInterval {T : ℝ} (hT : 0 ≤ T) (m M : ℝ) :
    qBar T m M = fun s ↦ reflGreenUpper T m s s - M * ∑ j : PieceIndex T,
      ∑ i : PieceIndex T, reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m s r :=
  funext fun s ↦ by
    rw [qBar_eq_reflPieceGreen_diag hT, reflPieceGreen_eq_sum_pieceInterval hT,
      reflGreen_of_le le_rfl]

/-- Right continuity of `\overline{q}` at every `b ∈ ℝ`: `\overline{q}(s) → \overline{q}(b)` as
`s → b⁺`. -/
theorem tendsto_qBar_right {T : ℝ} (hT : 0 ≤ T) (m M b : ℝ) :
    Tendsto (qBar T m M) (𝓝[>] b) (𝓝 (qBar T m M b)) := by
  have hhead : Tendsto (fun s ↦ reflGreenUpper T m s s) (𝓝[>] b)
      (𝓝 (reflGreenUpper T m b b)) :=
    ((continuous_reflGreenUpper T m).comp (continuous_id.prodMk continuous_id)
      ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [qBar_eq_sum_pieceInterval hT]; dsimp only
  exact hhead.sub (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_finsetSum Finset.univ fun i _ ↦
      (((tendsto_reflGreen_snd_right_general T m j.1 b).mul tendsto_const_nhds).mul
        ((continuous_setIntegral_pieceInterval_reflGreen_local T m i).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds))))

/-- Left lateral limit of `\overline{q}` at every `b ∈ ℝ`: `\overline{q}(s) → qBarLeftLimit b` as
`s → b⁻`. -/
theorem tendsto_qBar_left {T : ℝ} (hT : 0 ≤ T) (m M b : ℝ) :
    Tendsto (qBar T m M) (𝓝[<] b) (𝓝 (qBarLeftLimit T m M b)) := by
  have hhead : Tendsto (fun s ↦ reflGreenUpper T m s s) (𝓝[<] b)
      (𝓝 (reflGreenUpper T m b b)) :=
    ((continuous_reflGreenUpper T m).comp (continuous_id.prodMk continuous_id)
      ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [qBar_eq_sum_pieceInterval hT, qBarLeftLimit_def]
  exact hhead.sub (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_finsetSum Finset.univ fun i _ ↦
      (((tendsto_reflGreen_snd_left_general T m j.1 b).mul tendsto_const_nhds).mul
        ((continuous_setIntegral_pieceInterval_reflGreen_local T m i).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds))))

/-- Away from `D`, `qBarLeftLimit T m M b = qBar T m M b`. -/
theorem qBarLeftLimit_eq_self_of_not_mem {T : ℝ} (m M : ℝ) {b : ℝ}
    (hb : b ∉ reflBreakSet T) : qBarLeftLimit T m M b = qBar T m M b := by
  rw [qBarLeftLimit_def, qBar_def, reflPieceGreenUpperAt_def]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨j, h.symm⟩ hb)]

/-- At an endpoint integer `(n.1 : ℝ) ∉ (-T, T)`, `qBarBreakLeft T m M n = qBar T m M n.1`. -/
theorem qBarBreakLeft_eq_self_of_not_Ioo {T m M : ℝ}
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) {n : PieceIndex T}
    (hn : (n.1 : ℝ) ∉ Ioo (-T) T) : qBarBreakLeft T m M n = qBar T m M n.1 := by
  rw [qBarBreakLeft_def, qBarLeftLimit_def, qBar_def, reflPieceGreenUpperAt_def]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j.1 : ℝ) = (n.1 : ℝ)
  · have hjn : j = n := Subtype.ext (Int.cast_inj.mp hj)
    subst hjn
    have hvol := volume_pieceInterval_eq_zero_of_not_Ioo hn
    have h0 : ∀ g : ℝ, ∑ i : PieceIndex T, g * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m j.1 r = 0 := fun g ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [pieceMatrix_inv_col_of_not_Ioo hdet hn i]
        split_ifs with hij
        · subst hij; rw [setIntegral_measure_zero _ hvol, mul_zero]
        · simp
    rw [h0 _, h0 _]
  · simp [hj]

/-- General endpoint periodicity `\overline{q}(T) = \overline{q}(-T)` for arbitrary `T > 0`. -/
theorem qBar_period_general {T m M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) :
    qBar T m M T = qBar T m M (-T) := by
  rw [qBar_def, reflPieceGreenUpperAt_def, qBar_def, reflPieceGreenUpperAt_def,
    reflGreenUpper_T_T_eq_neg_T_neg_T hT.le]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j.1 : ℝ) ∈ Ioo (-T) T
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [reflGreen_period_snd hj, setIntegral_pieceInterval_period_fst i]
  · have hvol := volume_pieceInterval_eq_zero_of_not_Ioo hj
    have h0 : ∀ x y : ℝ, ∑ i : PieceIndex T, reflGreen T m j.1 y *
        (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m x r = 0 := fun x y ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [pieceMatrix_inv_col_of_not_Ioo hdet hj i]
        split_ifs with hij
        · subst hij; rw [setIntegral_measure_zero _ hvol, mul_zero]
        · simp
    rw [h0 T T, h0 (-T) (-T)]

end

end Papers.arxiv_2501_11652
