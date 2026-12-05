module

public import Papers.arxiv_2509_07503.GaborCriterion

import PaperLib.Analysis.Gabor.ShortTimeFourier
import PaperLib.Analysis.InnerProductSpace.MinimalFrame

/-!
# Unconditional Gabor Frame Density Theorem

This module establishes the Janssen--Wexler--Raz diagonal trace identity and the unconditional
Gabor frame density theorem ($a b \le 1$) in $L^2(\mathbb{R}, \mathbb{C})$ used in Example 3.5 and
Remark 3.6(i) of Christensen, Kim, and Kim (`arXiv:2509.07503`).

## Main declarations

- Lattice commutation and canonical Gabor dual frame: `gabor_frameCLM_timeFreqShiftLp`,
  `gabor_dualFamily_apply`.
- Janssen--Wexler--Raz diagonal trace identity: `inner_gabor_frameEquiv_symm_eq`.
- Unconditional Gabor frame density theorem (`a * b ≤ 1`): `isGaborFrameLp_mul_le_one`,
  `isGaborFrame_mul_le_one`, `not_isGaborFrameLp_of_one_lt_mul`, `not_isGaborFrame_of_one_lt_mul`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`,
Section 3):
- `\label{252001b}` and Remark 3.6(i) (lines 960–962 & 995–1009, necessary density condition
  $a b \le 1$): `inner_gabor_frameEquiv_symm_eq`, `isGaborFrameLp_mul_le_one`,
  `isGaborFrame_mul_le_one`, `not_isGaborFrameLp_of_one_lt_mul`, `not_isGaborFrame_of_one_lt_mul`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_07503

public section
noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace Gabor
open scoped ENNReal NNReal FourierTransform InnerProductSpace ComplexConjugate

private lemma timeFreqShiftLp_comp_timeFreqShiftLp (a₁ b₁ a₂ b₂ : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp a₁ b₁ (timeFreqShiftLp a₂ b₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * a₁ * b₂) •
        timeFreqShiftLp (a₁ + a₂) (b₁ + b₂) f := by
  simp only [timeFreqShiftLp_apply]
  rw [translateLp_modulateLp_comm a₁ b₂ (translateLp a₂ f), map_smul,
    timeFreqShiftLp_apply, ← modulateLp_add b₁ b₂, ← translateLp_add a₁ a₂]

private lemma norm_exp_two_pi_I (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Frame-operator commutation with lattice time-frequency shifts: for any Bessel Gabor family
`gaborSystemLp g a b`, the frame operator `hv.frameCLM` commutes with
`timeFreqShiftLp (a * n) (b * m)`. -/
theorem gabor_frameCLM_timeFreqShiftLp {g : Lp ℂ 2 (volume : Measure ℝ)} {a b B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g a b) B) (n m : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hv.frameCLM (timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) f) =
      timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) (hv.frameCLM f) := by
  let U := timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ))
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun pq ↦ (pq.1 - n, pq.2 - m), invFun := fun pq ↦ (pq.1 + n, pq.2 + m)
      left_inv := fun ⟨p, q⟩ ↦ Prod.ext (sub_add_cancel p n) (sub_add_cancel q m)
      right_inv := fun ⟨p, q⟩ ↦ Prod.ext (add_sub_cancel_right p n) (add_sub_cancel_right q m) }
  have hU_atom : ∀ p q : ℤ,
      U (gaborSystemLp g a b (σ (p, q))) =
        Complex.exp (-2 * Real.pi * Complex.I * (a * (n : ℝ)) * (b * ((q - m : ℤ) : ℝ))) •
          gaborSystemLp g a b (p, q) := fun p q ↦ by
    simp only [U, σ, gaborSystemLp_apply, Equiv.coe_fn_mk]
    rw [timeFreqShiftLp_comp_timeFreqShiftLp]
    refine congrArg₂ (· • ·) (by congr 1; push_cast; ring) ?_
    rw [show a * (n : ℝ) + a * ((p - n : ℤ) : ℝ) = a * (p : ℝ) by push_cast; ring,
      show b * (m : ℝ) + b * ((q - m : ℤ) : ℝ) = b * (q : ℝ) by push_cast; ring]
  have hS_syn : ∀ x : Lp ℂ 2 (volume : Measure ℝ),
      HasSum (fun pq : ℤ × ℤ ↦ ⟪gaborSystemLp g a b pq, x⟫_ℂ • gaborSystemLp g a b pq)
        (hv.frameCLM x) := fun x ↦ by
    simpa only [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      hv.hasSum_synthesisCLM (hv.analysisCLM x)
  have hU_right : HasSum
      (fun pq : ℤ × ℤ ↦ ⟪gaborSystemLp g a b pq, f⟫_ℂ • U (gaborSystemLp g a b pq))
      (U (hv.frameCLM f)) := by
    simpa only [ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul] using
      (U.toLinearIsometry.toContinuousLinearMap).hasSum (hS_syn f)
  have hterm_eq : ∀ pq : ℤ × ℤ,
      ⟪gaborSystemLp g a b pq, U f⟫_ℂ • gaborSystemLp g a b pq =
        ⟪gaborSystemLp g a b (σ pq), f⟫_ℂ • U (gaborSystemLp g a b (σ pq)) := by
    rintro ⟨p, q⟩
    let c := Complex.exp (-2 * Real.pi * Complex.I * (a * (n : ℝ)) * (b * ((q - m : ℤ) : ℝ)))
    have hc_norm : ‖c‖ = 1 := by
      have heq : c = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((-(a * (n : ℝ) * (b * ((q - m : ℤ) : ℝ))) : ℝ) : ℂ)) := by
        dsimp only [c]; congr 1; push_cast; ring
      rw [heq]; exact norm_exp_two_pi_I _
    have hcc : star c * c = 1 := by rw [Complex.star_def, Complex.conj_mul', hc_norm]; simp
    have h1 : U (gaborSystemLp g a b (σ (p, q))) = c • gaborSystemLp g a b (p, q) := hU_atom p q
    have h2 : ⟪gaborSystemLp g a b (σ (p, q)), f⟫_ℂ =
        star c * ⟪gaborSystemLp g a b (p, q), U f⟫_ℂ := by
      rw [← U.inner_map_map, h1, inner_smul_left, starRingEnd_apply]
    rw [h1, h2, smul_smul, show (star c * ⟪gaborSystemLp g a b (p, q), U f⟫_ℂ) * c =
      (star c * c) * ⟪gaborSystemLp g a b (p, q), U f⟫_ℂ by ring, hcc, one_mul]
  exact (hS_syn (U f)).unique ((σ.hasSum_iff.mpr hU_right).congr_fun hterm_eq)

/-- Canonical dual frame of a Gabor frame `gaborSystemLp g a b` is itself a Gabor system
generated by `hf.frameEquiv.symm g`. -/
theorem gabor_dualFamily_apply
    {g : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g a b) A B) (nm : ℤ × ℤ) :
    hf.dualFamily nm = gaborSystemLp (hf.frameEquiv.symm g) a b nm := by
  rw [hf.dualFamily_apply, gaborSystemLp_apply, gaborSystemLp_apply]
  apply hf.frameEquiv.injective
  rw [hf.frameEquiv_apply, hf.frameCLM_frameEquiv_symm, hf.frameEquiv_apply,
    gabor_frameCLM_timeFreqShiftLp hf.isBesselFamily nm.1 nm.2 (hf.frameEquiv.symm g),
    hf.frameCLM_frameEquiv_symm]

private lemma wexler_raz_pointwise_hasSum {g : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g a b) A B)
    (w : Lp ℂ 2 (volume : Measure ℝ)) (hw : ‖w‖ = 1) (t ξ : ℝ) :
    HasSum (fun nm : ℤ × ℤ ↦
      stft w g (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)) *
        star (stft w (hf.frameEquiv.symm g) (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ))))
      (1 : ℂ) := by
  let u := timeFreqShiftLp t ξ w
  have hu_norm : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (timeFreqShiftLp t ξ).norm_map, hw]; simp
  have hexp : HasSum (fun nm : ℤ × ℤ ↦ ⟪hf.dualFamily nm, u⟫_ℂ • gaborSystemLp g a b nm) u :=
    hf.hasSum_dualFamily_inner u
  have hinner := (innerSL ℂ u).hasSum hexp
  rw [innerSL_apply_apply, hu_norm] at hinner
  refine hinner.congr_fun fun nm ↦ ?_
  rw [innerSL_apply_apply, gabor_dualFamily_apply hf nm, inner_smul_right,
    gaborSystemLp_apply, gaborSystemLp_apply]
  have hrel : ∀ f : Lp ℂ 2 (volume : Measure ℝ), ∀ x ω : ℝ,
      ⟪timeFreqShiftLp x ω f, u⟫_ℂ =
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((ω - ξ : ℝ) : ℂ)) *
          star (stft w f (t - x) (ξ - ω)) := fun f x ω ↦ by
    let V := timeFreqShiftLp x ω
    have hsymm : V.symm u =
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) •
          timeFreqShiftLp (-x) (-ω) u := by
      apply V.injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul,
        show V (timeFreqShiftLp (-x) (-ω) u) =
          timeFreqShiftLp x ω (timeFreqShiftLp (-x) (-ω) u) from rfl,
        timeFreqShiftLp_comp_timeFreqShiftLp, smul_smul, add_neg_cancel, add_neg_cancel,
        timeFreqShiftLp_zero_zero, ← Complex.exp_add]
      have hexp0 : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ω : ℂ) +
          -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * ((-ω : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hexp0, Complex.exp_zero, one_smul]
    have h1 : V.symm u =
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((ω - ξ : ℝ) : ℂ)) •
          timeFreqShiftLp (t - x) (ξ - ω) w := by
      rw [hsymm]; dsimp only [u]
      rw [timeFreqShiftLp_comp_timeFreqShiftLp, smul_smul, neg_add_eq_sub, neg_add_eq_sub,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [show ⟪timeFreqShiftLp x ω f, u⟫_ℂ = ⟪V f, u⟫_ℂ from rfl,
      ← V.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, h1, inner_smul_right,
      ← inner_conj_symm, ← stft_apply, starRingEnd_apply]
  have h1 := hrel (hf.frameEquiv.symm g) (a * (nm.1 : ℝ)) (b * (nm.2 : ℝ))
  have h2 := hrel g (a * (nm.1 : ℝ)) (b * (nm.2 : ℝ))
  have h2_conj : ⟪u, timeFreqShiftLp (a * (nm.1 : ℝ)) (b * (nm.2 : ℝ)) g⟫_ℂ =
      star (Complex.exp (-2 * Real.pi * Complex.I *
        ((a * (nm.1 : ℝ) : ℝ) : ℂ) * ((b * (nm.2 : ℝ) - ξ : ℝ) : ℂ))) *
        stft w g (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)) := by
    rw [← inner_conj_symm, h2, map_mul, starRingEnd_apply, starRingEnd_apply, star_star]
  rw [h1, h2_conj]
  set c : ℂ := Complex.exp (-2 * Real.pi * Complex.I *
    ((a * (nm.1 : ℝ) : ℝ) : ℂ) * ((b * (nm.2 : ℝ) - ξ : ℝ) : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    rw [show c = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((-(a * (nm.1 : ℝ) * (b * (nm.2 : ℝ) - ξ)) : ℝ) : ℂ)) by
      dsimp only [c]; congr 1; push_cast; ring]
    exact norm_exp_two_pi_I _
  have hcc : star c * c = 1 := by rw [Complex.star_def, Complex.conj_mul', hc_norm]; simp
  calc stft w g (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)) *
          star (stft w (hf.frameEquiv.symm g) (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)))
      = (star c * c) * (stft w g (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)) *
          star (stft w (hf.frameEquiv.symm g) (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)))) := by
        rw [hcc, one_mul]
    _ = (c * star (stft w (hf.frameEquiv.symm g) (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ)))) *
          (star c * stft w g (t - a * (nm.1 : ℝ)) (ξ - b * (nm.2 : ℝ))) := by ring

private lemma iUnion_Ico_prod_lattice {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (⋃ nm : ℤ × ℤ,
      Set.Ico ((nm.1 : ℝ) * a) (((nm.1 : ℝ) + 1) * a) ×ˢ
        Set.Ico ((nm.2 : ℝ) * b) (((nm.2 : ℝ) + 1) * b)) = Set.univ := by
  ext ⟨t, ξ⟩; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨(⌊t / a⌋, ⌊ξ / b⌋), ?_⟩⟩
  exact ⟨⟨(le_div_iff₀ ha).mp (Int.floor_le _), (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)⟩,
    ⟨(le_div_iff₀ hb).mp (Int.floor_le _), (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)⟩⟩

private lemma pairwiseDisjoint_Ico_prod_lattice {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Pairwise (Function.onFun Disjoint fun nm : ℤ × ℤ ↦
      Set.Ico ((nm.1 : ℝ) * a) (((nm.1 : ℝ) + 1) * a) ×ˢ
        Set.Ico ((nm.2 : ℝ) * b) (((nm.2 : ℝ) + 1) * b)) := by
  rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ hne; rw [Function.onFun, Set.disjoint_left]
  rintro ⟨t, ξ⟩ ⟨⟨ht1, ht2⟩, ⟨hx1, hx2⟩⟩ ⟨⟨ht3, ht4⟩, ⟨hx3, hx4⟩⟩
  have hn1 : n₁ < n₂ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ht1.trans_lt ht4) ha.le
  have hn2 : n₂ < n₁ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ht3.trans_lt ht2) ha.le
  have hm1 : m₁ < m₂ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hx1.trans_lt hx4) hb.le
  have hm2 : m₂ < m₁ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hx3.trans_lt hx2) hb.le
  exact hne (Prod.ext (by omega) (by omega))

private lemma measurePreserving_sub_right_prod (c₁ c₂ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ p - (c₁, c₂))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact ((measurePreserving_sub_right volume c₁).prod
    (measurePreserving_sub_right volume c₂))

private lemma measurableEmbedding_sub_right_prod (v_shift : ℝ × ℝ) :
    MeasurableEmbedding (fun p : ℝ × ℝ ↦ p - v_shift) :=
  ⟨fun _ _ h ↦ sub_left_injective h, (continuous_id.sub continuous_const).measurable,
    fun s hs ↦ by
      have himg : (fun p : ℝ × ℝ ↦ p - v_shift) '' s = (fun p : ℝ × ℝ ↦ p + v_shift) ⁻¹' s := by
        ext y; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨y + v_shift, hy, by simp⟩⟩
      rw [himg]; exact hs.preimage (continuous_id.add continuous_const).measurable⟩

private lemma setIntegral_sub_lattice_tile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (nm : ℤ × ℤ) (Φ : ℝ × ℝ → E) :
    ∫ p in Set.Ico (0 : ℝ) a ×ˢ Set.Ico (0 : ℝ) b,
        Φ (p.1 - a * (nm.1 : ℝ), p.2 - b * (nm.2 : ℝ)) ∂volume =
      ∫ q in Set.Ico (((-nm.1 : ℤ) : ℝ) * a) ((((-nm.1 : ℤ) : ℝ) + 1) * a) ×ˢ
        Set.Ico (((-nm.2 : ℤ) : ℝ) * b) ((((-nm.2 : ℤ) : ℝ) + 1) * b), Φ q ∂volume := by
  let v_shift : ℝ × ℝ := (a * (nm.1 : ℝ), b * (nm.2 : ℝ))
  have hpre : (fun p : ℝ × ℝ ↦ p - v_shift) ⁻¹'
      (Set.Ico (((-nm.1 : ℤ) : ℝ) * a) ((((-nm.1 : ℤ) : ℝ) + 1) * a) ×ˢ
        Set.Ico (((-nm.2 : ℤ) : ℝ) * b) ((((-nm.2 : ℤ) : ℝ) + 1) * b)) =
      Set.Ico (0 : ℝ) a ×ˢ Set.Ico (0 : ℝ) b := by
    ext ⟨t, ξ⟩
    simp only [mem_preimage, mem_prod, mem_Ico, Prod.fst_sub, Prod.snd_sub, v_shift, Int.cast_neg]
    exact ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  change ∫ p in Set.Ico (0 : ℝ) a ×ˢ Set.Ico (0 : ℝ) b, Φ (p - v_shift) ∂volume = _
  rw [← hpre, (measurePreserving_sub_right_prod (a * (nm.1 : ℝ))
    (b * (nm.2 : ℝ))).setIntegral_preimage_emb (measurableEmbedding_sub_right_prod v_shift) Φ]

/-- **Janssen--Wexler--Raz diagonal trace identity**: if `gaborSystemLp g a b` is a Hilbert frame
for `L²(ℝ, ℂ)` with `a > 0` and `b > 0`, then `⟪hf.frameEquiv.symm g, g⟫_ℂ = (a * b : ℂ)`. -/
theorem inner_gabor_frameEquiv_symm_eq
    {g : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g a b) A B) :
    ⟪hf.frameEquiv.symm g, g⟫_ℂ = ((a * b : ℝ) : ℂ) := by
  let w : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
      (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
  have hw : ‖w‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ico]
  let g_tilde := hf.frameEquiv.symm g
  let Q : ℝ × ℝ → ℂ := fun p ↦ stft w g p.1 p.2 * star (stft w g_tilde p.1 p.2)
  have hQ_int : Integrable Q (volume : Measure (ℝ × ℝ)) := integrable_stft_mul_star w g w g_tilde
  have hQ_moyal : ∫ p : ℝ × ℝ, Q p ∂volume = ⟪g_tilde, g⟫_ℂ * ⟪w, w⟫_ℂ :=
    integral_stft_mul_star w g w g_tilde
  have hww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  rw [hww, mul_one] at hQ_moyal
  let R₀ : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) a ×ˢ Set.Ico (0 : ℝ) b
  let μ₀ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict R₀
  have hR₀_vol : (volume : Measure (ℝ × ℝ)) R₀ = ENNReal.ofReal (a * b) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      sub_zero, sub_zero, ENNReal.ofReal_mul ha.le]
  let F : ℤ × ℤ → ℝ × ℝ → ℂ := fun nm p ↦ Q (p.1 - a * (nm.1 : ℝ), p.2 - b * (nm.2 : ℝ))
  have hF_int : ∀ nm : ℤ × ℤ, Integrable (F nm) μ₀ := fun nm ↦ by
    have hmp := measurePreserving_sub_right_prod (a * (nm.1 : ℝ)) (b * (nm.2 : ℝ))
    have h_int_full : Integrable (F nm) (volume : Measure (ℝ × ℝ)) := by
      change Integrable (Q ∘ fun p : ℝ × ℝ ↦ p - (a * (nm.1 : ℝ), b * (nm.2 : ℝ))) volume
      exact hmp.integrable_comp_of_integrable hQ_int
    exact h_int_full.integrableOn
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  have hF_sum_norm : Summable (fun nm : ℤ × ℤ ↦ ∫ p, ‖F nm p‖ ∂μ₀) := by
    have hfull := hasSum_integral_iUnion
      (s := fun nm : ℤ × ℤ ↦ Set.Ico ((nm.1 : ℝ) * a) (((nm.1 : ℝ) + 1) * a) ×ˢ
        Set.Ico ((nm.2 : ℝ) * b) (((nm.2 : ℝ) + 1) * b))
      (fun _ ↦ measurableSet_Ico.prod measurableSet_Ico)
      (pairwiseDisjoint_Ico_prod_lattice ha hb) hQ_int.norm.integrableOn
    refine ((σ.hasSum_iff.mpr hfull).congr_fun fun nm ↦ ?_).summable
    exact setIntegral_sub_lattice_tile a b nm (fun q ↦ ‖Q q‖)
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  have htsum_pt : (fun p : ℝ × ℝ ↦ ∑' nm : ℤ × ℤ, F nm p) = fun _ ↦ (1 : ℂ) := by
    ext ⟨t, ξ⟩; exact (wexler_raz_pointwise_hasSum hf w hw t ξ).tsum_eq
  have hlhs_eq : ∫ p, (∑' nm : ℤ × ℤ, F nm p) ∂μ₀ = ((a * b : ℝ) : ℂ) := by
    have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, hR₀_vol]⟩
    rw [htsum_pt, integral_const, Measure.real, Measure.restrict_apply_univ, hR₀_vol,
      ENNReal.toReal_ofReal (mul_pos ha hb).le, Complex.real_smul, mul_one]
  have hrhs_eq : HasSum (fun nm : ℤ × ℤ ↦ ∫ p, F nm p ∂μ₀) ⟪g_tilde, g⟫_ℂ := by
    have hfull := hasSum_integral_iUnion
      (s := fun nm : ℤ × ℤ ↦ Set.Ico ((nm.1 : ℝ) * a) (((nm.1 : ℝ) + 1) * a) ×ˢ
        Set.Ico ((nm.2 : ℝ) * b) (((nm.2 : ℝ) + 1) * b))
      (fun _ ↦ measurableSet_Ico.prod measurableSet_Ico)
      (pairwiseDisjoint_Ico_prod_lattice ha hb) hQ_int.integrableOn
    rw [iUnion_Ico_prod_lattice ha hb, Measure.restrict_univ, hQ_moyal] at hfull
    refine (σ.hasSum_iff.mpr hfull).congr_fun fun nm ↦ ?_
    exact setIntegral_sub_lattice_tile a b nm Q
  exact hrhs_eq.unique (hlhs_eq ▸ hswap)

/-- **Unconditional Gabor frame density theorem on `L²(ℝ, ℂ)`** (Janssen / Rieffel / Daubechies):
if `gaborSystemLp g a b` is a Gabor frame with `a > 0` and `b > 0`, then `a * b ≤ 1`. -/
theorem isGaborFrameLp_mul_le_one {g : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsGaborFrameLp g a b) : a * b ≤ 1 := by
  obtain ⟨A, B, hframe⟩ := isGaborFrameLp_iff.mp hf
  have htr : RCLike.re ⟪hframe.frameEquiv.symm g, g⟫_ℂ = a * b := by
    rw [inner_gabor_frameEquiv_symm_eq ha hb hframe]; exact Complex.ofReal_re _
  have hsum_eq : RCLike.re ⟪hframe.frameEquiv.symm g, g⟫_ℂ =
      ∑' nm : ℤ × ℤ, ‖⟪gaborSystemLp g a b nm, hframe.frameEquiv.symm g⟫_ℂ‖ ^ 2 := by
    rw [← hframe.isBesselFamily.re_inner_frameCLM_self (hframe.frameEquiv.symm g),
      hframe.frameCLM_frameEquiv_symm, inner_re_symm]
  have h00 : ‖⟪gaborSystemLp g a b (0, 0), hframe.frameEquiv.symm g⟫_ℂ‖ ^ 2 ≤
      ∑' nm : ℤ × ℤ, ‖⟪gaborSystemLp g a b nm, hframe.frameEquiv.symm g⟫_ℂ‖ ^ 2 :=
    (hframe.isBesselFamily.summable (hframe.frameEquiv.symm g)).le_tsum (0, 0) fun _ _ ↦ sq_nonneg _
  have h00_val : ‖⟪gaborSystemLp g a b (0, 0), hframe.frameEquiv.symm g⟫_ℂ‖ ^ 2 = (a * b) ^ 2 := by
    rw [gaborSystemLp_apply, Int.cast_zero, mul_zero, mul_zero, timeFreqShiftLp_zero_zero,
      ← inner_conj_symm, RCLike.norm_conj, inner_gabor_frameEquiv_symm_eq ha hb hframe,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos ha hb).le]
  have hsq : (a * b) ^ 2 ≤ a * b := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  nlinarith

/-- **Unconditional Gabor frame density theorem**: for every `g : ℝ → ℂ` and `a, b > 0`,
if `IsGaborFrame g a b`, then `a * b ≤ 1`. -/
theorem isGaborFrame_mul_le_one {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : IsGaborFrame g a b) : a * b ≤ 1 :=
  isGaborFrameLp_mul_le_one ha hb (isGaborFrame_iff.mp hf).2

/-- Contrapositive Gabor density theorem on `L²(ℝ, ℂ)`: if `a > 0`, `b > 0`, and `1 < a * b`,
then `gaborSystemLp g a b` is not a Gabor frame for any `g ∈ L²(ℝ, ℂ)`. -/
theorem not_isGaborFrameLp_of_one_lt_mul (g : Lp ℂ 2 (volume : Measure ℝ)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 1 < a * b) : ¬ IsGaborFrameLp g a b :=
  fun h ↦ (isGaborFrameLp_mul_le_one ha hb h).not_gt hab

/-- Contrapositive Gabor density theorem: if `a > 0`, `b > 0`, and `1 < a * b`, then no window
`g : ℝ → ℂ` generates a Gabor frame at `(a, b)`. -/
theorem not_isGaborFrame_of_one_lt_mul (g : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 < a * b) : ¬ IsGaborFrame g a b :=
  fun h ↦ (isGaborFrame_mul_le_one ha hb h).not_gt hab

end
end

end Papers.arxiv_2509_07503
