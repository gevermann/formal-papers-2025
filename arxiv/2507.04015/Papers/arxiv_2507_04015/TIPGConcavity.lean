module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.TIPGRhoKernel

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-Diagonal Concavity for Separately Operator-Monotone Functions

Combines the rational approximate-identity kernel `ρ_N` (`TIPGRhoKernel.lean`) with compact-range
Möbius regularization and the derivative-free chord identity to prove that any function continuous
on `(0, ∞) × (0, ∞)` lying in the rational 1D EBM dual cone in both coordinates is concave along
the anti-diagonal `t ↦ F t (1 - t)` on `(0, 1)`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open MeasureTheory Set Filter Topology

/-! ### Unified One-Sided Chord Term Integrability & Nonnegativity -/

private noncomputable def chordTerm (N : ℕ) (f : ℝ → ℝ → ℝ) (t0 t1 th : ℝ)
    (k : Fin (2 * N + 4)) (u v : ℝ) : ℝ :=
  let t := (1 - th) * t0 + th * t1
  f u v *
    ((-(th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2) /
        ((u + rhoPts N k * t) * (u + rhoPts N k * t0) * (u + rhoPts N k * t1))) *
      rhoCoeff N k * (1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1)))

private lemma chordTerm_integrable (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    {B : ℝ} (hB0 : 0 ≤ B) (hbdd : ∀ x > 0, ∀ y > 0, |f x y| ≤ B)
    {t0 t1 th : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (hth0 : 0 < th) (hth1 : th < 1)
    (k : Fin (2 * N + 4)) :
    Integrable (fun p : ℝ × ℝ => chordTerm N f t0 t1 th k p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let t := (1 - th) * t0 + th * t1
  have ht_pos : 0 < t := by nlinarith
  have hak := rhoPts_pos N k
  let cmin : ℝ := rhoPts N k * min (min t t0) t1
  have hcmin : 0 < cmin := mul_pos hak (lt_min (lt_min ht_pos ht0) ht1)
  let Ck : ℝ := B * (th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2) * |rhoCoeff N k|
  have h1mth : 0 < 1 - th := sub_pos.mpr hth1
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => chordTerm N f t0 t1 th k p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    have hcontL : ContinuousOn (fun p : ℝ × ℝ => chordTerm N f t0 t1 th k p.1 p.2)
        (Ioi 0 ×ˢ Ioi 0) := by
      unfold chordTerm
      refine hcont.mul (((((continuousOn_const.div ?_ (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) => by
        have : 0 < p.1 := hp.1
        have : 0 < (1 - th) * t0 + th * t1 := ht_pos
        positivity)).mul continuousOn_const).mul
        (continuousOn_const.div ((continuousOn_fst.div_const _).add continuousOn_const)
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) => by
            change p.1 / rhoPts N k + 1 ≠ 0; have : 0 < p.1 := hp.1; positivity))).mul
        ((continuousOn_rhoKernel N).comp
          (continuousOn_snd.div ((continuousOn_fst.div_const _).add continuousOn_const)
            (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) => by
              change p.1 / rhoPts N k + 1 ≠ 0; have : 0 < p.1 := hp.1; positivity))
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) =>
            div_pos hp.2 (by
              change 0 < p.1 / rhoPts N k + 1; have : 0 < p.1 := hp.1; positivity)))))
      exact ((continuousOn_fst.add continuousOn_const).mul
        (continuousOn_fst.add continuousOn_const)).mul
        (continuousOn_fst.add continuousOn_const)
    exact hcontL.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hpt : ∀ u > 0, ∀ v > 0, ‖chordTerm N f t0 t1 th k u v‖ ≤
      Ck * (1 / (u + cmin) ^ 3) *
        ((1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1))) := by
    intro u hu v hv
    have hw : 0 < u / rhoPts N k + 1 := by positivity
    have hden_ge : (u + cmin) ^ 3 ≤
        (u + rhoPts N k * t) * (u + rhoPts N k * t0) * (u + rhoPts N k * t1) := by
      have h1 : u + cmin ≤ u + rhoPts N k * t := by
        dsimp only [cmin]; nlinarith [min_le_left (min t t0) t1, min_le_left t t0]
      have h2 : u + cmin ≤ u + rhoPts N k * t0 := by
        dsimp only [cmin]; nlinarith [min_le_left (min t t0) t1, min_le_right t t0]
      have h3 : u + cmin ≤ u + rhoPts N k * t1 := by
        dsimp only [cmin]; nlinarith [min_le_right (min t t0) t1]
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc (u + cmin) ^ 3 = (u + cmin) * (u + cmin) * (u + cmin) := by ring
        _ ≤ _ := mul_le_mul h12 h3 (by positivity) (by positivity)
    unfold chordTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2),
      abs_of_pos (by positivity : 0 < (u + rhoPts N k * t) * (u + rhoPts N k * t0) *
        (u + rhoPts N k * t1)),
      abs_of_pos (one_div_pos.mpr hw),
      abs_of_nonneg (rhoKernel_nonneg (div_pos hv hw).le)]
    have hfrac : th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2 /
        ((u + rhoPts N k * t) * (u + rhoPts N k * t0) * (u + rhoPts N k * t1)) ≤
        th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2 / (u + cmin) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have h1 : |f u v| *
        (th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2 /
          ((u + rhoPts N k * t) * (u + rhoPts N k * t0) * (u + rhoPts N k * t1))) *
        |rhoCoeff N k| ≤ Ck * (1 / (u + cmin) ^ 3) := by
      have hmul1 := mul_le_mul (hbdd u hu v hv) hfrac (by positivity) hB0
      calc _ ≤ B * (th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2 / (u + cmin) ^ 3) *
              |rhoCoeff N k| := mul_le_mul_of_nonneg_right hmul1 (abs_nonneg _)
        _ = Ck * (1 / (u + cmin) ^ 3) := by dsimp only [Ck]; ring
    have hpos_v : 0 ≤ (1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1)) :=
      mul_nonneg (by positivity) (rhoKernel_nonneg (div_pos hv hw).le)
    calc _ = (|f u v| *
            (th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2 /
              ((u + rhoPts N k * t) * (u + rhoPts N k * t0) * (u + rhoPts N k * t1))) *
            |rhoCoeff N k|) *
          ((1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpos_v
  have hv_slice_int : ∀ u > 0, IntegrableOn (fun v => chordTerm N f t0 t1 th k u v) (Ioi 0) := by
    intro u hu
    have hw : 0 < u / rhoPts N k + 1 := by positivity
    have hdom := (integrableOn_rhoKernel_div N hw).const_mul (Ck * (1 / (u + cmin) ^ 3))
    have hc : ContinuousOn (fun v => chordTerm N f t0 t1 th k u v) (Ioi 0) := by
      unfold chordTerm
      exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun v hv => ⟨hu, hv⟩)).mul (continuousOn_const.mul
          ((continuousOn_rhoKernel N).comp (continuousOn_id.div_const _)
            (fun v hv => div_pos hv hw)))
    refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact hpt u hu v hv
  rw [integrable_prod_iff hmeas]
  refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hv_slice_int u hu,
    ?_⟩
  have hdom_u : IntegrableOn (fun u : ℝ => (Ck * rhoMass N) * (1 / (u + cmin) ^ 3)) (Ioi 0) :=
    (integrableOn_inv_add_pow hcmin (by norm_num : 2 ≤ 3)).const_mul _
  refine hdom_u.mono' hmeas.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hw : 0 < u / rhoPts N k + 1 := by positivity
  have hv_eval : ∫ v in Ioi (0 : ℝ), (1 / (u / rhoPts N k + 1)) *
      rhoKernel N (v / (u / rhoPts N k + 1)) = rhoMass N := by
    have h := integral_comp_mul_left_Ioi
      (fun v : ℝ => rhoKernel N (v / (u / rhoPts N k + 1))) 0 hw
    simp only [mul_zero, smul_eq_mul] at h
    have hcongr : ∀ s : ℝ, rhoKernel N ((u / rhoPts N k + 1) * s / (u / rhoPts N k + 1)) =
        rhoKernel N s := fun s => by rw [mul_div_cancel_left₀ s hw.ne']
    simp_rw [hcongr] at h
    rw [integral_const_mul, one_div, ← h]
    rfl
  calc ∫ v in Ioi (0 : ℝ), ‖chordTerm N f t0 t1 th k u v‖
      ≤ ∫ v in Ioi (0 : ℝ), Ck * (1 / (u + cmin) ^ 3) *
          ((1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1))) :=
        setIntegral_mono_on (hv_slice_int u hu').norm
          ((integrableOn_rhoKernel_div N hw).const_mul _) measurableSet_Ioi
          (fun v hv => hpt u hu' v hv)
    _ = Ck * rhoMass N * (1 / (u + cmin) ^ 3) := by rw [integral_const_mul, hv_eval]; ring

private lemma sum_chordTerm_nonneg (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    {B : ℝ} (hbdd : ∀ x > 0, ∀ y > 0, |f x y| ≤ B)
    (hRow : ∀ lam > 0, ∀ y > 0,
      ∑ k : Fin (2 * N + 4), rhoCoeff N k * f (rhoPts N k * lam) y ≤ 0)
    {t0 t1 th : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (hth0 : 0 < th) (hth1 : th < 1) :
    0 ≤ ∑ k : Fin (2 * N + 4), ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      chordTerm N f t0 t1 th k u v := by
  let t := (1 - th) * t0 + th * t1
  have ht_pos : 0 < t := by nlinarith
  have h1mth : 0 < 1 - th := sub_pos.mpr hth1
  have hs_int : ∀ (k : Fin (2 * N + 4)) (lam : ℝ), 0 < lam → IntegrableOn (fun s : ℝ =>
      rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s) (Ioi 0) := by
    intro k lam hlam
    have hak := rhoPts_pos N k
    have hlam1 : 0 < lam + 1 := by linarith
    have hc : ContinuousOn (fun s : ℝ =>
        rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s) (Ioi 0) :=
      (continuousOn_const.mul (hcont.comp
        (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        (fun s (hs : s ∈ Ioi (0 : ℝ)) =>
          ⟨mul_pos hak hlam, mul_pos hs hlam1⟩))).mul (continuousOn_rhoKernel N)
    refine ((integrableOn_rhoKernel N).const_mul (|rhoCoeff N k| * B)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rhoKernel_nonneg hs'.le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbdd _ (mul_pos hak hlam) _ (mul_pos hs' hlam1))
        (abs_nonneg _)) (rhoKernel_nonneg hs'.le)
  have heval_k : ∀ k : Fin (2 * N + 4),
      (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), chordTerm N f t0 t1 th k u v) =
      ∫ lam in Ioi (0 : ℝ),
        (-(th * (1 - th) * (t1 - t0) ^ 2) / ((lam + t) * (lam + t0) * (lam + t1))) *
          ∫ s in Ioi (0 : ℝ),
            rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s := by
    intro k
    have hak := rhoPts_pos N k
    have hu_sub := integral_comp_mul_left_Ioi
      (fun u : ℝ => ∫ v in Ioi (0 : ℝ), chordTerm N f t0 t1 th k u v) 0 hak
    simp only [mul_zero, smul_eq_mul] at hu_sub
    have hstep1 : ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), chordTerm N f t0 t1 th k u v =
        ∫ lam in Ioi (0 : ℝ), rhoPts N k *
          ∫ v in Ioi (0 : ℝ), chordTerm N f t0 t1 th k (rhoPts N k * lam) v := by
      rw [integral_const_mul, hu_sub, mul_inv_cancel_left₀ hak.ne']
    rw [hstep1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun lam hlam => ?_)
    have hlam' : 0 < lam := hlam
    have hlam1 : 0 < lam + 1 := by linarith
    have hv_sub := integral_comp_mul_left_Ioi
      (fun v : ℝ => chordTerm N f t0 t1 th k (rhoPts N k * lam) v) 0 hlam1
    simp only [mul_zero, smul_eq_mul] at hv_sub
    have hstep2 : ∫ v in Ioi (0 : ℝ), chordTerm N f t0 t1 th k (rhoPts N k * lam) v =
        (lam + 1) * ∫ s in Ioi (0 : ℝ),
          chordTerm N f t0 t1 th k (rhoPts N k * lam) ((lam + 1) * s) := by
      rw [hv_sub, mul_inv_cancel_left₀ hlam1.ne']
    rw [hstep2, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    unfold chordTerm
    rw [mul_div_cancel_left₀ lam hak.ne', mul_div_cancel_left₀ s hlam1.ne', mul_comm (lam + 1) s]
    have hd1 : lam + t ≠ 0 := by positivity
    have hd2 : lam + t0 ≠ 0 := by positivity
    have hd3 : lam + t1 ≠ 0 := by positivity
    dsimp only [t] at hd1 ⊢
    field_simp
  have hint_k : ∀ k : Fin (2 * N + 4), IntegrableOn (fun lam : ℝ =>
      (-(th * (1 - th) * (t1 - t0) ^ 2) / ((lam + t) * (lam + t0) * (lam + t1))) *
        ∫ s in Ioi (0 : ℝ),
          rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s) (Ioi 0) := by
    intro k
    have hak := rhoPts_pos N k
    let cmin : ℝ := min (min t t0) t1
    have hcmin : 0 < cmin := lt_min (lt_min ht_pos ht0) ht1
    let Ck : ℝ := (th * (1 - th) * (t1 - t0) ^ 2) * (|rhoCoeff N k| * B * rhoMass N)
    have hdom : IntegrableOn (fun lam : ℝ => Ck * (1 / (lam + cmin) ^ 3)) (Ioi 0) :=
      (integrableOn_inv_add_pow hcmin (by norm_num : 2 ≤ 3)).const_mul Ck
    have hmeas : AEStronglyMeasurable (fun lam : ℝ =>
        (-(th * (1 - th) * (t1 - t0) ^ 2) / ((lam + t) * (lam + t0) * (lam + t1))) *
          ∫ s in Ioi (0 : ℝ),
            rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s)
        (volume.restrict (Ioi 0)) := by
      have h1 : ContinuousOn (fun lam : ℝ =>
          -(th * (1 - th) * (t1 - t0) ^ 2) / ((lam + t) * (lam + t0) * (lam + t1))) (Ioi 0) :=
        continuousOn_const.div (((continuousOn_id.add continuousOn_const).mul
          (continuousOn_id.add continuousOn_const)).mul (continuousOn_id.add continuousOn_const))
          (fun lam (hlam : lam ∈ Ioi (0 : ℝ)) => by have : 0 < lam := hlam; positivity)
      have h2 : ContinuousOn (fun p : ℝ × ℝ =>
          rhoCoeff N k * f (rhoPts N k * p.1) (p.2 * (p.1 + 1)) * rhoKernel N p.2)
          (Ioi 0 ×ˢ Ioi 0) :=
        (continuousOn_const.mul (hcont.comp ((continuousOn_const.mul continuousOn_fst).prodMk
          (continuousOn_snd.mul (continuousOn_fst.add continuousOn_const)))
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) =>
            ⟨mul_pos hak hp.1,
              mul_pos hp.2 (by change 0 < p.1 + 1; linarith [mem_Ioi.mp hp.1])⟩))).mul
          ((continuousOn_rhoKernel N).comp continuousOn_snd
            (fun _ (hp : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hp.2))
      have hpm : AEStronglyMeasurable
          (fun p : ℝ × ℝ => rhoCoeff N k * f (rhoPts N k * p.1) (p.2 * (p.1 + 1)) * rhoKernel N p.2)
          ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
        h2.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      rw [← Measure.prod_restrict (μ := volume) (ν := volume)] at hpm
      exact (h1.aestronglyMeasurable measurableSet_Ioi).mul hpm.integral_prod_right'
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hlam' : 0 < lam := hlam
    have hlam1 : 0 < lam + 1 := by linarith
    have hden_ge : (lam + cmin) ^ 3 ≤ (lam + t) * (lam + t0) * (lam + t1) := by
      have h1 : lam + cmin ≤ lam + t := by
        dsimp only [cmin]; linarith [min_le_left (min t t0) t1, min_le_left t t0]
      have h2 : lam + cmin ≤ lam + t0 := by
        dsimp only [cmin]; linarith [min_le_left (min t t0) t1, min_le_right t t0]
      have h3 : lam + cmin ≤ lam + t1 := by
        dsimp only [cmin]; linarith [min_le_right (min t t0) t1]
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc (lam + cmin) ^ 3 = (lam + cmin) * (lam + cmin) * (lam + cmin) := by ring
        _ ≤ _ := mul_le_mul h12 h3 (by positivity) (by positivity)
    have hs_bd : |∫ s in Ioi (0 : ℝ),
        rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s| ≤
        |rhoCoeff N k| * B * rhoMass N := by
      calc _ ≤ ∫ s in Ioi (0 : ℝ),
              |rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s in Ioi (0 : ℝ), (|rhoCoeff N k| * B) * rhoKernel N s := by
            refine setIntegral_mono_on (hs_int k lam hlam').abs
              ((integrableOn_rhoKernel N).const_mul _) measurableSet_Ioi (fun s hs => ?_)
            have hs' : 0 < s := hs
            rw [abs_mul, abs_mul, abs_of_nonneg (rhoKernel_nonneg hs'.le)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbdd _ (mul_pos hak hlam') _ (mul_pos hs' hlam1))
                (abs_nonneg _)) (rhoKernel_nonneg hs'.le)
        _ = |rhoCoeff N k| * B * rhoMass N := integral_const_mul _ _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ th * (1 - th) * (t1 - t0) ^ 2),
      abs_of_pos (by positivity : 0 < (lam + t) * (lam + t0) * (lam + t1))]
    have hfrac : th * (1 - th) * (t1 - t0) ^ 2 / ((lam + t) * (lam + t0) * (lam + t1)) ≤
        th * (1 - th) * (t1 - t0) ^ 2 / (lam + cmin) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    calc _ ≤ (th * (1 - th) * (t1 - t0) ^ 2 / (lam + cmin) ^ 3) *
            (|rhoCoeff N k| * B * rhoMass N) :=
          mul_le_mul hfrac hs_bd (abs_nonneg _) (by positivity)
      _ = Ck * (1 / (lam + cmin) ^ 3) := by dsimp only [Ck]; ring
  simp_rw [heval_k]
  rw [← integral_finset_sum_real Finset.univ (fun k _ => hint_k k)]
  refine setIntegral_nonneg measurableSet_Ioi (fun lam hlam => ?_)
  have hlam' : 0 < lam := hlam
  have hlam1 : 0 < lam + 1 := by linarith
  rw [← Finset.mul_sum]
  have hneg1 : -(th * (1 - th) * (t1 - t0) ^ 2) / ((lam + t) * (lam + t0) * (lam + t1)) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hneg2 : ∑ k : Fin (2 * N + 4),
      ∫ s in Ioi (0 : ℝ),
        rhoCoeff N k * f (rhoPts N k * lam) (s * (lam + 1)) * rhoKernel N s ≤ 0 := by
    rw [← integral_finset_sum_real Finset.univ (fun k _ => hs_int k lam hlam')]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [← Finset.sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (hRow lam hlam' (s * (lam + 1)) (mul_pos hs' hlam1)) (rhoKernel_nonneg hs'.le)
  exact mul_nonneg_of_nonpos_of_nonpos hneg1 hneg2

/-! ### Concavity of the Smoothed Möbius Regularization `G_{N, R, δ}` -/

private lemma dense_rat_nonpos_of_continuousOn {h : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    (hrat : ∀ p q : ℚ, 0 < p → 0 < q → h p q ≤ 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : h x y ≤ 0 := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hcat := hcont.continuousAt
    (hopen.mem_nhds (show (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx, hy⟩))
  by_contra hpos
  push Not at hpos
  have hmem : {p : ℝ × ℝ | 0 < h p.1 p.2} ∈ 𝓝 (x, y) :=
    hcat.preimage_mem_nhds (Ioi_mem_nhds hpos)
  rw [Metric.mem_nhds_iff] at hmem
  rcases hmem with ⟨r, hr, hball⟩
  obtain ⟨xq, hxq1, hxq2⟩ := exists_rat_btwn (show max 0 (x - r / 2) < x from
    max_lt hx (by linarith))
  have hxq_pos : (0 : ℚ) < xq := by
    have : (0 : ℝ) < (xq : ℝ) := lt_of_le_of_lt (le_max_left _ _) hxq1
    exact_mod_cast this
  obtain ⟨yq, hyq1, hyq2⟩ := exists_rat_btwn (show max 0 (y - r / 2) < y from
    max_lt hy (by linarith))
  have hyq_pos : (0 : ℚ) < yq := by
    have : (0 : ℝ) < (yq : ℝ) := lt_of_le_of_lt (le_max_left _ _) hyq1
    exact_mod_cast this
  have hdist : dist ((xq : ℝ), (yq : ℝ)) (x, y) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    have h1 : x - r / 2 < (xq : ℝ) := lt_of_le_of_lt (le_max_right _ _) hxq1
    have h3 : y - r / 2 < (yq : ℝ) := lt_of_le_of_lt (le_max_right _ _) hyq1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact not_le_of_gt (hball hdist) (hrat xq yq hxq_pos hyq_pos)

private lemma mobiusReg_continuousOn_and_bdd {F : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    {R δ : ℚ} (hR : 0 < R) (hδ : 0 < δ) :
    let Freg : ℝ → ℝ → ℝ := fun x y =>
      F ((δ : ℝ) + (R : ℝ) * x / ((R : ℝ) + x)) ((δ : ℝ) + (R : ℝ) * y / ((R : ℝ) + y))
    ContinuousOn (fun p : ℝ × ℝ => Freg p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x > 0, ∀ y > 0, |Freg x y| ≤ B := by
  intro Freg
  have hR' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hphi_mem : ∀ x > 0, (δ : ℝ) + (R : ℝ) * x / ((R : ℝ) + x) ∈
      Icc (δ : ℝ) ((δ : ℝ) + (R : ℝ)) := by
    intro x hx
    refine ⟨by linarith [div_pos (mul_pos hR' hx) (add_pos hR' hx)], ?_⟩
    have : (R : ℝ) * x / ((R : ℝ) + x) ≤ (R : ℝ) := by rw [div_le_iff₀ (add_pos hR' hx)]; nlinarith
    linarith
  have hcomp_sub : Icc (δ : ℝ) ((δ : ℝ) + (R : ℝ)) ×ˢ Icc (δ : ℝ) ((δ : ℝ) + (R : ℝ)) ⊆
      Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    fun _ hp => ⟨lt_of_lt_of_le hδ' hp.1.1, lt_of_lt_of_le hδ' hp.2.1⟩
  constructor
  · have hg : ContinuousOn (fun p : ℝ × ℝ =>
        ((δ : ℝ) + (R : ℝ) * p.1 / ((R : ℝ) + p.1),
         (δ : ℝ) + (R : ℝ) * p.2 / ((R : ℝ) + p.2))) (Ioi 0 ×ˢ Ioi 0) :=
      (continuousOn_const.add ((continuousOn_const.mul continuousOn_fst).div
        (continuousOn_const.add continuousOn_fst)
        (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => by
          change (R : ℝ) + p.1 ≠ 0; linarith [mem_Ioi.mp hp.1]))).prodMk
        (continuousOn_const.add ((continuousOn_const.mul continuousOn_snd).div
          (continuousOn_const.add continuousOn_snd)
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => by
            change (R : ℝ) + p.2 ≠ 0; linarith [mem_Ioi.mp hp.2])))
    exact hcont.comp hg (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) =>
      hcomp_sub ⟨hphi_mem p.1 hp.1, hphi_mem p.2 hp.2⟩)
  · obtain ⟨B0, hB0'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont.mono hcomp_sub)
    refine ⟨max B0 0, le_max_right _ _, fun x hx y hy => ?_⟩
    have := hB0' ((δ : ℝ) + (R : ℝ) * x / ((R : ℝ) + x), (δ : ℝ) + (R : ℝ) * y / ((R : ℝ) + y))
      ⟨hphi_mem x hx, hphi_mem y hy⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)

private lemma smoothed_mobius_concave
    {F : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    (hRow : ∀ q : ℚ, 0 < q → IsRatOpMon (fun x => F x q))
    (hCol : ∀ q : ℚ, 0 < q → IsRatOpMon (fun y => F q y))
    {R δ : ℚ} (hR : 0 < R) (hδ : 0 < δ)
    (N : ℕ) {t0 t1 th : ℝ}
    (ht0 : 0 < t0) (ht0' : t0 < 1) (ht1 : 0 < t1) (ht1' : t1 < 1)
    (hth0 : 0 < th) (hth1 : th < 1) :
    let Freg : ℝ → ℝ → ℝ := fun x y =>
      F ((δ : ℝ) + (R : ℝ) * x / ((R : ℝ) + x)) ((δ : ℝ) + (R : ℝ) * y / ((R : ℝ) + y))
    let G : ℝ → ℝ := fun s =>
      ∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        Freg (t * s) (r * (1 - s)) * rhoKernel N t * rhoKernel N r
    (1 - th) * G t0 + th * G t1 ≤ G ((1 - th) * t0 + th * t1) := by
  intro Freg G
  let t := (1 - th) * t0 + th * t1
  have ht_pos : 0 < t := by nlinarith
  have ht_lt : t < 1 := by nlinarith
  obtain ⟨hFreg_cont, B, hB0, hFreg_bdd⟩ := mobiusReg_continuousOn_and_bdd hcont hR hδ
  have hRow_reg : ∀ lam > 0, ∀ y > 0,
      ∑ k : Fin (2 * N + 4), rhoCoeff N k * Freg (rhoPts N k * lam) y ≤ 0 := by
    intro lam hlam y hy
    refine dense_rat_nonpos_of_continuousOn
      (h := fun a b => ∑ k : Fin (2 * N + 4), rhoCoeff N k * Freg (rhoPts N k * a) b)
      ?_ (fun lq yq hlq hyq => ?_) hlam hy
    · exact continuousOn_finset_sum_real Finset.univ (fun k _ => continuousOn_const.mul
        (hFreg_cont.comp ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd)
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => ⟨mul_pos (rhoPts_pos N k) hp.1, hp.2⟩)))
    · let y' : ℚ := δ + R * yq / (R + yq)
      have hy' : 0 < y' := add_pos hδ (div_pos (mul_pos hR hyq) (add_pos hR hyq))
      have hcast : ((y' : ℚ) : ℝ) = (δ : ℝ) + (R : ℝ) * (yq : ℝ) / ((R : ℝ) + (yq : ℝ)) := by
        simp only [y']; push_cast; rfl
      simpa only [Freg, hcast] using rho_ebm_eval_nonpos N (hRow y' hy') hR hδ hlq
  have hCol_reg : ∀ lam > 0, ∀ x > 0,
      ∑ l : Fin (2 * N + 4), rhoCoeff N l * Freg x (rhoPts N l * lam) ≤ 0 := by
    intro lam hlam x hx
    refine dense_rat_nonpos_of_continuousOn
      (h := fun a b => ∑ l : Fin (2 * N + 4), rhoCoeff N l * Freg a (rhoPts N l * b))
      ?_ (fun xq lq hxq hlq => ?_) hx hlam
    · exact continuousOn_finset_sum_real Finset.univ (fun l _ => continuousOn_const.mul
        (hFreg_cont.comp (continuousOn_fst.prodMk (continuousOn_const.mul continuousOn_snd))
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => ⟨hp.1, mul_pos (rhoPts_pos N l) hp.2⟩)))
    · let x' : ℚ := δ + R * xq / (R + xq)
      have hx' : 0 < x' := add_pos hδ (div_pos (mul_pos hR hxq) (add_pos hR hxq))
      have hcast : ((x' : ℚ) : ℝ) = (δ : ℝ) + (R : ℝ) * (xq : ℝ) / ((R : ℝ) + (xq : ℝ)) := by
        simp only [x']; push_cast; rfl
      simpa only [Freg, hcast] using rho_ebm_eval_nonpos N (hCol x' hx') hR hδ hlq
  have hG_eq : ∀ s : ℝ, 0 < s → s < 1 →
      G s = ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), Freg u v * kernel2D N u v s := by
    intro s hs0 hs1
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    dsimp only [G]
    have hinner : ∀ u_t : ℝ,
        ∫ r in Ioi (0 : ℝ), Freg (u_t * s) (r * (1 - s)) * rhoKernel N u_t * rhoKernel N r =
        ∫ v in Ioi (0 : ℝ),
          Freg (u_t * s) v * rhoKernel N u_t * ((1 / (1 - s)) * rhoKernel N (v / (1 - s))) := by
      intro u_t
      have h := integral_comp_mul_left_Ioi
        (fun v : ℝ => Freg (u_t * s) v * rhoKernel N u_t * rhoKernel N (v / (1 - s))) 0 h1s
      simp only [mul_zero, smul_eq_mul] at h
      have hcongr : ∀ r : ℝ,
          Freg (u_t * s) ((1 - s) * r) * rhoKernel N u_t * rhoKernel N ((1 - s) * r / (1 - s)) =
          Freg (u_t * s) (r * (1 - s)) * rhoKernel N u_t * rhoKernel N r := fun r => by
        rw [mul_comm (1 - s) r, mul_div_cancel_right₀ r h1s.ne']
      simp_rw [hcongr] at h
      rw [h, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun v _ => by ring)
    simp_rw [hinner]
    have houter := integral_comp_mul_left_Ioi
      (fun u : ℝ => ∫ v in Ioi (0 : ℝ),
        Freg u v * rhoKernel N (u / s) * ((1 / (1 - s)) * rhoKernel N (v / (1 - s)))) 0 hs0
    simp only [mul_zero, smul_eq_mul] at houter
    have hcongr2 : ∀ u_t : ℝ,
        (∫ v in Ioi (0 : ℝ), Freg (s * u_t) v * rhoKernel N (s * u_t / s) *
          ((1 / (1 - s)) * rhoKernel N (v / (1 - s)))) =
        (∫ v in Ioi (0 : ℝ), Freg (u_t * s) v * rhoKernel N u_t *
          ((1 / (1 - s)) * rhoKernel N (v / (1 - s)))) := fun u_t => by
      rw [mul_comm s u_t, mul_div_cancel_right₀ u_t hs0.ne']
    simp_rw [hcongr2] at houter
    rw [houter, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun v _ => by rw [kernel2D_apply]; ring)
  have hint_prod_K : ∀ s : ℝ, 0 < s → s < 1 →
      Integrable (fun p : ℝ × ℝ => Freg p.1 p.2 * kernel2D N p.1 p.2 s)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro s hs0 hs1
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Freg p.1 p.2 * kernel2D N p.1 p.2 s)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      have hkc : ContinuousOn (fun p : ℝ × ℝ => kernel2D N p.1 p.2 s) (Ioi 0 ×ˢ Ioi 0) := by
        simp_rw [kernel2D_apply]
        exact (continuousOn_const.mul ((continuousOn_rhoKernel N).comp
          (continuousOn_fst.div_const s)
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => div_pos hp.1 hs0))).mul
          (continuousOn_const.mul ((continuousOn_rhoKernel N).comp
            (continuousOn_snd.div_const (1 - s))
            (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => div_pos hp.2 h1s)))
      exact (hFreg_cont.mul hkc).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    have hdom := ((integrableOn_rhoKernel_div N hs0).mul_prod
      (integrableOn_rhoKernel_div N h1s)).const_mul B
    refine hdom.mono' hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have hk0 : 0 ≤ kernel2D N p.1 p.2 s := kernel2D_nonneg N hp.1 hp.2 hs0 hs1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    have hmul := mul_le_mul_of_nonneg_right (hFreg_bdd p.1 hp.1 p.2 hp.2) hk0
    rwa [kernel2D_apply] at hmul
  let Fswap : ℝ → ℝ → ℝ := fun v u => Freg u v
  have hFswap_cont : ContinuousOn (fun p : ℝ × ℝ => Fswap p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
    hFreg_cont.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)
  have hFswap_bdd : ∀ v > 0, ∀ u > 0, |Fswap v u| ≤ B := fun v hv u hu => hFreg_bdd u hu v hv
  have htermL_int := fun k => chordTerm_integrable N hFreg_cont hB0 hFreg_bdd ht0 ht1 hth0 hth1 k
  have htermR_int : ∀ l : Fin (2 * N + 4),
      Integrable (fun p : ℝ × ℝ => chordTerm N Fswap (1 - t0) (1 - t1) th l p.2 p.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    fun l => (chordTerm_integrable N hFswap_cont hB0 hFswap_bdd
      (sub_pos.mpr ht0') (sub_pos.mpr ht1') hth0 hth1 l).swap
  have hLHS_eq : G t - (1 - th) * G t0 - th * G t1 =
      (∑ k : Fin (2 * N + 4), ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        chordTerm N Freg t0 t1 th k u v) +
      (∑ l : Fin (2 * N + 4), ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
        chordTerm N Fswap (1 - t0) (1 - t1) th l v u) := by
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    have hiT : Integrable (fun p : ℝ × ℝ => Freg p.1 p.2 * kernel2D N p.1 p.2 t) μ :=
      hint_prod_K t ht_pos ht_lt
    have hi0 : Integrable (fun p : ℝ × ℝ => (1 - th) * (Freg p.1 p.2 * kernel2D N p.1 p.2 t0)) μ :=
      (hint_prod_K t0 ht0 ht0').const_mul (1 - th)
    have hi1 : Integrable (fun p : ℝ × ℝ => th * (Freg p.1 p.2 * kernel2D N p.1 p.2 t1)) μ :=
      (hint_prod_K t1 ht1 ht1').const_mul th
    have hsub_int : Integrable (fun p : ℝ × ℝ =>
        Freg p.1 p.2 * kernel2D N p.1 p.2 t -
        (1 - th) * (Freg p.1 p.2 * kernel2D N p.1 p.2 t0)) μ := hiT.sub hi0
    have hcomb : G t - (1 - th) * G t0 - th * G t1 =
        ∫ p : ℝ × ℝ, (Freg p.1 p.2 * kernel2D N p.1 p.2 t -
          (1 - th) * (Freg p.1 p.2 * kernel2D N p.1 p.2 t0) -
          th * (Freg p.1 p.2 * kernel2D N p.1 p.2 t1)) ∂μ := by
      rw [hG_eq t ht_pos ht_lt, hG_eq t0 ht0 ht0', hG_eq t1 ht1 ht1',
        ← integral_prod _ hiT, ← integral_prod _ (hint_prod_K t0 ht0 ht0'),
        ← integral_prod _ (hint_prod_K t1 ht1 ht1'),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_sub hiT hi0, ← integral_sub hsub_int hi1]
    rw [hcomb]
    have hae : (fun p : ℝ × ℝ =>
          Freg p.1 p.2 * kernel2D N p.1 p.2 t -
          (1 - th) * (Freg p.1 p.2 * kernel2D N p.1 p.2 t0) -
          th * (Freg p.1 p.2 * kernel2D N p.1 p.2 t1)) =ᵐ[μ]
        (fun p : ℝ × ℝ =>
          (∑ k : Fin (2 * N + 4), chordTerm N Freg t0 t1 th k p.1 p.2) +
          (∑ l : Fin (2 * N + 4), chordTerm N Fswap (1 - t0) (1 - t1) th l p.2 p.1)) := by
      dsimp only [μ]
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hch := chord_kernel2D_identity N hp.1 hp.2 ht0 ht0' ht1 ht1' hth0 hth1
      have h1t : (1 - th) * (1 - t0) + th * (1 - t1) = 1 - t := by dsimp only [t]; ring
      have hsq : ((1 - t1) - (1 - t0)) ^ 2 = (t1 - t0) ^ 2 := by ring
      calc Freg p.1 p.2 * kernel2D N p.1 p.2 t -
            (1 - th) * (Freg p.1 p.2 * kernel2D N p.1 p.2 t0) -
            th * (Freg p.1 p.2 * kernel2D N p.1 p.2 t1)
          = Freg p.1 p.2 * (kernel2D N p.1 p.2 t - (1 - th) * kernel2D N p.1 p.2 t0 -
              th * kernel2D N p.1 p.2 t1) := by ring
        _ = Freg p.1 p.2 * _ := by rw [hch]
        _ = _ := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun l _ => ?_)
            unfold chordTerm
            dsimp only [Fswap]
            rw [h1t, hsq]
    rw [integral_congr_ae hae,
      integral_add (integrable_finset_sum_real Finset.univ (fun k _ => htermL_int k))
        (integrable_finset_sum_real Finset.univ (fun l _ => htermR_int l)),
      integral_finset_sum_real Finset.univ (fun k _ => htermL_int k),
      integral_finset_sum_real Finset.univ (fun l _ => htermR_int l)]
    congr 1
    · exact Finset.sum_congr rfl (fun k _ => integral_prod _ (htermL_int k))
    · exact Finset.sum_congr rfl (fun l _ => integral_prod_symm _ (htermR_int l))
  have hL0 := sum_chordTerm_nonneg N hFreg_cont hFreg_bdd hRow_reg ht0 ht1 hth0 hth1
  have hR0 := sum_chordTerm_nonneg N hFswap_cont hFswap_bdd hCol_reg
    (sub_pos.mpr ht0') (sub_pos.mpr ht1') hth0 hth1
  linarith [add_nonneg hL0 hR0]

/-! ### Main Theorem: Anti-Diagonal Concavity on `(0, 1)` -/

public section

/-- Any function `F : ℝ → ℝ → ℝ` continuous on `(0, ∞) × (0, ∞)` whose slices along every
positive rational line lie in the 1D EBM dual cone satisfies concavity along the anti-diagonal
`t ↦ F t (1 - t)` on `(0, 1)`. -/
theorem separately_opMon_antidiag_concave
    {F : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    (hRow : ∀ q : ℚ, 0 < q → IsRatOpMon (fun x => F x q))
    (hCol : ∀ q : ℚ, 0 < q → IsRatOpMon (fun y => F q y))
    {t0 t1 th : ℝ}
    (ht0 : 0 < t0) (ht0' : t0 < 1) (ht1 : 0 < t1) (ht1' : t1 < 1)
    (hth0 : 0 < th) (hth1 : th < 1) :
    (1 - th) * F t0 (1 - t0) + th * F t1 (1 - t1) ≤
      F ((1 - th) * t0 + th * t1) (1 - ((1 - th) * t0 + th * t1)) := by
  let t := (1 - th) * t0 + th * t1
  have ht_pos : 0 < t := by nlinarith
  have ht_lt : t < 1 := by nlinarith
  have hreg_conc : ∀ (m : ℕ),
      let R : ℚ := (m : ℚ) + 1
      let δ : ℚ := 1 / ((m : ℚ) + 1)
      let Freg : ℝ → ℝ → ℝ := fun x y =>
        F ((δ : ℝ) + (R : ℝ) * x / ((R : ℝ) + x)) ((δ : ℝ) + (R : ℝ) * y / ((R : ℝ) + y))
      (1 - th) * Freg t0 (1 - t0) + th * Freg t1 (1 - t1) ≤ Freg t (1 - t) := by
    intro m R δ Freg
    have hR : (0 : ℚ) < R := by dsimp only [R]; positivity
    have hδ : (0 : ℚ) < δ := by dsimp only [δ]; positivity
    obtain ⟨hFreg_cont, B, hB0, hFreg_bdd⟩ := mobiusReg_continuousOn_and_bdd hcont hR hδ
    have hlim0 := smoothed_tendsto_eval hFreg_cont hB0 hFreg_bdd ht0 (sub_pos.mpr ht0')
    have hlim1 := smoothed_tendsto_eval hFreg_cont hB0 hFreg_bdd ht1 (sub_pos.mpr ht1')
    have hlimt := smoothed_tendsto_eval hFreg_cont hB0 hFreg_bdd ht_pos (sub_pos.mpr ht_lt)
    refine le_of_tendsto_of_tendsto ((hlim0.const_mul (1 - th)).add (hlim1.const_mul th)) hlimt
      (Eventually.of_forall (fun N => ?_))
    have hM2 : 0 < (rhoMass N) ^ 2 := sq_pos_of_pos (rhoMass_pos N)
    have hconc := smoothed_mobius_concave hcont hRow hCol hR hδ N ht0 ht0' ht1 ht1' hth0 hth1
    have hdiv := div_le_div_of_nonneg_right hconc hM2.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    exact hdiv
  have hphi_lim : ∀ x : ℝ, 0 < x →
      Tendsto (fun m : ℕ =>
        (1 / ((m : ℝ) + 1)) + (((m : ℝ) + 1) * x) / (((m : ℝ) + 1) + x))
        atTop (𝓝 x) := by
    intro x hx
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun m : ℕ => (((m : ℝ) + 1) * x) / (((m : ℝ) + 1) + x)) atTop (𝓝 x) := by
      have hrew : ∀ m : ℕ, (((m : ℝ) + 1) * x) / (((m : ℝ) + 1) + x) =
          x / (1 + x * (1 / ((m : ℝ) + 1))) := by
        intro m
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hd : (m : ℝ) + 1 + x ≠ 0 := by positivity
        field_simp
      simp_rw [hrew]
      have hden : Tendsto (fun m : ℕ => 1 + x * (1 / ((m : ℝ) + 1))) atTop (𝓝 (1 + x * 0)) :=
        tendsto_const_nhds.add (h1.const_mul x)
      rw [mul_zero, add_zero] at hden
      simpa [Pi.div_def] using tendsto_const_nhds.div hden one_ne_zero
    simpa using h1.add h2
  have hF_lim : ∀ s : ℝ, 0 < s → s < 1 →
      Tendsto (fun m : ℕ =>
        F ((1 / ((m : ℝ) + 1)) + (((m : ℝ) + 1) * s) / (((m : ℝ) + 1) + s))
          ((1 / ((m : ℝ) + 1)) + (((m : ℝ) + 1) * (1 - s)) / (((m : ℝ) + 1) + (1 - s))))
        atTop (𝓝 (F s (1 - s))) := by
    intro s hs0 hs1
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    have hcat : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (s, 1 - s) :=
      hcont.continuousAt (hopen.mem_nhds
        (show (s, 1 - s) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hs0, sub_pos.mpr hs1⟩))
    exact hcat.tendsto.comp ((hphi_lim s hs0).prodMk_nhds (hphi_lim (1 - s) (sub_pos.mpr hs1)))
  have hlim0 := hF_lim t0 ht0 ht0'
  have hlim1 := hF_lim t1 ht1 ht1'
  have hlimt := hF_lim t ht_pos ht_lt
  refine le_of_tendsto_of_tendsto ((hlim0.const_mul (1 - th)).add (hlim1.const_mul th)) hlimt
    (Eventually.of_forall (fun m => ?_))
  simpa using hreg_conc m

end

end Papers.arxiv_2507_04015
