module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.SchemeVelocity

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2501_18428.WeakL1Compactness

/-!
# Section 5.3 Limit Identification and Theorem 2 (`\label{convergence in periodic}`)

Formalizes the second half of Section 5.3 (`\label{sec.identi}`) and Theorem 2
(`\label{convergence in periodic}`) of `arXiv:2501.18428` under standard Lean axioms, building on
`SchemeVelocity.lean`:

1. Spatial shift-product cancellation `integral_shift_thetaPW_prod` and
   `tendsto_integral_scheme_AB_sub_zero` (`A_m - B_m → 0`).
2. Distributional periodic PDE limit identification
   `isDistributionalPeriodicSolution_of_compactness_h4` (`\label{1.equPaux}`).
3. **Theorem 2** (`convergence_in_periodic_of_h4`, `convergence_in_periodic`), explicit refining
   mesh sequence (`exists_refining_mesh_seq`), and `(P ≥ 1, M)`-uniform periodic existence
   (`exists_distributional_periodic_solution`).

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 5.3 (`\label{sec.identi}`, `\label{decompo.conv}`): `integral_shift_thetaPW_prod`,
  `tendsto_integral_scheme_AB_sub_zero`, `isDistributionalPeriodicSolution_of_compactness_h4`.
* Theorem 2 (`\label{convergence in periodic}`, `\label{first property}`–`\label{mod.cont.period}`),
  Remark `\label{rem.constansMP}`, Section 4.1 (`\label{sec.numsch}`):
  `convergence_in_periodic_of_h4`, `exists_refining_mesh_seq`, `convergence_in_periodic`,
  `exists_distributional_periodic_solution`.

## Formalization notes

* For `h > 2 * P`, the modulus constant `unifGEBoundC` incorporates `unifAlpha T K v₀ / 6`, as
  documented in `UniformEstimatesH1.lean` and `README.md`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Limit Identification (`\label{sec.identi}`) & Theorem 2 (`\label{convergence in periodic}`)
-/

private lemma abs_thetaPW_add_LP_le_sup {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ} (hN : 0 < N) (hNT : 0 < NT) [NeZero (2 * N)]
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    |thetaPW P T N NT u x t + LP| ≤ Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      (fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|) := by
  rw [thetaPW_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
  dsimp only
  let q : Fin (NT + 1) × ZMod (2 * N) :=
    (⟨min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋),
      Nat.lt_succ_of_lt (Nat.lt_of_le_pred hNT (Nat.min_le_left _ _))⟩,
      (⌊x / gridDx P N⌋ : ZMod (2 * N)))
  exact Finset.le_sup' (s := Finset.univ)
    (f := fun r : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u r.1) r.2 + LP|)
    (Finset.mem_univ q)

private lemma integral_shift_thetaPW_prod {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ} (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (c : ℝ) {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_per : ∀ x, w (x + 2 * P) = w x)
    (hw_shift : ∀ x, w (x + c) = w x) (hw_bd : ∀ x, |w x| ≤ 1)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hg_per : ∀ x t, g (x + 2 * P, t) = g (x, t)) :
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        (thetaPW P T N NT u (p.1 + c) p.2 + LP) * (w p.1 * g p) =
      ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        (thetaPW P T N NT u p.1 p.2 + LP) * (w p.1 * g (p.1 - c, p.2)) := by
  let Ω := Ico (-P) P ×ˢ Ioo 0 T
  have : NeZero (2 * N) := ⟨by omega⟩
  let B : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
    fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦
      |discreteGrad P N (u q.1) q.2 + LP|) (Finset.mem_univ (0, 0)))
  have hL_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ (thetaPW P T N NT u (p.1 + c) p.2 + LP) * (w p.1 * g p)) Ω volume :=
    integrableOn_thetaPW_shift_mul hP hT hN hNT u c hw_meas hw_bd hg
  have hgc : Continuous (fun p : ℝ × ℝ ↦ g (p.1 - c, p.2)) :=
    hg.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hR_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ (thetaPW P T N NT u p.1 p.2 + LP) * (w p.1 * g (p.1 - c, p.2)))
      Ω volume :=
    (integrableOn_thetaPW_shift_mul (LP := LP) hP hT hN hNT u 0 hw_meas hw_bd hgc).congr_fun
      (fun p _ ↦ by simp) (measurableSet_Ico.prod measurableSet_Ioo)
  rw [Measure.volume_eq_prod] at hL_int hR_int
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
    ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
    setIntegral_prod (fun z : ℝ × ℝ ↦ (thetaPW P T N NT u (z.swap.1 + c) z.swap.2 + LP) *
      (w z.swap.1 * g z.swap)) hL_int.swap,
    setIntegral_prod (fun z : ℝ × ℝ ↦ (thetaPW P T N NT u z.swap.1 z.swap.2 + LP) *
      (w z.swap.1 * g (z.swap.1 - c, z.swap.2))) hR_int.swap]
  dsimp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  let f : ℝ → ℝ := fun x ↦ (thetaPW P T N NT u x t + LP) * (w x * g (x - c, t))
  have hf_per : Function.Periodic f (2 * P) := fun x ↦ by
    dsimp only [f]
    rw [thetaPW_per hP hN, hw_per, show x + 2 * P - c = (x - c) + 2 * P by ring, hg_per]
  have hf_int_all : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    have hmeas_x : Measurable f :=
      (((measurable_thetaPW P T N NT u).comp (measurable_id.prodMk measurable_const)).add_const
        LP).mul (hw_meas.mul
          (hg.measurable.comp ((measurable_id.sub_const c).prodMk measurable_const)))
    have hgc_x : Continuous (fun x ↦ g (x - c, t)) :=
      hg.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    obtain ⟨Bg, hBg⟩ := isCompact_uIcc.exists_bound_of_continuousOn hgc_x.continuousOn
    have hfinI : IsFiniteMeasure (volume.restrict (uIcc a b)) := ⟨by simp [uIcc]⟩
    have hion : IntegrableOn f (uIcc a b) volume := by
      refine (integrable_const (B * (1 * max Bg 0))).mono' hmeas_x.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIcc] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |thetaPW P T N NT u x t + LP| ≤ B :=
        abs_thetaPW_add_LP_le_sup hP hT hN hNT u x t
      have h2 : |g (x - c, t)| ≤ max Bg 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBg x hx)).trans (le_max_left _ _)
      exact mul_le_mul h1 (mul_le_mul (hw_bd x) h2 (abs_nonneg _) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB_nn
    exact hion.intervalIntegrable
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcongr : ∫ x in (-P)..P, (thetaPW P T N NT u (x + c) t + LP) * (w x * g (x, t)) =
      ∫ x in (-P)..P, f (x + c) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [f]; rw [hw_shift x, add_sub_cancel_right]
  have hper_eq : ∫ x in (-P + c)..(P + c), f x = ∫ x in (-P)..P, f x := by
    have h := hf_per.intervalIntegral_add_eq (-P + c) (-P)
    rwa [show -P + c + 2 * P = P + c by ring, show -P + 2 * P = P by ring] at h
  rw [hcongr, intervalIntegral.integral_comp_add_right f c, hper_eq]

private lemma tendsto_integral_scheme_AB_sub_zero
    {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T) (hLP : 0 ≤ LP)
    (K : ℝ → ℝ) (M : ℕ) {N NT : ℕ → ℕ} (hN : ∀ k, 0 < N k) (hNT : ∀ k, 0 < NT k)
    (hdx_tend : Tendsto (fun k ↦ gridDx P (N k)) atTop (𝓝 0))
    (uSeq : ∀ k, Fin (NT k + 1) → ZMod (2 * N k) → ℝ)
    (hu_step : ∀ k, ∀ n : Fin (NT k),
      schemeStepEq T P LP K M (N k) (NT k) (uSeq k n.castSucc) (uSeq k n.succ))
    (hu_grad : ∀ k n i, 0 ≤ discreteGrad P (N k) (uSeq k n) i + LP)
    {uLim : ℝ × ℝ → ℝ} (hu_cont : Continuous uLim)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφ_per : ∀ x t, φ (x + 2 * P, t) = φ (x, t)) :
    Tendsto (fun k ↦
      (∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        (q1ExtDt P T (N k) (NT k) (uSeq k) p.1 p.2 -
          schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim p.1 p.2) * φ p) -
      (∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        velCont P K M uLim p.1 p.2 *
          (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) * φ p)) atTop (𝓝 0) := by
  let Ω := Ico (-P) P ×ˢ Ioo 0 T
  let gPos : ℝ × ℝ → ℝ := fun p ↦ posPart (velCont P K M uLim p.1 p.2) * φ p
  let gNeg : ℝ × ℝ → ℝ := fun p ↦ negPart (velCont P K M uLim p.1 p.2) * φ p
  have hvel_cont := continuous_velCont hP K M hu_cont
  have hgPos_cont : Continuous gPos := by
    have : gPos = fun p ↦ max (velCont P K M uLim p.1 p.2) 0 * φ p := by
      ext p; dsimp only [gPos]; rw [posPart_eq_max]
    rw [this]; exact (hvel_cont.max continuous_const).mul hφ
  have hgNeg_cont : Continuous gNeg := by
    have : gNeg = fun p ↦ max (-velCont P K M uLim p.1 p.2) 0 * φ p := by
      ext p; dsimp only [gNeg]; rw [negPart_eq_max]
    rw [this]; exact (hvel_cont.neg.max continuous_const).mul hφ
  have hgPos_per : ∀ x t, gPos (x + 2 * P, t) = gPos (x, t) := fun x t ↦ by
    dsimp only [gPos]; rw [velCont_per hP, hφ_per]
  have hgNeg_per : ∀ x t, gNeg (x + 2 * P, t) = gNeg (x, t) := fun x t ↦ by
    dsimp only [gNeg]; rw [velCont_per hP, hφ_per]
  have hB_pos_neg : ∀ k, ∫ p in Ω, velCont P K M uLim p.1 p.2 *
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) * φ p =
      ∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
        ((fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1) * gPos p -
          (fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1) * gNeg p) := fun k ↦ by
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ ?_
    have hab : fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1 = 1 := by
      rw [compFracPartGrid_def]; ring
    rw [hab, one_mul, one_mul]
    dsimp only [gPos, gNeg]
    rw [← sub_mul, posPart_sub_negPart (velCont P K M uLim p.1 p.2)]
    ring
  have hA_eq : ∀ k, ∫ p in Ω, (q1ExtDt P T (N k) (NT k) (uSeq k) p.1 p.2 -
        schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim p.1 p.2) * φ p =
      ∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
        (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2) +
          compFracPartGrid P (N k) p.1 * gPos p -
          fracPartGrid P (N k) p.1 * gNeg p -
          compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2)) := fun k ↦ by
    have ha_bd : ∀ x, |fracPartGrid P (N k) x| ≤ 1 := fun x ↦ by
      have hm := fracPartGrid_mem_Ico P (N k) x
      rw [abs_of_nonneg hm.1]; exact hm.2.le
    have hb_bd : ∀ x, |compFracPartGrid P (N k) x| ≤ 1 := fun x ↦ by
      have hm := compFracPartGrid_mem_Ioc P (N k) x
      rw [abs_of_nonneg hm.1.le]; exact hm.2
    have hT1_int := integrableOn_thetaPW_shift_mul (LP := LP) hP hT (hN k) (hNT k) (uSeq k)
      (gridDx P (N k)) (measurable_fracPartGrid P (N k)) ha_bd hgPos_cont
    have hT2_int : IntegrableOn (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (compFracPartGrid P (N k) p.1 * gPos p)) Ω volume :=
      (integrableOn_thetaPW_shift_mul (LP := LP) hP hT (hN k) (hNT k) (uSeq k) 0
        (measurable_compFracPartGrid P (N k)) hb_bd hgPos_cont).congr_fun
        (fun p _ ↦ by simp) (measurableSet_Ico.prod measurableSet_Ioo)
    have hT3_int : IntegrableOn (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (fracPartGrid P (N k) p.1 * gNeg p)) Ω volume :=
      (integrableOn_thetaPW_shift_mul (LP := LP) hP hT (hN k) (hNT k) (uSeq k) 0
        (measurable_fracPartGrid P (N k)) ha_bd hgNeg_cont).congr_fun
        (fun p _ ↦ by simp) (measurableSet_Ico.prod measurableSet_Ioo)
    have hT4_int : IntegrableOn (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) (p.1 - gridDx P (N k)) p.2 + LP) *
          (compFracPartGrid P (N k) p.1 * gNeg p)) Ω volume :=
      (integrableOn_thetaPW_shift_mul (LP := LP) hP hT (hN k) (hNT k) (uSeq k) (-gridDx P (N k))
        (measurable_compFracPartGrid P (N k)) hb_bd hgNeg_cont).congr_fun
        (fun p _ ↦ by simp [sub_eq_add_neg]) (measurableSet_Ico.prod measurableSet_Ioo)
    have hcongr_LHS : ∫ p in Ω, (q1ExtDt P T (N k) (NT k) (uSeq k) p.1 p.2 -
          schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim p.1 p.2) * φ p =
        ∫ p in Ω,
          ((thetaPW P T (N k) (NT k) (uSeq k) (p.1 + gridDx P (N k)) p.2 + LP) *
              (fracPartGrid P (N k) p.1 * gPos p) +
            (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
              (compFracPartGrid P (N k) p.1 * gPos p) -
            (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
              (fracPartGrid P (N k) p.1 * gNeg p) -
            (thetaPW P T (N k) (NT k) (uSeq k) (p.1 - gridDx P (N k)) p.2 + LP) *
              (compFracPartGrid P (N k) p.1 * gNeg p)) := by
      refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ ?_
      rw [q1ExtDt_sub_schemeRemainder_eq hP hT (hN k) (hNT k) (hu_step k) uLim p.1 hp.2]
      dsimp only [gPos, gNeg]
      ring
    have h12 := integral_add hT1_int hT2_int
    have h123 := integral_sub (hT1_int.add hT2_int) hT3_int
    have h1234 := integral_sub ((hT1_int.add hT2_int).sub hT3_int) hT4_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
    rw [hcongr_LHS, h1234, h123, h12]
    have hS1 := integral_shift_thetaPW_prod (LP := LP) hP hT (hN k) (hNT k) (uSeq k)
      (gridDx P (N k)) (measurable_fracPartGrid P (N k)) (fracPartGrid_per hP (hN k))
      (fracPartGrid_add_gridDx hP (hN k)) ha_bd hgPos_cont hgPos_per
    have hS4 := integral_shift_thetaPW_prod (LP := LP) hP hT (hN k) (hNT k) (uSeq k)
      (-gridDx P (N k)) (measurable_compFracPartGrid P (N k)) (compFracPartGrid_per hP (hN k))
      (fun x ↦ by rw [← sub_eq_add_neg]; exact compFracPartGrid_sub_gridDx hP (hN k) x)
      hb_bd hgNeg_cont hgNeg_per
    have hS4' : ∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) (p.1 - gridDx P (N k)) p.2 + LP) *
          (compFracPartGrid P (N k) p.1 * gNeg p) =
        ∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2)) := by
      simpa [sub_eq_add_neg, sub_neg_eq_add] using hS4
    rw [hS1, hS4']
    have hint_R1 : IntegrableOn (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2))) Ω volume :=
      (integrableOn_thetaPW_shift_mul (LP := LP) hP hT (hN k) (hNT k) (uSeq k) 0
        (measurable_fracPartGrid P (N k)) ha_bd
        (hgPos_cont.comp
          ((continuous_fst.sub (continuous_const (y := gridDx P (N k)))).prodMk
            continuous_snd))).congr_fun
        (fun p _ ↦ by simp only [add_zero, Function.comp_apply, Pi.sub_apply])
        (measurableSet_Ico.prod measurableSet_Ioo)
    have hint_R4 : IntegrableOn (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2))) Ω volume :=
      (integrableOn_thetaPW_shift_mul (LP := LP) hP hT (hN k) (hNT k) (uSeq k) 0
        (measurable_compFracPartGrid P (N k)) hb_bd
        (hgNeg_cont.comp
          ((continuous_fst.add (continuous_const (y := gridDx P (N k)))).prodMk
            continuous_snd))).congr_fun
        (fun p _ ↦ by simp only [add_zero, Function.comp_apply, Pi.add_apply])
        (measurableSet_Ico.prod measurableSet_Ioo)
    dsimp only [Ω] at hT2_int hT3_int hS4' hint_R1 hint_R4 ⊢
    have r12 := integral_add hint_R1 hT2_int
    have r123 := integral_sub (hint_R1.add hT2_int) hT3_int
    have r1234 := integral_sub ((hint_R1.add hT2_int).sub hT3_int) hint_R4
    dsimp only [Pi.add_apply, Pi.sub_apply] at r12 r123 r1234
    rw [← r12, ← r123, ← r1234]
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ ?_
    ring
  let Kbig : Set (ℝ × ℝ) := Icc (-P - 1) (P + 1) ×ˢ Icc 0 T
  have hKbig_comp : IsCompact Kbig := isCompact_Icc.prod isCompact_Icc
  have huc_pos : UniformContinuousOn gPos Kbig :=
    hKbig_comp.uniformContinuousOn_of_continuous hgPos_cont.continuousOn
  have huc_neg : UniformContinuousOn gNeg Kbig :=
    hKbig_comp.uniformContinuousOn_of_continuous hgNeg_cont.continuousOn
  let scale : ℝ := max (4 * P * LP * T) 1
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2 * scale)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨r₁, hr₁, huc1⟩ := Metric.uniformContinuousOn_iff.1 huc_pos δ hδ
  obtain ⟨r₂, hr₂, huc2⟩ := Metric.uniformContinuousOn_iff.1 huc_neg δ hδ
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.1 hdx_tend) (min 1 (min r₁ r₂))
    (lt_min zero_lt_one (lt_min hr₁ hr₂))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hdx := gridDx_pos hP (hN k)
  have hdx_lt : gridDx P (N k) < min 1 (min r₁ r₂) := by
    have h := hK₀ k hk
    rwa [Real.dist_0_eq_abs, abs_of_pos hdx] at h
  have hdx_le1 : gridDx P (N k) ≤ 1 := (hdx_lt.trans_le (min_le_left _ _)).le
  have hdx_r1 : gridDx P (N k) < r₁ :=
    hdx_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdx_r2 : gridDx P (N k) < r₂ :=
    hdx_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.dist_0_eq_abs, hA_eq k, hB_pos_neg k]
  have hint_diff : IntegrableOn (fun p : ℝ × ℝ ↦
      (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
        (fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
          compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p)))
      Ω volume := by
    have : NeZero (2 * N k) := ⟨Nat.mul_ne_zero (by norm_num) (hN k).ne'⟩
    let B : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun q : Fin (NT k + 1) × ZMod (2 * N k) ↦ |discreteGrad P (N k) (uSeq k q.1) q.2 + LP|
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans
      (Finset.le_sup' (f := fun q : Fin (NT k + 1) × ZMod (2 * N k) ↦
        |discreteGrad P (N k) (uSeq k q.1) q.2 + LP|) (Finset.mem_univ (0, 0)))
    have hfin : IsFiniteMeasure (volume.restrict Ω) := by
      rw [Measure.volume_eq_prod]
      exact ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
                exact ENNReal.mul_lt_top (by simp) (by simp)⟩
    have ha_m : Measurable (fun p : ℝ × ℝ ↦ fracPartGrid P (N k) p.1) :=
      (measurable_fracPartGrid P (N k)).comp measurable_fst
    have hb_m : Measurable (fun p : ℝ × ℝ ↦ compFracPartGrid P (N k) p.1) :=
      (measurable_compFracPartGrid P (N k)).comp measurable_fst
    have hgp_m := hgPos_cont.measurable
    have hgm_m : Measurable (fun p : ℝ × ℝ ↦ gPos (p.1 - gridDx P (N k), p.2)) :=
      (hgPos_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).measurable
    have hgn_m := hgNeg_cont.measurable
    have hgnp_m : Measurable (fun p : ℝ × ℝ ↦ gNeg (p.1 + gridDx P (N k), p.2)) :=
      (hgNeg_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).measurable
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
            compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p))) :=
      ((measurable_thetaPW P T (N k) (NT k) (uSeq k)).add_const LP).mul
        ((ha_m.mul (hgm_m.sub hgp_m)).sub (hb_m.mul (hgnp_m.sub hgn_m)))
    refine (integrable_const (B * (2 * δ))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
    have hpK : p ∈ Kbig := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Ioo_subset_Icc_self hp.2⟩
    have hpmK : (p.1 - gridDx P (N k), p.2) ∈ Kbig :=
      ⟨⟨by linarith [hp.1.1, hdx_le1], by linarith [hp.1.2, hdx]⟩, Ioo_subset_Icc_self hp.2⟩
    have hppK : (p.1 + gridDx P (N k), p.2) ∈ Kbig :=
      ⟨⟨by linarith [hp.1.1, hdx], by linarith [hp.1.2, hdx_le1]⟩, Ioo_subset_Icc_self hp.2⟩
    have h1 : |gPos (p.1 - gridDx P (N k), p.2) - gPos p| < δ := by
      refine huc1 (p.1 - gridDx P (N k), p.2) hpmK p hpK ?_
      change max (dist (p.1 - gridDx P (N k)) p.1) (dist p.2 p.2) < r₁
      exact max_lt (by simpa [Real.dist_eq, abs_of_pos hdx] using hdx_r1) (by simpa using hr₁)
    have h2 : |gNeg (p.1 + gridDx P (N k), p.2) - gNeg p| < δ := by
      refine huc2 (p.1 + gridDx P (N k), p.2) hppK p hpK ?_
      change max (dist (p.1 + gridDx P (N k)) p.1) (dist p.2 p.2) < r₂
      exact max_lt (by simpa [Real.dist_eq, abs_of_pos hdx] using hdx_r2) (by simpa using hr₂)
    have ha_bd := fracPartGrid_mem_Ico P (N k) p.1
    have hb_bd := compFracPartGrid_mem_Ioc P (N k) p.1
    have hfac : |fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
        compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p)| ≤ 2 * δ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ha_bd.1, abs_mul, abs_of_nonneg hb_bd.1.le]
      have h1a : fracPartGrid P (N k) p.1 * |gPos (p.1 - gridDx P (N k), p.2) - gPos p| ≤ 1 * δ :=
        mul_le_mul ha_bd.2.le h1.le (abs_nonneg _) zero_le_one
      have h2b : compFracPartGrid P (N k) p.1 *
          |gNeg (p.1 + gridDx P (N k), p.2) - gNeg p| ≤ 1 * δ :=
        mul_le_mul hb_bd.2 h2.le (abs_nonneg _) zero_le_one
      linarith
    have hth_bd : |thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP| ≤ B :=
      abs_thetaPW_add_LP_le_sup hP hT (hN k) (hNT k) (uSeq k) p.1 p.2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hth_bd hfac (abs_nonneg _) hB_nn
  have hint_sub : IntegrableOn (fun p : ℝ × ℝ ↦
      (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
        (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2) +
          compFracPartGrid P (N k) p.1 * gPos p -
          fracPartGrid P (N k) p.1 * gNeg p -
          compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2))) Ω volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦
        (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          ((fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1) * gPos p -
            (fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1) * gNeg p)) Ω volume := by
    have : NeZero (2 * N k) := ⟨Nat.mul_ne_zero (by norm_num) (hN k).ne'⟩
    let B : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun q : Fin (NT k + 1) × ZMod (2 * N k) ↦ |discreteGrad P (N k) (uSeq k q.1) q.2 + LP|
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans
      (Finset.le_sup' (f := fun q : Fin (NT k + 1) × ZMod (2 * N k) ↦
        |discreteGrad P (N k) (uSeq k q.1) q.2 + LP|) (Finset.mem_univ (0, 0)))
    have hfin : IsFiniteMeasure (volume.restrict Ω) := by
      rw [Measure.volume_eq_prod]
      exact ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
                exact ENNReal.mul_lt_top (by simp) (by simp)⟩
    obtain ⟨BgP, hBgP⟩ := hKbig_comp.exists_bound_of_continuousOn hgPos_cont.continuousOn
    obtain ⟨BgN, hBgN⟩ := hKbig_comp.exists_bound_of_continuousOn hgNeg_cont.continuousOn
    let M₁ := max BgP 0 + max BgN 0
    have ha_m : Measurable (fun p : ℝ × ℝ ↦ fracPartGrid P (N k) p.1) :=
      (measurable_fracPartGrid P (N k)).comp measurable_fst
    have hb_m : Measurable (fun p : ℝ × ℝ ↦ compFracPartGrid P (N k) p.1) :=
      (measurable_compFracPartGrid P (N k)).comp measurable_fst
    have hgp_m := hgPos_cont.measurable
    have hgm_m : Measurable (fun p : ℝ × ℝ ↦ gPos (p.1 - gridDx P (N k), p.2)) :=
      (hgPos_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).measurable
    have hgn_m := hgNeg_cont.measurable
    have hgnp_m : Measurable (fun p : ℝ × ℝ ↦ gNeg (p.1 + gridDx P (N k), p.2)) :=
      (hgNeg_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).measurable
    have hth_m := (measurable_thetaPW P T (N k) (NT k) (uSeq k)).add_const LP
    constructor
    · refine (integrable_const (B * (2 * M₁))).mono'
        (hth_m.mul (((ha_m.mul hgm_m).add (hb_m.mul hgp_m)).sub (ha_m.mul hgn_m) |>.sub
          (hb_m.mul hgnp_m))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
      have hpK : p ∈ Kbig :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Ioo_subset_Icc_self hp.2⟩
      have hpmK : (p.1 - gridDx P (N k), p.2) ∈ Kbig :=
        ⟨⟨by linarith [hp.1.1, hdx_le1], by linarith [hp.1.2, hdx]⟩, Ioo_subset_Icc_self hp.2⟩
      have hppK : (p.1 + gridDx P (N k), p.2) ∈ Kbig :=
        ⟨⟨by linarith [hp.1.1, hdx], by linarith [hp.1.2, hdx_le1]⟩, Ioo_subset_Icc_self hp.2⟩
      have hb1 : |gPos (p.1 - gridDx P (N k), p.2)| ≤ max BgP 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBgP _ hpmK)).trans (le_max_left _ _)
      have hb2 : |gPos p| ≤ max BgP 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBgP _ hpK)).trans (le_max_left _ _)
      have hb3 : |gNeg p| ≤ max BgN 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBgN _ hpK)).trans (le_max_left _ _)
      have hb4 : |gNeg (p.1 + gridDx P (N k), p.2)| ≤ max BgN 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBgN _ hppK)).trans (le_max_left _ _)
      have ha_bd := fracPartGrid_mem_Ico P (N k) p.1
      have hb_bd := compFracPartGrid_mem_Ioc P (N k) p.1
      have h1_bd : |thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP| ≤ B :=
        abs_thetaPW_add_LP_le_sup hP hT (hN k) (hNT k) (uSeq k) p.1 p.2
      have h2_bd : |fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2) +
          compFracPartGrid P (N k) p.1 * gPos p - fracPartGrid P (N k) p.1 * gNeg p -
          compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2)| ≤ 2 * M₁ := by
        have h1 : |fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2)| ≤ max BgP 0 := by
          rw [abs_mul, abs_of_nonneg ha_bd.1]
          exact (mul_le_mul ha_bd.2.le hb1 (abs_nonneg _) zero_le_one).trans (by linarith)
        have h2 : |compFracPartGrid P (N k) p.1 * gPos p| ≤ max BgP 0 := by
          rw [abs_mul, abs_of_nonneg hb_bd.1.le]
          exact (mul_le_mul hb_bd.2 hb2 (abs_nonneg _) zero_le_one).trans (by linarith)
        have h3 : |fracPartGrid P (N k) p.1 * gNeg p| ≤ max BgN 0 := by
          rw [abs_mul, abs_of_nonneg ha_bd.1]
          exact (mul_le_mul ha_bd.2.le hb3 (abs_nonneg _) zero_le_one).trans (by linarith)
        have h4 : |compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2)| ≤
            max BgN 0 := by
          rw [abs_mul, abs_of_nonneg hb_bd.1.le]
          exact (mul_le_mul hb_bd.2 hb4 (abs_nonneg _) zero_le_one).trans (by linarith)
        have hadd1 := abs_add_le
          (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2))
          (compFracPartGrid P (N k) p.1 * gPos p)
        have hsub1 := abs_sub
          (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2) +
            compFracPartGrid P (N k) p.1 * gPos p - fracPartGrid P (N k) p.1 * gNeg p)
          (compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2))
        have hsub2 := abs_sub
          (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2) +
            compFracPartGrid P (N k) p.1 * gPos p)
          (fracPartGrid P (N k) p.1 * gNeg p)
        dsimp only [M₁]
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1_bd h2_bd (abs_nonneg _) hB_nn
    · refine (integrable_const (B * M₁)).mono'
        (hth_m.mul (((ha_m.add hb_m).mul hgp_m).sub
          ((ha_m.add hb_m).mul hgn_m))).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
      have hpK : p ∈ Kbig :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Ioo_subset_Icc_self hp.2⟩
      have hb2 : |gPos p| ≤ max BgP 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBgP _ hpK)).trans (le_max_left _ _)
      have hb3 : |gNeg p| ≤ max BgN 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hBgN _ hpK)).trans (le_max_left _ _)
      have hab : fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1 = 1 := by
        rw [compFracPartGrid_def]; ring
      have h1_bd : |thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP| ≤ B :=
        abs_thetaPW_add_LP_le_sup hP hT (hN k) (hNT k) (uSeq k) p.1 p.2
      rw [Real.norm_eq_abs, abs_mul, hab, one_mul, one_mul]
      exact mul_le_mul h1_bd ((abs_sub _ _).trans (add_le_add hb2 hb3)) (abs_nonneg _) hB_nn
  rw [← integral_sub hint_sub.1 hint_sub.2]
  have hcongr_sub : ∫ p in Ω,
        ((thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
            (fracPartGrid P (N k) p.1 * gPos (p.1 - gridDx P (N k), p.2) +
              compFracPartGrid P (N k) p.1 * gPos p -
              fracPartGrid P (N k) p.1 * gNeg p -
              compFracPartGrid P (N k) p.1 * gNeg (p.1 + gridDx P (N k), p.2)) -
          (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
            ((fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1) * gPos p -
              (fracPartGrid P (N k) p.1 + compFracPartGrid P (N k) p.1) * gNeg p)) =
      ∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
        (fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
          compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p)) :=
    setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by ring
  rw [hcongr_sub]
  have hth_dom := (integrableOn_thetaPW_add_LP_prod (P := P) (T := T) (LP := LP) (uSeq k)).const_mul
    (2 * δ)
  have hnorm_le : |∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
        (fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
          compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p))| ≤
      ∫ p in Ω, (2 * δ) * (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint_diff.norm hth_dom (measurableSet_Ico.prod measurableSet_Ioo)
      fun p hp ↦ ?_
    have hpK : p ∈ Kbig := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, Ioo_subset_Icc_self hp.2⟩
    have hpmK : (p.1 - gridDx P (N k), p.2) ∈ Kbig :=
      ⟨⟨by linarith [hp.1.1, hdx_le1], by linarith [hp.1.2, hdx]⟩, Ioo_subset_Icc_self hp.2⟩
    have hppK : (p.1 + gridDx P (N k), p.2) ∈ Kbig :=
      ⟨⟨by linarith [hp.1.1, hdx], by linarith [hp.1.2, hdx_le1]⟩, Ioo_subset_Icc_self hp.2⟩
    have h1 : |gPos (p.1 - gridDx P (N k), p.2) - gPos p| < δ := by
      refine huc1 (p.1 - gridDx P (N k), p.2) hpmK p hpK ?_
      change max (dist (p.1 - gridDx P (N k)) p.1) (dist p.2 p.2) < r₁
      exact max_lt (by simpa [Real.dist_eq, abs_of_pos hdx] using hdx_r1) (by simpa using hr₁)
    have h2 : |gNeg (p.1 + gridDx P (N k), p.2) - gNeg p| < δ := by
      refine huc2 (p.1 + gridDx P (N k), p.2) hppK p hpK ?_
      change max (dist (p.1 + gridDx P (N k)) p.1) (dist p.2 p.2) < r₂
      exact max_lt (by simpa [Real.dist_eq, abs_of_pos hdx] using hdx_r2) (by simpa using hr₂)
    have ha_bd := fracPartGrid_mem_Ico P (N k) p.1
    have hb_bd := compFracPartGrid_mem_Ioc P (N k) p.1
    have hfac : |fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
        compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p)| ≤ 2 * δ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ha_bd.1, abs_mul, abs_of_nonneg hb_bd.1.le]
      have h1a : fracPartGrid P (N k) p.1 * |gPos (p.1 - gridDx P (N k), p.2) - gPos p| ≤ 1 * δ :=
        mul_le_mul ha_bd.2.le h1.le (abs_nonneg _) zero_le_one
      have h2b : compFracPartGrid P (N k) p.1 *
          |gNeg (p.1 + gridDx P (N k), p.2) - gNeg p| ≤ 1 * δ :=
        mul_le_mul hb_bd.2 h2.le (abs_nonneg _) zero_le_one
      linarith
    have hth_nn := thetaPW_add_LP_nonneg P T LP (N k) (NT k) (uSeq k) hLP (hu_grad k) p.1 p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hth_nn, mul_comm (2 * δ)]
    exact mul_le_mul_of_nonneg_left hfac hth_nn
  have hdom_val : ∫ p in Ω, (2 * δ) * (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) =
      4 * P * LP * T * δ := by
    have hth := integrableOn_thetaPW_add_LP_prod (P := P) (T := T) (LP := LP) (uSeq k)
    rw [Measure.volume_eq_prod] at hth
    rw [integral_const_mul, Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
      setIntegral_prod (fun z : ℝ × ℝ ↦ thetaPW P T (N k) (NT k) (uSeq k) z.swap.1 z.swap.2 + LP)
        hth.swap]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    have hslice : ∀ t ∈ Ioo 0 T,
        ∫ x in Ico (-P) P, (thetaPW P T (N k) (NT k) (uSeq k) x t + LP) = 2 * P * LP := fun t ht ↦
      integral_thetaPW_add_LP hP hT (hN k) (hNT k) (uSeq k) ht
    rw [setIntegral_congr_fun measurableSet_Ioo hslice, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
    ring
  rw [hdom_val] at hnorm_le
  have hsc_ge : 4 * P * LP * T ≤ scale := le_max_left _ _
  calc |∫ p in Ω, (thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP) *
          (fracPartGrid P (N k) p.1 * (gPos (p.1 - gridDx P (N k), p.2) - gPos p) -
            compFracPartGrid P (N k) p.1 * (gNeg (p.1 + gridDx P (N k), p.2) - gNeg p))|
      ≤ (4 * P * LP * T) * δ := hnorm_le
    _ ≤ scale * δ := mul_le_mul_of_nonneg_right hsc_ge hδ.le
    _ = ε / 2 := by dsimp only [δ]; field_simp [hscale_pos.ne']
    _ < ε := half_lt_self hε

/-- Passage to the limit in the distributional periodic PDE (`\label{1.equPaux}`) from the
compactness package `IsPeriodicLimitRegularity` (`\label{sec.identi}`). -/
theorem isDistributionalPeriodicSolution_of_compactness_h4
    {T P LP C_mod : ℝ} {K u₀ du₀ : ℝ → ℝ} {M : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hT : 0 < T)
    {N NT : ℕ → ℕ} (hMN : ∀ k, M ≤ N k) (hNT : ∀ k, 0 < NT k)
    (hdx_tend : Tendsto (fun k ↦ gridDx P (N k)) atTop (𝓝 0))
    (hdt_tend : Tendsto (fun k ↦ gridDt T (NT k)) atTop (𝓝 0))
    (hcflT : ∀ k, SatisfiesCFLTime T P LP K u₀ (NT k))
    (hcflR : ∀ k, SatisfiesCFLRatio T P LP K u₀ (N k) (NT k))
    (uSeq : ∀ k, Fin (NT k + 1) → ZMod (2 * N k) → ℝ)
    (hu_sol : ∀ k, IsSchemeSolution T P LP K u₀ M (N k) (NT k) (uSeq k))
    (hu_linf : ∀ k n i, |uSeq k n i| ≤ linftyAlpha P LP T K u₀)
    {α dxBound dtBound : ℝ} {uLim uxLim utLim : ℝ × ℝ → ℝ}
    (hreg : IsPeriodicLimitRegularity P LP T α dxBound dtBound C_mod u₀ uLim uxLim utLim)
    (hC_nn : 0 ≤ C_mod)
    (hu_unif : TendstoUniformly
      (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N k) (NT k) (uSeq k) p.1 p.2) uLim atTop)
    (hu_mod : ∀ k x₁ x₂ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |q1Ext P T (N k) (NT k) (uSeq k) x₂ t₂ - q1Ext P T (N k) (NT k) (uSeq k) x₁ t₁| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|))
    (hut_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDt P T (N k) (NT k) (uSeq k) p.1 p.2 * ψ p)
        atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, utLim p * ψ p))) :
    IsDistributionalPeriodicSolution P LP T M K u₀ uLim uxLim := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : ∀ k, 0 < N k := fun k ↦ lt_of_lt_of_le hM (hMN k)
  have hLP := h4.LP_nonneg
  have hu_step : ∀ k, ∀ n : Fin (NT k),
      schemeStepEq T P LP K M (N k) (NT k) (uSeq k n.castSucc) (uSeq k n.succ) :=
    fun k ↦ ((isSchemeSolution_iff T P LP K u₀ M (N k) (NT k) (uSeq k)).1 (hu_sol k)).2
  have hu_grad : ∀ k n i, 0 ≤ discreteGrad P (N k) (uSeq k n) i + LP := fun k ↦
    (schemeSolution_properties_of_linfty hK h3 h4 (hMN k) hT (hNT k) (hcflT k) (hcflR k)
      (hu_sol k) (hu_linf k)).1
  have hu_int : IntegrableOn uLim (Ico (-P) P ×ˢ Ioo 0 T) volume :=
    (hreg.cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
  let Cdx : ℝ := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  let L1dx : ℝ := 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)
  let Ax : ℝ := L1dx + 2 * P * LP + Cdx
  have hAx_nn : 0 ≤ Ax := by
    have hCdx_nn : 0 ≤ Cdx := add_nonneg
      (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)
      (mul_nonneg (discreteEntropyZeta_nonneg hT.le hLP K) (periodicTV_nonneg P u₀))
    have hL1 : 0 ≤ L1dx := mul_nonneg (mul_nonneg zero_le_two (periodicTV_nonneg P u₀))
      (Real.exp_pos _).le
    have hPLP : 0 ≤ 2 * P * LP := mul_nonneg (mul_nonneg zero_le_two hP.le) hLP
    exact add_nonneg (add_nonneg hL1 hPLP) hCdx_nn
  let Ω := Ico (-P) P ×ˢ Ioo 0 T
  let θm : ℕ → ℝ × ℝ → ℝ := fun k p ↦ thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP
  have hθm_meas : ∀ k, AEStronglyMeasurable (θm k) (volume.restrict Ω) := fun k ↦
    ((measurable_thetaPW P T (N k) (NT k) (uSeq k)).add_const LP).aestronglyMeasurable
  have hθm_slice : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θm k (x, t)) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |θm k (x, t)|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |θm k (x, t)|) +
        (∫ x in Ico (-P) P, entropyF |θm k (x, t)|) ≤ Ax := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hn_lt, _⟩ := time_idx_of_Ioo hT (hNT k) ht
    have hdt := gridDt_pos hT (hNT k)
    set n := min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋)
    have hsn_mem : (n : ℝ) * gridDt T (NT k) ∈ Icc 0 T := by
      have hmul : (NT k : ℝ) * gridDt T (NT k) = T := by
        rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr (hNT k).ne']
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hdt.le,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn_lt.le : (n : ℝ) ≤ NT k)
          hdt.le).trans_eq hmul⟩
    have heq_pt : ∀ x, θm k (x, t) =
        q1ExtDx P T (N k) (NT k) (uSeq k) x ((n : ℝ) * gridDt T (NT k)) + LP := fun x ↦ by
      dsimp only [θm]
      rw [thetaPW_eq_q1ExtDx_gridTime hP hT (hN k) (hNT k) (uSeq k) x ht]
    simp_rw [heq_pt]
    exact (q1Ext_abs_add_entropyF_bounds_of_h4 hK h3 h4 (hMN k) hT (hNT k) (hcflT k) (hcflR k)
      (hu_sol k) (hu_linf k) hsn_mem).1
  obtain ⟨ψ, wx₀, hψ, hwx₀_meas, hwx₀_slice, hwx₀_test⟩ :=
    exists_subseq_weak_l1_compactness measurableSet_Ico hT hAx_nn hθm_meas hθm_slice
  let θLim : ℝ × ℝ → ℝ := fun p ↦ wx₀ (wrapPeriodic P p.1, p.2) - LP
  have hθ_eq_on : ∀ p ∈ Ω, θLim p = wx₀ p - LP := fun p hp ↦ by
    dsimp only [θLim]; rw [wrapPeriodic_eq_self hP hp.1]
  have hθ_int : IntegrableOn θLim Ω volume := by
    have hwx₀_int : IntegrableOn wx₀ Ω volume := by
      let μI := volume.restrict (Ico (-P) P)
      let μT := volume.restrict (Ioo 0 T)
      have hμΩ : volume.restrict Ω = μI.prod μT :=
        (Measure.prod_restrict (Ico (-P) P) (Ioo 0 T)).symm
      have hmeas_prod : AEMeasurable (fun p ↦ ‖wx₀ p‖ₑ) (μI.prod μT) := by
        rw [← hμΩ]; exact hwx₀_meas.eNorm
      have hlint : ∫⁻ p, ‖wx₀ p‖ₑ ∂(volume.restrict Ω) ≤ ENNReal.ofReal T * ENNReal.ofReal Ax := by
        rw [hμΩ, lintegral_prod_symm _ hmeas_prod]
        have hslice_e : ∀ᵐ t ∂μT, ∫⁻ x, ‖wx₀ (x, t)‖ₑ ∂μI ≤ ENNReal.ofReal Ax := by
          filter_upwards [hwx₀_slice] with t ⟨hint, _, hsum⟩
          have hle : ∫ x, |wx₀ (x, t)| ∂μI ≤ Ax :=
            (le_add_of_nonneg_right
              (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)).trans hsum
          have h1 : ∫⁻ x, ‖wx₀ (x, t)‖ₑ ∂μI = ENNReal.ofReal (∫ x, |wx₀ (x, t)| ∂μI) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint.abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)]
            exact lintegral_congr fun x ↦ by simp [Real.eNorm_eq_ofReal_abs]
          rw [h1]
          exact ENNReal.ofReal_le_ofReal hle
        calc ∫⁻ t, ∫⁻ x, ‖wx₀ (x, t)‖ₑ ∂μI ∂μT
            ≤ ∫⁻ _ : ℝ, ENNReal.ofReal Ax ∂μT := lintegral_mono_ae hslice_e
          _ = ENNReal.ofReal T * ENNReal.ofReal Ax := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                mul_comm]
      exact ⟨hwx₀_meas, hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)⟩
    exact (hwx₀_int.sub (integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).congr_fun
      (fun p hp ↦ (hθ_eq_on p hp).symm) (measurableSet_Ico.prod measurableSet_Ioo)
  have hθ_loc : LocallyIntegrableOn θLim (Ioo (-P) P ×ˢ Ioo 0 T) volume :=
    (hθ_int.mono_set (prod_mono Ioo_subset_Ico_self Subset.rfl)).locallyIntegrableOn
  have hθ_test : ∀ g : ℝ × ℝ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun k ↦ ∫ p in Ω,
          thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 * g p)
        atTop (𝓝 (∫ p in Ω, θLim p * g p)) := fun g hg_cont hg_supp ↦ by
    have h1 := hwx₀_test g hg_cont hg_supp
    have hLP_int : IntegrableOn (fun p : ℝ × ℝ ↦ LP * g p) Ω volume :=
      ((continuous_const.mul hg_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-P) P ×ˢ Icc 0 T))).mono_set
        (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
    obtain ⟨Bg, hBg⟩ := hg_supp.exists_bound_of_continuous hg_cont
    have hint_wx_g : IntegrableOn (fun p ↦ wx₀ p * g p) Ω volume := by
      have hwx₀_int : IntegrableOn wx₀ Ω volume := by
        refine (hθ_int.add (integrableOn_const (C := LP) ?_)).congr_fun ?_
          (measurableSet_Ico.prod measurableSet_Ioo)
        · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        · intro p hp; rw [Pi.add_apply, hθ_eq_on p hp]; ring
      refine (hwx₀_int.norm.mul_const (max Bg 0)).mono'
        (hwx₀_meas.mul hg_cont.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hBg p).trans (le_max_left _ _)) (abs_nonneg _)
    have hint_seq : ∀ k, IntegrableOn
        (fun p ↦ thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 * g p) Ω volume :=
      fun k ↦ by
        refine ((integrableOn_thetaPW_prod (P := P) (T := T) (N := N (ψ k)) (NT := NT (ψ k))
          (uSeq (ψ k))).norm.mul_const (max Bg 0)).mono'
          (((measurable_thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k))).mul
            hg_cont.measurable).aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hBg p).trans (le_max_left _ _)) (abs_nonneg _)
    have h2 := h1.sub_const (∫ p in Ω, LP * g p)
    have hrhs : (∫ p in Ω, wx₀ p * g p) - ∫ p in Ω, LP * g p = ∫ p in Ω, θLim p * g p := by
      rw [← integral_sub hint_wx_g hLP_int]
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ by
        rw [hθ_eq_on p hp]; ring
    rw [hrhs] at h2
    refine h2.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, θm]
    have hadd_int : IntegrableOn
        (fun p ↦ (thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 + LP) * g p) Ω volume :=
      ((hint_seq k).add hLP_int).congr_fun (fun p _ ↦ by simp only [Pi.add_apply]; ring)
        (measurableSet_Ico.prod measurableSet_Ioo)
    rw [← integral_sub hadd_int hLP_int]
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by ring
  have hux_loc : LocallyIntegrableOn uxLim (Ioo (-P) P ×ˢ Ioo 0 T) volume :=
    (hreg.ux_int.mono_set (prod_mono Ioo_subset_Ico_self Subset.rfl)).locallyIntegrableOn
  have hu_unif_ψ : TendstoUniformly
      (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2) uLim atTop := by
    rw [Metric.tendstoUniformly_iff] at hu_unif ⊢
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hu_unif ε hε)
    exact eventually_atTop.2 ⟨K₀, fun k hk p ↦ hK₀ (ψ k) (hk.trans (hψ.id_le k)) p⟩
  have hθ_eq_ux : ∀ᵐ p ∂(volume.restrict Ω), θLim p = uxLim p :=
    thetaPW_weak_limit_eq_uxLim hP hT (fun k ↦ hN (ψ k)) (fun k ↦ hNT (ψ k))
      (hdt_tend.comp hψ.tendsto_atTop) (fun k ↦ uSeq (ψ k)) hu_unif_ψ
      (fun k ↦ hu_mod (ψ k)) hC_nn hux_loc hreg.weakDeriv_x hθ_loc hθ_test
  refine
    { init := hreg.init
      u_per := hreg.per
      ux_per := hreg.ux_per
      u_int := hu_int
      ux_int := hreg.ux_int
      weakDeriv_x := hreg.weakDeriv_x
      pde := fun φ hφ hφ_per hφ_supp ↦ ?_ }
  obtain ⟨hφc_cont, hφc_supp, hφc_eq⟩ := periodic_test_cutoff_eq (P := P) (T := T)
    hφ.continuous hφ_supp
  have hA1 : Tendsto (fun k ↦ ∫ p in Ω,
      q1ExtDt P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 * φ p) atTop
      (𝓝 (∫ p in Ω, utLim p * φ p)) := by
    have h1 := (hut_test _ hφc_cont hφc_supp).comp hψ.tendsto_atTop
    rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
      congrArg (utLim p * ·) (hφc_eq p hp)] at h1
    refine h1.congr' (Eventually.of_forall fun k ↦ ?_)
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
      congrArg (_ * ·) (hφc_eq p hp)
  have hA2 : Tendsto (fun k ↦ ∫ p in Ω,
      schemeRemainder P T LP K M (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) uLim p.1 p.2 * φ p) atTop
      (𝓝 0) :=
    tendsto_integral_schemeRemainder_mul hP hT hLP hK hM (fun k ↦ hN (ψ k)) (fun k ↦ hNT (ψ k))
      (hdx_tend.comp hψ.tendsto_atTop) (hdt_tend.comp hψ.tendsto_atTop) (fun k ↦ uSeq (ψ k))
      (fun k ↦ hu_linf (ψ k)) (fun k ↦ hu_grad (ψ k)) hreg.cont hreg.per (fun k ↦ hu_mod (ψ k))
      hC_nn hu_unif_ψ hφ.continuous
  have hA_lim : Tendsto (fun k ↦ ∫ p in Ω,
      (q1ExtDt P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 -
        schemeRemainder P T LP K M (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) uLim p.1 p.2) * φ p)
      atTop (𝓝 (∫ p in Ω, utLim p * φ p)) := by
    have hsub := hA1.sub hA2
    rw [sub_zero] at hsub
    refine hsub.congr' (Eventually.of_forall fun k ↦ ?_)
    have h1 := integrableOn_q1ExtDt_prod P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k))
      (s := Ico (-P) P) (t := Ioo 0 T) (by simp) (by simp)
    obtain ⟨Bφ, hBφ⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-P) P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    have h1φ : IntegrableOn
        (fun p ↦ q1ExtDt P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 * φ p) Ω volume := by
      refine (h1.norm.mul_const (max Bφ 0)).mono'
        (((measurable_q1ExtDt P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k))).mul
          hφ.continuous.measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have h2 := ((Real.norm_eq_abs _).symm.trans_le
        (hBφ p (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp))).trans (le_max_left Bφ 0)
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h2φ := integrableOn_schemeRemainder_mul (P := P) (T := T) (LP := LP) K M
      (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) hreg.cont hφ.continuous
    rw [← integral_sub h1φ h2φ]
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by ring
  let gVel : ℝ × ℝ → ℝ := fun p ↦ velCont P K M uLim p.1 p.2 * φ p
  have hgVel_cont : Continuous gVel := (continuous_velCont hP K M hreg.cont).mul hφ.continuous
  have hgVel_supp : ∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → gVel (x, t) = 0 := by
    rcases hφ_supp with ⟨δ, hδ0, hδT, hφ0⟩
    exact ⟨δ, hδ0, hδT, fun x t ht ↦ by dsimp only [gVel]; rw [hφ0 x t ht, mul_zero]⟩
  obtain ⟨hgVc_cont, hgVc_supp, hgVc_eq⟩ := periodic_test_cutoff_eq (P := P) (T := T)
    hgVel_cont hgVel_supp
  have hB1 : Tendsto (fun k ↦ ∫ p in Ω,
      thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 * gVel p) atTop
      (𝓝 (∫ p in Ω, θLim p * gVel p)) := by
    have h1 := hθ_test _ hgVc_cont hgVc_supp
    rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
      congrArg (θLim p * ·) (hgVc_eq p hp)] at h1
    refine h1.congr' (Eventually.of_forall fun k ↦ ?_)
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
      congrArg (_ * ·) (hgVc_eq p hp)
  have hB_lim : Tendsto (fun k ↦ ∫ p in Ω,
      velCont P K M uLim p.1 p.2 *
        (thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 + LP) * φ p) atTop
      (𝓝 (∫ p in Ω, velCont P K M uLim p.1 p.2 * (uxLim p + LP) * φ p)) := by
    have hB_LP := hB1.add_const (∫ p in Ω, LP * gVel p)
    have hrhs_B : (∫ p in Ω, θLim p * gVel p) + ∫ p in Ω, LP * gVel p =
        ∫ p in Ω, velCont P K M uLim p.1 p.2 * (uxLim p + LP) * φ p := by
      have hLP_int : IntegrableOn (fun p : ℝ × ℝ ↦ LP * gVel p) Ω volume :=
        ((continuous_const.mul hgVel_cont).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-P) P ×ˢ Icc 0 T))).mono_set
          (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
      obtain ⟨Bg, hBg⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (-P) P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hgVel_cont.continuousOn
      have hθg_int : IntegrableOn (fun p ↦ θLim p * gVel p) Ω volume := by
        refine (hθ_int.norm.mul_const (max Bg 0)).mono'
          (hθ_int.aestronglyMeasurable.mul hgVel_cont.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have h2 := ((Real.norm_eq_abs _).symm.trans_le
          (hBg p (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp))).trans
          (le_max_left Bg 0)
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      rw [← integral_add hθg_int hLP_int]
      refine integral_congr_ae ?_
      filter_upwards [hθ_eq_ux] with p hp
      dsimp only [Pi.add_apply, gVel]; rw [hp]; ring
    rw [hrhs_B] at hB_LP
    refine hB_LP.congr' (Eventually.of_forall fun k ↦ ?_)
    have hLP_int : IntegrableOn (fun p : ℝ × ℝ ↦ LP * gVel p) Ω volume :=
      ((continuous_const.mul hgVel_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-P) P ×ˢ Icc 0 T))).mono_set
        (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
    obtain ⟨Bg, hBg⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-P) P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hgVel_cont.continuousOn
    have hthg_int : IntegrableOn (fun p ↦
        thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k)) p.1 p.2 * gVel p) Ω volume := by
      refine ((integrableOn_thetaPW_prod (P := P) (T := T) (N := N (ψ k)) (NT := NT (ψ k))
        (uSeq (ψ k))).norm.mul_const (max Bg 0)).mono'
        (((measurable_thetaPW P T (N (ψ k)) (NT (ψ k)) (uSeq (ψ k))).mul
          hgVel_cont.measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have h2 := ((Real.norm_eq_abs _).symm.trans_le
        (hBg p (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp))).trans (le_max_left Bg 0)
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    rw [← integral_add hthg_int hLP_int]
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ ?_
    dsimp only [Pi.add_apply, gVel]; ring
  have hAB_diff := tendsto_integral_scheme_AB_sub_zero hP hT hLP K M (fun k ↦ hN (ψ k))
    (fun k ↦ hNT (ψ k)) (hdx_tend.comp hψ.tendsto_atTop) (fun k ↦ uSeq (ψ k))
    (fun k ↦ hu_step (ψ k)) (fun k ↦ hu_grad (ψ k)) hreg.cont hφ.continuous hφ_per
  have heq_rhs : ∫ p in Ω, utLim p * φ p =
      ∫ p in Ω, velCont P K M uLim p.1 p.2 * (uxLim p + LP) * φ p :=
    tendsto_nhds_unique hA_lim
      (by have h := hB_lim.add hAB_diff; rw [add_zero] at h
          exact h.congr fun k ↦ by ring)
  have hwd := hreg.weakDeriv_t φ hφ hφ_per hφ_supp
  change - ∫ p in Ω, uLim p * deriv (fun t ↦ φ (p.1, t)) p.2 = _
  rw [hwd, neg_neg]
  simp_rw [← velCont_def]
  exact heq_rhs

/-- **Theorem 2 (`\label{convergence in periodic}`)** for general `(H4)` periodic initial data:
from any refining mesh sequence satisfying `(delta t)` and `(delta t over delta x)`, extracts a
convergent subsequence to a distributional solution `uLim` of `\label{1.equPaux}` with full
`L^∞`, `L log L`, and `logModulus` regularity. -/
theorem convergence_in_periodic_of_h4
    {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hT : 0 < T)
    {N NT : ℕ → ℕ} (hMN : ∀ m, M ≤ N m) (hNT : ∀ m, 0 < NT m)
    (hdx_tend : Tendsto (fun m ↦ gridDx P (N m)) atTop (𝓝 0))
    (hdt_tend : Tendsto (fun m ↦ gridDt T (NT m)) atTop (𝓝 0))
    (hcflT : ∀ m, SatisfiesCFLTime T P LP K u₀ (NT m))
    (hcflR : ∀ m, SatisfiesCFLRatio T P LP K u₀ (N m) (NT m))
    (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    (hu_sol : ∀ m, IsSchemeSolution T P LP K u₀ M (N m) (NT m) (uSeq m))
    (hu_linf : ∀ m n i, |uSeq m n i| ≤ linftyAlpha P LP T K u₀) :
    ∃ (φ : ℕ → ℕ) (uLim uxLim utLim : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      IsPeriodicLimitRegularity P LP T (linftyAlpha P LP T K u₀)
        (h4GEBoundDx P LP T K u₀ du₀) (h4GEBoundDt P LP T K u₀ du₀)
        (h4GEBoundC P LP T K u₀ du₀) u₀ uLim uxLim utLim ∧
      IsDistributionalPeriodicSolution P LP T M K u₀ uLim uxLim ∧
      TendstoUniformly
        (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2)
        uLim atTop ∧
      (∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxLim p * ψ p)) ∧
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, utLim p * ψ p))) := by
  obtain ⟨φ, uLim, uxLim, utLim, hφ, hreg, hu_unif, hweak⟩ :=
    prop_compactness_of_h4 hK h3 h4 hT hMN hNT hdx_tend hcflT hcflR uSeq hu_sol hu_linf
  have hpde := isDistributionalPeriodicSolution_of_compactness_h4 hK h3 h4 hT
    (fun k ↦ hMN (φ k)) (fun k ↦ hNT (φ k)) (hdx_tend.comp hφ.tendsto_atTop)
    (hdt_tend.comp hφ.tendsto_atTop) (fun k ↦ hcflT (φ k)) (fun k ↦ hcflR (φ k))
    (fun k ↦ uSeq (φ k)) (fun k ↦ hu_sol (φ k)) (fun k ↦ hu_linf (φ k)) hreg
    (h4GEBoundC_pos P LP T K u₀ du₀).le hu_unif
    (fun k x₁ x₂ t₁ t₂ ht₁ ht₂ ↦ q1Ext_modulus_signed_of_h4 hK h3 h4 (hMN (φ k)) hT
      (hNT (φ k)) (hcflT (φ k)) (hcflR (φ k)) (hu_sol (φ k)) (hu_linf (φ k)) ht₁ ht₂)
    (fun ψ hψc hψs ↦ (hweak ψ hψc hψs).2)
  exact ⟨φ, uLim, uxLim, utLim, hφ, hreg, hpde, hu_unif, hweak⟩

/-- Explicit refining mesh sequence `(N m, NT m)` satisfying `M ≤ N m`, `0 < NT m`,
`gridDx P (N m) → 0`, `gridDt T (NT m) → 0`, `SatisfiesCFLTime`, and `SatisfiesCFLRatio`,
without assuming positivity of `LP` or `‖K‖_{L¹}` (`main.tex` lines 498–506). -/
theorem exists_refining_mesh_seq {T P LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    (K u₀ : ℝ → ℝ) {M : ℕ} (hM : 0 < M) (_hLP : 0 ≤ LP) :
    ∃ (N NT : ℕ → ℕ),
      (∀ m, M ≤ N m) ∧
      (∀ m, 0 < NT m) ∧
      Tendsto (fun m ↦ gridDx P (N m)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ gridDt T (NT m)) atTop (𝓝 0) ∧
      (∀ m, SatisfiesCFLTime T P LP K u₀ (NT m)) ∧
      (∀ m, SatisfiesCFLRatio T P LP K u₀ (N m) (NT m)) := by
  let α : ℝ := linftyAlpha P LP T K u₀
  have hα : 0 ≤ α := linftyAlpha_nonneg P LP T K u₀
  have hK : 0 ≤ l1NormReal K := l1NormReal_nonneg K
  let N : ℕ → ℕ := fun m ↦ M + m + 1
  let R : ℕ → ℝ := fun m ↦ max (10 * LP * l1NormReal K * T * (α + 1))
    (max (10 * l1NormReal K * T * ((N m : ℝ) / P) * (α + 1))
      (30 * α * l1NormReal K * T * ((N m : ℝ) / P)))
  let NT : ℕ → ℕ := fun m ↦ m + 1 + Nat.ceil (R m)
  refine ⟨N, NT, fun m ↦ by dsimp [N]; omega, fun m ↦ by dsimp [NT]; omega, ?_, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun m : ℕ ↦ P / ((m : ℝ) + (M + 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (((m : ℝ) + (M + 1 : ℕ))⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul P
    refine hlim.congr fun m ↦ ?_
    rw [gridDx_def]; dsimp [N]; push_cast; ring_nf
  · have hle : ∀ m : ℕ, ‖gridDt T (NT m)‖ ≤ T / ((m : ℝ) + 1) := fun m ↦ by
      have hm_le : (m : ℝ) + 1 ≤ (NT m : ℝ) := by
        dsimp [NT]; exact_mod_cast Nat.le_add_right (m + 1) _
      rw [Real.norm_eq_abs, abs_of_nonneg (gridDt_nonneg hT.le _), gridDt_def]
      exact div_le_div_of_nonneg_left hT.le (by positivity) hm_le
    have hlim : Tendsto (fun m : ℕ ↦ T / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul T
    exact squeeze_zero_norm hle hlim
  · intro m
    have hNT_pos : (0 : ℝ) < NT m := by dsimp [NT]; positivity
    have hceil : R m < NT m := by
      have h1 : R m ≤ Nat.ceil (R m) := Nat.le_ceil (R m)
      have h2 : (Nat.ceil (R m) : ℝ) < (NT m : ℝ) := by dsimp [NT]; push_cast; linarith
      exact h1.trans_lt h2
    have hr1 : 10 * LP * l1NormReal K * T * (α + 1) < NT m :=
      (le_max_left _ _).trans_lt hceil
    rw [satisfiesCFLTime_iff, gridDt_def]
    calc 10 * LP * l1NormReal K * (T / NT m) * (α + 1)
        = (10 * LP * l1NormReal K * T * (α + 1)) / NT m := by ring
      _ < (NT m : ℝ) / NT m := div_lt_div_of_pos_right hr1 hNT_pos
      _ = 1 := div_self hNT_pos.ne'
  · intro m
    have hNT_pos : (0 : ℝ) < NT m := by dsimp [NT]; positivity
    have hN_pos : (0 : ℝ) < N m := by dsimp [N]; positivity
    have hceil : R m < NT m := by
      have h1 : R m ≤ Nat.ceil (R m) := Nat.le_ceil (R m)
      have h2 : (Nat.ceil (R m) : ℝ) < (NT m : ℝ) := by dsimp [NT]; push_cast; linarith
      exact h1.trans_lt h2
    have hr2 : 10 * l1NormReal K * T * ((N m : ℝ) / P) * (α + 1) < NT m :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hceil
    have hr3 : 30 * α * l1NormReal K * T * ((N m : ℝ) / P) < NT m :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hceil
    rw [satisfiesCFLRatio_iff, gridDt_def, gridDx_def]
    refine ⟨?_, ?_⟩
    · calc 10 * l1NormReal K * (T / NT m / (P / N m)) * (α + 1)
          = (10 * l1NormReal K * T * ((N m : ℝ) / P) * (α + 1)) / NT m := by
              field_simp [hP.ne', hNT_pos.ne', hN_pos.ne']
        _ < (NT m : ℝ) / NT m := div_lt_div_of_pos_right hr2 hNT_pos
        _ = 1 := div_self hNT_pos.ne'
    · calc 30 * α * l1NormReal K * (T / NT m / (P / N m))
          = (30 * α * l1NormReal K * T * ((N m : ℝ) / P)) / NT m := by
              field_simp [hP.ne', hNT_pos.ne', hN_pos.ne']
        _ < (NT m : ℝ) / NT m := div_lt_div_of_pos_right hr3 hNT_pos
        _ = 1 := div_self hNT_pos.ne'

/-- **Theorem 2 (`\label{convergence in periodic}`, `\label{rem.constansMP}`)**:
`(P ≥ 1, M)`-uniform convergence of the scheme for `(H1)` full-space initial data `v₀` lifted to
`periodicInitialData v₀ P`, yielding `IsDistributionalPeriodicSolution` and
`IsPeriodicLimitRegularity` with constants `unifAlpha` and `unifGEBoundC` independent of
`P ≥ 1` and `M`. -/
theorem convergence_in_periodic
    {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hT : 0 < T)
    {N NT : ℕ → ℕ} (hMN : ∀ m, M ≤ N m) (hNT : ∀ m, 0 < NT m)
    (hdx_tend : Tendsto (fun m ↦ gridDx P (N m)) atTop (𝓝 0))
    (hdt_tend : Tendsto (fun m ↦ gridDt T (NT m)) atTop (𝓝 0))
    (hcflT : ∀ m, SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) (NT m))
    (hcflR : ∀ m, SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P)
      (N m) (NT m))
    (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    (hu_sol : ∀ m, IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P)
      M (N m) (NT m) (uSeq m))
    (hu_linf : ∀ m n i,
      |uSeq m n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P)) :
    ∃ (φ : ℕ → ℕ) (uLim uxLim utLim : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      IsPeriodicLimitRegularity P (periodicSlopeLP v₀ P) T (unifAlpha T K v₀)
        (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀) (unifGEBoundC T K v₀ dv₀)
        (periodicInitialData v₀ P) uLim uxLim utLim ∧
      IsDistributionalPeriodicSolution P (periodicSlopeLP v₀ P) T M K
        (periodicInitialData v₀ P) uLim uxLim ∧
      TendstoUniformly
        (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2)
        uLim atTop ∧
      (∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxLim p * ψ p)) ∧
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, utLim p * ψ p))) := by
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨φ, uLim, uxLim, utLim, hφ, hreg, hpde, hunif, hweak⟩ :=
    convergence_in_periodic_of_h4 hK h3 h4 hT hMN hNT hdx_tend hdt_tend hcflT hcflR uSeq hu_sol
      hu_linf
  refine ⟨φ, uLim, uxLim, utLim, hφ, hreg.mono
    ((linftyAlpha_periodicInitialData_le hv hP hT K).2.trans_eq (unifAlpha_def T K v₀).symm)
    (h4GEBoundDx_le_unifGEBoundDx (K := K) hv hP hT)
    (h4GEBoundDt_le_unifGEBoundDt (K := K) hv hP hT)
    (h4GEBoundC_le_unifGEBoundC (K := K) hv hP hT), hpde, hunif, hweak⟩

/-- Existence of a distributional solution `uLim` to `\label{1.equPaux}` satisfying
`IsPeriodicLimitRegularity` with `(P ≥ 1, M)`-uniform constants `unifAlpha` and
`unifGEBoundC`, constructed via Theorem 1 and Theorem 2 (`main.tex` lines 407, 1445). -/
theorem exists_distributional_periodic_solution
    {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hT : 0 < T) :
    ∃ uLim uxLim utLim : ℝ × ℝ → ℝ,
      IsPeriodicLimitRegularity P (periodicSlopeLP v₀ P) T (unifAlpha T K v₀)
        (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀) (unifGEBoundC T K v₀ dv₀)
        (periodicInitialData v₀ P) uLim uxLim utLim ∧
      IsDistributionalPeriodicSolution P (periodicSlopeLP v₀ P) T M K
        (periodicInitialData v₀ P) uLim uxLim := by
  obtain ⟨hP0, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨N, NT, hMN, hNT, hdx_tend, hdt_tend, hcflT, hcflR⟩ :=
    exists_refining_mesh_seq hP0 hT K (periodicInitialData v₀ P) hM h4.LP_nonneg
  let uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ := fun m ↦
    Classical.choose (thm_scheme hK h3 h4 (hMN m) hT (hNT m) (hcflT m) (hcflR m))
  have hu_spec : ∀ m, IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P)
      M (N m) (NT m) (uSeq m) ∧
      (∀ n i, |uSeq m n i| ≤
        linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P)) := fun m ↦ by
    have hs := (Classical.choose_spec
      (thm_scheme hK h3 h4 (hMN m) hT (hNT m) (hcflT m) (hcflR m))).1
    exact ⟨hs.1, hs.2.1⟩
  obtain ⟨_, uLim, uxLim, utLim, _, hreg, hpde, _, _⟩ :=
    convergence_in_periodic hv hK h3 hP hT hMN hNT hdx_tend hdt_tend hcflT hcflR uSeq
      (fun m ↦ (hu_spec m).1) (fun m ↦ (hu_spec m).2)
  exact ⟨uLim, uxLim, utLim, hreg, hpde⟩

end Papers.arxiv_2501_18428
