module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2508_03455.CompositionEstimates
public import Papers.arxiv_2508_03455.Defs
import Papers.arxiv_2508_03455.PeriodicSobolev
import Papers.arxiv_2508_03455.BellPolynomials
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Perturbation Estimates for Approximate Characteristic Composition in $H^s(\mathbb{T})$

This module establishes Lemma A.4: unconditional $H^s(\mathbb{T})$ closure and
Lipschitz perturbation estimates in $\|\cdot\|_{s,2,*}$ and weighted
$\|\cdot\|_{s,2,\Delta}$ for the difference
$v \circ X_{\Delta t}^1[f \circ w_1] - v \circ X_{\Delta t}^1[f \circ w_2]$ when
$v \in W^{s+1,\infty}(\mathbb{T})$, $f \in W^{s+1,\infty}(\mathbb{R})$, and
$w_1, w_2 \in H^s(\mathbb{T})$ with $s \ge 2$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.MemPeriodicHs.comp_approxChar_of_memPeriodicWInfty`,
  `MemPeriodicHs.comp_approxChar_add_of_memPeriodicWInfty`: unconditional $H^s(\mathbb{T})$
  closure for $v \circ X_{\Delta t}^1[f \circ w]$ when $v \in W^{s+1,\infty}(\mathbb{T})$.
* `Papers.arxiv_2508_03455.charDiffBoundPoly`, `hsStarNorm_comp_approxChar_sub_le`,
  `charDiffWeightedPoly`, `hsWeightedNorm_comp_approxChar_sub_le`: polynomial Lipschitz constants
  and perturbation estimates.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Appendix A.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

/-! ### 1. Helpers, affine lift identification, and derivative norm bound -/

private theorem ae_unitAddCircle_of_ae_Ioc_p {P : UnitAddCircle → Prop}
    (h : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Ioc 0 (0 + 1)), P (t : UnitAddCircle)) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), P x := by
  filter_upwards [((measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc 1)).quasiMeasurePreserving.ae h] with x hx
  simpa [AddCircle.coe_equivIoc] using hx

private theorem contDiff_iteratedDeriv_nat_p {j m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + j : ℕ) f) : ContDiff ℝ m (iteratedDeriv j f) := by
  have hc (i : ℕ) : iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
    ext x; simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [contDiff_nat_iff_iteratedDeriv] at hf ⊢
  exact ⟨fun i _ ↦ hc i ▸ hf.1 (i + j) (by omega), fun i _ ↦ hc i ▸ hf.2 (i + j) (by omega)⟩

private theorem memLp_mul_of_memLp_top_p {p : ℝ≥0∞} (hp : 0 < p) {u v : UnitAddCircle → ℝ}
    (hu : MemLp u ∞ (volume : Measure UnitAddCircle))
    (hv : MemLp v p (volume : Measure UnitAddCircle)) :
    MemLp (fun x ↦ u x * v x) p (volume : Measure UnitAddCircle) :=
  memLp_iff.mpr ((eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (μ := (volume : Measure _))
    (φ := u) (f := v) p hp).trans_lt (ENNReal.mul_lt_top (memLp_iff.mp hu) (memLp_iff.mp hv)))

private theorem memLp_finset_sum_p {ι : Type*} {p : ℝ≥0∞} (_hp : 1 ≤ p) (s : Finset ι)
    {f : ι → UnitAddCircle → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p (volume : Measure UnitAddCircle)) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p (volume : Measure UnitAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x by
        ext x; exact Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_approxCharLift_p {s : ℕ} (hs : 1 ≤ s) {dt : ℝ} {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w) :
    ContDiff ℝ (s - 1 : ℕ) (approxCharLift dt (f ∘ w)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact (show approxCharLift dt (f ∘ w) = fun x ↦ x - (f ∘ periodicLift w) x * dt by
    ext x; simp [approxCharLift_apply, periodicLift_apply]) ▸ contDiff_id.sub (((memWInftyR_succ_iff
    m f |>.mp hf).1.comp (contDiff_periodicLift_of_memPeriodicHs hs hw)).mul contDiff_const)

private theorem continuous_bellPoly_char_p {s k : ℕ} (hk : 2 ≤ k) (hks : k ≤ s) (dt : ℝ)
    {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) : Continuous (fun x ↦ bellPoly s k
      (fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)) := by
  rw [show (fun x ↦ bellPoly s k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) -
        dt * periodicIteratedDeriv j u x)) = fun x ↦ ∑ α ∈ bellIndices s k, bellCoeff s α *
      ∏ j : Fin s, ((if j.1 + 1 = 1 then (1 : ℝ) else 0) -
        dt * periodicIteratedDeriv (j.1 + 1) u x) ^ α j by ext x; simp [bellPoly_def]]
  refine continuous_finsetSum (bellIndices s k) fun α hα ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ ?_)
  rcases eq_or_ne (α j) 0 with h0 | hne; · simp only [h0, pow_zero]; exact continuous_const
  · have : j.1 + 1 ≤ s - k + 1 := by
      by_contra hgt; push Not at hgt; exact hne (apply_eq_zero_of_mem_bellIndices_of_lt hα hgt)
    exact (continuous_const.sub (continuous_const.mul
      (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : j.1 + 1 < s) hu))).pow _

private theorem iteratedDeriv_approxCharLift_of_le_p {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {dt : ℝ} {u : UnitAddCircle → ℝ} (hu : ContDiff ℝ m (periodicLift u)) (r : ℝ) :
    iteratedDeriv j (approxCharLift dt u) r =
      (if j = 1 then (1 : ℝ) else 0) - dt * iteratedDeriv j (periodicLift u) r := by
  have hid : iteratedDeriv j (fun t : ℝ ↦ t ^ 1) r = if j = 1 then 1 else 0 := by
    rw [iteratedDeriv_pow]; rcases eq_or_lt_of_le hj1 with rfl | hgt
    · simp
    · simp [show j ≠ 1 by omega, Nat.descFactorial_of_lt hgt]
  have hpow : ContDiffAt ℝ j (fun t : ℝ ↦ t ^ 1) r := (contDiff_id.pow 1).contDiffAt
  rw [show approxCharLift dt u = (fun t : ℝ ↦ t ^ 1) - fun t : ℝ ↦ dt * periodicLift u t by
      ext t; simp [approxCharLift_apply, periodicLift_apply, mul_comm],
    iteratedDeriv_sub hpow ((contDiff_const.mul (hu.of_le (by exact_mod_cast hjm))).contDiffAt),
    hid, iteratedDeriv_const_mul_field]

/-- Unconditional $H^s(\mathbb{T})$ closure of $v \circ X_{\Delta t}^1[f \circ w]$ when
$v \in W^{s+1,\infty}(\mathbb{T})$, $f \in W^{s,\infty}(\mathbb{R})$, and $w \in H^s(\mathbb{T})$
with $s \ge 2$. -/
theorem MemPeriodicHs.comp_approxChar_of_memPeriodicWInfty {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw : MemPeriodicHs s w) :
    MemPeriodicHs s (v ∘ approxChar dt (f ∘ w)) := by
  set u := f ∘ w; have hu := MemPeriodicHs.comp_memWInftyR hs hf hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  have hGv := memWInftyR_periodicLift hv
  have hv_cd : ContDiff ℝ (m + 1) (periodicLift v) :=
    (memWInftyR_succ_iff (m + 1) (periodicLift v) |>.mp hGv).1
  obtain ⟨hu_cd, hu_ac, hu_lp⟩ := (memPeriodicHs_succ_iff m u).mp hu
  let G := periodicLift v; let H := approxCharLift dt u
  have hHm := contDiff_approxCharLift_p (dt := dt) (by omega : 1 ≤ m + 1) hf hw
  have hu01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hHm_eq : iteratedDeriv m H = fun t ↦ (if m = 1 then (1 : ℝ) else 0) -
      dt * iteratedDeriv m (periodicLift u) t :=
    funext fun t ↦ iteratedDeriv_approxCharLift_of_le_p (by omega) le_rfl hu_cd t
  have hHae : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 (0 + 1)),
      HasDerivAt (iteratedDeriv m H) (iteratedDeriv (m + 1) H t) t ∧
        iteratedDeriv (m + 1) H t = -dt * iteratedDeriv (m + 1) (periodicLift u) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hu_ac 0 1 zero_le_one).ae_differentiableAt] with t ht htI
    have hd : HasDerivAt (iteratedDeriv m H) (-dt * iteratedDeriv (m + 1) (periodicLift u) t) t :=
      hHm_eq ▸ ((hasDerivAt_const t _).sub ((ht (hu01 ▸
        ⟨htI.1.le, by linarith [htI.2]⟩)).hasDerivAt.const_mul dt)).congr_deriv
        (by rw [← iteratedDeriv_succ]; ring)
    exact ⟨by rwa [iteratedDeriv_succ, hd.deriv], by rw [iteratedDeriv_succ, hd.deriv]⟩
  have hG_lip (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      LipschitzWith (Real.toNNReal (wInftySeminormR (k + 1) G)) (iteratedDeriv k G) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have hk' : k + 1 ≤ (m + 1) + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
      have hlip := abs_iteratedDeriv_sub_le_wInftySeminormR hk' hGv x y
      rwa [Real.dist_eq, Real.coe_toNNReal _ (wInftySeminormR_nonneg (k + 1) G)]
  have hH_ac1 (a b : ℝ) := (hHm.of_le (by exact_mod_cast (by omega : 1 ≤ m))).contDiffOn
    |>.absolutelyContinuousOnInterval (a := a) (b := b)
  obtain ⟨hac, hae_GH⟩ := iteratedDeriv_comp_weak_faaDiBruno (by omega)
    (hv_cd.of_le (by exact_mod_cast (by omega : m ≤ m + 1))) hHm
    (fun a b hab ↦ hHm_eq ▸
      contDiffOn_const.absolutelyContinuousOnInterval.sub ((hu_ac a b hab).const_mul dt))
    (hHae.mono fun _ h ↦ h.1)
    (fun k hk a b _ ↦ (hG_lip k hk).comp_absolutelyContinuousOnInterval (hH_ac1 a b))
    fun k hk ↦ by
      have hk1 : 1 + k ≤ m + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
      have hG1 : ContDiff ℝ 1 (iteratedDeriv k G) :=
        contDiff_iteratedDeriv_nat_p (hv_cd.of_le (by exact_mod_cast hk1))
      have hH1 : ContDiff ℝ 1 H := hHm.of_le (by exact_mod_cast (by omega : 1 ≤ m))
      exact Eventually.of_forall fun t ↦ by
        have hd := ((hG1.differentiable one_ne_zero (H t)).hasDerivAt).comp t
          ((hH1.differentiable one_ne_zero t).hasDerivAt)
        simpa only [smul_eq_mul, mul_comm, iteratedDeriv_one] using
          (show HasDerivAt (iteratedDeriv k G ∘ H)
            (deriv H t * deriv (iteratedDeriv k G) (H t)) t by
            simpa only [smul_eq_mul, mul_comm] using hd) |> fun h ↦ by rwa [iteratedDeriv_succ]
  have hlift_c : periodicLift (v ∘ approxChar dt u) = G ∘ H := by ext r; simp [G, H]
  let term : ℕ → UnitAddCircle → ℝ := fun k x ↦ periodicIteratedDeriv k v (approxChar dt u x) *
    bellPoly (m + 1) k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)
  have hae_T : periodicIteratedDeriv (m + 1) (v ∘ approxChar dt u) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Icc 1 (m + 1), term k x := by
    apply ae_unitAddCircle_of_ae_Ioc_p; filter_upwards [hae_GH, hHae] with r hr_GH hr_H
    have hr_GH' : iteratedDeriv (m + 1) (G ∘ H) r = ∑ k ∈ Finset.Icc 1 (m + 1),
        iteratedDeriv k G (H r) * bellJet (m + 1) k H r := by
      simpa only [Nat.add_sub_cancel] using hr_GH
    rw [periodicIteratedDeriv_coe, hlift_c, hr_GH']; refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [term]; rw [show iteratedDeriv k G (H r) = periodicIteratedDeriv k v (approxChar dt u ↑r)
      by dsimp [G, H]; rw [← coe_approxCharLift, periodicIteratedDeriv_coe]]
    congr 1; rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | _
    · rw [bellJet_one (by omega), bellPoly_one (by omega), hr_H.2, periodicIteratedDeriv_coe]
      simp [show m ≠ 0 by omega]
    · rw [bellJet_apply]; exact bellPoly_congr fun j hj1 _ ↦ by
        rw [iteratedDeriv_approxCharLift_of_le_p hj1 (by omega) hu_cd r, periodicIteratedDeriv_coe]
  have hXc : Continuous (approxChar dt u) :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr (by
      have hq : Continuous (fun r : ℝ ↦ ((approxCharLift dt u r : ℝ) : UnitAddCircle)) :=
        continuous_quot_mk.comp hHm.continuous
      simpa only [Function.comp_def, coe_approxCharLift] using hq)
  have hsum := memLp_finset_sum_p one_le_two (Finset.Icc 1 (m + 1)) (f := term) fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hvk_c : Continuous (fun x ↦ periodicIteratedDeriv k v (approxChar dt u x)) :=
      (continuous_periodicIteratedDeriv_of_memPeriodicWInfty (by omega : k < m + 1 + 1) hv).comp
        hXc
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact (show term 1 = fun x ↦ periodicIteratedDeriv 1 v (approxChar dt u x) *
        (-dt * periodicIteratedDeriv (m + 1) u x) by
          ext x; dsimp [term]; rw [bellPoly_one (by omega)]; simp [show m ≠ 0 by omega]) ▸
        memLp_mul_of_memLp_top_p zero_lt_two (memLp_top_unitAddCircle_of_continuous hvk_c)
          (hu_lp.const_mul (-dt))
    · exact (show term k = fun x ↦ bellPoly (m + 1) k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) -
          dt * periodicIteratedDeriv j u x) * periodicIteratedDeriv k v (approxChar dt u x) by
        ext x; dsimp [term]; ring) ▸ memLp_mul_of_memLp_top_p zero_lt_two
        (memLp_top_unitAddCircle_of_continuous (continuous_bellPoly_char_p hk2 hkm dt hu))
        ((memLp_top_unitAddCircle_of_continuous hvk_c).mono_exponent le_top)
  exact (memPeriodicHs_succ_iff m _).mpr ⟨hlift_c ▸
    (hv_cd.of_le (by exact_mod_cast (by omega : m ≤ m + 1))).comp hHm,
    fun a b hab ↦ hlift_c ▸ hac a b hab, hsum.ae_eq hae_T.symm⟩

/-- Shifted unconditional $H^s(\mathbb{T})$ closure when $v \in W^{s+1,\infty}(\mathbb{T})$. -/
theorem MemPeriodicHs.comp_approxChar_add_of_memPeriodicWInfty {s : ℕ} (hs : 2 ≤ s) (dt : ℝ)
    {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw : MemPeriodicHs s w) (c : UnitAddCircle) :
    MemPeriodicHs s (fun x ↦ v (approxChar dt (f ∘ w) x + c)) :=
  MemPeriodicHs.comp_approxChar_of_memPeriodicWInfty hs dt hf (hv.translate c) hw

/-- Periodic-flux unconditional $H^s(\mathbb{T})$ closure. -/
theorem MemPeriodicHs.comp_approxChar_periodic_of_memPeriodicWInfty {s : ℕ} (hs : 2 ≤ s)
    (dt : ℝ) {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw : MemPeriodicHs s w) :
    MemPeriodicHs s (v ∘ approxChar dt (periodicLift f ∘ w)) :=
  MemPeriodicHs.comp_approxChar_of_memPeriodicWInfty hs dt (memWInftyR_periodicLift hf) hv hw

/-- Shifted periodic-flux unconditional $H^s(\mathbb{T})$ closure. -/
theorem MemPeriodicHs.comp_approxChar_add_periodic_of_memPeriodicWInfty {s : ℕ} (hs : 2 ≤ s)
    (dt : ℝ) {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw : MemPeriodicHs s w) (c : UnitAddCircle) :
    MemPeriodicHs s (fun x ↦ v (approxChar dt (periodicLift f ∘ w) x + c)) :=
  MemPeriodicHs.comp_approxChar_add_of_memPeriodicWInfty hs dt (memWInftyR_periodicLift hf) hv hw c

private theorem sobolevNormT_periodicDeriv_le {s : ℕ} (hs : 1 ≤ s) {w : UnitAddCircle → ℝ}
    (hw : MemPeriodicHs s w) :
    sobolevNormT (s - 1) (periodicDeriv w) ≤ 2 * Real.sqrt s * hsStarNorm s w := by
  have hdu : MemPeriodicHs (s - 1) (periodicDeriv w) := by
    simpa [periodicDeriv_def] using memPeriodicHs_periodicIteratedDeriv hs hw
  have hst : hsStarNorm (s - 1) (periodicDeriv w) ≤ Real.sqrt 2 * hsStarNorm s w := by
    rw [hsStarNorm_def, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg 2) (hsStarNorm_nonneg s w))]
    have h0 : lpNormT 2 (periodicDeriv w) = sobolevSeminormT 1 2 w := by
      rw [periodicDeriv_def, sobolevSeminormT_def]
    have hs' : sobolevSeminormT (s - 1) 2 (periodicDeriv w) = sobolevSeminormT s 2 w := by
      rw [periodicDeriv_def, sobolevSeminormT_def, sobolevSeminormT_def,
        periodicIteratedDeriv_periodicIteratedDeriv, Nat.sub_add_cancel hs]
    rw [h0, hs', mul_pow, Real.sq_sqrt zero_le_two]
    have h1 := pow_le_pow_left₀ (sobolevSeminormT_nonneg 1 2 w)
      (sobolevSeminormT_le_hsStarNorm hs hw) 2
    have hssq := pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 w)
      (sobolevSeminormT_le_hsStarNorm le_rfl hw) 2
    linarith
  have hsqrt : Real.sqrt ((s - 1 : ℕ) + 1 : ℝ) ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (by norm_cast; omega)
  have hrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  calc sobolevNormT (s - 1) (periodicDeriv w)
      ≤ Real.sqrt ((s - 1 : ℕ) + 1 : ℝ) * hsStarNorm (s - 1) (periodicDeriv w) :=
        sobolevNormT_le_hsStarNorm (periodicDeriv w) hdu
    _ ≤ Real.sqrt s * (Real.sqrt 2 * hsStarNorm s w) :=
        mul_le_mul hsqrt hst (hsStarNorm_nonneg _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * (Real.sqrt s * hsStarNorm s w) := by ring
    _ ≤ 2 * (Real.sqrt s * hsStarNorm s w) :=
        mul_le_mul_of_nonneg_right hrt2 (mul_nonneg (Real.sqrt_nonneg _) (hsStarNorm_nonneg _ _))
    _ = 2 * Real.sqrt s * hsStarNorm s w := by ring

private theorem sobolevNormT_one_sub_dt_deriv_comp_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hw : MemPeriodicHs s w) :
    sobolevNormT (s - 1) (fun y ↦ 1 + periodicDeriv (fun x ↦ -(dt * f (w x))) y) ≤
      1 + 2 * Real.sqrt s * compHsBoundPoly s (hsStarNorm s w) * wInftyNormR s f := by
  have hu := MemPeriodicHs.comp_memWInftyR hs hf hw
  have hdu : MemPeriodicHs (s - 1) (periodicDeriv (f ∘ w)) := by
    simpa [periodicDeriv_def] using memPeriodicHs_periodicIteratedDeriv (by omega : 1 ≤ s) hu
  have hsub : (fun y ↦ 1 + periodicDeriv (fun x ↦ -(dt * f (w x))) y) =
      fun y ↦ (1 : ℝ) + (-dt) * periodicDeriv (f ∘ w) y := by
    ext y; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hcd : ContDiff ℝ 1 (periodicLift (f ∘ w)) :=
      (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu).of_le
        (by exact_mod_cast (by omega : 1 ≤ s - 1))
    rw [periodicDeriv_coe, periodicDeriv_coe,
      show periodicLift (fun x ↦ -(dt * f (w x))) = fun t ↦ (-dt) * periodicLift (f ∘ w) t by
        ext t; simp [periodicLift_apply],
      deriv_const_mul (-dt) (hcd.differentiable one_ne_zero r)]
  have hnorm_1 : sobolevNormT (s - 1) (fun _ : UnitAddCircle ↦ (1 : ℝ)) = 1 := by
    rw [sobolevNormT_def, Finset.sum_eq_single 0]
    · rw [sobolevSeminormT_zero, lpNormT_const two_ne_zero, abs_one, one_pow, Real.sqrt_one]
    · intro k _ h0; rw [sobolevSeminormT_const (by omega : 1 ≤ k) 2 (1 : ℝ), sq, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have hmem_1 : MemPeriodicHs (s - 1) (fun _ : UnitAddCircle ↦ (1 : ℝ)) := by
    have hl : periodicLift (fun _ : UnitAddCircle ↦ (1 : ℝ)) = fun _ ↦ 1 := by ext; simp
    cases hm : s - 1 with
    | zero =>
        exact (memPeriodicHs_zero_iff _).mpr
          (memLp_two_unitAddCircle_of_continuous continuous_const)
    | succ k =>
        refine (memPeriodicHs_succ_iff k _).mpr ⟨hl ▸ contDiff_const, fun _ _ _ ↦ ?_, ?_⟩
        · rw [hl]; cases k with
          | zero => simpa using contDiffOn_const.absolutelyContinuousOnInterval
          | succ j =>
              rw [show iteratedDeriv (j + 1) (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 by
                ext; simp [iteratedDeriv_const]]
              exact contDiffOn_const.absolutelyContinuousOnInterval
        · rw [periodicIteratedDeriv_const (Nat.succ_pos k) (1 : ℝ)]
          exact memLp_two_unitAddCircle_of_continuous continuous_const
  rw [hsub]
  refine (sobolevNormT_add_le hmem_1 (hdu.const_mul (-dt))).trans ?_
  rw [hnorm_1, sobolevNormT_const_mul, abs_neg, abs_of_nonneg hdt0]
  have hfac : dt * sobolevNormT (s - 1) (periodicDeriv (f ∘ w)) ≤
      2 * Real.sqrt s * compHsBoundPoly s (hsStarNorm s w) * wInftyNormR s f := by
    have h1 := (sobolevNormT_periodicDeriv_le (by omega : 1 ≤ s) hu).trans
      (mul_le_mul_of_nonneg_left (hsStarNorm_comp_le hs hf hw)
        (mul_nonneg zero_le_two (Real.sqrt_nonneg s)))
    have h2 : 0 ≤ 2 * Real.sqrt s * (compHsBoundPoly s (hsStarNorm s w) * wInftyNormR s f) := by
      have := (compHsBoundPoly_pos s (hsStarNorm s w)).le
      have := wInftyNormR_nonneg s f; positivity
    exact ((mul_le_mul_of_nonneg_left h1 hdt0).trans
      (mul_le_of_le_one_left h2 hdt1)).trans_eq (by ring)
  linarith

/-! ### 2. Polynomial Lipschitz constants and perturbation bounds -/

private noncomputable def charDiffInner (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) : ℝ :=
  1 + 2 * (s : ℝ) * (compHsBoundPoly s Rw₁ * (1 + Rf ^ 2)) ^ 2 +
    2 * (s : ℝ) * (compHsBoundPoly s Rw₂ * (1 + Rf ^ 2)) ^ 2

private theorem charDiffInner_pos (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) : 0 < charDiffInner s Rf Rw₁ Rw₂ := by
  dsimp [charDiffInner]; positivity

private noncomputable def charDiffBasePoly (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) : ℝ :=
  (1 + compDiffHsBoundPoly s (charDiffInner s Rf Rw₁ Rw₂) (charDiffInner s Rf Rw₁ Rw₂)) *
    (1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁ ^ 2)) (2 * ((s : ℝ) + Rw₂ ^ 2))) * (1 + Rf ^ 2)

private theorem charDiffBasePoly_pos (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) :
    0 < charDiffBasePoly s Rf Rw₁ Rw₂ := by
  have := compDiffHsBoundPoly_pos s (charDiffInner s Rf Rw₁ Rw₂) (charDiffInner s Rf Rw₁ Rw₂)
  have := compDiffHsBoundPoly_pos s (2 * ((s : ℝ) + Rw₁ ^ 2)) (2 * ((s : ℝ) + Rw₂ ^ 2))
  dsimp [charDiffBasePoly]; positivity

/-- Explicit positive monotone polynomial $C_{\mathrm{P}7}(\|f\|_{s+1,\infty}, \|w_1\|_{s,2,*},
\|w_2\|_{s,2,*})$ for characteristic perturbation in $\|\cdot\|_{s,2,*}$. -/
noncomputable def charDiffBoundPoly (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) : ℝ :=
  2 * charDiffBasePoly s Rf Rw₁ Rw₂

/-- Unfolding identity for `charDiffBoundPoly`. -/
theorem charDiffBoundPoly_def (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) :
    charDiffBoundPoly s Rf Rw₁ Rw₂ =
      2 * ((1 + compDiffHsBoundPoly s
          (1 + 2 * (s : ℝ) * (compHsBoundPoly s Rw₁ * (1 + Rf ^ 2)) ^ 2 +
            2 * (s : ℝ) * (compHsBoundPoly s Rw₂ * (1 + Rf ^ 2)) ^ 2)
          (1 + 2 * (s : ℝ) * (compHsBoundPoly s Rw₁ * (1 + Rf ^ 2)) ^ 2 +
            2 * (s : ℝ) * (compHsBoundPoly s Rw₂ * (1 + Rf ^ 2)) ^ 2)) *
        (1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁ ^ 2)) (2 * ((s : ℝ) + Rw₂ ^ 2))) *
        (1 + Rf ^ 2)) := by rfl

/-- Strict positivity of `charDiffBoundPoly`. -/
theorem charDiffBoundPoly_pos (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) : 0 < charDiffBoundPoly s Rf Rw₁ Rw₂ :=
  mul_pos zero_lt_two (charDiffBasePoly_pos s Rf Rw₁ Rw₂)

/-- Monotonicity of `charDiffBoundPoly` on $[0, \infty)^3$. -/
theorem charDiffBoundPoly_mono (s : ℕ) {Rf₁ Rf₂ Rw₁₁ Rw₁₂ Rw₂₁ Rw₂₂ : ℝ} (_hRf : 0 ≤ Rf₁)
    (hf : Rf₁ ≤ Rf₂) (hRw₁ : 0 ≤ Rw₁₁) (hw₁ : Rw₁₁ ≤ Rw₁₂) (hRw₂ : 0 ≤ Rw₂₁) (hw₂ : Rw₂₁ ≤ Rw₂₂) :
    charDiffBoundPoly s Rf₁ Rw₁₁ Rw₂₁ ≤ charDiffBoundPoly s Rf₂ Rw₁₂ Rw₂₂ := by
  have hsq : 1 + Rf₁ ^ 2 ≤ 1 + Rf₂ ^ 2 := by nlinarith
  have hsq₁ : 2 * ((s : ℝ) + Rw₁₁ ^ 2) ≤ 2 * ((s : ℝ) + Rw₁₂ ^ 2) := by nlinarith
  have hsq₂ : 2 * ((s : ℝ) + Rw₂₁ ^ 2) ≤ 2 * ((s : ℝ) + Rw₂₂ ^ 2) := by nlinarith
  have hc₁ := compHsBoundPoly_mono s hRw₁ hw₁; have hc₂ := compHsBoundPoly_mono s hRw₂ hw₂
  have hc₁0 := (compHsBoundPoly_pos s Rw₁₁).le; have hc₂0 := (compHsBoundPoly_pos s Rw₂₁).le
  have hi_le : charDiffInner s Rf₁ Rw₁₁ Rw₂₁ ≤ charDiffInner s Rf₂ Rw₁₂ Rw₂₂ := by
    have hsq0 : 0 ≤ 1 + Rf₁ ^ 2 := by positivity
    have hsq0' : 0 ≤ 1 + Rf₂ ^ 2 := by positivity
    have hp₁ : compHsBoundPoly s Rw₁₁ * (1 + Rf₁ ^ 2) ≤
        compHsBoundPoly s Rw₁₂ * (1 + Rf₂ ^ 2) := mul_le_mul hc₁ hsq hsq0 (hc₁0.trans hc₁)
    have hp₂ : compHsBoundPoly s Rw₂₁ * (1 + Rf₁ ^ 2) ≤
        compHsBoundPoly s Rw₂₂ * (1 + Rf₂ ^ 2) := mul_le_mul hc₂ hsq hsq0 (hc₂0.trans hc₂)
    have hp₁0 : 0 ≤ compHsBoundPoly s Rw₁₁ * (1 + Rf₁ ^ 2) := mul_nonneg hc₁0 hsq0
    have hp₂0 : 0 ≤ compHsBoundPoly s Rw₂₁ * (1 + Rf₁ ^ 2) := mul_nonneg hc₂0 hsq0
    dsimp [charDiffInner]; gcongr
  have hi0 := (charDiffInner_pos s Rf₁ Rw₁₁ Rw₂₁).le
  have h1 := compDiffHsBoundPoly_mono s hi0 hi_le hi0 hi_le
  have h2 := compDiffHsBoundPoly_mono s (by positivity) hsq₁ (by positivity) hsq₂
  have h10 : 0 ≤ 1 + compDiffHsBoundPoly s (charDiffInner s Rf₁ Rw₁₁ Rw₂₁)
      (charDiffInner s Rf₁ Rw₁₁ Rw₂₁) :=
    add_nonneg zero_le_one (compDiffHsBoundPoly_pos _ _ _).le
  have h20 : 0 ≤ 1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁₁ ^ 2))
      (2 * ((s : ℝ) + Rw₂₁ ^ 2)) :=
    add_nonneg zero_le_one (compDiffHsBoundPoly_pos _ _ _).le
  have h10' : 0 ≤ 1 + compDiffHsBoundPoly s (charDiffInner s Rf₂ Rw₁₂ Rw₂₂)
      (charDiffInner s Rf₂ Rw₁₂ Rw₂₂) :=
    add_nonneg zero_le_one (compDiffHsBoundPoly_pos _ _ _).le
  have h20' : 0 ≤ 1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁₂ ^ 2))
      (2 * ((s : ℝ) + Rw₂₂ ^ 2)) :=
    add_nonneg zero_le_one (compDiffHsBoundPoly_pos _ _ _).le
  dsimp [charDiffBoundPoly, charDiffBasePoly]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (add_le_add le_rfl h1)
    (add_le_add le_rfl h2) h20 h10') hsq (by positivity) (mul_nonneg h10' h20')) zero_le_two

private noncomputable def compDiffHsMvPoly (s : ℕ) (P₁ P₂ : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  (1 + MvPolynomial.C 2 * (1 + P₂ ^ 2)) + ∑ k ∈ Finset.Icc 2 s,
    (MvPolynomial.C (bellPoly s k (fun _ ↦ 1) * (k : ℝ) * (s : ℝ)) *
        ((1 + P₁ ^ 2) + (1 + P₂ ^ 2)) ^ (k - 1) +
      MvPolynomial.C (2 * bellPoly s k (fun _ ↦ 1)) * (1 + P₂ ^ 2) ^ k)

private theorem eval_compDiffHsMvPoly (s : ℕ) (P₁ P₂ : MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : MvPolynomial.eval x (compDiffHsMvPoly s P₁ P₂) =
      compDiffHsBoundPoly s (MvPolynomial.eval x P₁) (MvPolynomial.eval x P₂) := by
  rw [compDiffHsMvPoly, compDiffHsBoundPoly_def]
  simp only [map_add, map_mul, map_pow, map_one, map_sum, MvPolynomial.eval_C, map_ofNat]

/-- Trivariate `MvPolynomial (Fin 3) ℝ` representing `charDiffBoundPoly`. -/
noncomputable def charDiffMvPoly (s : ℕ) : MvPolynomial (Fin 3) ℝ :=
  let sq := 1 + (MvPolynomial.X 0) ^ 2
  let c1 := 1 + (1 + (MvPolynomial.X 1) ^ 2) + ∑ k ∈ Finset.Icc 2 s,
    MvPolynomial.C (bellPoly s k (fun _ ↦ 1)) * (1 + (MvPolynomial.X 1) ^ 2) ^ k
  let c2 := 1 + (1 + (MvPolynomial.X 2) ^ 2) + ∑ k ∈ Finset.Icc 2 s,
    MvPolynomial.C (bellPoly s k (fun _ ↦ 1)) * (1 + (MvPolynomial.X 2) ^ 2) ^ k
  let inner := 1 + MvPolynomial.C (2 * (s : ℝ)) * (c1 * sq) ^ 2 +
    MvPolynomial.C (2 * (s : ℝ)) * (c2 * sq) ^ 2
  MvPolynomial.C 2 * ((1 + compDiffHsMvPoly s inner inner) *
    (1 + compDiffHsMvPoly s (MvPolynomial.C 2 * (MvPolynomial.C (s : ℝ) + (MvPolynomial.X 1) ^ 2))
      (MvPolynomial.C 2 * (MvPolynomial.C (s : ℝ) + (MvPolynomial.X 2) ^ 2))) * sq)

private theorem eval_charDiffMvPoly (s : ℕ) (Rf Rw₁ Rw₂ : ℝ) :
    MvPolynomial.eval ![Rf, Rw₁, Rw₂] (charDiffMvPoly s) = charDiffBoundPoly s Rf Rw₁ Rw₂ := by
  rw [charDiffMvPoly, charDiffBoundPoly_def]
  simp only [map_mul, map_add, eval_compDiffHsMvPoly, map_one, map_pow, map_sum, map_ofNat,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  simp only [compHsBoundPoly_def, mul_assoc]

/-- Polynomial representation certificate for `charDiffBoundPoly`. -/
theorem charDiffBoundPoly_eq_mvPolynomial (s : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℝ, (∀ Rf Rw₁ Rw₂ : ℝ, 0 < MvPolynomial.eval ![Rf, Rw₁, Rw₂] P) ∧
      ∀ Rf Rw₁ Rw₂ : ℝ, charDiffBoundPoly s Rf Rw₁ Rw₂ = MvPolynomial.eval ![Rf, Rw₁, Rw₂] P :=
  ⟨charDiffMvPoly s, fun Rf Rw₁ Rw₂ ↦ eval_charDiffMvPoly s Rf Rw₁ Rw₂ ▸
    charDiffBoundPoly_pos s Rf Rw₁ Rw₂, fun Rf Rw₁ Rw₂ ↦ (eval_charDiffMvPoly s Rf Rw₁ Rw₂).symm⟩

/-- Explicit positive monotone polynomial $C_{\mathrm{P}8}(C_{\Delta 1}, \|f\|_{s+1,\infty},
\|w_1\|_{s,2,*}, \|w_2\|_{s,2,*})$ for weighted characteristic perturbation. -/
noncomputable def charDiffWeightedPoly (s : ℕ) (CΔ1 Rf Rw₁ Rw₂ : ℝ) : ℝ :=
  (1 + CΔ1) ^ 2 * charDiffBoundPoly s Rf Rw₁ Rw₂

/-- Unfolding identity for `charDiffWeightedPoly`. -/
theorem charDiffWeightedPoly_def (s : ℕ) (CΔ1 Rf Rw₁ Rw₂ : ℝ) :
    charDiffWeightedPoly s CΔ1 Rf Rw₁ Rw₂ = (1 + CΔ1) ^ 2 * charDiffBoundPoly s Rf Rw₁ Rw₂ := by
  rfl

/-- Strict positivity of `charDiffWeightedPoly` for $0 \le C_{\Delta 1}$. -/
theorem charDiffWeightedPoly_pos (s : ℕ) {CΔ1 : ℝ} (hC : 0 ≤ CΔ1) (Rf Rw₁ Rw₂ : ℝ) :
    0 < charDiffWeightedPoly s CΔ1 Rf Rw₁ Rw₂ :=
  mul_pos (pow_pos (by linarith) 2) (charDiffBoundPoly_pos s Rf Rw₁ Rw₂)

/-- Monotonicity of `charDiffWeightedPoly` on $[0, \infty)^4$. -/
theorem charDiffWeightedPoly_mono (s : ℕ) {C₁ C₂ Rf₁ Rf₂ Rw₁₁ Rw₁₂ Rw₂₁ Rw₂₂ : ℝ} (hC : 0 ≤ C₁)
    (hCC : C₁ ≤ C₂) (hRf : 0 ≤ Rf₁) (hf : Rf₁ ≤ Rf₂) (hRw₁ : 0 ≤ Rw₁₁) (hw₁ : Rw₁₁ ≤ Rw₁₂)
    (hRw₂ : 0 ≤ Rw₂₁) (hw₂ : Rw₂₁ ≤ Rw₂₂) :
    charDiffWeightedPoly s C₁ Rf₁ Rw₁₁ Rw₂₁ ≤ charDiffWeightedPoly s C₂ Rf₂ Rw₁₂ Rw₂₂ :=
  mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    (charDiffBoundPoly_mono s hRf hf hRw₁ hw₁ hRw₂ hw₂)
    (charDiffBoundPoly_pos s Rf₁ Rw₁₁ Rw₂₁).le (pow_nonneg (by linarith) 2)

/-- Four-variable `MvPolynomial (Fin 4) ℝ` representing `charDiffWeightedPoly`. -/
noncomputable def charDiffWeightedMvPoly (s : ℕ) : MvPolynomial (Fin 4) ℝ :=
  (1 + MvPolynomial.X 0) ^ 2 * MvPolynomial.rename Fin.succ (charDiffMvPoly s)

private theorem eval_charDiffWeightedMvPoly (s : ℕ) (CΔ1 Rf Rw₁ Rw₂ : ℝ) :
    MvPolynomial.eval ![CΔ1, Rf, Rw₁, Rw₂] (charDiffWeightedMvPoly s) =
      charDiffWeightedPoly s CΔ1 Rf Rw₁ Rw₂ := by
  rw [charDiffWeightedPoly_def, charDiffWeightedMvPoly, map_mul, map_pow, map_add, map_one,
    MvPolynomial.eval_X, MvPolynomial.eval_rename,
    show ((![CΔ1, Rf, Rw₁, Rw₂] : Fin 4 → ℝ) ∘ Fin.succ) = ![Rf, Rw₁, Rw₂] by
      ext i; fin_cases i <;> rfl, eval_charDiffMvPoly]
  simp [Matrix.cons_val_zero]

/-- Polynomial representation certificate for `charDiffWeightedPoly`. -/
theorem charDiffWeightedPoly_eq_mvPolynomial (s : ℕ) :
    ∃ P : MvPolynomial (Fin 4) ℝ,
      (∀ CΔ1 Rf Rw₁ Rw₂ : ℝ, 0 ≤ CΔ1 → 0 < MvPolynomial.eval ![CΔ1, Rf, Rw₁, Rw₂] P) ∧
      ∀ CΔ1 Rf Rw₁ Rw₂ : ℝ,
        charDiffWeightedPoly s CΔ1 Rf Rw₁ Rw₂ = MvPolynomial.eval ![CΔ1, Rf, Rw₁, Rw₂] P :=
  ⟨charDiffWeightedMvPoly s, fun _ _ _ _ hC ↦ eval_charDiffWeightedMvPoly s _ _ _ _ ▸
    charDiffWeightedPoly_pos s hC _ _ _,
    fun _ _ _ _ ↦ (eval_charDiffWeightedMvPoly s _ _ _ _).symm⟩

private theorem sobolevNormT_deriv_le_add_sq {s : ℕ} (hs : 1 ≤ s) {w : UnitAddCircle → ℝ}
    (hw : MemPeriodicHs s w) :
    sobolevNormT (s - 1) (periodicDeriv w) ≤ 2 * ((s : ℝ) + hsStarNorm s w ^ 2) := by
  have h1 := sobolevNormT_periodicDeriv_le hs hw
  have h2 : Real.sqrt s * hsStarNorm s w ≤ (s : ℝ) + hsStarNorm s w ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt s - hsStarNorm s w), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s)]
  linarith

private theorem char_diff_l2_and_seminorm_bounds {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) :
    lpNormT 2 (fun x ↦ v (approxChar dt (f ∘ w₁) x) - v (approxChar dt (f ∘ w₂) x)) ≤
        charDiffBasePoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) * dt *
          wInftyNormT (s + 1) v * lpNormT 2 (fun x ↦ w₁ x - w₂ x) ∧
      sobolevSeminormT s 2 (fun x ↦ v (approxChar dt (f ∘ w₁) x) -
          v (approxChar dt (f ∘ w₂) x)) ≤
        charDiffBasePoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) * dt *
          wInftyNormT (s + 1) v * hsStarNorm s (fun x ↦ w₁ x - w₂ x) := by
  set Rf := wInftyNormR (s + 1) f; set Rw₁ := hsStarNorm s w₁; set Rw₂ := hsStarNorm s w₂
  set V := wInftyNormT (s + 1) v
  set u₁ : UnitAddCircle → ℝ := fun x ↦ -(dt * f (w₁ x))
  set u₂ : UnitAddCircle → ℝ := fun x ↦ -(dt * f (w₂ x))
  have hRf0 : 0 ≤ Rf := wInftyNormR_nonneg (s + 1) f
  have hV0 : 0 ≤ V := wInftyNormT_nonneg (s + 1) v
  have hf_s : MemWInftyR s f := hf.mono (Nat.le_succ s)
  have hu₁ : MemPeriodicHs s u₁ := by
    simpa [u₁, neg_mul] using (MemPeriodicHs.comp_memWInftyR hs hf_s hw₁).const_mul (-dt)
  have hu₂ : MemPeriodicHs s u₂ := by
    simpa [u₂, neg_mul] using (MemPeriodicHs.comp_memWInftyR hs hf_s hw₂).const_mul (-dt)
  have hW (w : UnitAddCircle → ℝ) (r : ℝ) : (v ∘ approxChar dt (f ∘ w)) (r : UnitAddCircle) =
      periodicLift v (1 * r + periodicLift (fun x ↦ -(dt * f (w x))) r) := by
    rw [Function.comp_apply, ← coe_approxCharLift, approxCharLift_apply, periodicLift_apply,
      periodicLift_apply]; simp [sub_eq_add_neg, mul_comm]
  have hg (w : UnitAddCircle → ℝ) (k : ℕ) (r : ℝ) :
      periodicIteratedDeriv k v (approxChar dt (f ∘ w) (r : UnitAddCircle)) =
        iteratedDeriv k (periodicLift v) (1 * r + periodicLift (fun x ↦ -(dt * f (w x))) r) := by
    rw [← coe_approxCharLift, approxCharLift_apply, periodicLift_apply, periodicIteratedDeriv_coe]
    simp [sub_eq_add_neg, mul_comm]
  obtain ⟨hl2_v, hsemi_v⟩ := affineLift_comp_diff_bounds hs (memWInftyR_periodicLift hv) 1 hu₁ hu₂
    (W₁ := v ∘ approxChar dt (f ∘ w₁)) (W₂ := v ∘ approxChar dt (f ∘ w₂))
    (g₁ := fun k x ↦ periodicIteratedDeriv k v (approxChar dt (f ∘ w₁) x))
    (g₂ := fun k x ↦ periodicIteratedDeriv k v (approxChar dt (f ∘ w₂) x))
    (hW w₁) (hW w₂) (hg w₁) (hg w₂)
  have hgv : wInftyNormR (s + 1) (periodicLift v) = V := wInftyNormR_periodicLift (s + 1) v
  have hg1v : wInftySeminormR 1 (periodicLift v) ≤ V :=
    (wInftySeminormR_periodicLift 1 v).symm ▸ sobolevSeminormT_top_le_wInftyNormT (by omega) v
  have hu_eq : (fun x ↦ u₁ x - u₂ x) = fun x ↦ (-dt) * (f (w₁ x) - f (w₂ x)) := by
    ext x; dsimp [u₁, u₂]; ring
  have hRf_sq : Rf ≤ 1 + Rf ^ 2 := by nlinarith [sq_nonneg Rf]
  have hRf_s : wInftyNormR s f ≤ 1 + Rf ^ 2 := (wInftyNormR_mono (Nat.le_succ s) f).trans hRf_sq
  have hl2_u : lpNormT 2 (fun x ↦ u₁ x - u₂ x) ≤
      dt * (1 + Rf ^ 2) * lpNormT 2 (fun x ↦ w₁ x - w₂ x) := by
    rw [hu_eq, lpNormT_const_smul, abs_neg, abs_of_nonneg hdt0]
    have h1 := lpNormT_comp_sub_comp_le (by omega : 1 ≤ s + 1) hf hw₁ hw₂
    have h2 : wInftySeminormR 1 f ≤ 1 + Rf ^ 2 :=
      (wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ s + 1) f).trans hRf_sq
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2
      (lpNormT_nonneg _ _))) hdt0).trans_eq (by ring)
  have hc1 : 1 ≤ 1 + compDiffHsBoundPoly s (charDiffInner s Rf Rw₁ Rw₂)
      (charDiffInner s Rf Rw₁ Rw₂) := le_add_of_nonneg_right (compDiffHsBoundPoly_pos _ _ _).le
  have hc2 : 1 ≤ 1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁ ^ 2)) (2 * ((s : ℝ) + Rw₂ ^ 2)) :=
    le_add_of_nonneg_right (compDiffHsBoundPoly_pos _ _ _).le
  have hl2_out : lpNormT 2 (fun x ↦ v (approxChar dt (f ∘ w₁) x) -
      v (approxChar dt (f ∘ w₂) x)) ≤
      charDiffBasePoly s Rf Rw₁ Rw₂ * dt * V * lpNormT 2 (fun x ↦ w₁ x - w₂ x) := by
    have h1P : 1 + Rf ^ 2 ≤ charDiffBasePoly s Rf Rw₁ Rw₂ :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc1 hc2)
    have hl2_1 := hl2_v.trans (mul_le_mul hg1v hl2_u (lpNormT_nonneg _ _) hV0)
    have hl2_2 : (1 + Rf ^ 2) * (dt * V * lpNormT 2 (fun x ↦ w₁ x - w₂ x)) ≤
        charDiffBasePoly s Rf Rw₁ Rw₂ * (dt * V * lpNormT 2 (fun x ↦ w₁ x - w₂ x)) :=
      mul_le_mul_of_nonneg_right h1P (mul_nonneg (mul_nonneg hdt0 hV0) (lpNormT_nonneg _ _))
    exact (hl2_1.trans_eq (by ring)).trans (hl2_2.trans_eq (by ring))
  refine ⟨hl2_out, ?_⟩
  have hn_bound {w : UnitAddCircle → ℝ} (hw : MemPeriodicHs s w) :
      sobolevNormT (s - 1) (fun y ↦ 1 + periodicDeriv (fun x ↦ -(dt * f (w x))) y) ≤
        1 + 2 * (s : ℝ) * (compHsBoundPoly s (hsStarNorm s w) * (1 + Rf ^ 2)) ^ 2 := by
    set B := compHsBoundPoly s (hsStarNorm s w) * (1 + Rf ^ 2)
    have hc := (compHsBoundPoly_pos s (hsStarNorm s w)).le
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hsqrt_s : Real.sqrt s ≤ (s : ℝ) := by
      nlinarith [Real.sqrt_nonneg s, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s)]
    have hc1' : 1 ≤ compHsBoundPoly s (hsStarNorm s w) := by
      rw [compHsBoundPoly_def]
      have hsm : 0 ≤ ∑ k ∈ Finset.Icc 2 s,
          bellPoly s k (fun _ ↦ 1) * (1 + hsStarNorm s w ^ 2) ^ k :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (bellPoly_const_nonneg s k zero_le_one) (by positivity)
      nlinarith [sq_nonneg (hsStarNorm s w)]
    have hB1 : 1 ≤ B := by nlinarith [sq_nonneg Rf]
    have hA : 2 * Real.sqrt s * compHsBoundPoly s (hsStarNorm s w) * wInftyNormR s f ≤
        2 * Real.sqrt s * B := (mul_le_mul_of_nonneg_left hRf_s
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg s)) hc)).trans_eq (by dsimp [B]; ring)
    have hmul : Real.sqrt s * B ≤ (s : ℝ) * B ^ 2 :=
      mul_le_mul hsqrt_s (by nlinarith : B ≤ B ^ 2) (by positivity) (by positivity)
    exact (sobolevNormT_one_sub_dt_deriv_comp_le hs hdt0 hdt1 hf_s hw).trans (by linarith)
  have hn₁ : sobolevNormT (s - 1) (fun y ↦ 1 + periodicDeriv u₁ y) ≤
      charDiffInner s Rf Rw₁ Rw₂ := by
    have h1 := hn_bound hw₁; dsimp [charDiffInner]; linarith [show 0 ≤
      2 * (s : ℝ) * (compHsBoundPoly s Rw₂ * (1 + Rf ^ 2)) ^ 2 by positivity]
  have hn₂ : sobolevNormT (s - 1) (fun y ↦ 1 + periodicDeriv u₂ y) ≤
      charDiffInner s Rf Rw₁ Rw₂ := by
    have h2 := hn_bound hw₂; dsimp [charDiffInner]; linarith [show 0 ≤
      2 * (s : ℝ) * (compHsBoundPoly s Rw₁ * (1 + Rf ^ 2)) ^ 2 by positivity]
  have hcomp_v := compDiffHsBoundPoly_mono s (sobolevNormT_nonneg _ _) hn₁
    (sobolevNormT_nonneg _ _) hn₂
  have hcomp_f := compDiffHsBoundPoly_mono s (sobolevNormT_nonneg _ _)
    (sobolevNormT_deriv_le_add_sq (by omega) hw₁) (sobolevNormT_nonneg _ _)
    (sobolevNormT_deriv_le_add_sq (by omega) hw₂)
  have hs_u : hsStarNorm s (fun x ↦ u₁ x - u₂ x) ≤
      dt * (1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁ ^ 2)) (2 * ((s : ℝ) + Rw₂ ^ 2))) *
        (1 + Rf ^ 2) * hsStarNorm s (fun x ↦ w₁ x - w₂ x) := by
    rw [hu_eq, hsStarNorm_const_mul, abs_neg, abs_of_nonneg hdt0]
    have hhs := hsStarNorm_comp_sub_comp_le hs hf hw₁ hw₂
    have hmul : (1 + compDiffHsBoundPoly s (sobolevNormT (s - 1) (periodicDeriv w₁))
        (sobolevNormT (s - 1) (periodicDeriv w₂))) * Rf ≤
        (1 + compDiffHsBoundPoly s (2 * ((s : ℝ) + Rw₁ ^ 2)) (2 * ((s : ℝ) + Rw₂ ^ 2))) *
          (1 + Rf ^ 2) :=
      mul_le_mul (add_le_add le_rfl hcomp_f) hRf_sq hRf0 (by positivity)
    exact (mul_le_mul_of_nonneg_left (hhs.trans (mul_le_mul_of_nonneg_right hmul
      (hsStarNorm_nonneg s _))) hdt0).trans_eq (by ring)
  have hsemi_1 : sobolevSeminormT s 2 (fun x ↦ v (approxChar dt (f ∘ w₁) x) -
      v (approxChar dt (f ∘ w₂) x)) ≤
      (1 + compDiffHsBoundPoly s (charDiffInner s Rf Rw₁ Rw₂) (charDiffInner s Rf Rw₁ Rw₂)) *
        V * hsStarNorm s (fun x ↦ u₁ x - u₂ x) := by
    have hmul : compDiffHsBoundPoly s (sobolevNormT (s - 1) (fun y ↦ 1 + periodicDeriv u₁ y))
        (sobolevNormT (s - 1) (fun y ↦ 1 + periodicDeriv u₂ y)) *
          wInftyNormR (s + 1) (periodicLift v) ≤
        (1 + compDiffHsBoundPoly s (charDiffInner s Rf Rw₁ Rw₂) (charDiffInner s Rf Rw₁ Rw₂)) *
          V := by
      rw [hgv]
      exact mul_le_mul_of_nonneg_right (hcomp_v.trans (le_add_of_nonneg_left zero_le_one)) hV0
    exact hsemi_v.trans (mul_le_mul_of_nonneg_right hmul (hsStarNorm_nonneg s _))
  exact (hsemi_1.trans (mul_le_mul_of_nonneg_left hs_u (mul_nonneg (by positivity) hV0))).trans_eq
    (by rw [charDiffBasePoly]; ring)

/-- Polynomial $H^s(\mathbb{T})$ perturbation estimate:
for $s \ge 2$, $\Delta t \in [0, 1]$, $f \in W^{s+1,\infty}(\mathbb{R})$,
$v \in W^{s+1,\infty}(\mathbb{T})$, and $w_1, w_2 \in H^s(\mathbb{T})$,
$\|v \circ X_{\Delta t}^1[f \circ w_1] - v \circ X_{\Delta t}^1[f \circ w_2]\|_{s,2,*} \le
  C_{\mathrm{P}7}(\|f\|_{s+1,\infty}, \|w_1\|_{s,2,*}, \|w_2\|_{s,2,*})\, \Delta t\,
    \|v\|_{s+1,\infty}\, \|w_1 - w_2\|_{s,2,*}$. -/
theorem hsStarNorm_comp_approxChar_sub_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) :
    hsStarNorm s (fun x ↦ v (approxChar dt (f ∘ w₁) x) - v (approxChar dt (f ∘ w₂) x)) ≤
      charDiffBoundPoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) * dt *
        wInftyNormT (s + 1) v * hsStarNorm s (fun x ↦ w₁ x - w₂ x) := by
  obtain ⟨hl2, hsemi⟩ := char_diff_l2_and_seminorm_bounds hs hdt0 hdt1 hf hv hw₁ hw₂
  set B := charDiffBasePoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂)
  set A := B * dt * wInftyNormT (s + 1) v
  set Dw := hsStarNorm s (fun x ↦ w₁ x - w₂ x)
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (charDiffBasePoly_pos s _ _ _).le hdt0)
    (wInftyNormT_nonneg _ _)
  have hDw0 : 0 ≤ Dw := hsStarNorm_nonneg s _
  have h_l2w : lpNormT 2 (fun x ↦ w₁ x - w₂ x) ≤ Dw := by
    simpa using sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) (hw₁.sub hw₂)
  have hl2' := hl2.trans (mul_le_mul_of_nonneg_left h_l2w hA0)
  rw [hsStarNorm_def, Real.sqrt_le_left (by
    have := (charDiffBoundPoly_pos s (wInftyNormR (s + 1) f) (hsStarNorm s w₁)
      (hsStarNorm s w₂)).le; have := wInftyNormT_nonneg (s + 1) v; positivity)]
  have hsq1 := pow_le_pow_left₀ (lpNormT_nonneg 2 _) hl2' 2
  have hsq2 := pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 _) hsemi 2
  rw [show charDiffBoundPoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) *
      dt * wInftyNormT (s + 1) v * Dw = 2 * (A * Dw) by rw [charDiffBoundPoly]; dsimp [B, A]; ring]
  nlinarith [sq_nonneg (A * Dw)]

/-- Shifted $H^s(\mathbb{T})$ perturbation estimate. -/
theorem hsStarNorm_comp_approxChar_add_sub_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂)
    (c : UnitAddCircle) :
    hsStarNorm s (fun x ↦ v (approxChar dt (f ∘ w₁) x + c) -
        v (approxChar dt (f ∘ w₂) x + c)) ≤
      charDiffBoundPoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) * dt *
        wInftyNormT (s + 1) v * hsStarNorm s (fun x ↦ w₁ x - w₂ x) := by
  simpa only [wInftyNormT_translate] using
    hsStarNorm_comp_approxChar_sub_le hs hdt0 hdt1 hf (hv.translate c) hw₁ hw₂

/-- $H^s(\mathbb{T})$ perturbation estimate in terms of $\|w_1\|_{s,2}, \|w_2\|_{s,2}$. -/
theorem hsStarNorm_comp_approxChar_sub_le_of_sobolevNormT {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w₁ w₂ : UnitAddCircle → ℝ}
    (hf : MemWInftyR (s + 1) f) (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁)
    (hw₂ : MemPeriodicHs s w₂) :
    hsStarNorm s (fun x ↦ v (approxChar dt (f ∘ w₁) x) - v (approxChar dt (f ∘ w₂) x)) ≤
      charDiffBoundPoly s (wInftyNormR (s + 1) f) (sobolevNormT s w₁) (sobolevNormT s w₂) * dt *
        wInftyNormT (s + 1) v * hsStarNorm s (fun x ↦ w₁ x - w₂ x) := by
  have hm := charDiffBoundPoly_mono s (wInftyNormR_nonneg (s + 1) f) le_rfl
    (hsStarNorm_nonneg s w₁) (hsStarNorm_le_sobolevNormT (by omega : 1 ≤ s) w₁)
    (hsStarNorm_nonneg s w₂) (hsStarNorm_le_sobolevNormT (by omega : 1 ≤ s) w₂)
  exact (hsStarNorm_comp_approxChar_sub_le hs hdt0 hdt1 hf hv hw₁ hw₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hdt0)
      (wInftyNormT_nonneg _ _)) (hsStarNorm_nonneg s _))

/-- Periodic-flux specialization of `hsStarNorm_comp_approxChar_sub_le`. -/
theorem hsStarNorm_comp_approxChar_sub_periodic_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty (s + 1) f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) :
    hsStarNorm s (fun x ↦ v (approxChar dt (periodicLift f ∘ w₁) x) -
        v (approxChar dt (periodicLift f ∘ w₂) x)) ≤
      charDiffBoundPoly s (wInftyNormT (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) * dt *
        wInftyNormT (s + 1) v * hsStarNorm s (fun x ↦ w₁ x - w₂ x) :=
  wInftyNormR_periodicLift (s + 1) f ▸
    hsStarNorm_comp_approxChar_sub_le hs hdt0 hdt1 (memWInftyR_periodicLift hf) hv hw₁ hw₂

/-- Shifted periodic-flux specialization of `hsStarNorm_comp_approxChar_sub_le`. -/
theorem hsStarNorm_comp_approxChar_add_sub_periodic_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f v w₁ w₂ : UnitAddCircle → ℝ}
    (hf : MemPeriodicWInfty (s + 1) f) (hv : MemPeriodicWInfty (s + 1) v)
    (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) (c : UnitAddCircle) :
    hsStarNorm s (fun x ↦ v (approxChar dt (periodicLift f ∘ w₁) x + c) -
        v (approxChar dt (periodicLift f ∘ w₂) x + c)) ≤
      charDiffBoundPoly s (wInftyNormT (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) * dt *
        wInftyNormT (s + 1) v * hsStarNorm s (fun x ↦ w₁ x - w₂ x) :=
  wInftyNormR_periodicLift (s + 1) f ▸
    hsStarNorm_comp_approxChar_add_sub_le hs hdt0 hdt1 (memWInftyR_periodicLift hf) hv hw₁ hw₂ c

/-- Weighted $H^s(\mathbb{T})$ perturbation estimate:
under $h \ge 0$, $0 < \Delta t \le 1$, and $h^{2s}/\Delta t \le C_{\Delta 1}$,
$\|v \circ X_{\Delta t}^1[f \circ w_1] - v \circ X_{\Delta t}^1[f \circ w_2]\|_{s,2,\Delta} \le
  C_{\mathrm{P}8}(C_{\Delta 1}, \|f\|_{s+1,\infty}, \|w_1\|_{s,2,*}, \|w_2\|_{s,2,*})\, \Delta t\,
    \|v\|_{s+1,\infty}\, \|w_1 - w_2\|_{s,2,\Delta}$. -/
theorem hsWeightedNorm_comp_approxChar_sub_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ} (hh : 0 ≤ h)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) {f : ℝ → ℝ}
    {v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f) (hv : MemPeriodicWInfty (s + 1) v)
    (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) :
    hsWeightedNorm s h dt
        (fun x ↦ v (approxChar dt (f ∘ w₁) x) - v (approxChar dt (f ∘ w₂) x)) ≤
      charDiffWeightedPoly s CΔ1 (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) *
        dt * wInftyNormT (s + 1) v * hsWeightedNorm s h dt (fun x ↦ w₁ x - w₂ x) := by
  obtain ⟨hl2, hsemi⟩ := char_diff_l2_and_seminorm_bounds hs hdt0.le hdt1 hf hv hw₁ hw₂
  set B := charDiffBasePoly s (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂)
  set A := B * dt * wInftyNormT (s + 1) v
  have hB0 : 0 ≤ B := (charDiffBasePoly_pos s _ _ _).le
  have hV0 : 0 ≤ wInftyNormT (s + 1) v := wInftyNormT_nonneg (s + 1) v
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hB0 hdt0.le) hV0
  have hC0 : 0 ≤ CΔ1 := le_trans (by positivity) hratio
  have hinner : lpNormT 2 (fun x ↦ v (approxChar dt (f ∘ w₁) x) -
        v (approxChar dt (f ∘ w₂) x)) ^ 2 +
      (h ^ (2 * s) / dt) * sobolevSeminormT s 2 (fun x ↦ v (approxChar dt (f ∘ w₁) x) -
        v (approxChar dt (f ∘ w₂) x)) ^ 2 ≤
      A ^ 2 * (lpNormT 2 (fun x ↦ w₁ x - w₂ x) ^ 2 +
        (h ^ (2 * s) / dt) * hsStarNorm s (fun x ↦ w₁ x - w₂ x) ^ 2) := by
    have hsq1 := pow_le_pow_left₀ (lpNormT_nonneg 2 _) hl2 2
    have hsq2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 _) hsemi 2)
      (by positivity : 0 ≤ h ^ (2 * s) / dt)
    linarith [show (A * lpNormT 2 (fun x ↦ w₁ x - w₂ x)) ^ 2 +
        (h ^ (2 * s) / dt) * (A * hsStarNorm s (fun x ↦ w₁ x - w₂ x)) ^ 2 =
        A ^ 2 * (lpNormT 2 (fun x ↦ w₁ x - w₂ x) ^ 2 +
          (h ^ (2 * s) / dt) * hsStarNorm s (fun x ↦ w₁ x - w₂ x) ^ 2) by ring]
  have h_le1 : hsWeightedNorm s h dt (fun x ↦ v (approxChar dt (f ∘ w₁) x) -
      v (approxChar dt (f ∘ w₂) x)) ≤ A * ((1 + CΔ1) *
      hsWeightedNorm s h dt (fun x ↦ w₁ x - w₂ x)) := by
    rw [hsWeightedNorm_def]
    exact ((Real.sqrt_le_sqrt hinner).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA0])).trans (mul_le_mul_of_nonneg_left
      (sqrt_lpNormT_sq_add_weighted_hsStarNorm_sq_le s hh hdt0 hC0 hratio _) hA0)
  have hpoly_le : B * (1 + CΔ1) ≤
      charDiffWeightedPoly s CΔ1 (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) := by
    rw [charDiffWeightedPoly_def, charDiffBoundPoly]
    exact (mul_le_mul (by linarith : B ≤ 2 * B) (by nlinarith : 1 + CΔ1 ≤ (1 + CΔ1) ^ 2)
      (by linarith) (by linarith)).trans_eq (by ring)
  exact h_le1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpoly_le hdt0.le) hV0)
    (hsWeightedNorm_nonneg s h dt _)).trans_eq' (by dsimp [A]; ring))

/-- Shifted weighted $H^s(\mathbb{T})$ perturbation estimate. -/
theorem hsWeightedNorm_comp_approxChar_add_sub_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ} (hh : 0 ≤ h)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) {f : ℝ → ℝ}
    {v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f) (hv : MemPeriodicWInfty (s + 1) v)
    (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) (c : UnitAddCircle) :
    hsWeightedNorm s h dt (fun x ↦ v (approxChar dt (f ∘ w₁) x + c) -
        v (approxChar dt (f ∘ w₂) x + c)) ≤
      charDiffWeightedPoly s CΔ1 (wInftyNormR (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) *
        dt * wInftyNormT (s + 1) v * hsWeightedNorm s h dt (fun x ↦ w₁ x - w₂ x) := by
  simpa only [wInftyNormT_translate] using
    hsWeightedNorm_comp_approxChar_sub_le hs hh hdt0 hdt1 hratio hf (hv.translate c) hw₁ hw₂

/-- Weighted $H^s(\mathbb{T})$ perturbation estimate in terms of $\|w_1\|_{s,2}, \|w_2\|_{s,2}$. -/
theorem hsWeightedNorm_comp_approxChar_sub_le_of_sobolevNormT {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ}
    (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) {f : ℝ → ℝ}
    {v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemWInftyR (s + 1) f) (hv : MemPeriodicWInfty (s + 1) v)
    (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) :
    hsWeightedNorm s h dt
        (fun x ↦ v (approxChar dt (f ∘ w₁) x) - v (approxChar dt (f ∘ w₂) x)) ≤
      charDiffWeightedPoly s CΔ1 (wInftyNormR (s + 1) f) (sobolevNormT s w₁) (sobolevNormT s w₂) *
        dt * wInftyNormT (s + 1) v * hsWeightedNorm s h dt (fun x ↦ w₁ x - w₂ x) := by
  have hm := charDiffWeightedPoly_mono s (le_trans (by positivity) hratio) le_rfl
    (wInftyNormR_nonneg (s + 1) f) le_rfl
    (hsStarNorm_nonneg s w₁) (hsStarNorm_le_sobolevNormT (by omega : 1 ≤ s) w₁)
    (hsStarNorm_nonneg s w₂) (hsStarNorm_le_sobolevNormT (by omega : 1 ≤ s) w₂)
  exact (hsWeightedNorm_comp_approxChar_sub_le hs hh hdt0 hdt1 hratio hf hv hw₁ hw₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hdt0.le)
      (wInftyNormT_nonneg _ _)) (hsWeightedNorm_nonneg s h dt _))

/-- Periodic-flux specialization of `hsWeightedNorm_comp_approxChar_sub_le`. -/
theorem hsWeightedNorm_comp_approxChar_sub_periodic_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ}
    (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    {f v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty (s + 1) f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂) :
    hsWeightedNorm s h dt (fun x ↦ v (approxChar dt (periodicLift f ∘ w₁) x) -
        v (approxChar dt (periodicLift f ∘ w₂) x)) ≤
      charDiffWeightedPoly s CΔ1 (wInftyNormT (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) *
        dt * wInftyNormT (s + 1) v * hsWeightedNorm s h dt (fun x ↦ w₁ x - w₂ x) :=
  wInftyNormR_periodicLift (s + 1) f ▸ hsWeightedNorm_comp_approxChar_sub_le hs hh hdt0 hdt1 hratio
    (memWInftyR_periodicLift hf) hv hw₁ hw₂

/-- Shifted periodic-flux specialization of `hsWeightedNorm_comp_approxChar_sub_le`. -/
theorem hsWeightedNorm_comp_approxChar_add_sub_periodic_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ}
    (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    {f v w₁ w₂ : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty (s + 1) f)
    (hv : MemPeriodicWInfty (s + 1) v) (hw₁ : MemPeriodicHs s w₁) (hw₂ : MemPeriodicHs s w₂)
    (c : UnitAddCircle) :
    hsWeightedNorm s h dt (fun x ↦ v (approxChar dt (periodicLift f ∘ w₁) x + c) -
        v (approxChar dt (periodicLift f ∘ w₂) x + c)) ≤
      charDiffWeightedPoly s CΔ1 (wInftyNormT (s + 1) f) (hsStarNorm s w₁) (hsStarNorm s w₂) *
        dt * wInftyNormT (s + 1) v * hsWeightedNorm s h dt (fun x ↦ w₁ x - w₂ x) :=
  wInftyNormR_periodicLift (s + 1) f ▸ hsWeightedNorm_comp_approxChar_add_sub_le hs hh hdt0 hdt1
    hratio (memWInftyR_periodicLift hf) hv hw₁ hw₂ c

end Papers.arxiv_2508_03455

