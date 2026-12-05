module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2503_22457.AlmostPeriodic
public import Papers.arxiv_2503_22457.JointSpectrum

/-!
# Shift-Averaging Approximation Lemmas and Twisted Intertwiners

This module formalizes Sections 4.4 and 4.5 of the paper under standard Lean axioms, constructing
the character-weighted shift-averaging operators $U_X(\chi, H)$ on $\ell^\infty(\Gamma, X)$,
establishing uniform convergence along Bohr–Bochner sequences on pure frequencies and on
$\mathrm{AP}(\Gamma, X)$, introducing twisted almost periodic functions $T_\sigma h$, and
proving the kernel equivalences for intertwiners of the shift and twisted-shift representations.

## Main declarations

- `Papers.arxiv_2503_22457.avgShiftOp`, `Papers.arxiv_2503_22457.avgShiftOp_apply`,
  `Papers.arxiv_2503_22457.norm_avgShiftOp_le_one`,
  `Papers.arxiv_2503_22457.norm_avgShiftOp_apply_le`,
  `Papers.arxiv_2503_22457.map_avgShiftOp_of_isIntertwiner`: the bounded shift-averaging
  operator $U_X(\chi, H) = \frac{1}{|H|} \sum_{\gamma \in H} \chi(\gamma) \pi_X(\gamma)$, its
  contractivity, and intertwiner equivariance.
- `Papers.arxiv_2503_22457.tendsto_avgShiftOp_charTensor`,
  `Papers.arxiv_2503_22457.tendsto_avgShiftOp_almostPeriodic`: uniform convergence of
  $U_X(\chi', H_n)(\chi \otimes a)$ and $U_X(\chi, H_n) h$ along any Bohr–Bochner sequence
  $(H_n)$.
- `Papers.arxiv_2503_22457.intertwiner_apply_eq_zero_tfae`: equivalence of $C(h) = 0$,
  $C(\chi \otimes \widehat{h}(\chi)) = 0$ for all $\chi \in \widehat{\Gamma}$, and
  $C(\sigma_\lambda(h)) = 0$ for all $\lambda$ when $C$ intertwines $\pi_X$ and $\pi_Y$.
- `Papers.arxiv_2503_22457.twistedAPSubmodule`,
  `Papers.arxiv_2503_22457.IsTwistedAlmostPeriodic`,
  `Papers.arxiv_2503_22457.twistedAPSubmodule_isClosed`,
  `Papers.arxiv_2503_22457.intertwiner_twisted_apply_eq_zero_tfae`: the closed subspace of
  twisted almost periodic functions $T_\sigma h$ and the twisted intertwiner kernel equivalence.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`
(Sections 4.4–4.5, lines 1110–1212):
- Section 4.4 (`\label{s:approx}`, lines 1110–1162): `avgShiftOp`, `avgShiftOp_apply`,
  `norm_avgShiftOp_le_one`, `norm_avgShiftOp_apply_le`, `map_avgShiftOp_of_isIntertwiner`,
  `tendsto_avgShiftOp_charTensor`, `tendsto_avgShiftOp_almostPeriodic`.
- Section 4.5 (`\label{s:intertwiners}`, lines 1166–1212):
  `intertwiner_apply_eq_zero_tfae`, `twistedAPSubmodule`,
  `IsTwistedAlmostPeriodic`, `twistedAPSubmodule_isClosed`,
  `intertwiner_twisted_apply_eq_zero_tfae`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2503_22457

/-! ### Section 4.4: Approximation Lemmas -/

section AvgShiftOp

variable (Γ : Type*) [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Character-weighted shift-averaging operator
$U_X(\chi, H) = \frac{1}{|H|} \sum_{\gamma \in H} \chi(\gamma) \pi_X(\gamma)$ on
$\ell^\infty(\Gamma, X)$ for $\chi \in \widehat{\Gamma}$ and a finite subset $H \subseteq \Gamma$.
-/
def avgShiftOp (χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ) :
    (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ X) :=
  ((H.card : ℂ)⁻¹) • ∑ γ ∈ H, (χ (Multiplicative.ofAdd γ) : ℂ) •
    shiftRep Γ X (Multiplicative.ofAdd γ)

theorem avgShiftOp_def (χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ) :
    avgShiftOp Γ X χ H =
      ((H.card : ℂ)⁻¹) • ∑ γ ∈ H, (χ (Multiplicative.ofAdd γ) : ℂ) •
        shiftRep Γ X (Multiplicative.ofAdd γ) := by rfl

variable {Γ X}

@[simp, grind =]
theorem avgShiftOp_apply (χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ)
    (f : Γ →ᵇ X) (ω : Γ) :
    avgShiftOp Γ X χ H f ω =
      ((H.card : ℂ)⁻¹) • ∑ γ ∈ H, (χ (Multiplicative.ofAdd γ) : ℂ) • f (ω - γ) := by
  rw [avgShiftOp_def, smul_apply, sum_apply, smul_apply, bcf_sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [smul_apply, smul_apply, shiftRep_apply, toAdd_ofAdd]

@[simp]
theorem avgShiftOp_empty (χ : PontryaginDual (Multiplicative Γ)) :
    avgShiftOp Γ X χ (∅ : Finset Γ) = 0 := by
  rw [avgShiftOp_def]; simp

/-- Pointwise contractivity $\|U_X(\chi, H) f\|_\infty \le \|f\|_\infty$. -/
theorem norm_avgShiftOp_apply_le (χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ)
    (f : Γ →ᵇ X) : ‖avgShiftOp Γ X χ H f‖ ≤ ‖f‖ := by
  by_cases hH : H.card = 0
  · rw [Finset.card_eq_zero.mp hH, avgShiftOp_empty, zero_apply, norm_zero]
    exact norm_nonneg f
  · have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
    rw [avgShiftOp_def, smul_apply, sum_apply, norm_smul, norm_inv, Complex.norm_natCast]
    calc ((H.card : ℝ)⁻¹) *
          ‖∑ γ ∈ H, ((χ (Multiplicative.ofAdd γ) : ℂ) •
            shiftRep Γ X (Multiplicative.ofAdd γ)) f‖
        ≤ ((H.card : ℝ)⁻¹) *
          ∑ γ ∈ H, ‖((χ (Multiplicative.ofAdd γ) : ℂ) •
            shiftRep Γ X (Multiplicative.ofAdd γ)) f‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((H.card : ℝ)⁻¹) * ∑ _γ ∈ H, ‖f‖ := by
          congr 1
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [smul_apply, norm_smul, Circle.norm_coe, one_mul, norm_shiftRep_apply]
      _ = ((H.card : ℝ)⁻¹) * ((H.card : ℝ) * ‖f‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Operator-norm contractivity $\|U_X(\chi, H)\| \le 1$. -/
theorem norm_avgShiftOp_le_one (χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ) :
    ‖avgShiftOp Γ X χ H‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_avgShiftOp_apply_le χ H f

/-- Intertwiners between $\pi_X$ and $\pi_Y$ commute with the shift-averaging operators
$U_X(\chi, H)$ and $U_Y(\chi, H)$. -/
theorem map_avgShiftOp_of_isIntertwiner {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)} (hC : IsIntertwiner (shiftRep Γ X) (shiftRep Γ Y) C)
    (χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ) (f : Γ →ᵇ X) :
    C (avgShiftOp Γ X χ H f) = avgShiftOp Γ Y χ H (C f) := by
  rw [avgShiftOp_def, avgShiftOp_def, smul_apply, smul_apply, sum_apply, sum_apply, map_smul,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [smul_apply, smul_apply, map_smul]
  congr 1
  exact DFunLike.congr_fun ((isIntertwiner_iff.mp hC) (Multiplicative.ofAdd γ)) f

/-- Action of $U_X(\chi', H)$ on a pure frequency $\chi \otimes a$ scales $\chi \otimes a$ by the
character average $\frac{1}{|H|} \sum_{\gamma \in H} \chi'(\gamma)\overline{\chi(\gamma)}$. -/
theorem avgShiftOp_charTensor (χ' χ : PontryaginDual (Multiplicative Γ)) (H : Finset Γ) (a : X) :
    avgShiftOp Γ X χ' H (charTensor χ a) =
      (((H.card : ℝ)⁻¹ • ∑ γ ∈ H, ((χ' * χ⁻¹) (Multiplicative.ofAdd γ) : ℂ))) •
        charTensor χ a := by
  ext ω
  rw [avgShiftOp_apply, smul_apply, charTensor_apply]
  have hsum :
      ∑ γ ∈ H, (χ' (Multiplicative.ofAdd γ) : ℂ) • charTensor χ a (ω - γ) =
        (∑ γ ∈ H, ((χ' * χ⁻¹) (Multiplicative.ofAdd γ) : ℂ)) •
          ((χ (Multiplicative.ofAdd ω) : ℂ) • a) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [charTensor_apply, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [ofAdd_sub, map_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
      PontryaginDual.mul_apply, Circle.coe_mul, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]
    ring
  rw [hsum, ← smul_assoc, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- Uniform convergence of $U_X(\chi', H_n)(\chi \otimes a)$ to $\chi \otimes a$ when
$\chi' = \chi$ and to $0$ otherwise, along any Bohr–Bochner sequence $(H_n)$. -/
theorem tendsto_avgShiftOp_charTensor {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (χ' χ : PontryaginDual (Multiplicative Γ)) (a : X) [Decidable (χ' = χ)] :
    Tendsto (fun n ↦ avgShiftOp Γ X χ' (H n) (charTensor χ a))
      atTop (𝓝 (if χ' = χ then charTensor χ a else 0)) := by
  classical
  have htend : Tendsto
      (fun n ↦ (((H n).card : ℝ)⁻¹ •
        ∑ γ ∈ H n, ((χ' * χ⁻¹) (Multiplicative.ofAdd γ) : ℂ)) • charTensor χ a)
      atTop (𝓝 ((if χ' * χ⁻¹ = 1 then (1 : ℂ) else 0) • charTensor χ a)) :=
    (tendsto_bohrBochner_avg_char hH (χ' * χ⁻¹)).smul_const (charTensor χ a)
  simp_rw [← avgShiftOp_charTensor] at htend
  have hiff : χ' * χ⁻¹ = 1 ↔ χ' = χ := mul_inv_eq_one
  by_cases h : χ' = χ
  · have h1 : χ' * χ⁻¹ = 1 := hiff.mpr h
    simpa [h, h1] using htend
  · have h1 : χ' * χ⁻¹ ≠ 1 := fun h0 ↦ h (hiff.mp h0)
    simpa [h, h1] using htend

end AvgShiftOp

section AvgShiftOpHilbert

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

private lemma tendsto_avgShiftOp_vecTrigPoly {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (χ : PontryaginDual (Multiplicative Γ)) {p : Γ →ᵇ X} (hp : IsVecTrigPoly p) :
    Tendsto (fun n ↦ avgShiftOp Γ X χ (H n) p)
      atTop (𝓝 (charTensor χ (apFourierCoeff ⟨p, hp.isVecAlmostPeriodic⟩ χ))) := by
  classical
  rcases (isVecTrigPoly_iff_exists_sum p).mp hp with ⟨m, ψ, a, rfl⟩
  have hp_sub : (⟨∑ k, charTensor (ψ k) (a k), hp.isVecAlmostPeriodic⟩ :
      almostPeriodicSubmodule Γ X) = ∑ k, charVecAP (ψ k) (a k) := by
    ext γ; simp [charVecAP_def]
  have hfour_sum : ∀ s : Finset (Fin m),
      apFourierCoeff (∑ k ∈ s, charVecAP (ψ k) (a k)) χ =
        ∑ k ∈ s, if ψ k = χ then a k else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, apFourierCoeff_add, apFourierCoeff_charVecAP, ih,
        Finset.sum_insert hk]
  have hlim : charTensor χ (apFourierCoeff ⟨∑ k, charTensor (ψ k) (a k),
        hp.isVecAlmostPeriodic⟩ χ) =
      ∑ k : Fin m, if χ = ψ k then charTensor (ψ k) (a k) else 0 := by
    rw [hp_sub, hfour_sum Finset.univ]
    have hct_sum : ∀ s : Finset (Fin m),
        charTensor χ (∑ k ∈ s, if ψ k = χ then a k else 0) =
          ∑ k ∈ s, if χ = ψ k then charTensor (ψ k) (a k) else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, charTensor_add, ih, Finset.sum_insert hk]
        congr 1
        by_cases hψ : ψ k = χ
        · subst hψ; simp
        · have hne : χ ≠ ψ k := Ne.symm hψ
          simp [hψ, hne]
    exact hct_sum Finset.univ
  have hfun : (fun n ↦ avgShiftOp Γ X χ (H n) (∑ k : Fin m, charTensor (ψ k) (a k))) =
      fun n ↦ ∑ k : Fin m, avgShiftOp Γ X χ (H n) (charTensor (ψ k) (a k)) :=
    funext fun n ↦ map_sum (avgShiftOp Γ X χ (H n)) _ _
  rw [hfun, hlim]
  exact tendsto_finsetSum _ fun k _ ↦ tendsto_avgShiftOp_charTensor hH χ (ψ k) (a k)

/-- Uniform convergence of $U_X(\chi, H_n) h$ to $\chi \otimes \widehat{h}(\chi)$ for every
$h \in \mathrm{AP}(\Gamma, X)$, $\chi \in \widehat{\Gamma}$, and Bohr–Bochner sequence $(H_n)$.
-/
theorem tendsto_avgShiftOp_almostPeriodic {H : ℕ → Finset Γ} (hH : IsBohrBochnerSeq H)
    (h : almostPeriodicSubmodule Γ X) (χ : PontryaginDual (Multiplicative Γ)) :
    Tendsto (fun n ↦ avgShiftOp Γ X χ (H n) (h : Γ →ᵇ X))
      atTop (𝓝 (charTensor χ (apFourierCoeff h χ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp, hhp⟩ :=
    (isVecAlmostPeriodic_iff_forall_approx h.1).mp h.2 (ε / 3) (by positivity)
  let pAP : almostPeriodicSubmodule Γ X := ⟨p, hp.isVecAlmostPeriodic⟩
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_avgShiftOp_vecTrigPoly hH χ hp) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hd1 : ‖avgShiftOp Γ X χ (H n) h.1 - avgShiftOp Γ X χ (H n) p‖ < ε / 3 := by
    rw [← map_sub]
    exact lt_of_le_of_lt (norm_avgShiftOp_apply_le χ (H n) (h.1 - p)) hhp
  have hd2 : ‖avgShiftOp Γ X χ (H n) p - charTensor χ (apFourierCoeff pAP χ)‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have hd3 : ‖charTensor χ (apFourierCoeff pAP χ) - charTensor χ (apFourierCoeff h χ)‖ < ε / 3 := by
    rw [← charTensor_sub, ← apFourierCoeff_sub, norm_charTensor]
    refine lt_of_le_of_lt (norm_apFourierCoeff_le (pAP - h) χ) ?_
    change ‖p - h.1‖ < ε / 3
    rwa [norm_sub_rev]
  have hsplit : avgShiftOp Γ X χ (H n) h.1 - charTensor χ (apFourierCoeff h χ) =
      (avgShiftOp Γ X χ (H n) h.1 - avgShiftOp Γ X χ (H n) p +
        (avgShiftOp Γ X χ (H n) p - charTensor χ (apFourierCoeff pAP χ))) +
        (charTensor χ (apFourierCoeff pAP χ) - charTensor χ (apFourierCoeff h χ)) := by
    abel
  rw [hsplit]
  have htri1 := norm_add_le
    (avgShiftOp Γ X χ (H n) h.1 - avgShiftOp Γ X χ (H n) p +
      (avgShiftOp Γ X χ (H n) p - charTensor χ (apFourierCoeff pAP χ)))
    (charTensor χ (apFourierCoeff pAP χ) - charTensor χ (apFourierCoeff h χ))
  have htri2 := norm_add_le
    (avgShiftOp Γ X χ (H n) h.1 - avgShiftOp Γ X χ (H n) p)
    (avgShiftOp Γ X χ (H n) p - charTensor χ (apFourierCoeff pAP χ))
  linarith

end AvgShiftOpHilbert

/-! ### Section 4.5: Intertwiners and Twisted Almost Periodic Functions -/

section Intertwiners

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- For an intertwiner $C$ between $\pi_X$ and $\pi_Y$ and $h \in \mathrm{AP}(\Gamma, X)$, the
vanishing of $C(h)$, the vanishing of $C(\chi \otimes \widehat{h}(\chi))$ for all
$\chi \in \widehat{\Gamma}$, and the vanishing of $C(\sigma_\lambda(h))$ for all Bochner–Fejér
indices $\lambda$ are equivalent. -/
theorem intertwiner_apply_eq_zero_tfae [Countable Γ] (h : almostPeriodicSubmodule Γ X)
    {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)} (hC : IsIntertwiner (shiftRep Γ X) (shiftRep Γ Y) C) :
    List.TFAE
      [ C (h : Γ →ᵇ X) = 0,
        ∀ χ : PontryaginDual (Multiplicative Γ), C (charTensor χ (apFourierCoeff h χ)) = 0,
        ∀ idx : BochnerFejerIndex Γ,
          C ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X) = 0 ] := by
  tfae_have 1 → 2 := by
    intro hCh χ
    obtain ⟨H, hH⟩ := exists_isBohrBochnerSeq (Γ := Γ)
    have htend : Tendsto (fun n ↦ C (avgShiftOp Γ X χ (H n) (h : Γ →ᵇ X)))
        atTop (𝓝 (C (charTensor χ (apFourierCoeff h χ)))) :=
      (C.continuous.tendsto _).comp (tendsto_avgShiftOp_almostPeriodic hH h χ)
    have hzero : (fun n ↦ C (avgShiftOp Γ X χ (H n) (h : Γ →ᵇ X))) = fun _ ↦ 0 := by
      ext n
      rw [map_avgShiftOp_of_isIntertwiner hC, hCh, map_zero]
    rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  tfae_have 2 → 3 := by
    intro hχ idx
    obtain ⟨N, a, χ, -, hpoly⟩ := bochnerFejerPoly_eq_sum idx
    rw [hpoly h, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, hχ (χ k), smul_zero]
  tfae_have 3 → 1 := by
    intro hbf
    have htend : Tendsto
        (fun idx : BochnerFejerIndex Γ ↦
          C ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X))
        atTop (𝓝 (C (h : Γ →ᵇ X))) :=
      (C.continuous.tendsto _).comp
        ((continuous_subtype_val.tendsto _).comp (tendsto_bochnerFejerPoly h))
    have hzero : (fun idx : BochnerFejerIndex Γ ↦
        C ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X)) = fun _ ↦ 0 :=
      funext hbf
    rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  tfae_finish

theorem intertwiner_apply_eq_zero_iff_forall_charTensor [Countable Γ]
    (h : almostPeriodicSubmodule Γ X) {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)}
    (hC : IsIntertwiner (shiftRep Γ X) (shiftRep Γ Y) C) :
    C (h : Γ →ᵇ X) = 0 ↔
      ∀ χ : PontryaginDual (Multiplicative Γ), C (charTensor χ (apFourierCoeff h χ)) = 0 :=
  (intertwiner_apply_eq_zero_tfae h hC).out 1 2

theorem intertwiner_apply_eq_zero_iff_forall_bochnerFejerPoly [Countable Γ]
    (h : almostPeriodicSubmodule Γ X) {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)}
    (hC : IsIntertwiner (shiftRep Γ X) (shiftRep Γ Y) C) :
    C (h : Γ →ᵇ X) = 0 ↔
      ∀ idx : BochnerFejerIndex Γ,
        C ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X) = 0 :=
  (intertwiner_apply_eq_zero_tfae h hC).out 1 3

theorem intertwiner_forall_charTensor_iff_forall_bochnerFejerPoly [Countable Γ]
    (h : almostPeriodicSubmodule Γ X) {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)}
    (hC : IsIntertwiner (shiftRep Γ X) (shiftRep Γ Y) C) :
    (∀ χ : PontryaginDual (Multiplicative Γ), C (charTensor χ (apFourierCoeff h χ)) = 0) ↔
      ∀ idx : BochnerFejerIndex Γ,
        C ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X) = 0 :=
  (intertwiner_apply_eq_zero_tfae h hC).out 2 3

end Intertwiners

section TwistedAlmostPeriodic

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The $\mathbb{C}$-submodule of $\sigma$-twisted almost periodic functions
$T_\sigma(\mathrm{AP}(\Gamma, X)) \subseteq \ell^\infty(\Gamma, X)$ for a linear-isometry
representation $\sigma : \Gamma \to U(X)$. -/
def twistedAPSubmodule (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) : Submodule ℂ (Γ →ᵇ X) :=
  (almostPeriodicSubmodule Γ X).map (twistIso σ).toLinearEquiv.toLinearMap

theorem twistedAPSubmodule_def (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) :
    twistedAPSubmodule σ =
      (almostPeriodicSubmodule Γ X).map (twistIso σ).toLinearEquiv.toLinearMap := by rfl

/-- Predicate stating that $f \in \ell^\infty(\Gamma, X)$ is a $\sigma$-twisted almost periodic
function, i.e., $f = T_\sigma h$ for some $h \in \mathrm{AP}(\Gamma, X)$. -/
abbrev IsTwistedAlmostPeriodic (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (f : Γ →ᵇ X) : Prop :=
  f ∈ twistedAPSubmodule σ

theorem isTwistedAlmostPeriodic_def (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (f : Γ →ᵇ X) :
    IsTwistedAlmostPeriodic σ f ↔ f ∈ twistedAPSubmodule σ := Iff.rfl

theorem mem_twistedAPSubmodule_iff (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (f : Γ →ᵇ X) :
    f ∈ twistedAPSubmodule σ ↔ ∃ h : almostPeriodicSubmodule Γ X, twistIso σ (h : Γ →ᵇ X) = f := by
  rw [twistedAPSubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h.1, h.2, rfl⟩

theorem mem_twistedAPSubmodule_iff_symm_mem (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (f : Γ →ᵇ X) :
    f ∈ twistedAPSubmodule σ ↔ (twistIso σ).symm f ∈ almostPeriodicSubmodule Γ X := by
  rw [mem_twistedAPSubmodule_iff]
  constructor
  · rintro ⟨h, rfl⟩
    simp
  · intro hf
    exact ⟨⟨(twistIso σ).symm f, hf⟩, (twistIso σ).apply_symm_apply f⟩

theorem twistIso_mem_twistedAPSubmodule (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X))
    (h : almostPeriodicSubmodule Γ X) :
    twistIso σ (h : Γ →ᵇ X) ∈ twistedAPSubmodule σ :=
  (mem_twistedAPSubmodule_iff σ _).mpr ⟨h, rfl⟩

@[simp, grind =]
theorem twistIso_mem_twistedAPSubmodule_iff (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (f : Γ →ᵇ X) :
    twistIso σ f ∈ twistedAPSubmodule σ ↔ f ∈ almostPeriodicSubmodule Γ X := by
  rw [mem_twistedAPSubmodule_iff_symm_mem, LinearIsometryEquiv.symm_apply_apply]

/-- The twisted almost periodic subspace $T_\sigma(\mathrm{AP}(\Gamma, X))$ is closed in
$\ell^\infty(\Gamma, X)$. -/
theorem twistedAPSubmodule_isClosed (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) :
    IsClosed (twistedAPSubmodule σ : Set (Γ →ᵇ X)) := by
  have hpre : (twistedAPSubmodule σ : Set (Γ →ᵇ X)) =
      (twistIso σ).symm ⁻¹' (almostPeriodicSubmodule Γ X : Set (Γ →ᵇ X)) := by
    ext f
    exact mem_twistedAPSubmodule_iff_symm_mem σ f
  rw [hpre]
  exact isClosed_closure.preimage (twistIso σ).symm.continuous

instance instCompleteSpaceTwistedAPSubmodule [CompleteSpace X]
    (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) :
    CompleteSpace (twistedAPSubmodule σ) :=
  (twistedAPSubmodule_isClosed σ).completeSpace_coe

instance instCompleteSpaceTwistedAPSubmoduleFiniteDimensional [FiniteDimensional ℂ X]
    (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) :
    CompleteSpace (twistedAPSubmodule σ) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  infer_instance

end TwistedAlmostPeriodic

section TwistedIntertwiners

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- For an intertwiner $C$ between the twisted shift representation $\pi_{X,\sigma}$ and $\pi_Y$,
and $h \in \mathrm{AP}(\Gamma, X)$, the vanishing of $C(T_\sigma h)$, the vanishing of
$C(T_\sigma(\chi \otimes \widehat{h}(\chi)))$ for all $\chi \in \widehat{\Gamma}$, and the
vanishing of $C(T_\sigma(\sigma_\lambda(h)))$ for all Bochner–Fejér indices $\lambda$ are
equivalent. -/
theorem intertwiner_twisted_apply_eq_zero_tfae [Countable Γ]
    (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (h : almostPeriodicSubmodule Γ X)
    {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)} (hC : IsIntertwiner (twistedShiftRep σ) (shiftRep Γ Y) C) :
    List.TFAE
      [ C (twistIso σ (h : Γ →ᵇ X)) = 0,
        ∀ χ : PontryaginDual (Multiplicative Γ),
          C (twistIso σ (charTensor χ (apFourierCoeff h χ))) = 0,
        ∀ idx : BochnerFejerIndex Γ,
          C (twistIso σ ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X)) = 0 ] :=
  intertwiner_apply_eq_zero_tfae h ((isIntertwiner_twistedShiftRep_shiftRep_iff σ C).mp hC)

theorem intertwiner_twisted_apply_eq_zero_iff_forall_charTensor [Countable Γ]
    (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (h : almostPeriodicSubmodule Γ X)
    {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)} (hC : IsIntertwiner (twistedShiftRep σ) (shiftRep Γ Y) C) :
    C (twistIso σ (h : Γ →ᵇ X)) = 0 ↔
      ∀ χ : PontryaginDual (Multiplicative Γ),
        C (twistIso σ (charTensor χ (apFourierCoeff h χ))) = 0 :=
  (intertwiner_twisted_apply_eq_zero_tfae σ h hC).out 1 2

theorem intertwiner_twisted_apply_eq_zero_iff_forall_bochnerFejerPoly [Countable Γ]
    (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (h : almostPeriodicSubmodule Γ X)
    {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)} (hC : IsIntertwiner (twistedShiftRep σ) (shiftRep Γ Y) C) :
    C (twistIso σ (h : Γ →ᵇ X)) = 0 ↔
      ∀ idx : BochnerFejerIndex Γ,
        C (twistIso σ ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X)) = 0 :=
  (intertwiner_twisted_apply_eq_zero_tfae σ h hC).out 1 3

theorem intertwiner_twisted_forall_charTensor_iff_forall_bochnerFejerPoly [Countable Γ]
    (σ : Multiplicative Γ →* (X ≃ₗᵢ[ℂ] X)) (h : almostPeriodicSubmodule Γ X)
    {C : (Γ →ᵇ X) →L[ℂ] (Γ →ᵇ Y)} (hC : IsIntertwiner (twistedShiftRep σ) (shiftRep Γ Y) C) :
    (∀ χ : PontryaginDual (Multiplicative Γ),
        C (twistIso σ (charTensor χ (apFourierCoeff h χ))) = 0) ↔
      ∀ idx : BochnerFejerIndex Γ,
        C (twistIso σ ((bochnerFejerPoly idx h : almostPeriodicSubmodule Γ X) : Γ →ᵇ X)) = 0 :=
  (intertwiner_twisted_apply_eq_zero_tfae σ h hC).out 2 3

end TwistedIntertwiners

end Papers.arxiv_2503_22457
