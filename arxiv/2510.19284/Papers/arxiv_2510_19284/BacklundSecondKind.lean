module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.BacklundSecondCompatibility

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2nd-Kind Bäcklund Transformation and Bianchi–Darboux Reduction

Formalization of the 2nd-kind Bäcklund transformation and Example 5.3 in Section 5
(`\label{sec:Backlund}`, `main.tex:764-912`) of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Theorem 5.2 (`\label{thm:main2_2nd}`, `main.tex:764-783`)**:
   preservation of the 2nd-kind representation and governing PDE system `GoverningSecondKind`
   under the Bäcklund transformation (`thm_main2_2nd`).
2. **Example 5.3 (`main.tex:860-912`)**:
   the classical Bianchi–Darboux transformation for constant mean curvature / isothermic surfaces
   (`ξ = 0, h = 1`), giving `e^{\xi'} = h' = 1` and `e^{\alpha'} = -(\varphi / \sigma) e^{-\alpha}`
   (`bianchi_darboux_cmc_reduction`).

## Main declarations

- `Papers.arxiv_2510_19284.thm_main2_2nd`,
  `Papers.arxiv_2510_19284.bianchi_darboux_cmc_reduction`.

## Source correspondence

- `main.tex` (`\label{thm:main2_2nd}`, Example 5.3).

## Formalization Notes

- `main.tex:777` (Theorem 5.2): prints `A_2' = \sin\alpha' - h'\cosh\alpha'` instead of
  `A_2' = \sin\alpha' - h'\cos\alpha'`.
- `main.tex:873, 896` (Example 5.3): prints `+\overline{m}e^\alpha \sigma` instead of
  `-\overline{m}e^\alpha \sigma` in `\lambda_x` and `\mu_y`, and `+\cosh\alpha\,\omega` instead of
  `-\cosh\alpha\,\omega` in `\mu_y`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Theorem 5.2: PDE preservation for the 2nd kind -/

/-- **Theorem 5.2 (`\label{thm:main2_2nd}`, `main.tex:764-783`)**:
For a `C²` solution `(h, α, ξ)` of the 2nd-kind governing system `GoverningSecondKind` and a `C²`
solution `(\lambda, \mu, \omega, \varphi, \chi)` of the scalar Lax pair `\eqref{eq:Lax_pair}`
satisfying `\lambda^2 + \mu^2 + \omega^2 - 2m\omega\chi + m q_n \varphi^2 = 0`, the
Bäcklund-transformed coefficients `A_1', A_2', H_\circ', K_\circ'` take the 2nd-kind form
(`A_2' = \sin\alpha' - h'\cos\alpha'`, cf. `README.md#formalization-notes` §3) and the transformed
potentials
`(h', \alpha', \xi')` again solve `GoverningSecondKind U h' α' ξ'`. -/
theorem thm_main2_2nd {U : Set Plane2} {q_n m : ℝ}
    {h α ξ lam mu om phi chi : Plane2 → ℝ}
    (hU : IsOpen U) (hm : m ≠ 0)
    (hh : ContDiffOn ℝ 2 h U) (hα : ContDiffOn ℝ 2 α U) (hξ : ContDiffOn ℝ 2 ξ U)
    (hlam : ContDiffOn ℝ 2 lam U) (hmu : ContDiffOn ℝ 2 mu U)
    (hom : ContDiffOn ℝ 2 om U) (hphi : ContDiffOn ℝ 2 phi U) (hchi : ContDiffOn ℝ 2 chi U)
    (hsin_α : ∀ pt ∈ U, Real.sin (α pt) ≠ 0)
    (hcos_α : ∀ pt ∈ U, Real.cos (α pt) ≠ 0)
    (hom_ne : ∀ pt ∈ U, om pt ≠ 0)
    (hnu_ne : ∀ pt ∈ U, backlundNu q_n (om pt) (phi pt) (chi pt) ≠ 0)
    (ht_pos : ∀ pt ∈ U, 0 < (q_n / 2) * (om pt / backlundNu q_n (om pt) (phi pt) (chi pt)) *
      Real.exp (-ξ pt) * (1 + backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2))
    (hsin_α' : ∀ pt ∈ U,
      Real.sin (backlundSecondKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0)
    (hcos_α' : ∀ pt ∈ U,
      Real.cos (backlundSecondKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0)
    (hgov : GoverningSecondKind U h α ξ)
    (hlax : ScalarLaxPair U q_n m
      (fun z ↦ -partialY α z - partialY ξ z * (Real.sin (α z) / Real.cos (α z)))
      (fun z ↦ partialX α z - partialX ξ z * (Real.cos (α z) / Real.sin (α z)))
      (fun z ↦ Real.cos (α z) + h z * Real.sin (α z))
      (fun z ↦ Real.sin (α z) - h z * Real.cos (α z))
      (fun z ↦ -(q_n / 2) * Real.exp (-ξ z) *
        ((1 - h z ^ 2) * Real.sin (α z) - 2 * h z * Real.cos (α z)))
      (fun z ↦ (q_n / 2) * Real.exp (-ξ z) *
        ((1 - h z ^ 2) * Real.cos (α z) + 2 * h z * Real.sin (α z)))
      (fun z ↦ Real.exp (ξ z) * Real.sin (α z))
      (fun z ↦ -Real.exp (ξ z) * Real.cos (α z))
      lam mu om phi chi)
    (hinv : ∀ pt ∈ U, scalarLaxPairInvariant q_n m (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0) :
    let nu : Plane2 → ℝ := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let ξ' : Plane2 → ℝ := fun z ↦ backlundSecondKindXi q_n (h z) (ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundSecondKindAlpha (h z) (α z) (ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundSecondKindH q_n (h z) (ξ z) (om z) (phi z) (chi z)
    (∀ pt ∈ U,
      let H₀ := Real.exp (ξ pt) * Real.sin (α pt)
      let K₀ := -Real.exp (ξ pt) * Real.cos (α pt)
      let A₁ := Real.cos (α pt) + h pt * Real.sin (α pt)
      let A₂ := Real.sin (α pt) - h pt * Real.cos (α pt)
      let A₁b := -(q_n / 2) * Real.exp (-ξ pt) *
        ((1 - h pt ^ 2) * Real.sin (α pt) - 2 * h pt * Real.cos (α pt))
      let A₂b := (q_n / 2) * Real.exp (-ξ pt) *
        ((1 - h pt ^ 2) * Real.cos (α pt) + 2 * h pt * Real.sin (α pt))
      let H := backlundAuxH q_n m H₀ A₁ A₁b (om pt) (phi pt) (nu pt)
      let K := backlundAuxK q_n m K₀ A₂ A₂b (om pt) (phi pt) (nu pt)
      backlundA₁ A₁ H m (om pt) (phi pt) (nu pt) = Real.cos (α' pt) + h' pt * Real.sin (α' pt) ∧
      backlundA₂ A₂ K m (om pt) (phi pt) (nu pt) = Real.sin (α' pt) - h' pt * Real.cos (α' pt) ∧
      backlundH₀ H₀ H m (nu pt) = Real.exp (ξ' pt) * Real.sin (α' pt) ∧
      backlundK₀ K₀ K m (nu pt) = -Real.exp (ξ' pt) * Real.cos (α' pt)) ∧
    GoverningSecondKind U h' α' ξ' := by
  dsimp only
  refine ⟨fun pt hpt ↦ ?_, ?_⟩
  · obtain ⟨_, _, _, _, hA₁', hA₂', hH₀', hK₀'⟩ :=
      thm_main2_2nd_algebra hm (hom_ne pt hpt) (hnu_ne pt hpt) (ht_pos pt hpt)
    exact ⟨hA₁', hA₂', hH₀', hK₀'⟩
  · let t : Plane2 → ℝ := fun z ↦ backlundFirstKindT (h z) (ξ z) (om z) (phi z)
    let nu : Plane2 → ℝ := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let ξ' : Plane2 → ℝ := fun z ↦ backlundSecondKindXi q_n (h z) (ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundSecondKindAlpha (h z) (α z) (ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundSecondKindH q_n (h z) (ξ z) (om z) (phi z) (chi z)
    change GoverningSecondKind U h' α' ξ'
    rw [GoverningSecondKind_def] at hgov ⊢
    rw [ScalarLaxPair_def] at hlax
    have h1_add_t2_pos : ∀ z : Plane2, 0 < 1 + t z ^ 2 := fun _ ↦ by positivity
    have h1_add_t2_ne : ∀ z : Plane2, 1 + t z ^ 2 ≠ 0 := fun z ↦ (h1_add_t2_pos z).ne'
    have hsin_α'_rat : ∀ z : Plane2,
        Real.sin (α' z) = ((1 - t z ^ 2) * Real.sin (α z) - 2 * t z * Real.cos (α z)) /
          (1 + t z ^ 2) := fun z ↦
      (backlundSecondKind_sin_cos_alpha' (h := h z) (α := α z) (ξ := ξ z)
        (om := om z) (phi := phi z)).1
    have hcos_α'_rat : ∀ z : Plane2,
        Real.cos (α' z) = ((1 - t z ^ 2) * Real.cos (α z) + 2 * t z * Real.sin (α z)) /
          (1 + t z ^ 2) := fun z ↦
      (backlundSecondKind_sin_cos_alpha' (h := h z) (α := α z) (ξ := ξ z)
        (om := om z) (phi := phi z)).2
    have ht_diff : ∀ z ∈ U, DifferentiableAt ℝ t z := fun z hz ↦ by
      have hUz := hU.mem_nhds hz
      rw [show t = fun w ↦ h w - (phi w / om w) * Real.exp (ξ w) from
        funext fun w ↦ backlundFirstKindT_def _ _ _ _]
      exact ((hh.contDiffAt hUz).differentiableAt (by simp)).sub
        ((differentiableAt_fun_div ((hphi.contDiffAt hUz).differentiableAt (by simp))
          ((hom.contDiffAt hUz).differentiableAt (by simp)) (hom_ne z hz)).mul
          (Real.differentiable_exp.differentiableAt.comp z
            ((hξ.contDiffAt hUz).differentiableAt (by simp))))
    have hnu_diff : ∀ z ∈ U, DifferentiableAt ℝ nu z := fun z hz ↦ by
      have hUz := hU.mem_nhds hz
      rw [show nu = fun w ↦ chi w - q_n * phi w ^ 2 / (2 * om w) from
        funext fun w ↦ backlundNu_def _ _ _ _]
      exact ((hchi.contDiffAt hUz).differentiableAt (by simp)).sub (differentiableAt_fun_div
        ((((hphi.contDiffAt hUz).differentiableAt (by simp)).pow 2).const_mul q_n)
        (((hom.contDiffAt hUz).differentiableAt (by simp)).const_mul 2)
        (mul_ne_zero two_ne_zero (hom_ne z hz)))
    have hξ'_diff : ∀ z ∈ U, DifferentiableAt ℝ ξ' z := fun z hz ↦ by
      have hUz := hU.mem_nhds hz
      rw [show ξ' = fun w ↦ Real.log ((q_n / 2) * (om w / nu w) * Real.exp (-ξ w) *
          (1 + t w ^ 2)) from funext fun w ↦ backlundSecondKindXi_def _ _ _ _ _ _]
      have harg_d := ((((differentiableAt_fun_div ((hom.contDiffAt hUz).differentiableAt (by simp))
          (hnu_diff z hz) (hnu_ne z hz)).const_mul (q_n / 2)).mul
        (Real.differentiable_exp.differentiableAt.comp z
          ((hξ.contDiffAt hUz).differentiableAt (by simp)).neg)).mul
        ((differentiableAt_const (1 : ℝ)).add ((ht_diff z hz).pow 2)))
      exact (Real.differentiableAt_log (ht_pos z hz).ne').comp z harg_d
    have hα'_diff : ∀ z ∈ U, DifferentiableAt ℝ α' z := fun z hz ↦ by
      have hUz := hU.mem_nhds hz
      rw [show α' = fun w ↦ α w - 2 * Real.arctan (t w) from
        funext fun w ↦ backlundSecondKindAlpha_def _ _ _ _ _]
      exact ((hα.contDiffAt hUz).differentiableAt (by simp)).sub
        ((Real.differentiable_arctan.differentiableAt.comp z (ht_diff z hz)).const_mul 2)
    have htx_eq : ∀ z ∈ U,
        partialX t z = (t z + Real.cos (α z) / Real.sin (α z)) * partialX ξ z -
          (lam z / om z) * Real.exp (ξ z) * (Real.cos (α z) + t z * Real.sin (α z)) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hh_d := (hh.contDiffAt hUz).differentiableAt (by simp)
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      obtain ⟨hhx, _, _, _⟩ := hgov z hz
      obtain ⟨⟨_, _, hox, hpx, _⟩, _⟩ := hlax z hz
      have homz := hom_ne z hz; have hsin := hsin_α z hz
      have hd_div := differentiableAt_fun_div hphi_d hom_d homz
      have hd_exp := Real.differentiable_exp.differentiableAt.comp z hξ_d
      rw [show t = fun w ↦ h w - (phi w / om w) * Real.exp (ξ w) from
          funext fun w ↦ backlundFirstKindT_def _ _ _ _,
        partialX_sub (f := h) (g := fun w ↦ (phi w / om w) * Real.exp (ξ w))
          hh_d (hd_div.mul hd_exp),
        partialX_mul (f := fun w ↦ phi w / om w) (g := fun w ↦ Real.exp (ξ w)) hd_div hd_exp,
        partialX_div hphi_d hom_d homz, partialX_exp hξ_d, hhx, hpx, hox]
      field_simp [hsin, homz]; ring
    have hty_eq : ∀ z ∈ U,
        partialY t z = (t z - Real.sin (α z) / Real.cos (α z)) * partialY ξ z -
          (mu z / om z) * Real.exp (ξ z) * (Real.sin (α z) - t z * Real.cos (α z)) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hh_d := (hh.contDiffAt hUz).differentiableAt (by simp)
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      obtain ⟨_, hhy, _, _⟩ := hgov z hz
      obtain ⟨_, ⟨_, _, hoy, hpy, _⟩⟩ := hlax z hz
      have homz := hom_ne z hz; have hcos := hcos_α z hz
      have hd_div := differentiableAt_fun_div hphi_d hom_d homz
      have hd_exp := Real.differentiable_exp.differentiableAt.comp z hξ_d
      rw [show t = fun w ↦ h w - (phi w / om w) * Real.exp (ξ w) from
          funext fun w ↦ backlundFirstKindT_def _ _ _ _,
        partialY_sub (f := h) (g := fun w ↦ (phi w / om w) * Real.exp (ξ w))
          hh_d (hd_div.mul hd_exp),
        partialY_mul (f := fun w ↦ phi w / om w) (g := fun w ↦ Real.exp (ξ w)) hd_div hd_exp,
        partialY_div hphi_d hom_d homz, partialY_exp hξ_d, hhy, hpy, hoy]
      field_simp [hcos, homz]; ring
    have hxip_x_eq : ∀ z ∈ U,
        partialX ξ' z = (Real.exp (ξ z) * Real.sin (α z) +
          Real.exp (ξ' z) * Real.sin (α' z)) * (lam z / om z) -
          partialX ξ z + 2 * t z * partialX t z / (1 + t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      have hchi_d := (hchi.contDiffAt hUz).differentiableAt (by simp)
      have htd := ht_diff z hz; have hnud := hnu_diff z hz
      obtain ⟨⟨_, _, hox, hpx, hcx⟩, _⟩ := hlax z hz
      obtain ⟨_, _, hH_val, _, _, _, _, _⟩ :=
        thm_main2_2nd_algebra hm (hom_ne z hz) (hnu_ne z hz) (ht_pos z hz)
      have homz := hom_ne z hz; have hnuz : nu z ≠ 0 := hnu_ne z hz
      have ht2n := h1_add_t2_ne z; have h2om : 2 * om z ≠ 0 := mul_ne_zero two_ne_zero homz
      have hnux : partialX nu z =
          -(lam z / om z) * nu z * (Real.exp (ξ' z) * Real.sin (α' z)) := by
        have hd_phi2 := hphi_d.fun_pow 2
        have hd_num := hd_phi2.const_mul q_n; have hd_den := hom_d.const_mul 2
        rw [show nu = fun w ↦ chi w - q_n * phi w ^ 2 / (2 * om w) from
            funext fun w ↦ backlundNu_def _ _ _ _,
          partialX_sub hchi_d (differentiableAt_fun_div hd_num hd_den h2om),
          partialX_div hd_num hd_den h2om, partialX_const_mul q_n hd_phi2,
          partialX_sq hphi_d, partialX_const_mul 2 hom_d, hcx, hpx, hox]
        have haux := hH_val; rw [backlundAuxH_def, backlundNu_def] at haux
        have hmul := congrArg (· * (lam z / (m * om z))) haux
        field_simp [hm, homz] at hmul ⊢; linear_combination hmul
      have hd_om_nu := differentiableAt_fun_div hom_d hnud hnuz
      have hd_qomnu := hd_om_nu.const_mul (q_n / 2)
      have hd_exp_nξ : DifferentiableAt ℝ (fun w ↦ Real.exp (-ξ w)) z := hξ_d.fun_neg.exp
      have hd_1t2 := (differentiableAt_const (1 : ℝ)).fun_add (htd.fun_pow 2)
      have hd_pref := hd_qomnu.fun_mul hd_exp_nξ
      conv_lhs =>
        rw [show ξ' = fun w ↦ Real.log ((q_n / 2) * (om w / nu w) * Real.exp (-ξ w) *
          (1 + t w ^ 2)) from funext fun w ↦ backlundSecondKindXi_def _ _ _ _ _ _]
      rw [partialX_log (hd_pref.fun_mul hd_1t2) (ht_pos z hz).ne',
        partialX_mul hd_pref hd_1t2, partialX_mul hd_qomnu hd_exp_nξ,
        partialX_const_mul (q_n / 2) hd_om_nu, partialX_div hom_d hnud hnuz,
        partialX_exp (f := fun w ↦ -ξ w) hξ_d.fun_neg,
        partialX_add (differentiableAt_const (1 : ℝ)) (htd.fun_pow 2), partialX_sq htd,
        show partialX (fun _ : Plane2 ↦ (1 : ℝ)) z = 0 by simp [partialX_def],
        show partialX (fun w ↦ -ξ w) z = -partialX ξ z by simp [partialX_def],
        zero_add, hox, hnux]
      have hqn : q_n ≠ 0 := by intro h0; have := ht_pos z hz; simp [h0] at this
      have hexp_ne : Real.exp (-ξ z) ≠ 0 := Real.exp_ne_zero _
      field_simp [hqn, homz, hnuz, hexp_ne, ht2n]; ring
    have hxip_y_eq : ∀ z ∈ U,
        partialY ξ' z = -(Real.exp (ξ z) * Real.cos (α z) +
          Real.exp (ξ' z) * Real.cos (α' z)) * (mu z / om z) -
          partialY ξ z + 2 * t z * partialY t z / (1 + t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      have hchi_d := (hchi.contDiffAt hUz).differentiableAt (by simp)
      have htd := ht_diff z hz; have hnud := hnu_diff z hz
      obtain ⟨_, ⟨_, _, hoy, hpy, hcy⟩⟩ := hlax z hz
      obtain ⟨_, _, _, hK_val, _, _, _, _⟩ :=
        thm_main2_2nd_algebra hm (hom_ne z hz) (hnu_ne z hz) (ht_pos z hz)
      have homz := hom_ne z hz; have hnuz : nu z ≠ 0 := hnu_ne z hz
      have ht2n := h1_add_t2_ne z; have h2om : 2 * om z ≠ 0 := mul_ne_zero two_ne_zero homz
      have hnuy : partialY nu z =
          (mu z / om z) * nu z * (Real.exp (ξ' z) * Real.cos (α' z)) := by
        have hd_phi2 := hphi_d.fun_pow 2
        have hd_num := hd_phi2.const_mul q_n; have hd_den := hom_d.const_mul 2
        rw [show nu = fun w ↦ chi w - q_n * phi w ^ 2 / (2 * om w) from
            funext fun w ↦ backlundNu_def _ _ _ _,
          partialY_sub hchi_d (differentiableAt_fun_div hd_num hd_den h2om),
          partialY_div hd_num hd_den h2om, partialY_const_mul q_n hd_phi2,
          partialY_sq hphi_d, partialY_const_mul 2 hom_d, hcy, hpy, hoy]
        have haux := hK_val; rw [backlundAuxK_def, backlundNu_def] at haux
        have hmul := congrArg (· * (mu z / (m * om z))) haux
        field_simp [hm, homz] at hmul ⊢; linear_combination hmul
      have hd_om_nu := differentiableAt_fun_div hom_d hnud hnuz
      have hd_qomnu := hd_om_nu.const_mul (q_n / 2)
      have hd_exp_nξ : DifferentiableAt ℝ (fun w ↦ Real.exp (-ξ w)) z := hξ_d.fun_neg.exp
      have hd_1t2 := (differentiableAt_const (1 : ℝ)).fun_add (htd.fun_pow 2)
      have hd_pref := hd_qomnu.fun_mul hd_exp_nξ
      conv_lhs =>
        rw [show ξ' = fun w ↦ Real.log ((q_n / 2) * (om w / nu w) * Real.exp (-ξ w) *
          (1 + t w ^ 2)) from funext fun w ↦ backlundSecondKindXi_def _ _ _ _ _ _]
      rw [partialY_log (hd_pref.fun_mul hd_1t2) (ht_pos z hz).ne',
        partialY_mul hd_pref hd_1t2, partialY_mul hd_qomnu hd_exp_nξ,
        partialY_const_mul (q_n / 2) hd_om_nu, partialY_div hom_d hnud hnuz,
        partialY_exp (f := fun w ↦ -ξ w) hξ_d.fun_neg,
        partialY_add (differentiableAt_const (1 : ℝ)) (htd.fun_pow 2), partialY_sq htd,
        show partialY (fun _ : Plane2 ↦ (1 : ℝ)) z = 0 by simp [partialY_def],
        show partialY (fun w ↦ -ξ w) z = -partialY ξ z by simp [partialY_def],
        zero_add, hoy, hnuy]
      have hqn : q_n ≠ 0 := by intro h0; have := ht_pos z hz; simp [h0] at this
      have hexp_ne : Real.exp (-ξ z) ≠ 0 := Real.exp_ne_zero _
      field_simp [hqn, homz, hnuz, hexp_ne, ht2n]; ring
    have hap_x_eq : ∀ z ∈ U, partialX α' z = partialX α z - 2 * partialX t z / (1 + t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hα_d := (hα.contDiffAt hUz).differentiableAt (by simp); have htd := ht_diff z hz
      have hd_at : DifferentiableAt ℝ (fun w ↦ Real.arctan (t w)) z :=
        Real.differentiable_arctan.differentiableAt.comp z htd
      rw [show α' = fun w ↦ α w - 2 * Real.arctan (t w) from
          funext fun w ↦ backlundSecondKindAlpha_def _ _ _ _ _,
        partialX_sub hα_d (hd_at.const_mul 2), partialX_const_mul 2 hd_at, partialX_arctan htd]
      ring
    have hap_y_eq : ∀ z ∈ U, partialY α' z = partialY α z - 2 * partialY t z / (1 + t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hα_d := (hα.contDiffAt hUz).differentiableAt (by simp); have htd := ht_diff z hz
      have hd_at : DifferentiableAt ℝ (fun w ↦ Real.arctan (t w)) z :=
        Real.differentiable_arctan.differentiableAt.comp z htd
      rw [show α' = fun w ↦ α w - 2 * Real.arctan (t w) from
          funext fun w ↦ backlundSecondKindAlpha_def _ _ _ _ _,
        partialY_sub hα_d (hd_at.const_mul 2), partialY_const_mul 2 hd_at, partialY_arctan htd]
      ring
    intro pt hpt
    have hU_pt := hU.mem_nhds hpt
    have hsin' := hsin_α' pt hpt; have hcos' := hcos_α' pt hpt
    have hom_pt := hom_ne pt hpt; have ht2n_pt := h1_add_t2_ne pt
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hom_d := (hom.contDiffAt hU_pt).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hU_pt).differentiableAt (by simp)
      obtain ⟨⟨_, _, hox, hpx, _⟩, _⟩ := hlax pt hpt
      have hd_div := differentiableAt_fun_div hphi_d hom_d hom_pt
      have hd_exp := Real.differentiable_exp.differentiableAt.comp pt (hξ'_diff pt hpt)
      rw [show h' = fun z ↦ -t z + (phi z / om z) * Real.exp (ξ' z) from
          funext fun z ↦ backlundSecondKindH_def _ _ _ _ _ _,
        partialX_add (f := fun z ↦ -t z) (g := fun z ↦ (phi z / om z) * Real.exp (ξ' z))
          (ht_diff pt hpt).neg (hd_div.mul hd_exp),
        partialX_neg,
        partialX_mul (f := fun z ↦ phi z / om z) (g := fun z ↦ Real.exp (ξ' z)) hd_div hd_exp,
        partialX_div hphi_d hom_d hom_pt, partialX_exp (hξ'_diff pt hpt),
        hxip_x_eq pt hpt, htx_eq pt hpt, hpx, hox]
      have hsin_pt := hsin_α pt hpt
      have hnum_ne : (1 - t pt ^ 2) * Real.sin (α pt) - 2 * t pt * Real.cos (α pt) ≠ 0 := by
        intro h0; have hs := hsin_α'_rat pt; rw [h0, zero_div] at hs; exact hsin' hs
      rw [hsin_α'_rat pt, hcos_α'_rat pt]
      dsimp only [h', ξ', t] at ht2n_pt hnum_ne ⊢
      generalize Real.exp (backlundSecondKindXi q_n (h pt) (ξ pt) (om pt) (phi pt) (chi pt)) = ex'
      have ht_h : h pt = backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) +
          (phi pt / om pt) * Real.exp (ξ pt) := by
        rw [backlundFirstKindT_def]; ring
      generalize backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) = tv
        at ht_h ht2n_pt hnum_ne ⊢
      rw [ht_h]
      obtain ⟨dv, hdv⟩ :
          ∃ x, (1 - tv ^ 2) * Real.sin (α pt) - 2 * tv * Real.cos (α pt) = x := ⟨_, rfl⟩
      have hdv_ne : dv ≠ 0 := hdv ▸ hnum_ne
      rw [hdv]; field_simp [hom_pt, hsin_pt, ht2n_pt, hdv_ne]; rw [← hdv]; ring
    · have hom_d := (hom.contDiffAt hU_pt).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hU_pt).differentiableAt (by simp)
      obtain ⟨_, ⟨_, _, hoy, hpy, _⟩⟩ := hlax pt hpt
      have hd_div := differentiableAt_fun_div hphi_d hom_d hom_pt
      have hd_exp := Real.differentiable_exp.differentiableAt.comp pt (hξ'_diff pt hpt)
      rw [show h' = fun z ↦ -t z + (phi z / om z) * Real.exp (ξ' z) from
          funext fun z ↦ backlundSecondKindH_def _ _ _ _ _ _,
        partialY_add (f := fun z ↦ -t z) (g := fun z ↦ (phi z / om z) * Real.exp (ξ' z))
          (ht_diff pt hpt).neg (hd_div.mul hd_exp),
        partialY_neg,
        partialY_mul (f := fun z ↦ phi z / om z) (g := fun z ↦ Real.exp (ξ' z)) hd_div hd_exp,
        partialY_div hphi_d hom_d hom_pt, partialY_exp (hξ'_diff pt hpt),
        hxip_y_eq pt hpt, hty_eq pt hpt, hpy, hoy]
      have hcos_pt := hcos_α pt hpt
      have hden_ne : (1 - t pt ^ 2) * Real.cos (α pt) + 2 * t pt * Real.sin (α pt) ≠ 0 := by
        intro h0; have hc := hcos_α'_rat pt; rw [h0, zero_div] at hc; exact hcos' hc
      rw [hsin_α'_rat pt, hcos_α'_rat pt]
      dsimp only [h', ξ', t] at ht2n_pt hden_ne ⊢
      generalize Real.exp (backlundSecondKindXi q_n (h pt) (ξ pt) (om pt) (phi pt) (chi pt)) = ex'
      have ht_h : h pt = backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) +
          (phi pt / om pt) * Real.exp (ξ pt) := by
        rw [backlundFirstKindT_def]; ring
      generalize backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) = tv
        at ht_h ht2n_pt hden_ne ⊢
      rw [ht_h]
      obtain ⟨dv, hdv⟩ :
          ∃ x, (1 - tv ^ 2) * Real.cos (α pt) + 2 * tv * Real.sin (α pt) = x := ⟨_, rfl⟩
      have hdv_ne : dv ≠ 0 := hdv ▸ hden_ne
      rw [hdv]; field_simp [hom_pt, hcos_pt, ht2n_pt, hdv_ne]; rw [← hdv]; ring
    · have hα_d := (hα.contDiffAt hU_pt).differentiableAt (by simp)
      have hξ_d := (hξ.contDiffAt hU_pt).differentiableAt (by simp)
      have hlam_d := (hlam.contDiffAt hU_pt).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hU_pt).differentiableAt (by simp)
      have hξx_d : DifferentiableAt ℝ (partialX ξ) pt := by
        rw [show partialX ξ = fun z ↦ fderiv ℝ ξ z (EuclideanSpace.single 0 1) from
          funext (partialX_def ξ)]
        exact (((hξ.contDiffAt hU_pt).fderiv_right (m := 1) (by decide)).differentiableAt
          one_ne_zero).clm_apply (differentiableAt_const _)
      have hsin_pt := hsin_α pt hpt; have hcos_pt := hcos_α pt hpt
      have hnuz := hnu_ne pt hpt
      have hsc2 : Real.sin (α pt) ^ 2 + Real.cos (α pt) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (α pt)
      let tx_fn : Plane2 → ℝ := fun z ↦
        (t z + Real.cos (α z) / Real.sin (α z)) * partialX ξ z -
          (lam z / om z) * Real.exp (ξ z) * (Real.cos (α z) + t z * Real.sin (α z))
      let xip_x_fn : Plane2 → ℝ := fun z ↦
        (Real.exp (ξ z) * Real.sin (α z) + Real.exp (ξ' z) * Real.sin (α' z)) *
          (lam z / om z) - partialX ξ z + 2 * t z * tx_fn z / (1 + t z ^ 2)
      have htd := ht_diff pt hpt; have hξ'd := hξ'_diff pt hpt; have hα'd := hα'_diff pt hpt
      have hd_cos := hα_d.cos; have hd_sin := hα_d.sin
      have hd_cot := differentiableAt_fun_div hd_cos hd_sin hsin_pt
      have hd_lomo := differentiableAt_fun_div hlam_d hom_d hom_pt
      have hd_exp := hξ_d.exp
      have hd_fac : DifferentiableAt ℝ (fun z ↦ Real.cos (α z) + t z * Real.sin (α z)) pt :=
        hd_cos.fun_add (htd.fun_mul hd_sin)
      have htx_fn_diff : DifferentiableAt ℝ tx_fn pt :=
        ((htd.fun_add hd_cot).fun_mul hξx_d).fun_sub ((hd_lomo.fun_mul hd_exp).fun_mul hd_fac)
      have htx_fn_y : partialY tx_fn pt =
          (partialY t pt - partialY α pt / Real.sin (α pt) ^ 2) * partialX ξ pt +
          (t pt + Real.cos (α pt) / Real.sin (α pt)) * partialXY ξ pt -
          (((partialY lam pt * om pt - lam pt * partialY om pt) / om pt ^ 2 * Real.exp (ξ pt) +
              (lam pt / om pt) * (Real.exp (ξ pt) * partialY ξ pt)) *
            (Real.cos (α pt) + t pt * Real.sin (α pt)) +
            (lam pt / om pt) * Real.exp (ξ pt) *
              (-Real.sin (α pt) * partialY α pt +
                (partialY t pt * Real.sin (α pt) + t pt * (Real.cos (α pt) * partialY α pt)))) := by
        dsimp only [tx_fn]
        rw [partialY_sub ((htd.fun_add hd_cot).fun_mul hξx_d)
              ((hd_lomo.fun_mul hd_exp).fun_mul hd_fac),
          partialY_mul (htd.fun_add hd_cot) hξx_d, partialY_add htd hd_cot,
          partialY_div hd_cos hd_sin hsin_pt, partialY_cos hα_d, partialY_sin hα_d,
          partialY_mul (hd_lomo.fun_mul hd_exp) hd_fac, partialY_mul hd_lomo hd_exp,
          partialY_div hlam_d hom_d hom_pt, partialY_exp hξ_d,
          partialY_add hd_cos (htd.fun_mul hd_sin), partialY_cos hα_d,
          partialY_mul htd hd_sin, partialY_sin hα_d, ← partialXY_def]
        have hnum_cot : (-Real.sin (α pt) * partialY α pt * Real.sin (α pt) -
            Real.cos (α pt) * (Real.cos (α pt) * partialY α pt)) / Real.sin (α pt) ^ 2 =
            -partialY α pt / Real.sin (α pt) ^ 2 := by
          congr 1; linear_combination -partialY α pt * hsc2
        rw [hnum_cot]; ring
      have hev_xipx : partialX ξ' =ᶠ[nhds pt] xip_x_fn := by
        filter_upwards [hU_pt] with z hz; rw [hxip_x_eq z hz, htx_eq z hz]
      rw [partialXY_def, partialY_def, hev_xipx.fderiv_eq, ← partialY_def]
      have hd_eξ' := hξ'd.exp; have hd_sin' := hα'd.sin
      have hd_esin := hd_exp.fun_mul hd_sin; have hd_esin' := hd_eξ'.fun_mul hd_sin'
      have hd_num : DifferentiableAt ℝ (fun z ↦ 2 * t z * tx_fn z) pt :=
        (htd.const_mul 2).fun_mul htx_fn_diff
      have hd_den : DifferentiableAt ℝ (fun z ↦ 1 + t z ^ 2) pt :=
        (differentiableAt_const (1 : ℝ)).fun_add (htd.fun_pow 2)
      dsimp only [xip_x_fn]
      rw [partialY_add (((hd_esin.fun_add hd_esin').fun_mul hd_lomo).fun_sub hξx_d)
            (differentiableAt_fun_div hd_num hd_den ht2n_pt),
        partialY_sub ((hd_esin.fun_add hd_esin').fun_mul hd_lomo) hξx_d,
        partialY_mul (hd_esin.fun_add hd_esin') hd_lomo, partialY_add hd_esin hd_esin',
        partialY_mul hd_exp hd_sin, partialY_mul hd_eξ' hd_sin',
        partialY_exp hξ_d, partialY_sin hα_d, partialY_exp hξ'd, partialY_sin hα'd,
        partialY_div hlam_d hom_d hom_pt, partialY_div hd_num hd_den ht2n_pt,
        partialY_mul (htd.const_mul 2) htx_fn_diff, partialY_const_mul 2 htd,
        partialY_add (differentiableAt_const (1 : ℝ)) (htd.fun_pow 2), partialY_sq htd,
        show partialY (fun _ : Plane2 ↦ (1 : ℝ)) pt = 0 by simp [partialY_def],
        zero_add, ← partialXY_def, htx_fn_y]
      obtain ⟨_, _, hξxy_orig, _⟩ := hgov pt hpt
      obtain ⟨_, ⟨hly, _, hoy, _, _⟩⟩ := hlax pt hpt
      have htx_pt : tx_fn pt = partialX t pt := (htx_eq pt hpt).symm
      dsimp only [t, ξ', α'] at ht2n_pt ⊢
      rw [htx_pt, hxip_x_eq pt hpt, hxip_y_eq pt hpt, hap_x_eq pt hpt, hap_y_eq pt hpt,
        htx_eq pt hpt, hty_eq pt hpt, hξxy_orig, hly, hoy]
      have hexp_ξ' :
          Real.exp (backlundSecondKindXi q_n (h pt) (ξ pt) (om pt) (phi pt) (chi pt)) =
            (q_n / 2) * (om pt / backlundNu q_n (om pt) (phi pt) (chi pt)) * Real.exp (-ξ pt) *
              (1 + backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2) := by
        rw [backlundSecondKindXi_def]; exact Real.exp_log (ht_pos pt hpt)
      obtain ⟨hsn'_rat, hcs'_rat⟩ := backlundSecondKind_sin_cos_alpha' (h := h pt) (α := α pt)
        (ξ := ξ pt) (om := om pt) (phi := phi pt)
      have hnum_ne : (1 - backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2) *
          Real.sin (α pt) -
          2 * backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) * Real.cos (α pt) ≠ 0 := by
        intro h0; have hs := hsn'_rat; rw [h0, zero_div] at hs; exact hsin' hs
      have hden_ne : (1 - backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2) *
          Real.cos (α pt) +
          2 * backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) * Real.sin (α pt) ≠ 0 := by
        intro h0; have hc := hcs'_rat; rw [h0, zero_div] at hc; exact hcos' hc
      rw [hexp_ξ', hsn'_rat, hcs'_rat]
      dsimp only [t]
      generalize backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) = tv
        at ht2n_pt hnum_ne hden_ne ⊢
      generalize backlundNu q_n (om pt) (phi pt) (chi pt) = nuv at hnuz ⊢
      generalize partialX ξ pt = ξx, partialY ξ pt = ξy,
        partialX α pt = αx, partialY α pt = αy,
        Real.sin (α pt) = sa, Real.cos (α pt) = ca,
        Real.exp (ξ pt) = ex, Real.exp (-ξ pt) = exi,
        om pt = omv, lam pt = lamv, mu pt = muv
        at hsin_pt hcos_pt hsc2 ht2n_pt hnum_ne hden_ne hom_pt ⊢
      clear * - hom_pt hnuz hsin_pt hcos_pt hsc2 ht2n_pt hnum_ne hden_ne
      exact thm_main2_2nd_eq3_algebra hom_pt hnuz hsin_pt hcos_pt hsc2 ht2n_pt hnum_ne hden_ne
    · exact thm_main2_2nd_eq4 hU hm hα hξ hlam hmu hom hsin_α hcos_α hom_ne hnu_ne
        ht_pos hsin_α' hcos_α' (fun _ ↦ rfl) (fun _ ↦ rfl)
        ((GoverningSecondKind_def _ _ _ _).mpr hgov)
        ((ScalarLaxPair_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hlax)
        hinv hξ'_diff hα'_diff htx_eq hty_eq hxip_x_eq hxip_y_eq hap_x_eq hap_y_eq pt hpt

/-! ### Example 5.3 (`main.tex:860-912`): Bianchi–Darboux transformation for CMC surfaces -/

/-- **Example 5.3 (Bianchi–Darboux transformation, `main.tex:860-912`)**:
In the constant mean curvature specialization of Example 4.5 (`ξ = 0`, `h = 1`, `A₁ = A₂ = e^α`,
`H₀ = \sinh α`, `K₀ = \cosh α`, `p = α_y`, `q = α_x`, `\overline{A}_1 = \overline{A}_2 = q_n e^α`),
setting `\chi = q_n \varphi`, `\sigma = \varphi - 2\omega`, and `\overline{m} = m q_n / 2` in the
Lax system `\eqref{eq:Lax_pair}` yields the reduced `5 × 5` Bianchi–Darboux linear system (with the
corrected signs `-\overline{m} e^\alpha \sigma` in `\lambda_x, \mu_y` and `-\cosh \alpha \, \omega`
in `\mu_y`), the quadratic invariant
`\lambda^2 + \mu^2 + \omega^2 + 2\overline{m}\varphi\sigma = 0`, and the transformed potentials
`e^{\xi'} = h' = 1` and `e^{\alpha'} = -(\varphi / \sigma) e^{-\alpha}`. -/
theorem bianchi_darboux_cmc_reduction {U : Set Plane2} {q_n m : ℝ}
    {α lam mu om phi : Plane2 → ℝ}
    (hqn : q_n ≠ 0)
    (hom_diff : ∀ pt ∈ U, DifferentiableAt ℝ om pt)
    (hphi_diff : ∀ pt ∈ U, DifferentiableAt ℝ phi pt)
    (hlax : ScalarLaxPair U q_n m
      (partialY α) (partialX α)
      (fun z ↦ Real.exp (α z)) (fun z ↦ Real.exp (α z))
      (fun z ↦ q_n * Real.exp (α z)) (fun z ↦ q_n * Real.exp (α z))
      (fun z ↦ Real.sinh (α z)) (fun z ↦ Real.cosh (α z))
      lam mu om phi (fun z ↦ q_n * phi z)) :
    let m_bar := m * q_n / 2
    let sigma : Plane2 → ℝ := fun z ↦ phi z - 2 * om z
    (∀ pt ∈ U,
      (partialX lam pt =
        -partialY α pt * mu pt - Real.sinh (α pt) * om pt -
          m_bar * Real.exp (-α pt) * phi pt - m_bar * Real.exp (α pt) * sigma pt ∧
      partialX mu pt = partialY α pt * lam pt ∧
      partialX om pt = Real.sinh (α pt) * lam pt ∧
      partialX phi pt = Real.exp (α pt) * lam pt ∧
      partialX sigma pt = Real.exp (-α pt) * lam pt) ∧
      (partialY lam pt = partialX α pt * mu pt ∧
      partialY mu pt =
        -partialX α pt * lam pt - Real.cosh (α pt) * om pt +
          m_bar * Real.exp (-α pt) * phi pt - m_bar * Real.exp (α pt) * sigma pt ∧
      partialY om pt = Real.cosh (α pt) * mu pt ∧
      partialY phi pt = Real.exp (α pt) * mu pt ∧
      partialY sigma pt = -Real.exp (-α pt) * mu pt)) ∧
    (∀ pt : Plane2,
      scalarLaxPairInvariant q_n m (lam pt) (mu pt) (om pt) (phi pt) (q_n * phi pt) =
        lam pt ^ 2 + mu pt ^ 2 + om pt ^ 2 + 2 * m_bar * phi pt * sigma pt) ∧
    (∀ pt : Plane2, om pt ≠ 0 → phi pt ≠ 0 → sigma pt ≠ 0 →
      0 < -(phi pt / sigma pt) →
      let ξ' := backlundFirstKindXi q_n 1 0 (om pt) (phi pt) (q_n * phi pt)
      let α' := backlundFirstKindAlpha 1 (α pt) 0 (om pt) (phi pt)
      let h' := backlundFirstKindH q_n 1 0 (om pt) (phi pt) (q_n * phi pt)
      Real.exp ξ' = 1 ∧
      h' = 1 ∧
      Real.exp α' = -(phi pt / sigma pt) * Real.exp (-α pt)) := by
  dsimp only
  rw [ScalarLaxPair_def] at hlax
  have hexp_sub : ∀ a : ℝ, Real.exp a - 2 * Real.sinh a = Real.exp (-a) := by
    intro a; rw [Real.sinh_eq, Real.exp_neg]; ring
  have hexp_sub_cosh : ∀ a : ℝ, Real.exp a - 2 * Real.cosh a = -Real.exp (-a) := by
    intro a; rw [Real.cosh_eq, Real.exp_neg]; ring
  refine ⟨fun pt hpt ↦ ?_, fun pt ↦ ?_, fun pt hom hphi hsig hpos ↦ ?_⟩
  · obtain ⟨⟨hlx, hmx, hox, hpx, _⟩, ⟨hly, hmy, hoy, hpy, _⟩⟩ := hlax pt hpt
    refine ⟨⟨?_, hmx, hox, hpx, ?_⟩, ⟨hly, ?_, hoy, hpy, ?_⟩⟩
    · rw [hlx]
      linear_combination -(m * q_n / 2 * phi pt) * hexp_sub (α pt)
    · rw [partialX_sub (f := phi) (g := fun z ↦ 2 * om z)
        (hphi_diff pt hpt) ((hom_diff pt hpt).const_mul 2),
        partialX_const_mul 2 (hom_diff pt hpt), hpx, hox]
      linear_combination lam pt * hexp_sub (α pt)
    · rw [hmy]
      linear_combination -(m * q_n / 2 * phi pt) * hexp_sub_cosh (α pt)
    · rw [partialY_sub (f := phi) (g := fun z ↦ 2 * om z)
        (hphi_diff pt hpt) ((hom_diff pt hpt).const_mul 2),
        partialY_const_mul 2 (hom_diff pt hpt), hpy, hoy]
      linear_combination mu pt * hexp_sub_cosh (α pt)
  · rw [scalarLaxPairInvariant_def]; ring
  · have hnu_val : backlundNu q_n (om pt) (phi pt) (q_n * phi pt) =
        -q_n * phi pt * (phi pt - 2 * om pt) / (2 * om pt) := by
      rw [backlundNu_def]; field_simp [hom]; ring
    have ht_val : backlundFirstKindT 1 0 (om pt) (phi pt) = 1 - phi pt / om pt := by
      rw [backlundFirstKindT_def]; simp
    have harg1 : (q_n / 2) * (om pt / backlundNu q_n (om pt) (phi pt) (q_n * phi pt)) *
        Real.exp (-0) * (1 - backlundFirstKindT 1 0 (om pt) (phi pt) ^ 2) = 1 := by
      rw [hnu_val, ht_val]; simp only [neg_zero, Real.exp_zero]
      field_simp [hqn, hom, hphi, hsig]; ring
    have hexp_ξ' : Real.exp (backlundFirstKindXi q_n 1 0 (om pt) (phi pt) (q_n * phi pt)) = 1 := by
      rw [backlundFirstKindXi_def, harg1, Real.log_one, Real.exp_zero]
    have h_h' : backlundFirstKindH q_n 1 0 (om pt) (phi pt) (q_n * phi pt) = 1 := by
      rw [backlundFirstKindH_def, hexp_ξ', ht_val]; field_simp [hom]; ring
    have harg2 : Real.exp (-α pt) *
        ((1 - backlundFirstKindT 1 0 (om pt) (phi pt)) /
          (1 + backlundFirstKindT 1 0 (om pt) (phi pt))) =
        -(phi pt / (phi pt - 2 * om pt)) * Real.exp (-α pt) := by
      rw [ht_val]; field_simp [hom, hsig]
      rw [show om pt - (om pt - phi pt) = phi pt by ring,
        show om pt + (om pt - phi pt) = -(phi pt - om pt * 2) by ring, div_neg]
    have hexp_α' : Real.exp (backlundFirstKindAlpha 1 (α pt) 0 (om pt) (phi pt)) =
        -(phi pt / (phi pt - 2 * om pt)) * Real.exp (-α pt) := by
      rw [backlundFirstKindAlpha_def, harg2, Real.exp_log (mul_pos hpos (Real.exp_pos _))]
    exact ⟨hexp_ξ', h_h', hexp_α'⟩

end Papers.arxiv_2510_19284

end
