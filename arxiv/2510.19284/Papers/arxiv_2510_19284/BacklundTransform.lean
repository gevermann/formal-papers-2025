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

public import Papers.arxiv_2510_19284.BacklundFirstCompatibility

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bäcklund Transformation of the 1st Kind

Formalization of the 1st-kind Bäcklund transformation (`Theorem 5.1`,
`main.tex:743-762` & proof `785-856`) from Section 5 of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

- Preservation of the 1st-kind representation (`A_1' = \cosh \alpha' + h' \sinh \alpha'`,
  `A_2' = -(\sinh \alpha' + h' \cosh \alpha')`, `H_\circ' = e^{\xi'} \sinh \alpha'`,
  `K_\circ' = -e^{\xi'} \cosh \alpha'`, `thm_main2_1st_algebra`) and preservation of the 1st-kind
  governing PDE system `GoverningFirstKind` under the Bäcklund transformation (`thm_main2_1st`).

## Main declarations

- `Papers.arxiv_2510_19284.thm_main2_1st`.

## Source correspondence

- `main.tex`.

## Formalization Notes

- `main.tex:823, 845, 852-853` (Proof of Theorem 5.1): intermediate displays print
  `\sinh\alpha'` for `\cosh\alpha'` in `K`, `t\sinh\alpha` for `t\cosh\alpha` in `A_2'`, and
  `\alpha_1` for `\alpha'`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2510_19284

/-- **Theorem 5.1 (`\label{thm:main2_1st}`, `main.tex:743-762`)**:
For a `C²` solution `(h, α, ξ)` of the 1st-kind governing system `GoverningFirstKind` and a `C²`
solution `(\lambda, \mu, \omega, \varphi, \chi)` of the scalar Lax pair `\eqref{eq:Lax_pair}`
satisfying `\lambda^2 + \mu^2 + \omega^2 - 2m\omega\chi + m q_n \varphi^2 = 0`, the transformed
coefficients `A_1', A_2', H_\circ', K_\circ'` take the 1st-kind form and the transformed potentials
`(h', \alpha', \xi')` again solve `GoverningFirstKind U h' α' ξ'`. -/
theorem thm_main2_1st {U : Set Plane2} {q_n m : ℝ}
    {h α ξ lam mu om phi chi : Plane2 → ℝ}
    (hU : IsOpen U) (hm : m ≠ 0)
    (hh : ContDiffOn ℝ 2 h U) (hα : ContDiffOn ℝ 2 α U) (hξ : ContDiffOn ℝ 2 ξ U)
    (hlam : ContDiffOn ℝ 2 lam U) (hmu : ContDiffOn ℝ 2 mu U)
    (hom : ContDiffOn ℝ 2 om U) (hphi : ContDiffOn ℝ 2 phi U) (hchi : ContDiffOn ℝ 2 chi U)
    (hsinh_α : ∀ pt ∈ U, Real.sinh (α pt) ≠ 0)
    (hom_ne : ∀ pt ∈ U, om pt ≠ 0)
    (hnu_ne : ∀ pt ∈ U, backlundNu q_n (om pt) (phi pt) (chi pt) ≠ 0)
    (ht_pos : ∀ pt ∈ U, 0 < (q_n / 2) * (om pt / backlundNu q_n (om pt) (phi pt) (chi pt)) *
      Real.exp (-ξ pt) * (1 - backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) ^ 2))
    (ha_pos : ∀ pt ∈ U, 0 < Real.exp (-α pt) *
      ((1 - backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt)) /
        (1 + backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt))))
    (hsinh_α' : ∀ pt ∈ U,
      Real.sinh (backlundFirstKindAlpha (h pt) (α pt) (ξ pt) (om pt) (phi pt)) ≠ 0)
    (hgov : GoverningFirstKind U h α ξ)
    (hlax : ScalarLaxPair U q_n m
      (fun z ↦ partialY α z + partialY ξ z * (Real.sinh (α z) / Real.cosh (α z)))
      (fun z ↦ partialX α z + partialX ξ z * (Real.cosh (α z) / Real.sinh (α z)))
      (fun z ↦ Real.cosh (α z) + h z * Real.sinh (α z))
      (fun z ↦ Real.sinh (α z) + h z * Real.cosh (α z))
      (fun z ↦ (q_n / 2) * Real.exp (-ξ z) *
        ((1 + h z ^ 2) * Real.sinh (α z) + 2 * h z * Real.cosh (α z)))
      (fun z ↦ (q_n / 2) * Real.exp (-ξ z) *
        ((1 + h z ^ 2) * Real.cosh (α z) + 2 * h z * Real.sinh (α z)))
      (fun z ↦ Real.exp (ξ z) * Real.sinh (α z))
      (fun z ↦ Real.exp (ξ z) * Real.cosh (α z))
      lam mu om phi chi)
    (hinv : ∀ pt ∈ U, scalarLaxPairInvariant q_n m (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0) :
    let nu : Plane2 → ℝ := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let ξ' : Plane2 → ℝ := fun z ↦ backlundFirstKindXi q_n (h z) (ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundFirstKindAlpha (h z) (α z) (ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundFirstKindH q_n (h z) (ξ z) (om z) (phi z) (chi z)
    (∀ pt ∈ U,
      let H₀ := Real.exp (ξ pt) * Real.sinh (α pt)
      let K₀ := Real.exp (ξ pt) * Real.cosh (α pt)
      let A₁ := Real.cosh (α pt) + h pt * Real.sinh (α pt)
      let A₂ := Real.sinh (α pt) + h pt * Real.cosh (α pt)
      let A₁b := (q_n / 2) * Real.exp (-ξ pt) *
        ((1 + h pt ^ 2) * Real.sinh (α pt) + 2 * h pt * Real.cosh (α pt))
      let A₂b := (q_n / 2) * Real.exp (-ξ pt) *
        ((1 + h pt ^ 2) * Real.cosh (α pt) + 2 * h pt * Real.sinh (α pt))
      let H := backlundAuxH q_n m H₀ A₁ A₁b (om pt) (phi pt) (nu pt)
      let K := backlundAuxK q_n m K₀ A₂ A₂b (om pt) (phi pt) (nu pt)
      backlundA₁ A₁ H m (om pt) (phi pt) (nu pt) = Real.cosh (α' pt) + h' pt * Real.sinh (α' pt) ∧
      backlundA₂ A₂ K m (om pt) (phi pt) (nu pt) =
        -(Real.sinh (α' pt) + h' pt * Real.cosh (α' pt)) ∧
      backlundH₀ H₀ H m (nu pt) = Real.exp (ξ' pt) * Real.sinh (α' pt) ∧
      backlundK₀ K₀ K m (nu pt) = -Real.exp (ξ' pt) * Real.cosh (α' pt)) ∧
    GoverningFirstKind U h' α' ξ' := by
  dsimp only
  refine ⟨fun pt hpt ↦ ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, hA₁', hA₂', hH₀', hK₀'⟩ :=
      thm_main2_1st_algebra hm (hom_ne pt hpt) (hnu_ne pt hpt) (ht_pos pt hpt) (ha_pos pt hpt)
    exact ⟨hA₁', hA₂', hH₀', hK₀'⟩
  · let t : Plane2 → ℝ := fun z ↦ backlundFirstKindT (h z) (ξ z) (om z) (phi z)
    let nu : Plane2 → ℝ := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let ξ' : Plane2 → ℝ := fun z ↦ backlundFirstKindXi q_n (h z) (ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundFirstKindAlpha (h z) (α z) (ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundFirstKindH q_n (h z) (ξ z) (om z) (phi z) (chi z)
    change GoverningFirstKind U h' α' ξ'
    rw [GoverningFirstKind_def] at hgov ⊢
    rw [ScalarLaxPair_def] at hlax
    have h1_sub_t2_ne : ∀ z ∈ U, 1 - t z ^ 2 ≠ 0 := fun z hz h0 ↦ by
      have hp := ht_pos z hz
      rw [show backlundFirstKindT (h z) (ξ z) (om z) (phi z) = t z from rfl, h0, mul_zero] at hp
      exact lt_irrefl 0 hp
    have h1_add_t_ne : ∀ z ∈ U, 1 + t z ≠ 0 := fun z hz h0 ↦ by
      have hp := ha_pos z hz
      rw [show backlundFirstKindT (h z) (ξ z) (om z) (phi z) = t z from rfl, h0,
        div_zero, mul_zero] at hp
      exact lt_irrefl 0 hp
    have h1_sub_t_ne : ∀ z ∈ U, 1 - t z ≠ 0 := fun z hz h0 ↦ by
      have hp := ha_pos z hz
      rw [show backlundFirstKindT (h z) (ξ z) (om z) (phi z) = t z from rfl, h0,
        zero_div, mul_zero] at hp
      exact lt_irrefl 0 hp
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
          (1 - t w ^ 2)) from funext fun w ↦ backlundFirstKindXi_def _ _ _ _ _ _]
      have harg_d := ((((differentiableAt_fun_div ((hom.contDiffAt hUz).differentiableAt (by simp))
          (hnu_diff z hz) (hnu_ne z hz)).const_mul (q_n / 2)).mul
        (Real.differentiable_exp.differentiableAt.comp z
          ((hξ.contDiffAt hUz).differentiableAt (by simp)).neg)).mul
        ((differentiableAt_const (1 : ℝ)).sub ((ht_diff z hz).pow 2)))
      exact (Real.differentiableAt_log (ht_pos z hz).ne').comp z harg_d
    have hα'_diff : ∀ z ∈ U, DifferentiableAt ℝ α' z := fun z hz ↦ by
      have hUz := hU.mem_nhds hz
      rw [show α' = fun w ↦ Real.log (Real.exp (-α w) * ((1 - t w) / (1 + t w))) from
        funext fun w ↦ backlundFirstKindAlpha_def _ _ _ _ _]
      have harg_d := (Real.differentiable_exp.differentiableAt.comp z
          ((hα.contDiffAt hUz).differentiableAt (by simp)).neg).mul
        (differentiableAt_fun_div ((differentiableAt_const (1 : ℝ)).sub (ht_diff z hz))
          ((differentiableAt_const (1 : ℝ)).add (ht_diff z hz)) (h1_add_t_ne z hz))
      exact (Real.differentiableAt_log (ha_pos z hz).ne').comp z harg_d
    have htx_eq : ∀ z ∈ U,
        partialX t z = (t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
          (lam z / om z) * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z)) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hh_d := (hh.contDiffAt hUz).differentiableAt (by simp)
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      obtain ⟨hhx, _, _, _⟩ := hgov z hz
      obtain ⟨⟨_, _, hox, hpx, _⟩, _⟩ := hlax z hz
      have homz := hom_ne z hz; have hsh := hsinh_α z hz
      have hd_div := differentiableAt_fun_div hphi_d hom_d homz
      have hd_exp := Real.differentiable_exp.differentiableAt.comp z hξ_d
      rw [show t = fun w ↦ h w - (phi w / om w) * Real.exp (ξ w) from
          funext fun w ↦ backlundFirstKindT_def _ _ _ _,
        partialX_sub (f := h) (g := fun w ↦ (phi w / om w) * Real.exp (ξ w))
            hh_d (hd_div.mul hd_exp),
        partialX_mul (f := fun w ↦ phi w / om w) (g := fun w ↦ Real.exp (ξ w)) hd_div hd_exp,
        partialX_div hphi_d hom_d homz, partialX_exp hξ_d, hhx, hpx, hox]
      field_simp [hsh, homz]; ring
    have hty_eq : ∀ z ∈ U,
        partialY t z = (t z + Real.sinh (α z) / Real.cosh (α z)) * partialY ξ z -
          (mu z / om z) * Real.exp (ξ z) * (Real.sinh (α z) + t z * Real.cosh (α z)) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hh_d := (hh.contDiffAt hUz).differentiableAt (by simp)
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      obtain ⟨_, hhy, _, _⟩ := hgov z hz
      obtain ⟨_, ⟨_, _, hoy, hpy, _⟩⟩ := hlax z hz
      have homz := hom_ne z hz; have hch : Real.cosh (α z) ≠ 0 := (Real.cosh_pos _).ne'
      have hd_div := differentiableAt_fun_div hphi_d hom_d homz
      have hd_exp := Real.differentiable_exp.differentiableAt.comp z hξ_d
      rw [show t = fun w ↦ h w - (phi w / om w) * Real.exp (ξ w) from
          funext fun w ↦ backlundFirstKindT_def _ _ _ _,
        partialY_sub (f := h) (g := fun w ↦ (phi w / om w) * Real.exp (ξ w))
            hh_d (hd_div.mul hd_exp),
        partialY_mul (f := fun w ↦ phi w / om w) (g := fun w ↦ Real.exp (ξ w)) hd_div hd_exp,
        partialY_div hphi_d hom_d homz, partialY_exp hξ_d, hhy, hpy, hoy]
      field_simp [hch, homz]; ring
    have hxip_x_eq : ∀ z ∈ U,
        partialX ξ' z = (Real.exp (ξ z) * Real.sinh (α z) +
          Real.exp (ξ' z) * Real.sinh (α' z)) * (lam z / om z) -
          partialX ξ z - 2 * t z * partialX t z / (1 - t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      have hchi_d := (hchi.contDiffAt hUz).differentiableAt (by simp)
      have htd := ht_diff z hz; have hnud := hnu_diff z hz
      obtain ⟨⟨_, _, hox, hpx, hcx⟩, _⟩ := hlax z hz
      obtain ⟨_, _, _, hH_val, _, _, _, _, _⟩ :=
        thm_main2_1st_algebra hm (hom_ne z hz) (hnu_ne z hz) (ht_pos z hz) (ha_pos z hz)
      have homz := hom_ne z hz; have hnuz' : nu z ≠ 0 := hnu_ne z hz
      have h1t2 := h1_sub_t2_ne z hz; have h2om : 2 * om z ≠ 0 := mul_ne_zero two_ne_zero homz
      have hnux :
          partialX nu z = -(lam z / om z) * nu z * (Real.exp (ξ' z) * Real.sinh (α' z)) := by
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
      have hd_om_nu := differentiableAt_fun_div hom_d hnud hnuz'
      have hd_qomnu := hd_om_nu.const_mul (q_n / 2)
      have hd_exp_nξ : DifferentiableAt ℝ (fun w ↦ Real.exp (-ξ w)) z := hξ_d.fun_neg.exp
      have hd_1t2 := (differentiableAt_const (1 : ℝ)).fun_sub (htd.fun_pow 2)
      have hd_pref := hd_qomnu.fun_mul hd_exp_nξ
      conv_lhs =>
        rw [show ξ' = fun w ↦ Real.log ((q_n / 2) * (om w / nu w) * Real.exp (-ξ w) *
          (1 - t w ^ 2)) from funext fun w ↦ backlundFirstKindXi_def _ _ _ _ _ _]
      rw [partialX_log (hd_pref.fun_mul hd_1t2) (ht_pos z hz).ne',
        partialX_mul hd_pref hd_1t2, partialX_mul hd_qomnu hd_exp_nξ,
        partialX_const_mul (q_n / 2) hd_om_nu, partialX_div hom_d hnud hnuz',
        partialX_exp (f := fun w ↦ -ξ w) hξ_d.fun_neg,
        partialX_sub (differentiableAt_const (1 : ℝ)) (htd.fun_pow 2), partialX_sq htd,
        show partialX (fun _ : Plane2 ↦ (1 : ℝ)) z = 0 by simp [partialX_def],
        show partialX (fun w ↦ -ξ w) z = -partialX ξ z by simp [partialX_def], hox, hnux]
      have hqn : q_n ≠ 0 := by intro h0; have := ht_pos z hz; simp [h0] at this
      have hexp_ne : Real.exp (-ξ z) ≠ 0 := Real.exp_ne_zero _
      field_simp [hqn, homz, hnuz', hexp_ne, h1t2]; ring
    have hxip_y_eq : ∀ z ∈ U,
        partialY ξ' z = (Real.exp (ξ z) * Real.cosh (α z) -
          Real.exp (ξ' z) * Real.cosh (α' z)) * (mu z / om z) -
          partialY ξ z - 2 * t z * partialY t z / (1 - t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hξ_d := (hξ.contDiffAt hUz).differentiableAt (by simp)
      have hom_d := (hom.contDiffAt hUz).differentiableAt (by simp)
      have hphi_d := (hphi.contDiffAt hUz).differentiableAt (by simp)
      have hchi_d := (hchi.contDiffAt hUz).differentiableAt (by simp)
      have htd := ht_diff z hz; have hnud := hnu_diff z hz
      obtain ⟨_, ⟨_, _, hoy, hpy, hcy⟩⟩ := hlax z hz
      obtain ⟨_, _, _, _, hK_val, _, _, _, _⟩ :=
        thm_main2_1st_algebra hm (hom_ne z hz) (hnu_ne z hz) (ht_pos z hz) (ha_pos z hz)
      have homz := hom_ne z hz; have hnuz' : nu z ≠ 0 := hnu_ne z hz
      have h1t2 := h1_sub_t2_ne z hz; have h2om : 2 * om z ≠ 0 := mul_ne_zero two_ne_zero homz
      have hnuy : partialY nu z = (mu z / om z) * nu z * (Real.exp (ξ' z) * Real.cosh (α' z)) := by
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
      have hd_om_nu := differentiableAt_fun_div hom_d hnud hnuz'
      have hd_qomnu := hd_om_nu.const_mul (q_n / 2)
      have hd_exp_nξ : DifferentiableAt ℝ (fun w ↦ Real.exp (-ξ w)) z := hξ_d.fun_neg.exp
      have hd_1t2 := (differentiableAt_const (1 : ℝ)).fun_sub (htd.fun_pow 2)
      have hd_pref := hd_qomnu.fun_mul hd_exp_nξ
      conv_lhs =>
        rw [show ξ' = fun w ↦ Real.log ((q_n / 2) * (om w / nu w) * Real.exp (-ξ w) *
          (1 - t w ^ 2)) from funext fun w ↦ backlundFirstKindXi_def _ _ _ _ _ _]
      rw [partialY_log (hd_pref.fun_mul hd_1t2) (ht_pos z hz).ne',
        partialY_mul hd_pref hd_1t2, partialY_mul hd_qomnu hd_exp_nξ,
        partialY_const_mul (q_n / 2) hd_om_nu, partialY_div hom_d hnud hnuz',
        partialY_exp (f := fun w ↦ -ξ w) hξ_d.fun_neg,
        partialY_sub (differentiableAt_const (1 : ℝ)) (htd.fun_pow 2), partialY_sq htd,
        show partialY (fun _ : Plane2 ↦ (1 : ℝ)) z = 0 by simp [partialY_def],
        show partialY (fun w ↦ -ξ w) z = -partialY ξ z by simp [partialY_def], hoy, hnuy]
      have hqn : q_n ≠ 0 := by intro h0; have := ht_pos z hz; simp [h0] at this
      have hexp_ne : Real.exp (-ξ z) ≠ 0 := Real.exp_ne_zero _
      field_simp [hqn, homz, hnuz', hexp_ne, h1t2]; ring
    have hap_x_eq : ∀ z ∈ U, partialX α' z = -partialX α z - 2 * partialX t z / (1 - t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hα_d := (hα.contDiffAt hUz).differentiableAt (by simp); have htd := ht_diff z hz
      have h1t := h1_add_t_ne z hz; have h1mt := h1_sub_t_ne z hz
      have hd_exp := Real.differentiable_exp.differentiableAt.comp z hα_d.neg
      have hd_num := (differentiableAt_const (1 : ℝ)).sub htd
      have hd_den := (differentiableAt_const (1 : ℝ)).add htd
      have hd_quot := differentiableAt_fun_div hd_num hd_den h1t
      rw [show α' = fun w ↦ Real.log (Real.exp (-α w) * ((1 - t w) / (1 + t w))) from
          funext fun w ↦ backlundFirstKindAlpha_def _ _ _ _ _,
        partialX_log (f := fun w ↦ Real.exp (-α w) * ((1 - t w) / (1 + t w)))
          (hd_exp.mul hd_quot) (ha_pos z hz).ne',
        partialX_mul (f := fun w ↦ Real.exp (-α w)) (g := fun w ↦ (1 - t w) / (1 + t w))
          hd_exp hd_quot, partialX_exp (f := fun w ↦ -α w) hα_d.neg,
        partialX_div (f := fun w ↦ 1 - t w) (g := fun w ↦ 1 + t w) hd_num hd_den h1t,
        partialX_sub (f := fun _ : Plane2 ↦ (1 : ℝ)) (g := t) (differentiableAt_const (1 : ℝ)) htd,
        partialX_add (f := fun _ : Plane2 ↦ (1 : ℝ)) (g := t) (differentiableAt_const (1 : ℝ)) htd,
        show partialX (fun _ : Plane2 ↦ (1 : ℝ)) z = 0 by simp [partialX_def],
        show partialX (fun w ↦ -α w) z = -partialX α z by simp [partialX_def],
        show 1 - t z ^ 2 = (1 - t z) * (1 + t z) by ring]
      have hexp_ne : Real.exp (-α z) ≠ 0 := Real.exp_ne_zero _
      field_simp [hexp_ne, h1t, h1mt]; ring
    have hap_y_eq : ∀ z ∈ U, partialY α' z = -partialY α z - 2 * partialY t z / (1 - t z ^ 2) := by
      intro z hz; have hUz := hU.mem_nhds hz
      have hα_d := (hα.contDiffAt hUz).differentiableAt (by simp); have htd := ht_diff z hz
      have h1t := h1_add_t_ne z hz; have h1mt := h1_sub_t_ne z hz
      have hd_exp := Real.differentiable_exp.differentiableAt.comp z hα_d.neg
      have hd_num := (differentiableAt_const (1 : ℝ)).sub htd
      have hd_den := (differentiableAt_const (1 : ℝ)).add htd
      have hd_quot := differentiableAt_fun_div hd_num hd_den h1t
      rw [show α' = fun w ↦ Real.log (Real.exp (-α w) * ((1 - t w) / (1 + t w))) from
          funext fun w ↦ backlundFirstKindAlpha_def _ _ _ _ _,
        partialY_log (f := fun w ↦ Real.exp (-α w) * ((1 - t w) / (1 + t w)))
          (hd_exp.mul hd_quot) (ha_pos z hz).ne',
        partialY_mul (f := fun w ↦ Real.exp (-α w)) (g := fun w ↦ (1 - t w) / (1 + t w))
          hd_exp hd_quot, partialY_exp (f := fun w ↦ -α w) hα_d.neg,
        partialY_div (f := fun w ↦ 1 - t w) (g := fun w ↦ 1 + t w) hd_num hd_den h1t,
        partialY_sub (f := fun _ : Plane2 ↦ (1 : ℝ)) (g := t) (differentiableAt_const (1 : ℝ)) htd,
        partialY_add (f := fun _ : Plane2 ↦ (1 : ℝ)) (g := t) (differentiableAt_const (1 : ℝ)) htd,
        show partialY (fun _ : Plane2 ↦ (1 : ℝ)) z = 0 by simp [partialY_def],
        show partialY (fun w ↦ -α w) z = -partialY α z by simp [partialY_def],
        show 1 - t z ^ 2 = (1 - t z) * (1 + t z) by ring]
      have hexp_ne : Real.exp (-α z) ≠ 0 := Real.exp_ne_zero _
      field_simp [hexp_ne, h1t, h1mt]; ring
    intro pt hpt
    have hU_pt := hU.mem_nhds hpt
    have hsh'_pt := hsinh_α' pt hpt; have hch' : Real.cosh (α' pt) ≠ 0 := (Real.cosh_pos _).ne'
    have hom_pt := hom_ne pt hpt; have h1t2_pt := h1_sub_t2_ne pt hpt
    have hsh_pt := hsinh_α pt hpt; have hch_pt : Real.cosh (α pt) ≠ 0 := (Real.cosh_pos _).ne'
    have hnuz := hnu_ne pt hpt
    have hexp_ξ_ne : Real.exp (ξ pt) ≠ 0 := Real.exp_ne_zero _
    have hch2 : Real.cosh (α pt) ^ 2 - Real.sinh (α pt) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (α pt)
    have ht_h : h pt = t pt + (phi pt / om pt) * Real.exp (ξ pt) := by
      dsimp only [t]; rw [backlundFirstKindT_def]; ring
    have hα_d := (hα.contDiffAt hU_pt).differentiableAt (by simp)
    have hξ_d := (hξ.contDiffAt hU_pt).differentiableAt (by simp)
    have hlam_d := (hlam.contDiffAt hU_pt).differentiableAt (by simp)
    have hom_d := (hom.contDiffAt hU_pt).differentiableAt (by simp)
    have hphi_d := (hphi.contDiffAt hU_pt).differentiableAt (by simp)
    have hξx_d : DifferentiableAt ℝ (partialX ξ) pt := by
      rw [show partialX ξ = fun z ↦ fderiv ℝ ξ z (EuclideanSpace.single 0 1) from
        funext (partialX_def ξ)]
      exact (((hξ.contDiffAt hU_pt).fderiv_right (m := 1) (by decide)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const _)
    have hexp_ξ' : Real.exp (ξ' pt) = (q_n / 2) * (om pt / nu pt) * Real.exp (-ξ pt) *
        (1 - t pt ^ 2) := by
      dsimp only [ξ']; rw [backlundFirstKindXi_def]; exact Real.exp_log (ht_pos pt hpt)
    have hchi_sub : chi pt = nu pt + q_n * phi pt ^ 2 / (2 * om pt) := by
      dsimp only [nu]; rw [backlundNu_def]; ring
    have hlam_sq : lam pt ^ 2 = 2 * m * om pt * nu pt - mu pt ^ 2 - om pt ^ 2 := by
      have hinv_pt := hinv pt hpt; rw [scalarLaxPairInvariant_def] at hinv_pt
      rw [hchi_sub] at hinv_pt; field_simp [hom_pt] at hinv_pt ⊢; linarith
    obtain ⟨hsinh_α'_rat, hcosh_α'_rat⟩ :=
      backlundFirstKind_sinh_cosh_alpha' (ha_pos pt hpt) (h1_add_t_ne pt hpt) (h1_sub_t_ne pt hpt)
    have hnum_ne : -(1 + t pt ^ 2) * Real.sinh (α pt) - 2 * t pt * Real.cosh (α pt) ≠ 0 := by
      intro h0; have hs := hsinh_α'_rat; rw [h0, zero_div] at hs; exact hsh'_pt hs
    have hden_ne : (1 + t pt ^ 2) * Real.cosh (α pt) + 2 * t pt * Real.sinh (α pt) ≠ 0 := by
      intro h0; have hc := hcosh_α'_rat; rw [h0, zero_div] at hc; exact hch' hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨_, _, hox, hpx, _⟩, _⟩ := hlax pt hpt
      have hd_div := differentiableAt_fun_div hphi_d hom_d hom_pt
      have hd_exp := Real.differentiable_exp.differentiableAt.comp pt (hξ'_diff pt hpt)
      rw [show h' = fun z ↦ t z + (phi z / om z) * Real.exp (ξ' z) from
          funext fun z ↦ backlundFirstKindH_def _ _ _ _ _ _,
        partialX_add (f := t) (g := fun z ↦ (phi z / om z) * Real.exp (ξ' z))
          (ht_diff pt hpt) (hd_div.mul hd_exp),
        partialX_mul (f := fun z ↦ phi z / om z) (g := fun z ↦ Real.exp (ξ' z)) hd_div hd_exp,
        partialX_div hphi_d hom_d hom_pt, partialX_exp (hξ'_diff pt hpt),
        hxip_x_eq pt hpt, htx_eq pt hpt, hpx, hox]
      dsimp only [ξ', t, nu] at hexp_ξ' ht_h h1t2_pt hnum_ne hnuz ⊢
      simp only [backlundNu_def] at hexp_ξ' hnuz ⊢
      rw [hexp_ξ', hsinh_α'_rat, hcosh_α'_rat]
      have hex_exi : Real.exp (ξ pt) * Real.exp (-ξ pt) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      generalize backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) = tv
        at ht_h hom_pt hsh_pt hexp_ξ_ne h1t2_pt hnum_ne hnuz hex_exi ⊢
      rw [ht_h]
      generalize Real.sinh (α pt) = sha, Real.cosh (α pt) = cha,
        Real.exp (ξ pt) = ex, Real.exp (-ξ pt) = exi,
        om pt = omv, phi pt = phiv, chi pt = chiv, lam pt = lamv,
        partialX ξ pt = ξx
        at hom_pt hsh_pt hexp_ξ_ne h1t2_pt hnum_ne hnuz hex_exi ⊢
      rw [eq_inv_of_mul_eq_one_right hex_exi]
      field_simp [hom_pt, hsh_pt, hexp_ξ_ne, h1t2_pt, hnum_ne, hnuz]
      obtain ⟨nu2v, hnu2_def⟩ : ∃ x, omv * 2 * chiv - phiv ^ 2 * q_n = x := ⟨_, rfl⟩
      obtain ⟨num2v, hnum2_def⟩ : ∃ x, -(sha * (1 + tv ^ 2)) - tv * cha * 2 = x := ⟨_, rfl⟩
      have hnu2_ne : nu2v ≠ 0 := by
        rw [← hnu2_def]; intro h0; apply hnuz; field_simp [hom_pt]; linarith
      have hnum2_ne : num2v ≠ 0 := by
        rw [← hnum2_def]; intro h0; apply hnum_ne; linarith
      rw [hnu2_def, hnum2_def]
      field_simp [hnu2_ne, hnum2_ne]
      rw [← hnu2_def, ← hnum2_def]; ring
    · obtain ⟨_, ⟨_, _, hoy, hpy, _⟩⟩ := hlax pt hpt
      have hd_div := differentiableAt_fun_div hphi_d hom_d hom_pt
      have hd_exp := Real.differentiable_exp.differentiableAt.comp pt (hξ'_diff pt hpt)
      rw [show h' = fun z ↦ t z + (phi z / om z) * Real.exp (ξ' z) from
          funext fun z ↦ backlundFirstKindH_def _ _ _ _ _ _,
        partialY_add (f := t) (g := fun z ↦ (phi z / om z) * Real.exp (ξ' z))
          (ht_diff pt hpt) (hd_div.mul hd_exp),
        partialY_mul (f := fun z ↦ phi z / om z) (g := fun z ↦ Real.exp (ξ' z)) hd_div hd_exp,
        partialY_div hphi_d hom_d hom_pt, partialY_exp (hξ'_diff pt hpt),
        hxip_y_eq pt hpt, hty_eq pt hpt, hpy, hoy]
      dsimp only [ξ', t, nu] at hexp_ξ' ht_h h1t2_pt hden_ne hnuz ⊢
      simp only [backlundNu_def] at hexp_ξ' hnuz ⊢
      rw [hexp_ξ', hsinh_α'_rat, hcosh_α'_rat]
      have hex_exi : Real.exp (ξ pt) * Real.exp (-ξ pt) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      generalize backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) = tv
        at ht_h hom_pt hch_pt hexp_ξ_ne h1t2_pt hden_ne hnuz hex_exi ⊢
      rw [ht_h]
      generalize Real.sinh (α pt) = sha, Real.cosh (α pt) = cha,
        Real.exp (ξ pt) = ex, Real.exp (-ξ pt) = exi,
        om pt = omv, phi pt = phiv, chi pt = chiv, mu pt = muv,
        partialY ξ pt = ξy
        at hom_pt hch_pt hexp_ξ_ne h1t2_pt hden_ne hnuz hex_exi ⊢
      rw [eq_inv_of_mul_eq_one_right hex_exi]
      field_simp [hom_pt, hch_pt, hexp_ξ_ne, h1t2_pt, hden_ne, hnuz]
      obtain ⟨nu2v, hnu2_def⟩ : ∃ x, omv * 2 * chiv - phiv ^ 2 * q_n = x := ⟨_, rfl⟩
      obtain ⟨den2v, hden2_def⟩ : ∃ x, cha * (1 + tv ^ 2) + tv * sha * 2 = x := ⟨_, rfl⟩
      have hnu2_ne : nu2v ≠ 0 := by
        rw [← hnu2_def]; intro h0; apply hnuz; field_simp [hom_pt]; linarith
      have hden2_ne : den2v ≠ 0 := by
        rw [← hden2_def]; intro h0; apply hden_ne; linarith
      rw [hnu2_def, hden2_def]
      field_simp [hnu2_ne, hden2_ne]
      rw [← hnu2_def, ← hden2_def]; ring
    · let tx_fn : Plane2 → ℝ := fun z ↦
        (t z + Real.cosh (α z) / Real.sinh (α z)) * partialX ξ z -
          (lam z / om z) * Real.exp (ξ z) * (Real.cosh (α z) + t z * Real.sinh (α z))
      let xip_x_fn : Plane2 → ℝ := fun z ↦
        (Real.exp (ξ z) * Real.sinh (α z) + Real.exp (ξ' z) * Real.sinh (α' z)) *
          (lam z / om z) - partialX ξ z - 2 * t z * tx_fn z / (1 - t z ^ 2)
      have htd := ht_diff pt hpt
      have hξ'd := hξ'_diff pt hpt
      have hα'd := hα'_diff pt hpt
      have hd_ch : DifferentiableAt ℝ (fun z ↦ Real.cosh (α z)) pt := hα_d.cosh
      have hd_sh : DifferentiableAt ℝ (fun z ↦ Real.sinh (α z)) pt := hα_d.sinh
      have hd_coth : DifferentiableAt ℝ (fun z ↦ Real.cosh (α z) / Real.sinh (α z)) pt :=
        differentiableAt_fun_div hd_ch hd_sh hsh_pt
      have hd_lomo := differentiableAt_fun_div hlam_d hom_d hom_pt
      have hd_exp_ξ : DifferentiableAt ℝ (fun z ↦ Real.exp (ξ z)) pt := hξ_d.exp
      have hd_fac : DifferentiableAt ℝ (fun z ↦ Real.cosh (α z) + t z * Real.sinh (α z)) pt :=
        hd_ch.fun_add (htd.fun_mul hd_sh)
      have htx_fn_diff : DifferentiableAt ℝ tx_fn pt :=
        ((htd.fun_add hd_coth).fun_mul hξx_d).fun_sub ((hd_lomo.fun_mul hd_exp_ξ).fun_mul hd_fac)
      have htx_fn_y : partialY tx_fn pt =
          (partialY t pt - partialY α pt / Real.sinh (α pt) ^ 2) * partialX ξ pt +
          (t pt + Real.cosh (α pt) / Real.sinh (α pt)) * partialXY ξ pt -
          (((partialY lam pt * om pt - lam pt * partialY om pt) / om pt ^ 2 * Real.exp (ξ pt) +
              (lam pt / om pt) * (Real.exp (ξ pt) * partialY ξ pt)) *
            (Real.cosh (α pt) + t pt * Real.sinh (α pt)) +
            (lam pt / om pt) * Real.exp (ξ pt) * (Real.sinh (α pt) * partialY α pt +
              (partialY t pt * Real.sinh (α pt) + t pt * (Real.cosh (α pt) * partialY α pt)))) := by
        dsimp only [tx_fn]
        rw [partialY_sub ((htd.fun_add hd_coth).fun_mul hξx_d)
              ((hd_lomo.fun_mul hd_exp_ξ).fun_mul hd_fac),
          partialY_mul (htd.fun_add hd_coth) hξx_d, partialY_add htd hd_coth,
          partialY_div hd_ch hd_sh hsh_pt, partialY_cosh hα_d, partialY_sinh hα_d,
          partialY_mul (hd_lomo.fun_mul hd_exp_ξ) hd_fac, partialY_mul hd_lomo hd_exp_ξ,
          partialY_div hlam_d hom_d hom_pt, partialY_exp hξ_d,
          partialY_add hd_ch (htd.fun_mul hd_sh), partialY_cosh hα_d,
          partialY_mul htd hd_sh, partialY_sinh hα_d, ← partialXY_def]
        have hnum_coth : (Real.sinh (α pt) * partialY α pt * Real.sinh (α pt) -
            Real.cosh (α pt) * (Real.cosh (α pt) * partialY α pt)) / Real.sinh (α pt) ^ 2 =
            -partialY α pt / Real.sinh (α pt) ^ 2 := by
          congr 1; linear_combination -partialY α pt * hch2
        rw [hnum_coth]; ring
      have hev_xipx : partialX ξ' =ᶠ[nhds pt] xip_x_fn := by
        filter_upwards [hU_pt] with z hz; rw [hxip_x_eq z hz, htx_eq z hz]
      rw [partialXY_def, partialY_def, hev_xipx.fderiv_eq, ← partialY_def]
      have hd_eξ' : DifferentiableAt ℝ (fun z ↦ Real.exp (ξ' z)) pt := hξ'd.exp
      have hd_sh' : DifferentiableAt ℝ (fun z ↦ Real.sinh (α' z)) pt := hα'd.sinh
      have hd_esh : DifferentiableAt ℝ (fun z ↦ Real.exp (ξ z) * Real.sinh (α z)) pt :=
        hd_exp_ξ.fun_mul hd_sh
      have hd_esh' : DifferentiableAt ℝ (fun z ↦ Real.exp (ξ' z) * Real.sinh (α' z)) pt :=
        hd_eξ'.fun_mul hd_sh'
      have hd_num : DifferentiableAt ℝ (fun z ↦ 2 * t z * tx_fn z) pt :=
        (htd.const_mul 2).fun_mul htx_fn_diff
      have hd_den : DifferentiableAt ℝ (fun z ↦ 1 - t z ^ 2) pt :=
        (differentiableAt_const (1 : ℝ)).fun_sub (htd.fun_pow 2)
      dsimp only [xip_x_fn]
      rw [partialY_sub (((hd_esh.fun_add hd_esh').fun_mul hd_lomo).fun_sub hξx_d)
            (differentiableAt_fun_div hd_num hd_den h1t2_pt),
        partialY_sub ((hd_esh.fun_add hd_esh').fun_mul hd_lomo) hξx_d,
        partialY_mul (hd_esh.fun_add hd_esh') hd_lomo, partialY_add hd_esh hd_esh',
        partialY_mul hd_exp_ξ hd_sh, partialY_mul hd_eξ' hd_sh',
        partialY_exp hξ_d, partialY_sinh hα_d,
        partialY_exp hξ'd, partialY_sinh hα'd,
        partialY_div hlam_d hom_d hom_pt, partialY_div hd_num hd_den h1t2_pt,
        partialY_mul (htd.const_mul 2) htx_fn_diff,
        partialY_const_mul 2 htd,
        partialY_sub (differentiableAt_const (1 : ℝ)) (htd.fun_pow 2),
        partialY_sq htd,
        show partialY (fun _ : Plane2 ↦ (1 : ℝ)) pt = 0 by simp [partialY_def],
        ← partialXY_def, htx_fn_y]
      obtain ⟨_, _, hξxy_orig, _⟩ := hgov pt hpt
      obtain ⟨_, ⟨hly, _, hoy, _, _⟩⟩ := hlax pt hpt
      have htx_pt : tx_fn pt = partialX t pt := (htx_eq pt hpt).symm
      dsimp only [t, nu, ξ', α'] at hexp_ξ'
      rw [htx_pt, hxip_x_eq pt hpt, hxip_y_eq pt hpt, hap_x_eq pt hpt, hap_y_eq pt hpt,
        htx_eq pt hpt, hty_eq pt hpt, hξxy_orig, hly, hoy]
      dsimp only [t, nu, ξ', α'] at hsh_pt hch_pt hnum_ne hden_ne ⊢
      dsimp only [t, nu, ξ', α'] at h1t2_pt hnuz hom_pt hlam_sq
      rw [hexp_ξ', hsinh_α'_rat, hcosh_α'_rat]
      generalize backlundFirstKindT (h pt) (ξ pt) (om pt) (phi pt) = tv,
        backlundNu q_n (om pt) (phi pt) (chi pt) = nuv
        at hsh_pt hch_pt hnum_ne hden_ne h1t2_pt hnuz hom_pt hlam_sq ⊢
      generalize partialXX ξ pt = ξxx, partialYY ξ pt = ξyy,
        partialX ξ pt = ξx, partialY ξ pt = ξy, partialX α pt = αx, partialY α pt = αy,
        Real.sinh (α pt) = sha, Real.cosh (α pt) = cha,
        Real.exp (ξ pt) = ex, Real.exp (-ξ pt) = exi,
        om pt = omv, phi pt = phiv, lam pt = lamv, mu pt = muv
        at hsh_pt hch_pt hch2 hnum_ne hden_ne h1t2_pt hnuz hom_pt hlam_sq ⊢
      clear * - hom_pt hnuz hsh_pt hch_pt hch2 h1t2_pt hnum_ne hden_ne
      exact thm_main2_1st_eq3_algebra hom_pt hnuz hsh_pt hch_pt hch2
        h1t2_pt hnum_ne hden_ne
    · exact thm_main2_1st_eq4 hU hm hα hξ hlam hmu hom hsinh_α hom_ne hnu_ne
        ht_pos ha_pos hsinh_α' (fun _ ↦ rfl) (fun _ ↦ rfl)
        ((GoverningFirstKind_def _ _ _ _).mpr hgov) ((ScalarLaxPair_def _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _).mpr hlax)
        hinv h1_sub_t2_ne h1_add_t_ne h1_sub_t_ne hξ'_diff hα'_diff
        htx_eq hty_eq hxip_x_eq hxip_y_eq hap_x_eq hap_y_eq pt hpt

end Papers.arxiv_2510_19284

end
