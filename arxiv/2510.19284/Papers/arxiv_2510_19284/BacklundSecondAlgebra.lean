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

public import Papers.arxiv_2510_19284.GoverningSecondKind
public import Papers.arxiv_2510_19284.BacklundFirstAlgebra

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Parametrization for the 2nd-Kind Bäcklund Transformation

Algebraic definitions and pointwise identities for the 2nd-kind Bäcklund transformation
(`Theorem 5.2`, `main.tex:764-783`) from Section 5 of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Transformed potentials**: `backlundSecondKindXi`, `backlundSecondKindAlpha`,
   `backlundSecondKindH` (with `_def` unfolding lemmas).
2. **Trigonometric and pointwise representation**: `backlundSecondKind_sin_cos_alpha'` and
   `thm_main2_2nd_algebra` (`A_1' = \cos \alpha' + h' \sin \alpha'`,
   `A_2' = \sin \alpha' - h' \cos \alpha'`, `H_\circ' = e^{\xi'} \sin \alpha'`,
   `K_\circ' = -e^{\xi'} \cos \alpha'`, auxiliary scalars `H, K`).
3. **Mixed-partial algebra kernel**: `thm_main2_2nd_eq3_algebra`.

## Main declarations

- `Papers.arxiv_2510_19284.backlundSecondKindXi`,
  `Papers.arxiv_2510_19284.backlundSecondKindXi_def`,
  `Papers.arxiv_2510_19284.backlundSecondKindAlpha`,
  `Papers.arxiv_2510_19284.backlundSecondKindAlpha_def`,
  `Papers.arxiv_2510_19284.backlundSecondKindH`,
  `Papers.arxiv_2510_19284.backlundSecondKindH_def`.
- `Papers.arxiv_2510_19284.backlundSecondKind_sin_cos_alpha'`,
  `Papers.arxiv_2510_19284.thm_main2_2nd_algebra`,
  `Papers.arxiv_2510_19284.thm_main2_2nd_eq3_algebra`.

## Source correspondence

- `main.tex` (Section 5, Theorem 5.2, `main.tex:764-783`).

## Formalization notes

- `main.tex:777` (Theorem 5.2): prints `A_2' = \sin\alpha' - h'\cosh\alpha'` instead of
  `A_2' = \sin\alpha' - h'\cos\alpha'`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### 2nd-kind Bäcklund potential definitions and algebraic parametrization -/

/-- Transformed potential `\xi'` in the 2nd-kind Bäcklund transformation (`main.tex:768`). -/
def backlundSecondKindXi (q_n h ξ om phi chi : ℝ) : ℝ :=
  Real.log ((q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
    (1 + backlundFirstKindT h ξ om phi ^ 2))

theorem backlundSecondKindXi_def (q_n h ξ om phi chi : ℝ) :
    backlundSecondKindXi q_n h ξ om phi chi =
      Real.log ((q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
        (1 + backlundFirstKindT h ξ om phi ^ 2)) := by
  rfl

/-- Transformed potential `\alpha' = \alpha - 2 \arctan t` in the 2nd-kind Bäcklund
transformation, satisfying `e^{i\alpha'} = e^{i\alpha} \frac{1 - i t}{1 + i t}`
(`main.tex:769`). -/
def backlundSecondKindAlpha (h α ξ om phi : ℝ) : ℝ :=
  α - 2 * Real.arctan (backlundFirstKindT h ξ om phi)

theorem backlundSecondKindAlpha_def (h α ξ om phi : ℝ) :
    backlundSecondKindAlpha h α ξ om phi =
      α - 2 * Real.arctan (backlundFirstKindT h ξ om phi) := by
  rfl

/-- Transformed potential `h' = -t + \frac{\varphi}{\omega} e^{\xi'}` in the 2nd-kind Bäcklund
transformation (`main.tex:770`). -/
def backlundSecondKindH (q_n h ξ om phi chi : ℝ) : ℝ :=
  -backlundFirstKindT h ξ om phi + (phi / om) * Real.exp (backlundSecondKindXi q_n h ξ om phi chi)

theorem backlundSecondKindH_def (q_n h ξ om phi chi : ℝ) :
    backlundSecondKindH q_n h ξ om phi chi =
      -backlundFirstKindT h ξ om phi +
        (phi / om) * Real.exp (backlundSecondKindXi q_n h ξ om phi chi) := by
  rfl

/-- Rational expressions for `\sin \alpha'` and `\cos \alpha'` in terms of `t`, `\sin \alpha`,
and `\cos \alpha` in the 2nd-kind Bäcklund transformation. -/
theorem backlundSecondKind_sin_cos_alpha' {h α ξ om phi : ℝ} :
    let t := backlundFirstKindT h ξ om phi
    let α' := backlundSecondKindAlpha h α ξ om phi
    Real.sin α' = ((1 - t ^ 2) * Real.sin α - 2 * t * Real.cos α) / (1 + t ^ 2) ∧
    Real.cos α' = ((1 - t ^ 2) * Real.cos α + 2 * t * Real.sin α) / (1 + t ^ 2) := by
  dsimp only
  obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
  have ht2p : 0 < 1 + t ^ 2 := by positivity
  have ht2n : 1 + t ^ 2 ≠ 0 := ht2p.ne'
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt ht2p.le
  have hc2 : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan]; field_simp [hsq, ht2n]; rw [hsq]; ring
  have hs2 : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]; field_simp [hsq, ht2n]; rw [hsq]
  rw [backlundSecondKindAlpha_def, ht]
  refine ⟨?_, ?_⟩
  · rw [Real.sin_sub, hc2, hs2]; field_simp [ht2n]
  · rw [Real.cos_sub, hc2, hs2]; field_simp [ht2n]

/-- **Theorem 5.2 (algebraic parametrization, `main.tex:764-781`)**:
For a membrane O surface of the 2nd kind, the Bäcklund-transformed coefficients `A_1', A_2',
H_\circ', K_\circ'` take the 2nd-kind form
`A_1' = \cos \alpha' + h' \sin \alpha'`, `A_2' = \sin \alpha' - h' \cos \alpha'`
(printed with a minor typo `\cosh \alpha'` for `\cos \alpha'` in `main.tex:777`),
`H_\circ' = e^{\xi'} \sin \alpha'`, `K_\circ' = -e^{\xi'} \cos \alpha'`. -/
theorem thm_main2_2nd_algebra {q_n m h α ξ om phi chi : ℝ}
    (hm : m ≠ 0) (hom : om ≠ 0)
    (hnu : backlundNu q_n om phi chi ≠ 0)
    (ht_pos : 0 < (q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
      (1 + backlundFirstKindT h ξ om phi ^ 2)) :
    let t := backlundFirstKindT h ξ om phi
    let nu := backlundNu q_n om phi chi
    let ξ' := backlundSecondKindXi q_n h ξ om phi chi
    let α' := backlundSecondKindAlpha h α ξ om phi
    let h' := backlundSecondKindH q_n h ξ om phi chi
    let H₀ := Real.exp ξ * Real.sin α
    let K₀ := -Real.exp ξ * Real.cos α
    let A₁ := Real.cos α + h * Real.sin α
    let A₂ := Real.sin α - h * Real.cos α
    let A₁b := -(q_n / 2) * Real.exp (-ξ) * ((1 - h ^ 2) * Real.sin α - 2 * h * Real.cos α)
    let A₂b := (q_n / 2) * Real.exp (-ξ) * ((1 - h ^ 2) * Real.cos α + 2 * h * Real.sin α)
    let H := backlundAuxH q_n m H₀ A₁ A₁b om phi nu
    let K := backlundAuxK q_n m K₀ A₂ A₂b om phi nu
    Real.exp ξ' = (q_n / 2) * (om / nu) * Real.exp (-ξ) * (1 + t ^ 2) ∧
    h' = -t + (phi / om) * Real.exp ξ' ∧
    H = m * nu * (H₀ - Real.exp ξ' * Real.sin α') ∧
    K = m * nu * (K₀ + Real.exp ξ' * Real.cos α') ∧
    backlundA₁ A₁ H m om phi nu = Real.cos α' + h' * Real.sin α' ∧
    backlundA₂ A₂ K m om phi nu = Real.sin α' - h' * Real.cos α' ∧
    backlundH₀ H₀ H m nu = Real.exp ξ' * Real.sin α' ∧
    backlundK₀ K₀ K m nu = -Real.exp ξ' * Real.cos α' := by
  dsimp only
  have hexp_ξ' : Real.exp (backlundSecondKindXi q_n h ξ om phi chi) =
      (q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
        (1 + backlundFirstKindT h ξ om phi ^ 2) := by
    rw [backlundSecondKindXi_def]; exact Real.exp_log ht_pos
  obtain ⟨hsin_α', hcos_α'⟩ := backlundSecondKind_sin_cos_alpha' (h := h) (α := α)
    (ξ := ξ) (om := om) (phi := phi)
  obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
  rw [ht] at hsin_α' hcos_α'
  have ht_def : h = t + (phi / om) * Real.exp ξ := by
    rw [← ht, backlundFirstKindT_def]; ring
  have ht2_ne : 1 + t ^ 2 ≠ 0 := by positivity
  have hexp_ξ_ne : Real.exp ξ ≠ 0 := Real.exp_ne_zero ξ
  have hbridge1 :
      om * (-(q_n / 2) * Real.exp (-ξ) * ((1 - h ^ 2) * Real.sin α - 2 * h * Real.cos α)) -
        q_n * phi * (Real.cos α + h * Real.sin α) +
        (q_n * phi ^ 2 / (2 * om)) * (Real.exp ξ * Real.sin α) =
      -backlundNu q_n om phi chi *
        Real.exp (backlundSecondKindXi q_n h ξ om phi chi) *
        Real.sin (backlundSecondKindAlpha h α ξ om phi) := by
    rw [hexp_ξ', hsin_α', ht, ht_def, Real.exp_neg]
    field_simp [hom, hnu, ht2_ne, hexp_ξ_ne]
    ring
  have hbridge2 :
      om * ((q_n / 2) * Real.exp (-ξ) * ((1 - h ^ 2) * Real.cos α + 2 * h * Real.sin α)) -
        q_n * phi * (Real.sin α - h * Real.cos α) +
        (q_n * phi ^ 2 / (2 * om)) * (-Real.exp ξ * Real.cos α) =
      backlundNu q_n om phi chi *
        Real.exp (backlundSecondKindXi q_n h ξ om phi chi) *
        Real.cos (backlundSecondKindAlpha h α ξ om phi) := by
    rw [hexp_ξ', hcos_α', ht, ht_def, Real.exp_neg]
    field_simp [hom, hnu, ht2_ne, hexp_ξ_ne]
    ring
  have hH_val : backlundAuxH q_n m (Real.exp ξ * Real.sin α) (Real.cos α + h * Real.sin α)
      (-(q_n / 2) * Real.exp (-ξ) * ((1 - h ^ 2) * Real.sin α - 2 * h * Real.cos α))
      om phi (backlundNu q_n om phi chi) =
      m * backlundNu q_n om phi chi *
        (Real.exp ξ * Real.sin α -
          Real.exp (backlundSecondKindXi q_n h ξ om phi chi) *
            Real.sin (backlundSecondKindAlpha h α ξ om phi)) := by
    rw [backlundAuxH_def]
    linear_combination m * hbridge1
  have hK_val : backlundAuxK q_n m (-Real.exp ξ * Real.cos α) (Real.sin α - h * Real.cos α)
      ((q_n / 2) * Real.exp (-ξ) * ((1 - h ^ 2) * Real.cos α + 2 * h * Real.sin α))
      om phi (backlundNu q_n om phi chi) =
      m * backlundNu q_n om phi chi *
        (-Real.exp ξ * Real.cos α +
          Real.exp (backlundSecondKindXi q_n h ξ om phi chi) *
            Real.cos (backlundSecondKindAlpha h α ξ om phi)) := by
    rw [backlundAuxK_def]
    linear_combination m * hbridge2
  refine ⟨hexp_ξ', backlundSecondKindH_def _ _ _ _ _ _, hH_val, hK_val, ?_, ?_, ?_, ?_⟩
  · rw [backlundA₁_def, backlundSecondKindH_def]
    rw [hH_val, hsin_α', hcos_α', ht, ht_def]
    field_simp [hm, hom, hnu, ht2_ne]
    ring
  · rw [backlundA₂_def, backlundSecondKindH_def]
    rw [hK_val, hsin_α', hcos_α', ht, ht_def]
    field_simp [hm, hom, hnu, ht2_ne]
    ring
  · rw [backlundH₀_def, hH_val]
    field_simp [hm, hnu]
    ring
  · rw [backlundK₀_def, hK_val]
    field_simp [hm, hnu]
    ring

/-- Pure rational-algebra kernel for equation 3 of `GoverningSecondKind` on `(\xi', \alpha')` via
the Weierstrass substitution `u = \sin \alpha / (1 + \cos \alpha)`. -/
theorem thm_main2_2nd_eq3_algebra
    {q_n ξx ξy αx αy sa ca ex exi tv nuv omv lamv muv : ℝ}
    (hom_pt : omv ≠ 0) (hnuz : nuv ≠ 0)
    (hsin_pt : sa ≠ 0) (hcos_pt : ca ≠ 0) (hsc2 : sa ^ 2 + ca ^ 2 = 1)
    (ht2n_pt : 1 + tv ^ 2 ≠ 0)
    (hnum_ne : (1 - tv ^ 2) * sa - 2 * tv * ca ≠ 0)
    (hden_ne : (1 - tv ^ 2) * ca + 2 * tv * sa ≠ 0) :
    (ex * ξy * sa + ex * (ca * αy) +
          (q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
                (-(ex * ca +
                        q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
                          (((1 - tv ^ 2) * ca + 2 * tv * sa) / (1 + tv ^ 2))) *
                      (muv / omv) -
                    ξy +
                  2 * tv * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) /
                    (1 + tv ^ 2)) *
              (((1 - tv ^ 2) * sa - 2 * tv * ca) / (1 + tv ^ 2)) +
            q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
              (((1 - tv ^ 2) * ca + 2 * tv * sa) / (1 + tv ^ 2) *
                (αy - 2 * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) /
                  (1 + tv ^ 2))))) *
        (lamv / omv) +
      (ex * sa +
          q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
            (((1 - tv ^ 2) * sa - 2 * tv * ca) / (1 + tv ^ 2))) *
        (((αx - ξx * (ca / sa)) * muv * omv - lamv * (-ex * ca * muv)) / omv ^ 2) -
    (ξx * ξy + ca * αy / sa * ξx + -sa * αx / ca * ξy) +
  ((2 * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) *
            ((tv + ca / sa) * ξx - lamv / omv * ex * (ca + tv * sa)) +
          2 * tv *
            (((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca) - αy / sa ^ 2) * ξx +
                (tv + ca / sa) * (ξx * ξy + ca * αy / sa * ξx + -sa * αx / ca * ξy) -
              ((((αx - ξx * (ca / sa)) * muv * omv - lamv * (-ex * ca * muv)) / omv ^ 2 * ex +
                    lamv / omv * (ex * ξy)) *
                  (ca + tv * sa) +
                lamv / omv * ex *
                  (-sa * αy +
                    (((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) * sa +
                      tv * (ca * αy)))))) *
        (1 + tv ^ 2) -
      2 * tv * ((tv + ca / sa) * ξx - lamv / omv * ex * (ca + tv * sa)) *
        (2 * tv * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)))) /
    (1 + tv ^ 2) ^ 2 =
  ((ex * sa +
          q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
            (((1 - tv ^ 2) * sa - 2 * tv * ca) / (1 + tv ^ 2))) *
            (lamv / omv) -
          ξx +
        2 * tv * ((tv + ca / sa) * ξx - lamv / omv * ex * (ca + tv * sa)) / (1 + tv ^ 2)) *
      (-(ex * ca +
              q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
                (((1 - tv ^ 2) * ca + 2 * tv * sa) / (1 + tv ^ 2))) *
            (muv / omv) -
          ξy +
        2 * tv * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) / (1 + tv ^ 2)) +
    ((1 - tv ^ 2) * ca + 2 * tv * sa) / (1 + tv ^ 2) *
          (αy - 2 * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) / (1 + tv ^ 2)) /
        (((1 - tv ^ 2) * sa - 2 * tv * ca) / (1 + tv ^ 2)) *
      ((ex * sa +
              q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
                (((1 - tv ^ 2) * sa - 2 * tv * ca) / (1 + tv ^ 2))) *
            (lamv / omv) -
          ξx +
        2 * tv * ((tv + ca / sa) * ξx - lamv / omv * ex * (ca + tv * sa)) / (1 + tv ^ 2)) +
  -(((1 - tv ^ 2) * sa - 2 * tv * ca) / (1 + tv ^ 2)) *
        (αx - 2 * ((tv + ca / sa) * ξx - lamv / omv * ex * (ca + tv * sa)) / (1 + tv ^ 2)) /
      (((1 - tv ^ 2) * ca + 2 * tv * sa) / (1 + tv ^ 2)) *
    (-(ex * ca +
            q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) *
              (((1 - tv ^ 2) * ca + 2 * tv * sa) / (1 + tv ^ 2))) *
          (muv / omv) -
        ξy +
      2 * tv * ((tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca)) / (1 + tv ^ 2)) := by
  have htx_eq : (tv + ca / sa) * ξx - lamv / omv * ex * (ca + tv * sa) =
      ((tv * sa + ca) * ξx * omv - lamv * ex * sa * (ca + tv * sa)) / (sa * omv) := by
    field_simp [hsin_pt, hom_pt]
  have hty_eq : (tv - sa / ca) * ξy - muv / omv * ex * (sa - tv * ca) =
      ((tv * ca - sa) * ξy * omv - muv * ex * ca * (sa - tv * ca)) / (ca * omv) := by
    field_simp [hcos_pt, hom_pt]
  have hex'_eq : q_n / 2 * (omv / nuv) * exi * (1 + tv ^ 2) =
      (q_n * omv * exi * (1 + tv ^ 2)) / (2 * nuv) := by
    field_simp [hnuz]
  obtain ⟨num, hnum_def⟩ : ∃ x, (1 - tv ^ 2) * sa - 2 * tv * ca = x := ⟨_, rfl⟩
  obtain ⟨den, hden_def⟩ : ∃ x, (1 - tv ^ 2) * ca + 2 * tv * sa = x := ⟨_, rfl⟩
  obtain ⟨ex'N, hex'N_def⟩ : ∃ x, q_n * omv * exi * (1 + tv ^ 2) = x := ⟨_, rfl⟩
  obtain ⟨txN, htxN_def⟩ : ∃ x,
      (tv * sa + ca) * ξx * omv - lamv * ex * sa * (ca + tv * sa) = x := ⟨_, rfl⟩
  obtain ⟨tyN, htyN_def⟩ : ∃ x,
      (tv * ca - sa) * ξy * omv - muv * ex * ca * (sa - tv * ca) = x := ⟨_, rfl⟩
  rw [hnum_def] at hnum_ne ⊢
  rw [hden_def] at hden_ne ⊢
  rw [htx_eq, hty_eq, hex'_eq, hex'N_def, htxN_def, htyN_def]
  simp only [mul_div_right_comm, div_div_div_cancel_right₀ ht2n_pt]
  field_simp [hom_pt, hnuz, hsin_pt, hcos_pt, ht2n_pt, hnum_ne, hden_ne]
  have h1pca : 1 + ca ≠ 0 := by
    intro h0
    have hc1 : ca = -1 := by linarith
    rw [hc1] at hsc2
    have hs0 : sa ^ 2 = 0 := by linarith
    exact hsin_pt (sq_eq_zero_iff.mp hs0)
  obtain ⟨u, hu_def⟩ : ∃ u, sa / (1 + ca) = u := ⟨_, rfl⟩
  have hu2 : 1 + u ^ 2 ≠ 0 := by positivity
  have hca_u : ca = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [← hu_def]; field_simp [h1pca]; linear_combination (1 + ca) * hsc2
  have hsa_u : sa = 2 * u / (1 + u ^ 2) := by
    rw [← hu_def]; field_simp [h1pca]; linear_combination hsc2
  obtain ⟨numU, hnumU⟩ : ∃ x, (1 - tv ^ 2) * (2 * u) - 2 * tv * (1 - u ^ 2) = x := ⟨_, rfl⟩
  obtain ⟨denU, hdenU⟩ : ∃ x, (1 - tv ^ 2) * (1 - u ^ 2) + 2 * tv * (2 * u) = x := ⟨_, rfl⟩
  obtain ⟨txU, htxU⟩ : ∃ x,
      (tv * (2 * u) + (1 - u ^ 2)) * ξx * omv * (1 + u ^ 2) -
        lamv * ex * (2 * u) * ((1 - u ^ 2) + tv * (2 * u)) = x := ⟨_, rfl⟩
  obtain ⟨tyU, htyU⟩ : ∃ x,
      (tv * (1 - u ^ 2) - (2 * u)) * ξy * omv * (1 + u ^ 2) -
        muv * ex * (1 - u ^ 2) * ((2 * u) - tv * (1 - u ^ 2)) = x := ⟨_, rfl⟩
  have hnum_u : num = numU / (1 + u ^ 2) := by
    rw [← hnum_def, ← hnumU, hca_u, hsa_u]; field_simp [hu2]
  have hden_u : den = denU / (1 + u ^ 2) := by
    rw [← hden_def, ← hdenU, hca_u, hsa_u]; field_simp [hu2]
  have htxN_u : txN = txU / (1 + u ^ 2) ^ 2 := by
    rw [← htxN_def, ← htxU, hca_u, hsa_u]; field_simp [hu2]
  have htyN_u : tyN = tyU / (1 + u ^ 2) ^ 2 := by
    rw [← htyN_def, ← htyU, hca_u, hsa_u]; field_simp [hu2]
  rw [hnum_u, hden_u, htxN_u, htyN_u, hca_u, hsa_u]
  field_simp [hu2]
  rw [← htxU, ← htyU, ← hex'N_def, ← hnumU, ← hdenU]
  ring

end Papers.arxiv_2510_19284

end
