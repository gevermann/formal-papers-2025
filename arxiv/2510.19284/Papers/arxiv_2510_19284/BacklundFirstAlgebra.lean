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

public import Papers.arxiv_2510_19284.GoverningFirstKind
public import Papers.arxiv_2510_19284.LaxPairs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Parametrization for the 1st-Kind Bäcklund Transformation

Algebraic definitions and pointwise identities for the 1st-kind Bäcklund transformation
(`Theorem 5.1`, `main.tex:743-760, 785-855`) from Section 5 of
Yoshiki Jikumaru, *On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Transformed potentials**: `backlundFirstKindT`, `backlundFirstKindXi`,
   `backlundFirstKindAlpha`, `backlundFirstKindH` (with `_def` unfolding lemmas).
2. **Pointwise representation (`thm_main2_1st_algebra`)**: verification of
   `A_1' = \cosh \alpha' + h' \sinh \alpha'`, `A_2' = -(\sinh \alpha' + h' \cosh \alpha')`,
   `H_\circ' = e^{\xi'} \sinh \alpha'`, `K_\circ' = -e^{\xi'} \cosh \alpha'`, and the auxiliary
   scalars `H`, `K`.
3. **Hyperbolic and mixed-partial algebra**: `backlundFirstKind_sinh_cosh_alpha'` and
   `thm_main2_1st_eq3_algebra`.

## Main declarations

- `Papers.arxiv_2510_19284.backlundFirstKindT`,
  `Papers.arxiv_2510_19284.backlundFirstKindT_def`,
  `Papers.arxiv_2510_19284.backlundFirstKindXi`,
  `Papers.arxiv_2510_19284.backlundFirstKindXi_def`,
  `Papers.arxiv_2510_19284.backlundFirstKindAlpha`,
  `Papers.arxiv_2510_19284.backlundFirstKindAlpha_def`,
  `Papers.arxiv_2510_19284.backlundFirstKindH`,
  `Papers.arxiv_2510_19284.backlundFirstKindH_def`.
- `Papers.arxiv_2510_19284.thm_main2_1st_algebra`,
  `Papers.arxiv_2510_19284.backlundFirstKind_sinh_cosh_alpha'`,
  `Papers.arxiv_2510_19284.thm_main2_1st_eq3_algebra`.

## Source correspondence

- `main.tex` (`\label{sec:Backlund}`,
  `main.tex:743-760, 785-855`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### 1st-kind Bäcklund potential definitions and algebraic parametrization -/

/-- Auxiliary parameter `t = h - \frac{\varphi}{\omega} e^\xi` (`main.tex:751`). -/
def backlundFirstKindT (h ξ om phi : ℝ) : ℝ :=
  h - (phi / om) * Real.exp ξ

theorem backlundFirstKindT_def (h ξ om phi : ℝ) :
    backlundFirstKindT h ξ om phi = h - (phi / om) * Real.exp ξ := by rfl

/-- Transformed potential `\xi'` in the 1st-kind Bäcklund transformation (`main.tex:747`). -/
def backlundFirstKindXi (q_n h ξ om phi chi : ℝ) : ℝ :=
  Real.log ((q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
    (1 - backlundFirstKindT h ξ om phi ^ 2))

theorem backlundFirstKindXi_def (q_n h ξ om phi chi : ℝ) :
    backlundFirstKindXi q_n h ξ om phi chi =
      Real.log ((q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
        (1 - backlundFirstKindT h ξ om phi ^ 2)) := by rfl

/-- Transformed potential `\alpha'` in the 1st-kind Bäcklund transformation (`main.tex:748`). -/
def backlundFirstKindAlpha (h α ξ om phi : ℝ) : ℝ :=
  Real.log (Real.exp (-α) *
    ((1 - backlundFirstKindT h ξ om phi) / (1 + backlundFirstKindT h ξ om phi)))

theorem backlundFirstKindAlpha_def (h α ξ om phi : ℝ) :
    backlundFirstKindAlpha h α ξ om phi =
      Real.log (Real.exp (-α) *
        ((1 - backlundFirstKindT h ξ om phi) / (1 + backlundFirstKindT h ξ om phi))) := by rfl

/-- Transformed potential `h' = t + \frac{\varphi}{\omega} e^{\xi'}` in the 1st-kind Bäcklund
transformation (`main.tex:749`). -/
def backlundFirstKindH (q_n h ξ om phi chi : ℝ) : ℝ :=
  backlundFirstKindT h ξ om phi + (phi / om) * Real.exp (backlundFirstKindXi q_n h ξ om phi chi)

theorem backlundFirstKindH_def (q_n h ξ om phi chi : ℝ) :
    backlundFirstKindH q_n h ξ om phi chi =
      backlundFirstKindT h ξ om phi +
        (phi / om) * Real.exp (backlundFirstKindXi q_n h ξ om phi chi) := by rfl

/-- **Theorem 5.1 (algebraic parametrization, `main.tex:743-760` &
`785-855`)**:
For a membrane O surface of the 1st kind, the Bäcklund-transformed coefficients `A_1', A_2',
H_\circ', K_\circ'` take the 1st-kind form
`A_1' = \cosh \alpha' + h' \sinh \alpha'`, `A_2' = -(\sinh \alpha' + h' \cosh \alpha')`,
`H_\circ' = e^{\xi'} \sinh \alpha'`, `K_\circ' = -e^{\xi'} \cosh \alpha'`. -/
theorem thm_main2_1st_algebra {q_n m h α ξ om phi chi : ℝ}
    (hm : m ≠ 0) (hom : om ≠ 0)
    (hnu : backlundNu q_n om phi chi ≠ 0)
    (ht_pos : 0 < (q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
      (1 - backlundFirstKindT h ξ om phi ^ 2))
    (ha_pos : 0 < Real.exp (-α) *
      ((1 - backlundFirstKindT h ξ om phi) / (1 + backlundFirstKindT h ξ om phi))) :
    let t := backlundFirstKindT h ξ om phi
    let nu := backlundNu q_n om phi chi
    let ξ' := backlundFirstKindXi q_n h ξ om phi chi
    let α' := backlundFirstKindAlpha h α ξ om phi
    let h' := backlundFirstKindH q_n h ξ om phi chi
    let H₀ := Real.exp ξ * Real.sinh α
    let K₀ := Real.exp ξ * Real.cosh α
    let A₁ := Real.cosh α + h * Real.sinh α
    let A₂ := Real.sinh α + h * Real.cosh α
    let A₁b := (q_n / 2) * Real.exp (-ξ) * ((1 + h ^ 2) * Real.sinh α + 2 * h * Real.cosh α)
    let A₂b := (q_n / 2) * Real.exp (-ξ) * ((1 + h ^ 2) * Real.cosh α + 2 * h * Real.sinh α)
    let H := backlundAuxH q_n m H₀ A₁ A₁b om phi nu
    let K := backlundAuxK q_n m K₀ A₂ A₂b om phi nu
    Real.exp ξ' = (q_n / 2) * (om / nu) * Real.exp (-ξ) * (1 - t ^ 2) ∧
    Real.exp α' = Real.exp (-α) * ((1 - t) / (1 + t)) ∧
    h' = h + (phi / om) * (Real.exp ξ' - Real.exp ξ) ∧
    H = m * nu * (H₀ - Real.exp ξ' * Real.sinh α') ∧
    K = m * nu * (K₀ + Real.exp ξ' * Real.cosh α') ∧
    backlundA₁ A₁ H m om phi nu = Real.cosh α' + h' * Real.sinh α' ∧
    backlundA₂ A₂ K m om phi nu = -(Real.sinh α' + h' * Real.cosh α') ∧
    backlundH₀ H₀ H m nu = Real.exp ξ' * Real.sinh α' ∧
    backlundK₀ K₀ K m nu = -Real.exp ξ' * Real.cosh α' := by
  dsimp only
  have hexp_ξ' : Real.exp (backlundFirstKindXi q_n h ξ om phi chi) =
      (q_n / 2) * (om / backlundNu q_n om phi chi) * Real.exp (-ξ) *
        (1 - backlundFirstKindT h ξ om phi ^ 2) := by
    rw [backlundFirstKindXi_def]; exact Real.exp_log ht_pos
  have hexp_α' : Real.exp (backlundFirstKindAlpha h α ξ om phi) =
      Real.exp (-α) * ((1 - backlundFirstKindT h ξ om phi) /
        (1 + backlundFirstKindT h ξ om phi)) := by
    rw [backlundFirstKindAlpha_def]; exact Real.exp_log ha_pos
  have ht_ne : 1 + backlundFirstKindT h ξ om phi ≠ 0 := by
    intro h0; rw [h0, div_zero, mul_zero] at ha_pos; exact lt_irrefl 0 ha_pos
  have ht1_ne : 1 - backlundFirstKindT h ξ om phi ≠ 0 := by
    intro h0; rw [h0, zero_div, mul_zero] at ha_pos; exact lt_irrefl 0 ha_pos
  have hexp_α_ne : Real.exp α ≠ 0 := Real.exp_ne_zero α
  have hsinh_α' : Real.sinh (backlundFirstKindAlpha h α ξ om phi) =
      (Real.exp (backlundFirstKindAlpha h α ξ om phi) -
        (Real.exp (backlundFirstKindAlpha h α ξ om phi))⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hcosh_α' : Real.cosh (backlundFirstKindAlpha h α ξ om phi) =
      (Real.exp (backlundFirstKindAlpha h α ξ om phi) +
        (Real.exp (backlundFirstKindAlpha h α ξ om phi))⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hsinh_α : Real.sinh α = (Real.exp α - (Real.exp α)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hcosh_α : Real.cosh α = (Real.exp α + (Real.exp α)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hbridge1 :
      om * ((q_n / 2) * Real.exp (-ξ) * ((1 + h ^ 2) * Real.sinh α + 2 * h * Real.cosh α)) -
        q_n * phi * (Real.cosh α + h * Real.sinh α) +
        (q_n * phi ^ 2 / (2 * om)) * (Real.exp ξ * Real.sinh α) =
      -backlundNu q_n om phi chi * Real.exp (backlundFirstKindXi q_n h ξ om phi chi) *
        Real.sinh (backlundFirstKindAlpha h α ξ om phi) := by
    rw [hexp_ξ', hsinh_α', hexp_α', hsinh_α, hcosh_α]
    obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
    have ht_def : h = t + (phi / om) * Real.exp ξ := by
      rw [← ht, backlundFirstKindT_def]; ring
    rw [ht] at ht_ne ht1_ne ⊢; rw [ht_def]; simp only [Real.exp_neg]
    have hexp_ξ_ne : Real.exp ξ ≠ 0 := Real.exp_ne_zero ξ
    field_simp [hom, hnu, ht_ne, ht1_ne, hexp_α_ne, hexp_ξ_ne]; ring
  have hbridge2 :
      om * ((q_n / 2) * Real.exp (-ξ) * ((1 + h ^ 2) * Real.cosh α + 2 * h * Real.sinh α)) -
        q_n * phi * (Real.sinh α + h * Real.cosh α) +
        (q_n * phi ^ 2 / (2 * om)) * (Real.exp ξ * Real.cosh α) =
      backlundNu q_n om phi chi * Real.exp (backlundFirstKindXi q_n h ξ om phi chi) *
        Real.cosh (backlundFirstKindAlpha h α ξ om phi) := by
    rw [hexp_ξ', hcosh_α', hexp_α', hsinh_α, hcosh_α]
    obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
    have ht_def : h = t + (phi / om) * Real.exp ξ := by
      rw [← ht, backlundFirstKindT_def]; ring
    rw [ht] at ht_ne ht1_ne ⊢; rw [ht_def]; simp only [Real.exp_neg]
    have hexp_ξ_ne : Real.exp ξ ≠ 0 := Real.exp_ne_zero ξ
    field_simp [hom, hnu, ht_ne, ht1_ne, hexp_α_ne, hexp_ξ_ne]; ring
  have hH_val : backlundAuxH q_n m (Real.exp ξ * Real.sinh α) (Real.cosh α + h * Real.sinh α)
      ((q_n / 2) * Real.exp (-ξ) * ((1 + h ^ 2) * Real.sinh α + 2 * h * Real.cosh α))
      om phi (backlundNu q_n om phi chi) = m * backlundNu q_n om phi chi *
        (Real.exp ξ * Real.sinh α - Real.exp (backlundFirstKindXi q_n h ξ om phi chi) *
          Real.sinh (backlundFirstKindAlpha h α ξ om phi)) := by
    rw [backlundAuxH_def]; linear_combination m * hbridge1
  have hK_val : backlundAuxK q_n m (Real.exp ξ * Real.cosh α) (Real.sinh α + h * Real.cosh α)
      ((q_n / 2) * Real.exp (-ξ) * ((1 + h ^ 2) * Real.cosh α + 2 * h * Real.sinh α))
      om phi (backlundNu q_n om phi chi) = m * backlundNu q_n om phi chi *
        (Real.exp ξ * Real.cosh α + Real.exp (backlundFirstKindXi q_n h ξ om phi chi) *
          Real.cosh (backlundFirstKindAlpha h α ξ om phi)) := by
    rw [backlundAuxK_def]; linear_combination m * hbridge2
  refine ⟨hexp_ξ', hexp_α', ?_, hH_val, hK_val, ?_, ?_, ?_, ?_⟩
  · rw [backlundFirstKindH_def, backlundFirstKindT_def]; ring
  · rw [backlundA₁_def, backlundFirstKindH_def]
    rw [hH_val, hsinh_α', hcosh_α', hexp_α', hsinh_α, hcosh_α]
    obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
    have ht_def : h = t + (phi / om) * Real.exp ξ := by
      rw [← ht, backlundFirstKindT_def]; ring
    rw [ht] at ht_ne ht1_ne ⊢; rw [ht_def, Real.exp_neg]
    have hexp_ξ_ne : Real.exp ξ ≠ 0 := Real.exp_ne_zero ξ
    field_simp [hm, hom, hnu, ht_ne, ht1_ne, hexp_α_ne, hexp_ξ_ne]; ring
  · rw [backlundA₂_def, backlundFirstKindH_def]
    rw [hK_val, hsinh_α', hcosh_α', hexp_α', hsinh_α, hcosh_α]
    obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
    have ht_def : h = t + (phi / om) * Real.exp ξ := by
      rw [← ht, backlundFirstKindT_def]; ring
    rw [ht] at ht_ne ht1_ne ⊢; rw [ht_def, Real.exp_neg]
    have hexp_ξ_ne : Real.exp ξ ≠ 0 := Real.exp_ne_zero ξ
    field_simp [hm, hom, hnu, ht_ne, ht1_ne, hexp_α_ne, hexp_ξ_ne]; ring
  · rw [backlundH₀_def, hH_val]; field_simp [hm, hnu]; ring
  · rw [backlundK₀_def, hK_val]; field_simp [hm, hnu]; ring

/-- Rational expressions for `\sinh \alpha'` and `\cosh \alpha'` in terms of `t`, `\sinh \alpha`,
and `\cosh \alpha` in the 1st-kind Bäcklund transformation. -/
theorem backlundFirstKind_sinh_cosh_alpha' {h α ξ om phi : ℝ}
    (ha_pos : 0 < Real.exp (-α) *
      ((1 - backlundFirstKindT h ξ om phi) / (1 + backlundFirstKindT h ξ om phi)))
    (h1t : 1 + backlundFirstKindT h ξ om phi ≠ 0)
    (h1mt : 1 - backlundFirstKindT h ξ om phi ≠ 0) :
    let t := backlundFirstKindT h ξ om phi
    let α' := backlundFirstKindAlpha h α ξ om phi
    Real.sinh α' = (-(1 + t ^ 2) * Real.sinh α - 2 * t * Real.cosh α) / (1 - t ^ 2) ∧
    Real.cosh α' = ((1 + t ^ 2) * Real.cosh α + 2 * t * Real.sinh α) / (1 - t ^ 2) := by
  dsimp only
  obtain ⟨t, ht⟩ : ∃ t, backlundFirstKindT h ξ om phi = t := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α', backlundFirstKindAlpha h α ξ om phi = α' := ⟨_, rfl⟩
  have hexp_α' : Real.exp α' = Real.exp (-α) * ((1 - t) / (1 + t)) := by
    rw [← hα', ← ht, backlundFirstKindAlpha_def]; exact Real.exp_log ha_pos
  rw [ht] at ha_pos h1t h1mt ⊢
  rw [hα'] at ⊢
  have h1t2_fac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have hα_exp_ne : Real.exp α ≠ 0 := Real.exp_ne_zero _
  refine ⟨?_, ?_⟩
  · rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.exp_neg α', hexp_α',
      Real.exp_neg α, h1t2_fac]
    field_simp [hα_exp_ne, h1t, h1mt]; ring
  · rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.exp_neg α', hexp_α',
      Real.exp_neg α, h1t2_fac]
    field_simp [hα_exp_ne, h1t, h1mt]; ring

/-- Pure rational-algebra kernel for equation 3 of `GoverningFirstKind` on `(\xi', \alpha')` via
the Weierstrass substitution `u = \cosh \alpha + \sinh \alpha`. -/
theorem thm_main2_1st_eq3_algebra
    {q_n ξx ξy αx αy sha cha ex exi tv nuv omv lamv muv : ℝ}
    (hom_pt : omv ≠ 0) (hnuz : nuv ≠ 0)
    (hsh_pt : sha ≠ 0) (hch_pt : cha ≠ 0) (hch2 : cha ^ 2 - sha ^ 2 = 1)
    (h1t2_pt : 1 - tv ^ 2 ≠ 0)
    (hnum_ne : -(1 + tv ^ 2) * sha - 2 * tv * cha ≠ 0)
    (hden_ne : (1 + tv ^ 2) * cha + 2 * tv * sha ≠ 0) :
    (ex * ξy * sha + ex * (cha * αy) +
          (q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
                ((ex * cha -
                        q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
                          (((1 + tv ^ 2) * cha + 2 * tv * sha) / (1 - tv ^ 2))) *
                      (muv / omv) -
                    ξy -
                  2 * tv * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) /
                    (1 - tv ^ 2)) *
              ((-(1 + tv ^ 2) * sha - 2 * tv * cha) / (1 - tv ^ 2)) +
            q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
              (((1 + tv ^ 2) * cha + 2 * tv * sha) / (1 - tv ^ 2) *
                (-αy - 2 * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) /
                  (1 - tv ^ 2))))) *
        (lamv / omv) +
      (ex * sha +
          q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
            ((-(1 + tv ^ 2) * sha - 2 * tv * cha) / (1 - tv ^ 2))) *
        (((αx + ξx * (cha / sha)) * muv * omv - lamv * (ex * cha * muv)) / omv ^ 2) -
    (ξx * ξy + cha * αy / sha * ξx + sha * αx / cha * ξy) -
  ((2 * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) *
            ((tv + cha / sha) * ξx - lamv / omv * ex * (cha + tv * sha)) +
          2 * tv *
            (((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha) - αy / sha ^ 2) * ξx +
                (tv + cha / sha) * (ξx * ξy + cha * αy / sha * ξx + sha * αx / cha * ξy) -
              ((((αx + ξx * (cha / sha)) * muv * omv - lamv * (ex * cha * muv)) / omv ^ 2 * ex +
                    lamv / omv * (ex * ξy)) *
                  (cha + tv * sha) +
                lamv / omv * ex *
                  (sha * αy +
                    (((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) * sha +
                      tv * (cha * αy)))))) *
        (1 - tv ^ 2) -
      2 * tv * ((tv + cha / sha) * ξx - lamv / omv * ex * (cha + tv * sha)) *
        (0 - 2 * tv * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)))) /
    (1 - tv ^ 2) ^ 2 =
  ((ex * sha +
          q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
            ((-(1 + tv ^ 2) * sha - 2 * tv * cha) / (1 - tv ^ 2))) *
            (lamv / omv) -
          ξx -
        2 * tv * ((tv + cha / sha) * ξx - lamv / omv * ex * (cha + tv * sha)) / (1 - tv ^ 2)) *
      ((ex * cha -
              q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
                (((1 + tv ^ 2) * cha + 2 * tv * sha) / (1 - tv ^ 2))) *
            (muv / omv) -
          ξy -
        2 * tv * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) / (1 - tv ^ 2)) +
    ((1 + tv ^ 2) * cha + 2 * tv * sha) / (1 - tv ^ 2) *
          (-αy - 2 * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) / (1 - tv ^ 2)) /
        ((-(1 + tv ^ 2) * sha - 2 * tv * cha) / (1 - tv ^ 2)) *
      ((ex * sha +
              q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
                ((-(1 + tv ^ 2) * sha - 2 * tv * cha) / (1 - tv ^ 2))) *
            (lamv / omv) -
          ξx -
        2 * tv * ((tv + cha / sha) * ξx - lamv / omv * ex * (cha + tv * sha)) / (1 - tv ^ 2)) +
  (-(1 + tv ^ 2) * sha - 2 * tv * cha) / (1 - tv ^ 2) *
        (-αx - 2 * ((tv + cha / sha) * ξx - lamv / omv * ex * (cha + tv * sha)) / (1 - tv ^ 2)) /
      (((1 + tv ^ 2) * cha + 2 * tv * sha) / (1 - tv ^ 2)) *
    ((ex * cha -
            q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) *
              (((1 + tv ^ 2) * cha + 2 * tv * sha) / (1 - tv ^ 2))) *
          (muv / omv) -
        ξy -
      2 * tv * ((tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha)) / (1 - tv ^ 2)) := by
  have htx_eq : (tv + cha / sha) * ξx - lamv / omv * ex * (cha + tv * sha) =
      ((tv * sha + cha) * ξx * omv - lamv * ex * sha * (cha + tv * sha)) / (sha * omv) := by
    field_simp [hsh_pt, hom_pt]
  have hty_eq : (tv + sha / cha) * ξy - muv / omv * ex * (sha + tv * cha) =
      ((tv * cha + sha) * ξy * omv - muv * ex * cha * (sha + tv * cha)) / (cha * omv) := by
    field_simp [hch_pt, hom_pt]
  have hex'_eq : q_n / 2 * (omv / nuv) * exi * (1 - tv ^ 2) =
      (q_n * omv * exi * (1 - tv ^ 2)) / (2 * nuv) := by
    field_simp [hnuz]
  obtain ⟨num, hnum_def⟩ : ∃ x, -(1 + tv ^ 2) * sha - 2 * tv * cha = x := ⟨_, rfl⟩
  obtain ⟨den, hden_def⟩ : ∃ x, (1 + tv ^ 2) * cha + 2 * tv * sha = x := ⟨_, rfl⟩
  obtain ⟨ex'N, hex'N_def⟩ : ∃ x, q_n * omv * exi * (1 - tv ^ 2) = x := ⟨_, rfl⟩
  obtain ⟨txN, htxN_def⟩ : ∃ x,
      (tv * sha + cha) * ξx * omv - lamv * ex * sha * (cha + tv * sha) = x := ⟨_, rfl⟩
  obtain ⟨tyN, htyN_def⟩ : ∃ x,
      (tv * cha + sha) * ξy * omv - muv * ex * cha * (sha + tv * cha) = x := ⟨_, rfl⟩
  rw [hnum_def] at hnum_ne ⊢
  rw [hden_def] at hden_ne ⊢
  rw [htx_eq, hty_eq, hex'_eq, hex'N_def, htxN_def, htyN_def]
  simp only [mul_div_right_comm, div_div_div_cancel_right₀ h1t2_pt]
  field_simp [hom_pt, hnuz, hsh_pt, hch_pt, h1t2_pt, hnum_ne, hden_ne]
  have hu0 : cha + sha ≠ 0 := by
    intro h0
    have h1 : (cha + sha) * (cha - sha) = 1 := by linear_combination hch2
    rw [h0, zero_mul] at h1; norm_num at h1
  obtain ⟨u, hu_def⟩ : ∃ u, cha + sha = u := ⟨_, rfl⟩
  rw [hu_def] at hu0
  have hu2 : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu0
  have hcha : cha = (u ^ 2 + 1) / (2 * u) := by
    rw [eq_div_iff hu2, ← hu_def]; linear_combination hch2
  have hsha : sha = (u ^ 2 - 1) / (2 * u) := by
    rw [eq_div_iff hu2, ← hu_def]; linear_combination -hch2
  obtain ⟨numU, hnumU⟩ : ∃ x, -(1 + tv ^ 2) * (u ^ 2 - 1) - 2 * tv * (u ^ 2 + 1) = x := ⟨_, rfl⟩
  obtain ⟨denU, hdenU⟩ : ∃ x, (1 + tv ^ 2) * (u ^ 2 + 1) + 2 * tv * (u ^ 2 - 1) = x := ⟨_, rfl⟩
  obtain ⟨txU, htxU⟩ : ∃ x,
      (tv * (u ^ 2 - 1) + (u ^ 2 + 1)) * ξx * omv * (2 * u) -
        lamv * ex * (u ^ 2 - 1) * ((u ^ 2 + 1) + tv * (u ^ 2 - 1)) = x := ⟨_, rfl⟩
  obtain ⟨tyU, htyU⟩ : ∃ x,
      (tv * (u ^ 2 + 1) + (u ^ 2 - 1)) * ξy * omv * (2 * u) -
        muv * ex * (u ^ 2 + 1) * ((u ^ 2 - 1) + tv * (u ^ 2 + 1)) = x := ⟨_, rfl⟩
  have hnum_u : num = numU / (2 * u) := by
    rw [← hnum_def, ← hnumU, hcha, hsha]; field_simp [hu0]
  have hden_u : den = denU / (2 * u) := by
    rw [← hden_def, ← hdenU, hcha, hsha]; field_simp [hu0]
  have htxN_u : txN = txU / (4 * u ^ 2) := by
    rw [← htxN_def, ← htxU, hcha, hsha]; field_simp [hu0]; ring
  have htyN_u : tyN = tyU / (4 * u ^ 2) := by
    rw [← htyN_def, ← htyU, hcha, hsha]; field_simp [hu0]; ring
  rw [hnum_u, hden_u, htxN_u, htyN_u, hcha, hsha]
  field_simp [hu0]
  rw [← htxU, ← htyU, ← hex'N_def, ← hnumU, ← hdenU]
  ring

end Papers.arxiv_2510_19284

end
