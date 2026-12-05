module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19713.BaileyChain
import PaperLib.NumberTheory.QSeries.ThetaIdentities

/-!
# Flipping Relation and Elliptic Seed Integral Transformation

This module formalizes the flipping relation and integral transformation formula
(`\eqref{flippingrelation}`, `\eqref{flippingequation}`, `main.tex:270–318`) of
`arXiv:2510.19713v1`:

1. **Integral transformation (`\eqref{flippingequation}`, `main.tex:308–318`)**:
   `flipping_equation` and `flipping_equation_of_constraint` prove the four-flavor theta integral
   transformation under `aTilde 0,1 = a 0,1 * r`, `aTilde 2,3 = a 2,3 * r⁻¹` (fixing the dummy
   variable typo `dx/(2πi x)` to `dz/(2πi z)` and the swapped `s ↔ s⁻¹` exponent in
   `\eqref{tilde1}`).
2. **Flipping relation (`\eqref{flippingrelation}`, `main.tex:270–306`)**:
   `flipping_relation_of_seed` derives the seed flipping identity from `flipping_equation` via
   `\eqref{changeofvariables3}`, `flipping_relation_of_bailey` deduces the abstract operator
   flipping relation from `bailey_tilde_pair_of_commutes`, and `flipping_annulus_witness` provides
   a concrete non-vacuity witness on `annulusCycle (1 / 5) (4 / 5)`.

## Main declarations

* `Papers.arxiv_2510_19713.flipping_equation`, `flipping_equation_of_constraint`
* `Papers.arxiv_2510_19713.flipping_relation_of_seed`, `flipping_relation_of_bailey`
* `Papers.arxiv_2510_19713.flipping_annulus_witness`

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`), Section 2, lines 270–318:
  - Lines 270–285: `flipping_relation_of_bailey`,
    `flipping_relation_of_seed`, `flipping_annulus_witness`.
  - Lines 296–318:
    `flipping_equation`, `flipping_equation_of_constraint`, `flipping_relation_of_seed`.

## Formalization Notes

* `\eqref{flippingequation}` (`main.tex:310`) prints `dx/(2πi x)` for a `z`-integral and
  `\eqref{tilde1}` (`main.tex:315–316`) swaps `s ↔ s⁻¹` relative to
  `\eqref{changeofvariables3}` (`main.tex:299–303`). Both literal typos are refuted in
  `Errata.lean`.
-/

public section

open Complex Filter Topology Metric Set Function

namespace Papers.arxiv_2510_19713

/-! ### Shared norm-exclusion helpers -/

section Helpers

private lemma ne_zpow_of_norm_mem_Ioo'' {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hw : (‖q‖ < ‖w‖ ∧ ‖w‖ < 1) ∨ (1 < ‖w‖ ∧ ‖w‖ < ‖q‖⁻¹)) :
    ∀ k : ℤ, w ≠ q ^ k := by
  intro k hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ (-k).toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q‖⁻¹ ≤ ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (inv_le_inv₀ hq0 (pow_pos hq0 _)).mpr hqm
    rw [← hk] at hle
    rcases hw with ⟨_, h1⟩ | ⟨_, h2⟩
    · have h1le : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
      linarith
    · linarith
  · simp only [zpow_zero] at hk
    rw [hk, norm_one] at hw
    rcases hw with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ k.toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q ^ k‖ ≤ ‖q‖ := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact hqm
    rw [← hk] at hle
    rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith

private lemma neg_one_ne_zpow_of_norm_lt_one'' {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (k : ℤ) :
    (-1 : ℂ) ≠ q ^ k := by
  intro hk
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hle : 1 < ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (one_lt_inv₀ (pow_pos hq0 _)).mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    rw [← hk, norm_neg, norm_one] at hle
    linarith
  · rw [zpow_zero] at hk
    norm_num at hk
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hlt : ‖q ^ k‖ < 1 := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    rw [← hk, norm_neg, norm_one] at hlt
    linarith

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

end Helpers

/-! ### Flipping equation and flipping relation (`main.tex:270–318`) -/

section Flipping

/-- Repaired flipping integral transformation (`\eqref{flippingequation}`, `main.tex:308–311`,
replacing the `dx/(2πi x)` typo by `dz/(2πi z)`): relates two four-flavor seed integrals whenever
`aTilde 0 = a 0 * r`, `aTilde 1 = a 1 * r`, `aTilde 2 = a 2 * r⁻¹`, `aTilde 3 = a 3 * r⁻¹`. -/
theorem flipping_equation {q r : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hr : r ≠ 0)
    {a aTilde : Fin 4 → ℂ} (ha0 : ∀ i, a i ≠ 0) (haT0 : ∀ i, aTilde i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k)
    (hprod : ∀ i j, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k)
    (hsepT : ∀ i j, i ≠ j → ∀ k : ℤ, aTilde i ≠ aTilde j * q ^ k)
    (hprodT : ∀ i j, i ≠ j → ∀ k : ℤ, aTilde i * aTilde j ≠ q ^ k)
    (hrel0 : aTilde 0 = a 0 * r) (hrel1 : aTilde 1 = a 1 * r)
    (hrel2 : aTilde 2 = a 2 * r⁻¹) (hrel3 : aTilde 3 = a 3 * r⁻¹)
    {C₁ C₂ : TauCeti.Contour.Cycle}
    (hC₁ : IsPositivePoleCycle q a C₁) (hC₂ : IsPositivePoleCycle q aTilde C₂) :
    eulerSqHalf q * normContourInt (seedIntegrand q a) C₁ =
      (TauCeti.qTheta q (q / (aTilde 0 * aTilde 1)) * TauCeti.qTheta q (aTilde 2 * aTilde 3) /
        (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (q / (a 2 * a 3)))) *
        (eulerSqHalf q * normContourInt (seedIntegrand q aTilde) C₂) := by
  have hdec₁ := decoration_equation hq0 hq1 ha0 hsep hprod hC₁
  have hdec₂ := decoration_equation hq0 hq1 haT0 hsepT hprodT hC₂
  have hprod_eq : (∏ i : Fin 4, aTilde i) = ∏ i : Fin 4, a i := by
    simp only [Fin.prod_univ_four, hrel0, hrel1, hrel2, hrel3]
    field_simp [hr]
  have h02 : aTilde 0 * aTilde 2 = a 0 * a 2 := by
    rw [hrel0, hrel2]; field_simp [hr]
  have h03 : aTilde 0 * aTilde 3 = a 0 * a 3 := by
    rw [hrel0, hrel3]; field_simp [hr]
  have h12 : aTilde 1 * aTilde 2 = a 1 * a 2 := by
    rw [hrel1, hrel2]; field_simp [hr]
  have h13 : aTilde 1 * aTilde 3 = a 1 * a 3 := by
    rw [hrel1, hrel3]; field_simp [hr]
  have hP01 : TauCeti.qTheta q (a 0 * a 1) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 1 (by decide) k hk
  have hP02 : TauCeti.qTheta q (a 0 * a 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 2 (by decide) k hk
  have hP03 : TauCeti.qTheta q (a 0 * a 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 0 3 (by decide) k hk
  have hP12 : TauCeti.qTheta q (a 1 * a 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 1 2 (by decide) k hk
  have hP13 : TauCeti.qTheta q (a 1 * a 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 1 3 (by decide) k hk
  have hP23 : TauCeti.qTheta q (a 2 * a 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod 2 3 (by decide) k hk
  have hPT01 : TauCeti.qTheta q (aTilde 0 * aTilde 1) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprodT 0 1 (by decide) k hk
  have hPT23 : TauCeti.qTheta q (aTilde 2 * aTilde 3) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprodT 2 3 (by decide) k hk
  have hrefT : TauCeti.qTheta q (q / (aTilde 0 * aTilde 1)) =
      TauCeti.qTheta q (aTilde 0 * aTilde 1) :=
    TauCeti.qTheta_div_self hq1 hq0 (mul_ne_zero (haT0 0) (haT0 1))
  have href : TauCeti.qTheta q (q / (a 2 * a 3)) = TauCeti.qTheta q (a 2 * a 3) :=
    TauCeti.qTheta_div_self hq1 hq0 (mul_ne_zero (ha0 2) (ha0 3))
  rw [hdec₁, hdec₂, hprod_eq, h02, h03, h12, h13, hrefT, href]
  field_simp [hP01, hP02, hP03, hP12, hP13, hP23, hPT01, hPT23]

/-- Version of `\eqref{flippingequation}` (`main.tex:308–313`) under the constraint
`∏ i : Fin 4, a i = k ^ 8`. -/
theorem flipping_equation_of_constraint {q r k : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hr : r ≠ 0)
    {a aTilde : Fin 4 → ℂ} (hk : ∏ i : Fin 4, a i = k ^ 8)
    (ha0 : ∀ i, a i ≠ 0) (haT0 : ∀ i, aTilde i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m)
    (hprod : ∀ i j, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m)
    (hsepT : ∀ i j, i ≠ j → ∀ m : ℤ, aTilde i ≠ aTilde j * q ^ m)
    (hprodT : ∀ i j, i ≠ j → ∀ m : ℤ, aTilde i * aTilde j ≠ q ^ m)
    (hrel0 : aTilde 0 = a 0 * r) (hrel1 : aTilde 1 = a 1 * r)
    (hrel2 : aTilde 2 = a 2 * r⁻¹) (hrel3 : aTilde 3 = a 3 * r⁻¹)
    {C₁ C₂ : TauCeti.Contour.Cycle}
    (hC₁ : IsPositivePoleCycle q a C₁) (hC₂ : IsPositivePoleCycle q aTilde C₂) :
    (k ^ 8 = ∏ i : Fin 4, a i) ∧
      eulerSqHalf q * normContourInt (seedIntegrand q a) C₁ =
        (TauCeti.qTheta q (q / (aTilde 0 * aTilde 1)) * TauCeti.qTheta q (aTilde 2 * aTilde 3) /
          (TauCeti.qTheta q (a 0 * a 1) * TauCeti.qTheta q (q / (a 2 * a 3)))) *
          (eulerSqHalf q * normContourInt (seedIntegrand q aTilde) C₂) :=
  ⟨hk.symm, flipping_equation hq0 hq1 hr ha0 haT0 hsep hprod hsepT hprodT
    hrel0 hrel1 hrel2 hrel3 hC₁ hC₂⟩

/-- Derivation of `\eqref{flippingrelation}` (`main.tex:282–283`) from `flipping_equation` via
the change of variables `\eqref{changeofvariables3}` (`main.tex:299–303`). -/
theorem flipping_relation_of_seed {q s t p x u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hs : s ≠ 0) (ht : t ≠ 0) (hp : p ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0)
    (hsep₁ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] i ≠
        ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] j * q ^ k)
    (hprod₁ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] i *
        ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] j ≠ q ^ k)
    (hsep₂ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] i ≠
        ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] j * q ^ k)
    (hprod₂ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ,
      ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] i *
        ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] j ≠ q ^ k)
    {C₁ C₂ : TauCeti.Contour.Cycle}
    (hC₁ : IsPositivePoleCycle q ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹] C₁)
    (hC₂ : IsPositivePoleCycle q ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹] C₂) :
    mOp q p C₁ (fun w ↦ mSeed q (s * t) w u) x = mOp q (s * p) C₂ (fun z ↦ mSeed q t z u) x := by
  let a : Fin 4 → ℂ := ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹]
  let aTilde : Fin 4 → ℂ := ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹]
  have ha0 : ∀ i : Fin 4, a i ≠ 0 := forall_fin4
    (mul_ne_zero (inv_ne_zero hp) hx) (mul_ne_zero (inv_ne_zero hp) (inv_ne_zero hx))
    (mul_ne_zero (inv_ne_zero (mul_ne_zero hs ht)) hu)
    (mul_ne_zero (inv_ne_zero (mul_ne_zero hs ht)) (inv_ne_zero hu))
  have haT0 : ∀ i : Fin 4, aTilde i ≠ 0 := forall_fin4
    (mul_ne_zero (inv_ne_zero (mul_ne_zero hs hp)) hx)
    (mul_ne_zero (inv_ne_zero (mul_ne_zero hs hp)) (inv_ne_zero hx))
    (mul_ne_zero (inv_ne_zero ht) hu) (mul_ne_zero (inv_ne_zero ht) (inv_ne_zero hu))
  have hflip := flipping_equation hq0 hq1 (inv_ne_zero hs) ha0 haT0 hsep₁ hprod₁ hsep₂ hprod₂
    (by change (s * p)⁻¹ * x = (p⁻¹ * x) * s⁻¹; rw [mul_inv]; ring)
    (by change (s * p)⁻¹ * x⁻¹ = (p⁻¹ * x⁻¹) * s⁻¹; rw [mul_inv]; ring)
    (by change t⁻¹ * u = ((s * t)⁻¹ * u) * s⁻¹⁻¹; rw [inv_inv, mul_inv]; field_simp [hs])
    (by change t⁻¹ * u⁻¹ = ((s * t)⁻¹ * u⁻¹) * s⁻¹⁻¹; rw [inv_inv, mul_inv]; field_simp [hs])
    hC₁ hC₂
  have h01 : a 0 * a 1 = p⁻¹ ^ 2 := by
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hx]
  have h23 : a 2 * a 3 = (s * t)⁻¹ ^ 2 := by
    simp only [a, Matrix.cons_val]; field_simp [hu]
  have hT01 : aTilde 0 * aTilde 1 = (s * p)⁻¹ ^ 2 := by
    simp only [aTilde, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hx]
  have hT23 : aTilde 2 * aTilde 3 = t⁻¹ ^ 2 := by
    simp only [aTilde, Matrix.cons_val]; field_simp [hu]
  have href1 : TauCeti.qTheta q (q / (aTilde 0 * aTilde 1)) =
      TauCeti.qTheta q ((s * p)⁻¹ ^ 2) := by
    rw [hT01]
    exact TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hs hp)))
  have href2 : TauCeti.qTheta q (q / (a 2 * a 3)) = TauCeti.qTheta q ((s * t)⁻¹ ^ 2) := by
    rw [h23]
    exact TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero hs ht)))
  have hP01 : TauCeti.qTheta q (p⁻¹ ^ 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 0 1 (by decide) k
      (by change a 0 * a 1 = q ^ k; rw [h01]; exact hk)
  have hP23 : TauCeti.qTheta q ((s * t)⁻¹ ^ 2) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod₁ 2 3 (by decide) k
      (by change a 2 * a 3 = q ^ k; rw [h23]; exact hk)
  have hLHS : mOp q p C₁ (fun w ↦ mSeed q (s * t) w u) x =
      TauCeti.qTheta q (p⁻¹ ^ 2) * TauCeti.qTheta q ((s * t)⁻¹ ^ 2) *
        thetaPm q (u ^ 2) * eulerSqHalf q *
        (eulerSqHalf q * normContourInt (seedIntegrand q a) C₁) := by
    rw [mOp_def]
    have hc : normContourInt
        (fun w ↦ thetaPm q (w ^ 2) / thetaBipm q p⁻¹ x w * mSeed q (s * t) w u) C₁ =
        (TauCeti.qTheta q ((s * t)⁻¹ ^ 2) * eulerSqHalf q * thetaPm q (u ^ 2)) *
          normContourInt (seedIntegrand q a) C₁ := by
      rw [← normContourInt_const_mul]
      refine normContourInt_congr fun w _ ↦ ?_
      rw [mSeed_def, seedIntegrand_def, show (∏ i : Fin 4, thetaShiftPm q (a i) w) =
          thetaBipm q p⁻¹ x w * thetaBipm q (s * t)⁻¹ w u by
        rw [Fin.prod_univ_four]
        simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [thetaBipm_def, thetaBipm_comm q (s * t)⁻¹ w u, thetaBipm_def]
        ring]
      ring
    rw [hc]
    ring
  have hRHS : mOp q (s * p) C₂ (fun z ↦ mSeed q t z u) x =
      TauCeti.qTheta q ((s * p)⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2) *
        thetaPm q (u ^ 2) * eulerSqHalf q *
        (eulerSqHalf q * normContourInt (seedIntegrand q aTilde) C₂) := by
    rw [mOp_def]
    have hc : normContourInt
        (fun z ↦ thetaPm q (z ^ 2) / thetaBipm q (s * p)⁻¹ x z * mSeed q t z u) C₂ =
        (TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q * thetaPm q (u ^ 2)) *
          normContourInt (seedIntegrand q aTilde) C₂ := by
      rw [← normContourInt_const_mul]
      refine normContourInt_congr fun z _ ↦ ?_
      rw [mSeed_def, seedIntegrand_def, show (∏ i : Fin 4, thetaShiftPm q (aTilde i) z) =
          thetaBipm q (s * p)⁻¹ x z * thetaBipm q t⁻¹ z u by
        rw [Fin.prod_univ_four]
        simp only [aTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [thetaBipm_def, thetaBipm_comm q t⁻¹ z u, thetaBipm_def]
        ring]
      ring
    rw [hc]
    ring
  have hden : TauCeti.qTheta q (p⁻¹ ^ 2) * TauCeti.qTheta q ((s * t)⁻¹ ^ 2) ≠ 0 :=
    mul_ne_zero hP01 hP23
  rw [hLHS, hRHS, hflip, h01, hT23, href1, href2]
  calc TauCeti.qTheta q (p⁻¹ ^ 2) * TauCeti.qTheta q ((s * t)⁻¹ ^ 2) * thetaPm q (u ^ 2) *
        eulerSqHalf q *
        (TauCeti.qTheta q ((s * p)⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2) /
            (TauCeti.qTheta q (p⁻¹ ^ 2) * TauCeti.qTheta q ((s * t)⁻¹ ^ 2)) *
          (eulerSqHalf q * normContourInt (seedIntegrand q aTilde) C₂))
      = (thetaPm q (u ^ 2) * eulerSqHalf q *
          (TauCeti.qTheta q ((s * p)⁻¹ ^ 2) * TauCeti.qTheta q (t⁻¹ ^ 2)) *
          (eulerSqHalf q * normContourInt (seedIntegrand q aTilde) C₂)) *
          ((TauCeti.qTheta q (p⁻¹ ^ 2) * TauCeti.qTheta q ((s * t)⁻¹ ^ 2)) /
            (TauCeti.qTheta q (p⁻¹ ^ 2) * TauCeti.qTheta q ((s * t)⁻¹ ^ 2))) := by ring
    _ = _ := by rw [div_self hden, mul_one]; ring

/-- Abstract Bailey-pair derivation of `\eqref{flippingrelation}` (`main.tex:270–283`) under
trivial variable redefinition (`I _ g = g`). -/
theorem flipping_relation_of_bailey {M I : ℂ → (ℂ → ℂ) → ℂ → ℂ}
    (hcomm : OpCommutes M I) (hI_triv : ∀ u g, I u g = g)
    {t s p : ℂ} (ht : t ≠ 0) (hs : s ≠ 0) (hp : p ≠ 0) (f : ℂ → ℂ) :
    M p (M (s * t) f) = M (s * p) (M t f) := by
  have h := (bailey_tilde_pair_of_commutes hcomm ht hs hp f).2.2
  simpa [hI_triv] using h

/-- Joint non-vacuity witness for `flipping_equation` and `flipping_relation_of_seed` on
`q = 1 / 100`, `s = 3 / 2`, `p = 2`, `t = 2`, `x = I`, `u = 4 / 5`, and
`C₁ = C₂ = annulusCycle (1 / 5) (4 / 5)`. -/
theorem flipping_annulus_witness :
    let q : ℂ := 1 / 100
    let s : ℂ := 3 / 2
    let p : ℂ := 2
    let t : ℂ := 2
    let x : ℂ := Complex.I
    let u : ℂ := 4 / 5
    let C := annulusCycle (1 / 5) (4 / 5)
    let a : Fin 4 → ℂ := ![p⁻¹ * x, p⁻¹ * x⁻¹, (s * t)⁻¹ * u, (s * t)⁻¹ * u⁻¹]
    let aTilde : Fin 4 → ℂ := ![(s * p)⁻¹ * x, (s * p)⁻¹ * x⁻¹, t⁻¹ * u, t⁻¹ * u⁻¹]
    q ≠ 0 ∧ ‖q‖ < 1 ∧
      (∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, aTilde i ≠ aTilde j * q ^ k) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, aTilde i * aTilde j ≠ q ^ k) ∧
      IsPositivePoleCycle q a C ∧ IsPositivePoleCycle q aTilde C ∧
      mOp q p C (fun w ↦ mSeed q (s * t) w u) x =
        mOp q (s * p) C (fun z ↦ mSeed q t z u) x := by
  intro q s p t x u C a aTilde
  have hq0 : q ≠ 0 := by norm_num [q]
  have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
  have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
  have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
  have ha_norms : ‖a 0‖ = 1 / 2 ∧ ‖a 1‖ = 1 / 2 ∧ ‖a 2‖ = 4 / 15 ∧ ‖a 3‖ = 5 / 12 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(2 : ℂ)⁻¹ * Complex.I‖ = 1 / 2; norm_num
    · change ‖(2 : ℂ)⁻¹ * Complex.I⁻¹‖ = 1 / 2; norm_num
    · change ‖(3 / 2 * 2 : ℂ)⁻¹ * (4 / 5)‖ = 4 / 15; norm_num
    · change ‖(3 / 2 * 2 : ℂ)⁻¹ * (4 / 5 : ℂ)⁻¹‖ = 5 / 12; norm_num
  have haT_norms : ‖aTilde 0‖ = 1 / 3 ∧ ‖aTilde 1‖ = 1 / 3 ∧
      ‖aTilde 2‖ = 2 / 5 ∧ ‖aTilde 3‖ = 5 / 8 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(3 / 2 * 2 : ℂ)⁻¹ * Complex.I‖ = 1 / 3; norm_num
    · change ‖(3 / 2 * 2 : ℂ)⁻¹ * Complex.I⁻¹‖ = 1 / 3; norm_num
    · change ‖(2 : ℂ)⁻¹ * (4 / 5)‖ = 2 / 5; norm_num
    · change ‖(2 : ℂ)⁻¹ * (4 / 5 : ℂ)⁻¹‖ = 5 / 8; norm_num
  have hsep₁ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, a i ≠ a j * q ^ k := by
    rcases ha_norms with ⟨h0, h1, h2, h3⟩
    have ha0 : ∀ r : Fin 4, a r ≠ 0 := forall_fin4
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
    have hratio : ∀ {i j : Fin 4} {k : ℤ}, a i = a j * q ^ k → a i * (a j)⁻¹ = q ^ k :=
      fun hk ↦ by rw [hk]; field_simp [ha0 _]
    have hm01 : a 0 * (a 1)⁻¹ = -1 := by
      simp only [a, p, x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv, inv_inv]
      calc ((2 : ℂ)⁻¹ * Complex.I) * (2 * Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    have hm10 : a 1 * (a 0)⁻¹ = -1 := by
      simp only [a, p, x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv, inv_inv]
      calc ((2 : ℂ)⁻¹ * Complex.I⁻¹) * (2 * Complex.I⁻¹) = (Complex.I * Complex.I)⁻¹ := by ring_nf
        _ = -1 := by rw [Complex.I_mul_I, inv_neg, inv_one]
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ neg_one_ne_zpow_of_norm_lt_one'' hqpos hq1 k (hm01 ▸ hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h0, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h0, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ neg_one_ne_zpow_of_norm_lt_one'' hqpos hq1 k (hm10 ▸ hratio hk)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h1, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h1, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h0, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h1, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h3, h0, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h3, h1, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h3, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun h ↦ absurd rfl h
  have hprod₁ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, a i * a j ≠ q ^ k := by
    rcases ha_norms with ⟨h0, h1, h2, h3⟩
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h1, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h2, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h0, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h2, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h0, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h1, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h0, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h1, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h2, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
  have hsep₂ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, aTilde i ≠ aTilde j * q ^ k := by
    rcases haT_norms with ⟨h0, h1, h2, h3⟩
    have ha0 : ∀ r : Fin 4, aTilde r ≠ 0 := forall_fin4
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
    have hratio : ∀ {i j : Fin 4} {k : ℤ},
        aTilde i = aTilde j * q ^ k → aTilde i * (aTilde j)⁻¹ = q ^ k :=
      fun hk ↦ by rw [hk]; field_simp [ha0 _]
    have hm01 : aTilde 0 * (aTilde 1)⁻¹ = -1 := by
      simp only [aTilde, s, p, x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv, inv_inv]
      calc ((3 / 2 : ℂ)⁻¹ * 2⁻¹ * Complex.I) * (3 / 2 * 2 * Complex.I)
          = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    have hm10 : aTilde 1 * (aTilde 0)⁻¹ = -1 := by
      simp only [aTilde, s, p, x, Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv, inv_inv]
      calc ((3 / 2 : ℂ)⁻¹ * 2⁻¹ * Complex.I⁻¹) * (3 / 2 * 2 * Complex.I⁻¹)
          = (Complex.I * Complex.I)⁻¹ := by ring_nf
        _ = -1 := by rw [Complex.I_mul_I, inv_neg, inv_one]
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ neg_one_ne_zpow_of_norm_lt_one'' hqpos hq1 k (hm01 ▸ hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h0, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h0, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ neg_one_ne_zpow_of_norm_lt_one'' hqpos hq1 k (hm10 ▸ hratio hk)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h1, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h1, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h2, h0, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h2, h1, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, norm_inv, h2, h3, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h3, h0, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h3, h1, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun _ k hk ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inr (by
        rw [norm_mul, norm_inv, h3, h2, hqn]; constructor <;> norm_num)) k (hratio hk)
    · exact fun h ↦ absurd rfl h
  have hprod₂ : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, aTilde i * aTilde j ≠ q ^ k := by
    rcases haT_norms with ⟨h0, h1, h2, h3⟩
    refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h1, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h2, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h0, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h0, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h2, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h1, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h0, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h1, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h2, h3, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h0, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h1, hqn]; constructor <;> norm_num)) k
    · exact fun _ k ↦ ne_zpow_of_norm_mem_Ioo'' hqpos hq1 (Or.inl (by
        rw [norm_mul, h3, h2, hqn]; constructor <;> norm_num)) k
    · exact fun h ↦ absurd rfl h
  have hC₁ : IsPositivePoleCycle q a C := by
    rcases ha_norms with ⟨h0, h1, h2, h3⟩
    exact isPositivePoleCycle_annulus hqpos hq1 (by norm_num) (by norm_num) (by norm_num)
      (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
      (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
      (forall_fin4 (by rw [hqn]; linarith) (by rw [hqn]; linarith)
        (by rw [hqn]; linarith) (by rw [hqn]; linarith))
  have hC₂ : IsPositivePoleCycle q aTilde C := by
    rcases haT_norms with ⟨h0, h1, h2, h3⟩
    exact isPositivePoleCycle_annulus hqpos hq1 (by norm_num) (by norm_num) (by norm_num)
      (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
      (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
      (forall_fin4 (by rw [hqn]; linarith) (by rw [hqn]; linarith)
        (by rw [hqn]; linarith) (by rw [hqn]; linarith))
  exact ⟨hq0, hq1, hsep₁, hprod₁, hsep₂, hprod₂, hC₁, hC₂,
    flipping_relation_of_seed hq0 hq1 (by norm_num [s]) (by norm_num [t]) (by norm_num [p])
      Complex.I_ne_zero (by norm_num [u]) hsep₁ hprod₁ hsep₂ hprod₂ hC₁ hC₂⟩

end Flipping

end Papers.arxiv_2510_19713

end
