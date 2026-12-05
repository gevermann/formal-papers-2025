module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12754.CubicFamilyArc
public import Papers.arxiv_2502_12754.LatticeDensity
public import Papers.arxiv_2502_12754.UniversalSuborders

/-!
# Proposition 4.3, $(2, 3, 5)$ Suborder Shapes, and Positive-Unit Shape Coincidence

Under standard Lean axioms, this module formalizes:

1. **Proposition 4.3 (`prop:suborder`) and $(2, 3, 5)$ suborder shapes**:
   `dukeOrder_suborder_units_iff`, `dukeOrder_suborder235_units_iff`, and
   `cubicOrderUnitShape_dukeOrder_suborder235`.
2. **Section 5.4 Lemma (`duke_suborder235_pos_unit_shape_eq`) and Errata Item 3**:
   $[\psi(\mathcal{O}_{c,d,r}^\times)] = [\psi(\mathcal{O}_{c,d,r}^{\times, +})]$ holds under
   the $(2^c, 3^d, 5^r)$ congruence conditions, and fails without them
   (`errata_lemma_5_3_requires_congruence_hypothesis`).

## Source correspondence

- `shape-density-periodic-tori.tex` (`arXiv:2502.12754`):
  - Section 4, Proposition 4.3 (`\label{prop:suborder}`, lines 845–907):
    `dukeOrder_suborder_units_iff`.
  - Section 5.1 (lines 923–951): `dukeOrder_suborder235_units_iff`,
    `cubicOrderUnitShape_dukeOrder_suborder235`.
  - Section 5.4 (lines 1320–1358): `duke_suborder235_pos_unit_shape_eq`,
    `errata_lemma_5_3_requires_congruence_hypothesis`.

## Formalization Notes

- **Section 5.1 (line 936, `arXiv:2502.12754`)**: The prose writes "$l_3 = 1$" as a typo for
  "$j_3 = 1$", while Equation (`\ref{eq:defi_of_L}`, line 949) and the summary on line 939 use
  the true value $(l_1, l_2, l_3) = (7, 8, 24)$.
- **Lemma 5.3 (lines 1335–1339, `arXiv:2502.12754`)**: States
  $[\psi(\mathcal{O}_{c,d,r}^\times)] = [\psi(\mathcal{O}_{c,d,r}^{\times, +})]$ without
  restating the $(2^c, 3^d, 5^r)$ congruence conditions on $(a_1, a_2)$ from Proposition 4.3.
  Theorem `errata_lemma_5_3_requires_congruence_hypothesis` proves this omission is essential:
  for $(a_1, a_2) = (30 \cdot 2^{150}, 60 \cdot 2^{150})$ and $c = d = r = 1$,
  $[\psi(\mathcal{O}_{1,1,1}^\times)] \ne [\psi(\mathcal{O}_{1,1,1}^{\times, +})]$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Matrix Module NumberField Polynomial
open TauCeti.GlobalNumberFields

/-! ### 1. Proposition 4.3 (`prop:suborder`) and $(2, 3, 5)$ suborder shapes -/

section SuborderEvaluation

private lemma dukeOrder_eq_monogenic {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    dukeOrder a₁ a₂ ha₁ ha₁₂ = monogenicOrder (dukeRoot a₁ a₂ ha₁ ha₁₂)
      (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂) := by
  ext x; rw [dukeOrder_toSubalgebra, monogenicOrder_toSubalgebra]

private lemma univ1Order_eq_monogenic :
    univ1Order = monogenicOrder univ1Root isIntegral_univ1Root adjoin_rat_univ1Root := by
  ext x; rw [univ1Order_toSubalgebra, monogenicOrder_toSubalgebra]

private lemma univ3Order_eq_monogenic :
    univ3Order = monogenicOrder univ3Root isIntegral_univ3Root adjoin_rat_univ3Root := by
  ext x; rw [univ3Order_toSubalgebra, monogenicOrder_toSubalgebra]

private lemma planarLatticeShape_congr {A B : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology A]
    [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B] (h : A = B) :
    planarLatticeShape A = planarLatticeShape B := by
  subst h; congr

private lemma poly_sub_univ1_of_cong1 {a₁ a₂ : ℤ} {M : ℕ}
    (h1 : (M : ℤ) ∣ a₁) (h2 : (M : ℤ) ∣ a₂ - 1) :
    ∃ H : ℤ[X], dukePoly a₁ a₂ - univ1Poly = C (M : ℤ) * H := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨C (-k₁ - k₂) * X ^ 2 + C (k₁ * a₂) * X, ?_⟩
  rw [dukePoly_eq_expand, univ1Poly_def]
  have ha12 : -(a₁ + a₂) + 1 = (M : ℤ) * (-k₁ - k₂) := by linarith
  have ha1a2 : a₁ * a₂ = (M : ℤ) * (k₁ * a₂) := by rw [hk₁]; ring
  calc (X ^ 3 - C (a₁ + a₂) * X ^ 2 + C (a₁ * a₂) * X - 1) - (X ^ 3 - X ^ 2 - 1)
      = C (-(a₁ + a₂) + 1) * X ^ 2 + C (a₁ * a₂) * X := by
          simp only [map_add, map_neg, map_mul, map_one]; ring
    _ = C ((M : ℤ) * (-k₁ - k₂)) * X ^ 2 + C ((M : ℤ) * (k₁ * a₂)) * X := by rw [ha12, ha1a2]
    _ = C (M : ℤ) * (C (-k₁ - k₂) * X ^ 2 + C (k₁ * a₂) * X) := by
          simp only [map_mul]; ring

private lemma poly_sub_univ1_of_cong2 {a₁ a₂ : ℤ} {M : ℕ}
    (h1 : (M : ℤ) ∣ a₁ - 1) (h2 : (M : ℤ) ∣ a₂) :
    ∃ H : ℤ[X], dukePoly a₁ a₂ - univ1Poly = C (M : ℤ) * H := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨C (-k₁ - k₂) * X ^ 2 + C (a₁ * k₂) * X, ?_⟩
  rw [dukePoly_eq_expand, univ1Poly_def]
  have ha12 : -(a₁ + a₂) + 1 = (M : ℤ) * (-k₁ - k₂) := by linarith
  have ha1a2 : a₁ * a₂ = (M : ℤ) * (a₁ * k₂) := by rw [hk₂]; ring
  calc (X ^ 3 - C (a₁ + a₂) * X ^ 2 + C (a₁ * a₂) * X - 1) - (X ^ 3 - X ^ 2 - 1)
      = C (-(a₁ + a₂) + 1) * X ^ 2 + C (a₁ * a₂) * X := by
          simp only [map_add, map_neg, map_mul, map_one]; ring
    _ = C ((M : ℤ) * (-k₁ - k₂)) * X ^ 2 + C ((M : ℤ) * (a₁ * k₂)) * X := by rw [ha12, ha1a2]
    _ = C (M : ℤ) * (C (-k₁ - k₂) * X ^ 2 + C (a₁ * k₂) * X) := by
          simp only [map_mul]; ring

private lemma poly_sub_univ3_of_cong3 {a₁ a₂ : ℤ} {M : ℕ}
    (h1 : (M : ℤ) ∣ a₁ - 1) (h2 : (M : ℤ) ∣ a₂ - 1) :
    ∃ H : ℤ[X], dukePoly a₁ a₂ - univ3Poly = C (M : ℤ) * H := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨C (-k₁ - k₂) * X ^ 2 + C (k₁ * a₂ + k₂) * X, ?_⟩
  rw [dukePoly_eq_expand, univ3Poly_expand]
  have ha12 : -(a₁ + a₂) + 2 = (M : ℤ) * (-k₁ - k₂) := by linarith
  have ha1a2 : a₁ * a₂ - 1 = (M : ℤ) * (k₁ * a₂ + k₂) := by
    linear_combination a₂ * hk₁ + hk₂
  calc (X ^ 3 - C (a₁ + a₂) * X ^ 2 + C (a₁ * a₂) * X - 1) - (X ^ 3 - 2 * X ^ 2 + X - 1)
      = C (-(a₁ + a₂) + 2) * X ^ 2 + C (a₁ * a₂ - 1) * X := by
          simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat]; ring
    _ = C ((M : ℤ) * (-k₁ - k₂)) * X ^ 2 + C ((M : ℤ) * (k₁ * a₂ + k₂)) * X := by rw [ha12, ha1a2]
    _ = C (M : ℤ) * (C (-k₁ - k₂) * X ^ 2 + C (k₁ * a₂ + k₂) * X) := by
          simp only [map_mul]; ring

private lemma hlind_dukeRoot {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    LinearIndependent ℚ ![1, dukeRoot a₁ a₂ ha₁ ha₁₂, dukeRoot a₁ a₂ ha₁ ha₁₂ ^ 2] :=
  linearIndependent_one_root_sq_deg3 (monic_dukePoly a₁ a₂) (natDegree_dukePoly a₁ a₂)
    (irreducible_dukePoly_rat ha₁) (aeval_dukeRoot a₁ a₂ ha₁ ha₁₂)

private lemma dukeUnit1_zpow_transfer_of_poly_sub {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {M : ℕ} (hM : M ≠ 0) {H : ℤ[X]} (hsub : dukePoly a₁ a₂ - univ1Poly = C (M : ℤ) * H)
    (n : ℤ) :
    (((dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ n : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) :
        (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra (dukeOrder a₁ a₂ ha₁ ha₁₂) M ↔
      (((univ1Unit ^ n : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) : Univ1Field) ∈
        intAddSmulSubalgebra univ1Order M := by
  refine int_subgroup_eq_of_nat_eq
    (H₁ := fun x ↦ (((dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ x :
      (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) ∈ intAddSmulSubalgebra (dukeOrder a₁ a₂ ha₁ ha₁₂) M)
    (H₂ := fun x ↦ (((univ1Unit ^ x : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) :
      Univ1Field) ∈ intAddSmulSubalgebra univ1Order M)
    (fun _ hx ↦ by rw [_root_.zpow_neg]; exact inv_mem_intAddSmulSubalgebra_of_unit _ hM hx)
    (fun _ hx ↦ by rw [_root_.zpow_neg]; exact inv_mem_intAddSmulSubalgebra_of_unit _ hM hx)
    (fun k ↦ ?_) n
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow]
  have hL : ((dukeUnit1 a₁ a₂ ha₁ ha₁₂ : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) ^ k = aeval (dukeRoot a₁ a₂ ha₁ ha₁₂) (X ^ k : ℤ[X]) := by
    rw [dukeUnit1_coe, map_pow, aeval_X]
  have hR : ((univ1Unit : univ1Order.toSubalgebra) : Univ1Field) ^ k =
      aeval univ1Root (X ^ k : ℤ[X]) := by
    rw [univ1Unit_coe, map_pow, aeval_X]
  rw [hL, hR, dukeOrder_eq_monogenic, univ1Order_eq_monogenic]
  exact aeval_mem_intAddSmulSubalgebra_iff_of_poly_sub (monic_dukePoly a₁ a₂) monic_univ1Poly
    (natDegree_dukePoly a₁ a₂) natDegree_univ1Poly hsub
    (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
    (hlind_dukeRoot ha₁ ha₁₂) (aeval_dukeRoot a₁ a₂ ha₁ ha₁₂)
    isIntegral_univ1Root adjoin_rat_univ1Root hlind_univ1Root univ1Root_aeval (X ^ k)

private lemma dukeUnit2_zpow_transfer_of_poly_sub {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {M : ℕ} (hM : M ≠ 0) (h1 : (M : ℤ) ∣ a₁ - 1) {H : ℤ[X]}
    (hsub : dukePoly a₁ a₂ - univ3Poly = C (M : ℤ) * H) (n : ℤ) :
    (((dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) :
        (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra (dukeOrder a₁ a₂ ha₁ ha₁₂) M ↔
      (((univ3Unit ^ n : univ3Order.toSubalgebraˣ) : univ3Order.toSubalgebra) : Univ3Field) ∈
        intAddSmulSubalgebra univ3Order M := by
  refine int_subgroup_eq_of_nat_eq
    (H₁ := fun x ↦ (((dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ x :
      (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebraˣ) : (dukeOrder a₁ a₂ ha₁ ha₁₂).toSubalgebra) :
      DukeField a₁ a₂ ha₁ ha₁₂) ∈ intAddSmulSubalgebra (dukeOrder a₁ a₂ ha₁ ha₁₂) M)
    (H₂ := fun x ↦ (((univ3Unit ^ x : univ3Order.toSubalgebraˣ) : univ3Order.toSubalgebra) :
      Univ3Field) ∈ intAddSmulSubalgebra univ3Order M)
    (fun _ hx ↦ by rw [_root_.zpow_neg]; exact inv_mem_intAddSmulSubalgebra_of_unit _ hM hx)
    (fun _ hx ↦ by rw [_root_.zpow_neg]; exact inv_mem_intAddSmulSubalgebra_of_unit _ hM hx)
    (fun k ↦ ?_) n
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow]
  let O := dukeOrder a₁ a₂ ha₁ ha₁₂
  let α := dukeRoot a₁ a₂ ha₁ ha₁₂
  let I : Ideal O.toSubalgebra := Ideal.span {((M : ℤ) : O.toSubalgebra)}
  rcases h1 with ⟨k₁, hk₁⟩
  have hdvd : (X - C a₁) ^ k - (X - 1 : ℤ[X]) ^ k ∈ Ideal.span {C (M : ℤ)} := by
    have hbase : (X - C a₁) - (X - 1 : ℤ[X]) = C (M : ℤ) * C (-k₁) := by
      rw [← map_mul, show (M : ℤ) * -k₁ = 1 - a₁ by linarith]
      simp only [map_sub, map_one]; ring
    exact Ideal.mem_span_singleton.mpr (dvd_trans
      (⟨C (-k₁), hbase⟩ : C (M : ℤ) ∣ (X - C a₁) - (X - 1 : ℤ[X])) (sub_dvd_pow_sub_pow _ _ k))
  rcases Ideal.mem_span_singleton.mp hdvd with ⟨Q, hQ⟩
  have hQmem : aeval α Q ∈ O.toSubalgebra := by
    dsimp [O]; rw [dukeOrder_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨Q, rfl⟩
  have hX1mem : aeval α ((X - 1 : ℤ[X]) ^ k) ∈ O.toSubalgebra := by
    dsimp [O]; rw [dukeOrder_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨(X - 1) ^ k, rfl⟩
  have hdiff_sub : ((dukeUnit2 a₁ a₂ ha₁ ha₁₂ : O.toSubalgebra) ^ k -
      ⟨aeval α ((X - 1 : ℤ[X]) ^ k), hX1mem⟩) ∈ I := by
    refine Ideal.mem_span_singleton.mpr ⟨⟨aeval α Q, hQmem⟩, Subtype.ext ?_⟩
    have hev := congrArg (aeval α) hQ
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul, eq_intCast] at hev
    simpa [dukeUnit2_coe, α, O] using hev
  have h1iff : ((dukeUnit2 a₁ a₂ ha₁ ha₁₂ : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ^ k ∈
      intAddSmulSubalgebra O M ↔ aeval α ((X - 1 : ℤ[X]) ^ k) ∈ intAddSmulSubalgebra O M := by
    simpa [O] using mem_intAddSmulSubalgebra_iff_of_sub_mem_ideal O M hdiff_sub
  have hR : ((univ3Unit : univ3Order.toSubalgebra) : Univ3Field) ^ k =
      aeval univ3Root ((X - 1 : ℤ[X]) ^ k) := by
    rw [univ3Unit_coe, univ3Shift_def, map_pow, map_sub, aeval_X, map_one]
  rw [h1iff, hR, show O = monogenicOrder α (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂)
    (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂) from dukeOrder_eq_monogenic ha₁ ha₁₂,
    univ3Order_eq_monogenic]
  exact aeval_mem_intAddSmulSubalgebra_iff_of_poly_sub (monic_dukePoly a₁ a₂) monic_univ3Poly
    (natDegree_dukePoly a₁ a₂) natDegree_univ3Poly hsub
    (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
    (hlind_dukeRoot ha₁ ha₁₂) (aeval_dukeRoot a₁ a₂ ha₁ ha₁₂)
    isIntegral_univ3Root adjoin_rat_univ3Root hlind_univ3Root univ3Root_aeval ((X - 1) ^ k)

private lemma dukeOrder_prod_units_mem_local {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    {c d r : ℕ}
    (hp1_1 : ((p₁ ^ c : ℕ) : ℤ) ∣ a₁) (hp1_2 : ((p₁ ^ c : ℕ) : ℤ) ∣ a₂ - 1)
    (hp2_1 : ((p₂ ^ d : ℕ) : ℤ) ∣ a₁ - 1) (hp2_2 : ((p₂ ^ d : ℕ) : ℤ) ∣ a₂)
    (hp3_1 : ((p₃ ^ r : ℕ) : ℤ) ∣ a₁ - 1) (hp3_2 : ((p₃ ^ r : ℕ) : ℤ) ∣ a₂ - 1)
    (m n : ℤ) :
    let O := dukeOrder a₁ a₂ ha₁ ha₁₂
    let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
    ((((b₁ ^ m * b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra O (p₁ ^ c) ↔
      (((univ1Unit ^ (m + n) : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) :
        Univ1Field) ∈ intAddSmulSubalgebra univ1Order (p₁ ^ c)) ∧
    ((((b₁ ^ m * b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra O (p₂ ^ d) ↔
      (((univ1Unit ^ (m - 2 * n) : univ1Order.toSubalgebraˣ) : univ1Order.toSubalgebra) :
        Univ1Field) ∈ intAddSmulSubalgebra univ1Order (p₂ ^ d)) ∧
    ((((b₁ ^ m * b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra O (p₃ ^ r) ↔
      (((univ3Unit ^ (n - 2 * m) : univ3Order.toSubalgebraˣ) : univ3Order.toSubalgebra) :
        Univ3Field) ∈ intAddSmulSubalgebra univ3Order (p₃ ^ r)) := by
  intro O b₁ b₂
  let b₃ := dukeUnit3 a₁ a₂ ha₁ ha₁₂
  have h123 : b₁ * b₂ * b₃ = 1 := Units.ext (Subtype.ext (by
    simp only [Units.val_mul, Subalgebra.coe_mul, b₁, b₂, b₃, dukeUnit1_coe,
      dukeUnit2_coe, dukeUnit3_coe]
    exact dukeRoot_mul_eq_one a₁ a₂ ha₁ ha₁₂))
  have hb12 : (b₁ : O.toSubalgebra) - (b₂ : O.toSubalgebra) ∈
      Ideal.span {(((p₁ ^ c : ℕ) : ℤ) : O.toSubalgebra)} := by
    rcases hp1_1 with ⟨k, hk⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨⟨(k : DukeField a₁ a₂ ha₁ ha₁₂), O.toSubalgebra.intCast_mem k⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Int.cast_natCast,
      b₁, b₂, dukeUnit1_coe, dukeUnit2_coe]
    have hcoe : ((p₁ ^ c : ℕ) : DukeField a₁ a₂ ha₁ ha₁₂) *
        (k : DukeField a₁ a₂ ha₁ ha₁₂) = a₁ := by exact_mod_cast hk.symm
    change dukeRoot a₁ a₂ ha₁ ha₁₂ - (dukeRoot a₁ a₂ ha₁ ha₁₂ - a₁) = _
    linear_combination -hcoe
  have hb13 : (b₁ : O.toSubalgebra) - (b₃ : O.toSubalgebra) ∈
      Ideal.span {(((p₂ ^ d : ℕ) : ℤ) : O.toSubalgebra)} := by
    rcases hp2_2 with ⟨k, hk⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨⟨(k : DukeField a₁ a₂ ha₁ ha₁₂), O.toSubalgebra.intCast_mem k⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Int.cast_natCast,
      b₁, b₃, dukeUnit1_coe, dukeUnit3_coe]
    have hcoe : ((p₂ ^ d : ℕ) : DukeField a₁ a₂ ha₁ ha₁₂) *
        (k : DukeField a₁ a₂ ha₁ ha₁₂) = a₂ := by exact_mod_cast hk.symm
    change dukeRoot a₁ a₂ ha₁ ha₁₂ - (dukeRoot a₁ a₂ ha₁ ha₁₂ - a₂) = _
    linear_combination -hcoe
  have hb23 : (b₂ : O.toSubalgebra) - (b₃ : O.toSubalgebra) ∈
      Ideal.span {(((p₃ ^ r : ℕ) : ℤ) : O.toSubalgebra)} := by
    have hd : ((p₃ ^ r : ℕ) : ℤ) ∣ a₂ - a₁ := by
      have := dvd_sub hp3_2 hp3_1; simpa using this
    rcases hd with ⟨k, hk⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨⟨(k : DukeField a₁ a₂ ha₁ ha₁₂), O.toSubalgebra.intCast_mem k⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Int.cast_natCast,
      b₂, b₃, dukeUnit2_coe, dukeUnit3_coe]
    have hcoe : ((p₃ ^ r : ℕ) : DukeField a₁ a₂ ha₁ ha₁₂) *
        (k : DukeField a₁ a₂ ha₁ ha₁₂) = a₂ - a₁ := by exact_mod_cast hk.symm
    change (dukeRoot a₁ a₂ ha₁ ha₁₂ - a₁) - (dukeRoot a₁ a₂ ha₁ ha₁₂ - a₂) = _
    linear_combination -hcoe
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H₁, hH₁⟩ := poly_sub_univ1_of_cong1 hp1_1 hp1_2
    rw [zpow_prod_mem_intAddSmul_iff_add O (p₁ ^ c) hb12 m n]
    exact dukeUnit1_zpow_transfer_of_poly_sub ha₁ ha₁₂ (pow_ne_zero c hp₁.ne_zero) hH₁ (m + n)
  · obtain ⟨H₂, hH₂⟩ := poly_sub_univ1_of_cong2 hp2_1 hp2_2
    rw [zpow_prod_mem_intAddSmul_iff_sub_two O (p₂ ^ d) h123 hb13 m n]
    exact dukeUnit1_zpow_transfer_of_poly_sub ha₁ ha₁₂ (pow_ne_zero d hp₂.ne_zero) hH₂ (m - 2 * n)
  · obtain ⟨H₃, hH₃⟩ := poly_sub_univ3_of_cong3 hp3_1 hp3_2
    have h132 : b₂ * b₁ * b₃ = 1 := by rwa [mul_comm b₂ b₁]
    rw [show b₁ ^ m * b₂ ^ n = b₂ ^ n * b₁ ^ m from mul_comm _ _,
      zpow_prod_mem_intAddSmul_iff_sub_two O (p₃ ^ r) h132 hb23 n m]
    exact dukeUnit2_zpow_transfer_of_poly_sub ha₁ ha₁₂
      (pow_ne_zero r hp₃.ne_zero) hp3_1 hH₃ (n - 2 * m)

/-- **Proposition 4.3** (`\label{prop:suborder}`, lines 845–907): for any three distinct primes
$p_1, p_2, p_3$, there exist periods $(l_i, j_i)_{1 \le i \le 3}$ ($l_i, j_i \ge 1$) such that
for all $c, d, r \ge 1$ and all $a_1, a_2$ above `dukeThreshold` satisfying the congruences
$a_1 \equiv 0 \equiv a_2 - 1 \pmod{p_1^c}$, $a_1 - 1 \equiv 0 \equiv a_2 \pmod{p_2^d}$, and
$a_1 - 1 \equiv 0 \equiv a_2 - 1 \pmod{p_3^r}$, the units of $\mathcal{O}_{c,d,r} =
\mathbb{Z} + p_1^c p_2^d p_3^r \mathcal{O}^{(a_1, a_2)}$ are precisely
$\{\pm b_1^m b_2^n \mid (m, n) \in L_{c,d,r}\}$. -/
theorem dukeOrder_suborder_units_iff {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    ∃ l₁ l₂ l₃ j₁ j₂ j₃ : ℕ,
      1 ≤ l₁ ∧ 1 ≤ l₂ ∧ 1 ≤ l₃ ∧ 1 ≤ j₁ ∧ 1 ≤ j₂ ∧ 1 ≤ j₃ ∧
      ∀ {c d r : ℕ}, 1 ≤ c → 1 ≤ d → 1 ≤ r →
        ∀ {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂),
          dukeThreshold < (a₁ : ℝ) → dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ) →
          ((p₁ : ℤ) ^ c ∣ a₁) → ((p₁ : ℤ) ^ c ∣ a₂ - 1) →
          ((p₂ : ℤ) ^ d ∣ a₁ - 1) → ((p₂ : ℤ) ^ d ∣ a₂) →
          ((p₃ : ℤ) ^ r ∣ a₁ - 1) → ((p₃ : ℤ) ^ r ∣ a₂ - 1) →
          let O := dukeOrder a₁ a₂ ha₁ ha₁₂
          let M := p₁ ^ c * p₂ ^ d * p₃ ^ r
          let hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero c hp₁.ne_zero)
            (pow_ne_zero d hp₂.ne_zero)) (pow_ne_zero r hp₃.ne_zero)
          ∀ u : O.toSubalgebraˣ,
            ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
                (intAddSmulOrder O M hM).toSubalgebra ↔
              ∃ ε ∈ ({1, -1} : Set O.toSubalgebraˣ), ∃ m n : ℤ,
                u = ε * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n ∧
                ((l₁ * p₁ ^ (c - j₁) : ℕ) : ℤ) ∣ m + n ∧
                ((l₂ * p₂ ^ (d - j₂) : ℕ) : ℤ) ∣ m - 2 * n ∧
                ((l₃ * p₃ ^ (r - j₃) : ℕ) : ℤ) ∣ n - 2 * m := by
  obtain ⟨l₁, j₁, hl₁, hj₁, hper1⟩ := univ1Unit_period_prime hp₁
  obtain ⟨l₂, j₂, hl₂, hj₂, hper2⟩ := univ1Unit_period_prime hp₂
  obtain ⟨l₃, j₃, hl₃, hj₃, hper3⟩ := univ3Unit_period_prime hp₃
  refine ⟨l₁, l₂, l₃, j₁, j₂, j₃, hl₁, hl₂, hl₃, hj₁, hj₂, hj₃, ?_⟩
  intro c d r hc hd hr a₁ a₂ ha₁ ha₁₂ hta₁ hta₁₂ hp1_1 hp1_2 hp2_1 hp2_2 hp3_1 hp3_2 O M hM u
  rw [intAddSmulOrder_toSubalgebra]
  have hinter := intAddSmulSubalgebra_prime_powers_inter O hp₁ hp₂ hp₃ h12 h13 h23 c d r
  have hp1_1' : ((p₁ ^ c : ℕ) : ℤ) ∣ a₁ := by exact_mod_cast hp1_1
  have hp1_2' : ((p₁ ^ c : ℕ) : ℤ) ∣ a₂ - 1 := by exact_mod_cast hp1_2
  have hp2_1' : ((p₂ ^ d : ℕ) : ℤ) ∣ a₁ - 1 := by exact_mod_cast hp2_1
  have hp2_2' : ((p₂ ^ d : ℕ) : ℤ) ∣ a₂ := by exact_mod_cast hp2_2
  have hp3_1' : ((p₃ ^ r : ℕ) : ℤ) ∣ a₁ - 1 := by exact_mod_cast hp3_1
  have hp3_2' : ((p₃ ^ r : ℕ) : ℤ) ∣ a₂ - 1 := by exact_mod_cast hp3_2
  have hsign (ε : O.toSubalgebraˣ) (hε : ε ∈ ({1, -1} : Set O.toSubalgebraˣ))
      (v : O.toSubalgebraˣ) (N : ℕ) :
      (((ε * v : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
          intAddSmulSubalgebra O N ↔
        ((v : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈ intAddSmulSubalgebra O N := by
    rcases hε with rfl | rfl
    · simp
    · simp only [Units.val_neg, neg_mul, one_mul, Subalgebra.coe_neg]
      exact ⟨fun h ↦ by simpa using (intAddSmulSubalgebra O N).neg_mem h,
        fun h ↦ (intAddSmulSubalgebra O N).neg_mem h⟩
  constructor
  · intro hu
    obtain ⟨ε, hε, m, n, rfl⟩ := exists_duke_unit_repr ha₁ ha₁₂ hta₁ hta₁₂ u
    change _ ∈ intAddSmulSubalgebra O (p₁ ^ c * p₂ ^ d * p₃ ^ r) at hu
    rw [hinter] at hu
    rcases hu with ⟨⟨h1, h2⟩, h3⟩
    simp only [SetLike.mem_coe] at h1 h2 h3
    rw [mul_assoc, hsign ε hε _ _] at h1 h2 h3
    obtain ⟨hlc1, hlc2, hlc3⟩ := dukeOrder_prod_units_mem_local ha₁ ha₁₂ hp₁ hp₂ hp₃
      hp1_1' hp1_2' hp2_1' hp2_2' hp3_1' hp3_2' m n
    refine ⟨ε, hε, m, n, rfl, (hper1 c hc _).mp (hlc1.mp h1),
      (hper2 d hd _).mp (hlc2.mp h2), (hper3 r hr _).mp (hlc3.mp h3)⟩
  · rintro ⟨ε, hε, m, n, rfl, hm1, hm2, hm3⟩
    obtain ⟨hlc1, hlc2, hlc3⟩ := dukeOrder_prod_units_mem_local ha₁ ha₁₂ hp₁ hp₂ hp₃
      hp1_1' hp1_2' hp2_1' hp2_2' hp3_1' hp3_2' m n
    change _ ∈ intAddSmulSubalgebra O (p₁ ^ c * p₂ ^ d * p₃ ^ r)
    rw [hinter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, mul_assoc, hsign ε hε _ _]; exact hlc1.mpr ((hper1 c hc _).mpr hm1)
    · rw [SetLike.mem_coe, mul_assoc, hsign ε hε _ _]; exact hlc2.mpr ((hper2 d hd _).mpr hm2)
    · rw [SetLike.mem_coe, mul_assoc, hsign ε hε _ _]; exact hlc3.mpr ((hper3 r hr _).mpr hm3)

/-- Explicit $(2, 3, 5)$ evaluation (Section 5.1, Equation `eq:defi_of_L`, lines 923–951):
for $c, d, r \ge 1$ and $(a_1, a_2)$ above `dukeThreshold` satisfying the $(2^c, 3^d, 5^r)$
congruences, the units of $\mathcal{O}_{c,d,r}$ are precisely
$\{\pm b_1^m b_2^n \mid (m, n) \in L_{c,d,r}\}$. -/
theorem dukeOrder_suborder235_units_iff {c d r : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))
    (h2_1 : (2 : ℤ) ^ c ∣ a₁) (h2_2 : (2 : ℤ) ^ c ∣ a₂ - 1)
    (h3_1 : (3 : ℤ) ^ d ∣ a₁ - 1) (h3_2 : (3 : ℤ) ^ d ∣ a₂)
    (h5_1 : (5 : ℤ) ^ r ∣ a₁ - 1) (h5_2 : (5 : ℤ) ^ r ∣ a₂ - 1) :
    let O := dukeOrder a₁ a₂ ha₁ ha₁₂
    let M := 2 ^ c * 3 ^ d * 5 ^ r
    let hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero c (by decide))
      (pow_ne_zero d (by decide))) (pow_ne_zero r (by decide))
    ∀ u : O.toSubalgebraˣ,
      ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
          (intAddSmulOrder O M hM).toSubalgebra ↔
        ∃ ε ∈ ({1, -1} : Set O.toSubalgebraˣ), ∃ m n : ℤ,
          u = ε * dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n ∧
          ![m, n] ∈ congruenceSublattice235Int c d r := by
  intro O M hM u
  rw [intAddSmulOrder_toSubalgebra]
  have hinter := intAddSmulSubalgebra_prime_powers_inter O (by decide : Nat.Prime 2)
    (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) c d r
  have h2_1' : ((2 ^ c : ℕ) : ℤ) ∣ a₁ := by exact_mod_cast h2_1
  have h2_2' : ((2 ^ c : ℕ) : ℤ) ∣ a₂ - 1 := by exact_mod_cast h2_2
  have h3_1' : ((3 ^ d : ℕ) : ℤ) ∣ a₁ - 1 := by exact_mod_cast h3_1
  have h3_2' : ((3 ^ d : ℕ) : ℤ) ∣ a₂ := by exact_mod_cast h3_2
  have h5_1' : ((5 ^ r : ℕ) : ℤ) ∣ a₁ - 1 := by exact_mod_cast h5_1
  have h5_2' : ((5 ^ r : ℕ) : ℤ) ∣ a₂ - 1 := by exact_mod_cast h5_2
  have hsign (ε : O.toSubalgebraˣ) (hε : ε ∈ ({1, -1} : Set O.toSubalgebraˣ))
      (v : O.toSubalgebraˣ) (N : ℕ) :
      (((ε * v : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
          intAddSmulSubalgebra O N ↔
        ((v : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈ intAddSmulSubalgebra O N := by
    rcases hε with rfl | rfl
    · simp
    · simp only [Units.val_neg, neg_mul, one_mul, Subalgebra.coe_neg]
      exact ⟨fun h ↦ by simpa using (intAddSmulSubalgebra O N).neg_mem h,
        fun h ↦ (intAddSmulSubalgebra O N).neg_mem h⟩
  constructor
  · intro hu
    obtain ⟨ε, hε, m, n, rfl⟩ := exists_duke_unit_repr ha₁ ha₁₂ hta₁ hta₁₂ u
    change _ ∈ intAddSmulSubalgebra O (2 ^ c * 3 ^ d * 5 ^ r) at hu
    rw [hinter] at hu; rcases hu with ⟨⟨h1, h2⟩, h3⟩
    simp only [SetLike.mem_coe] at h1 h2 h3
    rw [mul_assoc, hsign ε hε _ _] at h1 h2 h3
    obtain ⟨hlc1, hlc2, hlc3⟩ := dukeOrder_prod_units_mem_local ha₁ ha₁₂
      (by decide) (by decide) (by decide) h2_1' h2_2' h3_1' h3_2' h5_1' h5_2' m n
    refine ⟨ε, hε, m, n, rfl, mem_congruenceSublattice235Int_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · simpa using (univ1Unit_period_two c hc _).mp (hlc1.mp h1)
    · simpa using (univ1Unit_period_three d hd _).mp (hlc2.mp h2)
    · have hd3 := (univ3Unit_period_five r hr _).mp (hlc3.mp h3)
      rw [dvd_sub_comm] at hd3; simpa using hd3
  · rintro ⟨ε, hε, m, n, rfl, hmn⟩
    rw [mem_congruenceSublattice235Int_iff] at hmn
    obtain ⟨hlc1, hlc2, hlc3⟩ := dukeOrder_prod_units_mem_local ha₁ ha₁₂
      (by decide) (by decide) (by decide) h2_1' h2_2' h3_1' h3_2' h5_1' h5_2' m n
    change _ ∈ intAddSmulSubalgebra O (2 ^ c * 3 ^ d * 5 ^ r)
    rw [hinter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, mul_assoc, hsign ε hε _ _]
      exact hlc1.mpr ((univ1Unit_period_two c hc _).mpr (by simpa using hmn.1))
    · rw [SetLike.mem_coe, mul_assoc, hsign ε hε _ _]
      exact hlc2.mpr ((univ1Unit_period_three d hd _).mpr (by simpa using hmn.2.1))
    · rw [SetLike.mem_coe, mul_assoc, hsign ε hε _ _]
      refine hlc3.mpr ((univ3Unit_period_five r hr _).mpr ?_)
      rw [dvd_sub_comm]; simpa using hmn.2.2

private def liftUnitToSuborder {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {M : ℕ} (hM : M ≠ 0) (u : O.toSubalgebraˣ)
    (hu : ((u : O.toSubalgebra) : K) ∈ (intAddSmulOrder O M hM).toSubalgebra) :
    (intAddSmulOrder O M hM).toSubalgebraˣ :=
  have hu_inv : (((u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      (intAddSmulOrder O M hM).toSubalgebra := by
    rw [intAddSmulOrder_toSubalgebra] at hu ⊢
    exact inv_mem_intAddSmulSubalgebra_of_unit O hM hu
  ⟨⟨_, hu⟩, ⟨_, hu_inv⟩,
    Subtype.ext (congrArg (fun g : O.toSubalgebraˣ ↦ ((g : O.toSubalgebra) : K))
      (mul_inv_cancel u)),
    Subtype.ext (congrArg (fun g : O.toSubalgebraˣ ↦ ((g : O.toSubalgebra) : K))
      (inv_mul_cancel u))⟩

private lemma cubicOrderCartanLattice_dukeOrder_suborder235
    {c d r : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))
    (h2_1 : (2 : ℤ) ^ c ∣ a₁) (h2_2 : (2 : ℤ) ^ c ∣ a₂ - 1)
    (h3_1 : (3 : ℤ) ^ d ∣ a₁ - 1) (h3_2 : (3 : ℤ) ^ d ∣ a₂)
    (h5_1 : (5 : ℤ) ^ r ∣ a₁ - 1) (h5_2 : (5 : ℤ) ^ r ∣ a₂ - 1) :
    let hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
    ∀ v : CartanSubspace, v ∈ cubicOrderCartanLattice (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM) ↔
      ∃ m n : ℤ, (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) ∈ congruenceSublattice235 c d r ∧
        m • cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂) +
          n • cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂) = v := by
  intro hM v
  let O := dukeOrder a₁ a₂ ha₁ ha₁₂
  let M := 2 ^ c * 3 ^ d * 5 ^ r
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  have hlog_eq {u₁ : (intAddSmulOrder O M hM).toSubalgebraˣ} {u₂ : O.toSubalgebraˣ}
      (heq : ((u₁ : (intAddSmulOrder O M hM).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) =
        ((u₂ : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂)) :
      cubicLogEmbed σ u₁ = cubicLogEmbed σ u₂ := by
    apply Subtype.ext; ext i; simp [cubicLogEmbed_apply, heq]
  have hmem_L {m n : ℤ} :
      (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) ∈ congruenceSublattice235 c d r ↔
        ![m, n] ∈ congruenceSublattice235Int c d r := by
    rw [mem_congruenceSublattice235_iff]
    refine ⟨fun ⟨w, hw, hwe⟩ ↦ ?_, fun hmn ↦ ⟨![m, n], hmn, by ext i; fin_cases i <;> simp⟩⟩
    have hw0 : w 0 = m := Int.cast_injective (α := ℝ) (by simpa using congrFun hwe 0)
    have hw1 : w 1 = n := Int.cast_injective (α := ℝ) (by simpa using congrFun hwe 1)
    rwa [show ![m, n] = w by ext i; fin_cases i <;> simp [hw0, hw1]]
  have hiff := dukeOrder_suborder235_units_iff hc hd hr ha₁ ha₁₂ hta₁ hta₁₂
    h2_1 h2_2 h3_1 h3_2 h5_1 h5_2
  rw [mem_cubicOrderCartanLattice_iff]
  constructor
  · rintro ⟨u₁, rfl⟩
    let u : O.toSubalgebraˣ :=
      Units.map (Subalgebra.inclusion (intAddSmulOrder_le O M hM)).toMonoidHom u₁
    have hucoe : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) =
        ((u₁ : (intAddSmulOrder O M hM).toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) := rfl
    obtain ⟨ε, hε, m, n, hu_eq, hmn⟩ := (hiff u).mp (hucoe ▸ u₁.1.2)
    have hε0 : cubicLogEmbed σ ε = 0 := by rcases hε with rfl | rfl <;> simp
    refine ⟨m, n, hmem_L.mpr hmn, ?_⟩
    rw [hlog_eq hucoe.symm, hu_eq, cubicLogEmbed_mul, cubicLogEmbed_mul, cubicLogEmbed_zpow,
      cubicLogEmbed_zpow, hε0, zero_add]
  · rintro ⟨m, n, hmn, rfl⟩
    let u : O.toSubalgebraˣ :=
      dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n
    have hu_mem : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        (intAddSmulOrder O M hM).toSubalgebra :=
      (hiff u).mpr ⟨1, by simp, m, n, by simp [u], hmem_L.mp hmn⟩
    let u₁ := liftUnitToSuborder O hM u hu_mem
    refine ⟨u₁, ?_⟩
    rw [hlog_eq (u₂ := u) rfl]
    simp [u, σ, cubicLogEmbed_mul, cubicLogEmbed_zpow]

/-- Explicit equivariant shape formula for the $(2, 3, 5)$ suborders $\mathcal{O}_{c,d,r}$
when $c \ge 4$, $d \ge 2$, $r \ge 1$ and $(a_1, a_2)$ satisfies the congruences above threshold:
$[\Lambda(\mathcal{O}_{c,d,r})] = g_{(a_1, a_2)} g [\Lambda_{c,d,r}]$. -/
theorem cubicOrderUnitShape_dukeOrder_suborder235
    {c d r : ℕ} (hc : 4 ≤ c) (hd : 2 ≤ d) (hr : 1 ≤ r)
    {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))
    (h2_1 : (2 : ℤ) ^ c ∣ a₁) (h2_2 : (2 : ℤ) ^ c ∣ a₂ - 1)
    (h3_1 : (3 : ℤ) ^ d ∣ a₁ - 1) (h3_2 : (3 : ℤ) ^ d ∣ a₂)
    (h5_1 : (5 : ℤ) ^ r ∣ a₁ - 1) (h5_2 : (5 : ℤ) ^ r ∣ a₂ - 1) :
    let hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
    cubicOrderUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM) =
      gl2PosToSL2 (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) (det_dukeShapeGL2_pos ha₁ ha₁₂) •
        (gl2PosToSL2 smithGL2 det_smithGL2_pos • auxLatticeShape235 c d r) := by
  intro hM
  rw [cubicOrderUnitShape_def]
  rw [cartanLatticeShape_of_dukeSublattice ha₁ ha₁₂
    (cubicOrderCartanLattice (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
      (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM))
    (congruenceSublattice235 c d r)
    (fun x hx ↦ let ⟨v, _, hv⟩ := mem_congruenceSublattice235_iff.mp hx
      ⟨v 0, v 1, by ext i; fin_cases i <;> simp [← hv]⟩)
    (cubicOrderCartanLattice_dukeOrder_suborder235 (by omega) (by omega) hr
      ha₁ ha₁₂ hta₁ hta₁₂ h2_1 h2_2 h3_1 h3_2 h5_1 h5_2)]
  rw [planarLatticeShape_congruenceSublattice235 hc hd]

end SuborderEvaluation

/-! ### 2. Positive-unit shape coincidence (Section 5.4) and Errata Item 3 -/

section PositiveUnitsAndErratum3

/-- **Section 5.4 Lemma** (`[\psi(\mathcal{O}_{c,d,r}^\times)] =
[\psi(\mathcal{O}_{c,d,r}^{\times, +})]`, lines 1335–1358): for $(p_1, p_2, p_3) = (2, 3, 5)$,
$c, d, r \ge 1$, and $(a_1, a_2)$ above `dukeThreshold` satisfying the $(2^c, 3^d, 5^r)$
congruences of Proposition 4.3, every unit $\pm b_1^m b_2^n \in \mathcal{O}_{c,d,r}^\times$ has
even $n$ (from $24 \cdot 5^{r-1} \mid 2m - n$), so $b_1^m b_2^n$ is totally positive and the two
unit lattices and shapes coincide. -/
theorem duke_suborder235_pos_unit_shape_eq
    {c d r : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))
    (h2_1 : (2 : ℤ) ^ c ∣ a₁) (h2_2 : (2 : ℤ) ^ c ∣ a₂ - 1)
    (h3_1 : (3 : ℤ) ^ d ∣ a₁ - 1) (h3_2 : (3 : ℤ) ^ d ∣ a₂)
    (h5_1 : (5 : ℤ) ^ r ∣ a₁ - 1) (h5_2 : (5 : ℤ) ^ r ∣ a₂ - 1) :
    let hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
    cubicOrderUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM) =
      cubicOrderPosUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM) := by
  intro hM
  let O := dukeOrder a₁ a₂ ha₁ ha₁₂
  let M := 2 ^ c * 3 ^ d * 5 ^ r
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  have hlat : cubicOrderCartanLattice σ (intAddSmulOrder O M hM) =
      cubicOrderPosCartanLattice σ (intAddSmulOrder O M hM) := by
    apply le_antisymm _ (cubicOrderPosCartanLattice_le σ (intAddSmulOrder O M hM))
    intro v hv
    obtain ⟨m, n, hmn, rfl⟩ := (cubicOrderCartanLattice_dukeOrder_suborder235 hc hd hr
      ha₁ ha₁₂ hta₁ hta₁₂ h2_1 h2_2 h3_1 h3_2 h5_1 h5_2 v).mp hv
    obtain ⟨w, hw, hwe⟩ := mem_congruenceSublattice235_iff.mp hmn
    have hw0 : w 0 = m := Int.cast_injective (α := ℝ) (by simpa using congrFun hwe 0)
    have hw1 : w 1 = n := Int.cast_injective (α := ℝ) (by simpa using congrFun hwe 1)
    have hev : Even n := by simpa [hw1] using even_snd_of_mem_congruenceSublattice235Int hw
    have hmnInt : ![m, n] ∈ congruenceSublattice235Int c d r := by
      rwa [show ![m, n] = w by ext i; fin_cases i <;> simp [hw0, hw1]]
    let u : O.toSubalgebraˣ := dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ m * dukeUnit2 a₁ a₂ ha₁ ha₁₂ ^ n
    have hu_mem : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        (intAddSmulOrder O M hM).toSubalgebra :=
      (dukeOrder_suborder235_units_iff hc hd hr ha₁ ha₁₂ hta₁ hta₁₂
        h2_1 h2_2 h3_1 h3_2 h5_1 h5_2 u).mpr ⟨1, by simp, m, n, by simp [u], hmnInt⟩
    let u₁ := liftUnitToSuborder O hM u hu_mem
    have hpos_O : u ∈ totallyPosOrderUnits σ O := by
      simpa [u, one_mul] using (duke_unit_mem_totallyPosOrderUnits_iff ha₁ ha₁₂ (by simp) m n).mpr
        ⟨rfl, hev⟩
    have hpos_sub : u₁ ∈ totallyPosOrderUnits σ (intAddSmulOrder O M hM) :=
      (mem_totallyPosOrderUnits_iff σ (intAddSmulOrder O M hM)).mpr fun i ↦
        (mem_totallyPosOrderUnits_iff σ O).mp hpos_O i
    have hlog_eq : cubicLogEmbed σ u₁ =
        m • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂) +
          n • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂) := by
      have h1 : cubicLogEmbed σ u₁ = cubicLogEmbed σ u := by
        apply Subtype.ext; ext i; simp [cubicLogEmbed_apply, u₁, liftUnitToSuborder]
      rw [h1]; simp [u, cubicLogEmbed_mul, cubicLogEmbed_zpow]
    exact (mem_cubicOrderPosCartanLattice_iff σ (intAddSmulOrder O M hM)).mpr
      ⟨u₁, hpos_sub, hlog_eq⟩
  rw [cubicOrderUnitShape_def, cubicOrderPosUnitShape_def,
    cartanLatticeShape_def, cartanLatticeShape_def]
  exact planarLatticeShape_congr (congrArg cartanLatticeToPlane hlat)

private lemma dukeRoot_pow_three_sub_one_mem_thirty {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (h1 : (30 : ℤ) ∣ a₁) (h2 : (30 : ℤ) ∣ a₂) :
    let O := dukeOrder a₁ a₂ ha₁ ha₁₂
    ((dukeUnit1 a₁ a₂ ha₁ ha₁₂ ^ (3 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) - 1 ∈
      Ideal.span {((30 : ℤ) : O.toSubalgebra)} := by
  intro O
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  let α := dukeRoot a₁ a₂ ha₁ ha₁₂
  let αO : O.toSubalgebra := ⟨α, dukeRoot_mem_dukeOrder a₁ a₂ ha₁ ha₁₂⟩
  have h12 : (a₁ + a₂ : ℤ) = 30 * (k₁ + k₂) := by linarith
  have ha12 : (a₁ * a₂ : ℤ) = 30 * (30 * k₁ * k₂) := by rw [hk₁, hk₂]; ring
  have hmul := dukeRoot_mul_eq_one a₁ a₂ ha₁ ha₁₂
  refine Ideal.mem_span_singleton.mpr
    ⟨⟨((k₁ + k₂ : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂), O.toSubalgebra.intCast_mem _⟩ * αO ^ 2 -
      ⟨((30 * k₁ * k₂ : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂), O.toSubalgebra.intCast_mem _⟩ * αO,
      Subtype.ext ?_⟩
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
  simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Units.val_pow_eq_pow_val, SubringClass.coe_intCast, dukeUnit1_coe]
  change α ^ 3 - 1 = ((30 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) *
    (((k₁ + k₂ : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * α ^ 2 -
      ((30 * k₁ * k₂ : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * α)
  rw [mul_sub, ← mul_assoc, ← Int.cast_mul, ← h12, ← mul_assoc, ← Int.cast_mul, ← ha12]
  have hα3 : α ^ 3 - 1 = (a₁ + a₂ : ℤ) * α ^ 2 - (a₁ * a₂ : ℤ) * α := by
    push_cast; linear_combination hmul
  exact hα3

/-- **Errata Item 3 (Lemma 5.3, lines 1335–1339, `arXiv:2502.12754`)**: Lemma 5.3 states
$[\psi(\mathcal{O}_{c,d,r}^\times)] = [\psi(\mathcal{O}_{c,d,r}^{\times, +})]$ without
restating the $(2^c, 3^d, 5^r)$ congruence hypotheses from Proposition 4.3. Taking
$(a_1, a_2) = (30 \cdot 2^{150}, 60 \cdot 2^{150})$ (above `dukeThreshold`) and $c = d = r = 1$
($M = 30$), $\mathcal{O}_{1,1,1}^\times = \{\pm b_1^m b_2^n \mid 3 \mid m + n\}$ whereas
$\mathcal{O}_{1,1,1}^{\times, +} = \{b_1^m b_2^n \mid 3 \mid m + n \land 2 \mid n\}$, and their
shapes in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ are distinct. -/
theorem errata_lemma_5_3_requires_congruence_hypothesis :
    ∃ (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂),
      dukeThreshold < (a₁ : ℝ) ∧ dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ) ∧
      cubicOrderUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
          (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ 1 * 3 ^ 1 * 5 ^ 1) (by decide)) ≠
        cubicOrderPosUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
          (intAddSmulOrder (dukeOrder a₁ a₂ ha₁ ha₁₂) (2 ^ 1 * 3 ^ 1 * 5 ^ 1) (by decide)) := by
  let a₁ : ℤ := 30 * 2 ^ 150; let a₂ : ℤ := 60 * 2 ^ 150
  have hta₁ : dukeThreshold < (a₁ : ℝ) := by
    rw [dukeThreshold_def]; dsimp only [a₁]; push_cast
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) 150]
  have hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ) := by
    rw [dukeThreshold_def]; dsimp only [a₁, a₂]; push_cast
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) 150]
  have ha₁ : 3 ≤ a₁ := three_le_of_dukeThreshold_lt hta₁
  have ha₁₂ : a₁ < a₂ := lt_of_dukeThreshold_lt_sub hta₁₂
  refine ⟨a₁, a₂, ha₁, ha₁₂, hta₁, hta₁₂, ?_⟩
  let O := dukeOrder a₁ a₂ ha₁ ha₁₂
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  let O₁ := intAddSmulOrder O (2 ^ 1 * 3 ^ 1 * 5 ^ 1) (by decide)
  have hd1 : (30 : ℤ) ∣ a₁ := ⟨2 ^ 150, by dsimp [a₁]⟩
  have hd2 : (30 : ℤ) ∣ a₂ := ⟨2 * 2 ^ 150, by dsimp [a₂]⟩
  have hb12 : (b₁ : O.toSubalgebra) - (b₂ : O.toSubalgebra) ∈
      Ideal.span {((30 : ℤ) : O.toSubalgebra)} := by
    rcases hd1 with ⟨k, hk⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨⟨(k : DukeField a₁ a₂ ha₁ ha₁₂), O.toSubalgebra.intCast_mem k⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, SubringClass.coe_intCast,
      b₁, b₂, dukeUnit1_coe, dukeUnit2_coe]
    have hcoe : ((30 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * (k : DukeField a₁ a₂ ha₁ ha₁₂) = a₁ := by
      exact_mod_cast hk.symm
    change dukeRoot a₁ a₂ ha₁ ha₁₂ - (dukeRoot a₁ a₂ ha₁ ha₁₂ - a₁) = _
    linear_combination -hcoe
  have h3pow : ∀ n : ℤ,
      (((b₁ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra O 30 ↔ (3 : ℤ) ∣ n := fun n ↦ by
    have hmod3 : (((b₁ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra O 30 ↔
      (((b₁ ^ (n % 3) : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        intAddSmulSubalgebra O 30 := by
      let q := n / 3
      have hdiv : n - n % 3 = 3 * q := by
        have := Int.mul_ediv_add_emod n 3; dsimp [q]; linarith
      have hdiff_sub : ((b₁ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) -
          ((b₁ ^ (n % 3) : O.toSubalgebraˣ) : O.toSubalgebra) ∈
          Ideal.span {((30 : ℤ) : O.toSubalgebra)} := by
        have h3u := unit_zpow_sub_mem_ideal O 30 (u := b₁ ^ (3 : ℤ)) (v := 1)
          (dukeRoot_pow_three_sub_one_mem_thirty ha₁ ha₁₂ hd1 hd2) q
        rw [_root_.one_zpow] at h3u
        have hmul := (Ideal.span {((30 : ℤ) : O.toSubalgebra)}).mul_mem_left
          ((b₁ ^ (n % 3) : O.toSubalgebraˣ) : O.toSubalgebra) h3u
        convert hmul using 1
        apply Subtype.ext
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Units.val_one, mul_sub, mul_one]
        congr 1
        conv_lhs => rw [show n = n % 3 + 3 * q by linarith, _root_.zpow_add, _root_.zpow_mul]
        simp [Subalgebra.coe_mul]
      exact mem_intAddSmulSubalgebra_iff_of_sub_mem_ideal O 30 hdiff_sub
    rw [hmod3, Int.dvd_iff_emod_eq_zero]
    have hrem0 := Int.emod_nonneg n (by decide : (3 : ℤ) ≠ 0)
    have hrem3 := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 3)
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
    · rw [h]
      refine iff_of_true (by simp) rfl
    · rw [h]; refine ⟨fun hm ↦ ?_, fun hd ↦ absurd hd (by decide)⟩
      rw [show O = monogenicOrder (dukeRoot a₁ a₂ ha₁ ha₁₂)
        (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
        from dukeOrder_eq_monogenic ha₁ ha₁₂] at hm
      have hm' : ((0 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) +
          ((1 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * dukeRoot a₁ a₂ ha₁ ha₁₂ +
          ((0 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * dukeRoot a₁ a₂ ha₁ ha₁₂ ^ 2 ∈
            intAddSmulSubalgebra (monogenicOrder (dukeRoot a₁ a₂ ha₁ ha₁₂)
              (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)) 30 := by
        simpa [b₁, dukeUnit1_coe] using hm
      have hdvd := dvd_coeffs_of_cubic_basis_mem_intAddSmul (monic_dukePoly a₁ a₂)
        (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
        (hlind_dukeRoot ha₁ ha₁₂) (aeval_dukeRoot a₁ a₂ ha₁ ha₁₂) (natDegree_dukePoly a₁ a₂) hm'
      omega
    · rw [h]; refine ⟨fun hm ↦ ?_, fun hd ↦ absurd hd (by decide)⟩
      rw [show O = monogenicOrder (dukeRoot a₁ a₂ ha₁ ha₁₂)
        (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
        from dukeOrder_eq_monogenic ha₁ ha₁₂] at hm
      have hm' : ((0 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) +
          ((0 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * dukeRoot a₁ a₂ ha₁ ha₁₂ +
          ((1 : ℤ) : DukeField a₁ a₂ ha₁ ha₁₂) * dukeRoot a₁ a₂ ha₁ ha₁₂ ^ 2 ∈
            intAddSmulSubalgebra (monogenicOrder (dukeRoot a₁ a₂ ha₁ ha₁₂)
              (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)) 30 := by
        convert hm using 1; simp [b₁, dukeUnit1_coe]
      have hdvd := dvd_coeffs_of_cubic_basis_mem_intAddSmul (monic_dukePoly a₁ a₂)
        (isIntegral_dukeRoot a₁ a₂ ha₁ ha₁₂) (adjoin_rat_dukeRoot a₁ a₂ ha₁ ha₁₂)
        (hlind_dukeRoot ha₁ ha₁₂) (aeval_dukeRoot a₁ a₂ ha₁ ha₁₂) (natDegree_dukePoly a₁ a₂) hm'
      omega
  have hO₁_eq : O₁.toSubalgebra = intAddSmulSubalgebra O 30 := by
    rw [show O₁ = intAddSmulOrder O (2 ^ 1 * 3 ^ 1 * 5 ^ 1) (by decide) from rfl,
      intAddSmulOrder_toSubalgebra, show (2 ^ 1 * 3 ^ 1 * 5 ^ 1 : ℕ) = 30 by decide]
  have hmem30 (ε : O.toSubalgebraˣ) (hε : ε ∈ ({1, -1} : Set O.toSubalgebraˣ)) (m n : ℤ) :
      (((ε * b₁ ^ m * b₂ ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
        O₁.toSubalgebra ↔ (3 : ℤ) ∣ m + n := by
    rw [hO₁_eq]
    have hsign : ∀ v : O.toSubalgebraˣ,
        (((ε * v : O.toSubalgebraˣ) : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈
          intAddSmulSubalgebra O 30 ↔
        ((v : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈ intAddSmulSubalgebra O 30 := fun v ↦ by
      rcases hε with rfl | rfl
      · simp
      · simp only [Units.val_neg, neg_mul, one_mul, Subalgebra.coe_neg]
        exact ⟨fun h ↦ by simpa using (intAddSmulSubalgebra O 30).neg_mem h,
          fun h ↦ (intAddSmulSubalgebra O 30).neg_mem h⟩
    rw [mul_assoc, hsign _, zpow_prod_mem_intAddSmul_iff_add O 30 hb12 m n, h3pow]
  let Λfull : Submodule ℤ (Fin 2 → ℝ) :=
    (AddSubgroup.toIntSubmodule
      { carrier := {v : Fin 2 → ℤ | (3 : ℤ) ∣ v 0 + v 1}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv ↦ by
          change (3 : ℤ) ∣ (u 0 + v 0) + (u 1 + v 1)
          rw [show (u 0 + v 0) + (u 1 + v 1) = (u 0 + u 1) + (v 0 + v 1) by ring]
          exact dvd_add hu hv
        neg_mem' := fun {u} hu ↦ by
          change (3 : ℤ) ∣ -u 0 + -u 1
          rw [show -u 0 + -u 1 = -(u 0 + u 1) by ring]; exact hu.neg_right }).map intPlaneCast
  let Λpos : Submodule ℤ (Fin 2 → ℝ) :=
    (AddSubgroup.toIntSubmodule
      { carrier := {v : Fin 2 → ℤ | (3 : ℤ) ∣ v 0 + v 1 ∧ Even (v 1)}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv ↦
          ⟨by change (3 : ℤ) ∣ (u 0 + v 0) + (u 1 + v 1)
              rw [show (u 0 + v 0) + (u 1 + v 1) = (u 0 + u 1) + (v 0 + v 1) by ring]
              exact dvd_add hu.1 hv.1,
           hu.2.add hv.2⟩
        neg_mem' := fun {u} hu ↦
          ⟨by change (3 : ℤ) ∣ -u 0 + -u 1
              rw [show -u 0 + -u 1 = -(u 0 + u 1) by ring]; exact hu.1.neg_right,
           hu.2.neg⟩ }).map intPlaneCast
  have hdisc (Λ : Submodule ℤ (Fin 2 → ℝ))
      (hΛ : ∀ x ∈ Λ, ∃ m n : ℤ, (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) = x) :
      DiscreteTopology Λ := by
    let Z0 : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
    have : DiscreteTopology Z0 := ZSpan.discreteTopology_pi_basisFun
    have hle : ∀ y : Λ, y.1 ∈ Z0 := fun y ↦ by
      rcases hΛ y.1 y.2 with ⟨m, n, hm⟩; rw [← hm]
      exact ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _).mpr fun i ↦ by
        fin_cases i <;> [exact ⟨m, by simp⟩; exact ⟨n, by simp⟩]
    exact DiscreteTopology.of_continuous_injective (f := fun y : Λ ↦ (⟨y.1, hle y⟩ : Z0))
      (continuous_subtype_val.subtype_mk hle)
      (fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : Z0 → Fin 2 → ℝ) hab))
  have hzlat (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ]
      (h0 : (![(6 : ℝ), 0] : Fin 2 → ℝ) ∈ Λ) (h1 : (![0, (6 : ℝ)] : Fin 2 → ℝ) ∈ Λ) :
      IsZLattice ℝ Λ := ⟨by
    rw [eq_top_iff]; intro w _
    have hw : w = (w 0 / 6) • (![(6 : ℝ), 0] : Fin 2 → ℝ) +
        (w 1 / 6) • (![0, (6 : ℝ)] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hw]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1))⟩
  have hΛfull_int : ∀ x ∈ Λfull, ∃ m n : ℤ, (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) = x := by
    rintro x ⟨z, -, rfl⟩; exact ⟨z 0, z 1, by ext i; fin_cases i <;> simp⟩
  have hΛpos_int : ∀ x ∈ Λpos, ∃ m n : ℤ, (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) = x := by
    rintro x ⟨z, -, rfl⟩; exact ⟨z 0, z 1, by ext i; fin_cases i <;> simp⟩
  have : DiscreteTopology Λfull := hdisc Λfull hΛfull_int
  have : DiscreteTopology Λpos := hdisc Λpos hΛpos_int
  have : IsZLattice ℝ Λfull := hzlat Λfull
    ⟨![6, 0], ⟨2, by simp⟩, by ext i; fin_cases i <;> simp⟩
    ⟨![0, 6], ⟨2, by simp⟩, by ext i; fin_cases i <;> simp⟩
  have : IsZLattice ℝ Λpos := hzlat Λpos
    ⟨![6, 0], ⟨⟨2, by simp⟩, Even.zero⟩, by ext i; fin_cases i <;> simp⟩
    ⟨![0, 6], ⟨⟨2, by simp⟩, ⟨3, by norm_num⟩⟩, by ext i; fin_cases i <;> simp⟩
  have hlog_eq {u₁ : O₁.toSubalgebraˣ} {u₂ : O.toSubalgebraˣ}
      (heq : ((u₁ : O₁.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) =
        ((u₂ : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂)) :
      cubicLogEmbed σ u₁ = cubicLogEmbed σ u₂ := by
    apply Subtype.ext; ext i; simp [cubicLogEmbed_apply, heq]
  have hshape_full : cubicOrderUnitShape σ O₁ =
      gl2PosToSL2 (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) (det_dukeShapeGL2_pos ha₁ ha₁₂) •
        planarLatticeShape Λfull := by
    rw [cubicOrderUnitShape_def]
    refine cartanLatticeShape_of_dukeSublattice ha₁ ha₁₂ (cubicOrderCartanLattice σ O₁) Λfull
      hΛfull_int fun v ↦ ?_
    rw [mem_cubicOrderCartanLattice_iff]; constructor
    · rintro ⟨u₁, rfl⟩
      let inc := Subalgebra.inclusion
        (intAddSmulOrder_le O (2 ^ 1 * 3 ^ 1 * 5 ^ 1) (by decide))
      let u : O.toSubalgebraˣ := Units.map inc.toMonoidHom u₁
      have hucoe : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) =
          ((u₁ : O₁.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) := rfl
      obtain ⟨ε, hε, m, n, hu_eq⟩ := exists_duke_unit_repr ha₁ ha₁₂ hta₁ hta₁₂ u
      have hdvd : (3 : ℤ) ∣ m + n := (hmem30 ε hε m n).mp (hu_eq ▸ hucoe ▸ u₁.1.2)
      have hε0 : cubicLogEmbed σ ε = 0 := by rcases hε with rfl | rfl <;> simp
      refine ⟨m, n, ⟨![m, n], hdvd, by ext i; fin_cases i <;> simp⟩, ?_⟩
      rw [hlog_eq hucoe.symm, hu_eq, cubicLogEmbed_mul, cubicLogEmbed_mul, cubicLogEmbed_zpow,
        cubicLogEmbed_zpow, hε0, zero_add]
    · rintro ⟨m, n, hmn, rfl⟩
      obtain ⟨z, hz, hze⟩ := hmn
      have hz0 : z 0 = m := Int.cast_injective (α := ℝ) (by simpa using congrFun hze 0)
      have hz1 : z 1 = n := Int.cast_injective (α := ℝ) (by simpa using congrFun hze 1)
      have hdvd : (3 : ℤ) ∣ m + n := by simpa [hz0, hz1] using hz
      let u : O.toSubalgebraˣ := b₁ ^ m * b₂ ^ n
      have hu_mem : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈ O₁.toSubalgebra := by
        simpa [u] using (hmem30 1 (by simp) m n).mpr hdvd
      let u₁ : O₁.toSubalgebraˣ := liftUnitToSuborder O (by decide) u hu_mem
      refine ⟨u₁, ?_⟩
      rw [hlog_eq (u₂ := u) rfl]
      simp [u, σ, b₁, b₂, cubicLogEmbed_mul, cubicLogEmbed_zpow]
  have hshape_pos : cubicOrderPosUnitShape σ O₁ =
      gl2PosToSL2 (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) (det_dukeShapeGL2_pos ha₁ ha₁₂) •
        planarLatticeShape Λpos := by
    rw [cubicOrderPosUnitShape_def]
    refine cartanLatticeShape_of_dukeSublattice ha₁ ha₁₂
      (cubicOrderPosCartanLattice σ O₁) Λpos hΛpos_int fun v ↦ ?_
    rw [mem_cubicOrderPosCartanLattice_iff]; constructor
    · rintro ⟨u₁, hu₁_pos, rfl⟩
      let inc := Subalgebra.inclusion (intAddSmulOrder_le O (2 ^ 1 * 3 ^ 1 * 5 ^ 1) (by decide))
      let u : O.toSubalgebraˣ := Units.map inc.toMonoidHom u₁
      have hucoe : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) =
          ((u₁ : O₁.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) := rfl
      obtain ⟨ε, hε, m, n, hu_eq⟩ := exists_duke_unit_repr ha₁ ha₁₂ hta₁ hta₁₂ u
      have hu_pos : u ∈ totallyPosOrderUnits σ O :=
        (mem_totallyPosOrderUnits_iff σ O).mpr fun i ↦
          hucoe ▸ (mem_totallyPosOrderUnits_iff σ O₁).mp hu₁_pos i
      have hpos_pair : ε = 1 ∧ Even n :=
        (duke_unit_mem_totallyPosOrderUnits_iff ha₁ ha₁₂ hε m n).mp (hu_eq ▸ hu_pos)
      have hdvd : (3 : ℤ) ∣ m + n := (hmem30 ε hε m n).mp (hu_eq ▸ hucoe ▸ u₁.1.2)
      refine ⟨m, n, ⟨![m, n], ⟨hdvd, hpos_pair.2⟩, by ext i; fin_cases i <;> simp⟩, ?_⟩
      rw [hlog_eq hucoe.symm, hu_eq, hpos_pair.1, one_mul, cubicLogEmbed_mul,
        cubicLogEmbed_zpow, cubicLogEmbed_zpow]
    · rintro ⟨m, n, hmn, rfl⟩
      obtain ⟨z, hz, hze⟩ := hmn
      have hz0 : z 0 = m := Int.cast_injective (α := ℝ) (by simpa using congrFun hze 0)
      have hz1 : z 1 = n := Int.cast_injective (α := ℝ) (by simpa using congrFun hze 1)
      have hdvd : (3 : ℤ) ∣ m + n := by simpa [hz0, hz1] using hz.1
      have hev : Even n := by simpa [hz1] using hz.2
      let u : O.toSubalgebraˣ := b₁ ^ m * b₂ ^ n
      have hu_mem : ((u : O.toSubalgebra) : DukeField a₁ a₂ ha₁ ha₁₂) ∈ O₁.toSubalgebra := by
        simpa [u] using (hmem30 1 (by simp) m n).mpr hdvd
      let u₁ : O₁.toSubalgebraˣ := liftUnitToSuborder O (by decide) u hu_mem
      have hu_pos : u ∈ totallyPosOrderUnits σ O := by
        simpa [u] using (duke_unit_mem_totallyPosOrderUnits_iff ha₁ ha₁₂ (by simp) m n).mpr
          ⟨rfl, hev⟩
      have hu₁_pos : u₁ ∈ totallyPosOrderUnits σ O₁ :=
        (mem_totallyPosOrderUnits_iff σ O₁).mpr fun i ↦
          (mem_totallyPosOrderUnits_iff σ O).mp hu_pos i
      refine ⟨u₁, hu₁_pos, ?_⟩
      rw [hlog_eq (u₂ := u) rfl]
      simp [u, σ, b₁, b₂, cubicLogEmbed_mul, cubicLogEmbed_zpow]
  intro heq
  rw [hshape_full, hshape_pos] at heq
  have hlat_eq : planarLatticeShape Λfull = planarLatticeShape Λpos := smul_left_cancel _ heq
  obtain ⟨s, hs⟩ := Quotient.exists_rep (planarLatticeShape Λpos)
  change QuotientGroup.mk s = planarLatticeShape Λpos at hs
  obtain ⟨c₁, hc₁, hlat₁⟩ := (planarLatticeShape_eq_mk_iff Λfull s).mp (hlat_eq.trans hs.symm)
  obtain ⟨c₂, hc₂, hlat₂⟩ := (planarLatticeShape_eq_mk_iff Λpos s).mp hs.symm
  have hm11 : (![(-1 : ℝ), 1] : Fin 2 → ℝ) ∈ Λfull :=
    ⟨![-1, 1], ⟨0, by simp⟩, by ext i; fin_cases i <;> simp⟩
  have h30 : (![(3 : ℝ), 0] : Fin 2 → ℝ) ∈ Λpos :=
    ⟨![3, 0], ⟨⟨1, by simp⟩, Even.zero⟩, by ext i; fin_cases i <;> simp⟩
  obtain ⟨z₁, hz₁⟩ := (hlat₁ (c₁ • ![-1, 1])).mpr ⟨![-1, 1], hm11, rfl⟩
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := (hlat₂ _).mp ⟨z₁, hz₁⟩
  obtain ⟨z₂, hz₂_mem, rfl⟩ := hw₂
  have hw21 : (c₁ / c₂) = (z₂ 1 : ℝ) := by
    have h0 := congrFun hw₂_eq 1
    simp only [Pi.smul_apply, smul_eq_mul, intPlaneCast_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    field_simp [hc₂.ne']; linarith
  obtain ⟨z₃, hz₃⟩ := (hlat₂ (c₂ • ![3, 0])).mpr ⟨![3, 0], h30, rfl⟩
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := (hlat₁ _).mp ⟨z₃, hz₃⟩
  obtain ⟨z₄, _, rfl⟩ := hw₁
  have hw10 : (c₂ / c₁) * 3 = (z₄ 0 : ℝ) := by
    have h0 := congrFun hw₁_eq 0
    simp only [Pi.smul_apply, smul_eq_mul, intPlaneCast_apply, Matrix.cons_val_zero] at h0
    field_simp [hc₁.ne']; linarith
  have hprodR : ((z₂ 1 * z₄ 0 : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by
    push_cast; rw [← hw21, ← hw10]; field_simp [hc₁.ne', hc₂.ne']
  have hprodZ : z₂ 1 * z₄ 0 = 3 := Int.cast_injective (α := ℝ) hprodR
  rcases hz₂_mem.2 with ⟨k, hk⟩
  have hdvd2 : (2 : ℤ) ∣ 3 := ⟨k * z₄ 0, by rw [← hprodZ, hk]; ring⟩
  norm_num at hdvd2

end PositiveUnitsAndErratum3

end Papers.arxiv_2502_12754
