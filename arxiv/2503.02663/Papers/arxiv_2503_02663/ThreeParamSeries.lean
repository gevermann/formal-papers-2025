module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.MvSeries
public import Papers.arxiv_2503_02663.ThreeParamTrees

/-!
# Trivariate Generating Functions for Three-Parameter Binary Tree Classes (`S(x,y,z)`)

This module formalizes the generating-function theory of Section 6 of
David Serena and William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism --
Generating Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663) under standard Lean
axioms:

1. The trivariate generating function `threeParamSeries` (`S(x,y,z)`, Eq. (54)) and its
   eight parity-octant series `threeParamOctantSeries p q r` (`S_{p,q,r}(x,y,z)`) in
   `MvPowerSeries (Fin 3) ℚ`, vanishing of all coefficients outside the paper's restricted
   summation bounds, and the 8-octant decomposition
   `S(x,y,z) = ∑_{p,q,r ∈ {0,1}} x^p y^q z^r S_{p,q,r}(x^2, y^2, z^2)`.
2. The main trivariate functional equations Eq. (56) (`threeParamSeries_functional_eq`) and
   Eq. (55) (`threeParamSeries_functional_eq_cleared`), together with formal-power-series
   uniqueness (`threeParamSeries_unique`).
3. The row-finite lift `threeParamPolySeries : PowerSeries (MvPolynomial (Fin 2) ℚ)` and the
   specializations at `z = 0` (`threeParamSeriesAtZZero`, recovering Eq. (7)), at `y = 1`
   (`threeParamSeriesAtYOne`, recovering Eq. (53)), and at `(y, z) = (1, 0)`
   (`threeParamSeriesAtYOneZZero`, recovering Eq. (2) and `nonIsoBinaryTreeSeries`),
   together with counterexamples witnessing the un-substituted `y` typos on lines 1294 and 1300
   (see `README.md#formalization-notes`).

## Main declarations

* Trivariate generating functions and 8-octant decomposition:
  `Papers.arxiv_2503_02663.threeParamSeries`,
  `Papers.arxiv_2503_02663.coeff_threeParamSeries_eq_zero_of_out_of_bounds`,
  `Papers.arxiv_2503_02663.threeParamOctantSeries`,
  `Papers.arxiv_2503_02663.coeff_threeParamOctantSeries_eq_zero_of_out_of_bounds`,
  `Papers.arxiv_2503_02663.coeff_threeParamOctantSeries_eq_zero_of_sub_lt`,
  `Papers.arxiv_2503_02663.threeParamSeries_eq_sum_octants`.
* Trivariate functional equations and uniqueness (Eq. (56), Eq. (55)):
  `Papers.arxiv_2503_02663.threeParamSeries_functional_eq`,
  `Papers.arxiv_2503_02663.threeParamSeries_functional_eq_cleared`,
  `Papers.arxiv_2503_02663.threeParamSeries_unique`.
* Row-finite lift, specializations (`z = 0`, `y = 1`, `(y, z) = (1, 0)`), and note witnesses:
  `Papers.arxiv_2503_02663.threeParamPolySeries`,
  `Papers.arxiv_2503_02663.embedMvPolyPowerSeries_threeParamPolySeries`,
  `Papers.arxiv_2503_02663.threeParamPolySeries_functional_eq`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtZZero`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtZZero_functional_eq`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOne`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOne_functional_eq`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOne_unsubstituted_y_ne`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOneZZero`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOneZZero_functional_eq`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.sum_threeParamCount_color_zero`,
  `Papers.arxiv_2503_02663.threeParamSeriesAtYOneZZero_unsubstituted_y_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`),
Section 6 (lines 1255–1302, Eqs. (54)–(56)).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Multivariate Substitution and Multi-Index Helpers -/

section Helpers

private noncomputable def mk2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma mk2_zero (a b : ℕ) : mk2 a b 0 = a := by simp [mk2]

@[simp]
private lemma mk2_one (a b : ℕ) : mk2 a b 1 = b := by simp [mk2]

private lemma eq_mk2 (d : Fin 2 →₀ ℕ) : d = mk2 (d 0) (d 1) := by
  ext i; fin_cases i <;> simp

private noncomputable def mk3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp]
private lemma mk3_zero (a b c : ℕ) : mk3 a b c 0 = a := by simp [mk3]

@[simp]
private lemma mk3_one (a b c : ℕ) : mk3 a b c 1 = b := by simp [mk3]

@[simp]
private lemma mk3_two (a b c : ℕ) : mk3 a b c 2 = c := by simp [mk3]

private lemma eq_mk3 (d : Fin 3 →₀ ℕ) : d = mk3 (d 0) (d 1) (d 2) := by
  ext i; fin_cases i <;> simp

private noncomputable def divTwoFinsupp {σ : Type*} (e : σ →₀ ℕ) : σ →₀ ℕ :=
  e.mapRange (· / 2) (Nat.zero_div 2)

@[simp]
private lemma divTwoFinsupp_apply {σ : Type*} (e : σ →₀ ℕ) (i : σ) :
    divTwoFinsupp e i = e i / 2 := by
  simp [divTwoFinsupp]

private lemma coeff_subst_X_sq {σ : Type*} [Fintype σ]
    (f : MvPowerSeries σ ℚ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e
        (f.subst (fun s : σ ↦ (MvPowerSeries.X s : MvPowerSeries σ ℚ) ^ 2)) =
      if ∀ i, Even (e i) then MvPowerSeries.coeff (divTwoFinsupp e) f else 0 := by
  classical
  have ha : MvPowerSeries.HasSubst
      (fun s : σ ↦ (MvPowerSeries.X s : MvPowerSeries σ ℚ) ^ 2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by simp
  rw [MvPowerSeries.coeff_subst ha]
  have hprod (d : σ →₀ ℕ) :
      (d.prod fun s k ↦ ((MvPowerSeries.X s : MvPowerSeries σ ℚ) ^ 2) ^ k) =
        MvPowerSeries.monomial (2 • d) (1 : ℚ) := by
    induction d using Finsupp.induction with
    | zero =>
      rw [Finsupp.prod_zero_index, smul_zero]
      ext a
      simp [MvPowerSeries.coeff_one]
    | single_add s a d hs ha ih =>
      rw [Finsupp.prod_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (by simp), ih, smul_add]
      have hpow : ((MvPowerSeries.X s : MvPowerSeries σ ℚ) ^ 2) ^ a =
          MvPowerSeries.monomial (2 • Finsupp.single s a) (1 : ℚ) := by
        rw [← pow_mul, MvPowerSeries.X_pow_eq, Finsupp.smul_single, smul_eq_mul]
      rw [hpow, MvPowerSeries.monomial_mul_monomial, one_mul]
  split_ifs with hev
  · rw [finsum_eq_single _ (divTwoFinsupp e)]
    · have h2 : 2 • divTwoFinsupp e = e := by
        ext i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, divTwoFinsupp_apply]
        rcases hev i with ⟨k, hk⟩; omega
      rw [hprod, h2, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro d hd
      rw [hprod, MvPowerSeries.coeff_monomial]
      have hne : e ≠ 2 • d := by
        intro heq; apply hd; ext i
        have hi := Finsupp.ext_iff.mp heq i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, divTwoFinsupp_apply] at hi ⊢
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [hprod, MvPowerSeries.coeff_monomial]
    have hne : e ≠ 2 • d := by
      intro heq; apply hev; intro i
      have hi := Finsupp.ext_iff.mp heq i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact ⟨d i, by omega⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]

private lemma sqSubst3_eq :
    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2,
      MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] =
      fun s : Fin 3 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 3) ℚ) ^ 2 := by
  funext i; fin_cases i <;> rfl

private lemma sqSubst2_eq :
    ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] =
      fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ 2 := by
  funext i; fin_cases i <;> rfl

private lemma coeff_subst_sq2 (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (f.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) =
      if Even (d 0) ∧ Even (d 1) then
        MvPowerSeries.coeff (mk2 (d 0 / 2) (d 1 / 2)) f
      else 0 := by
  rw [sqSubst2_eq, coeff_subst_X_sq]
  have hiff : (∀ i : Fin 2, Even (d i)) ↔ Even (d 0) ∧ Even (d 1) :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  have hdiv : divTwoFinsupp d = mk2 (d 0 / 2) (d 1 / 2) := by
    ext i; fin_cases i <;> simp
  simp only [hiff, hdiv]

private lemma coeff_subst_sq3 (f : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d
        (f.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2]) =
      if Even (d 0) ∧ Even (d 1) ∧ Even (d 2) then
        MvPowerSeries.coeff (mk3 (d 0 / 2) (d 1 / 2) (d 2 / 2)) f
      else 0 := by
  rw [sqSubst3_eq, coeff_subst_X_sq]
  have hiff : (∀ i : Fin 3, Even (d i)) ↔ Even (d 0) ∧ Even (d 1) ∧ Even (d 2) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hdiv : divTwoFinsupp d = mk3 (d 0 / 2) (d 1 / 2) (d 2 / 2) := by
    ext i; fin_cases i <;> simp
  simp only [hiff, hdiv]

private lemma X_pow_mul_two_eq_monomial (a b : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ a * MvPowerSeries.X 1 ^ b =
      MvPowerSeries.monomial (mk2 a b) 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    one_mul]
  rfl

private lemma X_pow_mul_three_eq_monomial (a b c : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ a *
        MvPowerSeries.X 1 ^ b * MvPowerSeries.X 2 ^ c =
      MvPowerSeries.monomial (mk3 a b c) 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
    one_mul, one_mul]
  rfl

private lemma coeff_X_pow_mul_three (a b c : ℕ) (φ : MvPowerSeries (Fin 3) ℚ)
    (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ a *
          MvPowerSeries.X 1 ^ b * MvPowerSeries.X 2 ^ c * φ) =
      if a ≤ d 0 ∧ b ≤ d 1 ∧ c ≤ d 2 then
        MvPowerSeries.coeff (mk3 (d 0 - a) (d 1 - b) (d 2 - c)) φ
      else 0 := by
  rw [X_pow_mul_three_eq_monomial, MvPowerSeries.coeff_monomial_mul]
  have hle : mk3 a b c ≤ d ↔ a ≤ d 0 ∧ b ≤ d 1 ∧ c ≤ d 2 := by
    rw [Finsupp.le_def]
    exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
      fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  have hsub : d - mk3 a b c = mk3 (d 0 - a) (d 1 - b) (d 2 - c) := by
    ext i; fin_cases i <;> simp
  by_cases hc : a ≤ d 0 ∧ b ≤ d 1 ∧ c ≤ d 2
  · simp [hle.mpr hc, hc, hsub]
  · have hnle : ¬ mk3 a b c ≤ d := fun h ↦ hc (hle.mp h)
    simp [hnle, hc]

private lemma coeff_mul_fin3 (f g : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (f * g) =
      ∑ k ∈ Finset.range (d 0 + 1), ∑ v ∈ Finset.range (d 1 + 1),
        ∑ m ∈ Finset.range (d 2 + 1),
          MvPowerSeries.coeff (mk3 k v m) f *
            MvPowerSeries.coeff (mk3 (d 0 - k) (d 1 - v) (d 2 - m)) g := by
  rw [MvPowerSeries.coeff_mul]
  let box : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (d 0 + 1) ×ˢ (Finset.range (d 1 + 1) ×ˢ Finset.range (d 2 + 1))
  have hbox :
      (∑ k ∈ Finset.range (d 0 + 1), ∑ v ∈ Finset.range (d 1 + 1),
        ∑ m ∈ Finset.range (d 2 + 1),
          MvPowerSeries.coeff (mk3 k v m) f *
            MvPowerSeries.coeff (mk3 (d 0 - k) (d 1 - v) (d 2 - m)) g) =
      ∑ t ∈ box,
        MvPowerSeries.coeff (mk3 t.1 t.2.1 t.2.2) f *
          MvPowerSeries.coeff (mk3 (d 0 - t.1) (d 1 - t.2.1) (d 2 - t.2.2)) g := by
    simp only [box, Finset.sum_product]
  rw [hbox]
  symm
  refine Finset.sum_bij
    (fun (t : ℕ × ℕ × ℕ) _ ↦ (mk3 t.1 t.2.1 t.2.2, mk3 (d 0 - t.1) (d 1 - t.2.1) (d 2 - t.2.2)))
    ?_ ?_ ?_ ?_
  · intro ⟨k, v, m⟩ ht
    simp only [box, Finset.mem_product, Finset.mem_range] at ht
    rw [Finset.mem_antidiagonal]
    ext i; fin_cases i <;> simp <;> omega
  · intro ⟨k₁, v₁, m₁⟩ _ ⟨k₂, v₂, m₂⟩ _ heq
    have h1 := (Prod.mk.inj heq).1
    have hk : k₁ = k₂ := by simpa using Finsupp.ext_iff.mp h1 0
    have hv : v₁ = v₂ := by simpa using Finsupp.ext_iff.mp h1 1
    have hm : m₁ = m₂ := by simpa using Finsupp.ext_iff.mp h1 2
    subst hk hv hm; rfl
  · intro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p₁ 0 + p₂ 0 = d 0 := by simpa using Finsupp.ext_iff.mp hp 0
    have h1 : p₁ 1 + p₂ 1 = d 1 := by simpa using Finsupp.ext_iff.mp hp 1
    have h2 : p₁ 2 + p₂ 2 = d 2 := by simpa using Finsupp.ext_iff.mp hp 2
    refine ⟨(p₁ 0, p₁ 1, p₁ 2), ?_, ?_⟩
    · simp only [box, Finset.mem_product, Finset.mem_range]; omega
    · refine Prod.ext (eq_mk3 p₁).symm ?_
      rw [show d 0 - p₁ 0 = p₂ 0 by omega, show d 1 - p₁ 1 = p₂ 1 by omega,
        show d 2 - p₁ 2 = p₂ 2 by omega]
      exact (eq_mk3 p₂).symm
  · intro _ _; rfl

end Helpers

/-! ### `S(x,y,z)`, `S_{p,q,r}(x,y,z)`, Summation Bounds, and 8-Octant Decomposition -/

/-- Trivariate generating function `S(x,y,z) = ∑_{n,ℓ,c} K_{n,ℓ,c} x^n y^ℓ z^c` in
`MvPowerSeries (Fin 3) ℚ` (`x = X 0`, `y = X 1`, `z = X 2`). -/
def threeParamSeries : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦ (threeParamCount (d 0) (d 1) (d 2) : ℚ)

/-- Definitional unfolding of `threeParamSeries`. -/
theorem threeParamSeries_def :
    threeParamSeries = fun d : Fin 3 →₀ ℕ ↦ (threeParamCount (d 0) (d 1) (d 2) : ℚ) := by
  rfl

/-- Coefficient of `x^{d 0} y^{d 1} z^{d 2}` in `threeParamSeries` is `K_{d 0, d 1, d 2}`. -/
@[simp, grind =]
theorem coeff_threeParamSeries (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d threeParamSeries = (threeParamCount (d 0) (d 1) (d 2) : ℚ) := by
  rw [MvPowerSeries.coeff_apply, threeParamSeries_def]

/-- Constant term of `threeParamSeries` is `K_{0,0,0} = 1`. -/
@[simp, grind =]
theorem constantCoeff_threeParamSeries :
    MvPowerSeries.constantCoeff threeParamSeries = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_threeParamSeries]
  simp

/-- Terms excluded by the restricted summation bounds `0 ≤ ℓ ≤ n` and `0 ≤ c ≤ n` in `S(x,y,z)`
vanish identically. -/
theorem coeff_threeParamSeries_eq_zero_of_out_of_bounds {d : Fin 3 →₀ ℕ}
    (h : d 0 < d 1 ∨ d 0 < d 2) :
    MvPowerSeries.coeff d threeParamSeries = 0 := by
  rw [coeff_threeParamSeries, Nat.cast_eq_zero]
  rcases h with h1 | h2
  · cases hd0 : d 0 with
    | zero =>
      rw [threeParamCount_zero]
      have hne : d 1 ≠ 0 := by omega
      simp [hne]
    | succ m =>
      exact threeParamCount_eq_zero_of_out_of_bounds (Or.inl ⟨by omega, by omega⟩)
  · exact threeParamCount_eq_zero_of_out_of_bounds (Or.inr h2)

/-- Parity-octant generating function `S_{p,q,r}(x,y,z)` (`p, q, r ∈ {0, 1}`), whose
`x^n y^ℓ z^c` coefficient is `K_{2n+p, 2ℓ+q, 2c+r}`. -/
def threeParamOctantSeries (p q r : Fin 2) : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦ (threeParamCount (2 * d 0 + p.val) (2 * d 1 + q.val) (2 * d 2 + r.val) : ℚ)

/-- Definitional unfolding of `threeParamOctantSeries`. -/
theorem threeParamOctantSeries_def (p q r : Fin 2) :
    threeParamOctantSeries p q r =
      fun d : Fin 3 →₀ ℕ ↦
        (threeParamCount (2 * d 0 + p.val) (2 * d 1 + q.val) (2 * d 2 + r.val) : ℚ) := by
  rfl

/-- Coefficient of `x^{d 0} y^{d 1} z^{d 2}` in `threeParamOctantSeries p q r`. -/
@[simp, grind =]
theorem coeff_threeParamOctantSeries (p q r : Fin 2) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (threeParamOctantSeries p q r) =
      (threeParamCount (2 * d 0 + p.val) (2 * d 1 + q.val) (2 * d 2 + r.val) : ℚ) := by
  rw [MvPowerSeries.coeff_apply, threeParamOctantSeries_def]

/-- Constant term of `threeParamOctantSeries p q r` is `K_{p, q, r}`. -/
@[simp, grind =]
theorem constantCoeff_threeParamOctantSeries (p q r : Fin 2) :
    MvPowerSeries.constantCoeff (threeParamOctantSeries p q r) =
      (threeParamCount p.val q.val r.val : ℚ) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_threeParamOctantSeries]
  simp

/-- Every term excluded by the restricted summation bounds `n < (1 - p)(q + r - q r)`,
`ℓ > n - (1 - p)q`, or `c > n - (1 - p)r` in `S_{p,q,r}(x,y,z)` vanishes identically. -/
theorem coeff_threeParamOctantSeries_eq_zero_of_out_of_bounds {p q r : Fin 2} {d : Fin 3 →₀ ℕ}
    (h : d 0 < (1 - p.val) * (q.val + r.val - q.val * r.val) ∨
      d 0 < d 1 + (1 - p.val) * q.val ∨ d 0 < d 2 + (1 - p.val) * r.val) :
    MvPowerSeries.coeff d (threeParamOctantSeries p q r) = 0 := by
  rw [coeff_threeParamOctantSeries, Nat.cast_eq_zero]
  have hp := p.isLt; have hq := q.isLt; have hr := r.isLt
  by_cases h0_eq : 2 * d 0 + p.val = 0
  · rw [h0_eq, threeParamCount_zero]
    split_ifs with h0
    · have hd0 : d 0 = 0 := by omega
      have hp0 : p.val = 0 := by omega
      have hq0 : q.val = 0 := by omega
      have hr0 : r.val = 0 := by omega
      rw [hd0, hp0, hq0, hr0] at h; omega
    · rfl
  · refine threeParamCount_eq_zero_of_out_of_bounds ?_
    rcases (by omega : p.val = 0 ∨ p.val = 1) with hp' | hp' <;>
      rcases (by omega : q.val = 0 ∨ q.val = 1) with hq' | hq' <;>
      rcases (by omega : r.val = 0 ∨ r.val = 1) with hr' | hr'
    all_goals
      rw [hp'] at h0_eq
      rw [hp', hq', hr'] at h ⊢
      rcases h with hn | hℓ | hc
      · exfalso; omega
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (by omega)

/-- Truncated-subtraction form of the upper-bound vanishing for `threeParamOctantSeries p q r`. -/
theorem coeff_threeParamOctantSeries_eq_zero_of_sub_lt {p q r : Fin 2} {d : Fin 3 →₀ ℕ}
    (h : d 0 < (1 - p.val) * (q.val + r.val - q.val * r.val) ∨
      d 0 - (1 - p.val) * q.val < d 1 ∨ d 0 - (1 - p.val) * r.val < d 2) :
    MvPowerSeries.coeff d (threeParamOctantSeries p q r) = 0 := by
  refine coeff_threeParamOctantSeries_eq_zero_of_out_of_bounds ?_
  rcases h with hn | hℓ | hc
  · exact Or.inl hn
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- Eight-octant parity decomposition of `S(x,y,z)`:
`S(x,y,z) = ∑_{p,q,r ∈ {0,1}} x^p y^q z^r S_{p,q,r}(x^2, y^2, z^2)`. -/
theorem threeParamSeries_eq_sum_octants :
    threeParamSeries =
      ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
        MvPowerSeries.X 0 ^ p.val * MvPowerSeries.X 1 ^ q.val * MvPowerSeries.X 2 ^ r.val *
          (threeParamOctantSeries p q r).subst
            ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] := by
  ext d
  simp only [map_sum]
  let p₀ : Fin 2 := ⟨d 0 % 2, Nat.mod_lt _ (by omega)⟩
  let q₀ : Fin 2 := ⟨d 1 % 2, Nat.mod_lt _ (by omega)⟩
  let r₀ : Fin 2 := ⟨d 2 % 2, Nat.mod_lt _ (by omega)⟩
  rw [Fintype.sum_eq_single p₀]
  · rw [Fintype.sum_eq_single q₀]
    · rw [Fintype.sum_eq_single r₀]
      · rw [coeff_X_pow_mul_three]
        have hle : p₀.val ≤ d 0 ∧ q₀.val ≤ d 1 ∧ r₀.val ≤ d 2 := by dsimp [p₀, q₀, r₀]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, coeff_subst_sq3]
        simp only [mk3_zero, mk3_one, mk3_two]
        have hev : Even (d 0 - p₀.val) ∧ Even (d 1 - q₀.val) ∧ Even (d 2 - r₀.val) :=
          ⟨⟨d 0 / 2, by dsimp [p₀]; omega⟩, ⟨d 1 / 2, by dsimp [q₀]; omega⟩,
           ⟨d 2 / 2, by dsimp [r₀]; omega⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, coeff_threeParamOctantSeries,
          coeff_threeParamSeries]
        simp only [mk3_zero, mk3_one, mk3_two]
        rw [show 2 * ((d 0 - p₀.val) / 2) + p₀.val = d 0 by dsimp [p₀]; omega,
          show 2 * ((d 1 - q₀.val) / 2) + q₀.val = d 1 by dsimp [q₀]; omega,
          show 2 * ((d 2 - r₀.val) / 2) + r₀.val = d 2 by dsimp [r₀]; omega]
      · intro r hr
        rw [coeff_X_pow_mul_three]
        split_ifs with hle
        · rw [coeff_subst_sq3, ite_eq_right_iff.mpr]
          rintro ⟨_, _, k, hk⟩; exfalso; apply hr; ext
          simp only [mk3_two] at hk; have := r.isLt; dsimp [r₀]; omega
        · rfl
    · intro q hq
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeff_X_pow_mul_three]
      split_ifs with hle
      · rw [coeff_subst_sq3, ite_eq_right_iff.mpr]
        rintro ⟨_, ⟨k, hk⟩, _⟩; exfalso; apply hq; ext
        simp only [mk3_one] at hk; have := q.isLt; dsimp [q₀]; omega
      · rfl
  · intro p hp
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeff_X_pow_mul_three]
    split_ifs with hle
    · rw [coeff_subst_sq3, ite_eq_right_iff.mpr]
      rintro ⟨⟨k, hk⟩, _, _⟩; exfalso; apply hp; ext
      simp only [mk3_zero] at hk; have := p.isLt; dsimp [p₀]; omega
    · rfl

/-! ### Trivariate Functional Equations and Uniqueness -/

section FunctionalEquation

private lemma coeff_linear_term_gen3 (F : MvPowerSeries (Fin 3) ℚ) {n ℓ c : ℕ}
    (p q r : Fin 2) (_hpos : 0 < 2 * n + p.val) :
    MvPowerSeries.coeff (mk3 (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val))
        (((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
          ((2 - MvPowerSeries.X 1) *
            F.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2])) =
      (p.val : ℚ) * (-(1 / 2 : ℚ)) ^ q.val * MvPowerSeries.coeff (mk3 n ℓ c) F := by
  set G : MvPowerSeries (Fin 3) ℚ :=
    F.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2,
      MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2]
  have hexp :
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
          ((2 - MvPowerSeries.X 1) * G) =
        MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 0 * MvPowerSeries.X 2 ^ 0 * G +
        MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 0 * MvPowerSeries.X 2 ^ 1 * G -
        (1 / 2 : ℚ) •
          (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 1 * MvPowerSeries.X 2 ^ 0 * G) -
        (1 / 2 : ℚ) •
          (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 1 * MvPowerSeries.X 2 ^ 1 * G) := by
    ext e
    have hring :
        MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2) * ((2 - MvPowerSeries.X 1) * G) =
          (2 : ℚ) • (MvPowerSeries.X 0 * G) +
          (2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 2 * G) -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * G -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * G := by
      simp only [two_smul]; ring
    rw [smul_mul_assoc, hring]
    simp only [map_add, map_sub, MvPowerSeries.coeff_smul, pow_zero, pow_one, mul_one]; ring
  have hterm (b d : ℕ) (hb : b < 2) (hd : d < 2) :
      MvPowerSeries.coeff (mk3 (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val))
          (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ b * MvPowerSeries.X 2 ^ d * G) =
        if p.val = 1 ∧ q.val = b ∧ r.val = d then MvPowerSeries.coeff (mk3 n ℓ c) F else 0 := by
    have hp := p.isLt; have hq := q.isLt; have hr := r.isLt
    rw [coeff_X_pow_mul_three]
    simp only [mk3_zero, mk3_one, mk3_two]
    split_ifs with hle heq heq
    · rw [coeff_subst_sq3]
      simp only [mk3_zero, mk3_one, mk3_two]
      have hev : Even (2 * n + p.val - 1) ∧ Even (2 * ℓ + q.val - b) ∧ Even (2 * c + r.val - d) :=
        ⟨⟨n, by omega⟩, ⟨ℓ, by omega⟩, ⟨c, by omega⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
        show (2 * n + p.val - 1) / 2 = n by omega,
        show (2 * ℓ + q.val - b) / 2 = ℓ by omega,
        show (2 * c + r.val - d) / 2 = c by omega]
    · rw [coeff_subst_sq3]
      simp only [mk3_zero, mk3_one, mk3_two]
      rw [ite_eq_right_iff.mpr]
      rintro ⟨⟨kn, hkn⟩, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩
      exact absurd ⟨by omega, by omega, by omega⟩ heq
    · exfalso; omega
    · rfl
  rw [hexp, map_sub, map_sub, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul,
    hterm 0 0 (by omega) (by omega), hterm 0 1 (by omega) (by omega),
    hterm 1 0 (by omega) (by omega), hterm 1 1 (by omega) (by omega)]
  have hp := p.isLt; have hq := q.isLt; have hr := r.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1) with hp' | hp' <;>
    rcases (by omega : q.val = 0 ∨ q.val = 1) with hq' | hq' <;>
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr' | hr' <;>
    simp [hp', hq', hr']

private lemma coeff_quad_term_gen3 (F : MvPowerSeries (Fin 3) ℚ) {N L C : ℕ} (hN : 1 ≤ N) :
    MvPowerSeries.coeff (mk3 N L C)
        (((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
          (MvPowerSeries.X 1 * F ^ 2)) =
      (1 / 2 : ℚ) * ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range N,
        ∑ v ∈ Finset.range L, ∑ m ∈ Finset.range (C + 1 - δ),
          MvPowerSeries.coeff (mk3 k v m) F *
            MvPowerSeries.coeff (mk3 (N - 1 - k) (L - 1 - v) (C - δ - m)) F := by
  have hexp :
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
          (MvPowerSeries.X 1 * F ^ 2) =
        (1 / 2 : ℚ) •
          (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 1 * MvPowerSeries.X 2 ^ 0 * F ^ 2 +
            MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 1 * MvPowerSeries.X 2 ^ 1 * F ^ 2) := by
    rw [smul_mul_assoc]; congr 1; simp only [pow_zero, pow_one, mul_one]; ring
  rw [hexp, MvPowerSeries.coeff_smul, map_add, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1; congr 1
  · rw [coeff_X_pow_mul_three]
    cases L with
    | zero => simp [hN]
    | succ L' =>
      have hc : 1 ≤ N ∧ 1 ≤ L' + 1 ∧ 0 ≤ C := ⟨hN, by omega, Nat.zero_le C⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using hc) h]
      simp only [mk3_zero, mk3_one, mk3_two, Nat.add_sub_cancel, Nat.sub_zero, sq, coeff_mul_fin3,
        show N - 1 + 1 = N by omega]
  · rw [coeff_X_pow_mul_three]
    cases L with
    | zero => simp [hN]
    | succ L' =>
      cases C with
      | zero => simp [hN]
      | succ C' =>
        have hc : 1 ≤ N ∧ 1 ≤ L' + 1 ∧ 1 ≤ C' + 1 := ⟨hN, by omega, by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using hc) h]
        simp only [mk3_zero, mk3_one, mk3_two, Nat.add_sub_cancel, sq, coeff_mul_fin3,
          show N - 1 + 1 = N by omega, show C' + 1 + 1 - 1 = C' + 1 by omega]

private lemma coeff_rhs_gen3_zero_x (F : MvPowerSeries (Fin 3) ℚ) {d : Fin 3 →₀ ℕ}
    (hd0 : d 0 = 0) :
    MvPowerSeries.coeff d
        (((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
          ((2 - MvPowerSeries.X 1) *
              F.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] +
            MvPowerSeries.X 1 * F ^ 2) + 1) =
      if d 1 = 0 ∧ d 2 = 0 then 1 else 0 := by
  set A : MvPowerSeries (Fin 3) ℚ :=
    (2 - MvPowerSeries.X 1) *
        F.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2,
          MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] +
      MvPowerSeries.X 1 * F ^ 2
  have hmul :
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) * A =
        (1 / 2 : ℚ) •
          (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 0 * MvPowerSeries.X 2 ^ 0 * A +
            MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 0 * MvPowerSeries.X 2 ^ 1 * A) := by
    rw [smul_mul_assoc]; congr 1; simp only [pow_zero, pow_one, mul_one]; ring
  rw [map_add, hmul, MvPowerSeries.coeff_smul, map_add, coeff_X_pow_mul_three,
    coeff_X_pow_mul_three]
  simp only [hd0, show ¬ (1 ≤ 0) by omega, false_and, ↓reduceIte, add_zero, mul_zero, zero_add,
    MvPowerSeries.coeff_one]
  have hd_zero : d = 0 ↔ d 1 = 0 ∧ d 2 = 0 :=
    ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [hd0, h1, h2]⟩
  simp only [hd_zero]

/-- Main trivariate functional equation:
`S(x,y,z) = (x (1 + z) / 2) * ((2 - y) S(x^2, y^2, z^2) + y S(x,y,z)^2) + 1`. -/
theorem threeParamSeries_functional_eq :
    threeParamSeries =
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
        ((2 - MvPowerSeries.X 1) *
            threeParamSeries.subst
              ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] +
          MvPowerSeries.X 1 * threeParamSeries ^ 2) + 1 := by
  ext d
  by_cases hd0 : d 0 = 0
  · rw [coeff_rhs_gen3_zero_x threeParamSeries hd0, coeff_threeParamSeries, hd0,
      threeParamCount_zero]
    split_ifs <;> simp
  · let n := d 0 / 2; let ℓ := d 1 / 2; let c := d 2 / 2
    let p : Fin 2 := ⟨d 0 % 2, Nat.mod_lt _ (by omega)⟩
    let q : Fin 2 := ⟨d 1 % 2, Nat.mod_lt _ (by omega)⟩
    let r : Fin 2 := ⟨d 2 % 2, Nat.mod_lt _ (by omega)⟩
    have hd_eq : d = mk3 (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val) := by
      ext i; fin_cases i <;> dsimp [n, ℓ, c, p, q, r] <;> simp <;> omega
    have hpos' : 0 < 2 * n + p.val := by dsimp [n, p]; omega
    have hd_ne : mk3 (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val) ≠ 0 := by
      intro h; have h0 := Finsupp.ext_iff.mp h 0; simp at h0; omega
    rw [hd_eq, map_add, mul_add, map_add, MvPowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne, add_zero,
      coeff_linear_term_gen3 threeParamSeries p q r hpos',
      coeff_quad_term_gen3 threeParamSeries (by omega)]
    simp only [coeff_threeParamSeries, mk3_zero, mk3_one, mk3_two]
    exact rat_threeParamCount_rec p q r hpos'

/-- Cleared-denominator trivariate functional equation:
`x (y - 2) (1 + z) S(x^2, y^2, z^2) = 2 (1 - S(x,y,z)) + x y (1 + z) S(x,y,z)^2`. -/
theorem threeParamSeries_functional_eq_cleared :
    MvPowerSeries.X 0 * (MvPowerSeries.X 1 - 2) * (1 + MvPowerSeries.X 2) *
        threeParamSeries.subst
          ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] =
      2 * (1 - threeParamSeries) +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * (1 + MvPowerSeries.X 2) *
          threeParamSeries ^ 2 := by
  have h := congrArg (fun f : MvPowerSeries (Fin 3) ℚ ↦ (2 : ℚ) • f)
    threeParamSeries_functional_eq
  rw [smul_add, smul_mul_assoc, smul_smul] at h
  norm_num at h
  have htwo (f : MvPowerSeries (Fin 3) ℚ) : (2 : ℚ) • f = 2 * f := by rw [two_smul, two_mul]
  simp only [htwo, mul_one] at h
  linear_combination h

/-- Uniqueness of solutions in `MvPowerSeries (Fin 3) ℚ` to the trivariate functional equation:
any formal power series `F` satisfying the equation equals `threeParamSeries`. -/
theorem threeParamSeries_unique {F : MvPowerSeries (Fin 3) ℚ}
    (hF : F =
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
        ((2 - MvPowerSeries.X 1) *
            F.subst
              ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] +
          MvPowerSeries.X 1 * F ^ 2) + 1) :
    F = threeParamSeries := by
  suffices hall : ∀ N : ℕ, ∀ d : Fin 3 →₀ ℕ, d 0 = N →
      MvPowerSeries.coeff d F = MvPowerSeries.coeff d threeParamSeries by
    ext d; exact hall (d 0) d rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d hdN
    by_cases hN0 : N = 0
    · have hd0 : d 0 = 0 := by omega
      have h1 := congrArg (MvPowerSeries.coeff d) hF
      have h2 := congrArg (MvPowerSeries.coeff d) threeParamSeries_functional_eq
      rw [coeff_rhs_gen3_zero_x F hd0] at h1
      rw [coeff_rhs_gen3_zero_x threeParamSeries hd0] at h2
      exact h1.trans h2.symm
    · let n := N / 2; let ℓ := d 1 / 2; let c := d 2 / 2
      let p : Fin 2 := ⟨N % 2, Nat.mod_lt _ (by omega)⟩
      let q : Fin 2 := ⟨d 1 % 2, Nat.mod_lt _ (by omega)⟩
      let r : Fin 2 := ⟨d 2 % 2, Nat.mod_lt _ (by omega)⟩
      have hd_eq : d = mk3 (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val) := by
        ext i; fin_cases i <;> dsimp [n, ℓ, c, p, q, r] <;> simp <;> omega
      have hpos' : 0 < 2 * n + p.val := by dsimp [n, p]; omega
      have hd_ne : mk3 (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val) ≠ 0 := by
        intro h; have h0 := Finsupp.ext_iff.mp h 0; simp at h0; omega
      have h1 := congrArg (MvPowerSeries.coeff d) hF
      have h2 := congrArg (MvPowerSeries.coeff d) threeParamSeries_functional_eq
      rw [hd_eq, map_add, mul_add, map_add, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne, add_zero,
        coeff_linear_term_gen3 F p q r hpos', coeff_quad_term_gen3 F (by omega)] at h1
      rw [hd_eq, map_add, mul_add, map_add, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne, add_zero,
        coeff_linear_term_gen3 threeParamSeries p q r hpos',
        coeff_quad_term_gen3 threeParamSeries (by omega)] at h2
      rw [hd_eq, h1, h2]
      congr 1
      · rw [ih n (by dsimp [n]; omega) (mk3 n ℓ c) (by simp)]
      · congr 1
        refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun k hk ↦
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hk' : k < 2 * n + p.val := Finset.mem_range.mp hk
        have hkN : 2 * n + p.val = N := by dsimp [n, p]; omega
        rw [ih k (by omega) (mk3 k v m) (by simp),
          ih (2 * n + p.val - 1 - k) (by omega)
            (mk3 (2 * n + p.val - 1 - k) (2 * ℓ + q.val - 1 - v) (2 * c + r.val - δ - m))
            (by simp)]

end FunctionalEquation

/-! ### Row-Finite Polynomial Lift and Specializations (`z = 0`, `y = 1`, `(y, z) = (1, 0)`) -/

/-- Row-finite presentation of `S(x,y,z)` in `PowerSeries (MvPolynomial (Fin 2) ℚ)` (`ℚ[y,z]⟦x⟧`),
whose `n`-th coefficient is `∑_{ℓ=0}^n ∑_{c=0}^n K_{n,ℓ,c} y^ℓ z^c`. -/
noncomputable def threeParamPolySeries : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  PowerSeries.mk fun n ↦
    ∑ ℓ ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 ℓ + Finsupp.single 1 c)
        (threeParamCount n ℓ c : ℚ)

/-- Definitional unfolding of `threeParamPolySeries`. -/
theorem threeParamPolySeries_def :
    threeParamPolySeries =
      PowerSeries.mk fun n ↦
        ∑ ℓ ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          MvPolynomial.monomial (Finsupp.single 0 ℓ + Finsupp.single 1 c)
            (threeParamCount n ℓ c : ℚ) := by
  rfl

/-- Coefficient of `x^n` in `threeParamPolySeries`. -/
@[simp, grind =]
theorem coeff_threeParamPolySeries (n : ℕ) :
    PowerSeries.coeff n threeParamPolySeries =
      ∑ ℓ ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        MvPolynomial.monomial (Finsupp.single 0 ℓ + Finsupp.single 1 c)
          (threeParamCount n ℓ c : ℚ) := by
  rw [threeParamPolySeries_def, PowerSeries.coeff_mk]

/-- Constant term of `threeParamPolySeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_threeParamPolySeries :
    PowerSeries.constantCoeff threeParamPolySeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_threeParamPolySeries]
  simp

/-- Embedding `threeParamPolySeries` into `MvPowerSeries (Fin 3) ℚ` recovers
`threeParamSeries`. -/
theorem embedMvPolyPowerSeries_threeParamPolySeries :
    embedMvPolyPowerSeries threeParamPolySeries = threeParamSeries := by
  ext d
  rw [coeff_embedMvPolyPowerSeries, coeff_threeParamPolySeries, MvPolynomial.coeff_sum]
  have hsingle_eq (ℓ c : ℕ) :
      Finsupp.single (0 : Fin 2) ℓ + Finsupp.single 1 c =
          Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2) ↔
        ℓ = d 1 ∧ c = d 2 :=
    ⟨fun h ↦ ⟨by simpa using Finsupp.ext_iff.mp h 0, by simpa using Finsupp.ext_iff.mp h 1⟩,
     fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  by_cases hb : d 1 ≤ d 0 ∧ d 2 ≤ d 0
  · rw [Finset.sum_eq_single (d 1)]
    · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (d 2)]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          coeff_threeParamSeries]
      · intro c _ hc
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
        intro heq; exact absurd ((hsingle_eq (d 1) c).mp heq).2 hc
      · intro hd2; exact absurd (Finset.mem_range.mpr (by omega)) hd2
    · intro ℓ _ hℓ
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
      intro heq; exact absurd ((hsingle_eq ℓ c).mp heq).1 hℓ
    · intro hd1; exact absurd (Finset.mem_range.mpr (by omega)) hd1
  · have hout : d 0 < d 1 ∨ d 0 < d 2 := by omega
    rw [coeff_threeParamSeries_eq_zero_of_out_of_bounds hout]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hℓ' : ℓ ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hc' : c ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
    intro heq
    rcases (hsingle_eq ℓ c).mp heq with ⟨rfl, rfl⟩
    exact absurd ⟨hℓ', hc'⟩ hb

section PolyLiftHelpers

private noncomputable def sqMvPolyFin2 :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
  (MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]).toRingHom

private lemma coeff_sqMvPolyFin2 (p : MvPolynomial (Fin 2) ℚ) (e : Fin 2 →₀ ℕ) :
    (sqMvPolyFin2 p).coeff e =
      if Even (e 0) ∧ Even (e 1) then p.coeff (mk2 (e 0 / 2) (e 1 / 2)) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have haev :
        sqMvPolyFin2 (MvPolynomial.monomial u a) =
          MvPolynomial.monomial (mk2 (2 * u 0) (2 * u 1)) a := by
      change MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]
          (MvPolynomial.monomial u a) = _
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      rw [← pow_mul, ← pow_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.smul_monomial, smul_eq_mul,
        mul_one]
      rfl
    have hiff :
        mk2 (2 * u 0) (2 * u 1) = e ↔
          (Even (e 0) ∧ Even (e 1)) ∧ u = mk2 (e 0 / 2) (e 1 / 2) := by
      constructor
      · intro h
        have h0 : 2 * u 0 = e 0 := by simpa using Finsupp.ext_iff.mp h 0
        have h1 : 2 * u 1 = e 1 := by simpa using Finsupp.ext_iff.mp h 1
        refine ⟨⟨⟨u 0, by omega⟩, ⟨u 1, by omega⟩⟩, ?_⟩
        ext i; fin_cases i <;> simp <;> omega
      · rintro ⟨⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩, hu⟩
        have hu0 : u 0 = e 0 / 2 := by simpa using Finsupp.ext_iff.mp hu 0
        have hu1 : u 1 = e 1 / 2 := by simpa using Finsupp.ext_iff.mp hu 1
        ext i; fin_cases i <;> simp <;> omega
    rw [haev, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hev : Even (e 0) ∧ Even (e 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      by_cases hu : u = mk2 (e 0 / 2) (e 1 / 2)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ⟨hev, hu⟩) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).2 hu,
          ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).1 hev,
        ite_eq_right_iff.mpr fun h ↦ absurd h hev]
  | add p q ihp ihq =>
    have hadd (x y : MvPolynomial (Fin 2) ℚ) (f : Fin 2 →₀ ℕ) :
        (x + y).coeff f = x.coeff f + y.coeff f := by
      simp
    rw [map_add, hadd, ihp, ihq]
    split_ifs with hev
    · rw [hadd]
    · ring

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℚ k) f s

private lemma embedMvPolyPowerSeries_X :
    embedMvPolyPowerSeries PowerSeries.X = MvPowerSeries.X 0 := by
  ext d
  rw [coeff_embedMvPolyPowerSeries, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single 0 1
  · subst hd; simp
  · by_cases hd0 : d 0 = 1
    · simp only [hd0, hd, ↓reduceIte, MvPolynomial.coeff_one]
      refine ite_eq_right_iff.mpr fun h0 ↦ absurd ?_ hd
      have h1 : d 1 = 0 := by have := Finsupp.ext_iff.mp h0 0; simp at this; omega
      have h2 : d 2 = 0 := by have := Finsupp.ext_iff.mp h0 1; simp at this; omega
      ext i; fin_cases i <;> simp [hd0, h1, h2]
    · simp [hd0, hd]

private lemma embedMvPolyPowerSeries_C_X0 :
    embedMvPolyPowerSeries (PowerSeries.C (MvPolynomial.X 0)) = MvPowerSeries.X 1 := by
  ext d
  rw [coeff_embedMvPolyPowerSeries, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single 1 1
  · subst hd; simp
  · by_cases hd0 : d 0 = 0
    · simp only [hd0, hd, ↓reduceIte, MvPolynomial.coeff_X]
      refine ite_eq_right_iff.mpr fun h0 ↦ absurd ?_ hd
      have h1 : d 1 = 1 := by have := Finsupp.ext_iff.mp h0 0; simp at this; omega
      have h2 : d 2 = 0 := by have := Finsupp.ext_iff.mp h0 1; simp at this; omega
      ext i; fin_cases i <;> simp [hd0, h1, h2]
    · simp [hd0, hd]

private lemma embedMvPolyPowerSeries_C_X1 :
    embedMvPolyPowerSeries (PowerSeries.C (MvPolynomial.X 1)) = MvPowerSeries.X 2 := by
  ext d
  rw [coeff_embedMvPolyPowerSeries, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single 2 1
  · subst hd; simp
  · by_cases hd0 : d 0 = 0
    · simp only [hd0, hd, ↓reduceIte, MvPolynomial.coeff_X]
      refine ite_eq_right_iff.mpr fun h0 ↦ absurd ?_ hd
      have h1 : d 1 = 0 := by have := Finsupp.ext_iff.mp h0 0; simp at this; omega
      have h2 : d 2 = 1 := by have := Finsupp.ext_iff.mp h0 1; simp at this; omega
      ext i; fin_cases i <;> simp [hd0, h1, h2]
    · simp [hd0, hd]

private lemma embedMvPolyPowerSeries_C_C (r : ℚ) :
    embedMvPolyPowerSeries (PowerSeries.C (MvPolynomial.C r)) = MvPowerSeries.C r := by
  ext d
  rw [coeff_embedMvPolyPowerSeries, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · by_cases hd0 : d 0 = 0
    · simp only [hd0, hd, ↓reduceIte, MvPolynomial.coeff_C]
      refine ite_eq_right_iff.mpr fun h0 ↦ absurd ?_ hd
      have h1 : d 1 = 0 := by have := Finsupp.ext_iff.mp h0 0; simp at this; omega
      have h2 : d 2 = 0 := by have := Finsupp.ext_iff.mp h0 1; simp at this; omega
      ext i; fin_cases i <;> simp [hd0, h1, h2]
    · simp [hd0, hd]

private lemma embedMvPolyPowerSeries_map_sq_subst
    (F : PowerSeries (MvPolynomial (Fin 2) ℚ)) :
    embedMvPolyPowerSeries ((PowerSeries.map sqMvPolyFin2 F).subst (PowerSeries.X ^ 2)) =
      (embedMvPolyPowerSeries F).subst
        ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] := by
  ext d
  rw [coeff_embedMvPolyPowerSeries, PowerSeries.coeff_subst_X_pow (by norm_num), coeff_subst_sq3]
  change (if 2 ∣ d 0 then
      algebraMap _ _ (PowerSeries.coeff (d 0 / 2) (PowerSeries.map sqMvPolyFin2 F))
    else (0 : MvPolynomial (Fin 2) ℚ)).coeff (mk2 (d 1) (d 2)) = _
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with hd0 hev hev
  · rw [PowerSeries.coeff_map, coeff_sqMvPolyFin2]
    simp only [mk2_zero, mk2_one]
    have hev12 : Even (d 1) ∧ Even (d 2) := ⟨hev.2.1, hev.2.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev12 h, coeff_embedMvPolyPowerSeries]
    simp only [mk3_zero, mk3_one, mk3_two]
    rfl
  · rw [PowerSeries.coeff_map, coeff_sqMvPolyFin2]
    simp only [mk2_zero, mk2_one]
    have hnot12 : ¬ (Even (d 1) ∧ Even (d 2)) :=
      fun h12 ↦ hev ⟨even_iff_two_dvd.mpr hd0, h12⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot12]
  · exact absurd (even_iff_two_dvd.mp hev.1) hd0
  · simp

private lemma map_subst_X_sq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : PowerSeries R) :
    PowerSeries.map φ (G.subst (PowerSeries.X ^ 2)) =
      (PowerSeries.map φ G).subst (PowerSeries.X ^ 2) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_X_pow (by norm_num),
    PowerSeries.coeff_subst_X_pow (by norm_num)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · rw [PowerSeries.coeff_map]
  · exact map_zero φ

private noncomputable def sqPoly : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)).toRingHom

private lemma coeff_sqPoly (p : Polynomial ℚ) (k : ℕ) :
    (sqPoly p).coeff k = if Even k then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
    split_ifs <;> ring
  | monomial m a =>
    have haev : sqPoly (Polynomial.monomial m a) = Polynomial.monomial (2 * m) a := by
      change Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) (Polynomial.monomial m a) = _
      rw [Polynomial.aeval_monomial, ← pow_mul]
      simp [Polynomial.C_mul_X_pow_eq_monomial]
    have hiff : 2 * m = k ↔ Even k ∧ m = k / 2 :=
      ⟨fun h ↦ ⟨⟨m, by omega⟩, by omega⟩, fun ⟨⟨u, hu⟩, hm⟩ ↦ by omega⟩
    rw [haev, Polynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases hev : Even k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      by_cases hm : m = k / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ⟨hev, hm⟩) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).2 hm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).1 hev,
        ite_eq_right_iff.mpr fun h ↦ absurd h hev]

private lemma embedPolyPowerSeries_map_sqPoly_subst (G : PowerSeries (Polynomial ℚ)) :
    embedPolyPowerSeries ((PowerSeries.map sqPoly G).subst (PowerSeries.X ^ 2)) =
      (embedPolyPowerSeries G).subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  ext d
  rw [coeff_embedPolyPowerSeries, PowerSeries.coeff_subst_X_pow (by norm_num), coeff_subst_sq2]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with hd0 hev hev
  · rw [PowerSeries.coeff_map, coeff_sqPoly, ite_eq_left_iff.mpr fun h ↦ absurd hev.2 h,
      coeff_embedPolyPowerSeries, mk2_zero, mk2_one]
  · rw [PowerSeries.coeff_map, coeff_sqPoly]
    have hnot1 : ¬ Even (d 1) := fun h1 ↦ hev ⟨even_iff_two_dvd.mpr hd0, h1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
  · exact absurd (even_iff_two_dvd.mp hev.1) hd0
  · simp

private lemma coeff_subst_z_zero (f : MvPowerSeries (Fin 3) ℚ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0]) =
      MvPowerSeries.coeff (mk3 (d 0) (d 1) 0) f := by
  let az : Fin 3 → MvPowerSeries (Fin 2) ℚ := ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0]
  have ha : MvPowerSeries.HasSubst az :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [az]
  have haz0 : az 0 = MvPowerSeries.X 0 := rfl
  have haz1 : az 1 = MvPowerSeries.X 1 := rfl
  have haz2 : az 2 = 0 := rfl
  change MvPowerSeries.coeff d (f.subst az) = _
  rw [MvPowerSeries.coeff_subst ha, finsum_eq_single _ (mk3 (d 0) (d 1) 0)]
  · rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, haz0, haz1, haz2]
    simp only [mk3_zero, mk3_one, mk3_two, pow_zero, mul_one]
    rw [X_pow_mul_two_eq_monomial, ← eq_mk2 d, MvPowerSeries.coeff_monomial_same, smul_eq_mul,
      mul_one]
  · intro e he
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, haz0, haz1, haz2]
    by_cases he2 : e 2 = 0
    · rw [he2, pow_zero, mul_one, X_pow_mul_two_eq_monomial, MvPowerSeries.coeff_monomial]
      have hne : d ≠ mk2 (e 0) (e 1) := fun hde ↦ he (by ext i; fin_cases i <;> simp [hde, he2])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
    · rw [zero_pow he2, mul_zero, map_zero, smul_zero]

private lemma coeff_subst_xz (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst ![MvPowerSeries.X 0, MvPowerSeries.X 2]) =
      if d 1 = 0 then MvPowerSeries.coeff (mk2 (d 0) (d 2)) f else 0 := by
  have ha :
      MvPowerSeries.HasSubst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ), MvPowerSeries.X 2] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp
  have hprod (e : Fin 2 →₀ ℕ) :
      (e.prod fun i k ↦
        (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ), MvPowerSeries.X 2] i) ^ k) =
        MvPowerSeries.monomial (mk3 (e 0) 0 (e 1)) 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa using X_pow_mul_three_eq_monomial (e 0) 0 (e 1)
  rw [MvPowerSeries.coeff_subst ha]
  split_ifs with hd1
  · rw [finsum_eq_single _ (mk2 (d 0) (d 2))]
    · rw [hprod]
      simp only [mk2_zero, mk2_one]
      have hd_eq : mk3 (d 0) 0 (d 2) = d := by ext i; fin_cases i <;> simp [hd1]
      rw [hd_eq, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro e he
      rw [hprod, MvPowerSeries.coeff_monomial]
      have hne : d ≠ mk3 (e 0) 0 (e 1) := fun hde ↦ he (by ext i; fin_cases i <;> simp [hde])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    rw [hprod, MvPowerSeries.coeff_monomial]
    have hne : d ≠ mk3 (e 0) 0 (e 1) :=
      fun hde ↦ hd1 (by simpa using Finsupp.ext_iff.mp hde 1)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]

end PolyLiftHelpers

/-- Functional equation for the row-finite lift `threeParamPolySeries` in
`PowerSeries (MvPolynomial (Fin 2) ℚ)` (`ℚ[y,z]⟦x⟧`). -/
theorem threeParamPolySeries_functional_eq :
    threeParamPolySeries =
      PowerSeries.C (MvPolynomial.C (1 / 2 : ℚ)) * PowerSeries.X *
        (1 + PowerSeries.C (MvPolynomial.X 1)) *
        ((2 - PowerSeries.C (MvPolynomial.X 0)) *
            (PowerSeries.map
              (MvPolynomial.aeval
                ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, MvPolynomial.X 1 ^ 2]).toRingHom
              threeParamPolySeries).subst (PowerSeries.X ^ 2) +
          PowerSeries.C (MvPolynomial.X 0) * threeParamPolySeries ^ 2) + 1 := by
  apply embedMvPolyPowerSeries_injective
  have hsq :
      embedMvPolyPowerSeries
        ((PowerSeries.map
            (MvPolynomial.aeval
              ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, MvPolynomial.X 1 ^ 2]).toRingHom
            threeParamPolySeries).subst (PowerSeries.X ^ 2)) =
        threeParamSeries.subst
          ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2] := by
    rw [← embedMvPolyPowerSeries_threeParamPolySeries]
    exact embedMvPolyPowerSeries_map_sq_subst threeParamPolySeries
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    embedMvPolyPowerSeries_threeParamPolySeries, embedMvPolyPowerSeries_X,
    embedMvPolyPowerSeries_C_X0, embedMvPolyPowerSeries_C_X1, embedMvPolyPowerSeries_C_C, hsq]
  have hC :
      (MvPowerSeries.C (1 / 2 : ℚ) : MvPowerSeries (Fin 3) ℚ) * MvPowerSeries.X 0 *
          (1 + MvPowerSeries.X 2) =
        (1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2)) := by
    ext d; rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_smul]
  rw [hC]
  exact threeParamSeries_functional_eq

/-! #### Specialization at `z = 0`: `S(x, y, 0)` -/

/-- Specialization `S(x, y, 0)` of `threeParamSeries` at `z = 0` in `MvPowerSeries (Fin 2) ℚ`
(`x = X 0`, `y = X 1`). -/
noncomputable def threeParamSeriesAtZZero : MvPowerSeries (Fin 2) ℚ :=
  threeParamSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0]

/-- Definitional unfolding of `threeParamSeriesAtZZero`. -/
theorem threeParamSeriesAtZZero_def :
    threeParamSeriesAtZZero =
      threeParamSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0] := by
  rfl

/-- Coefficient of `x^{d 0} y^{d 1}` in `threeParamSeriesAtZZero` is `K_{d 0, d 1, 0}`. -/
@[simp, grind =]
theorem coeff_threeParamSeriesAtZZero (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d threeParamSeriesAtZZero = (threeParamCount (d 0) (d 1) 0 : ℚ) := by
  rw [threeParamSeriesAtZZero_def, coeff_subst_z_zero, coeff_threeParamSeries]
  simp

/-- Constant term of `threeParamSeriesAtZZero` is `1`. -/
@[simp, grind =]
theorem constantCoeff_threeParamSeriesAtZZero :
    MvPowerSeries.constantCoeff threeParamSeriesAtZZero = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_threeParamSeriesAtZZero]
  simp

/-- Evaluating `threeParamPolySeries` at `z = 0` via `embedPolyPowerSeries` agrees with
`threeParamSeriesAtZZero`. -/
theorem embedPolyPowerSeries_threeParamPolySeries_at_z_zero :
    embedPolyPowerSeries
        (PowerSeries.map (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)]).toRingHom
          threeParamPolySeries) =
      threeParamSeriesAtZZero := by
  ext d
  rw [coeff_embedPolyPowerSeries, PowerSeries.coeff_map, coeff_threeParamPolySeries,
    coeff_threeParamSeriesAtZZero]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, poly_coeff_sum]
  have hmon (ℓ c : ℕ) :
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)]
          (MvPolynomial.monomial (Finsupp.single 0 ℓ + Finsupp.single 1 c)
            (threeParamCount (d 0) ℓ c : ℚ))).coeff (d 1) =
        if ℓ = d 1 ∧ c = 0 then (threeParamCount (d 0) (d 1) 0 : ℚ) else 0 := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply,
      Finsupp.single_eq_same]
    rw [show (Finsupp.single (0 : Fin 2) ℓ) 1 = 0 by simp,
      show (Finsupp.single (1 : Fin 2) c) 0 = 0 by simp, Nat.add_zero, Nat.zero_add]
    by_cases hc : c = 0
    · subst hc
      rw [pow_zero, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hℓ : ℓ = d 1
      · subst hℓ; simp
      · simp [hℓ, Ne.symm hℓ]
    · simp [zero_pow hc, hc]
  by_cases hle : d 1 ≤ d 0
  · rw [Finset.sum_eq_single (d 1)]
    · rw [Finset.sum_eq_single 0]
      · rw [hmon]; simp
      · intro c _ hc; rw [hmon]; simp [hc]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro ℓ _ hℓ
      exact Finset.sum_eq_zero fun c _ ↦ by rw [hmon]; simp [hℓ]
    · intro hd1; exact absurd (Finset.mem_range.mpr (by omega)) hd1
  · have hzero : threeParamCount (d 0) (d 1) 0 = 0 := by
      cases hd0 : d 0 with
      | zero => rw [threeParamCount_zero]; simp [show d 1 ≠ 0 by omega]
      | succ m => exact threeParamCount_eq_zero_of_out_of_bounds (Or.inl ⟨by omega, by omega⟩)
    rw [hzero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hℓ_ne : ℓ ≠ d 1 := by have := Finset.mem_range.mp hℓ; omega
    rw [hmon]; simp [hℓ_ne]

/-- Specialization of the trivariate functional equation at `z = 0`:
`S(x, y, 0) = (x / 2) * ((2 - y) S(x^2, y^2, 0) + y S(x, y, 0)^2) + 1`. -/
theorem threeParamSeriesAtZZero_functional_eq :
    threeParamSeriesAtZZero =
      ((1 / 2 : ℚ) • MvPowerSeries.X 0) *
        ((2 - MvPowerSeries.X 1) *
            threeParamSeriesAtZZero.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
          MvPowerSeries.X 1 * threeParamSeriesAtZZero ^ 2) + 1 := by
  let az : Fin 3 → MvPowerSeries (Fin 2) ℚ := ![MvPowerSeries.X 0, MvPowerSeries.X 1, 0]
  have haz : MvPowerSeries.HasSubst az :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [az]
  have h := congrArg (MvPowerSeries.substAlgHom haz) threeParamSeries_functional_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_smul,
    MvPowerSeries.substAlgHom_apply] at h
  have hsq :
      (threeParamSeries.subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2,
            MvPowerSeries.X 1 ^ 2, MvPowerSeries.X 2 ^ 2]).subst az =
        threeParamSeriesAtZZero.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
    ext d
    rw [coeff_subst_z_zero, coeff_subst_sq3, coeff_subst_sq2, coeff_threeParamSeries,
      coeff_threeParamSeriesAtZZero]
    simp
  have hx0 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ).subst az = MvPowerSeries.X 0 :=
    MvPowerSeries.subst_X haz 0
  have hx1 : (MvPowerSeries.X 1 : MvPowerSeries (Fin 3) ℚ).subst az = MvPowerSeries.X 1 :=
    MvPowerSeries.subst_X haz 1
  have hx2 : (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) ℚ).subst az = 0 :=
    MvPowerSeries.subst_X haz 2
  rw [hsq, hx0, hx1, hx2, add_zero, mul_one, ← threeParamSeriesAtZZero_def] at h
  exact h

/-! #### Specialization at `y = 1`: `S(x, 1, z)` and Un-Substituted `y` Counterexample -/

/-- Specialization `S(x, 1, z)` of `threeParamSeries` at `y = 1` in `MvPowerSeries (Fin 2) ℚ`
(`x = X 0`, `z = X 1`), defined via the row-finite lift `threeParamPolySeries`. -/
noncomputable def threeParamSeriesAtYOne : MvPowerSeries (Fin 2) ℚ :=
  embedPolyPowerSeries
    (PowerSeries.map (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom
      threeParamPolySeries)

/-- Definitional unfolding of `threeParamSeriesAtYOne`. -/
theorem threeParamSeriesAtYOne_def :
    threeParamSeriesAtYOne =
      embedPolyPowerSeries
        (PowerSeries.map (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom
          threeParamPolySeries) := by
  rfl

/-- Coefficient of `x^{d 0} z^{d 1}` in `threeParamSeriesAtYOne` is
`∑_{ℓ=0}^{d 0} K_{d 0, ℓ, d 1}`. -/
@[simp, grind =]
theorem coeff_threeParamSeriesAtYOne (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d threeParamSeriesAtYOne =
      ∑ ℓ ∈ Finset.range (d 0 + 1), (threeParamCount (d 0) ℓ (d 1) : ℚ) := by
  rw [threeParamSeriesAtYOne_def, coeff_embedPolyPowerSeries, PowerSeries.coeff_map,
    coeff_threeParamPolySeries]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, poly_coeff_sum]
  have hmon (ℓ c : ℕ) :
      (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X]
          (MvPolynomial.monomial (Finsupp.single 0 ℓ + Finsupp.single 1 c)
            (threeParamCount (d 0) ℓ c : ℚ))).coeff (d 1) =
        if c = d 1 then (threeParamCount (d 0) ℓ (d 1) : ℚ) else 0 := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply,
      Finsupp.single_eq_same, one_pow, one_mul, Algebra.algebraMap_eq_smul_one,
      Polynomial.smul_eq_C_mul]
    rw [show (Finsupp.single (0 : Fin 2) ℓ) 1 = 0 by simp, Nat.zero_add, mul_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hc : c = d 1
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  by_cases hle : d 1 ≤ d 0
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_eq_single (d 1)]
    · rw [hmon, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro c _ hc; rw [hmon, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    · intro hd1; exact absurd (Finset.mem_range.mpr (by omega)) hd1
  · have hrhs : ∑ ℓ ∈ Finset.range (d 0 + 1), (threeParamCount (d 0) ℓ (d 1) : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [threeParamCount_eq_zero_of_out_of_bounds (Or.inr (by omega)), Nat.cast_zero]
    rw [hrhs]
    refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun c hc ↦ ?_
    have hc_ne : c ≠ d 1 := by have := Finset.mem_range.mp hc; omega
    rw [hmon, ite_eq_right_iff.mpr fun h ↦ absurd h hc_ne]

/-- Constant term of `threeParamSeriesAtYOne` is `1`. -/
@[simp, grind =]
theorem constantCoeff_threeParamSeriesAtYOne :
    MvPowerSeries.constantCoeff threeParamSeriesAtYOne = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_threeParamSeriesAtYOne]
  simp

/-- Specialization of the trivariate functional equation at `y = 1`:
`S(x, 1, z) = (x (1 + z) / 2) * (S(x^2, 1, z^2) + S(x, 1, z)^2) + 1`. -/
theorem threeParamSeriesAtYOne_functional_eq :
    threeParamSeriesAtYOne =
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1))) *
        (threeParamSeriesAtYOne.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
          threeParamSeriesAtYOne ^ 2) + 1 := by
  let evalYOne : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom
  have hcomm : evalYOne.comp sqMvPolyFin2 = sqPoly.comp evalYOne := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalYOne, sqMvPolyFin2, sqPoly]
    · intro i; fin_cases i <;> simp [evalYOne, sqMvPolyFin2, sqPoly]
  have hmap := congrArg (fun F ↦ embedPolyPowerSeries (PowerSeries.map evalYOne F))
    threeParamPolySeries_functional_eq
  have hsq_eq :
      PowerSeries.map evalYOne
          ((PowerSeries.map
            (MvPolynomial.aeval
              ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, MvPolynomial.X 1 ^ 2]).toRingHom
            threeParamPolySeries).subst (PowerSeries.X ^ 2)) =
        (PowerSeries.map sqPoly (PowerSeries.map evalYOne threeParamPolySeries)).subst
          (PowerSeries.X ^ 2) := by
    change PowerSeries.map evalYOne
      ((PowerSeries.map sqMvPolyFin2 threeParamPolySeries).subst (PowerSeries.X ^ 2)) = _
    rw [map_subst_X_sq, ← RingHom.comp_apply, ← PowerSeries.map_comp, hcomm,
      PowerSeries.map_comp, RingHom.comp_apply]
  have hev0 : evalYOne (MvPolynomial.X 0) = 1 := by simp [evalYOne]
  have hev1 : evalYOne (MvPolynomial.X 1) = Polynomial.X := by simp [evalYOne]
  have hevC : evalYOne (MvPolynomial.C (1 / 2 : ℚ)) = Polynomial.C (1 / 2 : ℚ) := by
    simp [evalYOne]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, hev0, hev1, hevC, hsq_eq, embedPolyPowerSeries_X,
    embedPolyPowerSeries_C_X, embedPolyPowerSeries_C_C,
    embedPolyPowerSeries_map_sqPoly_subst] at hmap
  rw [← threeParamSeriesAtYOne_def] at hmap
  have hC :
      (MvPowerSeries.C (1 / 2 : ℚ) : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.X 0 *
          (1 + MvPowerSeries.X 1) =
        (1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)) := by
    ext d; rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_smul]
  rw [hC, show (2 : MvPowerSeries (Fin 2) ℚ) - 1 = 1 by ring, one_mul, one_mul] at hmap
  exact hmap

/-- Refutation of the literal un-substituted `y` factor in front of `S(x, 1, z)^2` in
`MvPowerSeries (Fin 3) ℚ` (`x = X 0`, `y = X 1`, `z = X 2`), witnessed at `x^1 y^0 z^0`. -/
theorem threeParamSeriesAtYOne_unsubstituted_y_ne :
    threeParamSeriesAtYOne.subst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ), MvPowerSeries.X 2] ≠
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) *
        (threeParamSeriesAtYOne.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 2 ^ 2] +
          MvPowerSeries.X 1 *
            (threeParamSeriesAtYOne.subst ![MvPowerSeries.X 0, MvPowerSeries.X 2]) ^ 2) + 1 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (mk3 1 0 0)) h
  have hlhs :
      MvPowerSeries.coeff (mk3 1 0 0)
          (threeParamSeriesAtYOne.subst
            ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ), MvPowerSeries.X 2]) = 1 := by
    rw [coeff_subst_xz]
    simp only [mk3_zero, mk3_one, mk3_two, ↓reduceIte, coeff_threeParamSeriesAtYOne,
      Finset.sum_range_succ]
    have h100 : threeParamCount 1 0 0 = 1 := by
      simpa using threeParamCount_sub_one 0 (by omega : 1 ≤ 1)
    have h110 : threeParamCount 1 1 0 = 0 :=
      threeParamCount_eq_zero_of_out_of_bounds (Or.inl ⟨by omega, by omega⟩)
    simp [h100, h110]
  set A : MvPowerSeries (Fin 3) ℚ :=
    threeParamSeriesAtYOne.subst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2, MvPowerSeries.X 2 ^ 2] +
      MvPowerSeries.X 1 *
        (threeParamSeriesAtYOne.subst ![MvPowerSeries.X 0, MvPowerSeries.X 2]) ^ 2
  have hmul :
      ((1 / 2 : ℚ) • (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 2))) * A =
        (1 / 2 : ℚ) •
          (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 0 * MvPowerSeries.X 2 ^ 0 * A +
            MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 0 * MvPowerSeries.X 2 ^ 1 * A) := by
    rw [smul_mul_assoc]; congr 1; simp only [pow_zero, pow_one, mul_one]; ring
  have hA0 : MvPowerSeries.coeff (mk3 0 0 0) A = 1 := by
    have h0eq : mk3 0 0 0 = (0 : Fin 3 →₀ ℕ) := by ext i; fin_cases i <;> simp
    rw [h0eq, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_mul,
      MvPowerSeries.constantCoeff_X, zero_mul, add_zero]
    have ha_sq :
        MvPowerSeries.HasSubst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2, MvPowerSeries.X 2 ^ 2] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_subst ha_sq,
      finsum_eq_single _ (0 : Fin 2 →₀ ℕ)]
    · simp
    · intro e he
      have hprod0 :
          (e.prod fun s k ↦
            (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2, MvPowerSeries.X 2 ^ 2] s) ^ k) =
            MvPowerSeries.monomial (mk3 (2 * e 0) 0 (2 * e 1)) 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
        simpa using X_pow_mul_three_eq_monomial (2 * e 0) 0 (2 * e 1)
      rw [hprod0, MvPowerSeries.coeff_monomial]
      have hne : (0 : Fin 3 →₀ ℕ) ≠ mk3 (2 * e 0) 0 (2 * e 1) := by
        intro h0
        have h00 : e 0 = 0 := by
          have h := Finsupp.ext_iff.mp h0 0
          simp only [Finsupp.coe_zero, Pi.zero_apply, mk3_zero] at h
          omega
        have h01 : e 1 = 0 := by
          have h := Finsupp.ext_iff.mp h0 2
          simp only [Finsupp.coe_zero, Pi.zero_apply, mk3_two] at h
          omega
        exact he (Finsupp.ext fun j ↦ by
          fin_cases j
          · simpa using h00
          · simpa using h01)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  have h100_ne : mk3 1 0 0 ≠ (0 : Fin 3 →₀ ℕ) := by
    intro h0; have := Finsupp.ext_iff.mp h0 0; simp at this
  rw [hlhs, map_add, hmul, MvPowerSeries.coeff_smul, map_add, coeff_X_pow_mul_three,
    coeff_X_pow_mul_three, MvPowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h100_ne] at hc
  simp only [mk3_zero, mk3_one, mk3_two, le_refl, show ¬ (1 ≤ 0) by omega, and_self,
    and_false, ↓reduceIte, Nat.sub_self, add_zero, hA0, mul_one] at hc
  norm_num at hc

/-! #### Specialization at `(y, z) = (1, 0)`: `S(x, 1, 0) = G(x)` and Counterexample -/

/-- Specialization `S(x, 1, 0)` of `threeParamSeries` at `(y, z) = (1, 0)` in `PowerSeries ℚ`,
defined by evaluating each polynomial coefficient of `threeParamPolySeries` at `(1, 0)`. -/
noncomputable def threeParamSeriesAtYOneZZero : PowerSeries ℚ :=
  PowerSeries.map (MvPolynomial.aeval ![(1 : ℚ), 0]).toRingHom threeParamPolySeries

/-- Definitional unfolding of `threeParamSeriesAtYOneZZero`. -/
theorem threeParamSeriesAtYOneZZero_def :
    threeParamSeriesAtYOneZZero =
      PowerSeries.map (MvPolynomial.aeval ![(1 : ℚ), 0]).toRingHom threeParamPolySeries := by
  rfl

/-- Coefficient of `x^n` in `threeParamSeriesAtYOneZZero` is `∑_{ℓ=0}^n K_{n, ℓ, 0}`. -/
@[simp, grind =]
theorem coeff_threeParamSeriesAtYOneZZero (n : ℕ) :
    PowerSeries.coeff n threeParamSeriesAtYOneZZero =
      ∑ ℓ ∈ Finset.range (n + 1), (threeParamCount n ℓ 0 : ℚ) := by
  rw [threeParamSeriesAtYOneZZero_def, PowerSeries.coeff_map, coeff_threeParamPolySeries]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp
  · intro c _ hc
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply,
      Finsupp.single_eq_same, one_pow, one_mul]
    rw [show (Finsupp.single (0 : Fin 2) ℓ) 1 = 0 by simp, Nat.zero_add, zero_pow hc, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Constant term of `threeParamSeriesAtYOneZZero` is `1`. -/
@[simp, grind =]
theorem constantCoeff_threeParamSeriesAtYOneZZero :
    PowerSeries.constantCoeff threeParamSeriesAtYOneZZero = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_threeParamSeriesAtYOneZZero]
  simp

/-- Specialization of the trivariate functional equation at `(y, z) = (1, 0)`:
`S(x, 1, 0) = (x / 2) * (S(x^2, 1, 0) + S(x, 1, 0)^2) + 1`. -/
theorem threeParamSeriesAtYOneZZero_functional_eq :
    threeParamSeriesAtYOneZZero =
      ((1 / 2 : ℚ) • PowerSeries.X) *
        (threeParamSeriesAtYOneZZero.subst (PowerSeries.X ^ 2) +
          threeParamSeriesAtYOneZZero ^ 2) + 1 := by
  let eval10 : MvPolynomial (Fin 2) ℚ →+* ℚ := (MvPolynomial.aeval ![(1 : ℚ), 0]).toRingHom
  have hcomm : eval10.comp sqMvPolyFin2 = eval10 := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [eval10, sqMvPolyFin2]
    · intro i; fin_cases i <;> simp [eval10, sqMvPolyFin2]
  have hmap := congrArg (PowerSeries.map eval10) threeParamPolySeries_functional_eq
  have hsq_eq :
      PowerSeries.map eval10
          ((PowerSeries.map
            (MvPolynomial.aeval
              ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, MvPolynomial.X 1 ^ 2]).toRingHom
            threeParamPolySeries).subst (PowerSeries.X ^ 2)) =
        threeParamSeriesAtYOneZZero.subst (PowerSeries.X ^ 2) := by
    change PowerSeries.map eval10
      ((PowerSeries.map sqMvPolyFin2 threeParamPolySeries).subst (PowerSeries.X ^ 2)) = _
    rw [map_subst_X_sq, ← RingHom.comp_apply, ← PowerSeries.map_comp, hcomm,
      ← threeParamSeriesAtYOneZZero_def]
  have hev0 : eval10 (MvPolynomial.X 0) = 1 := by simp [eval10]
  have hev1 : eval10 (MvPolynomial.X 1) = 0 := by simp [eval10]
  have hevC : eval10 (MvPolynomial.C (1 / 2 : ℚ)) = 1 / 2 := by simp [eval10]
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, hev0, hev1, hevC, hsq_eq] at hmap
  rw [← threeParamSeriesAtYOneZZero_def] at hmap
  have hC : (PowerSeries.C (1 / 2 : ℚ) : PowerSeries ℚ) * PowerSeries.X =
      (1 / 2 : ℚ) • PowerSeries.X := by
    ext n; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
  rw [hC] at hmap
  linear_combination hmap

/-- The specialization `S(x, 1, 0)` equals Etherington's uncolored generating function `G(x)`
(`nonIsoBinaryTreeSeries`). -/
theorem threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries :
    threeParamSeriesAtYOneZZero = nonIsoBinaryTreeSeries := by
  apply nonIsoBinaryTreeSeries_unique
  linear_combination threeParamSeriesAtYOneZZero_functional_eq

/-- Summing `K_{n, ℓ, 0}` over `0 ≤ ℓ ≤ n` recovers the Wedderburn-Etherington number `B_n`. -/
theorem sum_threeParamCount_color_zero (n : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), threeParamCount n ℓ 0 = wedderburnEtherington n := by
  have hc := congrArg (PowerSeries.coeff n) threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries
  rw [coeff_threeParamSeriesAtYOneZZero, coeff_nonIsoBinaryTreeSeries] at hc
  exact_mod_cast hc

/-- Refutation of the literal un-substituted `y` factor in front of `S(x, 1, 0)^2` in
`MvPowerSeries (Fin 2) ℚ` (`x = X 0`, `y = X 1`), witnessed at `x^1 y^0`. -/
theorem threeParamSeriesAtYOneZZero_unsubstituted_y_ne :
    threeParamSeriesAtYOneZZero.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ≠
      ((1 / 2 : ℚ) • MvPowerSeries.X 0) *
        (threeParamSeriesAtYOneZZero.subst (MvPowerSeries.X 0 ^ 2) +
          MvPowerSeries.X 1 *
            (threeParamSeriesAtYOneZZero.subst (MvPowerSeries.X 0)) ^ 2) + 1 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  have hlhs :
      MvPowerSeries.coeff (Finsupp.single 0 1)
          (threeParamSeriesAtYOneZZero.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) =
        1 := by
    rw [threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries,
      PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
      finsum_eq_single _ 1]
    · simp [wedderburnEtherington_one]
    · intro k hk
      rw [MvPowerSeries.coeff_X_pow]
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 k :=
        fun heq ↦ hk (by simpa using (Finsupp.ext_iff.mp heq 0).symm)
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, smul_zero]
  set B : MvPowerSeries (Fin 2) ℚ :=
    threeParamSeriesAtYOneZZero.subst ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2) +
      MvPowerSeries.X 1 *
        (threeParamSeriesAtYOneZZero.subst (MvPowerSeries.X 0)) ^ 2
  have hXmul :
      MvPowerSeries.coeff (Finsupp.single 0 1) (MvPowerSeries.X 0 * B) =
        MvPowerSeries.constantCoeff B := by
    rw [← pow_one (MvPowerSeries.X 0), ← mul_one (MvPowerSeries.X 0 ^ 1),
      ← pow_zero (MvPowerSeries.X 1), X_pow_mul_two_eq_monomial, MvPowerSeries.coeff_monomial_mul]
    have hle : mk2 1 0 ≤ Finsupp.single 0 1 := by simp [mk2]
    have hsub : Finsupp.single (0 : Fin 2) 1 - mk2 1 0 = 0 := by ext i; fin_cases i <;> simp [mk2]
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hle h0, hsub,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, one_mul]
  have hB0 : MvPowerSeries.constantCoeff B = 1 := by
    rw [map_add, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, add_zero,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
      constantCoeff_threeParamSeriesAtYOneZZero, map_one]
  have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
    intro h0; have := Finsupp.ext_iff.mp h0 0; simp at this
  rw [hlhs, map_add, smul_mul_assoc, MvPowerSeries.coeff_smul, hXmul, hB0,
    MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0] at hc
  norm_num at hc

end Papers.arxiv_2503_02663
