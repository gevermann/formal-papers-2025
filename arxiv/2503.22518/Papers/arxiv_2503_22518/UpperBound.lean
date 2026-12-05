module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22518.Positivity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup

/-!
# Asymptotic Upper Bound for Multi-Type Total Progeny (`arXiv:2503.22518`)

Formalizes Section 3.2 of Hoogendijk, Kryven, and Versendaal (`arXiv:2503.22518`):
- Bracket expansion `∏_{v ∈ V} (1 + f(v)) = ∑_{U ⊆ V} ∏_{v ∈ U} f(v)` (Lemma 3.5).
- Expansion of Good's Lagrange Jacobian determinant product `det(K(r)) ∏_i G_{X_i}(r)^{n_i}` over
  permutations `σ ∈ S_m` and subsets `J ⊆ [m]`, bounding `P(T = n)` by a finite sum of
  nonnegative formal power series coefficients.
- Exponential (Chernoff-type) upper bound for Taylor coefficients of multivariate power series with
  nonnegative coefficients, multiplicativity of the exponential generating sum under Cauchy product,
  and the exponential MGF upper bound `P(T = n) ≤ C exp(-λ · n) ∏_k E[exp(λ · X_k)]^{n_k}`
  on the interior of the exponential-moment domain.
- Finiteness of the rate function `Γ(ρ)` and the asymptotic upper bound
  `limsup_{N → ∞} (1 / |n_N|) log P(T = n_N) ≤ -Γ(ρ)` under `OffspringAssumption μ` for any
  strictly positive `ρ ∈ Δ_m`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.prod_one_add_eq_sum_powerset`: bracket expansion over powersets.
- `Papers.arxiv_2503_22518.goodLagrangeJacobian_det_mul_prod_pow`,
  `Papers.arxiv_2503_22518.totalProgenyProb_le_sum_perm_powerset`:
  Good's Lagrange determinant expansion and upper bound.
- `Papers.arxiv_2503_22518.coeff_nonneg_series_le_exp_bound`,
  `Papers.arxiv_2503_22518.summable_exp_coeff_mul`,
  `Papers.arxiv_2503_22518.tsum_exp_coeff_mul`,
  `Papers.arxiv_2503_22518.totalProgenyProb_le_const_mul_exp_mgf`:
  Chernoff-type coefficient and MGF upper bounds.
- `Papers.arxiv_2503_22518.bddAbove_rateFunction_range`,
  `Papers.arxiv_2503_22518.limsup_inv_totalSize_mul_log_totalProgenyProb_le`:
  upper boundedness of the rate function objective and asymptotic upper bound
  `limsup |n_N|⁻¹ log P(T = n_N) ≤ -Γ(ρ)`.

## Source correspondence

`mixing_in_multitype_bps.tex` (`\label{sec:main}`, Section 3.2):
- `\label{lem:bracket_expansion}` (lines 277–282): `prod_one_add_eq_sum_powerset`.
- `\label{eq:determinant_est_1}`–`\label{eq:intermediate_step_1}` (lines 254–313):
  `goodLagrangeJacobian_det_mul_prod_pow`, `totalProgenyProb_le_sum_perm_powerset`,
  `coeff_nonneg_series_le_exp_bound`, `summable_exp_coeff_mul`, `tsum_exp_coeff_mul`,
  `totalProgenyProb_le_const_mul_exp_mgf`.
- `\label{thm:main_theorem}`, and Section 3.2 (lines 178–187, 314–322):
  `bddAbove_rateFunction_range`, `limsup_inv_totalSize_mul_log_totalProgenyProb_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2503_22518

/-! ### 1. Bracket expansion and determinant upper bound -/

/-- **Bracket expansion over subsets.** For any finite set `V` and function `f : α → R` into a
commutative ring `R`, `∏ v ∈ V, (1 + f v) = ∑ U ∈ V.powerset, ∏ v ∈ U, f v`. -/
theorem prod_one_add_eq_sum_powerset {α R : Type*} [CommRing R] (V : Finset α) (f : α → R) :
    ∏ v ∈ V, (1 + f v) = ∑ U ∈ V.powerset, ∏ v ∈ U, f v := by
  classical
  rw [Finset.prod_one_add]

private lemma prod_add_eq_sum_powerset {α R : Type*} [CommRing R] [DecidableEq α]
    (V : Finset α) (a b : α → R) :
    ∏ v ∈ V, (a v + b v) = ∑ U ∈ V.powerset, (∏ v ∈ V \ U, a v) * ∏ v ∈ U, b v := by
  rw [Finset.prod_add]
  refine Finset.sum_nbij (fun U ↦ V \ U)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun U₁ hU₁ U₂ hU₂ h ↦ by
      have h1 := congrArg (fun S ↦ V \ S) h
      simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₁),
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₂)] using h1)
    (fun U hU ↦ ⟨V \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)⟩)
    (fun U hU ↦ by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)])

private noncomputable def unitInvSeries {m : ℕ} (Φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (hΦ : ∀ i, IsUnit (MvPowerSeries.constantCoeff (Φ i))) (i : Fin m) :
    MvPowerSeries (Fin m) ℝ :=
  ((MvPowerSeries.isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹).val

private lemma unitInvSeries_mul_self {m : ℕ} (Φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (hΦ : ∀ i, IsUnit (MvPowerSeries.constantCoeff (Φ i))) (i : Fin m) :
    unitInvSeries Φ hΦ i * Φ i = 1 := by
  have h := congrArg Units.val
    (inv_mul_cancel (MvPowerSeries.isUnit_iff_constantCoeff.2 (hΦ i)).unit)
  rwa [Units.val_mul, Units.val_one, IsUnit.unit_spec] at h

/-- **Expansion of Good's Lagrange Jacobian determinant product.** For any family of multivariate
power series `Φ` with invertible constant coefficients and `n : Fin m → ℕ` satisfying `n i ≥ 1`
for all `i`,
$$\det K(\Phi) \prod_{i=1}^m \Phi_i^{n_i} = \sum_{\sigma \in S_m} \sum_{J \subseteq [m]}
\Bigl(\mathrm{sgn}(\sigma) (-1)^{|J|} \prod_{i \notin J} \delta_{i,\sigma(i)}\Bigr)
\Bigl(\prod_{i \in J} X_i \frac{\partial \Phi_i}{\partial X_{\sigma(i)}}\Bigr)
\prod_{i=1}^m \Phi_i^{n_i - \mathbf{1}_J(i)}.$$ -/
theorem goodLagrangeJacobian_det_mul_prod_pow {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (hΦ : ∀ i, IsUnit (MvPowerSeries.constantCoeff (Φ i)))
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    (MvPowerSeries.goodLagrangeJacobian Φ hΦ).det * ∏ i : Fin m, Φ i ^ (n i) =
      ∑ σ : Equiv.Perm (Fin m), ∑ J : Finset (Fin m),
        MvPowerSeries.C ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ J.card *
            ∏ i ∉ J, (if i = σ i then (1 : ℝ) else 0)) *
          ((∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (Φ i)) *
            ∏ i : Fin m, Φ i ^ (n i - if i ∈ J then 1 else 0)) := by
  classical
  rw [Matrix.det_apply, Finset.sum_mul]
  have hdet_symm :
      (∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ • ∏ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ (σ i) i) *
          ∏ i : Fin m, Φ i ^ (n i)) =
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ • ∏ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ i (σ i)) *
          ∏ i : Fin m, Φ i ^ (n i) := by
    let F_perm : Equiv.Perm (Fin m) → MvPowerSeries (Fin m) ℝ := fun σ ↦
      (Equiv.Perm.sign σ • ∏ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ i (σ i)) *
        ∏ i : Fin m, Φ i ^ (n i)
    calc (∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ • ∏ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ (σ i) i) *
            ∏ i : Fin m, Φ i ^ (n i))
        = ∑ σ : Equiv.Perm (Fin m), F_perm (σ⁻¹) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp only [F_perm]
          have hprod_tr :
              (∏ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ (σ i) i) =
              ∏ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ i (σ⁻¹ i) := by
            simpa using (Equiv.prod_comp σ
              (fun j ↦ MvPowerSeries.goodLagrangeJacobian Φ hΦ j (σ⁻¹ j)))
          rw [Equiv.Perm.inv_def, Equiv.Perm.sign_symm, ← Equiv.Perm.inv_def, hprod_tr]
      _ = ∑ σ : Equiv.Perm (Fin m), F_perm σ :=
          Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) F_perm
  rw [hdet_symm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hentry : ∀ i : Fin m, MvPowerSeries.goodLagrangeJacobian Φ hΦ i (σ i) =
      MvPowerSeries.C (if i = σ i then (1 : ℝ) else 0) +
        (-(MvPowerSeries.X i * unitInvSeries Φ hΦ i * MvPowerSeries.pderiv (σ i) (Φ i))) := by
    intro i; rw [MvPowerSeries.goodLagrangeJacobian_apply]; dsimp only [unitInvSeries]
    by_cases his : i = σ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd his h),
        ite_eq_left_iff.mpr (fun h ↦ absurd his h), map_one]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h his),
        ite_eq_right_iff.mpr (fun h ↦ absurd h his), map_zero]; ring
  rw [Finset.prod_congr rfl (fun i _ ↦ hentry i), prod_add_eq_sum_powerset,
    Units.smul_def, zsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  change ∑ J ∈ Finset.univ.powerset, _ = ∑ J : Finset (Fin m), _
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hdiag :
      (∏ i ∈ Finset.univ \ J,
        (MvPowerSeries.C (if i = σ i then (1 : ℝ) else 0) : MvPowerSeries (Fin m) ℝ)) =
      MvPowerSeries.C (∏ i ∉ J, if i = σ i then (1 : ℝ) else 0) := by
    rw [← map_prod]; congr 1
  have hoff :
      (∏ i ∈ J, -(MvPowerSeries.X i * unitInvSeries Φ hΦ i * MvPowerSeries.pderiv (σ i) (Φ i))) =
      MvPowerSeries.C ((-1 : ℝ) ^ J.card) * (∏ i ∈ J, unitInvSeries Φ hΦ i) *
        ∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (Φ i) := by
    simp only [Finset.prod_neg, Finset.prod_mul_distrib, map_pow, map_neg, map_one]; ring
  have hpow_cancel : (∏ i ∈ J, unitInvSeries Φ hΦ i) * (∏ i : Fin m, Φ i ^ (n i)) =
      ∏ i : Fin m, Φ i ^ (n i - if i ∈ J then 1 else 0) := by
    rw [← Finset.prod_mul_prod_compl J (fun i ↦ Φ i ^ (n i)),
      ← Finset.prod_mul_prod_compl J (fun i ↦ Φ i ^ (n i - if i ∈ J then 1 else 0)),
      ← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ ?_)
    · have hni : n i = (n i - 1) + 1 := (Nat.sub_add_cancel (hn i)).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      conv_lhs => rw [hni]
      rw [pow_succ', ← mul_assoc, unitInvSeries_mul_self, one_mul]
    · rw [Finset.mem_compl] at hi
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Nat.sub_zero]
  have hsign_C : (((Equiv.Perm.sign σ : ℤ) : MvPowerSeries (Fin m) ℝ)) =
      MvPowerSeries.C (Equiv.Perm.sign σ : ℝ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hdiag, hoff, hsign_C, map_mul, map_mul]
  calc MvPowerSeries.C (Equiv.Perm.sign σ : ℝ) *
        (MvPowerSeries.C (∏ i ∉ J, if i = σ i then (1 : ℝ) else 0) *
          (MvPowerSeries.C ((-1 : ℝ) ^ J.card) * (∏ i ∈ J, unitInvSeries Φ hΦ i) *
            ∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (Φ i))) *
        ∏ i : Fin m, Φ i ^ (n i)
      = MvPowerSeries.C (Equiv.Perm.sign σ : ℝ) * MvPowerSeries.C ((-1 : ℝ) ^ J.card) *
          MvPowerSeries.C (∏ i ∉ J, if i = σ i then (1 : ℝ) else 0) *
          ((∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (Φ i)) *
            ((∏ i ∈ J, unitInvSeries Φ hΦ i) * ∏ i : Fin m, Φ i ^ (n i))) := by ring
    _ = _ := by rw [hpow_cancel]

private def NonnegCoeff {m : ℕ} (P : MvPowerSeries (Fin m) ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P

private lemma nonnegCoeff_one {m : ℕ} : NonnegCoeff (1 : MvPowerSeries (Fin m) ℝ) := by
  classical
  intro α; rw [MvPowerSeries.coeff_one]; split_ifs <;> norm_num

private lemma nonnegCoeff_X {m : ℕ} (i : Fin m) :
    NonnegCoeff (MvPowerSeries.X i : MvPowerSeries (Fin m) ℝ) := by
  classical
  intro α; rw [MvPowerSeries.coeff_X]; split_ifs <;> norm_num

private lemma nonnegCoeff_mul {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (hQ : NonnegCoeff Q) : NonnegCoeff (P * Q) := fun α ↦ by
  rw [MvPowerSeries.coeff_mul]; exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hP uv.1) (hQ uv.2)

private lemma nonnegCoeff_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPowerSeries (Fin m) ℝ) (hP : ∀ i ∈ s, NonnegCoeff (P i)) :
    NonnegCoeff (∏ i ∈ s, P i) :=
  Finset.prod_induction P NonnegCoeff (fun _ _ ↦ nonnegCoeff_mul) nonnegCoeff_one hP

private lemma nonnegCoeff_pow {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (r : ℕ) : NonnegCoeff (P ^ r) := by
  induction r with
  | zero => exact nonnegCoeff_one
  | succ r ih => rw [pow_succ]; exact nonnegCoeff_mul ih hP

private lemma nonnegCoeff_pderiv {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (j : Fin m) : NonnegCoeff (MvPowerSeries.pderiv j P) := fun α ↦ by
  rw [MvPowerSeries.coeff_pderiv]; exact mul_nonneg (hP _) (by positivity)

private lemma nonnegCoeff_offspringPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    NonnegCoeff (offspringPGF μ i) := fun _ ↦ ENNReal.toReal_nonneg

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma abs_sign_mul_neg_one_pow_mul_diag_le_one {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    |(Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ J.card *
      ∏ i ∉ J, (if i = σ i then (1 : ℝ) else 0)| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num)]
  calc (∏ i ∉ J, if i = σ i then (1 : ℝ) else (0 : ℝ))
      ≤ ∏ _ ∉ J, (1 : ℝ) := prod_le_prod_of_nonneg _ _ _
          (fun i _ ↦ by split_ifs <;> norm_num) (fun i _ ↦ by split_ifs <;> norm_num)
    _ ≤ 1 := by simp

/-- **Permutation-and-subset coefficient upper bound for `P(T = n)`.** Combining Good's
Lagrange inversion formula with the determinant expansion and bounding each sign-and-indicator
prefactor by `1` yields, for every `n : Fin m → ℕ` with `n i ≥ 1` for all `i`,
$$\mathbb{P}(\mathbf{T} = \mathbf{n}) \le \sum_{k=1}^m \sum_{\sigma \in S_m} \sum_{J \subseteq [m]}
p_k [r^{\mathbf{n}}] \Bigl(r_k \prod_{i \in J} r_i \frac{\partial G_{X_i}}{\partial r_{\sigma(i)}}
\prod_{i=1}^m G_{X_i}^{n_i - \mathbf{1}_J(i)}\Bigr).$$ -/
theorem totalProgenyProb_le_sum_perm_powerset {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ i j : Fin m, 0 < (μ i j 0).toReal)
    (p : StdSimplex ℝ (Fin m)) (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    totalProgenyProb μ p n ≤
      ∑ k : Fin m, ∑ σ : Equiv.Perm (Fin m), ∑ J : Finset (Fin m),
        p.weights k *
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
            (MvPowerSeries.X k *
              (∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
              ∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) := by
  rw [totalProgenyProb_eq_sum_goodLagrange μ h0 p n]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc (MvPowerSeries.X k),
    goodLagrangeJacobian_det_mul_prod_pow (offspringPGF μ)
      (fun i ↦ isUnit_constantCoeff_offspringPGF (h0 i)) n hn,
    Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  have hcomm :
      MvPowerSeries.X k *
        (MvPowerSeries.C ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ J.card *
            ∏ i ∉ J, (if i = σ i then (1 : ℝ) else 0)) *
          ((∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
            ∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0))) =
      MvPowerSeries.C ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ J.card *
          ∏ i ∉ J, (if i = σ i then (1 : ℝ) else 0)) *
        (MvPowerSeries.X k *
          (∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
          ∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) := by ring
  rw [hcomm, MvPowerSeries.coeff_C_mul]
  have hnonneg :
      0 ≤ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (MvPowerSeries.X k *
          (∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
          ∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) :=
    nonnegCoeff_mul
      (nonnegCoeff_mul (nonnegCoeff_X k)
        (nonnegCoeff_prod J _ fun i _ ↦
          nonnegCoeff_mul (nonnegCoeff_X i) (nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ i) _)))
      (nonnegCoeff_prod Finset.univ _ fun i _ ↦
        nonnegCoeff_pow (nonnegCoeff_offspringPGF μ i) _) _
  have hcle : (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ J.card *
      ∏ i ∉ J, (if i = σ i then (1 : ℝ) else 0) ≤ 1 :=
    (le_abs_self _).trans (abs_sign_mul_neg_one_pow_mul_diag_le_one σ J)
  refine mul_le_mul_of_nonneg_left ?_ (p.weights_nonneg k)
  simpa using mul_le_mul_of_nonneg_right hcle hnonneg

/-! ### 2. Exponential (Chernoff-type) upper bound -/

/-- **Chernoff-type coefficient upper bound.** For any multivariate formal power series `P` with
nonnegative coefficients and any `lam : Fin m → ℝ` for which the exponential generating sum is
summable,
$$[r^\beta] P(r) \le \exp(-\lambda \cdot \beta) \sum_{\alpha \in \mathbb{N}^m}
([r^\alpha] P(r)) \exp(\lambda \cdot \alpha).$$ -/
theorem coeff_nonneg_series_le_exp_bound {m : ℕ} (P : MvPowerSeries (Fin m) ℝ)
    (hP : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P) (lam : Fin m → ℝ)
    (hsum : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)))
    (β : Fin m →₀ ℕ) :
    MvPowerSeries.coeff β P ≤
      Real.exp (-∑ j : Fin m, lam j * (β j : ℝ)) *
        ∑' α : Fin m →₀ ℕ,
          MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)) := by
  have hle := hsum.le_tsum β fun α _ ↦ mul_nonneg (hP α) (Real.exp_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hle
    (Real.exp_nonneg (-∑ j : Fin m, lam j * (β j : ℝ)))
  have hcancel :
      Real.exp (-∑ j : Fin m, lam j * (β j : ℝ)) *
        (MvPowerSeries.coeff β P * Real.exp (∑ j : Fin m, lam j * (β j : ℝ))) =
      MvPowerSeries.coeff β P := by
    calc Real.exp (-∑ j : Fin m, lam j * (β j : ℝ)) *
          (MvPowerSeries.coeff β P * Real.exp (∑ j : Fin m, lam j * (β j : ℝ)))
        = MvPowerSeries.coeff β P *
            (Real.exp (-∑ j : Fin m, lam j * (β j : ℝ)) *
              Real.exp (∑ j : Fin m, lam j * (β j : ℝ))) := by ring
      _ = MvPowerSeries.coeff β P *
            Real.exp ((-∑ j : Fin m, lam j * (β j : ℝ)) +
              ∑ j : Fin m, lam j * (β j : ℝ)) := by rw [← Real.exp_add]
      _ = MvPowerSeries.coeff β P := by simp
  rwa [hcancel] at hmul

private def antidiagSigmaEquiv (m : ℕ) :
    (Σ γ : Fin m →₀ ℕ, Finset.antidiagonal γ) ≃ (Fin m →₀ ℕ) × (Fin m →₀ ℕ) where
  toFun x := x.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv x := by rcases x with ⟨γ, ⟨p, hp⟩⟩; rw [Finset.mem_antidiagonal] at hp; subst hp; rfl
  right_inv _ := rfl

private lemma summable_exp_prod_pair {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P)
    (hQ : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α Q) (lam : Fin m → ℝ)
    (hsumP : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)))
    (hsumQ : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α Q * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) :
    Summable fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) ↦
      (MvPowerSeries.coeff p.1 P * Real.exp (∑ j : Fin m, lam j * (p.1 j : ℝ))) *
        (MvPowerSeries.coeff p.2 Q * Real.exp (∑ j : Fin m, lam j * (p.2 j : ℝ))) := by
  have hnormP : Summable fun α : Fin m →₀ ℕ ↦
      ‖MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (hP _) (Real.exp_nonneg _))] using hsumP
  have hnormQ : Summable fun α : Fin m →₀ ℕ ↦
      ‖MvPowerSeries.coeff α Q * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (hQ _) (Real.exp_nonneg _))] using hsumQ
  exact summable_mul_of_summable_norm hnormP hnormQ

private lemma exp_term_pair_eq {m : ℕ} (P Q : MvPowerSeries (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ)) :
    (MvPowerSeries.coeff p.1 P * Real.exp (∑ j : Fin m, lam j * (p.1 j : ℝ))) *
      (MvPowerSeries.coeff p.2 Q * Real.exp (∑ j : Fin m, lam j * (p.2 j : ℝ))) =
    (MvPowerSeries.coeff p.1 P * MvPowerSeries.coeff p.2 Q) *
      Real.exp (∑ j : Fin m, lam j * ((p.1 + p.2) j : ℝ)) := by
  have hexp :
      Real.exp (∑ j : Fin m, lam j * (p.1 j : ℝ)) * Real.exp (∑ j : Fin m, lam j * (p.2 j : ℝ)) =
      Real.exp (∑ j : Fin m, lam j * ((p.1 + p.2) j : ℝ)) := by
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; ring
  rw [mul_mul_mul_comm, hexp]

private lemma fiber_exp_antidiag_eq {m : ℕ} (P Q : MvPowerSeries (Fin m) ℝ) (lam : Fin m → ℝ)
    (γ : Fin m →₀ ℕ) :
    (∑' b : Finset.antidiagonal γ,
      (MvPowerSeries.coeff b.1.1 P * Real.exp (∑ j : Fin m, lam j * (b.1.1 j : ℝ))) *
        (MvPowerSeries.coeff b.1.2 Q * Real.exp (∑ j : Fin m, lam j * (b.1.2 j : ℝ)))) =
      MvPowerSeries.coeff γ (P * Q) * Real.exp (∑ j : Fin m, lam j * (γ j : ℝ)) := by
  rw [tsum_fintype]
  have hsum_eq :
      (∑ b : Finset.antidiagonal γ,
        (MvPowerSeries.coeff b.1.1 P * Real.exp (∑ j : Fin m, lam j * (b.1.1 j : ℝ))) *
          (MvPowerSeries.coeff b.1.2 Q * Real.exp (∑ j : Fin m, lam j * (b.1.2 j : ℝ)))) =
      ∑ p ∈ Finset.antidiagonal γ,
        (MvPowerSeries.coeff p.1 P * Real.exp (∑ j : Fin m, lam j * (p.1 j : ℝ))) *
          (MvPowerSeries.coeff p.2 Q * Real.exp (∑ j : Fin m, lam j * (p.2 j : ℝ))) :=
    Finset.sum_nbij (fun b : Finset.antidiagonal γ ↦ b.1) (fun b _ ↦ b.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  simp_rw [exp_term_pair_eq]
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]

/-- **Summability of exponential generating series under Cauchy product.** If `P` and `Q` have
nonnegative Taylor coefficients and summable exponential generating sums at `lam`, then their
product `P * Q` also has a summable exponential generating sum at `lam`. -/
theorem summable_exp_coeff_mul {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P)
    (hQ : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α Q) (lam : Fin m → ℝ)
    (hsumP : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)))
    (hsumQ : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α Q * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) :
    Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (P * Q) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)) := by
  have hsig : Summable fun x : Σ γ : Fin m →₀ ℕ, Finset.antidiagonal γ ↦
      (MvPowerSeries.coeff x.2.1.1 P * Real.exp (∑ j : Fin m, lam j * (x.2.1.1 j : ℝ))) *
        (MvPowerSeries.coeff x.2.1.2 Q * Real.exp (∑ j : Fin m, lam j * (x.2.1.2 j : ℝ))) :=
    (antidiagSigmaEquiv m).summable_iff.mpr (summable_exp_prod_pair hP hQ lam hsumP hsumQ)
  exact hsig.sigma.congr (fiber_exp_antidiag_eq P Q lam)

/-- **Multiplicativity of exponential generating sums under Cauchy product.** For nonnegative
multivariate power series `P, Q` with summable exponential generating sums at `lam`,
$$\sum_{\alpha} ([r^\alpha](P Q)) e^{\lambda \cdot \alpha} =
\Bigl(\sum_{\alpha} ([r^\alpha] P) e^{\lambda \cdot \alpha}\Bigr)
\Bigl(\sum_{\alpha} ([r^\alpha] Q) e^{\lambda \cdot \alpha}\Bigr).$$ -/
theorem tsum_exp_coeff_mul {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P)
    (hQ : ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α Q) (lam : Fin m → ℝ)
    (hsumP : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)))
    (hsumQ : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α Q * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) :
    (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (P * Q) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
      (∑' α : Fin m →₀ ℕ,
          MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) *
        (∑' α : Fin m →₀ ℕ,
          MvPowerSeries.coeff α Q * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) := by
  have hnormP : Summable fun α : Fin m →₀ ℕ ↦
      ‖MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (hP _) (Real.exp_nonneg _))] using hsumP
  have hnormQ : Summable fun α : Fin m →₀ ℕ ↦
      ‖MvPowerSeries.coeff α Q * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))‖ := by
    simpa [Real.norm_of_nonneg (mul_nonneg (hQ _) (Real.exp_nonneg _))] using hsumQ
  have hsig : Summable fun x : Σ γ : Fin m →₀ ℕ, Finset.antidiagonal γ ↦
      (MvPowerSeries.coeff x.2.1.1 P * Real.exp (∑ j : Fin m, lam j * (x.2.1.1 j : ℝ))) *
        (MvPowerSeries.coeff x.2.1.2 Q * Real.exp (∑ j : Fin m, lam j * (x.2.1.2 j : ℝ))) :=
    (antidiagSigmaEquiv m).summable_iff.mpr (summable_exp_prod_pair hP hQ lam hsumP hsumQ)
  have h1 :
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (P * Q) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
      ∑' γ : Fin m →₀ ℕ, ∑' b : Finset.antidiagonal γ,
        (MvPowerSeries.coeff b.1.1 P * Real.exp (∑ j : Fin m, lam j * (b.1.1 j : ℝ))) *
          (MvPowerSeries.coeff b.1.2 Q * Real.exp (∑ j : Fin m, lam j * (b.1.2 j : ℝ))) :=
    tsum_congr fun γ ↦ (fiber_exp_antidiag_eq P Q lam γ).symm
  have h2 :
      (∑' γ : Fin m →₀ ℕ, ∑' b : Finset.antidiagonal γ,
        (MvPowerSeries.coeff b.1.1 P * Real.exp (∑ j : Fin m, lam j * (b.1.1 j : ℝ))) *
          (MvPowerSeries.coeff b.1.2 Q * Real.exp (∑ j : Fin m, lam j * (b.1.2 j : ℝ)))) =
      ∑' c : Σ γ : Fin m →₀ ℕ, Finset.antidiagonal γ,
        (MvPowerSeries.coeff c.2.1.1 P * Real.exp (∑ j : Fin m, lam j * (c.2.1.1 j : ℝ))) *
          (MvPowerSeries.coeff c.2.1.2 Q * Real.exp (∑ j : Fin m, lam j * (c.2.1.2 j : ℝ))) :=
    (hsig.tsum_sigma' fun γ ↦ hsig.sigma_factor γ).symm
  have h3 :
      (∑' c : Σ γ : Fin m →₀ ℕ, Finset.antidiagonal γ,
        (MvPowerSeries.coeff c.2.1.1 P * Real.exp (∑ j : Fin m, lam j * (c.2.1.1 j : ℝ))) *
          (MvPowerSeries.coeff c.2.1.2 Q * Real.exp (∑ j : Fin m, lam j * (c.2.1.2 j : ℝ)))) =
      ∑' p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ),
        (MvPowerSeries.coeff p.1 P * Real.exp (∑ j : Fin m, lam j * (p.1 j : ℝ))) *
          (MvPowerSeries.coeff p.2 Q * Real.exp (∑ j : Fin m, lam j * (p.2 j : ℝ))) :=
    (antidiagSigmaEquiv m).tsum_eq fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) ↦
      (MvPowerSeries.coeff p.1 P * Real.exp (∑ j : Fin m, lam j * (p.1 j : ℝ))) *
        (MvPowerSeries.coeff p.2 Q * Real.exp (∑ j : Fin m, lam j * (p.2 j : ℝ)))
  rw [h1, h2, h3, ← tsum_mul_tsum_of_summable_norm hnormP hnormQ]

private lemma summable_and_tsum_exp_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPowerSeries (Fin m) ℝ) (hP : ∀ i ∈ s, NonnegCoeff (P i)) (lam : Fin m → ℝ)
    (hsum : ∀ i ∈ s, Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (P i) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) :
    (Summable fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α (∏ i ∈ s, P i) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) ∧
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (∏ i ∈ s, P i) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
      ∏ i ∈ s, ∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (P i) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α (1 : MvPowerSeries (Fin m) ℝ) *
          Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
        fun α ↦ if α = 0 then (1 : ℝ) else 0 := by
      ext α; rw [MvPowerSeries.coeff_one]; split_ifs with hα <;> simp [hα]
    simp only [Finset.prod_empty, h1]
    exact ⟨(hasSum_ite_eq (0 : Fin m →₀ ℕ) (1 : ℝ)).summable,
      (hasSum_ite_eq (0 : Fin m →₀ ℕ) (1 : ℝ)).tsum_eq⟩
  | @insert x s hx ih =>
    have ih' := ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hsum i (Finset.mem_insert_of_mem hi))
    have hxP := hP x (Finset.mem_insert_self x s)
    have hxsP := nonnegCoeff_prod s P (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
    have hxs := hsum x (Finset.mem_insert_self x s)
    simp only [Finset.prod_insert hx]
    exact ⟨summable_exp_coeff_mul hxP hxsP lam hxs ih'.1,
      (tsum_exp_coeff_mul hxP hxsP lam hxs ih'.1).trans (by rw [ih'.2])⟩

private lemma summable_and_tsum_exp_pow {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (lam : Fin m → ℝ)
    (hsum : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) (r : ℕ) :
    (Summable fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α (P ^ r) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) ∧
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (P ^ r) * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α P * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) ^ r := by
  simpa using summable_and_tsum_exp_prod (Finset.range r) (fun _ ↦ P) (fun _ _ ↦ hP) lam
    (fun _ _ ↦ hsum)

private lemma summable_and_tsum_exp_X {m : ℕ} (k : Fin m) (lam : Fin m → ℝ) :
    (Summable fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α (MvPowerSeries.X k : MvPowerSeries (Fin m) ℝ) *
          Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) ∧
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (MvPowerSeries.X k : MvPowerSeries (Fin m) ℝ) *
          Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) = Real.exp (lam k) := by
  classical
  have hfn : (fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (MvPowerSeries.X k : MvPowerSeries (Fin m) ℝ) *
        Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
      fun α ↦ if α = Finsupp.single k 1 then Real.exp (lam k) else 0 := by
    ext α; rw [MvPowerSeries.coeff_X]
    split_ifs with hα
    · subst hα
      have hsum_k : (∑ j : Fin m, lam j * ((Finsupp.single k 1 : Fin m →₀ ℕ) j : ℝ)) = lam k := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
          (fun hnot ↦ absurd (Finset.mem_univ k) hnot)]; simp
      rw [hsum_k, one_mul]
    · simp
  rw [hfn]
  exact ⟨(hasSum_ite_eq (Finsupp.single k 1) (Real.exp (lam k))).summable,
    (hasSum_ite_eq (Finsupp.single k 1) (Real.exp (lam k))).tsum_eq⟩

private def finSuccPiEquiv' (m : ℕ) : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) where
  toFun n := (n 0, fun j ↦ n j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv n := by ext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by ext <;> simp

private lemma summable_pi_prod_of_nonneg :
    ∀ {m : ℕ} (g : Fin m → ℕ → ℝ),
      (∀ j k, 0 ≤ g j k) → (∀ j, Summable (g j)) →
      Summable fun n : Fin m → ℕ ↦ ∏ j : Fin m, g j (n j)
  | 0, _, _, _ => (hasSum_unique (fun _ : Fin 0 → ℕ ↦ (1 : ℝ))).summable
  | m + 1, g, hnonneg, hsum => by
    have ih := summable_pi_prod_of_nonneg (fun j ↦ g j.succ)
      (fun j k ↦ hnonneg j.succ k) (fun j ↦ hsum j.succ)
    have hnorm0 : Summable fun k : ℕ ↦ ‖g 0 k‖ := by
      simpa [Real.norm_of_nonneg (hnonneg 0 _)] using hsum 0
    have hnorm_tail : Summable fun n' : Fin m → ℕ ↦ ‖∏ j : Fin m, g j.succ (n' j)‖ := by
      have hnn : ∀ n' : Fin m → ℕ, 0 ≤ ∏ j : Fin m, g j.succ (n' j) :=
        fun n' ↦ Finset.prod_nonneg fun j _ ↦ hnonneg j.succ (n' j)
      simpa [Real.norm_of_nonneg (hnn _)] using ih
    have hprod_sum : Summable fun p : ℕ × (Fin m → ℕ) ↦
        g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) :=
      summable_mul_of_summable_norm hnorm0 hnorm_tail
    have hprod_symm : Summable fun p : ℕ × (Fin m → ℕ) ↦
        ∏ j : Fin (m + 1), g j ((finSuccPiEquiv' m).symm p j) :=
      hprod_sum.congr fun p ↦ by rw [Fin.prod_univ_succ]; rfl
    exact ((finSuccPiEquiv' m).symm.summable_iff (f := fun n : Fin (m + 1) → ℕ ↦
      ∏ j : Fin (m + 1), g j (n j))).mp hprod_symm

private lemma summable_and_tsum_exp_offspringPGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (i : Fin m) (lam : Fin m → ℝ)
    (hsum_m : ∀ j : Fin m, Summable fun l : ℕ ↦ (μ i j l).toReal * Real.exp (lam j * (l : ℝ))) :
    (Summable fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α (offspringPGF μ i) *
          Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) ∧
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α (offspringPGF μ i) *
          Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) = offspringMGF μ i lam := by
  have hpi : Summable fun n : Fin m → ℕ ↦
      (offspringVecPMF μ i n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ)) := by
    refine (summable_pi_prod_of_nonneg
      (fun j k ↦ (μ i j k).toReal * Real.exp (lam j * (k : ℝ)))
      (fun j k ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
      hsum_m).congr fun n ↦ ?_
    rw [offspringVecPMF_apply_toReal, Real.exp_sum, ← Finset.prod_mul_distrib]
  have hsum : Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (offspringPGF μ i) *
        Real.exp (∑ j : Fin m, lam j * (α j : ℝ)) :=
    (Finsupp.equivFunOnFinite.summable_iff (f := fun n : Fin m → ℕ ↦
      (offspringVecPMF μ i n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ)))).mpr hpi
  refine ⟨hsum, ?_⟩
  rw [offspringMGF_def]
  exact Finsupp.equivFunOnFinite.tsum_eq fun n : Fin m → ℕ ↦
    (offspringVecPMF μ i n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ))

private lemma offspringMGF_pos_of_marginal {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (i : Fin m) (lam : Fin m → ℝ)
    (hsum_m : ∀ j : Fin m, Summable fun l : ℕ ↦ (μ i j l).toReal * Real.exp (lam j * (l : ℝ))) :
    0 < offspringMGF μ i lam :=
  offspringMGF_pos_of_summable ((summableOffspringMGF_iff_marginal μ i lam).mpr hsum_m)

private lemma summable_exp_pderiv_offspringPGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (i j : Fin m) (lam : Fin m → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsum_δ : ∀ r : Fin m, Summable fun l : ℕ ↦
      (μ i r l).toReal * Real.exp ((lam r + δ) * (l : ℝ))) :
    Summable fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (MvPowerSeries.pderiv j (offspringPGF μ i)) *
        Real.exp (∑ r : Fin m, lam r * (α r : ℝ)) := by
  classical
  let g : Fin m → ℕ → ℝ := fun r l ↦
    if r = j then ((l : ℝ) + 1) * (μ i j (l + 1)).toReal * Real.exp (lam j * (l : ℝ))
    else (μ i r l).toReal * Real.exp (lam r * (l : ℝ))
  have hg_nonneg : ∀ r l, 0 ≤ g r l := fun r l ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_sum : ∀ r, Summable (g r) := by
    intro r; dsimp only [g]
    by_cases hrj : r = j
    · subst hrj; simp only [↓reduceIte]
      have hshift : Summable fun l : ℕ ↦
          ((1 / δ) * Real.exp (-lam r)) *
            ((μ i r (l + 1)).toReal * Real.exp ((lam r + δ) * ((l + 1 : ℕ) : ℝ))) :=
        ((hsum_δ r).comp_injective (add_left_injective 1)).mul_left _
      refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_) hshift
      have hadd : δ * ((l : ℝ) + 1) ≤ Real.exp (δ * ((l : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (δ * ((l : ℝ) + 1))]
      have hlin : (l : ℝ) + 1 ≤ (1 / δ) * Real.exp (δ * ((l : ℝ) + 1)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      have hexp_le : ((l : ℝ) + 1) * Real.exp (lam r * (l : ℝ)) ≤
          ((1 / δ) * Real.exp (-lam r)) * Real.exp ((lam r + δ) * ((l + 1 : ℕ) : ℝ)) := by
        calc ((l : ℝ) + 1) * Real.exp (lam r * (l : ℝ))
            ≤ ((1 / δ) * Real.exp (δ * ((l : ℝ) + 1))) * Real.exp (lam r * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
          _ = ((1 / δ) * Real.exp (-lam r)) *
                Real.exp (δ * ((l : ℝ) + 1) + (lam r * (l : ℝ) + lam r)) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
          _ = ((1 / δ) * Real.exp (-lam r)) * Real.exp ((lam r + δ) * ((l + 1 : ℕ) : ℝ)) := by
              congr 2; push_cast; ring
      calc ((l : ℝ) + 1) * (μ i r (l + 1)).toReal * Real.exp (lam r * (l : ℝ))
          = (μ i r (l + 1)).toReal * (((l : ℝ) + 1) * Real.exp (lam r * (l : ℝ))) := by ring
        _ ≤ (μ i r (l + 1)).toReal *
              (((1 / δ) * Real.exp (-lam r)) * Real.exp ((lam r + δ) * ((l + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le ENNReal.toReal_nonneg
        _ = ((1 / δ) * Real.exp (-lam r)) *
              ((μ i r (l + 1)).toReal * Real.exp ((lam r + δ) * ((l + 1 : ℕ) : ℝ))) := by ring
    · simp only [hrj, ↓reduceIte]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (hsum_δ r)
      gcongr; linarith
  refine ((Finsupp.equivFunOnFinite.summable_iff
    (f := fun n : Fin m → ℕ ↦ ∏ r : Fin m, g r (n r))).mpr
    (summable_pi_prod_of_nonneg g hg_nonneg hg_sum)).congr fun α ↦ ?_
  dsimp only [Function.comp_apply]
  let α' : Fin m →₀ ℕ := α + Finsupp.single j 1
  have hprod_mul :
      (∏ r : Fin m, (μ i r (α' r)).toReal) * (∏ r : Fin m, Real.exp (lam r * (α r : ℝ))) =
      ∏ r : Fin m, ((μ i r (α' r)).toReal * Real.exp (lam r * (α r : ℝ))) :=
    Finset.prod_mul_distrib.symm
  rw [MvPowerSeries.coeff_pderiv, coeff_offspringPGF, offspringVecPMF_apply_toReal, Real.exp_sum]
  change (∏ r : Fin m, g r (α r)) = _
  rw [mul_right_comm, hprod_mul, mul_comm,
    ← Finset.mul_prod_erase Finset.univ (fun r ↦ g r (α r)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun r ↦ (μ i r (α' r)).toReal * Real.exp (lam r * (α r : ℝ))) (Finset.mem_univ j)]
  have hj_eq : g j (α j) =
      ((α j : ℝ) + 1) * ((μ i j (α' j)).toReal * Real.exp (lam j * (α j : ℝ))) := by
    simp only [g, α', ↓reduceIte, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; ring
  rw [hj_eq, mul_assoc]; congr 2
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrj : r ≠ j := Finset.ne_of_mem_erase hr
  simp [g, α', hrj]

/-- **Exponential MGF upper bound for `P(T = n)` (Chernoff bound).** Whenever every
marginal zero-offspring probability is positive (`(μ i j 0).toReal > 0`) and `lam : Fin m → ℝ`
admits a positive margin `δ > 0` with `E[exp((lam_j + δ) X_{i, j})] < ∞` for all `i, j`, for
any root distribution `p ∈ Δ_m` there exists a constant `C ≥ 0` (independent of `n`) such that for
every `n : Fin m → ℕ` with `n i ≥ 1` for all `i`,
$$\mathbb{P}(\mathbf{T} = \mathbf{n}) \le C \exp(-\lambda \cdot \mathbf{n})
\prod_{k=1}^m \mathbb{E}[e^{\lambda \cdot \mathbf{X}_k}]^{n_k}.$$ -/
theorem totalProgenyProb_le_const_mul_exp_mgf {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h0 : ∀ i j : Fin m, 0 < (μ i j 0).toReal) (p : StdSimplex ℝ (Fin m)) (lam : Fin m → ℝ)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m,
      Summable fun l : ℕ ↦ (μ i j l).toReal * Real.exp ((lam j + δ) * (l : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Fin m → ℕ, (∀ i : Fin m, 1 ≤ n i) →
      totalProgenyProb μ p n ≤
        C * Real.exp (-∑ j : Fin m, lam j * (n j : ℝ)) *
          ∏ k : Fin m, offspringMGF μ k lam ^ (n k) := by
  obtain ⟨δ, hδ_pos, hsum_δ⟩ := hδ
  have hsum_m (i j : Fin m) :
      Summable fun l : ℕ ↦ (μ i j l).toReal * Real.exp (lam j * (l : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (hsum_δ i j)
    gcongr; linarith
  let E_pd (i j : Fin m) : ℝ :=
    ∑' α : Fin m →₀ ℕ,
      MvPowerSeries.coeff α (MvPowerSeries.pderiv j (offspringPGF μ i)) *
        Real.exp (∑ r : Fin m, lam r * (α r : ℝ))
  let C : ℝ :=
    ∑ k : Fin m, ∑ σ : Equiv.Perm (Fin m), ∑ J : Finset (Fin m),
      p.weights k *
        (Real.exp (lam k) *
          ∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i) * (offspringMGF μ i lam)⁻¹)
  have hE_pd_nonneg (i j : Fin m) : 0 ≤ E_pd i j :=
    tsum_nonneg fun α ↦
      mul_nonneg (nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ i) j α) (Real.exp_nonneg _)
  have hC_nonneg : 0 ≤ C := by
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun J _ ↦ ?_
    refine mul_nonneg (p.weights_nonneg k) (mul_nonneg (Real.exp_nonneg _) ?_)
    exact Finset.prod_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hE_pd_nonneg i (σ i)))
        (inv_nonneg.mpr (offspringMGF_pos_of_marginal i lam (hsum_m i)).le)
  refine ⟨C, hC_nonneg, fun n hn ↦ ?_⟩
  refine (totalProgenyProb_le_sum_perm_powerset μ h0 p n hn).trans ?_
  simp_rw [C, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun J _ ↦ ?_
  let P_term : MvPowerSeries (Fin m) ℝ :=
    MvPowerSeries.X k *
      (∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
      ∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)
  have hJ_nn : NonnegCoeff
      (∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) :=
    nonnegCoeff_prod J _ fun i _ ↦
      nonnegCoeff_mul (nonnegCoeff_X i) (nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ i) _)
  have hG_nn : NonnegCoeff (∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) :=
    nonnegCoeff_prod Finset.univ _ fun i _ ↦ nonnegCoeff_pow (nonnegCoeff_offspringPGF μ i) _
  have hXk := summable_and_tsum_exp_X k lam
  have hJ_fac (i : Fin m) :
      (Summable fun α : Fin m →₀ ℕ ↦
          MvPowerSeries.coeff α
              (MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
            Real.exp (∑ r : Fin m, lam r * (α r : ℝ))) ∧
        (∑' α : Fin m →₀ ℕ,
          MvPowerSeries.coeff α
              (MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
            Real.exp (∑ r : Fin m, lam r * (α r : ℝ))) =
          Real.exp (lam i) * E_pd i (σ i) :=
    let hXi := summable_and_tsum_exp_X i lam
    let hpd := summable_exp_pderiv_offspringPGF i (σ i) lam δ hδ_pos (hsum_δ i)
    ⟨summable_exp_coeff_mul (nonnegCoeff_X i)
        (nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ i) _) lam hXi.1 hpd,
      (tsum_exp_coeff_mul (nonnegCoeff_X i)
        (nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ i) _) lam hXi.1 hpd).trans (by rw [hXi.2])⟩
  have hJ := summable_and_tsum_exp_prod J
    (fun i ↦ MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i))
    (fun i _ ↦ nonnegCoeff_mul (nonnegCoeff_X i)
      (nonnegCoeff_pderiv (nonnegCoeff_offspringPGF μ i) _)) lam (fun i _ ↦ (hJ_fac i).1)
  have hG_pow (i : Fin m) :
      (Summable fun α : Fin m →₀ ℕ ↦
          MvPowerSeries.coeff α (offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) *
            Real.exp (∑ r : Fin m, lam r * (α r : ℝ))) ∧
        (∑' α : Fin m →₀ ℕ,
          MvPowerSeries.coeff α (offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) *
            Real.exp (∑ r : Fin m, lam r * (α r : ℝ))) =
          offspringMGF μ i lam ^ (n i - if i ∈ J then 1 else 0) :=
    let hGi := summable_and_tsum_exp_offspringPGF i lam (hsum_m i)
    let hp := summable_and_tsum_exp_pow (nonnegCoeff_offspringPGF μ i) lam hGi.1
      (n i - if i ∈ J then 1 else 0)
    ⟨hp.1, hp.2.trans (by rw [hGi.2])⟩
  have hG := summable_and_tsum_exp_prod Finset.univ
    (fun i : Fin m ↦ offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0))
    (fun i _ ↦ nonnegCoeff_pow (nonnegCoeff_offspringPGF μ i) _) lam (fun i _ ↦ (hG_pow i).1)
  have hfirst_nn := nonnegCoeff_mul (nonnegCoeff_X k) hJ_nn
  have hfirst_sum := summable_exp_coeff_mul (nonnegCoeff_X k) hJ_nn lam hXk.1 hJ.1
  have hP_sum := summable_exp_coeff_mul hfirst_nn hG_nn lam hfirst_sum hG.1
  have hP_tsum :
      (∑' α : Fin m →₀ ℕ,
        MvPowerSeries.coeff α P_term * Real.exp (∑ j : Fin m, lam j * (α j : ℝ))) =
      Real.exp (lam k) * (∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i)) *
        ∏ i : Fin m, offspringMGF μ i lam ^ (n i - if i ∈ J then 1 else 0) := by
    rw [tsum_exp_coeff_mul hfirst_nn hG_nn lam hfirst_sum hG.1,
      tsum_exp_coeff_mul (nonnegCoeff_X k) hJ_nn lam hXk.1 hJ.1, hXk.2, hJ.2, hG.2]
    congr 1
    · congr 1; exact Finset.prod_congr rfl fun i _ ↦ (hJ_fac i).2
    · exact Finset.prod_congr rfl fun i _ ↦ (hG_pow i).2
  have hmgf_split :
      (∏ i : Fin m, offspringMGF μ i lam ^ (n i - if i ∈ J then 1 else 0)) =
      (∏ i : Fin m, offspringMGF μ i lam ^ (n i)) *
        ∏ i ∈ J, (offspringMGF μ i lam)⁻¹ := by
    rw [← Finset.prod_mul_prod_compl J
        (fun i ↦ offspringMGF μ i lam ^ (n i - if i ∈ J then 1 else 0)),
      ← Finset.prod_mul_prod_compl J (fun i ↦ offspringMGF μ i lam ^ (n i)),
      mul_right_comm, ← Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ ?_)
    · have hni : n i = (n i - 1) + 1 := (Nat.sub_add_cancel (hn i)).symm
      have hpos_i : offspringMGF μ i lam ≠ 0 :=
        (offspringMGF_pos_of_marginal i lam (hsum_m i)).ne'
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hni, Nat.add_sub_cancel,
        pow_succ, mul_assoc, mul_inv_cancel₀ hpos_i, mul_one]
    · rw [Finset.mem_compl] at hi
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Nat.sub_zero]
  have hbound := coeff_nonneg_series_le_exp_bound P_term (nonnegCoeff_mul hfirst_nn hG_nn) lam
    hP_sum (Finsupp.equivFunOnFinite.symm n)
  have hexp_n : (∑ j : Fin m, lam j * ((Finsupp.equivFunOnFinite.symm n) j : ℝ)) =
      ∑ j : Fin m, lam j * (n j : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hexp_n, hP_tsum, hmgf_split] at hbound
  simp only [P_term] at hbound
  have hJ_prod :
      (∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i)) * (∏ i ∈ J, (offspringMGF μ i lam)⁻¹) =
      ∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i) * (offspringMGF μ i lam)⁻¹ :=
    Finset.prod_mul_distrib.symm
  have hbound' :
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (MvPowerSeries.X k *
          (∏ i ∈ J, MvPowerSeries.X i * MvPowerSeries.pderiv (σ i) (offspringPGF μ i)) *
          ∏ i : Fin m, offspringPGF μ i ^ (n i - if i ∈ J then 1 else 0)) ≤
      (Real.exp (lam k) *
          ∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i) * (offspringMGF μ i lam)⁻¹) *
        Real.exp (-∑ j : Fin m, lam j * (n j : ℝ)) *
        ∏ k : Fin m, offspringMGF μ k lam ^ (n k) := by
    refine hbound.trans_eq ?_
    calc Real.exp (-∑ j : Fin m, lam j * (n j : ℝ)) *
          ((Real.exp (lam k) * ∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i)) *
            ((∏ i : Fin m, offspringMGF μ i lam ^ (n i)) * ∏ i ∈ J, (offspringMGF μ i lam)⁻¹))
        = Real.exp (lam k) *
            ((∏ i ∈ J, Real.exp (lam i) * E_pd i (σ i)) * ∏ i ∈ J, (offspringMGF μ i lam)⁻¹) *
            Real.exp (-∑ j : Fin m, lam j * (n j : ℝ)) *
            ∏ i : Fin m, offspringMGF μ i lam ^ (n i) := by ring
      _ = _ := by rw [hJ_prod]
  exact (mul_le_mul_of_nonneg_left hbound' (p.weights_nonneg k)).trans_eq (by ring)

/-! ### 3. Rate function boundedness and asymptotic upper bound -/

private lemma sum_weights_eq_one {m : ℕ} (p : StdSimplex ℝ (Fin m)) :
    ∑ i : Fin m, p.weights i = 1 := by
  have h := p.total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h

/-- **Upper boundedness of the rate function objective.** When `m ≥ 1` and `μ` satisfies
`OffspringAssumption μ`, the objective `λ ↦ λ · ρ - ∑_{k=1}^m ρ_k log E[exp(λ · X_k)]`
is bounded above on its summability domain `{λ | ∀ k, ρ_k > 0 → SummableOffspringMGF μ k λ}`
for every `ρ ∈ Δ_m`. -/
theorem bddAbove_rateFunction_range {m : ℕ} [NeZero m] {μ : Fin m → Fin m → PMF ℕ}
    (hμ : OffspringAssumption μ) (ρ : StdSimplex ℝ (Fin m)) :
    BddAbove ((fun lam : Fin m → ℝ ↦
      (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) ''
      {lam : Fin m → ℝ | ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam}) := by
  let c₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun q : Fin m × Fin m ↦ (offspringVecPMF μ q.1 (Pi.single q.2 1)).toReal)
  have hc₁_pos : 0 < c₁ :=
    (Finset.lt_inf'_iff _).mpr fun q _ ↦ offspringVecPMF_apply_toReal_pos hμ.2 q.1 _
  refine ⟨-Real.log c₁, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  have hlog_ge (k j : Fin m) (hk : 0 < ρ.weights k) :
      Real.log c₁ + lam j ≤ Real.log (offspringMGF μ k lam) := by
    have hsum_k := hlam k hk
    have hterm := hsum_k.le_tsum (Pi.single j 1)
      (fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
    have hsingle : (∑ r : Fin m, lam r * ((Pi.single j 1 : Fin m → ℕ) r : ℝ)) = lam j := by
      simp [Pi.single_apply]
    have hc₁_le : c₁ * Real.exp (lam j) ≤ offspringMGF μ k lam := by
      rw [hsingle] at hterm
      exact (mul_le_mul_of_nonneg_right
        (Finset.inf'_le (f := fun q : Fin m × Fin m ↦
            (offspringVecPMF μ q.1 (Pi.single q.2 1)).toReal)
          (Finset.mem_univ (k, j))) (Real.exp_nonneg _)).trans hterm
    have hlog := Real.log_le_log (mul_pos hc₁_pos (Real.exp_pos _)) hc₁_le
    rwa [Real.log_mul hc₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hsum_k (j : Fin m) :
      Real.log c₁ + lam j ≤ ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) := by
    calc Real.log c₁ + lam j
        = ∑ k : Fin m, ρ.weights k * (Real.log c₁ + lam j) := by
          rw [← Finset.sum_mul, sum_weights_eq_one, one_mul]
      _ ≤ ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : 0 < ρ.weights k
          · exact mul_le_mul_of_nonneg_left (hlog_ge k j hk) (ρ.weights_nonneg k)
          · have hk0 : ρ.weights k = 0 := le_antisymm (not_lt.mp hk) (ρ.weights_nonneg k)
            simp [hk0]
  have hlog_const : Real.log c₁ = ∑ j : Fin m, ρ.weights j * Real.log c₁ := by
    rw [← Finset.sum_mul, sum_weights_eq_one, one_mul]
  have hsum_j :
      Real.log c₁ + ∑ j : Fin m, lam j * ρ.weights j ≤
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) := by
    have hrew : Real.log c₁ + ∑ j : Fin m, lam j * ρ.weights j =
        ∑ j : Fin m, ρ.weights j * (Real.log c₁ + lam j) := by
      calc Real.log c₁ + ∑ j : Fin m, lam j * ρ.weights j
          = (∑ j : Fin m, ρ.weights j * Real.log c₁) + ∑ j : Fin m, lam j * ρ.weights j :=
            congrArg (· + _) hlog_const
        _ = ∑ j : Fin m, ρ.weights j * (Real.log c₁ + lam j) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc Real.log c₁ + ∑ j : Fin m, lam j * ρ.weights j
        = ∑ j : Fin m, ρ.weights j * (Real.log c₁ + lam j) := hrew
      _ ≤ ∑ j : Fin m, ρ.weights j * (∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsum_k j) (ρ.weights_nonneg j)
      _ = ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) := by
          rw [← Finset.sum_mul, sum_weights_eq_one, one_mul]
  linarith

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (a : ι → ℝ)
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_real {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (a : ι → ℝ)
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_tsum_of_nonneg_le {f : ℕ → ℕ → ℝ} {h g : ℕ → ℝ}
    (hf_nn : ∀ t l, 0 ≤ f t l) (hf_le : ∀ t l, f t l ≤ g l)
    (hh_nn : ∀ l, 0 ≤ h l) (hh_le : ∀ l, h l ≤ g l)
    (hg : Summable g) (htend : ∀ l, Tendsto (fun t ↦ f t l) atTop (𝓝 (h l))) :
    Tendsto (fun t ↦ ∑' l : ℕ, f t l) atTop (𝓝 (∑' l : ℕ, h l)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun L : ℕ ↦ ∑' l : ℕ, g (l + L)) atTop (𝓝 0) := by
    have hsub := hg.tendsto_sum_tsum_nat.const_sub (∑' l : ℕ, g l)
    rw [sub_self] at hsub
    refine hsub.congr fun L ↦ ?_
    have hsplit := hg.sum_add_tsum_nat_add L
    linarith
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
  have hL_lt : ∑' l : ℕ, g (l + L) < ε / 4 := hL L le_rfl
  have hfin : Tendsto (fun t ↦ ∑ l ∈ Finset.range L, f t l) atTop (𝓝 (∑ l ∈ Finset.range L, h l)) :=
    tendsto_finset_sum_real (Finset.range L) (fun l t ↦ f t l) h fun l _ ↦ htend l
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hfin (ε / 4) (by positivity)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hft_sum : Summable (f t) := Summable.of_nonneg_of_le (hf_nn t) (hf_le t) hg
  have hh_sum : Summable h := Summable.of_nonneg_of_le hh_nn hh_le hg
  rw [← hft_sum.sum_add_tsum_nat_add L, ← hh_sum.sum_add_tsum_nat_add L]
  have htail_f : ∑' l : ℕ, f t (l + L) ≤ ∑' l : ℕ, g (l + L) :=
    ((summable_nat_add_iff L).mpr hft_sum).tsum_le_tsum (fun l ↦ hf_le t (l + L))
      ((summable_nat_add_iff L).mpr hg)
  have htail_h : ∑' l : ℕ, h (l + L) ≤ ∑' l : ℕ, g (l + L) :=
    ((summable_nat_add_iff L).mpr hh_sum).tsum_le_tsum (fun l ↦ hh_le (l + L))
      ((summable_nat_add_iff L).mpr hg)
  have htail_f_nn : 0 ≤ ∑' l : ℕ, f t (l + L) := tsum_nonneg fun l ↦ hf_nn t (l + L)
  have htail_h_nn : 0 ≤ ∑' l : ℕ, h (l + L) := tsum_nonneg fun l ↦ hh_nn (l + L)
  have hfin_d := hT t ht
  rw [Real.dist_eq] at hfin_d ⊢
  have htri : |(∑ l ∈ Finset.range L, f t l + ∑' l : ℕ, f t (l + L)) -
      (∑ l ∈ Finset.range L, h l + ∑' l : ℕ, h (l + L))| ≤
      |∑ l ∈ Finset.range L, f t l - ∑ l ∈ Finset.range L, h l| +
        |∑' l : ℕ, f t (l + L) - ∑' l : ℕ, h (l + L)| := by
    rw [show (∑ l ∈ Finset.range L, f t l + ∑' l : ℕ, f t (l + L)) -
        (∑ l ∈ Finset.range L, h l + ∑' l : ℕ, h (l + L)) =
        (∑ l ∈ Finset.range L, f t l - ∑ l ∈ Finset.range L, h l) +
          (∑' l : ℕ, f t (l + L) - ∑' l : ℕ, h (l + L)) by ring]
    exact abs_add_le _ _
  have htail_abs : |∑' l : ℕ, f t (l + L) - ∑' l : ℕ, h (l + L)| ≤ ∑' l : ℕ, g (l + L) := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **Asymptotic upper bound for total progeny probabilities.** Under `OffspringAssumption μ`,
for any root distribution `p ∈ Δ_m`, interior target direction `ρ ∈ Δ_m` (`ρ_i > 0` for all `i`),
and sequence `(n_N)` satisfying `SequenceAssumption nSeq ρ`,
$$\limsup_{N \to \infty} \frac{1}{|\mathbf{n}_N|} \log \mathbb{P}(\mathbf{T} = \mathbf{n}_N)
\le -\Gamma(\rho).$$ -/
theorem limsup_inv_totalSize_mul_log_totalProgenyProb_le {m : ℕ} [NeZero m]
    {μ : Fin m → Fin m → PMF ℕ} (hμ : OffspringAssumption μ)
    (p : StdSimplex ℝ (Fin m)) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i) (nSeq : ℕ → (Fin m → ℕ))
    (hnSeq : SequenceAssumption nSeq ρ) :
    Filter.limsup
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
      Filter.atTop ≤ -rateFunction μ ρ := by
  let a : ℕ → ℝ := fun N ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N))
  have htot_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnSeq.1
  have hinv_zero : Tendsto (fun N : ℕ ↦ 1 / (totalSize (nSeq N) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htot_top
  have hn_pos := eventually_one_le_of_sequenceAssumption hρ_pos hnSeq
  have h0_pos : ∀ i j : Fin m, 0 < (μ i j 0).toReal := fun i j ↦ hμ.2 i j 0
  have hpos1 : ∀ (i j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ i j l).toReal := fun i j l _ ↦ hμ.2 i j l
  have ha_cobounded : atTop.IsCoboundedUnder (· ≤ ·) a := by
    obtain ⟨a₀, a₁, ha₀, ha₁, hlow⟩ := totalProgenyProb_ge_exp_lower hpos1 p
    have hlow_ev : ∀ᶠ N : ℕ in atTop,
        (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁ ≤ a N := by
      filter_upwards [hn_pos, htot_top.eventually_gt_atTop 0] with N hnN htot
      have hlog := Real.log_le_log (mul_pos ha₀ (pow_pos ha₁ _)) (hlow (nSeq N) hnN)
      rw [Real.log_mul ha₀.ne' (pow_pos ha₁ _).ne', Real.log_pow] at hlog
      dsimp only [a]
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (totalSize (nSeq N) : ℝ))
      calc (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁
          = (1 / (totalSize (nSeq N) : ℝ)) *
              (Real.log a₀ + (totalSize (nSeq N) : ℝ) * Real.log a₁) := by field_simp [htot.ne']
        _ ≤ _ := hmul
    have hlim_low : Tendsto
        (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁) atTop
        (𝓝 (0 * Real.log a₀ + Real.log a₁)) := (hinv_zero.mul_const _).add tendsto_const_nhds
    refine ⟨Real.log a₁ - 1, fun b hb ↦ ?_⟩
    have h1 : ∀ᶠ N : ℕ in atTop, Real.log a₁ - 1 ≤ a N := by
      filter_upwards [hlow_ev, hlim_low.eventually
        (eventually_gt_nhds (by linarith : Real.log a₁ - 1 < 0 * Real.log a₀ + Real.log a₁))] with
        N hN1 hN2; linarith
    exact (h1.and hb).exists.elim fun _ h ↦ h.1.trans h.2
  have hpoint_int (lam : Fin m → ℝ)
      (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m,
        Summable fun l : ℕ ↦ (μ i j l).toReal * Real.exp ((lam j + δ) * (l : ℝ))) :
      Filter.limsup a atTop ≤
        -((∑ j : Fin m, lam j * ρ.weights j) -
          ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) := by
    obtain ⟨δ, hδ_pos, hsum_δ⟩ := hδ
    have hsum_m (i j : Fin m) :
        Summable fun l : ℕ ↦ (μ i j l).toReal * Real.exp (lam j * (l : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (hsum_δ i j)
      gcongr; linarith
    obtain ⟨C, _, hC⟩ := totalProgenyProb_le_const_mul_exp_mgf h0_pos p lam ⟨δ, hδ_pos, hsum_δ⟩
    have hC_pos : 0 < C := by
      obtain ⟨N₀, hn₀⟩ := hn_pos.exists
      have hpos0 := totalProgenyProb_pos_of_pos hpos1 p (nSeq N₀) hn₀
      have hle0 := hC (nSeq N₀) hn₀
      have hprod_pos : 0 < Real.exp (-∑ j : Fin m, lam j * (nSeq N₀ j : ℝ)) *
          ∏ k : Fin m, offspringMGF μ k lam ^ (nSeq N₀ k) :=
        mul_pos (Real.exp_pos _)
          (Finset.prod_pos fun k _ ↦ pow_pos (offspringMGF_pos_of_marginal k lam (hsum_m k)) _)
      by_contra hCle; push Not at hCle
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hCle hprod_pos.le; linarith
    let b : ℕ → ℝ := fun N ↦
      (1 / (totalSize (nSeq N) : ℝ)) * Real.log C -
        (∑ j : Fin m, lam j * ((nSeq N j : ℝ) / (totalSize (nSeq N) : ℝ))) +
        ∑ k : Fin m, ((nSeq N k : ℝ) / (totalSize (nSeq N) : ℝ)) * Real.log (offspringMGF μ k lam)
    have ha_le_b : a ≤ᶠ[atTop] b := by
      filter_upwards [hn_pos, htot_top.eventually_gt_atTop 0] with N hnN htot
      have hlog := Real.log_le_log (totalProgenyProb_pos_of_pos hpos1 p (nSeq N) hnN) (hC _ hnN)
      have hmgf_ne (k : Fin m) : offspringMGF μ k lam ^ (nSeq N k) ≠ 0 :=
        (pow_pos (offspringMGF_pos_of_marginal k lam (hsum_m k)) _).ne'
      rw [Real.log_mul (mul_pos hC_pos (Real.exp_pos _)).ne'
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hmgf_ne k),
        Real.log_mul hC_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_prod fun k _ ↦ hmgf_ne k] at hlog
      simp_rw [Real.log_pow] at hlog; dsimp only [a, b]
      refine (mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 1 / (totalSize (nSeq N) : ℝ))).trans_eq ?_
      rw [mul_add, mul_add, sub_eq_add_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [htot.ne']
      · exact Finset.sum_congr rfl fun k _ ↦ by field_simp [htot.ne']
    have hb_lim : Tendsto b atTop
        (𝓝 (-((∑ j : Fin m, lam j * ρ.weights j) -
          ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)))) := by
      have h1 := hinv_zero.mul_const (Real.log C)
      have h2 : Tendsto (fun N ↦ ∑ j : Fin m, lam j * ((nSeq N j : ℝ) / (totalSize (nSeq N) : ℝ)))
          atTop (𝓝 (∑ j : Fin m, lam j * ρ.weights j)) :=
        tendsto_finset_sum_real Finset.univ _ _ fun j _ ↦
          tendsto_const_nhds.mul (tendsto_coord_div_totalSize hnSeq j)
      have h3 : Tendsto
          (fun N ↦ ∑ k : Fin m, ((nSeq N k : ℝ) / (totalSize (nSeq N) : ℝ)) *
            Real.log (offspringMGF μ k lam))
          atTop (𝓝 (∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam))) :=
        tendsto_finset_sum_real Finset.univ _ _ fun k _ ↦
          (tendsto_coord_div_totalSize hnSeq k).mul_const _
      convert (h1.sub h2).add h3 using 2; ring
    exact (Filter.limsup_le_limsup ha_le_b ha_cobounded hb_lim.isBoundedUnder_le).trans_eq
      hb_lim.limsup_eq
  obtain ⟨r, hr_pos, hr_ball⟩ := hμ.1
  have hpoint (lam : Fin m → ℝ)
      (hlam : ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam) :
      Filter.limsup a atTop ≤
        -((∑ j : Fin m, lam j * ρ.weights j) -
          ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) := by
    have hlam_m (k j : Fin m) :
        Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ)) :=
      (summableOffspringMGF_iff_marginal μ k lam).mp (hlam k (hρ_pos k)) j
    let θ : ℕ → ℝ := fun t ↦ 1 - 1 / ((t : ℝ) + 2)
    have hθ_lim : Tendsto θ atTop (𝓝 1) := by
      have h0 : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa [θ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hθ_bounds (t : ℕ) : 0 < θ t ∧ θ t < 1 := by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      constructor
      · have hle : 1 / ((t : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) ht2
        dsimp only [θ]; linarith
      · have hpos : 0 < 1 / ((t : ℝ) + 2) := by positivity
        dsimp only [θ]; linarith
    have hlam_t_bound (t : ℕ) :
        Filter.limsup a atTop ≤
          -((∑ j : Fin m, (θ t * lam j) * ρ.weights j) -
            ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k (fun j ↦ θ t * lam j))) := by
      refine hpoint_int (fun j ↦ θ t * lam j) ?_
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin m ↦ if 0 < lam j then (1 - θ t) * lam j else r / 2)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
        split_ifs with hj
        · exact mul_pos (sub_pos.mpr (hθ_bounds t).2) hj
        · exact half_pos hr_pos
      refine ⟨δ, hδ_pos, fun k j ↦ ?_⟩
      have hδ_le : δ ≤ if 0 < lam j then (1 - θ t) * lam j else r / 2 :=
        Finset.inf'_le (f := fun j : Fin m ↦ if 0 < lam j then (1 - θ t) * lam j else r / 2)
          (Finset.mem_univ j)
      by_cases hj : 0 < lam j
      · simp only [hj, ↓reduceIte] at hδ_le
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (hlam_m k j)
        gcongr; linarith
      · simp only [hj, ↓reduceIte] at hδ_le
        have hj_le : lam j ≤ 0 := not_lt.mp hj
        have htheta_lam_le : θ t * lam j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hθ_bounds t).1.le hj_le
        let v := (WithLp.equiv 2 (Fin m → ℝ)).symm (Pi.single j (r / 2))
        have hv_norm : ‖v‖ < r := by
          have hsq : ‖v‖ ^ 2 = (r / 2) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp [v, Real.norm_eq_abs, sq_abs]
          have hnorm_eq : ‖v‖ = r / 2 := by
            nlinarith [norm_nonneg v, hr_pos]
          linarith
        have hr_sum := hr_ball (Pi.single j (r / 2)) hv_norm k j
        simp only [Pi.single_eq_same] at hr_sum
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hr_sum
        gcongr; linarith
    have hm_t_sum (t : ℕ) (k j : Fin m) :
        Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp ((θ t * lam j) * (l : ℝ)) := by
      by_cases hj : 0 ≤ lam j
      · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) (hlam_m k j)
        gcongr; nlinarith [(hθ_bounds t).2]
      · have hj_lt : lam j ≤ 0 := (not_le.mp hj).le
        have hpmf : Summable fun l : ℕ ↦ (μ k j l).toReal :=
          ENNReal.summable_toReal (by simp [(μ k j).tsum_coe])
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hpmf
        calc (μ k j l).toReal * Real.exp ((θ t * lam j) * (l : ℝ))
            ≤ (μ k j l).toReal * 1 := by
              gcongr; rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (hθ_bounds t).1.le hj_lt) (Nat.cast_nonneg _))
          _ = (μ k j l).toReal := mul_one _
    have hmgf_lim (k : Fin m) :
        Tendsto (fun t : ℕ ↦ offspringMGF μ k (fun j ↦ θ t * lam j)) atTop
          (𝓝 (offspringMGF μ k lam)) := by
      have hmarg_lim (j : Fin m) :
          Tendsto (fun t : ℕ ↦ marginalMGF (μ k j) (θ t * lam j)) atTop
            (𝓝 (marginalMGF (μ k j) (lam j))) := by
        simp_rw [marginalMGF_def]
        by_cases hj : 0 ≤ lam j
        · refine tendsto_tsum_of_nonneg_le
            (fun t l ↦ by positivity)
            (fun t l ↦ by gcongr; nlinarith [(hθ_bounds t).2])
            (fun l ↦ by positivity)
            (fun _ ↦ le_rfl)
            (hlam_m k j)
            fun l ↦ by
              simpa using (tendsto_const_nhds (x := (μ k j l).toReal)).mul
                ((Real.continuous_exp.tendsto _).comp
                  ((hθ_lim.mul_const (lam j)).mul_const (l : ℝ)))
        · have hj_lt : lam j ≤ 0 := (not_le.mp hj).le
          have hpmf : Summable fun l : ℕ ↦ (μ k j l).toReal :=
            ENNReal.summable_toReal (by simp [(μ k j).tsum_coe])
          refine tendsto_tsum_of_nonneg_le
            (fun t l ↦ by positivity)
            (fun t l ↦ by
              calc (μ k j l).toReal * Real.exp (θ t * lam j * (l : ℝ))
                  ≤ (μ k j l).toReal * Real.exp 0 := by
                    gcongr
                    exact mul_nonpos_of_nonpos_of_nonneg
                      (mul_nonpos_of_nonneg_of_nonpos (hθ_bounds t).1.le hj_lt)
                      (Nat.cast_nonneg _)
                _ = (μ k j l).toReal := by simp)
            (fun l ↦ by positivity)
            (fun l ↦ by
              calc (μ k j l).toReal * Real.exp (lam j * (l : ℝ))
                  ≤ (μ k j l).toReal * Real.exp 0 := by
                    gcongr; exact mul_nonpos_of_nonpos_of_nonneg hj_lt (Nat.cast_nonneg _)
                _ = (μ k j l).toReal := by simp)
            hpmf
            fun l ↦ by
              simpa using (tendsto_const_nhds (x := (μ k j l).toReal)).mul
                ((Real.continuous_exp.tendsto _).comp
                  ((hθ_lim.mul_const (lam j)).mul_const (l : ℝ)))
      have hprod_lim :
          Tendsto (fun t : ℕ ↦ ∏ j : Fin m, marginalMGF (μ k j) (θ t * lam j)) atTop
            (𝓝 (∏ j : Fin m, marginalMGF (μ k j) (lam j))) :=
        tendsto_finset_prod_real Finset.univ _ _ fun j _ ↦ hmarg_lim j
      rw [offspringMGF_eq_prod μ k lam (hlam_m k)]
      refine hprod_lim.congr fun t ↦ ?_
      exact (offspringMGF_eq_prod μ k (fun j ↦ θ t * lam j) (hm_t_sum t k)).symm
    have hobj_lim :
        Tendsto (fun t : ℕ ↦
            -((∑ j : Fin m, (θ t * lam j) * ρ.weights j) -
              ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k (fun j ↦ θ t * lam j))))
          atTop
          (𝓝 (-((∑ j : Fin m, lam j * ρ.weights j) -
            ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)))) := by
      have h1 : Tendsto (fun t : ℕ ↦ ∑ j : Fin m, (θ t * lam j) * ρ.weights j) atTop
          (𝓝 (∑ j : Fin m, lam j * ρ.weights j)) :=
        tendsto_finset_sum_real Finset.univ _ _ fun j _ ↦ by
          simpa using ((hθ_lim.mul_const (lam j)).mul_const (ρ.weights j))
      have h2 : Tendsto
          (fun t : ℕ ↦ ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k (fun j ↦ θ t * lam j)))
          atTop (𝓝 (∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam))) :=
        tendsto_finset_sum_real Finset.univ _ _ fun k _ ↦
          tendsto_const_nhds.mul
            ((Real.continuousAt_log
              (offspringMGF_pos_of_marginal k lam (hlam_m k)).ne').tendsto.comp (hmgf_lim k))
      exact (h1.sub h2).neg
    exact ge_of_tendsto hobj_lim (Eventually.of_forall hlam_t_bound)
  rw [rateFunction_def]
  have hne : ((fun lam : Fin m → ℝ ↦
      (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) ''
      {lam : Fin m → ℝ | ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam}).Nonempty :=
    ⟨_, ⟨0, fun k _ ↦ summableOffspringMGF_zero μ k, rfl⟩⟩
  have hsup_le : sSup ((fun lam : Fin m → ℝ ↦
      (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) ''
      {lam : Fin m → ℝ | ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam}) ≤
      -Filter.limsup a atTop := by
    refine csSup_le hne ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have h := hpoint lam hlam
    linarith
  linarith

end Papers.arxiv_2503_22518
