module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar Rahmatullaev, Akbarkhuja
   Tukhtabaev, "Gibbs measure for mixed spins and mixed types model", arXiv:2511.01507,
   https://arxiv.org/abs/2511.01507. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.CoeffList
public import Papers.arxiv_2511_01507.QuarticSturm
public import Papers.arxiv_2511_01507.SubcaseK2

/-!
# Case 2 Analysis on $I_2$, Spurious Pole Removal, and Repaired `k2ti3` Classification

Section 3 Case 2 (`(sys i21)`, Remark `positive`, spurious root `u_3^{(1)}`, lifting of
quartic roots, critical parameter crossings, repaired solution counts for `(sys i21)` across all
13 parameter regimes, exact `I_2 ∩ Fix(W)` TIGM counts, concrete Figures 1–3 witnesses, and
repaired Remark `comp`) of M. Rahmatullaev and A. Tukhtabaev, *"Gibbs measure for mixed spins
and mixed types model"*, `arXiv:2511.01507v1`, formalized under standard Lean axioms.

## Main declarations

* Invariant set $I_2$ and $W$-non-invariance: `i2Vec`, `i2Vec_injective`, `InInvariantI2`,
  `transInvI2Solutions`, `transInvI2Measures`, `operatorW_i2Vec_refPotts_true`,
  `operatorW_i2Vec_mem_I2_iff`, `satisfiesTransInvEq_i2Vec_iff`,
  `counterexample_i2_not_operatorW_invariant`.
* System `(sys i21)` and positive equivalence: `SatisfiesSysI21`, `remark_positive_of_nonneg`,
  `remark_positive`, `caseTwoEq_iff_sysI21`, `sysI21_iff_caseTwoEq`.
* Spurious pole removal and quartic lifting (`q = 3, b = a`): `caseTwoSpuriousPole`,
  `quarticP_eval_spuriousPole_neg`, `u2SqNum_spuriousPole_ne_zero`, `spuriousPole_not_sysI22`,
  `sysI22_u2_unique`, `sysI22_existsUnique_of_quarticP`, `sysI22_of_one`, `sysI22_of_quad`,
  `sysI21_pos_bijection`.
* Critical crossings and parameter ordering: `cross1Poly`, `critCross1`, `critCross1_mem_Ioo`,
  `critB3`, `critB3_mem_Ioo`, `cross2Poly`, `critCross2`, `critCross2_mem_Ioo`,
  `quarticP_quad_rem_id`, `common_quad_quartic_iff`, `crit_ordering`.
* Repaired `k2ti3`, counterexamples, Figures 1–3, and `comp`: `theorem_k2ti3_sysI21`,
  `theorem_k2ti3_fixedPoints_I2`, `counterexample_sysI21_not_compat`,
  `counterexample_k2ti3_discrepancies`, `figures_witnesses_a_3_2_3_5`, `remark_comp_repaired`.

## Source correspondence

`Ising-Potts.tex` (`arXiv:2511.01507` v1, lines 387–693):
invariant set $I_2$, Case 2 Eq. (30), Remark 5, Eqs. (31)–(36),
Figures 1–3, Theorem 4, and Remark 6.
-/

public section

namespace Papers.arxiv_2511_01507

open Finset MeasureTheory ProbabilityTheory Polynomial SimpleGraph

/-! ### Invariant set $I_2$ and non-invariance under operator $W$ -/

section InvariantI2

/-- Parametrization of $I_2$: `1` for $j = q$ (`refPotts q`), `z₁` for $(1, j)$ ($j \ne q$), and
`z₂` for $(-1, j)$ ($j \ne q$). -/
@[expose] def i2Vec {q : ℕ} [NeZero q] (z₁ z₂ : ℝ) (uv : Bool × Fin q) : ℝ :=
  if uv.2 = refPotts q then 1 else if uv.1 then z₁ else z₂

/-- Definitional unfolding of `i2Vec`. -/
theorem i2Vec_def {q : ℕ} [NeZero q] (z₁ z₂ : ℝ) (uv : Bool × Fin q) :
    i2Vec z₁ z₂ uv = if uv.2 = refPotts q then 1 else if uv.1 then z₁ else z₂ := rfl

/-- Evaluating `i2Vec`. -/
@[simp, grind =] theorem i2Vec_apply {q : ℕ} [NeZero q] (z₁ z₂ : ℝ) (uv : Bool × Fin q) :
    i2Vec z₁ z₂ uv = if uv.2 = refPotts q then 1 else if uv.1 then z₁ else z₂ := rfl

/-- On `refSpin q`, `i2Vec z₁ z₂` evaluates to `1`. -/
theorem i2Vec_ref {q : ℕ} [NeZero q] (z₁ z₂ : ℝ) : i2Vec z₁ z₂ (refSpin q) = 1 := by
  rw [i2Vec_def, refSpin_def]; simp

/-- Restricting `i2Vec` to the diagonal `z₁ = z₂ = t` recovers `i1Vec t`. -/
@[simp] theorem i2Vec_diag {q : ℕ} [NeZero q] (t : ℝ) : i2Vec (q := q) t t = i1Vec t := by
  ext ⟨i, j⟩; simp [i2Vec_apply, i1Vec_apply]

/-- When $q \ge 2$, `i2Vec` is injective in `(z₁, z₂)`. -/
theorem i2Vec_injective {q : ℕ} [NeZero q] (hq : 2 ≤ q) {z₁ z₂ z₁' z₂' : ℝ}
    (h : i2Vec (q := q) z₁ z₂ = i2Vec z₁' z₂') : z₁ = z₁' ∧ z₂ = z₂' := by
  let j₀ : Fin q := ⟨0, Nat.lt_of_lt_of_le (by decide) hq⟩
  have hj₀ : j₀ ≠ refPotts q := fun heq ↦ by
    have : (0 : ℕ) = q - 1 := congrArg Fin.val heq; omega
  have ht := congrFun h (true, j₀); have hf := congrFun h (false, j₀)
  simp only [i2Vec_apply, hj₀, ite_false, ite_true, Bool.false_eq_true] at ht hf
  exact ⟨ht, hf⟩

/-- Predicate asserting membership in $I_2$. -/
@[expose] def InInvariantI2 {q : ℕ} [NeZero q] (z : Bool × Fin q → ℝ) : Prop :=
  ∃ z₁ z₂ : ℝ, z = i2Vec z₁ z₂

/-- Definitional unfolding of `InInvariantI2`. -/
theorem inInvariantI2_def {q : ℕ} [NeZero q] (z : Bool × Fin q → ℝ) :
    InInvariantI2 z ↔ ∃ z₁ z₂ : ℝ, z = i2Vec z₁ z₂ := Iff.rfl

/-- Characterization of `InInvariantI2`. -/
theorem inInvariantI2_iff {q : ℕ} [NeZero q] (z : Bool × Fin q → ℝ) :
    InInvariantI2 z ↔ ∃ z₁ z₂ : ℝ, z = i2Vec z₁ z₂ := Iff.rfl

/-- Every vector in $I_1$ lies in $I_2$. -/
theorem inInvariantI1_subset_inInvariantI2 {q : ℕ} [NeZero q] {z : Bool × Fin q → ℝ}
    (hz : InInvariantI1 z) : InInvariantI2 z := by
  obtain ⟨t, rfl⟩ := hz; exact ⟨t, t, (i2Vec_diag t).symm⟩

/-- Set of solutions to `SatisfiesTransInvEq` lying in $I_2$. -/
@[expose] def transInvI2Solutions (k q : ℕ) [NeZero q] (θ_I θ_P α : ℝ) :
    Set (Bool × Fin q → ℝ) := {z | InInvariantI2 z ∧ SatisfiesTransInvEq k θ_I θ_P α z}

/-- Set of TIGMs on `RegularTreeVertex (k + 1)` arising from $I_2$-solutions. -/
@[expose] noncomputable def transInvI2Measures (k q : ℕ) [NeZero q] (J_I₀ J_P₀ α β : ℝ) :
    Set (Measure (RegularTreeVertex (k + 1) → Bool × Fin q)) :=
  {μ | ∃ (z : Bool × Fin q → ℝ)
    (hz : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z),
    InInvariantI2 z ∧ μ = transInvMeasure J_I₀ J_P₀ α β hz}

private lemma operatorW_i2Vec_den_eq {q : ℕ} [NeZero q] (θ_I θ_P α z₁ z₂ : ℝ) :
    ∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * i2Vec z₁ z₂ (true, v) + θ_I ^ α * i2Vec z₁ z₂ (false, v)) +
      θ_P ^ (1 - α) * (θ_I ^ (-α) * i2Vec z₁ z₂ (true, refPotts q) + θ_I ^ α) =
      ((q : ℝ) - 1) * (θ_I ^ (-α) * z₁ + θ_I ^ α * z₂) +
        θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)) := by
  have ht : ∀ v ∈ Finset.univ.erase (refPotts q),
      θ_I ^ (-α) * i2Vec z₁ z₂ (true, v) + θ_I ^ α * i2Vec z₁ z₂ (false, v) =
        θ_I ^ (-α) * z₁ + θ_I ^ α * z₂ := fun v hv ↦ by
    simp only [i2Vec_apply, Finset.ne_of_mem_erase hv, ite_false, ite_true, Bool.false_eq_true]
  rw [Finset.sum_congr rfl ht, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub (NeZero.pos q), Nat.cast_one]
  simp only [i2Vec_apply, ite_true, mul_one]; ring

private lemma operatorW_i2Vec_sum_eq {q : ℕ} [NeZero q] (θ_I : ℝ) (α z₁ z₂ : ℝ) (i : Bool) :
    ∑ v : Fin q, (θ_I ^ (α * isingSpin i) * i2Vec z₁ z₂ (true, v) +
        θ_I ^ (-(α * isingSpin i)) * i2Vec z₁ z₂ (false, v)) =
      ((q : ℝ) - 1) * (θ_I ^ (α * isingSpin i) * z₁ + θ_I ^ (-(α * isingSpin i)) * z₂) +
        (θ_I ^ α + θ_I ^ (-α)) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (refPotts q))]
  have ht : ∀ v ∈ Finset.univ.erase (refPotts q),
      θ_I ^ (α * isingSpin i) * i2Vec z₁ z₂ (true, v) +
        θ_I ^ (-(α * isingSpin i)) * i2Vec z₁ z₂ (false, v) =
        θ_I ^ (α * isingSpin i) * z₁ + θ_I ^ (-(α * isingSpin i)) * z₂ := fun v hv ↦ by
    simp only [i2Vec_apply, Finset.ne_of_mem_erase hv, ite_false, ite_true, Bool.false_eq_true]
  rw [Finset.sum_congr rfl ht, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub (NeZero.pos q), Nat.cast_one]
  simp only [i2Vec_apply, ite_true, mul_one]
  cases i <;> simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg_one, neg_neg] <;> ring

/-- Exact evaluation of `operatorW` on `i2Vec z₁ z₂` at the `(1, q)` coordinate
`(true, refPotts q)`. -/
theorem operatorW_i2Vec_refPotts_true {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α z₁ z₂ : ℝ) :
    operatorW k θ_I θ_P α (i2Vec (q := q) z₁ z₂) (true, refPotts q) =
      (((q - 1) * (θ_I ^ α * z₁ + θ_I ^ (-α) * z₂) +
          θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α))) /
        ((q - 1) * (θ_I ^ (-α) * z₁ + θ_I ^ α * z₂) +
          θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)))) ^ k := by
  rw [operatorW_def, operatorW_i2Vec_den_eq, operatorW_i2Vec_sum_eq]
  simp only [isingSpin_true, mul_one, i2Vec_apply, ite_true]; congr 1; congr 1; ring

/-- Exact evaluation of `operatorW` on `i2Vec z₁ z₂` at all non-reference Potts spins
`j ≠ refPotts q`. -/
theorem operatorW_i2Vec_nonRef {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α z₁ z₂ : ℝ)
    (i : Bool) {j : Fin q} (hj : j ≠ refPotts q) :
    operatorW k θ_I θ_P α (i2Vec (q := q) z₁ z₂) (i, j) =
      (((θ_I ^ (α * isingSpin i) * z₁ + θ_I ^ (-(α * isingSpin i)) * z₂) *
            (q + θ_P ^ (1 - α) - 2) + (θ_I ^ α + θ_I ^ (-α))) /
        ((θ_I ^ (-α) * z₁ + θ_I ^ α * z₂) * (q - 1) +
            θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)))) ^ k := by
  rw [operatorW_def, operatorW_i2Vec_den_eq, operatorW_i2Vec_sum_eq]
  simp only [i2Vec_apply, hj, ite_false, ite_true, Bool.false_eq_true]
  congr 1; congr 1 <;> ring

/-- Exact criterion for $W(z) \in I_2$ when $z = \mathrm{i2Vec}\,z_1\,z_2$ has positive entries:
$W(z) \in I_2 \iff \theta_I^\alpha = 1 \lor z_1 = z_2$. -/
theorem operatorW_i2Vec_mem_I2_iff {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q)
    {θ_I θ_P z₁ z₂ : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (α : ℝ) :
    InInvariantI2 (operatorW k θ_I θ_P α (i2Vec (q := q) z₁ z₂)) ↔
      θ_I ^ α = 1 ∨ z₁ = z₂ := by
  let a := θ_I ^ α; let b := θ_P ^ (1 - α)
  have ha : 0 < a := Real.rpow_pos_of_pos hθI α
  have hna : θ_I ^ (-α) = a⁻¹ := Real.rpow_neg hθI.le α
  have hb : 0 < b := Real.rpow_pos_of_pos hθP (1 - α)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hden : 0 < ((q : ℝ) - 1) * (θ_I ^ (-α) * z₁ + θ_I ^ α * z₂) +
      θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)) := by
    have : 0 < θ_I ^ (-α) := Real.rpow_pos_of_pos hθI (-α)
    have : 0 < θ_I ^ α := ha; have : 0 < θ_P ^ (1 - α) := hb; positivity
  have hnum : 0 < ((q : ℝ) - 1) * (θ_I ^ α * z₁ + θ_I ^ (-α) * z₂) +
      θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)) := by
    have : 0 < θ_I ^ (-α) := Real.rpow_pos_of_pos hθI (-α)
    have : 0 < θ_I ^ α := ha; have : 0 < θ_P ^ (1 - α) := hb; positivity
  have hzpos : ∀ uv : Bool × Fin q, 0 < i2Vec z₁ z₂ uv := fun uv ↦ by
    simp only [i2Vec_apply]; split_ifs <;> first | exact one_pos | exact hz₁ | exact hz₂
  let j₀ : Fin q := ⟨0, Nat.lt_of_lt_of_le (by decide) hq⟩
  have hj₀ : j₀ ≠ refPotts q := fun heq ↦ by
    have : (0 : ℕ) = q - 1 := congrArg Fin.val heq; omega
  refine ⟨fun ⟨w₁, w₂, hw⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · have hq1_eq := congrFun hw (true, refPotts q)
    rw [operatorW_i2Vec_refPotts_true, i2Vec_apply] at hq1_eq
    simp only [ite_true] at hq1_eq
    have hpow1 : (((q : ℝ) - 1) * (θ_I ^ α * z₁ + θ_I ^ (-α) * z₂) +
          θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α))) /
        (((q : ℝ) - 1) * (θ_I ^ (-α) * z₁ + θ_I ^ α * z₂) +
          θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α))) = 1 :=
      (pow_eq_one_iff_of_nonneg (div_pos hnum hden).le (by omega)).mp hq1_eq
    have hdiff : ((q : ℝ) - 1) * ((a - a⁻¹) * (z₁ - z₂)) = 0 := by
      have hnd := (div_eq_one_iff_eq hden.ne').mp hpow1
      change ((q : ℝ) - 1) * (a * z₁ + θ_I ^ (-α) * z₂) + _ =
        ((q : ℝ) - 1) * (θ_I ^ (-α) * z₁ + a * z₂) + _ at hnd
      rw [hna] at hnd; linarith
    have hfac := (mul_eq_zero.mp hdiff).resolve_left hq1.ne'
    rcases mul_eq_zero.mp hfac with ha0 | hz0
    · left
      have hm : (a - 1) * (a + 1) = 0 := by
        have := congrArg (· * a) ha0; rw [sub_mul, inv_mul_cancel₀ ha.ne', zero_mul] at this
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by linarith))
    · right; exact sub_eq_zero.mp hz0
  · refine ⟨operatorW k θ_I θ_P α (i2Vec z₁ z₂) (true, j₀),
      operatorW k θ_I θ_P α (i2Vec z₁ z₂) (false, j₀), ?_⟩
    ext ⟨i, j⟩
    by_cases hj : j = refPotts q
    · subst hj; cases i
      · rw [show (false, refPotts q) = refSpin q from rfl,
          operatorW_ref k hθI hθP hzpos (i2Vec_ref z₁ z₂), i2Vec_ref]
      · simp only [i2Vec_apply, ite_true]
        rw [operatorW_i2Vec_refPotts_true]
        have hnd : ((q : ℝ) - 1) * (θ_I ^ α * z₁ + θ_I ^ (-α) * z₂) +
            θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)) =
            ((q : ℝ) - 1) * (θ_I ^ (-α) * z₁ + θ_I ^ α * z₂) +
              θ_P ^ (1 - α) * (θ_I ^ α + θ_I ^ (-α)) := by
          rcases hcond with ha1 | hz12
          · have ha_eq : a = 1 := ha1
            have hna1 : θ_I ^ (-α) = 1 := by rw [hna, ha_eq, inv_one]
            rw [ha1, hna1]
          · rw [hz12]; ring
        rw [hnd, div_self hden.ne', one_pow]
    · simp only [i2Vec_apply, hj, ite_false]
      rw [operatorW_i2Vec_nonRef k θ_I θ_P α z₁ z₂ i hj,
        operatorW_i2Vec_nonRef k θ_I θ_P α z₁ z₂ true hj₀,
        operatorW_i2Vec_nonRef k θ_I θ_P α z₁ z₂ false hj₀]
      cases i <;> rfl

/-- When `θ_I ^ α ≠ 1`, a vector `i2Vec z₁ z₂` solves `SatisfiesTransInvEq` iff `z₁ = z₂` and
`i1Vec z₁` solves `SatisfiesTransInvEq`. -/
theorem satisfiesTransInvEq_i2Vec_iff {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q)
    {θ_I θ_P α : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P) (ha : θ_I ^ α ≠ 1) (z₁ z₂ : ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α (i2Vec (q := q) z₁ z₂) ↔
      z₁ = z₂ ∧ SatisfiesTransInvEq k θ_I θ_P α (i1Vec (q := q) z₁) := by
  let j₀ : Fin q := ⟨0, Nat.lt_of_lt_of_le (by decide) hq⟩
  have hj₀ : j₀ ≠ refPotts q := fun heq ↦ by
    have : (0 : ℕ) = q - 1 := congrArg Fin.val heq; omega
  refine ⟨fun h ↦ ?_, fun ⟨hz, h1⟩ ↦ ?_⟩
  · have hz₁ : 0 < z₁ := by simpa [i2Vec_apply, hj₀] using h.1 (true, j₀)
    have hz₂ : 0 < z₂ := by simpa [i2Vec_apply, hj₀] using h.1 (false, j₀)
    have hfix : operatorW k θ_I θ_P α (i2Vec (q := q) z₁ z₂) = i2Vec z₁ z₂ :=
      funext fun uv ↦ (h.2.2 uv).symm
    have hmem : InInvariantI2 (operatorW k θ_I θ_P α (i2Vec (q := q) z₁ z₂)) :=
      ⟨z₁, z₂, hfix⟩
    have hz12 : z₁ = z₂ :=
      ((operatorW_i2Vec_mem_I2_iff hk hq hθI hθP hz₁ hz₂ α).mp hmem).resolve_left ha
    refine ⟨hz12, ?_⟩; rwa [← hz12, i2Vec_diag] at h
  · rw [← hz, i2Vec_diag]; exact h1

/-- Whenever `k ≥ 1, q ≥ 2, θ_I > 0, θ_P > 0, θ_I ^ α ≠ 1`, the fixed-point set in $I_2$
collapses to the fixed-point set in $I_1$. -/
theorem transInvI2Solutions_eq_transInvI1Solutions {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q)
    {θ_I θ_P α : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P) (ha : θ_I ^ α ≠ 1) :
    transInvI2Solutions k q θ_I θ_P α = transInvI1Solutions k q θ_I θ_P α := by
  ext z
  refine ⟨?_, fun ⟨hi, hz⟩ ↦ ⟨inInvariantI1_subset_inInvariantI2 hi, hz⟩⟩
  rintro ⟨⟨z₁, z₂, rfl⟩, hz⟩
  obtain ⟨hz12, h1⟩ := (satisfiesTransInvEq_i2Vec_iff hk hq hθI hθP ha z₁ z₂).mp hz
  rw [← hz12, i2Vec_diag]; exact ⟨⟨z₁, rfl⟩, h1⟩

/-- Correspondingly, when `Real.exp (β * J_I₀) ^ α ≠ 1`, `transInvI2Measures` equals
`transInvI1Measures`. -/
theorem transInvI2Measures_eq_transInvI1Measures {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q)
    (J_I₀ J_P₀ α β : ℝ) (ha : Real.exp (β * J_I₀) ^ α ≠ 1) :
    transInvI2Measures k q J_I₀ J_P₀ α β = transInvI1Measures k q J_I₀ J_P₀ α β := by
  ext μ
  refine ⟨fun ⟨z, hz, hi2, hμ⟩ ↦ ?_, fun ⟨z, hz, hi1, hμ⟩ ↦
    ⟨z, hz, inInvariantI1_subset_inInvariantI2 hi1, hμ⟩⟩
  have hmem : z ∈ transInvI2Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α :=
    ⟨hi2, hz⟩
  rw [transInvI2Solutions_eq_transInvI1Solutions hk hq (Real.exp_pos _) (Real.exp_pos _) ha] at hmem
  exact ⟨z, hz, hmem.1, hμ⟩

/-- Explicit counterexample showing $I_2$ is not invariant under $W$: at
`k = 2, q = 3, α = 1/2, θ_I = 4, θ_P = 4, z₁ = 1, z₂ = 4`, `W(i2Vec 1 4) ∉ I₂`. -/
theorem counterexample_i2_not_operatorW_invariant :
    ¬ InInvariantI2 (operatorW 2 4 4 (1 / 2) (i2Vec (q := 3) 1 4)) := by
  rw [operatorW_i2Vec_mem_I2_iff (by decide) (by decide) (by norm_num) (by norm_num)
    one_pos (by norm_num) (1 / 2)]
  push Not; refine ⟨?_, by norm_num⟩
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end InvariantI2

/-! ### System `(sys i21)`, Remark `positive`, and equivalence with `(sys i22)` -/

section SysI21AndPositive

/-- System `(sys i21)` on $I_2$ for $k = 2$ in parameters $a = \theta_I^\alpha$,
$b = \theta_P^{1-\alpha}$, and $q$. -/
@[expose] def SatisfiesSysI21 (q : ℕ) (a b z₁ z₂ : ℝ) : Prop :=
  z₁ = (((a * z₁ + a⁻¹ * z₂) * (q + b - 2) + (a + a⁻¹)) /
      ((a⁻¹ * z₁ + a * z₂) * (q - 1) + b * (a + a⁻¹))) ^ 2 ∧
  z₂ = (((a⁻¹ * z₁ + a * z₂) * (q + b - 2) + (a + a⁻¹)) /
      ((a⁻¹ * z₁ + a * z₂) * (q - 1) + b * (a + a⁻¹))) ^ 2

/-- Definitional unfolding of `SatisfiesSysI21`. -/
theorem satisfiesSysI21_def (q : ℕ) (a b z₁ z₂ : ℝ) :
    SatisfiesSysI21 q a b z₁ z₂ ↔
      z₁ = (((a * z₁ + a⁻¹ * z₂) * (q + b - 2) + (a + a⁻¹)) /
          ((a⁻¹ * z₁ + a * z₂) * (q - 1) + b * (a + a⁻¹))) ^ 2 ∧
      z₂ = (((a⁻¹ * z₁ + a * z₂) * (q + b - 2) + (a + a⁻¹)) /
          ((a⁻¹ * z₁ + a * z₂) * (q - 1) + b * (a + a⁻¹))) ^ 2 := Iff.rfl

/-- Characterization of `SatisfiesSysI21`. -/
theorem satisfiesSysI21_iff (q : ℕ) (a b z₁ z₂ : ℝ) :
    SatisfiesSysI21 q a b z₁ z₂ ↔
      z₁ = (((a * z₁ + a⁻¹ * z₂) * (q + b - 2) + (a + a⁻¹)) /
          ((a⁻¹ * z₁ + a * z₂) * (q - 1) + b * (a + a⁻¹))) ^ 2 ∧
      z₂ = (((a⁻¹ * z₁ + a * z₂) * (q + b - 2) + (a + a⁻¹)) /
          ((a⁻¹ * z₁ + a * z₂) * (q - 1) + b * (a + a⁻¹))) ^ 2 := Iff.rfl

private lemma sysI21_parts_pos {q : ℕ} (hq : 2 ≤ q) {a b z₁ z₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    0 < (a⁻¹ * z₁ + a * z₂) * ((q : ℝ) - 1) + b * (a + a⁻¹) ∧
      0 < (a * z₁ + a⁻¹ * z₂) * ((q : ℝ) + b - 2) + (a + a⁻¹) ∧
      0 < (a⁻¹ * z₁ + a * z₂) * ((q : ℝ) + b - 2) + (a + a⁻¹) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hqb : (0 : ℝ) < (q : ℝ) + b - 2 := by linarith
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Any nonnegative solution `(z₁, z₂)` of `(sys i21)` with `2 ≤ q, 0 < a, 0 < b` is strictly
positive (`0 < z₁ ∧ 0 < z₂`). -/
theorem remark_positive_of_nonneg {q : ℕ} (hq : 2 ≤ q) {a b z₁ z₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (h : SatisfiesSysI21 q a b z₁ z₂) : 0 < z₁ ∧ 0 < z₂ := by
  obtain ⟨hden, hn1, hn2⟩ := sysI21_parts_pos hq ha hb hz₁ hz₂
  rw [satisfiesSysI21_def] at h
  exact ⟨h.1 ▸ pow_pos (div_pos hn1 hden) 2, h.2 ▸ pow_pos (div_pos hn2 hden) 2⟩

/-- Remark (`positive`): every real solution `(z₁, z₂)` of `(sys i21)` is strictly positive when
`2 ≤ q, 0 < a, 0 < b` (since both right-hand sides are squares, hence automatically nonnegative).
-/
theorem remark_positive {q : ℕ} (hq : 2 ≤ q) {a b z₁ z₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : SatisfiesSysI21 q a b z₁ z₂) : 0 < z₁ ∧ 0 < z₂ :=
  remark_positive_of_nonneg hq ha hb (h.1 ▸ sq_nonneg _) (h.2 ▸ sq_nonneg _) h

/-- Under $z_1 = u_1^2, z_2 = u_2^2$ with $u_1, u_2 > 0$, `(sys i21)` is equivalent to the
reduced system `caseTwoEq1` / `caseTwoEq2`. -/
theorem caseTwoEq_iff_sysI21 {q : ℕ} (hq : 2 ≤ q) {a b u₁ u₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    SatisfiesSysI21 q a b (u₁ ^ 2) (u₂ ^ 2) ↔
      caseTwoEq1 u₁ u₂ a b q ∧ caseTwoEq2 u₁ u₂ a b q := by
  obtain ⟨hden, hn1, hn2⟩ := sysI21_parts_pos hq ha hb (sq_nonneg u₁) (sq_nonneg u₂)
  rw [satisfiesSysI21_def, caseTwoEq1_def, caseTwoEq2_def]
  exact and_congr
    (by rw [sq_eq_sq₀ hu₁.le (div_pos hn1 hden).le, eq_div_iff hden.ne'])
    (by rw [sq_eq_sq₀ hu₂.le (div_pos hn2 hden).le, eq_div_iff hden.ne'])

/-- Inverse square-root equivalence between positive solutions `(z₁, z₂)` of `(sys i21)` and
positive solutions `(u₁, u₂)` of `caseTwoEq1` / `caseTwoEq2`. -/
theorem sysI21_iff_caseTwoEq {q : ℕ} (hq : 2 ≤ q) {a b z₁ z₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    SatisfiesSysI21 q a b z₁ z₂ ↔
      caseTwoEq1 (Real.sqrt z₁) (Real.sqrt z₂) a b q ∧
        caseTwoEq2 (Real.sqrt z₁) (Real.sqrt z₂) a b q := by
  simpa only [Real.sq_sqrt hz₁.le, Real.sq_sqrt hz₂.le] using
    caseTwoEq_iff_sysI21 hq ha hb (Real.sqrt_pos.mpr hz₁) (Real.sqrt_pos.mpr hz₂)

end SysI21AndPositive

/-! ### Spurious pole `u_3^{(1)}` and lifting positive roots of `quarticP a` -/

section SpuriousPoleAndLifting

/-- Spurious pole `u_3^{(1)} = (b + q - 2) / (a² (q - 1))` arising from the denominator
`u2SqDen` in `(sys i23)`. -/
@[expose] noncomputable def caseTwoSpuriousPole (a b : ℝ) (q : ℕ) : ℝ :=
  (b + (q : ℝ) - 2) / (a ^ 2 * ((q : ℝ) - 1))

/-- Definitional unfolding of `caseTwoSpuriousPole`. -/
theorem caseTwoSpuriousPole_def (a b : ℝ) (q : ℕ) :
    caseTwoSpuriousPole a b q = (b + (q : ℝ) - 2) / (a ^ 2 * ((q : ℝ) - 1)) := rfl

/-- Specialization of `caseTwoSpuriousPole` at `q = 3, b = a`. -/
theorem caseTwoSpuriousPole_three (a : ℝ) :
    caseTwoSpuriousPole a a 3 = (a + 1) / (2 * a ^ 2) := by
  rw [caseTwoSpuriousPole_def]; norm_num; ring

private lemma u2SqNum_eq (u₁ a b q : ℝ) :
    u2SqNum u₁ a b q =
      -(q - 1) * u₁ ^ 3 + a ^ 2 * (q + b - 2) * u₁ ^ 2 - (a ^ 2 + 1) * b * u₁ + (a ^ 2 + 1) :=
  rfl

private lemma u2SqDen_eq (u₁ a b q : ℝ) :
    u2SqDen u₁ a b q = a ^ 2 * (q - 1) * u₁ - (q + b - 2) :=
  rfl

/-- At `u₁ = (a + 1) / (2 * a²)`, `(quarticP a).eval u₁ < 0` for all `a > 0`. -/
theorem quarticP_eval_spuriousPole_neg {a : ℝ} (ha : 0 < a) :
    (quarticP a).eval ((a + 1) / (2 * a ^ 2)) < 0 := by
  have hid : 16 * a ^ 8 * (quarticP a).eval ((a + 1) / (2 * a ^ 2)) =
      -4 - 32 * a - 116 * a ^ 2 - 256 * a ^ 3 - 392 * a ^ 4 - 464 * a ^ 5 -
        456 * a ^ 6 - 368 * a ^ 7 - 244 * a ^ 8 - 144 * a ^ 9 - 84 * a ^ 10 -
        16 * a ^ 11 - 16 * a ^ 12 := by
    rw [eval_quarticP]; field_simp [ha.ne']; ring
  have h16 : 0 < 16 * a ^ 8 := by positivity
  have hneg : 16 * a ^ 8 * (quarticP a).eval ((a + 1) / (2 * a ^ 2)) < 0 := by
    rw [hid]; nlinarith [pow_pos ha 2, pow_pos ha 4, pow_pos ha 6, pow_pos ha 8, pow_pos ha 10,
      pow_pos ha 12, pow_pos ha 3, pow_pos ha 5, pow_pos ha 7, pow_pos ha 9, pow_pos ha 11]
  nlinarith

/-- At `u₁ = (a + 1) / (2 * a²)`, the numerator `u2SqNum` is nonzero whenever `a > 0, a ≠ 1`. -/
theorem u2SqNum_spuriousPole_ne_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    u2SqNum ((a + 1) / (2 * a ^ 2)) a a 3 ≠ 0 := by
  have hid : 4 * a ^ 6 * u2SqNum ((a + 1) / (2 * a ^ 2)) a a 3 =
      (a - 1) * (1 + 4 * a + 7 * a ^ 2 + 8 * a ^ 3 + 7 * a ^ 4 + 6 * a ^ 5 +
        a ^ 6 + 2 * a ^ 7) := by
    rw [u2SqNum_eq]; field_simp [ha.ne']; ring
  have hpos : 0 < 1 + 4 * a + 7 * a ^ 2 + 8 * a ^ 3 + 7 * a ^ 4 + 6 * a ^ 5 +
      a ^ 6 + 2 * a ^ 7 := by positivity
  intro h0; rw [h0, mul_zero] at hid
  rcases mul_eq_zero.mp hid.symm with h | h
  · exact ha1 (sub_eq_zero.mp h)
  · linarith

/-- The spurious root `u_3^{(1)} = (a + 1) / (2 * a²)` never solves `caseTwoEq1` for
`0 < a, a ≠ 1`. -/
theorem spuriousPole_not_sysI22 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (u₂ : ℝ) :
    ¬ caseTwoEq1 ((a + 1) / (2 * a ^ 2)) u₂ a a 3 := by
  intro h1
  have hmul := caseTwo_u2Sq_mul_den ha.ne' h1
  have hden : u2SqDen ((a + 1) / (2 * a ^ 2)) a a 3 = 0 := by
    rw [u2SqDen_eq]; norm_num; field_simp [ha.ne']; ring
  rw [hden, mul_zero] at hmul
  exact u2SqNum_spuriousPole_ne_zero ha ha1 hmul.symm

/-- For `0 < a, a ≠ 1`, every positive-`u₂` solution of `caseTwoEq1 u₁ u₂ a a 3` has
nonzero denominator `u2SqDen u₁ a a 3` and unique coordinate `u₂ = √(u2SqFormula u₁ a a 3)`. -/
theorem sysI22_u2_unique {a u₁ u₂ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hu₂ : 0 < u₂)
    (h1 : caseTwoEq1 u₁ u₂ a a 3) :
    u2SqDen u₁ a a 3 ≠ 0 ∧ u₂ = Real.sqrt (u2SqFormula u₁ a a 3) := by
  have hden : u2SqDen u₁ a a 3 ≠ 0 := fun h0 ↦ by
    have hu : u₁ = (a + 1) / (2 * a ^ 2) := by
      rw [u2SqDen_eq] at h0; norm_num at h0
      exact eq_div_of_mul_eq (by positivity) (by linarith)
    exact spuriousPole_not_sysI22 ha ha1 u₂ (hu ▸ h1)
  exact ⟨hden, by rw [← caseTwo_u2Sq_eq ha.ne' h1 hden, Real.sqrt_sq hu₂.le]⟩

/-- Every real root `u₁` of `quarticP a` (`0 < a, a ≠ 1`) lifts to a unique `u₂ > 0`
satisfying `(caseTwoEq1, caseTwoEq2)` at `b = a, q = 3`. -/
theorem sysI22_existsUnique_of_quarticP {a u₁ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hP : (quarticP a).eval u₁ = 0) :
    ∃! u₂ : ℝ, 0 < u₂ ∧ caseTwoEq1 u₁ u₂ a a 3 ∧ caseTwoEq2 u₁ u₂ a a 3 := by
  let num := u2SqNum u₁ a a 3; let den := u2SqDen u₁ a a 3
  let L := ((a ^ 2 - 1) * ((3 : ℝ) + a - 2) * u₁ ^ 2 - a ^ 2 * a * u₁ + a ^ 2) *
    ((3 : ℝ) - 1) + a * den
  let R := ((a ^ 2 - 1) * ((3 : ℝ) + a - 2) * u₁ ^ 2 - a ^ 2 * a * u₁ + a ^ 2) *
    ((3 : ℝ) + a - 2) + den
  have hden : den ≠ 0 := fun h0 ↦ by
    have hu : u₁ = (a + 1) / (2 * a ^ 2) := by
      dsimp only [den] at h0; rw [u2SqDen_eq] at h0; norm_num at h0
      exact eq_div_of_mul_eq (by positivity) (by linarith)
    rw [hu] at hP; exact (quarticP_eval_spuriousPole_neg ha).ne hP
  have hL_fac : L = (a - 1) * (2 * (a + 1) ^ 2 * u₁ ^ 2 + a) := by
    dsimp only [L, den]; rw [u2SqDen_eq]; ring
  have hL : L ≠ 0 := by
    rw [hL_fac]; exact mul_ne_zero (sub_ne_zero.mpr ha1) (by positivity)
  have hid : num * L ^ 2 - den * R ^ 2 = 0 := by
    have h := caseTwo_elimination_identity u₁ a a 3
    change num * L ^ 2 - den * R ^ 2 =
      -(u₁ - 1) * (-((3 : ℝ) - 1) * u₁ ^ 2 + (a - 1) * u₁ - 1) * caseTwoF u₁ a a 3 at h
    rw [caseTwoF_eq_mul_quarticP, hP, mul_zero, mul_zero] at h; exact h
  let u₂ : ℝ := R / L
  have hsq_den : u₂ ^ 2 * den = num := by
    dsimp only [u₂]; rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hL)]
    linarith [hid]
  have hc1 : caseTwoEq1 u₁ u₂ a a 3 := by
    rw [caseTwoEq1_def]
    have hdiff : u₁ * ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * ((3 : ℝ) - 1) + a * (a + a⁻¹)) -
        ((a * u₁ ^ 2 + a⁻¹ * u₂ ^ 2) * ((3 : ℝ) + a - 2) + (a + a⁻¹)) =
        a⁻¹ * (u₂ ^ 2 * den - num) := by
      dsimp only [den, num]; rw [u2SqDen_eq, u2SqNum_eq]; field_simp [ha.ne']; ring
    rw [← sub_eq_zero, hdiff, hsq_den, sub_self, mul_zero]
  let L0 := (u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * ((3 : ℝ) - 1) + a * (a ^ 2 + 1)
  let R0 := (u₁ ^ 2 + a ^ 2 * u₂ ^ 2) * ((3 : ℝ) + a - 2) + (a ^ 2 + 1)
  have hL0_pos : 0 < L0 := by dsimp only [L0]; norm_num; positivity
  have hR0_pos : 0 < R0 := by
    have ha2 : 0 < (3 : ℝ) + a - 2 := by linarith
    dsimp only [R0]; positivity
  have hden_eq : u₂ ^ 2 * (a ^ 2 * ((3 : ℝ) - 1) * u₁ - ((3 : ℝ) + a - 2)) =
      -((3 : ℝ) - 1) * u₁ ^ 3 + a ^ 2 * ((3 : ℝ) + a - 2) * u₁ ^ 2 -
        (a ^ 2 + 1) * a * u₁ + (a ^ 2 + 1) := by
    simpa only [den, num, u2SqDen_eq, u2SqNum_eq] using hsq_den
  have hL0 : den * L0 = (a ^ 2 + 1) * L := by
    dsimp only [L0, L, den]; rw [u2SqDen_eq]; linear_combination (a ^ 2 * ((3 : ℝ) - 1)) * hden_eq
  have hR0 : den * R0 = (a ^ 2 + 1) * R := by
    dsimp only [R0, R, den]; rw [u2SqDen_eq]
    linear_combination (a ^ 2 * ((3 : ℝ) + a - 2)) * hden_eq
  have huL0 : u₂ * L0 = R0 := by
    apply mul_left_cancel₀ hden
    have huL : u₂ * L = R := div_mul_cancel₀ R hL
    calc den * (u₂ * L0) = u₂ * (den * L0) := by ring
      _ = (a ^ 2 + 1) * (u₂ * L) := by rw [hL0]; ring
      _ = (a ^ 2 + 1) * R := by rw [huL]
      _ = den * R0 := hR0.symm
  have hc2 : caseTwoEq2 u₁ u₂ a a 3 := by
    rw [caseTwoEq2_def]
    have hdiff : u₂ * ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * ((3 : ℝ) - 1) + a * (a + a⁻¹)) -
        ((a⁻¹ * u₁ ^ 2 + a * u₂ ^ 2) * ((3 : ℝ) + a - 2) + (a + a⁻¹)) =
        a⁻¹ * (u₂ * L0 - R0) := by
      dsimp only [L0, R0]; field_simp [ha.ne']
    rw [← sub_eq_zero, hdiff, huL0, sub_self, mul_zero]
  have hu2_pos : 0 < u₂ := by
    rw [show u₂ = R0 / L0 from (eq_div_iff hL0_pos.ne').mpr huL0]
    exact div_pos hR0_pos hL0_pos
  refine ⟨u₂, ⟨hu2_pos, hc1, hc2⟩, fun u₂' ⟨hu₂'_pos, hc1', _⟩ ↦ ?_⟩
  rw [(sysI22_u2_unique ha ha1 hu₂'_pos hc1').2, (sysI22_u2_unique ha ha1 hu2_pos hc1).2]

/-- The trivial branch `(u₁, u₂) = (1, 1)` always solves `caseTwoEq1` and `caseTwoEq2`. -/
theorem sysI22_of_one {a : ℝ} (ha : a ≠ 0) :
    caseTwoEq1 1 1 a a 3 ∧ caseTwoEq2 1 1 a a 3 := by
  refine ⟨?_, ?_⟩ <;> [rw [caseTwoEq1_def]; rw [caseTwoEq2_def]] <;> field_simp [ha] <;> ring

/-- Every root of `-2 * u₁² + (a - 1) * u₁ - 1 = 0` yields a diagonal solution `(u₁, u₁)`
of `(caseTwoEq1, caseTwoEq2)` at `b = a, q = 3`. -/
theorem sysI22_of_quad {a u₁ : ℝ} (ha : a ≠ 0) (hq : -2 * u₁ ^ 2 + (a - 1) * u₁ - 1 = 0) :
    caseTwoEq1 u₁ u₁ a a 3 ∧ caseTwoEq2 u₁ u₁ a a 3 := by
  refine ⟨?_, ?_⟩ <;> [rw [caseTwoEq1_def]; rw [caseTwoEq2_def]] <;>
    · field_simp [ha]
      have h : (2 * u₁ ^ 3 - (a + 1) * u₁ ^ 2 + a * u₁ - 1) * (a ^ 2 + 1) =
          -(u₁ - 1) * (a ^ 2 + 1) * (-2 * u₁ ^ 2 + (a - 1) * u₁ - 1) := by ring
      rw [hq, mul_zero] at h; linear_combination h

/-- Positive roots of the Case 2 quadratic factor `-2 * u₁² + (a - 1) * u₁ - 1 = 0`. -/
@[expose] def caseTwoQuadRoots (a : ℝ) : Set ℝ :=
  {u₁ : ℝ | 0 < u₁ ∧ -2 * u₁ ^ 2 + (a - 1) * u₁ - 1 = 0}

/-- Positive roots of the Case 2 reduced quartic `quarticP a`. -/
@[expose] noncomputable def caseTwoQuarticRoots (a : ℝ) : Set ℝ :=
  {u₁ : ℝ | 0 < u₁ ∧ (quarticP a).eval u₁ = 0}

private lemma quarticP_ne_zero_of_pos {a : ℝ} (ha : 0 < a) : quarticP a ≠ 0 := by
  intro h0
  have hev := congrArg (eval (0 : ℝ)) h0
  rw [eval_quarticP, eval_zero] at hev
  have hpos : 0 < (a + 1) ^ 5 + a ^ 4 + a ^ 2 := by positivity
  linarith

private lemma finite_caseTwoQuadRoots (a : ℝ) : (caseTwoQuadRoots a).Finite := by
  let p : ℝ[X] := C (-2) * X ^ 2 + C (a - 1) * X - C 1
  have hp0 : p ≠ 0 := by
    intro h0; have := congrArg (eval (0 : ℝ)) h0; simp [p] at this
  refine (Finset.finite_toSet p.roots.toFinset).subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0]
  simp [p]; linarith [hx.2]

private lemma caseTwoQuarticRoots_eq_coe {a : ℝ} (ha : 0 < a) :
    caseTwoQuarticRoots a = ((quarticP a).roots.toFinset.filter (0 < ·) : Set ℝ) := by
  ext x
  simp only [caseTwoQuarticRoots, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
    Multiset.mem_toFinset, mem_roots (quarticP_ne_zero_of_pos ha)]
  tauto

private lemma finite_caseTwoQuarticRoots {a : ℝ} (ha : 0 < a) :
    (caseTwoQuarticRoots a).Finite := by
  rw [caseTwoQuarticRoots_eq_coe ha]; exact Finset.finite_toSet _

private lemma card_posRoots_quarticP_eq_ncard {a : ℝ} (ha : 0 < a) :
    (caseTwoQuarticRoots a).ncard = ((quarticP a).roots.toFinset.filter (0 < ·)).card := by
  rw [caseTwoQuarticRoots_eq_coe ha, Set.ncard_coe_finset]

/-- Set equality: every solution of `(sys i21)` at `q = 3, b = a > 0` already has strictly
positive coordinates. -/
theorem sysI21_set_eq_pos_set {a : ℝ} (ha : 0 < a) :
    {p : ℝ × ℝ | SatisfiesSysI21 3 a a p.1 p.2} =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2} := by
  ext p
  exact ⟨fun h ↦ let ⟨h1, h2⟩ := remark_positive (by decide) ha ha h; ⟨h1, h2, h⟩, fun h ↦ h.2.2⟩

/-- Exact cardinality bijection between positive solutions of `(sys i21)` at `q = 3, b = a`
(`0 < a, a ≠ 1`) and `{1} ∪ caseTwoQuadRoots a ∪ caseTwoQuarticRoots a`. -/
theorem sysI21_pos_bijection {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}.ncard =
      ({(1 : ℝ)} ∪ caseTwoQuadRoots a ∪ caseTwoQuarticRoots a).ncard := by
  let S := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}
  let T := {(1 : ℝ)} ∪ caseTwoQuadRoots a ∪ caseTwoQuarticRoots a
  have hmemS : ∀ p : ℝ × ℝ, p ∈ S ↔
      0 < p.1 ∧ 0 < p.2 ∧ caseTwoEq1 (Real.sqrt p.1) (Real.sqrt p.2) a a 3 ∧
        caseTwoEq2 (Real.sqrt p.1) (Real.sqrt p.2) a a 3 := fun p ↦
    ⟨fun ⟨h1, h2, hs⟩ ↦ ⟨h1, h2, (sysI21_iff_caseTwoEq (by decide) ha ha h1 h2).mp hs⟩,
      fun ⟨h1, h2, hc⟩ ↦ ⟨h1, h2, (sysI21_iff_caseTwoEq (by decide) ha ha h1 h2).mpr hc⟩⟩
  have hmemT : ∀ u₁ : ℝ, u₁ ∈ T ↔ 0 < u₁ ∧ (u₁ = 1 ∨
      -2 * u₁ ^ 2 + (a - 1) * u₁ - 1 = 0 ∨ (quarticP a).eval u₁ = 0) := fun u₁ ↦ by
    simp only [T, Set.mem_union, Set.mem_singleton_iff, caseTwoQuadRoots, caseTwoQuarticRoots,
      Set.mem_ofPred_eq]
    constructor
    · rintro ((rfl | hq) | hp)
      · exact ⟨one_pos, Or.inl rfl⟩
      · exact ⟨hq.1, Or.inr (Or.inl hq.2)⟩
      · exact ⟨hp.1, Or.inr (Or.inr hp.2)⟩
    · rintro ⟨hu, rfl | hq | hp⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hu, hq⟩)
      · exact Or.inr ⟨hu, hp⟩
  refine Set.ncard_congr (fun p _ ↦ Real.sqrt p.1) (fun p hp ↦ ?_) (fun p₁ p₂ h₁ h₂ heq ↦ ?_)
    (fun u₁ hu ↦ ?_)
  · obtain ⟨hp1, hp2, hc1, hc2⟩ := (hmemS p).mp hp
    have helim := caseTwo_elimination ha.ne' hc1 hc2
    change (Real.sqrt p.1 - 1) * (-((3 : ℝ) - 1) * Real.sqrt p.1 ^ 2 + (a - 1) * Real.sqrt p.1 -
      1) * caseTwoF (Real.sqrt p.1) a a 3 = 0 at helim
    rw [caseTwoF_eq_mul_quarticP] at helim
    refine (hmemT _).mpr ⟨Real.sqrt_pos.mpr hp1, ?_⟩
    rcases mul_eq_zero.mp helim with h12 | hf
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (by linarith))
    · rcases mul_eq_zero.mp hf with ha0 | hP
      · exact absurd (sub_eq_zero.mp (sq_eq_zero_iff.mp ha0)) ha1
      · exact Or.inr (Or.inr hP)
  · obtain ⟨hp1, hp2, hc1, _⟩ := (hmemS p₁).mp h₁
    obtain ⟨hq1, hq2, hd1, _⟩ := (hmemS p₂).mp h₂
    have hs1 : Real.sqrt p₁.1 = Real.sqrt p₂.1 := heq
    have h12 : p₁.1 = p₂.1 := by
      have := congrArg (· ^ 2) hs1; rwa [Real.sq_sqrt hp1.le, Real.sq_sqrt hq1.le] at this
    have hs2 : Real.sqrt p₁.2 = Real.sqrt p₂.2 := by
      rw [(sysI22_u2_unique ha ha1 (Real.sqrt_pos.mpr hp2) hc1).2,
        (sysI22_u2_unique ha ha1 (Real.sqrt_pos.mpr hq2) hd1).2, hs1]
    have h22 : p₁.2 = p₂.2 := by
      have := congrArg (· ^ 2) hs2; rwa [Real.sq_sqrt hp2.le, Real.sq_sqrt hq2.le] at this
    exact Prod.ext h12 h22
  · obtain ⟨hu1, hcase⟩ := (hmemT u₁).mp hu
    have hex : ∃ u₂ : ℝ, 0 < u₂ ∧ caseTwoEq1 u₁ u₂ a a 3 ∧ caseTwoEq2 u₁ u₂ a a 3 := by
      rcases hcase with rfl | hq | hP
      · exact ⟨1, one_pos, sysI22_of_one ha.ne'⟩
      · exact ⟨u₁, hu1, sysI22_of_quad ha.ne' hq⟩
      · obtain ⟨u₂, h2, _⟩ := sysI22_existsUnique_of_quarticP ha ha1 hP; exact ⟨u₂, h2⟩
    obtain ⟨u₂, hu2, hc1, hc2⟩ := hex
    refine ⟨(u₁ ^ 2, u₂ ^ 2), ⟨sq_pos_of_pos hu1, sq_pos_of_pos hu2,
      (caseTwoEq_iff_sysI21 (by decide) ha ha hu1 hu2).mpr ⟨hc1, hc2⟩⟩, ?_⟩
    exact Real.sqrt_sq hu1.le

end SpuriousPoleAndLifting

/-! ### Critical parameter crossings `critCross1`, `critB3`, `critCross2`, and ordering -/

section CrossingsAndOrdering

private def hasSingleSignChange (p : ℝ[X]) (k : ℕ) : Prop :=
  (∀ j < k, p.coeff j ≤ 0) ∧ (∃ j < k, p.coeff j < 0) ∧
    (∀ j, k ≤ j → 0 ≤ p.coeff j) ∧ (∃ j, k ≤ j ∧ 0 < p.coeff j)

private lemma pow_div_pow_of_lt {x : ℝ} (hx : 0 < x) {j k : ℕ} (hjk : j < k) :
    x ^ j / x ^ k = (x ^ (k - j))⁻¹ := by
  have hxk : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk.le]
  rw [hxk, div_mul_eq_div_div, div_self (pow_pos hx j).ne', one_div]

private lemma pow_div_pow_of_le {x : ℝ} (hx : 0 < x) {j k : ℕ} (hkj : k ≤ j) :
    x ^ j / x ^ k = x ^ (j - k) := by
  have hxj : x ^ j = x ^ k * x ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hkj]
  rw [hxj, mul_div_cancel_left₀ _ (pow_pos hx k).ne']

private lemma eval_div_pow_eq_sum (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    p.eval x / x ^ k = ∑ j ∈ p.support, p.coeff j * (x ^ j / x ^ k) := by
  rw [eval_eq_sum, sum_def, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← div_eq_mul_inv]

private lemma strictMonoOn_eval_div_pow {p : ℝ[X]} {k : ℕ} (hp : hasSingleSignChange p k) :
    StrictMonoOn (fun x : ℝ ↦ p.eval x / x ^ k) (Set.Ioi 0) := by
  rcases hp with ⟨hneg_le, ⟨j₀, hj₀_lt, hj₀_neg⟩, hpos_ge, _⟩
  intro x hx y hy hxy
  have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
  dsimp only; rw [eval_div_pow_eq_sum, eval_div_pow_eq_sum]
  refine Finset.sum_lt_sum ?_ ⟨j₀, mem_support_iff.mpr hj₀_neg.ne, ?_⟩
  · intro j _; by_cases hjk : j < k
    · rw [pow_div_pow_of_lt hx0 hjk, pow_div_pow_of_lt hy0 hjk]
      have hpow : x ^ (k - j) < y ^ (k - j) :=
        pow_lt_pow_left₀ hxy hx0.le (Nat.sub_ne_zero_of_lt hjk)
      exact mul_le_mul_of_nonpos_left (inv_strictAnti₀ (pow_pos hx0 _) hpow).le (hneg_le j hjk)
    · have hkj : k ≤ j := Nat.le_of_not_lt hjk
      rw [pow_div_pow_of_le hx0 hkj, pow_div_pow_of_le hy0 hkj]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxy.le _) (hpos_ge j hkj)
  · rw [pow_div_pow_of_lt hx0 hj₀_lt, pow_div_pow_of_lt hy0 hj₀_lt]
    have hpow : x ^ (k - j₀) < y ^ (k - j₀) :=
      pow_lt_pow_left₀ hxy hx0.le (Nat.sub_ne_zero_of_lt hj₀_lt)
    exact mul_lt_mul_of_neg_left (inv_strictAnti₀ (pow_pos hx0 _) hpow) hj₀_neg

private lemma existsUnique_pos_root_of_ssc {p : ℝ[X]} {k : ℕ} (hp : hasSingleSignChange p k) :
    ∃! r : ℝ, 0 < r ∧ p.eval r = 0 := by
  have hs := strictMonoOn_eval_div_pow hp
  rcases hp with ⟨hneg_le, ⟨j₀, hj₀_lt, hj₀_neg⟩, hpos_ge, ⟨j₁, hj₁_ge, hj₁_pos⟩⟩
  let M : ℝ := ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j hj ↦ hpos_ge j (Finset.mem_filter.mp hj).2
  let a : ℝ := min 1 ((-p.coeff j₀) / (2 * (M + 1)))
  have ha0 : 0 < a := lt_min one_pos (div_pos (neg_pos.mpr hj₀_neg) (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha_neg : p.eval a < 0 := by
    have hsum_split : ∑ j ∈ p.support, p.coeff j * (a ^ j / a ^ k) =
        (∑ j ∈ p.support.filter (· < k), p.coeff j * (a ^ j / a ^ k)) +
          ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (a ^ j / a ^ k) := by
      rw [← Finset.sum_filter_add_sum_filter_not p.support (· < k)]
      exact congrArg _ (Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl)
    have hdiv : p.eval a / a ^ k < 0 := by
      rw [eval_div_pow_eq_sum, hsum_split]
      have hneg_s : ∑ j ∈ p.support.filter (· < k), p.coeff j * (a ^ j / a ^ k) ≤
          p.coeff j₀ * (a ^ j₀ / a ^ k) := by
        have hj₀_mem : j₀ ∈ p.support.filter (· < k) :=
          Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj₀_neg.ne, hj₀_lt⟩
        have ht : ∀ j ∈ (p.support.filter (· < k)).erase j₀,
            p.coeff j * (a ^ j / a ^ k) ≤ 0 := fun j hj ↦
          mul_nonpos_of_nonpos_of_nonneg
            (hneg_le j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2) (by positivity)
        have hadd := Finset.add_sum_erase _ (fun j ↦ p.coeff j * (a ^ j / a ^ k)) hj₀_mem
        linarith [Finset.sum_nonpos ht]
      have hpos_s : ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (a ^ j / a ^ k) ≤ M :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [pow_div_pow_of_le ha0 (Finset.mem_filter.mp hj).2]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le ha1)
            (hpos_ge j (Finset.mem_filter.mp hj).2)).trans_eq (mul_one _)
      have hlead : p.coeff j₀ * (a ^ j₀ / a ^ k) ≤ p.coeff j₀ / a := by
        rw [pow_div_pow_of_lt ha0 hj₀_lt, div_eq_mul_inv]
        have hp1 : a ^ (k - j₀) ≤ a :=
          (pow_le_pow_of_le_one ha0.le ha1 (Nat.sub_pos_of_lt hj₀_lt)).trans_eq (pow_one a)
        exact mul_le_mul_of_nonpos_left (inv_anti₀ (pow_pos ha0 _) hp1) hj₀_neg.le
      have hle2 : p.coeff j₀ / a ≤ -2 * (M + 1) := by
        rw [div_le_iff₀ ha0]
        have ha_le : a ≤ -p.coeff j₀ / (2 * (M + 1)) := min_le_right _ _
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))).mp ha_le
        linarith
      linarith
    nlinarith [pow_pos ha0 k, div_mul_cancel₀ (p.eval a) (pow_pos ha0 k).ne']
  let N : ℝ := ∑ j ∈ p.support.filter (· < k), (-p.coeff j)
  have hN : 0 ≤ N :=
    Finset.sum_nonneg fun j hj ↦ neg_nonneg.mpr (hneg_le j (Finset.mem_filter.mp hj).2)
  let b : ℝ := max 1 (2 * (N + 1) / p.coeff j₁)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb1
  have hb_pos : 0 < p.eval b := by
    have hsum_split : ∑ j ∈ p.support, p.coeff j * (b ^ j / b ^ k) =
        (∑ j ∈ p.support.filter (· < k), p.coeff j * (b ^ j / b ^ k)) +
          ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (b ^ j / b ^ k) := by
      rw [← Finset.sum_filter_add_sum_filter_not p.support (· < k)]
      exact congrArg _ (Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl)
    have hdiv : 0 < p.eval b / b ^ k := by
      rw [eval_div_pow_eq_sum, hsum_split]
      have hpos_s : p.coeff j₁ ≤ ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (b ^ j / b ^ k) := by
        have h1 : p.coeff j₁ * (b ^ j₁ / b ^ k) ≤
            ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (b ^ j / b ^ k) :=
          Finset.single_le_sum (fun j hj ↦ mul_nonneg (hpos_ge j (Finset.mem_filter.mp hj).2)
            (div_nonneg (pow_nonneg hb0.le j) (pow_nonneg hb0.le k)))
            (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj₁_pos.ne', hj₁_ge⟩)
        rw [pow_div_pow_of_le hb0 hj₁_ge] at h1
        exact le_trans (le_mul_of_one_le_right hj₁_pos.le (one_le_pow₀ hb1)) h1
      have hneg_s : -(N / b) ≤ ∑ j ∈ p.support.filter (· < k), p.coeff j * (b ^ j / b ^ k) := by
        have hEq : -(N / b) = ∑ j ∈ p.support.filter (· < k), p.coeff j * b⁻¹ := by
          rw [← neg_div, div_eq_mul_inv,
            show -N = ∑ j ∈ p.support.filter (· < k), p.coeff j by simp [N], Finset.sum_mul]
        rw [hEq]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        rw [pow_div_pow_of_lt hb0 hjk]
        have hp1 : b ≤ b ^ (k - j) :=
          (pow_one b).symm.trans_le (pow_le_pow_right₀ hb1 (Nat.sub_pos_of_lt hjk))
        exact mul_le_mul_of_nonpos_left (inv_anti₀ hb0 hp1) (hneg_le j hjk)
      have hNy : N / b < p.coeff j₁ := by
        rw [div_lt_iff₀ hb0]
        have hb_ge : 2 * (N + 1) / p.coeff j₁ ≤ b := le_max_right _ _
        have := (div_le_iff₀ hj₁_pos).mp hb_ge
        linarith
      linarith
    nlinarith [pow_pos hb0 k, div_mul_cancel₀ (p.eval b) (pow_pos hb0 k).ne']
  have hab : a ≤ b := by
    by_contra hba
    have hlt := hs hb0 ha0 (lt_of_not_ge hba)
    have h1 : p.eval a / a ^ k < 0 := div_neg_of_neg_of_pos ha_neg (pow_pos ha0 k)
    have h2 : 0 < p.eval b / b ^ k := div_pos hb_pos (pow_pos hb0 k)
    linarith
  obtain ⟨r, ⟨har, _⟩, hr_eval⟩ :=
    intermediate_value_Icc hab p.continuous.continuousOn ⟨ha_neg.le, hb_pos.le⟩
  dsimp only at hr_eval
  refine ⟨r, ⟨lt_of_lt_of_le ha0 har, hr_eval⟩, fun r' ⟨hr'0, hr'_eval⟩ ↦ ?_⟩
  exact hs.injOn hr'0 (lt_of_lt_of_le ha0 har) (by rw [hr'_eval, hr_eval, zero_div, zero_div])

private lemma ssc_eval_neg_iff_lt_root {p : ℝ[X]} {k : ℕ} (hp : hasSingleSignChange p k)
    {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0) (hx0 : 0 < x) : p.eval x < 0 ↔ x < r := by
  have hs := strictMonoOn_eval_div_pow hp
  constructor
  · intro hpx; by_contra hrx; rcases (le_of_not_gt hrx).eq_or_lt with rfl | hlt
    · exact (hr ▸ hpx).false
    · have h1 := hs hr0 hx0 hlt; dsimp only at h1; rw [hr, zero_div] at h1
      nlinarith [pow_pos hx0 k, div_mul_cancel₀ (p.eval x) (pow_pos hx0 k).ne']
  · intro hxr; have h1 := hs hx0 hr0 hxr; dsimp only at h1; rw [hr, zero_div] at h1
    nlinarith [pow_pos hx0 k, div_mul_cancel₀ (p.eval x) (pow_pos hx0 k).ne']

private lemma ssc_eval_pos_iff_root_lt {p : ℝ[X]} {k : ℕ} (hp : hasSingleSignChange p k)
    {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0) (hx0 : 0 < x) : 0 < p.eval x ↔ r < x := by
  have hs := strictMonoOn_eval_div_pow hp
  constructor
  · intro hpx; by_contra hxr; rcases (le_of_not_gt hxr).eq_or_lt with rfl | hlt
    · exact (hr ▸ hpx).false
    · have h1 := hs hx0 hr0 hlt; dsimp only at h1; rw [hr, zero_div] at h1
      nlinarith [pow_pos hx0 k, div_mul_cancel₀ (p.eval x) (pow_pos hx0 k).ne']
  · intro hrx; have h1 := hs hr0 hx0 hrx; dsimp only at h1; rw [hr, zero_div] at h1
    nlinarith [pow_pos hx0 k, div_mul_cancel₀ (p.eval x) (pow_pos hx0 k).ne']

private lemma eval_ofCoeffList_eq_foldr (L : List ℤ) (x : ℝ) :
    ((ofCoeffList L).map (Int.castRingHom ℝ)).eval x =
      L.foldr (fun (c : ℤ) (acc : ℝ) ↦ (c : ℝ) + x * acc) 0 := by
  induction L with
  | nil => simp
  | cons c t ih => simp [ofCoeffList_cons, ih]

private def isSingleSignChangeList (L : List ℤ) (k : ℕ) : Bool :=
  (L.take k).all (fun c ↦ decide (c ≤ 0)) && (L.take k).any (fun c ↦ decide (c < 0)) &&
    (L.drop k).all (fun c ↦ decide (0 ≤ c)) && (L.drop k).any (fun c ↦ decide (0 < c))

private lemma isSingleSignChangeList_sound {L : List ℤ} {k : ℕ}
    (h : isSingleSignChangeList L k = true) :
    hasSingleSignChange ((ofCoeffList L).map (Int.castRingHom ℝ)) k := by
  simp only [isSingleSignChangeList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, ⟨c₁, hc₁, hc₁_lt⟩⟩, h3⟩, ⟨c₂, hc₂, hc₂_gt⟩⟩
  have hcoeff : ∀ j, ((ofCoeffList L).map (Int.castRingHom ℝ)).coeff j = ((L.getD j 0 : ℤ) : ℝ) :=
    fun j ↦ by rw [Polynomial.coeff_map, coeff_ofCoeffList, eq_intCast]
  have hgetD_lt : ∀ (j : ℕ) (hj : j < L.length), L.getD j 0 = L[j] := fun j hj ↦ by
    simp [List.getD_eq_getElem?_getD, hj]
  have hgetD_ge : ∀ j, L.length ≤ j → L.getD j 0 = 0 := fun j hj ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
  refine ⟨fun j hjk ↦ ?_, ?_, fun j hkj ↦ ?_, ?_⟩
  · rw [hcoeff]; by_cases hjL : j < L.length
    · have hj_take : j < (L.take k).length := by simp [List.length_take, hjk, hjL]
      rw [hgetD_lt j hjL, ← List.getElem_take (h := hj_take)]
      exact_mod_cast h1 _ (List.getElem_mem hj_take)
    · rw [hgetD_ge j (Nat.le_of_not_lt hjL)]; norm_num
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₁
    have hjL : j < L.length := lt_of_lt_of_le hj (List.length_take_le' k L)
    refine ⟨j, lt_of_lt_of_le hj (List.length_take_le k L), ?_⟩
    rw [hcoeff, hgetD_lt j hjL, ← List.getElem_take (h := hj)]; exact_mod_cast hc₁_lt
  · rw [hcoeff]; by_cases hjL : j < L.length
    · have hsub : j - k < (L.drop k).length := by rw [List.length_drop]; omega
      have heq : (L.drop k)[j - k] = L[j] := by simp [List.getElem_drop, Nat.add_sub_cancel' hkj]
      rw [hgetD_lt j hjL, ← heq]; exact_mod_cast h3 _ (List.getElem_mem hsub)
    · rw [hgetD_ge j (Nat.le_of_not_lt hjL)]; norm_num
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₂
    have hki : k + i < L.length := by rw [List.length_drop] at hi; omega
    refine ⟨k + i, Nat.le_add_right k i, ?_⟩
    have heq : (L.drop k)[i] = L[k + i] := by simp [List.getElem_drop]
    rw [hcoeff, hgetD_lt (k + i) hki, ← heq]; exact_mod_cast hc₂_gt

/-- Polynomial in `a` equal to `(quarticP a).eval 1`. -/
@[expose] noncomputable def cross1Poly : ℝ[X] :=
  (ofCoeffList [-8, -42, -75, -50, -3, 12, 4]).map (Int.castRingHom ℝ)

/-- Exact identity `(quarticP a).eval 1 = cross1Poly.eval a`. -/
theorem eval_quarticP_one_eq_cross1Poly (a : ℝ) :
    (quarticP a).eval 1 = cross1Poly.eval a := by
  rw [eval_quarticP, cross1Poly, eval_ofCoeffList_eq_foldr]
  simp only [List.foldr_cons, List.foldr_nil, Int.cast_neg, Int.cast_ofNat, mul_zero, add_zero]
  ring

private lemma cross1Poly_hasSingleSignChange : hasSingleSignChange cross1Poly 5 :=
  isSingleSignChangeList_sound (by decide)

/-- First crossing threshold `critCross1 ∈ (2.195, 2.196)` where `1` is a root of `quarticP a`. -/
noncomputable def critCross1 : ℝ :=
  Classical.choose (existsUnique_pos_root_of_ssc cross1Poly_hasSingleSignChange).exists

/-- Positivity of `critCross1`. -/
theorem critCross1_pos : 0 < critCross1 :=
  (Classical.choose_spec (existsUnique_pos_root_of_ssc cross1Poly_hasSingleSignChange).exists).1

/-- `critCross1` is a root of `cross1Poly`. -/
theorem cross1Poly_eval_critCross1 : cross1Poly.eval critCross1 = 0 :=
  (Classical.choose_spec (existsUnique_pos_root_of_ssc cross1Poly_hasSingleSignChange).exists).2

/-- On `(0, ∞)`, `cross1Poly.eval a = 0 ↔ a = critCross1`. -/
theorem cross1Poly_eval_eq_zero_iff_of_pos {a : ℝ} (ha : 0 < a) :
    cross1Poly.eval a = 0 ↔ a = critCross1 :=
  ⟨fun h ↦ (existsUnique_pos_root_of_ssc cross1Poly_hasSingleSignChange).unique
      ⟨ha, h⟩ ⟨critCross1_pos, cross1Poly_eval_critCross1⟩,
    fun h ↦ h ▸ cross1Poly_eval_critCross1⟩

/-- On `(0, ∞)`, `(quarticP a).eval 1 = 0 ↔ a = critCross1`. -/
theorem eval_quarticP_one_eq_zero_iff_of_pos {a : ℝ} (ha : 0 < a) :
    (quarticP a).eval 1 = 0 ↔ a = critCross1 := by
  rw [eval_quarticP_one_eq_cross1Poly]; exact cross1Poly_eval_eq_zero_iff_of_pos ha

/-- Isolation `critCross1 ∈ (2.195, 2.196)`. -/
theorem critCross1_mem_Ioo : critCross1 ∈ Set.Ioo (2195 / 1000 : ℝ) (2196 / 1000) := by
  have hlo : cross1Poly.eval (2195 / 1000 : ℝ) < 0 := by
    rw [cross1Poly, eval_ofCoeffList_eq_foldr]; norm_num
  have hhi : 0 < cross1Poly.eval (2196 / 1000 : ℝ) := by
    rw [cross1Poly, eval_ofCoeffList_eq_foldr]; norm_num
  exact ⟨(ssc_eval_neg_iff_lt_root cross1Poly_hasSingleSignChange critCross1_pos
      cross1Poly_eval_critCross1 (by norm_num)).mp hlo,
    (ssc_eval_pos_iff_root_lt cross1Poly_hasSingleSignChange critCross1_pos
      cross1Poly_eval_critCross1 (by norm_num)).mp hhi⟩

/-- Quadratic threshold `B_3^c = 1 + 2 √2`. -/
@[expose] noncomputable def critB3 : ℝ := 1 + 2 * Real.sqrt 2

/-- Definitional unfolding of `critB3`. -/
theorem critB3_def : critB3 = 1 + 2 * Real.sqrt 2 := rfl

/-- Positivity of `critB3`. -/
theorem critB3_pos : 0 < critB3 := by rw [critB3_def]; positivity

/-- Isolation `critB3 ∈ (3.828, 3.829)`. -/
theorem critB3_mem_Ioo : critB3 ∈ Set.Ioo (3828 / 1000 : ℝ) (3829 / 1000) := by
  have hlo : (2828 / 1000 : ℝ) < 2 * Real.sqrt 2 := by
    have : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hhi : 2 * Real.sqrt 2 < (2829 / 1000 : ℝ) := by
    have : Real.sqrt 2 < (2829 / 2000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2829 / 2000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [critB3_def]; exact ⟨by linarith, by linarith⟩

/-- Membership of `1` in `caseTwoQuadRoots a` happens iff `a = 4`. -/
theorem one_mem_caseTwoQuadRoots_iff (a : ℝ) : (1 : ℝ) ∈ caseTwoQuadRoots a ↔ a = 4 := by
  simp only [caseTwoQuadRoots, Set.mem_ofPred_eq, one_pos, true_and]
  constructor <;> intro h <;> linarith

/-- Exact cardinality of `caseTwoQuadRoots a` for all `a : ℝ`:
`0` on `(-∞, critB3)`, `1` at `critB3`, and `2` on `(critB3, ∞)`. -/
theorem caseTwoQuadRoots_ncard (a : ℝ) :
    (a < critB3 → (caseTwoQuadRoots a).ncard = 0) ∧
    (a = critB3 → (caseTwoQuadRoots a).ncard = 1) ∧
    (critB3 < a → (caseTwoQuadRoots a).ncard = 2) := by
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hno : caseTwoQuadRoots a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hq⟩ ↦ by
      rcases le_or_gt a 1 with ha1 | ha1
      · nlinarith [sq_nonneg x]
      · have hsq : (a - 1) ^ 2 < 8 := by
          rw [← h8]; exact sq_lt_sq₀ (by linarith) (by positivity) |>.mpr (by linarith [critB3_def])
        have hid : -8 * (-2 * x ^ 2 + (a - 1) * x - 1) =
            (4 * x - (a - 1)) ^ 2 + (8 - (a - 1) ^ 2) := by ring
        rw [hq, mul_zero] at hid
        nlinarith [sq_nonneg (4 * x - (a - 1))]
    rw [hno, Set.ncard_empty]
  · have ha_eq : a - 1 = 2 * Real.sqrt 2 := by rw [heq, critB3_def]; ring
    have hset : caseTwoQuadRoots a = {Real.sqrt 2 / 2} := Set.ext fun x ↦ by
      simp only [caseTwoQuadRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hid : -2 * x ^ 2 + (a - 1) * x - 1 = -2 * (x - Real.sqrt 2 / 2) ^ 2 := by
        rw [ha_eq]; linear_combination hsq2 / 2
      rw [hid]; refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by positivity, by ring⟩⟩
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [hset, Set.ncard_singleton]
  · have ha1 : 1 + 2 * Real.sqrt 2 < a := by simpa [critB3_def] using hgt
    have hΔ : 0 < (a - 1) ^ 2 - 8 := by
      have : (2 * Real.sqrt 2) ^ 2 < (a - 1) ^ 2 :=
        sq_lt_sq₀ (by positivity) (by linarith) |>.mpr (by linarith)
      linarith [h8]
    have hsΔ : Real.sqrt ((a - 1) ^ 2 - 8) ^ 2 = (a - 1) ^ 2 - 8 := Real.sq_sqrt hΔ.le
    have hrtΔ : 0 < Real.sqrt ((a - 1) ^ 2 - 8) := Real.sqrt_pos.mpr hΔ
    let r₁ := ((a - 1) - Real.sqrt ((a - 1) ^ 2 - 8)) / 4
    let r₂ := ((a - 1) + Real.sqrt ((a - 1) ^ 2 - 8)) / 4
    have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
    have hprod : r₁ * r₂ = 1 / 2 := by dsimp [r₁, r₂]; linear_combination -hsΔ / 16
    have hr₁ : 0 < r₁ := (mul_pos_iff_of_pos_right hr₂).mp (by rw [hprod]; positivity)
    have hne : r₁ ≠ r₂ := fun e ↦ by dsimp [r₁, r₂] at e; linarith
    have hfac : ∀ x, -2 * x ^ 2 + (a - 1) * x - 1 = -2 * (x - r₁) * (x - r₂) := fun x ↦ by
      dsimp [r₁, r₂]; linear_combination -hsΔ / 8
    have hset : caseTwoQuadRoots a = {r₁, r₂} := Set.ext fun x ↦ by
      simp only [caseTwoQuadRoots, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ Or.inl (h'.resolve_left (by norm_num))) Or.inr, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨hr₁, Or.inl (Or.inr rfl)⟩
      · exact ⟨hr₂, Or.inr rfl⟩
    rw [hset, Set.ncard_pair hne]

/-- Degree-14 polynomial `cross2Poly` whose unique positive root is the second crossing
`critCross2` between `caseTwoQuadRoots a` and `caseTwoQuarticRoots a`. -/
@[expose] noncomputable def cross2Poly : ℝ[X] :=
  (ofCoeffList [-8, -58, -219, -516, -834, -954, -833, -608, -408, -206, -77, -28, -6, 2, 1]).map
    (Int.castRingHom ℝ)

private lemma cross2Poly_hasSingleSignChange : hasSingleSignChange cross2Poly 13 :=
  isSingleSignChangeList_sound (by decide)

/-- Second crossing threshold `critCross2 ∈ (3.974, 3.975)` where the quadratic and quartic
branches share a positive root. -/
noncomputable def critCross2 : ℝ :=
  Classical.choose (existsUnique_pos_root_of_ssc cross2Poly_hasSingleSignChange).exists

/-- Positivity of `critCross2`. -/
theorem critCross2_pos : 0 < critCross2 :=
  (Classical.choose_spec (existsUnique_pos_root_of_ssc cross2Poly_hasSingleSignChange).exists).1

/-- `critCross2` is a root of `cross2Poly`. -/
theorem cross2Poly_eval_critCross2 : cross2Poly.eval critCross2 = 0 :=
  (Classical.choose_spec (existsUnique_pos_root_of_ssc cross2Poly_hasSingleSignChange).exists).2

/-- On `(0, ∞)`, `cross2Poly.eval a = 0 ↔ a = critCross2`. -/
theorem cross2Poly_eval_eq_zero_iff_of_pos {a : ℝ} (ha : 0 < a) :
    cross2Poly.eval a = 0 ↔ a = critCross2 :=
  ⟨fun h ↦ (existsUnique_pos_root_of_ssc cross2Poly_hasSingleSignChange).unique
      ⟨ha, h⟩ ⟨critCross2_pos, cross2Poly_eval_critCross2⟩,
    fun h ↦ h ▸ cross2Poly_eval_critCross2⟩

/-- Isolation `critCross2 ∈ (3.974, 3.975)`. -/
theorem critCross2_mem_Ioo : critCross2 ∈ Set.Ioo (3974 / 1000 : ℝ) (3975 / 1000) := by
  have hlo : cross2Poly.eval (3974 / 1000 : ℝ) < 0 := by
    rw [cross2Poly, eval_ofCoeffList_eq_foldr]; norm_num
  have hhi : 0 < cross2Poly.eval (3975 / 1000 : ℝ) := by
    rw [cross2Poly, eval_ofCoeffList_eq_foldr]; norm_num
  exact ⟨(ssc_eval_neg_iff_lt_root cross2Poly_hasSingleSignChange critCross2_pos
      cross2Poly_eval_critCross2 (by norm_num)).mp hlo,
    (ssc_eval_pos_iff_root_lt cross2Poly_hasSingleSignChange critCross2_pos
      cross2Poly_eval_critCross2 (by norm_num)).mp hhi⟩

/-- Constant remainder term `2 r₀(a)` from dividing `quarticP a` by `-2 x² + (a - 1) x - 1`. -/
@[expose] def quadRemTwoR0 (a : ℝ) : ℝ :=
  -a ^ 8 - 2 * a ^ 7 + 6 * a ^ 6 + 22 * a ^ 5 + 18 * a ^ 4 - 2 * a ^ 3 - 16 * a ^ 2 - 10 * a - 3

/-- Linear remainder term `2 r₁(a)` from dividing `quarticP a` by `-2 x² + (a - 1) x - 1`. -/
@[expose] def quadRemTwoR1 (a : ℝ) : ℝ :=
  a ^ 9 + a ^ 8 - 10 * a ^ 7 - 22 * a ^ 6 + 4 * a ^ 5 + 48 * a ^ 4 + 50 * a ^ 3 +
    22 * a ^ 2 + 3 * a - 1

/-- Exact polynomial division identity of `quarticP a` by `-2 * x² + (a - 1) * x - 1`. -/
theorem quarticP_quad_rem_id (a x : ℝ) :
    let quo₂ := 8 * a ^ 4 + 32 * a ^ 3 + 48 * a ^ 2 + 32 * a + 8
    let quo₁ := -4 * a ^ 7 - 20 * a ^ 6 - 32 * a ^ 5 - 8 * a ^ 4 +
      28 * a ^ 3 + 28 * a ^ 2 + 8 * a
    let quo₀ := -2 * a ^ 8 - 4 * a ^ 7 + 12 * a ^ 6 + 48 * a ^ 5 + 60 * a ^ 4 +
      36 * a ^ 3 + 12 * a ^ 2 - 2
    4 * (quarticP a).eval x =
      (quo₂ * x ^ 2 + quo₁ * x + quo₀) * (-2 * x ^ 2 + (a - 1) * x - 1) +
        2 * (quadRemTwoR1 a * x + quadRemTwoR0 a) := by
  dsimp only [quadRemTwoR1, quadRemTwoR0]; rw [eval_quarticP]; ring

private lemma cross2Poly_eval_eq (a : ℝ) :
    cross2Poly.eval a =
      -8 - 58 * a - 219 * a ^ 2 - 516 * a ^ 3 - 834 * a ^ 4 - 954 * a ^ 5 - 833 * a ^ 6 -
        608 * a ^ 7 - 408 * a ^ 8 - 206 * a ^ 9 - 77 * a ^ 10 - 28 * a ^ 11 - 6 * a ^ 12 +
        2 * a ^ 13 + a ^ 14 := by
  rw [cross2Poly, eval_ofCoeffList_eq_foldr]
  simp only [List.foldr_cons, List.foldr_nil, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
  ring

private lemma quadRem_resultant_id (a x : ℝ) :
    quadRemTwoR1 a ^ 2 * (-2 * x ^ 2 + (a - 1) * x - 1) =
      (quadRemTwoR1 a * x + quadRemTwoR0 a) *
          (-2 * (quadRemTwoR1 a * x - quadRemTwoR0 a) + (a - 1) * quadRemTwoR1 a) +
        2 * cross2Poly.eval a := by
  rw [cross2Poly_eval_eq]; dsimp only [quadRemTwoR1, quadRemTwoR0]; ring

private lemma quadRemTwoR1_pos_of_le {a : ℝ} (ha : 19 / 5 ≤ a) : 0 < quadRemTwoR1 a := by
  set t : ℝ := a - 19 / 5
  have ht : 0 ≤ t := sub_nonneg.mpr ha
  have hid : quadRemTwoR1 a = t ^ 9 + 176 / 5 * t ^ 8 + 13506 / 25 * t ^ 7 +
      590696 / 125 * t ^ 6 + 16134716 / 625 * t ^ 5 + 283080824 / 3125 * t ^ 4 +
      3148814224 / 15625 * t ^ 3 + 20933169944 / 78125 * t ^ 2 +
      72078002304 / 390625 * t + 86499177984 / 1953125 := by
    dsimp only [quadRemTwoR1]; rw [show a = t + 19 / 5 by ring]; ring
  rw [hid]; positivity

private lemma critCross2_common_witness :
    let x := -quadRemTwoR0 critCross2 / quadRemTwoR1 critCross2
    0 < quadRemTwoR1 critCross2 ∧ 0 < x ∧
      -2 * x ^ 2 + (critCross2 - 1) * x - 1 = 0 ∧
      (quarticP critCross2).eval x = 0 := by
  have hc2 : 19 / 5 ≤ critCross2 := by linarith [critCross2_mem_Ioo.1]
  have hr1 : 0 < quadRemTwoR1 critCross2 := quadRemTwoR1_pos_of_le hc2
  let x := -quadRemTwoR0 critCross2 / quadRemTwoR1 critCross2
  have hlin : quadRemTwoR1 critCross2 * x + quadRemTwoR0 critCross2 = 0 := by
    dsimp only [x]; field_simp [hr1.ne']; ring
  have hres := quadRem_resultant_id critCross2 x
  rw [hlin, zero_mul, zero_add, cross2Poly_eval_critCross2, mul_zero] at hres
  have hquad : -2 * x ^ 2 + (critCross2 - 1) * x - 1 = 0 :=
    (mul_eq_zero.mp hres).resolve_left (pow_ne_zero 2 hr1.ne')
  have hxpos : 0 < x := by
    have hc1 : 1 < critCross2 := by linarith [critCross2_mem_Ioo.1]
    nlinarith [sq_nonneg x]
  have hdiv := quarticP_quad_rem_id critCross2 x
  dsimp only at hdiv
  rw [hquad, mul_zero, hlin, mul_zero, add_zero] at hdiv
  exact ⟨hr1, hxpos, hquad, by linarith⟩

/-- For `a > 0`, `caseTwoQuadRoots a` and `caseTwoQuarticRoots a` intersect if and only if
`a = critCross2`, in which case their intersection has cardinality `1`. -/
theorem common_quad_quartic_iff {a : ℝ} (ha : 0 < a) :
    ((caseTwoQuadRoots a ∩ caseTwoQuarticRoots a).Nonempty ↔ a = critCross2) ∧
    (a = critCross2 → (caseTwoQuadRoots a ∩ caseTwoQuarticRoots a).ncard = 1) := by
  have hrem_zero : ∀ x, x ∈ caseTwoQuadRoots a ∩ caseTwoQuarticRoots a →
      quadRemTwoR1 a * x + quadRemTwoR0 a = 0 := fun x ⟨hq, hp⟩ ↦ by
    have hdiv := quarticP_quad_rem_id a x
    dsimp only at hdiv
    rw [hq.2, hp.2, mul_zero, mul_zero, zero_add] at hdiv; linarith
  refine ⟨⟨fun ⟨x, hx⟩ ↦ ?_, fun heq ↦ ?_⟩, fun heq ↦ ?_⟩
  · have hres := quadRem_resultant_id a x
    rw [hx.1.2, mul_zero, hrem_zero x hx, zero_mul, zero_add] at hres
    exact (cross2Poly_eval_eq_zero_iff_of_pos ha).mp (by linarith)
  · subst heq
    obtain ⟨_, hxpos, hquad, hP⟩ := critCross2_common_witness
    exact ⟨_, ⟨hxpos, hquad⟩, ⟨hxpos, hP⟩⟩
  · subst heq
    obtain ⟨hr1, hxpos, hquad, hP⟩ := critCross2_common_witness
    let x := -quadRemTwoR0 critCross2 / quadRemTwoR1 critCross2
    have hset : caseTwoQuadRoots critCross2 ∩ caseTwoQuarticRoots critCross2 = {x} :=
      Set.ext fun y ↦ ⟨fun hy ↦ by
          have hy0 := hrem_zero y hy
          exact eq_div_of_mul_eq hr1.ne' (by linarith),
        fun hy ↦ hy ▸ ⟨⟨hxpos, hquad⟩, ⟨hxpos, hP⟩⟩⟩
    rw [hset, Set.ncard_singleton]

/-- Strict ordering of all six critical thresholds on `(1, ∞)`:
`1 < critA1 < critCross1 < critB3 < critCross2 < 4 < critA2`. -/
theorem crit_ordering :
    1 < critA1 ∧ critA1 < critCross1 ∧ critCross1 < critB3 ∧
      critB3 < critCross2 ∧ critCross2 < 4 ∧ 4 < critA2 := by
  have ha1 := critA1_mem_Ioo; have hc1 := critCross1_mem_Ioo
  have hb3 := critB3_mem_Ioo; have hc2 := critCross2_mem_Ioo; have ha2 := critA2_mem_Ioo
  exact ⟨by linarith [ha1.1], by linarith [ha1.2, hc1.1], by linarith [hc1.2, hb3.1],
    by linarith [hb3.2, hc2.1], by linarith [hc2.2], by linarith [ha2.1]⟩

end CrossingsAndOrdering

/-! ### Repaired Theorem `k2ti3`, counterexamples, Figures 1–3, and Remark `comp` -/

section RepairedTheoremAndWitnesses

private lemma sysI21_pos_ncard_formula {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}.ncard =
      (if a = 4 ∨ a = critCross1 then 0 else 1) +
        (caseTwoQuadRoots a).ncard + (caseTwoQuarticRoots a).ncard -
        (if a = critCross2 then 1 else 0) := by
  rw [sysI21_pos_bijection ha ha1]
  have hf2 : (caseTwoQuadRoots a).Finite := finite_caseTwoQuadRoots a
  have hf3 : (caseTwoQuarticRoots a).Finite := finite_caseTwoQuarticRoots ha
  have h23 : (caseTwoQuadRoots a ∪ caseTwoQuarticRoots a).ncard +
      (caseTwoQuadRoots a ∩ caseTwoQuarticRoots a).ncard =
      (caseTwoQuadRoots a).ncard + (caseTwoQuarticRoots a).ncard :=
    Set.ncard_union_add_ncard_inter _ _ hf2 hf3
  have hinter : (caseTwoQuadRoots a ∩ caseTwoQuarticRoots a).ncard =
      if a = critCross2 then 1 else 0 := by
    have hc := common_quad_quartic_iff ha
    split_ifs with heq
    · exact hc.2 heq
    · rw [Set.not_nonempty_iff_eq_empty.mp (fun h ↦ heq (hc.1.mp h)), Set.ncard_empty]
  have h1mem : (1 : ℝ) ∈ caseTwoQuadRoots a ∪ caseTwoQuarticRoots a ↔ a = 4 ∨ a = critCross1 := by
    rw [Set.mem_union, one_mem_caseTwoQuadRoots_iff]
    simp only [caseTwoQuarticRoots, Set.mem_ofPred_eq, one_pos, true_and,
      eval_quarticP_one_eq_zero_iff_of_pos ha]
  have hset : ({(1 : ℝ)} ∪ caseTwoQuadRoots a ∪ caseTwoQuarticRoots a) =
      insert (1 : ℝ) (caseTwoQuadRoots a ∪ caseTwoQuarticRoots a) := by
    rw [Set.union_assoc, Set.singleton_union]
  have hle : (caseTwoQuadRoots a ∩ caseTwoQuarticRoots a).ncard ≤ (caseTwoQuadRoots a).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hf2
  rw [hset]; rw [hinter] at h23 hle
  by_cases h1 : (1 : ℝ) ∈ caseTwoQuadRoots a ∪ caseTwoQuarticRoots a
  · rw [Set.insert_eq_of_mem h1, ite_eq_left_iff.mpr fun hn ↦ absurd (h1mem.mp h1) hn,
      zero_add]
    omega
  · rw [Set.ncard_insert_of_notMem h1 (hf2.union hf3),
      ite_eq_right_iff.mpr fun hp ↦ absurd (h1mem.mpr hp) h1]
    omega

private lemma sysI21_ncard_eval {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {nQ nP c1 c2 : ℕ}
    (hc1 : (if a = 4 ∨ a = critCross1 then 0 else 1) = c1)
    (hc2 : (if a = critCross2 then 1 else 0) = c2)
    (hnQ : (caseTwoQuadRoots a).ncard = nQ)
    (hnP : ((quarticP a).roots.toFinset.filter (0 < ·)).card = nP) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}.ncard =
      c1 + nQ + nP - c2 := by
  rw [sysI21_pos_ncard_formula ha ha1, hc1, hc2, hnQ, card_posRoots_quarticP_eq_ncard ha, hnP]

/-- Repaired Case 2 solution count across all 13 parameter regimes for `q = 3, b = a`:
`(sys i21)` has `1, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 6, 7` positive solutions as `a` increases
past the six ordered thresholds `critA1 < critCross1 < critB3 < critCross2 < 4 < critA2`. -/
theorem theorem_k2ti3_sysI21 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    let S := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}
    (a < critA1 → S.ncard = 1) ∧
    (a = critA1 → S.ncard = 2) ∧
    (a ∈ Set.Ioo critA1 critCross1 → S.ncard = 3) ∧
    (a = critCross1 → S.ncard = 2) ∧
    (a ∈ Set.Ioo critCross1 critB3 → S.ncard = 3) ∧
    (a = critB3 → S.ncard = 4) ∧
    (a ∈ Set.Ioo critB3 critCross2 → S.ncard = 5) ∧
    (a = critCross2 → S.ncard = 4) ∧
    (a ∈ Set.Ioo critCross2 4 → S.ncard = 5) ∧
    (a = 4 → S.ncard = 4) ∧
    (a ∈ Set.Ioo 4 critA2 → S.ncard = 5) ∧
    (a = critA2 → S.ncard = 6) ∧
    (critA2 < a → S.ncard = 7) := by
  intro S
  obtain ⟨_, ha1c1, hc1b3, hb3c2, hc24, h4a2⟩ := crit_ordering
  have hq := caseTwoQuadRoots_ncard a
  have hp := numPosRoots_quarticP ha
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.1 (by linarith)) (hp.1 h)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.1 (by linarith)) (hp.2.1 h)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith [h.1, h.2])
      (ite_eq_right_iff.mpr fun hc ↦ by linarith [h.1, h.2])
      (hq.1 (by linarith [h.2])) (hp.2.2.1 ⟨h.1, by linarith [h.2]⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr h) hn)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.1 (by linarith))
      (hp.2.2.1 ⟨by linarith, by linarith⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith [h.1, h.2])
      (ite_eq_right_iff.mpr fun hc ↦ by linarith [h.1, h.2])
      (hq.1 h.2) (hp.2.2.1 ⟨by linarith [h.1], by linarith [h.2]⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.2.1 h)
      (hp.2.2.1 ⟨by linarith, by linarith⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith [h.1, h.2])
      (ite_eq_right_iff.mpr fun hc ↦ by linarith [h.1, h.2])
      (hq.2.2 h.1) (hp.2.2.1 ⟨by linarith [h.1], by linarith [h.2]⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith)
      (ite_eq_left_iff.mpr fun hn ↦ absurd h hn) (hq.2.2 (by linarith))
      (hp.2.2.1 ⟨by linarith, by linarith⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith [h.1, h.2])
      (ite_eq_right_iff.mpr fun hc ↦ by linarith [h.1, h.2])
      (hq.2.2 (by linarith [h.1])) (hp.2.2.1 ⟨by linarith [h.1], by linarith [h.2]⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl h) hn)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.2.2 (by linarith))
      (hp.2.2.1 ⟨by linarith, by linarith⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith [h.1, h.2])
      (ite_eq_right_iff.mpr fun hc ↦ by linarith [h.1, h.2])
      (hq.2.2 (by linarith [h.1])) (hp.2.2.1 ⟨by linarith [h.1], h.2⟩)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.2.2 (by linarith)) (hp.2.2.2.1 h)
  · exact sysI21_ncard_eval ha ha1 (ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with rfl | rfl <;> linarith)
      (ite_eq_right_iff.mpr fun hc ↦ by linarith) (hq.2.2 (by linarith)) (hp.2.2.2.2 h)

/-- Exact fixed-point and TIGM count on `I_2 ∩ Fix(W)` under `J_P₀ = α / (1 - α) * J_I₀` and
`θ_I ^ α ≠ 1`: because every fixed point of `W` in `I_2` satisfies `z₁ = z₂`, the invariant set
`I_2` yields `1` TIGM for `a < critB3`, `2` TIGMs for `a = critB3 ∨ a = 4`, and `3` TIGMs for
`critB3 < a ∧ a ≠ 4`. -/
theorem theorem_k2ti3_fixedPoints_I2 (J_I₀ J_P₀ α β : ℝ) (hα : α < 1)
    (hJ : J_P₀ = α / (1 - α) * J_I₀) (ha1 : Real.exp (β * J_I₀) ^ α ≠ 1) :
    let θ_I := Real.exp (β * J_I₀); let θ_P := Real.exp (β * J_P₀); let a := θ_I ^ α
    (a < critB3 →
      (transInvI2Solutions 2 3 θ_I θ_P α).ncard = 1 ∧
      (transInvI2Measures 2 3 J_I₀ J_P₀ α β).ncard = 1) ∧
    (a = critB3 ∨ a = 4 →
      (transInvI2Solutions 2 3 θ_I θ_P α).ncard = 2 ∧
      (transInvI2Measures 2 3 J_I₀ J_P₀ α β).ncard = 2) ∧
    (critB3 < a ∧ a ≠ 4 →
      (transInvI2Solutions 2 3 θ_I θ_P α).ncard = 3 ∧
      (transInvI2Measures 2 3 J_I₀ J_P₀ α β).ncard = 3) := by
  intro θ_I θ_P a
  have hθI : 0 < θ_I := Real.exp_pos _; have hθP : 0 < θ_P := Real.exp_pos _
  have hba : θ_P ^ (1 - α) = a := by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne'
    dsimp only [a, θ_P, θ_I]
    rw [← Real.exp_mul, ← Real.exp_mul, hJ]
    congr 1; field_simp [h1α]
  have hB : 1 + 2 * Real.sqrt (((3 : ℕ) : ℝ) - 1) = critB3 := by
    rw [critB3_def]; norm_num
  have hsol := transInvI2Solutions_eq_transInvI1Solutions (k := 2) (q := 3)
    (by decide) (by decide) hθI hθP ha1
  have hmea := transInvI2Measures_eq_transInvI1Measures (k := 2) (q := 3)
    (by decide) (by decide) J_I₀ J_P₀ α β ha1
  have hk2 := theorem_k2ti_i1 (by decide : 3 ≤ 3) J_I₀ J_P₀ α β hα
  rw [hsol, hmea]
  refine ⟨fun hlt ↦ hk2.1 ?_, fun hmid ↦ ?_, fun ⟨hgt, hne⟩ ↦ hk2.2.2.1 ?_ ?_⟩
  · rw [lt_k2ThetaCrit_iff hα hθP, hba, hB]; exact hlt
  · rcases hmid with h3 | h4
    · exact hk2.2.1 ((k2ThetaCrit_eq_iff hα hθP).mpr (by rw [hba, hB, h3]))
    · refine hk2.2.2.2 ((k2ThetaCrit_lt_iff hα hθP).mpr ?_) (by rw [hba, h4]; norm_num)
      rw [hba, hB, h4]; linarith [critB3_mem_Ioo.2]
  · rw [k2ThetaCrit_lt_iff hα hθP, hba, hB]; exact hgt
  · rw [hba]; norm_num; exact hne

/-- Counterexample showing non-diagonal `(sys i21)` solutions fail compatibility at `(1, q)`:
for `a = 3` (`α = 1/2, β = 1, J_I₀ = J_P₀ = Real.log 9`), the two quartic roots produce positive
solutions `(z₁, z₂)` of `SatisfiesSysI21 3 3 3` with `z₁ ≠ z₂`, so
`¬ SatisfiesTransInvEq 2 9 9 (1 / 2) (i2Vec z₁ z₂)`. -/
theorem counterexample_sysI21_not_compat :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ 0 < z₂ ∧ z₁ ≠ z₂ ∧ SatisfiesSysI21 3 3 3 z₁ z₂ ∧
      ¬ SatisfiesTransInvEq 2 (Real.exp (1 * Real.log 9)) (Real.exp (1 * Real.log 9))
        (1 / 2) (i2Vec (q := 3) z₁ z₂) := by
  have hcard : ((quarticP 3).roots.toFinset.filter (0 < ·)).card = 2 :=
    quarticP_posRootCount_three
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
  simp only [Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots (quarticP_ne_zero_of_pos (by norm_num : (0 : ℝ) < 3))] at hu₁
  obtain ⟨hP, hu₁_pos⟩ := hu₁
  have hP' : (quarticP 3).eval u₁ = 0 := hP.eq_zero
  obtain ⟨u₂, ⟨hu₂_pos, hc1, hc2⟩, _⟩ :=
    sysI22_existsUnique_of_quarticP (by norm_num) (by norm_num) hP'
  have hne_u : u₁ ≠ u₂ := by
    rintro rfl
    have hev : (u₁ - 1) * (-2 * u₁ ^ 2 + 2 * u₁ - 1) = 0 := by
      rw [caseTwoEq1_def] at hc1; field_simp at hc1; linarith
    rcases mul_eq_zero.mp hev with h1 | hq
    · have hu1 : u₁ = 1 := sub_eq_zero.mp h1
      rw [hu1, eval_quarticP] at hP'; norm_num at hP'
    · nlinarith [sq_nonneg (2 * u₁ - 1)]
  have hne_z : u₁ ^ 2 ≠ u₂ ^ 2 := fun h ↦ hne_u (by nlinarith)
  have hexp : Real.exp (1 * Real.log 9) = 9 := by rw [one_mul, Real.exp_log (by norm_num)]
  have ha3 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨u₁ ^ 2, u₂ ^ 2, sq_pos_of_pos hu₁_pos, sq_pos_of_pos hu₂_pos, hne_z,
    (caseTwoEq_iff_sysI21 (by decide) (by norm_num) (by norm_num) hu₁_pos hu₂_pos).mpr
      ⟨hc1, hc2⟩, ?_⟩
  rw [hexp, satisfiesTransInvEq_i2Vec_iff (by decide) (by decide) (by norm_num) (by norm_num)
    (by rw [ha3]; norm_num)]
  exact fun ⟨h, _⟩ ↦ hne_z h

private lemma log_sq_rpow_half {a : ℝ} (ha : 0 < a) :
    Real.exp (1 * Real.log (a ^ 2)) ^ (1 / 2 : ℝ) = a := by
  rw [one_mul, Real.exp_log (sq_pos_of_pos ha), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]

/-- Concrete discrepancies vs the printed statement of `k2ti3`:
1. `critCross1 > 2.195 > 2.179` and `critCross2 < 3.975 < 4.071`.
2. At `a = 3/2`, `sysI21` has `1 ≠ 2` solutions and `I_2 ∩ Fix(W)` has `1 ≠ 2` TIGMs.
3. At `a = 3`, `sysI21` has `3 ≠ 4` solutions and `I_2 ∩ Fix(W)` has `1 ≠ 4` TIGMs.
4. At `a = 4`, `sysI21` has `4 ≠ 6` solutions (`4 ≠ 5`) and `I_2 ∩ Fix(W)` has `2 ≠ 6` TIGMs.
5. At `a = 5`, `sysI21` has `7 ≠ 8` solutions and `I_2 ∩ Fix(W)` has `3 ≠ 8` TIGMs. -/
theorem counterexample_k2ti3_discrepancies :
    ((2179 / 1000 : ℝ) < critCross1 ∧ critCross2 < 4071 / 1000) ∧
    ({p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 (3 / 2) (3 / 2) p.1 p.2}.ncard ≠ 2 ∧
      (transInvI2Measures 2 3 (Real.log (9 / 4)) (Real.log (9 / 4)) (1 / 2) 1).ncard ≠ 2) ∧
    ({p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 3 3 p.1 p.2}.ncard ≠ 4 ∧
      (transInvI2Measures 2 3 (Real.log 9) (Real.log 9) (1 / 2) 1).ncard ≠ 4) ∧
    ({p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 4 4 p.1 p.2}.ncard ≠ 6 ∧
      (transInvI2Measures 2 3 (Real.log 16) (Real.log 16) (1 / 2) 1).ncard ≠ 6) ∧
    ({p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 5 5 p.1 p.2}.ncard ≠ 8 ∧
      (transInvI2Measures 2 3 (Real.log 25) (Real.log 25) (1 / 2) 1).ncard ≠ 8) := by
  have ha1 := critA1_mem_Ioo; have hc1 := critCross1_mem_Ioo
  have hb3 := critB3_mem_Ioo; have hc2 := critCross2_mem_Ioo; have ha2 := critA2_mem_Ioo
  have h1 := (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)).1
    (by linarith [ha1.1])
  have h3 := (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 3) (by norm_num)).2.2.2.2.1
    ⟨by linarith [hc1.2], by linarith [hb3.1]⟩
  have h4 :=
    (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 4) (by norm_num)).2.2.2.2.2.2.2.2.2.1 rfl
  have h5 :=
    (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 5) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2
      (by linarith [ha2.2])
  have hm1 := (theorem_k2ti3_fixedPoints_I2 (Real.log (9 / 4)) (Real.log (9 / 4)) (1 / 2) 1
    (by norm_num) (by ring) (by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
      norm_num)).1 (by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
    linarith [hb3.1])
  have hm3 := (theorem_k2ti3_fixedPoints_I2 (Real.log 9) (Real.log 9) (1 / 2) 1
    (by norm_num) (by ring) (by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]; norm_num)).1 (by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
    linarith [hb3.1])
  have hm4 := (theorem_k2ti3_fixedPoints_I2 (Real.log 16) (Real.log 16) (1 / 2) 1
    (by norm_num) (by ring) (by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]; norm_num)).2.1 (by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]; exact Or.inr rfl)
  have hm5 := (theorem_k2ti3_fixedPoints_I2 (Real.log 25) (Real.log 25) (1 / 2) 1
    (by norm_num) (by ring) (by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]; norm_num)).2.2 (by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
    exact ⟨by linarith [hb3.2], by norm_num⟩)
  exact ⟨⟨by linarith [hc1.1], by linarith [hc2.2]⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Concrete verification of Figures 1–3 at `a = 3/2, 3, 5`:
* `a = 3/2`: `0` positive roots of `quarticP`, `1` `(sys i21)` solution, `1` TIGM in `I₂ ∩ Fix(W)`.
* `a = 3`: `2` positive roots of `quarticP`, `3` `(sys i21)` solutions, `1` TIGM in `I₂ ∩ Fix(W)`.
* `a = 5`: `4` positive roots of `quarticP`, `7` `(sys i21)` solutions, `3` TIGMs in `I₂ ∩ Fix(W)`.
-/
theorem figures_witnesses_a_3_2_3_5 :
    (((quarticP (3 / 2)).roots.toFinset.filter (0 < ·)).card = 0 ∧
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 (3 / 2) (3 / 2) p.1 p.2}.ncard = 1 ∧
      (transInvI2Measures 2 3 (Real.log (9 / 4)) (Real.log (9 / 4)) (1 / 2) 1).ncard = 1) ∧
    (((quarticP 3).roots.toFinset.filter (0 < ·)).card = 2 ∧
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 3 3 p.1 p.2}.ncard = 3 ∧
      (transInvI2Measures 2 3 (Real.log 9) (Real.log 9) (1 / 2) 1).ncard = 1) ∧
    (((quarticP 5).roots.toFinset.filter (0 < ·)).card = 4 ∧
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 5 5 p.1 p.2}.ncard = 7 ∧
      (transInvI2Measures 2 3 (Real.log 25) (Real.log 25) (1 / 2) 1).ncard = 3) := by
  have ha1 := critA1_mem_Ioo; have hc1 := critCross1_mem_Ioo
  have hb3 := critB3_mem_Ioo; have ha2 := critA2_mem_Ioo
  refine ⟨⟨(numPosRoots_quarticP (by norm_num : (0 : ℝ) < 3 / 2)).1 (by linarith [ha1.1]),
      (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)).1
        (by linarith [ha1.1]),
      (theorem_k2ti3_fixedPoints_I2 (Real.log (9 / 4)) (Real.log (9 / 4)) (1 / 2) 1
        (by norm_num) (by ring) (by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
          norm_num)).1 (by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
        linarith [hb3.1]) |>.2⟩,
    ⟨quarticP_posRootCount_three,
      (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 3) (by norm_num)).2.2.2.2.1
        ⟨by linarith [hc1.2], by linarith [hb3.1]⟩,
      (theorem_k2ti3_fixedPoints_I2 (Real.log 9) (Real.log 9) (1 / 2) 1
        (by norm_num) (by ring) (by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]; norm_num)).1 (by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
        linarith [hb3.1]) |>.2⟩,
    ⟨(numPosRoots_quarticP (by norm_num : (0 : ℝ) < 5)).2.2.2.2 (by linarith [ha2.2]),
      (theorem_k2ti3_sysI21 (by norm_num : (0 : ℝ) < 5) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.2
        (by linarith [ha2.2]),
      (theorem_k2ti3_fixedPoints_I2 (Real.log 25) (Real.log 25) (1 / 2) 1
        (by norm_num) (by ring) (by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
          norm_num)).2.2 (by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_sq_rpow_half (by norm_num)]
        exact ⟨by linarith [hb3.2], by norm_num⟩) |>.2⟩⟩

/-- Repaired comparison remark (`comp`): for `a > critA2`, `(sys i21)` has `7 = 2^3 - 1`
solutions separated by the `6` ordered critical thresholds
`critA1 < critCross1 < critB3 < critCross2 < 4 < critA2`, while `I₂ ∩ Fix(W)` under
`J_P₀ = α / (1 - α) * J_I₀` yields `3` TIGMs. -/
theorem remark_comp_repaired (J_I₀ J_P₀ α β : ℝ) (hα : α < 1) (hJ : J_P₀ = α / (1 - α) * J_I₀)
    (hgt : critA2 < Real.exp (β * J_I₀) ^ α) :
    let a := Real.exp (β * J_I₀) ^ α
    (1 < critA1 ∧ critA1 < critCross1 ∧ critCross1 < critB3 ∧
      critB3 < critCross2 ∧ critCross2 < 4 ∧ 4 < critA2) ∧
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}.ncard = 2 ^ 3 - 1 ∧
    (transInvI2Measures 2 3 J_I₀ J_P₀ α β).ncard = 3 := by
  intro a
  have hord := crit_ordering
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have ha1 : a ≠ 1 := by linarith [hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1,
    hord.2.2.2.2.2]
  have hsys : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ SatisfiesSysI21 3 a a p.1 p.2}.ncard = 7 :=
    (theorem_k2ti3_sysI21 ha_pos ha1).2.2.2.2.2.2.2.2.2.2.2.2 hgt
  have hm : (transInvI2Measures 2 3 J_I₀ J_P₀ α β).ncard = 3 :=
    ((theorem_k2ti3_fixedPoints_I2 J_I₀ J_P₀ α β hα hJ ha1).2.2
      ⟨by linarith [hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2],
       by linarith [hord.2.2.2.2.2]⟩).2
  exact ⟨hord, by rw [hsys]; norm_num, hm⟩

end RepairedTheoremAndWitnesses

end Papers.arxiv_2511_01507
