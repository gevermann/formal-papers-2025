module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_64.CompositionBasis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Universal Sequences of Tensors and Limited Universality

This module formalizes Sections 1.1–1.2 and Sections 3.2–3.6 of the paper:
- Conjecture 1 (Strassen's asymptotic rank conjecture) and Conjecture 2 (Extended ARC).
- Lemma 17 and Lemma 29: maximum rank / asymptotic rank in the composition basis controls
  `L_{Δ, q}` and `F^Δ`.
- Corollary 18, Corollary 20, and Corollary 21 (win-win dichotomy).
- Definition 22, Theorem 3 / Theorem 23 (`σ(𝒰_d) = σ(d)`), and Theorem 4 / Theorem 32
  (`σ(𝒰_Δ) = σ(Δ)`), with a complete blocking proof for the upper bound direction.
- Theorem 6 / Theorem 24: diagonal sequence `D_d = U_{d, d^4}` satisfies
  `lim_{d → ∞} σ(D_d) = lim_{d → ∞} σ(d)`.
- Lemma 25, Lemma 26, Corollary 27 (limited universality of matrix multiplication), Lemma 30
  (support-localized `MM_Δ`), a counterexample `corollary31_literal_false` to the literal
  missing-exponent statement of Corollary 31, and the sharp repaired `corollary31_repaired`.
- Definition 33 and Theorem 5 / Theorem 34: universal sequence of tight zero-one-valued tensors
  for Strassen's asymptotic rank conjecture.
-/

public section

namespace Papers.lipics_itcs_2025_64

open Cslib Cslib.Tensor Filter Finset Matrix
open scoped Topology

/-! ### Asymptotic bounds on binomial coefficients -/

section BinomialAsymptotics

/-- Elementary bound `((k + q).choose k) ≤ (k + q) ^ k`. -/
theorem choose_add_le_pow (k q : ℕ) : (k + q).choose k ≤ (k + q) ^ k :=
  (Nat.choose_le_descFactorial (k + q) k).trans (Nat.descFactorial_le_pow (k + q) k)

/-- `(n : ℝ) ^ (1 / n) → 1` as `n → ∞`. -/
theorem tendsto_nat_rpow_inv :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop
      (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hlog.comp tendsto_natCast_atTop_atTop)
  rw [Real.exp_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn0, div_eq_mul_inv]

/-- For fixed `k`, `((k + q).choose k) ^ (1 / q) → 1` as `q → ∞`. -/
theorem tendsto_choose_rpow_inv (k : ℕ) :
    Tendsto (fun q : ℕ => ((k + q).choose k : ℝ) ^ (q : ℝ)⁻¹) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun q : ℕ => (((k + q : ℕ) : ℝ) ^ (q : ℝ)⁻¹) ^ k) atTop (𝓝 1) from ?_) ?_ ?_
  · have hadd : Tendsto (fun q : ℕ => k + q) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have h1 : Tendsto (fun q : ℕ => ((k + q : ℕ) : ℝ) ^ ((k + q : ℕ) : ℝ)⁻¹) atTop (𝓝 1) :=
      tendsto_nat_rpow_inv.comp hadd
    have hpow : Tendsto (fun q : ℕ => (((k + q : ℕ) : ℝ) ^ ((k + q : ℕ) : ℝ)⁻¹) ^
        (((k + q : ℕ) : ℝ) / (q : ℝ))) atTop (𝓝 ((1 : ℝ) ^ (1 : ℝ))) := by
      have hrat : Tendsto (fun q : ℕ => ((k + q : ℕ) : ℝ) / (q : ℝ)) atTop (𝓝 1) := by
        have h : Tendsto (fun q : ℕ => (k : ℝ) / (q : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with q hq
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hq0]
      exact (Tendsto.rpow h1 hrat (Or.inl one_ne_zero))
    rw [Real.one_rpow] at hpow
    have h2 : Tendsto (fun q : ℕ => ((k + q : ℕ) : ℝ) ^ (q : ℝ)⁻¹) atTop (𝓝 1) := by
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with q hq
      have hkq : (0 : ℝ) < ((k + q : ℕ) : ℝ) := by positivity
      have hkq0 : ((k + q : ℕ) : ℝ) ≠ 0 := hkq.ne'
      rw [← Real.rpow_mul hkq.le]
      congr 1
      field_simp [hkq0]
    simpa using h2.pow k
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hpos : 1 ≤ (k + q).choose k := Nat.choose_pos (by omega)
    exact Real.one_le_rpow (by exact_mod_cast hpos) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hle : ((k + q).choose k : ℝ) ≤ ((k + q : ℕ) : ℝ) ^ k := by
      exact_mod_cast choose_add_le_pow k q
    calc ((k + q).choose k : ℝ) ^ (q : ℝ)⁻¹
        ≤ (((k + q : ℕ) : ℝ) ^ k) ^ (q : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ = (((k + q : ℕ) : ℝ) ^ (q : ℝ)⁻¹) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

/-- For the diagonal choice `q = d ^ 4`,
`((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1)) ^ (1 / d ^ 4) → 1`. -/
theorem tendsto_diag_choose_rpow_inv :
    Tendsto (fun d : ℕ => ((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ) ^
      ((d ^ 4 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
  have hupper : Tendsto (fun d : ℕ => (2 : ℝ) ^ (d : ℝ)⁻¹ * ((d : ℝ) ^ (d : ℝ)⁻¹) ^ 4)
      atTop (𝓝 (1 * 1 ^ 4)) := by
    have h2 : Tendsto (fun d : ℕ => (2 : ℝ) ^ (d : ℝ)⁻¹) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [Real.rpow_zero] at h2
    exact h2.mul (tendsto_nat_rpow_inv.pow 4)
  rw [one_pow, mul_one] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hpos : 1 ≤ (d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) := Nat.choose_pos (by omega)
    exact Real.one_le_rpow (by exact_mod_cast hpos) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd3 : d ^ 3 ≤ d ^ 4 := Nat.pow_le_pow_right hd (by norm_num)
    have hle1 : (d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) ≤ (2 * d ^ 4) ^ (d ^ 3) := by
      calc (d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1)
          ≤ (d ^ 3 - 1 + d ^ 4) ^ (d ^ 3 - 1) := choose_add_le_pow _ _
        _ ≤ (2 * d ^ 4) ^ (d ^ 3 - 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * d ^ 4) ^ (d ^ 3) := Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
    have hle1' : ((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ) ≤
        ((2 * (d : ℝ) ^ 4) ^ (d ^ 3)) := by exact_mod_cast hle1
    have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
    calc ((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹
        ≤ ((2 * (d : ℝ) ^ 4) ^ (d ^ 3)) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle1' (by positivity)
      _ = (2 * (d : ℝ) ^ 4) ^ (d : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          field_simp [hd0.ne']
      _ = (2 : ℝ) ^ (d : ℝ)⁻¹ * ((d : ℝ) ^ 4) ^ (d : ℝ)⁻¹ :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (d : ℝ)⁻¹ * ((d : ℝ) ^ (d : ℝ)⁻¹) ^ 4 := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
            ← Real.rpow_mul hd0.le, mul_comm]

end BinomialAsymptotics

/-! ### Lemmas 17 & 29 and Corollaries 18, 20, 21 -/

section CompositionRankControl

variable {F : Type*} [Field F]

/-- **Lemma 29 (Rank version):** If every `T^{(g)}` (`g ∈ C_q^Δ`) has rank at most `r`, then every
tensor in `L_{Δ, q}` has rank at most `r * (|Δ| - 1 + q).choose (|Δ| - 1)`. -/
theorem lemma29_rank {d q r : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty)
    (hr : ∀ g : Comp Δ q, tensorRank (compTensor F q g.1) ≤ r)
    {T : Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)}
    (hT : T ∈ compSpan F Δ q) :
    tensorRank T ≤ r * (Δ.card - 1 + q).choose (Δ.card - 1) := by
  have hrepr : T = ∑ g : Comp Δ q,
      (compBasis F Δ q).repr ⟨T, hT⟩ g • compTensor F q g.1 := by
    have h0 := congrArg Subtype.val ((compBasis F Δ q).sum_repr ⟨T, hT⟩).symm
    rw [Submodule.coe_sum] at h0
    simpa [SetLike.val_smul, compBasis_apply] using h0
  rw [hrepr]
  calc tensorRank (∑ g : Comp Δ q, (compBasis F Δ q).repr ⟨T, hT⟩ g • compTensor F q g.1)
      ≤ ∑ g : Comp Δ q, tensorRank ((compBasis F Δ q).repr ⟨T, hT⟩ g • compTensor F q g.1) :=
        tensorRank_sum_le _ _
    _ ≤ ∑ g : Comp Δ q, tensorRank (compTensor F q g.1) :=
        Finset.sum_le_sum fun g _ => tensorRank_smul_le _ _
    _ ≤ ∑ _g : Comp Δ q, r := Finset.sum_le_sum fun g _ => hr g
    _ = r * (Δ.card - 1 + q).choose (Δ.card - 1) := by
        rw [Finset.sum_const, Finset.card_univ, card_comp_eq_choose hΔ q, smul_eq_mul, mul_comm]

/-- **Lemma 29 (Asymptotic rank version, part 1):** If every `T^{(g)}` (`g ∈ C_q^Δ`) has
asymptotic rank at most `r`, then every tensor in `L_{Δ, q}` has asymptotic rank at most
`r * (|Δ| - 1 + q).choose (|Δ| - 1)`. -/
theorem lemma29_asympRank {d q : ℕ} {r : ℝ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (hΔ : Δ.Nonempty) (hr : ∀ g : Comp Δ q, asympRank (compTensor F q g.1) ≤ r)
    {T : Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)}
    (hT : T ∈ compSpan F Δ q) :
    asympRank T ≤ r * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) := by
  have hrepr : T = ∑ g : Comp Δ q,
      (compBasis F Δ q).repr ⟨T, hT⟩ g • compTensor F q g.1 := by
    have h0 := congrArg Subtype.val ((compBasis F Δ q).sum_repr ⟨T, hT⟩).symm
    rw [Submodule.coe_sum] at h0
    simpa [SetLike.val_smul, compBasis_apply] using h0
  rw [hrepr]
  calc asympRank (∑ g : Comp Δ q, (compBasis F Δ q).repr ⟨T, hT⟩ g • compTensor F q g.1)
      ≤ ∑ g : Comp Δ q, asympRank ((compBasis F Δ q).repr ⟨T, hT⟩ g • compTensor F q g.1) :=
        asympRank_sum_le _ _
    _ ≤ ∑ g : Comp Δ q, asympRank (compTensor F q g.1) :=
        Finset.sum_le_sum fun g _ => asympRank_smul_le _ _
    _ ≤ ∑ _g : Comp Δ q, r := Finset.sum_le_sum fun g _ => hr g
    _ = r * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_comp_eq_choose hΔ q, nsmul_eq_mul, mul_comm]

/-- **Lemma 29 (Asymptotic rank version, part 2):** Under the same hypothesis (with `q ≥ 1`),
every tensor `S ∈ F^Δ` has asymptotic rank at most `(r * (|Δ| - 1 +
  q).choose (|Δ| - 1)) ^ (1 / q)`. -/
theorem lemma29_asympRank_root {d q : ℕ} (hq : 1 ≤ q) {r : ℝ}
    {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty)
    (hr : ∀ g : Comp Δ q, asympRank (compTensor F q g.1) ≤ r)
    {S : Tensor F (Fin d) (Fin d) (Fin d)} (hS : HasSupportIn Δ S) :
    asympRank S ≤ (r * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ)) ^ (q : ℝ)⁻¹ := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hpow : asympRank S ^ q ≤ r * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) := by
    rw [← asympRank_tpow q S]
    exact lemma29_asympRank hΔ hr (tpow_mem_compSpan q hS)
  calc asympRank S = (asympRank S ^ q) ^ (q : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (asympRank_nonneg S),
          mul_inv_cancel₀ hq0, Real.rpow_one]
    _ ≤ (r * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ)) ^ (q : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (asympRank_nonneg S) q) hpow (by positivity)

/-- **Lemma 17 (Rank version):** Maximum rank in the composition basis controls rank in
`L_{d, q}`. -/
theorem lemma17_rank {d q r : ℕ} (hd : 1 ≤ d)
    (hr : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
      tensorRank (compTensor F q g.1) ≤ r)
    {T : Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)}
    (hT : T ∈ fullCompSpan F d q) :
    tensorRank T ≤ r * (d ^ 3 - 1 + q).choose (d ^ 3 - 1) := by
  have hne : (Finset.univ : Finset (Fin d × Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Fin d × Fin d × Fin d)).card = d ^ 3 := by
    simp [pow_succ, mul_assoc]
  simpa only [hcard] using lemma29_rank hne hr hT

/-- **Lemma 17 (Asymptotic rank version):** Maximum asymptotic rank in the composition basis
controls asymptotic rank in `L_{d, q}` and in `(F^d)^{⊗ 3}`. -/
theorem lemma17_asympRank_root {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) {r : ℝ}
    (hr : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
      asympRank (compTensor F q g.1) ≤ r)
    (S : Tensor F (Fin d) (Fin d) (Fin d)) :
    asympRank S ≤ (r * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹ := by
  have hne : (Finset.univ : Finset (Fin d × Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Fin d × Fin d × Fin d)).card = d ^ 3 := by
    simp [pow_succ, mul_assoc]
  simpa only [hcard] using lemma29_asympRank_root hq hne hr (hasSupportIn_univ S)

end CompositionRankControl

/-- **Conjecture 2 (Extended asymptotic rank conjecture):** Every tensor in `F^{d × d × d}`
(`d ≥ 1`) has asymptotic rank at most `d` (equivalently, `σ(d) = 1` for all `d ≥ 2`). -/
def ExtendedAsymptoticRankConjecture (F : Type*) [Field F] : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ T : Tensor F (Fin d) (Fin d) (Fin d), asympRank T ≤ d

section CompositionRankControl2

variable {F : Type*} [Field F]

/-- Extended ARC is equivalent to `σ(d) = 1` for all `d ≥ 2`. -/
theorem extendedARC_iff_supExponent_eq_one :
    ExtendedAsymptoticRankConjecture F ↔ ∀ d : ℕ, 2 ≤ d → supExponent F d = 1 := by
  constructor
  · intro h d hd
    apply le_antisymm _ (one_le_supExponent hd)
    refine supExponent_le_of_forall (by omega) fun T hT => ?_
    rw [tensorExponent_eq_logb hd hT]
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    calc Real.logb (d : ℝ) (asympRank T)
        ≤ Real.logb (d : ℝ) (d : ℝ) :=
          Real.logb_le_logb_of_le hd1 (by linarith [one_le_asympRank_of_ne_zero hT])
            (h d (by omega) T)
      _ = 1 := Real.logb_self_eq_one hd1
  · intro h d hd T
    by_cases hd2 : 2 ≤ d
    · calc asympRank T ≤ (d : ℝ) ^ supExponent F d := asympRank_le_rpow_supExponent hd T
        _ = (d : ℝ) ^ (1 : ℝ) := by rw [h d hd2]
        _ = (d : ℝ) := Real.rpow_one _
    · have hd1 : d = 1 := by omega
      subst hd1
      simpa using asympRank_le_sq T

/-- **Corollary 18 (The composition basis suffices for the extended ARC):**
If there exist arbitrarily large `d` such that for arbitrarily large `q`, every `T^{(g)}`
(`g ∈ C_q^{[d]^3}`) has asymptotic rank at most `d ^ q`, then the extended ARC holds for all
tensors. -/
theorem corollary18_compBasis_suffices
    (hS : ∀ D : ℕ, ∃ d ≥ D, 1 ≤ d ∧ ∀ Q : ℕ, ∃ q ≥ Q, 1 ≤ q ∧
      ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        asympRank (compTensor F q g.1) ≤ ((d ^ q : ℕ) : ℝ)) :
    ExtendedAsymptoticRankConjecture F := by
  rw [extendedARC_iff_supExponent_eq_one]
  have hlim_le : (⨆ m : ℕ, supExponent F (m + 1)) ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlim := lemma19_tendsto_supExponent F
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨D, hD⟩ := hlim (ε / 2) (half_pos hε)
    obtain ⟨d, hdD, hd1, hq_ex⟩ := hS (max D 2)
    have hd2 : 2 ≤ d := (le_max_right D 2).trans hdD
    have hσd_le : supExponent F d ≤ 1 := by
      refine supExponent_le_of_forall hd1 fun T hT => ?_
      have hRT : asympRank T ≤ d := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hch := tendsto_choose_rpow_inv (d ^ 3 - 1)
        have hmul : Tendsto (fun q : ℕ =>
            (d : ℝ) * (((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹)) atTop
            (𝓝 ((d : ℝ) * 1)) := tendsto_const_nhds.mul hch
        rw [mul_one] at hmul
        rw [Metric.tendsto_atTop] at hmul
        obtain ⟨Q, hQ⟩ := hmul δ hδ
        obtain ⟨q, hqQ, hq1, hcomp⟩ := hq_ex Q
        have hroot := lemma17_asympRank_root hd1 hq1 hcomp T
        have hrew : (((d ^ q : ℕ) : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹ =
            (d : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹ := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
            ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d),
            mul_inv_cancel₀ (by positivity : (q : ℝ) ≠ 0), Real.rpow_one]
        rw [hrew] at hroot
        have hdist := hQ q hqQ
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      rw [tensorExponent_eq_logb hd2 hT]
      have hd1' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      calc Real.logb (d : ℝ) (asympRank T)
          ≤ Real.logb (d : ℝ) (d : ℝ) :=
            Real.logb_le_logb_of_le hd1' (by linarith [one_le_asympRank_of_ne_zero hT]) hRT
        _ = 1 := Real.logb_self_eq_one hd1'
    have hdist := hD d ((le_max_left D 2).trans hdD)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hbdd : BddAbove (Set.range fun m : ℕ => supExponent F (m + 1)) :=
    ⟨2, by rintro _ ⟨m, rfl⟩; exact supExponent_le_two (Nat.succ_pos m)⟩
  intro d hd
  apply le_antisymm _ (one_le_supExponent hd)
  have hmem : supExponent F d = supExponent F ((d - 1) + 1) := by congr 1; omega
  rw [hmem]
  exact (le_ciSup hbdd (d - 1)).trans hlim_le

/-- **Corollary 20 (The composition bases govern tensor exponents):**
For all `τ ≥ 0`, every composition basis tensor `T^{(g)}` (`d ≥ 1, q ≥ 1, g ∈ C_q^{[d]^3}`) has
asymptotic rank at most `(d ^ q) ^ τ` iff every tensor `T ∈ F^{d × d × d}` (`d ≥ 1`) has
asymptotic rank at most `d ^ τ`. -/
theorem corollary20_compBasis_governs_exponents {τ : ℝ} (_hτ : 0 ≤ τ) :
    (∀ (d q : ℕ), 1 ≤ d → 1 ≤ q →
      ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        asympRank (compTensor F q g.1) ≤ ((d ^ q : ℕ) : ℝ) ^ τ) ↔
    (∀ (d : ℕ), 1 ≤ d → ∀ T : Tensor F (Fin d) (Fin d) (Fin d),
      asympRank T ≤ (d : ℝ) ^ τ) := by
  constructor
  · intro h d hd T
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hch := tendsto_choose_rpow_inv (d ^ 3 - 1)
    have hmul : Tendsto (fun q : ℕ =>
        (d : ℝ) ^ τ * (((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹)) atTop
        (𝓝 ((d : ℝ) ^ τ * 1)) := tendsto_const_nhds.mul hch
    rw [mul_one] at hmul
    rw [Metric.tendsto_atTop] at hmul
    obtain ⟨Q, hQ⟩ := hmul ε hε
    let q := max Q 1
    have hq1 : 1 ≤ q := le_max_right Q 1
    have hroot := lemma17_asympRank_root hd hq1 (h d q hd hq1) T
    have hrew : ((((d ^ q : ℕ) : ℝ) ^ τ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹ =
        (d : ℝ) ^ τ * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) ^ (q : ℝ)⁻¹ := by
      rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _), Nat.cast_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d),
        ← Real.rpow_mul (Nat.cast_nonneg d)]
      congr 2
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      field_simp [hq0]
    rw [hrew] at hroot
    have hdist := hQ q (le_max_left Q 1)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  · intro h d q hd _ g
    let T' : Tensor F (Fin (d ^ q)) (Fin (d ^ q)) (Fin (d ^ q)) :=
      Tensor.reindex finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv
        (compTensor F q g.1)
    have hre : asympRank (compTensor F q g.1) = asympRank T' := (asympRank_reindex _ _ _ _).symm
    rw [hre]
    exact h (d ^ q) (Nat.one_le_pow q d hd) T'

end CompositionRankControl2

/-- **Corollary 21 (Win-win dichotomy):** Either the extended asymptotic rank conjecture holds
(which implies `ω = 2`), or for every constant `C : ℕ` there exists a fixed `d ≥ 2` such that for
all sufficiently large `q` there is a composition `g ∈ C_q^{[d]^3}` whose tensor
`T^{(g)} ∈ (F^{d^q})^{⊗ 3}` has asymptotic rank (and hence rank) strictly greater than `C * d^q`. -/
theorem corollary21_dichotomy (F : Type*) [Field F] :
    (ExtendedAsymptoticRankConjecture F ∧ omega F = 2) ∨
    (∃ d ≥ 2, ∀ C : ℕ, ∀ᶠ q in atTop,
      ∃ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        (C : ℝ) * ((d ^ q : ℕ) : ℝ) < asympRank (compTensor F q g.1) ∧
        (C : ℝ) * ((d ^ q : ℕ) : ℝ) < (tensorRank (compTensor F q g.1) : ℝ)) := by
  by_cases hARC : ExtendedAsymptoticRankConjecture F
  · left
    refine ⟨hARC, ?_⟩
    apply le_antisymm _ (two_le_omega F)
    have h4 : supExponent F 4 = 1 := (extendedARC_iff_supExponent_eq_one.mp hARC) 4 (by norm_num)
    have hle : tensorExponent (mm2Tensor F) ≤ 1 :=
      (tensorExponent_le_supExponent (by norm_num) (mm2Tensor_ne_zero F)).trans_eq h4
    rw [omega_eq_two_mul_tensorExponent]
    linarith
  · right
    unfold ExtendedAsymptoticRankConjecture at hARC
    push Not at hARC
    obtain ⟨d, hd1, T, hTgt⟩ := hARC
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd_eq : d = 1 := by omega
      subst hd_eq
      have hle : asympRank T ≤ 1 := by simpa using asympRank_le_sq T
      norm_num at hTgt
      linarith
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hratio : 1 < asympRank T / (d : ℝ) := (one_lt_div hdpos).mpr hTgt
    refine ⟨d, hd2, fun C => ?_⟩
    have hlim : Tendsto (fun q : ℕ =>
        ((C : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ)) ^ (q : ℝ)⁻¹)
        atTop (𝓝 (if C = 0 then 0 else 1)) := by
      by_cases hC : C = 0
      · subst hC
        simp only [↓reduceIte, Nat.cast_zero, zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with q hq
        rw [Real.zero_rpow (by positivity)]
      · rw [ite_eq_right hC]
        have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
        have hC1 : Tendsto (fun q : ℕ => (C : ℝ) ^ (q : ℝ)⁻¹) atTop (𝓝 ((C : ℝ) ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hCpos.ne').tendsto.comp
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [Real.rpow_zero] at hC1
        have hprod := hC1.mul (tendsto_choose_rpow_inv (d ^ 3 - 1))
        rw [one_mul] at hprod
        refine hprod.congr' (Eventually.of_forall fun q => ?_)
        exact (Real.mul_rpow hCpos.le (Nat.cast_nonneg _)).symm
    have hlt_lim : (if C = 0 then (0 : ℝ) else 1) < asympRank T / (d : ℝ) := by
      split_ifs <;> linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt_lim), eventually_ge_atTop 1] with q hq hq1
    have hstrict : (C : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) <
        (asympRank T / (d : ℝ)) ^ q := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hq
        (by positivity : (0 : ℝ) < (q : ℝ))
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_natCast] at hpow
    by_contra hall
    push Not at hall
    have hbound : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        asympRank (compTensor F q g.1) ≤ (C : ℝ) * ((d ^ q : ℕ) : ℝ) := fun g => by
      by_contra hgt
      push Not at hgt
      exact not_le.mpr (hgt.trans_le (asympRank_le_tensorRank _)) (hall g hgt)
    have hle := lemma17_asympRank_root hd1 hq1 hbound T
    have hpow_le : asympRank T ^ q ≤
        (C : ℝ) * ((d ^ q : ℕ) : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) := by
      have h1 := Real.rpow_le_rpow (asympRank_nonneg T) hle (Nat.cast_nonneg q)
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_natCast] at h1
    have hdiv_le : (asympRank T / (d : ℝ)) ^ q ≤
        (C : ℝ) * ((d ^ 3 - 1 + q).choose (d ^ 3 - 1) : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hdpos q)]
      exact hpow_le.trans_eq (by push_cast; ring)
    linarith

/-! ### Explicit Universal Sequences: Theorems 3, 4, 6, 23, 24, 32 -/

section UniversalSequences

/-- The support-localized worst-case exponent `σ(Δ) = sup_{T ∈ F^Δ, T ≠ 0} σ(T)`. -/
noncomputable def supportExponent (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) : ℝ :=
  sSup {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
    HasSupportIn Δ T ∧ T ≠ 0 ∧ σ = tensorExponent T}

/-- `supportExponent F Finset.univ = supExponent F d`. -/
theorem supportExponent_univ (F : Type*) [Field F] (d : ℕ) :
    supportExponent F (Finset.univ : Finset (Fin d × Fin d × Fin d)) = supExponent F d := by
  rw [supportExponent, supExponent_eq_sSup]
  congr 1
  ext σ
  simp [hasSupportIn_univ]

variable {F : Type*} [Field F]

/-- The exponent set for nonempty `Δ` is nonempty. -/
theorem nonempty_supportExponent_set {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (hΔ : Δ.Nonempty) :
    {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
      HasSupportIn Δ T ∧ T ≠ 0 ∧ σ = tensorExponent T}.Nonempty := by
  obtain ⟨⟨i₀, j₀, k₀⟩, hmem⟩ := hΔ
  let T : Tensor F (Fin d) (Fin d) (Fin d) :=
    fun i j k => if i = i₀ ∧ j = j₀ ∧ k = k₀ then 1 else 0
  refine ⟨tensorExponent T, T, ?_, ?_, rfl⟩
  · rw [hasSupportIn_iff]
    intro i j k hnot
    by_contra hne
    have : i = i₀ ∧ j = j₀ ∧ k = k₀ := by
      by_contra h
      exact hne (ite_eq_right h)
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact hnot hmem
  · intro h0
    have := congrFun (congrFun (congrFun h0 i₀) j₀) k₀
    simp [T] at this

/-- The exponent set for `Δ` is bounded above by `2` (for `d ≥ 1`). -/
theorem bddAbove_supportExponent_set {d : ℕ} (hd : 1 ≤ d)
    (Δ : Finset (Fin d × Fin d × Fin d)) :
    BddAbove {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
      HasSupportIn Δ T ∧ T ≠ 0 ∧ σ = tensorExponent T} :=
  ⟨2, by rintro _ ⟨T, _, _, rfl⟩; exact tensorExponent_le_two hd T⟩

/-- Exposed equation for `supportExponent F Δ`. -/
theorem supportExponent_eq_sSup {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) :
    supportExponent F Δ = sSup {σ : ℝ | ∃ T : Tensor F (Fin d) (Fin d) (Fin d),
      HasSupportIn Δ T ∧ T ≠ 0 ∧ σ = tensorExponent T} := by
  unfold supportExponent; rfl

/-- Upper bound criterion for `supportExponent F Δ`. -/
theorem supportExponent_le_of_forall {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (hΔ : Δ.Nonempty) {b : ℝ}
    (hb : ∀ T : Tensor F (Fin d) (Fin d) (Fin d),
      HasSupportIn Δ T → T ≠ 0 → tensorExponent T ≤ b) :
    supportExponent F Δ ≤ b := by
  rw [supportExponent_eq_sSup]
  refine csSup_le (nonempty_supportExponent_set (F := F) hΔ) ?_
  rintro _ ⟨T, hS, hT, rfl⟩
  exact hb T hS hT

/-- `σ(T) ≤ σ(Δ)` for every nonzero `T ∈ F^Δ`. -/
theorem tensorExponent_le_supportExponent {d : ℕ} (hd : 1 ≤ d)
    {Δ : Finset (Fin d × Fin d × Fin d)} {T : Tensor F (Fin d) (Fin d) (Fin d)}
    (hS : HasSupportIn Δ T) (hT : T ≠ 0) :
    tensorExponent T ≤ supportExponent F Δ :=
  le_csSup (bddAbove_supportExponent_set hd Δ) ⟨T, hS, hT, rfl⟩

/-- `0 ≤ σ(Δ)` for nonempty `Δ`. -/
theorem supportExponent_nonneg {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty) :
    0 ≤ supportExponent F Δ := by
  have hd : 1 ≤ d := by
    obtain ⟨⟨i, _, _⟩, _⟩ := hΔ
    exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  obtain ⟨σ, T, hS, hT, rfl⟩ := nonempty_supportExponent_set (F := F) hΔ
  exact (tensorExponent_nonneg T).trans
    (le_csSup (bddAbove_supportExponent_set hd Δ) ⟨T, hS, hT, rfl⟩)

/-- For every `T ∈ F^Δ`, `R̃(T) ≤ d ^ σ(Δ)`. -/
theorem asympRank_le_rpow_supportExponent {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (hΔ : Δ.Nonempty) {T : Tensor F (Fin d) (Fin d) (Fin d)} (hT : HasSupportIn Δ T) :
    asympRank T ≤ (d : ℝ) ^ supportExponent F Δ := by
  have hd : 1 ≤ d := by
    obtain ⟨⟨i, _, _⟩, _⟩ := hΔ
    exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  by_cases hT0 : T = 0
  · subst hT0; rw [asympRank_zero]; positivity
  · exact (asympRank_le_rpow_tensorExponent hd T).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd)
        (le_csSup (bddAbove_supportExponent_set hd Δ) ⟨T, hT, hT0, rfl⟩))

/-- The index equivalence `Comp Δ q × (Fin q → Fin d) ≃ Fin (|C_q^Δ| * d^q)`. -/
@[expose] noncomputable def univDeltaEquiv {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Comp Δ q × (Fin q → Fin d) ≃ Fin (Fintype.card (Comp Δ q) * d ^ q) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])

/-- The `q`-th tensor `U_{Δ, q} = ⨁_{g ∈ C_q^Δ} T^{(g)}` reindexed onto
`Fin (|C_q^Δ| * d^q)`. -/
@[expose] noncomputable def univDeltaTensor (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Tensor F (Fin (Fintype.card (Comp Δ q) * d ^ q))
      (Fin (Fintype.card (Comp Δ q) * d ^ q))
      (Fin (Fintype.card (Comp Δ q) * d ^ q)) :=
  Tensor.reindex (univDeltaEquiv Δ q) (univDeltaEquiv Δ q) (univDeltaEquiv Δ q)
    (Tensor.dsum fun g : Comp Δ q => compTensor F q g.1)

/-- Exposed definition of `univDeltaTensor`. -/
theorem univDeltaTensor_eq (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    univDeltaTensor F Δ q =
      Tensor.reindex (univDeltaEquiv Δ q) (univDeltaEquiv Δ q) (univDeltaEquiv Δ q)
        (Tensor.dsum fun g : Comp Δ q => compTensor F q g.1) := by
  unfold univDeltaTensor; rfl

/-- Every `U_{Δ, q}` is zero-one-valued in coordinates. -/
theorem univDeltaTensor_zero_or_one (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ)
    (x y z : Fin (Fintype.card (Comp Δ q) * d ^ q)) :
    univDeltaTensor F Δ q x y z = 0 ∨ univDeltaTensor F Δ q x y z = 1 := by
  simp only [univDeltaTensor, Tensor.reindex_apply, Tensor.dsum_apply]
  split_ifs
  · exact compTensor_zero_or_one F q _ _ _ _
  · left; rfl

/-- The support-localized universal sequence `𝒰_Δ = (U_{Δ, q} : q = 0, 1, ...)`. -/
@[expose] noncomputable def univDeltaSeq (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) : TensorSeq F where
  size q := Fintype.card (Comp Δ q) * d ^ q
  tensor q := univDeltaTensor F Δ q

/-- Exposed size of `univDeltaSeq`. -/
@[simp]
theorem univDeltaSeq_size (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    (univDeltaSeq F Δ).size q = Fintype.card (Comp Δ q) * d ^ q := rfl

/-- Exposed `q`-th tensor of `univDeltaSeq`. -/
@[simp]
theorem univDeltaSeq_tensor (F : Type*) [Zero F] [One F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    (univDeltaSeq F Δ).tensor q = univDeltaTensor F Δ q := rfl

/-- **Definition 22 (Universal sequence for fixed `d`):**
`𝒰_d = (U_{d, q} : q = 0, 1, ...)` with `U_{d, q} = ⨁_{g ∈ C_q^{[d]^3}} T^{(g)}`. -/
@[expose] noncomputable def univSeq (F : Type*) [Zero F] [One F] (d : ℕ) : TensorSeq F :=
  univDeltaSeq F (Finset.univ : Finset (Fin d × Fin d × Fin d))

/-- Exposed size of `univSeq`. -/
@[simp]
theorem univSeq_size (F : Type*) [Zero F] [One F] (d q : ℕ) :
    (univSeq F d).size q =
      Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) * d ^ q :=
  rfl

/-- Every composition basis tensor `T^{(g)}` is a direct summand of `(univSeq F d).tensor q`. -/
theorem tensorRank_compTensor_le_univSeq (F : Type*) [CommSemiring F] {d q : ℕ}
    (g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) :
    tensorRank (compTensor F q g.1) ≤ tensorRank ((univSeq F d).tensor q) := by
  simp only [univSeq, univDeltaSeq, univDeltaTensor, tensorRank_reindex]
  exact tensorRank_le_dsum
    (fun f : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q => compTensor F q f.1) g

/-- Blocking decomposition of `T^{(g)}`: splitting `Fin (m * p₀ + r)` into `m` blocks of size `p₀`
and one remainder block of size `r`, `T^{(g)}` is a sum over all compatible block compositions
`(h₁, ..., hₘ, h')` with `∑ h_j + h' = g` of the tensor product `(⊠_j T^{(h_j)}) ⊠ T^{(h')}`. -/
theorem compTensor_block_decomp {d m p₀ r : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)}
    (g : Comp Δ (m * p₀ + r)) :
    ∃ (e : ((Fin m → Fin p₀ → Fin d) × (Fin r → Fin d)) ≃ (Fin (m * p₀ + r) → Fin d)),
      compTensor F (m * p₀ + r) g.1 =
        ∑ p ∈ (Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
          (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g.1),
          Tensor.reindex e e e
            (Tensor.tprod (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (p.1 j).1)
              (compTensor F r p.2.1)) := by
  classical
  let eIdx : (Fin m × Fin p₀) ⊕ Fin r ≃ Fin (m * p₀ + r) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin r))).trans finSumFinEquiv
  let e : ((Fin m → Fin p₀ → Fin d) × (Fin r → Fin d)) ≃ (Fin (m * p₀ + r) → Fin d) :=
    ((Equiv.prodCongr (Equiv.curry (Fin m) (Fin p₀) (Fin d)).symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow (Fin m × Fin p₀) (Fin r) (Fin d)).symm).trans
      (Equiv.arrowCongr eIdx (Equiv.refl (Fin d)))
  refine ⟨e, ?_⟩
  funext I J K
  let I₁ : Fin m → Fin p₀ → Fin d := (e.symm I).1
  let I₂ : Fin r → Fin d := (e.symm I).2
  let J₁ : Fin m → Fin p₀ → Fin d := (e.symm J).1
  let J₂ : Fin r → Fin d := (e.symm J).2
  let K₁ : Fin m → Fin p₀ → Fin d := (e.symm K).1
  let K₂ : Fin r → Fin d := (e.symm K).2
  have hcount : ∀ x, tripleCount I J K x =
      (∑ j : Fin m, tripleCount (I₁ j) (J₁ j) (K₁ j) x) + tripleCount I₂ J₂ K₂ x := by
    intro x
    simp only [tripleCount_apply]
    have hbij : (Finset.univ.filter fun ℓ : Fin (m * p₀ + r) => (I ℓ, J ℓ, K ℓ) = x).card =
        (Finset.univ.filter fun w : (Fin m × Fin p₀) ⊕ Fin r =>
          (I (eIdx w), J (eIdx w), K (eIdx w)) = x).card := by
      refine Finset.card_bij (fun ℓ _ => eIdx.symm ℓ) ?_ ?_ ?_
      · intro ℓ hℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hℓ ⊢
        exact hℓ
      · intro a _ b _ h; exact eIdx.symm.injective h
      · intro w hw
        refine ⟨eIdx w, ?_, eIdx.symm_apply_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw
    rw [hbij]
    have hsum_card : (Finset.univ.filter fun w : (Fin m × Fin p₀) ⊕ Fin r =>
        (I (eIdx w), J (eIdx w), K (eIdx w)) = x).card =
        (Finset.univ.filter fun w : Fin m × Fin p₀ =>
          (I₁ w.1 w.2, J₁ w.1 w.2, K₁ w.1 w.2) = x).card +
        (Finset.univ.filter fun w : Fin r => (I₂ w, J₂ w, K₂ w) = x).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
        ← Fintype.card_sum]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨w, hw⟩ => match w with
            | Sum.inl u => Sum.inl ⟨u, by simpa [I₁, J₁, K₁, e, eIdx] using hw⟩
            | Sum.inr v => Sum.inr ⟨v, by simpa [I₂, J₂, K₂, e, eIdx] using hw⟩
          invFun := fun s => match s with
            | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, by simpa [I₁, J₁, K₁, e, eIdx] using hu⟩
            | Sum.inr ⟨v, hv⟩ => ⟨Sum.inr v, by simpa [I₂, J₂, K₂, e, eIdx] using hv⟩
          left_inv := fun ⟨w, _⟩ => by cases w <;> rfl
          right_inv := fun s => by cases s <;> rfl }
    rw [hsum_card]
    congr 1
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun w : Fin m × Fin p₀ =>
        (I₁ w.1 w.2, J₁ w.1 w.2, K₁ w.1 w.2) = x)
      (t := (Finset.univ : Finset (Fin m)))
      (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
    · intro ⟨j', t⟩ hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨h1, rfl⟩ := hw
      exact h1
    · intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro t ht
      refine ⟨(j, t), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht, trivial⟩
  simp only [compTensor_apply, Finset.sum_apply, Tensor.reindex_apply, Tensor.tprod_apply,
    Tensor.tprodPi_apply, Fintype.prod_ite_zero, Finset.prod_const_one, mul_ite, mul_one, mul_zero]
  by_cases hg : tripleCount I J K = g.1
  · rw [ite_eq_left hg]
    have hsupp₁ : ∀ j x, x ∉ Δ → tripleCount (I₁ j) (J₁ j) (K₁ j) x = 0 := fun j x hx => by
      have h0 : g.1 x = 0 := g.2.1 x hx
      have hsum := hcount x
      rw [hg, h0] at hsum
      have hle : tripleCount (I₁ j) (J₁ j) (K₁ j) x ≤
          ∑ j' : Fin m, tripleCount (I₁ j') (J₁ j') (K₁ j') x :=
        Finset.single_le_sum (f := fun j' : Fin m => tripleCount (I₁ j') (J₁ j') (K₁ j') x)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hsupp₂ : ∀ x, x ∉ Δ → tripleCount I₂ J₂ K₂ x = 0 := fun x hx => by
      have h0 : g.1 x = 0 := g.2.1 x hx
      have hsum := hcount x
      rw [hg, h0] at hsum
      omega
    let pMatch : (Fin m → Comp Δ p₀) × Comp Δ r :=
      (fun j => ⟨tripleCount (I₁ j) (J₁ j) (K₁ j), ⟨hsupp₁ j, sum_tripleCount _ _ _⟩⟩,
       ⟨tripleCount I₂ J₂ K₂, ⟨hsupp₂, sum_tripleCount _ _ _⟩⟩)
    symm
    rw [Finset.sum_eq_single pMatch]
    · simp [pMatch, I₁, J₁, K₁, I₂, J₂, K₂]
    · intro p _ hpne
      by_cases hcond : (∀ j, tripleCount (I₁ j) (J₁ j) (K₁ j) = (p.1 j).1) ∧
          tripleCount I₂ J₂ K₂ = p.2.1
      · exfalso
        apply hpne
        exact Prod.ext (funext fun j => Subtype.ext (hcond.1 j).symm) (Subtype.ext hcond.2.symm)
      · push Not at hcond
        split_ifs with h2 h1
        · exact absurd h2 (hcond h1)
        · rfl
        · rfl
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pMatch]
      funext x
      rw [← hcount x, hg]
  · rw [ite_eq_right hg]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    split_ifs with h2 h1
    · exfalso
      apply hg
      funext x
      rw [hcount x, ← hp]
      have h1x : ∀ j : Fin m, tripleCount (I₁ j) (J₁ j) (K₁ j) x = (p.1 j).1 x :=
        fun j => congrFun (h1 j) x
      have h2x : tripleCount I₂ J₂ K₂ x = p.2.1 x := congrFun h2 x
      simp only [I₁, I₂, J₁, J₂, K₁, K₂]
      rw [h2x]
      congr 1
      exact Finset.sum_congr rfl fun j _ => h1x j
    · rfl
    · rfl

/-- Helper: rank of a finite tensor product `⊠_{j : Fin m} S_{α j}^{⊠ p₀}` is bounded by
`∏_{a : ι} R(S_a ^ ⊠ (p₀ * count(α, a)))`. -/
private theorem tensorRank_tprodPi_tpow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d m p₀ : ℕ}
    (S : ι → Tensor F (Fin d) (Fin d) (Fin d)) (α : Fin m → ι) :
    tensorRank (Tensor.tprodPi fun j : Fin m => Tensor.tpow p₀ (S (α j))) ≤
      ∏ a : ι, tensorRank (Tensor.tpow (p₀ * (Finset.univ.filter fun j : Fin m => α j = a).card)
        (S a)) := by
  classical
  let cnt (a : ι) : ℕ := (Finset.univ.filter fun j : Fin m => α j = a).card
  let eFib (a : ι) : {j : Fin m // α j = a} × Fin p₀ ≃ Fin (p₀ * cnt a) :=
    Fintype.equivFinOfCardEq (by simp [cnt, Fintype.card_subtype, mul_comm])
  let eIdx : (Σ a : ι, Fin (p₀ * cnt a)) ≃ Fin m × Fin p₀ :=
    (Equiv.sigmaCongrRight fun a => (eFib a).symm).trans
      ((Equiv.sigmaProdDistrib (fun a => {j : Fin m // α j = a}) (Fin p₀)).symm.trans
        (Equiv.prodCongr (Equiv.sigmaFiberEquiv α) (Equiv.refl (Fin p₀))))
  let e : ((a : ι) → Fin (p₀ * cnt a) → Fin d) ≃ (Fin m → Fin p₀ → Fin d) :=
    { toFun := fun f j t =>
        let w := eIdx.symm (j, t)
        f w.1 w.2
      invFun := fun g a u =>
        let jt := eIdx ⟨a, u⟩
        g jt.1 jt.2
      left_inv := fun f => by
        funext a u
        dsimp only
        have h := eIdx.symm_apply_apply ⟨a, u⟩
        generalize hw : eIdx.symm (eIdx ⟨a, u⟩) = w
        rw [hw] at h
        subst h
        rfl
      right_inv := fun g => by
        funext j t
        simp [eIdx.apply_symm_apply] }
  have hre : (Tensor.tprodPi fun j : Fin m => Tensor.tpow p₀ (S (α j))) =
      Tensor.reindex e e e
        (fun x y z => ∏ a : ι, Tensor.tpow (p₀ * cnt a) (S a) (x a) (y a) (z a)) := by
    funext I J K
    simp only [Tensor.tprodPi_apply, Tensor.tpow_apply, Tensor.reindex_apply]
    rw [← Fintype.prod_prod_type', ← Fintype.prod_sigma']
    symm
    refine Fintype.prod_equiv eIdx _ _ fun ⟨a, u⟩ => ?_
    have ha : α (eIdx ⟨a, u⟩).1 = a := ((eFib a).symm u).1.2
    dsimp only [e, Equiv.symm_mk, Equiv.coe_fn_mk]
    rw [ha]
  rw [hre, tensorRank_reindex]
  let r (a : ι) : ℕ := tensorRank (Tensor.tpow (p₀ * cnt a) (S a))
  have hrank : ∀ a : ι, Tensor.Rank (r a) (Tensor.tpow (p₀ * cnt a) (S a)) :=
    fun a => rank_tensorRank _
  choose A B C hABC using hrank
  let eR : ((a : ι) → Fin (r a)) ≃ Fin (∏ a : ι, r a) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
  refine tensorRank_le_of_rank
    ⟨Matrix.of fun k x => ∏ a : ι, A a (eR.symm k a) (x a),
     Matrix.of fun k y => ∏ a : ι, B a (eR.symm k a) (y a),
     Matrix.of fun z k => ∏ a : ι, C a (z a) (eR.symm k a), ?_⟩
  funext x y z
  rw [Tensor.restrict_unit]
  refine (Fintype.sum_equiv eR.symm _ (fun f : (a : ι) → Fin (r a) =>
    (∏ a, A a (f a) (x a)) * (∏ a, B a (f a) (y a)) * (∏ a, C a (z a) (f a)))
    (fun _ => rfl)).trans ?_
  have hprod : ∀ f : (a : ι) → Fin (r a),
      (∏ a, A a (f a) (x a)) * (∏ a, B a (f a) (y a)) * (∏ a, C a (z a) (f a)) =
        ∏ a, (A a (f a) (x a) * B a (f a) (y a) * C a (z a) (f a)) := fun f => by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun a g => A a g (x a) * B a g (y a) * C a (z a) g)]
  refine Finset.prod_congr rfl fun a _ => ?_
  have ha := congrFun (congrFun (congrFun (hABC a) (x a)) (y a)) (z a)
  simpa only [Tensor.restrict_unit] using ha

/-- **Theorem 4 & Theorem 32 (Support-localized universal sequences of tensors):**
Over an infinite field `F`, for every nonempty `Δ ⊆ [d]^3`, the explicit sequence `𝒰_Δ` of
zero-one-valued tensors satisfies `σ(𝒰_Δ) = σ(Δ)`. -/
theorem theorem4_theorem32_support_universal [Infinite F] {d : ℕ}
    {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty) :
    seqExponent (univDeltaSeq F Δ) = supportExponent F Δ := by
  have hd : 1 ≤ d := by
    obtain ⟨⟨i, _, _⟩, _⟩ := hΔ
    exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  by_cases hd2 : 2 ≤ d
  · have hpos_size : ∀ q : ℕ, 1 ≤ (univDeltaSeq F Δ).size q := fun q => by
      simp only [univDeltaSeq]
      have h1 : 1 ≤ Fintype.card (Comp Δ q) := by
        rw [card_comp_eq_choose hΔ q]
        exact Nat.choose_pos (by omega)
      have h2 : 1 ≤ d ^ q := Nat.one_le_pow q d hd
      exact Nat.mul_pos h1 h2
    apply le_antisymm
    · rw [seqExponent_le_iff (Eventually.of_forall hpos_size) (supportExponent_nonneg hΔ)]
      intro ε hε
      set σ := supportExponent F Δ
      have hσ0 : 0 ≤ σ := supportExponent_nonneg hΔ
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have hch2 : Tendsto (fun p : ℕ =>
          (((Δ.card - 1 + p).choose (Δ.card - 1) : ℝ) ^ (p : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_choose_rpow_inv (Δ.card - 1)).pow 2
      have hd_eps : (1 : ℝ) < (d : ℝ) ^ (ε / 4) := Real.one_lt_rpow hd1 (by positivity)
      obtain ⟨p₀, hp₀_ge, hp₀_lt⟩ : ∃ p₀ ≥ 1,
          (((Δ.card - 1 + p₀).choose (Δ.card - 1) : ℝ) ^ (p₀ : ℝ)⁻¹) ^ 2 < (d : ℝ) ^ (ε / 4) := by
        have hev := (hch2.eventually (gt_mem_nhds hd_eps)).and (eventually_ge_atTop 1)
        rw [eventually_atTop] at hev
        obtain ⟨P, hP⟩ := hev
        exact ⟨P, (hP P le_rfl).2, (hP P le_rfl).1⟩
      have hp₀_card : (p₀ : ENat) < ENat.card F := by
        rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top p₀
      obtain ⟨S, hS_supp, hS_span⟩ := exists_compTensor_eq_sum_tpow (F := F) Δ hp₀_card
      choose lam hlam using hS_span
      have hgap : ∀ f : Comp Δ p₀, 0 < (d : ℝ) ^ (σ + ε / 4) - asympRank (S f) := fun f => by
        have h1 : asympRank (S f) ≤ (d : ℝ) ^ σ := asympRank_le_rpow_supportExponent hΔ (hS_supp f)
        have h2 : (d : ℝ) ^ σ < (d : ℝ) ^ (σ + ε / 4) :=
          Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith)
        linarith
      have hCf : ∀ f : Comp Δ p₀, ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
          (tensorRank (Tensor.tpow n (S f)) : ℝ) ≤ C * ((d : ℝ) ^ (σ + ε / 4)) ^ n := fun f => by
        obtain ⟨C, hC1, hCb⟩ := exists_const_tensorRank_tpow_le (S f) (hgap f)
        rw [add_sub_cancel] at hCb
        exact ⟨C, hC1, hCb⟩
      choose Cf hCf1 hCfb using hCf
      set M : ℕ := Fintype.card (Comp Δ p₀)
      have hM_eq : M = (Δ.card - 1 + p₀).choose (Δ.card - 1) := card_comp_eq_choose hΔ p₀
      set Cmax : ℝ := ∏ f : Comp Δ p₀, Cf f
      have hCmax1 : 1 ≤ Cmax := by
        dsimp only [Cmax]
        clear hM_eq
        induction (Finset.univ : Finset (Comp Δ p₀)) using Finset.induction_on with
        | empty => simp
        | @insert f s hf ih =>
          rw [Finset.prod_insert hf]
          exact one_le_mul_of_one_le_of_one_le (hCf1 f) ih
      set Kconst : ℝ := (M : ℝ) * Cmax * (d : ℝ) ^ (2 * p₀)
      have hKpos : 0 < Kconst := by
        have hMpos : 0 < M := by rw [hM_eq]; exact Nat.choose_pos (by omega)
        positivity
      have hg_bound : ∀ (q : ℕ) (g : Comp Δ q),
          (tensorRank (compTensor F q g.1) : ℝ) ≤ Kconst * (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2)) := by
        intro q g
        let m := q / p₀
        let r := q % p₀
        have hq_eq : m * p₀ + r = q := by
          simpa [m, r, mul_comm] using Nat.div_add_mod q p₀
        have hr_lt : r < p₀ := Nat.mod_lt q (by omega)
        let g' : Comp Δ (m * p₀ + r) := ⟨g.1, ⟨g.2.1, g.2.2.trans hq_eq.symm⟩⟩
        have hrank_eq : tensorRank (compTensor F q g.1) =
          tensorRank (compTensor F (m * p₀ + r) g'.1) := by
          let eFin : Fin (m * p₀ + r) ≃ Fin q := finCongr hq_eq
          let eA : (Fin (m * p₀ + r) → Fin d) ≃ (Fin q → Fin d) :=
            Equiv.arrowCongr eFin (Equiv.refl (Fin d))
          have htc : ∀ I J K,
              tripleCount (eA.symm I) (eA.symm J) (eA.symm K) = tripleCount I J K := by
            intro I J K
            funext x
            simp only [tripleCount_apply]
            refine Finset.card_bij (fun ℓ _ => eFin ℓ) ?_ ?_ ?_
            · intro ℓ hℓ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, eA] at hℓ ⊢
              exact hℓ
            · intro a _ b _ h; exact eFin.injective h
            · intro ℓ hℓ
              refine ⟨eFin.symm ℓ, ?_, eFin.apply_symm_apply ℓ⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, eA] at hℓ ⊢
              simpa using hℓ
          have hre : compTensor F q g.1 =
            Tensor.reindex eA eA eA (compTensor F (m * p₀ + r) g'.1) := by
            funext I J K
            simp only [compTensor_apply, Tensor.reindex_apply, g']
            refine if_congr ?_ rfl rfl
            rw [htc]
          rw [hre, tensorRank_reindex]
        rw [hrank_eq]
        obtain ⟨eBlk, hdecomp⟩ := compTensor_block_decomp (F := F) g'
        rw [hdecomp]
        have hterm : ∀ (h : Fin m → Comp Δ p₀) (h' : Comp Δ r),
            (tensorRank (Tensor.reindex eBlk eBlk eBlk
              (Tensor.tprod (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1)
                (compTensor F r h'.1))) : ℝ) ≤
              (M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) * (d : ℝ) ^ (2 * p₀) := by
          intro h h'
          rw [tensorRank_reindex]
          have hmul1 : (tensorRank (Tensor.tprod
              (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1) (compTensor F r h'.1))
                : ℝ) ≤
              (tensorRank (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1) : ℝ) *
                (tensorRank (compTensor F r h'.1) : ℝ) := by
            have := tensorRank_tprod_le
              (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1) (compTensor F r h'.1)
            exact_mod_cast this
          have hr_rank : (tensorRank (compTensor F r h'.1) : ℝ) ≤ (d : ℝ) ^ (2 * p₀) := by
            have h1 : tensorRank (compTensor F r h'.1) ≤ d ^ r * d ^ r := by
              simpa [Fintype.card_fun] using tensorRank_le_mul_card (compTensor F r h'.1)
            have h2 : d ^ r * d ^ r ≤ d ^ (2 * p₀) := by
              rw [← pow_add]
              exact Nat.pow_le_pow_right hd (by omega)
            exact_mod_cast h1.trans h2
          have hexp : (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1) =
              ∑ α : Fin m → Comp Δ p₀,
                (∏ j : Fin m, lam (h j) (α j)) •
                  Tensor.tprodPi (fun j : Fin m => Tensor.tpow p₀ (S (α j))) := by
            funext I J K
            simp only [Tensor.tprodPi_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hstep : ∀ j : Fin m,
                compTensor F p₀ (h j).1 (I j) (J j) (K j) =
                  ∑ f : Comp Δ p₀, lam (h j) f * Tensor.tpow p₀ (S f) (I j) (J j) (K j) :=
              fun j => by
                have := congrFun (congrFun (congrFun (hlam (h j)) (I j)) (J j)) (K j)
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
            simp_rw [hstep, Fintype.prod_sum, Finset.prod_mul_distrib]
          have hblock_rank : (tensorRank (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1)
              : ℝ) ≤
              (M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) := by
            rw [hexp]
            have hs1 : (tensorRank (∑ α : Fin m → Comp Δ p₀,
                (∏ j : Fin m, lam (h j) (α j)) •
                  Tensor.tprodPi (fun j : Fin m => Tensor.tpow p₀ (S (α j)))) : ℝ) ≤
                ∑ α : Fin m → Comp Δ p₀,
                  (tensorRank (Tensor.tprodPi (fun j : Fin m => Tensor.tpow p₀ (S (α j)))) : ℝ)
                    := by
              have h1 := tensorRank_sum_le (Finset.univ : Finset (Fin m → Comp Δ p₀))
                (fun α => (∏ j : Fin m, lam (h j) (α j)) •
                  Tensor.tprodPi (fun j : Fin m => Tensor.tpow p₀ (S (α j))))
              have h2 : ∑ α : Fin m → Comp Δ p₀,
                  tensorRank ((∏ j : Fin m, lam (h j) (α j)) •
                    Tensor.tprodPi (fun j : Fin m => Tensor.tpow p₀ (S (α j)))) ≤
                  ∑ α : Fin m → Comp Δ p₀,
                    tensorRank (Tensor.tprodPi (fun j : Fin m => Tensor.tpow p₀ (S (α j)))) :=
                Finset.sum_le_sum fun α _ => tensorRank_smul_le _ _
              exact_mod_cast h1.trans h2
            refine hs1.trans ?_
            have hα : ∀ α : Fin m → Comp Δ p₀,
                (tensorRank (Tensor.tprodPi fun j : Fin m => Tensor.tpow p₀ (S (α j))) : ℝ) ≤
                  Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) := fun α => by
              have hle1 : (tensorRank (Tensor.tprodPi fun j : Fin m => Tensor.tpow p₀ (S (α j)))
                  : ℝ) ≤
                  ∏ a : Comp Δ p₀,
                    (tensorRank (Tensor.tpow
                      (p₀ * (Finset.univ.filter fun j : Fin m => α j = a).card) (S a)) : ℝ) := by
                exact_mod_cast tensorRank_tprodPi_tpow_le S α
              refine hle1.trans ?_
              have hle2 : ∏ a : Comp Δ p₀,
                  (tensorRank (Tensor.tpow
                    (p₀ * (Finset.univ.filter fun j : Fin m => α j = a).card) (S a)) : ℝ) ≤
                  ∏ a : Comp Δ p₀, Cf a * ((d : ℝ) ^ (σ + ε / 4)) ^
                    (p₀ * (Finset.univ.filter fun j : Fin m => α j = a).card) := by
                gcongr with a _
                exact hCfb a _
              refine hle2.trans_eq ?_
              rw [Finset.prod_mul_distrib,
                Finset.prod_pow_eq_pow_sum (s := (Finset.univ : Finset (Comp Δ p₀)))
                  (f := fun a => p₀ * (Finset.univ.filter fun j : Fin m => α j = a).card)]
              congr 2
              rw [← Finset.mul_sum]
              have hsum_fib := Finset.card_eq_sum_card_fiberwise
                (s := (Finset.univ : Finset (Fin m)))
                (t := (Finset.univ : Finset (Comp Δ p₀)))
                (f := α) (fun _ _ => Finset.mem_univ _)
              simp only [Finset.card_univ, Fintype.card_fin] at hsum_fib
              rw [← hsum_fib, mul_comm]
            calc ∑ α : Fin m → Comp Δ p₀,
                    (tensorRank (Tensor.tprodPi fun j : Fin m => Tensor.tpow p₀ (S (α j))) : ℝ)
                ≤ ∑ _α : Fin m → Comp Δ p₀, Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) :=
                  Finset.sum_le_sum fun α _ => hα α
              _ = (M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_pow]
                  ring
          calc (tensorRank (Tensor.tprod
                  (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1) (compTensor F r h'.1))
                    : ℝ)
              ≤ (tensorRank (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (h j).1) : ℝ) *
                  (tensorRank (compTensor F r h'.1) : ℝ) := hmul1
            _ ≤ ((M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀)) * (d : ℝ) ^ (2 * p₀) :=
                mul_le_mul hblock_rank hr_rank (Nat.cast_nonneg _) (by positivity)
        have hsum_le := tensorRank_sum_le
          ((Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
            (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1))
          (fun p => Tensor.reindex eBlk eBlk eBlk
            (Tensor.tprod (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (p.1 j).1)
              (compTensor F r p.2.1)))
        have hcard_r : Fintype.card (Comp Δ r) ≤ M := by
          rw [card_comp_eq_choose hΔ r, hM_eq]
          exact Nat.choose_le_choose _ (by omega)
        have hfilt_card : ((Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
            (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1)).card ≤
            M ^ m * M := by
          calc _ ≤ (Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).card :=
                Finset.card_filter_le _ _
            _ = M ^ m * Fintype.card (Comp Δ r) := by
                simp [Fintype.card_prod, M]
            _ ≤ M ^ m * M := Nat.mul_le_mul_left _ hcard_r
        have hsum_cast : (tensorRank (∑ p ∈
            (Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
              (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1),
            Tensor.reindex eBlk eBlk eBlk
              (Tensor.tprod (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (p.1 j).1)
                (compTensor F r p.2.1))) : ℝ) ≤
            (M : ℝ) ^ m * (M : ℝ) *
              ((M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) * (d : ℝ) ^ (2 * p₀)) := by
          have h1 : (tensorRank (∑ p ∈
                (Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
                  (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1),
                Tensor.reindex eBlk eBlk eBlk
                  (Tensor.tprod (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (p.1 j).1)
                    (compTensor F r p.2.1))) : ℝ) ≤
              ∑ p ∈ (Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
                (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1),
                (tensorRank (Tensor.reindex eBlk eBlk eBlk
                  (Tensor.tprod (Tensor.tprodPi fun j : Fin m => compTensor F p₀ (p.1 j).1)
                    (compTensor F r p.2.1))) : ℝ) := by
            exact_mod_cast hsum_le
          refine h1.trans ?_
          calc _ ≤ ∑ _p ∈ (Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
                  (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1),
                  ((M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) * (d : ℝ) ^ (2 * p₀)) :=
                Finset.sum_le_sum fun p _ => hterm p.1 p.2
            _ = (((Finset.univ : Finset ((Fin m → Comp Δ p₀) × Comp Δ r)).filter
                  (fun p => (fun x => (∑ j : Fin m, (p.1 j).1 x) + p.2.1 x) = g'.1)).card : ℝ) *
                  ((M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ +
                    ε / 4)) ^ (m * p₀) * (d : ℝ) ^ (2 * p₀)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((M ^ m * M : ℕ) : ℝ) *
                  ((M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ +
                    ε / 4)) ^ (m * p₀) * (d : ℝ) ^ (2 * p₀)) := by
                gcongr
            _ = _ := by push_cast; ring
        refine hsum_cast.trans ?_
        have hM2 : ((M : ℝ) ^ m) * ((M : ℝ) ^ m) ≤ (d : ℝ) ^ ((m * p₀ : ℕ) * (ε / 4)) := by
          have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by positivity
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have h1 : (M : ℝ) ^ m * (M : ℝ) ^ m =
              ((((M : ℝ) ^ (p₀ : ℝ)⁻¹) ^ 2)) ^ (m * p₀) := by
            calc (M : ℝ) ^ m * (M : ℝ) ^ m
                = (M : ℝ) ^ (2 * m : ℕ) := by rw [two_mul, pow_add]
              _ = (M : ℝ) ^ ((2 * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
              _ = (M : ℝ) ^ ((p₀ : ℝ)⁻¹ * (2 : ℝ) * ((m * p₀ : ℕ) : ℝ)) := by
                  congr 1; push_cast; field_simp [hp₀_pos.ne']
              _ = (((M : ℝ) ^ (p₀ : ℝ)⁻¹) ^ (2 : ℝ)) ^ ((m * p₀ : ℕ) : ℝ) := by
                  rw [Real.rpow_mul hM0]; congr 1; exact Real.rpow_mul hM0 _ _
              _ = ((((M : ℝ) ^ (p₀ : ℝ)⁻¹) ^ 2)) ^ (m * p₀) := by
                  rw [Real.rpow_natCast, Real.rpow_ofNat]
          rw [h1, hM_eq]
          calc ((((Δ.card - 1 + p₀).choose (Δ.card - 1) : ℝ) ^ (p₀ : ℝ)⁻¹) ^ 2) ^ (m * p₀)
              ≤ ((d : ℝ) ^ (ε / 4)) ^ (m * p₀) :=
                pow_le_pow_left₀ (by positivity) hp₀_lt.le (m * p₀)
            _ = (d : ℝ) ^ ((m * p₀ : ℕ) * (ε / 4)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d), mul_comm]
        have hmp_le_q : ((m * p₀ : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : m * p₀ ≤ q)
        calc (M : ℝ) ^ m * (M : ℝ) *
                ((M : ℝ) ^ m * Cmax * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀) * (d : ℝ) ^ (2 * p₀))
            = Kconst * (((M : ℝ) ^ m * (M : ℝ) ^ m) * ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀)) := by
              simp only [Kconst]; ring
          _ ≤ Kconst * ((d : ℝ) ^ ((m * p₀ : ℕ) * (ε / 4)) *
                ((d : ℝ) ^ (σ + ε / 4)) ^ (m * p₀)) := by
              gcongr
          _ = Kconst * (d : ℝ) ^ (((m * p₀ : ℕ) : ℝ) * (σ + ε / 2)) := by
              congr 1
              rw [← Real.rpow_natCast ((d : ℝ) ^ (σ + ε / 4)),
                ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_add (by positivity)]
              congr 1
              ring
          _ ≤ Kconst * (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2)) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hd1.le (by nlinarith)) hKpos.le
      have hlim_ratio : Tendsto (fun q : ℕ =>
          (Kconst * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ)) ^ (q : ℝ)⁻¹) atTop (𝓝 1) := by
        have hK1 : Tendsto (fun q : ℕ => Kconst ^ (q : ℝ)⁻¹) atTop (𝓝 (Kconst ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hKpos.ne').tendsto.comp
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [Real.rpow_zero] at hK1
        have hprod := hK1.mul (tendsto_choose_rpow_inv (Δ.card - 1))
        rw [one_mul] at hprod
        refine hprod.congr' (Eventually.of_forall fun q => ?_)
        exact (Real.mul_rpow hKpos.le (Nat.cast_nonneg _)).symm
      have hd_half : (1 : ℝ) < (d : ℝ) ^ (ε / 2) := Real.one_lt_rpow hd1 (by positivity)
      filter_upwards [hlim_ratio.eventually (gt_mem_nhds hd_half),
        eventually_ge_atTop 1] with q hq hq1
      have hU_le : (tensorRank ((univDeltaSeq F Δ).tensor q) : ℝ) ≤
          ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) *
            (Kconst * (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2))) := by
        simp only [univDeltaSeq, univDeltaTensor, tensorRank_reindex]
        have h1 : (tensorRank (Tensor.dsum fun g : Comp Δ q => compTensor F q g.1) : ℝ) ≤
            ∑ g : Comp Δ q, (tensorRank (compTensor F q g.1) : ℝ) := by
          exact_mod_cast tensorRank_dsum_le (fun g : Comp Δ q => compTensor F q g.1)
        refine h1.trans ?_
        calc ∑ g : Comp Δ q, (tensorRank (compTensor F q g.1) : ℝ)
            ≤ ∑ _g : Comp Δ q, Kconst * (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2)) :=
              Finset.sum_le_sum fun g _ => hg_bound q g
          _ = ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) *
                (Kconst * (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2))) := by
              rw [Finset.sum_const, Finset.card_univ, card_comp_eq_choose hΔ q, nsmul_eq_mul]
      have hKch : Kconst * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) ≤
          (d : ℝ) ^ ((q : ℝ) * (ε / 2)) := by
        have hpow := Real.rpow_le_rpow
          (Real.rpow_nonneg (by positivity) _) hq.le (Nat.cast_nonneg q)
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0),
          Real.rpow_one, ← Real.rpow_mul (Nat.cast_nonneg d), mul_comm (ε / 2) (q : ℝ)] at hpow
        exact hpow
      have h1le_ch : (1 : ℝ) ≤ ((Fintype.card (Comp Δ q) : ℕ) : ℝ) := by
        rw [card_comp_eq_choose hΔ q]
        exact_mod_cast Nat.choose_pos (by omega)
      calc (tensorRank ((univDeltaSeq F Δ).tensor q) : ℝ)
          ≤ (Kconst * ((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ)) *
              (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2)) := by linarith
        _ ≤ (d : ℝ) ^ ((q : ℝ) * (ε / 2)) * (d : ℝ) ^ ((q : ℝ) * (σ + ε / 2)) := by gcongr
        _ = (d : ℝ) ^ ((q : ℝ) * (σ + ε)) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
        _ = ((d ^ q : ℕ) : ℝ) ^ (σ + ε) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
        _ ≤ ((Fintype.card (Comp Δ q) * d ^ q : ℕ) : ℝ) ^ (σ + ε) := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
            push_cast
            calc (d : ℝ) ^ q = 1 * (d : ℝ) ^ q := (one_mul _).symm
              _ ≤ (Fintype.card (Comp Δ q) : ℝ) * (d : ℝ) ^ q := by gcongr
    · refine csSup_le (nonempty_supportExponent_set (F := F) hΔ) ?_
      rintro _ ⟨T, hTsupp, hTne, rfl⟩
      rw [tensorExponent_eq_logb hd2 hTne]
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      set τ := seqExponent (univDeltaSeq F Δ)
      have hτ0 : 0 ≤ τ := seqExponent_nonneg _
      have hRT : asympRank T ≤ (d : ℝ) ^ τ := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hcont : ContinuousAt (fun x : ℝ => (d : ℝ) ^ x) τ :=
          Real.continuousAt_const_rpow (by positivity)
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨η, hηpos, hη⟩ := hcont (δ / 2) (half_pos hδ)
        have hbound_seq :=
          (seqExponent_le_iff (Eventually.of_forall hpos_size) hτ0).mp le_rfl (η / 2)
            (half_pos hηpos)
        have hch := tendsto_choose_rpow_inv (Δ.card - 1)
        have hlim_extra : Tendsto (fun q : ℕ =>
            (((Δ.card - 1 + q).choose (Δ.card - 1) : ℝ) ^ (q : ℝ)⁻¹) ^ (τ + η / 2 + 1))
            atTop (𝓝 ((1 : ℝ) ^ (τ + η / 2 + 1))) :=
          (Real.continuousAt_rpow_const (1 : ℝ) (τ + η / 2 +
            1) (Or.inl one_ne_zero)).tendsto.comp hch
        rw [Real.one_rpow] at hlim_extra
        have hlim_all := tendsto_const_nhds (x := (d : ℝ) ^ (τ + η / 2)) |>.mul hlim_extra
        rw [mul_one] at hlim_all
        have hlt_goal : (d : ℝ) ^ (τ + η / 2) < (d : ℝ) ^ τ + δ := by
          have hd_dist := hη (x := τ + η / 2) (by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hηpos)]
            linarith)
          rw [Real.dist_eq, abs_lt] at hd_dist
          linarith
        have hev := (hbound_seq.and (hlim_all.eventually (gt_mem_nhds hlt_goal))).and
          (eventually_ge_atTop 1)
        rw [eventually_atTop] at hev
        obtain ⟨Q, hQ⟩ := hev
        obtain ⟨⟨hUQ, hltQ⟩, hQ1⟩ := hQ Q le_rfl
        have hr_comp : ∀ g : Comp Δ Q,
            asympRank (compTensor F Q g.1) ≤ ((univDeltaSeq F Δ).size Q : ℝ) ^ (τ + η / 2) := by
          intro g
          calc asympRank (compTensor F Q g.1)
              ≤ (tensorRank (compTensor F Q g.1) : ℝ) := asympRank_le_tensorRank _
            _ ≤ (tensorRank ((univDeltaSeq F Δ).tensor Q) : ℝ) := by
                simp only [univDeltaSeq, univDeltaTensor, tensorRank_reindex]
                exact_mod_cast tensorRank_le_dsum (fun g : Comp Δ Q => compTensor F Q g.1) g
            _ ≤ ((univDeltaSeq F Δ).size Q : ℝ) ^ (τ + η / 2) := hUQ
        have hroot := lemma29_asympRank_root hQ1 hΔ hr_comp hTsupp
        have hrew : ((((univDeltaSeq F Δ).size Q : ℝ) ^ (τ + η / 2)) *
              ((Δ.card - 1 + Q).choose (Δ.card - 1) : ℝ)) ^ (Q : ℝ)⁻¹ =
            (d : ℝ) ^ (τ + η / 2) *
              (((Δ.card - 1 + Q).choose (Δ.card - 1) : ℝ) ^ (Q : ℝ)⁻¹) ^ (τ + η / 2 + 1) := by
          simp only [univDeltaSeq, card_comp_eq_choose hΔ Q, Nat.cast_mul, Nat.cast_pow]
          have hQ0 : (Q : ℝ) ≠ 0 := by positivity
          set c : ℝ := ((Δ.card - 1 + Q).choose (Δ.card - 1) : ℝ)
          have hc0 : 0 ≤ c := Nat.cast_nonneg _
          have hcpos : 0 < c := by
            dsimp only [c]
            exact_mod_cast Nat.choose_pos (by omega : Δ.card - 1 ≤ Δ.card - 1 + Q)
          have hdQ : (((d : ℝ) ^ Q) ^ (τ + η / 2)) ^ (Q : ℝ)⁻¹ = (d : ℝ) ^ (τ + η / 2) := by
            rw [← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul (Nat.cast_nonneg d),
              ← Real.rpow_mul (Nat.cast_nonneg d)]
            congr 1; field_simp [hQ0]
          calc ((c * (d : ℝ) ^ Q) ^ (τ + η / 2) * c) ^ (Q : ℝ)⁻¹
              = ((c * (d : ℝ) ^ Q) ^ (τ + η / 2)) ^ (Q : ℝ)⁻¹ * c ^ (Q : ℝ)⁻¹ :=
                Real.mul_rpow (by positivity) hc0
            _ = (c ^ (τ + η / 2) * ((d : ℝ) ^ Q) ^ (τ + η / 2)) ^ (Q : ℝ)⁻¹ * c ^ (Q : ℝ)⁻¹ := by
                rw [Real.mul_rpow hc0 (by positivity)]
            _ = (c ^ (τ + η / 2)) ^ (Q : ℝ)⁻¹ * (((d : ℝ) ^ Q) ^ (τ + η / 2)) ^ (Q : ℝ)⁻¹ *
                  c ^ (Q : ℝ)⁻¹ := by
                rw [Real.mul_rpow (by positivity) (by positivity)]
            _ = (d : ℝ) ^ (τ + η / 2) * (c ^ ((τ + η / 2) * (Q : ℝ)⁻¹) * c ^ (Q : ℝ)⁻¹) := by
                rw [hdQ, ← Real.rpow_mul hc0]; ring
            _ = (d : ℝ) ^ (τ + η / 2) * (c ^ (Q : ℝ)⁻¹) ^ (τ + η / 2 + 1) := by
                rw [← Real.rpow_add hcpos, ← Real.rpow_mul hc0]
                congr 2; ring
        rw [hrew] at hroot
        exact hroot.trans hltQ.le
      calc Real.logb (d : ℝ) (asympRank T)
          ≤ Real.logb (d : ℝ) ((d : ℝ) ^ τ) :=
            Real.logb_le_logb_of_le hd1 (by linarith [one_le_asympRank_of_ne_zero hTne]) hRT
        _ = τ := Real.logb_rpow (by linarith) hd1.ne'
  · have hd1 : d = 1 := by omega
    subst hd1
    have hΔ_eq : Δ = Finset.univ := by
      ext ⟨i, j, k⟩
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨⟨i₀, j₀, k₀⟩, hmem⟩ := hΔ
      rwa [Subsingleton.elim i i₀, Subsingleton.elim j j₀, Subsingleton.elim k k₀]
    subst hΔ_eq
    rw [supportExponent_univ, supExponent_one]
    refine seqExponent_eq_zero_of_size_eq_one fun q => ?_
    simp [univDeltaSeq, card_comp]

/-- **Theorem 3 & Theorem 23 (Main; A universal sequence of tensors for fixed `d`):**
Over an infinite field `F`, for all `d ≥ 1`, the explicit sequence `𝒰_d` of zero-one-valued tensors
satisfies `σ(𝒰_d) = σ(d)`. -/
theorem theorem3_theorem23_universal [Infinite F] {d : ℕ} (hd : 1 ≤ d) :
    seqExponent (univSeq F d) = supExponent F d := by
  have hne : (Finset.univ : Finset (Fin d × Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  rw [univSeq, theorem4_theorem32_support_universal hne, supportExponent_univ]

/-- The diagonal sequence `D_d = U_{d, d^4}` from Theorem 6 / Theorem 24. -/
noncomputable def diagTensor (F : Type*) [Zero F] [One F] (d : ℕ) :
    Tensor F (Fin (Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
        d ^ (d ^ 4)))
      (Fin (Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
        d ^ (d ^ 4)))
      (Fin (Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
        d ^ (d ^ 4))) :=
  univDeltaTensor F Finset.univ (d ^ 4)

/-- Every diagonal tensor `D_d` is zero-one-valued. -/
theorem diagTensor_zero_or_one (F : Type*) [Zero F] [One F] (d : ℕ) (x y z) :
    diagTensor F d x y z = 0 ∨ diagTensor F d x y z = 1 :=
  univDeltaTensor_zero_or_one F Finset.univ (d ^ 4) x y z

end UniversalSequences

/-- **Theorem 6 & Theorem 24 (Diagonal universal sequence for the extended ARC):**
The explicit sequence `𝒟 = (D_d : d = 1, 2, ...)` of zero-one-valued tensors satisfies
`lim_{d → ∞} σ(D_d) = lim_{d → ∞} σ(d)`. -/
theorem theorem6_theorem24_diagonal (F : Type*) [Field F] :
    Tendsto (fun d : ℕ => tensorExponent (diagTensor F d)) atTop
      (𝓝 (⨆ d : ℕ, supExponent F (d + 1))) := by
  set L := ⨆ d : ℕ, supExponent F (d + 1)
  have hbdd : BddAbove (Set.range fun d : ℕ => supExponent F (d + 1)) :=
    ⟨2, by rintro _ ⟨d, rfl⟩; exact supExponent_le_two (Nat.succ_pos d)⟩
  have hupper : ∀ᶠ d in atTop, tensorExponent (diagTensor F d) ≤ L := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    set s := Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
      d ^ (d ^ 4)
    have hs1 : 1 ≤ s := by
      have h1 : 1 ≤ Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) := by
        rw [card_comp_univ (by omega)]; exact Nat.choose_pos (by omega)
      have h2 : 1 ≤ d ^ (d ^ 4) := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos h1 h2
    have hDne : diagTensor F d ≠ 0 := by
      have hne : (Finset.univ : Finset (Fin d × Fin d × Fin d)).Nonempty :=
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      obtain ⟨g⟩ := nonempty_comp hne (d ^ 4)
      obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq g.2.2
      intro h0
      let p := univDeltaEquiv (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4) (g, I)
      let q := univDeltaEquiv (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4) (g, J)
      let r := univDeltaEquiv (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4) (g, K)
      have hev := congrFun (congrFun (congrFun h0 p) q) r
      simp [diagTensor, univDeltaTensor, p, q, r, compTensor_apply, hIJK] at hev
    have hle : tensorExponent (diagTensor F d) ≤ supExponent F s :=
      tensorExponent_le_supExponent hs1 hDne
    have hmem : supExponent F s = supExponent F ((s - 1) + 1) := by congr 1; omega
    exact hle.trans (hmem ▸ le_ciSup hbdd (s - 1))
  have hlower_lim : Tendsto (fun d : ℕ =>
      supExponent F d - 3 * (Real.logb (d : ℝ)
        (((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹)))
      atTop (𝓝 (L - 3 * 0)) := by
    refine (lemma19_tendsto_supExponent F).sub (tendsto_const_nhds.mul ?_)
    have hlogx : Tendsto (fun d : ℕ =>
        Real.log (((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_diag_choose_rpow_inv
      rwa [Real.log_one] at h
    refine squeeze_zero_norm' (a := fun d : ℕ =>
        |Real.log (((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹)| /
          Real.log 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with d hd
      rw [Real.norm_eq_abs, Real.logb, abs_div]
      have hlogd : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hd)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [abs_of_pos (hlog2.trans_le hlogd)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hlog2 hlogd
    · simpa using (hlogx.abs).div_const (Real.log 2)
  rw [mul_zero, sub_zero] at hlower_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ hupper
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  set c : ℝ := ((d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) : ℝ)
  have hc1 : 1 ≤ c := by
    have hpos : 1 ≤ (d ^ 3 - 1 + d ^ 4).choose (d ^ 3 - 1) :=
      Nat.choose_pos (by omega : d ^ 3 - 1 ≤ d ^ 3 - 1 + d ^ 4)
    dsimp only [c]
    exact_mod_cast hpos
  set α : ℝ := Real.logb (d : ℝ) (c ^ ((d ^ 4 : ℕ) : ℝ)⁻¹)
  have hα0 : 0 ≤ α := Real.logb_nonneg hd1 (Real.one_le_rpow hc1 (by positivity))
  have hD_le2 : tensorExponent (diagTensor F d) ≤ 2 := by
    have hs1 : 1 ≤ Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
        d ^ (d ^ 4) := by
      have h1 : 1 ≤ Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) := by
        rw [card_comp_univ (by omega)]; exact Nat.choose_pos (by omega)
      exact Nat.mul_pos h1 (Nat.one_le_pow _ _ (by omega))
    exact tensorExponent_le_two hs1 (diagTensor F d)
  have hσ_le : supExponent F d ≤ α + (α + 1) * tensorExponent (diagTensor F d) := by
    refine supExponent_le_of_forall (by omega : 1 ≤ d) fun T hTne => ?_
    have hq_pos : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
    have hr_comp : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4),
        asympRank (compTensor F (d ^ 4) g.1) ≤ asympRank (diagTensor F d) := fun g => by
      simp only [diagTensor, univDeltaTensor, asympRank_reindex]
      exact asympRank_le_dsum
        (fun h : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4) =>
          compTensor F (d ^ 4) h.1) g
    have hroot := lemma17_asympRank_root (by omega) hq_pos hr_comp T
    have hs1 : 1 ≤ Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
        d ^ (d ^ 4) := by
      have h1 : 1 ≤ Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) := by
        rw [card_comp_univ (by omega)]; exact Nat.choose_pos (by omega)
      exact Nat.mul_pos h1 (Nat.one_le_pow _ _ (by omega))
    set e := tensorExponent (diagTensor F d)
    have hD_asymp : asympRank (diagTensor F d) ≤
        (c * (d : ℝ) ^ (d ^ 4)) ^ e := by
      have h1 : asympRank (diagTensor F d) ≤
          ((Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) *
            d ^ (d ^ 4) : ℕ) : ℝ) ^ e :=
        asympRank_le_rpow_tensorExponent hs1 (diagTensor F d)
      refine h1.trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_pow]
      have hce : (Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) (d ^ 4)) :
          ℝ) = c := by
        dsimp only [c]; exact_mod_cast card_comp_univ (by omega : 1 ≤ d) (d ^ 4)
      exact congrArg (fun x : ℝ => (x * (d : ℝ) ^ (d ^ 4)) ^ e) hce
    have hRT_le : asympRank T ≤
        (d : ℝ) ^ (α + (α + 1) * tensorExponent (diagTensor F d)) := by
      have h1 : (asympRank (diagTensor F d) * c) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ ≤
          ((c * (d : ℝ) ^ (d ^ 4)) ^ e * c) ^
            ((d ^ 4 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (mul_nonneg (asympRank_nonneg _) (by linarith))
          (mul_le_mul_of_nonneg_right hD_asymp (by linarith)) (by positivity)
      refine hroot.trans (h1.trans_eq ?_)
      have hq0 : ((d ^ 4 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc0 : 0 ≤ c := by linarith
      have hc_eq : c ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ = (d : ℝ) ^ α :=
        (Real.rpow_logb (by linarith) hd1.ne' (Real.rpow_pos_of_pos (by linarith) _)).symm
      have hc_e : (c ^ e) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ = (d : ℝ) ^ (α * e) := by
        rw [← Real.rpow_mul hc0, mul_comm e, Real.rpow_mul hc0, hc_eq,
          ← Real.rpow_mul (Nat.cast_nonneg d)]
      have hd_e : (((d : ℝ) ^ (d ^ 4)) ^ e) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ = (d : ℝ) ^ e := by
        rw [← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul (Nat.cast_nonneg d),
          ← Real.rpow_mul (Nat.cast_nonneg d)]
        congr 1; field_simp [hq0]
      calc ((c * (d : ℝ) ^ (d ^ 4)) ^ e * c) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹
          = ((c * (d : ℝ) ^ (d ^ 4)) ^ e) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ * c ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ :=
            Real.mul_rpow (by positivity) hc0
        _ = (c ^ e * ((d : ℝ) ^ (d ^ 4)) ^ e) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ * (d : ℝ) ^ α := by
            rw [Real.mul_rpow hc0 (by positivity), hc_eq]
        _ = (c ^ e) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ * (((d : ℝ) ^ (d ^ 4)) ^ e) ^ ((d ^ 4 : ℕ) : ℝ)⁻¹ *
              (d : ℝ) ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = (d : ℝ) ^ (α * e) * (d : ℝ) ^ e * (d : ℝ) ^ α := by rw [hc_e, hd_e]
        _ = (d : ℝ) ^ (α + (α + 1) * e) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; ring
    rw [tensorExponent_eq_logb hd hTne]
    calc Real.logb (d : ℝ) (asympRank T)
        ≤ Real.logb (d : ℝ) ((d : ℝ) ^ (α + (α + 1) * tensorExponent (diagTensor F d))) :=
          Real.logb_le_logb_of_le hd1 (by linarith [one_le_asympRank_of_ne_zero hTne]) hRT_le
      _ = α + (α + 1) * tensorExponent (diagTensor F d) :=
          Real.logb_rpow (by linarith) hd1.ne'
  nlinarith

end Papers.lipics_itcs_2025_64
