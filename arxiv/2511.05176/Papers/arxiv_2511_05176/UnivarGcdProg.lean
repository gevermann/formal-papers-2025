module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Content
public import Papers.arxiv_2511_05176.UnivarDivProg

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Extended Euclidean Algorithm, List GCD, and Root-Power Splitting

This module formalizes the deterministic extended Euclidean algorithm over `F[X]` with sharp Bézout
degree bounds (`polyExtGcdProg`), deterministic iterated list GCD (`polyListGcdProg`), and
deterministic univariate root-power factorization `p(Y) = (Y - β) ^ m * p̂(Y)` with `p̂(β) ≠ 0`
(`polySplitRootPowerProg`) inside `FieldProg F`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.polyExtGcdProg`: deterministic extended GCD over `F[X]` returning
  `(g, u, v)` with `u * a + v * b = g`, monicity when `a ≠ 0 ∨ b ≠ 0`, and sharp Bézout degree
  bounds (`polyExtGcdProg_spec`, `cost_polyExtGcdProg`).
* `Papers.arxiv_2511_05176.polyListGcdProg`: deterministic monic GCD of a list of univariate
  polynomials (`polyListGcdProg_spec`, `cost_polyListGcdProg`).
* `Papers.arxiv_2511_05176.polySplitRootPowerProg`: deterministic extraction of the maximal power
  `(X - C β) ^ m` dividing `p ≠ 0` and its non-vanishing cofactor
  (`polySplitRootPowerProg_spec`, `cost_polySplitRootPowerProg`).

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 3, Preliminaries ("GCD Computation", "Content of polynomials"): `polyExtGcdProg`,
    `polyExtGcdProg_spec`, `cost_polyExtGcdProg`, `polyListGcdProg`, `polyListGcdProg_spec`,
    `cost_polyListGcdProg`.
  - Section 6.2, `\label{lem:base-case-split}` (univariate root-multiplicity extraction):
    `polySplitRootPowerProg`, `polySplitRootPowerProg_spec`, `cost_polySplitRootPowerProg`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial

universe u

/-! ### Deterministic Extended Euclidean Algorithm over `F[X]` -/

private lemma sq_le_cube (n : ℕ) : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
  calc (n + 1) ^ 2 = 1 * (n + 1) ^ 2 := by ring
    _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.succ_pos n)
    _ = (n + 1) ^ 3 := by ring

private lemma mul_div_eq_of_dvd {F : Type u} [Field F] {a g : F[X]} (h : g ∣ a) :
    g * (a / g) = a := by
  have hdiv := EuclideanDomain.div_add_mod a g
  rwa [EuclideanDomain.mod_eq_zero.mpr h, add_zero] at hdiv

private lemma natDegree_lt_of_degree_lt {F : Type u} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a.degree < b.degree) : a.natDegree < b.natDegree := by
  rwa [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb, Nat.cast_lt] at h

private noncomputable def extGcdLoop {F : Type u} [Field F] (D : ℕ) :
    ℕ → (F[X] × F[X] × F[X]) → (F[X] × F[X] × F[X]) → FieldProg F (F[X] × F[X] × F[X])
  | 0, s₀, _ => .pure s₀
  | k + 1, (r₀, u₀, v₀), (r₁, u₁, v₁) =>
      (polyFindDegProg r₁ D).bind fun optM ↦
        match optM with
        | none => .pure (r₀, u₀, v₀)
        | some _ =>
            (polyDivModBoundedProg r₀ r₁ D D).bind fun qr ↦
              (polyMulProg qr.1 u₁ D D).bind fun qu₁ ↦
                (polySubProg u₀ qu₁ (2 * D)).bind fun u₂ ↦
                  (polyMulProg qr.1 v₁ D D).bind fun qv₁ ↦
                    (polySubProg v₀ qv₁ (2 * D)).bind fun v₂ ↦
                      extGcdLoop D k (r₁, u₁, v₁) (qr.2, u₂, v₂)

private theorem extGcdLoop_spec {F : Type u} [Field F] [DecidableEq F] (a b : F[X]) (D : ℕ) :
    ∀ k (r₀ u₀ v₀ r₁ u₁ v₁ : F[X]) (B : ℕ),
      (r₁ = 0 ∨ r₁.degree < r₀.degree) →
      (r₁ = 0 ∨ r₁.natDegree < k) →
      B + r₀.natDegree ≤ D →
      r₁.natDegree ≤ D →
      u₀.natDegree ≤ B → u₁.natDegree ≤ B →
      v₀.natDegree ≤ B → v₁.natDegree ≤ B →
      u₀ * a + v₀ * b = r₀ →
      u₁ * a + v₁ * b = r₁ →
      (∀ c : F[X], (c ∣ r₀ ∧ c ∣ r₁) ↔ (c ∣ a ∧ c ∣ b)) →
      let out := (extGcdLoop D k (r₀, u₀, v₀) (r₁, u₁, v₁)).eval
      out.1.natDegree ≤ D ∧ out.2.1.natDegree ≤ D ∧ out.2.2.natDegree ≤ D ∧
        out.2.1 * a + out.2.2 * b = out.1 ∧
        (∀ c : F[X], c ∣ out.1 ↔ (c ∣ a ∧ c ∣ b)) ∧
        (extGcdLoop D k (r₀, u₀, v₀) (r₁, u₁, v₁)).cost ≤ k * (15 * (D + 1) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro r₀ u₀ v₀ r₁ u₁ v₁ B _ hfuel hB0 _ hu0 _ hv0 _ hbez0 _ hdvd
    rcases hfuel with rfl | hlt
    · simp only [extGcdLoop, FieldProg.eval_pure, FieldProg.cost_pure, zero_mul, le_refl]
      exact ⟨by omega, by omega, by omega, hbez0, fun c ↦ by simpa using hdvd c, trivial⟩
    · omega
  | succ k ih =>
    intro r₀ u₀ v₀ r₁ u₁ v₁ B hdeglt hfuel hB0 hr1D hu0 hu1 hv0 hv1 hbez0 hbez1 hdvd
    have hfc := cost_polyFindDegProg r₁ D
    by_cases hr1 : r₁ = 0
    · subst hr1
      refine ⟨by simp [extGcdLoop, eval_polyFindDegProg 0 D (by simp)]; omega,
        by simp [extGcdLoop, eval_polyFindDegProg 0 D (by simp)]; omega,
        by simp [extGcdLoop, eval_polyFindDegProg 0 D (by simp)]; omega,
        by simpa [extGcdLoop, eval_polyFindDegProg 0 D (by simp)] using hbez0,
        fun c ↦ by simpa [extGcdLoop, eval_polyFindDegProg 0 D (by simp)] using hdvd c, ?_⟩
      simp only [extGcdLoop, FieldProg.cost_bind, eval_polyFindDegProg 0 D (by simp), ↓reduceIte,
        FieldProg.cost_pure]
      calc (polyFindDegProg 0 D).cost + 0 ≤ D + 1 := by omega
        _ ≤ 15 * (D + 1) ^ 2 := by nlinarith
        _ ≤ (k + 1) * (15 * (D + 1) ^ 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    · have hr0D : r₀.natDegree ≤ D := by omega
      have hlt_deg : r₁.degree < r₀.degree := hdeglt.resolve_left hr1
      have hr0_ne : r₀ ≠ 0 := fun h0 ↦ by simp [h0] at hlt_deg
      have hr1_lt_r0 : r₁.natDegree < r₀.natDegree := natDegree_lt_of_degree_lt hr1 hr0_ne hlt_deg
      set q := r₀ / r₁
      set r₂ := r₀ % r₁
      have hq_deg : q.natDegree = r₀.natDegree - r₁.natDegree := by
        have hadd := Polynomial.degree_add_div hr1 hlt_deg.le
        by_cases hq0 : q = 0
        · exact absurd ((Polynomial.div_eq_zero_iff hr1).mp hq0) (not_lt_of_ge hlt_deg.le)
        · rw [Polynomial.degree_eq_natDegree hr1, Polynomial.degree_eq_natDegree hq0,
            Polynomial.degree_eq_natDegree hr0_ne, ← Nat.cast_add, Nat.cast_inj] at hadd
          omega
      have hqD : q.natDegree ≤ D := by omega
      have hr2_deg : r₂.degree < r₁.degree := Polynomial.degree_mod_lt r₀ hr1
      have hr2_fuel : r₂ = 0 ∨ r₂.natDegree < k := by
        by_cases hr20 : r₂ = 0
        · exact Or.inl hr20
        · have hr2_lt := natDegree_lt_of_degree_lt hr20 hr1 hr2_deg
          have hr1_k := hfuel.resolve_left hr1
          exact Or.inr (by omega)
      have hr2D : r₂.natDegree ≤ D := by
        by_cases hr20 : r₂ = 0
        · simp [hr20]
        · have hr2_lt := natDegree_lt_of_degree_lt hr20 hr1 hr2_deg
          omega
      set B' := B + (r₀.natDegree - r₁.natDegree)
      have hqu1_deg : (q * u₁).natDegree ≤ B' := Polynomial.natDegree_mul_le.trans (by omega)
      have hqv1_deg : (q * v₁).natDegree ≤ B' := Polynomial.natDegree_mul_le.trans (by omega)
      have hu2_deg : (u₀ - q * u₁).natDegree ≤ B' :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) hqu1_deg)
      have hv2_deg : (v₀ - q * v₁).natDegree ≤ B' :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) hqv1_deg)
      have hdiv_eq : r₁ * q + r₂ = r₀ := EuclideanDomain.div_add_mod r₀ r₁
      have hbez2 : (u₀ - q * u₁) * a + (v₀ - q * v₁) * b = r₂ := by
        linear_combination hbez0 - q * hbez1 - hdiv_eq
      have hdvd2 : ∀ c : F[X], (c ∣ r₁ ∧ c ∣ r₂) ↔ (c ∣ a ∧ c ∣ b) := fun c ↦ by
        rw [← hdvd c]
        exact ⟨fun ⟨hc1, hc2⟩ ↦ ⟨hdiv_eq ▸ dvd_add (dvd_mul_of_dvd_left hc1 q) hc2, hc1⟩,
          fun ⟨hc0, hc1⟩ ↦ ⟨hc1, (show r₂ = r₀ - r₁ * q by linear_combination hdiv_eq) ▸
            dvd_sub hc0 (dvd_mul_of_dvd_left hc1 q)⟩⟩
      have heval_step :
          (extGcdLoop D (k + 1) (r₀, u₀, v₀) (r₁, u₁, v₁)).eval =
            (extGcdLoop D k (r₁, u₁, v₁) (r₂, u₀ - q * u₁, v₀ - q * v₁)).eval := by
        simp [extGcdLoop, eval_polyFindDegProg r₁ D hr1D, hr1,
          eval_polyDivModBoundedProg r₀ r₁ D D hr0D hr1D hr1, q, r₂,
          eval_polyMulProg q u₁ D D hqD (by omega),
          eval_polySubProg u₀ (q * u₁) (2 * D) (by omega) (by omega),
          eval_polyMulProg q v₁ D D hqD (by omega),
          eval_polySubProg v₀ (q * v₁) (2 * D) (by omega) (by omega)]
      obtain ⟨ho1, ho2, ho3, hobez, hodvd, hocost⟩ :=
        ih r₁ u₁ v₁ r₂ (u₀ - q * u₁) (v₀ - q * v₁) B' (Or.inr hr2_deg) hr2_fuel (by omega)
          hr2D (by omega) hu2_deg (by omega) hv2_deg hbez1 hbez2 hdvd2
      rw [heval_step]
      refine ⟨ho1, ho2, ho3, hobez, hodvd, ?_⟩
      have hstep_cost : (extGcdLoop D (k + 1) (r₀, u₀, v₀) (r₁, u₁, v₁)).cost ≤
          (D + 1) + (6 * (D + 1) * (D + 1) + (2 * (D + 1) * (D + 1) + ((2 * D + 1) +
            (2 * (D + 1) * (D + 1) + ((2 * D + 1) + k * (15 * (D + 1) ^ 2)))))) := by
        rw [extGcdLoop]
        refine FieldProg.cost_bind_le _ _ hfc ?_
        rw [eval_polyFindDegProg r₁ D hr1D, ite_eq_right_iff.mpr fun h ↦ absurd h hr1]
        refine FieldProg.cost_bind_le _ _ (cost_polyDivModBoundedProg r₀ r₁ D D hr1D hr1) ?_
        rw [eval_polyDivModBoundedProg r₀ r₁ D D hr0D hr1D hr1]
        refine FieldProg.cost_bind_le _ _ (cost_polyMulProg q u₁ D D) ?_
        rw [eval_polyMulProg q u₁ D D hqD (by omega)]
        refine FieldProg.cost_bind_le _ _ (cost_polySubProg u₀ (q * u₁) (2 * D)) ?_
        rw [eval_polySubProg u₀ (q * u₁) (2 * D) (by omega) (by omega)]
        refine FieldProg.cost_bind_le _ _ (cost_polyMulProg q v₁ D D) ?_
        rw [eval_polyMulProg q v₁ D D hqD (by omega)]
        refine FieldProg.cost_bind_le _ _ (cost_polySubProg v₀ (q * v₁) (2 * D)) ?_
        rw [eval_polySubProg v₀ (q * v₁) (2 * D) (by omega) (by omega)]
        exact hocost
      nlinarith

private noncomputable def extGcdStep0 {F : Type u} [Field F] (a b : F[X]) (da db : ℕ) :
    FieldProg F (F[X] × F[X] × F[X]) :=
  let D := da + db
  (polyFindDegProg b db).bind fun optB ↦
    match optB with
    | none => .pure (a, 1, 0)
    | some _ =>
        (polyDivModBoundedProg a b da db).bind fun qr ↦
          (polySubProg 0 qr.1 da).bind fun v₂ ↦
            extGcdLoop D (D + 1) (b, 0, 1) (qr.2, 1, v₂)

private theorem extGcdStep0_spec {F : Type u} [Field F] [DecidableEq F] (a b : F[X])
    (da db : ℕ) (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) :
    let D := da + db
    let ruv := (extGcdStep0 a b da db).eval
    ruv.1.natDegree ≤ D ∧ ruv.2.1.natDegree ≤ D ∧ ruv.2.2.natDegree ≤ D ∧
      ruv.2.1 * a + ruv.2.2 * b = ruv.1 ∧
      (∀ c : F[X], c ∣ ruv.1 ↔ (c ∣ a ∧ c ∣ b)) ∧
      (extGcdStep0 a b da db).cost ≤ 24 * (D + 1) ^ 3 := by
  set D := da + db with hD
  have hfb := cost_polyFindDegProg b db
  by_cases hb0 : b = 0
  · subst hb0
    have hd1 : db + 1 ≤ 24 * (D + 1) ^ 3 := by
      have hsq : D + 1 ≤ (D + 1) ^ 2 := by nlinarith
      have hcu := sq_le_cube D
      omega
    simp only [extGcdStep0, FieldProg.eval_bind, FieldProg.cost_bind,
      eval_polyFindDegProg 0 db (by simp), ↓reduceIte, FieldProg.eval_pure, FieldProg.cost_pure,
      Polynomial.natDegree_one, Polynomial.natDegree_zero]
    exact ⟨by omega, by omega, by omega, by ring, fun c ↦ by simp, by omega⟩
  · set q₀ := a / b
    set r₂ := a % b
    have hr2_deg : r₂.degree < b.degree := Polynomial.degree_mod_lt a hb0
    have hr2_lt_or_z : r₂ = 0 ∨ r₂.natDegree < b.natDegree := by
      by_cases hr20 : r₂ = 0
      · exact Or.inl hr20
      · exact Or.inr (natDegree_lt_of_degree_lt hr20 hb0 hr2_deg)
    have hr2_fuel : r₂ = 0 ∨ r₂.natDegree < D + 1 := hr2_lt_or_z.imp id fun h ↦ by omega
    have hr2D : r₂.natDegree ≤ D := by
      rcases hr2_lt_or_z with hr2z | h; · simp [hr2z]
      · omega
    have hq0_bound : ∃ B₀ : ℕ, B₀ ≤ da ∧ B₀ + b.natDegree ≤ D ∧ q₀.natDegree ≤ B₀ := by
      by_cases hab : a.degree < b.degree
      · exact ⟨0, Nat.zero_le da, by omega, by simp [q₀, (Polynomial.div_eq_zero_iff hb0).mpr hab]⟩
      · have hle : b.degree ≤ a.degree := le_of_not_gt hab
        have ha0 : a ≠ 0 := fun h ↦ by
          rw [h] at hle
          exact hb0 (Polynomial.degree_eq_bot.mp (le_bot_iff.mp hle))
        have hb_le_a : b.natDegree ≤ a.natDegree := by
          rwa [Polynomial.degree_eq_natDegree hb0, Polynomial.degree_eq_natDegree ha0,
            Nat.cast_le] at hle
        refine ⟨a.natDegree - b.natDegree, by omega, by omega, ?_⟩
        by_cases hq0z : q₀ = 0
        · simp [hq0z]
        · have hadd := Polynomial.degree_add_div hb0 hle
          rw [Polynomial.degree_eq_natDegree hb0, Polynomial.degree_eq_natDegree hq0z,
            Polynomial.degree_eq_natDegree ha0, ← Nat.cast_add, Nat.cast_inj] at hadd
          omega
    obtain ⟨B₀, hB0_da, hB0D, hq0B⟩ := hq0_bound
    have hq0_da : q₀.natDegree ≤ da := hq0B.trans hB0_da
    have hdiv0 : b * q₀ + r₂ = a := EuclideanDomain.div_add_mod a b
    have hdvd0 : ∀ c : F[X], (c ∣ b ∧ c ∣ r₂) ↔ (c ∣ a ∧ c ∣ b) := fun c ↦
      ⟨fun ⟨hcb, hcr⟩ ↦ ⟨hdiv0 ▸ dvd_add (dvd_mul_of_dvd_left hcb q₀) hcr, hcb⟩,
       fun ⟨hca, hcb⟩ ↦ ⟨hcb, (show r₂ = a - b * q₀ by linear_combination hdiv0) ▸
         dvd_sub hca (dvd_mul_of_dvd_left hcb q₀)⟩⟩
    obtain ⟨ho1, ho2, ho3, hobez, hodvd, hocost⟩ :=
      extGcdLoop_spec a b D (D + 1) b 0 1 r₂ 1 (0 - q₀) B₀ (Or.inr hr2_deg) hr2_fuel hB0D
        hr2D (by simp) (by simp) (by simp) (by simpa using hq0B) (by ring)
        (by linear_combination -hdiv0) hdvd0
    have hev : (extGcdStep0 a b da db).eval =
        (extGcdLoop D (D + 1) (b, 0, 1) (r₂, 1, 0 - q₀)).eval := by
      simp [extGcdStep0, D, eval_polyFindDegProg b db hb, hb0,
        eval_polyDivModBoundedProg a b da db ha hb hb0, q₀, r₂,
        eval_polySubProg 0 q₀ da (by simp) hq0_da]
    rw [hev]
    refine ⟨ho1, ho2, ho3, hobez, hodvd, ?_⟩
    have hc1 : (extGcdStep0 a b da db).cost ≤
        (db + 1) + (6 * (da + 1) * (db + 1) + ((da + 1) + (D + 1) * (15 * (D + 1) ^ 2))) := by
      rw [extGcdStep0]
      refine FieldProg.cost_bind_le _ _ hfb ?_
      rw [eval_polyFindDegProg b db hb, ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
      refine FieldProg.cost_bind_le _ _ (cost_polyDivModBoundedProg a b da db hb hb0) ?_
      rw [eval_polyDivModBoundedProg a b da db ha hb hb0]
      refine FieldProg.cost_bind_le _ _ (cost_polySubProg 0 q₀ da) ?_
      rw [eval_polySubProg 0 q₀ da (by simp) hq0_da]
      exact hocost
    have hdiv_D : 6 * (da + 1) * (db + 1) ≤ 6 * (D + 1) ^ 2 := by nlinarith
    have hlin_sq : D + 1 ≤ (D + 1) ^ 2 := by nlinarith
    have hsq_cu := sq_le_cube D
    have hloop_D : (D + 1) * (15 * (D + 1) ^ 2) = 15 * (D + 1) ^ 3 := by ring
    linarith

private noncomputable def extGcdPostReduce {F : Type u} [Field F] (a b g uM vM : F[X])
    (da db : ℕ) : FieldProg F (F[X] × F[X] × F[X]) :=
  let D := da + db
  (polyDivModBoundedProg b g db D).bind fun bq ↦
    (polyDivModBoundedProg a g da D).bind fun aq ↦
      (polyDivModBoundedProg uM bq.1 D db).bind fun uq ↦
        (polyMulProg uq.1 aq.1 D da).bind fun qa ↦
          (polyAddProg vM qa (D + da)).map fun v ↦ (g, uq.2, v)

/-- Deterministic extended Euclidean algorithm in `F[X]` when `a.natDegree ≤ da`,
`b.natDegree ≤ db`, returning `(g, u, v)` such that `u * a + v * b = g`, `g` is the monic GCD
(or `0` when `a = b = 0`), and `(u, v)` satisfy the sharp Bézout degree bounds. -/
noncomputable def polyExtGcdProg {F : Type u} [Field F] (a b : F[X]) (da db : ℕ) :
    FieldProg F (F[X] × F[X] × F[X]) :=
  let D := da + db
  (extGcdStep0 a b da db).bind fun ruv ↦
    (polyMonicNormalizeProg ruv.1 D).bind fun optG ↦
      match optG with
      | none => .pure (0, 0, 0)
      | some (invL, g) =>
          (polySmulProg invL ruv.2.1 D).bind fun uM ↦
            (polySmulProg invL ruv.2.2 D).bind fun vM ↦
              (polyFindDegProg b db).bind fun optB2 ↦
                match optB2 with
                | none => .pure (g, uM, 0)
                | some _ =>
                    (polyFindDegProg a da).bind fun optA2 ↦
                      match optA2 with
                      | none => .pure (g, 0, vM)
                      | some _ => extGcdPostReduce a b g uM vM da db

/-- Correctness and Bézout degree bounds for `polyExtGcdProg`. -/
theorem polyExtGcdProg_spec {F : Type u} [Field F] [DecidableEq F] (a b : F[X]) (da db : ℕ)
    (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) :
    let res := (polyExtGcdProg a b da db).eval
    let g := res.1
    let u := res.2.1
    let v := res.2.2
    u * a + v * b = g ∧
      g ∣ a ∧ g ∣ b ∧
      (∀ c : F[X], c ∣ a → c ∣ b → c ∣ g) ∧
      (g = 0 ↔ a = 0 ∧ b = 0) ∧
      (a ≠ 0 ∨ b ≠ 0 → g.Monic) ∧
      u.natDegree ≤ db ∧ v.natDegree ≤ da ∧
      (0 < b.natDegree → u.natDegree < b.natDegree) ∧
      (0 < a.natDegree → v.natDegree < a.natDegree) := by
  set D := da + db
  obtain ⟨hrD, huRD, hvRD, hbezR, hdvdR, _⟩ := extGcdStep0_spec a b da db ha hb
  set ruv := (extGcdStep0 a b da db).eval
  obtain ⟨_, hnorm⟩ := polyMonicNormalizeProg_spec ruv.1 D hrD
  by_cases hr0 : ruv.1 = 0
  · simp only [hr0, ↓reduceIte] at hnorm
    have hab0 : a = 0 ∧ b = 0 := by
      have h0 := (hdvdR 0).mp (hr0 ▸ dvd_refl (0 : F[X]))
      exact ⟨zero_dvd_iff.mp h0.1, zero_dvd_iff.mp h0.2⟩
    rcases hab0 with ⟨rfl, rfl⟩
    have hev : (polyExtGcdProg (0 : F[X]) 0 da db).eval = (0, 0, 0) := by
      rw [polyExtGcdProg, FieldProg.eval_bind]
      change ((polyMonicNormalizeProg ruv.1 D).bind _).eval = (0, 0, 0)
      rw [FieldProg.eval_bind, hr0, hnorm]
      simp
    change (polyExtGcdProg (0 : F[X]) 0 da db).eval.2.1 * 0 +
        (polyExtGcdProg (0 : F[X]) 0 da db).eval.2.2 * 0 =
        (polyExtGcdProg (0 : F[X]) 0 da db).eval.1 ∧ _
    simp [hev]
  · simp only [hr0, ↓reduceIte] at hnorm
    obtain ⟨invL, g, hnorm_eq, hinv0, hg_monic, hg_eq, hg_deg⟩ := hnorm
    have hg0 : g ≠ 0 := hg_monic.ne_zero
    have hdvdG : ∀ c : F[X], c ∣ g ↔ (c ∣ a ∧ c ∣ b) := fun c ↦ by
      rw [← hdvdR c, ← hg_eq]
      exact ⟨(Polynomial.dvd_C_mul hinv0).mp, (Polynomial.dvd_C_mul hinv0).mpr⟩
    have hga : g ∣ a := ((hdvdG g).mp dvd_rfl).1
    have hgb : g ∣ b := ((hdvdG g).mp dvd_rfl).2
    have hbezM : (Polynomial.C invL * ruv.2.1) * a + (Polynomial.C invL * ruv.2.2) * b = g := by
      rw [← hg_eq]; linear_combination Polynomial.C invL * hbezR
    by_cases hb0 : b = 0
    · have ha0 : a ≠ 0 := fun ha0 ↦ hr0 (zero_dvd_iff.mp ((hdvdR 0).mpr
        ⟨ha0 ▸ dvd_rfl, hb0 ▸ dvd_rfl⟩))
      have hev : (polyExtGcdProg a b da db).eval = (g, Polynomial.C invL * ruv.2.1, 0) := by
        rw [polyExtGcdProg, FieldProg.eval_bind]
        change ((polyMonicNormalizeProg ruv.1 D).bind _).eval = _
        rw [FieldProg.eval_bind, hnorm_eq]
        dsimp only
        rw [FieldProg.eval_bind, eval_polySmulProg invL ruv.2.1 D huRD,
          FieldProg.eval_bind, eval_polySmulProg invL ruv.2.2 D hvRD,
          FieldProg.eval_bind, eval_polyFindDegProg b db hb]
        simp [hb0]
      have hu_eq : (Polynomial.C invL * ruv.2.1) * a = g := by simpa [hb0] using hbezM
      have hag_deg : a.natDegree = g.natDegree :=
        le_antisymm
          (Polynomial.natDegree_le_of_dvd ((hdvdG a).mpr ⟨dvd_rfl, hb0 ▸ dvd_zero a⟩) hg0)
          (Polynomial.natDegree_le_of_dvd hga ha0)
      have hu_deg0 : (Polynomial.C invL * ruv.2.1).natDegree = 0 := by
        have hnz : Polynomial.C invL * ruv.2.1 ≠ 0 := fun h ↦ hg0 (by rw [← hu_eq, h, zero_mul])
        have hmul := Polynomial.natDegree_mul hnz ha0
        rw [hu_eq, hag_deg] at hmul; omega
      change (polyExtGcdProg a b da db).eval.2.1 * a + _ = _ ∧ _
      rw [hev]
      dsimp only
      exact ⟨by simpa [hb0] using hu_eq, hga, hgb, fun c hca hcb ↦ (hdvdG c).mpr ⟨hca, hcb⟩,
        ⟨fun h ↦ absurd h hg0, fun ⟨h, _⟩ ↦ absurd h ha0⟩, fun _ ↦ hg_monic,
        hu_deg0.le.trans (Nat.zero_le db), by simp,
        fun hpos ↦ by simp [hb0] at hpos, fun hpos ↦ by simp [hpos]⟩
    · by_cases ha0 : a = 0
      · have hev : (polyExtGcdProg a b da db).eval = (g, 0, Polynomial.C invL * ruv.2.2) := by
          rw [polyExtGcdProg, FieldProg.eval_bind]
          change ((polyMonicNormalizeProg ruv.1 D).bind _).eval = _
          rw [FieldProg.eval_bind, hnorm_eq]
          dsimp only
          rw [FieldProg.eval_bind, eval_polySmulProg invL ruv.2.1 D huRD,
            FieldProg.eval_bind, eval_polySmulProg invL ruv.2.2 D hvRD,
            FieldProg.eval_bind, eval_polyFindDegProg b db hb]
          simp only [hb0, ↓reduceIte]
          rw [FieldProg.eval_bind, eval_polyFindDegProg a da ha]
          simp [ha0]
        have hv_eq : (Polynomial.C invL * ruv.2.2) * b = g := by simpa [ha0] using hbezM
        have hbg_deg : b.natDegree = g.natDegree :=
          le_antisymm
            (Polynomial.natDegree_le_of_dvd ((hdvdG b).mpr ⟨ha0 ▸ dvd_zero b, dvd_rfl⟩) hg0)
            (Polynomial.natDegree_le_of_dvd hgb hb0)
        have hv_deg0 : (Polynomial.C invL * ruv.2.2).natDegree = 0 := by
          have hnz : Polynomial.C invL * ruv.2.2 ≠ 0 :=
            fun h ↦ hg0 (by rw [← hv_eq, h, zero_mul])
          have hmul := Polynomial.natDegree_mul hnz hb0
          rw [hv_eq, hbg_deg] at hmul; omega
        change (polyExtGcdProg a b da db).eval.2.1 * a + _ = _ ∧ _
        rw [hev]
        dsimp only
        exact ⟨by simpa [ha0] using hv_eq, hga, hgb, fun c hca hcb ↦ (hdvdG c).mpr ⟨hca, hcb⟩,
          ⟨fun h ↦ absurd h hg0, fun ⟨_, h⟩ ↦ absurd h hb0⟩, fun _ ↦ hg_monic,
          by simp, hv_deg0.le.trans (Nat.zero_le da),
          fun hpos ↦ by simp [hpos], fun hpos ↦ by simp [ha0] at hpos⟩
      · set uM := Polynomial.C invL * ruv.2.1
        set vM := Polynomial.C invL * ruv.2.2
        have huMD : uM.natDegree ≤ D := (Polynomial.natDegree_C_mul_le _ _).trans huRD
        have hvMD : vM.natDegree ≤ D := (Polynomial.natDegree_C_mul_le _ _).trans hvRD
        have hgD : g.natDegree ≤ D := hg_deg.trans_le hrD
        set b' := b / g
        set a' := a / g
        have hb_eq : g * b' = b := mul_div_eq_of_dvd hgb
        have ha_eq : g * a' = a := mul_div_eq_of_dvd hga
        have hb'0 : b' ≠ 0 := fun h ↦ hb0 (by rw [← hb_eq, h, mul_zero])
        have ha'0 : a' ≠ 0 := fun h ↦ ha0 (by rw [← ha_eq, h, mul_zero])
        have hb_deg_add : g.natDegree + b'.natDegree = b.natDegree := by
          rw [← hb_eq, Polynomial.natDegree_mul hg0 hb'0]
        have ha_deg_add : g.natDegree + a'.natDegree = a.natDegree := by
          rw [← ha_eq, Polynomial.natDegree_mul hg0 ha'0]
        have hb'D : b'.natDegree ≤ db := by omega
        have ha'D : a'.natDegree ≤ da := by omega
        set q := uM / b'
        set u := uM % b'
        have huM_eq : b' * q + u = uM := EuclideanDomain.div_add_mod uM b'
        have hu_lt_b' : u.degree < b'.degree := Polynomial.degree_mod_lt uM hb'0
        have hqD : q.natDegree ≤ D := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · have hle := Polynomial.degree_div_le uM b'
            have huM0 : uM ≠ 0 := fun h ↦ hq0 (by simp [q, h])
            rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree huM0,
              Nat.cast_le] at hle
            omega
        have hqa_deg : (q * a').natDegree ≤ D + da := Polynomial.natDegree_mul_le.trans (by omega)
        set v := vM + q * a'
        have hev : (polyExtGcdProg a b da db).eval = (g, u, v) := by
          rw [polyExtGcdProg, FieldProg.eval_bind]
          change ((polyMonicNormalizeProg ruv.1 D).bind _).eval = _
          rw [FieldProg.eval_bind, hnorm_eq]
          dsimp only
          rw [FieldProg.eval_bind, eval_polySmulProg invL ruv.2.1 D huRD,
            FieldProg.eval_bind, eval_polySmulProg invL ruv.2.2 D hvRD,
            FieldProg.eval_bind, eval_polyFindDegProg b db hb]
          simp only [hb0, ↓reduceIte]
          rw [FieldProg.eval_bind, eval_polyFindDegProg a da ha]
          simp only [ha0, ↓reduceIte, extGcdPostReduce]
          rw [FieldProg.eval_bind, eval_polyDivModBoundedProg b g db D hb hgD hg0,
            FieldProg.eval_bind, eval_polyDivModBoundedProg a g da D ha hgD hg0,
            FieldProg.eval_bind, eval_polyDivModBoundedProg uM b' D db huMD hb'D hb'0,
            FieldProg.eval_bind, eval_polyMulProg q a' D da hqD ha'D,
            FieldProg.eval_map, eval_polyAddProg vM (q * a') (D + da) (by omega) hqa_deg]
        have hbez_uv : u * a + v * b = g := by
          have hbezM' : uM * (g * a') + vM * (g * b') = g := by rw [ha_eq, hb_eq]; exact hbezM
          rw [← ha_eq, ← hb_eq, show v = vM + q * a' from rfl]
          linear_combination hbezM' + g * a' * huM_eq
        have hcop_uv : u * a' + v * b' = 1 := by
          apply mul_left_cancel₀ hg0
          calc g * (u * a' + v * b') = u * (g * a') + v * (g * b') := by ring
            _ = u * a + v * b := by rw [ha_eq, hb_eq]
            _ = g * 1 := by rw [hbez_uv, mul_one]
        have hu_bounds : u.natDegree ≤ db ∧ (0 < b.natDegree → u.natDegree < b.natDegree) := by
          by_cases hu0 : u = 0
          · simp [hu0]
          · have hlt := natDegree_lt_of_degree_lt hu0 hb'0 hu_lt_b'
            exact ⟨by omega, fun _ ↦ by omega⟩
        have hv_bounds : v.natDegree ≤ da ∧ (0 < a.natDegree → v.natDegree < a.natDegree) := by
          by_cases hv0 : v = 0
          · simp [hv0]
          · by_cases hb'deg0 : b'.natDegree = 0
            · have hu0 : u = 0 := by
                by_contra hunz
                have := natDegree_lt_of_degree_lt hunz hb'0 hu_lt_b'
                omega
              have hvb1 : v * b' = 1 := by simpa [hu0] using hcop_uv
              have hmul := Polynomial.natDegree_mul hv0 hb'0
              rw [hvb1, hb'deg0, Polynomial.natDegree_one] at hmul
              exact ⟨by omega, fun _ ↦ by omega⟩
            · have hvb_eq : v * b' = 1 - u * a' := by linear_combination hcop_uv
              have hvb_deg : (1 - u * a').natDegree = v.natDegree + b'.natDegree := by
                rw [← hvb_eq, Polynomial.natDegree_mul hv0 hb'0]
              have hua_ge : (1 - u * a').natDegree ≤ max 0 (u * a').natDegree := by
                simpa using Polynomial.natDegree_sub_le (1 : F[X]) (u * a')
              have hu0 : u ≠ 0 := fun huz ↦ by
                rw [huz, zero_mul, sub_zero, Polynomial.natDegree_one] at hvb_deg; omega
              have hlt_u := natDegree_lt_of_degree_lt hu0 hb'0 hu_lt_b'
              have hua_deg := Polynomial.natDegree_mul hu0 ha'0
              exact ⟨by omega, fun _ ↦ by omega⟩
        change (polyExtGcdProg a b da db).eval.2.1 * a + _ = _ ∧ _
        rw [hev]
        exact ⟨hbez_uv, hga, hgb, fun c hca hcb ↦ (hdvdG c).mpr ⟨hca, hcb⟩,
          ⟨fun h ↦ absurd h hg0, fun ⟨h, _⟩ ↦ absurd h ha0⟩,
          fun _ ↦ hg_monic, hu_bounds.1, hv_bounds.1, hu_bounds.2, hv_bounds.2⟩

/-- Extended Euclidean computation `polyExtGcdProg a b da db` executes at most
`60 * (da + db + 1) ^ 3` elementary field operations when `a.natDegree ≤ da` and
`b.natDegree ≤ db`. -/
theorem cost_polyExtGcdProg {F : Type u} [Field F] [DecidableEq F] (a b : F[X]) (da db : ℕ)
    (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) :
    (polyExtGcdProg a b da db).cost ≤ 60 * (da + db + 1) ^ 3 := by
  set D := da + db with hD
  obtain ⟨hrD, huRD, hvRD, _, hdvdR, hc0⟩ := extGcdStep0_spec a b da db ha hb
  set ruv := (extGcdStep0 a b da db).eval
  obtain ⟨hnc, hnorm⟩ := polyMonicNormalizeProg_spec ruv.1 D hrD
  have hlin_sq : D + 1 ≤ (D + 1) ^ 2 := by nlinarith
  have hsq_cu := sq_le_cube D
  by_cases hr0 : ruv.1 = 0
  · simp only [hr0, ↓reduceIte] at hnorm
    have hc : (polyExtGcdProg a b da db).cost ≤ 24 * (D + 1) ^ 3 + ((2 * D + 3) + 0) := by
      rw [polyExtGcdProg]
      refine FieldProg.cost_bind_le _ _ hc0 (FieldProg.cost_bind_le _ _ hnc ?_)
      rw [show (extGcdStep0 a b da db).eval.1 = 0 from hr0, ← hD, hnorm, FieldProg.cost_pure]
    linarith
  · simp only [hr0, ↓reduceIte] at hnorm
    obtain ⟨invL, g, hnorm_eq, hinv0, hg_monic, hg_eq, hg_deg⟩ := hnorm
    have hg0 : g ≠ 0 := hg_monic.ne_zero
    have hgD : g.natDegree ≤ D := hg_deg.trans_le hrD
    have hinner :
        ((polySmulProg invL ruv.2.1 D).bind fun uM ↦
          (polySmulProg invL ruv.2.2 D).bind fun vM ↦
            (polyFindDegProg b db).bind fun optB2 ↦
              match optB2 with
              | none => FieldProg.pure (g, uM, 0)
              | some _ =>
                  (polyFindDegProg a da).bind fun optA2 ↦
                    match optA2 with
                    | none => FieldProg.pure (g, 0, vM)
                    | some _ => extGcdPostReduce a b g uM vM da db).cost ≤
          (D + 1) + ((D + 1) + ((db + 1) + ((da + 1) + 22 * (D + 1) ^ 2))) := by
      refine FieldProg.cost_bind_le _ _ (cost_polySmulProg invL ruv.2.1 D) ?_
      rw [eval_polySmulProg invL ruv.2.1 D huRD]
      refine FieldProg.cost_bind_le _ _ (cost_polySmulProg invL ruv.2.2 D) ?_
      rw [eval_polySmulProg invL ruv.2.2 D hvRD]
      refine FieldProg.cost_bind_le _ _ (cost_polyFindDegProg b db) ?_
      rw [eval_polyFindDegProg b db hb]
      by_cases hb0 : b = 0
      · simp [hb0]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
        refine FieldProg.cost_bind_le _ _ (cost_polyFindDegProg a da) ?_
        rw [eval_polyFindDegProg a da ha]
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
          dsimp only
          have hgb : g ∣ b :=
            hg_eq ▸ (Polynomial.C_mul_dvd hinv0).mpr (((hdvdR ruv.1).mp dvd_rfl).2)
          have hb_eq : g * (b / g) = b := mul_div_eq_of_dvd hgb
          have hb'0 : b / g ≠ 0 := fun h ↦ hb0 (by rw [← hb_eq, h, mul_zero])
          have hb'D : (b / g).natDegree ≤ db := by
            have h := Polynomial.natDegree_mul hg0 hb'0
            rw [hb_eq] at h; omega
          have huMD : (Polynomial.C invL * ruv.2.1).natDegree ≤ D :=
            (Polynomial.natDegree_C_mul_le _ _).trans huRD
          have hpost :
              (extGcdPostReduce a b g (Polynomial.C invL * ruv.2.1)
                (Polynomial.C invL * ruv.2.2) da db).cost ≤
                6 * (db + 1) * (D + 1) + (6 * (da + 1) * (D + 1) +
                  (6 * (D + 1) * (db + 1) + (2 * (D + 1) * (da + 1) + (D + da + 1)))) := by
            rw [extGcdPostReduce]
            refine FieldProg.cost_bind_le _ _ (cost_polyDivModBoundedProg b g db D hgD hg0) ?_
            rw [eval_polyDivModBoundedProg b g db D hb hgD hg0]
            refine FieldProg.cost_bind_le _ _ (cost_polyDivModBoundedProg a g da D hgD hg0) ?_
            rw [eval_polyDivModBoundedProg a g da D ha hgD hg0]
            refine FieldProg.cost_bind_le _ _ (cost_polyDivModBoundedProg _ _ D db hb'D hb'0) ?_
            rw [eval_polyDivModBoundedProg _ _ D db huMD hb'D hb'0]
            refine FieldProg.cost_bind_le _ _ (cost_polyMulProg _ _ D da) ?_
            simpa using cost_polyAddProg _ _ (D + da)
          nlinarith
    have htot : (polyExtGcdProg a b da db).cost ≤
        24 * (D + 1) ^ 3 + ((2 * D + 3) +
          ((D + 1) + ((D + 1) + ((db + 1) + ((da + 1) + 22 * (D + 1) ^ 2))))) := by
      rw [polyExtGcdProg]
      refine FieldProg.cost_bind_le _ _ hc0 (FieldProg.cost_bind_le _ _ hnc ?_)
      rw [show (extGcdStep0 a b da db).eval = ruv from rfl, ← hD, hnorm_eq]
      exact hinner
    nlinarith

/-! ### Deterministic Iterated List GCD and Univariate Root-Power Splitting -/

/-- Deterministic iterated GCD of a list of univariate polynomials `ps` with degree bound `d`. -/
noncomputable def polyListGcdProg {F : Type u} [Field F] (ps : List F[X]) (d : ℕ) :
    FieldProg F F[X] :=
  FieldProg.listFoldlProg (fun g p ↦ (polyExtGcdProg g p d d).map Prod.fst) 0 ps

/-- Correctness and monicity of `polyListGcdProg` when all `p ∈ ps` satisfy `p.natDegree ≤ d`. -/
theorem polyListGcdProg_spec {F : Type u} [Field F] [DecidableEq F] (ps : List F[X]) (d : ℕ)
    (hps : ∀ p ∈ ps, p.natDegree ≤ d) :
    let g := (polyListGcdProg ps d).eval
    g.natDegree ≤ d ∧
      (∀ p ∈ ps, g ∣ p) ∧
      (∀ c : F[X], (∀ p ∈ ps, c ∣ p) → c ∣ g) ∧
      (g = 0 ↔ ∀ p ∈ ps, p = 0) ∧
      ((∃ p ∈ ps, p ≠ 0) → g.Monic) := by
  suffices ∀ acc : F[X], acc.natDegree ≤ d → normalize acc = acc →
      let g := (FieldProg.listFoldlProg
        (fun g p ↦ (polyExtGcdProg g p d d).map Prod.fst) acc ps).eval
      g.natDegree ≤ d ∧
        g ∣ acc ∧ (∀ p ∈ ps, g ∣ p) ∧
        (∀ c : F[X], c ∣ acc → (∀ p ∈ ps, c ∣ p) → c ∣ g) ∧
        (g = 0 ↔ acc = 0 ∧ ∀ p ∈ ps, p = 0) ∧
        (acc ≠ 0 ∨ (∃ p ∈ ps, p ≠ 0) → g.Monic) by
    obtain ⟨h1, _, h3, h4, h5, h6⟩ := this 0 (by simp) (by simp)
    rw [polyListGcdProg]
    exact ⟨h1, h3, fun c hc ↦ h4 c (dvd_zero c) hc,
      by simpa using h5, fun hex ↦ h6 (Or.inr hex)⟩
  induction ps with
  | nil =>
    intro acc hacc hnorm
    simp only [FieldProg.listFoldlProg_nil, FieldProg.eval_pure]
    refine ⟨hacc, dvd_rfl, by simp, fun c hc _ ↦ hc, by simp, ?_⟩
    rintro (hacc0 | hfalse)
    · exact (Polynomial.normalize_eq_self_iff_monic hacc0).mp hnorm
    · simp at hfalse
  | cons p ps ih =>
    intro acc hacc hnorm
    have hp := hps p List.mem_cons_self
    obtain ⟨_, hg_acc, hg_p, hg_univ, hg_z, hg_mon, _, _, _, _⟩ :=
      polyExtGcdProg_spec acc p d d hacc hp
    set g₁ := (polyExtGcdProg acc p d d).eval.1
    have hg1_deg : g₁.natDegree ≤ d := by
      by_cases hg10 : g₁ = 0
      · simp [hg10]
      · rcases not_and_or.mp (mt hg_z.mpr hg10) with hacc0 | hp0
        · exact (Polynomial.natDegree_le_of_dvd hg_acc hacc0).trans hacc
        · exact (Polynomial.natDegree_le_of_dvd hg_p hp0).trans hp
    have hg1_norm : normalize g₁ = g₁ := by
      by_cases hg10 : g₁ = 0
      · simp [hg10]
      · exact (hg_mon (by tauto)).normalize_eq_self
    obtain ⟨hdeg, hdvd_g1, hdvd_ps, huniv, hz, hmon⟩ :=
      ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) g₁ hg1_deg hg1_norm
    simp only [FieldProg.listFoldlProg_cons, FieldProg.eval_bind, FieldProg.eval_map]
    refine ⟨hdeg, hdvd_g1.trans hg_acc, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hdvd_g1.trans hg_p
      · exact hdvd_ps q hq'
    · intro c hc_acc hc_all
      exact huniv c (hg_univ c hc_acc (hc_all p List.mem_cons_self))
        fun q hq ↦ hc_all q (List.mem_cons_of_mem p hq)
    · rw [hz, hg_z]; simp [and_assoc]
    · intro hor
      apply hmon
      rcases hor with hacc0 | ⟨q, hq, hq0⟩
      · exact Or.inl fun h0 ↦ hacc0 ((hg_z.mp h0).1)
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl fun h0 ↦ hq0 ((hg_z.mp h0).2)
        · exact Or.inr ⟨q, hq', hq0⟩

/-- Iterated GCD `polyListGcdProg ps d` executes at most `ps.length * (60 * (2 * d + 1) ^ 3)`
field operations when all `p ∈ ps` satisfy `p.natDegree ≤ d`. -/
theorem cost_polyListGcdProg {F : Type u} [Field F] [DecidableEq F] (ps : List F[X]) (d : ℕ)
    (hps : ∀ p ∈ ps, p.natDegree ≤ d) :
    (polyListGcdProg ps d).cost ≤ ps.length * (60 * (2 * d + 1) ^ 3) := by
  have h := FieldProg.cost_listFoldlProg_le_of_inv
    (fun g : F[X] ↦ g.natDegree ≤ d)
    (fun g p ↦ (polyExtGcdProg g p d d).map Prod.fst) 0 ps
    (60 * (2 * d + 1) ^ 3) (by simp)
    (fun g p hp hg ↦ by
      obtain ⟨_, hg_g, hg_p, _, hg_z, _, _, _, _, _⟩ := polyExtGcdProg_spec g p d d hg (hps p hp)
      have hc := cost_polyExtGcdProg g p d d hg (hps p hp)
      refine ⟨?_, ?_⟩
      · simp only [FieldProg.eval_map]
        by_cases h0 : (polyExtGcdProg g p d d).eval.1 = 0
        · simp [h0]
        · rcases not_and_or.mp (mt hg_z.mpr h0) with hg0 | hp0
          · exact (Polynomial.natDegree_le_of_dvd hg_g hg0).trans hg
          · exact (Polynomial.natDegree_le_of_dvd hg_p hp0).trans (hps p hp)
      · simpa [two_mul] using hc)
  exact h.2

private noncomputable def splitRootLoop {F : Type u} [Field F] (lin : F[X]) (β : F) (d : ℕ) :
    ℕ → ℕ × F[X] → FieldProg F (ℕ × F[X])
  | 0, state => .pure state
  | k + 1, (m, cur) =>
      (polyEvalProg cur β d).bind fun val ↦
        (FieldProg.isZeroOp val).bind fun z ↦
          if z then
            (polyDivModBoundedProg cur lin d 1).bind fun qr ↦
              splitRootLoop lin β d k (m + 1, qr.1)
          else
            .pure (m, cur)

/-- Deterministic univariate root-power splitting: given `p ≠ 0` with `p.natDegree ≤ d` and
`β : F`, outputs `(m, pHat)` such that `p = (X - C β) ^ m * pHat` and `pHat.eval β ≠ 0`. -/
noncomputable def polySplitRootPowerProg {F : Type u} [Field F] (p : F[X]) (β : F) (d : ℕ) :
    FieldProg F (ℕ × F[X]) :=
  (FieldProg.negOp β).bind fun negBeta ↦
    splitRootLoop (polyOfList [negBeta, 1]) β d (d + 1) (0, p)

/-- Correctness of `polySplitRootPowerProg` for `p ≠ 0` with `p.natDegree ≤ d`. -/
theorem polySplitRootPowerProg_spec {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (β : F)
    (d : ℕ) (hp0 : p ≠ 0) (hd : p.natDegree ≤ d) :
    let res := (polySplitRootPowerProg p β d).eval
    p = (Polynomial.X - Polynomial.C β) ^ res.1 * res.2 ∧
      res.2.eval β ≠ 0 ∧
      res.1 + res.2.natDegree = p.natDegree := by
  set lin := Polynomial.X - Polynomial.C β
  have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C β
  have hlin0 : lin ≠ 0 := Polynomial.X_sub_C_ne_zero β
  have hloop : ∀ k m (cur : F[X]),
      cur ≠ 0 → cur.natDegree ≤ d → cur.natDegree < k →
      p = lin ^ m * cur → m + cur.natDegree = p.natDegree →
      let res := (splitRootLoop lin β d k (m, cur)).eval
      p = lin ^ res.1 * res.2 ∧ res.2.eval β ≠ 0 ∧ res.1 + res.2.natDegree = p.natDegree := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hlt; omega
    | succ k ih =>
      intro m cur hcur0 hcurd hcurk hpeq hmdeg
      by_cases hval : cur.eval β = 0
      · have hdvd : lin ∣ cur := Polynomial.dvd_iff_isRoot.mpr hval
        set q := cur / lin
        have hcur_eq : lin * q = cur := mul_div_eq_of_dvd hdvd
        have hq0 : q ≠ 0 := fun h ↦ hcur0 (by rw [← hcur_eq, h, mul_zero])
        have hdeg_eq : 1 + q.natDegree = cur.natDegree := by
          rw [← hlin_deg, ← Polynomial.natDegree_mul hlin0 hq0, hcur_eq]
        have hpeq' : p = lin ^ (m + 1) * q := by rw [hpeq, ← hcur_eq, pow_succ, mul_assoc]
        obtain ⟨h1, h2, h3⟩ := ih (m + 1) q hq0 (by omega) (by omega) hpeq' (by omega)
        have hev : (splitRootLoop lin β d (k + 1) (m, cur)).eval =
            (splitRootLoop lin β d k (m + 1, q)).eval := by
          simp [splitRootLoop, eval_polyEvalProg cur β d hcurd, hval,
            eval_polyDivModBoundedProg cur lin d 1 hcurd hlin_deg.le hlin0, q]
        rw [hev]
        exact ⟨h1, h2, h3⟩
      · have hev : (splitRootLoop lin β d (k + 1) (m, cur)).eval = (m, cur) := by
          simp [splitRootLoop, eval_polyEvalProg cur β d hcurd, hval]
        rw [hev]
        exact ⟨hpeq, hval, hmdeg⟩
  simp only [polySplitRootPowerProg, FieldProg.eval_bind, FieldProg.eval_negOp,
    polyOfList_neg_one_eq_X_sub_C]
  exact hloop (d + 1) 0 p hp0 hd (Nat.lt_succ_of_le hd) (by simp) (by simp)

/-- Root-power splitting `polySplitRootPowerProg p β d` executes at most `16 * (d + 1) ^ 2`
elementary field operations. -/
theorem cost_polySplitRootPowerProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (β : F)
    (d : ℕ) :
    (polySplitRootPowerProg p β d).cost ≤ 16 * (d + 1) ^ 2 := by
  set lin := Polynomial.X - Polynomial.C β
  have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C β
  have hlin0 : lin ≠ 0 := Polynomial.X_sub_C_ne_zero β
  have hloop : ∀ k m (cur : F[X]),
      (splitRootLoop lin β d k (m, cur)).cost ≤ k * (15 * (d + 1)) := by
    intro k
    induction k with
    | zero => intro _ _; simp [splitRootLoop]
    | succ k ih =>
      intro m cur
      have hev := cost_polyEvalProg cur β d
      have hdiv := cost_polyDivModBoundedProg cur lin d 1 hlin_deg.le hlin0
      set val := (polyEvalProg cur β d).eval
      by_cases hz : val = 0
      · have hrec := ih (m + 1) (polyDivModBoundedProg cur lin d 1).eval.1
        simp only [splitRootLoop, FieldProg.cost_bind, FieldProg.cost_isZeroOp,
          FieldProg.eval_isZeroOp, decide_eq_true_eq.mpr hz, ↓reduceIte, val]
        nlinarith
      · simp only [splitRootLoop, FieldProg.cost_bind, FieldProg.cost_isZeroOp,
          FieldProg.eval_isZeroOp, decide_eq_false_iff_not.mpr hz, Bool.false_eq_true,
          ↓reduceIte, FieldProg.cost_pure, val]
        nlinarith
  have hl := hloop (d + 1) 0 p
  simp only [polySplitRootPowerProg, FieldProg.cost_bind, FieldProg.cost_negOp,
    FieldProg.eval_negOp, polyOfList_neg_one_eq_X_sub_C]
  nlinarith

end Papers.arxiv_2511_05176
