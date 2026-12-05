module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Mitrea, Alef E. Sterk, "Singular
   functions obtained via random function iteration", arXiv:2508.16327 (v1),
   https://arxiv.org/abs/2508.16327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16327.EscapeProbability
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cantor Functions via Linear Random Function Iteration

This module formalizes Section 1 (`eq:cantor_function`) and Section 3.1 of Mitrea and Sterk
(`arXiv:2508.16327v1`): the classical ternary-series definition of the Cantor function, the linear
random function iteration maps $f_0(x) = x / a$ and $f_1(x) = (x - b) / (1 - b)$ for $0 < a \le
b < 1$, the Lebesgue measure $\mathrm{Leb}(C_n) = (b - a)(1 - (b - a))^n$ of the constancy sets,
almost-everywhere vanishing of $F_p'$ when $a < b$, Chalice's functional-equation characterization
of the Cantor function (Theorem 3.1), and the identification $F_{1/2} = C$ for $(a, b, p) =
(1/3, 2/3, 1/2)$.

## Main definitions

* `Papers.arxiv_2508_16327.cantorTernarySeries`: ternary-expansion formula (Equation (1)) for the
  Cantor function.
* `Papers.arxiv_2508_16327.cantorMapZero`, `Papers.arxiv_2508_16327.cantorMapOne`: linear
  branch maps $f_0(x) = x / a$ and $f_1(x) = (x - b) / (1 - b)$ (Equation (6)).

## Main results

* `Papers.arxiv_2508_16327.cantorTernarySeries_eq_cantorFunction`,
  `Papers.arxiv_2508_16327.cantorTernarySeries_congr`: well-definedness of Equation (1) and
  agreement with `TauCeti.cantorFunction`.
* `Papers.arxiv_2508_16327.isRfiPair_cantorLinear`,
  `Papers.arxiv_2508_16327.isSymmetricRfiPair_cantorLinear_iff`: standing hypotheses `(A1)–(A3)`
  with $s = \min\{1/a, 1/(1 - b)\}$ and reflection symmetry `(A4)` iff $b = 1 - a$.
* `Papers.arxiv_2508_16327.volume_plateauSet_cantorLinear`,
  `Papers.arxiv_2508_16327.volume_iUnion_plateauSet_cantorLinear`,
  `Papers.arxiv_2508_16327.ae_hasDerivAt_escapeProb_cantorLinear`: Lebesgue measure of $C_n$,
  full measure of $\bigcup_{n=0}^\infty C_n$ for $a < b$, and $F_p' = 0$ almost everywhere.
* `Papers.arxiv_2508_16327.chalice_characterization`: Theorem 3.1 (`theorem:chalice`).
* `Papers.arxiv_2508_16327.escapeProb_one_third_two_thirds_half_eq_cantorFunction`: equality of
  $F_{1/2}$ with `TauCeti.cantorFunction` on $[0, 1]$ (and on all of $\mathbb{R}$) when
  $(a, b) = (1/3, 2/3)$.

## Source correspondence

* Section 1, Equation (1) (`eq:cantor_function`), and Section 3.1, Equation (6)
  (`eq:f-example1`), Lebesgue measure recursion for $C_n$, and Theorem 3.1 (`theorem:chalice`) of
  `singular-functions-arXiv-v1.tex` (`arXiv:2508.16327v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2508_16327

/-! ### Ternary series formula for the Cantor function (Section 1, Equation (1)) -/

/-- Ternary-series formula (Equation (1) `eq:cantor_function` of Mitrea–Sterk) evaluated on a
$0$-indexed ternary digit sequence $a : \mathbb{N} \to \mathrm{Fin}\ 3$: if $n$ is the least index
with $a_n = 1$, it returns $2^{-(n+1)} + \frac{1}{2}\sum_{k < n} a_k / 2^{k+1}$; otherwise it
returns $\sum_{k=0}^\infty (a_k / 2) / 2^{k+1}$. -/
noncomputable def cantorTernarySeries (a : ℕ → Fin 3) : ℝ :=
  @dite _ (∃ k : ℕ, a k = 1) (Classical.propDecidable _)
    (fun h ↦
      let n := Nat.find h
      (1 : ℝ) / 2 ^ (n + 1) +
        (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1))
    (fun _ ↦ ∑' k : ℕ, (((a k : ℕ) : ℝ) / 2) / 2 ^ (k + 1))

lemma cantorTernarySeries_def (a : ℕ → Fin 3) :
    cantorTernarySeries a =
      @dite _ (∃ k : ℕ, a k = 1) (Classical.propDecidable _)
        (fun h ↦
          let n := Nat.find h
          (1 : ℝ) / 2 ^ (n + 1) +
            (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1))
        (fun _ ↦ ∑' k : ℕ, (((a k : ℕ) : ℝ) / 2) / 2 ^ (k + 1)) := by
  unfold cantorTernarySeries
  rfl

/-- Equation (1) (`eq:cantor_function`) agrees with `TauCeti.cantorFunction (Real.ofDigits a)` for
every ternary digit sequence $a : \mathbb{N} \to \mathrm{Fin}\ 3$. -/
theorem cantorTernarySeries_eq_cantorFunction (a : ℕ → Fin 3) :
    cantorTernarySeries a = TauCeti.cantorFunction (Real.ofDigits a) := by
  rw [cantorTernarySeries_def]
  split_ifs with h
  · set n := Nat.find h
    have hn_eq : a n = 1 := Nat.find_spec h
    have ha_even : ∀ k < n, (a k : ℕ) = 0 ∨ (a k : ℕ) = 2 := by
      intro k hk
      have hlt : (a k : ℕ) < 3 := (a k).isLt
      have hne : (a k : ℕ) ≠ 1 := fun h1 ↦ Nat.find_min h hk (Fin.ext h1)
      omega
    have hprefix3 : ∀ s : ℕ → Bool, (∀ k < n, s k = decide (a k = 2)) →
        ∑ k ∈ Finset.range n, Real.ofDigitsTerm (fun k ↦ cond (s k) (2 : Fin 3) 0) k =
          ∑ k ∈ Finset.range n, Real.ofDigitsTerm a k := by
      intro s hs
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [Real.ofDigitsTerm, hs k hkn]
      rcases ha_even k hkn with h0 | h2
      · have hak : a k = 0 := Fin.ext h0; simp [hak]
      · have hak : a k = 2 := Fin.ext h2; simp [hak]
    have hprefix2 : ∀ s : ℕ → Bool, (∀ k < n, s k = decide (a k = 2)) →
        ∑ k ∈ Finset.range n, Real.ofDigitsTerm (fun k ↦ cond (s k) (1 : Fin 2) 0) k =
          (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1) := by
      intro s hs
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [Real.ofDigitsTerm, hs k hkn]
      rcases ha_even k hkn with h0 | h2
      · have hak : a k = 0 := Fin.ext h0; simp [hak]
      · have hak : a k = 2 := Fin.ext h2
        simp only [hak, decide_true, Bool.cond_true, Fin.val_one, Nat.cast_one, one_mul,
          Fin.val_two, Nat.cast_ofNat]
        ring
    let sMin : ℕ → Bool :=
      fun k ↦ if k < n then decide (a k = 2) else if k = n then false else true
    let sMax : ℕ → Bool :=
      fun k ↦ if k < n then decide (a k = 2) else if k = n then true else false
    have hsMin_tail : ∀ i : ℕ, sMin (i + (n + 1)) = true := fun i ↦ by
      have h1 : ¬ (i + (n + 1) < n) := by omega
      have h2 : i + (n + 1) ≠ n := by omega
      simp [sMin, h1, h2]
    have hsMax_tail : ∀ i : ℕ, sMax (i + (n + 1)) = false := fun i ↦ by
      have h1 : ¬ (i + (n + 1) < n) := by omega
      have h2 : i + (n + 1) ≠ n := by omega
      simp [sMax, h1, h2]
    have hval3_min : (cantorSetEquivNatToBool.symm sMin : ℝ) =
        (∑ k ∈ Finset.range n, Real.ofDigitsTerm a k) + ((3 : ℝ) ^ (n + 1))⁻¹ := by
      change Real.ofDigits (fun k ↦ cond (sMin k) (2 : Fin 3) 0) = _
      have hc : (fun i : ℕ ↦ cond (sMin (i + (n + 1))) (2 : Fin 3) 0) = fun _ ↦ Fin.last 2 :=
        funext fun i ↦ by simp [hsMin_tail i]
      rw [Real.ofDigits_eq_sum_add_ofDigits _ (n + 1), Finset.sum_range_succ,
        hprefix3 sMin (fun k hk ↦ by simp [sMin, hk]), hc, Real.ofDigits_const_last_eq_one]
      simp [Real.ofDigitsTerm, sMin]
    have hval3_max : (cantorSetEquivNatToBool.symm sMax : ℝ) =
        (∑ k ∈ Finset.range n, Real.ofDigitsTerm a k) + 2 * ((3 : ℝ) ^ (n + 1))⁻¹ := by
      change Real.ofDigits (fun k ↦ cond (sMax k) (2 : Fin 3) 0) = _
      have hc : (fun i : ℕ ↦ cond (sMax (i + (n + 1))) (2 : Fin 3) 0) = fun _ ↦ (0 : Fin 3) :=
        funext fun i ↦ by simp [hsMax_tail i]
      rw [Real.ofDigits_eq_sum_add_ofDigits _ (n + 1), Finset.sum_range_succ,
        hprefix3 sMax (fun k hk ↦ by simp [sMax, hk]), hc, Real.ofDigits_const_zero]
      simp [Real.ofDigitsTerm, sMax]
    have ha_decomp : Real.ofDigits a = (∑ k ∈ Finset.range n, Real.ofDigitsTerm a k) +
        ((3 : ℝ) ^ (n + 1))⁻¹ +
        ((3 : ℝ) ^ (n + 1))⁻¹ * Real.ofDigits (fun i ↦ a (i + (n + 1))) := by
      rw [Real.ofDigits_eq_sum_add_ofDigits a (n + 1), Finset.sum_range_succ]
      simp only [Real.ofDigitsTerm, hn_eq, Fin.val_one, Nat.cast_one, one_mul, add_assoc]
      norm_num
    have hle_min : (cantorSetEquivNatToBool.symm sMin : ℝ) ≤ Real.ofDigits a := by
      rw [hval3_min, ha_decomp]
      have h0 : 0 ≤ ((3 : ℝ) ^ (n + 1))⁻¹ * Real.ofDigits (fun i ↦ a (i + (n + 1))) :=
        mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
      linarith
    have hle_max : Real.ofDigits a ≤ (cantorSetEquivNatToBool.symm sMax : ℝ) := by
      rw [hval3_max, ha_decomp]
      have h1 : ((3 : ℝ) ^ (n + 1))⁻¹ * Real.ofDigits (fun i ↦ a (i + (n + 1))) ≤
          ((3 : ℝ) ^ (n + 1))⁻¹ :=
        mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
      linarith
    have hdyad_min : Real.ofDigits (fun k ↦ cond (sMin k) (1 : Fin 2) 0) =
        (1 : ℝ) / 2 ^ (n + 1) +
          (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1) := by
      have hc : (fun i : ℕ ↦ cond (sMin (i + (n + 1))) (1 : Fin 2) 0) = fun _ ↦ Fin.last 1 :=
        funext fun i ↦ by simp [hsMin_tail i]
      rw [Real.ofDigits_eq_sum_add_ofDigits _ (n + 1), Finset.sum_range_succ,
        hprefix2 sMin (fun k hk ↦ by simp [sMin, hk]), hc, Real.ofDigits_const_last_eq_one]
      simp only [Real.ofDigitsTerm, sMin, lt_self_iff_false, ↓reduceIte, Bool.cond_false,
        Fin.val_zero, CharP.cast_eq_zero, zero_mul, add_zero, mul_one]; ring
    have hdyad_max : Real.ofDigits (fun k ↦ cond (sMax k) (1 : Fin 2) 0) =
        (1 : ℝ) / 2 ^ (n + 1) +
          (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1) := by
      have hc : (fun i : ℕ ↦ cond (sMax (i + (n + 1))) (1 : Fin 2) 0) = fun _ ↦ (0 : Fin 2) :=
        funext fun i ↦ by simp [hsMax_tail i]
      rw [Real.ofDigits_eq_sum_add_ofDigits _ (n + 1), Finset.sum_range_succ,
        hprefix2 sMax (fun k hk ↦ by simp [sMax, hk]), hc, Real.ofDigits_const_zero]
      simp only [Real.ofDigitsTerm, sMax, lt_self_iff_false, ↓reduceIte, Bool.cond_true,
        Fin.val_one, Nat.cast_one, one_mul, mul_zero, add_zero]; ring
    refine le_antisymm ?_ ?_
    · calc (1 : ℝ) / 2 ^ (n + 1) +
              (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1)
          = Real.ofDigits (fun k ↦ cond (sMin k) (1 : Fin 2) 0) := hdyad_min.symm
        _ = TauCeti.cantorFunction (cantorSetEquivNatToBool.symm sMin) :=
            (TauCeti.cantorFunction_cantorSetEquivNatToBool_symm sMin).symm
        _ ≤ TauCeti.cantorFunction (Real.ofDigits a) := TauCeti.monotone_cantorFunction hle_min
    · calc TauCeti.cantorFunction (Real.ofDigits a)
          ≤ TauCeti.cantorFunction (cantorSetEquivNatToBool.symm sMax) :=
            TauCeti.monotone_cantorFunction hle_max
        _ = Real.ofDigits (fun k ↦ cond (sMax k) (1 : Fin 2) 0) :=
            TauCeti.cantorFunction_cantorSetEquivNatToBool_symm sMax
        _ = (1 : ℝ) / 2 ^ (n + 1) +
              (1 / 2) * ∑ k ∈ Finset.range n, ((a k : ℕ) : ℝ) / 2 ^ (k + 1) := hdyad_max
  · have ha_even : ∀ k : ℕ, (a k : ℕ) = 0 ∨ (a k : ℕ) = 2 := by
      intro k
      have hlt : (a k : ℕ) < 3 := (a k).isLt
      have hne : (a k : ℕ) ≠ 1 := fun h1 ↦ h ⟨k, Fin.ext h1⟩
      omega
    let s : ℕ → Bool := fun k ↦ decide (a k = 2)
    have ha_eq3 : Real.ofDigits a = (cantorSetEquivNatToBool.symm s : ℝ) := by
      change Real.ofDigits a = Real.ofDigits (fun k ↦ cond (s k) (2 : Fin 3) 0)
      congr 1; funext k
      rcases ha_even k with h0 | h2
      · have hak : a k = 0 := Fin.ext h0; simp [s, hak]
      · have hak : a k = 2 := Fin.ext h2; simp [s, hak]
    have hseries_eq2 : ∑' k : ℕ, (((a k : ℕ) : ℝ) / 2) / 2 ^ (k + 1) =
        Real.ofDigits (fun k ↦ cond (s k) (1 : Fin 2) 0) := by
      simp only [Real.ofDigits, Real.ofDigitsTerm]
      congr 1; funext k
      rcases ha_even k with h0 | h2
      · have hak : a k = 0 := Fin.ext h0; simp [s, hak]
      · have hak : a k = 2 := Fin.ext h2
        simp only [s, hak, decide_true, Bool.cond_true, Fin.val_two, Nat.cast_ofNat, Fin.val_one,
          Nat.cast_one]; ring
    rw [ha_eq3, hseries_eq2, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm]

/-- Well-definedness of Equation (1) (`eq:cantor_function`): two ternary digit sequences
representing the same real number yield the same value. -/
theorem cantorTernarySeries_congr {a b : ℕ → Fin 3}
    (hab : Real.ofDigits a = Real.ofDigits b) :
    cantorTernarySeries a = cantorTernarySeries b := by
  rw [cantorTernarySeries_eq_cantorFunction, cantorTernarySeries_eq_cantorFunction, hab]

/-- Every $x \in [0, 1]$ admits a ternary expansion $a : \mathbb{N} \to \mathrm{Fin}\ 3$ with
`Real.ofDigits a = x` and `cantorTernarySeries a = TauCeti.cantorFunction x`. -/
theorem exists_ternary_expansion_cantorTernarySeries_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ a : ℕ → Fin 3, Real.ofDigits a = x ∧ cantorTernarySeries a = TauCeti.cantorFunction x := by
  obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := 3) (by norm_num) hx
  exact ⟨a, ha, ha ▸ cantorTernarySeries_eq_cantorFunction a⟩

/-! ### Linear branch maps and Lebesgue measure of plateaus (Section 3.1) -/

/-- First linear branch map $f_0(x) = x / a$ in Equation (6) (`eq:f-example1`). -/
noncomputable def cantorMapZero (a : ℝ) (x : ℝ) : ℝ := x / a

lemma cantorMapZero_def (a x : ℝ) : cantorMapZero a x = x / a := by
  unfold cantorMapZero
  rfl

@[simp]
lemma cantorMapZero_apply (a x : ℝ) : cantorMapZero a x = x / a :=
  cantorMapZero_def a x

/-- Second linear branch map $f_1(x) = (x - b) / (1 - b)$ in Equation (6) (`eq:f-example1`). -/
noncomputable def cantorMapOne (b : ℝ) (x : ℝ) : ℝ := (x - b) / (1 - b)

lemma cantorMapOne_def (b x : ℝ) : cantorMapOne b x = (x - b) / (1 - b) := by
  unfold cantorMapOne
  rfl

@[simp]
lemma cantorMapOne_apply (b x : ℝ) : cantorMapOne b x = (x - b) / (1 - b) :=
  cantorMapOne_def b x

/-- Explicit parameter witness $s = \min\{1/a, 1/(1 - b)\} > 1$ for `(A2)–(A3)` applied to
`cantorMapZero a` and `cantorMapOne b`. -/
theorem cantorLinear_params {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < min (1 / a) (1 / (1 - b)) ∧
      cantorMapZero a 0 = 0 ∧ cantorMapZero a a = 1 ∧
      cantorMapOne b b = 0 ∧ cantorMapOne b 1 = 1 ∧
      (∀ x ≤ 0, cantorMapZero a x ≤ min (1 / a) (1 / (1 - b)) * x) ∧
      (∀ x ≥ a, cantorMapZero a x ≥ 1 + min (1 / a) (1 / (1 - b)) * (x - a)) ∧
      (∀ x ≤ b, cantorMapOne b x ≤ min (1 / a) (1 / (1 - b)) * (x - b)) ∧
      (∀ x ≥ 1, cantorMapOne b x ≥ 1 + min (1 / a) (1 / (1 - b)) * (x - 1)) := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb
  have hb0 : 0 < 1 - b := sub_pos.mpr hb
  have hb1 : 1 - b < 1 := by linarith
  refine ⟨ha, hab, hb, lt_min (one_lt_one_div ha ha1) (one_lt_one_div hb0 hb1),
    by simp, by simp [div_self ha.ne'], by simp, by simp [div_self hb0.ne'], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [cantorMapZero_apply, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonpos_right (min_le_left _ _) hx
  · intro x hx
    rw [cantorMapZero_apply]
    have hmul : min (1 / a) (1 / (1 - b)) * (x - a) ≤ (1 / a) * (x - a) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hx)
    have hid : 1 + (1 / a) * (x - a) = x / a := by field_simp [ha.ne']; ring
    linarith
  · intro x hx
    rw [cantorMapOne_apply, div_eq_inv_mul]
    have hmin : min (1 / a) (1 / (1 - b)) ≤ (1 - b)⁻¹ := by simp [one_div]
    exact mul_le_mul_of_nonpos_right hmin (sub_nonpos.mpr hx)
  · intro x hx
    rw [cantorMapOne_apply]
    have hmul : min (1 / a) (1 / (1 - b)) * (x - 1) ≤ (1 / (1 - b)) * (x - 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hx)
    have hid : 1 + (1 / (1 - b)) * (x - 1) = (x - b) / (1 - b) := by field_simp [hb0.ne']; ring
    linarith

/-- For $0 < a \le b < 1$, the linear maps $f_0(x) = x / a$ and $f_1(x) = (x - b) / (1 - b)$
satisfy standing assumptions `(A1)–(A3)`. -/
theorem isRfiPair_cantorLinear {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IsRfiPair (cantorMapZero a) (cantorMapOne b) where
  continuous_zero := continuous_id.div_const a
  continuous_one := (continuous_id.sub continuous_const).div_const (1 - b)
  strictMono_zero := fun _ _ hxy ↦ div_lt_div_of_pos_right hxy ha
  strictMono_one := fun _ _ hxy ↦
    div_lt_div_of_pos_right (sub_lt_sub_right hxy b) (sub_pos.mpr hb)
  exists_params := ⟨a, b, min (1 / a) (1 / (1 - b)), cantorLinear_params ha hab hb⟩

/-- Reflection symmetry `(A4)` holds for `cantorMapZero a` and `cantorMapOne b` if and only if
$b = 1 - a$. -/
theorem isSymmetricRfiPair_cantorLinear_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IsSymmetricRfiPair (cantorMapZero a) (cantorMapOne b) ↔ b = 1 - a := by
  constructor
  · intro hsym
    have heq :=
      (isRfiPair_cantorLinear ha hab hb).eq_one_sub_of_symmetric hsym
        (cantorLinear_params ha hab hb)
    linarith
  · rintro rfl
    intro x
    simp only [cantorMapZero_apply, cantorMapOne_apply]
    have ha0 : a ≠ 0 := ha.ne'
    have h1a : 1 - (1 - a) = a := by ring
    rw [h1a]
    field_simp [ha0]
    ring

private def openPlateauSet (f₀ f₁ : ℝ → ℝ) (a b : ℝ) : ℕ → Set ℝ
  | 0 => Ioo a b
  | n + 1 => (f₀ ⁻¹' openPlateauSet f₀ f₁ a b n) ∪ (f₁ ⁻¹' openPlateauSet f₀ f₁ a b n)

private lemma isOpen_openPlateauSet {f₀ f₁ : ℝ → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (a b : ℝ) (n : ℕ) : IsOpen (openPlateauSet f₀ f₁ a b n) := by
  induction n with
  | zero => exact isOpen_Ioo
  | succ m ih => exact (ih.preimage hf₀).union (ih.preimage hf₁)

private lemma openPlateauSet_subset_plateauSet (f₀ f₁ : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    openPlateauSet f₀ f₁ a b n ⊆ plateauSet f₀ f₁ a b n := by
  induction n with
  | zero => rw [plateauSet_zero]; exact Ioo_subset_Icc_self
  | succ m ih =>
    rw [plateauSet_succ]; exact union_subset_union (preimage_mono ih) (preimage_mono ih)

private lemma preimage_cantorMapZero_eq_homothety {a : ℝ} (ha : a ≠ 0) (S : Set ℝ) :
    cantorMapZero a ⁻¹' S = AffineMap.homothety (0 : ℝ) a '' S := by
  ext x
  simp only [mem_preimage, cantorMapZero_apply, mem_image, AffineMap.homothety_apply,
    vsub_eq_sub, vadd_eq_add, sub_zero, smul_eq_mul, add_zero]
  exact ⟨fun hx ↦ ⟨x / a, hx, mul_div_cancel₀ x ha⟩,
    by rintro ⟨y, hy, rfl⟩; rwa [mul_div_cancel_left₀ y ha]⟩

private lemma preimage_cantorMapOne_eq_homothety {b : ℝ} (hb : 1 - b ≠ 0) (S : Set ℝ) :
    cantorMapOne b ⁻¹' S = AffineMap.homothety (1 : ℝ) (1 - b) '' S := by
  ext x
  simp only [mem_preimage, cantorMapOne_apply, mem_image, AffineMap.homothety_apply,
    vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  constructor
  · intro hx; refine ⟨(x - b) / (1 - b), hx, ?_⟩; field_simp [hb]; ring
  · rintro ⟨y, hy, rfl⟩
    have hid : ((1 - b) * (y - 1) + 1 - b) / (1 - b) = y := by field_simp [hb]; ring
    rwa [hid]

private lemma volume_preimage_cantorMapZero {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    volume (cantorMapZero a ⁻¹' S) = ENNReal.ofReal a * volume S := by
  rw [preimage_cantorMapZero_eq_homothety ha.ne' S, Measure.addHaar_image_homothety,
    Module.finrank_self, pow_one, abs_of_pos ha]

private lemma volume_preimage_cantorMapOne {b : ℝ} (hb : b < 1) (S : Set ℝ) :
    volume (cantorMapOne b ⁻¹' S) = ENNReal.ofReal (1 - b) * volume S := by
  have hb0 : 0 < 1 - b := sub_pos.mpr hb
  rw [preimage_cantorMapOne_eq_homothety hb0.ne' S, Measure.addHaar_image_homothety,
    Module.finrank_self, pow_one, abs_of_pos hb0]

private lemma openPlateauSet_cantorLinear_subset_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (n : ℕ) :
    openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n ⊆ Ioo 0 1 := by
  induction n with
  | zero => intro _ hx; exact ⟨lt_trans ha hx.1, lt_trans hx.2 hb⟩
  | succ m ih =>
    intro x hx
    rcases hx with hx0 | hx1
    · have hy := ih hx0
      rw [mem_Ioo, cantorMapZero_apply, lt_div_iff₀ ha, div_lt_iff₀ ha] at hy
      exact ⟨by linarith, by linarith⟩
    · have hb0 : 0 < 1 - b := sub_pos.mpr hb
      have hy := ih hx1
      rw [mem_Ioo, cantorMapOne_apply, lt_div_iff₀ hb0, div_lt_iff₀ hb0] at hy
      exact ⟨by linarith, by linarith⟩

private lemma preimage_cantorMapZero_openPlateauSet_subset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (n : ℕ) :
    cantorMapZero a ⁻¹' openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n ⊆ Ioo 0 a := by
  intro x hx
  have hy := openPlateauSet_cantorLinear_subset_Ioo ha hab hb n hx
  rw [mem_Ioo, cantorMapZero_apply, lt_div_iff₀ ha, div_lt_iff₀ ha] at hy
  exact ⟨by linarith, by linarith⟩

private lemma preimage_cantorMapOne_openPlateauSet_subset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (n : ℕ) :
    cantorMapOne b ⁻¹' openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n ⊆ Ioo b 1 := by
  intro x hx
  have hb0 : 0 < 1 - b := sub_pos.mpr hb
  have hy := openPlateauSet_cantorLinear_subset_Ioo ha hab hb n hx
  rw [mem_Ioo, cantorMapOne_apply, lt_div_iff₀ hb0, div_lt_iff₀ hb0] at hy
  exact ⟨by linarith, by linarith⟩

private lemma disjoint_preimage_openPlateauSet_cantorLinear {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (n : ℕ) :
    Disjoint (cantorMapZero a ⁻¹' openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n)
      (cantorMapOne b ⁻¹' openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n) := by
  refine Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
  linarith [(preimage_cantorMapZero_openPlateauSet_subset ha hab hb n hx0).2,
    (preimage_cantorMapOne_openPlateauSet_subset ha hab hb n hx1).1]

private lemma volume_openPlateauSet_cantorLinear {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (n : ℕ) :
    volume (openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n) =
      ENNReal.ofReal ((b - a) * (1 - (b - a)) ^ n) := by
  have hpair := isRfiPair_cantorLinear ha hab hb
  induction n with
  | zero => simp [openPlateauSet, Real.volume_Ioo]
  | succ m ih =>
    have hdisj := disjoint_preimage_openPlateauSet_cantorLinear ha hab hb m
    have hmeas : MeasurableSet
        (cantorMapOne b ⁻¹' openPlateauSet (cantorMapZero a) (cantorMapOne b) a b m) :=
      ((isOpen_openPlateauSet hpair.continuous_zero hpair.continuous_one a b m).preimage
        hpair.continuous_one).measurableSet
    rw [openPlateauSet, measure_union hdisj hmeas, volume_preimage_cantorMapZero ha,
      volume_preimage_cantorMapOne hb, ih, ← add_mul,
      ← ENNReal.ofReal_add ha.le (sub_nonneg.mpr hb.le), ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring

private lemma volume_plateauSet_diff_openPlateauSet {a b : ℝ} (ha : 0 < a) (hb : b < 1) (n : ℕ) :
    volume (plateauSet (cantorMapZero a) (cantorMapOne b) a b n \
      openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n) = 0 := by
  induction n with
  | zero =>
    have hsub : plateauSet (cantorMapZero a) (cantorMapOne b) a b 0 \
        openPlateauSet (cantorMapZero a) (cantorMapOne b) a b 0 ⊆ ({a, b} : Set ℝ) := by
      intro x hx
      simp only [plateauSet_zero, openPlateauSet, Set.mem_sdiff, mem_Icc, mem_Ioo,
        not_and_or, not_lt] at hx
      rcases hx with ⟨⟨h1, h2⟩, hle | hge⟩
      · have hxa : x = a := le_antisymm hle h1; subst hxa; exact mem_insert x {b}
      · have hxb : x = b := le_antisymm h2 hge; subst hxb
        exact mem_insert_of_mem a (mem_singleton x)
    exact measure_mono_null hsub (Set.Countable.measure_zero (Set.toFinite _).countable _)
  | succ m ih =>
    have hsub : plateauSet (cantorMapZero a) (cantorMapOne b) a b (m + 1) \
        openPlateauSet (cantorMapZero a) (cantorMapOne b) a b (m + 1) ⊆
        (cantorMapZero a ⁻¹' (plateauSet (cantorMapZero a) (cantorMapOne b) a b m \
          openPlateauSet (cantorMapZero a) (cantorMapOne b) a b m)) ∪
        (cantorMapOne b ⁻¹' (plateauSet (cantorMapZero a) (cantorMapOne b) a b m \
          openPlateauSet (cantorMapZero a) (cantorMapOne b) a b m)) := by
      intro x hx
      simp only [plateauSet_succ, openPlateauSet, Set.mem_sdiff, mem_union, mem_preimage,
        not_or] at hx ⊢
      rcases hx with ⟨h0 | h1, hn0, hn1⟩
      · exact Or.inl ⟨h0, hn0⟩
      · exact Or.inr ⟨h1, hn1⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, volume_preimage_cantorMapZero ha, volume_preimage_cantorMapOne hb,
      ih, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩

/-- The Lebesgue measure of the $n$-th constancy set $C_n$ for the linear maps (Equation (6)) is
$\mathrm{Leb}(C_n) = (b - a)(1 - (b - a))^n$. -/
theorem volume_plateauSet_cantorLinear {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (n : ℕ) :
    volume (plateauSet (cantorMapZero a) (cantorMapOne b) a b n) =
      ENNReal.ofReal ((b - a) * (1 - (b - a)) ^ n) := by
  let U := openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n
  let C := plateauSet (cantorMapZero a) (cantorMapOne b) a b n
  have hdiff : volume (C \ U) = 0 := volume_plateauSet_diff_openPlateauSet ha hb n
  have hle1 : volume U ≤ volume C := measure_mono (openPlateauSet_subset_plateauSet _ _ a b n)
  have hle2 : volume C ≤ volume U := by
    have hsub : C ⊆ U ∪ (C \ U) := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr ⟨hx, hxU⟩
    calc volume C ≤ volume (U ∪ (C \ U)) := measure_mono hsub
      _ ≤ volume U + volume (C \ U) := measure_union_le _ _
      _ = volume U := by rw [hdiff, add_zero]
  rw [le_antisymm hle2 hle1, volume_openPlateauSet_cantorLinear ha hab hb n]

private lemma disjoint_openPlateauSet_add {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∀ m k : ℕ, Disjoint (openPlateauSet (cantorMapZero a) (cantorMapOne b) a b m)
      (openPlateauSet (cantorMapZero a) (cantorMapOne b) a b (m + k + 1)) := by
  intro m
  induction m with
  | zero =>
    intro k; rw [zero_add]
    refine Set.disjoint_left.mpr fun x hx0 hxk ↦ ?_
    rcases hxk with h0 | h1
    · linarith [hx0.1, (preimage_cantorMapZero_openPlateauSet_subset ha hab hb k h0).2]
    · linarith [hx0.2, (preimage_cantorMapOne_openPlateauSet_subset ha hab hb k h1).1]
  | succ d ih =>
    intro k
    have heq : d + 1 + k + 1 = (d + k + 1) + 1 := by omega
    rw [heq]; simp only [openPlateauSet]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact (ih k).preimage _
    · refine Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
      linarith [(preimage_cantorMapZero_openPlateauSet_subset ha hab hb d hx0).2,
        (preimage_cantorMapOne_openPlateauSet_subset ha hab hb (d + k + 1) hx1).1]
    · refine Set.disjoint_left.mpr fun x hx1 hx0 ↦ ?_
      linarith [(preimage_cantorMapOne_openPlateauSet_subset ha hab hb d hx1).1,
        (preimage_cantorMapZero_openPlateauSet_subset ha hab hb (d + k + 1) hx0).2]
    · exact (ih k).preimage _

private lemma pairwise_disjoint_openPlateauSet {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Pairwise fun m n ↦ Disjoint (openPlateauSet (cantorMapZero a) (cantorMapOne b) a b m)
      (openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n) := by
  intro m n hmn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt; exact disjoint_openPlateauSet_add ha hab hb m k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    exact (disjoint_openPlateauSet_add ha hab hb n k).symm

private lemma volume_iUnion_openPlateauSet_cantorLinear {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) :
    volume (⋃ n : ℕ, openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n) = 1 := by
  have hpair := isRfiPair_cantorLinear ha hab.le hb
  rw [measure_iUnion (pairwise_disjoint_openPlateauSet ha hab.le hb) (fun n ↦
    (isOpen_openPlateauSet hpair.continuous_zero hpair.continuous_one a b n).measurableSet)]
  simp_rw [volume_openPlateauSet_cantorLinear ha hab.le hb]
  let r : ℝ := 1 - (b - a)
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by linarith) (pow_nonneg hr0 n))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (b - a)),
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r = b - a := by ring
  rw [h1r, mul_inv_cancel₀ (by linarith : b - a ≠ 0), ENNReal.ofReal_one]

/-- When $0 < a < b < 1$, the union $\bigcup_{n=0}^\infty C_n$ of the constancy intervals has
Lebesgue measure $1$. -/
theorem volume_iUnion_plateauSet_cantorLinear {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    volume (⋃ n : ℕ, plateauSet (cantorMapZero a) (cantorMapOne b) a b n) = 1 := by
  have hpair := isRfiPair_cantorLinear ha hab.le hb
  have hsub1 : (⋃ n : ℕ, openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n) ⊆
      ⋃ n : ℕ, plateauSet (cantorMapZero a) (cantorMapOne b) a b n :=
    iUnion_mono fun n ↦ openPlateauSet_subset_plateauSet _ _ a b n
  have hsub2 : (⋃ n : ℕ, plateauSet (cantorMapZero a) (cantorMapOne b) a b n) ⊆ Icc (0 : ℝ) 1 := by
    refine iUnion_subset fun n x hx ↦ ?_
    rw [plateauSet_eq_iUnion_plateauBranch, mem_iUnion] at hx
    obtain ⟨α, hα⟩ := hx
    exact (hpair.plateauBranch_subset_and_const (p := 1 / 2) (by norm_num) (by norm_num)
      (cantorLinear_params ha hab.le hb) n α).1 hα
  refine le_antisymm ?_ ?_
  · calc volume (⋃ n : ℕ, plateauSet (cantorMapZero a) (cantorMapOne b) a b n)
        ≤ volume (Icc (0 : ℝ) 1) := measure_mono hsub2
      _ = 1 := by simp [Real.volume_Icc]
  · rw [← volume_iUnion_openPlateauSet_cantorLinear ha hab hb]; exact measure_mono hsub1

private lemma escapeProb_eventuallyEq_on_openPlateauSet {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∀ x ∈ openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n,
      escapeProb (cantorMapZero a) (cantorMapOne b) p =ᶠ[𝓝 x]
        fun _ ↦ escapeProb (cantorMapZero a) (cantorMapOne b) p x := by
  have hpair := isRfiPair_cantorLinear ha hab hb
  have hpar := cantorLinear_params ha hab hb
  induction n with
  | zero =>
    intro x hx
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hpair.escapeProb_eq_on_Icc hp0 hp1 hpar (Ioo_subset_Icc_self hy),
      hpair.escapeProb_eq_on_Icc hp0 hp1 hpar (Ioo_subset_Icc_self hx)]
  | succ m ih =>
    intro x hx
    rcases hx with hx0 | hx1
    · have h0 := preimage_cantorMapZero_openPlateauSet_subset ha hab hb m hx0
      filter_upwards [Filter.Eventually.and (isOpen_Ioo.mem_nhds h0)
        (hpair.continuous_zero.continuousAt.preimage_mem_nhds
          (ih (cantorMapZero a x) hx0))] with y hy
      rw [hpair.escapeProb_eq_mul_of_map_zero hp0.le hp1.le hpar (Ioo_subset_Icc_self hy.1) rfl,
        hpair.escapeProb_eq_mul_of_map_zero hp0.le hp1.le hpar (Ioo_subset_Icc_self h0) rfl, hy.2]
    · have h1 := preimage_cantorMapOne_openPlateauSet_subset ha hab hb m hx1
      filter_upwards [Filter.Eventually.and (isOpen_Ioo.mem_nhds h1)
        (hpair.continuous_one.continuousAt.preimage_mem_nhds
          (ih (cantorMapOne b x) hx1))] with y hy
      rw [hpair.escapeProb_eq_add_mul_of_map_one hp0 hp1 hpar (Ioo_subset_Icc_self hy.1) rfl,
        hpair.escapeProb_eq_add_mul_of_map_one hp0 hp1 hpar (Ioo_subset_Icc_self h1) rfl, hy.2]

/-- When $0 < a < b < 1$ and $0 < p < 1$, the escape probability $F_p$ has derivative $0$ almost
everywhere on $\mathbb{R}$. -/
theorem ae_hasDerivAt_escapeProb_cantorLinear {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ x, HasDerivAt (escapeProb (cantorMapZero a) (cantorMapOne b) p) 0 x := by
  have hpair := isRfiPair_cantorLinear ha hab.le hb
  let U := ⋃ n : ℕ, openPlateauSet (cantorMapZero a) (cantorMapOne b) a b n
  let W := (Iio (0 : ℝ) ∪ Ioi (1 : ℝ)) ∪ U
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun n ↦
      (isOpen_openPlateauSet hpair.continuous_zero hpair.continuous_one a b n).measurableSet
  have hU_sub : U ⊆ Icc (0 : ℝ) 1 :=
    iUnion_subset fun n ↦
      (openPlateauSet_cantorLinear_subset_Ioo ha hab.le hb n).trans Ioo_subset_Icc_self
  have hWc_sub : Wᶜ ⊆ Icc (0 : ℝ) 1 \ U := by
    intro x hx
    simp only [W, mem_compl_iff, mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at hx
    exact ⟨⟨hx.1.1, hx.1.2⟩, hx.2⟩
  have hWc_null : volume Wᶜ = 0 := by
    refine measure_mono_null hWc_sub ?_
    rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet
      (by rw [volume_iUnion_openPlateauSet_cantorLinear ha hab hb]; exact ENNReal.one_ne_top),
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      volume_iUnion_openPlateauSet_cantorLinear ha hab hb, tsub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hWc_null] with x hxW
  rw [Set.notMem_compl_iff] at hxW
  refine (hasDerivAt_const x
    (escapeProb (cantorMapZero a) (cantorMapOne b) p x)).congr_of_eventuallyEq ?_
  rcases hxW with (hx0 | hx1) | hxU
  · filter_upwards [isOpen_Iio.mem_nhds hx0] with y hy
    rw [hpair.escapeProb_of_nonpos p (le_of_lt hy), hpair.escapeProb_of_nonpos p (le_of_lt hx0)]
  · filter_upwards [isOpen_Ioi.mem_nhds hx1] with y hy
    rw [hpair.escapeProb_of_one_le hp0 hp1 (le_of_lt hy),
      hpair.escapeProb_of_one_le hp0 hp1 (le_of_lt hx1)]
  · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
    exact escapeProb_eventuallyEq_on_openPlateauSet ha hab.le hb hp0 hp1 n x hxn

/-! ### Chalice's characterization and the classical Cantor function (Theorem 3.1) -/

private def consBool (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => s n

private noncomputable def cantorTernaryCode (s : ℕ → Bool) : ℝ :=
  (cantorSetEquivNatToBool.symm s : ℝ)

private noncomputable def cantorDyadicCode (s : ℕ → Bool) : ℝ :=
  Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0

private lemma cantorTernaryCode_false : cantorTernaryCode (fun _ ↦ false) = 0 :=
  Real.ofDigits_const_zero

private lemma cantorDyadicCode_false : cantorDyadicCode (fun _ ↦ false) = 0 :=
  Real.ofDigits_const_zero

private lemma cantorTernaryCode_cons_false (s : ℕ → Bool) :
    cantorTernaryCode (consBool false s) = cantorTernaryCode s / 3 := by
  dsimp only [cantorTernaryCode, cantorSetEquivNatToBool, Equiv.coe_fn_symm_mk]
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]; simp [Real.ofDigitsTerm, consBool]; ring

private lemma cantorDyadicCode_cons_false (s : ℕ → Bool) :
    cantorDyadicCode (consBool false s) = cantorDyadicCode s / 2 := by
  dsimp only [cantorDyadicCode]
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]; simp [Real.ofDigitsTerm, consBool]; ring

private lemma cantorTernaryCode_cons_true (s : ℕ → Bool) :
    cantorTernaryCode (consBool true s) = (2 + cantorTernaryCode s) / 3 := by
  dsimp only [cantorTernaryCode, cantorSetEquivNatToBool, Equiv.coe_fn_symm_mk]
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]; simp [Real.ofDigitsTerm, consBool]; ring

private lemma cantorDyadicCode_cons_true (s : ℕ → Bool) :
    cantorDyadicCode (consBool true s) = (1 + cantorDyadicCode s) / 2 := by
  dsimp only [cantorDyadicCode]
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]; simp [Real.ofDigitsTerm, consBool]; ring

private noncomputable def halfShiftOrderIso (c : ℝ) : ℝ ≃o ℝ where
  toFun y := c + y / 2
  invFun y := 2 * (y - c)
  left_inv y := by ring
  right_inv y := by ring
  map_rel_iff' := by
    change ∀ a b : ℝ, c + a / 2 ≤ c + b / 2 ↔ a ≤ b
    intro a b; constructor <;> intro h <;> linarith

@[simp]
private lemma halfShiftOrderIso_apply (c y : ℝ) : halfShiftOrderIso c y = c + y / 2 := rfl

private lemma cantorFunction_div_three {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    TauCeti.cantorFunction (x / 3) = TauCeti.cantorFunction x / 2 := by
  have hset : cantorDyadicCode '' {t : ℕ → Bool | cantorTernaryCode t ≤ x / 3} =
      (halfShiftOrderIso 0) '' (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x}) := by
    ext y
    simp only [mem_image, mem_ofPred_eq, halfShiftOrderIso_apply, zero_add]
    constructor
    · rintro ⟨t, ht, rfl⟩
      cases ht0 : t 0
      · have hteq : t = consBool false (fun i ↦ t (i + 1)) := by
          funext i; cases i <;> simp [consBool, ht0]
        have ht' : cantorTernaryCode (consBool false (fun i ↦ t (i + 1))) ≤ x / 3 := hteq ▸ ht
        refine ⟨cantorDyadicCode (fun i ↦ t (i + 1)), ⟨fun i ↦ t (i + 1), ?_, rfl⟩, ?_⟩
        · rw [cantorTernaryCode_cons_false] at ht'; linarith
        · rw [congrArg cantorDyadicCode hteq, cantorDyadicCode_cons_false]
      · exfalso
        have hge : 2 / 3 ≤ cantorTernaryCode t := by
          have h0 := Real.sum_ofDigitsTerm_le_ofDigits (fun i ↦ cond (t i) (2 : Fin 3) 0) 1
          simp only [Finset.sum_range_one, Real.ofDigitsTerm, ht0, Bool.cond_true, Fin.val_two,
            Nat.cast_ofNat, zero_add, pow_one] at h0
          change (2 : ℝ) * 3⁻¹ ≤ Real.ofDigits (fun i ↦ cond (t i) (2 : Fin 3) 0) at h0
          change 2 / 3 ≤ Real.ofDigits (fun i ↦ cond (t i) (2 : Fin 3) 0); linarith
        linarith
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨consBool false s, ?_, cantorDyadicCode_cons_false s⟩
      rw [cantorTernaryCode_cons_false]; have hs' : cantorTernaryCode s ≤ x := hs; linarith
  have hne : (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x}).Nonempty :=
    ⟨0, fun _ ↦ false, by simp [cantorTernaryCode_false, hx0], cantorDyadicCode_false⟩
  have hbdd : BddAbove (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x}) :=
    ⟨1, forall_mem_image.2 fun _ _ ↦ Real.ofDigits_le_one _⟩
  rw [TauCeti.cantorFunction_eq_sSup, TauCeti.cantorFunction_eq_sSup]
  change sSup (cantorDyadicCode '' {t : ℕ → Bool | cantorTernaryCode t ≤ x / 3}) =
    sSup (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x}) / 2
  rw [hset, ← (halfShiftOrderIso 0).map_csSup' hne hbdd]; simp

private lemma cantorFunction_two_add_div_three {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    TauCeti.cantorFunction ((2 + x) / 3) = (1 + TauCeti.cantorFunction x) / 2 := by
  let A := cantorDyadicCode '' {t : ℕ → Bool | cantorTernaryCode t ≤ (2 + x) / 3}
  let B := (halfShiftOrderIso (1 / 2)) ''
    (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x})
  have hne : (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x}).Nonempty :=
    ⟨0, fun _ ↦ false, by simp [cantorTernaryCode_false, hx0], cantorDyadicCode_false⟩
  have hbdd : BddAbove (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x}) :=
    ⟨1, forall_mem_image.2 fun _ _ ↦ Real.ofDigits_le_one _⟩
  have hB_bdd : BddAbove B := ⟨1, by
    rintro _ ⟨_, ⟨s, _, rfl⟩, rfl⟩
    have hs1 : cantorDyadicCode s ≤ 1 := Real.ofDigits_le_one _
    simp only [halfShiftOrderIso_apply]; linarith⟩
  have hBA : B ⊆ A := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨consBool true s, ?_, ?_⟩
    · change cantorTernaryCode (consBool true s) ≤ (2 + x) / 3
      rw [cantorTernaryCode_cons_true]; have hs' : cantorTernaryCode s ≤ x := hs; linarith
    · simp only [halfShiftOrderIso_apply, cantorDyadicCode_cons_true]; ring
  have hhalf_B : (1 / 2 : ℝ) ∈ B :=
    ⟨0, ⟨fun _ ↦ false, by simp [cantorTernaryCode_false, hx0], cantorDyadicCode_false⟩, by simp⟩
  have hle1 : sSup A ≤ sSup B := by
    refine csSup_le ⟨1 / 2, hBA hhalf_B⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    cases ht0 : t 0
    · have hle_half : cantorDyadicCode t ≤ 1 / 2 := by
        have h := Real.ofDigits_le_sum_ofDigitsTerm_add (fun i ↦ cond (t i) (1 : Fin 2) 0) 1
        simp only [Finset.sum_range_one, Real.ofDigitsTerm, ht0, Bool.cond_false, Fin.val_zero,
          CharP.cast_eq_zero, zero_mul, zero_add, pow_one] at h
        change Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) ≤ 2⁻¹ at h
        change Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) ≤ 1 / 2; linarith
      exact le_trans hle_half (le_csSup hB_bdd hhalf_B)
    · have hteq : t = consBool true (fun i ↦ t (i + 1)) := by
        funext i; cases i <;> simp [consBool, ht0]
      have ht' : cantorTernaryCode (consBool true (fun i ↦ t (i + 1))) ≤ (2 + x) / 3 := hteq ▸ ht
      have hd' : cantorDyadicCode t = cantorDyadicCode (consBool true (fun i ↦ t (i + 1))) :=
        congrArg cantorDyadicCode hteq
      have hs : cantorTernaryCode (fun i ↦ t (i + 1)) ≤ x := by
        rw [cantorTernaryCode_cons_true] at ht'; linarith
      refine le_csSup hB_bdd ⟨cantorDyadicCode (fun i ↦ t (i + 1)),
        ⟨fun i ↦ t (i + 1), hs, rfl⟩, ?_⟩
      simp only [halfShiftOrderIso_apply, hd', cantorDyadicCode_cons_true]; ring
  have hle2 : sSup B ≤ sSup A :=
    csSup_le_csSup ⟨1, forall_mem_image.2 fun _ _ ↦ Real.ofDigits_le_one _⟩ ⟨1 / 2, hhalf_B⟩ hBA
  rw [TauCeti.cantorFunction_eq_sSup, TauCeti.cantorFunction_eq_sSup]
  change sSup A = (1 + sSup (cantorDyadicCode '' {s : ℕ → Bool | cantorTernaryCode s ≤ x})) / 2
  rw [le_antisymm hle1 hle2, ← (halfShiftOrderIso (1 / 2)).map_csSup' hne hbdd]
  simp only [halfShiftOrderIso_apply]; ring

private lemma cantorFunction_eq_half_on_middle {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    TauCeti.cantorFunction x = 1 / 2 := by
  have h13 : TauCeti.cantorFunction (1 / 3) = 1 / 2 := by
    have h := cantorFunction_div_three (x := 1) zero_le_one (le_refl 1)
    rwa [TauCeti.cantorFunction_one] at h
  have h23 : TauCeti.cantorFunction (2 / 3) = 1 / 2 := by
    have h := cantorFunction_two_add_div_three (x := 0) (le_refl 0) zero_le_one
    have heq : (2 + (0 : ℝ)) / 3 = 2 / 3 := by ring
    rw [heq, TauCeti.cantorFunction_zero] at h; linarith
  exact le_antisymm (h23 ▸ TauCeti.monotone_cantorFunction hx2)
    (h13 ▸ TauCeti.monotone_cantorFunction hx1)

private lemma chalice_uniqueness_core {F G : ℝ → ℝ}
    (hFbnd : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Icc (0 : ℝ) 1)
    (hGbnd : ∀ x ∈ Icc (0 : ℝ) 1, G x ∈ Icc (0 : ℝ) 1)
    (hF0 : ∀ x ∈ Icc (0 : ℝ) 1, F (x / 3) = F x / 2)
    (hG0 : ∀ x ∈ Icc (0 : ℝ) 1, G (x / 3) = G x / 2)
    (hF1 : ∀ x ∈ Icc (0 : ℝ) 1, F ((2 + x) / 3) = (1 + F x) / 2)
    (hG1 : ∀ x ∈ Icc (0 : ℝ) 1, G ((2 + x) / 3) = (1 + G x) / 2)
    (hmid : ∀ x ∈ Icc (1 / 3 : ℝ) (2 / 3), F x = G x) :
    ∀ x ∈ Icc (0 : ℝ) 1, F x = G x := by
  have hstep : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1, |F y - G y| ≤ (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      intro y hy; simp only [pow_zero]
      have hFy := hFbnd y hy; have hGy := hGbnd y hy
      rw [abs_le]; constructor <;> linarith [hFy.1, hFy.2, hGy.1, hGy.2]
    | succ m ih =>
      intro y hy
      by_cases hy1 : y ≤ 1 / 3
      · have hz : 3 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
        have hy_eq : y = (3 * y) / 3 := by ring
        have hFy : F y = F (3 * y) / 2 := by conv_lhs => rw [hy_eq]; exact hF0 _ hz
        have hGy : G y = G (3 * y) / 2 := by conv_lhs => rw [hy_eq]; exact hG0 _ hz
        have hdiff : F y - G y = (1 / 2) * (F (3 * y) - G (3 * y)) := by rw [hFy, hGy]; ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
        exact mul_le_mul_of_nonneg_left (ih (3 * y) hz) (by norm_num)
      · push Not at hy1
        by_cases hy2 : y ≤ 2 / 3
        · rw [hmid y ⟨hy1.le, hy2⟩, sub_self, abs_zero]; positivity
        · push Not at hy2
          have hz : 3 * y - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
          have hy_eq : y = (2 + (3 * y - 2)) / 3 := by ring
          have hFy : F y = (1 + F (3 * y - 2)) / 2 := by conv_lhs => rw [hy_eq]; exact hF1 _ hz
          have hGy : G y = (1 + G (3 * y - 2)) / 2 := by conv_lhs => rw [hy_eq]; exact hG1 _ hz
          have hdiff : F y - G y = (1 / 2) * (F (3 * y - 2) - G (3 * y - 2)) := by
            rw [hFy, hGy]; ring
          rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
          exact mul_le_mul_of_nonneg_left (ih (3 * y - 2) hz) (by norm_num)
  intro x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n ↦ hstep n x hx)) (abs_nonneg _)))

/-- Theorem 3.1 (`theorem:chalice`) of Mitrea–Sterk (Chalice's characterization): any non-decreasing
function $F : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ satisfying $F(x / 3) = F(x) / 2$ and
$F(1 - x) = 1 - F(x)$ for all $x \in [0, 1]$ agrees with the Cantor function on $[0, 1]$. -/
theorem chalice_characterization {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Icc 0 1))
    (hscale : ∀ x ∈ Icc (0 : ℝ) 1, F (x / 3) = F x / 2)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, F (1 - x) = 1 - F x) :
    ∀ x ∈ Icc (0 : ℝ) 1, F x = TauCeti.cantorFunction x := by
  have h0 : F 0 = 0 := by have h := hscale 0 ⟨le_refl 0, zero_le_one⟩; rw [zero_div] at h; linarith
  have h1 : F 1 = 1 := by
    have h := hsym 0 ⟨le_refl 0, zero_le_one⟩; rw [sub_zero, h0, sub_zero] at h; exact h
  have htwo : ∀ x ∈ Icc (0 : ℝ) 1, F ((2 + x) / 3) = (1 + F x) / 2 := by
    intro x hx
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1x3 : (1 - x) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h1x.1], by linarith [h1x.2]⟩
    have heq : (2 + x) / 3 = 1 - (1 - x) / 3 := by ring
    rw [heq, hsym _ h1x3, hscale _ h1x, hsym _ hx]; ring
  have h13 : F (1 / 3) = 1 / 2 := by have h := hscale 1 ⟨zero_le_one, le_refl 1⟩; rwa [h1] at h
  have h23 : F (2 / 3) = 1 / 2 := by
    have h := hsym (1 / 3) ⟨by norm_num, by norm_num⟩
    have heq : (1 : ℝ) - 1 / 3 = 2 / 3 := by ring
    rw [heq, h13] at h; linarith
  refine chalice_uniqueness_core
    (fun x hx ↦ ⟨h0 ▸ hmono ⟨le_refl 0, zero_le_one⟩ hx hx.1,
      h1 ▸ hmono hx ⟨zero_le_one, le_refl 1⟩ hx.2⟩)
    (fun x _ ↦ ⟨TauCeti.cantorFunction_nonneg x, TauCeti.cantorFunction_le_one x⟩)
    hscale (fun _ hx ↦ cantorFunction_div_three hx.1 hx.2)
    htwo (fun _ hx ↦ cantorFunction_two_add_div_three hx.1 hx.2) (fun x hx ↦ ?_)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle1 : F (1 / 3) ≤ F x := hmono ⟨by norm_num, by norm_num⟩ hx01 hx.1
  have hle2 : F x ≤ F (2 / 3) := hmono hx01 ⟨by norm_num, by norm_num⟩ hx.2
  rw [cantorFunction_eq_half_on_middle hx.1 hx.2]; linarith

/-- For $(a, b, p) = (1/3, 2/3, 1/2)$, the escape probability $F_{1/2}$ agrees with the classical
Cantor function on $[0, 1]$ (Section 3.1 of Mitrea–Sterk). -/
theorem escapeProb_one_third_two_thirds_half_eq_cantorFunction :
    ∀ x ∈ Icc (0 : ℝ) 1,
      escapeProb (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) x =
        TauCeti.cantorFunction x := by
  have hpair := isRfiPair_cantorLinear (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  have hsym : ∀ x : ℝ,
      1 - escapeProb (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) (1 - x) =
        escapeProb (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) x := by
    have heq := hpair.eq_escapeProb_of_fixedPt (p := 1 / 2) (by norm_num) (by norm_num)
      (G := fun x ↦ 1 - escapeProb (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) (1 - x))
      ⟨2, fun x ↦ by
        have h1 := escapeProb_nonneg (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) (1 - x)
        have h2 := escapeProb_le_one (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) (1 - x)
        rw [abs_le]; constructor <;> linarith⟩
      (fun x hx ↦ by
        rw [hpair.escapeProb_of_one_le (by norm_num) (by norm_num) (by linarith)]; ring)
      (fun x hx ↦ by rw [hpair.escapeProb_of_nonpos (1 / 2) (by linarith)]; ring)
      (fun x ↦ by
        rw [rfiBellmanFun_def, hpair.escapeProb_functional_eq (by norm_num) (by norm_num) (1 - x)]
        simp only [cantorMapZero_apply, cantorMapOne_apply]
        have ha : (1 - x) / (1 / 3) = 1 - (x - 2 / 3) / (1 - 2 / 3) := by ring
        have hb : (1 - x - 2 / 3) / (1 - 2 / 3) = 1 - x / (1 / 3) := by ring
        rw [ha, hb]; ring)
    exact fun x ↦ congrFun heq x
  refine chalice_characterization ((hpair.monotone_escapeProb (1 / 2)).monotoneOn _) (fun x hx ↦ ?_)
    (fun x _ ↦ by have hx := hsym x; linarith)
  have hy : x / 3 ∈ Icc (0 : ℝ) (1 / 3) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfy : cantorMapZero (1 / 3) (x / 3) = x := by simp only [cantorMapZero_apply]; ring
  rw [hpair.escapeProb_eq_mul_of_map_zero (by norm_num) (by norm_num)
    (cantorLinear_params (by norm_num) (by norm_num) (by norm_num)) hy hfy]; ring

/-- Global identification $F_{1/2}(x) = C(x)$ for all $x \in \mathbb{R}$ when
$(a, b) = (1/3, 2/3)$. -/
theorem escapeProb_one_third_two_thirds_half_eq_cantorFunction_real (x : ℝ) :
    escapeProb (cantorMapZero (1 / 3)) (cantorMapOne (2 / 3)) (1 / 2) x =
      TauCeti.cantorFunction x := by
  have hpair := isRfiPair_cantorLinear (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  by_cases hx0 : x ≤ 0
  · rw [hpair.escapeProb_of_nonpos (1 / 2) hx0, TauCeti.cantorFunction_of_nonpos hx0]
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · rw [hpair.escapeProb_of_one_le (by norm_num) (by norm_num) hx1,
        TauCeti.cantorFunction_of_one_le hx1]
    · push Not at hx1
      exact escapeProb_one_third_two_thirds_half_eq_cantorFunction x ⟨hx0.le, hx1.le⟩

end Papers.arxiv_2508_16327
