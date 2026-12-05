module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01276.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.Prelims

/-!
# Shattering Lower Bounds (`arXiv:2512.01276`)

This module formalizes the PAC sample complexity lower bounds for shattered sets used in
*"Samplability makes learning easier"* (`arXiv:2512.01276`):

- `ehkvDist` and `fact_shattering` (`Prelims.tex:82-87`,
  Ehrenfeucht–Haussler–Kearns–Valiant 1989): any concept class shattering `W` requires
  `Ω(|W| / ε)` samples to PAC-learn to error `ε`.
- `unif_shattering_lower_bound`: uniform-distribution `Ω(|W|)` sample lower bound over `Unif(W)`
  for error `ε ≤ 1/10`, used in the samplability hierarchy separation.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators NNReal ENNReal

/-! ### Fact `fact:shattering` (`Prelims.tex:82-87`, EHKV89) -/

/-- Exact mean of Hamming weight on `Fin u → Bool` under the uniform distribution. -/
private theorem sum_uniform_weight (u : ℕ) :
    ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal *
        ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) =
      (u : ℝ) / 2 := by
  have hcoord : ∀ i : Fin u,
      ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal *
        (if v i = true then (1 : ℝ) else 0) = 1 / 2 := by
    intro i
    have hmap := Cslib.Probability.PMF.sum_map_mul (PMF.uniformOfFintype (BitString u))
      (fun v : BitString u => v i) (fun b : Bool => if b = true then (1 : ℝ) else 0)
    rw [← hmap]
    have hpi : (PMF.uniformOfFintype (BitString u)).map (fun v => v i) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
      exact Cslib.Probability.PMF.pi_map_eval _ i
    rw [hpi, Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply]
  have hrewrite :
      ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal *
        ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) =
      ∑ i : Fin u, ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal *
        (if v i = true then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : v i = true <;> simp [h]
  rw [hrewrite]
  simp_rw [hcoord]
  simp [div_eq_mul_inv]

/-- Exact variance of Hamming weight on `Fin u → Bool` under the uniform distribution is `u / 4`. -/
private theorem var_uniform_weight (u : ℕ) :
    ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal *
        (((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) - (u : ℝ) / 2) ^ 2 =
      (u : ℝ) / 4 := by
  let Z (i : Fin u) (v : BitString u) : ℝ := if v i = true then 1 / 2 else -(1 / 2)
  have hdiff (v : BitString u) :
      ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) - (u : ℝ) / 2 =
        ∑ i : Fin u, Z i v := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hu : (u : ℝ) / 2 = ∑ _i : Fin u, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    rw [hu, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hvi : v i
    · simp [Z, hvi]
    · simp [Z, hvi]; norm_num
  have hcross : ∀ i j : Fin u,
      ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v) =
        if i = j then (1 / 4 : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hsq (v : BitString u) : Z i v * Z i v = (1 / 4 : ℝ) := by
        cases hvi : v i <;> (simp [Z, hvi]; norm_num)
      simp only [hsq, ↓reduceIte, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    · -- Flip coordinate `i` to negate `Z i v * Z j v` while preserving uniform mass.
      let flip : BitString u ≃ BitString u :=
        { toFun := fun v => Function.update v i (!v i)
          invFun := fun v => Function.update v i (!v i)
          left_inv := fun v => by
            funext k
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk]
          right_inv := fun v => by
            funext k
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk] }
      have hneg (v : BitString u) : Z i (flip v) * Z j (flip v) = -(Z i v * Z j v) := by
        have hi : Z i (flip v) = -Z i v := by
          dsimp only [Z, flip, Equiv.coe_fn_mk]
          simp only [Function.update_self]
          cases v i <;> norm_num
        have hj : Z j (flip v) = Z j v := by
          dsimp only [Z, flip, Equiv.coe_fn_mk]
          rw [Function.update_of_ne (Ne.symm hij)]
        rw [hi, hj, neg_mul]
      have hsymm :
          ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v) =
          ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) (flip v)).toReal *
            (Z i (flip v) * Z j (flip v)) :=
        (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      have heq_neg :
          ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v) =
          -(∑ v : BitString u,
            ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v)) := by
        conv_lhs => rw [hsymm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [PMF.uniformOfFintype_apply, hneg, mul_neg]
      rw [ite_eq_right hij]
      linarith
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  calc ∑ v : BitString u, ∑ i : Fin u, ∑ j : Fin u,
        ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v)
      = ∑ i : Fin u, ∑ v : BitString u, ∑ j : Fin u,
          ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v) := Finset.sum_comm
    _ = ∑ i : Fin u, ∑ j : Fin u, ∑ v : BitString u,
          ((PMF.uniformOfFintype (BitString u)) v).toReal * (Z i v * Z j v) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin u, ∑ j : Fin u, (if i = j then (1 / 4 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcross i j
    _ = (u : ℝ) / 4 := by simp [div_eq_mul_inv]

/-- For every `u ≥ 1`, a uniform `v : BitString u` has `4 * weight(v) > u` with probability
at least `1 / 2`. -/
private theorem uniform_weight_gt_quarter {u : ℕ} (hu : 1 ≤ u) :
    (1 / 2 : ℝ) ≤ ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
      {v | u < 4 * (Finset.univ.filter fun i : Fin u => v i = true).card}).toReal := by
  by_cases hu4 : u < 4
  · have hsub : {v : BitString u | v ≠ fun _ => false} ⊆
        {v : BitString u | u < 4 * (Finset.univ.filter fun i : Fin u => v i = true).card} := by
      intro v hv
      have hex : ∃ i : Fin u, v i = true := by
        by_contra hall
        push Not at hall
        exact hv (funext fun i => Bool.eq_false_iff.mpr (hall i))
      obtain ⟨i, hi⟩ := hex
      have hcard : 1 ≤ (Finset.univ.filter fun j : Fin u => v j = true).card :=
        Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      change u < 4 * _
      omega
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (PMF.uniformOfFintype (BitString u)) {v : BitString u | v = fun _ => false}
    have hzero : ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
        {v : BitString u | v = fun _ => false}).toReal = ((2 : ℝ) ^ u)⁻¹ := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hcard : Fintype.card (BitString u) = 2 ^ u := by simp [BitString]
      simp [PMF.uniformOfFintype_apply, hcard]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ u := by
      have : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos hu
      exact_mod_cast this
    have hinv : ((2 : ℝ) ^ u)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      exact hpow
    have hcompl_eq : {v : BitString u | v = fun _ => false}ᶜ =
        {v : BitString u | v ≠ fun _ => false} := rfl
    rw [hcompl_eq, hzero] at hcomp
    have hge : (1 / 2 : ℝ) ≤ ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
        {v : BitString u | v ≠ fun _ => false}).toReal := by linarith
    exact hge.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub)
  · push Not at hu4
    let X : BitString u → ℝ := fun v =>
      (u : ℝ) / 2 - ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ)
    have hmean : ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal * X v = 0 := by
      simp only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul, sum_uniform_weight]
      ring
    have hvar : ∑ v : BitString u,
        ((PMF.uniformOfFintype (BitString u)) v).toReal * (X v) ^ 2 = (u : ℝ) / 4 := by
      have hsq : ∀ v : BitString u, (X v) ^ 2 =
          (((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) - (u : ℝ) / 2) ^ 2 := by
        intro v; dsimp only [X]; ring
      simp_rw [hsq]
      exact var_uniform_weight u
    have hcant := cantelli_mul_le (PMF.uniformOfFintype (BitString u)) X
      (t := (u : ℝ) / 4) (by positivity)
    simp only [hmean, sub_zero] at hcant
    rw [hvar] at hcant
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hu4' : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu4
    have hprob_le : ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
        {v | (u : ℝ) / 4 ≤ X v}).toReal ≤ 1 / 2 := by
      have hdenom : (u : ℝ) / 2 ≤ (u : ℝ) / 4 + ((u : ℝ) / 4) ^ 2 := by nlinarith
      have hle : ((u : ℝ) / 2) * ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
          {v | (u : ℝ) / 4 ≤ X v}).toReal ≤ (u : ℝ) / 4 :=
        (mul_le_mul_of_nonneg_right hdenom ENNReal.toReal_nonneg).trans hcant
      nlinarith
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (PMF.uniformOfFintype (BitString u)) {v : BitString u | (u : ℝ) / 4 ≤ X v}
    have hsub : {v : BitString u | (u : ℝ) / 4 ≤ X v}ᶜ ⊆
        {v : BitString u | u < 4 * (Finset.univ.filter fun i : Fin u => v i = true).card} := by
      intro v hv
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, X] at hv
      change u < 4 * _
      have hreal : (u : ℝ) < 4 * ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) := by
        linarith
      exact_mod_cast hreal
    have hge : (1 / 2 : ℝ) ≤ ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
        {v : BitString u | (u : ℝ) / 4 ≤ X v}ᶜ).toReal := by linarith
    exact hge.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub)

/-- For `u ≥ 12`, a uniform `v : BitString u` has `6 * weight(v) > u` with probability `> 2 / 3`. -/
private theorem uniform_weight_gt_sixth {u : ℕ} (hu : 12 ≤ u) :
    (2 / 3 : ℝ) < ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
      {v | u < 6 * (Finset.univ.filter fun i : Fin u => v i = true).card}).toReal := by
  let X : BitString u → ℝ := fun v =>
    (u : ℝ) / 2 - ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ)
  have hmean : ∑ v : BitString u, ((PMF.uniformOfFintype (BitString u)) v).toReal * X v = 0 := by
    simp only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul, sum_uniform_weight]
    ring
  have hvar : ∑ v : BitString u,
      ((PMF.uniformOfFintype (BitString u)) v).toReal * (X v) ^ 2 = (u : ℝ) / 4 := by
    have hsq : ∀ v : BitString u, (X v) ^ 2 =
        (((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) - (u : ℝ) / 2) ^ 2 := by
      intro v; dsimp only [X]; ring
    simp_rw [hsq]
    exact var_uniform_weight u
  have hcant := cantelli_mul_le (PMF.uniformOfFintype (BitString u)) X
    (t := (u : ℝ) / 3) (by positivity)
  simp only [hmean, sub_zero] at hcant
  rw [hvar] at hcant
  have hu' : (12 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hprob_lt : ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
      {v | (u : ℝ) / 3 ≤ X v}).toReal < 1 / 3 := by
    have hdenom : 3 * ((u : ℝ) / 4) < (u : ℝ) / 4 + ((u : ℝ) / 3) ^ 2 := by nlinarith
    have hpos : 0 < (u : ℝ) / 4 + ((u : ℝ) / 3) ^ 2 := by positivity
    nlinarith [ENNReal.toReal_nonneg (a := (PMF.uniformOfFintype (BitString u)).toOuterMeasure
      {v | (u : ℝ) / 3 ≤ X v})]
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (PMF.uniformOfFintype (BitString u)) {v : BitString u | (u : ℝ) / 3 ≤ X v}
  have hsub : {v : BitString u | (u : ℝ) / 3 ≤ X v}ᶜ ⊆
      {v : BitString u | u < 6 * (Finset.univ.filter fun i : Fin u => v i = true).card} := by
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, X] at hv
    change u < 6 * _
    have hreal : (u : ℝ) < 6 * ((Finset.univ.filter fun i : Fin u => v i = true).card : ℝ) := by
      linarith
    exact_mod_cast hreal
  have hgt : (2 / 3 : ℝ) < ((PMF.uniformOfFintype (BitString u)).toOuterMeasure
      {v : BitString u | (u : ℝ) / 3 ≤ X v}ᶜ).toReal := by linarith
  exact hgt.trans_le (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub)

/-- The EHKV adversarial distribution (`Prelims.tex:82-87`): mass `1 - 8ε` on `w₀ ∈ W` and mass
`8ε / (|W| - 1)` on each remaining point of `W \ {w₀}`. -/
noncomputable def ehkvDist {n : ℕ} (W : Finset (BitString n)) (w₀ : BitString n)
    (hw₀ : w₀ ∈ W) (hW : 2 ≤ W.card) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    PMF (BitString n) :=
  PMF.ofFintype
    (fun x => if x = w₀ then ENNReal.ofReal (1 - 8 * ε)
      else if x ∈ W.erase w₀ then ENNReal.ofReal (8 * ε / ((W.erase w₀).card : ℝ))
      else 0)
    (by
      have hcard_pos : 0 < (W.erase w₀).card := by
        rw [Finset.card_erase_of_mem hw₀]; omega
      have hcard_ne : ((W.erase w₀).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      have hsplit :
          ∑ x : BitString n,
            (if x = w₀ then ENNReal.ofReal (1 - 8 * ε)
              else if x ∈ W.erase w₀ then ENNReal.ofReal (8 * ε / ((W.erase w₀).card : ℝ))
              else 0) =
          ENNReal.ofReal (1 - 8 * ε) +
            ∑ _x ∈ W.erase w₀, ENNReal.ofReal (8 * ε / ((W.erase w₀).card : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
        simp only [↓reduceIte]
        congr 1
        have hsub : W.erase w₀ ⊆ Finset.univ.erase w₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ w₀ := (Finset.mem_erase.mp hx).1
          simp [hne, hx]
        · intro x hx hnot
          have hne : x ≠ w₀ := (Finset.mem_erase.mp hx).1
          simp [hne, hnot]
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hcard_ne,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      simp)

/-- Key probabilistic averaging step for `fact_shattering` and `unif_shattering_lower_bound`:
given a subset `W' ⊆ {0, 1}^n` on which `f : (W' → Bool) → BooleanFunction n` realizes all
labelings and agrees outside `W'` on `D.support`, if `Pr_{xs ~ iid D m}[good xs] > p0` and
for every `xs` in `good` and fixed `h`, uniform random labels on `W' \ image xs` give error `> ε`
with probability `≥ q0`, then some `f b` has failure probability `> p0 * q0`. -/
private theorem exists_bad_concept_of_shattered_avg {n m : ℕ}
    (D : PMF (BitString n)) (W' : Finset (BitString n))
    (f : (W' → Bool) → BooleanFunction n)
    (hagree_in : ∀ b (w : W'), f b w.1 = b w)
    (hagree_out : ∀ b₁ b₂ x, x ∈ D.support → x ∉ W' → f b₁ x = f b₂ x)
    (A : RPACLearner n m) (ε p0 q0 : ℝ) (hq0 : 0 < q0)
    (good : Set (Fin m → BitString n))
    (hgood : p0 < ((Cslib.Probability.PMF.iid D m).toOuterMeasure good).toReal)
    (hstep : ∀ xs ∈ good, ∀ (h : BooleanFunction n),
      let U := W' \ (Finset.univ.image xs)
      q0 ≤ ((PMF.uniformOfFintype (U → Bool)).toOuterMeasure
        {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0}).toReal) :
    ∃ b : W' → Bool, p0 * q0 <
      (((labeledSampleDist D (f b) m).bind A).toOuterMeasure
        {h | ε < trueError D (f b) h}).toReal := by
  classical
  -- Show the average failure probability over uniform `b : W' → Bool` exceeds `p0 * q0`.
  suffices havg :
      p0 * q0 < ∑ b : W' → Bool,
        ((PMF.uniformOfFintype (W' → Bool)) b).toReal *
          (((labeledSampleDist D (f b) m).bind A).toOuterMeasure
            {h | ε < trueError D (f b) h}).toReal by
    by_contra hall
    push Not at hall
    have hle : ∑ b : W' → Bool,
        ((PMF.uniformOfFintype (W' → Bool)) b).toReal *
          (((labeledSampleDist D (f b) m).bind A).toOuterMeasure
            {h | ε < trueError D (f b) h}).toReal ≤ p0 * q0 :=
      Cslib.Probability.PMF.sum_mul_le _ _ _ hall
    linarith
  -- Rewrite each term as a sum over `xs : Fin m → BitString n` and `h : BooleanFunction n`.
  have hterm (b : W' → Bool) :
      (((labeledSampleDist D (f b) m).bind A).toOuterMeasure
          {h | ε < trueError D (f b) h}).toReal =
      ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
        ∑ h : BooleanFunction n, (A (fun i => (xs i, f b (xs i))) h).toReal *
          (if ε < trueError D (f b) h then (1 : ℝ) else 0) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, labeledSampleDist_eq_map,
      PMF.bind_map, Cslib.Probability.PMF.sum_bind_mul]
    rfl
  simp_rw [hterm]
  -- Swap `b` and `xs`.
  have hswap :
      ∑ b : W' → Bool, ((PMF.uniformOfFintype (W' → Bool)) b).toReal *
        ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
          ∑ h : BooleanFunction n, (A (fun i => (xs i, f b (xs i))) h).toReal *
            (if ε < trueError D (f b) h then (1 : ℝ) else 0) =
      ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
        ∑ b : W' → Bool, ((PMF.uniformOfFintype (W' → Bool)) b).toReal *
          ∑ h : BooleanFunction n, (A (fun i => (xs i, f b (xs i))) h).toReal *
            (if ε < trueError D (f b) h then (1 : ℝ) else 0) := by
    conv_lhs =>
      arg 2; ext b
      rw [Finset.mul_sum]
    conv_rhs =>
      arg 2; ext xs
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hswap]
  -- Bound the inner `b`-sum from below by `q0` whenever `xs ∈ good ∩ support`.
  have hinner : ∀ xs : Fin m → BitString n,
      xs ∈ good → xs ∈ (Cslib.Probability.PMF.iid D m).support →
      q0 ≤ ∑ b : W' → Bool, ((PMF.uniformOfFintype (W' → Bool)) b).toReal *
        ∑ h : BooleanFunction n, (A (fun i => (xs i, f b (xs i))) h).toReal *
          (if ε < trueError D (f b) h then (1 : ℝ) else 0) := by
    intro xs hxs hsupp
    let S : Finset (BitString n) := W' ∩ Finset.univ.image xs
    let U : Finset (BitString n) := W' \ Finset.univ.image xs
    -- Split `W' → Bool` into `(S → Bool) × (U → Bool)`.
    let splitEquiv : (W' → Bool) ≃ (S → Bool) × (U → Bool) :=
      { toFun := fun b =>
          (fun w => b ⟨w.1, (Finset.mem_inter.mp w.2).1⟩,
           fun w => b ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩)
        invFun := fun p w =>
          if h : w.1 ∈ Finset.univ.image xs then
            p.1 ⟨w.1, Finset.mem_inter.mpr ⟨w.2, h⟩⟩
          else
            p.2 ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, h⟩⟩
        left_inv := fun b => by
          funext w
          by_cases h : w.1 ∈ Finset.univ.image xs <;> simp [h]
        right_inv := fun p => by
          ext w
          · have hw : w.1 ∈ Finset.univ.image xs := (Finset.mem_inter.mp w.2).2
            simp [hw]
          · have hw : w.1 ∉ Finset.univ.image xs := (Finset.mem_sdiff.mp w.2).2
            simp [hw] }
    have hcard_eq : Fintype.card (W' → Bool) =
        Fintype.card (S → Bool) * Fintype.card (U → Bool) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr splitEquiv
    -- For fixed `bs : S → Bool`, the labeled sample is independent of `bu : U → Bool`.
    let b0 (bs : S → Bool) : W' → Bool := splitEquiv.symm (bs, fun _ => false)
    have hsample_eq (bs : S → Bool) (bu : U → Bool) :
        (fun i : Fin m => (xs i, f (splitEquiv.symm (bs, bu)) (xs i))) =
        (fun i : Fin m => (xs i, f (b0 bs) (xs i))) := by
      funext i
      congr 1
      by_cases hxW : xs i ∈ W'
      · rw [hagree_in _ ⟨xs i, hxW⟩, hagree_in _ ⟨xs i, hxW⟩]
        simp [b0, splitEquiv]
      · exact hagree_out _ _ (xs i)
          ((Cslib.Probability.PMF.mem_support_iid_iff D xs).mp hsupp i) hxW
    -- Lower bound `trueError` by the error on `U`.
    have herr_ge (bs : S → Bool) (bu : U → Bool) (h : BooleanFunction n) :
        (∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0) ≤
          trueError D (f (splitEquiv.symm (bs, bu))) h := by
      have hUsum : (∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0) =
          ∑ x ∈ U, if f (splitEquiv.symm (bs, bu)) x ≠ h x then (D x).toReal else 0 := by
        rw [← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hwW : w.1 ∈ W' := (Finset.mem_sdiff.mp w.2).1
        have hwnot : w.1 ∉ Finset.univ.image xs := (Finset.mem_sdiff.mp w.2).2
        have hval : f (splitEquiv.symm (bs, bu)) w.1 = bu w := by
          rw [hagree_in _ ⟨w.1, hwW⟩]
          dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
          rw [dite_eq_right hwnot]
        rw [hval]
      rw [hUsum, trueError_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun _ _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [← Fintype.sum_equiv splitEquiv.symm
      (fun p => ((PMF.uniformOfFintype (W' → Bool)) (splitEquiv.symm p)).toReal *
        ∑ h : BooleanFunction n,
          (A (fun i => (xs i, f (splitEquiv.symm p) (xs i))) h).toReal *
          (if ε < trueError D (f (splitEquiv.symm p)) h then (1 : ℝ) else 0)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hunif_split (bs : S → Bool) (bu : U → Bool) :
        ((PMF.uniformOfFintype (W' → Bool)) (splitEquiv.symm (bs, bu))).toReal =
        ((PMF.uniformOfFintype (S → Bool)) bs).toReal *
          ((PMF.uniformOfFintype (U → Bool)) bu).toReal := by
      rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        hcard_eq, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
          (Or.inl (ENNReal.natCast_ne_top _)), ENNReal.toReal_mul]
    calc q0
        = ∑ bs : S → Bool, ((PMF.uniformOfFintype (S → Bool)) bs).toReal *
            ∑ h : BooleanFunction n, (A (fun i => (xs i, f (b0 bs) (xs i))) h).toReal * q0 := by
          simp only [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ ∑ bs : S → Bool, ((PMF.uniformOfFintype (S → Bool)) bs).toReal *
            ∑ h : BooleanFunction n, (A (fun i => (xs i, f (b0 bs) (xs i))) h).toReal *
              ∑ bu : U → Bool, ((PMF.uniformOfFintype (U → Bool)) bu).toReal *
                (if ε < trueError D (f (splitEquiv.symm (bs, bu))) h then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun bs _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
          have hq := hstep xs hxs h
          dsimp only at hq
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at hq
          refine hq.trans (Finset.sum_le_sum fun bu _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (lt_of_lt_of_le h1 (herr_ge bs bu h))).elim
          · exact zero_le_one
          · exact le_rfl
      _ = ∑ bs : S → Bool, ∑ bu : U → Bool,
            ((PMF.uniformOfFintype (W' → Bool)) (splitEquiv.symm (bs, bu))).toReal *
              ∑ h : BooleanFunction n,
                (A (fun i => (xs i, f (splitEquiv.symm (bs, bu)) (xs i))) h).toReal *
                (if ε < trueError D (f (splitEquiv.symm (bs, bu))) h then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun bs _ => ?_
          simp_rw [hunif_split, hsample_eq bs, mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun bu _ => ?_
          ring
  -- Average over `xs`.
  have hge_good :
      ((Cslib.Probability.PMF.iid D m).toOuterMeasure good).toReal * q0 ≤
      ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
        ∑ b : W' → Bool, ((PMF.uniformOfFintype (W' → Bool)) b).toReal *
          ∑ h : BooleanFunction n, (A (fun i => (xs i, f b (xs i))) h).toReal *
            (if ε < trueError D (f b) h then (1 : ℝ) else 0) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun xs _ => ?_
    by_cases hxs : xs ∈ good
    · rw [ite_eq_left hxs]
      by_cases hsupp : xs ∈ (Cslib.Probability.PMF.iid D m).support
      · exact mul_le_mul_of_nonneg_left (hinner xs hxs hsupp) ENNReal.toReal_nonneg
      · have hz : (Cslib.Probability.PMF.iid D m) xs = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp [hz]
    · rw [ite_eq_right hxs, zero_mul]
      refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)))
  exact (mul_lt_mul_of_pos_right hgood hq0).trans_le hge_good

/-- **Fact `fact:shattering`** (`Prelims.tex:82-87`, Ehrenfeucht–Haussler–Kearns–Valiant 1989):
if `C` shatters a finite set `W ⊆ {0, 1}^n` of size `d ≥ 2`, then for any `0 < ε ≤ 1/8` and
`m < (d - 1) / (64 ε)`, there exists a distribution `D` supported on `W` over which no `m`-sample
(possibly randomized) learner PAC-learns `C` to error `ε`. -/
theorem fact_shattering {n m : ℕ} {C : ConceptClass (BitString n) Bool}
    {W : Finset (BitString n)} (hshat : SetShatters C (W : Set (BitString n)))
    (hW : 2 ≤ W.card) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hm : (m : ℝ) < ((W.card - 1 : ℕ) : ℝ) / (64 * ε)) :
    ∃ D : PMF (BitString n), (∀ x ∈ D.support, x ∈ W) ∧
      ∀ A : RPACLearner n m, ¬ PACLearnsOver A C D ε := by
  classical
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  let W' : Finset (BitString n) := W.erase w₀
  have hd : W'.card = W.card - 1 := Finset.card_erase_of_mem hw₀
  have hd_pos : 1 ≤ W'.card := by omega
  let D : PMF (BitString n) := ehkvDist W w₀ hw₀ hW hε0 hε8
  have hD_supp : ∀ x ∈ D.support, x ∈ W := by
    intro x hx
    rw [PMF.mem_support_iff] at hx
    by_contra hxW
    have hne : x ≠ w₀ := fun h => hxW (h ▸ hw₀)
    exact hx (by simp [D, ehkvDist, hne, hxW])
  have hD_W' (w : BitString n) (hw : w ∈ W') :
      (D w).toReal = 8 * ε / (W'.card : ℝ) := by
    have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
    have hw' : w ∈ W.erase w₀ := hw
    simp only [D, ehkvDist, PMF.ofFintype_apply, hne, ↓reduceIte, hw']
    exact ENNReal.toReal_ofReal (by positivity)
  have hD_probW' : probOfSet D W' = 8 * ε := by
    rw [probOfSet_eq_sum]
    have hcongr : ∑ w ∈ W', (D w).toReal = ∑ _w ∈ W', (8 * ε / (W'.card : ℝ)) :=
      Finset.sum_congr rfl fun w hw => hD_W' w hw
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hne : (W'.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : W'.card ≠ 0)
    exact mul_div_cancel₀ _ hne
  refine ⟨D, hD_supp, fun A hPAC => ?_⟩
  -- For each labeling `b : W' → Bool`, choose `f b ∈ C` with `f b w₀ = false` and `f b = b` on
  -- `W'`.
  have hex : ∀ b : W' → Bool, ∃ g ∈ C, g w₀ = false ∧ ∀ w : W', g w.1 = b w := by
    intro b
    let lab : Set (BitString n) := {x | ∃ h : x ∈ W', b ⟨x, h⟩ = true}
    have hlab_sub : lab ⊆ (W : Set (BitString n)) := fun x ⟨hx, _⟩ =>
      Finset.mem_coe.mpr (Finset.erase_subset w₀ W hx)
    obtain ⟨g, hgC, hglab⟩ := hshat lab hlab_sub
    refine ⟨g, hgC, ?_, fun w => ?_⟩
    · cases hgw : g w₀ with
      | false => rfl
      | true =>
        have hmem : w₀ ∈ g ⁻¹' {true} ∩ (W : Set (BitString n)) := ⟨hgw, Finset.mem_coe.mpr hw₀⟩
        rw [hglab] at hmem
        exact ((Finset.mem_erase.mp hmem.1).1 rfl).elim
    · cases hbw : b w with
      | true =>
        have hmem : w.1 ∈ lab := ⟨w.2, hbw⟩
        rw [← hglab] at hmem
        exact hmem.1
      | false =>
        cases hgw : g w.1 with
        | false => rfl
        | true =>
          have hmem : w.1 ∈ g ⁻¹' {true} ∩ (W : Set (BitString n)) :=
            ⟨hgw, Finset.mem_coe.mpr (Finset.erase_subset w₀ W w.2)⟩
          rw [hglab] at hmem
          obtain ⟨_, hbt⟩ := hmem
          rw [hbw] at hbt
          exact (Bool.false_ne_true hbt).elim
  choose f hfC hfw₀ hfin using hex
  -- Define `good` as samples leaving at least `W'.card / 2` points of `W'` unseen.
  let good : Set (Fin m → BitString n) :=
    {xs | W'.card ≤ 2 * (W' \ Finset.univ.image xs).card}
  -- Show `Pr[xs ∈ good] > 3 / 4` via Markov on the number of hits in `W'`.
  have hgood : (3 / 4 : ℝ) < ((Cslib.Probability.PMF.iid D m).toOuterMeasure good).toReal := by
    have hexp_hits :
        ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
          ((Finset.univ.filter fun i : Fin m => xs i ∈ W').card : ℝ) = 8 * ε * (m : ℝ) := by
      have hrewrite :
          ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
            ((Finset.univ.filter fun i : Fin m => xs i ∈ W').card : ℝ) =
          ∑ i : Fin m, ∑ xs : Fin m → BitString n,
            ((Cslib.Probability.PMF.iid D m) xs).toReal * (if xs i ∈ W' then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xs _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hrewrite]
      have hcoord (i : Fin m) :
          ∑ xs : Fin m → BitString n, ((Cslib.Probability.PMF.iid D m) xs).toReal *
            (if xs i ∈ W' then (1 : ℝ) else 0) = 8 * ε := by
        rw [← Cslib.Probability.PMF.sum_map_mul (Cslib.Probability.PMF.iid D m)
          (fun xs => xs i) (fun x => if x ∈ W' then (1 : ℝ) else 0),
          Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.pi_map_eval]
        rw [← hD_probW', probOfSet_eq_sum]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ W')]
        · exact Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hx; simp [hx]
      simp_rw [hcoord]
      simp [mul_comm]
    have hmarkov :
        ((W'.card : ℝ) / 2) * ((Cslib.Probability.PMF.iid D m).toOuterMeasure goodᶜ).toReal ≤
        8 * ε * (m : ℝ) := by
      rw [← hexp_hits, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun xs _ => ?_
      split_ifs with hxs
      · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good, not_le] at hxs
        have hpart : (W' \ Finset.univ.image xs).card + (W' ∩ Finset.univ.image xs).card =
            W'.card := by
          have hdisj : Disjoint (W' \ Finset.univ.image xs) (W' ∩ Finset.univ.image xs) :=
            Finset.disjoint_left.mpr fun _ h1 h2 =>
              (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
        have hseen_le : (W' ∩ Finset.univ.image xs).card ≤
            (Finset.univ.filter fun i : Fin m => xs i ∈ W').card := by
          have hsub : W' ∩ Finset.univ.image xs ⊆
              (Finset.univ.filter fun i : Fin m => xs i ∈ W').image xs := by
            intro x hx
            obtain ⟨hxW, hximg⟩ := Finset.mem_inter.mp hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hximg
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxW⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hgt : (W'.card : ℝ) / 2 ≤
            ((Finset.univ.filter fun i : Fin m => xs i ∈ W').card : ℝ) := by
          have hnat : W'.card ≤ 2 * (Finset.univ.filter fun i : Fin m => xs i ∈ W').card := by
            omega
          have hreal : (W'.card : ℝ) ≤
              2 * ((Finset.univ.filter fun i : Fin m => xs i ∈ W').card : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hgt ENNReal.toReal_nonneg
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hm' : 8 * ε * (m : ℝ) < (W'.card : ℝ) / 8 := by
      rw [← hd] at hm
      have h64 : (0 : ℝ) < 64 * ε := by positivity
      have := (lt_div_iff₀ h64).mp hm
      linarith
    have hd_real : (0 : ℝ) < (W'.card : ℝ) := by exact_mod_cast hd_pos
    have hbad_lt : ((Cslib.Probability.PMF.iid D m).toOuterMeasure goodᶜ).toReal < 1 / 4 := by
      nlinarith
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.iid D m) good
    linarith
  have hstep : ∀ xs ∈ good, ∀ (h : BooleanFunction n),
      let U := W' \ Finset.univ.image xs
      (1 / 2 : ℝ) ≤ ((PMF.uniformOfFintype (U → Bool)).toOuterMeasure
        {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0}).toReal := by
    intro xs hxs h U
    have hUpos : 1 ≤ U.card := by
      change W'.card ≤ 2 * U.card at hxs
      omega
    -- Biject `U → Bool` with `BitString U.card` via `w ↦ (bu w != h w.1)`.
    let eqvU : U ≃ Fin U.card := U.equivFin
    let bij : (U → Bool) ≃ BitString U.card :=
      { toFun := fun bu i => bu (eqvU.symm i) != h (eqvU.symm i).1
        invFun := fun v w => v (eqvU w) != h w.1
        left_inv := fun bu => by
          funext w; simp only [Equiv.symm_apply_apply]; cases bu w <;> cases h w.1 <;> rfl
        right_inv := fun v => by
          funext i; simp only [Equiv.apply_symm_apply]
          cases v i <;> cases h (eqvU.symm i).1 <;> rfl }
    have hwt_eq (bu : U → Bool) :
        (∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0) =
        (8 * ε / (W'.card : ℝ)) *
          ((Finset.univ.filter fun i : Fin U.card => bij bu i = true).card : ℝ) := by
      have hcard_bij :
          (Finset.univ.filter fun w : U => bu w ≠ h w.1).card =
          (Finset.univ.filter fun i : Fin U.card => bij bu i = true).card := by
        refine Finset.card_bij (fun w _ => eqvU w) (fun w hw => ?_)
          (fun _ _ _ _ heq => eqvU.injective heq) (fun i hi => ⟨eqvU.symm i, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simp [bij, hw]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa [bij] using hi
      rw [← hcard_bij, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hwW' : w.1 ∈ W' := (Finset.mem_sdiff.mp w.2).1
      rw [hD_W' w.1 hwW']
      split_ifs <;> simp
    have hsub :
        {v : BitString U.card |
          U.card < 4 * (Finset.univ.filter fun i : Fin U.card => v i = true).card} ⊆
        bij '' {bu : U → Bool | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0} := by
      intro v hv
      refine ⟨bij.symm v, ?_, bij.apply_symm_apply v⟩
      change ε < _
      rw [hwt_eq, bij.apply_symm_apply]
      change U.card < 4 * _ at hv
      have hW_lt : W'.card < 8 * (Finset.univ.filter fun i : Fin U.card => v i = true).card := by
        change W'.card ≤ 2 * U.card at hxs
        omega
      have hW_real : (W'.card : ℝ) <
          8 * ((Finset.univ.filter fun i : Fin U.card => v i = true).card : ℝ) := by
        exact_mod_cast hW_lt
      have hd_rpos : (0 : ℝ) < (W'.card : ℝ) := by exact_mod_cast hd_pos
      rw [div_mul_eq_mul_div, lt_div_iff₀ hd_rpos]
      nlinarith
    have hmap_eq :
        ((PMF.uniformOfFintype (U → Bool)).toOuterMeasure
          {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0}).toReal =
        ((PMF.uniformOfFintype (BitString U.card)).toOuterMeasure
          (bij '' {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0})).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Fintype.sum_equiv bij _ _ fun bu => ?_
      have hcard_eq : Fintype.card (U → Bool) = Fintype.card (BitString U.card) :=
        Fintype.card_congr bij
      simp [PMF.uniformOfFintype_apply, hcard_eq]
    rw [hmap_eq]
    exact (uniform_weight_gt_quarter hUpos).trans
      (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub)
  obtain ⟨b, hb⟩ := exists_bad_concept_of_shattered_avg D W' f hfin
    (fun b₁ b₂ x hx hxW' => by
      have hxW : x ∈ W := hD_supp x hx
      have hxw₀ : x = w₀ := by
        by_contra hne
        exact hxW' (Finset.mem_erase.mpr ⟨hne, hxW⟩)
      rw [hxw₀, hfw₀, hfw₀])
    A ε (3 / 4) (1 / 2) (by norm_num) good hgood hstep
  have hpac_b := hPAC (f b) (hfC b)
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    ((labeledSampleDist D (f b) m).bind A) {h | trueError D (f b) h ≤ ε}
  have hcompl_eq : {h : BooleanFunction n | trueError D (f b) h ≤ ε}ᶜ =
      {h : BooleanFunction n | ε < trueError D (f b) h} := by
    ext h; simp
  rw [hcompl_eq] at hcomp
  linarith

/-- Uniform-distribution shattering lower bound (`SPAC-v-SPAC`): if `C` shatters `W` with
`|W| ≥ 16`, `ε ≤ 1 / 10`, and `4 * m ≤ |W|`, then no `m`-sample learner PAC-learns `C` to
error `ε` over `Unif(W)`. -/
theorem unif_shattering_lower_bound {n m : ℕ} {C : ConceptClass (BitString n) Bool}
    {W : Finset (BitString n)} (hshat : SetShatters C (W : Set (BitString n)))
    (hW : 16 ≤ W.card) {ε : ℝ} (hε10 : ε ≤ 1 / 10)
    (hm : 4 * m ≤ W.card) (A : RPACLearner n m) :
    ¬ PACLearnsOver A C (PMF.uniformOfFinset W (Finset.card_pos.mp (by omega))) ε := by
  classical
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  let D : PMF (BitString n) := PMF.uniformOfFinset W hWne
  have hD_W (w : BitString n) (hw : w ∈ W) : (D w).toReal = (W.card : ℝ)⁻¹ := by
    simp [D, PMF.uniformOfFinset_apply, hw]
  intro hPAC
  have hex : ∀ b : W → Bool, ∃ g ∈ C, ∀ w : W, g w.1 = b w := by
    intro b
    let lab : Set (BitString n) := {x | ∃ h : x ∈ W, b ⟨x, h⟩ = true}
    have hlab_sub : lab ⊆ (W : Set (BitString n)) := fun x ⟨hx, _⟩ => Finset.mem_coe.mpr hx
    obtain ⟨g, hgC, hglab⟩ := hshat lab hlab_sub
    refine ⟨g, hgC, fun w => ?_⟩
    cases hbw : b w with
    | true =>
      have hmem : w.1 ∈ lab := ⟨w.2, hbw⟩
      rw [← hglab] at hmem
      exact hmem.1
    | false =>
      cases hgw : g w.1 with
      | false => rfl
      | true =>
        have hmem : w.1 ∈ g ⁻¹' {true} ∩ (W : Set (BitString n)) :=
          ⟨hgw, Finset.mem_coe.mpr w.2⟩
        rw [hglab] at hmem
        obtain ⟨_, hbt⟩ := hmem
        rw [hbw] at hbt
        exact (Bool.false_ne_true hbt).elim
  choose f hfC hfin using hex
  have hgood : (1 / 2 : ℝ) <
      ((Cslib.Probability.PMF.iid D m).toOuterMeasure Set.univ).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_univ, ↓reduceIte, Cslib.Probability.PMF.sum_toReal]
    norm_num
  have hstep : ∀ xs ∈ (Set.univ : Set (Fin m → BitString n)), ∀ (h : BooleanFunction n),
      let U := W \ Finset.univ.image xs
      (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype (U → Bool)).toOuterMeasure
        {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0}).toReal := by
    intro xs _ h U
    have hUcard : 3 * W.card ≤ 4 * U.card := by
      have himg : (Finset.univ.image xs).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have hsdiff : W.card - (Finset.univ.image xs).card ≤ U.card :=
        Finset.le_card_sdiff (Finset.univ.image xs) W
      omega
    have hU12 : 12 ≤ U.card := by omega
    let eqvU : U ≃ Fin U.card := U.equivFin
    let bij : (U → Bool) ≃ BitString U.card :=
      { toFun := fun bu i => bu (eqvU.symm i) != h (eqvU.symm i).1
        invFun := fun v w => v (eqvU w) != h w.1
        left_inv := fun bu => by
          funext w; simp only [Equiv.symm_apply_apply]; cases bu w <;> cases h w.1 <;> rfl
        right_inv := fun v => by
          funext i; simp only [Equiv.apply_symm_apply]
          cases v i <;> cases h (eqvU.symm i).1 <;> rfl }
    have hwt_eq (bu : U → Bool) :
        (∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0) =
        ((W.card : ℝ)⁻¹) *
          ((Finset.univ.filter fun i : Fin U.card => bij bu i = true).card : ℝ) := by
      have hcard_bij :
          (Finset.univ.filter fun w : U => bu w ≠ h w.1).card =
          (Finset.univ.filter fun i : Fin U.card => bij bu i = true).card := by
        refine Finset.card_bij (fun w _ => eqvU w) (fun w hw => ?_)
          (fun _ _ _ _ heq => eqvU.injective heq) (fun i hi => ⟨eqvU.symm i, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simp [bij, hw]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa [bij] using hi
      rw [← hcard_bij, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hD_W w.1 (Finset.mem_sdiff.mp w.2).1]
      split_ifs <;> simp
    have hsub :
        {v : BitString U.card |
          U.card < 6 * (Finset.univ.filter fun i : Fin U.card => v i = true).card} ⊆
        bij '' {bu : U → Bool | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0} := by
      intro v hv
      refine ⟨bij.symm v, ?_, bij.apply_symm_apply v⟩
      change ε < _
      rw [hwt_eq, bij.apply_symm_apply]
      change U.card < 6 * _ at hv
      have hW_lt : W.card < 10 * (Finset.univ.filter fun i : Fin U.card => v i = true).card := by
        omega
      have hW_real : (W.card : ℝ) <
          10 * ((Finset.univ.filter fun i : Fin U.card => v i = true).card : ℝ) := by
        exact_mod_cast hW_lt
      have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (by omega : 0 < W.card)
      rw [inv_mul_eq_div, lt_div_iff₀ hWpos]
      nlinarith
    have hmap_eq :
        ((PMF.uniformOfFintype (U → Bool)).toOuterMeasure
          {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0}).toReal =
        ((PMF.uniformOfFintype (BitString U.card)).toOuterMeasure
          (bij '' {bu | ε < ∑ w : U, if bu w ≠ h w.1 then (D w.1).toReal else 0})).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Fintype.sum_equiv bij _ _ fun bu => ?_
      have hcard_eq : Fintype.card (U → Bool) = Fintype.card (BitString U.card) :=
        Fintype.card_congr bij
      simp [PMF.uniformOfFintype_apply, hcard_eq]
    rw [hmap_eq]
    exact (uniform_weight_gt_sixth hU12).le.trans
      (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub)
  obtain ⟨b, hb⟩ := exists_bad_concept_of_shattered_avg D W f hfin
    (fun _ _ x hx hxW => ((PMF.mem_support_uniformOfFinset_iff hWne x).mp hx |> hxW).elim)
    A ε (1 / 2) (2 / 3) (by norm_num) Set.univ hgood hstep
  have hpac_b := hPAC (f b) (hfC b)
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    ((labeledSampleDist D (f b) m).bind A) {h | trueError D (f b) h ≤ ε}
  have hcompl_eq : {h : BooleanFunction n | trueError D (f b) h ≤ ε}ᶜ =
      {h : BooleanFunction n | ε < trueError D (f b) h} := by
    ext h; simp
  rw [hcompl_eq] at hcomp
  linarith


end Papers.arxiv_2512_01276
