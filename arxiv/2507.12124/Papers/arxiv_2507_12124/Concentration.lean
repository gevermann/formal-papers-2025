module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12124.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive exponential-tail concentration and the density-restoring partition

This module proves two foundational probabilistic tools from arXiv:2507.12124:

## Main results

* `adaptive_exp_tail_concentration`: adaptive Bernstein-style concentration for a random real
  sequence `a_1, …, a_n` whose conditional upper tails satisfy
  `Pr[a_k ≥ x | a_1 = v_1, …, a_{k-1} = v_{k-1}] ≤ exp(-ζ x)` for all `x ≥ 0`
  (`lemma:concentration`, Appendix C).
* `exists_densityRestoringPartition_on`, `exists_densityRestoringPartition`: the density-restoring
  partition of any discrete distribution on `{0, 1}^n` with respect to any free coordinate set `F`
  (`lemma:density_restoring_partition`, Section 3.2).
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Probability

/-! ### Adaptive exponential-tail concentration (`lemma:concentration`) -/

section Concentration

/-- Elementary scalar inequality behind finite Abel summation of exponential tails:
for `0 ≤ a ≤ b` and `0 < lam < ζ`,
`exp (-ζ b) * (exp (lam b) - exp (lam a))` is at most
`(lam / (ζ - lam)) * (exp (-(ζ - lam) a) - exp (-(ζ - lam) b))`. -/
private theorem exp_tail_step_le {ζ lam a b : ℝ} (hlam : 0 < lam) (hlamζ : lam < ζ)
    (_hab : a ≤ b) :
    Real.exp (-ζ * b) * (Real.exp (lam * b) - Real.exp (lam * a)) ≤
      lam / (ζ - lam) * (Real.exp (-(ζ - lam) * a) - Real.exp (-(ζ - lam) * b)) := by
  set d := b - a
  have hζlam : 0 < ζ - lam := sub_pos.mpr hlamζ
  have h1 : 1 - Real.exp (-lam * d) ≤ lam * d := by
    have := Real.add_one_le_exp (-lam * d)
    linarith
  have h2 : lam * d ≤ lam / (ζ - lam) * (Real.exp ((ζ - lam) * d) - 1) := by
    have hexp := Real.add_one_le_exp ((ζ - lam) * d)
    have hmul := mul_le_mul_of_nonneg_left (show (ζ - lam) * d ≤ Real.exp ((ζ - lam) * d) - 1 by
      linarith) (div_nonneg hlam.le hζlam.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hζlam.ne'] at hmul
    exact hmul
  have hcomb : 1 - Real.exp (-lam * d) ≤
      lam / (ζ - lam) * (Real.exp ((ζ - lam) * d) - 1) := h1.trans h2
  have hpos : 0 < Real.exp (-(ζ - lam) * b) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hcomb hpos.le
  have hlhs : Real.exp (-(ζ - lam) * b) * (1 - Real.exp (-lam * d)) =
      Real.exp (-ζ * b) * (Real.exp (lam * b) - Real.exp (lam * a)) := by
    rw [mul_sub (Real.exp (-(ζ - lam) * b)), mul_one, mul_sub (Real.exp (-ζ * b)),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    · congr 1; ring
    · congr 1; dsimp only [d]; ring
  have hrhs : Real.exp (-(ζ - lam) * b) *
      (lam / (ζ - lam) * (Real.exp ((ζ - lam) * d) - 1)) =
      lam / (ζ - lam) * (Real.exp (-(ζ - lam) * a) - Real.exp (-(ζ - lam) * b)) := by
    rw [mul_left_comm, mul_sub, mul_one, ← Real.exp_add]
    congr 2
    congr 1
    dsimp only [d]
    ring
  linarith

/-- Finite telescoping identity for `exp (lam * t)` along an increasing list `0 = t_0 < … < t_K`. -/
private theorem exp_le_one_add_sum_step {lam : ℝ} (hlam : 0 < lam) (ts : List ℝ)
    (hhead : ∀ hne : ts ≠ [], ts.head hne = 0)
    (hsorted : ts.Pairwise (· ≤ ·))
    {z : ℝ} (hz : max z 0 ∈ ts) :
    Real.exp (lam * z) ≤
      1 + ∑ j : Fin (ts.length - 1),
        (if ts[j.1 + 1]'(by omega) ≤ z then
          Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
        else 0) := by
  have hle : Real.exp (lam * z) ≤ Real.exp (lam * max z 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left z 0) hlam.le)
  refine hle.trans_eq ?_
  obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hz
  have hne : ts ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hr_lt)
  have h0 : ts[0]'(Nat.zero_lt_of_lt hr_lt) = 0 := by
    simpa [List.head_eq_getElem_zero] using hhead hne
  have hchain : ∀ m (hm : m < ts.length),
      Real.exp (lam * ts[m]) =
        1 + ∑ j : Fin (ts.length - 1),
          (if j.1 < m then
            Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
          else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [h0]
    | succ m ih =>
      intro hm
      let j₀ : Fin (ts.length - 1) := ⟨m, by omega⟩
      have hsplit : (∑ j : Fin (ts.length - 1),
          if j.1 < m + 1 then
            Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
          else 0) =
          (Real.exp (lam * ts[m + 1]'hm) - Real.exp (lam * ts[m]'(by omega))) +
          ∑ j : Fin (ts.length - 1),
            if j.1 < m then
              Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
            else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun j : Fin (ts.length - 1) ↦
            if j.1 < m then
              Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
            else 0) (Finset.mem_univ j₀)]
        simp only [j₀, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne_m : j.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        have hiff : j.1 < m + 1 ↔ j.1 < m := by omega
        simp only [hiff]
      rw [hsplit, add_left_comm, ← ih (Nat.lt_of_succ_lt hm)]
      ring
  rw [← hr_eq, hchain r hr_lt]
  congr 1
  have hmono : ∀ i j (hi : i < ts.length) (hj : j < ts.length), i ≤ j → ts[i] ≤ ts[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted i j hi hj hlt
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjr : j.1 < r
  · have hts : ts[j.1 + 1]'(by omega) ≤ ts[r]'hr_lt := hmono (j.1 + 1) r (by omega) hr_lt hjr
    have hpos_j1 : 0 < ts[j.1 + 1]'(by omega) ∨ ts[j.1 + 1]'(by omega) = 0 := by
      have hge := hmono 0 (j.1 + 1) (by omega) (by omega) (Nat.zero_le _)
      rw [h0] at hge
      exact (lt_or_eq_of_le hge).imp id Eq.symm
    rcases hpos_j1 with hgt0 | heq0
    · have hz_ge : ts[j.1 + 1]'(by omega) ≤ z := by
        rw [hr_eq] at hts
        rcases le_total z 0 with hz0 | hz0
        · rw [max_eq_right hz0] at hts; linarith
        · rwa [max_eq_left hz0] at hts
      simp [hjr, hz_ge]
    · have hts0 : ts[j.1]'(by omega) = 0 := by
        have hle0 := hmono j.1 (j.1 + 1) (by omega) (by omega) (Nat.le_succ j.1)
        have hge0 := hmono 0 j.1 (by omega) (by omega) (Nat.zero_le j.1)
        rw [h0] at hge0
        rw [heq0] at hle0
        linarith
      simp [hjr, heq0, hts0]
  · have hge_r : r ≤ j.1 := not_lt.mp hjr
    have hts : ts[r]'hr_lt ≤ ts[j.1]'(by omega) := hmono r j.1 hr_lt (by omega) hge_r
    have hts' : ts[j.1]'(by omega) ≤ ts[j.1 + 1]'(by omega) :=
      hmono j.1 (j.1 + 1) (by omega) (by omega) (Nat.le_succ j.1)
    by_cases hle' : ts[j.1 + 1]'(by omega) ≤ z
    · have hzmax : z ≤ ts[r]'hr_lt := by rw [hr_eq]; exact le_max_left z 0
      have heq1 : ts[j.1 + 1]'(by omega) = ts[j.1]'(by omega) := by linarith
      simp [hjr, heq1]
    · simp [hjr, hle']

/-- Single-variable exponential moment bound (`appendix.tex:137-139`):
if `Pr[Z ≥ x] ≤ exp (-ζ x)` for all `x ≥ 0` under a finite distribution `p`, then for every
`0 < lam < ζ`, `𝔼[exp (lam * Z)] ≤ ζ / (ζ - lam)`. -/
theorem mgf_le_of_exp_tail {Ω : Type*} [Fintype Ω] (p : PMF Ω) (Z : Ω → ℝ) {ζ lam : ℝ}
    (hlam : 0 < lam) (hlamζ : lam < ζ)
    (htail : ∀ x : ℝ, 0 ≤ x → (p.toOuterMeasure { ω | x ≤ Z ω }).toReal ≤ Real.exp (-ζ * x)) :
    ∑ ω : Ω, (p ω).toReal * Real.exp (lam * Z ω) ≤ ζ / (ζ - lam) := by
  classical
  have hζlam : 0 < ζ - lam := sub_pos.mpr hlamζ
  let S : Finset ℝ := insert 0 (Finset.univ.image fun ω ↦ max (Z ω) 0)
  let ts : List ℝ := S.sort (· ≤ ·)
  have hsorted : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hSnonneg : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hx'
      exact le_max_right _ _
  have hhead : ∀ hne : ts ≠ [], ts.head hne = 0 := by
    intro hne
    have h0ts : (0 : ℝ) ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr h0S
    have hhd_mem : ts.head hne ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.head_mem hne)
    have hge0 : 0 ≤ ts.head hne := hSnonneg _ hhd_mem
    have hle0 : ts.head hne ≤ 0 := by
      obtain ⟨i, hi, hi0⟩ := List.mem_iff_getElem.mp h0ts
      rw [List.head_eq_getElem_zero hne, ← hi0]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted 0 i (List.length_pos_of_ne_nil hne) hi hipos
    exact le_antisymm hle0 hge0
  have hts_nonneg : ∀ j (hj : j < ts.length), 0 ≤ ts[j]'hj := fun j hj ↦
    hSnonneg _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
  have hts_step : ∀ j : Fin (ts.length - 1),
      ts[j.1]'(by omega) ≤ ts[j.1 + 1]'(by omega) := fun j ↦
    List.pairwise_iff_getElem.mp hsorted j.1 (j.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
  have hpt : ∀ ω : Ω, Real.exp (lam * Z ω) ≤
      1 + ∑ j : Fin (ts.length - 1),
        (if ts[j.1 + 1]'(by omega) ≤ Z ω then
          Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
        else 0) := fun ω ↦
    exp_le_one_add_sum_step hlam ts hhead hsorted
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩)))
  calc ∑ ω : Ω, (p ω).toReal * Real.exp (lam * Z ω)
      ≤ ∑ ω : Ω, (p ω).toReal * (1 + ∑ j : Fin (ts.length - 1),
          (if ts[j.1 + 1]'(by omega) ≤ Z ω then
            Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
          else 0)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
    _ = 1 + ∑ j : Fin (ts.length - 1),
          (p.toOuterMeasure { ω | ts[j.1 + 1]'(by omega) ≤ Z ω }).toReal *
            (Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, PMF.sum_toReal, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : ts[j.1 + 1]'(by omega) ≤ Z ω <;> simp [h]
    _ ≤ 1 + ∑ j : Fin (ts.length - 1),
          Real.exp (-ζ * ts[j.1 + 1]'(by omega)) *
            (Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))) := by
        gcongr with j
        · exact sub_nonneg.mpr (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hts_step j) hlam.le))
        · exact htail _ (hts_nonneg (j.1 + 1) (by omega))
    _ ≤ 1 + ∑ j : Fin (ts.length - 1),
          lam / (ζ - lam) *
            (Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
              Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ exp_tail_step_le hlam hlamζ (hts_step j))
    _ ≤ ζ / (ζ - lam) := by
        rw [← Finset.mul_sum]
        have hts_pos : 0 < ts.length :=
          List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr h0S)
        have htele : (∑ j : Fin (ts.length - 1),
            (Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
              Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega)))) =
            1 - Real.exp (-(ζ - lam) * ts[ts.length - 1]'(by omega)) := by
          have h0 : ts[0]'hts_pos = 0 := by
            simpa [List.head_eq_getElem_zero] using hhead (List.ne_nil_of_length_pos hts_pos)
          have haux : ∀ m (hm : m < ts.length),
              (∑ j : Fin (ts.length - 1),
                if j.1 < m then
                  Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                    Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                else 0) =
                1 - Real.exp (-(ζ - lam) * ts[m]'hm) := by
            intro m
            induction m with
            | zero => intro _; simp [h0]
            | succ m ih =>
              intro hm
              let j₀ : Fin (ts.length - 1) := ⟨m, by omega⟩
              have hsplit : (∑ j : Fin (ts.length - 1),
                  if j.1 < m + 1 then
                    Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                      Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                  else 0) =
                  (Real.exp (-(ζ - lam) * ts[m]'(by omega)) -
                    Real.exp (-(ζ - lam) * ts[m + 1]'hm)) +
                  ∑ j : Fin (ts.length - 1),
                    if j.1 < m then
                      Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                        Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                    else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ (fun j : Fin (ts.length - 1) ↦
                    if j.1 < m then
                      Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                        Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                    else 0) (Finset.mem_univ j₀)]
                simp only [j₀, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne_m : j.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
                have hiff : j.1 < m + 1 ↔ j.1 < m := by omega
                simp only [hiff]
              rw [hsplit, ih (Nat.lt_of_succ_lt hm)]
              ring
          have hfin := haux (ts.length - 1) (by omega)
          have hcongr : (∑ j : Fin (ts.length - 1),
              if j.1 < ts.length - 1 then
                Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                  Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
              else 0) =
              ∑ j : Fin (ts.length - 1),
                (Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                  Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
          rwa [hcongr] at hfin
        rw [htele]
        have hsub : 1 - Real.exp (-(ζ - lam) * ts[ts.length - 1]'(by omega)) ≤ 1 := by
          linarith [Real.exp_pos (-(ζ - lam) * ts[ts.length - 1]'(by omega))]
        have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg hlam.le hζlam.le)
        have hadd : 1 + lam / (ζ - lam) = ζ / (ζ - lam) := by
          field_simp [hζlam.ne']
          ring
        linarith

/-- Backward-induction MGF bound for an adaptive sequence (`appendix.tex:143-163`). -/
private theorem adaptive_mgf_suffix_le {Ω : Type*} [Fintype Ω] {n : ℕ} (μ : PMF Ω)
    (a : Fin n → Ω → ℝ) {ζ lam : ℝ} (hlam : 0 < lam) (hlamζ : lam < ζ)
    (hcond : ∀ (k : Fin n) (vals : Fin k.1 → ℝ)
      (hE : ∃ ω ∈ { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j }, ω ∈ μ.support),
      ∀ x : ℝ, 0 ≤ x →
        ((μ.filter { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j } hE).toOuterMeasure
          { ω | x ≤ a k ω }).toReal ≤ Real.exp (-ζ * x)) :
    ∀ (m : ℕ) (k : ℕ) (hk : k + m = n) (vals : Fin k → ℝ),
      let E : Set Ω := { ω | ∀ j : Fin k, a ⟨j.1, by omega⟩ ω = vals j }
      ∑ ω : Ω, (if ω ∈ E then (μ ω).toReal *
          Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0) ≤
        (ζ / (ζ - lam)) ^ m * (μ.toOuterMeasure E).toReal := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk vals
    have hkn : k = n := by omega
    subst hkn
    simp only [pow_zero, one_mul, PMF.toOuterMeasure_apply_toReal]
    refine le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)
    have hzero : (∑ i : Fin k, if k ≤ i.1 then a i ω else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr i.2 h).elim
    simp [hzero]
  | succ m ih =>
    intro k hk vals
    dsimp only
    set E : Set Ω := { ω | ∀ j : Fin k, a ⟨j.1, by omega⟩ ω = vals j }
    have hklt : k < n := by omega
    let kFin : Fin n := ⟨k, hklt⟩
    let V : Finset ℝ := Finset.univ.image (a kFin)
    have hstep1 :
        (∑ ω : Ω, if ω ∈ E then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0) =
        ∑ v ∈ V, Real.exp (lam * v) *
          ∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0) else 0 := by
      have h1 : ∀ ω : Ω,
          (if ω ∈ E then (μ ω).toReal *
              Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0) =
          ∑ v ∈ V, if ω ∈ E ∧ a kFin ω = v then
            Real.exp (lam * v) * ((μ ω).toReal *
              Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0)) else 0 := by
        intro ω
        by_cases hω : ω ∈ E
        · have hmem : a kFin ω ∈ V := Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩
          rw [Finset.sum_eq_single (a kFin ω)]
          · simp only [hω, and_self, ↓reduceIte]
            have hsplit : (∑ i : Fin n, if k ≤ i.1 then a i ω else 0) =
                a kFin ω + ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
              have hk0 : (if k ≤ kFin.1 then a kFin ω else 0) = a kFin ω := by simp [kFin]
              rw [hk0]
              congr 1
              rw [← Finset.add_sum_erase _ (fun i : Fin n ↦ if k + 1 ≤ i.1 then a i ω else 0)
                (Finset.mem_univ kFin)]
              have hk1 : (if k + 1 ≤ kFin.1 then a kFin ω else 0) = 0 := by simp [kFin]
              rw [hk1, zero_add]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne : i.1 ≠ k := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
              by_cases hle : k + 1 ≤ i.1
              · have hle' : k ≤ i.1 := by omega
                simp [hle, hle']
              · have hlt' : ¬k ≤ i.1 := by omega
                simp [hle, hlt']
            rw [hsplit, mul_add, Real.exp_add]
            ring
          · intro v _ hv; simp [hv.symm]
          · intro hnm; exact (hnm hmem).elim
        · simp [hω]
      calc (∑ ω : Ω, if ω ∈ E then (μ ω).toReal *
              Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0)
          = ∑ ω : Ω, ∑ v ∈ V, if ω ∈ E ∧ a kFin ω = v then
              Real.exp (lam * v) * ((μ ω).toReal *
                Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0)) else 0 :=
            Finset.sum_congr rfl fun ω _ ↦ h1 ω
        _ = ∑ v ∈ V, ∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then
              Real.exp (lam * v) * ((μ ω).toReal *
                Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0)) else 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            split_ifs <;> ring
    rw [hstep1]
    have hstep2 : ∀ v ∈ V,
        (∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0) else 0) ≤
        (ζ / (ζ - lam)) ^ m * (μ.toOuterMeasure { ω | ω ∈ E ∧ a kFin ω = v }).toReal := by
      intro v _
      let vals' : Fin (k + 1) → ℝ := fun j ↦
        if hj : j.1 < k then vals ⟨j.1, hj⟩ else v
      have hEv : { ω : Ω | ∀ j : Fin (k + 1), a ⟨j.1, by omega⟩ ω = vals' j } =
          { ω | ω ∈ E ∧ a kFin ω = v } := by
        ext ω
        simp only [Set.mem_ofPred_eq, E, vals']
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, ?_⟩
          · have := h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            simpa [j.2] using this
          · have := h ⟨k, Nat.lt_succ_self k⟩
            simpa [kFin] using this
        · rintro ⟨h1, h2⟩ j
          by_cases hj : j.1 < k
          · simp only [hj, ↓reduceDIte]
            exact h1 ⟨j.1, hj⟩
          · have hjk : j.1 = k := by omega
            simp only [hj, ↓reduceDIte]
            convert h2 using 2
            exact Fin.ext hjk
      have hih := ih (k + 1) (by omega) vals'
      simpa only [hEv, Set.mem_ofPred_eq] using hih
    have hstep3 :
        (∑ v ∈ V, Real.exp (lam * v) *
          ∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0) else 0) ≤
        (ζ / (ζ - lam)) ^ m *
          ∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0 := by
      calc _ ≤ ∑ v ∈ V, Real.exp (lam * v) *
              ((ζ / (ζ - lam)) ^ m *
                (μ.toOuterMeasure { ω | ω ∈ E ∧ a kFin ω = v }).toReal) :=
            Finset.sum_le_sum fun v hv ↦
              mul_le_mul_of_nonneg_left (hstep2 v hv) (Real.exp_pos _).le
        _ = (ζ / (ζ - lam)) ^ m *
              ∑ v ∈ V, Real.exp (lam * v) *
                (μ.toOuterMeasure { ω | ω ∈ E ∧ a kFin ω = v }).toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (ζ / (ζ - lam)) ^ m *
              ∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0 := by
            congr 1
            simp only [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hω : ω ∈ E
            · have hmem : a kFin ω ∈ V := Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩
              rw [Finset.sum_eq_single (a kFin ω)]
              · simp [hω, mul_comm]
              · intro v _ hv; simp [hv.symm]
              · intro hnm; exact (hnm hmem).elim
            · simp [hω]
    refine hstep3.trans ?_
    have hζlam : 0 < ζ - lam := sub_pos.mpr hlamζ
    have hbase : 0 ≤ ζ / (ζ - lam) := div_nonneg (by linarith) hζlam.le
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbase m)
    by_cases hE : ∃ ω ∈ E, ω ∈ μ.support
    · have hEpos : 0 < (μ.toOuterMeasure E).toReal :=
        (PMF.toOuterMeasure_toReal_pos_iff μ E).mpr hE
      have hmgf := mgf_le_of_exp_tail (μ.filter E hE) (a kFin) hlam hlamζ (hcond kFin vals hE)
      have hsum_filt : (∑ ω : Ω, ((μ.filter E hE) ω).toReal * Real.exp (lam * a kFin ω)) =
          (∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0) /
            (μ.toOuterMeasure E).toReal := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [PMF.filter_apply_toReal]
        by_cases hω : ω ∈ E <;> simp [hω, div_mul_eq_mul_div]
      rw [hsum_filt, div_le_iff₀ hEpos] at hmgf
      exact hmgf
    · have hzero : (μ.toOuterMeasure E).toReal = 0 := by
        have hnot := (PMF.toOuterMeasure_toReal_pos_iff μ E).not.mpr hE
        exact le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
      have hsum0 :
          (∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        by_cases hω : ω ∈ E
        · have hnot : ω ∉ μ.support := fun hs ↦ hE ⟨ω, hω, hs⟩
          simp [hω, (μ.apply_eq_zero_iff ω).mpr hnot]
        · simp [hω]
      rw [hzero, hsum0, mul_zero]

/-- **Adaptive exponential-tail concentration (`lemma:concentration`, Appendix C)**:
Let `a_1, …, a_n` be a random sequence of reals on a finite probability space `μ` and `ζ > 0`.
If for every `k` and every reachable prefix `a_1 = v_1, …, a_{k-1} = v_{k-1}` we have
`Pr[a_k ≥ x | a_1 = v_1, …, a_{k-1} = v_{k-1}] ≤ exp(-ζ x)` for all `x ≥ 0`, then
`Pr[∑ i, a_i ≥ (4 / ζ) * n] ≤ exp(-n)`. -/
theorem adaptive_exp_tail_concentration {Ω : Type*} [Finite Ω] {n : ℕ} (μ : PMF Ω)
    (a : Fin n → Ω → ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hcond : ∀ (k : Fin n) (vals : Fin k.1 → ℝ)
      (hE : ∃ ω ∈ { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j }, ω ∈ μ.support),
      ∀ x : ℝ, 0 ≤ x →
        ((μ.filter { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j } hE).toOuterMeasure
          { ω | x ≤ a k ω }).toReal ≤ Real.exp (-ζ * x)) :
    (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal ≤ Real.exp (-(n : ℝ)) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  set lam : ℝ := ζ / 2
  have hlam : 0 < lam := by positivity
  have hlamζ : lam < ζ := by dsimp only [lam]; linarith
  have hmgf := adaptive_mgf_suffix_le μ a hlam hlamζ hcond n 0 (zero_add n) Fin.elim0
  have hEuniv : { ω : Ω | ∀ j : Fin 0, a ⟨j.1, by omega⟩ ω = Fin.elim0 j } = Set.univ := by
    ext ω; simp
  have huniv1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
    simpa using PMF.toOuterMeasure_toReal_add_compl μ Set.univ
  have hmgf' : (∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, a i ω)) ≤ (2 : ℝ) ^ n := by
    have hratio : ζ / (ζ - lam) = 2 := by
      dsimp only [lam]
      field_simp [hζ.ne']
      ring
    simpa only [hEuniv, Set.mem_univ, ↓reduceIte, Nat.zero_le, huniv1, mul_one, hratio] using hmgf
  -- Markov's inequality on `exp (lam * ∑ a_i)`
  have hmarkov : Real.exp (2 * n) *
      (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal ≤
      ∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, a i ω) := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hω : (4 / ζ) * n ≤ ∑ i : Fin n, a i ω
    · simp only [Set.mem_ofPred_eq, hω, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      apply Real.exp_le_exp.mpr
      have h2n : 2 * (n : ℝ) = lam * ((4 / ζ) * n) := by
        dsimp only [lam]
        field_simp [hζ.ne']
        ring
      rw [h2n]
      exact mul_le_mul_of_nonneg_left hω hlam.le
    · simp only [Set.mem_ofPred_eq, hω, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have h1 : (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal ≤
      (2 : ℝ) ^ n * Real.exp (-(2 * n)) := by
    have hpos : 0 < Real.exp (2 * (n : ℝ)) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hmarkov.trans hmgf'
  calc (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal
      ≤ (2 : ℝ) ^ n * Real.exp (-(2 * n)) := h1
    _ ≤ Real.exp n * Real.exp (-(2 * n)) :=
        mul_le_mul_of_nonneg_right (Real.two_pow_le_exp n) (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring

end Concentration

/-! ### Density-restoring partition (`lemma:density_restoring_partition`) -/

section DensityRestoringPartition

/-- A single piece of a density-restoring partition of a subset of `BitString n`. -/
@[ext]
structure DRPPiece (n : ℕ) where
  /-- The subset `X^j ⊆ BitString n`. -/
  subset : Finset (BitString n)
  /-- The newly fixed coordinates `I^j ⊆ F`. -/
  fixed : Finset (Fin n)
  /-- Representative assignment fixing `I^j`. -/
  rep : BitString n

/-- Tail union `X^j ⊔ ⋯ ⊔ X^r` starting from index `j` of a piece list `L`. -/
def DRPPiece.tailUnion {n : ℕ} (L : List (DRPPiece n)) (j : ℕ) : Finset (BitString n) :=
  (L.drop j).foldr (fun p acc ↦ p.subset ∪ acc) ∅

/-- Membership in `tailUnion` means membership in some piece at index `≥ j`. -/
theorem DRPPiece.mem_tailUnion_iff {n : ℕ} (L : List (DRPPiece n)) (j : ℕ) (x : BitString n) :
    x ∈ DRPPiece.tailUnion L j ↔ ∃ p ∈ L.drop j, x ∈ p.subset := by
  unfold tailUnion
  induction (L.drop j) with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (hx | ⟨q, hq, hxq⟩)
      · exact ⟨p, Or.inl rfl, hx⟩
      · exact ⟨q, Or.inr hq, hxq⟩
    · rintro ⟨q, rfl | hq, hxq⟩
      · exact Or.inl hxq
      · exact Or.inr ⟨q, hq, hxq⟩

/-- Helper: `tailUnion L 0` equals the union of all pieces in `L`. -/
theorem DRPPiece.tailUnion_zero_cons {n : ℕ} (p : DRPPiece n) (L : List (DRPPiece n)) :
    DRPPiece.tailUnion (p :: L) 0 = p.subset ∪ DRPPiece.tailUnion L 0 := by
  simp only [tailUnion, List.drop_zero, List.foldr_cons]

/-- Helper: `tailUnion (p :: L) (j + 1) = tailUnion L j`. -/
theorem DRPPiece.tailUnion_succ_cons {n : ℕ} (p : DRPPiece n) (L : List (DRPPiece n)) (j : ℕ) :
    DRPPiece.tailUnion (p :: L) (j + 1) = DRPPiece.tailUnion L j := by
  simp only [tailUnion, List.drop_succ_cons]

/-- Helper: single maximal-violation greedy extraction step for a distribution `ν` supported on
`W ⊆ μ.support`. -/
private theorem exists_drp_step {n : ℕ} (μ : PMF (BitString n)) (F : Finset (Fin n))
    {γ : ℝ} (_hγ : 0 < γ) {W : Finset (BitString n)} (hWsub : ∀ x ∈ W, x ∈ μ.support)
    (hWne : W.Nonempty) :
    ∃ (I : Finset (Fin n)) (rep : BitString n),
      let Xj := W.filter fun x ↦ I.restrict x = I.restrict rep
      I ⊆ F ∧ Xj.Nonempty ∧
      (∀ x ∈ Xj, I.restrict x = I.restrict rep) ∧
      (∃ hXj : ∃ x ∈ (Xj : Set (BitString n)), x ∈ μ.support,
        IsSpreadOn (μ.filter (Xj : Set (BitString n)) hXj) (F \ I) γ ∧
        (2 : ℝ) ^ (-(γ * I.card)) * (μ.toOuterMeasure (W : Set (BitString n))).toReal ≤
          (μ.toOuterMeasure (Xj : Set (BitString n))).toReal) := by
  classical
  have hWsupp : ∃ x ∈ (W : Set (BitString n)), x ∈ μ.support := by
    obtain ⟨x₀, hx₀⟩ := hWne
    exact ⟨x₀, hx₀, hWsub x₀ hx₀⟩
  have hWpos : 0 < (μ.toOuterMeasure (W : Set (BitString n))).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff μ W).mpr hWsupp
  let ν : PMF (BitString n) := μ.filter (W : Set (BitString n)) hWsupp
  let C : Finset (Finset (Fin n) × BitString n) :=
    (F.powerset ×ˢ Finset.univ).filter fun p ↦
      (2 : ℝ) ^ (-(γ * p.1.card)) ≤ (coordMarginal ν p.1 (p.1.restrict p.2)).toReal
  have hCne : C.Nonempty := by
    refine ⟨(∅, fun _ ↦ false), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.mem_univ _⟩, ?_⟩⟩
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero,
      coordMarginal_apply_toReal]
    have huniv : { x : BitString n | (∅ : Finset (Fin n)).restrict x =
        (∅ : Finset (Fin n)).restrict (fun _ ↦ false) } = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
    rw [huniv]
    have h1 : (ν.toOuterMeasure Set.univ).toReal = 1 := by
      simpa using PMF.toOuterMeasure_toReal_add_compl ν Set.univ
    rw [h1]
  obtain ⟨⟨I, rep⟩, hmem, hmax⟩ := Finset.exists_max_image C (fun p ↦ p.1.card) hCne
  have hIF : I ⊆ F := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  have hge : (2 : ℝ) ^ (-(γ * I.card)) ≤ (coordMarginal ν I (I.restrict rep)).toReal :=
    (Finset.mem_filter.mp hmem).2
  set Xj := W.filter fun x ↦ I.restrict x = I.restrict rep
  have hmeas_Xj : (coordMarginal ν I (I.restrict rep)).toReal =
      (μ.toOuterMeasure (Xj : Set (BitString n))).toReal /
        (μ.toOuterMeasure (W : Set (BitString n))).toReal := by
    rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_apply_toReal,
      PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.filter_apply_toReal]
    by_cases hxW : x ∈ W <;> by_cases hxI : I.restrict x = I.restrict rep <;>
      simp [Xj, hxW, hxI]
  have hXj_mass : (2 : ℝ) ^ (-(γ * I.card)) * (μ.toOuterMeasure (W : Set (BitString n))).toReal ≤
      (μ.toOuterMeasure (Xj : Set (BitString n))).toReal := by
    rw [hmeas_Xj, le_div_iff₀ hWpos] at hge
    exact hge
  have hXj_pos : 0 < (μ.toOuterMeasure (Xj : Set (BitString n))).toReal :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos two_pos _) hWpos) hXj_mass
  have hXj_supp : ∃ x ∈ (Xj : Set (BitString n)), x ∈ μ.support :=
    (PMF.toOuterMeasure_toReal_pos_iff μ Xj).mp hXj_pos
  have hXj_ne : Xj.Nonempty := by
    obtain ⟨x, hx, _⟩ := hXj_supp
    exact ⟨x, hx⟩
  refine ⟨I, rep, hIF, hXj_ne, fun x hx ↦ (Finset.mem_filter.mp hx).2, hXj_supp, ?_, hXj_mass⟩
  -- Prove `γ`-spreadness on `F \ I`
  rw [isSpreadOn_iff]
  intro K hKFI
  rw [PMF.le_minEntropy_iff]
  intro b
  by_cases hK : K = ∅
  · subst hK
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    rw [coordMarginal_apply_toReal]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)
  · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK
    have hdisj : Disjoint I K := by
      rw [Finset.disjoint_right]
      exact fun k hk ↦ (Finset.mem_sdiff.mp (hKFI hk)).2
    let rep' : BitString n := fun j ↦
      if hj : j ∈ K then b ⟨j, hj⟩ else rep j
    have hIK_sub : I ∪ K ⊆ F :=
      Finset.union_subset hIF (hKFI.trans Finset.sdiff_subset)
    have hIK_card : (I ∪ K).card = I.card + K.card := Finset.card_union_of_disjoint hdisj
    have hnot_mem : (I ∪ K, rep') ∉ C := by
      intro hmem'
      have hle := hmax (I ∪ K, rep') hmem'
      dsimp only at hle
      have hKpos : 0 < K.card := hKne.card_pos
      omega
    have hlt : (coordMarginal ν (I ∪ K) ((I ∪ K).restrict rep')).toReal <
        (2 : ℝ) ^ (-(γ * (I ∪ K).card)) := by
      by_contra hcon
      push Not at hcon
      exact hnot_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hIK_sub, Finset.mem_univ _⟩, hcon⟩)
    -- Express `(coordMarginal (μ.filter Xj) K b).toReal` as ratio of cylinder measures under `ν`
    have hcyl_eq : { x : BitString n | (I ∪ K).restrict x = (I ∪ K).restrict rep' } =
        { x : BitString n | I.restrict x = I.restrict rep ∧ K.restrict x = b } := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨funext fun ⟨j, hj⟩ ↦ ?_, funext fun ⟨j, hj⟩ ↦ ?_⟩
        · have hjK : j ∉ K := Finset.disjoint_left.mp hdisj hj
          have := congrFun h ⟨j, Finset.mem_union_left K hj⟩
          simpa [rep', hjK] using this
        · have := congrFun h ⟨j, Finset.mem_union_right I hj⟩
          simpa [rep', hj] using this
      · rintro ⟨h1, h2⟩
        funext ⟨j, hj⟩
        rcases Finset.mem_union.mp hj with hjI | hjK
        · have hjnotK : j ∉ K := Finset.disjoint_left.mp hdisj hjI
          have := congrFun h1 ⟨j, hjI⟩
          simpa [rep', hjnotK] using this
        · have := congrFun h2 ⟨j, hjK⟩
          simpa [rep', hjK] using this
    have hratio : (coordMarginal (μ.filter (Xj : Set (BitString n)) hXj_supp) K b).toReal =
        (coordMarginal ν (I ∪ K) ((I ∪ K).restrict rep')).toReal /
          (coordMarginal ν I (I.restrict rep)).toReal := by
      rw [hmeas_Xj, coordMarginal_apply_toReal, coordMarginal_apply_toReal, hcyl_eq]
      have hnum : (ν.toOuterMeasure { x : BitString n | I.restrict x = I.restrict rep ∧
            K.restrict x = b }).toReal =
          ((μ.filter (Xj : Set (BitString n)) hXj_supp).toOuterMeasure
            { x : BitString n | K.restrict x = b }).toReal *
            ((μ.toOuterMeasure (Xj : Set (BitString n))).toReal /
              (μ.toOuterMeasure (W : Set (BitString n))).toReal) := by
        rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PMF.filter_apply_toReal, PMF.filter_apply_toReal]
        by_cases hxW : x ∈ W <;> by_cases hxI : I.restrict x = I.restrict rep <;>
          by_cases hxK : K.restrict x = b <;>
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Xj, Finset.mem_filter,
            hxW, hxI, hxK, and_self, and_true, and_false, ↓reduceIte, zero_mul]
        field_simp [hWpos.ne']
        exact (mul_div_cancel_right₀ _ hXj_pos.ne').symm
      rw [hnum]
      have hden_pos : 0 < (μ.toOuterMeasure (Xj : Set (BitString n))).toReal /
          (μ.toOuterMeasure (W : Set (BitString n))).toReal := div_pos hXj_pos hWpos
      exact (mul_div_cancel_right₀ _ hden_pos.ne').symm
    rw [hratio]
    have hden_pos : 0 < (coordMarginal ν I (I.restrict rep)).toReal :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hge
    rw [div_le_iff₀ hden_pos]
    have hpow : (2 : ℝ) ^ (-(γ * (I ∪ K).card)) =
        (2 : ℝ) ^ (-(γ * K.card)) * (2 : ℝ) ^ (-(γ * I.card)) := by
      rw [hIK_card, Nat.cast_add, mul_add, neg_add, Real.rpow_add two_pos, mul_comm]
    calc (coordMarginal ν (I ∪ K) ((I ∪ K).restrict rep')).toReal
        ≤ (2 : ℝ) ^ (-(γ * (I ∪ K).card)) := hlt.le
      _ = (2 : ℝ) ^ (-(γ * K.card)) * (2 : ℝ) ^ (-(γ * I.card)) := hpow
      _ ≤ (2 : ℝ) ^ (-(γ * K.card)) * (coordMarginal ν I (I.restrict rep)).toReal :=
          mul_le_mul_of_nonneg_left hge (Real.rpow_pos_of_pos two_pos _).le

/-- **Density-restoring partition on a free coordinate set `F`**
(`lemma:density_restoring_partition`, Section 3.2):
For any distribution `μ` on `{0, 1}^n`, any free coordinate set `F ⊆ Fin n`, and `0 < γ`,
the support of `μ` partitions into nonempty pairwise-disjoint pieces `X^1, …, X^r` with
`I^j ⊆ F` such that each conditioned distribution `μ | X^j` is constant on `I^j`, `γ`-spread on
`F \ I^j`, and satisfies
`H_∞(μ | X^j) ≥ H_∞(μ) - γ |I^j| - log₂(1 / p^{≥ j})`. -/
theorem exists_densityRestoringPartition_on {n : ℕ} (μ : PMF (BitString n))
    (F : Finset (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ L : List (DRPPiece n),
      (∀ p ∈ L, p.subset.Nonempty ∧ p.fixed ⊆ F ∧
        (∀ x ∈ p.subset, x ∈ μ.support) ∧
        ∀ x ∈ p.subset, p.fixed.restrict x = p.fixed.restrict p.rep) ∧
      L.Pairwise (fun p q ↦ Disjoint p.subset q.subset) ∧
      (∀ x : BitString n, x ∈ μ.support ↔ x ∈ DRPPiece.tailUnion L 0) ∧
      ∀ (j : ℕ) (hj : j < L.length),
        let p := L[j]'hj
        ∃ hp : ∃ x ∈ (p.subset : Set (BitString n)), x ∈ μ.support,
          IsSpreadOn (μ.filter (p.subset : Set (BitString n)) hp) (F \ p.fixed) γ ∧
          PMF.minEntropy μ - γ * p.fixed.card -
            Real.logb 2
              (1 / (μ.toOuterMeasure (DRPPiece.tailUnion L j : Set (BitString n))).toReal) ≤
            PMF.minEntropy (μ.filter (p.subset : Set (BitString n)) hp) := by
  classical
  -- Strong induction on the cardinality of the uncovered support `W`
  suffices h : ∀ k (W : Finset (BitString n)), W.card = k →
      (∀ x ∈ W, x ∈ μ.support) →
      ∃ L : List (DRPPiece n),
        (∀ p ∈ L, p.subset.Nonempty ∧ p.fixed ⊆ F ∧ p.subset ⊆ W ∧
          ∀ x ∈ p.subset, p.fixed.restrict x = p.fixed.restrict p.rep) ∧
        L.Pairwise (fun p q ↦ Disjoint p.subset q.subset) ∧
        DRPPiece.tailUnion L 0 = W ∧
        ∀ (j : ℕ) (hj : j < L.length),
          let p := L[j]'hj
          ∃ hp : ∃ x ∈ (p.subset : Set (BitString n)), x ∈ μ.support,
            IsSpreadOn (μ.filter (p.subset : Set (BitString n)) hp) (F \ p.fixed) γ ∧
            PMF.minEntropy μ - γ * p.fixed.card -
              Real.logb 2
                (1 / (μ.toOuterMeasure (DRPPiece.tailUnion L j : Set (BitString n))).toReal) ≤
              PMF.minEntropy (μ.filter (p.subset : Set (BitString n)) hp) by
    let suppFin : Finset (BitString n) := Finset.univ.filter fun x ↦ x ∈ μ.support
    obtain ⟨L, h1, h2, h3, h4⟩ := h suppFin.card suppFin rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
    refine ⟨L, fun p hp ↦ ?_, h2, ?_, h4⟩
    · obtain ⟨hne, hsubF, hsubW, hfix⟩ := h1 p hp
      exact ⟨hne, hsubF, fun x hx ↦ (Finset.mem_filter.mp (hsubW hx)).2, hfix⟩
    · intro x
      rw [h3]
      simp [suppFin]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hWk hWsub
  by_cases hWe : W = ∅
  · subst hWe
    refine ⟨[], by simp, by simp, rfl, fun j hj ↦ by simp at hj⟩
  · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWe
    obtain ⟨I, rep, hIF, hXj_ne, hXj_fix, hXj_supp, hspread, hmass⟩ :=
      exists_drp_step μ F hγ hWsub hWne
    set Xj : Finset (BitString n) := W.filter fun x ↦ I.restrict x = I.restrict rep
    have hXj_sub : Xj ⊆ W := Finset.filter_subset _ W
    have hlt : (W \ Xj).card < k := by
      rw [← hWk]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hXj_sub hXj_ne)
    obtain ⟨L', h1', h2', h3', h4'⟩ :=
      ih _ hlt (W \ Xj) rfl fun x hx ↦ hWsub x (Finset.sdiff_subset hx)
    let piece : DRPPiece n := ⟨Xj, I, rep⟩
    refine ⟨piece :: L', ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hXj_ne, hIF, hXj_sub, hXj_fix⟩
      · obtain ⟨hne, hsubF, hsubW, hfix⟩ := h1' p hp'
        exact ⟨hne, hsubF, hsubW.trans Finset.sdiff_subset, hfix⟩
    · refine List.Pairwise.cons (fun q hq ↦ ?_) h2'
      exact Finset.disjoint_of_subset_right (h1' q hq).2.2.1 Finset.disjoint_sdiff
    · rw [DRPPiece.tailUnion_zero_cons, h3', Finset.union_sdiff_of_subset hXj_sub]
    · intro j hj
      cases j with
      | zero =>
        dsimp only [List.getElem_cons_zero, piece]
        refine ⟨hXj_supp, hspread, ?_⟩
        -- Prove min-entropy lower bound for piece 0
        have htail0 : DRPPiece.tailUnion (piece :: L') 0 = W := by
          rw [DRPPiece.tailUnion_zero_cons, h3', Finset.union_sdiff_of_subset hXj_sub]
        rw [htail0, PMF.le_minEntropy_iff]
        intro x
        rw [PMF.filter_apply_toReal]
        by_cases hx : x ∈ (Xj : Set (BitString n))
        · simp only [hx, ↓reduceIte]
          have hWpos : 0 < (μ.toOuterMeasure (W : Set (BitString n))).toReal :=
            (PMF.toOuterMeasure_toReal_pos_iff μ W).mpr (by
              obtain ⟨x₀, hx₀, hs₀⟩ := hXj_supp
              exact ⟨x₀, hXj_sub hx₀, hs₀⟩)
          have hXjpos : 0 < (μ.toOuterMeasure (Xj : Set (BitString n))).toReal :=
            (PMF.toOuterMeasure_toReal_pos_iff μ Xj).mpr hXj_supp
          have hμx : (μ x).toReal ≤ (2 : ℝ) ^ (-PMF.minEntropy μ) :=
            PMF.toReal_apply_le_rpow_neg_minEntropy μ x
          have hlog : (2 : ℝ) ^ Real.logb 2
              (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal) =
              1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal :=
            Real.rpow_logb two_pos one_lt_two.ne' (one_div_pos.mpr hWpos)
          have hrhs : (2 : ℝ) ^ (-(PMF.minEntropy μ - γ * I.card -
              Real.logb 2 (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal))) =
              (2 : ℝ) ^ (-PMF.minEntropy μ) /
                ((2 : ℝ) ^ (-(γ * I.card)) *
                  (μ.toOuterMeasure (W : Set (BitString n))).toReal) := by
            have h1 : -(PMF.minEntropy μ - γ * I.card -
                Real.logb 2 (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal)) =
                (-PMF.minEntropy μ) + (γ * I.card) +
                  Real.logb 2 (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal) := by ring
            rw [h1, Real.rpow_add two_pos, Real.rpow_add two_pos, hlog,
              Real.rpow_neg zero_le_two (γ * I.card)]
            field_simp [hWpos.ne', (Real.rpow_pos_of_pos two_pos (γ * I.card)).ne']
          rw [hrhs]
          exact div_le_div₀ (by positivity) hμx
            (mul_pos (Real.rpow_pos_of_pos two_pos _) hWpos) hmass
        · simp only [hx, ↓reduceIte]
          positivity
      | succ j' =>
        rw [DRPPiece.tailUnion_succ_cons]
        exact h4' j' (Nat.lt_of_succ_lt_succ hj)

/-- **Density-restoring partition on `{0, 1}^n`** (`lemma:density_restoring_partition`,
Section 3.2): specialization of `exists_densityRestoringPartition_on` to `F = Finset.univ`, giving
`(I^j, γ)`-structured conditioned distributions and the exact min-entropy bound on
`x_{[n] \ I^j} | x ∈ X^j`. -/
theorem exists_densityRestoringPartition {n : ℕ} (μ : PMF (BitString n)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ L : List (DRPPiece n),
      (∀ p ∈ L, p.subset.Nonempty ∧ ∀ x ∈ p.subset, x ∈ μ.support) ∧
      L.Pairwise (fun p q ↦ Disjoint p.subset q.subset) ∧
      (∀ x : BitString n, x ∈ μ.support ↔ x ∈ DRPPiece.tailUnion L 0) ∧
      ∀ (j : ℕ) (hj : j < L.length),
        let p := L[j]'hj
        ∃ hp : ∃ x ∈ (p.subset : Set (BitString n)), x ∈ μ.support,
          IsStructured (μ.filter (p.subset : Set (BitString n)) hp) p.fixed γ ∧
          PMF.minEntropy μ - γ * p.fixed.card -
            Real.logb 2
              (1 / (μ.toOuterMeasure (DRPPiece.tailUnion L j : Set (BitString n))).toReal) ≤
            PMF.minEntropy
              (coordMarginal (μ.filter (p.subset : Set (BitString n)) hp) p.fixedᶜ) := by
  classical
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_densityRestoringPartition_on μ Finset.univ hγ
  refine ⟨L, fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.2.1⟩, h2, h3, fun j hj ↦ ?_⟩
  obtain ⟨hp, hspread, hmin⟩ := h4 j hj
  set p := L[j]'hj
  have hpmem : p ∈ L := List.getElem_mem hj
  have hfix : ∀ x ∈ p.subset, p.fixed.restrict x = p.fixed.restrict p.rep := (h1 p hpmem).2.2.2
  refine ⟨hp, ?_, ?_⟩
  · rw [isStructured_iff]
    refine ⟨⟨p.fixed.restrict p.rep, ?_⟩, ?_⟩
    · rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_apply_toReal]
      have hpos : 0 < (μ.toOuterMeasure (p.subset : Set (BitString n))).toReal :=
        (PMF.toOuterMeasure_toReal_pos_iff μ p.subset).mpr hp
      have hdiv : (μ.toOuterMeasure (p.subset : Set (BitString n))).toReal /
          (μ.toOuterMeasure (p.subset : Set (BitString n))).toReal = 1 := div_self hpos.ne'
      conv_rhs =>
        rw [← hdiv]
        lhs
        rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [PMF.filter_apply_toReal]
      by_cases hx : x ∈ p.subset
      · simp only [Set.mem_ofPred_eq, hfix x hx, Finset.mem_coe, hx, ↓reduceIte]
      · simp only [Finset.mem_coe, hx, ↓reduceIte, zero_div, ite_self]
    · simpa [Finset.compl_eq_univ_sdiff] using hspread
  · -- Min-entropy of `p.fixedᶜ`-marginal equals min-entropy of `μ.filter p.subset`
    refine hmin.trans ?_
    rw [PMF.le_minEntropy_iff]
    intro y
    rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_apply_toReal]
    have hcard_le : ∀ x₁ x₂ : BitString n, x₁ ∈ p.subset → x₂ ∈ p.subset →
        p.fixedᶜ.restrict x₁ = y → p.fixedᶜ.restrict x₂ = y → x₁ = x₂ := by
      intro x₁ x₂ hx₁ hx₂ hy₁ hy₂
      funext k
      by_cases hk : k ∈ p.fixed
      · exact (congrFun (hfix x₁ hx₁) ⟨k, hk⟩).trans (congrFun (hfix x₂ hx₂) ⟨k, hk⟩).symm
      · have hkc : k ∈ p.fixedᶜ := Finset.mem_compl.mpr hk
        exact (congrFun hy₁ ⟨k, hkc⟩).trans (congrFun hy₂ ⟨k, hkc⟩).symm
    by_cases hex : ∃ x₀ ∈ p.subset, p.fixedᶜ.restrict x₀ = y
    · obtain ⟨x₀, hx₀, hy₀⟩ := hex
      rw [Finset.sum_eq_single x₀]
      · simp only [Set.mem_ofPred_eq, hy₀, ↓reduceIte]
        exact PMF.toReal_apply_le_rpow_neg_minEntropy _ x₀
      · intro x _ hne
        by_cases hx : x ∈ p.subset
        · have hyx : p.fixedᶜ.restrict x ≠ y := fun h ↦ hne (hcard_le x x₀ hx hx₀ h hy₀)
          simp [hyx]
        · rw [PMF.filter_apply_toReal]; simp [hx]
      · intro hnm; exact (hnm (Finset.mem_univ _)).elim
    · push Not at hex
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)) (Real.rpow_nonneg two_pos.le _)
      by_cases hx : x ∈ p.subset
      · simp [hex x hx]
      · rw [PMF.filter_apply_toReal]; simp [hx]

end DensityRestoringPartition

end Papers.arxiv_2507_12124
