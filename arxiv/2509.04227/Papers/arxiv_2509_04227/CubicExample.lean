module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.Thresholds

/-!
# Cubic Double-Base Example and Substitution-Slope Counterexample

This module formalizes the concrete cubic double-base example and the
zero-slope counterexample highlighting the erratum in the proof of Lemma  of Lu,
Steiner, and Zou, *Hausdorff dimension of double base expansions and binary shifts with a hole*.

## Main declarations

* `cubicBase0`, `cubicBase1`:
  the cubic root $q_0 \in (2.24, 2.25)$ of $q_0^3 = 2 q_0^2 + q_0 - 1$ and its companion base
  $q_1 = 1 + 1 / q_0 \in (1.44, 1.45)$.
* `quasiGreedyBase_cubicBase`, `quasiLazyBase_cubicBase`,
  `leftExt_cubicBase`, `rightExt_cubicBase`,
  `uniqueExpSeqs_cubicBase`:
  exact periodic/eventually-periodic formulas for $\mathbf{a}_{q_0,q_1}$, $\mathbf{b}_{q_0,q_1}$,
  their hole extrema $\ell = (011)^\infty$ and $r = (10)^\infty$, and $U_{q_0,q_1}$.
* `holeEntropy_cubicBase`, `dimH_univoqueSet_cubicBase`:
  the plastic-number entropy formula $h(\Omega_{(011)^\infty,(10)^\infty}) = \log \beta$
  ($\beta \in (1.32, 1.33)$, $\beta^3 = \beta + 1$) and the Hausdorff dimension equation and bounds
  $s \in (0.51, 0.52)$ for $\dim_H \mathcal{U}_{q_0,q_1}$.
* `exists_dimH_image_doubleBaseEval_subst_lt`:
  witness showing that when $q_0 = q_1 = (1 + \sqrt{5})/2$ and $\varphi(0) = 011$,
  $\varphi(1) = 100$, the substitution slope `doubleBaseSubstSlope` vanishes and
  $\dim_H \pi_{q_0,q_1}(\varphi(\Omega_{\mathbf{a},\mathbf{b}})) = 0 <
  \dim_H \pi_{q'_0,q'_1}(\Omega_{\mathbf{a},\mathbf{b}})$.

## Source correspondence

* `uniquehd.tex`:
  -  (lines 225--230): `cubicBase0`, `cubicBase1`, `quasiGreedyBase_cubicBase`,
    `quasiLazyBase_cubicBase`, `leftExt_cubicBase`, `rightExt_cubicBase`,
    `uniqueExpSeqs_cubicBase`, `holeEntropy_cubicBase`, `dimH_univoqueSet_cubicBase`.
  - Proof of  (line 671): `exists_dimH_image_doubleBaseEval_subst_lt`.

## Formalization Notes

* Line 671 of `uniquehd.tex` claims equality
  $\dim_H \pi_{q_0,q_1}(\varphi(\Omega_{\mathbf{a},\mathbf{b}})) =
  \dim_H \pi_{q'_0,q'_1}(\Omega_{\mathbf{a},\mathbf{b}})$ in general;
  `exists_dimH_image_doubleBaseEval_subst_lt` exhibits an explicit counterexample where the slope
  vanishes and the left-hand side is $0$ while the right-hand side is strictly positive.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Cubic Double-Base Example -/

private noncomputable def cubicPoly (x : ℝ) : ℝ :=
  x ^ 3 - 2 * x ^ 2 - x + 1

private theorem continuous_cubicPoly : Continuous cubicPoly := by
  unfold cubicPoly; fun_prop

private theorem cubicPoly_strictMonoOn : StrictMonoOn cubicPoly (Ici 2) := by
  intro x hx y hy hxy
  dsimp [cubicPoly]
  have hx2 : 2 ≤ x := hx
  have hy2 : 2 ≤ y := hy
  have hdiff :
      (y ^ 3 - 2 * y ^ 2 - y + 1) - (x ^ 3 - 2 * x ^ 2 - x + 1) =
        (y - x) * (y ^ 2 + x * y + x ^ 2 - 2 * (y + x) - 1) := by ring
  have hquad : 0 < y ^ 2 + x * y + x ^ 2 - 2 * (y + x) - 1 := by nlinarith
  have hpos : 0 < (y ^ 3 - 2 * y ^ 2 - y + 1) - (x ^ 3 - 2 * x ^ 2 - x + 1) :=
    hdiff ▸ mul_pos (sub_pos.mpr hxy) hquad
  linarith

/-- Existence and uniqueness of the cubic base `cubicBase0` in `[2.24, 2.25]`. -/
theorem exists_unique_cubicBase0 :
    ∃! x ∈ Icc (2.24 : ℝ) 2.25, x ^ 3 = 2 * x ^ 2 + x - 1 := by
  have hle : (2.24 : ℝ) ≤ 2.25 := by norm_num
  have hneg : cubicPoly 2.24 < 0 := by norm_num [cubicPoly]
  have hpos : 0 < cubicPoly 2.25 := by norm_num [cubicPoly]
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc hle continuous_cubicPoly.continuousOn
    ⟨hneg.le, hpos.le⟩
  refine ⟨x, ⟨hx_mem, by dsimp [cubicPoly] at hx0; linarith⟩, ?_⟩
  rintro y ⟨hy_mem, hy_eq⟩
  have hy0 : cubicPoly y = 0 := by dsimp [cubicPoly]; linarith
  have hx_ge2 : x ∈ Ici (2 : ℝ) := le_trans (by norm_num) hx_mem.1
  have hy_ge2 : y ∈ Ici (2 : ℝ) := le_trans (by norm_num) hy_mem.1
  exact cubicPoly_strictMonoOn.injOn hy_ge2 hx_ge2 (hy0.trans hx0.symm)

/-- The unique root $q_0 \in (2.24, 2.25)$ of the cubic equation $q_0^3 = 2 q_0^2 + q_0 - 1$. -/
def cubicBase0 : ℝ :=
  Classical.choose exists_unique_cubicBase0

/-- Definitional expansion of `cubicBase0`. -/
theorem cubicBase0_def : cubicBase0 = Classical.choose exists_unique_cubicBase0 := rfl

private theorem cubicBase0_spec :
    cubicBase0 ∈ Icc (2.24 : ℝ) 2.25 ∧ cubicBase0 ^ 3 = 2 * cubicBase0 ^ 2 + cubicBase0 - 1 := by
  have h := (Classical.choose_spec exists_unique_cubicBase0).1
  exact ⟨h.1, h.2⟩

/-- Bounds and cubic defining identity for `cubicBase0`. -/
theorem cubicBase0_bounds_and_eq :
    2.24 < cubicBase0 ∧ cubicBase0 < 2.25 ∧
      cubicBase0 ^ 3 = 2 * cubicBase0 ^ 2 + cubicBase0 - 1 := by
  have hs := cubicBase0_spec
  refine ⟨lt_of_le_of_ne hs.1.1 fun heq ↦ ?_, lt_of_le_of_ne hs.1.2 fun heq ↦ ?_, hs.2⟩
  · have h := hs.2; rw [← heq] at h; norm_num at h
  · have h := hs.2; rw [heq] at h; norm_num at h

private theorem cubicBase0_tight_bounds :
    (449 / 200 : ℝ) < cubicBase0 ∧ cubicBase0 < 9 / 4 := by
  have hb := cubicBase0_bounds_and_eq
  refine ⟨?_, by linarith [hb.2.1]⟩
  by_contra! hle
  have h1 : cubicPoly cubicBase0 ≤ cubicPoly (449 / 200) :=
    cubicPoly_strictMonoOn.monotoneOn (le_trans (by norm_num) hb.1.le) (by norm_num) hle
  have h0 : cubicPoly cubicBase0 = 0 := by dsimp [cubicPoly]; linarith [hb.2.2]
  have hneg : cubicPoly (449 / 200) < 0 := by norm_num [cubicPoly]
  linarith

/-- The companion base $q_1 = 1 + 1 / q_0$. -/
def cubicBase1 : ℝ :=
  1 + 1 / cubicBase0

/-- Definitional expansion of `cubicBase1`. -/
theorem cubicBase1_def : cubicBase1 = 1 + 1 / cubicBase0 := rfl

/-- Bounds `1.44 < cubicBase1 ∧ cubicBase1 < 1.45` for `cubicBase1`. -/
theorem cubicBase1_bounds : 1.44 < cubicBase1 ∧ cubicBase1 < 1.45 := by
  have hb := cubicBase0_bounds_and_eq
  have h0_pos : 0 < cubicBase0 := by linarith
  rw [cubicBase1_def]
  refine ⟨?_, ?_⟩
  · have : (1 / 2.25 : ℝ) < 1 / cubicBase0 := one_div_lt_one_div_of_lt h0_pos hb.2.1
    linarith
  · have : (1 / cubicBase0 : ℝ) < 1 / 2.24 := one_div_lt_one_div_of_lt (by norm_num) hb.1
    linarith

private theorem one_lt_cubicBase0 : 1 < cubicBase0 := by
  linarith [cubicBase0_bounds_and_eq.1]

private theorem one_lt_cubicBase1 : 1 < cubicBase1 := by
  linarith [cubicBase1_bounds.1]

private theorem cubicBase1_lt_div : cubicBase1 < cubicBase0 / (cubicBase0 - 1) := by
  have h0 := one_lt_cubicBase0
  have h0_pos : 0 < cubicBase0 := zero_lt_one.trans h0
  have h0_sub : 0 < cubicBase0 - 1 := sub_pos.mpr h0
  rw [cubicBase1_def, lt_div_iff₀ h0_sub]
  have hmul : (1 + 1 / cubicBase0) * (cubicBase0 - 1) = cubicBase0 - 1 / cubicBase0 := by
    field_simp; ring
  rw [hmul]
  linarith [one_div_pos.mpr h0_pos]

private theorem quasiGreedyOrbit_cubicBase_values :
    quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 3 =
      (cubicBase0 ^ 2 - cubicBase0 - 1) / cubicBase0 ∧
    quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 6 =
      (cubicBase0 ^ 2 - cubicBase0 - 1) / cubicBase0 ∧
    quasiGreedyBase cubicBase0 cubicBase1 0 = 0 ∧
    quasiGreedyBase cubicBase0 cubicBase1 1 = 1 ∧
    quasiGreedyBase cubicBase0 cubicBase1 2 = 1 ∧
    quasiGreedyBase cubicBase0 cubicBase1 3 = 1 ∧
    quasiGreedyBase cubicBase0 cubicBase1 4 = 0 ∧
    quasiGreedyBase cubicBase0 cubicBase1 5 = 0 := by
  classical
  have hb := cubicBase0_bounds_and_eq
  have h0_gt1 : 1 < cubicBase0 := one_lt_cubicBase0
  have h1_gt1 : 1 < cubicBase1 := one_lt_cubicBase1
  have h0_pos : 0 < cubicBase0 := zero_lt_one.trans h0_gt1
  have h1_pos : 0 < cubicBase1 := zero_lt_one.trans h1_gt1
  have hq1_eq : cubicBase1 = (cubicBase0 + 1) / cubicBase0 := by
    rw [cubicBase1_def]; field_simp
  have hinv1_eq : 1 / cubicBase1 = cubicBase0 / (cubicBase0 + 1) := by
    rw [hq1_eq, one_div_div]
  have h0 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 0 = 1 / cubicBase1 := rfl
  have ha0 : quasiGreedyBase cubicBase0 cubicBase1 0 = 0 := quasiGreedyBase_zero _ _
  have ha1 : quasiGreedyBase cubicBase0 cubicBase1 1 = 1 :=
    quasiGreedyBase_one h0_gt1 h1_gt1
  have h1 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 1 =
      cubicBase0 / cubicBase1 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ha0, expandingBranch_zero, h0, mul_one_div]
  have h2 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 2 = cubicBase0 - 1 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ha1, expandingBranch_one, h1]
    field_simp
  have hgt2 : 1 / cubicBase1 < cubicBase0 - 1 := by
    rw [hinv1_eq, div_lt_iff₀ (by linarith)]
    nlinarith [hb.1]
  have ha2 : quasiGreedyBase cubicBase0 cubicBase1 2 = 1 := by
    rw [quasiGreedyBase_def, quasiGreedy_def, h2]; exact ite_eq_left hgt2
  have h3 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 3 =
      (cubicBase0 ^ 2 - cubicBase0 - 1) / cubicBase0 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ha2, expandingBranch_one, h2, hq1_eq]
    field_simp; ring
  have hgt3 : 1 / cubicBase1 < (cubicBase0 ^ 2 - cubicBase0 - 1) / cubicBase0 := by
    rw [hinv1_eq, div_lt_div_iff₀ (by linarith) h0_pos]
    have hcub : cubicBase0 ^ 3 = 2 * cubicBase0 ^ 2 + cubicBase0 - 1 := hb.2.2
    nlinarith [hb.1, hcub]
  have ha3 : quasiGreedyBase cubicBase0 cubicBase1 3 = 1 := by
    rw [quasiGreedyBase_def, quasiGreedy_def, h3]; exact ite_eq_left hgt3
  have h4 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 4 =
      (cubicBase0 ^ 2 - cubicBase0 - 2) / cubicBase0 ^ 2 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ha3, expandingBranch_one, h3, hq1_eq]
    have hcub : cubicBase0 ^ 3 = 2 * cubicBase0 ^ 2 + cubicBase0 - 1 := hb.2.2
    field_simp; linarith [hcub]
  have hle4 : (cubicBase0 ^ 2 - cubicBase0 - 2) / cubicBase0 ^ 2 ≤ 1 / cubicBase1 := by
    rw [hinv1_eq, div_le_div_iff₀ (pow_pos h0_pos 2) (by linarith)]
    nlinarith [hb.1, hb.2.1]
  have ha4 : quasiGreedyBase cubicBase0 cubicBase1 4 = 0 := by
    rw [quasiGreedyBase_def, quasiGreedy_def, h4]; exact ite_eq_right (not_lt.mpr hle4)
  have h5 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 5 =
      (cubicBase0 ^ 2 - cubicBase0 - 2) / cubicBase0 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ha4, expandingBranch_zero, h4]
    field_simp
  have hle5 : (cubicBase0 ^ 2 - cubicBase0 - 2) / cubicBase0 ≤ 1 / cubicBase1 := by
    rw [hinv1_eq, div_le_div_iff₀ h0_pos (by linarith)]
    nlinarith [hb.1, hb.2.1]
  have ha5 : quasiGreedyBase cubicBase0 cubicBase1 5 = 0 := by
    rw [quasiGreedyBase_def, quasiGreedy_def, h5]; exact ite_eq_right (not_lt.mpr hle5)
  have h6 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 6 =
      (cubicBase0 ^ 2 - cubicBase0 - 1) / cubicBase0 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ha5, expandingBranch_zero, h5]
    have hcub : cubicBase0 ^ 3 = 2 * cubicBase0 ^ 2 + cubicBase0 - 1 := hb.2.2
    field_simp; linarith [hcub]
  exact ⟨h3, h6, ha0, ha1, ha2, ha3, ha4, ha5⟩

/-- Exact formula `quasiGreedyBase cubicBase0 cubicBase1 = 011(100)^∞`. -/
theorem quasiGreedyBase_cubicBase :
    quasiGreedyBase cubicBase0 cubicBase1 = prependWord [0, 1, 1] (periodicWord [1, 0, 0]) := by
  obtain ⟨h3, h6, ha0, ha1, ha2, ha3, ha4, ha5⟩ := quasiGreedyOrbit_cubicBase_values
  have h63 : quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (3 + 3) =
      quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) 3 := h6.trans h3.symm
  have hstep3 : ∀ m : ℕ,
      quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (m + 3) =
        quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (m % 3 + 3) := by
    intro m
    have h3_add : ∀ s : ℕ,
        quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (s + 3 + 3) =
          quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (s + 3) := by
      intro s
      induction s with
      | zero => simpa using h63
      | succ s ihs =>
        rw [quasiGreedyOrbit_def, quasiGreedyOrbit_def] at ihs ⊢
        rw [show s + 1 + 3 + 3 = 1 + (s + 3 + 3) by omega,
          show s + 1 + 3 = 1 + (s + 3) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply,
          ← Function.iterate_add_apply (f := quasiGreedyStep cubicBase0 cubicBase1) (s + 3) 3,
          ihs, ← Function.iterate_add_apply]
    have hperiod : ∀ q : ℕ,
        quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (3 * q + m % 3 + 3) =
          quasiGreedyOrbit cubicBase0 cubicBase1 (1 / cubicBase1) (m % 3 + 3) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 3 * (q + 1) + m % 3 + 3 = (3 * q + m % 3) + 3 + 3 by omega, h3_add, ih]
    have hdiv := Nat.div_add_mod m 3
    have hidx : m + 3 = 3 * (m / 3) + m % 3 + 3 := by omega
    rw [hidx]
    exact hperiod (m / 3)
  ext n
  rcases n with _ | _ | _ | m
  · rw [ha0, prependWord_apply_of_lt (by simp)]; rfl
  · rw [ha1, prependWord_apply_of_lt (by simp)]; rfl
  · rw [ha2, prependWord_apply_of_lt (by simp)]; rfl
  · rw [prependWord_apply_of_le (by simp : ([0, 1, 1] : List (Fin 2)).length ≤ m + 3),
      show ([0, 1, 1] : List (Fin 2)).length = 3 by rfl, Nat.add_sub_cancel,
      periodicWord_apply_of_ne_nil (by simp : ([1, 0, 0] : List (Fin 2)) ≠ [])]
    have hqg_eq : quasiGreedyBase cubicBase0 cubicBase1 (m + 3) =
        quasiGreedyBase cubicBase0 cubicBase1 (m % 3 + 3) := by
      rw [quasiGreedyBase_def, quasiGreedy_def, hstep3 m]; rfl
    rw [hqg_eq]
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> simp [hm, ha3, ha4, ha5]

/-- Exact formula `quasiLazyBase cubicBase0 cubicBase1 = (10)^∞`. -/
theorem quasiLazyBase_cubicBase :
    quasiLazyBase cubicBase0 cubicBase1 = periodicWord [1, 0] := by
  have h0_gt1 : 1 < cubicBase0 := one_lt_cubicBase0
  have h1_gt1 : 1 < cubicBase1 := one_lt_cubicBase1
  have h0_pos : 0 < cubicBase0 := zero_lt_one.trans h0_gt1
  have horb2 : quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) 2 = 1 / cubicBase0 := by
    have h1 : quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) 1 =
        cubicBase1 / cubicBase0 := by
      rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_zero, expandingBranch_zero,
        quasiGreedyOrbit_zero, mul_one_div]
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_one h1_gt1 h0_gt1,
      expandingBranch_one, h1]
    have hq1 : cubicBase1 = 1 + 1 / cubicBase0 := cubicBase1_def
    field_simp
    rw [hq1]; field_simp; ring
  have hper2 : ∀ n : ℕ,
      quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) (n + 2) =
        quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) n := by
    intro n
    induction n with
    | zero => exact horb2
    | succ n ih =>
      rw [quasiGreedyOrbit_def, quasiGreedyOrbit_def] at ih ⊢
      rw [show n + 1 + 2 = 1 + (n + 2) by omega, show n + 1 = 1 + n by omega,
        Function.iterate_add_apply, Function.iterate_add_apply,
        ← Function.iterate_add_apply (f := quasiGreedyStep cubicBase1 cubicBase0) n 2, ih,
        ← Function.iterate_add_apply]
  have hqg_per : quasiGreedyBase cubicBase1 cubicBase0 = periodicWord [0, 1] := by
    ext n
    have hrec : ∀ q : ℕ,
        quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) (2 * q + n % 2) =
          quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) (n % 2) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 2 * (q + 1) + n % 2 = (2 * q + n % 2) + 2 by omega, hper2, ih]
    have horb_mod : quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) n =
        quasiGreedyOrbit cubicBase1 cubicBase0 (1 / cubicBase0) (n % 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2]
      exact hrec (n / 2)
    have hqg_eq : quasiGreedyBase cubicBase1 cubicBase0 n =
        quasiGreedyBase cubicBase1 cubicBase0 (n % 2) := by
      rw [quasiGreedyBase_def, quasiGreedy_def, horb_mod]; rfl
    rw [hqg_eq, periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ [])]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp [hn, quasiGreedyBase_zero cubicBase1 cubicBase0, quasiGreedyBase_one h1_gt1 h0_gt1]
  ext n
  rw [quasiLazyBase_eq_sub_quasiGreedyBase h0_gt1 h1_gt1 n, hqg_per,
    periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ []),
    periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ [])]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

private theorem toLex_cubic_shift3 :
    let a := quasiGreedyBase cubicBase0 cubicBase1
    let b := quasiLazyBase cubicBase0 cubicBase1
    toLex a < toLex (shift 3 a) ∧ toLex (shift 3 a) < toLex b := by
  have ha_eq := quasiGreedyBase_cubicBase
  have hb_eq := quasiLazyBase_cubicBase
  have ha0 : quasiGreedyBase cubicBase0 cubicBase1 0 = 0 := quasiGreedyBase_zero _ _
  have hsh3 : shift 3 (quasiGreedyBase cubicBase0 cubicBase1) = periodicWord [1, 0, 0] := by
    rw [ha_eq]
    exact shift_length_prependWord [0, 1, 1] (periodicWord [1, 0, 0])
  have hs0 : periodicWord [1, 0, 0] 0 = 1 := rfl
  have hs1 : periodicWord [1, 0, 0] 1 = 0 := rfl
  have hs2 : periodicWord [1, 0, 0] 2 = 0 :=
    periodicWord_apply_of_lt (by simp : 2 < ([1, 0, 0] : List (Fin 2)).length)
  have hb0 : quasiLazyBase cubicBase0 cubicBase1 0 = 1 := by rw [hb_eq]; rfl
  have hb1 : quasiLazyBase cubicBase0 cubicBase1 1 = 0 := by rw [hb_eq]; rfl
  have hb2 : quasiLazyBase cubicBase0 cubicBase1 2 = 1 := by
    rw [hb_eq, periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ [])]; rfl
  refine ⟨?_, ?_⟩
  · rw [hsh3]
    exact toLex_lt_of_prefix_eq (k := 0) (fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim)
      (by rw [ha0, hs0]; decide)
  · rw [hsh3]
    exact toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [hs0, hb0]
      · rw [hs1, hb1]) (by rw [hs2, hb2]; decide)

private theorem periodicWord_011_10_mem_admissiblePairs :
    (periodicWord [0, 1, 1], periodicWord [1, 0]) ∈ admissiblePairs := by
  have ha0 : periodicWord [0, 1, 1] 0 = 0 := rfl
  have ha1 : periodicWord [0, 1, 1] 1 = 1 := rfl
  have ha2 : periodicWord [0, 1, 1] 2 = 1 :=
    periodicWord_apply_of_lt (by simp : 2 < ([0, 1, 1] : List (Fin 2)).length)
  have ha3 : periodicWord [0, 1, 1] 3 = 0 :=
    periodicWord_apply_of_ne_nil (by simp : ([0, 1, 1] : List (Fin 2)) ≠ []) 3
  have ha4 : periodicWord [0, 1, 1] 4 = 1 :=
    periodicWord_apply_of_ne_nil (by simp : ([0, 1, 1] : List (Fin 2)) ≠ []) 4
  have ha5 : periodicWord [0, 1, 1] 5 = 1 :=
    periodicWord_apply_of_ne_nil (by simp : ([0, 1, 1] : List (Fin 2)) ≠ []) 5
  have hb0 : periodicWord [1, 0] 0 = 1 := rfl
  have hb1 : periodicWord [1, 0] 1 = 0 := rfl
  have hb2 : periodicWord [1, 0] 2 = 1 :=
    periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ []) 2
  have hb3 : periodicWord [1, 0] 3 = 0 :=
    periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ []) 3
  have ha_mem : periodicWord [0, 1, 1] ∈
      holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) := by
    rw [mem_holeShift_iff_le_or_le]
    intro n
    have hdiv : shift n (periodicWord [0, 1, 1]) = shift (n % 3) (periodicWord [0, 1, 1]) := by
      conv_lhs => rw [← Nat.div_add_mod' n 3, shift_add]
      rw [show (n / 3 * 3 : ℕ) = n / 3 * ([0, 1, 1] : List (Fin 2)).length by rfl,
        shift_mul_length_periodicWord]
    rw [hdiv]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hn | hn | hn <;> rw [hn]
    · left; rw [shift_zero]
    · right
      exact (toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        rw [hb0, shift_apply, add_zero, ha1])
        (by rw [hb1, shift_apply, show (1 + 1 : ℕ) = 2 by rfl, ha2]; decide)).le
    · right
      exact (toLex_lt_of_prefix_eq (k := 3) (fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [hb0, shift_apply, add_zero, ha2]
        · rw [hb1, shift_apply, show (2 + 1 : ℕ) = 3 by rfl, ha3]
        · rw [hb2, shift_apply, show (2 + 2 : ℕ) = 4 by rfl, ha4])
        (by rw [hb3, shift_apply, show (2 + 3 : ℕ) = 5 by rfl, ha5]; decide)).le
  have hb_mem : periodicWord [1, 0] ∈ holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) := by
    rw [mem_holeShift_iff_le_or_le]
    intro n
    have hdiv : shift n (periodicWord [1, 0]) = shift (n % 2) (periodicWord [1, 0]) := by
      conv_lhs => rw [← Nat.div_add_mod' n 2, shift_add]
      rw [show (n / 2 * 2 : ℕ) = n / 2 * ([1, 0] : List (Fin 2)).length by rfl,
        shift_mul_length_periodicWord]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> rw [hn]
    · right; rw [shift_zero]
    · left
      exact (toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [shift_apply, add_zero, hb1, ha0]
        · rw [shift_apply, hb2, ha1])
        (by rw [shift_apply, show (1 + 2 : ℕ) = 3 by rfl, hb3, ha2]; decide)).le
  exact ⟨ha0, hb0, ha_mem, hb_mem⟩

private theorem holeShift_cubicBase :
    holeShift (quasiGreedyBase cubicBase0 cubicBase1) (quasiLazyBase cubicBase0 cubicBase1) =
      holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) := by
  have hsh := toLex_cubic_shift3
  have hpref : prefixList (quasiGreedyBase cubicBase0 cubicBase1) 3 = [0, 1, 1] := by
    rw [quasiGreedyBase_cubicBase]; exact prefixList_prependWord_length [0, 1, 1] _
  rw [holeShift_eq_periodicWord_left (by omega) hsh.1 hsh.2, hpref, quasiLazyBase_cubicBase]

/-- The left extremum of the cubic double-base hole shift is `(011)^∞`. -/
theorem leftExt_cubicBase :
    leftExt (quasiGreedyBase cubicBase0 cubicBase1) (quasiLazyBase cubicBase0 cubicBase1) =
      periodicWord [0, 1, 1] := by
  set a := quasiGreedyBase cubicBase0 cubicBase1
  set b := quasiLazyBase cubicBase0 cubicBase1
  have hsh := toLex_cubic_shift3
  have hhole := holeShift_cubicBase
  have hW := periodicWord_011_10_mem_admissiblePairs
  have hper_lt : toLex (periodicWord [0, 1, 1]) < toLex a := by
    rw [toLex_periodicWord_lt_iff (by simp : ([0, 1, 1] : List (Fin 2)) ≠ [])]
    have ha_eq : a = prependWord [0, 1, 1] (shift 3 a) := by
      have h1 := prependWord_prefixList_shift a 3
      have hpref : prefixList a 3 = [0, 1, 1] := by
        dsimp [a]; rw [quasiGreedyBase_cubicBase]; exact prefixList_prependWord_length _ _
      rw [hpref] at h1
      exact h1.symm
    conv_rhs => rw [ha_eq]
    exact (toLex_prependWord_lt_iff [0, 1, 1]).mpr hsh.1
  have h_mem : periodicWord [0, 1, 1] ∈ holeShift a b := by rw [hhole]; exact hW.2.2.1
  refine toLex_inj.mp (le_antisymm ?_ (le_toLex_leftExt h_mem hper_lt.le))
  have hl_mem : leftExt a b ∈ holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) := by
    rw [← hhole]; exact leftExt_mem_holeShift a b
  have hl_lt_b : toLex (shift 0 (leftExt a b)) < toLex (periodicWord [1, 0]) := by
    rw [shift_zero, ← quasiLazyBase_cubicBase]
    exact (toLex_leftExt_le a b).trans_lt (toLex_lt_of_zero_one (quasiGreedyBase_zero _ _)
      (quasiLazyBase_zero one_lt_cubicBase0 one_lt_cubicBase1))
  have h0 := (mem_holeShift_iff_le_or_le.mp hl_mem 0).resolve_right (not_le_of_gt hl_lt_b)
  simpa only [shift_zero] using h0

/-- The right extremum of the cubic double-base hole shift is `(10)^∞`. -/
theorem rightExt_cubicBase :
    rightExt (quasiGreedyBase cubicBase0 cubicBase1) (quasiLazyBase cubicBase0 cubicBase1) =
      periodicWord [1, 0] := by
  have hW := periodicWord_011_10_mem_admissiblePairs
  have hmem : periodicWord [1, 0] ∈
      holeShift (quasiGreedyBase cubicBase0 cubicBase1) (quasiLazyBase cubicBase0 cubicBase1) := by
    rw [holeShift_cubicBase]; exact hW.2.2.2
  refine toLex_inj.mp (le_antisymm (toLex_rightExt_le hmem (by rw [quasiLazyBase_cubicBase])) ?_)
  rw [← quasiLazyBase_cubicBase]
  exact toLex_le_rightExt _ _

/-- Exact symbolic description of `uniqueExpSeqs cubicBase0 cubicBase1`. -/
theorem uniqueExpSeqs_cubicBase :
    uniqueExpSeqs cubicBase0 cubicBase1 =
      holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0]) \
        {x | ∃ n : ℕ, shift n x = periodicWord [1, 0]} := by
  have h0_gt1 : 1 < cubicBase0 := one_lt_cubicBase0
  have h1_gt1 : 1 < cubicBase1 := one_lt_cubicBase1
  set a := quasiGreedyBase cubicBase0 cubicBase1
  set b := quasiLazyBase cubicBase0 cubicBase1
  have hsh := toLex_cubic_shift3
  have ha0 : a 0 = 0 := quasiGreedyBase_zero _ _
  have hb0 : b 0 = 1 := quasiLazyBase_zero h0_gt1 h1_gt1
  have hno_a : ∀ x ∈ holeShift a b, ∀ n : ℕ, shift n x ≠ a := fun x hx n heq ↦ by
    have hmem_a : a ∈ holeShift a b := heq ▸ mapsTo_shift_holeShift a b n hx
    exact mem_holeShift_iff.mp hmem_a 3 hsh
  ext x
  rw [uniqueExpSeqs_eq_setOf h0_gt1 h1_gt1 cubicBase1_lt_div.le, mem_ofPred_eq,
    doubleBaseUnivoqueSeq_def, Set.mem_sdiff, ← holeShift_cubicBase, mem_holeShift_iff_le_or_le,
    mem_ofPred_eq, ← quasiLazyBase_cubicBase]
  refine ⟨fun hx ↦ ⟨fun n ↦ (hx n).imp (·.le) (·.le), fun ⟨n, hnx⟩ ↦ ?_⟩, fun ⟨hx_h, hx_nb⟩ n ↦ ?_⟩
  · rcases hx n with hlt | hgt
    · have hlt' : toLex b < toLex a := by
        change toLex (shift n x) < toLex a at hlt; rwa [hnx] at hlt
      exact absurd (toLex_lt_of_zero_one ha0 hb0) (not_lt_of_gt hlt')
    · rw [hnx] at hgt; exact lt_irrefl _ hgt
  · rcases hx_h n with hle | hge
    · exact .inl (lt_of_le_of_ne hle fun heq ↦ hno_a x (mem_holeShift_iff_le_or_le.mpr hx_h) n
        (toLex_inj.mp heq))
    · exact .inr (lt_of_le_of_ne hge fun heq ↦ hx_nb ⟨n, (toLex_inj.mp heq).symm⟩)

private theorem doubleBaseEval_011_10_formula {r₀ r₁ : ℝ} (hr₀ : 1 < r₀) (hr₁ : 1 < r₁) :
    doubleBaseEval r₀ r₁ (periodicWord [0, 1, 1]) = (r₁ + 1) / (r₀ * r₁ ^ 2 - 1) ∧
    doubleBaseEval r₀ r₁ (periodicWord [1, 0]) = r₀ / (r₀ * r₁ - 1) := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
  have hden1 : r₀ * r₁ ^ 2 - 1 ≠ 0 := by nlinarith [one_lt_pow₀ hr₁ two_ne_zero]
  have hden2 : r₀ * r₁ - 1 ≠ 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hstep := doubleBaseEval_prependWord hr₀ hr₁ [0, 1, 1] (periodicWord [0, 1, 1])
    rw [prependWord_periodicWord] at hstep
    simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
      Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one, wordWeight_cons,
      wordWeight_nil, mul_one, baseInv_zero, baseInv_one] at hstep
    have hmul : doubleBaseEval r₀ r₁ (periodicWord [0, 1, 1]) * (r₀ * r₁ ^ 2 - 1) = r₁ + 1 := by
      field_simp at hstep; linarith
    exact (eq_div_iff hden1).mpr hmul
  · have hstep := doubleBaseEval_prependWord hr₀ hr₁ [1, 0] (periodicWord [1, 0])
    rw [prependWord_periodicWord] at hstep
    simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
      Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one, wordWeight_cons,
      wordWeight_nil, mul_one, baseInv_zero, baseInv_one] at hstep
    have hmul : doubleBaseEval r₀ r₁ (periodicWord [1, 0]) * (r₀ * r₁ - 1) = r₀ := by
      field_simp at hstep; linarith
    exact (eq_div_iff hden2).mpr hmul

/-- Plastic-number entropy formula for the cubic example:
$h(\Omega_{(011)^\infty, (10)^\infty}) = \log \beta$ where $\beta \in (1.32, 1.33)$ satisfies
$\beta^3 = \beta + 1$ and $(\beta + 1) / (\beta^3 - 1) = \beta / (\beta^2 - 1)$. -/
theorem holeEntropy_cubicBase :
    ∃ β : ℝ, 1.32 < β ∧ β < 1.33 ∧ β ^ 3 = β + 1 ∧
      (β + 1) / (β ^ 3 - 1) = β / (β ^ 2 - 1) ∧
      holeEntropy (periodicWord [0, 1, 1]) (periodicWord [1, 0]) = Real.log β := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_le : (0 : ℝ) ∈ Icc (f 1.32) (f 1.33) := by constructor <;> norm_num [f]
  obtain ⟨β, hβ_mem, hβ_zero⟩ := intermediate_value_Icc (by norm_num : (1.32 : ℝ) ≤ 1.33)
    hf_cont.continuousOn hf_le
  have hβ_eq : β ^ 3 = β + 1 := by dsimp [f] at hβ_zero; linarith
  have hβ_lt : 1.32 < β ∧ β < 1.33 := by
    refine ⟨lt_of_le_of_ne hβ_mem.1 fun heq ↦ ?_, lt_of_le_of_ne hβ_mem.2 fun heq ↦ ?_⟩
    · have h := hβ_eq; rw [← heq] at h; norm_num at h
    · have h := hβ_eq; rw [heq] at h; norm_num at h
  have hβ1 : 1 < β := by linarith [hβ_lt.1]
  have hW := periodicWord_011_10_mem_admissiblePairs
  have hev := doubleBaseEval_011_10_formula hβ1 hβ1
  have hfrac : (β + 1) / (β ^ 3 - 1) = β / (β ^ 2 - 1) := by
    have h3 : β ^ 3 - 1 ≠ 0 := by nlinarith [one_lt_pow₀ hβ1 (by norm_num : 3 ≠ 0)]
    have h2 : β ^ 2 - 1 ≠ 0 := by nlinarith
    rw [div_eq_div_iff h3 h2]
    have hdiff : (β + 1) * (β ^ 2 - 1) - β * (β ^ 3 - 1) = -(β - 1) * (β ^ 3 - β - 1) := by ring
    nlinarith [hβ_eq]
  have heval_β : doubleBaseEval β β (periodicWord [0, 1, 1]) =
      doubleBaseEval β β (periodicWord [1, 0]) := by
    rw [hev.1, hev.2, show β * β ^ 2 - 1 = β ^ 3 - 1 by ring, show β * β - 1 = β ^ 2 - 1 by ring,
      hfrac]
  have hgr := (holeEntropy_and_holeDim_of_exists_eq hβ1 hβ1 hW ⟨β, hβ1, heval_β⟩).2.2
  have hroot_eq : kneadingEqualBaseMaxRoot (periodicWord [0, 1, 1]) (periodicWord [1, 0]) = β := by
    refine le_antisymm ?_ (hgr.1.2 ⟨hβ1, heval_β⟩)
    by_contra! hgt
    set β' := kneadingEqualBaseMaxRoot (periodicWord [0, 1, 1]) (periodicWord [1, 0])
    have hβ'1 : 1 < β' := hβ1.trans hgt
    have hev' := doubleBaseEval_011_10_formula hβ'1 hβ'1
    have h3' : β' ^ 3 - 1 ≠ 0 := by nlinarith [one_lt_pow₀ hβ'1 (by norm_num : 3 ≠ 0)]
    have h2' : β' ^ 2 - 1 ≠ 0 := by nlinarith
    have heq' : (β' + 1) / (β' ^ 3 - 1) = β' / (β' ^ 2 - 1) := by
      have h := hgr.1.1.2
      rwa [hev'.1, hev'.2, show β' * β' ^ 2 - 1 = β' ^ 3 - 1 by ring,
        show β' * β' - 1 = β' ^ 2 - 1 by ring] at h
    rw [div_eq_div_iff h3' h2'] at heq'
    have hfac : β' * (β' ^ 3 - 1) - (β' + 1) * (β' ^ 2 - 1) = (β' - 1) * (β' ^ 3 - β' - 1) := by
      ring
    have hstrict : 0 < β' ^ 3 - β' - 1 := by
      have hdiff : (β' ^ 3 - β' - 1) - (β ^ 3 - β - 1) =
          (β' - β) * (β' ^ 2 + β' * β + β ^ 2 - 1) := by ring
      have hpos1 : 0 < β' ^ 2 + β' * β + β ^ 2 - 1 := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr hgt) hpos1, hβ_eq]
    linarith [mul_pos (sub_pos.mpr hβ'1) hstrict]
  exact ⟨β, hβ_lt.1, hβ_lt.2, hβ_eq, hfrac, by rw [hgr.2.1, hroot_eq]⟩

private theorem cubic_kneading_poly_mono_x {x₁ x₂ y : ℝ} (hx₁ : 7 / 5 ≤ x₁) (hx : x₁ ≤ x₂)
    (hy_lo : 6 / 5 ≤ y) :
    x₁ ^ 2 * y ^ 2 - x₁ * y ^ 2 - x₁ * y - x₁ + y + 1 ≤
      x₂ ^ 2 * y ^ 2 - x₂ * y ^ 2 - x₂ * y - x₂ + y + 1 := by
  have hfac :
      (x₂ ^ 2 * y ^ 2 - x₂ * y ^ 2 - x₂ * y - x₂ + y + 1) -
          (x₁ ^ 2 * y ^ 2 - x₁ * y ^ 2 - x₁ * y - x₁ + y + 1) =
        (x₂ - x₁) * (y ^ 2 * (x₁ + x₂ - 1) - y - 1) := by ring
  have hpos : 0 ≤ y ^ 2 * (x₁ + x₂ - 1) - y - 1 := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hx) hpos]

private theorem cubic_kneading_poly_mono_y {x y₁ y₂ : ℝ} (hx : 1 ≤ x) (hy₁ : 1 ≤ y₁)
    (hy : y₁ ≤ y₂) :
    x ^ 2 * y₁ ^ 2 - x * y₁ ^ 2 - x * y₁ - x + y₁ + 1 ≤
      x ^ 2 * y₂ ^ 2 - x * y₂ ^ 2 - x * y₂ - x + y₂ + 1 := by
  have hfac :
      (x ^ 2 * y₂ ^ 2 - x * y₂ ^ 2 - x * y₂ - x + y₂ + 1) -
          (x ^ 2 * y₁ ^ 2 - x * y₁ ^ 2 - x * y₁ - x + y₁ + 1) =
        (y₂ - y₁) * (x - 1) * (x * (y₁ + y₂) - 1) := by ring
  have hpos1 : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hpos2 : 0 ≤ x * (y₁ + y₂) - 1 := by nlinarith
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) hpos1) hpos2]

private theorem rpow_rat_le_of_pow_le {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) {m n : ℕ} (hn : 0 < n)
    (hpow : b ^ m ≤ y ^ n) : b ^ ((m : ℝ) / n) ≤ y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hb _) hy hn_pos,
    ← Real.rpow_mul hb, div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact hpow

private theorem le_rpow_rat_of_le_pow {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) {m n : ℕ} (hn : 0 < n)
    (hpow : y ^ n ≤ b ^ m) : y ≤ b ^ ((m : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_le_rpow_iff hy (Real.rpow_nonneg hb _) hn_pos,
    ← Real.rpow_mul hb, div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact hpow

/-- Hausdorff dimension formula and `0.51 < s < 0.52` bounds for
`univoqueSet cubicBase0 cubicBase1`. -/
theorem dimH_univoqueSet_cubicBase :
    let s := (dimH (univoqueSet cubicBase0 cubicBase1)).toReal
    0.51 < s ∧ s < 0.52 ∧
      (cubicBase1 ^ s + 1) / (cubicBase0 ^ s * cubicBase1 ^ (2 * s) - 1) =
        cubicBase0 ^ s / (cubicBase0 ^ s * cubicBase1 ^ s - 1) ∧
      IsGreatest
        {t : ℝ | 0 < t ∧
          (cubicBase1 ^ t + 1) / (cubicBase0 ^ t * cubicBase1 ^ (2 * t) - 1) =
            cubicBase0 ^ t / (cubicBase0 ^ t * cubicBase1 ^ t - 1)} s := by
  have h0_gt1 : 1 < cubicBase0 := one_lt_cubicBase0
  have h1_gt1 : 1 < cubicBase1 := one_lt_cubicBase1
  have h0_pos : 0 < cubicBase0 := zero_lt_one.trans h0_gt1
  have h1_pos : 0 < cubicBase1 := zero_lt_one.trans h1_gt1
  obtain ⟨β, hβ_lo, _, _, _, hent_eq⟩ := holeEntropy_cubicBase
  have hent_pos : 0 < holeEntropy (quasiGreedyBase cubicBase0 cubicBase1)
      (quasiLazyBase cubicBase0 cubicBase1) := by
    rw [← holeEntropy_leftExt_rightExt, leftExt_cubicBase, rightExt_cubicBase, hent_eq]
    exact Real.log_pos (by linarith)
  have hmain := toReal_dimH_univoqueSet_of_pos_holeEntropy h0_gt1 h1_gt1 cubicBase1_lt_div hent_pos
  rw [leftExt_cubicBase, rightExt_cubicBase] at hmain
  rcases hmain with ⟨hs_pos, hs_lt1, hs_gr⟩
  set s := (dimH (univoqueSet cubicBase0 cubicBase1)).toReal
  have hformula : ∀ {t : ℝ}, 0 < t →
      (doubleBaseEval (cubicBase0 ^ t) (cubicBase1 ^ t) (periodicWord [0, 1, 1]) =
        doubleBaseEval (cubicBase0 ^ t) (cubicBase1 ^ t) (periodicWord [1, 0]) ↔
      (cubicBase1 ^ t + 1) / (cubicBase0 ^ t * cubicBase1 ^ (2 * t) - 1) =
        cubicBase0 ^ t / (cubicBase0 ^ t * cubicBase1 ^ t - 1)) := by
    intro t ht
    have hev := doubleBaseEval_011_10_formula (Real.one_lt_rpow h0_gt1 ht)
      (Real.one_lt_rpow h1_gt1 ht)
    have h2t : (cubicBase1 ^ t) ^ 2 = cubicBase1 ^ (2 * t) := by
      rw [← Real.rpow_two, ← Real.rpow_mul h1_pos.le]; ring_nf
    rw [hev.1, hev.2, h2t]
  have hs_gr' : IsGreatest
      {t : ℝ | 0 < t ∧
        (cubicBase1 ^ t + 1) / (cubicBase0 ^ t * cubicBase1 ^ (2 * t) - 1) =
          cubicBase0 ^ t / (cubicBase0 ^ t * cubicBase1 ^ t - 1)} s :=
    ⟨⟨hs_gr.1.1, (hformula hs_gr.1.1).mp hs_gr.1.2⟩, fun t ⟨ht0, hteq⟩ ↦
      hs_gr.2 ⟨ht0, (hformula ht0).mpr hteq⟩⟩
  have hW := periodicWord_011_10_mem_admissiblePairs
  have hs_ws : s = weightedSubshiftDim (baseInv cubicBase0 cubicBase1)
      (holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0])) := by
    have hs_dim :
        holeDim cubicBase0 cubicBase1 (periodicWord [0, 1, 1]) (periodicWord [1, 0]) = s := by
      rw [← leftExt_cubicBase, ← rightExt_cubicBase, holeDim_leftExt_rightExt,
        ← toReal_dimH_univoqueSet_eq_holeDim h0_gt1 h1_gt1]
    have hmax := holeDim_eq_min_one_maxRoot h0_gt1 h1_gt1 hW
    rw [hs_dim, kneadingMaxRoot_eq_weightedSubshiftDim h0_gt1 h1_gt1 hW] at hmax
    have hlt1 : weightedSubshiftDim (baseInv cubicBase0 cubicBase1)
        (holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0])) < 1 := by
      by_contra! hge; rw [min_eq_left hge] at hmax; linarith
    rw [hmax, min_eq_right hlt1.le]
  have hs_ws_pos : 0 < weightedSubshiftDim (baseInv cubicBase0 cubicBase1)
      (holeShift (periodicWord [0, 1, 1]) (periodicWord [1, 0])) := hs_ws ▸ hs_pos
  have hq0_tight := cubicBase0_tight_bounds
  have hq1_lo : (13 / 9 : ℝ) < cubicBase1 := by
    rw [cubicBase1_def]
    have h : (4 / 9 : ℝ) < 1 / cubicBase0 := by
      rw [lt_one_div (by norm_num) h0_pos]; linarith [hq0_tight.2]
    linarith
  have hq1_hi : cubicBase1 < 649 / 449 := by
    rw [cubicBase1_def]
    have h : 1 / cubicBase0 < 200 / 449 := by
      rw [div_lt_div_iff₀ h0_pos (by norm_num)]; linarith [hq0_tight.1]
    linarith
  have hdiff_sign : ∀ {t : ℝ}, 0 < t →
      (0 < kneadingScaled cubicBase0 cubicBase1 (periodicWord [0, 1, 1]) (periodicWord [1, 0]) t ↔
        0 < (cubicBase0 ^ t) ^ 2 * (cubicBase1 ^ t) ^ 2 -
          (cubicBase0 ^ t) * (cubicBase1 ^ t) ^ 2 -
          (cubicBase0 ^ t) * (cubicBase1 ^ t) - (cubicBase0 ^ t) + (cubicBase1 ^ t) + 1) ∧
      (kneadingScaled cubicBase0 cubicBase1 (periodicWord [0, 1, 1]) (periodicWord [1, 0]) t < 0 ↔
        (cubicBase0 ^ t) ^ 2 * (cubicBase1 ^ t) ^ 2 -
          (cubicBase0 ^ t) * (cubicBase1 ^ t) ^ 2 -
          (cubicBase0 ^ t) * (cubicBase1 ^ t) - (cubicBase0 ^ t) + (cubicBase1 ^ t) + 1 < 0) := by
    intro t ht
    set x := cubicBase0 ^ t
    set y := cubicBase1 ^ t
    have hx1 : 1 < x := Real.one_lt_rpow h0_gt1 ht
    have hy1 : 1 < y := Real.one_lt_rpow h1_gt1 ht
    have hev := doubleBaseEval_011_10_formula hx1 hy1
    have hden1 : 0 < x * y ^ 2 - 1 := by nlinarith [one_lt_pow₀ hy1 two_ne_zero]
    have hden2 : 0 < x * y - 1 := by nlinarith
    have hysub : 0 < y - 1 := sub_pos.mpr hy1
    have hK_eq : kneadingScaled cubicBase0 cubicBase1 (periodicWord [0, 1, 1])
        (periodicWord [1, 0]) t =
        (x ^ 2 * y ^ 2 - x * y ^ 2 - x * y - x + y + 1) * (y - 1) /
          ((x * y - 1) * (x * y ^ 2 - 1)) := by
      rw [kneadingScaled_def, hev.1, hev.2]; field_simp; ring
    rw [hK_eq]
    have hden_pos : 0 < (x * y - 1) * (x * y ^ 2 - 1) := mul_pos hden2 hden1
    refine ⟨by rw [div_pos_iff_of_pos_right hden_pos, mul_pos_iff_of_pos_right hysub], ?_⟩
    rw [div_lt_iff₀ hden_pos, zero_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_neg_of_pos h hysub⟩
    by_contra! hle
    exact (mul_nonneg hle hysub.le).not_gt h
  have h51_lt_s : (0.51 : ℝ) < s := by
    let t₁ : ℝ := 25 / 49
    have ht₁ : 0 < t₁ := by norm_num [t₁]
    have hx_lo : (7 / 5 : ℝ) ≤ cubicBase0 ^ t₁ :=
      le_rpow_rat_of_le_pow h0_pos.le (by norm_num) (by norm_num)
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq0_tight.1.le 25))
    have hx_hi : cubicBase0 ^ t₁ ≤ 53 / 35 :=
      rpow_rat_le_of_pow_le h0_pos.le (by norm_num) (by norm_num)
        ((pow_le_pow_left₀ h0_pos.le hq0_tight.2.le 25).trans (by norm_num))
    have hy_lo : (6 / 5 : ℝ) ≤ cubicBase1 ^ t₁ :=
      le_rpow_rat_of_le_pow h1_pos.le (by norm_num) (by norm_num)
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq1_lo.le 25))
    have hy_hi : cubicBase1 ^ t₁ ≤ 35 / 29 :=
      rpow_rat_le_of_pow_le h1_pos.le (by norm_num) (by norm_num)
        ((pow_le_pow_left₀ h1_pos.le hq1_hi.le 25).trans (by norm_num))
    have hpoly_neg :
        (cubicBase0 ^ t₁) ^ 2 * (cubicBase1 ^ t₁) ^ 2 -
          (cubicBase0 ^ t₁) * (cubicBase1 ^ t₁) ^ 2 -
          (cubicBase0 ^ t₁) * (cubicBase1 ^ t₁) -
          (cubicBase0 ^ t₁) + (cubicBase1 ^ t₁) + 1 < 0 := by
      have h1 := cubic_kneading_poly_mono_x hx_lo hx_hi hy_lo
      have h2 := cubic_kneading_poly_mono_y (by norm_num : (1 : ℝ) ≤ 53 / 35)
        (Real.one_lt_rpow h1_gt1 ht₁).le hy_hi
      have h3 : (53 / 35 : ℝ) ^ 2 * (35 / 29) ^ 2 - (53 / 35) * (35 / 29) ^ 2 -
          (53 / 35) * (35 / 29) - (53 / 35) + (35 / 29) + 1 < 0 := by norm_num
      linarith
    have hK_neg : kneadingScaled cubicBase0 cubicBase1 (periodicWord [0, 1, 1])
        (periodicWord [1, 0]) t₁ < 0 := (hdiff_sign ht₁).2.mpr hpoly_neg
    have ht₁_lt_s : t₁ < s := by
      by_contra! hle
      have hzero := kneadingScaled_eq_zero_of_pos h0_gt1 h1_gt1 hW hs_ws_pos
      rcases (hs_ws ▸ hle).eq_or_lt with heq | hlt
      · rw [← heq] at hK_neg; linarith
      · have hstrict := kneadingScaled_strictMono_of_pos h0_gt1 h1_gt1 hW hs_ws_pos le_rfl hlt
        linarith
    have ht₁_gt : (0.51 : ℝ) < t₁ := by norm_num [t₁]
    exact ht₁_gt.trans ht₁_lt_s
  have hs_lt_52 : s < 0.52 := by
    let t₂ : ℝ := 13 / 25
    have hx_lo : (35 / 23 : ℝ) ≤ cubicBase0 ^ t₂ :=
      le_rpow_rat_of_le_pow h0_pos.le (by norm_num) (by norm_num)
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq0_tight.1.le 13))
    have hy_lo : (23 / 19 : ℝ) ≤ cubicBase1 ^ t₂ :=
      le_rpow_rat_of_le_pow h1_pos.le (by norm_num) (by norm_num)
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq1_lo.le 13))
    have hs_lt_t₂ : s < t₂ := by
      by_contra! hle
      have hx_s : 35 / 23 ≤ cubicBase0 ^ s :=
        hx_lo.trans (Real.rpow_le_rpow_of_exponent_le h0_gt1.le hle)
      have hy_s : 23 / 19 ≤ cubicBase1 ^ s :=
        hy_lo.trans (Real.rpow_le_rpow_of_exponent_le h1_gt1.le hle)
      have hpoly_s_pos :
          0 < (cubicBase0 ^ s) ^ 2 * (cubicBase1 ^ s) ^ 2 -
            (cubicBase0 ^ s) * (cubicBase1 ^ s) ^ 2 -
            (cubicBase0 ^ s) * (cubicBase1 ^ s) - (cubicBase0 ^ s) + (cubicBase1 ^ s) + 1 := by
        have h1 := cubic_kneading_poly_mono_x (by norm_num : (7 / 5 : ℝ) ≤ 35 / 23) hx_s
          (le_trans (by norm_num) hy_s)
        have h2 := cubic_kneading_poly_mono_y (by norm_num : (1 : ℝ) ≤ 35 / 23)
          (by norm_num : (1 : ℝ) ≤ 23 / 19) hy_s
        have h3 : (0 : ℝ) < (35 / 23 : ℝ) ^ 2 * (23 / 19) ^ 2 - (35 / 23) * (23 / 19) ^ 2 -
            (35 / 23) * (23 / 19) - (35 / 23) + (23 / 19) + 1 := by norm_num
        linarith
      have hK_s_pos : 0 < kneadingScaled cubicBase0 cubicBase1 (periodicWord [0, 1, 1])
          (periodicWord [1, 0]) s := (hdiff_sign hs_pos).1.mpr hpoly_s_pos
      have hK_s_zero : kneadingScaled cubicBase0 cubicBase1 (periodicWord [0, 1, 1])
          (periodicWord [1, 0]) s = 0 :=
        hs_ws ▸ kneadingScaled_eq_zero_of_pos h0_gt1 h1_gt1 hW hs_ws_pos
      linarith
    have ht₂_eq : t₂ = 0.52 := by norm_num [t₂]
    exact hs_lt_t₂.trans_eq ht₂_eq
  exact ⟨h51_lt_s, hs_lt_52, hs_gr'.1.2, hs_gr'⟩

/-! ### 2. Zero-Slope Counterexample for Lemma  -/

/-- Counterexample showing that the substitution affine slope `doubleBaseSubstSlope` can vanish and
make $\dim_H \pi_{q_0, q_1}(\varphi(\Omega_{\mathbf{a},\mathbf{b}})) = 0 <
\dim_H \pi_{q'_0, q'_1}(\Omega_{\mathbf{a},\mathbf{b}})$ even when
$h(\Omega_{\mathbf{a},\mathbf{b}}) > 0$. -/
theorem exists_dimH_image_doubleBaseEval_subst_lt :
    let q₀ : ℝ := (1 + Real.sqrt 5) / 2
    let q₁ : ℝ := (1 + Real.sqrt 5) / 2
    let φ : BinSubst := ⟨[0, 1, 1], [1, 0, 0], ⟨[1, 1], rfl⟩, ⟨[0, 0], rfl⟩⟩
    let a : ℕ → Fin 2 := prependWord [0] oneSeq
    let b : ℕ → Fin 2 := prependWord [1] zeroSeq
    1 < q₀ ∧ 1 < q₁ ∧
      doubleBaseSubstSlope q₀ q₁ φ.w0 φ.w1 = 0 ∧
      dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b)) = 0 ∧
      0 < dimH (doubleBaseEval (doubleBaseSubstBase q₀ q₁ φ.w0)
        (doubleBaseSubstBase q₀ q₁ φ.w1) '' holeShift a b) := by
  let q₀ : ℝ := (1 + Real.sqrt 5) / 2
  let q₁ : ℝ := (1 + Real.sqrt 5) / 2
  let φ : BinSubst := ⟨[0, 1, 1], [1, 0, 0], ⟨[1, 1], rfl⟩, ⟨[0, 0], rfl⟩⟩
  let a : ℕ → Fin 2 := prependWord [0] oneSeq
  let b : ℕ → Fin 2 := prependWord [1] zeroSeq
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1_lt_s5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hq0_gt1 : 1 < q₀ := by dsimp [q₀]; linarith
  have hq1_gt1 : 1 < q₁ := hq0_gt1
  have hq_sq : q₀ ^ 2 = q₀ + 1 := by dsimp [q₀]; nlinarith [hsq5]
  have hq_pos : 0 < q₀ := zero_lt_one.trans hq0_gt1
  have hw0_base : doubleBaseSubstBase q₀ q₁ φ.w0 = q₀ ^ 3 := by
    rw [doubleBaseSubstBase_def]
    simp only [φ, wordWeight_cons, wordWeight_nil, mul_one, baseInv_zero, baseInv_one]
    rw [show q₁ = q₀ from rfl]; field_simp
  have hw1_base : doubleBaseSubstBase q₀ q₁ φ.w1 = q₀ ^ 3 := by
    rw [doubleBaseSubstBase_def]
    simp only [φ, wordWeight_cons, wordWeight_nil, mul_one, baseInv_zero, baseInv_one]
    rw [show q₁ = q₀ from rfl]; field_simp
  have hw0_eval : doubleBaseWordEval q₀ q₁ φ.w0 = 1 / q₀ := by
    simp only [φ, doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
      Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one]
    change (0 + (1 + 1 / q₁) / q₁) / q₀ = 1 / q₀
    rw [show q₁ = q₀ from rfl]; field_simp; nlinarith [hq_sq]
  have hw1_eval : doubleBaseWordEval q₀ q₁ φ.w1 = 1 / q₀ := by
    simp only [φ, doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
      Fin.val_one, Nat.cast_one, add_zero, baseVal_zero, baseVal_one]
    change (1 + (0 + 0 / q₀) / q₀) / q₁ = 1 / q₀
    rw [show q₁ = q₀ from rfl]; field_simp; ring
  have hslope0 : doubleBaseSubstSlope q₀ q₁ φ.w0 φ.w1 = 0 := by
    rw [doubleBaseSubstSlope_def, doubleBaseSubstOffset_def, hw0_base, hw1_base, hw0_eval,
      hw1_eval]
    have hcub : q₀ ^ 3 - 1 ≠ 0 := by nlinarith [one_lt_pow₀ hq0_gt1 (by norm_num : 3 ≠ 0)]
    field_simp; ring
  have hstep : ∀ x : ℕ → Fin 2,
      φ.evalSeq x = prependWord (if x 0 = 0 then φ.w0 else φ.w1) (φ.evalSeq (shift 1 x)) :=
    fun x ↦ by
      conv_lhs => rw [← prependWord_prefixList_shift x 1, φ.evalSeq_prependWord]
      rcases (by omega : x 0 = 0 ∨ x 0 = 1) with hx0 | hx0
      · simp [hx0, prefixList_succ, BinSubst.word_zero]
      · simp [hx0, prefixList_succ, BinSubst.word_one]
  have hdim_lhs : dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b)) = 0 := by
    have hsub : doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b) ⊆
        {doubleBaseSubstOffset q₀ q₁ φ.w0} := by
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      rw [mem_singleton_iff,
        doubleBaseEval_subst_eq hq0_gt1 hq1_gt1 (by simp [φ]) (by simp [φ]) hstep x, hslope0,
        zero_mul, add_zero]
    exact le_antisymm
      ((dimH_mono hsub).trans_eq (Set.Subsingleton.dimH_zero subsingleton_singleton)) zero_le
  have hdim_rhs : 0 < dimH (doubleBaseEval (doubleBaseSubstBase q₀ q₁ φ.w0)
      (doubleBaseSubstBase q₀ q₁ φ.w1) '' holeShift a b) := by
    have hq'0 : 1 < doubleBaseSubstBase q₀ q₁ φ.w0 :=
      one_lt_doubleBaseSubstBase hq0_gt1 hq1_gt1 (by simp [φ])
    have hq'1 : 1 < doubleBaseSubstBase q₀ q₁ φ.w1 :=
      one_lt_doubleBaseSubstBase hq0_gt1 hq1_gt1 (by simp [φ])
    have hpos_real := holeDim_prependWord_0_oneSeq_1_zeroSeq_pos hq'0 hq'1
    rw [holeDim_def] at hpos_real
    change 0 < (dimH (doubleBaseEval (doubleBaseSubstBase q₀ q₁ φ.w0)
      (doubleBaseSubstBase q₀ q₁ φ.w1) '' holeShift a b)).toReal at hpos_real
    exact (ENNReal.toReal_pos_iff.mp hpos_real).1
  exact ⟨hq0_gt1, hq1_gt1, hslope0, hdim_lhs, hdim_rhs⟩

end Papers.arxiv_2509_04227

