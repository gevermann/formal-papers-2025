module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2506_18409.OmegaUnit
public import Papers.arxiv_2506_18409.Preliminaries

import Mathlib.Topology.Algebra.Order.Field

/-!
# Formalization Notes Witnesses

This module provides compiling counterexamples on genuine carriers (real sequences, `OmegaUnit`
functions, `Real.log`, the golden ratio `Real.goldenRatio`, and real matrices via
`Matrix.toEuclideanCLM` and `Matrix.PosDef`) for verified mathematical discrepancies in
Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`,
`sequenceresultsjdea_corrected_arxiv.tex`).

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero custom
axioms).

## Main declarations

* `Papers.arxiv_2506_18409.erratum_existence_counterexample` — explicit counterexample showing
  Lemma `existence` and the construction in Proposition `monfun` fail to yield a useful sequence
  because `α_k(0) = 0` is omitted.
* `Papers.arxiv_2506_18409.erratum_prop_monfun_never_useful` — universal proof that the formula
  `α_k(x) = x / (k + 1) + a` never yields a useful sequence for any `u` and any affine parameters
  satisfying Theorem `funatt`.
* `Papers.arxiv_2506_18409.erratum_faussexam_zero_not_strictMono` — witness showing the
  formula in Example `faussexam` (and Proposition `nonemptyfun`(1)) is identically zero at indices
  where `u_k = 0`, hence not strictly monotone on `[0, 1]`.
* `Papers.arxiv_2506_18409.erratum_algorithms_skip_argmax` — witness showing Algorithm 1
  (`algomaingen`, with `algomaindec` commented out in v2, entering the second loop directly at
  `k = 0` when `mon(h, β) = 0`) skips `k ∈ Argmax(u)` when `vmax < u_k` is nested inside
  `k ∈ S(u, h)`.
* `Papers.arxiv_2506_18409.erratum_simpleRatio_constG_factorial` — witness for Subsection 4.1
  showing at `a = 2, n = 0` that the exact value of `Fu(0, {g}, {β})` is strictly smaller than
  (hence `≠`) the displayed formula with `a!` in place of `n!`.
* `Papers.arxiv_2506_18409.erratum_logistic_useful_at_zero` — witness showing `h(x) = r/4 + x`
  can be useful at `k = 0` when `y_0 > r/4` (e.g., `r = 2`, `y_0 = 3/4`).
* `Papers.arxiv_2506_18409.erratum_fibonacci_u0_zero_pole` — witness showing the `u_0 = 0`
  Fibonacci upper-bound function has a vanishing denominator at `x = 1` and diverges to `+∞` as
  `x → 1⁻`.
* `Papers.arxiv_2506_18409.erratum_lyapunov_resSet_nilpotent` — witness for Subsection 4.5.1
  showing a nonzero nilpotent matrix `A` with `A ^ 2 = 0` and discrete Lyapunov solution
  `P ∈ L_A` satisfies `‖A ^ 2‖_2^2 = 0`, refuting `ν_k > 0` for all `k` and `S(ν, h_P) = ℕ`.
* `Papers.arxiv_2506_18409.erratum_linear_table_small_lambda` and
  `Papers.arxiv_2506_18409.erratum_linear_table_small_lambda_any_dim` — witnesses showing
  `||A_λ||_2^2 ≥ 1 + λ^2 > 1` for `λ ≠ 0` (`d ≥ 2`), contradicting the `K_z^s = 0`, `max = 1`
  table entries at `λ = 0.1` and `λ = 0.25`.

## Source correspondence

* Section 3.1 & 3.2, Example `faussexam` & Prop. `nonemptyfun`(1) —
  `erratum_faussexam_zero_not_strictMono`.
* Section 3.2, Lemma `existence` & Prop. `monfun` — `erratum_existence_counterexample`,
  `erratum_prop_monfun_never_useful`.
* Section 3.4, Algorithm `algomaingen` — `erratum_algorithms_skip_argmax`.
* Section 4.1, constant upper bound `Fu(n, {g}, {β})` — `erratum_simpleRatio_constG_factorial`.
* Section 4.2, Logistic upper bound `h(x) = r/4 + x` — `erratum_logistic_useful_at_zero`.
* Section 4.3, Fibonacci `u_0 = 0` upper bound — `erratum_fibonacci_u0_zero_pole`.
* Section 4.5.1, Lyapunov residual set `S(ν, h_P)` — `erratum_lyapunov_resSet_nilpotent`.
* Section 4.5.2, Table `smallbenchs` at `λ = 0.1, 0.25` — `erratum_linear_table_small_lambda`,
  `erratum_linear_table_small_lambda_any_dim`.

## Formalization notes

All items are documented under `## Formalization Notes` in `Papers/arxiv_2506_18409/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

open Filter Set
open scoped Matrix Topology

/-! ### Section 3.2: Lemma `existence` and Proposition `monfun` -/

private theorem seqLimsup_eq_zero_of_eventually_zero {u : ℕ → ℝ}
    (hu : ∀ᶠ k in atTop, u k = 0) : seqLimsup u = (0 : EReal) := by
  have heq : (fun k ↦ (u k : EReal)) =ᶠ[atTop] fun _ ↦ (0 : EReal) := by
    filter_upwards [hu] with k hk
    simp [hk]
  rw [seqLimsup_def, Filter.limsup_congr heq, Filter.limsup_const]

/-- Counterexample showing that the hypotheses of the non-constant existence lemma (without
`α_k(0) = 0`) and the explicit sequence `α_k(x) = x / (k + 1) + a` fail to produce a useful
upper-bound pair. -/
theorem erratum_existence_counterexample :
    let u : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    let a : ℝ := 1
    let b : ℝ := 1 / 2
    let c : ℝ := 1 / 2
    let γ : ℕ → ℝ := fun k ↦ min (c + 1 / ((k : ℝ) + 1)) ((seqSupReal u + c) / 2)
    let β : ℕ → ℝ := fun k ↦ min (b + 1 / ((k : ℝ) + 1)) ((b + 1) / 2)
    let α : ℕ → OmegaUnit := fun k ↦
      OmegaUnit.ofRealFun (fun x ↦ x / ((k : ℝ) + 1) + a)
        (fun _ _ _ _ hxy ↦ by dsimp; gcongr)
        ((continuous_id.div_const ((k : ℝ) + 1)).add continuous_const).continuousOn
    let h : ℕ → OmegaUnit := fun k ↦
      OmegaUnit.ofRealFun (fun x ↦ x / ((k : ℝ) + 1) + a + γ k)
        (fun _ _ _ _ hxy ↦ by dsimp; gcongr)
        (((continuous_id.div_const ((k : ℝ) + 1)).add continuous_const).add
          continuous_const).continuousOn
    u ∈ LambdaSet ∧
      (rStrictSet u).Nonempty ∧
      ksNat u = 1 ∧
      0 < a ∧
      b ∈ Set.Ioo 0 1 ∧
      {k : ℕ | c < u k}.Nonempty ∧
      (∀ k : ℕ, u k ≤ a * b ^ k + c) ∧
      u (ksNat u) = a * b ^ ksNat u + c ∧
      Antitone γ ∧
      (∀ k : ℕ, γ k ∈ Set.Ioo c (seqSupReal u)) ∧
      Antitone β ∧
      (∀ k : ℕ, β k ∈ Set.Ico b 1) ∧
      Antitone α ∧
      (∀ k : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, a ≤ α k ⟨x, hx⟩ / x) ∧
      Antitone h ∧
      (∀ k : ℕ, ∀ hk : (β k) ^ k ∈ Set.Icc (0 : ℝ) 1, u k ≤ h k ⟨(β k) ^ k, hk⟩) ∧
      ∀ k : ℕ, u k < (h k).atZero := by
  intro u a b c γ β α h
  have hle1 : ∀ k : ℕ, u k ≤ 1 := by
    intro k
    dsimp [u]
    split_ifs <;> norm_num
  have hu_mem : u ∈ LambdaSet :=
    mem_lambdaSet_iff_bddAbove.mpr ⟨1, Set.forall_mem_range.mpr hle1⟩
  have hsup_real : seqSupReal u = 1 := by
    apply le_antisymm (seqSupReal_le hle1)
    have h1 := le_seqSupReal hu_mem 1
    simpa [u] using h1
  have hlim0 : seqLimsup u = (0 : EReal) := by
    refine seqLimsup_eq_zero_of_eventually_zero ?_
    refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hk1 : k ≠ 1 := by omega
    simp [u, hk1]
  have hrs : (rStrictSet u).Nonempty := by
    refine ⟨1, ?_⟩
    rw [mem_rStrictSet_iff, hlim0]
    simp [u]
  have hdelta1 : 1 ∈ deltaStrictSet u := by
    rw [mem_deltaStrictSet_iff]
    have hpre : ((1 : ℝ) : EReal) ≤ ⨆ j : Fin 2, (u j : EReal) := by
      have := le_iSup (fun j : Fin 2 ↦ (u j : EReal)) ⟨1, by omega⟩
      simpa [u] using this
    have htail : ⨆ j : {j : ℕ // 1 < j}, (u j : EReal) ≤ (0 : EReal) := by
      refine iSup_le fun j ↦ ?_
      have hj1 : j.1 ≠ 1 := by omega
      simp [u, hj1]
    exact lt_of_le_of_lt htail (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr zero_lt_one) hpre)
  have hdelta0 : 0 ∉ deltaStrictSet u := by
    rw [mem_deltaStrictSet_iff, not_lt]
    have hpre : (⨆ j : Fin 1, (u j : EReal)) ≤ (0 : EReal) := by
      refine iSup_le fun j ↦ ?_
      simp [u]
    have htail : ((1 : ℝ) : EReal) ≤ ⨆ j : {j : ℕ // 0 < j}, (u j : EReal) := by
      have := le_iSup (fun j : {j : ℕ // 0 < j} ↦ (u j : EReal)) ⟨1, Nat.zero_lt_one⟩
      simpa [u] using this
    exact hpre.trans ((EReal.coe_le_coe_iff.mpr zero_le_one).trans htail)
  have hks : ksNat u = 1 := by
    apply le_antisymm
    · exact Nat.sInf_le hdelta1
    · refine le_csInf ⟨1, hdelta1⟩ fun k hk ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact False.elim (hdelta0 hk)
      · exact hkpos
  have ha_val : a = 1 := rfl
  have hb_val : b = 1 / 2 := rfl
  have hc_val : c = 1 / 2 := rfl
  have ha_pos : 0 < a := by norm_num [ha_val]
  have hb_mem : b ∈ Set.Ioo 0 1 := by norm_num [hb_val]
  have hc_ne : {k : ℕ | c < u k}.Nonempty := ⟨1, by norm_num [u, hc_val]⟩
  have h_ub : ∀ k : ℕ, u k ≤ a * b ^ k + c := by
    intro k
    have hpow_nonneg : 0 ≤ b ^ k := pow_nonneg (by norm_num [hb_val]) k
    dsimp [u]
    split_ifs with hk
    · subst hk
      norm_num [ha_val, hb_val, hc_val]
    · rw [ha_val, hc_val]
      linarith
  have h_att : u (ksNat u) = a * b ^ ksNat u + c := by
    rw [hks]
    norm_num [u, ha_val, hb_val, hc_val]
  have hγ_anti : Antitone γ := by
    intro i j hij
    dsimp [γ]
    refine min_le_min ?_ le_rfl
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    gcongr
  have hγ_mem : ∀ k : ℕ, γ k ∈ Set.Ioo c (seqSupReal u) := by
    intro k
    dsimp [γ]
    rw [hsup_real, hc_val]
    have hpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    refine ⟨lt_min (by linarith) (by norm_num), ?_⟩
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hβ_anti : Antitone β := by
    intro i j hij
    dsimp [β]
    refine min_le_min ?_ le_rfl
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    gcongr
  have hβ_mem : ∀ k : ℕ, β k ∈ Set.Ico b 1 := by
    intro k
    rw [hb_val]
    have hpos : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    refine ⟨le_min (by linarith) (by norm_num), ?_⟩
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hα_anti : Antitone α := by
    intro i j hij x
    change x.1 / ((j : ℝ) + 1) + a ≤ x.1 / ((i : ℝ) + 1) + a
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hx0 : 0 ≤ x.1 := x.2.1
    gcongr
  have hα_slope : ∀ k : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, a ≤ α k ⟨x, hx⟩ / x := by
    intro k x hx hx'
    change a ≤ (x / ((k : ℝ) + 1) + a) / x
    have hxpos : 0 < x := hx.1
    have hxle : x ≤ 1 := hx.2
    rw [le_div_iff₀ hxpos, ha_val]
    have hnonneg : 0 ≤ x / ((k : ℝ) + 1) := div_nonneg hxpos.le (by positivity)
    linarith
  have hh_anti : Antitone h := by
    intro i j hij x
    change x.1 / ((j : ℝ) + 1) + a + γ j ≤ x.1 / ((i : ℝ) + 1) + a + γ i
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hx0 : 0 ≤ x.1 := x.2.1
    have hγle : γ j ≤ γ i := hγ_anti hij
    gcongr
  have hh_ub : ∀ k : ℕ, ∀ hk : (β k) ^ k ∈ Set.Icc (0 : ℝ) 1, u k ≤ h k ⟨(β k) ^ k, hk⟩ := by
    intro k hk
    change u k ≤ (β k) ^ k / ((k : ℝ) + 1) + a + γ k
    have hpow_nonneg : 0 ≤ (β k) ^ k / ((k : ℝ) + 1) := div_nonneg hk.1 (by positivity)
    have hγ_gt : c < γ k := (hγ_mem k).1
    have hle_sup : u k ≤ 1 := hle1 k
    rw [ha_val]
    rw [hc_val] at hγ_gt
    linarith
  have hh_not_useful : ∀ k : ℕ, u k < (h k).atZero := by
    intro k
    have h0 : (h k).atZero = a + γ k := by
      change (0 : ℝ) / ((k : ℝ) + 1) + a + γ k = a + γ k
      ring
    have hγ_gt : c < γ k := (hγ_mem k).1
    have hle_sup : u k ≤ 1 := hle1 k
    rw [h0, ha_val]
    rw [hc_val] at hγ_gt
    linarith
  exact ⟨hu_mem, hrs, hks, ha_pos, hb_mem, hc_ne, h_ub, h_att, hγ_anti, hγ_mem, hβ_anti,
    hβ_mem, hα_anti, hα_slope, hh_anti, hh_ub, hh_not_useful⟩

/-- Universal failure of the `α_k(x) = x / (k + 1) + a` construction: for every bounded-above
sequence `u` with `rStrictSet u` nonempty, every affine parameter triple `(a, b, c)` satisfying
`u (ksNat u) = a * b ^ ksNat u + c` with `a > 0` and `b ∈ (0, 1)`, and every sequence `γ_k > c`,
any `h_k` with `h_k(0) = a + γ_k` satisfies `u_k < h_k(0)` for all `k`, so `h` is never useful. -/
theorem erratum_prop_monfun_never_useful {u : ℕ → ℝ} (hu : u ∈ LambdaSet)
    (hrs : (rStrictSet u).Nonempty) {a b c : ℝ} (ha : 0 < a) (hb : b ∈ Set.Ioo 0 1)
    (hatt : u (ksNat u) = a * b ^ ksNat u + c) {γ : ℕ → ℝ} (hγ : ∀ k, c < γ k)
    {h : ℕ → OmegaUnit} (hh0 : ∀ k, (h k).atZero = a + γ k) :
    ∀ k : ℕ, u k < (h k).atZero := by
  intro k
  have hds : (deltaStrictSet u).Nonempty :=
    (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu).mpr hrs
  have hks_arg : ksNat u ∈ argmaxSet u := (ksInf_eq_greatest_argmaxSet hu hds).1
  rw [mem_argmaxSet_iff, ← coe_seqSupReal hu, EReal.coe_eq_coe_iff] at hks_arg
  have hpow_le : b ^ ksNat u ≤ 1 := pow_le_one₀ hb.1.le hb.2.le
  have hmul_le : a * b ^ ksNat u ≤ a := mul_le_of_le_one_right ha.le hpow_le
  have hsup_le : seqSupReal u ≤ a + c := by linarith
  have huk_le : u k ≤ seqSupReal u := le_seqSupReal hu k
  rw [hh0 k]
  linarith [hγ k]

/-! ### Section 3.1 & 3.2: Example `faussexam` and Proposition `nonemptyfun` -/

/-- Witness showing that the formula `h_k(x) = ((|u_k| + 1) / (|u_k| + 1 / 2))^k * |u_k| * x`
is identically zero at `k = 0` when `u_0 = 0`, even when `0 < seqSupReal u`, and therefore fails to
be strictly monotone on `[0, 1]`. -/
theorem erratum_faussexam_zero_not_strictMono :
    let u : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    0 < seqSupReal u ∧
      (∀ x : ℝ, ((|u 0| + 1) / (|u 0| + 1 / 2)) ^ 0 * |u 0| * x = 0) ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ ((|u 0| + 1) / (|u 0| + 1 / 2)) ^ 0 * |u 0| * x)
        (Set.Icc 0 1) := by
  intro u
  have hle1 : ∀ k : ℕ, u k ≤ 1 := by
    intro k
    dsimp [u]
    split_ifs <;> norm_num
  have hu_mem : u ∈ LambdaSet :=
    mem_lambdaSet_iff_bddAbove.mpr ⟨1, Set.forall_mem_range.mpr hle1⟩
  have hsup_pos : 0 < seqSupReal u := by
    have h1 := le_seqSupReal hu_mem 1
    dsimp [u] at h1
    linarith
  have hzero : ∀ x : ℝ, ((|u 0| + 1) / (|u 0| + 1 / 2)) ^ 0 * |u 0| * x = 0 := by
    intro x
    simp [u]
  refine ⟨hsup_pos, hzero, fun hm ↦ ?_⟩
  have hlt := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  dsimp only at hlt
  rw [hzero 0, hzero 1] at hlt
  exact (lt_irrefl (0 : ℝ)) hlt

/-! ### Section 3.4: Algorithm `algomaingen` -/

/-- Witness showing that nesting the maximum update `if vmax < u_k` inside `if k ∈ S(u, h)` in
Algorithm `algomaingen` (`algomaindec` is commented out in v2, and `algomaingen` enters the second
loop directly at `k = 0` when `mon(h, β) = 0`) can skip the unique maximizer of `u`: for
`u = (0, 2, 1, 0, ...)` and the decreasing useful pair `(h, β)`, the unique maximizer `k = 1`
satisfies `u_1 = h_1(0)`, so every `k ∈ S(u, h)` has `u_k < seqSupReal u`. -/
theorem erratum_algorithms_skip_argmax :
    let u : ℕ → ℝ := fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let hFun : ℕ → ℝ → ℝ := fun k x ↦
      if k ≤ 1 then 3 * x + 2 else if k = 2 then 4 * x + 1 / 2 else 4 * x
    let h : ℕ → OmegaUnit := fun k ↦
      OmegaUnit.ofRealFun (hFun k)
        (fun x _ y _ hxy ↦ by
          dsimp [hFun]
          split_ifs <;> linarith)
        (by
          dsimp [hFun]
          split_ifs <;> fun_prop)
    u ∈ LambdaSet ∧
      (rStrictSet u).Nonempty ∧
      seqSupReal u = 2 ∧
      argmaxSet u = {1} ∧
      kNat u = 1 ∧
      ksNat u = 1 ∧
      Antitone h ∧
      Antitone β ∧
      (∀ k : ℕ, β k ∈ Set.Ioo 0 1) ∧
      (∀ k : ℕ, ∀ hk : (β k) ^ k ∈ Set.Icc (0 : ℝ) 1, u k ≤ h k ⟨(β k) ^ k, hk⟩) ∧
      2 ∈ {k : ℕ | (h k).atZero < u k} ∧
      (∀ k : ℕ, (h k).atZero < u k → k = 2 ∧ u k < seqSupReal u) := by
  intro u β hFun h
  have hle2 : ∀ k : ℕ, u k ≤ 2 := by
    intro k
    dsimp [u]
    split_ifs <;> norm_num
  have hu_mem : u ∈ LambdaSet :=
    mem_lambdaSet_iff_bddAbove.mpr ⟨2, Set.forall_mem_range.mpr hle2⟩
  have hsup_real : seqSupReal u = 2 := by
    apply le_antisymm (seqSupReal_le hle2)
    simpa [u] using le_seqSupReal hu_mem 1
  have hlim0 : seqLimsup u = (0 : EReal) := by
    refine seqLimsup_eq_zero_of_eventually_zero ?_
    refine Filter.eventually_atTop.mpr ⟨3, fun k hk ↦ ?_⟩
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    simp [u, hk1, hk2]
  have hrs : (rStrictSet u).Nonempty := by
    refine ⟨1, ?_⟩
    rw [mem_rStrictSet_iff, hlim0]
    simp [u]
  have harg : argmaxSet u = {1} := by
    ext k
    rw [mem_argmaxSet_iff, ← coe_seqSupReal hu_mem, EReal.coe_eq_coe_iff, hsup_real,
      Set.mem_singleton_iff]
    dsimp [u]
    split_ifs with h1 h2
    · simp [h1]
    · constructor
      · intro heq
        norm_num at heq
      · intro hk
        exact False.elim (h1 hk)
    · constructor
      · intro heq
        norm_num at heq
      · intro hk
        exact False.elim (h1 hk)
  have hk_eq : kNat u = 1 := by
    have hds : (deltaStrictSet u).Nonempty :=
      (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu_mem).mpr hrs
    have harg_ne : (argmaxSet u).Nonempty := ⟨1, by simp [harg]⟩
    have hd_ne : (deltaSet u).Nonempty :=
      (argmaxSet_nonempty_iff_deltaSet_nonempty hu_mem).mp harg_ne
    have hinf := kInf_eq_sInf_argmaxSet hu_mem
    rw [← coe_kNat_eq_kInf hd_ne, harg, Set.image_singleton, sInf_singleton] at hinf
    exact_mod_cast hinf
  have hks_eq : ksNat u = 1 := by
    have hds : (deltaStrictSet u).Nonempty :=
      (deltaStrictSet_nonempty_iff_rStrictSet_nonempty hu_mem).mpr hrs
    have hgr := ksInf_eq_greatest_argmaxSet hu_mem hds
    have hmem : ksNat u ∈ ({1} : Set ℕ) := harg ▸ hgr.1
    simpa using hmem
  have hh_anti : Antitone h := by
    intro i j hij x
    change hFun j x.1 ≤ hFun i x.1
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    dsimp [hFun]
    split_ifs with hj1 hj2 hi1 hi2 <;> try omega
    all_goals linarith
  have hβ_anti : Antitone β := fun _ _ _ ↦ le_rfl
  have hβ_mem : ∀ k : ℕ, β k ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hh_ub : ∀ k : ℕ, ∀ hk : (β k) ^ k ∈ Set.Icc (0 : ℝ) 1, u k ≤ h k ⟨(β k) ^ k, hk⟩ := by
    intro k hk
    change u k ≤ hFun k ((1 / 2 : ℝ) ^ k)
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num [u, hFun]
    · rcases eq_or_ne k 1 with rfl | hk1
      · norm_num [u, hFun]
      · rcases eq_or_ne k 2 with rfl | hk2
        · norm_num [u, hFun]
        · have hk3 : ¬ k ≤ 1 := by omega
          dsimp [u, hFun]
          rw [ite_eq_right (fun h ↦ absurd h hk1), ite_eq_right (fun h ↦ absurd h hk2),
            ite_eq_right (fun h ↦ absurd h hk3), ite_eq_right (fun h ↦ absurd h hk2)]
          positivity
  have h2_mem : 2 ∈ {k : ℕ | (h k).atZero < u k} := by
    change hFun 2 0 < u 2
    norm_num [u, hFun]
  have hskip : ∀ k : ℕ, (h k).atZero < u k → k = 2 ∧ u k < seqSupReal u := by
    intro k hk
    change hFun k 0 < u k at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num [u, hFun] at hk
    · rcases eq_or_ne k 1 with rfl | hk1
      · norm_num [u, hFun] at hk
      · rcases eq_or_ne k 2 with rfl | hk2
        · exact ⟨rfl, by norm_num [u, hsup_real]⟩
        · have hk3 : ¬ k ≤ 1 := by omega
          dsimp [u, hFun] at hk
          rw [ite_eq_right (fun h ↦ absurd h hk3), ite_eq_right (fun h ↦ absurd h hk2),
            ite_eq_right (fun h ↦ absurd h hk1), ite_eq_right (fun h ↦ absurd h hk2)] at hk
          linarith
  exact ⟨hu_mem, hrs, hsup_real, harg, hk_eq, hks_eq, hh_anti, hβ_anti, hβ_mem, hh_ub, h2_mem,
    hskip⟩

/-! ### Section 4.1: Factorial denominator in constant upper-bound display -/

/-- Witness for Subsection 4.1: at `a = 2` and `n = 0`, the exact value of
`Fu(0, {g}, {β})` uses `0!` in the denominator and is strictly smaller than (hence `≠`) the
displayed expression printing `a!` in place of `n!`. -/
theorem erratum_simpleRatio_constG_factorial :
    let exactVal : ℝ :=
      Real.log ((2 : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) * (2 + 1) ^ 2)) /
        Real.log ((2 : ℝ) / (2 + 1))
    let displayedVal : ℝ :=
      Real.log ((2 : ℝ) ^ 0 / ((Nat.factorial 2 : ℝ) * (2 + 1) ^ 2)) /
        Real.log ((2 : ℝ) / (2 + 1))
    exactVal < displayedVal ∧ exactVal ≠ displayedVal := by
  intro exactVal displayedVal
  have hden_neg : Real.log ((2 : ℝ) / (2 + 1)) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hnum_lt :
      Real.log ((2 : ℝ) ^ 0 / ((Nat.factorial 2 : ℝ) * (2 + 1) ^ 2)) <
        Real.log ((2 : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) * (2 + 1) ^ 2)) := by
    refine Real.log_lt_log ?_ ?_
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
  have hlt : exactVal < displayedVal := by
    dsimp [exactVal, displayedVal]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right hnum_lt (inv_lt_zero.mpr hden_neg)
  exact ⟨hlt, hlt.ne⟩

/-! ### Section 4.2: Logistic sequence upper bound `h(x) = r/4 + x` -/

/-- Logistic map sequence `y_{n+1} = r y_n (1 - y_n)` initialized at `y0`. -/
def logisticSeq (r y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | n + 1 => r * logisticSeq r y0 n * (1 - logisticSeq r y0 n)

/-- Definition lemma for `logisticSeq` at index `0`. -/
@[simp, grind =]
theorem logisticSeq_zero (r y0 : ℝ) : logisticSeq r y0 0 = y0 :=
  rfl

/-- Recurrence equation for `logisticSeq`. -/
@[simp, grind =]
theorem logisticSeq_succ (r y0 : ℝ) (n : ℕ) :
    logisticSeq r y0 (n + 1) = r * logisticSeq r y0 n * (1 - logisticSeq r y0 n) :=
  rfl

/-- Witness showing that for `r = 2`, `y_0 = 3 / 4`, and `β = 1 / 2`, the constant upper-bound
function `h(x) = r / 4 + x` satisfies `y_k ≤ h(β^k)` for all `k` yet `h(0) = 1 / 2 < 3 / 4 = y_0`,
so `h` is actually useful at `k = 0`. -/
theorem erratum_logistic_useful_at_zero :
    let r : ℝ := 2
    let y0 : ℝ := 3 / 4
    let y : ℕ → ℝ := logisticSeq r y0
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let h : ℕ → OmegaUnit := fun _ ↦
      OmegaUnit.ofRealFun (fun x ↦ r / 4 + x)
        (fun _ _ _ _ hxy ↦ by dsimp; linarith)
        (continuous_const.add continuous_id).continuousOn
    r ∈ Set.Ioc (0 : ℝ) 4 ∧
      y0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      y ∈ LambdaSet ∧
      (∀ k : ℕ, ∀ hk : (β k) ^ k ∈ Set.Icc (0 : ℝ) 1, y k ≤ h k ⟨(β k) ^ k, hk⟩) ∧
      (h 0).atZero < y 0 := by
  intro r y0 y β h
  have hr_val : r = 2 := rfl
  have hy0_val : y0 = 3 / 4 := rfl
  have hle_quarter : ∀ n : ℕ, y (n + 1) ≤ r / 4 := by
    intro n
    dsimp [y]
    have hsq : 0 ≤ (logisticSeq r y0 n - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith [hr_val]
  have hle_y0 : ∀ k : ℕ, y k ≤ y0 := by
    intro k
    cases k with
    | zero => rfl
    | succ n =>
      have h1 := hle_quarter n
      have h2 : r / 4 ≤ y0 := by norm_num [hr_val, hy0_val]
      exact h1.trans h2
  have hy_mem : y ∈ LambdaSet :=
    mem_lambdaSet_iff_bddAbove.mpr ⟨y0, Set.forall_mem_range.mpr hle_y0⟩
  have h_ub : ∀ k : ℕ, ∀ hk : (β k) ^ k ∈ Set.Icc (0 : ℝ) 1, y k ≤ h k ⟨(β k) ^ k, hk⟩ := by
    intro k hk
    change y k ≤ r / 4 + (β k) ^ k
    cases k with
    | zero =>
      dsimp [y, β]
      norm_num [hr_val, hy0_val]
    | succ n =>
      have h1 := hle_quarter n
      have hpow : 0 ≤ (β (n + 1)) ^ (n + 1) := by positivity
      linarith
  have h0_lt : (h 0).atZero < y 0 := by
    change r / 4 + 0 < y0
    norm_num [hr_val, hy0_val]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hy_mem, h_ub, h0_lt⟩

/-! ### Section 4.3: Fibonacci ratio formulas -/

/-- Fibonacci recurrence sequence initialized at `(u0, u1)`. -/
def fibSeq (u0 u1 : ℝ) : ℕ → ℝ
  | 0 => u0
  | 1 => u1
  | n + 2 => fibSeq u0 u1 (n + 1) + fibSeq u0 u1 n

/-- Definition lemma for `fibSeq` at index `0`. -/
@[simp, grind =]
theorem fibSeq_zero (u0 u1 : ℝ) : fibSeq u0 u1 0 = u0 :=
  rfl

/-- Definition lemma for `fibSeq` at index `1`. -/
@[simp, grind =]
theorem fibSeq_one (u0 u1 : ℝ) : fibSeq u0 u1 1 = u1 :=
  rfl

/-- Recurrence equation for `fibSeq`. -/
@[simp, grind =]
theorem fibSeq_add_two (u0 u1 : ℝ) (n : ℕ) :
    fibSeq u0 u1 (n + 2) = fibSeq u0 u1 (n + 1) + fibSeq u0 u1 n :=
  rfl

/-- Witness showing that for `u_0 = 0, u_1 = 1`, the Fibonacci ratio upper-bound formula
`h(x) = φ (1 - (B φ^{-2} + B) / (A x^{-1} + B))` has a zero denominator at `x = 1` and diverges
to `+∞` as `x → 1⁻`, so it cannot extend continuously to `[0, 1]`. -/
theorem erratum_fibonacci_u0_zero_pole :
    let φ : ℝ := Real.goldenRatio
    let A : ℝ := φ / (1 + φ ^ 2)
    let B : ℝ := -φ / (1 + φ ^ 2)
    let f : ℝ → ℝ := fun x ↦ φ * (1 - (B * φ ^ (-2 : ℤ) + B) / (A * x⁻¹ + B))
    A * (1 : ℝ)⁻¹ + B = 0 ∧
      Tendsto f (nhdsWithin 1 (Set.Iio 1)) atTop ∧
      ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = f x := by
  intro φ A B f
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hB_eq : B = -A := by
    dsimp [A, B]
    ring
  have hzero : A * (1 : ℝ)⁻¹ + B = 0 := by
    rw [inv_one, hB_eq]
    ring
  have hden_tendsto_nhds :
      Tendsto (fun x : ℝ ↦ A * x⁻¹ + B) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ A * x⁻¹ + B) 1 :=
      (continuousAt_const.mul (continuousAt_inv₀ one_ne_zero)).add continuousAt_const
    have hAB : A + B = 0 := by simpa using hzero
    have h1 : Tendsto (fun x : ℝ ↦ A * x⁻¹ + B) (𝓝 1) (𝓝 0) := by
      simpa [hAB] using hcont.tendsto
    exact h1.mono_left nhdsWithin_le_nhds
  have hden_pos_ev : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < A * x⁻¹ + B := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    filter_upwards [hIoo] with x hx
    have h1x : 1 < x⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2
    rw [hB_eq]
    nlinarith
  have hden_nhdsGT :
      Tendsto (fun x : ℝ ↦ A * x⁻¹ + B) (nhdsWithin 1 (Set.Iio 1)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_tendsto_nhds hden_pos_ev
  have hinv_atTop : Tendsto (fun x : ℝ ↦ (A * x⁻¹ + B)⁻¹) (nhdsWithin 1 (Set.Iio 1)) atTop :=
    hden_nhdsGT.inv_tendsto_nhdsGT_zero
  have hnum_pos : 0 < -(B * φ ^ (-2 : ℤ) + B) := by
    rw [hB_eq]
    have hφ2_pos : 0 < φ ^ (-2 : ℤ) := zpow_pos hφ_pos (-2)
    nlinarith
  have hc_pos : 0 < φ * -(B * φ ^ (-2 : ℤ) + B) := mul_pos hφ_pos hnum_pos
  have hf_eq : f = fun x : ℝ ↦ φ + (φ * -(B * φ ^ (-2 : ℤ) + B)) * (A * x⁻¹ + B)⁻¹ := by
    ext x
    dsimp [f]
    ring
  have hf_atTop : Tendsto f (nhdsWithin 1 (Set.Iio 1)) atTop := by
    rw [hf_eq]
    exact tendsto_const_nhds.add_atTop (hinv_atTop.const_mul_atTop hc_pos)
  refine ⟨hzero, hf_atTop, ?_⟩
  rintro ⟨g, hg_cont, hg_eq⟩
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have hg_atTop : Tendsto g (nhdsWithin 1 (Set.Iio 1)) atTop := by
    refine hf_atTop.congr' ?_
    filter_upwards [hIoo] with x hx
    exact (hg_eq x hx).symm
  have hg_nhds : Tendsto g (nhdsWithin 1 (Set.Iio 1)) (𝓝 (g 1)) := by
    have hc1 := hg_cont 1 ⟨zero_le_one, le_rfl⟩
    have hIco : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
      filter_upwards [hIoo] with x hx
      exact ⟨hx.1.le, hx.2⟩
    refine hc1.tendsto.mono_left (le_inf ?_ ?_)
    · exact nhdsWithin_le_nhds
    · exact le_principal_iff.mpr (by
        filter_upwards [hIco] with x hx
        exact ⟨hx.1, hx.2.le⟩)
  have hbd : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), g x < g 1 + 1 :=
    hg_nhds.eventually (gt_mem_nhds (lt_add_one (g 1)))
  have hge : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), g 1 + 1 ≤ g x :=
    hg_atTop.eventually (eventually_ge_atTop (g 1 + 1))
  have hbot : ∀ᶠ _ in nhdsWithin (1 : ℝ) (Set.Iio 1), False := by
    filter_upwards [hbd, hge] with x h1 h2
    linarith
  have hneBot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Iio]
      exact le_rfl)
  exact hneBot.ne (empty_mem_iff_bot.mp hbot)

/-! ### Section 4.5.1: Residual set `S(ν, h_P)` for nilpotent matrices -/

private theorem posDef_diag2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have herm : (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos herm fun x hx ↦ ?_
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ ((!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
      a * x 0 ^ 2 + b * x 1 ^ 2 := by
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hquad]
  rcases hx_ne with h0 | h1
  · have : 0 < a * x 0 ^ 2 := mul_pos ha (sq_pos_of_ne_zero h0)
    linarith [mul_nonneg hb.le (sq_nonneg (x 1))]
  · have : 0 < b * x 1 ^ 2 := mul_pos hb (sq_pos_of_ne_zero h1)
    linarith [mul_nonneg ha.le (sq_nonneg (x 0))]

/-- Witness for Subsection 4.5.1: for the nonzero nilpotent matrix `A = !![0, 1; 0, 0]` and the
Lyapunov solution `P = !![1, 0; 0, 2] ∈ L_A`, we have `A ^ 2 = 0` and `‖A ^ 2‖_2^2 = 0`,
refuting the claim that `ν_k = ‖A ^ k‖_2^2 > 0` for all `k ∈ ℕ` and `S(ν, h_P) = ℕ`. -/
theorem erratum_lyapunov_resSet_nilpotent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    A ≠ 0 ∧ A ^ 2 = 0 ∧ P.PosDef ∧ (P - Aᵀ * P * A).PosDef ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ 2)‖ ^ 2 = 0 := by
  intro A P
  have hA_ne : A ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  have hA_sq : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_pos : P.PosDef := posDef_diag2 zero_lt_one zero_lt_two
  have hM_eq : P - Aᵀ * P * A = !![(1 : ℝ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hM_pos : (P - Aᵀ * P * A).PosDef := by
    rw [hM_eq]
    exact posDef_diag2 zero_lt_one zero_lt_one
  have hnorm_zero : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ 2)‖ ^ 2 = 0 := by
    rw [hA_sq, map_zero, norm_zero, sq, mul_zero]
  exact ⟨hA_ne, hA_sq, hP_pos, hM_pos, hnorm_zero⟩

/-! ### Section 4.5.2: Numerical table entries at `λ = 0.1` and `λ = 0.25` -/

private theorem two_mul_norm_vec_one :
    ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))]

private theorem linear_example_pow_eq (l : ℝ) (k : ℕ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![l, 1; 0, l]
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    A ^ (k + 1) = (l ^ (k + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (((k : ℝ) + 1) * l ^ k) • U := by
  intro A U
  have hAU : A = l • (1 : Matrix (Fin 2) (Fin 2) ℝ) + U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, U]
  induction k with
  | zero =>
    simpa using hAU
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem nat_succ_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    linarith

private theorem linear_example_z1_ge (l : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![l, 1; 0, l]
    1 + l ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ 1)‖ ^ 2 := by
  intro A
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
  have he2 : ‖e2‖ = 1 := two_mul_norm_vec_one
  have hmul : A *ᵥ (![0, 1] : Fin 2 → ℝ) = ![1, l] := by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hvec_sq :
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ 1) e2‖ ^ 2 = 1 + l ^ 2 := by
    rw [pow_one]
    change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A (WithLp.toLp 2 ![0, 1])‖ ^ 2 = _
    rw [Matrix.toEuclideanCLM_toLp, hmul, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hop := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ 1)) e2
  rw [he2, mul_one] at hop
  have hop_sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hop
  linarith

private theorem linear_example_small_lambda_witness {l : ℝ} (hl_ne : l ≠ 0)
    (hl_bound : |l| ≤ 1 / 4) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![l, 1; 0, l]
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ k)‖ ^ 2
    z ∈ LambdaSet ∧
      (deltaStrictSet z).Nonempty ∧
      z 0 = 1 ∧
      1 + l ^ 2 ≤ z 1 ∧
      z 0 < z 1 ∧
      0 ∉ argmaxSet z ∧
      1 < seqSupReal z ∧
      ksNat z = 1 := by
  intro A z
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hU_norm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hx_eq : U *ᵥ (WithLp.ofLp x) = ![WithLp.ofLp x 1, 0] := by
      ext i
      fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hnorm1 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) U x‖ ^ 2 =
        ‖WithLp.ofLp x 1‖ ^ 2 := by
      have hx' : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
      conv_lhs => rw [hx']
      rw [Matrix.toEuclideanCLM_toLp, hx_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hnorm1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hz0 : z 0 = 1 := by
    dsimp [z]
    rw [pow_zero, map_one, norm_one, one_pow]
  have hz1_ge : 1 + l ^ 2 ≤ z 1 := linear_example_z1_ge l
  have hz0_lt : z 0 < z 1 := by
    have hl2_pos : 0 < l ^ 2 := sq_pos_of_ne_zero hl_ne
    linarith
  have htail_lt_one : ∀ k : ℕ, 2 ≤ k → z k < 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hpow_eq : A ^ (m + 1) = (l ^ (m + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (((m : ℝ) + 1) * l ^ m) • U := linear_example_pow_eq l m
    have hclm : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ (m + 1)) =
        (l ^ (m + 1)) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
          (((m : ℝ) + 1) * l ^ m) • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) U := by
      rw [hpow_eq, map_add, map_smul, map_smul, map_one]
    have hnorm_le : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ (m + 1))‖ ≤
        |l| ^ (m + 1) + ((m : ℝ) + 1) * |l| ^ m := by
      calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ (m + 1))‖
          ≤ ‖(l ^ (m + 1)) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ +
              ‖(((m : ℝ) + 1) * l ^ m) • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) U‖ := by
            rw [hclm]
            exact norm_add_le _ _
        _ ≤ |l| ^ (m + 1) * 1 + (((m : ℝ) + 1) * |l| ^ m) * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
              abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
            have hid : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
              ContinuousLinearMap.norm_id_le
            exact add_le_add (mul_le_mul_of_nonneg_left hid (by positivity))
              (mul_le_mul_of_nonneg_left hU_norm (by positivity))
        _ = |l| ^ (m + 1) + ((m : ℝ) + 1) * |l| ^ m := by ring
    have hpow1_le : |l| ^ (m + 1) ≤ (1 / 4 : ℝ) ^ 2 := by
      calc |l| ^ (m + 1) ≤ (1 / 4 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (abs_nonneg l) hl_bound _
        _ ≤ (1 / 4 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow2_le : ((m : ℝ) + 1) * |l| ^ m ≤ 1 / 2 := by
      calc ((m : ℝ) + 1) * |l| ^ m
          ≤ (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m :=
            mul_le_mul (nat_succ_le_two_pow m) (pow_le_pow_left₀ (abs_nonneg l) hl_bound _)
              (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ m := by
            rw [← mul_pow]
            norm_num
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
        _ = 1 / 2 := by norm_num
    have hnorm_lt : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ (m + 1))‖ < 1 := by
      linarith
    have hnonneg : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A ^ (m + 1))‖ :=
      norm_nonneg _
    dsimp [z]
    nlinarith
  have hle_z1 : ∀ k : ℕ, z k ≤ z 1 := by
    intro k
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hz0_lt.le
    · exact le_rfl
    · exact (htail_lt_one k hk2).le.trans hz0.symm.le |>.trans hz0_lt.le
  have hz_mem : z ∈ LambdaSet :=
    mem_lambdaSet_iff_bddAbove.mpr ⟨z 1, Set.forall_mem_range.mpr hle_z1⟩
  have harg_eq : argmaxSet z = {1} := by
    ext k
    rw [mem_argmaxSet_iff_forall_le, Set.mem_singleton_iff]
    constructor
    · intro hk
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
      · have hk_eq : k = 0 := by omega
        subst hk_eq
        exact False.elim ((lt_of_le_of_lt (hk 1) hz0_lt).false)
      · rfl
      · have h1le := hk 1
        have hlt := htail_lt_one k hk2
        linarith
    · rintro rfl
      exact hle_z1
  have hdelta1 : 1 ∈ deltaStrictSet z := by
    rw [mem_deltaStrictSet_iff]
    have hpre : (z 1 : EReal) ≤ ⨆ j : Fin 2, (z j : EReal) :=
      le_iSup (fun j : Fin 2 ↦ (z j : EReal)) ⟨1, by omega⟩
    have htail : ⨆ j : {j : ℕ // 1 < j}, (z j : EReal) ≤ (1 : EReal) := by
      refine iSup_le fun j ↦ ?_
      exact EReal.coe_le_coe_iff.mpr (htail_lt_one j.1 j.2).le
    have h1_lt : (1 : EReal) < (z 1 : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    exact lt_of_le_of_lt htail (lt_of_lt_of_le h1_lt hpre)
  have hds : (deltaStrictSet z).Nonempty := ⟨1, hdelta1⟩
  have h0_notin : 0 ∉ argmaxSet z := by
    rw [harg_eq]
    norm_num
  have hsup_gt : 1 < seqSupReal z := by
    have hle := le_seqSupReal hz_mem 1
    linarith
  have hks : ksNat z = 1 := by
    have hmem : ksNat z ∈ argmaxSet z := (ksInf_eq_greatest_argmaxSet hz_mem hds).1
    rw [harg_eq, Set.mem_singleton_iff] at hmem
    exact hmem
  exact ⟨hz_mem, hds, hz0, hz1_ge, hz0_lt, h0_notin, hsup_gt, hks⟩

/-- Witness showing that for `λ = 0.1` and `λ = 0.25` in the linear-system numerical example,
`||A_λ||_2^2 ≥ 1 + λ^2 > 1 = ||A_λ^0||_2^2`, so `0 ∉ Argmax(z)`, `ksNat z = 1 ≠ 0`, and
`seqSupReal z > 1` (contradicting the `K_z^s = 0`, `max = 1` entries in Table `smallbenchs`). -/
theorem erratum_linear_table_small_lambda :
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 10 : ℝ), 1; 0, (1 / 10 : ℝ)]
     let z₁ : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A₁ ^ k)‖ ^ 2
     z₁ ∈ LambdaSet ∧ 0 ∉ argmaxSet z₁ ∧ 1 < seqSupReal z₁ ∧ ksNat z₁ = 1) ∧
    (let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 1; 0, (1 / 4 : ℝ)]
     let z₂ : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A₂ ^ k)‖ ^ 2
     z₂ ∈ LambdaSet ∧ 0 ∉ argmaxSet z₂ ∧ 1 < seqSupReal z₂ ∧ ksNat z₂ = 1) := by
  have h1 := linear_example_small_lambda_witness (l := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
  have h2 := linear_example_small_lambda_witness (l := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨⟨h1.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩,
    ⟨h2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩⟩

/-- Dimension-general witness for the linear-system example: for any dimension `d ≥ 2` and any
nonzero `l : ℝ`, `‖A_l‖_2^2 ≥ 1 + l^2 > 1 = ‖I_d‖_2^2`. -/
theorem erratum_linear_table_small_lambda_any_dim {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : l ≠ 0) :
    let A : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j ↦ (if i = j then l else 0) + if i.1 = 0 ∧ j.1 = d - 1 then 1 else 0
    1 = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 ∧
      1 + l ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 ∧
      1 < ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 := by
  intro A
  have hid :
      1 = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [map_one, norm_one, one_pow]
  let idx0 : Fin d := ⟨0, by omega⟩
  let idxN : Fin d := ⟨d - 1, by omega⟩
  have h0N : idx0 ≠ idxN := by
    intro h
    have hval := congrArg Fin.val h
    change 0 = d - 1 at hval
    omega
  let v : Fin d → ℝ := Pi.single idxN 1
  let eN : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have heN : ‖eN‖ = 1 := by
    have hsq : ‖eN‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [eN, v, Pi.single_apply]
    nlinarith [norm_nonneg eN]
  have hmul : A *ᵥ v = fun i ↦ if i = idx0 then 1 else if i = idxN then l else 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ j : Fin d, A i j * v j) = A i idxN := by
      simp [v, Pi.single_apply]
    rw [hsum]
    dsimp [A]
    by_cases hi0 : i = idx0
    · subst hi0
      have hne : idx0 ≠ idxN := h0N
      have hval0 : idx0.1 = 0 := rfl
      have hvalN : idxN.1 = d - 1 := rfl
      simp [hne, hval0, hvalN]
    · by_cases hiN : i = idxN
      · subst hiN
        have hval0 : idxN.1 ≠ 0 := fun h ↦ h0N (Fin.ext h.symm)
        simp [hi0, hval0]
      · have hval0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        simp [hi0, hiN, hval0]
  have hnorm_sq : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A eN‖ ^ 2 = 1 + l ^ 2 := by
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (WithLp.toLp 2 v)‖ ^ 2 = 1 + l ^ 2
    rw [Matrix.toEuclideanCLM_toLp, hmul, EuclideanSpace.norm_sq_eq]
    have hsum1 :
        ∑ x : Fin d, ‖if x = idx0 then (1 : ℝ) else if x = idxN then l else 0‖ ^ 2 =
          (∑ x : Fin d, if x = idx0 then (1 : ℝ) else 0) +
            ∑ x : Fin d, if x = idxN then l ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with h1 h2
      · subst h1
        exact False.elim (h0N h2)
      · norm_num
      · simp
      · simp
    rw [hsum1]
    simp
  have hop := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) eN
  rw [heN, mul_one] at hop
  have hop_sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hop
  have hge : 1 + l ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ^ 2 := by linarith
  have hl2 : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  exact ⟨hid, hge, by linarith⟩

end Papers.arxiv_2506_18409
