module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Search and Coherent Approximate-Oracle Composition

This module formalizes **Theorem 1 (`thm:grover`, `main.tex:285-289`)** and coherent approximate-
oracle composition unconditionally under standard Lean axioms, built directly on `Cslib.Quantum`
(`Search`, `Grover`, `Composition`):

* **Theorem 1 (`thm:grover`, `main.tex:285-289`)**: BBHT unknown-count Grover search
  (`grover_unknown_count`) via coherent random-iteration staging (`bbhtStageRun`), achieving failure
  probability at most `η` (zero false positives) in `O(√N log(1/η))` queries, with exact uniformity
  over marked items (`bbhtStageRun_uniform_marked`).
* **Coherent approximate-oracle composition (`coherent_oracle_compose`)**: synthesizing a phase
  oracle `V† ∘ R_{ctrl ∧ Acc} ∘ V` from an inner bounded-error unitary `V` with error `≤ δ`,
  incurring state distance `≤ 2 T √δ` and Born-rule probability shift `≤ 4 T √δ`, plus parallel
  majority-vote amplification (`majority_amplification_error`).
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Quantum Cslib.BitString Finset

/-! ### Section 1: BBHT Unknown-Count Grover Search (`thm:grover`, `main.tex:285-289`) -/

/-- A single `k`-iteration Grover query run on `N` items (`hN : 0 < N`). -/
noncomputable def groverRun (N : ℕ) (hN : 0 < N) (k : ℕ) : QuantumQueryRun N Unit where
  queries := k
  init := uniform N
  norm_init := norm_uniform hN
  step := grover N

/-- Exact Born-rule probability of measuring a marked index `i` (`x i = true`) in `groverRun`. -/
theorem groverRun_regProb_of_marked {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (k : ℕ)
    {i : Fin N} (hi : x i = true) :
    regProb ((groverRun N hN k).finalState x) i =
      Real.sin ((2 * (k : ℝ) + 1) * searchAngle N (weight x)) ^ 2 / (weight x : ℝ) := by
  rw [QuantumQueryRun.finalState_eq, regProb_eq_sum]
  simp only [groverRun, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, sum_singleton,
    run_grover_of_weight hN, groverControl_mk, hi, ↓reduceIte, Bool.false_eq_true, norm_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg (weight x))]

/-- Exact marked-set Born probability of `groverRun N hN k` whenever at least one item is marked. -/
theorem groverRun_markedProb {N : ℕ} (hN : 0 < N) {x : Fin N → Bool} (hx : 0 < weight x) (k : ℕ) :
    (groverRun N hN k).markedProb x =
      Real.sin ((2 * (k : ℝ) + 1) * searchAngle N (weight x)) ^ 2 := by
  rw [QuantumQueryRun.markedProb_eq]
  have hsum : (∑ i : Fin N, if x i then regProb ((groverRun N hN k).finalState x) i else 0) =
      ∑ i ∈ univ.filter fun i : Fin N => x i = true,
        Real.sin ((2 * (k : ℝ) + 1) * searchAngle N (weight x)) ^ 2 / (weight x : ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by
      cases hi : x i
      · simp
      · simp [groverRun_regProb_of_marked hN x k hi]
  rw [hsum, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter fun i : Fin N => x i = true).card = weight x := rfl
  have hw0 : (weight x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [hcard, mul_div_cancel₀ _ hw0]

/-- Exact BBHT trigonometric sum identity:
`∑_{k = 0}^{m - 1} sin²((2 k + 1) θ) = m / 2 - sin(4 m θ) / (4 sin(2 θ))`. -/
theorem sum_sin_sq_odd {θ : ℝ} (hsin : Real.sin (2 * θ) ≠ 0) (m : ℕ) :
    ∑ k ∈ range m, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
      (m : ℝ) / 2 - Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hdiff : Real.sin (4 * ((m : ℝ) + 1) * θ) - Real.sin (4 * (m : ℝ) * θ) =
        2 * Real.sin (2 * θ) * (1 - 2 * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2) := by
      have h1 : 4 * ((m : ℝ) + 1) * θ = (4 * (m : ℝ) + 2) * θ + 2 * θ := by ring
      have h2 : 4 * (m : ℝ) * θ = (4 * (m : ℝ) + 2) * θ - 2 * θ := by ring
      have hcos : Real.cos ((4 * (m : ℝ) + 2) * θ) =
          1 - 2 * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 := by
        rw [show (4 * (m : ℝ) + 2) * θ = 2 * ((2 * (m : ℝ) + 1) * θ) by ring,
          Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq ((2 * (m : ℝ) + 1) * θ)]
      rw [h1, h2, Real.sin_add, Real.sin_sub, hcos]
      ring
    push_cast
    field_simp [hsin]
    ring_nf at hdiff ⊢
    linarith [hdiff]

/-- Average of `sin²((2 k + 1) θ)` over `k < m` is at least `1 / 4` whenever
`0 < sin(2 θ)` and `m ≥ 1 / sin(2 θ)`. -/
theorem avg_sin_sq_odd_ge_quarter {θ : ℝ} (hsin : 0 < Real.sin (2 * θ)) {m : ℕ}
    (hm : 1 / Real.sin (2 * θ) ≤ (m : ℝ)) :
    (1 / 4 : ℝ) ≤ (m : ℝ)⁻¹ * ∑ k ∈ range m, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  rw [sum_sin_sq_odd hsin.ne' m]
  have hsin_le : Real.sin (4 * (m : ℝ) * θ) ≤ 1 := Real.sin_le_one _
  have hterm : Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ)) ≤ (m : ℝ) / 4 := by
    have h1 : 1 ≤ (m : ℝ) * Real.sin (2 * θ) := (div_le_iff₀ hsin).mp hm
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [mul_sub, show (m : ℝ)⁻¹ * ((m : ℝ) / 2) = 1 / 2 by field_simp [hm_pos.ne']]
  have h2 : (m : ℝ)⁻¹ * (Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ))) ≤ 1 / 4 := by
    calc (m : ℝ)⁻¹ * (Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ)))
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) / 4) := mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = 1 / 4 := by field_simp [hm_pos.ne']
  linarith

/-- Initial state for a coherent BBHT stage running `k ∈ {0, ..., m - 1}` in superposition inside
register `Fin M` (`0 < m ≤ M`). -/
noncomputable def bbhtStageInit (N M m : ℕ) : State N (Unit × Fin M) :=
  WithLp.toLp 2 fun p =>
    if p.2.2.2.1 < m then ((Real.sqrt m)⁻¹ : ℝ) * (uniform N).ofLp (p.1, p.2.1, p.2.2.1)
    else 0

private theorem slice_bbhtStageInit (N M m : ℕ) (k : Fin M) :
    slice k (bbhtStageInit N M m) =
      if k.1 < m then (((Real.sqrt m)⁻¹ : ℝ) : ℂ) • uniform N else 0 := by
  ext ⟨i, b, u⟩
  simp only [slice_apply, bbhtStageInit]
  split_ifs <;> simp

private theorem norm_bbhtStageInit {N M m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmM : m ≤ M) :
    ‖bbhtStageInit N M m‖ = 1 := by
  have hsq : ‖bbhtStageInit N M m‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_slice]
    have hterm : ∀ k : Fin M, ‖slice k (bbhtStageInit N M m)‖ ^ 2 =
        if k.1 < m then (m : ℝ)⁻¹ else 0 := fun k => by
      rw [slice_bbhtStageInit]
      split_ifs
      · rw [norm_smul, norm_uniform hN, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      · simp
    simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter fun k : Fin M => k.1 < m).card = m := by
      let emb : Fin m ↪ Fin M :=
        ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hmM⟩,
          fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hset : (univ.filter fun k : Fin M => k.1 < m) = univ.map emb := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.2⟩
      rw [hset, card_map, card_univ, Fintype.card_fin]
    rw [hcard, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne')]
  nlinarith [norm_nonneg (bbhtStageInit N M m)]

/-- Coherent BBHT stage run: prepares a uniform superposition over `k ∈ {0, ..., m - 1}` and runs
`park k (grover N)` coherently across slices for `m` queries. -/
noncomputable def bbhtStageRun (N : ℕ) (hN : 0 < N) (M m : ℕ) (hm0 : 0 < m) (hmM : m ≤ M) :
    QuantumQueryRun N (Unit × Fin M) where
  queries := m
  init := bbhtStageInit N M m
  norm_init := norm_bbhtStageInit hN hm0 hmM
  step := fun s => controlled fun k : Fin M => park k.1 (grover N) s

/-- Exact index-measurement probability of `bbhtStageRun`: the uniform average over
`k ∈ {0, ..., m - 1}` of `groverRun N hN k`. -/
theorem bbhtStageRun_regProb {N M m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmM : m ≤ M)
    (x : Fin N → Bool) (i : Fin N) :
    regProb ((bbhtStageRun N hN M m hm0 hmM).finalState x) i =
      (m : ℝ)⁻¹ * ∑ k ∈ range m, regProb ((groverRun N hN k).finalState x) i := by
  rw [QuantumQueryRun.finalState_eq, regProb_eq_sum_slice]
  change ∑ k : Fin M, regProb (slice k (run (bbhtStageRun N hN M m hm0 hmM).step
    (bbhtStageRun N hN M m hm0 hmM).init x m)) i = _
  have hslice : ∀ k : Fin M,
      regProb (slice k (run (bbhtStageRun N hN M m hm0 hmM).step
        (bbhtStageRun N hN M m hm0 hmM).init x m)) i =
      if k.1 < m then (m : ℝ)⁻¹ * regProb ((groverRun N hN k.1).finalState x) i else 0 := by
    intro k
    simp only [bbhtStageRun]
    rw [slice_run, slice_bbhtStageInit]
    split_ifs with hk
    · rw [run_smul, regProb_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg m)]
      have hctrl : ∀ j u, (run (grover N) (uniform N) x k.1).ofLp (j, false, u) = 0 := by
        intro j u; rw [run_grover_of_weight hN]; rfl
      rw [run_park hctrl (le_of_lt hk), regProb_flipCtrl]
      exact congrArg _ (congrArg (fun φ => regProb φ i)
        (QuantumQueryRun.finalState_eq (groverRun N hN k.1) x).symm)
    · have h0 : run (park k.1 (grover N)) (0 : State N Unit) x m = 0 := by
        simpa using run_smul (park k.1 (grover N)) (0 : ℂ) (0 : State N Unit) x m
      rw [h0, regProb_eq_sum]
      exact sum_eq_zero fun _ _ => by simp [PiLp.zero_apply]
  simp_rw [hslice, ← sum_filter]
  let emb : Fin m ↪ Fin M :=
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hmM⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hset : (univ.filter fun k : Fin M => k.1 < m) = univ.map emb := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.2⟩
  rw [hset, sum_map, ← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => regProb ((groverRun N hN k).finalState x) i) m

/-- Exact marked-set probability of `bbhtStageRun`. -/
theorem bbhtStageRun_markedProb_eq {N M m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmM : m ≤ M)
    (x : Fin N → Bool) :
    (bbhtStageRun N hN M m hm0 hmM).markedProb x =
      (m : ℝ)⁻¹ * ∑ k ∈ range m, (groverRun N hN k).markedProb x := by
  rw [QuantumQueryRun.markedProb_eq]
  simp_rw [bbhtStageRun_regProb hN hm0 hmM]
  have hpull : (∑ i : Fin N, if x i then
        (m : ℝ)⁻¹ * ∑ k ∈ range m, regProb ((groverRun N hN k).finalState x) i else 0) =
      (m : ℝ)⁻¹ * ∑ i : Fin N, ∑ k ∈ range m,
        if x i then regProb ((groverRun N hN k).finalState x) i else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [hpull, sum_comm]
  congr 1
  exact sum_congr rfl fun k _ => (QuantumQueryRun.markedProb_eq (groverRun N hN k) x).symm

/-- **Exact uniformity over marked items**: in `bbhtStageRun`, every marked index `i` has identical
measurement probability `markedProb / weight x` (key property for Dürr–Høyer minimum finding). -/
theorem bbhtStageRun_uniform_marked {N M m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmM : m ≤ M)
    (x : Fin N → Bool) {i : Fin N} (hi : x i = true) :
    regProb ((bbhtStageRun N hN M m hm0 hmM).finalState x) i =
      (bbhtStageRun N hN M m hm0 hmM).markedProb x / (weight x : ℝ) := by
  have hx : 0 < weight x := card_pos.mpr ⟨i, by simp [hi]⟩
  rw [bbhtStageRun_regProb hN hm0 hmM, bbhtStageRun_markedProb_eq hN hm0 hmM]
  have h1 : ∑ k ∈ range m, regProb ((groverRun N hN k).finalState x) i =
      (∑ k ∈ range m, (groverRun N hN k).markedProb x) / (weight x : ℝ) := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by
      rw [groverRun_regProb_of_marked hN x k hi, groverRun_markedProb hN hx k]
  rw [h1, mul_div_assoc]

/-- `bbhtStageRun` succeeds with probability at least `1 / 4` when `0 < weight x ≤ N / 2` and
`√(N / (2 * weight x)) ≤ m`. -/
theorem bbhtStageRun_markedProb_ge_quarter {N M m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmM : m ≤ M)
    {x : Fin N → Bool} (hx0 : 0 < weight x) (hx_half : 2 * weight x ≤ N)
    (hm : Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) ≤ (m : ℝ)) :
    (1 / 4 : ℝ) ≤ (bbhtStageRun N hN M m hm0 hmM).markedProb x := by
  rw [bbhtStageRun_markedProb_eq hN hm0 hmM]
  have hsum : ∑ k ∈ range m, (groverRun N hN k).markedProb x =
      ∑ k ∈ range m, Real.sin ((2 * (k : ℝ) + 1) * searchAngle N (weight x)) ^ 2 :=
    sum_congr rfl fun k _ => groverRun_markedProb hN hx0 k
  rw [hsum]
  set t := weight x
  set θ := searchAngle N t
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr hx0
  have ht_le : t ≤ N := weight_le_length x
  have h2t : 2 * (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx_half
  have hsin_eq : Real.sin (2 * θ) =
      2 * Real.sqrt ((t : ℝ) / N) * Real.sqrt (1 - (t : ℝ) / N) := by
    rw [Real.sin_two_mul, sin_searchAngle ht_le, cos_searchAngle t]
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (t : ℝ) / N := by
    have hdiv : (t : ℝ) / N ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
    linarith
  have hsin_ge : Real.sqrt (2 * (t : ℝ) / (N : ℝ)) ≤ Real.sin (2 * θ) := by
    rw [hsin_eq]
    have h1 : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - (t : ℝ) / N) := Real.sqrt_le_sqrt hhalf
    have h2 : 2 * Real.sqrt ((t : ℝ) / N) * Real.sqrt (1 / 2) =
        Real.sqrt (2 * (t : ℝ) / (N : ℝ)) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      calc 2 * Real.sqrt ((t : ℝ) / N * (1 / 2))
          = Real.sqrt 4 * Real.sqrt ((t : ℝ) / N * (1 / 2)) := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (4 * ((t : ℝ) / N * (1 / 2))) :=
              (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
        _ = Real.sqrt (2 * (t : ℝ) / (N : ℝ)) := by congr 1; ring
    have h3 : 2 * Real.sqrt ((t : ℝ) / N) * Real.sqrt (1 / 2) ≤
        2 * Real.sqrt ((t : ℝ) / N) * Real.sqrt (1 - (t : ℝ) / N) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hsin_pos : 0 < Real.sin (2 * θ) := lt_of_lt_of_le (by positivity) hsin_ge
  have hinv_le : 1 / Real.sin (2 * θ) ≤ (m : ℝ) := by
    calc 1 / Real.sin (2 * θ)
        ≤ 1 / Real.sqrt (2 * (t : ℝ) / (N : ℝ)) := one_div_le_one_div_of_le (by positivity) hsin_ge
      _ = Real.sqrt ((N : ℝ) / (2 * (t : ℝ))) := by
          rw [one_div, ← Real.sqrt_inv, inv_div]
      _ ≤ (m : ℝ) := hm
  exact avg_sin_sq_odd_ge_quarter hsin_pos hinv_le

/-- At `m = 1` (zero Grover steps, uniform sampling), `bbhtStageRun` succeeds with probability
`> 1 / 2` whenever `N < 2 * weight x`. -/
theorem bbhtStageRun_one_markedProb_gt_half {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M)
    {x : Fin N → Bool} (hx_big : N < 2 * weight x) :
    (1 / 2 : ℝ) < (bbhtStageRun N hN M 1 Nat.zero_lt_one hM).markedProb x := by
  have hx0 : 0 < weight x := by omega
  rw [bbhtStageRun_markedProb_eq hN Nat.zero_lt_one hM]
  simp only [Nat.cast_one, inv_one, one_mul, range_one, sum_singleton, groverRun_markedProb hN hx0,
    Nat.cast_zero, mul_zero, zero_add, one_mul, sin_searchAngle (weight_le_length x),
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_lt_div_iff₀ (by norm_num) hN_pos]
  have : (N : ℝ) < 2 * (weight x : ℝ) := by exact_mod_cast hx_big
  linarith

/-- **Theorem 1 (`thm:grover`, `main.tex:285-289`, BBHT Unknown-Count Grover Search)**:
for every search space size `N ≥ 1` and error tolerance `0 < η`, there is a verified
`QuantumSearchProtocol` with worst-case query budget at most `⌈4 log(1/η)⌉ · (Nat.sqrt N + 4)`
(i.e. `O(√N log(1/η))`) that finds a marked element with probability at least `1 - η` whenever
one exists and has zero false-positive probability when none exists. -/
theorem grover_unknown_count (N : ℕ) (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    ∃ P : QuantumSearchProtocol N (Unit × Fin (Nat.sqrt N + 2)),
      P.queryBudget ≤ ⌈4 * Real.log (1 / η)⌉₊ * (Nat.sqrt N + 4) ∧
      (∀ x : Fin N → Bool, (∃ i, x i = true) → 1 - η ≤ P.successProb x) ∧
      (∀ x : Fin N → Bool, (∀ i, x i = false) → P.successProb x = 0) := by
  let M := Nat.sqrt N + 2
  let m₁ := 1
  let m₂ := Nat.sqrt N + 1
  let r₁ : QuantumQueryRun N (Unit × Fin M) := bbhtStageRun N hN M m₁ Nat.zero_lt_one (by omega)
  let r₂ : QuantumQueryRun N (Unit × Fin M) :=
    bbhtStageRun N hN M m₂ (Nat.succ_pos _) (by omega)
  let reps := ⌈4 * Real.log (1 / η)⌉₊
  let sweep : List (QuantumQueryRun N (Unit × Fin M)) := [r₁, r₂]
  let trials := (List.replicate reps sweep).flatten
  have hbudget : (trials.map fun r => r.queries + 1).sum ≤ reps * (Nat.sqrt N + 4) := by
    have hmap : trials.map (fun r => r.queries + 1) =
        (List.replicate reps [2, Nat.sqrt N + 2]).flatten := by
      simp [trials, sweep, r₁, r₂, bbhtStageRun, m₁, m₂, List.map_flatten, List.map_replicate]
    rw [hmap, List.sum_flatten, List.map_replicate, List.sum_replicate]
    simp only [List.sum_cons, List.sum_nil, add_zero, smul_eq_mul]
    have : 2 + (Nat.sqrt N + 2) = Nat.sqrt N + 4 := by omega
    rw [this]
  let P : QuantumSearchProtocol N (Unit × Fin M) :=
    ⟨trials, reps * (Nat.sqrt N + 4), hbudget⟩
  refine ⟨P, le_rfl, fun x ⟨i₀, hi₀⟩ => ?_, fun x hx => P.successProb_of_all_false hx⟩
  rw [QuantumSearchProtocol.successProb_eq]
  suffices hfail : P.failProb x ≤ η by linarith
  rw [QuantumSearchProtocol.failProb_eq]
  have hprod_eq : (trials.map fun r => 1 - r.markedProb x).prod =
      ((1 - r₁.markedProb x) * (1 - r₂.markedProb x)) ^ reps := by
    have hmap : trials.map (fun r => 1 - r.markedProb x) =
        (List.replicate reps [1 - r₁.markedProb x, 1 - r₂.markedProb x]).flatten := by
      simp [trials, sweep, List.map_flatten, List.map_replicate]
    rw [hmap, List.prod_flatten, List.map_replicate, List.prod_replicate]
    simp [List.prod_cons, List.prod_nil]
  change (trials.map fun r => 1 - r.markedProb x).prod ≤ η
  rw [hprod_eq]
  have hx0 : 0 < weight x := card_pos.mpr ⟨i₀, by simp [hi₀]⟩
  have h1_nn : 0 ≤ 1 - r₁.markedProb x := by linarith [r₁.markedProb_le_one x]
  have h2_nn : 0 ≤ 1 - r₂.markedProb x := by linarith [r₂.markedProb_le_one x]
  have h1_le1 : 1 - r₁.markedProb x ≤ 1 := by linarith [r₁.markedProb_nonneg x]
  have h2_le1 : 1 - r₂.markedProb x ≤ 1 := by linarith [r₂.markedProb_nonneg x]
  have hsweep_le : (1 - r₁.markedProb x) * (1 - r₂.markedProb x) ≤ 3 / 4 := by
    by_cases hbig : N < 2 * weight x
    · have hp1 := bbhtStageRun_one_markedProb_gt_half hN (by omega : 1 ≤ M) hbig
      nlinarith
    · push Not at hbig
      have hsqrt_le : Real.sqrt ((N : ℝ) / (2 * (weight x : ℝ))) ≤ (m₂ : ℝ) := by
        have hlt : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
        have h1 : (N : ℝ) / (2 * (weight x : ℝ)) ≤ (N : ℝ) := by
          have : (1 : ℝ) ≤ 2 * (weight x : ℝ) := by
            have : (1 : ℝ) ≤ (weight x : ℝ) := by exact_mod_cast hx0
            linarith
          exact div_le_self (Nat.cast_nonneg N) this
        have h2 : (N : ℝ) ≤ ((m₂ : ℝ)) ^ 2 := by exact_mod_cast hlt.le
        exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg m₂))
      have hp2 := bbhtStageRun_markedProb_ge_quarter hN (Nat.succ_pos _) (by omega : m₂ ≤ M)
        hx0 hbig hsqrt_le
      nlinarith
  have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    linarith [Real.add_one_le_exp (-1 / 4)]
  calc ((1 - r₁.markedProb x) * (1 - r₂.markedProb x)) ^ reps
      ≤ (Real.exp (-1 / 4)) ^ reps :=
        pow_le_pow_left₀ (mul_nonneg h1_nn h2_nn) (hsweep_le.trans h34_exp) reps
    _ = Real.exp (-(reps : ℝ) / 4) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / η)) := by
        apply Real.exp_le_exp.mpr
        have hceil : 4 * Real.log (1 / η) ≤ (reps : ℝ) := Nat.le_ceil _
        linarith
    _ = η := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-! ### Section 2: Coherent Approximate-Oracle Composition & Majority Amplification -/

/-- Tensor product of an outer query state `ψ : State N W₁` with a basis state `|w₀⟩` on ancilla
workspace `W₂`. -/
noncomputable def tensorKet {N : ℕ} {W₁ W₂ : Type*} [DecidableEq W₂]
    (ψ : State N W₁) (w₀ : W₂) : State N (W₁ × W₂) :=
  WithLp.toLp 2 fun p => if p.2.2.2 = w₀ then ψ.ofLp (p.1, p.2.1, p.2.2.1) else 0

/-- `tensorKet` preserves the `ℓ²` norm. -/
theorem norm_tensorKet {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₂]
    (ψ : State N W₁) (w₀ : W₂) : ‖tensorKet ψ w₀‖ = ‖ψ‖ := by
  have hsq : ‖tensorKet ψ w₀‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, tensorKet, PiLp.toLp_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun w₁ _ => ?_
    have h1 : ∑ w₂ : W₂, ‖if w₂ = w₀ then ψ.ofLp (i, b, w₁) else 0‖ ^ 2 =
        ∑ w₂ : W₂, if w₂ = w₀ then ‖ψ.ofLp (i, b, w₁)‖ ^ 2 else 0 :=
      sum_congr rfl fun w₂ _ => by split_ifs <;> simp
    rw [h1, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
  nlinarith [norm_nonneg (tensorKet ψ w₀), norm_nonneg ψ]

/-- Lift an outer isometry `U : State N W₁ →ₗᵢ[ℂ] State N W₁` to `State N (W₁ × W₂)` acting as
identity on `W₂`. -/
noncomputable def liftOuter {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (U : State N W₁ →ₗᵢ[ℂ] State N W₁) : State N (W₁ × W₂) →ₗᵢ[ℂ] State N (W₁ × W₂) :=
  controlled fun _ : W₂ => U

/-- Controlled application of an index-dependent inner unitary `V i` on the `W₂` register. -/
noncomputable def ctrlInner {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (V : Fin N → (EuclideanSpace ℂ W₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ W₂)) :
    State N (W₁ × W₂) ≃ₗᵢ[ℂ] State N (W₁ × W₂) where
  toFun ψ := WithLp.toLp 2 fun p =>
    (V p.1 (WithLp.toLp 2 fun w₂ => ψ.ofLp (p.1, p.2.1, p.2.2.1, w₂))).ofLp p.2.2.2
  invFun ψ := WithLp.toLp 2 fun p =>
    ((V p.1).symm (WithLp.toLp 2 fun w₂ => ψ.ofLp (p.1, p.2.1, p.2.2.1, w₂))).ofLp p.2.2.2
  map_add' ψ φ := by
    ext ⟨i, b, w₁, w₂⟩
    have hadd : (WithLp.toLp 2 fun u => (ψ + φ).ofLp (i, b, w₁, u)) =
        (WithLp.toLp 2 fun u => ψ.ofLp (i, b, w₁, u)) +
        (WithLp.toLp 2 fun u => φ.ofLp (i, b, w₁, u)) := by ext u; rfl
    change (V i _).ofLp w₂ = _
    rw [hadd, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨i, b, w₁, w₂⟩
    have hsmul : (WithLp.toLp 2 fun u => (c • ψ).ofLp (i, b, w₁, u)) =
        c • (WithLp.toLp 2 fun u => ψ.ofLp (i, b, w₁, u)) := by ext u; rfl
    change (V i _).ofLp w₂ = _
    rw [hsmul, map_smul]; rfl
  left_inv ψ := by
    ext ⟨i, b, w₁, w₂⟩
    have hfiber : (WithLp.toLp 2 fun u => (V i (WithLp.toLp 2 fun v =>
        ψ.ofLp (i, b, w₁, v))).ofLp u) = V i (WithLp.toLp 2 fun v => ψ.ofLp (i, b, w₁, v)) := by
      ext u; rfl
    change ((V i).symm _).ofLp w₂ = _
    rw [hfiber, LinearIsometryEquiv.symm_apply_apply]
  right_inv ψ := by
    ext ⟨i, b, w₁, w₂⟩
    have hfiber : (WithLp.toLp 2 fun u => ((V i).symm (WithLp.toLp 2 fun v =>
        ψ.ofLp (i, b, w₁, v))).ofLp u) =
        (V i).symm (WithLp.toLp 2 fun v => ψ.ofLp (i, b, w₁, v)) := by
      ext u; rfl
    change (V i _).ofLp w₂ = _
    rw [hfiber, LinearIsometryEquiv.apply_symm_apply]
  norm_map' ψ := by
    change ‖WithLp.toLp 2 fun p : Fin N × Bool × W₁ × W₂ =>
        (V p.1 (WithLp.toLp 2 fun w₂ => ψ.ofLp (p.1, p.2.1, p.2.2.1, w₂))).ofLp p.2.2.2‖ = ‖ψ‖
    have hsq : ‖(WithLp.toLp 2 fun p : Fin N × Bool × W₁ × W₂ =>
        (V p.1 (WithLp.toLp 2 fun w₂ => ψ.ofLp (p.1, p.2.1, p.2.2.1, w₂))).ofLp p.2.2.2)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun w₁ _ => ?_
      have hV := (V i).norm_map (WithLp.toLp 2 fun w₂ => ψ.ofLp (i, b, w₁, w₂))
      have hV2 : ‖V i (WithLp.toLp 2 fun w₂ => ψ.ofLp (i, b, w₁, w₂))‖ ^ 2 =
          ‖(WithLp.toLp 2 fun w₂ => ψ.ofLp (i, b, w₁, w₂) : EuclideanSpace ℂ W₂)‖ ^ 2 := by
        rw [hV]
      simpa only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using hV2
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 fun p : Fin N × Bool × W₁ × W₂ =>
      (V p.1 (WithLp.toLp 2 fun w₂ => ψ.ofLp (p.1, p.2.1, p.2.2.1, w₂))).ofLp p.2.2.2)]

/-- Phase-flip unitary applying `-1` when `ctrl = true` and `w₂ ∈ Acc`. -/
noncomputable def acceptPhaseFlip {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₂] (Acc : Finset W₂) :
    State N (W₁ × W₂) ≃ₗᵢ[ℂ] State N (W₁ × W₂) where
  toFun ψ := WithLp.toLp 2 fun p =>
    (if p.2.1 && decide (p.2.2.2 ∈ Acc) then (-1 : ℂ) else 1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p =>
    (if p.2.1 && decide (p.2.2.2 ∈ Acc) then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp [mul_left_comm]
  left_inv ψ := by
    ext p; change (if _ then (-1 : ℂ) else 1) * ((if _ then (-1 : ℂ) else 1) * _) = _
    split_ifs <;> ring
  right_inv ψ := by
    ext p; change (if _ then (-1 : ℂ) else 1) * ((if _ then (-1 : ℂ) else 1) * _) = _
    split_ifs <;> ring
  norm_map' ψ := by
    change ‖WithLp.toLp 2 fun p : Fin N × Bool × W₁ × W₂ =>
        (if p.2.1 && decide (p.2.2.2 ∈ Acc) then (-1 : ℂ) else 1) * ψ.ofLp p‖ = ‖ψ‖
    have hsq : ‖(WithLp.toLp 2 fun p : Fin N × Bool × W₁ × W₂ =>
        (if p.2.1 && decide (p.2.2.2 ∈ Acc) then (-1 : ℂ) else 1) * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => ?_
      simp only [norm_mul]
      split_ifs <;> simp
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 fun p : Fin N × Bool × W₁ × W₂ =>
      (if p.2.1 && decide (p.2.2.2 ∈ Acc) then (-1 : ℂ) else 1) * ψ.ofLp p)]

/-- Synthesized approximate phase oracle `V† ∘ R_{ctrl ∧ Acc} ∘ V` on `State N (W₁ × W₂)`. -/
noncomputable def approxPhaseOracle {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₂] (V : Fin N → (EuclideanSpace ℂ W₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ W₂))
    (Acc : Finset W₂) : State N (W₁ × W₂) ≃ₗᵢ[ℂ] State N (W₁ × W₂) :=
  ((ctrlInner V).trans (acceptPhaseFlip Acc)).trans (ctrlInner V).symm

/-- Coherent execution of an outer algorithm `U` using `approxPhaseOracle V Acc` in place of an
exact Boolean phase oracle. -/
noncomputable def approxRun {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₂]
    (U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁)
    (V : Fin N → (EuclideanSpace ℂ W₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ W₂))
    (Acc : Finset W₂) (ψ₀ : State N (W₁ × W₂)) : ℕ → State N (W₁ × W₂)
  | 0 => liftOuter (U 0) ψ₀
  | t + 1 => liftOuter (U (t + 1)) (approxPhaseOracle V Acc (approxRun U V Acc ψ₀ t))

/-- Single-step coherent oracle error: if `V i |w₀⟩` accepts `Acc` with probability at least
`1 - δ` when `x i = true` and at most `δ` when `x i = false`, then `approxPhaseOracle V Acc`
approximates `phaseOracle x ⊗ I` on `ψ ⊗ |w₀⟩` within `2 √δ ‖ψ‖`. -/
theorem norm_approxPhaseOracle_sub_exact {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₂] (V : Fin N → (EuclideanSpace ℂ W₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ W₂))
    (Acc : Finset W₂) (w₀ : W₂) (x : Fin N → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ i : Fin N,
      (x i = true → 1 - δ ≤ measureProb (V i (ket w₀)) Acc) ∧
      (x i = false → measureProb (V i (ket w₀)) Acc ≤ δ))
    (ψ : State N W₁) :
    ‖approxPhaseOracle V Acc (tensorKet ψ w₀) - tensorKet (phaseOracle x ψ) w₀‖ ≤
      2 * Real.sqrt δ * ‖ψ‖ := by
  have hnorm_eq :
      ‖approxPhaseOracle V Acc (tensorKet ψ w₀) - tensorKet (phaseOracle x ψ) w₀‖ =
      ‖acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀)) -
        ctrlInner V (tensorKet (phaseOracle x ψ) w₀)‖ := by
    rw [approxPhaseOracle, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
    have h := (ctrlInner V).norm_map
      ((ctrlInner V).symm (acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀))) -
        tensorKet (phaseOracle x ψ) w₀)
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm
  rw [hnorm_eq]
  have hsq : ‖acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀)) -
      ctrlInner V (tensorKet (phaseOracle x ψ) w₀)‖ ^ 2 ≤ (4 * δ) * ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
    simp only [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => sum_le_sum fun b _ => sum_le_sum fun w₁ _ => ?_
    have hfiber : ∀ φ : State N W₁,
        (WithLp.toLp 2 fun w₂ : W₂ => (tensorKet φ w₀).ofLp (i, b, w₁, w₂)) =
          φ.ofLp (i, b, w₁) • ket w₀ := fun φ => by
      ext w₂; simp [tensorKet, ket_apply]
    have hpt : ∀ w₂ : W₂,
        ((acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀)) -
          ctrlInner V (tensorKet (phaseOracle x ψ) w₀)).ofLp (i, b, w₁, w₂)) =
        (((if b && decide (w₂ ∈ Acc) then (-1 : ℂ) else 1) -
          (if b && x i then (-1 : ℂ) else 1)) * ψ.ofLp (i, b, w₁)) * (V i (ket w₀)).ofLp w₂ := by
      intro w₂
      change (if b && decide (w₂ ∈ Acc) then (-1 : ℂ) else 1) *
          (V i (WithLp.toLp 2 fun u => (tensorKet ψ w₀).ofLp (i, b, w₁, u))).ofLp w₂ -
        (V i (WithLp.toLp 2 fun u => (tensorKet (phaseOracle x ψ) w₀).ofLp (i, b, w₁, u))).ofLp w₂
        = _
      rw [hfiber ψ, hfiber (phaseOracle x ψ), map_smul, map_smul, PiLp.smul_apply, PiLp.smul_apply,
        phaseOracle_apply]
      simp only [smul_eq_mul]; ring
    have hsum_w₂ : ∑ w₂ : W₂,
        ‖(acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀)) -
          ctrlInner V (tensorKet (phaseOracle x ψ) w₀)).ofLp (i, b, w₁, w₂)‖ ^ 2 ≤
        4 * δ * ‖ψ.ofLp (i, b, w₁)‖ ^ 2 := by
      simp_rw [hpt, norm_mul, mul_pow]
      cases b
      · simp only [Bool.false_and, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_mul, sum_const_zero]
        positivity
      · cases hxi : x i
        · have hbound : ∑ w₂ : W₂, ‖(if decide (w₂ ∈ Acc) then (-1 : ℂ) else 1) - 1‖ ^ 2 *
              ‖ψ.ofLp (i, true, w₁)‖ ^ 2 * ‖(V i (ket w₀)).ofLp w₂‖ ^ 2 =
              4 * ‖ψ.ofLp (i, true, w₁)‖ ^ 2 * measureProb (V i (ket w₀)) Acc := by
            rw [measureProb, mul_sum]
            rw [← sum_add_sum_compl Acc]
            have hAc : ∑ w₂ ∈ Accᶜ, ‖(if decide (w₂ ∈ Acc) then (-1 : ℂ) else 1) - 1‖ ^ 2 *
                ‖ψ.ofLp (i, true, w₁)‖ ^ 2 * ‖(V i (ket w₀)).ofLp w₂‖ ^ 2 = 0 :=
              sum_eq_zero fun w₂ hw => by simp [mem_compl.mp hw]
            rw [hAc, add_zero]
            refine sum_congr rfl fun w₂ hw => ?_
            simp only [hw, decide_true, ↓reduceIte]
            have h2 : ‖((-1 : ℂ) - 1)‖ ^ 2 = 4 := by
              rw [show (-1 : ℂ) - 1 = (-2 : ℝ) by push_cast; ring, Complex.norm_real,
                Real.norm_eq_abs]; norm_num
            rw [h2]
          simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [hbound]
          have herr := (hV i).2 hxi
          nlinarith [sq_nonneg ‖ψ.ofLp (i, true, w₁)‖]
        · have hbound : ∑ w₂ : W₂, ‖(if decide (w₂ ∈ Acc) then (-1 : ℂ) else 1) - (-1)‖ ^ 2 *
              ‖ψ.ofLp (i, true, w₁)‖ ^ 2 * ‖(V i (ket w₀)).ofLp w₂‖ ^ 2 =
              4 * ‖ψ.ofLp (i, true, w₁)‖ ^ 2 * measureProb (V i (ket w₀)) Accᶜ := by
            rw [measureProb, mul_sum, ← sum_add_sum_compl Acc]
            have hA : ∑ w₂ ∈ Acc, ‖(if decide (w₂ ∈ Acc) then (-1 : ℂ) else 1) - (-1)‖ ^ 2 *
                ‖ψ.ofLp (i, true, w₁)‖ ^ 2 * ‖(V i (ket w₀)).ofLp w₂‖ ^ 2 = 0 :=
              sum_eq_zero fun w₂ hw => by simp [hw]
            rw [hA, zero_add]
            refine sum_congr rfl fun w₂ hw => ?_
            simp only [mem_compl.mp hw, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h2 : ‖((1 : ℂ) - (-1))‖ ^ 2 = 4 := by
              rw [show (1 : ℂ) - (-1) = (2 : ℝ) by push_cast; ring, Complex.norm_real,
                Real.norm_eq_abs]; norm_num
            rw [h2]
          simp only [Bool.true_and, ↓reduceIte]
          rw [hbound, measureProb_compl, (V i).norm_map, norm_ket, one_pow]
          have herr := (hV i).1 hxi
          nlinarith [sq_nonneg ‖ψ.ofLp (i, true, w₁)‖]
    calc ∑ w₂ : W₂, ‖(acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀)) -
            ctrlInner V (tensorKet (phaseOracle x ψ) w₀)).ofLp (i, b, w₁, w₂)‖ ^ 2
        ≤ 4 * δ * ‖ψ.ofLp (i, b, w₁)‖ ^ 2 := hsum_w₂
      _ = 4 * δ * ‖ψ.ofLp (i, b, w₁)‖ ^ 2 := rfl
  have hrhs_sq : (2 * Real.sqrt δ * ‖ψ‖) ^ 2 = 4 * δ * ‖ψ‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hδ]; ring
  nlinarith [norm_nonneg (acceptPhaseFlip Acc (ctrlInner V (tensorKet ψ w₀)) -
    ctrlInner V (tensorKet (phaseOracle x ψ) w₀)),
    show 0 ≤ 2 * Real.sqrt δ * ‖ψ‖ by positivity]

/-- **Coherent Approximate-Oracle Composition Theorem**: running `T` queries of an outer algorithm
`(U, ψ₀)` with `approxPhaseOracle V Acc` (where each `V i` has error `≤ δ`) yields a final state
within Euclidean distance `2 * T * √δ` of the exact-oracle final state `run U ψ₀ x T ⊗ |w₀⟩`. -/
theorem coherent_oracle_compose {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₂]
    (U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁)
    (V : Fin N → (EuclideanSpace ℂ W₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ W₂))
    (Acc : Finset W₂) (w₀ : W₂) (x : Fin N → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ i : Fin N,
      (x i = true → 1 - δ ≤ measureProb (V i (ket w₀)) Acc) ∧
      (x i = false → measureProb (V i (ket w₀)) Acc ≤ δ))
    (ψ₀ : State N W₁) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) :
    ‖approxRun U V Acc (tensorKet ψ₀ w₀) T - tensorKet (run U ψ₀ x T) w₀‖ ≤
      2 * (T : ℝ) * Real.sqrt δ := by
  have hlift : ∀ (A : State N W₁ →ₗᵢ[ℂ] State N W₁) (φ : State N W₁),
      liftOuter A (tensorKet φ w₀) = tensorKet (A φ) w₀ := by
    intro A φ
    ext ⟨i, b, w₁, w₂⟩
    have h1 := slice_controlled (fun _ : W₂ => A) w₂ (tensorKet φ w₀)
    have h2 : slice w₂ (tensorKet φ w₀) = if w₂ = w₀ then φ else 0 := by
      ext ⟨i', b', w₁'⟩; simp only [slice_apply, tensorKet]
      split_ifs <;> rfl
    change (slice w₂ (controlled (fun _ : W₂ => A) (tensorKet φ w₀))).ofLp (i, b, w₁) = _
    rw [h1, h2]
    simp only [tensorKet, PiLp.toLp_apply]
    split_ifs <;> simp
  induction T with
  | zero =>
    simp only [approxRun, run, Nat.cast_zero, mul_zero, zero_mul]
    rw [hlift (U 0) ψ₀, sub_self, norm_zero]
  | succ t ih =>
    simp only [approxRun, run]
    rw [← hlift (U (t + 1))]
    rw [← map_sub, (liftOuter (U (t + 1))).norm_map]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (approxPhaseOracle V Acc (approxRun U V Acc (tensorKet ψ₀ w₀) t))
      (approxPhaseOracle V Acc (tensorKet (run U ψ₀ x t) w₀))
      (tensorKet (phaseOracle x (run U ψ₀ x t)) w₀)
    have hstep1 : ‖approxPhaseOracle V Acc (approxRun U V Acc (tensorKet ψ₀ w₀) t) -
        approxPhaseOracle V Acc (tensorKet (run U ψ₀ x t) w₀)‖ ≤ 2 * (t : ℝ) * Real.sqrt δ := by
      rw [← map_sub, (approxPhaseOracle V Acc).norm_map]
      exact ih
    have hstep2 : ‖approxPhaseOracle V Acc (tensorKet (run U ψ₀ x t) w₀) -
        tensorKet (phaseOracle x (run U ψ₀ x t)) w₀‖ ≤ 2 * Real.sqrt δ := by
      have h := norm_approxPhaseOracle_sub_exact V Acc w₀ x hδ hV (run U ψ₀ x t)
      rwa [norm_run, hψ₀, mul_one] at h
    push_cast
    linarith

/-- Born-rule measurement probabilities of two unit vectors differ by at most `2 ‖ψ - φ‖`. -/
theorem abs_measureProb_sub_le_of_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (S : Finset ι) :
    |measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖ := by
  classical
  let Pψ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if i ∈ S then ψ.ofLp i else 0
  let Pφ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if i ∈ S then φ.ofLp i else 0
  have h1 : ‖Pψ‖ ^ 2 = measureProb ψ S := by
    rw [EuclideanSpace.norm_sq_eq, measureProb, ← sum_add_sum_compl S]
    have h0 : ∑ i ∈ Sᶜ, ‖Pψ.ofLp i‖ ^ 2 = 0 :=
      sum_eq_zero fun i hi => by simp [Pψ, mem_compl.mp hi]
    rw [h0, add_zero]
    exact sum_congr rfl fun i hi => by simp [Pψ, hi]
  have h2 : ‖Pφ‖ ^ 2 = measureProb φ S := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    rw [← sum_add_sum_compl S]
    have h0 : ∑ i ∈ Sᶜ, ‖Pφ.ofLp i‖ ^ 2 = 0 :=
      sum_eq_zero fun i hi => by simp [Pφ, mem_compl.mp hi]
    rw [h0, add_zero]
    exact sum_congr rfl fun i hi => by simp [Pφ, hi]
  have hPψ_le : ‖Pψ‖ ≤ 1 := by
    have := measureProb_le_measureProb_univ ψ S
    rw [measureProb_univ, hψ, one_pow, ← h1] at this
    nlinarith [norm_nonneg Pψ]
  have hPφ_le : ‖Pφ‖ ≤ 1 := by
    have := measureProb_le_measureProb_univ φ S
    rw [measureProb_univ, hφ, one_pow, ← h2] at this
    nlinarith [norm_nonneg Pφ]
  have hdiff_le : ‖Pψ - Pφ‖ ≤ ‖ψ - φ‖ := by
    have hsq : ‖Pψ - Pφ‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_le_sum fun i _ => ?_
      simp only [PiLp.sub_apply, Pψ, Pφ]
      split_ifs
      · exact le_rfl
      · simp
    nlinarith [norm_nonneg (Pψ - Pφ), norm_nonneg (ψ - φ)]
  have habs_norm : |‖Pψ‖ - ‖Pφ‖| ≤ ‖Pψ - Pφ‖ := abs_norm_sub_norm_le Pψ Pφ
  rw [← h1, ← h2, show ‖Pψ‖ ^ 2 - ‖Pφ‖ ^ 2 = (‖Pψ‖ - ‖Pφ‖) * (‖Pψ‖ + ‖Pφ‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg Pψ) (norm_nonneg Pφ))]
  calc |‖Pψ‖ - ‖Pφ‖| * (‖Pψ‖ + ‖Pφ‖)
      ≤ ‖ψ - φ‖ * 2 := mul_le_mul (habs_norm.trans hdiff_le) (by linarith)
        (add_nonneg (norm_nonneg Pψ) (norm_nonneg Pφ)) (norm_nonneg (ψ - φ))
    _ = 2 * ‖ψ - φ‖ := by ring

/-- **Majority-vote parallel amplification**: if `2 m + 1` independent Bernoulli trials each err
with probability `p ∈ [0, 1 / 3]`, then the probability that at least `m + 1` trials err is at most
`(8 / 9) ^ m` (exponential decay in `m`, used to boost inner bounded-error oracles to error
`δ = O(1 / T²)` with only `O(log T)` repetitions). -/
theorem majority_amplification_error {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 1 / 3) (m : ℕ) :
    ∑ k ∈ (range (2 * m + 2)).filter (fun k => m + 1 ≤ k),
      ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)) ≤
    (8 / 9 : ℝ) ^ m := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hstep : ∀ k ∈ (range (2 * m + 2)).filter (fun k => m + 1 ≤ k),
      (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k) ≤
        ((2 : ℝ) ^ (m + 1))⁻¹ *
          ((Nat.choose (2 * m + 1) k : ℝ) * (2 * p) ^ k * (1 - p) ^ (2 * m + 1 - k)) := by
    intro k hk
    have hk_ge : m + 1 ≤ k := (mem_filter.mp hk).2
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk_ge
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ k := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact hpow
    calc (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)
        = 1 * ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)) := by ring
      _ ≤ (((2 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ k) *
          ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 : ℝ) ^ (m + 1))⁻¹ *
          ((Nat.choose (2 * m + 1) k : ℝ) * (2 * p) ^ k * (1 - p) ^ (2 * m + 1 - k)) := by
          rw [mul_pow]; ring
  calc ∑ k ∈ (range (2 * m + 2)).filter (fun k => m + 1 ≤ k),
        ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k))
      ≤ ∑ k ∈ (range (2 * m + 2)).filter (fun k => m + 1 ≤ k),
        ((2 : ℝ) ^ (m + 1))⁻¹ *
          ((Nat.choose (2 * m + 1) k : ℝ) * (2 * p) ^ k * (1 - p) ^ (2 * m + 1 - k)) :=
        sum_le_sum hstep
    _ = ((2 : ℝ) ^ (m + 1))⁻¹ * ∑ k ∈ (range (2 * m + 2)).filter (fun k => m + 1 ≤ k),
          ((Nat.choose (2 * m + 1) k : ℝ) * (2 * p) ^ k * (1 - p) ^ (2 * m + 1 - k)) := by
        rw [mul_sum]
    _ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ * ∑ k ∈ range (2 * m + 2),
          ((Nat.choose (2 * m + 1) k : ℝ) * (2 * p) ^ k * (1 - p) ^ (2 * m + 1 - k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ((2 : ℝ) ^ (m + 1))⁻¹ * (2 * p + (1 - p)) ^ (2 * m + 1) := by
        congr 1
        rw [add_pow]
        refine sum_congr rfl fun k _ => by ring
    _ = ((1 + p) / 2) * (((1 + p) ^ 2 / 2) ^ m) := by
        have h1 : 2 * p + (1 - p) = 1 + p := by ring
        rw [h1, pow_succ, pow_succ, mul_inv, pow_mul, div_pow]
        ring
    _ ≤ 1 * (8 / 9 : ℝ) ^ m := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by norm_num)
        refine pow_le_pow_left₀ (by positivity) ?_ m
        nlinarith
    _ = (8 / 9 : ℝ) ^ m := one_mul _

end Papers.arxiv_2510_15529
