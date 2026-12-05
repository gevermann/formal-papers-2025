module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_04960.Defs
public import Papers.arxiv_2507_04960.EulerGenusBounds
import Papers.arxiv_2507_04960.EulerGenusMinor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Bounded-Degree Local Covering LP Solver and `1`-Round Exact-`11` Planar LP Rounding

This module provides the two analytic engines behind `obs:localplanar` (`main.tex:389-391`):

1. A deterministic constant-round synchronous primal-dual multiplicative-weights solver
   (`lpRunPhases`) for bounded-degree covering linear programs (`deg(v) ≤ Δ_col`,
   `1 ≤ |e| ≤ Δ_row`), achieving primal feasibility (`lpRunPhases_feasible`) and an **exact local
   flow bound** (`lpRunPhases_local_bound`) with uniformity radius `1` in the hypergraph (hence
   independent of `ε` and of the number of LP rounds).
2. The `1`-round exact-`11` fractional dominating-set rounding theorem on planar graphs
   (`planar_lp_rounding_bound`) derived from `planar_five_degenerate_orientation`.
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph

public section

/-! ### 1. Deterministic Local Covering LP Solver (Bounded `Δ_col`, `Δ_row`) -/

/-- Multiplicative phase ratio `α = 1 + δ / 8`. -/
noncomputable def lpAlpha (δ : ℝ) : ℝ := 1 + δ / 8

/-- Inverse-temperature integer `B ≥ 4` satisfying `B ≥ 16 * (2 + log Δ_col) / δ`. -/
noncomputable def lpBetaNat (Δ_col : ℕ) (δ : ℝ) : ℕ :=
  max 4 (Nat.ceil (16 * (2 + Real.log (Δ_col : ℝ)) / δ))

/-- Step-size scale `η = δ / (4 * B)` so that `B * η = δ / 4`. -/
noncomputable def lpEta (Δ_col : ℕ) (δ : ℝ) : ℝ :=
  δ / (4 * (lpBetaNat Δ_col δ : ℝ))

/-- Phase-`k` threshold `τ_k = Δ_col / α^k`. -/
noncomputable def lpTau (Δ_col : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  (Δ_col : ℝ) / (lpAlpha δ) ^ k

private lemma pow_one_add_ge_linear {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    1 + (n : ℝ) * a ≤ (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (n : ℝ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (n : ℝ) * (a * a) := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg ha ha)
    linarith

private lemma lpNumPhases_exists {Δ_col : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, (Δ_col : ℝ) * Real.exp (lpBetaNat Δ_col δ : ℝ) ≤ (lpAlpha δ) ^ K := by
  let M : ℝ := (Δ_col : ℝ) * Real.exp (lpBetaNat Δ_col δ : ℝ)
  refine ⟨Nat.ceil (M / (δ / 8)), ?_⟩
  have h1 := pow_one_add_ge_linear (a := δ / 8) (by linarith) (Nat.ceil (M / (δ / 8)))
  have h2 : M / (δ / 8) ≤ (Nat.ceil (M / (δ / 8)) : ℝ) := Nat.le_ceil _
  have h3 : M ≤ (Nat.ceil (M / (δ / 8)) : ℝ) * (δ / 8) :=
    (div_le_iff₀ (by linarith)).mp h2
  dsimp only [lpAlpha]
  linarith

/-- Number of threshold phases `K` (smallest `K` with `Δ_col * exp B ≤ α^K`). -/
noncomputable def lpNumPhases (Δ_col : ℕ) (δ : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : 0 < δ then Nat.find (lpNumPhases_exists (Δ_col := Δ_col) h) else 0

/-- Number of synchronous substeps per phase (`Δ_row + 1`). -/
def lpSubsteps (Δ_row : ℕ) : ℕ := Δ_row + 1

/-- Residual exponential weight of constraint `e` under primal vector `x`. -/
noncomputable def lpConWeight {V E : Type*} [Fintype V] (mem : V → E → Prop)
    (β : ℝ) (x : V → ℝ) (e : E) : ℝ :=
  let _ := Classical.propDecidable
  Real.exp (-β * ∑ v : V, if mem v e then x v else 0)

/-- Weighted degree `W_v(x) = ∑_{e ∋ v} exp(-β * c_e(x))` of variable `v`. -/
noncomputable def lpVarWeight {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (β : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  let _ := Classical.propDecidable
  ∑ e : E, if mem v e then lpConWeight mem β x e else 0

/-- Single synchronous multiplicative-weights update at threshold `τ`. -/
noncomputable def lpOneStep {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (β stepSize τ : ℝ) (x : V → ℝ) : V → ℝ :=
  fun v => x v + if τ ≤ lpVarWeight mem β x v then stepSize else 0

/-- Run `k` descending threshold phases (starting from `x = 0`), with `Δ_row + 1` substeps each. -/
noncomputable def lpRunPhases {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (Δ_col Δ_row : ℕ) (δ : ℝ) : ℕ → (V → ℝ)
  | 0 => fun _ => 0
  | k + 1 =>
    (lpOneStep mem (lpBetaNat Δ_col δ : ℝ) (lpEta Δ_col δ / (Δ_row : ℝ))
      (lpTau Δ_col δ (k + 1)))^[lpSubsteps Δ_row] (lpRunPhases mem Δ_col Δ_row δ k)

/-- Final fractional covering vector produced by `lpRunPhases` after `lpNumPhases Δ_col δ`
phases. -/
noncomputable def lpSolve {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (Δ_col Δ_row : ℕ) (δ : ℝ) : V → ℝ :=
  lpRunPhases mem Δ_col Δ_row δ (lpNumPhases Δ_col δ)

/-- Initial iterate of `lpRunPhases` is identically zero. -/
theorem lpRunPhases_zero {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (Δ_col Δ_row : ℕ) (δ : ℝ) (v : V) :
    lpRunPhases mem Δ_col Δ_row δ 0 v = 0 := by rfl

/-- Step recurrence for `lpRunPhases`. -/
theorem lpRunPhases_succ {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (Δ_col Δ_row : ℕ) (δ : ℝ) (k : ℕ) :
    lpRunPhases mem Δ_col Δ_row δ (k + 1) =
      (lpOneStep mem (lpBetaNat Δ_col δ : ℝ) (lpEta Δ_col δ / (Δ_row : ℝ))
        (lpTau Δ_col δ (k + 1)))^[lpSubsteps Δ_row] (lpRunPhases mem Δ_col Δ_row δ k) := by rfl

/-- `lpSolve` equals `lpRunPhases` evaluated at `lpNumPhases Δ_col δ`. -/
theorem lpSolve_eq {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    (Δ_col Δ_row : ℕ) (δ : ℝ) :
    lpSolve mem Δ_col Δ_row δ = lpRunPhases mem Δ_col Δ_row δ (lpNumPhases Δ_col δ) := by rfl

/-- Elementary exponential upper bound: for `0 ≤ u ≤ c ≤ 1`, `exp (-u) ≤ 1 - (1 - c) * u`. -/
private lemma exp_neg_le_one_sub {u c : ℝ} (hu0 : 0 ≤ u) (huc : u ≤ c) :
    Real.exp (-u) ≤ 1 - (1 - c) * u := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have hexp : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos h1
  have hrat : 1 / (1 + u) ≤ 1 - (1 - c) * u := by
    rw [div_le_iff₀ hpos]
    have hcu : 0 ≤ c - u := by linarith
    have hc0 : 0 ≤ c := hu0.trans huc
    have hprod1 : 0 ≤ u * (c - u) := mul_nonneg hu0 hcu
    have hprod2 : 0 ≤ c * (u * u) := mul_nonneg hc0 (mul_nonneg hu0 hu0)
    linarith
  exact hexp.trans hrat

/-- `lpOneStep` increases `x` monotonically when `0 ≤ stepSize`. -/
private lemma lpOneStep_le {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {β stepSize τ : ℝ} (hs : 0 ≤ stepSize) (x : V → ℝ) (v : V) :
    x v ≤ lpOneStep mem β stepSize τ x v := by
  dsimp only [lpOneStep]; split_ifs <;> linarith

/-- Monotonicity of `lpConWeight` under pointwise increase of `x`. -/
private lemma lpConWeight_anti {V E : Type*} [Fintype V] (mem : V → E → Prop)
    {β : ℝ} (hβ : 0 ≤ β) {x y : V → ℝ} (hxy : ∀ v, x v ≤ y v) (e : E) :
    lpConWeight mem β y e ≤ lpConWeight mem β x e := by
  classical
  dsimp only [lpConWeight]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ v : V, if mem v e then x v else 0) ≤ ∑ v : V, if mem v e then y v else 0 := by
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs <;> [exact hxy v; exact le_rfl]
  nlinarith

/-- Monotonicity of `lpVarWeight` under pointwise increase of `x`. -/
private lemma lpVarWeight_anti {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {β : ℝ} (hβ : 0 ≤ β) {x y : V → ℝ} (hxy : ∀ v, x v ≤ y v) (v : V) :
    lpVarWeight mem β y v ≤ lpVarWeight mem β x v := by
  classical
  dsimp only [lpVarWeight]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact lpConWeight_anti mem hβ hxy e
  · exact le_rfl

/-- Iterated `lpOneStep` is non-decreasing in `x`. -/
private lemma lpOneStep_iterate_le {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {β stepSize τ : ℝ} (hs : 0 ≤ stepSize) (x : V → ℝ) (t : ℕ) (v : V) :
    x v ≤ (lpOneStep mem β stepSize τ)^[t] x v := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (lpOneStep_le mem hs x v).trans (ih _)

/-- Non-negativity of `lpRunPhases`. -/
theorem lpRunPhases_nonneg {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {Δ_col Δ_row : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (v : V) :
    0 ≤ lpRunPhases mem Δ_col Δ_row δ k v := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [lpRunPhases]
    have hBpos : (0 : ℝ) < (lpBetaNat Δ_col δ : ℝ) := by
      have : 4 ≤ lpBetaNat Δ_col δ := le_max_left _ _
      exact_mod_cast (by omega : 0 < lpBetaNat Δ_col δ)
    have hs : 0 ≤ lpEta Δ_col δ / (Δ_row : ℝ) := by
      dsimp only [lpEta]
      positivity
    exact (ih).trans (lpOneStep_iterate_le mem hs _ _ v)

/-- Non-negativity of `lpSolve`. -/
theorem lpSolve_nonneg {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {Δ_col Δ_row : ℕ} {δ : ℝ} (hδ : 0 < δ) (v : V) :
    0 ≤ lpSolve mem Δ_col Δ_row δ v :=
  lpRunPhases_nonneg mem hδ _ v

/-- Phase-end invariant: after `k` phases, every variable has weighted degree `W_v ≤ τ_k`. -/
private lemma lpRunPhases_varWeight_le {V E : Type*} [Fintype V] [Fintype E]
    (mem : V → E → Prop) {Δ_col Δ_row : ℕ} {δ : ℝ}
    (hcol : 1 ≤ Δ_col) (hrow : 1 ≤ Δ_row) (hδ : 0 < δ)
    (hdeg : ∀ v : V,
      (let _ := Classical.propDecidable; (Finset.univ.filter fun e => mem v e).card) ≤ Δ_col)
    (k : ℕ) (v : V) :
    lpVarWeight mem (lpBetaNat Δ_col δ : ℝ) (lpRunPhases mem Δ_col Δ_row δ k) v ≤
      lpTau Δ_col δ k := by
  classical
  set β : ℝ := (lpBetaNat Δ_col δ : ℝ)
  set η : ℝ := lpEta Δ_col δ
  set step : ℝ := η / (Δ_row : ℝ)
  have hBpos : 0 < β := by
    have : 4 ≤ lpBetaNat Δ_col δ := le_max_left _ _
    dsimp only [β]
    exact_mod_cast (by omega : 0 < lpBetaNat Δ_col δ)
  have hη_eq : β * η = δ / 4 := by
    dsimp only [β, η, lpEta]
    have hBne : (lpBetaNat Δ_col δ : ℝ) ≠ 0 := hBpos.ne'
    field_simp [hBne]
  have hstep_nn : 0 ≤ step := by dsimp only [step, η, lpEta]; positivity
  have hα_pos : 0 < lpAlpha δ := by dsimp only [lpAlpha]; linarith
  induction k with
  | zero =>
    dsimp only [lpRunPhases, lpVarWeight, lpConWeight, lpTau]
    simp only [pow_zero, div_one, ite_self, Finset.sum_const_zero, mul_zero,
      Real.exp_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun e => mem v e).card ≤ Δ_col := by convert hdeg v
    exact_mod_cast hcard
  | succ k ih =>
    set x₀ := lpRunPhases mem Δ_col Δ_row δ k
    set τ := lpTau Δ_col δ (k + 1)
    set S := lpSubsteps Δ_row
    set f := lpOneStep mem β step τ
    have hτ_prev : lpTau Δ_col δ k = lpAlpha δ * τ := by
      dsimp only [τ, lpTau]
      rw [pow_succ]
      field_simp [hα_pos.ne']
    have hW0 : lpVarWeight mem β x₀ v ≤ lpAlpha δ * τ := by
      rw [← hτ_prev]; exact ih
    by_contra hgt
    push Not at hgt
    -- Since `W_v` is non-increasing and still `> τ` at step `S`, `v` was active at every step `<
    -- S`.
    have hact : ∀ s < S, τ ≤ lpVarWeight mem β (f^[s] x₀) v := by
      intro s hs
      have hmono : ∀ a, f^[s] x₀ a ≤ f^[S] x₀ a := by
        intro a
        have hdiff : S = (S - s) + s := by omega
        rw [hdiff, Function.iterate_add_apply]
        exact lpOneStep_iterate_le mem hstep_nn (f^[s] x₀) (S - s) a
      have hle := lpVarWeight_anti mem hBpos.le hmono v
      exact le_of_lt (hgt.trans_le hle)
    have hinc : ∀ s ≤ S, x₀ v + (s : ℝ) * step ≤ f^[s] x₀ v := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        rw [Function.iterate_succ_apply']
        have hs' : τ ≤ lpVarWeight mem β (f^[s] x₀) v := hact s (by omega)
        have hstep_v : f (f^[s] x₀) v = f^[s] x₀ v + step := by
          simp [f, lpOneStep, hs']
        rw [hstep_v, Nat.cast_add, Nat.cast_one]
        linarith [ihs (by omega)]
    have hv_inc : x₀ v + η ≤ f^[S] x₀ v := by
      have h1 := hinc S le_rfl
      have hS_ge : η ≤ (S : ℝ) * step := by
        dsimp only [S, lpSubsteps, step]
        have hrow_pos : (0 : ℝ) < (Δ_row : ℝ) := by exact_mod_cast (by omega : 0 < Δ_row)
        have hη_nn : 0 ≤ η := by dsimp only [η, lpEta]; positivity
        rw [mul_div_assoc', le_div_iff₀ hrow_pos]
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith
      linarith
    have hW_drop : lpVarWeight mem β (f^[S] x₀) v ≤
      lpVarWeight mem β x₀ v * Real.exp (-(δ / 4)) := by
      dsimp only [lpVarWeight]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs with hve
      · dsimp only [lpConWeight]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum_inc : (∑ w : V, if mem w e then x₀ w else 0) + η ≤
            ∑ w : V, if mem w e then f^[S] x₀ w else 0 := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset V)
            (fun w => if mem w e then x₀ w else 0) (Finset.mem_univ v)
          have h2 := Finset.add_sum_erase (Finset.univ : Finset V)
            (fun w => if mem w e then f^[S] x₀ w else 0) (Finset.mem_univ v)
          have hrest : ∑ w ∈ Finset.univ.erase v, (if mem w e then x₀ w else 0) ≤
              ∑ w ∈ Finset.univ.erase v, (if mem w e then f^[S] x₀ w else 0) := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs
            · exact lpOneStep_iterate_le mem hstep_nn x₀ S w
            · exact le_rfl
          simp only [hve, ↓reduceIte] at h1 h2
          linarith
        nlinarith [hη_eq]
      · simp
    have hτ_pos : 0 < τ := by
      dsimp only [τ, lpTau]
      have hcol_pos : (0 : ℝ) < (Δ_col : ℝ) := by exact_mod_cast (by omega : 0 < Δ_col)
      exact div_pos hcol_pos (pow_pos hα_pos _)
    have hα_lt : lpAlpha δ * Real.exp (-(δ / 4)) < 1 := by
      have h1 : lpAlpha δ ≤ Real.exp (δ / 8) := by
        dsimp only [lpAlpha]; linarith [Real.add_one_le_exp (δ / 8)]
      have h2 : Real.exp (δ / 8) * Real.exp (-(δ / 4)) = Real.exp (-(δ / 8)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(δ / 8)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      calc
        lpAlpha δ * Real.exp (-(δ / 4)) ≤ Real.exp (δ / 8) * Real.exp (-(δ / 4)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-(δ / 8)) := h2
        _ < 1 := h3
    have hfinal : lpVarWeight mem β (f^[S] x₀) v < τ := by
      calc
        lpVarWeight mem β (f^[S] x₀) v
            ≤ lpVarWeight mem β x₀ v * Real.exp (-(δ / 4)) := hW_drop
        _ ≤ (lpAlpha δ * τ) * Real.exp (-(δ / 4)) :=
          mul_le_mul_of_nonneg_right hW0 (Real.exp_pos _).le
        _ = (lpAlpha δ * Real.exp (-(δ / 4))) * τ := by ring
        _ < 1 * τ := mul_lt_mul_of_pos_right hα_lt hτ_pos
        _ = τ := one_mul τ
    exact not_lt_of_ge (le_of_lt hgt) hfinal

/-- **Primal feasibility of `lpSolve`**: every nonempty constraint `e` has total primal mass at
least `1`. -/
theorem lpSolve_feasible {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {Δ_col Δ_row : ℕ} {δ : ℝ} (hcol : 1 ≤ Δ_col) (hrow : 1 ≤ Δ_row) (hδ : 0 < δ)
    (hdeg : ∀ v : V,
      (let _ := Classical.propDecidable; (Finset.univ.filter fun e => mem v e).card) ≤ Δ_col)
    (e : E) (hne : ∃ v : V, mem v e) :
    1 ≤ ∑ v : V,
      (let _ := Classical.propDecidable; if mem v e then lpSolve mem Δ_col Δ_row δ v else 0) := by
  classical
  obtain ⟨w, hwe⟩ := hne
  set K := lpNumPhases Δ_col δ
  set β : ℝ := (lpBetaNat Δ_col δ : ℝ)
  have hBpos : 0 < β := by
    have : 4 ≤ lpBetaNat Δ_col δ := le_max_left _ _
    dsimp only [β]
    exact_mod_cast (by omega : 0 < lpBetaNat Δ_col δ)
  have hW := lpRunPhases_varWeight_le mem hcol hrow hδ hdeg K w
  have hpe_le : lpConWeight mem β (lpSolve mem Δ_col Δ_row δ) e ≤
      lpVarWeight mem β (lpSolve mem Δ_col Δ_row δ) w := by
    dsimp only [lpVarWeight]
    have h1 := Finset.single_le_sum (f := fun e' : E =>
      if mem w e' then lpConWeight mem β (lpSolve mem Δ_col Δ_row δ) e' else 0)
      (fun e' _ => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) (Finset.mem_univ e)
    simp only [hwe, ↓reduceIte] at h1
    exact h1
  have hKspec : (Δ_col : ℝ) * Real.exp β ≤ (lpAlpha δ) ^ K := by
    simp only [K, lpNumPhases, hδ, ↓reduceDIte]
    exact Nat.find_spec (lpNumPhases_exists (Δ_col := Δ_col) hδ)
  have hα_pos : 0 < lpAlpha δ := by dsimp only [lpAlpha]; linarith
  have hτ_le : lpTau Δ_col δ K ≤ Real.exp (-β) := by
    dsimp only [lpTau]
    rw [div_le_iff₀ (pow_pos hα_pos K)]
    have hmul := mul_le_mul_of_nonneg_left hKspec (Real.exp_pos (-β)).le
    have hcancel : Real.exp (-β) * ((Δ_col : ℝ) * Real.exp β) = (Δ_col : ℝ) := by
      calc
        Real.exp (-β) * ((Δ_col : ℝ) * Real.exp β)
            = (Δ_col : ℝ) * (Real.exp (-β) * Real.exp β) := by ring
        _ = (Δ_col : ℝ) * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = (Δ_col : ℝ) := mul_one _
    linarith
  have hexp_le : Real.exp (-β * ∑ v : V, if mem v e then lpSolve mem Δ_col Δ_row δ v else 0) ≤
      Real.exp (-β) :=
    (hpe_le.trans hW).trans hτ_le
  have harg := Real.exp_le_exp.mp hexp_le
  have hsum_eq : (∑ v : V, if mem v e then lpSolve mem Δ_col Δ_row δ v else 0) =
      ∑ v : V,
        (let _ := Classical.propDecidable; if mem v e then lpSolve mem Δ_col Δ_row δ v else 0) := by
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  rw [← hsum_eq]
  nlinarith

/-- Single-step local flow inequality for `lpOneStep`. -/
private lemma lpOneStep_flow {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {β stepSize τ c : ℝ} {Δ_row : ℕ}
    (hβ : 0 < β) (hs : 0 ≤ stepSize) (hτ : 0 < τ) (hc : c < 1)
    (hstep_bound : β * (Δ_row : ℝ) * stepSize ≤ c)
    (hrow : ∀ e : E,
      (let _ := Classical.propDecidable; (Finset.univ.filter fun v => mem v e).card) ≤ Δ_row)
    (x : V → ℝ) :
    ∃ f : V → E → ℝ,
      (∀ v e, 0 ≤ f v e) ∧
      (∀ v e, ¬ mem v e → f v e = 0) ∧
      (∀ v, lpOneStep mem β stepSize τ x v - x v = ∑ e : E, f v e) ∧
      (∀ e, ∑ v : V, f v e ≤
        (lpConWeight mem β x e - lpConWeight mem β (lpOneStep mem β stepSize τ x) e) /
          ((1 - c) * β * τ)) := by
  classical
  let f : V → E → ℝ := fun v e =>
    if mem v e ∧ τ ≤ lpVarWeight mem β x v then
      (lpConWeight mem β x e / lpVarWeight mem β x v) * stepSize
    else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro v e
    dsimp only [f]
    split_ifs with h
    · have hWpos : 0 < lpVarWeight mem β x v := hτ.trans_le h.2
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le hWpos.le) hs
    · exact le_rfl
  · intro v e hne
    simp [f, hne]
  · intro v
    dsimp only [lpOneStep, f]
    by_cases hact : τ ≤ lpVarWeight mem β x v
    · simp only [hact, and_true, ↓reduceIte, add_sub_cancel_left]
      have hWpos : 0 < lpVarWeight mem β x v := hτ.trans_le hact
      have hsum : ∑ e : E, (if mem v e then
            (lpConWeight mem β x e / lpVarWeight mem β x v) * stepSize else 0) =
          (∑ e : E, if mem v e then lpConWeight mem β x e else 0) /
            lpVarWeight mem β x v * stepSize := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hve : mem v e <;> simp [hve]
      rw [hsum]
      change stepSize = (lpVarWeight mem β x v / lpVarWeight mem β x v) * stepSize
      rw [div_self hWpos.ne', one_mul]
    · simp only [hact, ↓reduceIte, add_zero, sub_self]
      symm
      refine Finset.sum_eq_zero fun e _ => by simp
  · intro e
    set x' := lpOneStep mem β stepSize τ x
    set Δc : ℝ := ∑ v : V, if mem v e then (x' v - x v) else 0
    have hΔc_nn : 0 ≤ Δc := Finset.sum_nonneg fun v _ => by
      split_ifs <;> [exact sub_nonneg.mpr (lpOneStep_le mem hs x v); exact le_rfl]
    have hΔc_le : Δc ≤ (Δ_row : ℝ) * stepSize := by
      calc
        Δc ≤ ∑ v : V, if mem v e then stepSize else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs
          · dsimp only [x', lpOneStep]; split_ifs <;> linarith
          · exact le_rfl
        _ = ((Finset.univ.filter fun v => mem v e).card : ℝ) * stepSize := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Δ_row : ℝ) * stepSize := by
          have hcard : (Finset.univ.filter fun v => mem v e).card ≤ Δ_row := by convert hrow e
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hs
    have hu_le : β * Δc ≤ c := by
      calc
        β * Δc ≤ β * ((Δ_row : ℝ) * stepSize) := mul_le_mul_of_nonneg_left hΔc_le hβ.le
        _ = β * (Δ_row : ℝ) * stepSize := by ring
        _ ≤ c := hstep_bound
    have hexp_drop : lpConWeight mem β x' e ≤
        lpConWeight mem β x e * (1 - (1 - c) * (β * Δc)) := by
      have hce_eq : (∑ v : V, if mem v e then x' v else 0) =
          (∑ v : V, if mem v e then x v else 0) + Δc := by
        dsimp only [Δc]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      dsimp only [lpConWeight]
      rw [hce_eq, mul_add, Real.exp_add, show -β * Δc = -(β * Δc) by ring]
      exact mul_le_mul_of_nonneg_left
        (exp_neg_le_one_sub (mul_nonneg hβ.le hΔc_nn) hu_le) (Real.exp_pos _).le
    have hpe_diff : (1 - c) * β * (lpConWeight mem β x e * Δc) ≤
        lpConWeight mem β x e - lpConWeight mem β x' e := by
      linarith
    have hsum_f : ∑ v : V, f v e ≤ (1 / τ) * (lpConWeight mem β x e * Δc) := by
      rw [one_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [f, x', lpOneStep]
      by_cases hve : mem v e
      · by_cases hact : τ ≤ lpVarWeight mem β x v
        · simp only [hve, hact, and_self, ↓reduceIte, add_sub_cancel_left]
          have hinv : (lpVarWeight mem β x v)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ hact
          have hce_nn : 0 ≤ lpConWeight mem β x e := (Real.exp_pos _).le
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv hce_nn) hs
          have hL : lpConWeight mem β x e / lpVarWeight mem β x v * stepSize =
              lpConWeight mem β x e * (lpVarWeight mem β x v)⁻¹ * stepSize := by ring
          have hR : τ⁻¹ * (lpConWeight mem β x e * stepSize) =
              lpConWeight mem β x e * τ⁻¹ * stepSize := by ring
          linarith
        · simp [hve, hact]
      · simp [hve]
    have hden_pos : 0 < (1 - c) * β * τ := mul_pos (mul_pos (by linarith) hβ) hτ
    rw [le_div_iff₀ hden_pos]
    calc
      (∑ v : V, f v e) * ((1 - c) * β * τ)
          ≤ ((1 / τ) * (lpConWeight mem β x e * Δc)) * ((1 - c) * β * τ) :=
        mul_le_mul_of_nonneg_right hsum_f hden_pos.le
      _ = (1 - c) * β * (lpConWeight mem β x e * Δc) := by field_simp [hτ.ne']
      _ ≤ lpConWeight mem β x e - lpConWeight mem β x' e := hpe_diff

/-- Phase-level local flow inequality across `t` iterations of `lpOneStep` at threshold `τ`. -/
private lemma lpPhase_flow {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {β stepSize τ c : ℝ} {Δ_row : ℕ}
    (hβ : 0 < β) (hs : 0 ≤ stepSize) (hτ : 0 < τ) (hc : c < 1)
    (hstep_bound : β * (Δ_row : ℝ) * stepSize ≤ c)
    (hrow : ∀ e : E,
      (let _ := Classical.propDecidable; (Finset.univ.filter fun v => mem v e).card) ≤ Δ_row)
    (x₀ : V → ℝ) (t : ℕ) :
    ∃ f : V → E → ℝ,
      (∀ v e, 0 ≤ f v e) ∧
      (∀ v e, ¬ mem v e → f v e = 0) ∧
      (∀ v, (lpOneStep mem β stepSize τ)^[t] x₀ v - x₀ v = ∑ e : E, f v e) ∧
      (∀ e, ∑ v : V, f v e ≤
        (lpConWeight mem β x₀ e - lpConWeight mem β ((lpOneStep mem β stepSize τ)^[t] x₀) e) /
          ((1 - c) * β * τ)) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, fun v => by simp, fun e => by simp⟩
  | succ t ih =>
    obtain ⟨f₁, hf1_nn, hf1_supp, hf1_v, hf1_e⟩ := ih
    set x_t := (lpOneStep mem β stepSize τ)^[t] x₀
    obtain ⟨f₂, hf2_nn, hf2_supp, hf2_v, hf2_e⟩ :=
      lpOneStep_flow mem hβ hs hτ hc hstep_bound hrow x_t
    refine ⟨fun v e => f₁ v e + f₂ v e,
      fun v e => add_nonneg (hf1_nn v e) (hf2_nn v e),
      fun v e hne => by dsimp only; rw [hf1_supp v e hne, hf2_supp v e hne, add_zero],
      fun v => ?_, fun e => ?_⟩
    · rw [Function.iterate_succ_apply', Finset.sum_add_distrib, ← hf1_v v, ← hf2_v v]
      ring
    · rw [Function.iterate_succ_apply', Finset.sum_add_distrib]
      have hadd := add_le_add (hf1_e e) (hf2_e e)
      have htel : (lpConWeight mem β x₀ e - lpConWeight mem β x_t e) / ((1 - c) * β * τ) +
          (lpConWeight mem β x_t e - lpConWeight mem β (lpOneStep mem β stepSize τ x_t) e) /
            ((1 - c) * β * τ) =
          (lpConWeight mem β x₀ e - lpConWeight mem β (lpOneStep mem β stepSize τ x_t) e) /
            ((1 - c) * β * τ) := by
        rw [← add_div]; congr 1; ring
      linarith

/-- **Local `(1 + δ)` primal-dual optimality of `lpSolve`**: for every subset `S_var` of variables
and every nonnegative vector `xStar` covering all constraints incident to `S_var`,
`∑_{v ∈ S_var} lpSolve v ≤ (1 + δ) * ∑_{w : V} xStar w`. -/
theorem lpSolve_local_bound {V E : Type*} [Fintype V] [Fintype E] (mem : V → E → Prop)
    {Δ_col Δ_row : ℕ} {δ : ℝ}
    (hcol : 1 ≤ Δ_col) (hrow_pos : 1 ≤ Δ_row) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hdeg : ∀ v : V,
      (let _ := Classical.propDecidable; (Finset.univ.filter fun e => mem v e).card) ≤ Δ_col)
    (hrow : ∀ e : E,
      (let _ := Classical.propDecidable; (Finset.univ.filter fun v => mem v e).card) ≤ Δ_row)
    (S_var : Finset V) (xStar : V → ℝ) (hxStar_nn : ∀ w, 0 ≤ xStar w)
    (hxStar_cov : ∀ e : E, (∃ v ∈ S_var, mem v e) →
      1 ≤ ∑ w : V, (let _ := Classical.propDecidable; if mem w e then xStar w else 0)) :
    ∑ v ∈ S_var, lpSolve mem Δ_col Δ_row δ v ≤ (1 + δ) * ∑ w : V, xStar w := by
  classical
  set K := lpNumPhases Δ_col δ
  set β : ℝ := (lpBetaNat Δ_col δ : ℝ)
  set η : ℝ := lpEta Δ_col δ
  set step : ℝ := η / (Δ_row : ℝ)
  set α : ℝ := lpAlpha δ
  have hB_ge4 : 4 ≤ lpBetaNat Δ_col δ := le_max_left _ _
  have hBpos : 0 < β := by dsimp only [β]; exact_mod_cast (by omega : 0 < lpBetaNat Δ_col δ)
  have hrow_r : (0 : ℝ) < (Δ_row : ℝ) := by exact_mod_cast (by omega : 0 < Δ_row)
  have hcol_r : (0 : ℝ) < (Δ_col : ℝ) := by exact_mod_cast (by omega : 0 < Δ_col)
  have hα_gt1 : 1 < α := by dsimp only [α, lpAlpha]; linarith
  have hα_pos : 0 < α := by linarith
  have hη_eq : β * η = δ / 4 := by
    dsimp only [β, η, lpEta]
    have hBne : (lpBetaNat Δ_col δ : ℝ) ≠ 0 := hBpos.ne'
    field_simp [hBne]
  have hstep_nn : 0 ≤ step := by dsimp only [step, η, lpEta]; positivity
  have hstep_bound : β * (Δ_row : ℝ) * step ≤ δ / 4 := by
    have : β * (Δ_row : ℝ) * step = β * η := by dsimp only [step]; field_simp [hrow_r.ne']
    linarith
  have hphase_ex : ∀ k : ℕ, ∃ f : V → E → ℝ,
      (∀ v e, 0 ≤ f v e) ∧
      (∀ v e, ¬ mem v e → f v e = 0) ∧
      (∀ v, lpRunPhases mem Δ_col Δ_row δ (k + 1) v - lpRunPhases mem Δ_col Δ_row δ k v =
        ∑ e : E, f v e) ∧
      (∀ e, ∑ v : V, f v e ≤
        (lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) e -
          lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ (k + 1)) e) /
            ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1))) := by
    intro k
    have hτ_pos : 0 < lpTau Δ_col δ (k + 1) := div_pos hcol_r (pow_pos hα_pos _)
    exact lpPhase_flow mem hBpos hstep_nn hτ_pos (by linarith) hstep_bound hrow
      (lpRunPhases mem Δ_col Δ_row δ k) (lpSubsteps Δ_row)
  choose fPh hf_nn hf_supp hf_v hf_e using hphase_ex
  let fTot : V → E → ℝ := fun v e => ∑ k ∈ Finset.range K, fPh k v e
  let y : E → ℝ := fun e =>
    ∑ k ∈ Finset.range K,
      (lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) e -
        lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ (k + 1)) e) /
          ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1))
  have hfTot_nn : ∀ v e, 0 ≤ fTot v e := fun v e =>
    Finset.sum_nonneg fun k _ => hf_nn k v e
  have hfTot_supp : ∀ v e, ¬ mem v e → fTot v e = 0 := fun v e hne =>
    Finset.sum_eq_zero fun k _ => hf_supp k v e hne
  have hfTot_v : ∀ v, lpSolve mem Δ_col Δ_row δ v = ∑ e : E, fTot v e := by
    intro v
    dsimp only [fTot]
    rw [Finset.sum_comm]
    have htel : ∑ k ∈ Finset.range K, (∑ e : E, fPh k v e) =
        ∑ k ∈ Finset.range K,
          (lpRunPhases mem Δ_col Δ_row δ (k + 1) v - lpRunPhases mem Δ_col Δ_row δ k v) :=
      Finset.sum_congr rfl fun k _ => (hf_v k v).symm
    rw [htel, Finset.sum_range_sub (fun k => lpRunPhases mem Δ_col Δ_row δ k v) K]
    change lpRunPhases mem Δ_col Δ_row δ K v = lpRunPhases mem Δ_col Δ_row δ K v - 0
    ring
  have hfTot_e : ∀ e, ∑ v : V, fTot v e ≤ y e := by
    intro e
    dsimp only [fTot, y]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => hf_e k e
  have hy_nn : ∀ e, 0 ≤ y e := fun e =>
    (Finset.sum_nonneg fun v _ => hfTot_nn v e).trans (hfTot_e e)
  -- Key Abel summation: `∀ w : V, ∑_{e ∋ w} y e ≤ 1 + δ`!
  have hy_pack : ∀ w : V, ∑ e : E, (if mem w e then y e else 0) ≤ 1 + δ := by
    intro w
    let a : ℕ → ℝ := fun k => lpVarWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) w
    have ha_nn : ∀ k, 0 ≤ a k := fun k => Finset.sum_nonneg fun e _ => by
      split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    have ha_le : ∀ k, a k ≤ lpTau Δ_col δ k := fun k =>
      lpRunPhases_varWeight_le mem hcol hrow_pos hδ0 hdeg k w
    have hsum_eq : ∑ e : E, (if mem w e then y e else 0) =
        (1 / ((1 - δ / 4) * β)) *
          ∑ k ∈ Finset.range K, (a k - a (k + 1)) / lpTau Δ_col δ (k + 1) := by
      dsimp only [y]
      have h1 : ∑ e : E, (if mem w e then
          ∑ k ∈ Finset.range K,
            (lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) e -
              lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ (k + 1)) e) /
                ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1)) else 0) =
          ∑ k ∈ Finset.range K, ∑ e : E, (if mem w e then
            (lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) e -
              lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ (k + 1)) e) /
                ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1)) else 0) := by
        calc
          _ = ∑ e : E, ∑ k ∈ Finset.range K, (if mem w e then
                (lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) e -
                  lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ (k + 1)) e) /
                    ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1)) else 0) :=
            Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
          _ = _ := Finset.sum_comm
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : ∑ e : E, (if mem w e then
          (lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ k) e -
            lpConWeight mem β (lpRunPhases mem Δ_col Δ_row δ (k + 1)) e) /
              ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1)) else 0) =
          (a k - a (k + 1)) / ((1 - δ / 4) * β * lpTau Δ_col δ (k + 1)) := by
        dsimp only [a, lpVarWeight]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [h2, one_div, inv_mul_eq_div, div_div, mul_comm (lpTau Δ_col δ (k + 1))]
    -- Bound `∑ k ∈ range K, (a k - a (k + 1)) / τ (k + 1)` by `K * (α - 1) + 1` (or `α * ...`)!
    have habel : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, (a k - a (k + 1)) / lpTau Δ_col δ (k + 1) ≤
          α + (m : ℝ) * (α - 1) - a m / lpTau Δ_col δ m := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
        have h0 : a 0 / lpTau Δ_col δ 0 ≤ 1 := by
          have hτ0 : 0 < lpTau Δ_col δ 0 := by dsimp only [lpTau]; simp [hcol_r]
          exact (div_le_one hτ0).mpr (ha_le 0)
        linarith
      | succ m ihm =>
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        have hτm_pos : 0 < lpTau Δ_col δ m := div_pos hcol_r (pow_pos hα_pos m)
        have hτm1 : lpTau Δ_col δ m = α * lpTau Δ_col δ (m + 1) := by
          dsimp only [lpTau, α]
          rw [pow_succ, mul_div_assoc', mul_comm (lpAlpha δ) (Δ_col : ℝ),
            mul_div_mul_right _ _ hα_pos.ne']
        have hdiff : a m / lpTau Δ_col δ (m + 1) - a m / lpTau Δ_col δ m ≤ α - 1 := by
          have heq : a m / lpTau Δ_col δ (m + 1) - a m / lpTau Δ_col δ m =
              (a m / lpTau Δ_col δ m) * (α - 1) := by
            rw [hτm1]; field_simp [hα_pos.ne', (div_pos hcol_r (pow_pos hα_pos (m + 1))).ne']
          rw [heq]
          have hle1 : a m / lpTau Δ_col δ m ≤ 1 := (div_le_one hτm_pos).mpr (ha_le m)
          nlinarith
        have hsub : (a m - a (m + 1)) / lpTau Δ_col δ (m + 1) =
            a m / lpTau Δ_col δ (m + 1) - a (m + 1) / lpTau Δ_col δ (m + 1) := sub_div _ _ _
        linarith
    have hK_abel : ∑ k ∈ Finset.range K, (a k - a (k + 1)) / lpTau Δ_col δ (k + 1) ≤
        α + (K : ℝ) * (α - 1) := by
      have h1 := habel K
      have hτK_pos : 0 < lpTau Δ_col δ K := div_pos hcol_r (pow_pos hα_pos K)
      have hnn : 0 ≤ a K / lpTau Δ_col δ K := div_nonneg (ha_nn K) hτK_pos.le
      linarith
    have hK_bound : α + (K : ℝ) * (α - 1) ≤ α * (2 + Real.log (Δ_col : ℝ) + β) := by
      by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero, zero_mul, add_zero]
        have hlog_nn : 0 ≤ Real.log (Δ_col : ℝ) := Real.log_nonneg (by exact_mod_cast hcol)
        nlinarith
      · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
        have hmin : (lpAlpha δ) ^ (K - 1) < (Δ_col : ℝ) * Real.exp β := by
          have hlt := Nat.find_min (lpNumPhases_exists (Δ_col := Δ_col) hδ0)
            (show K - 1 < Nat.find (lpNumPhases_exists (Δ_col := Δ_col) hδ0) by
              have : K = Nat.find (lpNumPhases_exists (Δ_col := Δ_col) hδ0) := by
                simp only [K, lpNumPhases, hδ0, ↓reduceDIte]
              omega)
          linarith
        have hlog_le : ((K - 1 : ℕ) : ℝ) * Real.log α ≤ Real.log (Δ_col : ℝ) + β := by
          have h1 : Real.log (α ^ (K - 1)) ≤ Real.log ((Δ_col : ℝ) * Real.exp β) :=
            Real.log_le_log (pow_pos hα_pos _) hmin.le
          rw [Real.log_pow, Real.log_mul hcol_r.ne' (Real.exp_pos β).ne', Real.log_exp] at h1
          exact h1
        have hlog_α : (α - 1) / α ≤ Real.log α := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hα_pos)
          rw [Real.log_inv] at h1
          have h2 : 1 - α⁻¹ = (α - 1) / α := by field_simp [hα_pos.ne']
          linarith
        have hKm1 : ((K - 1 : ℕ) : ℝ) * (α - 1) ≤ α * (Real.log (Δ_col : ℝ) + β) := by
          have h1 : ((K - 1 : ℕ) : ℝ) * ((α - 1) / α) ≤ Real.log (Δ_col : ℝ) + β :=
            (mul_le_mul_of_nonneg_left hlog_α (Nat.cast_nonneg _)).trans hlog_le
          have h2 : ((K - 1 : ℕ) : ℝ) * (α - 1) =
              α * (((K - 1 : ℕ) : ℝ) * ((α - 1) / α)) := by field_simp [hα_pos.ne']
          rw [h2]
          exact mul_le_mul_of_nonneg_left h1 hα_pos.le
        have hK_eq : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
          have : K = (K - 1) + 1 := by omega
          exact_mod_cast this
        rw [hK_eq]
        nlinarith
    have hB_ge : 16 * (2 + Real.log (Δ_col : ℝ)) / δ ≤ β := by
      have h1 : 16 * (2 + Real.log (Δ_col : ℝ)) / δ ≤
          (Nat.ceil (16 * (2 + Real.log (Δ_col : ℝ)) / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (16 * (2 + Real.log (Δ_col : ℝ)) / δ) : ℝ) ≤ β := by
        dsimp only [β, lpBetaNat]; exact_mod_cast le_max_right 4 _
      exact h1.trans h2
    have hlogB : (2 + Real.log (Δ_col : ℝ)) / β ≤ δ / 16 := by
      rw [div_le_iff₀ hBpos]
      have hmul := (div_le_iff₀ hδ0).mp hB_ge
      nlinarith
    have hden_pos : 0 < (1 - δ / 4) * β := mul_pos (by linarith) hBpos
    rw [hsum_eq, one_div, inv_mul_eq_div, div_le_iff₀ hden_pos]
    calc
      ∑ k ∈ Finset.range K, (a k - a (k + 1)) / lpTau Δ_col δ (k + 1)
          ≤ α * (2 + Real.log (Δ_col : ℝ) + β) := hK_abel.trans hK_bound
      _ ≤ α * ((δ / 16) * β + β) := by
        have h1 : 2 + Real.log (Δ_col : ℝ) ≤ (δ / 16) * β := (div_le_iff₀ hBpos).mp hlogB
        nlinarith
      _ = α * (1 + δ / 16) * β := by ring
      _ ≤ (1 + δ) * ((1 - δ / 4) * β) := by
        dsimp only [α, lpAlpha]
        have hpoly : (1 + δ / 8) * (1 + δ / 16) ≤ (1 + δ) * (1 - δ / 4) := by nlinarith
        nlinarith
  -- Final 6-line local charging inequality over `S_var`!
  let Ehit : Finset E := Finset.univ.filter fun e => ∃ v ∈ S_var, mem v e
  calc
    ∑ v ∈ S_var, lpSolve mem Δ_col Δ_row δ v
        = ∑ v ∈ S_var, ∑ e : E, fTot v e := Finset.sum_congr rfl fun v _ => hfTot_v v
    _ = ∑ v ∈ S_var, ∑ e ∈ Ehit, fTot v e := by
      refine Finset.sum_congr rfl fun v hv => ?_
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
      have hne : ¬ mem v e := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, h⟩)
      exact hfTot_supp v e hne
    _ = ∑ e ∈ Ehit, ∑ v ∈ S_var, fTot v e := Finset.sum_comm
    _ ≤ ∑ e ∈ Ehit, ∑ v : V, fTot v e :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_univ_sum_of_nonneg (fun v => hfTot_nn v e)
    _ ≤ ∑ e ∈ Ehit, y e := Finset.sum_le_sum fun e _ => hfTot_e e
    _ ≤ ∑ e ∈ Ehit, (∑ w : V, if mem w e then xStar w else 0) * y e := by
      refine Finset.sum_le_sum fun e he => ?_
      have hcov : 1 ≤ ∑ w : V, if mem w e then xStar w else 0 := by
        have h1 := hxStar_cov e (Finset.mem_filter.mp he).2
        convert h1
      nlinarith [hy_nn e]
    _ = ∑ e ∈ Ehit, ∑ w : V, (if mem w e then xStar w * y e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    _ = ∑ w : V, ∑ e ∈ Ehit, (if mem w e then xStar w * y e else 0) := Finset.sum_comm
    _ = ∑ w : V, xStar w * ∑ e ∈ Ehit, (if mem w e then y e else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    _ ≤ ∑ w : V, xStar w * ∑ e : E, (if mem w e then y e else 0) := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun e => by split_ifs <;> [exact hy_nn e; exact le_rfl])
        (hxStar_nn w)
    _ ≤ ∑ w : V, xStar w * (1 + δ) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hy_pack w) (hxStar_nn w)
    _ = (1 + δ) * ∑ w : V, xStar w := by rw [← Finset.sum_mul, mul_comm]

/-! ### 2. `1`-Step Congruence for Local Ball Simulation of `lpRunPhases` -/

/-- Single-step local congruence: if two hypergraphs agree bijectively on the constraints incident
to `v₁` and on all variables in those constraints, and `x₁` matches `x₂` on those variables, then
`lpOneStep` produces the exact same value at `v₁` and `φV v₁`. -/
theorem lpOneStep_congr {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    {mem₁ : V₁ → E₁ → Prop} {mem₂ : V₂ → E₂ → Prop}
    {β stepSize τ : ℝ} {x₁ : V₁ → ℝ} {x₂ : V₂ → ℝ}
    (φV : V₁ → V₂) (φE : E₁ → E₂) (v₁ : V₁)
    (hE_inj : ∀ e a : E₁, mem₁ v₁ e → mem₁ v₁ a → φE e = φE a → e = a)
    (hE_map : ∀ e : E₁, mem₁ v₁ e → mem₂ (φV v₁) (φE e))
    (hE_surj : ∀ e₂ : E₂, mem₂ (φV v₁) e₂ → ∃ e₁ : E₁, mem₁ v₁ e₁ ∧ φE e₁ = e₂)
    (hV_inj : ∀ e : E₁, mem₁ v₁ e → ∀ w a : V₁, mem₁ w e → mem₁ a e → φV w = φV a → w = a)
    (hV_map : ∀ e : E₁, mem₁ v₁ e → ∀ w : V₁, mem₁ w e → mem₂ (φV w) (φE e))
    (hV_surj : ∀ e : E₁, mem₁ v₁ e → ∀ w₂ : V₂, mem₂ w₂ (φE e) →
      ∃ w₁ : V₁, mem₁ w₁ e ∧ φV w₁ = w₂)
    (hx_v : x₁ v₁ = x₂ (φV v₁))
    (hx_nbr : ∀ e : E₁, mem₁ v₁ e → ∀ w : V₁, mem₁ w e → x₁ w = x₂ (φV w)) :
    lpOneStep mem₁ β stepSize τ x₁ v₁ = lpOneStep mem₂ β stepSize τ x₂ (φV v₁) := by
  classical
  have hcon_eq : ∀ e : E₁, mem₁ v₁ e →
      lpConWeight mem₁ β x₁ e = lpConWeight mem₂ β x₂ (φE e) := by
    intro e he
    dsimp only [lpConWeight]
    congr 2
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun w _ => φV w) ?_ ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV_map e he w (Finset.mem_filter.mp hw).2⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      exact hV_inj e he w₁ w₂ (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 heq
    · intro w₂ hw₂
      obtain ⟨w₁, hw₁, rfl⟩ := hV_surj e he w₂ (Finset.mem_filter.mp hw₂).2
      exact ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁⟩, rfl⟩
    · intro w hw
      exact hx_nbr e he w (Finset.mem_filter.mp hw).2
  have hW_eq : lpVarWeight mem₁ β x₁ v₁ = lpVarWeight mem₂ β x₂ (φV v₁) := by
    dsimp only [lpVarWeight]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ => φE e) ?_ ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_map e (Finset.mem_filter.mp he).2⟩
    · intro e₁ he₁ e₂ he₂ heq
      exact hE_inj e₁ e₂ (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 heq
    · intro e₂ he₂
      obtain ⟨e₁, he₁, rfl⟩ := hE_surj e₂ (Finset.mem_filter.mp he₂).2
      exact ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩, rfl⟩
    · intro e he
      exact hcon_eq e (Finset.mem_filter.mp he).2
  dsimp only [lpOneStep]
  rw [hx_v, hW_eq]

/-! ### 3. `1`-Round Exact-`11` Planar LP Rounding (`planar_five_degenerate_orientation`) -/

/-- **Exact-`11` planar fractional dominating-set rounding**: on any planar graph `G`, given a
pre-selected set `D_pre` and nonnegative weights `x : V → ℝ` dominating every `u ∉ N[D_pre]`
(`∑_{v ∈ N[u]} x v ≥ 1`), setting `D_hi = {v | x v ≥ 1 / 11}` and
`U_fin = V \ N[D_pre ∪ D_hi]` produces a dominating set `D_pre ∪ D_hi ∪ U_fin` such that for
every `W : Set V`:
`|((D_hi ∪ U_fin) ∩ W)| ≤ 11 * ∑_{v ∈ N[W]} x v`. -/
theorem planar_lp_rounding_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) (D_pre : Set V) (x : V → ℝ) (hx_nn : ∀ v, 0 ≤ x v)
    (hx_cov : ∀ u : V, u ∉ closedNbhdSet G D_pre →
      1 ≤ ∑ v : V, (let _ := Classical.propDecidable; if v ∈ closedNbhd G u then x v else 0)) :
    let D_hi : Set V := {v : V | (1 : ℝ) / 11 ≤ x v}
    let U_fin : Set V := {u : V | u ∉ closedNbhdSet G (D_pre ∪ D_hi)}
    Dominates G (D_pre ∪ D_hi ∪ U_fin) Set.univ ∧
      ∀ W : Set V,
        (((D_hi ∪ U_fin) ∩ W).ncard : ℝ) ≤
          11 * ∑ v : V,
            (let _ := Classical.propDecidable; if v ∈ closedNbhdSet G W then x v else 0) := by
  classical
  intro D_hi U_fin
  constructor
  · rw [dominates_iff]
    intro v _
    by_cases hv : v ∈ closedNbhdSet G (D_pre ∪ D_hi)
    · rw [closedNbhdSet_eq] at hv ⊢
      exact closedBallSet_mono le_rfl Set.subset_union_left hv
    · exact mem_closedNbhdSet_iff.mpr (Or.inl (Or.inr hv))
  · intro W
    obtain ⟨ord, hord⟩ := planar_five_degenerate_orientation hG
    let DhiW : Finset V := Finset.univ.filter fun v => v ∈ D_hi ∧ v ∈ W
    let UfinW : Finset V := Finset.univ.filter fun u => u ∈ U_fin ∧ u ∈ W
    let NW : Finset V := Finset.univ.filter fun v => v ∈ closedNbhdSet G W
    let NW_notDhi : Finset V := NW.filter fun v => v ∉ D_hi
    -- Bound 1: `|D_hi ∩ W| ≤ 11 * ∑_{v ∈ DhiW} x v`.
    have hDhi_le : (DhiW.card : ℝ) ≤ 11 * ∑ v ∈ DhiW, x v := by
      have h1 : (DhiW.card : ℝ) * ((1 : ℝ) / 11) ≤ ∑ v ∈ DhiW, x v := by
        calc
          (DhiW.card : ℝ) * ((1 : ℝ) / 11) = ∑ _v ∈ DhiW, ((1 : ℝ) / 11) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ DhiW, x v :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.1
      linarith
    -- Bound 2: every `u ∈ UfinW` has `∑_{w ∈ N^-(u)} x w ≥ 5 / 11` with all `w ∈ NW_notDhi`.
    have hUfin_step : ∀ u ∈ UfinW,
        (5 : ℝ) / 11 ≤ ∑ w ∈ NW_notDhi, if G.Adj u w ∧ ord w < ord u then x w else 0 := by
      intro u hu
      obtain ⟨huU, huW⟩ := (Finset.mem_filter.mp hu).2
      have hu_notPre : u ∉ closedNbhdSet G D_pre := fun h => by
        apply huU
        rw [closedNbhdSet_eq] at h ⊢
        exact closedBallSet_mono le_rfl Set.subset_union_left h
      have hcov : 1 ≤ ∑ v : V, if v ∈ closedNbhd G u then x v else 0 := by
        have h := hx_cov u hu_notPre
        convert h
      have hlt11 : ∀ v : V, v ∈ closedNbhd G u → v ∉ D_hi ∧ x v < 1 / 11 := by
        intro v hv
        have hv_not : v ∉ D_hi := by
          intro hvD
          apply huU
          rcases mem_closedNbhd_iff.mp hv with rfl | hvu
          · exact mem_closedNbhdSet_iff.mpr (Or.inl (Or.inr hvD))
          · exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨v, Or.inr hvD, hvu.symm⟩)
        exact ⟨hv_not, lt_of_not_ge hv_not⟩
      let Nplus : Finset V := (G.neighborFinset u).filter fun w => ord u < ord w
      let Nminus : Finset V := (G.neighborFinset u).filter fun w => ord w < ord u
      have hplus_le : ∑ w ∈ Nplus, x w ≤ 5 / 11 := by
        calc
          ∑ w ∈ Nplus, x w ≤ ∑ _w ∈ Nplus, ((1 : ℝ) / 11) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hw).1
            exact (hlt11 w (mem_closedNbhd_iff.mpr (Or.inr huw))).2.le
          _ = (Nplus.card : ℝ) * (1 / 11) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 5 * (1 / 11) := by
            have h5 : (Nplus.card : ℝ) ≤ 5 := by exact_mod_cast hord u
            linarith
          _ = 5 / 11 := by ring
      have hsplit : ∑ v : V, (if v ∈ closedNbhd G u then x v else 0) =
          x u + ∑ w ∈ Nplus, x w + ∑ w ∈ Nminus, x w := by
        have hnb : (Finset.univ.filter fun v : V => v ∈ closedNbhd G u) =
            insert u (Nplus ∪ Nminus) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_union, SimpleGraph.mem_neighborFinset, Nplus, Nminus, mem_closedNbhd_iff]
          constructor
          · rintro (rfl | huv)
            · exact Or.inl rfl
            · right
              rcases lt_or_gt_of_ne (fun h => huv.ne (ord.injective h)) with hlt | hgt
              · exact Or.inl ⟨huv, hlt⟩
              · exact Or.inr ⟨huv, hgt⟩
          · rintro (rfl | ⟨huv, _⟩ | ⟨huv, _⟩)
            · exact Or.inl rfl
            · exact Or.inr huv
            · exact Or.inr huv
        have hu_not_nm : u ∉ Nplus ∪ Nminus := by
          simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
            Nplus, Nminus]
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact G.irrefl h
        have hdisj : Disjoint Nplus Nminus := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [← Finset.sum_filter, hnb, Finset.sum_insert hu_not_nm, Finset.sum_union hdisj]
        ring
      have hminus_eq : ∑ w ∈ Nminus, x w =
          ∑ w ∈ NW_notDhi, if G.Adj u w ∧ ord w < ord u then x w else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
          Nminus, NW_notDhi, NW]
        constructor
        · rintro ⟨huw, hlt⟩
          have hwNW : w ∈ closedNbhdSet G W :=
            mem_closedNbhdSet_iff.mpr (Or.inr ⟨u, huW, huw⟩)
          have hwNotD : w ∉ D_hi := (hlt11 w (mem_closedNbhd_iff.mpr (Or.inr huw))).1
          exact ⟨⟨hwNW, hwNotD⟩, huw, hlt⟩
        · rintro ⟨_, huw, hlt⟩; exact ⟨huw, hlt⟩
      have hxu_le : x u ≤ 1 / 11 := (hlt11 u (mem_closedNbhd_iff.mpr (Or.inl rfl))).2.le
      linarith
    have hUfin_le : (UfinW.card : ℝ) ≤ 11 * ∑ w ∈ NW_notDhi, x w := by
      have h1 : (UfinW.card : ℝ) * ((5 : ℝ) / 11) ≤
          ∑ u ∈ UfinW, ∑ w ∈ NW_notDhi, if G.Adj u w ∧ ord w < ord u then x w else 0 := by
        calc
          (UfinW.card : ℝ) * ((5 : ℝ) / 11) = ∑ _u ∈ UfinW, ((5 : ℝ) / 11) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ UfinW, ∑ w ∈ NW_notDhi, if G.Adj u w ∧ ord w < ord u then x w else 0 :=
            Finset.sum_le_sum fun u hu => hUfin_step u hu
      rw [Finset.sum_comm] at h1
      have h2 : ∑ w ∈ NW_notDhi, ∑ u ∈ UfinW, (if G.Adj u w ∧ ord w < ord u then x w else 0) ≤
          5 * ∑ w ∈ NW_notDhi, x w := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : (UfinW.filter fun u => G.Adj u w ∧ ord w < ord u) ⊆
            (G.neighborFinset w).filter fun u => ord w < ord u := by
          intro u hu
          obtain ⟨_, huw, hlt⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, hlt⟩
        have hcard : ((UfinW.filter fun u => G.Adj u w ∧ ord w < ord u).card : ℝ) ≤ 5 := by
          exact_mod_cast (Finset.card_le_card hsub).trans (hord w)
        exact mul_le_mul_of_nonneg_right hcard (hx_nn w)
      linarith
    -- Combine disjoint `DhiW` and `NW_notDhi` inside `NW`!
    have hdisj : Disjoint DhiW NW_notDhi := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
    have hunion_sub : DhiW ∪ NW_notDhi ⊆ NW := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_closedNbhdSet_iff.mpr (Or.inl (Finset.mem_filter.mp h1).2.2)⟩
      · exact (Finset.mem_filter.mp h2).1
    have hsum_le : (∑ v ∈ DhiW, x v) + (∑ w ∈ NW_notDhi, x w) ≤
        ∑ v : V, (let _ := Classical.propDecidable; if v ∈ closedNbhdSet G W then x v else 0) := by
      rw [← Finset.sum_union hdisj]
      have h1 : ∑ v ∈ DhiW ∪ NW_notDhi, x v ≤ ∑ v ∈ NW, x v :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun v _ _ => hx_nn v)
      have h2 : ∑ v ∈ NW, x v =
          ∑ v : V, (let _ := Classical.propDecidable; if v ∈ closedNbhdSet G W then x v else 0) :=
        (Finset.sum_congr (by ext v; simp [NW]) (fun _ _ => rfl)).trans (Finset.sum_filter _ _)
      linarith
    have hcard_eq : ((D_hi ∪ U_fin) ∩ W).ncard ≤ DhiW.card + UfinW.card := by
      let S : Finset V := Finset.univ.filter fun v => (v ∈ D_hi ∨ v ∈ U_fin) ∧ v ∈ W
      have hcoe : (S : Set V) = (D_hi ∪ U_fin) ∩ W := by ext v; simp [S]; tauto
      rw [← hcoe, Set.ncard_coe_finset]
      have hsub : S ⊆ DhiW ∪ UfinW := by
        intro v hv
        obtain ⟨h1 | h2, hvW⟩ := (Finset.mem_filter.mp hv).2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hvW⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hvW⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_r : (((D_hi ∪ U_fin) ∩ W).ncard : ℝ) ≤ (DhiW.card : ℝ) + (UfinW.card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith

/-! ### 4. Planar Bounded-Degree Two-Hop Contraction Bound -/

/-- **Planar bounded-degree two-hop edge bound**: if `H` is planar on `A ⊕ M` and every `v : M` has
`1 ≤ |N_H(v) ∩ A| ≤ D`, then any simple graph `J` on `A` whose edges each admit a common neighbor
`v : M` in `H` satisfies `J.edgeFinset.card ≤ 3 * D * Fintype.card A`. -/
theorem planar_bounded_deg_two_hop_edge_bound {A M : Type*} [Fintype A] [Finite M]
    {H : SimpleGraph (A ⊕ M)} (hH : HasEulerGenusLe H 0) {D : ℕ}
    (hM_ne : ∀ v : M, ∃ a : A, H.Adj (Sum.inl a) (Sum.inr v))
    (hM_le : ∀ v : M, (let _ := Classical.propDecidable
      (Finset.univ.filter fun a : A => H.Adj (Sum.inl a) (Sum.inr v)).card) ≤ D)
    (J : SimpleGraph A) [DecidableRel J.Adj]
    (hJ : ∀ x y : A, J.Adj x y → ∃ v : M, H.Adj (Sum.inl x) (Sum.inr v) ∧
      H.Adj (Sum.inl y) (Sum.inr v)) :
    J.edgeFinset.card ≤ 3 * D * Fintype.card A := by
  classical
  have := Fintype.ofFinite M
  let Nbr (v : M) := {a : A // H.Adj (Sum.inl a) (Sum.inr v)}
  have : ∀ v : M, Nonempty (Nbr v) := fun v => let ⟨a, ha⟩ := hM_ne v; ⟨⟨a, ha⟩⟩
  let Choice := (v : M) → Nbr v
  have hChoice_pos : 0 < Fintype.card Choice := Fintype.card_pos
  -- For each contraction choice `r : Choice`, contracting `v` into `(r v).1` gives a planar minor.
  let K (r : Choice) : SimpleGraph A :=
    { Adj := fun x y => x ≠ y ∧ ((∃ v : M, (r v).1 = x ∧ H.Adj (Sum.inl y) (Sum.inr v)) ∨
        (∃ v : M, (r v).1 = y ∧ H.Adj (Sum.inl x) (Sum.inr v)))
      symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨by intro x h; exact h.1 rfl⟩ }
  have hK_bound : ∀ r : Choice, (K r).edgeFinset.card ≤ 3 * Fintype.card A := by
    intro r
    let branch (a : A) : Finset (A ⊕ M) :=
      insert (Sum.inl a) ((Finset.univ.filter fun v : M => (r v).1 = a).map
        ⟨Sum.inr, Sum.inr_injective⟩)
    have hminor : IsMinorOf (K r) H := by
      refine isMinorOf_iff.mpr ⟨branch, ?_, ?_, ?_⟩
      · intro a
        have ha_mem : Sum.inl a ∈ branch a := Finset.mem_insert_self _ _
        refine ⟨⟨Sum.inl a, ha_mem⟩, @Connected.mk _ _ (fun x y => ?_) ⟨⟨Sum.inl a, ha_mem⟩⟩⟩
        have hto : ∀ z : (branch a : Set (A ⊕ M)),
            (H.induce (branch a : Set (A ⊕ M))).Reachable z ⟨Sum.inl a, ha_mem⟩ := by
          intro z
          rcases Finset.mem_insert.mp z.2 with hz | hz
          · have hz' : z = ⟨Sum.inl a, ha_mem⟩ := Subtype.ext hz
            exact hz' ▸ Reachable.refl _
          · obtain ⟨v, hv, hzv⟩ := Finset.mem_map.mp hz
            have hrv : (r v).1 = a := (Finset.mem_filter.mp hv).2
            have hadj : H.Adj z.1 (Sum.inl a) := by
              rw [← hzv, ← hrv]; exact (r v).2.symm
            exact Adj.reachable hadj
        exact (hto x).trans (hto y).symm
      · intro a₁ a₂ hne
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_insert.mp hz1 with rfl | h1
        · rcases Finset.mem_insert.mp hz2 with h2 | h2
          · exact hne (Sum.inl.inj h2)
          · obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h2; cases hv
        · obtain ⟨v₁, hv1, rfl⟩ := Finset.mem_map.mp h1
          rcases Finset.mem_insert.mp hz2 with h2 | h2
          · cases h2
          · obtain ⟨v₂, hv2, heq⟩ := Finset.mem_map.mp h2
            have hv12 : v₂ = v₁ := Sum.inr.inj heq
            subst hv12
            exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      · intro x y hxy
        rcases hxy.2 with ⟨v, hrv, hyv⟩ | ⟨v, hrv, hxv⟩
        · exact ⟨Sum.inr v, Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩, rfl⟩),
            Sum.inl y, Finset.mem_insert_self _ _, hyv.symm⟩
        · exact ⟨Sum.inl x, Finset.mem_insert_self _ _,
            Sum.inr v, Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩, rfl⟩), hxv⟩
    exact hasEulerGenusLe_edge_bound_le (hH.of_minor hminor)
  -- For each edge `e ∈ J.edgeFinset`, at least `Fintype.card Choice / D` choices `r` realize `e`.
  have hedge_hit : ∀ e ∈ J.edgeFinset,
      Fintype.card Choice ≤
        D * (Finset.univ.filter fun r : Choice => e ∈ (K r).edgeFinset).card := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : J.Adj x y := (J.mem_edgeFinset).mp he
      obtain ⟨v₀, hxv, hyv⟩ := hJ x y hxy
      let x₀ : Nbr v₀ := ⟨x, hxv⟩
      have hcard_eq : Fintype.card Choice =
          Fintype.card (Nbr v₀) * (Finset.univ.filter fun r : Choice => r v₀ = x₀).card := by
        let eEquiv : Nbr v₀ × {r : Choice // r v₀ = x₀} ≃ Choice :=
          { toFun := fun p => Function.update p.2.1 v₀ p.1
            invFun := fun r => (r v₀, ⟨Function.update r v₀ x₀, by simp⟩)
            left_inv := fun ⟨a, ⟨r, hr⟩⟩ => by
              refine Prod.ext (by simp) (Subtype.ext ?_)
              funext v
              by_cases hv : v = v₀
              · subst hv; simp [hr]
              · simp [hv]
            right_inv := fun r => by
              funext v
              by_cases hv : v = v₀
              · subst hv; simp
              · simp [hv] }
        rw [← Fintype.card_congr eEquiv, Fintype.card_prod, Fintype.card_subtype,
          Fintype.card_subtype]
      have hNbr_le : Fintype.card (Nbr v₀) ≤ D := by
        have h1 := hM_le v₀
        rw [Fintype.card_subtype]
        convert h1
      have hsub : (Finset.univ.filter fun r : Choice => r v₀ = x₀) ⊆
          Finset.univ.filter fun r : Choice => s(x, y) ∈ (K r).edgeFinset := by
        intro r hr
        have hrv : (r v₀).1 = x := congrArg Subtype.val (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (K r).mem_edgeFinset.mpr ?_⟩
        exact ⟨hxy.ne, Or.inl ⟨v₀, hrv, hyv⟩⟩
      calc
        Fintype.card Choice
            = Fintype.card (Nbr v₀) * (Finset.univ.filter fun r : Choice => r v₀ = x₀).card :=
          hcard_eq
        _ ≤ D * (Finset.univ.filter fun r : Choice => r v₀ = x₀).card :=
          Nat.mul_le_mul_right _ hNbr_le
        _ ≤ D * (Finset.univ.filter fun r : Choice => s(x, y) ∈ (K r).edgeFinset).card :=
          Nat.mul_le_mul_left D (Finset.card_le_card hsub)
  have hdouble : J.edgeFinset.card * Fintype.card Choice ≤
      D * (Fintype.card Choice * (3 * Fintype.card A)) := by
    calc
      J.edgeFinset.card * Fintype.card Choice
          = ∑ _e ∈ J.edgeFinset, Fintype.card Choice := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ J.edgeFinset,
            D * (Finset.univ.filter fun r : Choice => e ∈ (K r).edgeFinset).card :=
        Finset.sum_le_sum fun e he => hedge_hit e he
      _ = D * ∑ e ∈ J.edgeFinset,
            ∑ r : Choice, (if e ∈ (K r).edgeFinset then 1 else 0) := by
        rw [← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      _ = D * ∑ r : Choice, ∑ e ∈ J.edgeFinset, (if e ∈ (K r).edgeFinset then 1 else 0) := by
        congr 1; exact Finset.sum_comm
      _ ≤ D * ∑ r : Choice, (K r).edgeFinset.card := by
        refine Nat.mul_le_mul_left D (Finset.sum_le_sum fun r _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_le_card fun e he => (Finset.mem_filter.mp he).2
      _ ≤ D * ∑ _r : Choice, (3 * Fintype.card A) :=
        Nat.mul_le_mul_left D (Finset.sum_le_sum fun r _ => hK_bound r)
      _ = D * (Fintype.card Choice * (3 * Fintype.card A)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmul : J.edgeFinset.card * Fintype.card Choice ≤
      (3 * D * Fintype.card A) * Fintype.card Choice := by
    nlinarith
  exact Nat.le_of_mul_le_mul_right hmul hChoice_pos

end

end Papers.arxiv_2507_04960
