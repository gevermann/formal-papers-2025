module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmiloud Chil, "About the relatively
   uniform completion of a principal ideal", arXiv:2507.01507, https://arxiv.org/abs/2507.01507.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_01507/README.md.
-/

public import Papers.arxiv_2507_01507.PiecewiseLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform and Principal-Ideal Approximation in `PiecewiseLinearUnit`

This module establishes uniform and `u`-uniform approximation properties for the piecewise linear
Riesz space `PiecewiseLinearUnit` and its principal ideal `VectorLattice.principalOrderIdeal idUnit`
(`E_u`, where `u(t) = t`):

1. **Supremum-norm approximation**: `exists_piecewiseLinear_uniform_approx` via uniform-grid
   piecewise linear hat-function interpolation.
2. **Characterization of `E_u` inside `PiecewiseLinearUnit`**:
   - `sub_apply_zero_mem_principalOrderIdeal_idUnit`: subtracting `p(0)` places every
     `p : PiecewiseLinearUnit` inside `VectorLattice.principalOrderIdeal idUnit`.
   - `apply_zero_eq_zero_of_mem_principalOrderIdeal_idUnit` and
     `abs_apply_le_mul_of_mem_principalOrderIdeal_idUnit`: vanishing at `0` and linear growth
     near `0` for elements of `VectorLattice.principalOrderIdeal idUnit`.
3. **Uniform density vs. `u`-uniform failure**:
   - `exists_piecewiseLinear_idUnit_uniform_approx`: `E_u` is uniformly dense in `(C[0, 1])_u`.
   - `exists_piecewiseLinear_idUnit_approx`: `u`-uniform approximation (`|q(t) - f(t)| ≤ ε * t`)
     whenever `f(0) = 0` and `f(t)/t` admits a right-hand limit at `0`.
   - `exists_principalOrderIdeal_idContUnit_not_idUnit_approx`: `t ↦ t sin(1/t)` lies in
     `(C[0, 1])_u` yet cannot be `u`-uniformly approximated by elements of `PiecewiseLinearUnit`.

## Main declarations

- `exists_piecewiseLinear_uniform_approx`, `subApplyZero`
- `sub_apply_zero_mem_principalOrderIdeal_idUnit`, `exists_abs_sub_apply_zero_le_mul`
- `exists_piecewiseLinear_idUnit_uniform_approx`, `exists_piecewiseLinear_idUnit_approx`
- `exists_principalOrderIdeal_idContUnit_not_idUnit_approx`

## Source correspondence

Corresponds to the uniform-density and `u`-uniform counterexample proofs in Section 1 of
Elmiloud Chil, *About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`).
-/

namespace Papers.arxiv_2507_01507

open scoped Topology

public section

/-! ### Uniform Piecewise Linear Interpolation -/

section UniformInterp

private noncomputable def gridPoint (n : ℕ) (k : Fin (n + 1)) : UnitInterval :=
  ⟨(k : ℝ) / n, by
    refine ⟨by positivity, ?_⟩
    by_cases hn : n = 0
    · subst hn; simp
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)⟩

private noncomputable def hatBasis (n : ℕ) (k : Fin (n + 1)) : C(UnitInterval, ℝ) :=
  (0 : C(UnitInterval, ℝ)) ⊔
    ((1 : C(UnitInterval, ℝ)) - |(n : ℝ) • idContUnit - (k : ℝ) • (1 : C(UnitInterval, ℝ))|)

private lemma hatBasis_mem (n : ℕ) (k : Fin (n + 1)) :
    hatBasis n k ∈ piecewiseLinearSubmodule := by
  refine sup_mem_piecewiseLinearSubmodule piecewiseLinearSubmodule.zero_mem
    (piecewiseLinearSubmodule.sub_mem one_mem_piecewiseLinearSubmodule
      (abs_mem_piecewiseLinearSubmodule ?_))
  exact piecewiseLinearSubmodule.sub_mem
    (piecewiseLinearSubmodule.smul_mem (n : ℝ) idContUnit_mem_piecewiseLinearSubmodule)
    (piecewiseLinearSubmodule.smul_mem (k : ℝ) one_mem_piecewiseLinearSubmodule)

private lemma hatBasis_apply (n : ℕ) (k : Fin (n + 1)) (t : UnitInterval) :
    hatBasis n k t = max 0 (1 - |(n : ℝ) * t.1 - (k : ℝ)|) := by
  simp [hatBasis]

private noncomputable def uniformInterp (n : ℕ) (f : C(UnitInterval, ℝ)) :
    C(UnitInterval, ℝ) :=
  ∑ k : Fin (n + 1), f (gridPoint n k) • hatBasis n k

private lemma uniformInterp_mem (n : ℕ) (f : C(UnitInterval, ℝ)) :
    uniformInterp n f ∈ piecewiseLinearSubmodule :=
  Submodule.sum_mem _ fun k _ ↦ piecewiseLinearSubmodule.smul_mem _ (hatBasis_mem n k)

private lemma uniformInterp_apply_zero {n : ℕ} (_hn : 0 < n) (f : C(UnitInterval, ℝ)) :
    uniformInterp n f unitZero = f unitZero := by
  simp only [uniformInterp, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    hatBasis_apply, coe_unitZero, mul_zero, zero_sub, abs_neg, Nat.abs_cast]
  have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  rw [Finset.sum_eq_single 0]
  · have hgp : gridPoint n 0 = unitZero := Subtype.ext (by simp [gridPoint])
    simp [hgp]
  · intro k _ hk
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.pos_iff_ne_zero.mpr hk)
    simp [max_eq_left (by linarith : 1 - (k : ℝ) ≤ 0)]
  · intro habs; exact absurd h0 habs

private lemma uniformInterp_on_subinterval {n : ℕ} (hn : 0 < n) (f : C(UnitInterval, ℝ))
    (j : Fin n) (t : UnitInterval) (hlo : (j : ℝ) / n ≤ t.1)
    (hhi : t.1 ≤ ((j + 1 : ℕ) : ℝ) / n) :
    uniformInterp n f t =
      (1 - ((n : ℝ) * t.1 - j)) * f (gridPoint n j.castSucc) +
        ((n : ℝ) * t.1 - j) * f (gridPoint n j.succ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnt_lo : (j : ℝ) ≤ (n : ℝ) * t.1 := by
    rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp hlo
  have hnt_hi : (n : ℝ) * t.1 ≤ (j : ℝ) + 1 := by
    rw [mul_comm]
    simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hn_pos).mp hhi
  simp only [uniformInterp, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    hatBasis_apply]
  have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [Finset.sum_eq_add j.castSucc j.succ hne]
  · have h1 : max 0 (1 - |(n : ℝ) * t.1 - (j.castSucc : ℝ)|) = 1 - ((n : ℝ) * t.1 - j) := by
      simp only [Fin.val_castSucc]
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have h2 : max 0 (1 - |(n : ℝ) * t.1 - (j.succ : ℝ)|) = (n : ℝ) * t.1 - j := by
      have hsucc : (j.succ : ℝ) = (j : ℝ) + 1 := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [hsucc, abs_of_nonpos (sub_nonpos.mpr hnt_hi)]
      have hsimp : 1 - -((n : ℝ) * t.1 - ((j : ℝ) + 1)) = (n : ℝ) * t.1 - (j : ℝ) := by ring
      rw [hsimp]
      exact max_eq_right (sub_nonneg.mpr hnt_lo)
    rw [h1, h2]
    ring
  · intro k _ ⟨hk1, hk2⟩
    have hkne1 : k.1 ≠ j.1 := fun h ↦ hk1 (Fin.ext h)
    have hkne2 : k.1 ≠ j.1 + 1 := fun h ↦ hk2 (Fin.ext h)
    have hge1 : 1 ≤ |(n : ℝ) * t.1 - (k : ℝ)| := by
      by_cases hlt : k.1 < j.1
      · have hk_le : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hgt : j.1 + 2 ≤ k.1 := by omega
        have hk_ge : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]; linarith
    simp [max_eq_left (by linarith : 1 - |(n : ℝ) * t.1 - (k : ℝ)| ≤ 0)]
  · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma exists_subinterval_index {n : ℕ} (hn : 0 < n) (t : UnitInterval) :
    ∃ j : Fin n, (j : ℝ) / n ≤ t.1 ∧ t.1 ≤ ((j + 1 : ℕ) : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℕ := min (n - 1) ⌊(n : ℝ) * t.1⌋₊
  have hm_lt : m < n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)
  refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hn_pos, mul_comm]
    have hm_le : m ≤ ⌊(n : ℝ) * t.1⌋₊ := min_le_right _ _
    exact (Nat.cast_le.mpr hm_le).trans
      (Nat.floor_le (mul_nonneg hn_pos.le t.2.1))
  · rw [le_div_iff₀ hn_pos, mul_comm]
    by_cases hcap : ⌊(n : ℝ) * t.1⌋₊ ≤ n - 1
    · have hm_eq : m = ⌊(n : ℝ) * t.1⌋₊ := min_eq_right hcap
      simp only [Nat.cast_add, Nat.cast_one]
      have hcast : (m : ℝ) = (⌊(n : ℝ) * t.1⌋₊ : ℝ) := by exact_mod_cast hm_eq
      rw [hcast]
      exact (Nat.lt_floor_add_one _).le
    · have hm_eq : m = n - 1 := min_eq_left (by omega)
      have hm1 : (((⟨m, hm_lt⟩ : Fin n) + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : m + 1 = n)
      rw [hm1]
      nlinarith [t.2.2]

end UniformInterp

/-- Uniform approximation of any continuous function on `[0, 1]` by elements of
`PiecewiseLinearUnit`. -/
theorem exists_piecewiseLinear_uniform_approx (f : C(UnitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PiecewiseLinearUnit, ∀ t : UnitInterval, |p.1 t - f t| ≤ ε := by
  have hunif : UniformContinuousOn (fun x : ℝ ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x))
      (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (f.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact Nat.cast_pos.mp this
  have hN_inv : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    linarith
  refine ⟨⟨uniformInterp N f, uniformInterp_mem N f⟩, fun t ↦ ?_⟩
  obtain ⟨j, hlo, hhi⟩ := exists_subinterval_index hN_pos t
  rw [uniformInterp_on_subinterval hN_pos f j t hlo hhi]
  have hn_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set α : ℝ := (N : ℝ) * t.1 - j
  have hα0 : 0 ≤ α := sub_nonneg.mpr (by rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp hlo)
  have hα1 : α ≤ 1 := by
    have hhi' : (N : ℝ) * t.1 ≤ (j : ℝ) + 1 := by
      rw [mul_comm]
      simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hn_pos).mp hhi
    linarith
  have hd0 : dist (gridPoint N j.castSucc).1 t.1 < δ := by
    have hgp0 : (gridPoint N j.castSucc).1 = (j : ℝ) / N := rfl
    rw [Real.dist_eq, hgp0, abs_of_nonpos (sub_nonpos.mpr hlo)]
    have hstep : t.1 - (j : ℝ) / N ≤ 1 / N := by
      have : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by
        push_cast; ring
      linarith
    linarith
  have hd1 : dist (gridPoint N j.succ).1 t.1 < δ := by
    have hgp1 : (gridPoint N j.succ).1 = ((j + 1 : ℕ) : ℝ) / N := rfl
    rw [Real.dist_eq, hgp1, abs_of_nonneg (sub_nonneg.mpr hhi)]
    have hstep : ((j + 1 : ℕ) : ℝ) / N - t.1 ≤ 1 / N := by
      have : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by
        push_cast; ring
      linarith
    linarith
  have he0 : |f (gridPoint N j.castSucc) - f t| < ε := by
    have h := hmod (gridPoint N j.castSucc).1 (gridPoint N j.castSucc).2 t.1 t.2 hd0
    simpa [Set.projIcc_val, Real.dist_eq] using h
  have he1 : |f (gridPoint N j.succ) - f t| < ε := by
    have h := hmod (gridPoint N j.succ).1 (gridPoint N j.succ).2 t.1 t.2 hd1
    simpa [Set.projIcc_val, Real.dist_eq] using h
  have hid : (1 - α) * f (gridPoint N j.castSucc) + α * f (gridPoint N j.succ) - f t =
      (1 - α) * (f (gridPoint N j.castSucc) - f t) + α * (f (gridPoint N j.succ) - f t) := by
    ring
  rw [hid]
  calc |(1 - α) * (f (gridPoint N j.castSucc) - f t) + α * (f (gridPoint N j.succ) - f t)|
      ≤ |(1 - α) * (f (gridPoint N j.castSucc) - f t)| +
          |α * (f (gridPoint N j.succ) - f t)| := abs_add_le _ _
    _ = (1 - α) * |f (gridPoint N j.castSucc) - f t| +
          α * |f (gridPoint N j.succ) - f t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
    _ ≤ (1 - α) * ε + α * ε := add_le_add
        (mul_le_mul_of_nonneg_left he0.le (by linarith))
        (mul_le_mul_of_nonneg_left he1.le hα0)
    _ = ε := by ring

/-! ### Principal Ideal `E_u` and Approximation on `[0, 1]` -/

/-- Subtracting the value at `0` from `p : PiecewiseLinearUnit`. -/
def subApplyZero (p : PiecewiseLinearUnit) : PiecewiseLinearUnit :=
  ⟨p.1 - (p.1 unitZero) • (1 : C(UnitInterval, ℝ)),
    piecewiseLinearSubmodule.sub_mem p.2
      (piecewiseLinearSubmodule.smul_mem _ one_mem_piecewiseLinearSubmodule)⟩

lemma subApplyZero_def (p : PiecewiseLinearUnit) :
    subApplyZero p = p - (p.1 unitZero) • (1 : PiecewiseLinearUnit) :=
  PiecewiseLinearUnit.ext rfl

@[simp, grind =]
lemma subApplyZero_apply (p : PiecewiseLinearUnit) (t : UnitInterval) :
    (subApplyZero p).1 t = p.1 t - p.1 unitZero := by
  simp [subApplyZero]

lemma subApplyZero_apply_zero (p : PiecewiseLinearUnit) :
    (subApplyZero p).1 unitZero = 0 := by
  simp [subApplyZero]

/-- Every element `q ∈ VectorLattice.principalOrderIdeal idUnit` vanishes at `0`. -/
theorem apply_zero_eq_zero_of_mem_principalOrderIdeal_idUnit {q : PiecewiseLinearUnit}
    (hq : q ∈ VectorLattice.principalOrderIdeal idUnit) : q.1 unitZero = 0 := by
  obtain ⟨M, _, hM⟩ := VectorLattice.mem_principalOrderIdeal_iff.mp hq
  have h0 : |q.1 unitZero| ≤ M * |idUnit.1 unitZero| := hM unitZero
  simpa using h0

/-- Every element `q ∈ VectorLattice.principalOrderIdeal idUnit` satisfies `|q(t)| ≤ M * t` for
some `M ≥ 0`. -/
theorem abs_apply_le_mul_of_mem_principalOrderIdeal_idUnit {q : PiecewiseLinearUnit}
    (hq : q ∈ VectorLattice.principalOrderIdeal idUnit) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : UnitInterval, |q.1 t| ≤ M * t.1 := by
  obtain ⟨M, hM, hle⟩ := VectorLattice.mem_principalOrderIdeal_iff.mp hq
  refine ⟨M, hM, fun t ↦ ?_⟩
  have ht : |q.1 t| ≤ M * |idUnit.1 t| := hle t
  simpa [abs_of_nonneg t.2.1] using ht

/-- For every `p : PiecewiseLinearUnit`, the shifted function `q(t) = p(t) - p(0)` lies in the
principal ideal generated by `idUnit` (`u(t) = t`). -/
theorem sub_apply_zero_mem_principalOrderIdeal_idUnit (p : PiecewiseLinearUnit) :
    subApplyZero p ∈ VectorLattice.principalOrderIdeal idUnit := by
  let q : PiecewiseLinearUnit := subApplyZero p
  obtain ⟨n, hn, t, ht_mono, ht0, _, hpieces⟩ := q.2
  have ht1_pos : 0 < t (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) := by
    rw [← ht0]
    exact ht_mono (Fin.pos_iff_ne_zero.mpr (by simp))
  obtain ⟨a₀, b₀, hab₀⟩ := hpieces ⟨0, hn⟩
  have hb₀ : b₀ = 0 := by
    have h0 := hab₀ unitZero (by simp [ht0]) (by simp [ht1_pos.le])
    have hq0 : q.1 unitZero = 0 := subApplyZero_apply_zero p
    simp only [coe_unitZero, mul_zero, zero_add] at h0
    linarith
  obtain ⟨tmax, _, htmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨unitZero, Set.mem_univ _⟩ (|q.1|).continuous.continuousOn
  set B : ℝ := |q.1| tmax
  have hB : 0 ≤ B := abs_nonneg _
  set t₁ : ℝ := t (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1))
  set M : ℝ := max |a₀| (B / t₁)
  refine ⟨M, le_max_of_le_left (abs_nonneg a₀), fun s ↦ ?_⟩
  change |q.1 s| ≤ M * |idUnit.1 s|
  rw [idUnit_apply, abs_of_nonneg s.2.1]
  by_cases hs : s.1 ≤ t₁
  · have hqs : q.1 s = a₀ * s.1 := by
      have h := hab₀ s (by simp [ht0, s.2.1]) hs
      simpa [hb₀] using h
    rw [hqs, abs_mul, abs_of_nonneg s.2.1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) s.2.1
  · push Not at hs
    have hqs : |q.1 s| ≤ B := htmax (Set.mem_univ s)
    have hBt : B ≤ (B / t₁) * s.1 := by
      calc B = (B / t₁) * t₁ := (div_mul_cancel₀ B ht1_pos.ne').symm
        _ ≤ (B / t₁) * s.1 := mul_le_mul_of_nonneg_left hs.le (div_nonneg hB ht1_pos.le)
    exact hqs.trans (hBt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) s.2.1))

/-- Explicit linear bound `|p(t) - p(0)| ≤ M * t` for any `p : PiecewiseLinearUnit`. -/
theorem exists_abs_sub_apply_zero_le_mul (p : PiecewiseLinearUnit) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : UnitInterval, |p.1 t - p.1 unitZero| ≤ M * t.1 := by
  obtain ⟨M, hM, hle⟩ := abs_apply_le_mul_of_mem_principalOrderIdeal_idUnit
    (sub_apply_zero_mem_principalOrderIdeal_idUnit p)
  refine ⟨M, hM, fun t ↦ ?_⟩
  simpa [subApplyZero_apply] using hle t

/-- Uniform density of `principalOrderIdeal idUnit` inside `principalOrderIdeal idContUnit` with
respect to the supremum norm on `[0, 1]`. -/
theorem exists_piecewiseLinear_idUnit_uniform_approx {f : C(UnitInterval, ℝ)}
    (hf : f ∈ VectorLattice.principalOrderIdeal idContUnit) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : PiecewiseLinearUnit,
      q ∈ VectorLattice.principalOrderIdeal idUnit ∧ ∀ t : UnitInterval, |q.1 t - f t| ≤ ε := by
  obtain ⟨M, _, hM⟩ := VectorLattice.mem_principalOrderIdeal_iff.mp hf
  have hf0 : f unitZero = 0 := by
    have h0 := hM unitZero
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.abs_apply, ContinuousMap.smul_apply,
      idContUnit_apply, coe_unitZero, smul_eq_mul, abs_zero, mul_zero, abs_nonpos_iff] at h0
    exact h0
  obtain ⟨p, hp⟩ := exists_piecewiseLinear_uniform_approx f (half_pos hε)
  refine ⟨subApplyZero p, sub_apply_zero_mem_principalOrderIdeal_idUnit p, fun t ↦ ?_⟩
  have hp0 : |p.1 unitZero| ≤ ε / 2 := by
    simpa [hf0] using hp unitZero
  have hid : (subApplyZero p).1 t - f t = (p.1 t - f t) - p.1 unitZero := by
    simp only [subApplyZero_apply]
    ring
  rw [hid]
  calc |(p.1 t - f t) - p.1 unitZero|
      ≤ |p.1 t - f t| + |p.1 unitZero| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hp t) hp0
    _ = ε := add_halves ε

/-- `u`-uniform approximation (`|q(t) - f(t)| ≤ ε * t`) by elements of `principalOrderIdeal idUnit`
whenever `f(0) = 0` and `f(t)/t` admits a right-hand limit at `0`. -/
theorem exists_piecewiseLinear_idUnit_approx {f : C(UnitInterval, ℝ)}
    (hf0 : f unitZero = 0) {L : ℝ}
    (hlim : Filter.Tendsto (fun t : UnitInterval ↦ f t / t.1) (𝓝[≠] unitZero) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : PiecewiseLinearUnit,
      q ∈ VectorLattice.principalOrderIdeal idUnit ∧
        ∀ t : UnitInterval, |q.1 t - f t| ≤ ε * t.1 := by
  classical
  let gFun : UnitInterval → ℝ := fun t ↦ if t = unitZero then L else f t / t.1
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = unitZero
    · subst ht
      rw [ContinuousAt, Filter.tendsto_iff_eventually]
      intro p hp
      have hp' : ∀ᶠ y : ℝ in 𝓝 L, p y := by simpa [gFun] using hp
      have hev := Filter.tendsto_iff_eventually.mp hlim hp'
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with s hs
      by_cases hs0 : s = unitZero
      · subst hs0
        simpa [gFun] using mem_of_mem_nhds hp
      · simpa [gFun, hs0] using hs hs0
    · have hne_open : {s : UnitInterval | s ≠ unitZero} ∈ 𝓝 t :=
        isOpen_ne.mem_nhds ht
      have ht_val : t.1 ≠ 0 := fun h0 ↦ ht (Subtype.ext h0)
      have hcont_div : ContinuousAt (fun s : UnitInterval ↦ f s / s.1) t :=
        f.continuous.continuousAt.div continuous_subtype_val.continuousAt ht_val
      refine hcont_div.congr_of_eventuallyEq ?_
      filter_upwards [hne_open] with s hs
      simp [gFun, hs]
  let g : C(UnitInterval, ℝ) := ⟨gFun, hg_cont⟩
  have hfg : ∀ t : UnitInterval, f t = t.1 * g t := by
    intro t
    by_cases ht : t = unitZero
    · subst ht; simp [hf0]
    · have ht0 : t.1 ≠ 0 := fun h0 ↦ ht (Subtype.ext h0)
      simp [g, gFun, ht, mul_div_cancel₀ _ ht0]
  have hunif : UniformContinuousOn (fun x : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one x))
      (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (g.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  have hN_inv : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    linarith
  let q : PiecewiseLinearUnit := ⟨uniformInterp N f, uniformInterp_mem N f⟩
  have hq0 : q.1 unitZero = 0 := (uniformInterp_apply_zero hN_pos f).trans hf0
  have hq_mem : q ∈ VectorLattice.principalOrderIdeal idUnit := by
    have hsub_eq : subApplyZero q = q := by
      ext t; simp [subApplyZero_apply, hq0]
    rw [← hsub_eq]
    exact sub_apply_zero_mem_principalOrderIdeal_idUnit q
  refine ⟨q, hq_mem, fun t ↦ ?_⟩
  obtain ⟨j, hlo, hhi⟩ := exists_subinterval_index hN_pos t
  have hq_val : q.1 t =
      (1 - ((N : ℝ) * t.1 - j)) * f (gridPoint N j.castSucc) +
        ((N : ℝ) * t.1 - j) * f (gridPoint N j.succ) :=
    uniformInterp_on_subinterval hN_pos f j t hlo hhi
  rw [hq_val]
  have hn_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set α : ℝ := (N : ℝ) * t.1 - j
  have hα0 : 0 ≤ α := sub_nonneg.mpr (by rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp hlo)
  have hα1 : α ≤ 1 := by
    have hhi' : (N : ℝ) * t.1 ≤ (j : ℝ) + 1 := by
      rw [mul_comm]
      simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hn_pos).mp hhi
    linarith
  have hd0 : dist (gridPoint N j.castSucc).1 t.1 < δ := by
    have hgp0 : (gridPoint N j.castSucc).1 = (j : ℝ) / N := rfl
    rw [Real.dist_eq, hgp0, abs_of_nonpos (sub_nonpos.mpr hlo)]
    have hstep : t.1 - (j : ℝ) / N ≤ 1 / N := by
      have : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by push_cast; ring
      linarith
    linarith
  have hd1 : dist (gridPoint N j.succ).1 t.1 < δ := by
    have hgp1 : (gridPoint N j.succ).1 = ((j + 1 : ℕ) : ℝ) / N := rfl
    rw [Real.dist_eq, hgp1, abs_of_nonneg (sub_nonneg.mpr hhi)]
    have hstep : ((j + 1 : ℕ) : ℝ) / N - t.1 ≤ 1 / N := by
      have : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by push_cast; ring
      linarith
    linarith
  have hg0 : |g (gridPoint N j.castSucc) - g t| ≤ ε / 2 := by
    have h := hmod (gridPoint N j.castSucc).1 (gridPoint N j.castSucc).2 t.1 t.2 hd0
    simpa [Set.projIcc_val, Real.dist_eq] using h.le
  have hg1 : |g (gridPoint N j.succ) - g t| ≤ ε / 2 := by
    have h := hmod (gridPoint N j.succ).1 (gridPoint N j.succ).2 t.1 t.2 hd1
    simpa [Set.projIcc_val, Real.dist_eq] using h.le
  have hcombo :
      (1 - α) * (gridPoint N j.castSucc).1 + α * (gridPoint N j.succ).1 = t.1 := by
    simp only [gridPoint, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    dsimp [α]
    field_simp
    ring
  have hid : (1 - α) * f (gridPoint N j.castSucc) + α * f (gridPoint N j.succ) - f t =
      (1 - α) * (gridPoint N j.castSucc).1 * (g (gridPoint N j.castSucc) - g t) +
        α * (gridPoint N j.succ).1 * (g (gridPoint N j.succ) - g t) := by
    rw [hfg (gridPoint N j.castSucc), hfg (gridPoint N j.succ), hfg t]
    calc (1 - α) * ((gridPoint N j.castSucc).1 * g (gridPoint N j.castSucc)) +
            α * ((gridPoint N j.succ).1 * g (gridPoint N j.succ)) - t.1 * g t
        = (1 - α) * (gridPoint N j.castSucc).1 * (g (gridPoint N j.castSucc) - g t) +
            α * (gridPoint N j.succ).1 * (g (gridPoint N j.succ) - g t) +
            ((1 - α) * (gridPoint N j.castSucc).1 +
              α * (gridPoint N j.succ).1 - t.1) * g t := by
          ring
      _ = (1 - α) * (gridPoint N j.castSucc).1 * (g (gridPoint N j.castSucc) - g t) +
            α * (gridPoint N j.succ).1 * (g (gridPoint N j.succ) - g t) := by
          rw [hcombo, sub_self, zero_mul, add_zero]
  rw [hid]
  by_cases hj0 : j.1 = 0
  · have hgp0 : (gridPoint N j.castSucc).1 = 0 := by
      simp [gridPoint, hj0]
    have hgp1 : (gridPoint N j.succ).1 = 1 / (N : ℝ) := by
      simp [gridPoint, hj0]
    have hαt : α * (1 / (N : ℝ)) = t.1 := by
      dsimp [α]; simp [hj0]; field_simp
    rw [hgp0, hgp1]
    simp only [mul_zero, zero_mul, zero_add]
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (by positivity)]
    calc α * (1 / (N : ℝ)) * |g (gridPoint N j.succ) - g t|
        = t.1 * |g (gridPoint N j.succ) - g t| := by rw [hαt]
      _ ≤ t.1 * (ε / 2) := mul_le_mul_of_nonneg_left hg1 t.2.1
      _ ≤ ε * t.1 := by nlinarith [t.2.1]
  · have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
    have hx0_le : (gridPoint N j.castSucc).1 ≤ t.1 := by
      simpa [gridPoint] using hlo
    have hx1_le : (gridPoint N j.succ).1 ≤ 2 * t.1 := by
      have h1N : (1 : ℝ) / N ≤ t.1 := by
        calc (1 : ℝ) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hj_ge1 hn_pos.le
          _ ≤ t.1 := hlo
      have hsum : (gridPoint N j.succ).1 = (j : ℝ) / N + 1 / N := by
        simp [gridPoint, Nat.cast_add, Nat.cast_one]; ring
      linarith
    calc |(1 - α) * (gridPoint N j.castSucc).1 * (g (gridPoint N j.castSucc) - g t) +
            α * (gridPoint N j.succ).1 * (g (gridPoint N j.succ) - g t)|
        ≤ |(1 - α) * (gridPoint N j.castSucc).1 * (g (gridPoint N j.castSucc) - g t)| +
            |α * (gridPoint N j.succ).1 * (g (gridPoint N j.succ) - g t)| := abs_add_le _ _
      _ = (1 - α) * (gridPoint N j.castSucc).1 * |g (gridPoint N j.castSucc) - g t| +
            α * (gridPoint N j.succ).1 * |g (gridPoint N j.succ) - g t| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith),
            abs_of_nonneg (gridPoint N j.castSucc).2.1, abs_of_nonneg hα0,
            abs_of_nonneg (gridPoint N j.succ).2.1]
      _ ≤ (1 - α) * t.1 * (ε / 2) + α * (2 * t.1) * (ε / 2) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hx0_le (by linarith)) hg0
              (abs_nonneg _) (mul_nonneg (by linarith) t.2.1)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hx1_le hα0) hg1
              (abs_nonneg _) (mul_nonneg hα0 (by linarith [t.2.1]))
      _ = ((1 + α) / 2) * (ε * t.1) := by ring
      _ ≤ 1 * (ε * t.1) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε.le t.2.1)
      _ = ε * t.1 := one_mul _

/-- Separation witness showing that `principalOrderIdeal idUnit` is NOT `u`-uniformly dense in
`principalOrderIdeal idContUnit`: the oscillating function `t ↦ t sin(1/t)` belongs to
`principalOrderIdeal idContUnit`, yet no `q : PiecewiseLinearUnit` satisfies
`|q(t) - f(t)| ≤ (1/2) * t` on `[0, 1]`. -/
theorem exists_principalOrderIdeal_idContUnit_not_idUnit_approx :
    ∃ f : C(UnitInterval, ℝ),
      f ∈ VectorLattice.principalOrderIdeal idContUnit ∧
      ∀ q : PiecewiseLinearUnit, ¬ ∀ t : UnitInterval, |q.1 t - f t| ≤ (1 / 2) * t.1 := by
  classical
  let fFun : UnitInterval → ℝ := fun t ↦ if t.1 = 0 then 0 else t.1 * Real.sin (1 / t.1)
  have hf_cont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t.1 = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ht, sub_zero] at hs
      rw [Real.dist_eq]
      have hf_t : fFun t = 0 := ite_eq_left_iff.mpr fun hne ↦ absurd ht hne
      rw [hf_t, sub_zero]
      by_cases hs0 : s.1 = 0
      · simp [fFun, hs0, hε]
      · simp only [fFun, hs0, ↓reduceIte, abs_mul]
        calc |s.1| * |Real.sin (1 / s.1)|
            ≤ |s.1| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |s.1| := mul_one _
          _ < ε := hs
    · have hopen : {s : UnitInterval | s.1 ≠ 0} ∈ 𝓝 t :=
        (isOpen_ne.preimage continuous_subtype_val).mem_nhds ht
      have hcont_prod : ContinuousAt (fun s : UnitInterval ↦ s.1 * Real.sin (1 / s.1)) t :=
        continuous_subtype_val.continuousAt.mul
          (Real.continuous_sin.continuousAt.comp
            (continuousAt_const.div continuous_subtype_val.continuousAt ht))
      refine hcont_prod.congr_of_eventuallyEq ?_
      filter_upwards [hopen] with s hs
      dsimp [fFun]
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hs]
  let f : C(UnitInterval, ℝ) := ⟨fFun, hf_cont⟩
  have hf_mem : f ∈ VectorLattice.principalOrderIdeal idContUnit := by
    refine ⟨1, zero_le_one, fun t ↦ ?_⟩
    change |fFun t| ≤ 1 * |idContUnit t|
    rw [idContUnit_apply, abs_of_nonneg t.2.1, one_mul]
    dsimp [fFun]
    split_ifs with ht
    · simp [ht]
    · rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right t.2.1 (Real.abs_sin_le_one _)
  refine ⟨f, hf_mem, fun q happrox ↦ ?_⟩
  obtain ⟨n, hn, t, ht_mono, ht0, _, hpieces⟩ := q.2
  have ht1_pos : 0 < t (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) := by
    rw [← ht0]
    exact ht_mono (Fin.pos_iff_ne_zero.mpr (by simp))
  obtain ⟨a₀, b₀, hab₀⟩ := hpieces ⟨0, hn⟩
  have hb₀ : b₀ = 0 := by
    have h0 := happrox unitZero
    have hq0 := hab₀ unitZero (by simp [ht0]) (by simp [ht1_pos.le])
    have hf0 : f unitZero = 0 := by simp [f, fFun]
    rw [hf0] at h0
    simp only [coe_unitZero, mul_zero, sub_zero, abs_nonpos_iff] at h0
    simp only [coe_unitZero, mul_zero, zero_add] at hq0
    linarith
  set t₁ : ℝ := t (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1))
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * Real.pi * min t₁ 1))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmin_pos : 0 < min t₁ 1 := lt_min ht1_pos zero_lt_one
  have hdenom_pos : 0 < 2 * Real.pi * min t₁ 1 := by positivity
  have hk_bound : 1 < (k : ℝ) * (2 * Real.pi * min t₁ 1) :=
    (div_lt_iff₀ hdenom_pos).mp hk
  let x₁ : ℝ := 1 / (2 * Real.pi * k + Real.pi / 2)
  let x₂ : ℝ := 1 / (2 * Real.pi * k + 3 * Real.pi / 2)
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₂_pos : 0 < x₂ := by positivity
  have hx₁_le : x₁ ≤ min t₁ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx₂_le : x₂ ≤ min t₁ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let s₁ : UnitInterval := ⟨x₁, hx₁_pos.le, hx₁_le.trans (min_le_right _ _)⟩
  let s₂ : UnitInterval := ⟨x₂, hx₂_pos.le, hx₂_le.trans (min_le_right _ _)⟩
  have hs₁_val : s₁.1 = x₁ := rfl
  have hs₂_val : s₂.1 = x₂ := rfl
  have hq₁ : q.1 s₁ = a₀ * x₁ := by
    have h := hab₀ s₁ (by simp [ht0, hs₁_val, hx₁_pos.le]) (hx₁_le.trans (min_le_left _ _))
    simpa [hb₀, hs₁_val] using h
  have hq₂ : q.1 s₂ = a₀ * x₂ := by
    have h := hab₀ s₂ (by simp [ht0, hs₂_val, hx₂_pos.le]) (hx₂_le.trans (min_le_left _ _))
    simpa [hb₀, hs₂_val] using h
  have hsin₁ : Real.sin (1 / x₁) = 1 := by
    have hinv : 1 / x₁ = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      dsimp [x₁]; rw [one_div_one_div]; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin₂ : Real.sin (1 / x₂) = -1 := by
    have hinv : 1 / x₂ = -(Real.pi / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [x₂]; rw [one_div_one_div]; push_cast; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have ha₁ : |a₀ - 1| ≤ 1 / 2 := by
    have h := happrox s₁
    change |q.1 s₁ - f s₁| ≤ 1 / 2 * s₁.1 at h
    rw [hs₁_val, hq₁] at h
    have hfs₁ : f s₁ = x₁ := by
      change fFun s₁ = x₁
      dsimp [fFun]
      rw [hs₁_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx₁_pos.ne', hsin₁, mul_one]
    rw [hfs₁] at h
    have heq : a₀ * x₁ - x₁ = (a₀ - 1) * x₁ := by ring
    rw [heq, abs_mul, abs_of_nonneg hx₁_pos.le] at h
    exact le_of_mul_le_mul_right h hx₁_pos
  have ha₂ : |a₀ + 1| ≤ 1 / 2 := by
    have h := happrox s₂
    change |q.1 s₂ - f s₂| ≤ 1 / 2 * s₂.1 at h
    rw [hs₂_val, hq₂] at h
    have hfs₂ : f s₂ = -x₂ := by
      change fFun s₂ = -x₂
      dsimp [fFun]
      rw [hs₂_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx₂_pos.ne', hsin₂, mul_neg_one]
    rw [hfs₂] at h
    have heq : a₀ * x₂ - -x₂ = (a₀ + 1) * x₂ := by ring
    rw [heq, abs_mul, abs_of_nonneg hx₂_pos.le] at h
    exact le_of_mul_le_mul_right h hx₂_pos
  rw [abs_le] at ha₁ ha₂
  linarith

end

end Papers.arxiv_2507_01507
