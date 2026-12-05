module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Notation
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Defs.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Core Definitions for Meromorphic Reduction in Integration

Defines Glasser's meromorphic rational transformation
`u(x) = x - ∑ k, a_k / (x - b_k)`, its `n + 1` open branch intervals separated by strictly
increasing poles `b_0 < ⋯ < b_{n-1}`, the characteristic polynomial whose roots are the branch
inverses, the symmetric power-sum polynomials `T_k`, the induced weight polynomials `q_m`, and the
pure-pole transformation `u_1(x) = ∑ k, a_k / (x - b_k)`.

## Main declarations

- `Papers.«arxiv-2512.11910».glasserMap`: the rational map `x ↦ x - ∑ k, a_k / (x - b_k)`.
- `Papers.«arxiv-2512.11910».purePoleMap`: the pure-pole map `x ↦ ∑ k, a_k / (x - b_k)`.
- `Papers.«arxiv-2512.11910».glasserInterval`: the `j`-th open interval in the pole partition.
- `Papers.«arxiv-2512.11910».glasserCharPoly`: the monic degree-`(n + 1)` polynomial for `u(x) = u`.
- `Papers.«arxiv-2512.11910».glasserPowerSumPoly`: Newton-recurrence polynomial for `τ_k(u)`.
- `Papers.«arxiv-2512.11910».glasserWeightPoly`: the degree-`m` weight polynomial `q_m`.
- `Papers.«arxiv-2512.11910».glasserPolyTransform`: the linear map sending `p` to `q`.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Equations (2)–(10) and (25).

## Source discrepancies

- In Equation (5) and Equation (7) of `EIMT.tex`, the upper summation limit over inverse branches
  is printed as `n` rather than `n + 1`; the `n + 1` open intervals `glasserInterval n b j`
  (`j : Fin (n + 1)`) reflect the `n + 1` monotonic segments stated in Section 2.
-/

namespace Papers.arxiv_2512_11910

open Polynomial Set

public section

/-- Glasser's meromorphic rational transformation `u(x) = x - ∑ k, a_k / (x - b_k)`
(Equation (3) of `EIMT.tex`). -/
noncomputable def glasserMap (n : ℕ) (a b : Fin n → ℝ) (x : ℝ) : ℝ :=
  x - ∑ k : Fin n, a k / (x - b k)

@[simp]
theorem glasserMap_apply (n : ℕ) (a b : Fin n → ℝ) (x : ℝ) :
    glasserMap n a b x = x - ∑ k : Fin n, a k / (x - b k) := by
  unfold glasserMap; rfl

theorem glasserMap_zero (a b : Fin 0 → ℝ) (x : ℝ) :
    glasserMap 0 a b x = x := by
  simp [glasserMap]

/-- The pure-pole rational transformation `u_1(x) = ∑ k, a_k / (x - b_k)`
(Equation (25) of `EIMT.tex`). -/
noncomputable def purePoleMap (n : ℕ) (a b : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin n, a k / (x - b k)

@[simp]
theorem purePoleMap_apply (n : ℕ) (a b : Fin n → ℝ) (x : ℝ) :
    purePoleMap n a b x = ∑ k : Fin n, a k / (x - b k) := by
  unfold purePoleMap; rfl

theorem glasserMap_eq_sub_purePoleMap (n : ℕ) (a b : Fin n → ℝ) (x : ℝ) :
    glasserMap n a b x = x - purePoleMap n a b x := by
  unfold glasserMap purePoleMap; rfl

/-- The `j`-th open interval (`j : Fin (n + 1)`) in the partition of `ℝ \ range b` induced by
strictly increasing poles `b_0 < ⋯ < b_{n-1}`: `(-∞, b_0)`, `(b_0, b_1)`, ..., `(b_{n-1}, ∞)`,
or `ℝ` when `n = 0`. -/
def glasserInterval (n : ℕ) (b : Fin n → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  if hj0 : j.val = 0 then
    if hn : n = 0 then Set.univ else Set.Iio (b ⟨0, Nat.pos_of_ne_zero hn⟩)
  else if hjn : j.val = n then
    Set.Ioi (b ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (by omega)⟩)
  else
    Set.Ioo (b ⟨j.val - 1, by omega⟩) (b ⟨j.val, by omega⟩)

theorem glasserInterval_zero_of_eq_zero (b : Fin 0 → ℝ) :
    glasserInterval 0 b 0 = Set.univ := by
  simp [glasserInterval]

theorem glasserInterval_zero_of_pos {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) :
    glasserInterval n b 0 = Set.Iio (b ⟨0, hn⟩) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [glasserInterval, hn0]

theorem glasserInterval_last_of_pos {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) :
    glasserInterval n b (Fin.last n) = Set.Ioi (b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [glasserInterval, hn0]

theorem glasserInterval_inner {n : ℕ} (b : Fin n → ℝ) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    glasserInterval n b ⟨j, by omega⟩ = Set.Ioo (b ⟨j - 1, by omega⟩) (b ⟨j, hjn⟩) := by
  have hj0' : j ≠ 0 := Nat.ne_of_gt hj0
  have hjn' : j ≠ n := Nat.ne_of_lt hjn
  simp [glasserInterval, hj0', hjn']

theorem isOpen_glasserInterval (n : ℕ) (b : Fin n → ℝ) (j : Fin (n + 1)) :
    IsOpen (glasserInterval n b j) := by
  unfold glasserInterval
  split_ifs
  · exact isOpen_univ
  · exact isOpen_Iio
  · exact isOpen_Ioi
  · exact isOpen_Ioo

theorem measurableSet_glasserInterval (n : ℕ) (b : Fin n → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (glasserInterval n b j) :=
  (isOpen_glasserInterval n b j).measurableSet

theorem notMem_range_of_mem_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b)
    {j : Fin (n + 1)} {x : ℝ} (hx : x ∈ glasserInterval n b j) (k : Fin n) :
    x ≠ b k := by
  unfold glasserInterval at hx
  split_ifs at hx with hj0 hn hjn
  · exact Fin.elim0 ⟨k.val, hn ▸ k.isLt⟩
  · rw [mem_Iio] at hx
    have hle : b ⟨0, Nat.pos_of_ne_zero hn⟩ ≤ b k := hb.monotone (Nat.zero_le k.val)
    linarith
  · rw [mem_Ioi] at hx
    have hle : b k ≤ b ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (by omega)⟩ :=
      hb.monotone (Nat.le_sub_one_of_lt k.isLt)
    linarith
  · rw [mem_Ioo] at hx
    by_cases hk : k.val ≤ j.val - 1
    · have hle : b k ≤ b ⟨j.val - 1, by omega⟩ := hb.monotone hk
      linarith
    · have hge : b ⟨j.val, by omega⟩ ≤ b k :=
        hb.monotone (show (⟨j.val, by omega⟩ : Fin n) ≤ k by simp [Fin.le_def]; omega)
      linarith

theorem pairwise_disjoint_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b) :
    Pairwise (fun i j => Disjoint (glasserInterval n b i) (glasserInterval n b j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm hxj hxi (by omega)
  have h1 : x < b ⟨i.val, by omega⟩ := by
    unfold glasserInterval at hxi
    split_ifs at hxi with hi0 hn hin
    · omega
    · rw [mem_Iio] at hxi; convert hxi using 2; ext; simp [hi0]
    · omega
    · exact hxi.2
  have h2 : b ⟨j.val - 1, by omega⟩ < x := by
    unfold glasserInterval at hxj
    split_ifs at hxj with hj0 hn hjn
    · omega
    · omega
    · rw [mem_Ioi] at hxj; convert hxj using 2; ext; simp [hjn]
    · exact hxj.1
  have hle : b ⟨i.val, by omega⟩ ≤ b ⟨j.val - 1, by omega⟩ :=
    hb.monotone (show (⟨i.val, by omega⟩ : Fin n) ≤ ⟨j.val - 1, by omega⟩ by
      simp [Fin.le_def]; omega)
  linarith

theorem iUnion_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b) :
    (⋃ j : Fin (n + 1), glasserInterval n b j) = (Set.range b)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_range, not_exists]
  constructor
  · rintro ⟨j, hj⟩ k rfl
    exact notMem_range_of_mem_glasserInterval hb hj k rfl
  · intro hx
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by simp [glasserInterval]⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      by_cases h0 : x < b ⟨0, hn_pos⟩
      · refine ⟨0, ?_⟩
        rw [glasserInterval_zero_of_pos hn_pos]
        exact h0
      · by_cases hlast : b ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ < x
        · refine ⟨Fin.last n, ?_⟩
          rw [glasserInterval_last_of_pos hn_pos]
          exact hlast
        · push Not at h0 hlast
          have hex : ∃ m : ℕ, ∃ (hm0 : 0 < m) (hmn : m < n),
              b ⟨m - 1, by omega⟩ < x ∧ x < b ⟨m, hmn⟩ := by
            let S : Finset ℕ :=
              (Finset.Ico 1 n).filter (fun m => if hm : m < n then x < b ⟨m, hm⟩ else False)
            by_cases hS : S.Nonempty
            · set m := S.min' hS
              have hm_mem : m ∈ S := Finset.min'_mem S hS
              simp only [S, Finset.mem_filter, Finset.mem_Ico] at hm_mem
              have hm_lt : m < n := hm_mem.1.2
              have hm_b : x < b ⟨m, hm_lt⟩ := by simpa [hm_lt] using hm_mem.2
              refine ⟨m, hm_mem.1.1, hm_lt, ?_, hm_b⟩
              by_cases hm1 : m = 1
              · have hne : b ⟨0, hn_pos⟩ ≠ x := hx ⟨0, hn_pos⟩
                have hlt' : b ⟨0, hn_pos⟩ < x := lt_of_le_of_ne h0 hne
                convert hlt' using 2
                ext; simp [hm1]
              · have hnot : m - 1 ∉ S :=
                  fun h => Nat.not_lt.mpr (Finset.min'_le S _ h) (by omega)
                simp only [S, Finset.mem_filter, Finset.mem_Ico] at hnot
                have h_prev : m - 1 < n := by omega
                have hle : b ⟨m - 1, h_prev⟩ ≤ x := by
                  by_contra hlt_contra
                  apply hnot
                  refine ⟨⟨by omega, h_prev⟩, ?_⟩
                  simpa [h_prev] using not_le.mp hlt_contra
                have hne : b ⟨m - 1, h_prev⟩ ≠ x := hx ⟨m - 1, h_prev⟩
                exact lt_of_le_of_ne hle hne
            · rw [Finset.not_nonempty_iff_eq_empty] at hS
              exfalso
              by_cases hn1 : n = 1
              · have heq : b ⟨0, hn_pos⟩ = x := by
                  have hlast0 : x ≤ b ⟨0, hn_pos⟩ := by
                    convert hlast using 2
                  exact le_antisymm h0 hlast0
                exact hx ⟨0, hn_pos⟩ heq
              · have hnot : n - 1 ∉ S := by simp [hS]
                simp only [S, Finset.mem_filter, Finset.mem_Ico] at hnot
                have h_last : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
                have hle : b ⟨n - 1, h_last⟩ ≤ x := by
                  by_contra hlt_contra
                  apply hnot
                  refine ⟨⟨by omega, h_last⟩, ?_⟩
                  simpa [h_last] using not_le.mp hlt_contra
                exact hx ⟨n - 1, h_last⟩ (le_antisymm hle hlast)
          rcases hex with ⟨m, hm0, hmn, hlt1, hlt2⟩
          refine ⟨⟨m, by omega⟩, ?_⟩
          rw [glasserInterval_inner b hm0 hmn]
          exact ⟨hlt1, hlt2⟩

/-- The monic characteristic polynomial `(X - u) ∏_{k} (X - b_k) - ∑_{k} a_k ∏_{l ≠ k} (X - b_l)`
whose roots are the `n + 1` branch inverses of `u(x) = u` (Equation (6) of `EIMT.tex`, written in
monic form). -/
noncomputable def glasserCharPoly (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) : Polynomial ℝ :=
  (X - C u) * ∏ k : Fin n, (X - C (b k)) -
    ∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l))

theorem glasserCharPoly_def (n : ℕ) (a b : Fin n → ℝ) (u : ℝ) :
    glasserCharPoly n a b u =
      (X - C u) * ∏ k : Fin n, (X - C (b k)) -
        ∑ k : Fin n, C (a k) * ∏ l ∈ Finset.univ.erase k, (X - C (b l)) := by
  unfold glasserCharPoly; rfl

@[simp]
theorem glasserCharPoly_eval (n : ℕ) (a b : Fin n → ℝ) (u x : ℝ) :
    (glasserCharPoly n a b u).eval x =
      (x - u) * ∏ k : Fin n, (x - b k) -
        ∑ k : Fin n, a k * ∏ l ∈ Finset.univ.erase k, (x - b l) := by
  simp only [glasserCharPoly, eval_sub, eval_mul, eval_X, eval_C,
    ← Polynomial.coe_evalRingHom x, map_sum, map_prod, Polynomial.coe_evalRingHom]

/-- The `r`-th elementary symmetric polynomial `α_r` of the numerator weights `a_0, ..., a_{n-1}`
(Equation (9) of `EIMT.tex`). -/
noncomputable def glasserCoeffAlpha (n : ℕ) (a : Fin n → ℝ) (r : ℕ) : ℝ :=
  (Finset.univ.val.map a).esymm r

theorem glasserCoeffAlpha_def (n : ℕ) (a : Fin n → ℝ) (r : ℕ) :
    glasserCoeffAlpha n a r = (Finset.univ.val.map a).esymm r := by
  unfold glasserCoeffAlpha; rfl

@[simp]
theorem glasserCoeffAlpha_zero (n : ℕ) (a : Fin n → ℝ) :
    glasserCoeffAlpha n a 0 = 1 := by
  simp [glasserCoeffAlpha]

@[simp]
theorem glasserCoeffAlpha_one (n : ℕ) (a : Fin n → ℝ) :
    glasserCoeffAlpha n a 1 = ∑ k : Fin n, a k := by
  simp [glasserCoeffAlpha, Multiset.esymm_one, List.sum_ofFn]

/-- The `r`-th elementary symmetric polynomial `β_r` of the poles `b_0, ..., b_{n-1}`
(Equation (9) of `EIMT.tex`). -/
noncomputable def glasserCoeffBeta (n : ℕ) (b : Fin n → ℝ) (r : ℕ) : ℝ :=
  (Finset.univ.val.map b).esymm r

theorem glasserCoeffBeta_def (n : ℕ) (b : Fin n → ℝ) (r : ℕ) :
    glasserCoeffBeta n b r = (Finset.univ.val.map b).esymm r := by
  unfold glasserCoeffBeta; rfl

@[simp]
theorem glasserCoeffBeta_zero (n : ℕ) (b : Fin n → ℝ) :
    glasserCoeffBeta n b 0 = 1 := by
  simp [glasserCoeffBeta]

@[simp]
theorem glasserCoeffBeta_one (n : ℕ) (b : Fin n → ℝ) :
    glasserCoeffBeta n b 1 = ∑ k : Fin n, b k := by
  simp [glasserCoeffBeta, Multiset.esymm_one, List.sum_ofFn]

/-- The signed coefficient `(-1)^r * coeff_{n+1-r}(glasserCharPoly n a b 0)` giving the constant
term `σ_r(0)` of the `r`-th elementary symmetric polynomial of the branches. -/
noncomputable def glasserCharPolyAtZeroCoeff (n : ℕ) (a b : Fin n → ℝ) (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r * (glasserCharPoly n a b 0).coeff (n + 1 - r)

theorem glasserCharPolyAtZeroCoeff_def (n : ℕ) (a b : Fin n → ℝ) (r : ℕ) :
    glasserCharPolyAtZeroCoeff n a b r =
      (-1 : ℝ) ^ r * (glasserCharPoly n a b 0).coeff (n + 1 - r) := by
  unfold glasserCharPolyAtZeroCoeff; rfl

/-- The affine polynomial `Σ_r(u) = σ_r(0) + β_{r-1} u` representing the `r`-th elementary
symmetric polynomial `σ_r(u)` of the branch inverses as a polynomial in `u`. -/
noncomputable def glasserRootEsymmPoly (n : ℕ) (a b : Fin n → ℝ) (r : ℕ) : Polynomial ℝ :=
  if r = 0 then 1
  else if r ≤ n + 1 then
    C (glasserCharPolyAtZeroCoeff n a b r) + C (glasserCoeffBeta n b (r - 1)) * X
  else 0

theorem glasserRootEsymmPoly_zero (n : ℕ) (a b : Fin n → ℝ) :
    glasserRootEsymmPoly n a b 0 = 1 := by
  simp [glasserRootEsymmPoly]

theorem glasserRootEsymmPoly_of_mem_Icc (n : ℕ) (a b : Fin n → ℝ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1) :
    glasserRootEsymmPoly n a b r =
      C (glasserCharPolyAtZeroCoeff n a b r) + C (glasserCoeffBeta n b (r - 1)) * X := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr1
  simp [glasserRootEsymmPoly, hr0, hr2]

theorem glasserRootEsymmPoly_of_gt (n : ℕ) (a b : Fin n → ℝ) {r : ℕ} (hr : n + 1 < r) :
    glasserRootEsymmPoly n a b r = 0 := by
  have hr0 : r ≠ 0 := by omega
  have hr2 : ¬ r ≤ n + 1 := Nat.not_le.mpr hr
  simp [glasserRootEsymmPoly, hr0, hr2]

/-- The polynomial `T_k(u)` defined by the Newton–Girard recurrence from `glasserRootEsymmPoly`,
whose evaluation at `u` equals the `k`-th power sum `τ_k(u) = ∑_{j=0}^n x_j(u)^k`
(Equations (7)–(8) of `EIMT.tex`). -/
noncomputable def glasserPowerSumPoly (n : ℕ) (a b : Fin n → ℝ) (k : ℕ) : Polynomial ℝ :=
  match k with
  | 0 => C ((n : ℝ) + 1)
  | m + 1 =>
    (∑ r ∈ (Finset.Icc 1 m).attach,
      C ((-1 : ℝ) ^ (r.1 - 1)) * glasserRootEsymmPoly n a b r.1 *
        glasserPowerSumPoly n a b (m + 1 - r.1)) +
    C ((-1 : ℝ) ^ m * ((m : ℝ) + 1)) * glasserRootEsymmPoly n a b (m + 1)
termination_by k
decreasing_by
  have hr1 : 1 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
  omega

@[simp]
theorem glasserPowerSumPoly_zero (n : ℕ) (a b : Fin n → ℝ) :
    glasserPowerSumPoly n a b 0 = C ((n : ℝ) + 1) := by
  rw [glasserPowerSumPoly]

theorem glasserPowerSumPoly_succ (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    glasserPowerSumPoly n a b (m + 1) =
      (∑ r ∈ Finset.Icc 1 m,
        C ((-1 : ℝ) ^ (r - 1)) * glasserRootEsymmPoly n a b r *
          glasserPowerSumPoly n a b (m + 1 - r)) +
      C ((-1 : ℝ) ^ m * ((m : ℝ) + 1)) * glasserRootEsymmPoly n a b (m + 1) := by
  rw [glasserPowerSumPoly]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 m) (fun r =>
    C ((-1 : ℝ) ^ (r - 1)) * glasserRootEsymmPoly n a b r *
      glasserPowerSumPoly n a b (m + 1 - r))

/-- The degree-`m` weight polynomial `q_m(u) = (1 / (m + 1)) (d/du) T_{m+1}(u)` appearing on the
right-hand side of Equation (10) of `EIMT.tex`. -/
noncomputable def glasserWeightPoly (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) : Polynomial ℝ :=
  C (1 / ((m : ℝ) + 1)) * (glasserPowerSumPoly n a b (m + 1)).derivative

theorem glasserWeightPoly_def (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) :
    glasserWeightPoly n a b m =
      C (1 / ((m : ℝ) + 1)) * (glasserPowerSumPoly n a b (m + 1)).derivative := by
  unfold glasserWeightPoly; rfl

@[simp]
theorem glasserWeightPoly_eval (n : ℕ) (a b : Fin n → ℝ) (m : ℕ) (u : ℝ) :
    (glasserWeightPoly n a b m).eval u =
      (1 / ((m : ℝ) + 1)) * (glasserPowerSumPoly n a b (m + 1)).derivative.eval u := by
  simp [glasserWeightPoly]

/-- The linear polynomial transformation `p ↦ q` induced by `x^m ↦ q_m(x)`
(Equation (2) of `EIMT.tex`). -/
noncomputable def glasserPolyTransform (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) :
    Polynomial ℝ :=
  p.sum (fun m c => C c * glasserWeightPoly n a b m)

theorem glasserPolyTransform_def (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) :
    glasserPolyTransform n a b p = p.sum (fun m c => C c * glasserWeightPoly n a b m) := by
  unfold glasserPolyTransform; rfl

theorem glasserPolyTransform_eval (n : ℕ) (a b : Fin n → ℝ) (p : Polynomial ℝ) (u : ℝ) :
    (glasserPolyTransform n a b p).eval u =
      p.sum (fun m c => c * (glasserWeightPoly n a b m).eval u) := by
  simp [glasserPolyTransform, Polynomial.eval_sum]

end

end Papers.arxiv_2512_11910
