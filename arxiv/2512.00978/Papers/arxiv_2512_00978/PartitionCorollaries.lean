module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_00978/README.md. -/

public import Papers.arxiv_2512_00978.InfiniteLimitTheorems
public import Papers.arxiv_2512_00978.ThetaAndPartitions

/-!
# Partition Inequalities and Ramanujan Theta Function Expansions

Formalizes the partition-function and theta-function corollaries of Theorems 3 (`\label{T4}`,
lines 397–444) and 4 (`\label{TT4}`, lines 470–494) of `arXiv:2512.00978v1`
(`elsarticle-template-num-names_1.tex`) in `namespace Papers.arxiv_2512_00978` under standard
Lean axioms.

## Main declarations (in `Papers.arxiv_2512_00978`)

* Analytic generating functions: `tsum_overpartitionPairCount_mul_pow`,
  `tsum_podBipartitionCount_mul_pow`.
* Nonnegativity for $\varepsilon = -1$: `coeff_sum_choose_mul_vSeries_neg_one_nonneg`,
  `coeff_sum_choose_mul_wSeries_neg_one_nonneg`,
  `coeff_overpartitionPairSeries_mul_falseThetaVSeries_nonneg`,
  `coeff_podBipartitionSeries_mul_falseThetaWSeries_nonneg`.
* Triangular-number and integer-indexed partition carriers: `triangularInt`,
  `overpartitionPairCountInt`, `podBipartitionCountInt`, `podBipartitionCountInt_mono`.
* Partition inequalities: `coeff_overpartitionPairSeries_mul_falseThetaVSeries`,
  `tsum_choose_mul_vCoeff_neg_one_eq_overpartitionPair`, `overpartitionPair_alternating_sum_nonneg`,
  `vCoeff_neg_one_ineq_iff_overpartitionPair`, `coeff_podBipartitionSeries_mul_falseThetaWSeries`,
  `tsum_choose_mul_wCoeff_neg_one_eq_podBipartition`, `podBipartition_alternating_sum_nonneg`,
  `wCoeff_neg_one_ineq_iff_podBipartition`, `podBipartition_literal_alternating_sum_nonneg`,
  `wCoeff_neg_one_ineq_iff_podBipartition_literal`, `podBipartition_literal_sum_ne_lhs`.
* Ramanujan $\varphi(-q)^2$ and $\psi(q)^2$ expansions ($j = 0$):
  `hasSum_sq_rescale_neg_one_ramanujanPhi`, `hasSum_sq_ramanujanPsi`,
  `hasSum_sq_tsum_neg_mul_pow_sq`, `sq_tsum_neg_mul_pow_sq_eq`, `hasSum_sq_tsum_pow_tri`,
  `sq_tsum_pow_tri_eq`, `coeff_sq_rescale_neg_one_ramanujanPhi`, `coeff_sq_ramanujanPsi`.

## Source correspondence

* Section 1 (`elsarticle-template-num-names_1.tex`, lines 397–428): $\overline{pp}(n)$ and
  $\mathrm{pod}_{-2}(n)$ generating functions, nonnegativity for $\varepsilon = -1$, and partition
  inequalities.
* Section 1 (`elsarticle-template-num-names_1.tex`, lines 470–494): $j = 0$ expansions for
  $\varphi(-q)^2$ and $\psi(q)^2$ and coefficient interpretations via sums of two squares and two
  triangular numbers.

## Formalization Notes

* Section 1 (`elsarticle-template-num-names_1.tex`, line 427): prints `pod_{-2}(n - T_j + k^2)` in
  the $\mathrm{pod}_{-2}$ inequality rather than `pod_{-2}(n - 2 T_j + k^2)` (since
  $j(j+1) - k^2 = 2 T_j - k^2$). Both the exact $2 T_j$ equivalence
  (`wCoeff_neg_one_ineq_iff_podBipartition`), the literal $T_j$ inequality
  (`podBipartition_literal_alternating_sum_nonneg`), and the $(k, n) = (0, 1)$ separation witness
  (`podBipartition_literal_sum_ne_lhs`, showing $1 \neq 2$) are proved. -/

public section

namespace Papers.arxiv_2512_00978

open scoped PowerSeries PowerSeries.WithPiTopology
open TauCeti (qPochhammerInf)

/-! ### 1. Analytic generating-function corollaries -/

section GeneratingFunctions

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic generating function of overpartition pairs $\overline{pp}(n)$ for
$\lVert q \rVert < 1$. -/
theorem tsum_overpartitionPairCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2 =
      ∑' n : ℕ, (overpartitionPairCount n : 𝕜) * q ^ n := by
  have h := (hasEvalAt_overpartitionPairSeries hq).tsum_eq
  simp only [coeff_overpartitionPairSeries, Int.cast_natCast, div_pow] at h
  exact h.symm

/-- Analytic generating function of bipartitions with distinct odd parts $\mathrm{pod}_{-2}(n)$
for $\lVert q \rVert < 1$. -/
theorem tsum_podBipartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      ∑' n : ℕ, (podBipartitionCount n : 𝕜) * q ^ n := by
  have h := (hasEvalAt_podBipartitionSeries hq).tsum_eq
  simp only [coeff_podBipartitionSeries, Int.cast_natCast, div_pow] at h
  exact h.symm

end GeneratingFunctions

/-! ### 2. Nonnegativity of series coefficients for $\varepsilon = -1$ -/

private lemma coeff_eq_sum_Icc_of_hasSum_neg_one (k n : ℕ) {V : ℕ → ℤ⟦X⟧} {G : ℤ⟦X⟧}
    (hV_dvd : ∀ j, (PowerSeries.X : ℤ⟦X⟧) ^ j ∣ V j)
    (hsum : HasSum (fun j : ℕ ↦ if k ≤ j then
        (-(-1 : ℤˣ) : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0) G) :
    G.coeff n = ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * (V j).coeff n := by
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hsum n
  have hfin : HasSum (fun j : ℕ ↦ (if k ≤ j then
        (-(-1 : ℤˣ) : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0).coeff n)
      (∑ j ∈ Finset.Icc k n, (if k ≤ j then
        (-(-1 : ℤˣ) : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0).coeff n) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      by_cases hkj : k ≤ j
      · have hjn : n < j := by
          simp only [Finset.mem_Icc, not_and, not_le] at hj; exact hj hkj
        simp [hkj, (PowerSeries.X_pow_dvd_iff.mp (hV_dvd j)) n hjn]
      · simp [hkj]
  rw [hcoeff.unique hfin]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [(Finset.mem_Icc.mp hj).1]

private lemma tsum_subtype_choose_mul_eq_sum_Icc (k n : ℕ) {c : ℕ → ℕ → ℤ}
    (hzero : ∀ j, n < j → c j n = 0) :
    (∑' j : {j : ℕ // k ≤ j}, ((2 * (j : ℕ)).choose ((j : ℕ) - k) : ℤ) * c j n) =
      ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * c j n := by
  let s : Finset {j : ℕ // k ≤ j} :=
    (Finset.Icc k n).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [tsum_eq_sum (s := s)]
  · simp only [s, Finset.sum_map]
    exact Finset.sum_attach (Finset.Icc k n) fun j ↦ ((2 * j).choose (j - k) : ℤ) * c j n
  · intro j hj
    have hgt : n < (j : ℕ) := by
      by_contra hle
      exact hj (Finset.mem_map.mpr
        ⟨⟨j.1, Finset.mem_Icc.mpr ⟨j.2, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩)
    simp [hzero j hgt]

/-- Nonnegativity of $\sum_{j=k}^n \binom{2j}{j-k} v_j^-(n)$ for all $k, n \in \mathbb{N}$. -/
theorem coeff_sum_choose_mul_vSeries_neg_one_nonneg (k n : ℕ) :
    0 ≤ ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * vCoeff (-1) j n := by
  simpa only [vTruncCoeff_eq_vCoeff_of_le (-1) le_rfl] using
    coeff_sum_choose_mul_vTruncSeries_neg_one_nonneg k n n

/-- Nonnegativity of $\sum_{j=k}^n \binom{2j}{j-k} w_j^-(n)$ for all $k, n \in \mathbb{N}$. -/
theorem coeff_sum_choose_mul_wSeries_neg_one_nonneg (k n : ℕ) :
    0 ≤ ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * wCoeff (-1) j n := by
  simpa only [wTruncCoeff_eq_wCoeff_of_le (-1) le_rfl] using
    coeff_sum_choose_mul_wTruncSeries_neg_one_nonneg k n n

/-- Nonnegativity of every coefficient of `overpartitionPairSeries ℤ * falseThetaVSeries k`. -/
theorem coeff_overpartitionPairSeries_mul_falseThetaVSeries_nonneg (k n : ℕ) :
    0 ≤ (overpartitionPairSeries ℤ * falseThetaVSeries k).coeff n := by
  have heq := coeff_eq_sum_Icc_of_hasSum_neg_one k n (X_pow_dvd_vSeries (-1))
    (by simpa only [vProdSeries_neg_one] using hasSum_choose_mul_vSeries (-1) k)
  simpa only [heq, coeff_vSeries] using coeff_sum_choose_mul_vSeries_neg_one_nonneg k n

/-- Nonnegativity of every coefficient of `podBipartitionSeries ℤ * falseThetaWSeries k`. -/
theorem coeff_podBipartitionSeries_mul_falseThetaWSeries_nonneg (k n : ℕ) :
    0 ≤ (podBipartitionSeries ℤ * falseThetaWSeries k).coeff n := by
  have heq := coeff_eq_sum_Icc_of_hasSum_neg_one k n (X_pow_dvd_wSeries (-1))
    (by simpa only [wProdSeries_neg_one] using hasSum_choose_mul_wSeries (-1) k)
  simpa only [heq, coeff_wSeries] using coeff_sum_choose_mul_wSeries_neg_one_nonneg k n

/-! ### 3. Integer-indexed carriers and overpartition-pair inequality -/

/-- Integer-indexed triangular number $T_n = n(n + 1)/2$ for $n \in \mathbb{Z}$. -/
def triangularInt (n : ℤ) : ℤ := n * (n + 1) / 2

/-- Definitional unfolding of `triangularInt`. -/
theorem triangularInt_def (n : ℤ) : triangularInt n = n * (n + 1) / 2 := by rfl

/-- Evaluation of `triangularInt` on natural numbers. -/
@[simp, grind =] theorem triangularInt_natCast (m : ℕ) :
    triangularInt (m : ℤ) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  rw [triangularInt_def]; exact_mod_cast (Int.natCast_ediv (m * (m + 1)) 2).symm

/-- Evaluation of `triangularInt` at `0`. -/
@[simp, grind =] theorem triangularInt_zero : triangularInt 0 = 0 := by simp [triangularInt_def]

/-- Evaluation of `triangularInt` at `-1`. -/
@[simp, grind =] theorem triangularInt_neg_one : triangularInt (-1) = 0 := by
  simp [triangularInt_def]

/-- Twice an integer triangular number equals $n(n + 1)$. -/
theorem two_mul_triangularInt (n : ℤ) : 2 * triangularInt n = n * (n + 1) := by
  rw [triangularInt_def]
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

/-- Shift identity $T_k - k = T_{k - 1}$ for all $k \in \mathbb{Z}$. -/
theorem triangularInt_sub_self (k : ℤ) : triangularInt k - k = triangularInt (k - 1) := by
  have h1 := two_mul_triangularInt k; have h2 := two_mul_triangularInt (k - 1); linarith

/-- Integer-indexed overpartition-pair count $\overline{pp}(m)$, extended by $0$ for $m < 0$. -/
def overpartitionPairCountInt (m : ℤ) : ℤ :=
  if 0 ≤ m then (overpartitionPairCount m.toNat : ℤ) else 0

/-- Definitional unfolding of `overpartitionPairCountInt`. -/
theorem overpartitionPairCountInt_def (m : ℤ) :
    overpartitionPairCountInt m = if 0 ≤ m then (overpartitionPairCount m.toNat : ℤ) else 0 := by
  rfl

/-- Evaluation of `overpartitionPairCountInt` on nonnegative integers. -/
@[simp, grind =] theorem overpartitionPairCountInt_natCast (n : ℕ) :
    overpartitionPairCountInt (n : ℤ) = (overpartitionPairCount n : ℤ) := by
  simp [overpartitionPairCountInt_def]

/-- Evaluation of `overpartitionPairCountInt` on negative integers. -/
@[simp, grind =] theorem overpartitionPairCountInt_of_neg {m : ℤ} (hm : m < 0) :
    overpartitionPairCountInt m = 0 := by
  rw [overpartitionPairCountInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)]

/-- Nonnegativity of `overpartitionPairCountInt`. -/
theorem overpartitionPairCountInt_nonneg (m : ℤ) : 0 ≤ overpartitionPairCountInt m := by
  rw [overpartitionPairCountInt_def]; split_ifs <;> positivity

/-- Integer-indexed bipartition count $\mathrm{pod}_{-2}(m)$, extended by $0$ for $m < 0$. -/
def podBipartitionCountInt (m : ℤ) : ℤ :=
  if 0 ≤ m then (podBipartitionCount m.toNat : ℤ) else 0

/-- Definitional unfolding of `podBipartitionCountInt`. -/
theorem podBipartitionCountInt_def (m : ℤ) :
    podBipartitionCountInt m = if 0 ≤ m then (podBipartitionCount m.toNat : ℤ) else 0 := by rfl

/-- Evaluation of `podBipartitionCountInt` on nonnegative integers. -/
@[simp, grind =] theorem podBipartitionCountInt_natCast (n : ℕ) :
    podBipartitionCountInt (n : ℤ) = (podBipartitionCount n : ℤ) := by
  simp [podBipartitionCountInt_def]

/-- Evaluation of `podBipartitionCountInt` on negative integers. -/
@[simp, grind =] theorem podBipartitionCountInt_of_neg {m : ℤ} (hm : m < 0) :
    podBipartitionCountInt m = 0 := by
  rw [podBipartitionCountInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)]

/-- Nonnegativity of `podBipartitionCountInt`. -/
theorem podBipartitionCountInt_nonneg (m : ℤ) : 0 ≤ podBipartitionCountInt m := by
  rw [podBipartitionCountInt_def]; split_ifs <;> positivity

private def shiftSubtypeEquiv (k : ℕ) : {j : ℕ // k ≤ j} ≃ ℕ where
  toFun j := (j : ℕ) - k
  invFun r := ⟨r + k, Nat.le_add_left k r⟩
  left_inv j := Subtype.ext (Nat.sub_add_cancel j.2)
  right_inv r := Nat.add_sub_cancel r k

private lemma coeff_mul_alternating_mk (A : ℤ⟦X⟧) (fInt : ℤ → ℤ)
    (hf_nat : ∀ m : ℕ, fInt (m : ℤ) = A.coeff m) (hf_neg : ∀ z : ℤ, z < 0 → fInt z = 0)
    (e : ℕ → ℕ) (he : ∀ r, r ≤ e r) (n : ℕ) :
    (A * PowerSeries.mk fun m ↦
      ∑ r ∈ Finset.range (m + 1), if e r = m then (-1 : ℤ) ^ r else 0).coeff n =
      ∑' r : ℕ, (-1 : ℤ) ^ r * fInt ((n : ℤ) - (e r : ℤ)) := by
  rw [PowerSeries.coeff_mul]
  have h1 :
      (∑ x ∈ Finset.antidiagonal n, A.coeff x.1 *
        (PowerSeries.mk fun m ↦ ∑ r ∈ Finset.range (m + 1),
          if e r = m then (-1 : ℤ) ^ r else 0).coeff x.2) =
      ∑ x ∈ Finset.antidiagonal n, ∑ r ∈ Finset.range (n + 1),
        if e r = x.2 then (-1 : ℤ) ^ r * A.coeff x.1 else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [PowerSeries.coeff_mk, Finset.mul_sum]
    have hx2 : x.2 ≤ n := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hx2))]
    · refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    · intro r _ hrnot
      simp only [Finset.mem_range, not_lt] at hrnot
      have hne : e r ≠ x.2 := by have := he r; omega
      simp [hne]
  rw [h1, Finset.sum_comm]
  have h2 :
      (∑ r ∈ Finset.range (n + 1), ∑ x ∈ Finset.antidiagonal n,
        if e r = x.2 then (-1 : ℤ) ^ r * A.coeff x.1 else 0) =
      ∑ r ∈ Finset.range (n + 1), (-1 : ℤ) ^ r * fInt ((n : ℤ) - (e r : ℤ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hle : e r ≤ n
    · rw [Finset.sum_eq_single (n - e r, e r)]
      · simp only [↓reduceIte]
        rw [show (n : ℤ) - (e r : ℤ) = ((n - e r : ℕ) : ℤ) by omega, hf_nat]
      · intro x hx hne
        have hsum := Finset.mem_antidiagonal.mp hx
        have hne2 : e r ≠ x.2 := fun h ↦ hne (Prod.ext (by omega) h.symm)
        simp [hne2]
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hle)) hnot
    · rw [Finset.sum_eq_zero, hf_neg _ (by omega), mul_zero]
      intro x hx
      have hsum := Finset.mem_antidiagonal.mp hx
      simp [show e r ≠ x.2 by omega]
  rw [h2, tsum_eq_sum (s := Finset.range (n + 1))]
  intro r hr
  simp only [Finset.mem_range, not_lt] at hr
  rw [hf_neg _ (by have := he r; omega), mul_zero]

private lemma triShift_le_tri (k r : ℕ) : k * (k + 1) / 2 ≤ (r + k) * (r + k + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private lemma triShift_ge (k r : ℕ) : r ≤ (r + k) * (r + k + 1) / 2 - k * (k + 1) / 2 := by
  have h1 : 2 * ((r + k) * (r + k + 1) / 2) = (r + k) * (r + k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (r + k)).two_dvd
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hle := triShift_le_tri k r
  zify [hle] at h1 h2 ⊢; nlinarith

private lemma pronicShift_ge (k r : ℕ) : r ≤ (r + k) * (r + k + 1) - k ^ 2 := by
  have hle : k ^ 2 ≤ (r + k) * (r + k + 1) := by nlinarith
  zify [hle]; nlinarith

private lemma summable_sub_tri_shift (k n : ℕ) (c : ℤ) :
    Summable (fun j : {j : ℕ // k ≤ j} ↦ (-1 : ℤ) ^ ((j : ℕ) - k) *
      overpartitionPairCountInt ((n : ℤ) - triangularInt j + c)) := by
  let s : Finset {j : ℕ // k ≤ j} :=
    (Finset.Icc k (n + c.toNat + 1)).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine summable_of_ne_finset_zero (s := s) fun j hj ↦ ?_
  have hgt : n + c.toNat + 1 < (j : ℕ) := by
    by_contra hle
    exact hj (Finset.mem_map.mpr
      ⟨⟨j.1, Finset.mem_Icc.mpr ⟨j.2, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩)
  have htri := two_mul_triangularInt (j : ℤ)
  have hle_tri : (j : ℤ) ≤ triangularInt j := by nlinarith
  rw [overpartitionPairCountInt_of_neg (by omega), mul_zero]

/-- Expansion of the $n$-th coefficient of `overpartitionPairSeries ℤ * falseThetaVSeries k` as
an alternating sum of overpartition-pair counts shifted by triangular numbers. -/
theorem coeff_overpartitionPairSeries_mul_falseThetaVSeries (k n : ℕ) :
    (overpartitionPairSeries ℤ * falseThetaVSeries k).coeff n =
      -(overpartitionPairCount n : ℤ) +
        ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
          (overpartitionPairCountInt ((n : ℤ) - triangularInt j + triangularInt k) +
            overpartitionPairCountInt
              ((n : ℤ) - triangularInt j + triangularInt ((k : ℤ) - 1))) := by
  let C : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
    ∑ r ∈ Finset.range (m + 1),
      if (r + k) * (r + k + 1) / 2 - k * (k + 1) / 2 = m then (-1 : ℤ) ^ r else 0
  have hprod : overpartitionPairSeries ℤ * falseThetaVSeries k =
      -overpartitionPairSeries ℤ + overpartitionPairSeries ℤ * C +
        (PowerSeries.X : ℤ⟦X⟧) ^ k * (overpartitionPairSeries ℤ * C) := by
    rw [falseThetaVSeries_def]
    change overpartitionPairSeries ℤ * (-1 + (1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) * C) = _
    ring
  have hC : ∀ m : ℕ, (overpartitionPairSeries ℤ * C).coeff m =
      ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        overpartitionPairCountInt ((m : ℤ) - triangularInt j + triangularInt k) := by
    intro m
    rw [coeff_mul_alternating_mk (overpartitionPairSeries ℤ) overpartitionPairCountInt
      (fun t ↦ by simp) (fun z hz ↦ overpartitionPairCountInt_of_neg hz)
      (fun r ↦ (r + k) * (r + k + 1) / 2 - k * (k + 1) / 2) (triShift_ge k) m,
      ← (shiftSubtypeEquiv k).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [shiftSubtypeEquiv, Equiv.coe_fn_mk, Nat.sub_add_cancel j.2]
    congr 2
    have hle : k * (k + 1) / 2 ≤ (j : ℕ) * ((j : ℕ) + 1) / 2 := by
      simpa only [Nat.sub_add_cancel j.2] using triShift_le_tri k ((j : ℕ) - k)
    rw [Nat.cast_sub hle, triangularInt_natCast, triangularInt_natCast]; ring
  have hXk : ((PowerSeries.X : ℤ⟦X⟧) ^ k * (overpartitionPairSeries ℤ * C)).coeff n =
      ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        overpartitionPairCountInt ((n : ℤ) - triangularInt j + triangularInt ((k : ℤ) - 1)) := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, hC (n - k)]
      refine tsum_congr fun j ↦ ?_
      congr 2; have := triangularInt_sub_self (k : ℤ); omega
    · simp only [hkn, ↓reduceIte]
      symm
      rw [tsum_congr fun j ↦ ?_, tsum_zero]
      have hshift := triangularInt_sub_self (k : ℤ)
      have htri_le : triangularInt (k : ℤ) ≤ triangularInt (j : ℤ) := by
        rw [triangularInt_natCast, triangularInt_natCast]
        exact_mod_cast (by
          simpa only [Nat.sub_add_cancel j.2] using triShift_le_tri k ((j : ℕ) - k))
      rw [overpartitionPairCountInt_of_neg (by omega), mul_zero]
  rw [hprod, map_add, map_add, map_neg, coeff_overpartitionPairSeries, hC n, hXk, add_assoc,
    ← (summable_sub_tri_shift k n (triangularInt k)).tsum_add
      (summable_sub_tri_shift k n (triangularInt ((k : ℤ) - 1)))]
  congr 1; exact tsum_congr fun j ↦ by ring

/-- Identity equating $\sum_{j=k}^\infty \binom{2j}{j-k} v_j^-(n)$ with the alternating
triangular-number sum of overpartition pairs $\overline{pp}$. -/
theorem tsum_choose_mul_vCoeff_neg_one_eq_overpartitionPair (k n : ℕ) :
    (∑' j : {j : ℕ // k ≤ j}, ((2 * (j : ℕ)).choose ((j : ℕ) - k) : ℤ) * vCoeff (-1) j n) =
      -(overpartitionPairCount n : ℤ) +
        ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
          (overpartitionPairCountInt ((n : ℤ) - triangularInt j + triangularInt k) +
            overpartitionPairCountInt
              ((n : ℤ) - triangularInt j + triangularInt ((k : ℤ) - 1))) := by
  rw [tsum_subtype_choose_mul_eq_sum_Icc k n (fun _ h ↦ vCoeff_eq_zero_of_lt (-1) h),
    ← coeff_overpartitionPairSeries_mul_falseThetaVSeries]
  have heq := coeff_eq_sum_Icc_of_hasSum_neg_one k n (X_pow_dvd_vSeries (-1))
    (by simpa only [vProdSeries_neg_one] using hasSum_choose_mul_vSeries (-1) k)
  simpa only [coeff_vSeries] using heq.symm

/-- Nonnegativity of the alternating triangular-number sum of overpartition pairs. -/
theorem overpartitionPair_alternating_sum_nonneg (k n : ℕ) :
    0 ≤ -(overpartitionPairCount n : ℤ) +
      ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        (overpartitionPairCountInt ((n : ℤ) - triangularInt j + triangularInt k) +
          overpartitionPairCountInt
            ((n : ℤ) - triangularInt j + triangularInt ((k : ℤ) - 1))) := by
  rw [← coeff_overpartitionPairSeries_mul_falseThetaVSeries]
  exact coeff_overpartitionPairSeries_mul_falseThetaVSeries_nonneg k n

/-- Equivalence between the $v_j^-(n)$ inequality and the alternating overpartition-pair
inequality for all $k, n \in \mathbb{N}$. -/
theorem vCoeff_neg_one_ineq_iff_overpartitionPair (k n : ℕ) :
    (0 ≤ ∑' j : {j : ℕ // k ≤ j}, ((2 * (j : ℕ)).choose ((j : ℕ) - k) : ℤ) * vCoeff (-1) j n) ↔
      (0 ≤ -(overpartitionPairCount n : ℤ) +
        ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
          (overpartitionPairCountInt ((n : ℤ) - triangularInt j + triangularInt k) +
            overpartitionPairCountInt
              ((n : ℤ) - triangularInt j + triangularInt ((k : ℤ) - 1)))) := by
  rw [tsum_choose_mul_vCoeff_neg_one_eq_overpartitionPair]

/-! ### 4. Bipartition (`pod_{-2}`) inequalities and exact vs. literal comparison -/

/-- Expansion of the $n$-th coefficient of `podBipartitionSeries ℤ * falseThetaWSeries k` as an
alternating sum of $\mathrm{pod}_{-2}$ values with shift $2 T_j - k^2$. -/
theorem coeff_podBipartitionSeries_mul_falseThetaWSeries (k n : ℕ) :
    (podBipartitionSeries ℤ * falseThetaWSeries k).coeff n =
      ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        podBipartitionCountInt ((n : ℤ) - 2 * triangularInt j + (k : ℤ) ^ 2) := by
  rw [falseThetaWSeries_def,
    coeff_mul_alternating_mk (podBipartitionSeries ℤ) podBipartitionCountInt
      (fun t ↦ by simp) (fun z hz ↦ podBipartitionCountInt_of_neg hz)
      (fun r ↦ (r + k) * (r + k + 1) - k ^ 2) (pronicShift_ge k) n,
    ← (shiftSubtypeEquiv k).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [shiftSubtypeEquiv, Equiv.coe_fn_mk, Nat.sub_add_cancel j.2]
  congr 2
  have hle : k ^ 2 ≤ (j : ℕ) * ((j : ℕ) + 1) := by have := j.2; nlinarith
  rw [Nat.cast_sub hle, two_mul_triangularInt]; push_cast; ring

/-- Identity equating $\sum_{j=k}^\infty \binom{2j}{j-k} w_j^-(n)$ with the alternating
$\mathrm{pod}_{-2}$ sum shifted by $2 T_j - k^2$. -/
theorem tsum_choose_mul_wCoeff_neg_one_eq_podBipartition (k n : ℕ) :
    (∑' j : {j : ℕ // k ≤ j}, ((2 * (j : ℕ)).choose ((j : ℕ) - k) : ℤ) * wCoeff (-1) j n) =
      ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        podBipartitionCountInt ((n : ℤ) - 2 * triangularInt j + (k : ℤ) ^ 2) := by
  rw [tsum_subtype_choose_mul_eq_sum_Icc k n (fun _ h ↦ wCoeff_eq_zero_of_lt (-1) h),
    ← coeff_podBipartitionSeries_mul_falseThetaWSeries]
  have heq := coeff_eq_sum_Icc_of_hasSum_neg_one k n (X_pow_dvd_wSeries (-1))
    (by simpa only [wProdSeries_neg_one] using hasSum_choose_mul_wSeries (-1) k)
  simpa only [coeff_wSeries] using heq.symm

/-- Nonnegativity of the exact alternating $\mathrm{pod}_{-2}$ sum with shift $2 T_j - k^2$. -/
theorem podBipartition_alternating_sum_nonneg (k n : ℕ) :
    0 ≤ ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
      podBipartitionCountInt ((n : ℤ) - 2 * triangularInt j + (k : ℤ) ^ 2) := by
  rw [← coeff_podBipartitionSeries_mul_falseThetaWSeries]
  exact coeff_podBipartitionSeries_mul_falseThetaWSeries_nonneg k n

/-- Equivalence between the $w_j^-(n)$ inequality and the exact alternating $\mathrm{pod}_{-2}$
inequality with shift $2 T_j - k^2$ for all $k, n \in \mathbb{N}$. -/
theorem wCoeff_neg_one_ineq_iff_podBipartition (k n : ℕ) :
    (0 ≤ ∑' j : {j : ℕ // k ≤ j}, ((2 * (j : ℕ)).choose ((j : ℕ) - k) : ℤ) * wCoeff (-1) j n) ↔
      (0 ≤ ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        podBipartitionCountInt ((n : ℤ) - 2 * triangularInt j + (k : ℤ) ^ 2)) := by
  rw [tsum_choose_mul_wCoeff_neg_one_eq_podBipartition]

/-- Monotonicity of the integer-indexed bipartition count `podBipartitionCountInt`. -/
theorem podBipartitionCountInt_mono : Monotone podBipartitionCountInt := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := le_trans ha hab
    simp only [podBipartitionCountInt_def, ha, hb, ↓reduceIte]
    exact_mod_cast podBipartitionCount_mono (Int.toNat_le_toNat hab)
  · rw [podBipartitionCountInt_of_neg (not_le.mp ha)]
    exact podBipartitionCountInt_nonneg b

private lemma sum_range_two_mul_alternating (f : ℕ → ℤ) (M : ℕ) :
    ∑ r ∈ Finset.range (2 * M), (-1 : ℤ) ^ r * f r =
      ∑ i ∈ Finset.range M, (f (2 * i) - f (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    simp only [pow_succ, pow_mul, mul_neg, mul_one]; ring

/-- Nonnegativity of the literal $T_j$-shifted alternating $\mathrm{pod}_{-2}$ sum for all
$k, n \in \mathbb{N}$, proved by pairing consecutive terms and applying monotonicity of
$\mathrm{pod}_{-2}$. -/
theorem podBipartition_literal_alternating_sum_nonneg (k n : ℕ) :
    0 ≤ ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
      podBipartitionCountInt ((n : ℤ) - triangularInt j + (k : ℤ) ^ 2) := by
  rw [← (shiftSubtypeEquiv k).symm.tsum_eq]
  simp only [shiftSubtypeEquiv, Equiv.coe_fn_symm_mk, Nat.add_sub_cancel]
  let f : ℕ → ℤ := fun r ↦
    podBipartitionCountInt ((n : ℤ) - triangularInt ((r + k : ℕ) : ℤ) + (k : ℤ) ^ 2)
  change 0 ≤ ∑' r : ℕ, (-1 : ℤ) ^ r * f r
  let M : ℕ := n + k ^ 2 + 1
  rw [tsum_eq_sum (s := Finset.range (2 * M))]
  · rw [sum_range_two_mul_alternating]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h1 := two_mul_triangularInt ((2 * i + k : ℕ) : ℤ)
    have h2 := two_mul_triangularInt ((2 * i + 1 + k : ℕ) : ℤ)
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    push_cast at h1 h2
    have hmono := podBipartitionCountInt_mono (show
      (n : ℤ) - triangularInt ((2 * i + 1 + k : ℕ) : ℤ) + (k : ℤ) ^ 2 ≤
        (n : ℤ) - triangularInt ((2 * i + k : ℕ) : ℤ) + (k : ℤ) ^ 2 by
      push_cast; nlinarith)
    dsimp only [f]; linarith
  · intro r hr
    simp only [Finset.mem_range, not_lt] at hr
    have htri := two_mul_triangularInt ((r + k : ℕ) : ℤ)
    have hrM : (n : ℤ) + (k : ℤ) ^ 2 + 1 ≤ (r : ℤ) := by exact_mod_cast (show M ≤ r by omega)
    have hr1 : (1 : ℤ) ≤ (r : ℤ) := by
      have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      nlinarith
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    push_cast at htri
    have hneg : (n : ℤ) - triangularInt ((r + k : ℕ) : ℤ) + (k : ℤ) ^ 2 < 0 := by
      have hge : (r : ℤ) ≤ triangularInt ((r + k : ℕ) : ℤ) := by push_cast; nlinarith
      linarith
    simp only [f, podBipartitionCountInt_of_neg hneg, mul_zero]

/-- Logical equivalence between the $w_j^-(n)$ inequality and the literal $T_j$-shifted
$\mathrm{pod}_{-2}$ inequality for all $k, n \in \mathbb{N}$ (both inequalities hold). -/
theorem wCoeff_neg_one_ineq_iff_podBipartition_literal (k n : ℕ) :
    (0 ≤ ∑' j : {j : ℕ // k ≤ j}, ((2 * (j : ℕ)).choose ((j : ℕ) - k) : ℤ) * wCoeff (-1) j n) ↔
      (0 ≤ ∑' j : {j : ℕ // k ≤ j}, (-1 : ℤ) ^ ((j : ℕ) - k) *
        podBipartitionCountInt ((n : ℤ) - triangularInt j + (k : ℤ) ^ 2)) :=
  iff_of_true
    (tsum_choose_mul_wCoeff_neg_one_eq_podBipartition k n ▸
      podBipartition_alternating_sum_nonneg k n)
    (podBipartition_literal_alternating_sum_nonneg k n)

private lemma podBipartitionCount_one : podBipartitionCount 1 = 2 := by
  have hpod1 : Nat.Partition.podCount 1 = 1 := by
    rw [Nat.Partition.podCount_eq_sum_antidiagonal,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        (Nat.Partition.oddDistincts a).card *
          if Even b then Fintype.card (Nat.Partition (b / 2)) else 0),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.not_even_one, ↓reduceIte, mul_zero,
      zero_add, Even.zero, Nat.zero_div, Fintype.card_unique, mul_one]
    refine Finset.card_eq_one.mpr ⟨Nat.Partition.indiscrete 1, ?_⟩
    ext p
    simp only [Finset.mem_singleton, Nat.Partition.oddDistincts, Nat.Partition.odds,
      Nat.Partition.distincts, Nat.Partition.restricted, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.Partition.partition_one_parts]
    exact ⟨fun _ ↦ Subsingleton.elim p _,
      fun _ ↦ ⟨fun i hi ↦ (Multiset.mem_singleton.mp hi) ▸ Nat.not_even_one, by simp⟩⟩
  rw [podBipartitionCount_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, Nat.sub_self, Nat.Partition.podCount_zero, hpod1]

/-- Explicit counterexample at $(k, n) = (0, 1)$ showing that the literal $T_j$-shifted
alternating $\mathrm{pod}_{-2}$ sum evaluates to $1$ whereas
$\sum_{j=0}^\infty \binom{2j}{j} w_j^-(1) = 2$. -/
theorem podBipartition_literal_sum_ne_lhs :
    (∑' j : {j : ℕ // 0 ≤ j}, ((2 * (j : ℕ)).choose (j : ℕ) : ℤ) * wCoeff (-1) j 1) = 2 ∧
      (∑' j : {j : ℕ // 0 ≤ j},
        (-1 : ℤ) ^ (j : ℕ) *
          podBipartitionCountInt ((1 : ℤ) - triangularInt j + (0 : ℤ) ^ 2)) = 1 ∧
      (∑' j : {j : ℕ // 0 ≤ j}, ((2 * (j : ℕ)).choose (j : ℕ) : ℤ) * wCoeff (-1) j 1) ≠
        (∑' j : {j : ℕ // 0 ≤ j},
          (-1 : ℤ) ^ (j : ℕ) *
            podBipartitionCountInt ((1 : ℤ) - triangularInt j + (0 : ℤ) ^ 2)) := by
  have hlhs :
      (∑' j : {j : ℕ // 0 ≤ j}, ((2 * (j : ℕ)).choose (j : ℕ) : ℤ) * wCoeff (-1) j 1) = 2 := by
    have h := tsum_choose_mul_wCoeff_neg_one_eq_podBipartition 0 1
    simp only [Nat.sub_zero] at h
    rw [h, ← (shiftSubtypeEquiv 0).symm.tsum_eq]
    simp only [shiftSubtypeEquiv, Equiv.coe_fn_symm_mk, add_zero]
    rw [tsum_eq_single 0]
    · rw [show (-1 : ℤ) ^ (0 : ℕ) * podBipartitionCountInt
          (((1 : ℕ) : ℤ) - 2 * triangularInt ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) ^ 2) =
          podBipartitionCountInt ((1 : ℕ) : ℤ) by simp,
        podBipartitionCountInt_natCast, podBipartitionCount_one]
      norm_num
    · intro r hr
      have htri := two_mul_triangularInt (r : ℤ)
      have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
      have hneg : ((1 : ℕ) : ℤ) - 2 * triangularInt r + ((0 : ℕ) : ℤ) ^ 2 < 0 := by
        push_cast; nlinarith
      rw [podBipartitionCountInt_of_neg hneg, mul_zero]
  have hrhs :
      (∑' j : {j : ℕ // 0 ≤ j},
        (-1 : ℤ) ^ (j : ℕ) *
          podBipartitionCountInt ((1 : ℤ) - triangularInt j + (0 : ℤ) ^ 2)) = 1 := by
    rw [← (shiftSubtypeEquiv 0).symm.tsum_eq]
    simp only [shiftSubtypeEquiv, Equiv.coe_fn_symm_mk, add_zero]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have htri1 : triangularInt (1 : ℤ) = 1 := by simp [triangularInt_def]
      have hp0 : podBipartitionCountInt 0 = 1 := by
        rw [← Nat.cast_zero, podBipartitionCountInt_natCast, podBipartitionCount_zero]; norm_num
      have hp1 : podBipartitionCountInt 1 = 2 := by
        rw [← Nat.cast_one, podBipartitionCountInt_natCast, podBipartitionCount_one]; norm_num
      simp [htri1, hp0, hp1]
    · intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      have htri := two_mul_triangularInt (r : ℤ)
      have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hneg : (1 : ℤ) - triangularInt r + (0 : ℤ) ^ 2 < 0 := by nlinarith
      rw [podBipartitionCountInt_of_neg hneg, mul_zero]
  exact ⟨hlhs, hrhs, by omega⟩

/-! ### 5. Ramanujan $\varphi(-q)^2$ and $\psi(q)^2$ expansions ($j = 0$ specialization) -/

private lemma sq_rescale_neg_one_ramanujanPhi_mul_overpartitionPairSeries :
    (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) ^ 2 *
      overpartitionPairSeries ℤ = 1 := by
  refine eq_of_hasEvalAt_real_Ioo (δ := (1 / 2 : ℝ)) (by norm_num) fun q hqI ↦ ?_
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hqI.1.le]; linarith [hqI.2]
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_neg q ▸ hq)
  have hmul := ((hasEvalAt_rescale_neg_one_ramanujanPhi hq).pow 2).mul
    (hasEvalAt_overpartitionPairSeries hq)
  have hone :
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) ^ 2 *
        (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) ^ 2 = 1 := by
    field_simp [hne1, hne2]
  exact ⟨1, hone ▸ hmul, HasEvalAt.one q⟩

private lemma sq_ramanujanPsi_mul_wProdSeries_one :
    (PowerSeries.ramanujanPsi ℤ) ^ 2 * wProdSeries 1 = 1 := by
  refine eq_of_hasEvalAt_real_Ioo (δ := (1 / 2 : ℝ)) (by norm_num) fun q hqI ↦ ?_
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hqI.1.le]; linarith [hqI.2]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hmul := ((hasEvalAt_ramanujanPsi hq).pow 2).mul (hasEvalAt_wProdSeries 1 hq)
  have hone :
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) ^ 2 *
        (TauCeti.qPochhammerInf (((1 : ℤˣ) : ℝ) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) = 1 := by
    simp only [Units.val_one, Int.cast_one, one_mul]; field_simp [hne1, hne2]
  exact ⟨1, hone ▸ hmul, HasEvalAt.one q⟩

/-- Formal power series expansion of $\varphi(-X)^2$ in terms of `invCoeffB k 0` and
`falseThetaVSeries k`. -/
theorem hasSum_sq_rescale_neg_one_ramanujanPhi :
    HasSum (fun k : ℕ ↦ (-1 : ℤ⟦X⟧) ^ k * (invCoeffB k 0 : ℤ⟦X⟧) * falseThetaVSeries k)
      ((PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) ^ 2) := by
  let P : ℤ⟦X⟧ := (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) ^ 2
  have hv0 : vSeries (-1) 0 = 1 := by ext n; simp [PowerSeries.coeff_one]
  have h := (hasSum_invCoeffB_mul_vRhs_series (-1) 0).mul_left P
  rw [hv0, mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, vProdSeries_neg_one, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one]
  calc
    (-1 : ℤ⟦X⟧) ^ k * (invCoeffB k 0 : ℤ⟦X⟧) * falseThetaVSeries k
        = (-1 : ℤ⟦X⟧) ^ k * (invCoeffB k 0 : ℤ⟦X⟧) *
            ((P * overpartitionPairSeries ℤ) * falseThetaVSeries k) := by
          rw [sq_rescale_neg_one_ramanujanPhi_mul_overpartitionPairSeries, one_mul]
    _ = P * ((-1 : ℤ⟦X⟧) ^ k * (invCoeffB k 0 : ℤ⟦X⟧) *
          (overpartitionPairSeries ℤ * falseThetaVSeries k)) := by ring

/-- Formal power series expansion of $\psi(X)^2$ in terms of `invCoeffB k 0` and
`falseThetaWSeries k`. -/
theorem hasSum_sq_ramanujanPsi :
    HasSum (fun k : ℕ ↦ (invCoeffB k 0 : ℤ⟦X⟧) * falseThetaWSeries k)
      ((PowerSeries.ramanujanPsi ℤ) ^ 2) := by
  let Q : ℤ⟦X⟧ := (PowerSeries.ramanujanPsi ℤ) ^ 2
  have hw0 : wSeries 1 0 = 1 := by ext n; simp [PowerSeries.coeff_one]
  have h := (hasSum_invCoeffB_mul_wRhs_series 1 0).mul_left Q
  rw [hw0, mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Units.val_one, Int.cast_one, one_pow, one_mul]
  calc
    (invCoeffB k 0 : ℤ⟦X⟧) * falseThetaWSeries k
        = (invCoeffB k 0 : ℤ⟦X⟧) * ((Q * wProdSeries 1) * falseThetaWSeries k) := by
          rw [sq_ramanujanPsi_mul_wProdSeries_one, one_mul]
    _ = Q * ((invCoeffB k 0 : ℤ⟦X⟧) * (wProdSeries 1 * falseThetaWSeries k)) := by ring

section AnalyticThetaExpansions

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic `HasSum` expansion of
$\varphi(-q)^2 = \bigl(\sum_{k \in \mathbb{Z}} (-q)^{k^2}\bigr)^2$ on $\lVert q \rVert < 1$. -/
theorem hasSum_sq_tsum_neg_mul_pow_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (invCoeffB k 0 : 𝕜) *
        ((-1 : 𝕜) ^ (k + 1) + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ (j : ℕ) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2)))
      ((∑' k : ℤ, (-q) ^ (k.natAbs ^ 2)) ^ 2) := by
  rw [tsum_neg_mul_pow_sq_eq hq]
  let c : 𝕜 := (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) ^ 2
  have h := (hasSum_invCoeffB_mul_falseThetaV (-1) 0 hq).mul_left c
  rw [macMahonV_zero, mul_one] at h
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_neg q ▸ hq)
  have hcancel : c * (TauCeti.qPochhammerInf (-q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) = 1 := by
    dsimp only [c]; field_simp [hne1, hne2]
  refine h.congr_fun fun k ↦ ?_
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_mul]
  have htsum :
      (-1 : 𝕜) ^ k * ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ ((j : ℕ) - k) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2) =
        ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ (j : ℕ) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le j.2]
  calc
    (invCoeffB k 0 : 𝕜) *
        ((-1 : 𝕜) ^ (k + 1) + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ (j : ℕ) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2))
        = (c * (TauCeti.qPochhammerInf (-q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2)) *
            ((invCoeffB k 0 : 𝕜) * ((-1 : 𝕜) ^ k * (-1) +
              (1 + q ^ k) * ((-1 : 𝕜) ^ k * ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
                q ^ ((l : ℕ) * ((l : ℕ) + 1) / 2 - k * (k + 1) / 2)))) := by
          rw [hcancel, one_mul, htsum, pow_succ]
    _ = c * ((-1 : 𝕜) ^ k * (invCoeffB k 0 : 𝕜) *
          (TauCeti.qPochhammerInf (-q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2 *
            (-1 + (1 + q ^ k) * ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
              q ^ ((l : ℕ) * ((l : ℕ) + 1) / 2 - k * (k + 1) / 2)))) := by ring

/-- Analytic `tsum` expansion of $\varphi(-q)^2$ on $\lVert q \rVert < 1$. -/
theorem sq_tsum_neg_mul_pow_sq_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, (-q) ^ (k.natAbs ^ 2)) ^ 2 =
      ∑' k : ℕ, (invCoeffB k 0 : 𝕜) *
        ((-1 : 𝕜) ^ (k + 1) + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ (j : ℕ) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2)) :=
  (hasSum_sq_tsum_neg_mul_pow_sq hq).tsum_eq.symm

/-- Analytic `HasSum` expansion of $\psi(q)^2 = \bigl(\sum_{k=0}^\infty q^{k(k+1)/2}\bigr)^2$ on
$\lVert q \rVert < 1$. -/
theorem hasSum_sq_tsum_pow_tri {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (invCoeffB k 0 : 𝕜) *
        ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ ((j : ℕ) - k) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2))
      ((∑' k : ℕ, q ^ (k * (k + 1) / 2)) ^ 2) := by
  rw [tsum_ramanujanPsi_eq hq]
  let c : 𝕜 := (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) ^ 2
  have h := (hasSum_invCoeffB_mul_falseThetaW 1 0 hq).mul_left c
  rw [macMahonW_zero, mul_one] at h
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hcancel :
      c * (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) =
        1 := by dsimp only [c]; field_simp [hne1, hne2]
  refine h.congr_fun fun k ↦ ?_
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Units.val_one, Int.cast_one, one_pow, one_mul]
  calc
    (invCoeffB k 0 : 𝕜) * ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ ((j : ℕ) - k) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2)
        = (c * (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2)) *
            ((invCoeffB k 0 : 𝕜) * ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
              q ^ ((l : ℕ) * ((l : ℕ) + 1) - k ^ 2)) := by rw [hcancel, one_mul]
    _ = c * ((invCoeffB k 0 : 𝕜) *
          (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
            ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
              q ^ ((l : ℕ) * ((l : ℕ) + 1) - k ^ 2))) := by ring

/-- Analytic `tsum` expansion of $\psi(q)^2$ on $\lVert q \rVert < 1$. -/
theorem sq_tsum_pow_tri_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, q ^ (k * (k + 1) / 2)) ^ 2 =
      ∑' k : ℕ, (invCoeffB k 0 : 𝕜) *
        ∑' j : {j : ℕ // k ≤ j}, (-1 : 𝕜) ^ ((j : ℕ) - k) *
          q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2) :=
  (hasSum_sq_tsum_pow_tri hq).tsum_eq.symm

end AnalyticThetaExpansions

/-! ### 6. Combinatorial coefficient interpretations for $\varphi(-X)^2$ and $\psi(X)^2$ -/

private lemma coeff_sq_eq_card_filter_sum {α : Type*} (F : ℤ⟦X⟧) (s : Finset α)
    (g : α → ℕ) (n : ℕ) (hF : ∀ m ≤ n, F.coeff m = ((s.filter fun a ↦ g a = m).card : ℤ)) :
    (F ^ 2).coeff n = (((s ×ˢ s).filter fun p ↦ g p.1 + g p.2 = n).card : ℤ) := by
  classical
  rw [sq, PowerSeries.coeff_mul]
  have hsum :
      (∑ x ∈ Finset.antidiagonal n, F.coeff x.1 * F.coeff x.2) =
      ∑ x ∈ Finset.antidiagonal n,
        ((((s ×ˢ s).filter fun p ↦ g p.1 + g p.2 = n).filter
          fun p ↦ (g p.1, g p.2) = x).card : ℤ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxsum := Finset.mem_antidiagonal.mp hx
    rw [hF x.1 (by omega), hF x.2 (by omega)]
    norm_cast
    rw [← Finset.card_product]
    congr 1; ext p
    simp only [Finset.mem_product, Finset.mem_filter, Prod.ext_iff]
    exact ⟨fun ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩ ↦ ⟨⟨⟨hp1, hp2⟩, by omega⟩, h1, h2⟩,
      fun ⟨⟨⟨hp1, hp2⟩, _⟩, h1, h2⟩ ↦ ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩⟩
  rw [hsum]
  norm_cast
  refine (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans ?_
  congr 1
  rw [Finset.filter_eq_self]
  intro p hp
  exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2

/-- Combinatorial interpretation of the $n$-th coefficient of $\varphi(-X)^2$ as $(-1)^n$ times
the number of ordered representations of $n$ as a sum of two integer squares. -/
theorem coeff_sq_rescale_neg_one_ramanujanPhi (n : ℕ) :
    ((PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) ^ 2).coeff n =
      (-1 : ℤ) ^ n *
        (((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
          fun p ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).card : ℤ) := by
  rw [← map_pow, PowerSeries.coeff_rescale]
  congr 1
  have hphi : ∀ m ≤ n, (PowerSeries.ramanujanPhi ℤ).coeff m =
      (((Finset.Icc (-(n : ℤ)) n).filter fun a ↦ a.natAbs ^ 2 = m).card : ℤ) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have hset : ((Finset.Icc (-(n : ℤ)) n).filter fun a ↦ a.natAbs ^ 2 = 0) = {0} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton,
          sq_eq_zero_iff, Int.natAbs_eq_zero]
        exact ⟨fun h ↦ h.2, fun h ↦ h ▸ ⟨⟨by omega, by omega⟩, rfl⟩⟩
      rw [PowerSeries.coeff_ramanujanPhi_zero, hset, Finset.card_singleton, Nat.cast_one]
    · by_cases hsq : IsSquare m
      · rcases hsq with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hm0 hr
        have hrn : r ≤ n := by nlinarith
        have hset : ((Finset.Icc (-(n : ℤ)) n).filter fun a ↦ a.natAbs ^ 2 = m) =
            {(r : ℤ), -(r : ℤ)} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ha ↦ ?_, ?_⟩
          · have ha2 : a ^ 2 = (r : ℤ) ^ 2 := by
              rw [← Int.natAbs_sq]
              exact_mod_cast (by rw [ha.2, hr, sq] : a.natAbs ^ 2 = r ^ 2)
            exact sq_eq_sq_iff_eq_or_eq_neg.mp ha2
          · rintro (rfl | rfl) <;>
              exact ⟨⟨by omega, by omega⟩, by simp [hr, sq]⟩
        rw [show m = r ^ 2 by rw [hr, sq], PowerSeries.coeff_ramanujanPhi_sq ℤ hr0,
          show (r ^ 2 : ℕ) = m by rw [hr, sq], hset, Finset.card_pair (by omega)]
        norm_num
      · have hemp : ((Finset.Icc (-(n : ℤ)) n).filter fun a ↦ a.natAbs ^ 2 = m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact fun a _ ha ↦ hsq ⟨a.natAbs, by rw [← ha, sq]⟩
        rw [PowerSeries.coeff_ramanujanPhi_eq_zero ℤ hsq, hemp, Finset.card_empty, Nat.cast_zero]
  rw [coeff_sq_eq_card_filter_sum (PowerSeries.ramanujanPhi ℤ) (Finset.Icc (-(n : ℤ)) n)
    (fun a ↦ a.natAbs ^ 2) n hphi]
  congr 2; ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h; rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2]; exact_mod_cast h
  · intro h; rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2] at h; exact_mod_cast h

/-- Combinatorial interpretation of the $n$-th coefficient of $\psi(X)^2$ as the number of
ordered representations of $n$ as a sum of two triangular numbers. -/
theorem coeff_sq_ramanujanPsi (n : ℕ) :
    ((PowerSeries.ramanujanPsi ℤ) ^ 2).coeff n =
      (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun p ↦ p.1 * (p.1 + 1) / 2 + p.2 * (p.2 + 1) / 2 = n).card : ℤ) := by
  refine coeff_sq_eq_card_filter_sum (PowerSeries.ramanujanPsi ℤ) (Finset.range (n + 1))
    (fun a ↦ a * (a + 1) / 2) n fun m hm ↦ ?_
  have htri_inj : Function.Injective (fun a : ℕ ↦ a * (a + 1) / 2) :=
    (strictMono_nat_of_lt_succ fun a ↦ by
      have h1 : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
      have h2 : 2 * ((a + 1) * (a + 1 + 1) / 2) = (a + 1) * (a + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (a + 1)).two_dvd
      nlinarith).injective
  by_cases hex : ∃ k : ℕ, k * (k + 1) / 2 = m
  · rcases hex with ⟨k, hk⟩
    have hkn : k ≤ n := by
      have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      nlinarith
    have hset : ((Finset.range (n + 1)).filter fun a ↦ a * (a + 1) / 2 = m) = {k} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ha ↦ htri_inj (ha.2.trans hk.symm), fun ha ↦ ha ▸ ⟨by omega, hk⟩⟩
    rw [← hk, PowerSeries.coeff_ramanujanPsi_tri, hk, hset, Finset.card_singleton, Nat.cast_one]
  · push Not at hex
    have hemp : ((Finset.range (n + 1)).filter fun a ↦ a * (a + 1) / 2 = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact fun a _ ↦ hex a
    rw [PowerSeries.coeff_ramanujanPsi_eq_zero ℤ hex, hemp, Finset.card_empty, Nat.cast_zero]

end Papers.arxiv_2512_00978
