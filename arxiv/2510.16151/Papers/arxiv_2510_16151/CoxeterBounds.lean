module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151v1,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16151.Defs
public import Papers.arxiv_2510_16151.RatioBound
public import Papers.arxiv_2510_16151.LovaszTheta
public import Papers.arxiv_2510_16151.HaemersRank
public import Papers.arxiv_2510_16151.Coxeter

/-!
# Capacity Bounds, Minor Polynomials, and Shannon Polynomials of the Coxeter Graph

Exact `k`-independence numbers `α_1 = 12`, `α_2 = 7`, `α_3 = 4`, `α_4 = 1`, exact capacities
`Θ(C^k) = ϑ(C^k)` for `k = 2, 3, 4`, the Kavi–Newman threshold `√2 - 1` (Example 3.7),
minor polynomials `f_1, f_2, f_3, g_3, f_4` (Example 3.1, Table 2, Figure 3), and the greedy
Shannon polynomials `s_1, s_2, s_3, s_4` (Example 4.6) of the `28`-vertex Coxeter graph.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2510_16151

/-! ### 1. Spectrum Indexing and Witness Independent Sets -/

section CoxeterSpectralHelpers

/-- Canonical index of the `k`-th distinct eigenvalue of `coxeterGraph` (`k = 0..4`). -/
@[nolint defsWithUnderscore]
noncomputable def cIdx (k : Fin 5) : Fin (numDistinctEigenvalues coxeterGraph) :=
  k.cast coxeterGraph_numDistinctEigenvalues.symm

private lemma cIdx_surj (j : Fin (numDistinctEigenvalues coxeterGraph)) :
    ∃ k : Fin 5, j = cIdx k :=
  ⟨j.cast coxeterGraph_numDistinctEigenvalues, Fin.ext rfl⟩

private lemma cIdx_inj {a b : Fin 5} (h : cIdx a = cIdx b) : a = b :=
  Fin.ext (by simpa [cIdx] using congrArg Fin.val h)

private lemma coxeter_distinctEig_at (k : Fin 5) :
    distinctEigenvalues coxeterGraph (cIdx k) =
      if k.val = 0 then 3
      else if k.val = 1 then 2
      else if k.val = 2 then Real.sqrt 2 - 1
      else if k.val = 3 then -1
      else -1 - Real.sqrt 2 := by
  have h := coxeterGraph_distinctEigenvalues (cIdx k)
  change distinctEigenvalues coxeterGraph (cIdx k) =
    ![3, 2, Real.sqrt 2 - 1, -1, -1 - Real.sqrt 2] k at h
  rw [h]
  fin_cases k <;> rfl

private lemma coxeter_eig0 :
    distinctEigenvalues coxeterGraph (cIdx 0) = 3 :=
  coxeter_distinctEig_at 0

private lemma coxeter_eig1 :
    distinctEigenvalues coxeterGraph (cIdx 1) = 2 :=
  coxeter_distinctEig_at 1

private lemma coxeter_eig2 :
    distinctEigenvalues coxeterGraph (cIdx 2) = Real.sqrt 2 - 1 :=
  coxeter_distinctEig_at 2

private lemma coxeter_eig3 :
    distinctEigenvalues coxeterGraph (cIdx 3) = -1 :=
  coxeter_distinctEig_at 3

private lemma coxeter_eig4 :
    distinctEigenvalues coxeterGraph (cIdx 4) = -1 - Real.sqrt 2 :=
  coxeter_distinctEig_at 4

private lemma coxeter_mult_at (k : Fin 5) :
    coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph (cIdx k)) =
      match k.val with
      | 0 => 1
      | 1 => 8
      | 2 => 6
      | 3 => 7
      | _ => 6 := by
  fin_cases k
  · simpa [coxeter_eig0] using coxeterGraph_eigenvalueMultiplicity_three
  · simpa [coxeter_eig1] using coxeterGraph_eigenvalueMultiplicity_two
  · simpa [coxeter_eig2] using coxeterGraph_eigenvalueMultiplicity_sqrt2_sub_one
  · simpa [coxeter_eig3] using coxeterGraph_eigenvalueMultiplicity_neg_one
  · simpa [coxeter_eig4] using coxeterGraph_eigenvalueMultiplicity_neg_one_sub_sqrt2

private lemma sqrt2_gt_one_lt_three_halves : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma edist_gt_one_of_not_adj {u v : Fin 7 × Fin 4}
    (hne : u ≠ v) (hadj : ¬ coxeterGraph.Adj u v) : (1 : ℕ∞) < coxeterGraph.edist u v := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨p, hp⟩ := coxeterGraph_connected.exists_walk_length_eq_edist u v
  have hlen : p.length ≤ 1 := by exact_mod_cast hp ▸ hle
  cases p with
  | nil => exact hne rfl
  | cons h1 q =>
    cases q with
    | nil => exact hadj h1
    | cons _ _ => simp at hlen

private lemma edist_gt_two_of_no_walk2 {u v : Fin 7 × Fin 4}
    (hne : u ≠ v) (h1 : ¬ coxeterGraph.Adj u v)
    (h2 : ∀ w : Fin 7 × Fin 4, ¬ (coxeterGraph.Adj u w ∧ coxeterGraph.Adj w v)) :
    (2 : ℕ∞) < coxeterGraph.edist u v := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨p, hp⟩ := coxeterGraph_connected.exists_walk_length_eq_edist u v
  have hlen : p.length ≤ 2 := by exact_mod_cast hp ▸ hle
  cases p with
  | nil => exact hne rfl
  | cons ha q1 =>
    cases q1 with
    | nil => exact h1 ha
    | cons hb q2 =>
      cases q2 with
      | nil => exact h2 _ ⟨ha, hb⟩
      | cons _ _ => simp at hlen

private lemma edist_gt_three_of_no_walk3 {u v : Fin 7 × Fin 4}
    (hne : u ≠ v) (h1 : ¬ coxeterGraph.Adj u v)
    (h2 : ∀ w : Fin 7 × Fin 4, ¬ (coxeterGraph.Adj u w ∧ coxeterGraph.Adj w v))
    (h3 : ∀ w1 : Fin 7 × Fin 4, coxeterGraph.Adj u w1 →
      ∀ w2 : Fin 7 × Fin 4, coxeterGraph.Adj w1 w2 → ¬ coxeterGraph.Adj w2 v) :
    (3 : ℕ∞) < coxeterGraph.edist u v := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨p, hp⟩ := coxeterGraph_connected.exists_walk_length_eq_edist u v
  have hlen : p.length ≤ 3 := by exact_mod_cast hp ▸ hle
  cases p with
  | nil => exact hne rfl
  | cons ha q1 =>
    cases q1 with
    | nil => exact h1 ha
    | cons hb q2 =>
      cases q2 with
      | nil => exact h2 _ ⟨ha, hb⟩
      | cons hc q3 =>
        cases q3 with
        | nil => exact h3 _ ha _ hb hc
        | cons _ _ => dsimp [SimpleGraph.Walk.length] at hlen; omega

end CoxeterSpectralHelpers

/-! ### 2. Independence Numbers and Power Capacities (Examples 3.1 and 3.7) -/

section CoxeterPowerBounds

/-- Explicit `12`-element independent set of `coxeterGraph`. -/
@[nolint defsWithUnderscore]
def coxeterIndepSetOne : Finset (Fin 7 × Fin 4) :=
  {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0),
    (2, 2), (3, 3), (4, 0), (4, 1), (5, 3), (6, 3)}

private lemma coxeterIndepSetOne_card : coxeterIndepSetOne.card = 12 := by decide

private lemma coxeterIndepSetOne_nadj :
    ∀ u ∈ coxeterIndepSetOne, ∀ v ∈ coxeterIndepSetOne, ¬ coxeterGraph.Adj u v := by
  decide

/-- Hoffman ratio bound `H_1 = 28*(1 + √2)/(4 + √2) = 4 + 6√2 < 13` and exact `α_1(C) = 12`. -/
theorem coxeterGraph_indepNum_one_and_hoffman :
    coxeterGraph.distIndepNum 1 = 12 ∧
      hoffmanRatioBound 28 3 (-1 - Real.sqrt 2) = 4 + 6 * Real.sqrt 2 ∧
      coxeterGraph.shannonCapacity ≤ 4 + 6 * Real.sqrt 2 ∧
      coxeterGraph.shannonCapacity < 13 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h32⟩ := sqrt2_gt_one_lt_three_halves
  have hhoff : hoffmanRatioBound 28 3 (-1 - Real.sqrt 2) = 4 + 6 * Real.sqrt 2 := by
    rw [hoffmanRatioBound_def]
    have hden : (3 : ℝ) - (-1 - Real.sqrt 2) ≠ 0 := by nlinarith
    rw [div_eq_iff hden]
    linear_combination -6 * hsq
  have hind : SimpleGraph.IsDistIndepSet coxeterGraph 1 coxeterIndepSetOne := by
    rw [SimpleGraph.isDistIndepSet_iff]
    intro u hu v hv hne
    exact edist_gt_one_of_not_adj hne (coxeterIndepSetOne_nadj u hu v hv)
  have h12_le : 12 ≤ coxeterGraph.distIndepNum 1 :=
    coxeterIndepSetOne_card ▸ hind.card_le_distIndepNum
  have hsha : coxeterGraph.shannonCapacity ≤ 4 + 6 * Real.sqrt 2 := by
    have h := coro_Sha_Hoff_one coxeterGraph_isRegularOfDegree (by norm_num)
    have hlast : distinctEigenvalues coxeterGraph ⟨numDistinctEigenvalues coxeterGraph - 1,
        Nat.sub_lt (one_le_numDistinctEigenvalues coxeterGraph) one_pos⟩ =
        -1 - Real.sqrt 2 := by
      rw [show (⟨numDistinctEigenvalues coxeterGraph - 1,
        Nat.sub_lt (one_le_numDistinctEigenvalues coxeterGraph) one_pos⟩ :
          Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 4 from
        Fin.ext (by simp [cIdx, coxeterGraph_numDistinctEigenvalues])]
      exact coxeter_eig4
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    norm_num at h
    rw [hlast, hhoff] at h
    exact h
  have hlt13 : coxeterGraph.shannonCapacity < 13 := by linarith
  have hle12 : coxeterGraph.distIndepNum 1 ≤ 12 := by
    have hle : (coxeterGraph.distIndepNum 1 : ℝ) ≤ coxeterGraph.shannonCapacity := by
      rw [SimpleGraph.distIndepNum_one]
      exact coxeterGraph.indepNum_le_shannonCapacity
    have hnat : (coxeterGraph.distIndepNum 1 : ℝ) < 13 := hle.trans_lt hlt13
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
  exact ⟨le_antisymm hle12 h12_le, hhoff, hsha, hlt13⟩

/-- Explicit `1`-minor polynomial `f_1(x) = (4 + √2)⁻¹ * (x + 1 + √2)` of `coxeterGraph`
(Table 2 and Figure 3). -/
@[nolint defsWithUnderscore]
noncomputable def coxeterMinorPolyOne : ℝ[X] :=
  minorPolyOne 3 (-1 - Real.sqrt 2)

/-- **Coxeter `1`-minor polynomial (Table 2, Figure 3)**: `coxeterMinorPolyOne` is a `1`-minor
polynomial of `coxeterGraph` with trace `4 + 6√2` and exact spectral-node evaluations matching
Table 2. -/
theorem coxeterMinorPolyOne_spec :
    IsMinorPolynomial coxeterGraph 1 coxeterMinorPolyOne ∧
      minorPolyTrace coxeterGraph coxeterMinorPolyOne = 4 + 6 * Real.sqrt 2 ∧
      coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 0)) = 1 ∧
      coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 1)) =
        (10 + Real.sqrt 2) / 14 ∧
      coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 2)) =
        (4 * Real.sqrt 2 - 2) / 7 ∧
      coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 3)) =
        (2 * Real.sqrt 2 - 1) / 7 ∧
      coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 4)) = 0 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  obtain ⟨h1, h32⟩ := sqrt2_gt_one_lt_three_halves
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : (⟨numDistinctEigenvalues coxeterGraph - 1,
      Nat.sub_lt (one_le_numDistinctEigenvalues coxeterGraph) one_pos⟩ :
      Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 4 :=
    Fin.ext (by simp [cIdx, coxeterGraph_numDistinctEigenvalues])
  have hmp1 := isMinorPolynomial_one coxeterGraph_isRegularOfDegree (by norm_num)
  rw [hlast, coxeter_eig4, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hmp1
  norm_num at hmp1
  have htr : minorPolyTrace coxeterGraph coxeterMinorPolyOne = 4 + 6 * Real.sqrt 2 := by
    rw [coxeterMinorPolyOne, hmp1.2, coxeterGraph_indepNum_one_and_hoffman.2.1]
  have hden : (3 : ℝ) - (-1 - Real.sqrt 2) ≠ 0 := by linarith
  have he0 : coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 0)) = 1 := by
    rw [coxeter_eig0, coxeterMinorPolyOne, eval_minorPolyOne, div_self hden]
  have he1 : coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 1)) =
      (10 + Real.sqrt 2) / 14 := by
    rw [coxeter_eig1, coxeterMinorPolyOne, eval_minorPolyOne, div_eq_div_iff hden (by norm_num)]
    linear_combination -hsq
  have he2 : coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 2)) =
      (4 * Real.sqrt 2 - 2) / 7 := by
    rw [coxeter_eig2, coxeterMinorPolyOne, eval_minorPolyOne, div_eq_div_iff hden (by norm_num)]
    linear_combination -4 * hsq
  have he3 : coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 3)) =
      (2 * Real.sqrt 2 - 1) / 7 := by
    rw [coxeter_eig3, coxeterMinorPolyOne, eval_minorPolyOne, div_eq_div_iff hden (by norm_num)]
    linear_combination -2 * hsq
  have he4 : coxeterMinorPolyOne.eval (distinctEigenvalues coxeterGraph (cIdx 4)) = 0 := by
    rw [coxeter_eig4, coxeterMinorPolyOne, eval_minorPolyOne, sub_self, zero_div]
  exact ⟨hmp1.1, htr, he0, he1, he2, he3, he4⟩

/-- Explicit `7`-element `2`-distance independent set of `coxeterGraph`. -/
@[nolint defsWithUnderscore]
def coxeterIndepSetTwo : Finset (Fin 7 × Fin 4) :=
  {(0, 0), (1, 1), (2, 1), (3, 0), (4, 2), (5, 3), (6, 2)}

private lemma coxeterIndepSetTwo_card : coxeterIndepSetTwo.card = 7 := by decide

private lemma coxeterIndepSetTwo_no_walk2 :
    ∀ u ∈ coxeterIndepSetTwo, ∀ v ∈ coxeterIndepSetTwo, u ≠ v →
      ¬ coxeterGraph.Adj u v ∧
        ∀ w : Fin 7 × Fin 4, ¬ (coxeterGraph.Adj u w ∧ coxeterGraph.Adj w v) := by
  decide

/-- `2`-distance independence number and capacity of `coxeterGraph` (Example 3.7):
`α_2(C) = Θ(C^2) = ϑ(C^2) = 7`. -/
theorem coxeterGraph_square_capacity :
    coxeterGraph.distIndepNum 2 = 7 ∧
      (coxeterGraph.graphPower 2).shannonCapacity = 7 ∧
      (coxeterGraph.graphPower 2).lovaszTheta = 7 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  obtain ⟨h1, h32⟩ := sqrt2_gt_one_lt_three_halves
  have hi_le : distinctEigenvalues coxeterGraph (cIdx 3) ≤ -1 := by
    rw [coxeter_eig3]
  have hmin : ∀ j : Fin (numDistinctEigenvalues coxeterGraph),
      distinctEigenvalues coxeterGraph j ≤ -1 → cIdx 3 ≤ j := by
    intro j hj
    obtain ⟨k, rfl⟩ := cIdx_surj j
    rw [coxeter_distinctEig_at] at hj
    fin_cases k <;> norm_num at hj <;>
      first | linarith | exact le_rfl | simp [cIdx, Fin.le_def]
  have hratio2 : ratioBoundTwo 28 3 (-1) (Real.sqrt 2 - 1) = 7 := by
    rw [ratioBoundTwo_def]
    have hden : ((3 : ℝ) - (-1)) * ((3 : ℝ) - (Real.sqrt 2 - 1)) ≠ 0 :=
      mul_ne_zero (by norm_num) (by linarith)
    rw [div_eq_iff hden]; ring
  have hind2 : SimpleGraph.IsDistIndepSet coxeterGraph 2 coxeterIndepSetTwo := by
    rw [SimpleGraph.isDistIndepSet_iff]
    intro u hu v hv hne
    obtain ⟨h1', h2'⟩ := coxeterIndepSetTwo_no_walk2 u hu v hv hne
    exact edist_gt_two_of_no_walk2 hne h1' h2'
  have h7_le : 7 ≤ coxeterGraph.distIndepNum 2 := by
    calc 7 = coxeterIndepSetTwo.card := coxeterIndepSetTwo_card.symm
      _ ≤ coxeterGraph.distIndepNum 2 := hind2.card_le_distIndepNum
  have hd3 : 3 ≤ numDistinctEigenvalues coxeterGraph := by
    rw [coxeterGraph_numDistinctEigenvalues]; decide
  have hmp := isMinorPolynomial_two coxeterGraph_connected coxeterGraph_isRegularOfDegree
    hd3 (cIdx 3) hi_le hmin
  have hiprev : (⟨(cIdx 3).val - 1, Nat.sub_lt_of_lt (cIdx 3).isLt⟩ :
      Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 2 := Fin.ext (by simp [cIdx])
  have htr : minorPolyTrace coxeterGraph
      (minorPolyTwo 3 (Real.sqrt 2 - 1) (-1)) = 7 := by
    have ht := hmp.2.2
    rw [hiprev, coxeter_eig2, coxeter_eig3, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at ht
    norm_num at ht
    rw [ht, hratio2]
  have hsnd := distIndepNum_le_shannonCapacity_le_lovaszTheta_le_minorPolyTrace
    coxeterGraph_isRegularOfDegree (coxeterGraph_isPartiallyWalkRegular 2)
    ((isMinorPolynomial_def _ _ _).mp hmp.2.1).1
  rw [hiprev, coxeter_eig2, coxeter_eig3] at hsnd
  norm_num [hratio2] at hsnd
  rw [htr] at hsnd
  have h7R : (7 : ℝ) ≤ (coxeterGraph.distIndepNum 2 : ℝ) := by exact_mod_cast h7_le
  have hα_real : (coxeterGraph.distIndepNum 2 : ℝ) = 7 := by linarith
  have hα : coxeterGraph.distIndepNum 2 = 7 := by exact_mod_cast hα_real
  have hΘ : (coxeterGraph.graphPower 2).shannonCapacity = 7 := by linarith
  have hϑ : (coxeterGraph.graphPower 2).lovaszTheta = 7 := by linarith
  exact ⟨hα, hΘ, hϑ⟩

/-- Explicit `2`-minor polynomial `f_2(x) = ((3 - (√2 - 1)) * 4)⁻¹ * (x - (√2 - 1)) * (x + 1)`
of `coxeterGraph` (Table 2 and Figure 3). -/
@[nolint defsWithUnderscore]
noncomputable def coxeterMinorPolyTwo : ℝ[X] :=
  minorPolyTwo 3 (Real.sqrt 2 - 1) (-1)

/-- **Coxeter `2`-minor polynomial (Table 2, Figure 3)**: `coxeterMinorPolyTwo` is a `2`-minor
polynomial of `coxeterGraph` with trace `7` and exact spectral-node evaluations matching
Table 2. -/
theorem coxeterMinorPolyTwo_spec :
    IsMinorPolynomial coxeterGraph 2 coxeterMinorPolyTwo ∧
      minorPolyTrace coxeterGraph coxeterMinorPolyTwo = 7 ∧
      coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 0)) = 1 ∧
      coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 1)) =
        (30 - 3 * Real.sqrt 2) / 56 ∧
      coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 2)) = 0 ∧
      coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 3)) = 0 ∧
      coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 4)) =
        (4 + Real.sqrt 2) / 14 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  obtain ⟨h1, h32⟩ := sqrt2_gt_one_lt_three_halves
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hi_le : distinctEigenvalues coxeterGraph (cIdx 3) ≤ -1 := by rw [coxeter_eig3]
  have hmin : ∀ j : Fin (numDistinctEigenvalues coxeterGraph),
      distinctEigenvalues coxeterGraph j ≤ -1 → cIdx 3 ≤ j := by
    intro j hj; obtain ⟨k, rfl⟩ := cIdx_surj j; rw [coxeter_distinctEig_at] at hj
    fin_cases k <;> norm_num at hj <;> first | linarith | exact le_rfl | simp [cIdx, Fin.le_def]
  have hd3 : 3 ≤ numDistinctEigenvalues coxeterGraph := by
    rw [coxeterGraph_numDistinctEigenvalues]; decide
  have hiprev : (⟨(cIdx 3).val - 1, Nat.sub_lt_of_lt (cIdx 3).isLt⟩ :
      Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 2 := Fin.ext (by simp [cIdx])
  have hmp2 := isMinorPolynomial_two coxeterGraph_connected coxeterGraph_isRegularOfDegree
    hd3 (cIdx 3) hi_le hmin
  dsimp only at hmp2
  rw [hiprev, coxeter_eig2, coxeter_eig3, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hmp2
  norm_num at hmp2
  have hden : ((3 : ℝ) - (Real.sqrt 2 - 1)) * ((3 : ℝ) - (-1)) ≠ 0 :=
    mul_ne_zero (by linarith) (by norm_num)
  have hratio2 : ratioBoundTwo 28 3 (-1) (Real.sqrt 2 - 1) = 7 := by
    rw [ratioBoundTwo_def]
    have hden' : ((3 : ℝ) - (-1)) * ((3 : ℝ) - (Real.sqrt 2 - 1)) ≠ 0 := by linarith
    rw [div_eq_iff hden']; ring
  have htr : minorPolyTrace coxeterGraph coxeterMinorPolyTwo = 7 := by
    rw [coxeterMinorPolyTwo, hmp2.2.2, hratio2]
  have he0 : coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 0)) = 1 := by
    rw [coxeter_eig0, coxeterMinorPolyTwo, eval_minorPolyTwo, div_self hden]
  have he1 : coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 1)) =
      (30 - 3 * Real.sqrt 2) / 56 := by
    rw [coxeter_eig1, coxeterMinorPolyTwo, eval_minorPolyTwo, div_eq_div_iff hden (by norm_num)]
    linear_combination -12 * hsq
  have he2 : coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 2)) = 0 := by
    rw [coxeter_eig2, coxeterMinorPolyTwo, eval_minorPolyTwo, sub_self, zero_mul, zero_div]
  have he3 : coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 3)) = 0 := by
    rw [coxeter_eig3, coxeterMinorPolyTwo, eval_minorPolyTwo, sub_self, mul_zero, zero_div]
  have he4 : coxeterMinorPolyTwo.eval (distinctEigenvalues coxeterGraph (cIdx 4)) =
      (4 + Real.sqrt 2) / 14 := by
    rw [coxeter_eig4, coxeterMinorPolyTwo, eval_minorPolyTwo, div_eq_div_iff hden (by norm_num)]
    ring_nf; rw [hsq]; norm_num
  exact ⟨hmp2.2.1, htr, he0, he1, he2, he3, he4⟩

/-- Explicit `4`-element `3`-distance independent set of `coxeterGraph`. -/
@[nolint defsWithUnderscore]
def coxeterIndepSetThree : Finset (Fin 7 × Fin 4) :=
  {(0, 0), (2, 2), (3, 1), (4, 3)}

private lemma coxeterIndepSetThree_card : coxeterIndepSetThree.card = 4 := by decide

private lemma coxeterIndepSetThree_no_walk3 :
    ∀ u ∈ coxeterIndepSetThree, ∀ v ∈ coxeterIndepSetThree, u ≠ v →
      ¬ coxeterGraph.Adj u v ∧
        (∀ w : Fin 7 × Fin 4, ¬ (coxeterGraph.Adj u w ∧ coxeterGraph.Adj w v)) ∧
        (∀ w1 : Fin 7 × Fin 4, coxeterGraph.Adj u w1 →
          ∀ w2 : Fin 7 × Fin 4, coxeterGraph.Adj w1 w2 → ¬ coxeterGraph.Adj w2 v) := by
  decide

/-- Kavi–Newman threshold of `coxeterGraph` (`δ = 3, n_t = 0`) equals `√2 - 1`, with optimal
index `s = 2`. -/
theorem coxeterGraph_kaviNewmanThreshold :
    have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
    kaviNewmanThreshold coxeterGraph 3 0 = Real.sqrt 2 - 1 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  dsimp only
  rw [kaviNewmanThreshold_def]
  have hlast : distinctEigenvalues coxeterGraph ⟨numDistinctEigenvalues coxeterGraph - 1,
      Nat.sub_lt (one_le_numDistinctEigenvalues coxeterGraph) one_pos⟩ =
      -1 - Real.sqrt 2 := by
    rw [show (⟨numDistinctEigenvalues coxeterGraph - 1,
      Nat.sub_lt (one_le_numDistinctEigenvalues coxeterGraph) one_pos⟩ :
        Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 4 from
      Fin.ext (by simp [cIdx, coxeterGraph_numDistinctEigenvalues])]
    exact coxeter_eig4
  rw [hlast]
  have hden : (3 : ℝ) * ((-1 - Real.sqrt 2) + 1) ≠ 0 := by nlinarith
  dsimp +zetaHave
  rw [div_eq_iff hden]
  ring_nf
  rw [hsq]
  ring

/-- Explicit `3`-minor polynomial `f_3(x) = (14⁻¹) * (x^3 - 5x + 2)` (Example 3.1). -/
@[nolint defsWithUnderscore]
noncomputable def coxeterMinorPolyThreeF : ℝ[X] :=
  Polynomial.C (14⁻¹ : ℝ) * (Polynomial.X ^ 3 - 5 * Polynomial.X + Polynomial.C 2)

/-- Explicit `3`-minor polynomial `g_3(x) = (56⁻¹) * (x^3 + 3x^2 + x - 1)` (Example 3.1). -/
@[nolint defsWithUnderscore]
noncomputable def coxeterMinorPolyThreeG : ℝ[X] :=
  Polynomial.C (56⁻¹ : ℝ) * (Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.X - 1)

private lemma coxeter_quad_factor :
    (Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
      (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2)) =
      Polynomial.X ^ 2 + 2 * Polynomial.X - 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcc : Polynomial.C (Real.sqrt 2 - 1) * Polynomial.C (-1 - Real.sqrt 2) =
      Polynomial.C (-1 : ℝ) := by
    rw [← Polynomial.C_mul]
    exact congrArg Polynomial.C (by linear_combination -hsq)
  have hsum : Polynomial.C (Real.sqrt 2 - 1) + Polynomial.C (-1 - Real.sqrt 2) =
      Polynomial.C (-2 : ℝ) := by
    rw [← Polynomial.C_add]
    exact congrArg Polynomial.C (by ring)
  calc (Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
        (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2))
      = Polynomial.X ^ 2 - (Polynomial.C (Real.sqrt 2 - 1) +
          Polynomial.C (-1 - Real.sqrt 2)) * Polynomial.X +
          Polynomial.C (Real.sqrt 2 - 1) * Polynomial.C (-1 - Real.sqrt 2) := by ring
    _ = Polynomial.X ^ 2 + 2 * Polynomial.X - 1 := by
        rw [hsum, hcc]
        simp only [Polynomial.C_neg, Polynomial.C_1, Polynomial.C_ofNat]
        ring

private lemma coxeter_quartic_factor :
    (Polynomial.X - Polynomial.C 2) * ((Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
      ((Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2)))) =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
  calc (Polynomial.X - Polynomial.C 2) * ((Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
        ((Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2))))
      = ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1))) *
          ((Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
            (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2))) := by ring
    _ = (Polynomial.X ^ 2 - Polynomial.X - 2) *
          (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) := by
          rw [coxeter_quad_factor]
          simp only [Polynomial.C_neg, Polynomial.C_1, Polynomial.C_ofNat]
          ring
    _ = Polynomial.X ^ 4 + Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
        ring

private lemma coxeterMinorPolyThreeF_eq :
    coxeterMinorPolyThreeF =
      minorPolyThree 3 2 (Real.sqrt 2 - 1) (-1 - Real.sqrt 2) := by
  rw [coxeterMinorPolyThreeF, minorPolyThree_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (Polynomial.X - Polynomial.C (2 : ℝ)) *
      (Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
      (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2)) =
      Polynomial.X ^ 3 - 5 * Polynomial.X + Polynomial.C 2 := by
    rw [mul_assoc, coxeter_quad_factor]
    simp only [Polynomial.C_ofNat]
    ring
  have hden : ((3 : ℝ) - 2) * ((3 : ℝ) - (Real.sqrt 2 - 1)) *
      ((3 : ℝ) - (-1 - Real.sqrt 2)) = 14 := by
    linear_combination -hsq
  rw [hnum, hden]

private lemma coxeterMinorPolyThreeG_eq :
    coxeterMinorPolyThreeG =
      minorPolyThree 3 (Real.sqrt 2 - 1) (-1) (-1 - Real.sqrt 2) := by
  rw [coxeterMinorPolyThreeG, minorPolyThree_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (Polynomial.X - Polynomial.C (Real.sqrt 2 - 1)) *
      (Polynomial.X - Polynomial.C (-1 : ℝ)) *
      (Polynomial.X - Polynomial.C (-1 - Real.sqrt 2)) =
      Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.X - 1 := by
    rw [mul_right_comm, coxeter_quad_factor]
    simp only [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hden : ((3 : ℝ) - (Real.sqrt 2 - 1)) * ((3 : ℝ) - (-1 : ℝ)) *
      ((3 : ℝ) - (-1 - Real.sqrt 2)) = 56 := by
    linear_combination -4 * hsq
  rw [hnum, hden]

/-- **Coxeter `3`-minor polynomials and `C^3` capacity (Examples 3.1 and 3.7)**:
both `coxeterMinorPolyThreeF` and `coxeterMinorPolyThreeG` are `3`-minor polynomials of
`coxeterGraph` with trace `4`, and `α_3(C) = Θ(C^3) = ϑ(C^3) = 4`. -/
theorem coxeterGraph_cube_capacity_and_minorPolys :
    IsMinorPolynomial coxeterGraph 3 coxeterMinorPolyThreeF ∧
      minorPolyTrace coxeterGraph coxeterMinorPolyThreeF = 4 ∧
      IsMinorPolynomial coxeterGraph 3 coxeterMinorPolyThreeG ∧
      minorPolyTrace coxeterGraph coxeterMinorPolyThreeG = 4 ∧
      coxeterGraph.distIndepNum 3 = 4 ∧
      (coxeterGraph.graphPower 3).shannonCapacity = 4 ∧
      (coxeterGraph.graphPower 3).lovaszTheta = 4 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  obtain ⟨h1, h32⟩ := sqrt2_gt_one_lt_three_halves
  have hd4 : 4 ≤ numDistinctEigenvalues coxeterGraph := by
    rw [coxeterGraph_numDistinctEigenvalues]; decide
  have hs_ge : kaviNewmanThreshold coxeterGraph 3 0 ≤
      distinctEigenvalues coxeterGraph (cIdx 2) := by
    rw [coxeterGraph_kaviNewmanThreshold, coxeter_eig2]
  have hmax : ∀ j : Fin (numDistinctEigenvalues coxeterGraph),
      kaviNewmanThreshold coxeterGraph 3 0 ≤ distinctEigenvalues coxeterGraph j → j ≤ cIdx 2 := by
    intro j hj
    rw [coxeterGraph_kaviNewmanThreshold] at hj
    obtain ⟨k, rfl⟩ := cIdx_surj j
    rw [coxeter_distinctEig_at] at hj
    fin_cases k <;> norm_num at hj <;> first | linarith | simp [cIdx]
  have hmp3 := isMinorPolynomial_three coxeterGraph_connected coxeterGraph_isRegularOfDegree
    coxeterGraph_trianglesAt_card hd4 (cIdx 2) hs_ge hmax
  have hs1 : (⟨(cIdx 2).val + 1, by
      have hc : (cIdx 2).val = 2 := rfl
      have hnd := coxeterGraph_numDistinctEigenvalues
      omega⟩ :
      Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 3 := Fin.ext (by simp [cIdx])
  have hlast : (⟨numDistinctEigenvalues coxeterGraph - 1, by omega⟩ :
      Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 4 :=
    Fin.ext (by simp [cIdx, coxeterGraph_numDistinctEigenvalues])
  have hratio3 : ratioBoundThree 28 0 3 (Real.sqrt 2 - 1) (-1) (-1 - Real.sqrt 2) = 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [ratioBoundThree_def]
    have hden : ((3 : ℝ) - (Real.sqrt 2 - 1)) * ((3 : ℝ) - (-1)) *
        ((3 : ℝ) - (-1 - Real.sqrt 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by norm_num)) (by linarith)
    rw [div_eq_iff hden]
    ring_nf
    rw [hsq]
    norm_num
  have hg_minor : IsMinorPolynomial coxeterGraph 3 coxeterMinorPolyThreeG := by
    have h := hmp3.2.2.1
    simpa [hs1, hlast, coxeter_eig2, coxeter_eig3, coxeter_eig4,
      coxeterMinorPolyThreeG_eq] using h
  have hg_tr : minorPolyTrace coxeterGraph coxeterMinorPolyThreeG = 4 := by
    have h := hmp3.2.2.2
    rw [hs1, hlast, coxeter_eig2, coxeter_eig3, coxeter_eig4, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h
    norm_num at h
    rw [coxeterMinorPolyThreeG_eq]
    exact h.trans hratio3
  have hf_feas : IsMinorPolyFeasible coxeterGraph 3 coxeterMinorPolyThreeF := by
    rw [isMinorPolyFeasible_def]
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · rw [coxeterMinorPolyThreeF_eq]; exact natDegree_minorPolyThree_le _ _ _ _
    · have hz : (⟨0, one_le_numDistinctEigenvalues coxeterGraph⟩ :
          Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 0 := Fin.ext rfl
      rw [hz, coxeter_eig0]
      simp only [coxeterMinorPolyThreeF_eq, eval_minorPolyThree]
      have hden : ((3 : ℝ) - 2) * ((3 : ℝ) - (Real.sqrt 2 - 1)) *
          ((3 : ℝ) - (-1 - Real.sqrt 2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
      rw [div_eq_one_iff_eq hden]
    · obtain ⟨k, rfl⟩ := cIdx_surj j
      rw [coxeter_distinctEig_at k, coxeterMinorPolyThreeF]
      fin_cases k <;> dsimp only
      · norm_num
      · norm_num
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
        norm_num
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq
        ring_nf
        rw [hsq3, hsq]
        linarith
      · norm_num
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
        norm_num
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq
        ring_nf
        rw [hsq3, hsq]
        linarith
  have hf_tr : minorPolyTrace coxeterGraph coxeterMinorPolyThreeF = 4 := by
    rw [minorPolyTrace_eq_sum]
    have hsum : (∑ i : Fin (numDistinctEigenvalues coxeterGraph),
        (coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph i) : ℝ) *
          coxeterMinorPolyThreeF.eval (distinctEigenvalues coxeterGraph i)) =
        ∑ k : Fin 5, (coxeterGraph.eigenvalueMultiplicity
          (distinctEigenvalues coxeterGraph (cIdx k)) : ℝ) *
            coxeterMinorPolyThreeF.eval (distinctEigenvalues coxeterGraph (cIdx k)) :=
      Fintype.sum_equiv (Fin.castOrderIso coxeterGraph_numDistinctEigenvalues).toEquiv
        (fun i ↦ (coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph i) : ℝ) *
          coxeterMinorPolyThreeF.eval (distinctEigenvalues coxeterGraph i))
        (fun k ↦ (coxeterGraph.eigenvalueMultiplicity
          (distinctEigenvalues coxeterGraph (cIdx k)) : ℝ) *
          coxeterMinorPolyThreeF.eval (distinctEigenvalues coxeterGraph (cIdx k)))
        fun i ↦ by
          have hi : i = cIdx ((Fin.castOrderIso coxeterGraph_numDistinctEigenvalues).toEquiv i) :=
            Fin.ext rfl
          conv_lhs => rw [hi]
    rw [hsum, Fin.sum_univ_five]
    rw [coxeter_mult_at 0, coxeter_mult_at 1, coxeter_mult_at 2, coxeter_mult_at 3,
      coxeter_mult_at 4]
    rw [coxeter_eig0, coxeter_eig1, coxeter_eig2, coxeter_eig3, coxeter_eig4]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [coxeterMinorPolyThreeF, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    norm_num
    ring_nf
    rw [hsq]
    norm_num
  have hf_minor : IsMinorPolynomial coxeterGraph 3 coxeterMinorPolyThreeF := by
    rw [isMinorPolynomial_def]
    refine ⟨hf_feas, fun p hp ↦ ?_⟩
    rw [hf_tr, ← hg_tr]
    exact ((isMinorPolynomial_def _ _ _).mp hg_minor).2 p hp
  have hind3 : SimpleGraph.IsDistIndepSet coxeterGraph 3 coxeterIndepSetThree := by
    rw [SimpleGraph.isDistIndepSet_iff]
    intro u hu v hv hne
    obtain ⟨h1', h2', h3'⟩ := coxeterIndepSetThree_no_walk3 u hu v hv hne
    exact edist_gt_three_of_no_walk3 hne h1' h2' h3'
  have h4_le : 4 ≤ coxeterGraph.distIndepNum 3 := by
    calc 4 = coxeterIndepSetThree.card := coxeterIndepSetThree_card.symm
      _ ≤ coxeterGraph.distIndepNum 3 := hind3.card_le_distIndepNum
  have hsnd := distIndepNum_le_shannonCapacity_le_lovaszTheta_le_minorPolyTrace
    coxeterGraph_isRegularOfDegree (coxeterGraph_isPartiallyWalkRegular 3)
    ((isMinorPolynomial_def _ _ _).mp hg_minor).1
  rw [hg_tr] at hsnd
  have h4R : (4 : ℝ) ≤ (coxeterGraph.distIndepNum 3 : ℝ) := by exact_mod_cast h4_le
  have hα_real : (coxeterGraph.distIndepNum 3 : ℝ) = 4 := by linarith
  exact ⟨hf_minor, hf_tr, hg_minor, hg_tr, by exact_mod_cast hα_real, by linarith, by linarith⟩

/-- Explicit `4`-minor polynomial `f_4(x) = (56⁻¹) * (x^4 + x^3 - 5x^2 - 3x + 2)` of `coxeterGraph`
(Table 2 / Figure 3) and exact capacity `α_4(C) = Θ(C^4) = ϑ(C^4) = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def coxeterMinorPolyFour : ℝ[X] :=
  Polynomial.C (56⁻¹ : ℝ) *
    (Polynomial.X ^ 4 + Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 3 * Polynomial.X + 2)

/-- Exact `4`-power capacity `α_4(C) = Θ(C^4) = ϑ(C^4) = 1` and `4`-minor polynomial
`coxeterMinorPolyFour`. -/
theorem coxeterGraph_fourth_capacity :
    coxeterGraph.distIndepNum 4 = 1 ∧
      (coxeterGraph.graphPower 4).shannonCapacity = 1 ∧
      (coxeterGraph.graphPower 4).lovaszTheta = 1 ∧
      IsMinorPolynomial coxeterGraph 4 coxeterMinorPolyFour ∧
      minorPolyTrace coxeterGraph coxeterMinorPolyFour = 1 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  have hhoff := isMinorPolynomial_hoffman coxeterGraph_connected
  have hfeq : (((Fintype.card (Fin 7 × Fin 4) : ℝ)⁻¹) • hoffmanPoly coxeterGraph) =
      coxeterMinorPolyFour := by
    have hhd : numDistinctEigenvalues coxeterGraph - 1 = 4 := by
      rw [coxeterGraph_numDistinctEigenvalues]
    have hfilt : Finset.univ.filter
        (fun i : Fin (numDistinctEigenvalues coxeterGraph) ↦ 0 < i.val) =
        {cIdx 1, cIdx 2, cIdx 3, cIdx 4} := by
      ext j
      obtain ⟨k, rfl⟩ := cIdx_surj j
      fin_cases k <;> simp [cIdx, Fin.ext_iff]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod_num :
        ∏ i ∈ ({cIdx 1, cIdx 2, cIdx 3, cIdx 4} :
            Finset (Fin (numDistinctEigenvalues coxeterGraph))),
          (Polynomial.X - Polynomial.C (distinctEigenvalues coxeterGraph i)) =
        Polynomial.X ^ 4 + Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
      rw [Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
        Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
        Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
        Finset.prod_singleton,
        coxeter_eig1, coxeter_eig2, coxeter_eig3, coxeter_eig4, coxeter_quartic_factor]
    have hprod_den :
        ∏ i ∈ ({cIdx 1, cIdx 2, cIdx 3, cIdx 4} :
            Finset (Fin (numDistinctEigenvalues coxeterGraph))),
          (distinctEigenvalues coxeterGraph ⟨0, Nat.zero_lt_of_lt i.isLt⟩ -
            distinctEigenvalues coxeterGraph i) = 56 := by
      rw [Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
        Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
        Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
        Finset.prod_singleton]
      have hz : (⟨0, Nat.zero_lt_of_lt (cIdx 1).isLt⟩ :
          Fin (numDistinctEigenvalues coxeterGraph)) = cIdx 0 := Fin.ext rfl
      simp only [hz, coxeter_eig0, coxeter_eig1, coxeter_eig2, coxeter_eig3, coxeter_eig4]
      linear_combination -4 * hsq
    rw [hoffmanPoly_def, hfilt, hprod_num, hprod_den]
    have hcard28 : (Fintype.card (Fin 7 × Fin 4) : ℝ) = 28 := by norm_num
    rw [hcard28, coxeterMinorPolyFour]
    simp only [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  rw [show numDistinctEigenvalues coxeterGraph - 1 = 4 by
    rw [coxeterGraph_numDistinctEigenvalues], hfeq] at hhoff
  have hsnd := distIndepNum_le_shannonCapacity_le_lovaszTheta_le_minorPolyTrace
    coxeterGraph_isRegularOfDegree (coxeterGraph_isPartiallyWalkRegular 4)
    ((isMinorPolynomial_def _ _ _).mp hhoff.1).1
  rw [hhoff.2, coxeterGraph_distIndepNum_four] at hsnd
  norm_num at hsnd
  exact ⟨coxeterGraph_distIndepNum_four, by linarith, by linarith, hhoff.1, hhoff.2⟩

end CoxeterPowerBounds

/-! ### 3. Shannon Polynomials of `coxeterGraph` (Example 4.6) -/

section CoxeterShannonPolynomials

/-- Explicit Shannon polynomial `s_1(x) = (-56)⁻¹ (x - 2)` of `coxeterGraph`. -/
@[nolint defsWithUnderscore]
noncomputable def coxeterShannonPolyOne : ℝ[X] :=
  Polynomial.C ((-56 : ℝ)⁻¹) * (Polynomial.X - Polynomial.C 2)

/-- Explicit Shannon polynomial `s_2(x) = (28)⁻¹ (x^2 - x - 2)` of `coxeterGraph`. -/
@[nolint defsWithUnderscore]
noncomputable def coxeterShannonPolyTwo : ℝ[X] :=
  Polynomial.C ((28 : ℝ)⁻¹) * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 2)

/-- Explicit Shannon polynomial `s_3(x)` of `coxeterGraph`. -/
@[nolint defsWithUnderscore]
noncomputable def coxeterShannonPolyThree : ℝ[X] :=
  Polynomial.C ((-56 - 28 * Real.sqrt 2)⁻¹) *
    (Polynomial.X ^ 3 - Polynomial.C (Real.sqrt 2) * Polynomial.X ^ 2 -
      Polynomial.C (3 - Real.sqrt 2) * Polynomial.X + Polynomial.C (2 * Real.sqrt 2 - 2))

/-- Explicit Shannon polynomial `s_4(x)` of `coxeterGraph` (`= coxeterMinorPolyFour`). -/
@[nolint defsWithUnderscore]
noncomputable def coxeterShannonPolyFour : ℝ[X] :=
  coxeterMinorPolyFour

private def coxMult5 (k : Fin 5) : ℕ :=
  match k.val with | 0 => 1 | 1 => 8 | 2 => 6 | 3 => 7 | _ => 6

private lemma coxeter_mult_at_eq (k : Fin 5) :
    coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph (cIdx k)) = coxMult5 k :=
  coxeter_mult_at k

private lemma coxeter_eigenRank_at (k : Fin 5) :
    eigenRank coxeterGraph (cIdx k) =
      match k.val with | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 1 | _ => 3 := by
  rw [eigenRank_def]
  let e := (Fin.castOrderIso coxeterGraph_numDistinctEigenvalues).toEquiv
  have hcard : (Finset.univ.filter fun j : Fin (numDistinctEigenvalues coxeterGraph) ↦
        coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph (cIdx k)) <
          coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph j) ∨
        (coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph j) =
          coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph (cIdx k)) ∧
          j < cIdx k)).card =
      (Finset.univ.filter fun m : Fin 5 ↦
        coxMult5 k < coxMult5 m ∨ (coxMult5 m = coxMult5 k ∧ m < k)).card := by
    refine Finset.card_equiv e (fun j ↦ ?_)
    have hm_j : coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph j) =
        coxMult5 (e j) := by
      have hj : j = cIdx (e j) := Fin.ext rfl
      conv_lhs => rw [hj]
      exact coxeter_mult_at_eq (e j)
    have hej : j < cIdx k ↔ e j < k := by simp [e, cIdx, Fin.lt_def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [coxeter_mult_at_eq k, hm_j, hej]
  rw [hcard]
  fin_cases k <;> decide

private def coxRank5 (m : Fin 5) : ℕ :=
  match m.val with | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 1 | _ => 3

private lemma coxeter_topSet_of_rank (k : ℕ) (S : Finset (Fin 5))
    (hS : ∀ m : Fin 5, m ∈ S ↔ coxRank5 m < k) :
    topMultiplicityIndexSet coxeterGraph k = S.image cIdx := by
  ext j; obtain ⟨m, rfl⟩ := cIdx_surj j
  simp only [topMultiplicityIndexSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · intro h
    refine ⟨m, (hS m).mpr ?_, rfl⟩
    simpa [coxRank5, coxeter_eigenRank_at] using h
  · rintro ⟨m', hm', hm'eq⟩
    have hmeq : m' = m := Fin.ext (by simpa [cIdx, Fin.ext_iff] using hm'eq)
    rw [← hmeq]
    simpa [coxRank5, coxeter_eigenRank_at] using (hS m').mp hm'

private lemma coxeter_topSet_one :
    topMultiplicityIndexSet coxeterGraph 1 = {cIdx 1} := by
  simpa using coxeter_topSet_of_rank 1 {1} (by decide)

private lemma coxeter_topSet_two :
    topMultiplicityIndexSet coxeterGraph 2 = {cIdx 1, cIdx 3} := by
  simpa using coxeter_topSet_of_rank 2 {1, 3} (by decide)

private lemma coxeter_topSet_three :
    topMultiplicityIndexSet coxeterGraph 3 = {cIdx 1, cIdx 2, cIdx 3} := by
  simpa using coxeter_topSet_of_rank 3 {1, 2, 3} (by decide)

private lemma coxeter_topSet_four :
    topMultiplicityIndexSet coxeterGraph 4 = {cIdx 1, cIdx 2, cIdx 3, cIdx 4} := by
  simpa using coxeter_topSet_of_rank 4 {1, 2, 3, 4} (by decide)

private lemma coxeter_monicSubsetTrace_eq
    (I : Finset (Fin (numDistinctEigenvalues coxeterGraph))) :
    monicSubsetTrace coxeterGraph I =
      (monicSubsetPoly coxeterGraph I).eval 3 +
        8 * (monicSubsetPoly coxeterGraph I).eval 2 +
        6 * (monicSubsetPoly coxeterGraph I).eval (Real.sqrt 2 - 1) +
        7 * (monicSubsetPoly coxeterGraph I).eval (-1) +
        6 * (monicSubsetPoly coxeterGraph I).eval (-1 - Real.sqrt 2) := by
  rw [monicSubsetTrace_def]
  have hsum : (∑ j : Fin (numDistinctEigenvalues coxeterGraph),
        (coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph j) : ℝ) *
          (monicSubsetPoly coxeterGraph I).eval (distinctEigenvalues coxeterGraph j)) =
      ∑ k : Fin 5,
        (coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph (cIdx k)) : ℝ) *
          (monicSubsetPoly coxeterGraph I).eval (distinctEigenvalues coxeterGraph (cIdx k)) :=
    Fintype.sum_equiv (Fin.castOrderIso coxeterGraph_numDistinctEigenvalues).toEquiv
      (fun j ↦ (coxeterGraph.eigenvalueMultiplicity (distinctEigenvalues coxeterGraph j) : ℝ) *
        (monicSubsetPoly coxeterGraph I).eval (distinctEigenvalues coxeterGraph j))
      (fun k ↦ (coxeterGraph.eigenvalueMultiplicity
        (distinctEigenvalues coxeterGraph (cIdx k)) : ℝ) *
        (monicSubsetPoly coxeterGraph I).eval (distinctEigenvalues coxeterGraph (cIdx k)))
      fun i ↦ by
        have hi : i = cIdx ((Fin.castOrderIso coxeterGraph_numDistinctEigenvalues).toEquiv i) :=
          Fin.ext rfl
        conv_lhs => rw [hi]
  rw [hsum, Fin.sum_univ_five, coxeter_mult_at 0, coxeter_mult_at 1, coxeter_mult_at 2,
    coxeter_mult_at 3, coxeter_mult_at 4, coxeter_eig0, coxeter_eig1, coxeter_eig2,
    coxeter_eig3, coxeter_eig4]
  norm_num

/-- **Coxeter Shannon polynomials (Example 4.6)**: for `k = 1, 2, 3, 4`, the greedy
Shannon polynomials `greedyShannonPoly coxeterGraph k` match `s_1, s_2, s_3, s_4` from
Example 4.6, giving ranks `20, 13, 7, 1` and bounds
`Θ(C) ≤ 20`, `Θ(C^2) ≤ 13`, `Θ(C^3) ≤ 7`, and `Θ(C^4) = 1`. -/
theorem coxeterGraph_shannonPolynomials :
    greedyShannonPoly coxeterGraph 1 = coxeterShannonPolyOne ∧
      IsShannonPolynomial coxeterGraph 1 {cIdx 1} coxeterShannonPolyOne ∧
      (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyOne).rank = 20 ∧
      coxeterGraph.shannonCapacity ≤ 20 ∧
    greedyShannonPoly coxeterGraph 2 = coxeterShannonPolyTwo ∧
      IsShannonPolynomial coxeterGraph 2 {cIdx 1, cIdx 3} coxeterShannonPolyTwo ∧
      (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyTwo).rank = 13 ∧
      (coxeterGraph.graphPower 2).shannonCapacity ≤ 13 ∧
    greedyShannonPoly coxeterGraph 3 = coxeterShannonPolyThree ∧
      IsShannonPolynomial coxeterGraph 3 {cIdx 1, cIdx 2, cIdx 3} coxeterShannonPolyThree ∧
      (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyThree).rank = 7 ∧
      (coxeterGraph.graphPower 3).shannonCapacity ≤ 7 ∧
    greedyShannonPoly coxeterGraph 4 = coxeterShannonPolyFour ∧
      IsShannonPolynomial coxeterGraph 4 {cIdx 1, cIdx 2, cIdx 3, cIdx 4}
        coxeterShannonPolyFour ∧
      (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyFour).rank = 1 ∧
      (coxeterGraph.graphPower 4).shannonCapacity = 1 := by
  have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
  have hd : numDistinctEigenvalues coxeterGraph = 5 := coxeterGraph_numDistinctEigenvalues
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hp1 : monicSubsetPoly coxeterGraph {cIdx 1} = Polynomial.X - Polynomial.C 2 := by
    rw [monicSubsetPoly_def, Finset.prod_singleton, coxeter_eig1]
  have hp2 : monicSubsetPoly coxeterGraph {cIdx 1, cIdx 3} =
      Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 2 := by
    rw [monicSubsetPoly_def, Finset.prod_pair (by simp [cIdx, Fin.ext_iff]),
      coxeter_eig1, coxeter_eig3]
    simp only [Polynomial.C_neg, Polynomial.C_1, Polynomial.C_ofNat]
    ring
  have hp3 : monicSubsetPoly coxeterGraph {cIdx 1, cIdx 2, cIdx 3} =
      Polynomial.X ^ 3 - Polynomial.C (Real.sqrt 2) * Polynomial.X ^ 2 -
        Polynomial.C (3 - Real.sqrt 2) * Polynomial.X + Polynomial.C (2 * Real.sqrt 2 - 2) := by
    rw [monicSubsetPoly_def, Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
      Finset.prod_pair (by simp [cIdx, Fin.ext_iff]), coxeter_eig1, coxeter_eig2, coxeter_eig3]
    simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1,
      Polynomial.C_ofNat]
    ring
  have hp4 : monicSubsetPoly coxeterGraph {cIdx 1, cIdx 2, cIdx 3, cIdx 4} =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
    rw [monicSubsetPoly_def, Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
      Finset.prod_insert (by simp [cIdx, Fin.ext_iff]),
      Finset.prod_pair (by simp [cIdx, Fin.ext_iff]),
      coxeter_eig1, coxeter_eig2, coxeter_eig3, coxeter_eig4, coxeter_quartic_factor]
  have ht1 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 1) = -56 := by
    rw [coxeter_topSet_one, coxeter_monicSubsetTrace_eq, hp1]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have ht2 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 2) = 28 := by
    rw [coxeter_topSet_two, coxeter_monicSubsetTrace_eq, hp2]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination 12 * hsq
  have ht3 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 3) =
      -56 - 28 * Real.sqrt 2 := by
    rw [coxeter_topSet_three, coxeter_monicSubsetTrace_eq, hp3]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq
    ring_nf
    rw [hsq3, hsq]
    ring
  have ht4 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 4) = 56 := by
    rw [coxeter_topSet_four, coxeter_monicSubsetTrace_eq, hp4]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have hsq4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * hsq
    ring_nf
    rw [hsq4, hsq]
    norm_num
  have hne1 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 1) ≠ 0 := by
    rw [ht1]; norm_num
  have hne2 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 2) ≠ 0 := by
    rw [ht2]; norm_num
  have hne3 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 3) ≠ 0 := by
    rw [ht3]; nlinarith
  have hne4 : monicSubsetTrace coxeterGraph (topMultiplicityIndexSet coxeterGraph 4) ≠ 0 := by
    rw [ht4]; norm_num
  have hs1 : greedyShannonPoly coxeterGraph 1 = coxeterShannonPolyOne := by
    rw [greedyShannonPoly_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne1,
      ht1, coxeter_topSet_one, hp1, coxeterShannonPolyOne]
  have hs2 : greedyShannonPoly coxeterGraph 2 = coxeterShannonPolyTwo := by
    rw [greedyShannonPoly_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne2,
      ht2, coxeter_topSet_two, hp2, coxeterShannonPolyTwo]
  have hs3 : greedyShannonPoly coxeterGraph 3 = coxeterShannonPolyThree := by
    rw [greedyShannonPoly_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne3,
      ht3, coxeter_topSet_three, hp3, coxeterShannonPolyThree]
  have hs4 : greedyShannonPoly coxeterGraph 4 = coxeterShannonPolyFour := by
    rw [greedyShannonPoly_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne4,
      ht4, coxeter_topSet_four, hp4, coxeterShannonPolyFour, coxeterMinorPolyFour]
  have hi1 : greedyShannonIndexSet coxeterGraph 1 = {cIdx 1} := by
    rw [greedyShannonIndexSet_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne1,
      coxeter_topSet_one]
  have hi2 : greedyShannonIndexSet coxeterGraph 2 = {cIdx 1, cIdx 3} := by
    rw [greedyShannonIndexSet_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne2,
      coxeter_topSet_two]
  have hi3 : greedyShannonIndexSet coxeterGraph 3 = {cIdx 1, cIdx 2, cIdx 3} := by
    rw [greedyShannonIndexSet_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne3,
      coxeter_topSet_three]
  have hi4 : greedyShannonIndexSet coxeterGraph 4 = {cIdx 1, cIdx 2, cIdx 3, cIdx 4} := by
    rw [greedyShannonIndexSet_eq_topMultiplicityIndexSet coxeterGraph (by omega) hne4,
      coxeter_topSet_four]
  have hsp1 := greedyShannonPoly_isShannonPolynomial coxeterGraph (k := 1) (by omega)
  have hsp2 := greedyShannonPoly_isShannonPolynomial coxeterGraph (k := 2) (by omega)
  have hsp3 := greedyShannonPoly_isShannonPolynomial coxeterGraph (k := 3) (by omega)
  have hsp4 := greedyShannonPoly_isShannonPolynomial coxeterGraph (k := 4) (by omega)
  rw [hi1, hs1] at hsp1
  rw [hi2, hs2] at hsp2
  rw [hi3, hs3] at hsp3
  rw [hi4, hs4] at hsp4
  have hb1 := shannonCapacity_graphPower_le_greedyShannonPoly
    (coxeterGraph_isPartiallyWalkRegular 1) (k := 1) (by omega)
  have hb2 := shannonCapacity_graphPower_le_greedyShannonPoly
    (coxeterGraph_isPartiallyWalkRegular 2) (k := 2) (by omega)
  have hb3 := shannonCapacity_graphPower_le_greedyShannonPoly
    (coxeterGraph_isPartiallyWalkRegular 3) (k := 3) (by omega)
  have hb4 := shannonCapacity_graphPower_le_greedyShannonPoly
    (coxeterGraph_isPartiallyWalkRegular 4) (k := 4) (by omega)
  rw [hs1, hi1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hb1
  rw [hs2, hi2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hb2
  rw [hs3, hi3, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hb3
  rw [hs4, hi4, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hb4
  have hr1 : (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyOne).rank = 20 := by
    rw [hb1.2.2, Finset.sum_singleton, coxeter_mult_at 1]; norm_num
  have hr2 : (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyTwo).rank = 13 := by
    rw [hb2.2.2, Finset.sum_pair (by simp [cIdx, Fin.ext_iff]),
      coxeter_mult_at 1, coxeter_mult_at 3]
    norm_num
  have hr3 : (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyThree).rank = 7 := by
    rw [hb3.2.2, Finset.sum_insert (by simp [cIdx, Fin.ext_iff]),
      Finset.sum_pair (by simp [cIdx, Fin.ext_iff]),
      coxeter_mult_at 1, coxeter_mult_at 2, coxeter_mult_at 3]
    norm_num
  have hr4 : (Polynomial.aeval (coxeterGraph.adjMatrix ℝ) coxeterShannonPolyFour).rank = 1 := by
    rw [hb4.2.2, Finset.sum_insert (by simp [cIdx, Fin.ext_iff]),
      Finset.sum_insert (by simp [cIdx, Fin.ext_iff]),
      Finset.sum_pair (by simp [cIdx, Fin.ext_iff]),
      coxeter_mult_at 1, coxeter_mult_at 2, coxeter_mult_at 3, coxeter_mult_at 4]
    norm_num
  have hsh1 : coxeterGraph.shannonCapacity ≤ 20 := by
    simpa [coxeterGraph.graphPower_one, hr1] using hb1.1
  have hsh2 : (coxeterGraph.graphPower 2).shannonCapacity ≤ 13 := by
    simpa [hr2] using hb2.1
  have hsh3 : (coxeterGraph.graphPower 3).shannonCapacity ≤ 7 := by
    simpa [hr3] using hb3.1
  exact ⟨hs1, hsp1, hr1, hsh1, hs2, hsp2, hr2, hsh2, hs3, hsp3, hr3, hsh3,
    hs4, hsp4, hr4, coxeterGraph_fourth_capacity.2.1⟩

end CoxeterShannonPolynomials

end Papers.arxiv_2510_16151
