module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bekir Danış, "General contractions in new
   type perturbed metric spaces", arXiv:2505.22681 (v1), https://arxiv.org/abs/2505.22681v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22681.Defs

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Unrepaired Theorem 2.2

Constructs an explicit complete new type perturbed metric space $(X, D, P)$ on $X = [0, 1]$
(with exact metric $d(x, y) = |x - y|$ and $P(x, y) \ge 1$) and a new type perturbed Kannan
mapping $T : X \to X$ with constant $\alpha = 1 / 3 \in [0, 1 / 2)$ having no fixed point in $X$.
This shows that Theorem 2.2 in `tex.tex` (`tex.tex:103-105`)
requires an additional continuity assumption on $D(\cdot, y)$ or $P(\cdot, y)$ (such as the
repair in `Papers/arxiv_2505_22681/MainResults.lean`).

## Main declarations

- `Papers.arxiv_2505_22681.CounterexampleSpace`: compact unit interval
  $[0, 1] \subset \mathbb{R}$.
- `Papers.arxiv_2505_22681.counterexampleMap`: self-mapping $T : [0, 1] \to [0, 1]$ with no
  fixed points.
- `Papers.arxiv_2505_22681.counterexamplePerturbation`,
  `Papers.arxiv_2505_22681.counterexamplePerturbedDist`: perturbation $P \ge 1$ and perturbed
  distance $D(x, y) = P(x, y) |x - y|$ with exact metric $|x - y|$.
- `Papers.arxiv_2505_22681.theorem2_2_false_without_continuity`: formal disproof of the
  unrepaired statement of Theorem 2.2.

## Source correspondence

- `tex.tex` (`arXiv:2505.22681v1`):
  - Section 2, Theorem 2.2 (`tex.tex:103-145`): counterexample showing that without continuity
    of $D(\cdot, y)$ in the exact metric, $D(x_n, x_{n+1}) \to 0$ and $x_n \to x^*$ do not
    imply $\lim_{n \to \infty} D(T x_n, T x^*) = D(x^*, T x^*)$.

## Formalization Notes

Documents the missing continuity hypothesis in Theorem 2.2 (`tex.tex:103-145`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_22681

/-! ### Geometric Orbit Helpers on `[0, 1]` -/

section Counterexample

/-- Carrier space $X = [0, 1] \subset \mathbb{R}$ equipped with the standard Euclidean metric. -/
abbrev CounterexampleSpace : Type := Set.Icc (0 : ℝ) 1

private noncomputable def orbitVal (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n

private lemma orbitVal_pos (n : ℕ) : 0 < orbitVal n := by
  unfold orbitVal
  positivity

private lemma orbitVal_le_one (n : ℕ) : orbitVal n ≤ 1 := by
  unfold orbitVal
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma orbitVal_mem_Icc (n : ℕ) : orbitVal n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(orbitVal_pos n).le, orbitVal_le_one n⟩

private lemma orbitVal_strictAnti : StrictAnti orbitVal := by
  intro m n hmn
  unfold orbitVal
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn

private lemma orbitVal_injective : Function.Injective orbitVal :=
  orbitVal_strictAnti.injective

private lemma orbitVal_succ_le_quarter (n : ℕ) : orbitVal (n + 1) ≤ 1 / 4 := by
  have h1 : orbitVal 1 = 1 / 4 := by unfold orbitVal; norm_num
  rw [← h1]
  exact orbitVal_strictAnti.antitone (Nat.succ_le_succ (Nat.zero_le n))

private lemma orbitVal_sub_succ (n : ℕ) :
    orbitVal n - orbitVal (n + 1) = (3 / 4 : ℝ) * orbitVal n := by
  unfold orbitVal
  rw [pow_succ]
  ring

private noncomputable def orbitSet : Set ℝ :=
  Set.range orbitVal

private lemma quarter_mem_orbitSet : (1 / 4 : ℝ) ∈ orbitSet :=
  ⟨1, by unfold orbitVal; norm_num⟩

private lemma sixteenth_mem_orbitSet : (1 / 16 : ℝ) ∈ orbitSet :=
  ⟨2, by unfold orbitVal; norm_num⟩

/-- Self-map $T : [0, 1] \to [0, 1]$ sending $4^{-n} \mapsto 4^{-(n+1)}$, points outside
$\{4^{-n}\}$ with $x \ge 1/8$ to $1/16 = 4^{-2}$, and points outside $\{4^{-n}\}$ with $x < 1/8$
to $1/4 = 4^{-1}$. -/
noncomputable def counterexampleMap (x : CounterexampleSpace) : CounterexampleSpace := by
  classical
  exact if hx : x.1 ∈ orbitSet then
    ⟨orbitVal (Classical.choose hx + 1), orbitVal_mem_Icc _⟩
  else if 1 / 8 ≤ x.1 then
    ⟨1 / 16, by constructor <;> norm_num⟩
  else
    ⟨1 / 4, by constructor <;> norm_num⟩

private lemma counterexampleMap_of_mem {x : CounterexampleSpace} {n : ℕ}
    (hn : orbitVal n = x.1) :
    (counterexampleMap x).1 = orbitVal (n + 1) := by
  classical
  have hx : x.1 ∈ orbitSet := ⟨n, hn⟩
  unfold counterexampleMap
  rw [dite_eq_left hx]
  have hchoose : Classical.choose hx = n :=
    orbitVal_injective ((Classical.choose_spec hx).trans hn.symm)
  simp only [hchoose]

private lemma counterexampleMap_of_not_mem_ge {x : CounterexampleSpace}
    (hx : x.1 ∉ orbitSet) (hge : 1 / 8 ≤ x.1) :
    (counterexampleMap x).1 = 1 / 16 := by
  classical
  unfold counterexampleMap
  rw [dite_eq_right hx, ite_eq_left hge]

private lemma counterexampleMap_of_not_mem_lt {x : CounterexampleSpace}
    (hx : x.1 ∉ orbitSet) (hlt : x.1 < 1 / 8) :
    (counterexampleMap x).1 = 1 / 4 := by
  classical
  unfold counterexampleMap
  rw [dite_eq_right hx, ite_eq_right (not_le.mpr hlt)]

private lemma counterexampleMap_mem_orbitSet (x : CounterexampleSpace) :
    (counterexampleMap x).1 ∈ orbitSet := by
  by_cases hx : x.1 ∈ orbitSet
  · obtain ⟨n, hn⟩ := hx
    rw [counterexampleMap_of_mem hn]
    exact ⟨n + 1, rfl⟩
  · by_cases hge : 1 / 8 ≤ x.1
    · rw [counterexampleMap_of_not_mem_ge hx hge]
      exact sixteenth_mem_orbitSet
    · rw [counterexampleMap_of_not_mem_lt hx (not_le.mp hge)]
      exact quarter_mem_orbitSet

private lemma counterexampleMap_le_quarter (x : CounterexampleSpace) :
    (counterexampleMap x).1 ≤ 1 / 4 := by
  by_cases hx : x.1 ∈ orbitSet
  · obtain ⟨n, hn⟩ := hx
    rw [counterexampleMap_of_mem hn]
    exact orbitVal_succ_le_quarter n
  · by_cases hge : 1 / 8 ≤ x.1
    · rw [counterexampleMap_of_not_mem_ge hx hge]
      norm_num
    · rw [counterexampleMap_of_not_mem_lt hx (not_le.mp hge)]

/-- `counterexampleMap` has no fixed point in $[0, 1]$. -/
theorem counterexampleMap_no_fixedPoint (x : CounterexampleSpace) :
    counterexampleMap x ≠ x := by
  intro hfix
  have hval : (counterexampleMap x).1 = x.1 := congrArg Subtype.val hfix
  by_cases hx : x.1 ∈ orbitSet
  · obtain ⟨n, hn⟩ := hx
    rw [counterexampleMap_of_mem hn, ← hn] at hval
    exact (orbitVal_strictAnti (Nat.lt_succ_self n)).ne hval
  · apply hx
    rw [← hval]
    exact counterexampleMap_mem_orbitSet x

/-- Perturbation function $P : [0, 1] \times [0, 1] \to [1, \infty)$ taking value
$(4/3)^{n+1}$ on consecutive orbit pairs $(4^{-n}, 4^{-(n+1)})$, $48$ on $(x, Tx)$ for
$x \notin \{4^{-n}\}$, and $1$ elsewhere. -/
noncomputable def counterexamplePerturbation (x y : CounterexampleSpace) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, x.1 = orbitVal n ∧ y.1 = orbitVal (n + 1) then
    (4 / 3 : ℝ) ^ (Classical.choose h + 1)
  else if x.1 ∉ orbitSet ∧ y = counterexampleMap x then
    48
  else
    1

/-- Perturbed distance $D(x, y) = P(x, y) |x - y|$ on $[0, 1]$. -/
noncomputable def counterexamplePerturbedDist (x y : CounterexampleSpace) : ℝ :=
  counterexamplePerturbation x y * dist x y

private lemma counterexamplePerturbation_ge_one (x y : CounterexampleSpace) :
    1 ≤ counterexamplePerturbation x y := by
  classical
  unfold counterexamplePerturbation
  split_ifs with h1 h2
  · exact one_le_pow₀ (by norm_num)
  · norm_num
  · exact le_rfl

private lemma counterexamplePerturbedDist_self_of_mem {x : CounterexampleSpace} {n : ℕ}
    (hn : x.1 = orbitVal n) :
    counterexamplePerturbedDist x (counterexampleMap x) = (1 / 3 : ℝ) ^ n := by
  classical
  have hTy : (counterexampleMap x).1 = orbitVal (n + 1) := counterexampleMap_of_mem hn.symm
  have hex : ∃ k : ℕ, x.1 = orbitVal k ∧ (counterexampleMap x).1 = orbitVal (k + 1) :=
    ⟨n, hn, hTy⟩
  have hchoose : Classical.choose hex = n :=
    orbitVal_injective ((Classical.choose_spec hex).1.symm.trans hn)
  have hP : counterexamplePerturbation x (counterexampleMap x) = (4 / 3 : ℝ) ^ (n + 1) := by
    unfold counterexamplePerturbation
    rw [dite_eq_left hex, hchoose]
  have hdist : dist x (counterexampleMap x) = (3 / 4 : ℝ) * orbitVal n := by
    rw [Subtype.dist_eq, Real.dist_eq, hn, hTy,
      abs_of_nonneg (sub_nonneg.mpr (orbitVal_strictAnti.antitone (Nat.le_succ n))),
      orbitVal_sub_succ]
  unfold counterexamplePerturbedDist orbitVal at *
  rw [hP, hdist, pow_succ]
  have hmul : (4 / 3 : ℝ) ^ n * (4 / 3) * ((3 / 4) * (1 / 4 : ℝ) ^ n) =
      ((4 / 3 : ℝ) * (1 / 4)) ^ n := by
    rw [mul_pow]
    ring
  rw [hmul]
  norm_num

private lemma counterexamplePerturbedDist_self_ge_three {x : CounterexampleSpace}
    (hx : x.1 ∉ orbitSet) :
    3 ≤ counterexamplePerturbedDist x (counterexampleMap x) := by
  classical
  have hnot_ex : ¬ ∃ n : ℕ, x.1 = orbitVal n ∧ (counterexampleMap x).1 = orbitVal (n + 1) := by
    rintro ⟨n, hn, _⟩
    exact hx ⟨n, hn.symm⟩
  have hP : counterexamplePerturbation x (counterexampleMap x) = 48 := by
    unfold counterexamplePerturbation
    rw [dite_eq_right hnot_ex, ite_eq_left ⟨hx, rfl⟩]
  unfold counterexamplePerturbedDist
  rw [hP, Subtype.dist_eq, Real.dist_eq]
  by_cases hge : 1 / 8 ≤ x.1
  · rw [counterexampleMap_of_not_mem_ge hx hge, abs_of_nonneg (by linarith)]
    linarith
  · have hlt : x.1 < 1 / 8 := not_le.mp hge
    rw [counterexampleMap_of_not_mem_lt hx hlt, abs_of_nonpos (by linarith)]
    linarith

private lemma counterexamplePerturbedDist_map_le (x y : CounterexampleSpace) :
    counterexamplePerturbedDist (counterexampleMap x) (counterexampleMap y) ≤
      (1 / 3 : ℝ) * (counterexamplePerturbedDist x (counterexampleMap x) +
        counterexamplePerturbedDist y (counterexampleMap y)) := by
  classical
  have hD_nonneg : ∀ u v : CounterexampleSpace, 0 ≤ counterexamplePerturbedDist u v := fun u v ↦
    mul_nonneg (zero_le_one.trans (counterexamplePerturbation_ge_one u v)) dist_nonneg
  have hnot_mem : ¬ ((counterexampleMap x).1 ∉ orbitSet ∧
      counterexampleMap y = counterexampleMap (counterexampleMap x)) := by
    rintro ⟨hnot, _⟩
    exact hnot (counterexampleMap_mem_orbitSet x)
  by_cases hex : ∃ n : ℕ, (counterexampleMap x).1 = orbitVal n ∧
      (counterexampleMap y).1 = orbitVal (n + 1)
  · obtain ⟨n, hnx, hny⟩ := hex
    have hex' : ∃ k : ℕ, (counterexampleMap x).1 = orbitVal k ∧
        (counterexampleMap y).1 = orbitVal (k + 1) := ⟨n, hnx, hny⟩
    have hchoose : Classical.choose hex' = n :=
      orbitVal_injective ((Classical.choose_spec hex').1.symm.trans hnx)
    have hP : counterexamplePerturbation (counterexampleMap x) (counterexampleMap y) =
        (4 / 3 : ℝ) ^ (n + 1) := by
      unfold counterexamplePerturbation
      rw [dite_eq_left hex', hchoose]
    have hLHS : counterexamplePerturbedDist (counterexampleMap x) (counterexampleMap y) =
        (1 / 3 : ℝ) ^ n := by
      unfold counterexamplePerturbedDist
      rw [hP, Subtype.dist_eq, Real.dist_eq, hnx, hny,
        abs_of_nonneg (sub_nonneg.mpr (orbitVal_strictAnti.antitone (Nat.le_succ n))),
        orbitVal_sub_succ]
      unfold orbitVal
      rw [pow_succ]
      have hmul : (4 / 3 : ℝ) ^ n * (4 / 3) * ((3 / 4) * (1 / 4 : ℝ) ^ n) =
          ((4 / 3 : ℝ) * (1 / 4)) ^ n := by
        rw [mul_pow]
        ring
      rw [hmul]
      norm_num
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      subst hn0
      have h1 : orbitVal 0 = 1 := by unfold orbitVal; norm_num
      linarith [counterexampleMap_le_quarter x]
    rw [hLHS]
    by_cases hx : x.1 ∈ orbitSet
    · obtain ⟨k, hk⟩ := hx
      have hTx := counterexampleMap_of_mem hk
      have hnk : k + 1 = n := orbitVal_injective (hTx.symm.trans hnx)
      rw [counterexamplePerturbedDist_self_of_mem hk.symm]
      have hpow : (1 / 3 : ℝ) ^ n = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
        rw [← hnk, pow_succ']
      linarith [hD_nonneg y (counterexampleMap y)]
    · have hDx := counterexamplePerturbedDist_self_ge_three hx
      have hpow_le : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [hD_nonneg y (counterexampleMap y)]
  · have hP : counterexamplePerturbation (counterexampleMap x) (counterexampleMap y) = 1 := by
      unfold counterexamplePerturbation
      rw [dite_eq_right hex, ite_eq_right hnot_mem]
    have hLHS : counterexamplePerturbedDist (counterexampleMap x) (counterexampleMap y) =
        dist (counterexampleMap x) (counterexampleMap y) := by
      unfold counterexamplePerturbedDist
      rw [hP, one_mul]
    rw [hLHS]
    have hdist_quarter : dist (counterexampleMap x) (counterexampleMap y) ≤ 1 / 4 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor
      · linarith [(counterexampleMap x).2.1, counterexampleMap_le_quarter y]
      · linarith [(counterexampleMap y).2.1, counterexampleMap_le_quarter x]
    by_cases hx : x.1 ∈ orbitSet
    · by_cases hy : y.1 ∈ orbitSet
      · obtain ⟨k, hk⟩ := hx
        obtain ⟨m, hm⟩ := hy
        rw [counterexamplePerturbedDist_self_of_mem hk.symm,
          counterexamplePerturbedDist_self_of_mem hm.symm]
        rcases le_total k m with hkm | hmk
        · have hanti : orbitVal (m + 1) ≤ orbitVal (k + 1) :=
            orbitVal_strictAnti.antitone (Nat.succ_le_succ hkm)
          have hdist_eq : dist (counterexampleMap x) (counterexampleMap y) ≤
              (1 / 4 : ℝ) ^ (k + 1) := by
            rw [Subtype.dist_eq, Real.dist_eq, counterexampleMap_of_mem hk,
              counterexampleMap_of_mem hm, abs_of_nonneg (sub_nonneg.mpr hanti)]
            linarith [orbitVal_pos (m + 1), show orbitVal (k + 1) = (1 / 4 : ℝ) ^ (k + 1) from rfl]
          have hpow_le : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
            rw [← pow_succ']
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)
          have hDy_nonneg : 0 ≤ (1 / 3 : ℝ) ^ m := by positivity
          linarith
        · have hanti : orbitVal (k + 1) ≤ orbitVal (m + 1) :=
            orbitVal_strictAnti.antitone (Nat.succ_le_succ hmk)
          have hdist_eq : dist (counterexampleMap x) (counterexampleMap y) ≤
              (1 / 4 : ℝ) ^ (m + 1) := by
            rw [Subtype.dist_eq, Real.dist_eq, counterexampleMap_of_mem hk,
              counterexampleMap_of_mem hm, abs_of_nonpos (sub_nonpos.mpr hanti)]
            linarith [orbitVal_pos (k + 1), show orbitVal (m + 1) = (1 / 4 : ℝ) ^ (m + 1) from rfl]
          have hpow_le : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by
            rw [← pow_succ']
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 1)
          have hDx_nonneg : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
          linarith
      · linarith [counterexamplePerturbedDist_self_ge_three hy, hD_nonneg x (counterexampleMap x)]
    · linarith [counterexamplePerturbedDist_self_ge_three hx, hD_nonneg y (counterexampleMap y)]

/-- `counterexamplePerturbedDist` and `counterexamplePerturbation` define a complete new type
perturbed metric space on $[0, 1]$. -/
theorem counterexample_isCompleteNewTypePerturbedMetric :
    ∃ h : IsNewTypePerturbedMetric counterexamplePerturbedDist counterexamplePerturbation,
      IsNewTypePerturbedComplete h := by
  have : Nonempty CounterexampleSpace := ⟨⟨0, by constructor <;> norm_num⟩⟩
  let h : IsNewTypePerturbedMetric counterexamplePerturbedDist counterexamplePerturbation :=
    IsNewTypePerturbedMetric.ofMetricSpace
      (m := (inferInstance : MetricSpace CounterexampleSpace))
      zero_lt_one counterexamplePerturbation_ge_one
  have hm : h.metricSpace = (inferInstance : MetricSpace CounterexampleSpace) :=
    IsNewTypePerturbedMetric.metricSpace_ofMetricSpace
      (m := (inferInstance : MetricSpace CounterexampleSpace))
      zero_lt_one counterexamplePerturbation_ge_one
  refine ⟨h, ?_⟩
  rw [isNewTypePerturbedComplete_iff h, hm]
  exact isClosed_Icc.completeSpace_coe

/-- `counterexampleMap` is a new type perturbed Kannan mapping with constant $\alpha = 1 / 3$. -/
theorem counterexample_isNewTypePerturbedKannan :
    IsNewTypePerturbedKannan counterexamplePerturbedDist (1 / 3) counterexampleMap :=
  isNewTypePerturbedKannan_iff.mpr ⟨by norm_num, by norm_num, counterexamplePerturbedDist_map_le⟩

/-- **Disproof of unrepaired Theorem 2.2**: there exists a complete new type perturbed metric
space $(X, D, P)$ and a new type perturbed Kannan mapping $T : X \to X$ with $\alpha = 1 / 3$
that admits no fixed point in $X$. -/
theorem theorem2_2_false_without_continuity :
    ∃ (X : Type) (D P : X → X → ℝ) (h : IsNewTypePerturbedMetric D P)
      (T : X → X) (α : ℝ),
      IsNewTypePerturbedComplete h ∧
      IsNewTypePerturbedKannan D α T ∧
      ¬ ∃ x : X, T x = x := by
  obtain ⟨h, hcomp⟩ := counterexample_isCompleteNewTypePerturbedMetric
  refine ⟨CounterexampleSpace, counterexamplePerturbedDist, counterexamplePerturbation,
    h, counterexampleMap, 1 / 3, hcomp, counterexample_isNewTypePerturbedKannan, ?_⟩
  rintro ⟨x, hx⟩
  exact counterexampleMap_no_fixedPoint x hx

end Counterexample

end Papers.arxiv_2505_22681
