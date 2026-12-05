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

public import Papers.arxiv_2509_04227.EqualDimension
public import Papers.arxiv_2509_04227.SubstitutionContinuity

/-!
# Overlapping Symbolic Renormalization Examples and Continuity-Proof Errata Witnesses

This module formalizes the three overlapping-shift renormalization examples illustrating ,
together with explicit
genuine-carrier counterexamples for the statement and proof discrepancies in ,
, and  of Lu, Steiner, and Zou (`arXiv:2509.04227`).

## Main declarations

* `kneadingMaxRoot_zeroSeq_oneSeq`, `kneadingScaled_zeroSeq_oneSeq`,
  `not_strictMonoOn_kneadingScaled_zeroSeq_oneSeq`,
  `leftExt_rightExt_not_mem_admissiblePairs_zero_zero`:
  counterexamples for strict monotonicity of $\tilde{K}_{\mathbf{a},\mathbf{b}}$ at $s = 0$ and for
  the printed domain $\mathbf{b} \in 0\{0,1\}^\infty$ in .
* `ex4Subst`, `ex4SeqA`, `ex4SeqB`, `ex4_mem_admissiblePairs`, `ex4Seq_eq_evalSeq`,
  `holeDim_ex4Subst_eq`, `eventually_holeDim_eq_ex4Seq`:
  mutual-shift periodic example $((01110)^\infty, (10011)^\infty)$ where `holeDim q₀ q₁` is locally
  constant.
* `ex5SeqA`, `ex5SeqB`, `ex5_mem_admissiblePairs`, `togetherSubst_ex5_formulas`,
  `ex5_approx_mem_admissiblePairs`, `ex5_regime_le_prependWord_leftExt`,
  `ex5_rightExt_lt_prependWord_leftExt`, `ex5_regime_gt_prependWord_leftExt`,
  `ex5_regime_gt_prependWord`, `continuousWithinAt_holeDim_ex5`:
  one-sided shift example $((011)^\infty, 10(011)^\infty)$ with $\varphi'_k(01^\infty) \nearrow
  \mathbf{a}$, both neighborhood regimes, and the counterexample to $r(\mathbf{a}', \mathbf{b}') =
  10\,\ell(\mathbf{a}', \mathbf{b}')$.
* `ex6SeqA`, `ex6SeqB`, `ex6_mem_admissiblePairs`, `togetherSubst_ex6_formulas`,
  `ex6_regime_le_prependWord_leftExt`, `ex6_regime_gt_prependWord`,
  `ex6_regime_subst_sandwich`, `continuousWithinAt_holeDim_ex6`:
  stabilizing one-sided shift example $(011(10)^\infty, 10011(10)^\infty)$ where
  $\varphi'_k(01^\infty) = \mathbf{a}$ for all $k \ge 2$.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  - Proof of  (line 711): `kneadingMaxRoot_zeroSeq_oneSeq`,
    `kneadingScaled_zeroSeq_oneSeq`, `not_strictMonoOn_kneadingScaled_zeroSeq_oneSeq`.
  -  (lines 927--931): `ex4Subst`, `ex4SeqA`, `ex4SeqB`, `ex4_mem_admissiblePairs`,
    `ex4Seq_eq_evalSeq`, `holeDim_ex4Subst_eq`, `eventually_holeDim_eq_ex4Seq`.
  -  (lines 933--940): `ex5SeqA`, `ex5SeqB`, `ex5_mem_admissiblePairs`,
    `togetherSubst_ex5_formulas`, `ex5_approx_mem_admissiblePairs`,
    `ex5_regime_le_prependWord_leftExt`, `ex5_rightExt_lt_prependWord_leftExt`,
    `ex5_regime_gt_prependWord_leftExt`, `ex5_regime_gt_prependWord`,
    `continuousWithinAt_holeDim_ex5`.
  -  (lines 943--951): `ex6SeqA`, `ex6SeqB`, `ex6_mem_admissiblePairs`,
    `togetherSubst_ex6_formulas`, `ex6_regime_le_prependWord_leftExt`, `ex6_regime_gt_prependWord`,
    `ex6_regime_subst_sandwich`, `continuousWithinAt_holeDim_ex6`.
  -  (lines 954--959): `leftExt_rightExt_not_mem_admissiblePairs_zero_zero`.

## Formalization Notes

* Line 711: at $(\mathbf{a}, \mathbf{b}) = (0^\infty, 1^\infty) \in W$,
  `kneadingMaxRoot q₀ q₁ zeroSeq oneSeq = 0` while `kneadingScaled q₀ q₁ zeroSeq oneSeq t = 1` for
  all $t > 0$, so $\tilde{K}_{0^\infty, 1^\infty}$ is constant rather than strictly increasing on
  $(0, \infty)$ (`not_strictMonoOn_kneadingScaled_zeroSeq_oneSeq`).
* Line 938: in the regime $10(011)^k(01)^\infty \preceq \mathbf{b}' \preceq
  10\mathbf{a}'$, the identity $r(\mathbf{a}', \mathbf{b}') = 10\,\ell(\mathbf{a}', \mathbf{b}')$
  overstates the bound $\mathbf{b}' \preceq r(\mathbf{a}', \mathbf{b}') \preceq
  10\,\ell(\mathbf{a}', \mathbf{b}')$ proved in  (line 885): at
  $\mathbf{a}' = (011)^{k+1}(01)^\infty$ and $\mathbf{b}' = 10(011)^k(01)^\infty$, one has
  $r(\mathbf{a}', \mathbf{b}') = \mathbf{b}' \prec 10\,\ell(\mathbf{a}', \mathbf{b}')$
  (`ex5_rightExt_lt_prependWord_leftExt`), and the split between the two right-extremum regimes
  occurs at $10\,\ell(\mathbf{a}', \mathbf{b}')$ rather than $10\mathbf{a}'$.
* Line 954: the printed hypothesis $\mathbf{b} \in 0\{0,1\}^\infty$ is a
  typographical slip for $\mathbf{b} \in 1\{0,1\}^\infty$; for $\mathbf{a} = 0^\infty$ and
  $\mathbf{b} = 01^\infty \in 0\{0,1\}^\infty$, $(\ell(\mathbf{a},\mathbf{b}),
  r(\mathbf{a},\mathbf{b})) \notin W$ (`leftExt_rightExt_not_mem_admissiblePairs_zero_zero`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem renormIdx_succ_eq_of_match_together {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k N : ℕ}
    (hlt : renormIdx a b k < N) (haN : a N = 1) (hbN : b (N - renormIdx a b k) = 0)
    (hpre : ∀ r, renormIdx a b k ≤ r → r < N → a r = b (r - renormIdx a b k)) :
    renormIdx a b (k + 1) = N := by
  have hstep := renormIdx_lt_succ hW ha1 hsh_a k
  have hank1 : a (renormIdx a b (k + 1)) = 1 := apply_renormIdx_eq_one hW ha1 hsh_a (k + 1)
  rcases lt_trichotomy (renormIdx a b (k + 1)) N with h1 | h_eq | h2
  · have hm := hpre (renormIdx a b (k + 1)) hstep.1.le h1
    rw [hank1, hstep.2.2.1] at hm
    exact absurd hm (by decide)
  · exact h_eq
  · have hm := hstep.2.2.2 N hlt.le h2
    rw [haN, hbN] at hm
    exact absurd hm (by decide)

/-! ### 1. Section 3 Continuity-Proof Errata Counterexamples -/

/-- At $(0^\infty, 1^\infty) \in W$, the critical kneading root vanishes for all bases
$q_0, q_1 > 1$. -/
theorem kneadingMaxRoot_zeroSeq_oneSeq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    kneadingMaxRoot q₀ q₁ zeroSeq oneSeq = 0 := by
  rw [kneadingMaxRoot_eq_weightedSubshiftDim hq₀ hq₁ zeroSeq_oneSeq_mem_admissiblePairs]
  exact (weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁
    zeroSeq oneSeq).mpr holeEntropy_zeroSeq_oneSeq

/-- At $(0^\infty, 1^\infty)$, the scaled kneading function equals $1$ identically for all $t > 0$
and $q_1 > 1$. -/
theorem kneadingScaled_zeroSeq_oneSeq (q₀ : ℝ) {q₁ : ℝ} (hq₁ : 1 < q₁) {t : ℝ} (ht : 0 < t) :
    kneadingScaled q₀ q₁ zeroSeq oneSeq t = 1 := by
  have hq₁t : 1 < q₁ ^ t := Real.one_lt_rpow hq₁ ht
  rw [kneadingScaled_def, zeroSeq_def, oneSeq_def, doubleBaseEval_const_zero,
    doubleBaseEval_const_one hq₁t, sub_zero, one_div_mul_cancel (sub_pos.mpr hq₁t).ne']

/-- Counterexample to strict monotonicity of $\tilde{K}_{\mathbf{a},\mathbf{b}}(t)$ on $(0, \infty)$
when $s = 0$: for $(0^\infty, 1^\infty) \in W$ and $q_1 > 1$, `kneadingScaled q₀ q₁ zeroSeq oneSeq`
is not strictly monotone on `Ioi 0`. -/
theorem not_strictMonoOn_kneadingScaled_zeroSeq_oneSeq (q₀ : ℝ) {q₁ : ℝ} (hq₁ : 1 < q₁) :
    ¬ StrictMonoOn (kneadingScaled q₀ q₁ zeroSeq oneSeq) (Ioi 0) := by
  intro hsm
  have hlt := hsm (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num)
    (show (1 : ℝ) < 2 by norm_num)
  rw [kneadingScaled_zeroSeq_oneSeq q₀ hq₁ zero_lt_one,
    kneadingScaled_zeroSeq_oneSeq q₀ hq₁ zero_lt_two] at hlt
  exact lt_irrefl _ hlt

/-- Combined witness at $(0^\infty, 1^\infty)$ for $q_0, q_1 > 1$: $(0^\infty, 1^\infty) \in W$,
`kneadingMaxRoot q₀ q₁ zeroSeq oneSeq = 0`, `kneadingScaled = 1` on $(0, \infty)$, and strict
monotonicity fails on $(0, \infty)$. -/
theorem zeroSeq_oneSeq_kneadingScaled_counterexample {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    (zeroSeq, oneSeq) ∈ admissiblePairs ∧
      kneadingMaxRoot q₀ q₁ zeroSeq oneSeq = 0 ∧
      (∀ t > 0, kneadingScaled q₀ q₁ zeroSeq oneSeq t = 1) ∧
      ¬ StrictMonoOn (kneadingScaled q₀ q₁ zeroSeq oneSeq) (Ioi 0) :=
  ⟨zeroSeq_oneSeq_mem_admissiblePairs, kneadingMaxRoot_zeroSeq_oneSeq hq₀ hq₁,
    fun _ ht ↦ kneadingScaled_zeroSeq_oneSeq q₀ hq₁ ht,
    not_strictMonoOn_kneadingScaled_zeroSeq_oneSeq q₀ hq₁⟩

/-- When both $\mathbf{a} = 0^\infty$ and $\mathbf{b} = 01^\infty$ lie in $0\{0,1\}^\infty$, the
extremum pair $(\ell(\mathbf{a}, \mathbf{b}), r(\mathbf{a}, \mathbf{b}))$ does not belong to
`admissiblePairs`. -/
theorem leftExt_rightExt_not_mem_admissiblePairs_zero_zero :
    zeroSeq 0 = 0 ∧
      prependWord [0] oneSeq 0 = 0 ∧
      (leftExt zeroSeq (prependWord [0] oneSeq),
        rightExt zeroSeq (prependWord [0] oneSeq)) ∉ admissiblePairs := by
  set b := prependWord ([0] : List (Fin 2)) oneSeq
  have hb0 : b 0 = 0 := by dsimp [b]; rw [prependWord_apply_of_lt (by simp)]; rfl
  refine ⟨rfl, hb0, fun hW ↦ ?_⟩
  have hb_mem : b ∈ holeShift zeroSeq b := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases n with _ | n
    · right; rw [shift_zero]
    · right
      have hsh : shift (n + 1) b = oneSeq := by
        dsimp [b]; rw [shift_prependWord_of_le (by simp)]; simp
      rw [hsh]
      exact le_toLex_oneSeq b
  have hr_eq : rightExt zeroSeq b = b := rightExt_eq_self_iff.mpr hb_mem
  have hr1 : rightExt zeroSeq b 0 = 1 := (mem_admissiblePairs_iff.mp hW).2.1
  rw [hr_eq, hb0] at hr1
  exact zero_ne_one hr1

/-! ### 2. Mutual-Shift Constant-Dimension Example (`ex4Subst`, `ex4SeqA`, `ex4SeqB`) -/

/-- Binary order-preserving substitution $\varphi(0) = 011$, $\varphi(1) = 10$. -/
def ex4Subst : BinSubst where
  w0 := [0, 1, 1]
  w1 := [1, 0]
  hw0 := ⟨[1, 1], rfl⟩
  hw1 := ⟨[0], rfl⟩

theorem ex4Subst_def : ex4Subst = ⟨[0, 1, 1], [1, 0], ⟨[1, 1], rfl⟩, ⟨[0], rfl⟩⟩ := rfl

/-- Left periodic endpoint $\mathbf{a} = (01110)^\infty$. -/
def ex4SeqA : ℕ → Fin 2 := periodicWord [0, 1, 1, 1, 0]

theorem ex4SeqA_def : ex4SeqA = periodicWord [0, 1, 1, 1, 0] := rfl

/-- Right periodic endpoint $\mathbf{b} = (10011)^\infty$. -/
def ex4SeqB : ℕ → Fin 2 := periodicWord [1, 0, 0, 1, 1]

theorem ex4SeqB_def : ex4SeqB = periodicWord [1, 0, 0, 1, 1] := rfl

private theorem shift_periodicWord_rot (u v : List (Fin 2)) (hne : v ++ u ≠ []) :
    shift u.length (periodicWord (u ++ v)) = periodicWord (v ++ u) := by
  symm
  rw [periodicWord_eq_iff_prependWord_eq hne]
  have hp : prefixList (periodicWord (u ++ v)) u.length = u :=
    List.ext_getElem (by simp) fun s _ hs2 ↦ by
      rw [getElem_prefixList, periodicWord_apply_of_lt (by simp; omega),
        List.getElem_append_left hs2]
  have htail : prependWord u (shift u.length (periodicWord (u ++ v))) = periodicWord (u ++ v) := by
    have hps := prependWord_prefixList_shift (periodicWord (u ++ v)) u.length
    rwa [hp] at hps
  have h1 : prependWord u (prependWord (v ++ u) (shift u.length (periodicWord (u ++ v)))) =
      prependWord u (shift u.length (periodicWord (u ++ v))) := by
    rw [← prependWord_append, ← List.append_assoc, prependWord_append, htail,
      prependWord_periodicWord]
  simpa only [shift_length_prependWord] using congrArg (shift u.length) h1

/-- The mutual-shift periodic pair `(ex4SeqA, ex4SeqB)` belongs to `admissiblePairs`. -/
theorem ex4_mem_admissiblePairs : (ex4SeqA, ex4SeqB) ∈ admissiblePairs := by
  have ha0 : ex4SeqA 0 = 0 := by rw [ex4SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl
  have hb0 : ex4SeqB 0 = 1 := by rw [ex4SeqB_def, periodicWord_apply_of_lt (by simp)]; rfl
  have hsh3 : shift 3 ex4SeqA = ex4SeqB := by
    simpa [ex4SeqA_def, ex4SeqB_def] using
      shift_periodicWord_rot [0, 1, 1] [1, 0] (by simp)
  have ha_mem : ex4SeqA ∈ holeShift ex4SeqA ex4SeqB := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    have hmul : shift (n / 5 * 5) ex4SeqA = ex4SeqA := by
      simpa [ex4SeqA_def] using shift_mul_length_periodicWord [0, 1, 1, 1, 0] (n / 5)
    have hdiv : shift n ex4SeqA = shift (n % 5) ex4SeqA := by
      conv_lhs => rw [← Nat.div_add_mod' n 5, shift_add, hmul]
    rw [hdiv]
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
      h0 | h1 | h2 | h3 | h4
    · left; rw [h0, shift_zero]
    · right; rw [h1, show shift 1 ex4SeqA = periodicWord [1, 1, 1, 0, 0] from by
        simpa [ex4SeqA_def] using shift_periodicWord_rot [0] [1, 1, 1, 0] (by simp), ex4SeqB_def]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; decide
    · right; rw [h2, show shift 2 ex4SeqA = periodicWord [1, 1, 0, 0, 1] from by
        simpa [ex4SeqA_def] using shift_periodicWord_rot [0, 1] [1, 1, 0] (by simp), ex4SeqB_def]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; decide
    · right; rw [h3, hsh3]
    · left; rw [h4, show shift 4 ex4SeqA = periodicWord [0, 0, 1, 1, 1] from by
        simpa [ex4SeqA_def] using shift_periodicWord_rot [0, 1, 1, 1] [0] (by simp), ex4SeqA_def]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; decide
  have hb_mem : ex4SeqB ∈ holeShift ex4SeqA ex4SeqB := by
    have hm := mapsTo_shift_holeShift ex4SeqA ex4SeqB 3 ha_mem
    rwa [hsh3] at hm
  exact ⟨ha0, hb0, ha_mem, hb_mem⟩

/-- Representation $\mathbf{a} = \varphi((01)^\infty)$ and $\mathbf{b} = \varphi((10)^\infty)$ for
`ex4Subst`. -/
theorem ex4Seq_eq_evalSeq :
    ex4SeqA = ex4Subst.evalSeq (periodicWord [0, 1]) ∧
      ex4SeqB = ex4Subst.evalSeq (periodicWord [1, 0]) := by
  refine ⟨?_, ?_⟩
  · rw [ex4Subst.evalSeq_periodicWord (by simp)]; rfl
  · rw [ex4Subst.evalSeq_periodicWord (by simp)]; rfl

private theorem holeShift_prependWord_0110_1001_eq_periodicWord_01_10 :
    holeShift (prependWord [0, 1, 1, 0] (periodicWord [0, 1]))
        (prependWord [1, 0, 0, 1] (periodicWord [1, 0])) =
      holeShift (periodicWord [0, 1]) (periodicWord [1, 0]) := by
  let A := prependWord ([0, 1, 1, 0] : List (Fin 2)) (periodicWord [0, 1])
  let B := prependWord ([1, 0, 0, 1] : List (Fin 2)) (periodicWord [1, 0])
  have hshA : shift 2 A = prependWord [1, 0] (periodicWord [0, 1]) := by
    simpa [A] using shift_prependWord_of_lt (w := [0, 1, 1, 0]) (k := 2) (by simp) _
  have hA_lt : toLex A < toLex (shift 2 A) := by
    rw [hshA]
    exact toLex_lt_of_zero_one (by dsimp [A]; rw [prependWord_apply_of_lt (by simp)]; rfl)
      (by rw [prependWord_apply_of_lt (by simp)]; rfl)
  have hshA_lt_B : toLex (shift 2 A) < toLex B := by
    rw [hshA]
    refine toLex_lt_of_prefix_eq (k := 4) (fun s hs ↦ ?_) ?_
    · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
      · dsimp [B]; rw [prependWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · dsimp [B]; rw [prependWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · dsimp [B]; rw [prependWord_apply_of_le (by simp), prependWord_apply_of_lt (by simp),
          periodicWord_apply_of_lt (by simp)]; rfl
      · dsimp [B]; rw [prependWord_apply_of_le (by simp), prependWord_apply_of_lt (by simp),
          periodicWord_apply_of_lt (by simp)]; rfl
    · dsimp [B]
      rw [prependWord_apply_of_le (by simp), prependWord_apply_of_le (by simp),
        periodicWord_apply_of_ne_nil (by simp), periodicWord_apply_of_lt (by simp)]
      decide
  have hprefA : prefixList A 2 = [0, 1] := by
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rw [getElem_prefixList]; dsimp [A]; rw [prependWord_apply_of_lt (by simp at hs1; simp; omega)]
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  have heq1 : holeShift A B = holeShift (periodicWord [0, 1]) B := by
    rw [holeShift_eq_periodicWord_left (by omega : 1 ≤ 2) hA_lt hshA_lt_B, hprefA]
  have hshB : shift 2 B = prependWord [0, 1] (periodicWord [1, 0]) := by
    simpa [B] using shift_prependWord_of_lt (w := [1, 0, 0, 1]) (k := 2) (by simp) _
  have hp_lt_shB : toLex (periodicWord [0, 1]) < toLex (shift 2 B) := by
    rw [hshB]
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rw [periodicWord_apply_of_lt (by simp; omega), prependWord_apply_of_lt (by simp; omega)]
    · rw [periodicWord_apply_of_ne_nil (by simp), prependWord_apply_of_le (by simp),
        periodicWord_apply_of_lt (by simp)]; decide
  have hshB_lt_B : toLex (shift 2 B) < toLex B := by
    rw [hshB]
    exact toLex_lt_of_zero_one (by rw [prependWord_apply_of_lt (by simp)]; rfl)
      (by dsimp [B]; rw [prependWord_apply_of_lt (by simp)]; rfl)
  have hprefB : prefixList B 2 = [1, 0] := by
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rw [getElem_prefixList]; dsimp [B]; rw [prependWord_apply_of_lt (by simp at hs1; simp; omega)]
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  exact heq1.trans (by
    rw [holeShift_eq_periodicWord_right (by omega : 1 ≤ 2) hp_lt_shB hshB_lt_B, hprefB])

/-- Dimension invariance $d_{q_0,q_1}(\varphi(0^\infty), \varphi(1^\infty)) =
d_{q_0,q_1}(\varphi(0110(01)^\infty), \varphi(1001(10)^\infty))$ for `ex4Subst` and
$q_0, q_1 > 1$. -/
theorem holeDim_ex4Subst_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    holeDim q₀ q₁ (ex4Subst.evalSeq zeroSeq) (ex4Subst.evalSeq oneSeq) =
      holeDim q₀ q₁ (ex4Subst.evalSeq (prependWord [0, 1, 1, 0] (periodicWord [0, 1])))
        (ex4Subst.evalSeq (prependWord [1, 0, 0, 1] (periodicWord [1, 0]))) := by
  have ha0 : prependWord [0, 1, 1, 0] (periodicWord [0, 1]) 0 = 0 := by
    rw [prependWord_apply_of_lt (by simp)]; rfl
  have hb0 : prependWord [1, 0, 0, 1] (periodicWord [1, 0]) 0 = 1 := by
    rw [prependWord_apply_of_lt (by simp)]; rfl
  have hent0 : holeEntropy (prependWord [0, 1, 1, 0] (periodicWord [0, 1]))
      (prependWord [1, 0, 0, 1] (periodicWord [1, 0])) = 0 := by
    refine holeEntropy_eq_zero_of_countable_of_zero_one ha0 hb0 ?_
    rw [holeShift_prependWord_0110_1001_eq_periodicWord_01_10]
    exact countable_holeShift_periodicWord_01_10
  exact (holeDim_evalSeq_eq_of_holeEntropy_eq_zero hq₀ hq₁ ex4Subst ha0 hb0 hent0).symm

/-- Local constancy of `holeDim q₀ q₁` in a neighborhood of `(ex4SeqA, ex4SeqB)` for
$q_0, q_1 > 1$. -/
theorem eventually_holeDim_eq_ex4Seq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (ex4SeqA, ex4SeqB),
      holeDim q₀ q₁ p.1 p.2 = holeDim q₀ q₁ ex4SeqA ex4SeqB := by
  let A := prependWord ([0, 1, 1, 0] : List (Fin 2)) (periodicWord [0, 1])
  let B := prependWord ([1, 0, 0, 1] : List (Fin 2)) (periodicWord [1, 0])
  obtain ⟨ha_eq, hb_eq⟩ := ex4Seq_eq_evalSeq
  have h0_lt_a : toLex (ex4Subst.evalSeq zeroSeq) < toLex ex4SeqA := by
    rw [ha_eq, ex4Subst.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
    · obtain rfl : s = 0 := by omega
      rw [zeroSeq_apply, periodicWord_apply_of_lt (by simp)]; rfl
    · rw [zeroSeq_apply, periodicWord_apply_of_lt (by simp)]; decide
  have ha_lt_A : toLex ex4SeqA < toLex (ex4Subst.evalSeq A) := by
    rw [ha_eq, ex4Subst.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · dsimp [A]; rw [periodicWord_apply_of_lt (by simp; omega),
        prependWord_apply_of_lt (by simp; omega)]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
    · dsimp [A]; rw [periodicWord_apply_of_ne_nil (by simp), prependWord_apply_of_lt (by simp)]
      decide
  have hB_lt_b : toLex (ex4Subst.evalSeq B) < toLex ex4SeqB := by
    rw [hb_eq, ex4Subst.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · dsimp [B]; rw [prependWord_apply_of_lt (by simp; omega),
        periodicWord_apply_of_lt (by simp; omega)]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
    · dsimp [B]; rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_ne_nil (by simp)]
      decide
  have hb_lt_1 : toLex ex4SeqB < toLex (ex4Subst.evalSeq oneSeq) := by
    rw [hb_eq, ex4Subst.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
    · obtain rfl : s = 0 := by omega
      rw [periodicWord_apply_of_lt (by simp), oneSeq_apply]; rfl
    · rw [periodicWord_apply_of_lt (by simp), oneSeq_apply]; decide
  have hU : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (ex4SeqA, ex4SeqB),
      (toLex (ex4Subst.evalSeq zeroSeq) < toLex p.1 ∧ toLex p.1 < toLex (ex4Subst.evalSeq A)) ∧
      (toLex (ex4Subst.evalSeq B) < toLex p.2 ∧ toLex p.2 < toLex (ex4Subst.evalSeq oneSeq)) :=
    Filter.Eventually.and
      (IsOpen.mem_nhds ((isOpen_lexOpenInterval _ _).preimage continuous_fst) ⟨h0_lt_a, ha_lt_A⟩)
      (IsOpen.mem_nhds ((isOpen_lexOpenInterval _ _).preimage continuous_snd) ⟨hB_lt_b, hb_lt_1⟩)
  have hha0 : periodicWord [0, 1] 0 = 0 := by rw [periodicWord_apply_of_lt (by simp)]; rfl
  have hhb0 : periodicWord [1, 0] 0 = 1 := by rw [periodicWord_apply_of_lt (by simp)]; rfl
  have hdim_self : holeDim q₀ q₁ ex4SeqA ex4SeqB =
      holeDim q₀ q₁ (ex4Subst.evalSeq zeroSeq) (ex4Subst.evalSeq oneSeq) := by
    rw [ha_eq, hb_eq]
    exact holeDim_evalSeq_eq_of_holeEntropy_eq_zero hq₀ hq₁ ex4Subst hha0 hhb0
      holeEntropy_periodicWord_01_10_eq_zero
  filter_upwards [hU] with p ⟨hp1, hp2⟩
  rw [hdim_self]
  refine le_antisymm ?_ (holeDim_mono (holeShift_mono hp1.1.le hp2.2.le))
  exact (holeDim_mono (holeShift_mono hp1.2.le hp2.1.le)).trans_eq
    (holeDim_ex4Subst_eq hq₀ hq₁).symm

/-! ### 2b. Shared One-Sided Shift Helpers for `ex5` and `ex6` -/

private theorem holeDim_periodicWord_prefixList_eq (q₀ q₁ : ℝ) {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) {m : ℕ} (hm : 1 ≤ m) (hshb : shift m b = a) :
    holeDim q₀ q₁ a (periodicWord (prefixList b m)) = holeDim q₀ q₁ a b := by
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  set P := periodicWord (prefixList b m)
  have hP_gt_b : toLex b < toLex P := by
    have hne : prefixList b m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [toLex_lt_periodicWord_iff hne]
    conv_lhs => rw [← prependWord_prefixList_shift b m]
    rw [toLex_prependWord_lt_iff, hshb]
    exact toLex_lt_of_zero_one ha0 hb0
  refine le_antisymm (holeDim_mono (holeShift_mono le_rfl hP_gt_b.le)) ?_
  have hcov : holeShift a b ⊆ holeShift a P ∪ ⋃ w : List (Fin 2), {prependWord w b} :=
    fun x hx ↦ by
      by_cases hx' : x ∈ holeShift a P
      · exact .inl hx'
      · exact .inr (holeShift_sdiff_periodicWord_prefixList_subset hW hm hshb ⟨hx, hx'⟩)
  have hc_tail : (doubleBaseEval q₀ q₁ '' ⋃ w : List (Fin 2), {prependWord w b}).Countable :=
    (countable_iUnion fun _ ↦ countable_singleton _).image _
  have hdimH_le : dimH (doubleBaseEval q₀ q₁ '' holeShift a b) ≤
      dimH (doubleBaseEval q₀ q₁ '' holeShift a P) := by
    calc dimH (doubleBaseEval q₀ q₁ '' holeShift a b)
        ≤ dimH (doubleBaseEval q₀ q₁ '' (holeShift a P ∪ ⋃ w : List (Fin 2), {prependWord w b})) :=
          dimH_mono (image_mono hcov)
      _ = max (dimH (doubleBaseEval q₀ q₁ '' holeShift a P))
            (dimH (doubleBaseEval q₀ q₁ '' ⋃ w : List (Fin 2), {prependWord w b})) := by
          rw [image_union, dimH_union]
      _ = dimH (doubleBaseEval q₀ q₁ '' holeShift a P) := by
          rw [hc_tail.dimH_zero, max_eq_left zero_le]
  exact ENNReal.toReal_mono (dimH_real_ne_top _) hdimH_le

private theorem regime_le_prependWord_10_leftExt {a₀ a' b' : ℕ → Fin 2}
    (hW₀ : (a₀, periodicWord [1, 0]) ∈ admissiblePairs) (ha₀1 : a₀ 1 = 1)
    (ha_lo : toLex a₀ ≤ toLex a') (ha'0 : a' 0 = 0)
    (hb_hi : toLex b' ≤ toLex (prependWord [1, 0] (leftExt a' b'))) :
    (toLex a₀ ≤ toLex (leftExt a' b') ∧ toLex (leftExt a' b') ≤ toLex a') ∧
      toLex b' ≤ toLex (rightExt a' b') ∧
      toLex (rightExt a' b') ≤ toLex (prependWord [1, 0] (leftExt a' b')) := by
  set L := leftExt a' b'
  obtain ⟨ha₀0, _, ha₀_mem, _⟩ := mem_admissiblePairs_iff.mp hW₀
  have hL_le : toLex L ≤ toLex a' := toLex_leftExt_le a' b'
  have hL0 : L 0 = 0 := by
    have hle := Pi.apply_le_of_toLex hL_le fun _ hs ↦ (Nat.not_lt_zero _ hs).elim
    rw [ha'0] at hle
    rcases fin2_eq_zero_or_one (L 0) with h0 | h1
    · exact h0
    · rw [h1] at hle; exact absurd hle (by decide)
  have h10L_lt : toLex (prependWord [1, 0] L) < toLex (periodicWord [1, 0]) := by
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rw [prependWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega)]
    · rw [prependWord_apply_of_le (by simp), show 2 - ([1, 0] : List (Fin 2)).length = 0 from rfl,
        hL0, periodicWord_apply_of_ne_nil (by simp)]
      decide
  have hsub : holeShift a₀ (periodicWord [1, 0]) ⊆ holeShift a' b' :=
    holeShift_mono ha_lo (hb_hi.trans h10L_lt.le)
  have ha₀_le_L : toLex a₀ ≤ toLex L := le_toLex_leftExt (hsub ha₀_mem) ha_lo
  refine ⟨⟨ha₀_le_L, hL_le⟩, toLex_le_rightExt a' b', toLex_rightExt_le ?_ hb_hi⟩
  rw [mem_holeShift_iff_le_or_le]; intro n
  rcases n with _ | _ | n
  · right; rw [shift_zero]; exact hb_hi
  · left
    have hsh1 : shift 1 (prependWord [1, 0] L) = prependWord [0] L := by
      simpa using shift_prependWord_of_lt (w := [1, 0]) (k := 1) (by simp) L
    rw [hsh1]
    have h0L_lt : toLex (prependWord [0] L) < toLex a₀ := by
      refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
      · obtain rfl : s = 0 := by omega
        rw [prependWord_apply_of_lt (by simp), ha₀0]; rfl
      · rw [prependWord_apply_of_le (by simp),
          show 1 - ([0] : List (Fin 2)).length = 0 from rfl, hL0, ha₀1]; decide
    exact h0L_lt.le.trans ha_lo
  · have hsh2 : shift (n + 2) (prependWord [1, 0] L) = shift n L := by
      rw [Nat.add_comm n 2, shift_add,
        show shift 2 (prependWord [1, 0] L) = L from shift_length_prependWord [1, 0] L]
    rw [hsh2]
    simpa only [shift_zero] using mem_holeShift_iff_le_or_le.mp
      (mapsTo_shift_holeShift a' b' n (leftExt_mem_holeShift a' b')) 0

private theorem regime_gt_prependWord_10_leftExt {a₀ a' b' : ℕ → Fin 2}
    (hW₀ : (a₀, periodicWord [1, 0]) ∈ admissiblePairs)
    (ha_lo : toLex a₀ ≤ toLex a') (ha'0 : a' 0 = 0)
    (hb_lo : toLex (prependWord [1, 0] (leftExt a' b')) < toLex b')
    (hb_hi : toLex b' ≤ toLex (periodicWord [1, 0])) :
    (toLex a₀ ≤ toLex (leftExt a' b') ∧ toLex (leftExt a' b') ≤ toLex a') ∧
      rightExt a' b' = periodicWord [1, 0] := by
  set L := leftExt a' b'
  set P := periodicWord ([1, 0] : List (Fin 2))
  obtain ⟨_, hP0, ha₀_mem, hP_mem⟩ := mem_admissiblePairs_iff.mp hW₀
  have hsub : holeShift a₀ P ⊆ holeShift a' b' := holeShift_mono ha_lo hb_hi
  have ha₀_le_L : toLex a₀ ≤ toLex L := le_toLex_leftExt (hsub ha₀_mem) ha_lo
  have hL_le : toLex L ≤ toLex a' := toLex_leftExt_le a' b'
  have hb'_le_r : toLex b' ≤ toLex (rightExt a' b') := toLex_le_rightExt a' b'
  have hr_le_P : toLex (rightExt a' b') ≤ toLex P := toLex_rightExt_le (hsub hP_mem) hb_hi
  refine ⟨⟨ha₀_le_L, hL_le⟩, ?_⟩
  rcases eq_or_lt_of_le hb_hi with hb_eq | hb_lt
  · exact toLex_inj.mp (le_antisymm hr_le_P (hb_eq ▸ hb'_le_r))
  · have hb'_pre : ∀ s (hs : s < 2), b' s = ([1, 0] : List (Fin 2))[s]'(by simp; omega) :=
      fun s hs ↦ by
        have hpre := prefix_eq_of_toLex_le_of_prefix_eq (n := 2) hb_lo.le hb_hi fun j hj ↦ by
          dsimp [P]
          rw [prependWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega)]
        rw [hpre s hs, prependWord_apply_of_lt (by simp; omega)]
    have hpref_b' : prefixList b' 2 = [1, 0] :=
      List.ext_getElem (by simp) fun s hs1 _ ↦ by
        rw [getElem_prefixList, hb'_pre s (by simpa using hs1)]
    have hL_lt_sh : toLex L < toLex (shift 2 b') := by
      conv_rhs at hb_lo => rw [← prependWord_prefixList_shift b' 2, hpref_b']
      exact (toLex_prependWord_lt_iff _).mp hb_lo
    have hsh_lt_b' : toLex (shift 2 b') < toLex b' := by
      by_contra hnot
      have hle : toLex b' ≤ toLex (shift 2 b') := le_of_not_gt hnot
      have hne : prefixList b' 2 ≠ [] := List.ne_nil_of_length_pos (by simp)
      have hper_le : toLex (periodicWord (prefixList b' 2)) ≤ toLex b' := by
        rw [toLex_periodicWord_le_iff hne]
        conv_rhs => rw [← prependWord_prefixList_shift b' 2]
        exact (toLex_prependWord_le_iff _).mpr hle
      rw [hpref_b'] at hper_le
      exact hb_lt.not_ge hper_le
    have heq1 : holeShift a' b' = holeShift L b' := by
      refine Subset.antisymm (fun x hx ↦ ?_) (holeShift_mono hL_le le_rfl)
      rw [mem_holeShift_iff_le_or_le]; intro n
      rcases mem_holeShift_iff_le_or_le.mp hx n with hle | hge
      · exact .inl (le_toLex_leftExt (mapsTo_shift_holeShift _ _ n hx) hle)
      · exact .inr hge
    have heq2 : holeShift L b' = holeShift L P := by
      rw [holeShift_eq_periodicWord_right (by omega : 1 ≤ 2) hL_lt_sh hsh_lt_b', hpref_b']
    have hL0 : L 0 = 0 := by
      have hle := Pi.apply_le_of_toLex hL_le fun _ hs ↦ (Nat.not_lt_zero _ hs).elim
      rw [ha'0] at hle
      rcases fin2_eq_zero_or_one (L 0) with h0 | h1
      · exact h0
      · rw [h1] at hle; exact absurd hle (by decide)
    have hr_in_LP : rightExt a' b' ∈ holeShift L P :=
      heq2 ▸ heq1 ▸ rightExt_mem_holeShift a' b'
    have hr0 : rightExt a' b' 0 = 1 := rightExt_zero_of_one (hb'_pre 0 (by omega))
    exact toLex_inj.mp (le_antisymm hr_le_P
      (by simpa using ((mem_holeShift_iff_of_zero_one hL0 hP0).mp hr_in_LP).2 0 hr0))

/-! ### 3. One-Sided Shift Approximation Example (`ex5SeqA`, `ex5SeqB`) -/

/-- Left periodic endpoint $\mathbf{a} = (011)^\infty$. -/
def ex5SeqA : ℕ → Fin 2 := periodicWord [0, 1, 1]

theorem ex5SeqA_def : ex5SeqA = periodicWord [0, 1, 1] := rfl

/-- Right endpoint $\mathbf{b} = 10(011)^\infty$. -/
def ex5SeqB : ℕ → Fin 2 := prependWord [1, 0] (periodicWord [0, 1, 1])

theorem ex5SeqB_def : ex5SeqB = prependWord [1, 0] (periodicWord [0, 1, 1]) := rfl

private theorem shift_011_mod3 (n : ℕ) :
    (n % 3 = 0 ∧ shift n (periodicWord [0, 1, 1]) = periodicWord [0, 1, 1]) ∨
      (n % 3 = 1 ∧ shift n (periodicWord [0, 1, 1]) = periodicWord [1, 1, 0]) ∨
      (n % 3 = 2 ∧ shift n (periodicWord [0, 1, 1]) = periodicWord [1, 0, 1]) := by
  have hmul : shift (n / 3 * 3) (periodicWord [0, 1, 1]) = periodicWord [0, 1, 1] :=
    shift_mul_length_periodicWord [0, 1, 1] (n / 3)
  have hdiv : shift n (periodicWord [0, 1, 1]) = shift (n % 3) (periodicWord [0, 1, 1]) := by
    conv_lhs => rw [← Nat.div_add_mod' n 3, shift_add, hmul]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · left; refine ⟨h0, ?_⟩; rw [hdiv, h0, shift_zero]
  · right; left; refine ⟨h1, ?_⟩; rw [hdiv, h1]
    exact shift_periodicWord_rot [0] [1, 1] (by simp)
  · right; right; refine ⟨h2, ?_⟩; rw [hdiv, h2]
    exact shift_periodicWord_rot [0, 1] [1] (by simp)

/-- Admissibility of `(ex5SeqA, ex5SeqB)` and one-sided shift relation
`shift 2 ex5SeqB = ex5SeqA`. -/
theorem ex5_mem_admissiblePairs :
    (ex5SeqA, ex5SeqB) ∈ admissiblePairs ∧ shift 2 ex5SeqB = ex5SeqA := by
  have hsh2 : shift 2 ex5SeqB = ex5SeqA := by
    rw [ex5SeqB_def, ex5SeqA_def]; exact shift_length_prependWord [1, 0] _
  have ha0 : ex5SeqA 0 = 0 := by rw [ex5SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl
  have hb0 : ex5SeqB 0 = 1 := by rw [ex5SeqB_def, prependWord_apply_of_lt (by simp)]; rfl
  have ha_mem : ex5SeqA ∈ holeShift ex5SeqA ex5SeqB := by
    rw [mem_holeShift_iff_le_or_le, ex5SeqA_def]; intro n
    rcases shift_011_mod3 n with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
    · left; rw [h0]
    · right; rw [h1, ex5SeqB_def]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; decide
    · right; rw [h2, ex5SeqB_def]
      refine (toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_).le
      · rw [prependWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega)]
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
      · rw [prependWord_apply_of_le (by simp),
          show 2 - ([1, 0] : List (Fin 2)).length = 0 from rfl,
          periodicWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; decide
  have hb_mem : ex5SeqB ∈ holeShift ex5SeqA ex5SeqB := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases n with _ | _ | n
    · right; rw [shift_zero]
    · left
      have hsh1 : shift 1 ex5SeqB = prependWord [0] ex5SeqA := by
        simpa [ex5SeqB_def, ex5SeqA_def] using
          shift_prependWord_of_lt (w := [1, 0]) (k := 1) (by simp) (periodicWord [0, 1, 1])
      rw [hsh1]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [prependWord_apply_of_lt (by simp), ha0]; rfl
      · rw [prependWord_apply_of_le (by simp),
          show 1 - ([0] : List (Fin 2)).length = 0 from rfl, ha0, ex5SeqA_def,
          periodicWord_apply_of_lt (by simp)]; decide
    · have hshn : shift (n + 2) ex5SeqB = shift n ex5SeqA := by
        rw [Nat.add_comm n 2, shift_add, hsh2]
      rw [hshn]
      exact mem_holeShift_iff_le_or_le.mp ha_mem n
  exact ⟨⟨ha0, hb0, ha_mem, hb_mem⟩, hsh2⟩

private theorem ex5_shift_a_ne (i : ℕ) : shift i ex5SeqA ≠ ex5SeqB := by
  intro h
  rw [ex5SeqA_def] at h
  rcases shift_011_mod3 i with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
  · have hc := congrFun (h0.symm.trans h) 0
    rw [periodicWord_apply_of_lt (by simp), ex5SeqB_def, prependWord_apply_of_lt (by simp)] at hc
    exact zero_ne_one hc
  · have hc := congrFun (h1.symm.trans h) 1
    rw [periodicWord_apply_of_lt (by simp), ex5SeqB_def, prependWord_apply_of_lt (by simp)] at hc
    exact one_ne_zero hc
  · have hc := congrFun (h2.symm.trans h) 2
    rw [periodicWord_apply_of_lt (by simp), ex5SeqB_def, prependWord_apply_of_le (by simp),
      show 2 - ([1, 0] : List (Fin 2)).length = 0 from rfl,
      periodicWord_apply_of_lt (by simp)] at hc
    exact one_ne_zero hc

private theorem ex5_min_b : ∀ j, 1 ≤ j → j < 2 → shift j ex5SeqB ≠ ex5SeqA := by
  intro j hj1 hj2 h
  obtain rfl : j = 1 := by omega
  have h1 := congrFun h 1
  have hl : shift 1 ex5SeqB 1 = 0 := by
    rw [ex5SeqB_def, shift_apply, prependWord_apply_of_le (by simp),
      show 1 + 1 - ([1, 0] : List (Fin 2)).length = 0 from rfl,
      periodicWord_apply_of_lt (by simp)]; rfl
  have hr : ex5SeqA 1 = 1 := by
    rw [ex5SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl
  rw [hl, hr] at h1
  exact zero_ne_one h1

private theorem renormIdx_ex5_even_odd (j : ℕ) :
    renormIdx ex5SeqA ex5SeqB (2 * j) = 3 * j + 1 ∧
      renormIdx ex5SeqA ex5SeqB (2 * j + 1) = 3 * j + 2 := by
  have hW := ex5_mem_admissiblePairs.1
  have ha1 : ex5SeqA 1 = 1 := by rw [ex5SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl
  have hsh_a : ∀ m ≥ 1, shift m ex5SeqA ≠ ex5SeqB := fun m _ ↦ ex5_shift_a_ne m
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    change renormIdx ex5SeqA ex5SeqB (0 + 1) = 2
    refine renormIdx_succ_eq_of_match_together hW ha1 hsh_a (by simp)
      (by rw [ex5SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl)
      (by rw [ex5SeqB_def, prependWord_apply_of_lt (by simp)]; rfl)
      fun r hr1 hr2 ↦ ?_
    rw [renormIdx_zero] at hr1 ⊢
    obtain rfl : r = 1 := by omega
    rw [ha1, Nat.sub_self, ex5SeqB_def, prependWord_apply_of_lt (by simp)]; rfl
  | succ j ih =>
    have heven : renormIdx ex5SeqA ex5SeqB (2 * (j + 1)) = 3 * (j + 1) + 1 := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      refine renormIdx_succ_eq_of_match_together hW ha1 hsh_a (by rw [ih.2]; omega) ?_ ?_ ?_
      · rw [ex5SeqA_def, periodicWord_apply_of_ne_nil (by simp)]
        have : (3 * (j + 1) + 1) % 3 = 1 := by omega
        simp [this]
      · rw [ih.2, show 3 * (j + 1) + 1 - (3 * j + 2) = 2 by omega, ex5SeqB_def,
          prependWord_apply_of_le (by simp),
          show 2 - ([1, 0] : List (Fin 2)).length = 0 from rfl,
          periodicWord_apply_of_lt (by simp)]; rfl
      · intro r hr1 hr2
        rw [ih.2] at hr1 ⊢
        rcases (by omega : r = 3 * j + 2 ∨ r = 3 * j + 3) with rfl | rfl
        · rw [Nat.sub_self, ex5SeqA_def, periodicWord_apply_of_ne_nil (by simp),
            ex5SeqB_def, prependWord_apply_of_lt (by simp)]
          have : (3 * j + 2) % 3 = 2 := by omega
          simp [this]
        · rw [show 3 * j + 3 - (3 * j + 2) = 1 by omega, ex5SeqA_def,
            periodicWord_apply_of_ne_nil (by simp), ex5SeqB_def,
            prependWord_apply_of_lt (by simp)]
          have : (3 * j + 3) % 3 = 0 := by omega
          simp [this]
    refine ⟨heven, ?_⟩
    refine renormIdx_succ_eq_of_match_together hW ha1 hsh_a (by rw [heven]; omega) ?_ ?_ ?_
    · rw [ex5SeqA_def, periodicWord_apply_of_ne_nil (by simp)]
      have : (3 * (j + 1) + 2) % 3 = 2 := by omega
      simp [this]
    · rw [heven, show 3 * (j + 1) + 2 - (3 * (j + 1) + 1) = 1 by omega,
        ex5SeqB_def, prependWord_apply_of_lt (by simp)]; rfl
    · intro r hr1 hr2
      rw [heven] at hr1 ⊢
      obtain rfl : r = 3 * (j + 1) + 1 := by omega
      rw [Nat.sub_self, ex5SeqA_def, periodicWord_apply_of_ne_nil (by simp),
        ex5SeqB_def, prependWord_apply_of_lt (by simp)]
      have : (3 * (j + 1) + 1) % 3 = 1 := by omega
      simp [this]

private theorem prefixList_ex5SeqA_3k (k : ℕ) :
    prefixList ex5SeqA (3 * k) = (List.replicate k [0, 1, 1]).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, prefixList_add, ih, List.replicate_succ',
      List.flatten_append, List.flatten_singleton]
    congr 1
    rw [ex5SeqA_def, show 3 * k = k * ([0, 1, 1] : List (Fin 2)).length by simp [Nat.mul_comm],
      shift_mul_length_periodicWord]
    exact prefixList_periodicWord_length (u := [0, 1, 1])

/-- Substitution formulas for `togetherSubst ex5SeqA ex5SeqB 2`: for all $k \ge 1$,
$\varphi'_k(1) = 10$, $\varphi'_{2k-1}(0) = (011)^{k-1}01$, and
$\varphi'_{2k}(0) = (011)^k 0$. -/
theorem togetherSubst_ex5_formulas {k : ℕ} (hk : 1 ≤ k) :
    (togetherSubst ex5SeqA ex5SeqB 2 k).w1 = [1, 0] ∧
      (togetherSubst ex5SeqA ex5SeqB 2 (2 * k - 1)).w0 =
        (List.replicate (k - 1) [0, 1, 1]).flatten ++ [0, 1] ∧
      (togetherSubst ex5SeqA ex5SeqB 2 (2 * k)).w0 =
        (List.replicate k [0, 1, 1]).flatten ++ [0] := by
  have hW := ex5_mem_admissiblePairs.1
  have ha1 : ex5SeqA 1 = 1 := by rw [ex5SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl
  have hsh_a : ∀ m ≥ 1, shift m ex5SeqA ≠ ex5SeqB := fun m _ ↦ ex5_shift_a_ne m
  refine ⟨?_, ?_, ?_⟩
  · rw [togetherSubst_w1 hW ha1 hsh_a (by omega) k, ex5SeqB_def]
    exact prefixList_prependWord_length [1, 0] _
  · rw [togetherSubst_w0 hW ha1 hsh_a (by omega) (2 * k - 1),
      show 2 * k - 1 = 2 * (k - 1) + 1 by omega, (renormIdx_ex5_even_odd (k - 1)).2,
      prefixList_add, prefixList_ex5SeqA_3k]
    congr 1
    rw [ex5SeqA_def,
      show 3 * (k - 1) = (k - 1) * ([0, 1, 1] : List (Fin 2)).length by simp [Nat.mul_comm],
      shift_mul_length_periodicWord]
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rw [getElem_prefixList, periodicWord_apply_of_lt (by simp at hs1; simp; omega)]
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  · rw [togetherSubst_w0 hW ha1 hsh_a (by omega) (2 * k), (renormIdx_ex5_even_odd k).1,
      prefixList_add, prefixList_ex5SeqA_3k]
    congr 1
    rw [ex5SeqA_def, show 3 * k = k * ([0, 1, 1] : List (Fin 2)).length by simp [Nat.mul_comm],
      shift_mul_length_periodicWord]
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    obtain rfl : s = 0 := by simp at hs1; omega
    rw [getElem_prefixList, periodicWord_apply_of_lt (by simp)]; rfl

/-- For every $k \ge 0$, $(((011)^k (01)^\infty), (10)^\infty) \in W$. -/
theorem ex5_approx_mem_admissiblePairs (k : ℕ) :
    (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1]),
      periodicWord [1, 0]) ∈ admissiblePairs := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using periodicWord_01_10_mem_admissiblePairs
  · have hW := ex5_mem_admissiblePairs.1
    have ha1 : ex5SeqA 1 = 1 := by rw [ex5SeqA_def, periodicWord_apply_of_lt (by simp)]; rfl
    have hsh_a : ∀ m ≥ 1, shift m ex5SeqA ≠ ex5SeqB := fun m _ ↦ ex5_shift_a_ne m
    have hmk : 2 < renormIdx ex5SeqA ex5SeqB (2 * k) := by
      rw [(renormIdx_ex5_even_odd k).1]; omega
    have hadm := togetherSubst_mem_admissiblePairs hW ha1 hsh_a (by omega : 1 ≤ 2)
      ex5_mem_admissiblePairs.2 ex5_min_b hmk
    obtain ⟨_, _, hw0⟩ := togetherSubst_ex5_formulas (by omega : 1 ≤ k)
    have hA : (togetherSubst ex5SeqA ex5SeqB 2 (2 * k)).evalSeq (prependWord [0] oneSeq) =
        prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1]) := by
      rw [(togetherSubst ex5SeqA ex5SeqB 2 (2 * k)).evalSeq_prependWord,
        BinSubst.evalWord_singleton, BinSubst.word_zero,
        (togetherSubst ex5SeqA ex5SeqB 2 (2 * k)).evalSeq_oneSeq, hw0,
        (togetherSubst_ex5_formulas (by omega : 1 ≤ 2 * k)).1, prependWord_append]
      congr 1
      ext n
      rcases n with _ | n
      · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · simp only [prependWord_apply_of_le (by simp : ([0] : List (Fin 2)).length ≤ n + 1),
          Nat.add_sub_cancel,
          periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ []),
          periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ []),
          List.length_cons, List.length_nil]
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
          have h1 : (n + 1) % 2 = 1 - n % 2 := by omega
        · simp [hn, h1]
        · simp [hn, h1]
    have hB : (togetherSubst ex5SeqA ex5SeqB 2 (2 * k)).evalSeq oneSeq = periodicWord [1, 0] := by
      rw [(togetherSubst ex5SeqA ex5SeqB 2 (2 * k)).evalSeq_oneSeq,
        (togetherSubst_ex5_formulas (by omega : 1 ≤ 2 * k)).1]
    rwa [hA, hB] at hadm

private theorem ex5_uk_zero {k : ℕ} (hk : 1 ≤ k) {a' : ℕ → Fin 2}
    (ha_hi : toLex a' ≤
      toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [1, 0]))) :
    a' 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hu0 : prependWord ((List.replicate (1 + m) ([0, 1, 1] : List (Fin 2))).flatten)
      (periodicWord [1, 0]) 0 = 0 := by
    rw [List.replicate_add, List.flatten_append, prependWord_apply_of_lt (by simp)]; rfl
  have hle := Pi.apply_le_of_toLex ha_hi fun _ hs ↦ (Nat.not_lt_zero _ hs).elim
  rw [hu0] at hle
  rcases fin2_eq_zero_or_one (a' 0) with h0 | h1
  · exact h0
  · rw [h1] at hle; exact absurd hle (by decide)

/-- First neighborhood regime for `(ex5SeqA, ex5SeqB)` ($k \ge 1$): when
$(011)^k(01)^\infty \preceq \mathbf{a}' \preceq (011)^k(10)^\infty$ and
$\mathbf{b}' \preceq 10\,\ell(\mathbf{a}', \mathbf{b}')$, we have
$(011)^k(01)^\infty \preceq \ell(\mathbf{a}', \mathbf{b}') \preceq \mathbf{a}'$ and
$\mathbf{b}' \preceq r(\mathbf{a}', \mathbf{b}') \preceq 10\,\ell(\mathbf{a}', \mathbf{b}')$. -/
theorem ex5_regime_le_prependWord_leftExt {k : ℕ} (hk : 1 ≤ k) {a' b' : ℕ → Fin 2}
    (ha_lo : toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])) ≤
      toLex a')
    (ha_hi : toLex a' ≤
      toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [1, 0])))
    (hb_hi : toLex b' ≤ toLex (prependWord [1, 0] (leftExt a' b'))) :
    (toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])) ≤
        toLex (leftExt a' b') ∧
      toLex (leftExt a' b') ≤ toLex a') ∧
      toLex b' ≤ toLex (rightExt a' b') ∧
      toLex (rightExt a' b') ≤ toLex (prependWord [1, 0] (leftExt a' b')) := by
  have ha01 : prependWord ((List.replicate k ([0, 1, 1] : List (Fin 2))).flatten)
      (periodicWord [0, 1]) 1 = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [List.replicate_add, List.flatten_append, prependWord_apply_of_lt (by simp)]; rfl
  exact regime_le_prependWord_10_leftExt (ex5_approx_mem_admissiblePairs k) ha01 ha_lo
    (ex5_uk_zero hk ha_hi) hb_hi

/-- Counterexample showing that $r(\mathbf{a}', \mathbf{b}')$ can be strictly smaller than
$10\,\ell(\mathbf{a}', \mathbf{b}')$ in the first neighborhood regime of `(ex5SeqA, ex5SeqB)`: at
$\mathbf{a}' = (011)^{k+1}(01)^\infty$ and $\mathbf{b}' = 10(011)^k(01)^\infty$, all interval
bounds hold while $r(\mathbf{a}', \mathbf{b}') = \mathbf{b}' \prec
10\,\ell(\mathbf{a}', \mathbf{b}')$. -/
theorem ex5_rightExt_lt_prependWord_leftExt (k : ℕ) :
    let Ak := prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])
    let a' := prependWord ((List.replicate (k + 1) [0, 1, 1]).flatten) (periodicWord [0, 1])
    let b' := prependWord [1, 0] Ak
    toLex Ak ≤ toLex a' ∧
      toLex a' ≤
        toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [1, 0])) ∧
      toLex (prependWord [1, 0] Ak) ≤ toLex b' ∧
      toLex b' ≤ toLex (prependWord [1, 0] a') ∧
      leftExt a' b' = a' ∧
      rightExt a' b' = b' ∧
      toLex (rightExt a' b') < toLex (prependWord [1, 0] (leftExt a' b')) := by
  intro Ak a' b'
  have ha'_split : a' = prependWord ((List.replicate k [0, 1, 1]).flatten)
      (prependWord [0, 1, 1] (periodicWord [0, 1])) := by
    dsimp [a']
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, prependWord_append]
  have hAk_lt_a' : toLex Ak < toLex a' := by
    rw [ha'_split, toLex_prependWord_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rw [periodicWord_apply_of_lt (by simp; omega), prependWord_apply_of_lt (by simp; omega)]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
    · rw [periodicWord_apply_of_ne_nil (by simp), prependWord_apply_of_lt (by simp)]; decide
  have ha'_le_Uk : toLex a' ≤
      toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [1, 0])) := by
    rw [ha'_split, toLex_prependWord_le_iff]
    exact (toLex_lt_of_zero_one
      (by rw [prependWord_apply_of_lt (by simp)]; rfl)
      (by rw [periodicWord_apply_of_lt (by simp)]; rfl)).le
  have hAk0 : Ak 0 = 0 := (mem_admissiblePairs_iff.mp (ex5_approx_mem_admissiblePairs k)).1
  have hb'_le_10 : toLex b' ≤ toLex (periodicWord [1, 0]) := by
    refine (toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_).le
    · dsimp [b']
      rw [prependWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega)]
    · dsimp [b']
      rw [prependWord_apply_of_le (by simp),
        show 2 - ([1, 0] : List (Fin 2)).length = 0 from rfl, hAk0,
        periodicWord_apply_of_ne_nil (by simp)]; decide
  have ha'_mem : a' ∈ holeShift a' b' :=
    holeShift_mono le_rfl hb'_le_10
      (mem_admissiblePairs_iff.mp (ex5_approx_mem_admissiblePairs (k + 1))).2.2.1
  have hL_eq : leftExt a' b' = a' := leftExt_eq_self_iff.mpr ha'_mem
  have hb'_mem : b' ∈ holeShift a' b' := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases n with _ | _ | n
    · right; rw [shift_zero]
    · left
      have hsh1 : shift 1 b' = prependWord [0] Ak := by
        simpa [b'] using shift_prependWord_of_lt (w := [1, 0]) (k := 1) (by simp) Ak
      rw [hsh1]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [prependWord_apply_of_lt (by simp)]
        dsimp [a']; rw [List.replicate_succ, List.flatten_cons, prependWord_apply_of_lt (by simp)]
        rfl
      · rw [prependWord_apply_of_le (by simp),
          show 1 - ([0] : List (Fin 2)).length = 0 from rfl, hAk0]
        dsimp [a']; rw [List.replicate_succ, List.flatten_cons, prependWord_apply_of_lt (by simp),
          List.getElem_append_left (by simp)]
        decide
    · have hsh2 : shift (n + 2) b' = shift n Ak := by
        dsimp [b']
        rw [Nat.add_comm n 2, shift_add,
          show shift 2 (prependWord [1, 0] Ak) = Ak from shift_length_prependWord [1, 0] Ak]
      rw [hsh2]
      have hAk_in : Ak ∈ holeShift a' b' :=
        holeShift_mono hAk_lt_a'.le hb'_le_10
          (mem_admissiblePairs_iff.mp (ex5_approx_mem_admissiblePairs k)).2.2.1
      simpa only [shift_zero] using
        mem_holeShift_iff_le_or_le.mp (mapsTo_shift_holeShift a' b' n hAk_in) 0
  have hR_eq : rightExt a' b' = b' := rightExt_eq_self_iff.mpr hb'_mem
  refine ⟨hAk_lt_a'.le, ha'_le_Uk, le_rfl, (toLex_prependWord_le_iff [1, 0]).mpr hAk_lt_a'.le,
    hL_eq, hR_eq, ?_⟩
  rw [hR_eq, hL_eq]
  exact (toLex_prependWord_lt_iff [1, 0]).mpr hAk_lt_a'

/-- Second neighborhood regime for `(ex5SeqA, ex5SeqB)` ($k \ge 1$): when
$(011)^k(01)^\infty \preceq \mathbf{a}' \preceq (011)^k(10)^\infty$ and
$10\,\ell(\mathbf{a}', \mathbf{b}') \prec \mathbf{b}' \preceq (10)^\infty$, we have
$(011)^k(01)^\infty \preceq \ell(\mathbf{a}', \mathbf{b}') \preceq \mathbf{a}'$ and
$r(\mathbf{a}', \mathbf{b}') = (10)^\infty$. -/
theorem ex5_regime_gt_prependWord_leftExt {k : ℕ} (hk : 1 ≤ k) {a' b' : ℕ → Fin 2}
    (ha_lo : toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])) ≤
      toLex a')
    (ha_hi : toLex a' ≤
      toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [1, 0])))
    (hb_lo : toLex (prependWord [1, 0] (leftExt a' b')) < toLex b')
    (hb_hi : toLex b' ≤ toLex (periodicWord [1, 0])) :
    (toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])) ≤
        toLex (leftExt a' b') ∧
      toLex (leftExt a' b') ≤ toLex a') ∧
      rightExt a' b' = periodicWord [1, 0] :=
  regime_gt_prependWord_10_leftExt (ex5_approx_mem_admissiblePairs k) ha_lo
    (ex5_uk_zero hk ha_hi) hb_lo hb_hi

/-- In particular, when $k \ge 1$, $(011)^k(01)^\infty \preceq \mathbf{a}' \preceq
(011)^k(10)^\infty$, and $10\mathbf{a}' \prec \mathbf{b}' \preceq (10)^\infty$, one has
$r(\mathbf{a}', \mathbf{b}') = (10)^\infty$ together with the dimension identity
$d_{q_0, q_1}(\mathbf{a}, (10)^\infty) = d_{q_0, q_1}(\mathbf{a}, \mathbf{b})$. -/
theorem ex5_regime_gt_prependWord (q₀ q₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) {a' b' : ℕ → Fin 2}
    (ha_lo : toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])) ≤
      toLex a')
    (ha_hi : toLex a' ≤
      toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [1, 0])))
    (hb_lo : toLex (prependWord [1, 0] a') < toLex b')
    (hb_hi : toLex b' ≤ toLex (periodicWord [1, 0])) :
    ((toLex (prependWord ((List.replicate k [0, 1, 1]).flatten) (periodicWord [0, 1])) ≤
        toLex (leftExt a' b') ∧
      toLex (leftExt a' b') ≤ toLex a') ∧
      rightExt a' b' = periodicWord [1, 0]) ∧
      holeDim q₀ q₁ ex5SeqA (periodicWord [1, 0]) = holeDim q₀ q₁ ex5SeqA ex5SeqB := by
  have hb_lo' : toLex (prependWord [1, 0] (leftExt a' b')) < toLex b' :=
    ((toLex_prependWord_le_iff [1, 0]).mpr (toLex_leftExt_le a' b')).trans_lt hb_lo
  refine ⟨ex5_regime_gt_prependWord_leftExt hk ha_lo ha_hi hb_lo' hb_hi, ?_⟩
  have hp : prefixList ex5SeqB 2 = [1, 0] := by
    rw [ex5SeqB_def]; exact prefixList_prependWord_length [1, 0] _
  rw [← hp]
  exact holeDim_periodicWord_prefixList_eq q₀ q₁ ex5_mem_admissiblePairs.1 (by omega)
    ex5_mem_admissiblePairs.2

/-- Continuity of `holeDim q₀ q₁` at `(ex5SeqA, ex5SeqB)` for $q_0, q_1 > 1$. -/
theorem continuousWithinAt_holeDim_ex5 {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (ex5SeqA, ex5SeqB) :=
  continuousWithinAt_holeDim_of_together hq₀ hq₁ ex5_mem_admissiblePairs.1
    (.inr ⟨2, by omega, ex5_mem_admissiblePairs.2⟩)

/-! ### 4. Stabilizing One-Sided Shift Example (`ex6SeqA`, `ex6SeqB`) -/

/-- Left endpoint $\mathbf{a} = 011(10)^\infty$. -/
def ex6SeqA : ℕ → Fin 2 := prependWord [0, 1, 1] (periodicWord [1, 0])

theorem ex6SeqA_def : ex6SeqA = prependWord [0, 1, 1] (periodicWord [1, 0]) := rfl

/-- Right endpoint $\mathbf{b} = 10011(10)^\infty$. -/
def ex6SeqB : ℕ → Fin 2 := prependWord [1, 0, 0, 1, 1] (periodicWord [1, 0])

theorem ex6SeqB_def : ex6SeqB = prependWord [1, 0, 0, 1, 1] (periodicWord [1, 0]) := rfl

private theorem ex6_periodicWord_10_even_odd (n : ℕ) :
    (n % 2 = 0 ∧ shift n (periodicWord [1, 0]) = periodicWord [1, 0]) ∨
      (n % 2 = 1 ∧ shift n (periodicWord [1, 0]) = periodicWord [0, 1]) := by
  have hmul : shift (n / 2 * 2) (periodicWord [1, 0]) = periodicWord [1, 0] :=
    shift_mul_length_periodicWord [1, 0] (n / 2)
  have hdiv : shift n (periodicWord [1, 0]) = shift (n % 2) (periodicWord [1, 0]) := by
    conv_lhs => rw [← Nat.div_add_mod' n 2, shift_add, hmul]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · left; refine ⟨hn, ?_⟩; rw [hdiv, hn, shift_zero]
  · right; refine ⟨hn, ?_⟩; rw [hdiv, hn]
    exact shift_periodicWord_rot [1] [0] (by simp)

private theorem ex6SeqA_10_mem_admissiblePairs :
    (ex6SeqA, periodicWord [1, 0]) ∈ admissiblePairs := by
  have ha0 : ex6SeqA 0 = 0 := by rw [ex6SeqA_def, prependWord_apply_of_lt (by simp)]; rfl
  have hb0 : periodicWord [1, 0] 0 = 1 := by rw [periodicWord_apply_of_lt (by simp)]; rfl
  have h01_lt_a : toLex (periodicWord [0, 1]) < toLex ex6SeqA := by
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rw [periodicWord_apply_of_lt (by simp; omega), ex6SeqA_def,
        prependWord_apply_of_lt (by simp; omega)]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
    · rw [periodicWord_apply_of_ne_nil (by simp), ex6SeqA_def,
        prependWord_apply_of_lt (by simp)]; decide
  have ha_mem : ex6SeqA ∈ holeShift ex6SeqA (periodicWord [1, 0]) := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases n with _ | _ | _ | m
    · left; rw [shift_zero]
    · right
      have hsh1 : shift 1 ex6SeqA = prependWord [1, 1] (periodicWord [1, 0]) := by
        simpa [ex6SeqA_def] using
          shift_prependWord_of_lt (w := [0, 1, 1]) (k := 1) (by simp) (periodicWord [1, 0])
      rw [hsh1]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; decide
    · right
      have hsh2 : shift 2 ex6SeqA = prependWord [1] (periodicWord [1, 0]) := by
        simpa [ex6SeqA_def] using
          shift_prependWord_of_lt (w := [0, 1, 1]) (k := 2) (by simp) (periodicWord [1, 0])
      rw [hsh2]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_le (by simp),
          show 1 - ([1] : List (Fin 2)).length = 0 from rfl,
          periodicWord_apply_of_lt (by simp)]; decide
    · have hsh3 : shift (m + 3) ex6SeqA = shift m (periodicWord [1, 0]) := by
        rw [ex6SeqA_def, Nat.add_comm m 3, shift_add,
          show 3 = ([0, 1, 1] : List (Fin 2)).length from rfl, shift_length_prependWord]
      rw [hsh3]
      rcases ex6_periodicWord_10_even_odd m with ⟨_, he⟩ | ⟨_, ho⟩
      · right; rw [he]
      · left; rw [ho]; exact h01_lt_a.le
  have hb_mem : periodicWord [1, 0] ∈ holeShift ex6SeqA (periodicWord [1, 0]) := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases ex6_periodicWord_10_even_odd n with ⟨_, he⟩ | ⟨_, ho⟩
    · right; rw [he]
    · left; rw [ho]; exact h01_lt_a.le
  exact ⟨ha0, hb0, ha_mem, hb_mem⟩

/-- Admissibility of `(ex6SeqA, ex6SeqB)` and one-sided shift relation
`shift 2 ex6SeqB = ex6SeqA`. -/
theorem ex6_mem_admissiblePairs :
    (ex6SeqA, ex6SeqB) ∈ admissiblePairs ∧ shift 2 ex6SeqB = ex6SeqA := by
  have hb_eq : ex6SeqB = prependWord [1, 0] ex6SeqA := by
    rw [ex6SeqB_def, ex6SeqA_def, ← prependWord_append]; rfl
  have hsh2 : shift 2 ex6SeqB = ex6SeqA := by
    rw [hb_eq]; exact shift_length_prependWord [1, 0] _
  obtain ⟨ha0, _, ha_mem_10, _⟩ := mem_admissiblePairs_iff.mp ex6SeqA_10_mem_admissiblePairs
  have hb0 : ex6SeqB 0 = 1 := by rw [ex6SeqB_def, prependWord_apply_of_lt (by simp)]; rfl
  have hb_lt_10 : toLex ex6SeqB < toLex (periodicWord [1, 0]) := by
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rw [ex6SeqB_def, prependWord_apply_of_lt (by simp; omega),
        periodicWord_apply_of_lt (by simp; omega)]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
    · rw [ex6SeqB_def, prependWord_apply_of_lt (by simp),
        periodicWord_apply_of_ne_nil (by simp)]; decide
  have ha_mem : ex6SeqA ∈ holeShift ex6SeqA ex6SeqB :=
    holeShift_mono le_rfl hb_lt_10.le ha_mem_10
  have hb_mem : ex6SeqB ∈ holeShift ex6SeqA ex6SeqB := by
    rw [mem_holeShift_iff_le_or_le]; intro n
    rcases n with _ | _ | n
    · right; rw [shift_zero]
    · left
      have hsh1 : shift 1 ex6SeqB = prependWord [0] ex6SeqA := by
        simpa [hb_eq] using shift_prependWord_of_lt (w := [1, 0]) (k := 1) (by simp) ex6SeqA
      rw [hsh1]
      refine (toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_).le
      · obtain rfl : s = 0 := by omega
        rw [prependWord_apply_of_lt (by simp), ha0]; rfl
      · rw [prependWord_apply_of_le (by simp),
          show 1 - ([0] : List (Fin 2)).length = 0 from rfl, ha0, ex6SeqA_def,
          prependWord_apply_of_lt (by simp)]; decide
    · have hshn : shift (n + 2) ex6SeqB = shift n ex6SeqA := by
        rw [Nat.add_comm n 2, shift_add, hsh2]
      rw [hshn]
      exact mem_holeShift_iff_le_or_le.mp ha_mem n
  exact ⟨⟨ha0, hb0, ha_mem, hb_mem⟩, hsh2⟩

private theorem ex6_shift_a_ne (i : ℕ) : shift i ex6SeqA ≠ ex6SeqB := by
  intro h
  rcases i with _ | _ | _ | m
  · have hc := congrFun h 0
    rw [shift_zero, ex6SeqA_def, ex6SeqB_def, prependWord_apply_of_lt (by simp),
      prependWord_apply_of_lt (by simp)] at hc
    exact zero_ne_one hc
  · have hc := congrFun h 1
    rw [shift_apply, ex6SeqA_def, ex6SeqB_def, prependWord_apply_of_lt (by simp),
      prependWord_apply_of_lt (by simp)] at hc
    exact one_ne_zero hc
  · have hc := congrFun h 1
    rw [shift_apply, ex6SeqA_def, ex6SeqB_def, prependWord_apply_of_le (by simp),
      show 2 + 1 - ([0, 1, 1] : List (Fin 2)).length = 0 from rfl,
      periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)] at hc
    exact one_ne_zero hc
  · have hsh3 : shift (m + 3) ex6SeqA = shift m (periodicWord [1, 0]) := by
      rw [ex6SeqA_def, Nat.add_comm m 3, shift_add,
        show 3 = ([0, 1, 1] : List (Fin 2)).length from rfl, shift_length_prependWord]
    rw [hsh3] at h
    rcases ex6_periodicWord_10_even_odd m with ⟨_, he⟩ | ⟨_, ho⟩
    · have hc := congrFun (he.symm.trans h) 2
      rw [periodicWord_apply_of_ne_nil (by simp), ex6SeqB_def,
        prependWord_apply_of_lt (by simp)] at hc
      exact one_ne_zero hc
    · have hc := congrFun (ho.symm.trans h) 0
      rw [periodicWord_apply_of_lt (by simp), ex6SeqB_def,
        prependWord_apply_of_lt (by simp)] at hc
      exact zero_ne_one hc

private theorem renormIdx_ex6 {k : ℕ} (hk : 2 ≤ k) :
    renormIdx ex6SeqA ex6SeqB k = 2 * k - 1 := by
  have hW := ex6_mem_admissiblePairs.1
  have ha1 : ex6SeqA 1 = 1 := by rw [ex6SeqA_def, prependWord_apply_of_lt (by simp)]; rfl
  have hsh_a : ∀ m ≥ 1, shift m ex6SeqA ≠ ex6SeqB := fun m _ ↦ ex6_shift_a_ne m
  have hn1 : renormIdx ex6SeqA ex6SeqB 1 = 2 := by
    change renormIdx ex6SeqA ex6SeqB (0 + 1) = 2
    refine renormIdx_succ_eq_of_match_together hW ha1 hsh_a (by simp)
      (by rw [ex6SeqA_def, prependWord_apply_of_lt (by simp)]; rfl)
      (by rw [ex6SeqB_def, prependWord_apply_of_lt (by simp)]; rfl)
      fun r hr1 hr2 ↦ ?_
    rw [renormIdx_zero] at hr1 ⊢
    obtain rfl : r = 1 := by omega
    rw [ha1, Nat.sub_self, ex6SeqB_def, prependWord_apply_of_lt (by simp)]; rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    change renormIdx ex6SeqA ex6SeqB (1 + 1) = 3
    refine renormIdx_succ_eq_of_match_together hW ha1 hsh_a (by rw [hn1]; omega)
      (by rw [ex6SeqA_def, prependWord_apply_of_le (by simp),
          show 3 - ([0, 1, 1] : List (Fin 2)).length = 0 from rfl,
          periodicWord_apply_of_lt (by simp)]; rfl)
      (by rw [hn1, ex6SeqB_def, prependWord_apply_of_lt (by simp)]; rfl)
      fun r hr1 hr2 ↦ ?_
    rw [hn1] at hr1 ⊢
    obtain rfl : r = 2 := by omega
    rw [Nat.sub_self, ex6SeqA_def, ex6SeqB_def, prependWord_apply_of_lt (by simp),
      prependWord_apply_of_lt (by simp)]; rfl
  | succ m ih =>
    have hm2 : 2 ≤ 2 + m := by omega
    have ih' := ih hm2
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega]
    refine renormIdx_succ_eq_of_match_together hW ha1 hsh_a (by rw [ih']; omega) ?_ ?_ ?_
    · rw [ex6SeqA_def, prependWord_apply_of_le (by simp; omega),
        periodicWord_apply_of_ne_nil (by simp)]
      have : (2 * ((2 + m) + 1) - 1 - 3) % 2 = 0 := by omega
      simp [this]
    · rw [ih', show 2 * ((2 + m) + 1) - 1 - (2 * (2 + m) - 1) = 2 by omega,
        ex6SeqB_def, prependWord_apply_of_lt (by simp)]; rfl
    · intro r hr1 hr2
      rw [ih'] at hr1 ⊢
      rcases (by omega : r = 2 * (2 + m) - 1 ∨ r = 2 * (2 + m)) with rfl | rfl
      · rw [Nat.sub_self, ex6SeqA_def, prependWord_apply_of_le (by simp; omega),
          periodicWord_apply_of_ne_nil (by simp), ex6SeqB_def,
          prependWord_apply_of_lt (by simp)]
        have : (2 * (2 + m) - 1 - 3) % 2 = 0 := by omega
        simp [this]
      · rw [show 2 * (2 + m) - (2 * (2 + m) - 1) = 1 by omega, ex6SeqA_def,
          prependWord_apply_of_le (by simp; omega), periodicWord_apply_of_ne_nil (by simp),
          ex6SeqB_def, prependWord_apply_of_lt (by simp)]
        have : (2 * (2 + m) - 3) % 2 = 1 := by omega
        simp [this]

private theorem prefixList_10_2m (m : ℕ) :
    prefixList (periodicWord [1, 0]) (2 * m) = (List.replicate m [1, 0]).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, prefixList_add, ih, List.replicate_succ',
      List.flatten_append, List.flatten_singleton]
    congr 1
    rw [show 2 * m = m * ([1, 0] : List (Fin 2)).length by simp [Nat.mul_comm],
      shift_mul_length_periodicWord]
    exact prefixList_periodicWord_length (u := [1, 0])

/-- Substitution formulas and stabilization $\varphi'_k(01^\infty) = \mathbf{a}$ for
`togetherSubst ex6SeqA ex6SeqB 2` and all $k \ge 2$. -/
theorem togetherSubst_ex6_formulas {k : ℕ} (hk : 2 ≤ k) :
    (togetherSubst ex6SeqA ex6SeqB 2 k).w0 =
        [0, 1, 1] ++ (List.replicate (k - 2) [1, 0]).flatten ∧
      (togetherSubst ex6SeqA ex6SeqB 2 k).w1 = [1, 0] ∧
      (togetherSubst ex6SeqA ex6SeqB 2 k).evalSeq (prependWord [0] oneSeq) = ex6SeqA := by
  have hW := ex6_mem_admissiblePairs.1
  have ha1 : ex6SeqA 1 = 1 := by rw [ex6SeqA_def, prependWord_apply_of_lt (by simp)]; rfl
  have hsh_a : ∀ m ≥ 1, shift m ex6SeqA ≠ ex6SeqB := fun m _ ↦ ex6_shift_a_ne m
  have hw0 : (togetherSubst ex6SeqA ex6SeqB 2 k).w0 =
      [0, 1, 1] ++ (List.replicate (k - 2) [1, 0]).flatten := by
    rw [togetherSubst_w0 hW ha1 hsh_a (by omega) k, renormIdx_ex6 hk,
      show 2 * k - 1 = 3 + 2 * (k - 2) by omega, prefixList_add, ex6SeqA_def,
      show 3 = ([0, 1, 1] : List (Fin 2)).length from rfl, prefixList_prependWord_length,
      shift_length_prependWord, prefixList_10_2m]
  have hw1 : (togetherSubst ex6SeqA ex6SeqB 2 k).w1 = [1, 0] := by
    rw [togetherSubst_w1 hW ha1 hsh_a (by omega) k, ex6SeqB_def]
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rw [getElem_prefixList, prependWord_apply_of_lt (by simp at hs1; simp; omega)]
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  refine ⟨hw0, hw1, ?_⟩
  rw [(togetherSubst ex6SeqA ex6SeqB 2 k).evalSeq_prependWord, BinSubst.evalWord_singleton,
    BinSubst.word_zero, (togetherSubst ex6SeqA ex6SeqB 2 k).evalSeq_oneSeq, hw0, hw1,
    prependWord_append]
  have hrep : ∀ m : ℕ, prependWord ((List.replicate m [1, 0]).flatten) (periodicWord [1, 0]) =
      periodicWord [1, 0] := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, List.flatten_cons, prependWord_append, ih,
        prependWord_periodicWord]
  rw [hrep, ex6SeqA_def]

/-- First upper-right regime for `(ex6SeqA, ex6SeqB)`: when $\mathbf{a} \preceq \mathbf{a}'$,
$a'_0 = 0$, and $\mathbf{b}' \preceq 10\,\ell(\mathbf{a}', \mathbf{b}')$, we have
$\mathbf{a} \preceq \ell(\mathbf{a}', \mathbf{b}') \preceq \mathbf{a}'$ and
$\mathbf{b}' \preceq r(\mathbf{a}', \mathbf{b}') \preceq 10\,\ell(\mathbf{a}', \mathbf{b}')$. -/
theorem ex6_regime_le_prependWord_leftExt {a' b' : ℕ → Fin 2}
    (ha_lo : toLex ex6SeqA ≤ toLex a') (ha'0 : a' 0 = 0)
    (hb_hi : toLex b' ≤ toLex (prependWord [1, 0] (leftExt a' b'))) :
    (toLex ex6SeqA ≤ toLex (leftExt a' b') ∧ toLex (leftExt a' b') ≤ toLex a') ∧
      toLex b' ≤ toLex (rightExt a' b') ∧
      toLex (rightExt a' b') ≤ toLex (prependWord [1, 0] (leftExt a' b')) := by
  have ha1 : ex6SeqA 1 = 1 := by rw [ex6SeqA_def, prependWord_apply_of_lt (by simp)]; rfl
  exact regime_le_prependWord_10_leftExt ex6SeqA_10_mem_admissiblePairs ha1 ha_lo ha'0 hb_hi

/-- Second upper-right regime for `(ex6SeqA, ex6SeqB)`: when $\mathbf{a} \preceq \mathbf{a}'$,
$a'_0 = 0$, and $10\,\ell(\mathbf{a}', \mathbf{b}') \prec \mathbf{b}' \preceq (10)^\infty$ (in
particular whenever $10\mathbf{a}' \prec \mathbf{b}' \preceq (10)^\infty$), we have
$\mathbf{a} \preceq \ell(\mathbf{a}', \mathbf{b}') \preceq \mathbf{a}'$,
$r(\mathbf{a}', \mathbf{b}') = (10)^\infty$, and
$d_{q_0, q_1}(\mathbf{a}, (10)^\infty) = d_{q_0, q_1}(\mathbf{a}, \mathbf{b})$. -/
theorem ex6_regime_gt_prependWord (q₀ q₁ : ℝ) {a' b' : ℕ → Fin 2}
    (ha_lo : toLex ex6SeqA ≤ toLex a') (ha'0 : a' 0 = 0)
    (hb_lo : toLex (prependWord [1, 0] (leftExt a' b')) < toLex b')
    (hb_hi : toLex b' ≤ toLex (periodicWord [1, 0])) :
    ((toLex ex6SeqA ≤ toLex (leftExt a' b') ∧ toLex (leftExt a' b') ≤ toLex a') ∧
      rightExt a' b' = periodicWord [1, 0]) ∧
      holeDim q₀ q₁ ex6SeqA (periodicWord [1, 0]) = holeDim q₀ q₁ ex6SeqA ex6SeqB := by
  refine ⟨regime_gt_prependWord_10_leftExt ex6SeqA_10_mem_admissiblePairs ha_lo ha'0 hb_lo hb_hi,
    ?_⟩
  have hp : prefixList ex6SeqB 2 = [1, 0] := by
    rw [ex6SeqB_def]
    refine List.ext_getElem (by simp) fun s hs1 _ ↦ ?_
    rw [getElem_prefixList, prependWord_apply_of_lt (by simp at hs1; simp; omega)]
    rcases (by simp at hs1; omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  rw [← hp]
  exact holeDim_periodicWord_prefixList_eq q₀ q₁ ex6_mem_admissiblePairs.1 (by omega)
    ex6_mem_admissiblePairs.2

/-- Left-of-`ex6SeqA` substitution-bracketing regime ($k \ge 2$): both `(ex6SeqA, ex6SeqB)` and any
$(\mathbf{a}', \mathbf{b}')$ satisfying $\varphi'_k(0^\infty) \preceq \mathbf{a}' \preceq
\varphi'_k(01^\infty) = \mathbf{a}$ and $\varphi'_k(10^\infty) \preceq \mathbf{b}' \preceq
\varphi'_k(1^\infty)$ have `holeDim q₀ q₁` sandwiched between
$d_{q_0, q_1}(\varphi'_k(0^\infty), \varphi'_k(1^\infty))$ and
$d_{q_0, q_1}(\varphi'_k(01^\infty), \varphi'_k(10^\infty))$. -/
theorem ex6_regime_subst_sandwich (q₀ q₁ : ℝ) {k : ℕ} (hk : 2 ≤ k) {a' b' : ℕ → Fin 2}
    (ha_lo : toLex ((togetherSubst ex6SeqA ex6SeqB 2 k).evalSeq zeroSeq) ≤ toLex a')
    (ha_hi : toLex a' ≤ toLex ex6SeqA)
    (hb_lo : toLex ((togetherSubst ex6SeqA ex6SeqB 2 k).evalSeq (prependWord [1] zeroSeq)) ≤
      toLex b')
    (hb_hi : toLex b' ≤ toLex ((togetherSubst ex6SeqA ex6SeqB 2 k).evalSeq oneSeq)) :
    let φ := togetherSubst ex6SeqA ex6SeqB 2 k
    toLex (φ.evalSeq zeroSeq) < toLex ex6SeqA ∧
      toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex ex6SeqB ∧
      toLex ex6SeqB < toLex (φ.evalSeq oneSeq) ∧
      holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤ holeDim q₀ q₁ a' b' ∧
      holeDim q₀ q₁ a' b' ≤
        holeDim q₀ q₁ (φ.evalSeq (prependWord [0] oneSeq))
          (φ.evalSeq (prependWord [1] zeroSeq)) ∧
      holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤ holeDim q₀ q₁ ex6SeqA ex6SeqB ∧
      holeDim q₀ q₁ ex6SeqA ex6SeqB ≤
        holeDim q₀ q₁ (φ.evalSeq (prependWord [0] oneSeq))
          (φ.evalSeq (prependWord [1] zeroSeq)) := by
  intro φ
  obtain ⟨_, hw1, h01⟩ := togetherSubst_ex6_formulas hk
  have h0_lt_a : toLex (φ.evalSeq zeroSeq) < toLex ex6SeqA := by
    rw [← h01, φ.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
    · obtain rfl : s = 0 := by omega
      rw [zeroSeq_apply, prependWord_apply_of_lt (by simp)]; rfl
    · rw [zeroSeq_apply, prependWord_apply_of_le (by simp),
        show 1 - ([0] : List (Fin 2)).length = 0 from rfl, oneSeq_apply]; decide
  have h10_lt_b : toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex ex6SeqB := by
    have hb_prep : ex6SeqB = prependWord [1, 0] ex6SeqA := by
      rw [ex6SeqB_def, ex6SeqA_def, ← prependWord_append]; rfl
    rw [φ.evalSeq_prependWord, BinSubst.evalWord_singleton, BinSubst.word_one, hw1, hb_prep,
      toLex_prependWord_lt_iff]
    exact h0_lt_a
  have hb_lt_1 : toLex ex6SeqB < toLex (φ.evalSeq oneSeq) := by
    rw [φ.evalSeq_oneSeq, hw1]
    refine toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_
    · rw [ex6SeqB_def, prependWord_apply_of_lt (by simp; omega),
        periodicWord_apply_of_lt (by simp; omega)]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
    · rw [ex6SeqB_def, prependWord_apply_of_lt (by simp),
        periodicWord_apply_of_ne_nil (by simp)]; decide
  have ha_hi' : toLex a' ≤ toLex (φ.evalSeq (prependWord [0] oneSeq)) := by rwa [h01]
  refine ⟨h0_lt_a, h10_lt_b, hb_lt_1,
    holeDim_mono (holeShift_mono ha_lo hb_hi),
    holeDim_mono (holeShift_mono ha_hi' hb_lo),
    holeDim_mono (holeShift_mono h0_lt_a.le hb_lt_1.le),
    holeDim_mono (holeShift_mono (by rw [h01]) h10_lt_b.le)⟩

/-- Continuity of `holeDim q₀ q₁` at `(ex6SeqA, ex6SeqB)` for $q_0, q_1 > 1$. -/
theorem continuousWithinAt_holeDim_ex6 {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (ex6SeqA, ex6SeqB) :=
  continuousWithinAt_holeDim_of_together hq₀ hq₁ ex6_mem_admissiblePairs.1
    (.inr ⟨2, by omega, ex6_mem_admissiblePairs.2⟩)

end Papers.arxiv_2509_04227
