module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02155.AdjacencySpectra
public import Papers.arxiv_2509_02155.RegularCharpoly
public import Papers.arxiv_2509_02155.SplittingShadowEnergy

/-!
# Counterexamples Witnessing Source Discrepancies on Connected Regular Graphs

Compiling genuine-carrier counterexamples on the connected `2`-regular complete graph $K_3$
(`⊤ : SimpleGraph (Fin 3)`, with $n = 3$ vertices and $m = 3$ edges) witnessing the omitted
determinant exponents in Section 2 and the energy factor discrepancies in Section 4 of Sharad
Barde, Ganesh Mundhe, Mayur Kshirsagar, and A. N. Bhavale, *On the Characteristic polynomial of ABS
Matrix and ABS-Energy of Some Graphs* (`arXiv:2509.02155v1`), proved under standard Lean axioms.

The Section 3 equality-characterization counterexample on $C_4$ (`SimpleGraph.cycleGraph 4`) is
proved in `SpectralBounds.lean`
(`Papers.arxiv_2509_02155.sum_absEigenvalues_sq_lt_cycleGraph_four`), and small-order boundary
comparisons for $C_2$ and $S_1$ are recorded in `AdjacencySpectra.lean` and `AbsEigenvalues.lean`.

## Main declarations

- `Papers.arxiv_2509_02155.eval_absCharpoly_completeGraph_three_ne_unexponentiated`
- `Papers.arxiv_2509_02155.eval_absCharpoly_subdivisionGraph_completeGraph_three_ne` and
  `Papers.arxiv_2509_02155.not_forall_eval_absCharpoly_subdivisionGraph_unexponentiated`
- `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalPointGraph_completeGraph_three_ne`
- `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_completeGraph_three_ne` and
  `Papers.arxiv_2509_02155.not_forall_eval_absCharpoly_semitotalLineGraph_unexponentiated`
- `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_completeGraph_three_ne_verbatim` and
  `Papers.arxiv_2509_02155.absEnergy_multiSplittingGraph_completeGraph_three_ne_quadratic`
- `Papers.arxiv_2509_02155.absEnergy_shadowGraph_completeGraph_three_ne_mul_shadow_energy`

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`):
- Section 2, Theorem 2.3 (`\label{7}`, lines 173--186, determinant scaling step on line 183):
  `eval_absCharpoly_completeGraph_three_ne_unexponentiated`.
- Section 2, Theorem 2.4 (`\label{8}`, lines 193--225, Schur-complement scaling step on line 221):
  `eval_absCharpoly_subdivisionGraph_completeGraph_three_ne`,
  `not_forall_eval_absCharpoly_subdivisionGraph_unexponentiated`.
- Section 2, Theorem 2.5 (`\label{9}`, lines 232--265, Schur-complement scaling step on line 262):
  `eval_absCharpoly_semitotalPointGraph_completeGraph_three_ne`.
- Section 2, Theorem 2.6 (`\label{10}`, lines 271--305, Schur-complement scaling step on line 302):
  `eval_absCharpoly_semitotalLineGraph_completeGraph_three_ne`,
  `not_forall_eval_absCharpoly_semitotalLineGraph_unexponentiated`.
- Section 4, Theorem 4.2 (lines 603--679, Schur-complement step on lines 663--664 and energy step
  on lines 676--678):
  `absEnergy_multiSplittingGraph_completeGraph_three_ne_verbatim`,
  `absEnergy_multiSplittingGraph_completeGraph_three_ne_quadratic`.
- Section 4, Theorem 4.3 (lines 680--712, energy step on lines 710--711):
  `absEnergy_shadowGraph_completeGraph_three_ne_mul_shadow_energy`.
-/

public section

open scoped Matrix Polynomial Finset

namespace Papers.arxiv_2509_02155

open SimpleGraph Polynomial

/-! ### Common Properties of $K_3$ (`⊤ : SimpleGraph (Fin 3)`) -/

private lemma connected_completeGraph_three : (⊤ : SimpleGraph (Fin 3)).Connected :=
  Connected.mk fun u v ↦ by
    fin_cases u <;> fin_cases v <;>
      first | exact Reachable.refl _ | exact Adj.reachable (by decide)

private lemma isRegularOfDegree_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 :=
  fun v ↦ by fin_cases v <;> decide

private def completeGraphThreeLineIso :
    (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)).lineGraph where
  toFun
    | 0 => ⟨s(1, 2), by decide⟩
    | 1 => ⟨s(0, 2), by decide⟩
    | 2 => ⟨s(0, 1), by decide⟩
  invFun e :=
    if (0 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 0
    else if (1 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 1
    else 2
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨e, he⟩ ↦ by
    revert he
    refine Sym2.ind (fun u v huv ↦ ?_) e
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  map_rel_iff' {i j} := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    fin_cases i <;> fin_cases j <;> decide

private lemma card_edgeSet_completeGraph_three :
    Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
  simpa using Fintype.card_congr completeGraphThreeLineIso.symm.toEquiv

private lemma eval_adjCharpoly_completeGraph_three (x : ℝ) :
    (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x = (x - 2) * (x + 1) ^ 2 := by
  rw [adjCharpoly_completeGraph (by decide)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_add]
  ring

private lemma energy_completeGraph_three : (⊤ : SimpleGraph (Fin 3)).energy = 4 := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, ← adjCharpoly_def,
    roots_adjCharpoly_completeGraph (by decide)]
  simp only [Nat.reduceSub, Multiset.replicate_succ, Multiset.replicate_zero,
    Multiset.singleton_add, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero]
  norm_num

/-! ### 1. Characteristic Polynomial Prefactor Counterexamples on $K_3$ (`r = 2`, `n = m = 3`) -/

/-- On the connected `2`-regular complete graph $K_3$ (`n = 3`) at `μ = 1`, the $ABS$ characteristic
polynomial value $\phi(K_3 : 1)$ differs from the unexponentiated scalar prefactor formula
$\frac{\sqrt{r^2 - r}}{r}\,\psi(K_3 : r\mu / \sqrt{r^2 - r})$ (compare
`eval_absCharpoly_of_isRegularOfDegree`, which carries the exponent $n = 3$). -/
theorem eval_absCharpoly_completeGraph_three_ne_unexponentiated :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (absCharpoly (⊤ : SimpleGraph (Fin 3))).eval 1 ≠
        (Real.sqrt ((2 : ℝ) ^ 2 - (2 : ℝ)) / (2 : ℝ)) *
          (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval
            ((2 : ℝ) * 1 / Real.sqrt ((2 : ℝ) ^ 2 - (2 : ℝ))) := by
  refine ⟨connected_completeGraph_three, isRegularOfDegree_completeGraph_three, ?_⟩
  let c : ℝ := Real.sqrt ((2 : ℝ) ^ 2 - (2 : ℝ)) / (2 : ℝ)
  let x : ℝ := (2 : ℝ) * 1 / Real.sqrt ((2 : ℝ) ^ 2 - (2 : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc_ne : c ^ 3 ≠ c := by
    intro h
    have hc3 : c ^ 3 = c / 2 := by linear_combination c * hc_sq
    linarith
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_sq : x ^ 2 = 2 := by
    dsimp [x]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpsi_ne : (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x ≠ 0 := by
    rw [eval_adjCharpoly_completeGraph_three]
    refine mul_ne_zero (sub_ne_zero.mpr fun hx2 ↦ ?_) (pow_ne_zero 2 (by linarith))
    rw [hx2] at hx_sq; norm_num at hx_sq
  rw [eval_absCharpoly_of_isRegularOfDegree isRegularOfDegree_completeGraph_three (by decide) 1,
    Fintype.card_fin]
  simp only [Nat.cast_ofNat]
  have harg : (1 : ℝ) / (Real.sqrt ((2 : ℝ) ^ 2 - (2 : ℝ)) / (2 : ℝ)) = x := by
    dsimp [x]; ring
  rw [harg]
  change c ^ 3 * (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x ≠
    c * (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x
  exact fun heq ↦ hc_ne (mul_right_cancel₀ hpsi_ne heq)

/-- On the connected `2`-regular complete graph $K_3$ (`n = 3`, `m = 3`) at `μ = 1`, the
subdivision-graph $ABS$ characteristic polynomial satisfies $\phi(S(K_3) : 1) = -1/4$, whereas the
unexponentiated prefactor formula $(r / (r + 2))\,\mu^{m - n}\,\psi(K_3 : (\mu^2(r + 2) - r^2)/r)$
evaluates to $-1$ (compare `eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree`). -/
theorem eval_absCharpoly_subdivisionGraph_completeGraph_three_ne
    (μ : ℝ) (hμ : μ = 1) [DecidableRel (⊤ : SimpleGraph (Fin 3)).subdivisionGraph.Adj] :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (absCharpoly (⊤ : SimpleGraph (Fin 3)).subdivisionGraph).eval μ ≠
        ((2 : ℝ) / ((2 : ℝ) + 2)) *
          μ ^ (Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet - Fintype.card (Fin 3)) *
          (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval
            ((μ ^ 2 * ((2 : ℝ) + 2) - (2 : ℝ) ^ 2) / (2 : ℝ)) := by
  subst hμ
  have hpsi0 :
      (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval
          ((1 ^ 2 * ((2 : ℝ) + 2) - (2 : ℝ) ^ 2) / (2 : ℝ)) = -2 := by
    rw [show (1 ^ 2 * ((2 : ℝ) + 2) - (2 : ℝ) ^ 2) / (2 : ℝ) = 0 by norm_num,
      eval_adjCharpoly_completeGraph_three]
    norm_num
  refine ⟨connected_completeGraph_three, isRegularOfDegree_completeGraph_three, ?_⟩
  rw [eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree
    isRegularOfDegree_completeGraph_three (by decide) 1]
  simp only [Nat.cast_ofNat]
  rw [card_edgeSet_completeGraph_three, Fintype.card_fin, hpsi0]
  norm_num

/-- Universal negation of the unexponentiated subdivision-graph characteristic polynomial formula
on connected `2`-regular graphs on `Fin 3`. -/
theorem not_forall_eval_absCharpoly_subdivisionGraph_unexponentiated :
    ¬ (∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] [DecidableRel G.subdivisionGraph.Adj],
        G.Connected → G.IsRegularOfDegree 2 →
        (absCharpoly G.subdivisionGraph).eval 1 =
          ((2 : ℝ) / ((2 : ℝ) + 2)) *
            (1 : ℝ) ^ (Fintype.card G.edgeSet - Fintype.card (Fin 3)) *
            (adjCharpoly G).eval ((1 ^ 2 * ((2 : ℝ) + 2) - (2 : ℝ) ^ 2) / (2 : ℝ))) := by
  intro h
  let _ : DecidableRel (⊤ : SimpleGraph (Fin 3)).subdivisionGraph.Adj := Classical.decRel _
  obtain ⟨hconn, hreg, hne⟩ := eval_absCharpoly_subdivisionGraph_completeGraph_three_ne 1 rfl
  exact hne (h ⊤ hconn hreg)

/-- On the connected `2`-regular complete graph $K_3$ (`n = 3`, `m = 3`) at `μ = 2`, the
semitotal-point-graph $ABS$ characteristic polynomial value $\phi(T_1(K_3) : 2)$ differs from the
unexponentiated prefactor expression
$(\sqrt{(2r - 1)/(2r)}\,\mu + r/(r + 1))\,\mu^{m - n}\,\psi(K_3 : \dots)$ (compare
`eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree`). -/
theorem eval_absCharpoly_semitotalPointGraph_completeGraph_three_ne :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (absCharpoly (semitotalPointGraph (⊤ : SimpleGraph (Fin 3)))).eval 2 ≠
        (Real.sqrt ((2 * (2 : ℝ) - 1) / (2 * (2 : ℝ))) * 2 + (2 : ℝ) / ((2 : ℝ) + 1)) *
          (2 : ℝ) ^ (Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet - Fintype.card (Fin 3)) *
          (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval
            ((2 ^ 2 - (2 : ℝ) ^ 2 / ((2 : ℝ) + 1)) /
              (Real.sqrt ((2 * (2 : ℝ) - 1) / (2 * (2 : ℝ))) * 2 +
                (2 : ℝ) / ((2 : ℝ) + 1))) := by
  refine ⟨connected_completeGraph_three, isRegularOfDegree_completeGraph_three, ?_⟩
  let p : ℝ := Real.sqrt ((2 * (2 : ℝ) - 1) / (2 * (2 : ℝ))) * 2 + (2 : ℝ) / ((2 : ℝ) + 1)
  let x : ℝ := (2 ^ 2 - (2 : ℝ) ^ 2 / ((2 : ℝ) + 1)) / p
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt ((2 * (2 : ℝ) - 1) / (2 * (2 : ℝ))) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp_gt : (5 / 3 : ℝ) < p := by dsimp [p]; linarith
  have hp_ne : p ≠ 0 := by linarith
  have hp_pow_ne : p ^ 3 ≠ p := by
    have hp2 : p < p ^ 2 := by nlinarith
    have hp3 : p ^ 2 < p ^ 3 := by nlinarith
    linarith
  have hx_pos : 0 < x := div_pos (by norm_num) (by linarith)
  have hx_lt : x < 2 := by dsimp [x]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hpsi_ne : (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x ≠ 0 := by
    rw [eval_adjCharpoly_completeGraph_three]
    exact mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
  rw [eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree
    isRegularOfDegree_completeGraph_three (by decide) 2 hp_ne]
  simp only [Nat.cast_ofNat]
  rw [card_edgeSet_completeGraph_three, Fintype.card_fin]
  change p ^ 3 * (2 : ℝ) ^ (3 - 3) * (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x ≠
    p * (2 : ℝ) ^ (3 - 3) * (adjCharpoly (⊤ : SimpleGraph (Fin 3))).eval x
  simp only [Nat.sub_self, pow_zero, mul_one]
  exact fun heq ↦ hp_pow_ne (mul_right_cancel₀ hpsi_ne heq)

/-- On the connected `2`-regular complete graph $K_3$ (`n = 3`, `m = 3`) at `μ = 2`, the
semitotal-line-graph $ABS$ characteristic polynomial value $\phi(T_2(K_3) : 2)$ differs from the
unexponentiated prefactor expression
$(\sqrt{(4r - 2)/(4r)}\,\mu + (3r - 2)/(3r))\,\mu^{n - m}\,\psi(L(K_3) : \dots)$ (compare
`eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree`). -/
theorem eval_absCharpoly_semitotalLineGraph_completeGraph_three_ne
    (μ : ℝ) (hμ : μ = 2) [DecidableRel (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj] :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (absCharpoly (semitotalLineGraph (⊤ : SimpleGraph (Fin 3)))).eval μ ≠
        (Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * μ +
          (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ))) *
          μ ^ (Fintype.card (Fin 3) - Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet) *
          (adjCharpoly (⊤ : SimpleGraph (Fin 3)).lineGraph).eval
            ((μ ^ 2 - (6 * (2 : ℝ) - 4) / (3 * (2 : ℝ))) /
              (Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * μ +
                (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ)))) := by
  subst hμ
  let p : ℝ :=
    Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * 2 + (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ))
  let x : ℝ := (2 ^ 2 - (6 * (2 : ℝ) - 4) / (3 * (2 : ℝ))) / p
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp_gt : (5 / 3 : ℝ) < p := by dsimp [p]; linarith
  have hp_ne : p ≠ 0 := by linarith
  have hp_pow_ne : p ^ 3 ≠ p := by
    have hp2 : p < p ^ 2 := by nlinarith
    have hp3 : p ^ 2 < p ^ 3 := by nlinarith
    linarith
  have hx_pos : 0 < x := div_pos (by norm_num) (by linarith)
  have hx_lt : x < 2 := by dsimp [x]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hline_char :
      adjCharpoly (⊤ : SimpleGraph (Fin 3)).lineGraph =
        adjCharpoly (⊤ : SimpleGraph (Fin 3)) := by
    rw [adjCharpoly_def, completeGraphThreeLineIso.symm.charpoly_adjMatrix_eq ℝ, ← adjCharpoly_def]
  have hpsi_ne : (adjCharpoly (⊤ : SimpleGraph (Fin 3)).lineGraph).eval x ≠ 0 := by
    rw [hline_char, eval_adjCharpoly_completeGraph_three]
    exact mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
  refine ⟨connected_completeGraph_three, isRegularOfDegree_completeGraph_three, ?_⟩
  rw [eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_le_two
    isRegularOfDegree_completeGraph_three (by decide) (by decide) 2 hp_ne]
  simp only [Nat.cast_ofNat]
  rw [card_edgeSet_completeGraph_three, Fintype.card_fin]
  change p ^ 3 * (2 : ℝ) ^ (3 - 3) * (adjCharpoly (⊤ : SimpleGraph (Fin 3)).lineGraph).eval x ≠
    p * (2 : ℝ) ^ (3 - 3) * (adjCharpoly (⊤ : SimpleGraph (Fin 3)).lineGraph).eval x
  simp only [Nat.sub_self, pow_zero, mul_one]
  exact fun heq ↦ hp_pow_ne (mul_right_cancel₀ hpsi_ne heq)

/-- Universal negation of the unexponentiated semitotal-line-graph characteristic polynomial
formula on connected `2`-regular graphs on `Fin 3`. -/
theorem not_forall_eval_absCharpoly_semitotalLineGraph_unexponentiated :
    ¬ (∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj],
        G.Connected → G.IsRegularOfDegree 2 →
        (absCharpoly (semitotalLineGraph G)).eval 2 =
          (Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * 2 +
            (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ))) *
            (2 : ℝ) ^ (Fintype.card (Fin 3) - Fintype.card G.edgeSet) *
            (adjCharpoly G.lineGraph).eval
              ((2 ^ 2 - (6 * (2 : ℝ) - 4) / (3 * (2 : ℝ))) /
                (Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * 2 +
                  (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ))))) := by
  intro h
  let _ : DecidableRel (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj := Classical.decRel _
  obtain ⟨hconn, hreg, hne⟩ := eval_absCharpoly_semitotalLineGraph_completeGraph_three_ne 2 rfl
  exact hne (h ⊤ hconn hreg)

/-! ### 2. Splitting and Shadow Graph Energy Counterexamples on $K_3$ (`r = 2`, `k = 2`) -/

/-- On the connected `2`-regular complete graph $K_3$ with `k = 2`, the $ABS$ energy of the
$2$-splitting graph $Spl_2(K_3)$ (`4 * √(41 / 6)`) differs from
$\sqrt{(5 r k^2 + 15 r k - 9 k + 10 r - 10) / (r(k + 1)(k + 2))}\, E_A(Spl_k(K_3))$
(`12 * √(23 / 6)`; compare `absEnergy_multiSplittingGraph_of_isRegularOfDegree` and
`absEnergy_multiSplittingGraph_eq_mul_energy_multiSplittingGraph`). -/
theorem absEnergy_multiSplittingGraph_completeGraph_three_ne_verbatim :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      absEnergy ((⊤ : SimpleGraph (Fin 3)).multiSplittingGraph 2) ≠
        Real.sqrt
          ((5 * (2 : ℝ) * (2 : ℝ) ^ 2 + 15 * (2 : ℝ) * (2 : ℝ) - 9 * (2 : ℝ) +
            10 * (2 : ℝ) - 10) /
            ((2 : ℝ) * ((2 : ℝ) + 1) * ((2 : ℝ) + 2))) *
          ((⊤ : SimpleGraph (Fin 3)).multiSplittingGraph 2).energy := by
  refine ⟨connected_completeGraph_three, isRegularOfDegree_completeGraph_three, ?_⟩
  rw [absEnergy_multiSplittingGraph_of_isRegularOfDegree isRegularOfDegree_completeGraph_three
    (by decide) 2, energy_multiSplittingGraph, energy_completeGraph_three]
  simp only [Nat.cast_ofNat]
  rw [show (4 * (2 : ℝ) + 1) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- On $K_3$ (`r = 2`) with `k = 2`, even when $E_A(Spl_k(K_3))$ is replaced by $E_A(K_3)$, the
quadratic radicand $(5 r k^2 + 15 r k - 9 k + 10 r - 10) / (r(k + 1)(k + 2))$ (`23 / 6`) differs
from the cubic radicand $(4 r k^3 + (13 r - 8) k^2 + (11 r - 9) k + 2 r - 2) / (r(k + 1)(k + 2))$
(`41 / 6`) in $E_{ABS}(Spl_2(K_3))$. -/
theorem absEnergy_multiSplittingGraph_completeGraph_three_ne_quadratic :
    absEnergy ((⊤ : SimpleGraph (Fin 3)).multiSplittingGraph 2) ≠
      Real.sqrt
        ((5 * (2 : ℝ) * (2 : ℝ) ^ 2 + 15 * (2 : ℝ) * (2 : ℝ) - 9 * (2 : ℝ) +
          10 * (2 : ℝ) - 10) /
          ((2 : ℝ) * ((2 : ℝ) + 1) * ((2 : ℝ) + 2))) *
        (⊤ : SimpleGraph (Fin 3)).energy := by
  rw [absEnergy_multiSplittingGraph_of_isRegularOfDegree isRegularOfDegree_completeGraph_three
    (by decide) 2, energy_completeGraph_three]
  simp only [Nat.cast_ofNat]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- On the connected `2`-regular complete graph $K_3$ with `k = 2`, the $ABS$ energy of the
$2$-shadow graph $D_2(K_3)$ (`√(1 - 1/4) * E_A(D_2(K_3))`) differs from
$k \sqrt{1 - 1/(kr)} \, E_A(D_k(K_3))$ (`2 * √(1 - 1/4) * E_A(D_2(K_3))`; compare
`absEnergy_shadowGraph_of_isRegularOfDegree` and
`absEnergy_shadowGraph_eq_mul_energy_shadowGraph`). -/
theorem absEnergy_shadowGraph_completeGraph_three_ne_mul_shadow_energy :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      absEnergy ((⊤ : SimpleGraph (Fin 3)).shadowGraph 2) ≠
        (2 : ℝ) * Real.sqrt (1 - 1 / ((2 : ℝ) * (2 : ℝ))) *
          ((⊤ : SimpleGraph (Fin 3)).shadowGraph 2).energy := by
  refine ⟨connected_completeGraph_three, isRegularOfDegree_completeGraph_three, ?_⟩
  rw [absEnergy_shadowGraph_eq_mul_energy_shadowGraph isRegularOfDegree_completeGraph_three
    (by decide) (by decide : 1 ≤ 2), energy_shadowGraph, energy_completeGraph_three]
  simp only [Nat.cast_ofNat]
  have hpos : 0 < Real.sqrt (1 - 1 / ((2 : ℝ) * (2 : ℝ))) :=
    Real.sqrt_pos.mpr (by norm_num)
  linarith

end Papers.arxiv_2509_02155
