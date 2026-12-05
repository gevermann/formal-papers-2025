module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut, "Reveal-or-Obscure: A
Differentially Private Sampling Algorithm for Discrete Distributions", arXiv:2504.14696 (v1),
https://arxiv.org/abs/2504.14696. Original paper copyright (c) 2025 Naima Tasnim, Atefeh Gilani,
Lalitha Sankar, and Oliver Kosut, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_14696.DSROO

/-!
# Source Discrepancy Witnesses for `arXiv:2504.14696v1`

Genuine-carrier counterexamples witnessing the exact boundary and strictness conditions required
for Lemmas 3–4 and Theorem 2 of Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut,
*Reveal-or-Obscure: A Differentially Private Sampling Algorithm for Discrete Distributions*
(`main.tex`, `arXiv:2504.14696v1`):

1. **Literal Lemma 3 (Appendix D, `main.tex:687-693`, Eq. (93))**:
   - `erratum_lemma3_equality_witness`: at $k = 2$, $n = 4$, $\varepsilon = \log(5/4)$, and
     $m = 1 \in \{1, \dots, \lfloor n/k \rfloor\} \cap \{1, \dots, \lfloor (e^\varepsilon - 1)^{-1}
     \rfloor\}$, we have $q_1 = t_1 = 3/5$, falsifying strict inequality $q_1 > t_1$.
   - `erratum_lemma3_top_boundary_witness`: at $k = 3$, $n = 5$ ($k \nmid n$),
     $\varepsilon = \log(5/4)$, and
     $m = 1 = \lfloor n/k \rfloor \le \lfloor (e^\varepsilon - 1)^{-1} \rfloor$, the inequality
     reverses: $q_1 = 21/34 < 9/14 = t_1$.
2. **Literal Lemma 4 (Appendix D, `main.tex:733-738`, Eq. (111))**:
   - `erratum_lemma4_equality_witness`: at $k = 3$, $n = 6$, $\varepsilon = \log(5/4)$, and
     $m = 1 = \lfloor n/k \rfloor - 1$, we have $u_1 q_2 = 0 = v_1 q_1 + w_1$, falsifying strict
     inequality $u_1 q_2 < v_1 q_1 + w_1$.
3. **Literal Theorem 2 (Section 4, `main.tex:344-351`, & Appendix C, `main.tex:570-596`)**:
   - `erratum_theorem2_top_boundary_witness`: on genuine datasets
     $x = (0, 1, 2, 2, 2)$ and $x' = (0, 1, 2, 2, 0)$ in $(\mathrm{Fin}\,3)^5$ ($k = 3, n = 5$)
     at $\varepsilon = \log(5/4)$, `AdjacentDatasets x x'` holds with $m(x) = m(x') = 1$, yet
     $M_{\mathrm{DS\text{-}ROO}}(x', 0) = \frac{61}{170} > \frac{60}{170} =
     e^\varepsilon M_{\mathrm{DS\text{-}ROO}}(x, 0)$.
   - `erratum_theorem2_decay_witness`: on genuine datasets
     $x = (1, 2, 3, 4, 5, 6, 6, 7, 7)$ and $x' = (1, 2, 3, 4, 5, 0, 6, 7, 7)$ in
     $(\mathrm{Fin}\,8)^9$ ($k = 8, n = 9$) at $\varepsilon = \log(4/3)$, `AdjacentDatasets x' x`
     holds with $m(x) = 0$ and $m(x') = 1$, yet
     $M_{\mathrm{DS\text{-}ROO}}(x', 7) = \frac{9}{44} > \frac{20}{99} =
     e^\varepsilon M_{\mathrm{DS\text{-}ROO}}(x, 7)$.

## Main declarations

- `Papers.arxiv_2504_14696.erratum_lemma3_equality_witness`
- `Papers.arxiv_2504_14696.erratum_lemma3_top_boundary_witness`
- `Papers.arxiv_2504_14696.erratum_lemma4_equality_witness`
- `Papers.arxiv_2504_14696.erratum_theorem2_top_boundary_witness`
- `Papers.arxiv_2504_14696.erratum_theorem2_decay_witness`

## Source correspondence

Anchored to Theorem 2 (Section 4, `main.tex:344-351`, & Appendix C, `main.tex:570-596`), Lemma 3
(Appendix D, `main.tex:687-693`, Eq. (93)), and Lemma 4 (Appendix D, `main.tex:733-738`, Eq. (111))
of `arXiv:2504.14696v1`.

## Formalization notes

See `Papers/arxiv_2504_14696/README.md` (`## Formalization Notes`) for detailed analysis and
amended statements.
-/

@[expose] public section

open InformationTheory

namespace Papers.arxiv_2504_14696

/-- Counterexample to literal strictness in Lemma 3 (Appendix D, Eq. (93)): at $k = 2$, $n = 4$,
$\varepsilon = \log(5/4)$, and $m = 1$, both $m \le \lfloor n/k \rfloor$ and
$m \le \lfloor (e^\varepsilon - 1)^{-1} \rfloor$ hold, yet $q_1 = t_1 = \frac{3}{5}$. -/
theorem erratum_lemma3_equality_witness :
    let ε : ℝ := Real.log (5 / 4)
    0 < ε ∧
      1 ≤ Nat.floor (1 / (Real.exp ε - 1)) ∧
      dsRooThreshold 2 4 ε 1 = 3 / 5 ∧
      dsRooQ 2 4 ε 1 = 3 / 5 ∧
      ¬ (dsRooThreshold 2 4 ε 1 < dsRooQ 2 4 ε 1) := by
  intro ε
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp : Real.exp ε = 5 / 4 := Real.exp_log (by norm_num)
  have hfloor : Nat.floor (1 / (Real.exp ε - 1)) = 4 := by
    have h4 : 1 / (Real.exp ε - 1) = ((4 : ℕ) : ℝ) := by
      rw [hexp]
      norm_num
    rw [h4, Nat.floor_natCast]
  have ht1 : dsRooThreshold 2 4 ε 1 = 3 / 5 := by
    rw [dsRooThreshold_def, dsRooU_def, dsRooV_def, dsRooW_def, hexp]
    norm_num
  have hq0 : dsRooQ 2 4 ε 0 = 2 / 3 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 2 4 ε 1 = 3 / 5 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  exact ⟨hε, by omega, ht1, hq1, by linarith⟩

/-- Counterexample to literal Lemma 3 (Appendix D, Eq. (93)) at the top stratum when $k \nmid n$:
at $k = 3$, $n = 5$, $\varepsilon = \log(5/4)$, and $m = 1 = \lfloor n/k \rfloor \le
\lfloor (e^\varepsilon - 1)^{-1} \rfloor$, we have $q_1 = \frac{21}{34} < \frac{9}{14} = t_1$. -/
theorem erratum_lemma3_top_boundary_witness :
    let ε : ℝ := Real.log (5 / 4)
    0 < ε ∧
      1 ≤ Nat.floor (1 / (Real.exp ε - 1)) ∧
      dsRooQ 3 5 ε 1 = 21 / 34 ∧
      dsRooThreshold 3 5 ε 1 = 9 / 14 ∧
      dsRooQ 3 5 ε 1 < dsRooThreshold 3 5 ε 1 := by
  intro ε
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp : Real.exp ε = 5 / 4 := Real.exp_log (by norm_num)
  have hfloor : Nat.floor (1 / (Real.exp ε - 1)) = 4 := by
    have h4 : 1 / (Real.exp ε - 1) = ((4 : ℕ) : ℝ) := by
      rw [hexp]
      norm_num
    rw [h4, Nat.floor_natCast]
  have hq0 : dsRooQ 3 5 ε 0 = 12 / 17 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 3 5 ε 1 = 21 / 34 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  have ht1 : dsRooThreshold 3 5 ε 1 = 9 / 14 := by
    rw [dsRooThreshold_def, dsRooU_def, dsRooV_def, dsRooW_def, hexp]
    norm_num
  exact ⟨hε, by omega, hq1, ht1, by linarith⟩

/-- Counterexample to literal strictness in Lemma 4 (Appendix D, Eq. (111)): at $k = 3$, $n = 6$,
$\varepsilon = \log(5/4)$, and $m = 1 = \lfloor n/k \rfloor - 1$, we have
$u_1 q_2 = 0 = v_1 q_1 + w_1$. -/
theorem erratum_lemma4_equality_witness :
    let ε : ℝ := Real.log (5 / 4)
    0 < ε ∧
      dsRooU 3 6 1 * dsRooQ 3 6 ε 2 = 0 ∧
      dsRooV 3 6 ε 1 * dsRooQ 3 6 ε 1 + dsRooW 6 ε 1 = 0 ∧
      ¬ (dsRooU 3 6 1 * dsRooQ 3 6 ε 2 <
        dsRooV 3 6 ε 1 * dsRooQ 3 6 ε 1 + dsRooW 6 ε 1) := by
  intro ε
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp : Real.exp ε = 5 / 4 := Real.exp_log (by norm_num)
  have hq0 : dsRooQ 3 6 ε 0 = 2 / 3 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 3 6 ε 1 = 3 / 5 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  have hq2 : dsRooQ 3 6 ε 2 = 0 := by
    rw [dsRooQ_succ, dsRooV_def, hexp]
    norm_num
  have hlhs : dsRooU 3 6 1 * dsRooQ 3 6 ε 2 = 0 := by
    rw [dsRooU_def, hq2]
    norm_num
  have hrhs : dsRooV 3 6 ε 1 * dsRooQ 3 6 ε 1 + dsRooW 6 ε 1 = 0 := by
    rw [dsRooV_def, dsRooW_def, hq1, hexp]
    norm_num
  exact ⟨hε, hlhs, hrhs, by linarith⟩

/-- Counterexample to unconditional Theorem 2 (Section 4 & Appendix C) at the non-divisible top
stratum ($k \nmid n$): on genuine datasets $x = (0, 1, 2, 2, 2)$ and $x' = (0, 1, 2, 2, 0)$ in
$(\mathrm{Fin}\,3)^5$ at $\varepsilon = \log(5/4)$, `AdjacentDatasets x x'` holds with
$m(x) = m(x') = 1$, yet $M_{\mathrm{DS\text{-}ROO}}(x', 0) >
e^\varepsilon M_{\mathrm{DS\text{-}ROO}}(x, 0)$, so `IsEpsilonDP (dsRooKernel 3 5 ε) ε` fails. -/
theorem erratum_theorem2_top_boundary_witness :
    let ε : ℝ := Real.log (5 / 4)
    let x : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2]
    let x' : Fin 5 → Fin 3 := ![0, 1, 2, 2, 0]
    0 < ε ∧
      AdjacentDatasets x x' ∧
      minEmpCount x = 1 ∧
      minEmpCount x' = 1 ∧
      Real.exp ε * dsRooKernel 3 5 ε x 0 < dsRooKernel 3 5 ε x' 0 ∧
      ¬ IsEpsilonDP (dsRooKernel 3 5 ε) ε := by
  intro ε x x'
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp : Real.exp ε = 5 / 4 := Real.exp_log (by norm_num)
  have hadj : AdjacentDatasets x x' := by
    rw [adjacentDatasets_iff]
    refine ⟨4, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [x, x']
  have hmx : minEmpCount x = 1 := by
    rw [minEmpCount_of_pos (by norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le (empCount x) (Finset.mem_univ (0 : Fin 3))).trans_eq
        (by rw [empCount_eq_count]; decide)
    · refine (Finset.le_inf'_iff _ _).mpr fun y _ ↦ ?_
      fin_cases y <;> rw [empCount_eq_count] <;> decide
  have hmx' : minEmpCount x' = 1 := by
    rw [minEmpCount_of_pos (by norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le (empCount x') (Finset.mem_univ (1 : Fin 3))).trans_eq
        (by rw [empCount_eq_count]; decide)
    · refine (Finset.le_inf'_iff _ _).mpr fun y _ ↦ ?_
      fin_cases y <;> rw [empCount_eq_count] <;> decide
  have hcx : empCount x 0 = 1 := by rw [empCount_eq_count]; decide
  have hcx' : empCount x' 0 = 2 := by rw [empCount_eq_count]; decide
  have hq0 : dsRooQ 3 5 ε 0 = 12 / 17 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 3 5 ε 1 = 21 / 34 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  have hkx : dsRooKernel 3 5 ε x 0 = 48 / 170 := by
    rw [dsRooKernel_of_pos (by norm_num), empDist_of_pos (by norm_num), hmx, hcx, hq1]
    norm_num
  have hkx' : dsRooKernel 3 5 ε x' 0 = 61 / 170 := by
    rw [dsRooKernel_of_pos (by norm_num), empDist_of_pos (by norm_num), hmx', hcx', hq1]
    norm_num
  have hlt : Real.exp ε * dsRooKernel 3 5 ε x 0 < dsRooKernel 3 5 ε x' 0 := by
    rw [hexp, hkx, hkx']
    norm_num
  have hnotDP : ¬ IsEpsilonDP (dsRooKernel 3 5 ε) ε := by
    intro hDP
    have hle := (isEpsilonDP_iff_pointwise (dsRooKernel 3 5 ε) ε).mp hDP hadj.symm 0
    linarith
  exact ⟨hε, hadj, hmx, hmx', hlt, hnotDP⟩

/-- Counterexample to unconditional Theorem 2 (Section 4 & Appendix C) under steep decay
($1 - q_{m+1} > e^\varepsilon(1 - q_m)$): on genuine datasets
$x = (1, 2, 3, 4, 5, 6, 6, 7, 7)$ and $x' = (1, 2, 3, 4, 5, 0, 6, 7, 7)$ in
$(\mathrm{Fin}\,8)^9$ at $\varepsilon = \log(4/3)$, `AdjacentDatasets x' x` holds with
$m(x) = 0$ and $m(x') = 1$, yet
$M_{\mathrm{DS\text{-}ROO}}(x', 7) > e^\varepsilon M_{\mathrm{DS\text{-}ROO}}(x, 7)$,
falsifying `IsEpsilonDP (dsRooKernel 8 9 ε) ε`. -/
theorem erratum_theorem2_decay_witness :
    let ε : ℝ := Real.log (4 / 3)
    let x : Fin 9 → Fin 8 := ![1, 2, 3, 4, 5, 6, 6, 7, 7]
    let x' : Fin 9 → Fin 8 := ![1, 2, 3, 4, 5, 0, 6, 7, 7]
    0 < ε ∧
      AdjacentDatasets x' x ∧
      minEmpCount x = 0 ∧
      minEmpCount x' = 1 ∧
      Real.exp ε * dsRooKernel 8 9 ε x 7 < dsRooKernel 8 9 ε x' 7 ∧
      ¬ IsEpsilonDP (dsRooKernel 8 9 ε) ε := by
  intro ε x x'
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp : Real.exp ε = 4 / 3 := Real.exp_log (by norm_num)
  have hadj : AdjacentDatasets x' x := by
    rw [adjacentDatasets_iff]
    refine ⟨5, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [x, x']
  have hmx : minEmpCount x = 0 := by
    rw [minEmpCount_of_pos (by norm_num)]
    apply Nat.le_zero.mp
    exact (Finset.inf'_le (empCount x) (Finset.mem_univ (0 : Fin 8))).trans_eq
      (by rw [empCount_eq_count]; decide)
  have hmx' : minEmpCount x' = 1 := by
    rw [minEmpCount_of_pos (by norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le (empCount x') (Finset.mem_univ (0 : Fin 8))).trans_eq
        (by rw [empCount_eq_count]; decide)
    · refine (Finset.le_inf'_iff _ _).mpr fun y _ ↦ ?_
      fin_cases y <;> rw [empCount_eq_count] <;> decide
  have hcx : empCount x 7 = 2 := by rw [empCount_eq_count]; decide
  have hcx' : empCount x' 7 = 2 := by rw [empCount_eq_count]; decide
  have hq0 : dsRooQ 8 9 ε 0 = 8 / 11 := by
    rw [dsRooQ_zero, hexp]
    norm_num
  have hq1 : dsRooQ 8 9 ε 1 = 2 / 11 := by
    rw [dsRooQ_succ, dsRooU_def, dsRooV_def, dsRooW_def, hq0, hexp]
    norm_num
  have hkx : dsRooKernel 8 9 ε x 7 = 5 / 33 := by
    rw [dsRooKernel_of_pos (by norm_num), empDist_of_pos (by norm_num), hmx, hcx, hq0]
    norm_num
  have hkx' : dsRooKernel 8 9 ε x' 7 = 9 / 44 := by
    rw [dsRooKernel_of_pos (by norm_num), empDist_of_pos (by norm_num), hmx', hcx', hq1]
    norm_num
  have hlt : Real.exp ε * dsRooKernel 8 9 ε x 7 < dsRooKernel 8 9 ε x' 7 := by
    rw [hexp, hkx, hkx']
    norm_num
  have hnotDP : ¬ IsEpsilonDP (dsRooKernel 8 9 ε) ε := by
    intro hDP
    have hle := (isEpsilonDP_iff_pointwise (dsRooKernel 8 9 ε) ε).mp hDP hadj 7
    linarith
  exact ⟨hε, hadj, hmx, hmx', hlt, hnotDP⟩

end Papers.arxiv_2504_14696
