module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, Vijith Kumar
   Kizhakke Purakkal, Derya Malak, "Non-Linear Function Computation Broadcast", arXiv:2502.13688
   (v1), https://arxiv.org/abs/2502.13688v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13688.RateBounds
public import Papers.arxiv_2502_13688.Achievability

/-!
# Example 1: 3-User Boolean Non-Linear Computation Broadcast

This module formalizes Example 1 from Section III and its Section IV evaluations in Deylam
Salehi, Kizhakke Purakkal, and Malak,
*Non-Linear Function Computation Broadcast* (`arXiv:2502.13688v1`), under standard Lean axioms:

1. **Model, Figure 2 graphs, Eq. (7) MISs, Table I encoding, and Slepian–Wolf comparison**:
   - State space `Example1Vertex := Fin 3 → Bool` ($N = 3, K = 3, q = 2$) with uniform source
     `example1PMF`, side information $\mathcal{S}_i(x) = x_i$, and non-linear Boolean demands
     $f_1 = X_1 \land X_2 \land X_3$, $f_2 = X_1 \lor X_2 \lor X_3$, and
     $f_3 = X_1 \land (X_2 \lor X_3)$.
   - Exact edge sets and cardinalities ($3, 3, 7$, and $13$) of $G_{f_1}, G_{f_2}, G_{f_3}$ and
     $G_{\cup_{i=1}^3 f_i}$ (Figure 2), and complete enumeration of the $6$
     maximal independent sets $\Gamma(G_{\cup_{i=1}^3 f_i})$ (Eq. 7).
   - Verification of Table I, exact conditional
     entropies $H_2(W \mid X_1) = \frac{7}{4} - \frac{3}{8}\log_2 3$ and
     $H_2(W \mid X_2) = H_2(W \mid X_3) = \frac{3}{2}$, Equation (6) rate $\frac{3}{2}$ bits,
     optimality of $\frac{3}{2}$ over all deterministic MIS encodings, comparison with the $2$-bit
     Slepian–Wolf scheme, standing-hypothesis non-vacuity (`example1Model_nonvacuous`), and
     `example1Model_achievableRate_le_three_halves`.
2. **Randomized MIS channel strictly beating $3/2$ and $1.45$ bits**:
   - The valid randomized MIS channel `example1RandChannel` splitting `010` equally between `mis3`
     and `mis6` achieves conditional mutual informations
     $I_2(X; W \mid X_2) = I_2(X; W \mid X_3) = 2 - \frac{3}{8}\log_2 3 \approx 1.4056$ bits and
     $I_2(X; W \mid X_1) = \frac{17}{8} - \frac{5}{16}\log_2 5 - \frac{3}{16}\log_2 3 <
     2 - \frac{3}{8}\log_2 3$, giving $R_{\mathrm{ach}} < 1.45 < 3/2$ and an operationally
     achievable rate $R < 1.45$.
3. **Section IV genie-aided lower bound (Eq. 16 / Eq. 17)**:
   - Exact evaluation of $H_2(f_3 \mid X_3) = \frac{3}{2} - \frac{3}{8}\log_2 3$,
     $H_2(f_1 \mid X_1, X_3, f_3) = \frac{1}{4}$, and
     $H_2(f_2 \mid X_2, X_1, X_3, f_1, f_3) = 0$, and the direct identification of their sum with
     `example1Model.genieRatePerm example1GeniePerm` under the ordering $(f_3, f_1, f_2)$.
4. **Disproofs of Proposition 1 Eq. (13) under Eq. (1)**:
   - Unconditioned $H_2(f_1, f_2, f_3) = \frac{7}{4} > \frac{3}{2} = H_2(W)$, pooled-conditioned
     $H_2(f_1, f_2, f_3 \mid X_1, X_2, X_3) = 0$, and the impossibility result
     `example1_prop1_eq13_forces_const` showing that any function $f'$ satisfying
     $H_2(f' \mid M) = 0$ for all lossless broadcast messages $M$ must be constant ($H_2(f') = 0$).

## Main declarations

- `Papers.arxiv_2502_13688.example1Model`,
  `Papers.arxiv_2502_13688.example1Model_nonvacuous`,
  `Papers.arxiv_2502_13688.maxIndepSetFinset_example1`,
  `Papers.arxiv_2502_13688.example1Table1W`,
  `Papers.arxiv_2502_13688.max_condEntropyBase_example1Table1W`,
  `Papers.arxiv_2502_13688.le_condEntropyBase_user2_of_isValidMISEncoding_example1`,
  `Papers.arxiv_2502_13688.example1Model_achievableRate_le_three_halves`
- `Papers.arxiv_2502_13688.example1RandChannel`,
  `Papers.arxiv_2502_13688.example1RandChannel_isValidMISChannel`,
  `Papers.arxiv_2502_13688.example1Model_achievableRate_le_rand`,
  `Papers.arxiv_2502_13688.example1Model_achievableRate_lt_three_halves`,
  `Papers.arxiv_2502_13688.example1Model_achievableRate_lt_145`,
  `Papers.arxiv_2502_13688.example1Model_exists_isAchievableRate_lt_145`
- `Papers.arxiv_2502_13688.example1_genie_sum_eq`,
  `Papers.arxiv_2502_13688.example1GeniePerm`,
  `Papers.arxiv_2502_13688.example1Model_genieRatePerm_eq`
- `Papers.arxiv_2502_13688.entropyBase_example1_jointDemand`,
  `Papers.arxiv_2502_13688.entropyBase_example1Table1W_lt_jointDemand`,
  `Papers.arxiv_2502_13688.condEntropyBase_example1_jointDemand_allSideInfo`,
  `Papers.arxiv_2502_13688.example1_prop1_eq13_forces_const`,
  `Papers.arxiv_2502_13688.example1_prop1_eq13_entropyBase_eq_zero`,
  `Papers.arxiv_2502_13688.example1_refutes_prop1_eq13`,
  `Papers.arxiv_2502_13688.example1_refutes_prop1_145_lower_bound`

## Source correspondence

- `main_V_online.tex`, Section III:
  - `\label{ex-nonlinear-comp}` (Example 1) & `\label{fig:Graphs}` (Figure 2):
    `example1Model`, `edgeFinset_example1_user0`, `edgeFinset_example1_user1`,
    `edgeFinset_example1_user2`, `edgeFinset_example1_broadcastGraph`,
    `card_edgeFinset_example1_broadcastGraph`
  - `\label{Gamma-3-user}` (Eq. 7): `example1MISFinset`, `maxIndepSetFinset_example1`,
    `card_maxIndepSetFinset_example1`
  - `\label{tab:optimal-joint-distribution}` (Table I) & `\label{R-3-user}` (Eq. 6):
    `example1Table1W`, `example1Table1W_isValidMISEncoding`,
    `example1Table1W_satisfiesRecovery`, `entropyBase_example1Table1W`,
    `condEntropyBase_example1Table1W_user0`, `condEntropyBase_example1Table1W_user1`,
    `condEntropyBase_example1Table1W_user2`, `max_condEntropyBase_example1Table1W`,
    `le_condEntropyBase_user2_of_isValidMISEncoding_example1`,
    `max_condEntropyBase_example1Table1W_le_of_isValidMISEncoding`,
    `example1SlepianWolfMsg`, `entropyBase_example1SlepianWolfMsg`,
    `max_condEntropyBase_example1Table1W_lt_slepianWolf`
  - Randomized MIS rate improvement over Eq. (6):
    `example1RandChannel`, `example1RandChannel_isValidMISChannel`,
    `condMutualInfoBase_example1RandChannel_user0`,
    `condMutualInfoBase_example1RandChannel_user1`,
    `condMutualInfoBase_example1RandChannel_user2`,
    `example1Model_achievableRate_le_rand`, `example1Model_achievableRate_lt_three_halves`,
    `example1Model_achievableRate_lt_145`, `example1Model_exists_isAchievableRate_lt_145`
- `main_V_online.tex`, Section IV:
  - `\label{eq-low-bound-gein-ex-3-user-nonlin}` (Eqs. 16–17):
    `condEntropyBase_example1_demand2_sideInfo2`, `condEntropyBase_example1_genie_term2`,
    `condEntropyBase_example1_genie_term3`, `example1_genie_sum_eq`,
    `example1_genie_sum_lt_achievable`, `example1GeniePerm`, `example1Model_genieRatePerm_eq`
  - `\label{prop-lower-bound-mutual-info}` (Proposition 1, Eq. 13 refutation):
    `entropyBase_example1_jointDemand`, `entropyBase_example1Table1W_lt_jointDemand`,
    `condEntropyBase_example1_jointDemand_allSideInfo`, `example1_prop1_eq13_forces_const`,
    `example1_prop1_eq13_entropyBase_eq_zero`, `example1_refutes_prop1_eq13`,
    `example1_refutes_prop1_145_lower_bound`

## Formalization Notes

See `README.md#formalization-notes` regarding Proposition 1 Eq. (13) under Eq. (1) and the
strict improvement over the $1.5$-bit deterministic Table I rate via randomized MIS test channels.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory SimpleGraph

namespace Papers.arxiv_2502_13688

/-! ### 1. Private logarithm arithmetic and fiber-count helpers -/

section LogHelpers

private lemma log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log (2 : ℝ) ≠ 0 :=
  log_two_pos.ne'

private lemma log_four_eq : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num

private lemma log_eight_eq : Real.log (8 : ℝ) = 3 * Real.log (2 : ℝ) := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, Real.log_pow]
  norm_num

private lemma two_mul_log_two_lt_three_mul_log_three :
    2 * Real.log (2 : ℝ) < 3 * Real.log (3 : ℝ) := by
  have h27 : 3 * Real.log (3 : ℝ) = Real.log (27 : ℝ) := by
    have h : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h, Real.log_pow]; norm_num
  rw [← log_four_eq, h27]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma four_mul_log_two_lt_three_mul_log_three :
    4 * Real.log (2 : ℝ) < 3 * Real.log (3 : ℝ) := by
  have h16 : 4 * Real.log (2 : ℝ) = Real.log (16 : ℝ) := by
    have h : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h, Real.log_pow]; norm_num
  have h27 : 3 * Real.log (3 : ℝ) = Real.log (27 : ℝ) := by
    have h : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h, Real.log_pow]; norm_num
  rw [h16, h27]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma twenty_two_mul_log_two_lt_fifteen_mul_log_three :
    22 * Real.log (2 : ℝ) < 15 * Real.log (3 : ℝ) := by
  have hL : 22 * Real.log (2 : ℝ) = Real.log ((2 : ℝ) ^ (22 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hR : 15 * Real.log (3 : ℝ) = Real.log ((3 : ℝ) ^ (15 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [hL, hR]
  exact Real.log_lt_log (by positivity) (by norm_num)

private lemma two_mul_log_two_add_three_mul_log_three_lt_five_mul_log_five :
    2 * Real.log (2 : ℝ) + 3 * Real.log (3 : ℝ) < 5 * Real.log (5 : ℝ) := by
  have hL : 2 * Real.log (2 : ℝ) + 3 * Real.log (3 : ℝ) = Real.log (108 : ℝ) := by
    have h108 : (108 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h108, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hR : 5 * Real.log (5 : ℝ) = Real.log (3125 : ℝ) := by
    have h3125 : (3125 : ℝ) = (5 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h3125, Real.log_pow]; norm_num
  rw [hL, hR]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Evaluates a finite sum of `Real.log (c a : ℝ)` when `c` takes values in `{1, 2, 3, 4, 5}` by
counting the cardinalities of the fibers `{a | c a = k}` for `k ∈ {2, 3, 4, 5}`. -/
private lemma sum_log_of_counts {α : Type*} [Fintype α] (c : α → ℕ) (n2 n3 n4 n5 : ℕ)
    (hc : ∀ a, c a = 1 ∨ c a = 2 ∨ c a = 3 ∨ c a = 4 ∨ c a = 5)
    (h2 : (Finset.univ.filter fun a ↦ c a = 2).card = n2)
    (h3 : (Finset.univ.filter fun a ↦ c a = 3).card = n3)
    (h4 : (Finset.univ.filter fun a ↦ c a = 4).card = n4)
    (h5 : (Finset.univ.filter fun a ↦ c a = 5).card = n5) :
    (∑ a : α, Real.log (c a : ℝ)) =
      (n2 : ℝ) * Real.log 2 + (n3 : ℝ) * Real.log 3 +
        (n4 : ℝ) * Real.log 4 + (n5 : ℝ) * Real.log 5 := by
  have hpt : ∀ a : α, Real.log (c a : ℝ) =
      (if c a = 2 then Real.log 2 else 0) + (if c a = 3 then Real.log 3 else 0) +
        (if c a = 4 then Real.log 4 else 0) + (if c a = 5 then Real.log 5 else 0) := fun a ↦ by
    rcases hc a with h | h | h | h | h <;> simp [h]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    h2, h3, h4, h5]

end LogHelpers

/-! ### 2. Example 1: Model, Figure 2, Eq. (7), and Table I -/

section Example1Model

/-- State space $\mathcal{V} = \mathbb{F}_2^3$ (`Fin 3 → Bool`) of Example 1. -/
abbrev Example1Vertex : Type := Fin 3 → Bool

/-- Uniform source distribution $P_{X_{[3]}}$ on `Example1Vertex` ($1/8$ per vertex). -/
def example1PMF : PMF Example1Vertex := PMF.uniformFintype Example1Vertex

/-- Definitional unfolding of `example1PMF`. -/
lemma example1PMF_def : example1PMF = PMF.uniformFintype Example1Vertex := by rfl

/-- Vertex `000` in `Example1Vertex`. -/
def v000 : Example1Vertex := ![false, false, false]
/-- Vertex `001` in `Example1Vertex`. -/
def v001 : Example1Vertex := ![false, false, true]
/-- Vertex `010` in `Example1Vertex`. -/
def v010 : Example1Vertex := ![false, true, false]
/-- Vertex `011` in `Example1Vertex`. -/
def v011 : Example1Vertex := ![false, true, true]
/-- Vertex `100` in `Example1Vertex`. -/
def v100 : Example1Vertex := ![true, false, false]
/-- Vertex `101` in `Example1Vertex`. -/
def v101 : Example1Vertex := ![true, false, true]
/-- Vertex `110` in `Example1Vertex`. -/
def v110 : Example1Vertex := ![true, true, false]
/-- Vertex `111` in `Example1Vertex`. -/
def v111 : Example1Vertex := ![true, true, true]

/-- `Example1Vertex` has cardinality $2^3 = 8$. -/
theorem card_example1Vertex : Fintype.card Example1Vertex = 8 := by decide

/-- Explicit enumeration of the $8$ vertices of `Example1Vertex`. -/
theorem univ_example1Vertex :
    (Finset.univ : Finset Example1Vertex) =
      {v000, v001, v010, v011, v100, v101, v110, v111} := by decide

/-- Expansion of any finite sum over `Example1Vertex` into its $8$ vertex evaluations. -/
theorem sum_example1Vertex {M : Type*} [AddCommMonoid M] (f : Example1Vertex → M) :
    (∑ x : Example1Vertex, f x) =
      f v000 + f v001 + f v010 + f v011 + f v100 + f v101 + f v110 + f v111 := by
  rw [univ_example1Vertex]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

/-- Side information $\mathcal{S}_i(x) = X_i$ (`x i`) for user $i \in [3]$ in Example 1. -/
def example1SideInfo (i : Fin 3) (x : Example1Vertex) : Bool := x i

/-- Evaluation lemma for `example1SideInfo`. -/
@[simp] theorem example1SideInfo_apply (i : Fin 3) (x : Example1Vertex) :
    example1SideInfo i x = x i := by rfl

/-- Non-linear Boolean demand functions of Example 1:
- User 1 (`i = 0`): $f_1(X) = X_1 \land X_2 \land X_3$,
- User 2 (`i = 1`): $f_2(X) = X_1 \lor X_2 \lor X_3$,
- User 3 (`i = 2`): $f_3(X) = X_1 \land (X_2 \lor X_3)$. -/
def example1Demand (i : Fin 3) (x : Example1Vertex) : Bool :=
  match i with
  | 0 => x 0 && x 1 && x 2
  | 1 => x 0 || x 1 || x 2
  | 2 => x 0 && (x 1 || x 2)

/-- Evaluation lemma for `example1Demand` at user 1 (`i = 0`). -/
@[simp] theorem example1Demand_zero (x : Example1Vertex) :
    example1Demand 0 x = (x 0 && x 1 && x 2) := by rfl

/-- Evaluation lemma for `example1Demand` at user 2 (`i = 1`). -/
@[simp] theorem example1Demand_one (x : Example1Vertex) :
    example1Demand 1 x = (x 0 || x 1 || x 2) := by rfl

/-- Evaluation lemma for `example1Demand` at user 3 (`i = 2`). -/
@[simp] theorem example1Demand_two (x : Example1Vertex) :
    example1Demand 2 x = (x 0 && (x 1 || x 2)) := by rfl

/-- The $3$-user Boolean non-linear computation broadcast model of Example 1. -/
def example1Model : BroadcastModel (Fin 3) Example1Vertex (fun _ ↦ Bool) (fun _ ↦ Bool) where
  base := 2
  two_le_base := by decide
  pmf := example1PMF
  sideInfo := example1SideInfo
  demand := example1Demand

/-- Base field projection of `example1Model`. -/
@[simp] theorem example1Model_base : example1Model.base = 2 := by rfl

/-- PMF field projection of `example1Model`. -/
@[simp] theorem example1Model_pmf : example1Model.pmf = example1PMF := by rfl

/-- Side-information field projection of `example1Model`. -/
@[simp] theorem example1Model_sideInfo (i : Fin 3) :
    example1Model.sideInfo i = example1SideInfo i := by rfl

/-- Demand field projection of `example1Model`. -/
@[simp] theorem example1Model_demand (i : Fin 3) :
    example1Model.demand i = example1Demand i := by rfl

instance instDecidablePredExample1PMFNeZero :
    DecidablePred fun x : Example1Vertex ↦ example1Model.pmf x ≠ 0 :=
  fun x ↦ isTrue (by rw [example1Model_pmf, example1PMF_def]; exact uniformFintype_apply_ne_zero x)

/-! #### Characteristic graphs and Figure 2 -/

/-- Edge finset $\mathcal{E}_1 = \{\{111, 100\}, \{111, 101\}, \{111, 110\}\}$ of $G_{f_1}$ in
Figure 2 (Left). -/
def example1Edges0 : Finset (Sym2 Example1Vertex) :=
  {s(v111, v100), s(v111, v101), s(v111, v110)}

/-- Edge finset $\mathcal{E}_2 = \{\{000, 001\}, \{000, 100\}, \{000, 101\}\}$ of $G_{f_2}$ in
Figure 2 (Middle left). -/
def example1Edges1 : Finset (Sym2 Example1Vertex) :=
  {s(v000, v001), s(v000, v100), s(v000, v101)}

/-- Edge finset $\mathcal{E}_3$ of $G_{f_3}$ in Figure 2 (Middle right): $3$ edges on $X_3 = 0$
connecting $110$ to $\{000, 010, 100\}$, and $4$ edges on $X_3 = 1$ connecting $\{101, 111\}$ to
$\{001, 011\}$. -/
def example1Edges2 : Finset (Sym2 Example1Vertex) :=
  {s(v110, v000), s(v110, v010), s(v110, v100),
   s(v101, v001), s(v101, v011), s(v111, v001), s(v111, v011)}

/-- **Figure 2 (Left)**: The characteristic graph $G_{f_1}$ has edge set `example1Edges0`. -/
theorem edgeFinset_example1_user0 :
    (example1Model.userCharGraph 0).edgeFinset = example1Edges0 := by decide

/-- $G_{f_1}$ has exactly $3$ edges. -/
theorem card_edgeFinset_example1_user0 :
    (example1Model.userCharGraph 0).edgeFinset.card = 3 := by decide

/-- **Figure 2 (Middle left)**: The characteristic graph $G_{f_2}$ has edge set
`example1Edges1`. -/
theorem edgeFinset_example1_user1 :
    (example1Model.userCharGraph 1).edgeFinset = example1Edges1 := by decide

/-- $G_{f_2}$ has exactly $3$ edges. -/
theorem card_edgeFinset_example1_user1 :
    (example1Model.userCharGraph 1).edgeFinset.card = 3 := by decide

/-- **Figure 2 (Middle right)**: The characteristic graph $G_{f_3}$ has edge set
`example1Edges2`. -/
theorem edgeFinset_example1_user2 :
    (example1Model.userCharGraph 2).edgeFinset = example1Edges2 := by decide

/-- $G_{f_3}$ has exactly $7$ edges. -/
theorem card_edgeFinset_example1_user2 :
    (example1Model.userCharGraph 2).edgeFinset.card = 7 := by decide

/-- **Figure 2 (Right)**: The broadcast union graph $G_{\cup_{i=1}^3 f_i}$ has edge set
$\mathcal{E}_1 \cup \mathcal{E}_2 \cup \mathcal{E}_3$. -/
theorem edgeFinset_example1_broadcastGraph :
    example1Model.broadcastGraph.edgeFinset =
      example1Edges0 ∪ example1Edges1 ∪ example1Edges2 := by decide

/-- The broadcast union graph $G_{\cup_{i=1}^3 f_i}$ in Figure 2 (Right) has $3 + 3 + 7 = 13$
edges. -/
theorem card_edgeFinset_example1_broadcastGraph :
    example1Model.broadcastGraph.edgeFinset.card = 13 := by decide

/-! #### Maximal independent sets Eq. (7) -/

/-- First MIS $\{000, 010, 011\}$ of $\Gamma(G_{\cup_{i=1}^3 f_i})$ in Equation (7). -/
def mis1 : Finset Example1Vertex := {v000, v010, v011}
/-- Second MIS $\{001, 110, 011\}$ of $\Gamma(G_{\cup_{i=1}^3 f_i})$ in Equation (7). -/
def mis2 : Finset Example1Vertex := {v001, v110, v011}
/-- Third MIS $\{001, 010, 011, 100\}$ of $\Gamma(G_{\cup_{i=1}^3 f_i})$ in Equation (7). -/
def mis3 : Finset Example1Vertex := {v001, v010, v011, v100}
/-- Fourth MIS $\{101, 110\}$ of $\Gamma(G_{\cup_{i=1}^3 f_i})$ in Equation (7). -/
def mis4 : Finset Example1Vertex := {v101, v110}
/-- Fifth MIS $\{010, 100, 101\}$ of $\Gamma(G_{\cup_{i=1}^3 f_i})$ in Equation (7). -/
def mis5 : Finset Example1Vertex := {v010, v100, v101}
/-- Sixth MIS $\{000, 010, 111\}$ of $\Gamma(G_{\cup_{i=1}^3 f_i})$ in Equation (7). -/
def mis6 : Finset Example1Vertex := {v000, v010, v111}

/-- The collection of $6$ maximal independent sets listed in Equation (7). -/
def example1MISFinset : Finset (Finset Example1Vertex) :=
  {mis1, mis2, mis3, mis4, mis5, mis6}

/-- **Equation (7)**: The set $\Gamma(G_{\cup_{i=1}^3 f_i})$ of all
maximal independent sets of the Example 1 broadcast graph equals `example1MISFinset`. -/
theorem maxIndepSetFinset_example1 :
    maxIndepSetFinset example1Model.broadcastGraph = example1MISFinset := by
  rw [maxIndepSetFinset_def]
  decide

/-- The Example 1 broadcast graph $G_{\cup_{i=1}^3 f_i}$ has exactly $6$ maximal independent
sets. -/
theorem card_maxIndepSetFinset_example1 :
    (maxIndepSetFinset example1Model.broadcastGraph).card = 6 := by
  rw [maxIndepSetFinset_example1]
  decide

/-! #### Table I and achievable rate Eq. (6) -/

/-- **Table I**: The optimal deterministic MIS encoding
$W : \mathbb{F}_2^3 \to \Gamma(G_{\cup_{i=1}^3 f_i})$ assigning:
- $000, 111 \mapsto \{000, 010, 111\}$ (`mis6`, total mass $2/8$),
- $001, 010, 011, 100 \mapsto \{001, 010, 011, 100\}$ (`mis3`, total mass $4/8$),
- $101, 110 \mapsto \{101, 110\}$ (`mis4`, total mass $2/8$). -/
def example1Table1W (x : Example1Vertex) : Finset Example1Vertex :=
  if x = v000 ∨ x = v111 then mis6
  else if x = v101 ∨ x = v110 then mis4
  else mis3

/-- Definitional unfolding of `example1Table1W`. -/
lemma example1Table1W_def (x : Example1Vertex) :
    example1Table1W x =
      if x = v000 ∨ x = v111 then mis6
      else if x = v101 ∨ x = v110 then mis4
      else mis3 := by rfl

/-- Table I defines a valid MIS encoding ($x \in W(x) \in \Gamma(G_{\cup_{i=1}^3 f_i})$ for all
$x \in \mathbb{F}_2^3$). -/
theorem example1Table1W_isValidMISEncoding :
    example1Model.IsValidMISEncoding example1Table1W := by
  rw [example1Model.isValidMISEncoding_iff, maxIndepSetFinset_example1]
  have hall : ∀ x : Example1Vertex,
      example1Table1W x ∈ example1MISFinset ∧ x ∈ example1Table1W x := by decide
  exact fun x _ ↦ hall x

/-- The Table I MIS encoding satisfies the lossless recovery condition Eq. (1)
($H_2(f_i \mid W, X_i) = 0$ for all $i \in [3]$). -/
theorem example1Table1W_satisfiesRecovery :
    example1Model.SatisfiesRecovery example1Table1W :=
  BroadcastModel.IsValidMISEncoding.satisfiesRecovery example1Model
    example1Table1W_isValidMISEncoding

/-- Standing-hypothesis non-vacuity witness for Example 1: the alphabet satisfies $q \ge 2$, the
state space `Example1Vertex` is nonempty, and `example1Table1W` satisfies lossless recovery. -/
theorem example1Model_nonvacuous :
    2 ≤ example1Model.base ∧ Nonempty Example1Vertex ∧
      example1Model.SatisfiesRecovery example1Table1W :=
  ⟨example1Model.two_le_base, ⟨v000⟩, example1Table1W_satisfiesRecovery⟩

/-- Unconditional binary entropy of the Table I MIS variable $W$:
$H_2(W) = \frac{2}{8}\cdot 2 + \frac{4}{8}\cdot 1 + \frac{2}{8}\cdot 2 = \frac{3}{2}$ bits. -/
theorem entropyBase_example1Table1W :
    entropyBase 2 example1PMF example1Table1W = 3 / 2 := by
  rw [example1PMF_def, entropyBase_uniformFintype_eq, card_example1Vertex,
    sum_log_of_counts _ 4 0 4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast; rw [log_four_eq, log_eight_eq]
  have hlog2 := log_two_ne_zero; field_simp; ring

private lemma condEntropyBase_example1_sideInfo_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Example1Vertex → α) (i : Fin 3) :
    condEntropyBase 2 example1PMF U (example1Model.sideInfo i) =
      (16 * Real.log 2 -
        ∑ ω : Example1Vertex,
          Real.log ((Finset.univ.filter fun ω' : Example1Vertex ↦
            U ω' = U ω ∧ example1Model.sideInfo i ω' = example1Model.sideInfo i ω).card : ℝ)) /
        (8 * Real.log 2) := by
  rw [example1PMF_def, condEntropyBase_uniformFintype_eq, card_example1Vertex]
  have hS : ∀ (j : Fin 3) (v : Example1Vertex),
      (Finset.univ.filter fun x : Example1Vertex ↦
        example1Model.sideInfo j x = example1Model.sideInfo j v).card = 4 := by decide
  simp_rw [hS i, Finset.sum_const, Finset.card_univ, card_example1Vertex, nsmul_eq_mul]
  push_cast
  rw [log_four_eq]
  ring

/-- User 1's conditional entropy under Table I:
$H_2(W \mid X_1) = \frac{7}{4} - \frac{3}{8}\log_2 3$. -/
theorem condEntropyBase_example1Table1W_user0 :
    condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo 0) =
      7 / 4 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [condEntropyBase_example1_sideInfo_eq,
    sum_log_of_counts _ 2 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- User 2's conditional entropy under Table I: $H_2(W \mid X_2) = \frac{3}{2}$ bits. -/
theorem condEntropyBase_example1Table1W_user1 :
    condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo 1) = 3 / 2 := by
  rw [condEntropyBase_example1_sideInfo_eq,
    sum_log_of_counts _ 4 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- User 3's conditional entropy under Table I: $H_2(W \mid X_3) = \frac{3}{2}$ bits. -/
theorem condEntropyBase_example1Table1W_user2 :
    condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo 2) = 3 / 2 := by
  rw [condEntropyBase_example1_sideInfo_eq,
    sum_log_of_counts _ 4 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- **Equation (6) & Table I**:
The maximum conditional entropy $\max_{i \in [3]} H_2(W \mid X_i)$ under the Table I MIS
distribution equals $\frac{3}{2}$ bits ($1.5$ bits). -/
theorem max_condEntropyBase_example1Table1W :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦
      condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo i)) = 3 / 2 := by
  have h0_le :
      condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo 0) ≤ 3 / 2 := by
    rw [condEntropyBase_example1Table1W_user0]
    have hlt := two_mul_log_two_lt_three_mul_log_three
    have hdiv : (2 : ℝ) / 3 < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) log_two_pos]
      linarith
    linarith
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i
    · exact h0_le
    · exact condEntropyBase_example1Table1W_user1.le
    · exact condEntropyBase_example1Table1W_user2.le
  · exact condEntropyBase_example1Table1W_user2 ▸
      Finset.le_sup' (fun i : Fin 3 ↦
        condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo i))
        (Finset.mem_univ 2)

/-- The achievable broadcast rate of Example 1 is at most $3/2$ bits (via the deterministic Table I
MIS encoding). -/
theorem example1Model_achievableRate_le_three_halves :
    example1Model.achievableRate ≤ 3 / 2 := by
  have h := example1Model.achievableRate_le_of_isValidMISEncoding example1Table1W_isValidMISEncoding
  simpa only [example1Model_base, example1Model_pmf, max_condEntropyBase_example1Table1W] using h

/-- **Optimality of the $1.5$-bit rate over all deterministic MIS encodings**:
For every valid deterministic MIS encoding $W : \mathbb{F}_2^3 \to \Gamma(G_{\cup_{i=1}^3 f_i})$,
User 3's conditional entropy satisfies $H_2(W \mid X_3) \ge \frac{3}{2}$. -/
theorem le_condEntropyBase_user2_of_isValidMISEncoding_example1
    {W : Example1Vertex → Finset Example1Vertex} (hW : example1Model.IsValidMISEncoding W) :
    (3 / 2 : ℝ) ≤ condEntropyBase 2 example1PMF W (example1Model.sideInfo 2) := by
  have hW' := (example1Model.isValidMISEncoding_iff W).mp hW
  have hne : ∀ u v : Example1Vertex,
      example1Model.broadcastGraph.Adj u v → W u ≠ W v := fun u v hadj heq ↦ by
    obtain ⟨hu_mis, hu_mem⟩ :=
      hW' u (by rw [example1Model_pmf, example1PMF_def]; exact uniformFintype_apply_ne_zero u)
    obtain ⟨_, hv_mem⟩ :=
      hW' v (by rw [example1Model_pmf, example1PMF_def]; exact uniformFintype_apply_ne_zero v)
    have hInd := ((mem_maxIndepSetFinset_iff example1Model.broadcastGraph).mp hu_mis).1
    exact hInd hu_mem (heq ▸ hv_mem) (example1Model.broadcastGraph.ne_of_adj hadj) hadj
  set F : Example1Vertex → Finset Example1Vertex := fun v ↦
    Finset.univ.filter fun x ↦ W x = W v ∧ example1Model.sideInfo 2 x = example1Model.sideInfo 2 v
  have hlog_card_le : ∀ {S T : Finset Example1Vertex}, S ⊆ T →
      Real.log (S.card : ℝ) ≤ Real.log (T.card : ℝ) := fun {S T} hST ↦ by
    by_cases hS0 : S.card = 0
    · rw [hS0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg T.card
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0))
        (Nat.cast_le.mpr (Finset.card_le_card hST))
  have hcases_true : ∀ (x v : Example1Vertex), v 2 = true →
      example1Model.sideInfo 2 x = example1Model.sideInfo 2 v →
      x = v001 ∨ x = v011 ∨ x = v101 ∨ x = v111 := by decide
  have hcases_false : ∀ (x v : Example1Vertex), v 2 = false →
      example1Model.sideInfo 2 x = example1Model.sideInfo 2 v →
      x = v000 ∨ x = v010 ∨ x = v100 ∨ x = v110 := by decide
  have hsub_single : ∀ v : Example1Vertex,
      (∀ x : Example1Vertex, x ≠ v →
        example1Model.sideInfo 2 x = example1Model.sideInfo 2 v →
        example1Model.broadcastGraph.Adj x v) →
      Real.log ((F v).card : ℝ) ≤ 0 := fun v hadj ↦ by
    have hsub : F v ⊆ {v} := fun x hx ↦ by
      obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_singleton]
      by_contra hxv
      exact hne x v (hadj x hxv hSx) hWx
    exact (hlog_card_le hsub).trans (by simp)
  have h101 : Real.log ((F v101).card : ℝ) ≤ 0 := hsub_single v101 (by decide)
  have h110 : Real.log ((F v110).card : ℝ) ≤ 0 := hsub_single v110 (by decide)
  have h111 : Real.log ((F v111).card : ℝ) ≤ 0 := hsub_single v111 (by decide)
  have hcard_001_011 : (({v001, v011} : Finset Example1Vertex).card : ℝ) = 2 := by
    rw [(by decide : ({v001, v011} : Finset Example1Vertex).card = 2)]; norm_num
  have hcard_000_010 : (({v000, v010} : Finset Example1Vertex).card : ℝ) = 2 := by
    rw [(by decide : ({v000, v010} : Finset Example1Vertex).card = 2)]; norm_num
  have hcard_010_100 : (({v010, v100} : Finset Example1Vertex).card : ℝ) = 2 := by
    rw [(by decide : ({v010, v100} : Finset Example1Vertex).card = 2)]; norm_num
  have h001 : Real.log ((F v001).card : ℝ) ≤ Real.log 2 := by
    have hsub : F v001 ⊆ {v001, v011} := fun x hx ↦ by
      obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
      rcases hcases_true x v001 rfl hSx with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (hne v101 v001 (by decide) hWx)
      · exact False.elim (hne v111 v001 (by decide) hWx)
    simpa [hcard_001_011] using hlog_card_le hsub
  have h011 : Real.log ((F v011).card : ℝ) ≤ Real.log 2 := by
    have hsub : F v011 ⊆ {v001, v011} := fun x hx ↦ by
      obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
      rcases hcases_true x v011 rfl hSx with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (hne v101 v011 (by decide) hWx)
      · exact False.elim (hne v111 v011 (by decide) hWx)
    simpa [hcard_001_011] using hlog_card_le hsub
  have hX3_0 : Real.log ((F v000).card : ℝ) + Real.log ((F v010).card : ℝ) +
      Real.log ((F v100).card : ℝ) ≤ 2 * Real.log 2 := by
    have h000_sub : F v000 ⊆ {v000, v010} := fun x hx ↦ by
      obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
      rcases hcases_false x v000 rfl hSx with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (hne v100 v000 (by decide) hWx)
      · exact False.elim (hne v110 v000 (by decide) hWx)
    have h100_sub : F v100 ⊆ {v010, v100} := fun x hx ↦ by
      obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
      rcases hcases_false x v100 rfl hSx with rfl | rfl | rfl | rfl
      · exact False.elim (hne v000 v100 (by decide) hWx)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (hne v110 v100 (by decide) hWx)
    by_cases h010_eq : W v010 = W v000
    · have h100_one : F v100 ⊆ {v100} := fun x hx ↦ by
        have hx' := h100_sub hx
        obtain ⟨_, hWx, _⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact False.elim (hne v000 v100 (by decide) (h010_eq.symm.trans hWx))
        · exact Finset.mem_singleton_self _
      have h010_sub : F v010 ⊆ {v000, v010} := fun x hx ↦ by
        obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
        exact h000_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWx.trans h010_eq, hSx⟩)
      have hb1 : Real.log ((F v000).card : ℝ) ≤ Real.log 2 := by
        simpa [hcard_000_010] using hlog_card_le h000_sub
      have hb2 : Real.log ((F v010).card : ℝ) ≤ Real.log 2 := by
        simpa [hcard_000_010] using hlog_card_le h010_sub
      have hb3 : Real.log ((F v100).card : ℝ) ≤ 0 :=
        (hlog_card_le h100_one).trans (by simp)
      linarith
    · have h000_one : F v000 ⊆ {v000} := fun x hx ↦ by
        have hx' := h000_sub hx
        obtain ⟨_, hWx, _⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (h010_eq hWx)
      have h010_sub : F v010 ⊆ {v010, v100} := fun x hx ↦ by
        obtain ⟨_, hWx, hSx⟩ := Finset.mem_filter.mp hx
        rcases hcases_false x v010 rfl hSx with rfl | rfl | rfl | rfl
        · exact False.elim (h010_eq hWx.symm)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact False.elim (hne v110 v010 (by decide) hWx)
      have hb1 : Real.log ((F v000).card : ℝ) ≤ 0 :=
        (hlog_card_le h000_one).trans (by simp)
      have hb2 : Real.log ((F v010).card : ℝ) ≤ Real.log 2 := by
        simpa [hcard_010_100] using hlog_card_le h010_sub
      have hb3 : Real.log ((F v100).card : ℝ) ≤ Real.log 2 := by
        simpa [hcard_010_100] using hlog_card_le h100_sub
      linarith
  rw [example1PMF_def, condEntropyBase_uniformFintype_eq, card_example1Vertex,
    sum_example1Vertex, sum_example1Vertex]
  have hS : ∀ v : Example1Vertex,
      (Finset.univ.filter fun x ↦ example1Model.sideInfo 2 x =
        example1Model.sideInfo 2 v).card = 4 := by decide
  simp_rw [hS]
  change (3 / 2 : ℝ) ≤
    ((Real.log 4 + Real.log 4 + Real.log 4 + Real.log 4 +
      Real.log 4 + Real.log 4 + Real.log 4 + Real.log 4) -
      (Real.log ((F v000).card : ℝ) + Real.log ((F v001).card : ℝ) +
       Real.log ((F v010).card : ℝ) + Real.log ((F v011).card : ℝ) +
       Real.log ((F v100).card : ℝ) + Real.log ((F v101).card : ℝ) +
       Real.log ((F v110).card : ℝ) + Real.log ((F v111).card : ℝ))) /
      ((8 : ℝ) * Real.log 2)
  rw [log_four_eq, le_div_iff₀ (mul_pos (by norm_num) log_two_pos)]
  linarith

/-- Consequently, the Table I encoding minimizes $\max_{i \in [3]} H_2(W \mid X_i)$ over all
valid deterministic MIS encodings $W : \mathbb{F}_2^3 \to \Gamma(G_{\cup_{i=1}^3 f_i})$. -/
theorem max_condEntropyBase_example1Table1W_le_of_isValidMISEncoding
    {W : Example1Vertex → Finset Example1Vertex} (hW : example1Model.IsValidMISEncoding W) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦
      condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo i)) ≤
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦
      condEntropyBase 2 example1PMF W (example1Model.sideInfo i)) := by
  rw [max_condEntropyBase_example1Table1W]
  exact (le_condEntropyBase_user2_of_isValidMISEncoding_example1 hW).trans
    (Finset.le_sup' (fun i : Fin 3 ↦ condEntropyBase 2 example1PMF W (example1Model.sideInfo i))
      (Finset.mem_univ 2))

/-- **Slepian–Wolf broadcast message** $(X_1 \oplus_2 X_2, X_2 \oplus_2 X_3)$ (Section III)
enabling full source reconstruction at each user. -/
def example1SlepianWolfMsg (x : Example1Vertex) : Bool × Bool :=
  (xor (x 0) (x 1), xor (x 1) (x 2))

/-- The Slepian–Wolf message $(X_1 \oplus_2 X_2, X_2 \oplus_2 X_3)$ has rate
$H_2(X_1 \oplus_2 X_2, X_2 \oplus_2 X_3) = 2$ bits (Section III). -/
theorem entropyBase_example1SlepianWolfMsg :
    entropyBase 2 example1PMF example1SlepianWolfMsg = 2 := by
  rw [example1PMF_def, entropyBase_uniformFintype_of_const_fiber 2 example1SlepianWolfMsg 2
    (by decide), card_example1Vertex]
  push_cast
  rw [log_eight_eq]
  have hlog2 := log_two_ne_zero
  field_simp
  ring

/-- The graph-based Table I broadcast rate ($1.5$ bits) strictly improves upon the $2$-bit
Slepian–Wolf broadcast rate ($25\%$ rate reduction, Section III). -/
theorem max_condEntropyBase_example1Table1W_lt_slepianWolf :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦
      condEntropyBase 2 example1PMF example1Table1W (example1Model.sideInfo i)) <
    entropyBase 2 example1PMF example1SlepianWolfMsg := by
  rw [max_condEntropyBase_example1Table1W, entropyBase_example1SlepianWolfMsg]
  norm_num

end Example1Model

/-! ### 3. Randomized MIS channel strictly beating $3/2$ and $1.45$ bits -/

section Example1RandomizedMIS

/-- Helper encoding underlying the randomized MIS channel: agrees with `example1Table1W` on all
vertices except `v010`, where the auxiliary fair coin `b : Bool` splits equally between `mis3` and
`mis6`. -/
private def example1RandW (xb : Example1Vertex × Bool) : Finset Example1Vertex :=
  if xb.1 = v010 then (if xb.2 then mis6 else mis3)
  else example1Table1W xb.1

/-- Valid randomized MIS channel on Example 1 sending `v000, v111 ↦ mis6`,
`v001, v011, v100 ↦ mis3`, `v101, v110 ↦ mis4` deterministically, and splitting `v010` 50/50
between `mis3` and `mis6` (weight $1/16$ each). -/
def example1RandChannel : PMF (Example1Vertex × Finset Example1Vertex) :=
  (PMF.uniformFintype (Example1Vertex × Bool)).map fun xb ↦ (xb.1, example1RandW xb)

private lemma card_example1Vertex_prod_bool : Fintype.card (Example1Vertex × Bool) = 16 := by
  decide

/-- `example1RandChannel` is a valid MIS test channel for `example1Model` (correct source marginal
and support contained in $\{(x, W) \mid x \in W \in \Gamma(G_{\cup_{i=1}^3 f_i})\}$). -/
theorem example1RandChannel_isValidMISChannel :
    example1Model.IsValidMISChannel example1RandChannel := by
  rw [example1Model.isValidMISChannel_iff, maxIndepSetFinset_example1]
  refine ⟨?_, ?_⟩
  · change ((PMF.uniformFintype (Example1Vertex × Bool)).map
      fun xb ↦ (xb.1, example1RandW xb)).map Prod.fst = example1PMF
    rw [PMF.map_comp]
    ext x
    rw [PMF.map_apply, tsum_fintype, example1PMF_def, PMF.uniformFintype_apply,
      card_example1Vertex]
    have hsum :
        (∑ a : Example1Vertex × Bool,
          @ite ℝ≥0∞ (x = (Prod.fst ∘ fun xb : Example1Vertex × Bool ↦
            (xb.1, example1RandW xb)) a) (Classical.propDecidable _)
            (PMF.uniformFintype (Example1Vertex × Bool) a) 0) =
        (2 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [PMF.uniformFintype_apply, two_mul]
      · intro a _ hne
        simp [Ne.symm hne]
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    rw [hsum]
    have h16 : (16 : ℝ≥0∞) = (2 : ℝ≥0∞) * (8 : ℝ≥0∞) := by norm_num
    rw [h16, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
    norm_num
  · intro x w hne
    change ((PMF.uniformFintype (Example1Vertex × Bool)).map
      fun xb ↦ (xb.1, example1RandW xb)) (x, w) ≠ 0 at hne
    rw [PMF.map_apply] at hne
    have hex : ∃ xb : Example1Vertex × Bool, (x, w) = (xb.1, example1RandW xb) := by
      by_contra! hall
      refine hne ?_
      rw [tsum_eq_zero_iff]
      intro xb
      simp [hall xb]
    obtain ⟨xb, hxb⟩ := hex
    have hall : ∀ p : Example1Vertex × Bool,
        example1RandW p ∈ example1MISFinset ∧ p.1 ∈ example1RandW p := by decide
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hxb
    rw [h1, h2]
    exact hall xb

private lemma condEntropyBase_example1RandW_fst :
    condEntropyBase 2 (PMF.uniformFintype (Example1Vertex × Bool)) example1RandW Prod.fst =
      1 / 8 := by
  rw [condEntropyBase_uniformFintype_eq, card_example1Vertex_prod_bool]
  have hX : ∀ xb : Example1Vertex × Bool,
      (Finset.univ.filter fun xb' : Example1Vertex × Bool ↦ xb'.1 = xb.1).card = 2 := by decide
  simp_rw [hX, Finset.sum_const, Finset.card_univ, card_example1Vertex_prod_bool, nsmul_eq_mul]
  rw [sum_log_of_counts _ 14 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast
  have hlog2 := log_two_ne_zero; field_simp; ring

private lemma condMutualInfoBase_example1RandChannel_eq (i : Fin 3) :
    condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo i xw.1) =
      (48 * Real.log 2 -
        ∑ xb : Example1Vertex × Bool,
          Real.log ((Finset.univ.filter fun xb' : Example1Vertex × Bool ↦
            example1RandW xb' = example1RandW xb ∧
              example1SideInfo i xb'.1 = example1SideInfo i xb.1).card : ℝ)) /
        (16 * Real.log 2) - 1 / 8 := by
  change condMutualInfoBase 2
      ((PMF.uniformFintype (Example1Vertex × Bool)).map fun xb ↦ (xb.1, example1RandW xb))
      Prod.fst Prod.snd (fun xw ↦ example1SideInfo i xw.1) = _
  rw [condMutualInfoBase_map, condMutualInfoBase_eq_right_sub_condEntropyBase]
  have hcond :
      condEntropyBase 2 (PMF.uniformFintype (Example1Vertex × Bool))
        (Prod.snd ∘ fun xb : Example1Vertex × Bool ↦ (xb.1, example1RandW xb))
        (fun xb ↦ ((Prod.fst ∘ fun p : Example1Vertex × Bool ↦ (p.1, example1RandW p)) xb,
          ((fun xw : Example1Vertex × Finset Example1Vertex ↦ example1SideInfo i xw.1) ∘
            fun p : Example1Vertex × Bool ↦ (p.1, example1RandW p)) xb)) = 1 / 8 := by
    change condEntropyBase 2 (PMF.uniformFintype (Example1Vertex × Bool))
      example1RandW (fun xb ↦ (Prod.fst xb, example1SideInfo i (Prod.fst xb))) = 1 / 8
    rw [condEntropyBase_prod_comp_right, condEntropyBase_example1RandW_fst]
  rw [hcond]
  congr 1
  change condEntropyBase 2 (PMF.uniformFintype (Example1Vertex × Bool))
    example1RandW (fun xb ↦ example1SideInfo i xb.1) = _
  rw [condEntropyBase_uniformFintype_eq, card_example1Vertex_prod_bool]
  have hS : ∀ (j : Fin 3) (xb : Example1Vertex × Bool),
      (Finset.univ.filter fun xb' : Example1Vertex × Bool ↦
        example1SideInfo j xb'.1 = example1SideInfo j xb.1).card = 8 := by decide
  simp_rw [hS i, Finset.sum_const, Finset.card_univ, card_example1Vertex_prod_bool, nsmul_eq_mul]
  push_cast
  rw [log_eight_eq]
  ring

/-- User 1's conditional mutual information under `example1RandChannel`:
$I_2(X; W \mid X_1) = \frac{17}{8} - \frac{5}{16}\log_2 5 - \frac{3}{16}\log_2 3$. -/
theorem condMutualInfoBase_example1RandChannel_user0 :
    condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo 0 xw.1) =
      17 / 8 - (5 / 16) * (Real.log 5 / Real.log 2) - (3 / 16) * (Real.log 3 / Real.log 2) := by
  rw [condMutualInfoBase_example1RandChannel_eq 0,
    sum_log_of_counts _ 4 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast; rw [log_four_eq]
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- User 2's conditional mutual information under `example1RandChannel`:
$I_2(X; W \mid X_2) = 2 - \frac{3}{8}\log_2 3$. -/
theorem condMutualInfoBase_example1RandChannel_user1 :
    condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo 1 xw.1) =
      2 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [condMutualInfoBase_example1RandChannel_eq 1,
    sum_log_of_counts _ 6 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast; rw [log_four_eq]
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- User 3's conditional mutual information under `example1RandChannel`:
$I_2(X; W \mid X_3) = 2 - \frac{3}{8}\log_2 3$. -/
theorem condMutualInfoBase_example1RandChannel_user2 :
    condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo 2 xw.1) =
      2 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [condMutualInfoBase_example1RandChannel_eq 2,
    sum_log_of_counts _ 6 6 4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast; rw [log_four_eq]
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- User 1's conditional mutual information under `example1RandChannel` is strictly smaller than
$2 - \frac{3}{8}\log_2 3$. -/
theorem condMutualInfoBase_example1RandChannel_user0_lt :
    condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo 0 xw.1) <
      2 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [condMutualInfoBase_example1RandChannel_user0]
  have hlt := two_mul_log_two_add_three_mul_log_three_lt_five_mul_log_five
  have hlog2 := log_two_pos
  have hdiv : (2 * Real.log 2 + 3 * Real.log 3) / (16 * Real.log 2) <
      5 * Real.log 5 / (16 * Real.log 2) :=
    div_lt_div_of_pos_right hlt (by positivity)
  have h1 : (2 * Real.log 2 + 3 * Real.log 3) / (16 * Real.log 2) =
      1 / 8 + (3 / 16) * (Real.log 3 / Real.log 2) := by
    have hne := log_two_ne_zero; field_simp; ring
  have h2 : 5 * Real.log 5 / (16 * Real.log 2) =
      (5 / 16) * (Real.log 5 / Real.log 2) := by ring
  linarith

/-- The achievable broadcast rate of Example 1 satisfies
$R_{\mathrm{ach}} \le 2 - \frac{3}{8}\log_2 3 \approx 1.4056$ bits via `example1RandChannel`. -/
theorem example1Model_achievableRate_le_rand :
    example1Model.achievableRate ≤ 2 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  refine (example1Model.achievableRate_le_of_isValidMISChannel
    example1RandChannel_isValidMISChannel).trans ?_
  rw [Finset.sup'_le_iff]
  intro i _
  fin_cases i
  · exact condMutualInfoBase_example1RandChannel_user0_lt.le
  · exact condMutualInfoBase_example1RandChannel_user1.le
  · exact condMutualInfoBase_example1RandChannel_user2.le

/-- Randomized MIS test channels strictly beat the deterministic Table I rate $3/2$ on
Example 1: $R_{\mathrm{ach}} < 3/2$. -/
theorem example1Model_achievableRate_lt_three_halves :
    example1Model.achievableRate < 3 / 2 := by
  refine example1Model_achievableRate_le_rand.trans_lt ?_
  have hlt := four_mul_log_two_lt_three_mul_log_three
  have hdiv : (4 : ℝ) / 3 < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) log_two_pos]
    linarith
  linarith

/-- Randomized MIS test channels strictly beat $1.45$ bits on Example 1:
$R_{\mathrm{ach}} < 145 / 100$. -/
theorem example1Model_achievableRate_lt_145 :
    example1Model.achievableRate < 145 / 100 := by
  refine example1Model_achievableRate_le_rand.trans_lt ?_
  have hlt := twenty_two_mul_log_two_lt_fifteen_mul_log_three
  have hdiv : (22 : ℝ) / 15 < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) log_two_pos]
    linarith
  linarith

/-- Operational achievability on Example 1 strictly below $1.45$ bits: there exists an
operationally achievable broadcast rate $R < 145 / 100$ (via `example1RandChannel` and Theorem 1
operational achievability). -/
theorem example1Model_exists_isAchievableRate_lt_145 :
    ∃ R : ℝ, R < 145 / 100 ∧ example1Model.IsAchievableRate R := by
  have hrand_lt : 2 - (3 / 8) * (Real.log 3 / Real.log 2) < 145 / 100 := by
    have hlt := twenty_two_mul_log_two_lt_fifteen_mul_log_three
    have hdiv : (22 : ℝ) / 15 < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) log_two_pos]
      linarith
    linarith
  let R : ℝ := (2 - (3 / 8) * (Real.log 3 / Real.log 2) + 145 / 100) / 2
  refine ⟨R, by dsimp only [R]; linarith,
    example1Model.isAchievableRate_of_isValidMISChannel example1RandChannel_isValidMISChannel
      fun i ↦ ?_⟩
  fin_cases i
  · exact condMutualInfoBase_example1RandChannel_user0_lt.trans (by dsimp only [R]; linarith)
  · change condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo 1 xw.1) < R
    rw [condMutualInfoBase_example1RandChannel_user1]; dsimp only [R]; linarith
  · change condMutualInfoBase 2 example1RandChannel Prod.fst Prod.snd
        (fun xw ↦ example1Model.sideInfo 2 xw.1) < R
    rw [condMutualInfoBase_example1RandChannel_user2]; dsimp only [R]; linarith

end Example1RandomizedMIS

/-! ### 4. Section IV genie-aided lower bound on Example 1 (Eq. 16 / Eq. 17) -/

section Example1GenieBound

/-- **Equation (17), first genie term**:
$$H_2(f_3 \mid X_3) = \frac{3}{2} - \frac{3}{8}\log_2 3 \approx 0.9056\text{ bits}.$$ -/
theorem condEntropyBase_example1_demand2_sideInfo2 :
    condEntropyBase 2 example1PMF (example1Demand 2) (example1SideInfo 2) =
      3 / 2 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [example1PMF_def, condEntropyBase_uniformFintype_eq, card_example1Vertex]
  have hS : ∀ v : Example1Vertex,
      (Finset.univ.filter fun x ↦ example1SideInfo 2 x = example1SideInfo 2 v).card = 4 := by
    decide
  simp_rw [hS, Finset.sum_const, Finset.card_univ, card_example1Vertex, nsmul_eq_mul]
  rw [sum_log_of_counts _ 4 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast; rw [log_four_eq]
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- **Equation (17), second genie term**:
$$H_2(f_1 \mid X_1, X_3, f_3) = \frac{1}{4} = 0.25\text{ bits}.$$ -/
theorem condEntropyBase_example1_genie_term2 :
    condEntropyBase 2 example1PMF (example1Demand 0)
      (fun x ↦ (example1SideInfo 0 x, example1SideInfo 2 x, example1Demand 2 x)) = 1 / 4 := by
  rw [example1PMF_def, condEntropyBase_uniformFintype_eq, card_example1Vertex,
    sum_log_of_counts _ 6 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide),
    sum_log_of_counts _ 4 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast
  have hlog2 := log_two_ne_zero; field_simp; ring

/-- **Equation (17), third genie term**:
$$H_2(f_2 \mid X_2, X_1, X_3, f_1, f_3) = 0.$$ -/
theorem condEntropyBase_example1_genie_term3 :
    condEntropyBase 2 example1PMF (example1Demand 1)
      (fun x ↦ (example1SideInfo 1 x, example1SideInfo 0 x, example1SideInfo 2 x,
        example1Demand 0 x, example1Demand 2 x)) = 0 := by
  set G3 := fun x : Example1Vertex ↦
    (example1SideInfo 1 x, example1SideInfo 0 x, example1SideInfo 2 x,
      example1Demand 0 x, example1Demand 2 x)
  rw [example1PMF_def, condEntropyBase_uniformFintype_of_const_fiber 2 (example1Demand 1) G3 1 1
    (by decide) (by decide), sub_self, zero_div]

/-- **Equation (17), total genie-aided bound**:
$$H_2(f_3 \mid X_3) + H_2(f_1 \mid X_1, X_3, f_3) + H_2(f_2 \mid X_2, X_1, X_3, f_1, f_3)
  = \frac{7}{4} - \frac{3}{8}\log_2 3 \approx 1.1556\text{ bits}.$$ -/
theorem example1_genie_sum_eq :
    condEntropyBase 2 example1PMF (example1Demand 2) (example1SideInfo 2) +
      condEntropyBase 2 example1PMF (example1Demand 0)
        (fun x ↦ (example1SideInfo 0 x, example1SideInfo 2 x, example1Demand 2 x)) +
      condEntropyBase 2 example1PMF (example1Demand 1)
        (fun x ↦ (example1SideInfo 1 x, example1SideInfo 0 x, example1SideInfo 2 x,
          example1Demand 0 x, example1Demand 2 x)) =
      7 / 4 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [condEntropyBase_example1_demand2_sideInfo2, condEntropyBase_example1_genie_term2,
    condEntropyBase_example1_genie_term3]
  ring

/-- The genie-aided lower bound in Equation (17) is strictly below the $1.5$-bit achievable rate of
Equation (6). -/
theorem example1_genie_sum_lt_achievable :
    condEntropyBase 2 example1PMF (example1Demand 2) (example1SideInfo 2) +
      condEntropyBase 2 example1PMF (example1Demand 0)
        (fun x ↦ (example1SideInfo 0 x, example1SideInfo 2 x, example1Demand 2 x)) +
      condEntropyBase 2 example1PMF (example1Demand 1)
        (fun x ↦ (example1SideInfo 1 x, example1SideInfo 0 x, example1SideInfo 2 x,
          example1Demand 0 x, example1Demand 2 x)) < 3 / 2 := by
  rw [example1_genie_sum_eq]
  have hlt := two_mul_log_two_lt_three_mul_log_three
  have hdiv : (2 : ℝ) / 3 < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) log_two_pos]
    linarith
  linarith

/-- User permutation $(f_3, f_1, f_2)$ (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`) realizing the genie-aided ordering
of Equation (17). -/
def example1GeniePerm : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- Evaluation of `example1GeniePerm` at `0`. -/
@[simp] theorem example1GeniePerm_zero : example1GeniePerm 0 = 2 := by rfl

/-- Evaluation of `example1GeniePerm` at `1`. -/
@[simp] theorem example1GeniePerm_one : example1GeniePerm 1 = 0 := by rfl

/-- Evaluation of `example1GeniePerm` at `2`. -/
@[simp] theorem example1GeniePerm_two : example1GeniePerm 2 = 1 := by rfl

/-- Direct link between Proposition 2's general `BroadcastModel.genieRatePerm` and the Equation (17)
evaluation on Example 1: under `example1GeniePerm`,
$R_{\mathrm{Genie}}(\sigma) = \frac{7}{4} - \frac{3}{8}\log_2 3$. -/
theorem example1Model_genieRatePerm_eq :
    example1Model.genieRatePerm example1GeniePerm =
      7 / 4 - (3 / 8) * (Real.log 3 / Real.log 2) := by
  rw [BroadcastModel.genieRatePerm_def, BroadcastModel.genieRate_def, Fin.sum_univ_three]
  let B' := example1Model.reindex example1GeniePerm
  have h0 : condEntropyBase B'.base B'.pmf (B'.demand 0) (B'.genieCond 0) =
      condEntropyBase 2 example1PMF (example1Demand 2) (example1SideInfo 2) := by
    let g0 : Bool → (∀ _ : {j : Fin 3 // j ≤ 0}, Bool) × (∀ _ : {j : Fin 3 // j < 0}, Bool) :=
      fun s ↦ (fun _ ↦ s, fun j ↦ False.elim (Fin.not_lt_zero j.1 j.2))
    have hg0 : Function.Injective g0 := fun s₁ s₂ h ↦
      congrFun (Prod.mk.injEq .. ▸ h).1 ⟨0, le_rfl⟩
    have hcomp : B'.genieCond 0 = g0 ∘ example1SideInfo 2 := by
      funext x
      refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_)
        (funext fun ⟨j, hj⟩ ↦ False.elim (Fin.not_lt_zero j hj))
      have hj0 : j = 0 := le_antisymm hj (Fin.zero_le j)
      subst hj0
      simp [B', g0]
    have hdem : B'.demand 0 = example1Demand 2 := funext fun x ↦ by simp [B']
    rw [BroadcastModel.reindex_base, BroadcastModel.reindex_pmf, example1Model_base,
      example1Model_pmf, hdem, hcomp, condEntropyBase_comp_right_of_injective _ _ _ _ hg0]
  have h1 : condEntropyBase B'.base B'.pmf (B'.demand 1) (B'.genieCond 1) =
      condEntropyBase 2 example1PMF (example1Demand 0)
        (fun x ↦ (example1SideInfo 0 x, example1SideInfo 2 x, example1Demand 2 x)) := by
    let g1 : Bool × Bool × Bool →
        (∀ _ : {j : Fin 3 // j ≤ 1}, Bool) × (∀ _ : {j : Fin 3 // j < 1}, Bool) :=
      fun t ↦ (fun j ↦ match j.1 with | 0 => t.2.1 | 1 => t.1 | 2 => t.1, fun _ ↦ t.2.2)
    have hg1 : Function.Injective g1 := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by
      have ha : a₁ = a₂ := by
        simpa [g1] using congrFun (Prod.mk.injEq .. ▸ h).1 ⟨1, le_rfl⟩
      have hb : b₁ = b₂ := by
        simpa [g1] using congrFun (Prod.mk.injEq .. ▸ h).1 ⟨0, by decide⟩
      have hc : c₁ = c₂ := by
        simpa [g1] using congrFun (Prod.mk.injEq .. ▸ h).2 ⟨0, by decide⟩
      simp [ha, hb, hc]
    have hcomp : B'.genieCond 1 =
        g1 ∘ fun x ↦ (example1SideInfo 0 x, example1SideInfo 2 x, example1Demand 2 x) := by
      funext x
      refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
      · fin_cases j
        · simp [B', g1]
        · simp [B', g1]
        · exact False.elim (by exact absurd hj (by decide))
      · fin_cases j
        · simp [B', g1]
        · exact False.elim (by exact absurd hj (by decide))
        · exact False.elim (by exact absurd hj (by decide))
    have hdem : B'.demand 1 = example1Demand 0 := funext fun x ↦ by simp [B']
    rw [BroadcastModel.reindex_base, BroadcastModel.reindex_pmf, example1Model_base,
      example1Model_pmf, hdem, hcomp, condEntropyBase_comp_right_of_injective _ _ _ _ hg1]
  have h2 : condEntropyBase B'.base B'.pmf (B'.demand 2) (B'.genieCond 2) =
      condEntropyBase 2 example1PMF (example1Demand 1)
        (fun x ↦ (example1SideInfo 1 x, example1SideInfo 0 x, example1SideInfo 2 x,
          example1Demand 0 x, example1Demand 2 x)) := by
    let g2 : Bool × Bool × Bool × Bool × Bool →
        (∀ _ : {j : Fin 3 // j ≤ 2}, Bool) × (∀ _ : {j : Fin 3 // j < 2}, Bool) :=
      fun t ↦ (fun j ↦ match j.1 with | 0 => t.2.2.1 | 1 => t.2.1 | 2 => t.1,
        fun j ↦ match j.1 with | 0 => t.2.2.2.2 | 1 => t.2.2.2.1 | 2 => t.2.2.2.1)
    have hg2 : Function.Injective g2 := fun ⟨a₁, b₁, c₁, d₁, e₁⟩ ⟨a₂, b₂, c₂, d₂, e₂⟩ h ↦ by
      have ha : a₁ = a₂ := by
        simpa [g2] using congrFun (Prod.mk.injEq .. ▸ h).1 ⟨2, le_rfl⟩
      have hb : b₁ = b₂ := by
        simpa [g2] using congrFun (Prod.mk.injEq .. ▸ h).1 ⟨1, by decide⟩
      have hc : c₁ = c₂ := by
        simpa [g2] using congrFun (Prod.mk.injEq .. ▸ h).1 ⟨0, by decide⟩
      have hd : d₁ = d₂ := by
        simpa [g2] using congrFun (Prod.mk.injEq .. ▸ h).2 ⟨1, by decide⟩
      have he : e₁ = e₂ := by
        simpa [g2] using congrFun (Prod.mk.injEq .. ▸ h).2 ⟨0, by decide⟩
      simp [ha, hb, hc, hd, he]
    have hcomp : B'.genieCond 2 =
        g2 ∘ fun x ↦ (example1SideInfo 1 x, example1SideInfo 0 x, example1SideInfo 2 x,
          example1Demand 0 x, example1Demand 2 x) := by
      funext x
      refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
      · fin_cases j <;> simp [B', g2]
      · fin_cases j
        · simp [B', g2]
        · simp [B', g2]
        · exact False.elim (by exact absurd hj (by decide))
    have hdem : B'.demand 2 = example1Demand 1 := funext fun x ↦ by simp [B']
    rw [BroadcastModel.reindex_base, BroadcastModel.reindex_pmf, example1Model_base,
      example1Model_pmf, hdem, hcomp, condEntropyBase_comp_right_of_injective _ _ _ _ hg2]
  change condEntropyBase B'.base B'.pmf (B'.demand 0) (B'.genieCond 0) +
      condEntropyBase B'.base B'.pmf (B'.demand 1) (B'.genieCond 1) +
      condEntropyBase B'.base B'.pmf (B'.demand 2) (B'.genieCond 2) = _
  rw [h0, h1, h2, example1_genie_sum_eq]

end Example1GenieBound

/-! ### 5. Proposition 1 Eq. (13) refutations -/

section Proposition1Refutation

/-- Joint binary entropy of the three user demands $(f_1, f_2, f_3)$ in Example 1:
$H_2(f_1, f_2, f_3) = \frac{1}{8}\cdot 3 + \frac{4}{8}\cdot 1 + \frac{2}{8}\cdot 2 +
\frac{1}{8}\cdot 3 = \frac{7}{4}$ bits ($1.75$ bits). -/
theorem entropyBase_example1_jointDemand :
    entropyBase 2 example1PMF (fun x ↦
      (example1Demand 0 x, example1Demand 1 x, example1Demand 2 x)) = 7 / 4 := by
  rw [example1PMF_def, entropyBase_uniformFintype_eq, card_example1Vertex,
    sum_log_of_counts _ 2 0 4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  push_cast
  rw [log_four_eq, log_eight_eq]
  have hlog2 := log_two_ne_zero
  field_simp
  ring

/-- **Proposition 1 refutation (unconditioned interpretation)**: The Table I broadcast message $W$
has strictly smaller unconditional entropy ($H_2(W) = 3/2$) than the unconditioned joint demand
tuple $(f_1, f_2, f_3)$ ($H_2(f_1, f_2, f_3) = 7/4$) while satisfying $H_2(f_i \mid W, X_i) = 0$
for all $i \in [3]$. -/
theorem entropyBase_example1Table1W_lt_jointDemand :
    entropyBase 2 example1PMF example1Table1W <
      entropyBase 2 example1PMF (fun x ↦
        (example1Demand 0 x, example1Demand 1 x, example1Demand 2 x)) := by
  rw [entropyBase_example1Table1W, entropyBase_example1_jointDemand]
  norm_num

/-- **Proposition 1 pooled-conditioned interpretation vanishes**: Conditioning the joint demand
tuple $(f_1, f_2, f_3)$ on the pooled side information $(X_1, X_2, X_3)$ yields
$H_2(f_1, f_2, f_3 \mid X_1, X_2, X_3) = 0$ because $(X_1, X_2, X_3)$ determines $X$ uniquely. -/
theorem condEntropyBase_example1_jointDemand_allSideInfo :
    condEntropyBase 2 example1PMF
      (fun x ↦ (example1Demand 0 x, example1Demand 1 x, example1Demand 2 x))
      (fun x ↦ (example1SideInfo 0 x, example1SideInfo 1 x, example1SideInfo 2 x)) = 0 := by
  set F := fun x : Example1Vertex ↦
    (example1Demand 0 x, example1Demand 1 x, example1Demand 2 x)
  set S := fun x : Example1Vertex ↦
    (example1SideInfo 0 x, example1SideInfo 1 x, example1SideInfo 2 x)
  rw [example1PMF_def, condEntropyBase_uniformFintype_of_const_fiber 2 F S 1 1
    (by decide) (by decide), sub_self, zero_div]

/-- **Proposition 1 Eq. (13) impossibility on Example 1**: Any auxiliary function
$f' : \mathbb{F}_2^3 \to \alpha$ satisfying $H_2(f' \mid M) = 0$ for every lossless broadcast
message $M$ (`example1Model.SatisfiesRecovery M`) must be constant on $\mathbb{F}_2^3$. -/
theorem example1_prop1_eq13_forces_const {α : Type*} [Fintype α] (f' : Example1Vertex → α)
    (h : ∀ {μ : Type} [Fintype μ] (M : Example1Vertex → μ),
      example1Model.SatisfiesRecovery M → condEntropyBase 2 example1PMF f' M = 0) :
    ∀ x y : Example1Vertex, f' x = f' y := by
  have hEnc := (example1Model.isValidMISEncoding_iff example1Table1W).mp
    example1Table1W_isValidMISEncoding
  have hconst_mis : ∀ W ∈ maxIndepSetFinset example1Model.broadcastGraph,
      ∀ u ∈ W, ∀ v ∈ W, f' u = f' v := by
    intro W hW u hu v hv
    let M_W : Example1Vertex → Option (Finset Example1Vertex) :=
      fun x ↦ if x ∈ W then none else some (example1Table1W x)
    have hRec : example1Model.SatisfiesRecovery M_W := by
      refine example1Model.satisfiesRecovery_of_isIndepSet M_W fun m ↦ ?_
      cases m with
      | none =>
        have hInd := ((mem_maxIndepSetFinset_iff example1Model.broadcastGraph).mp hW).1
        intro x₁ hx₁ x₂ hx₂ hne
        have h1 : x₁ ∈ W := by
          by_contra hnot
          have hEq : M_W x₁ = none := hx₁
          simp [M_W, hnot] at hEq
        have h2 : x₂ ∈ W := by
          by_contra hnot
          have hEq : M_W x₂ = none := hx₂
          simp [M_W, hnot] at hEq
        exact hInd h1 h2 hne
      | some U =>
        intro x₁ hx₁ x₂ hx₂ hne
        have h1 : x₁ ∉ W ∧ example1Table1W x₁ = U := by
          have hEq : M_W x₁ = some U := hx₁
          by_cases hxW : x₁ ∈ W
          · simp [M_W, hxW] at hEq
          · exact ⟨hxW, by simpa [M_W, hxW] using hEq⟩
        have h2 : x₂ ∉ W ∧ example1Table1W x₂ = U := by
          have hEq : M_W x₂ = some U := hx₂
          by_cases hxW : x₂ ∈ W
          · simp [M_W, hxW] at hEq
          · exact ⟨hxW, by simpa [M_W, hxW] using hEq⟩
        obtain ⟨hU_mis, hx₁_mem⟩ := hEnc x₁
          (by rw [example1Model_pmf, example1PMF_def]; exact uniformFintype_apply_ne_zero x₁)
        obtain ⟨_, hx₂_mem⟩ := hEnc x₂
          (by rw [example1Model_pmf, example1PMF_def]; exact uniformFintype_apply_ne_zero x₂)
        have hInd := ((mem_maxIndepSetFinset_iff example1Model.broadcastGraph).mp hU_mis).1
        exact hInd hx₁_mem (h1.2.trans h2.2.symm ▸ hx₂_mem) hne
    have hzero := h M_W hRec
    have hsupp := (condEntropyBase_eq_zero_iff_support (by decide) example1PMF f' M_W).mp hzero
    exact hsupp u v (uniformFintype_apply_ne_zero u) (uniformFintype_apply_ne_zero v)
      (by simp [M_W, hu, hv])
  have hmis3 : mis3 ∈ maxIndepSetFinset example1Model.broadcastGraph := by
    rw [maxIndepSetFinset_example1]; decide
  have hmis4 : mis4 ∈ maxIndepSetFinset example1Model.broadcastGraph := by
    rw [maxIndepSetFinset_example1]; decide
  have hmis5 : mis5 ∈ maxIndepSetFinset example1Model.broadcastGraph := by
    rw [maxIndepSetFinset_example1]; decide
  have hmis6 : mis6 ∈ maxIndepSetFinset example1Model.broadcastGraph := by
    rw [maxIndepSetFinset_example1]; decide
  have h001 : f' v001 = f' v010 := hconst_mis mis3 hmis3 v001 (by decide) v010 (by decide)
  have h011 : f' v011 = f' v010 := hconst_mis mis3 hmis3 v011 (by decide) v010 (by decide)
  have h100 : f' v100 = f' v010 := hconst_mis mis3 hmis3 v100 (by decide) v010 (by decide)
  have h000 : f' v000 = f' v010 := hconst_mis mis6 hmis6 v000 (by decide) v010 (by decide)
  have h111 : f' v111 = f' v010 := hconst_mis mis6 hmis6 v111 (by decide) v010 (by decide)
  have h101 : f' v101 = f' v010 := hconst_mis mis5 hmis5 v101 (by decide) v010 (by decide)
  have h110 : f' v110 = f' v010 :=
    (hconst_mis mis4 hmis4 v110 (by decide) v101 (by decide)).trans h101
  have hall : ∀ x : Example1Vertex, f' x = f' v010 := fun x ↦ by
    have hx : x ∈ (Finset.univ : Finset Example1Vertex) := Finset.mem_univ x
    rw [univ_example1Vertex] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h000
    · exact h001
    · rfl
    · exact h011
    · exact h100
    · exact h101
    · exact h110
    · exact h111
  intro x y
  exact (hall x).trans (hall y).symm

/-- Corollary of `example1_prop1_eq13_forces_const`: any function $f'$ satisfying Proposition 1's
Eq. (13) ($H_2(f' \mid M) = 0$) for every lossless broadcast message $M$ on Example 1 has zero
entropy ($H_2(f') = 0$). -/
theorem example1_prop1_eq13_entropyBase_eq_zero {α : Type*} [Fintype α]
    (f' : Example1Vertex → α)
    (h : ∀ {μ : Type} [Fintype μ] (M : Example1Vertex → μ),
      example1Model.SatisfiesRecovery M → condEntropyBase 2 example1PMF f' M = 0) :
    entropyBase 2 example1PMF f' = 0 := by
  have hconst := example1_prop1_eq13_forces_const f' h
  have hfun : f' = fun _ ↦ f' v010 := funext fun x ↦ hconst x v010
  rw [hfun, entropyBase_const]

/-- **Refutation of Proposition 1 Eq. (13) (`main_V_online.tex:485-514`) on Example 1**:
no non-constant random variable `f' : Example1Vertex → Bool` satisfies $H_2(f' \mid M) = 0$ for
every single-letter lossless broadcast message $M$ on `example1Model`. -/
theorem example1_refutes_prop1_eq13 :
    ¬ ∃ f' : Example1Vertex → Bool, (∃ x y : Example1Vertex, f' x ≠ f' y) ∧
      ∀ {μ : Type} [Fintype μ] (M : Example1Vertex → μ),
        example1Model.SatisfiesRecovery M → condEntropyBase 2 example1PMF f' M = 0 := by
  rintro ⟨f', ⟨x, y, hne⟩, h⟩
  exact hne (example1_prop1_eq13_forces_const f' h x y)

/-- **Operational refutation of Proposition 1's $1.45$-bit lower bound on Example 1
(`main_V_online.tex:554`)**: $1.45$ bits does not lower-bound all operationally achievable rates
on `example1Model`. -/
theorem example1_refutes_prop1_145_lower_bound :
    ¬ ∀ R : ℝ, example1Model.IsAchievableRate R → (145 / 100 : ℝ) ≤ R := by
  intro h
  obtain ⟨R, hlt, hach⟩ := example1Model_exists_isAchievableRate_lt_145
  exact not_le_of_gt hlt (h R hach)

end Proposition1Refutation

end Papers.arxiv_2502_13688
