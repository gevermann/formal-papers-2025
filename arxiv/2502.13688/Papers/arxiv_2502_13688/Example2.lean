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
public import Mathlib.Data.ZMod.Basic

/-!
# Example 2: 3-User Linear Computation Broadcast over $\mathbb{F}_3$ and Refuted Rate Claims

This module formalizes Example 2 (`\label{ex-linear-comp-jafar}` and
`\label{ex-lineaer-rate-split}`) of Deylam Salehi, Kizhakke Purakkal, and Malak,
*Non-Linear Function Computation Broadcast* (`arXiv:2502.13688v1`, Section III), together with
three exact refutations on this canonical model (proved under standard Lean axioms):

1. **Example 2 model, compatibility split scheme, and MIS constructions**:
   - State space `Example2Vertex := Fin 3 → ZMod 3` ($N = 3, K = 3, q = 3$) with uniform source
     distribution `example2PMF`, side information $\mathcal{S}_i(x) = x_i$, and linear demands
     $f_1 = X_2 + X_3$, $f_2 = X_1 + X_3$, and $f_3 = X_1 + 2 X_2$.
   - Pairwise compatible linear combinations $Z_{12}, Z_{13}, Z_{23}$, their unit base-$3$
     entropies, and the $2$-slot split broadcast scheme
     $(Z_{12}^1, Z_{23}^2, Z_{13}^1 + Z_{13}^2)$ achieving exact $2$-block recovery at normalized
     rate $3/2$.
   - Vector-based MIS partition `example2MISW` into $9$ affine $3$-element maximal independent
     sets, the conditional regime entropies $H_3(M_1) = 1$ (on $X_2 = 0$) and
     $H_3(\mathbf{M}_2) = \log_3 6$ (on $X_2 \ne 0$), the weighted rate
     $1 + \frac{2}{3}\log_3 2 < \frac{3}{2}$, and the omitted regime-indicator entropy
     $H_3(\mathbf{1}_{X_2 = 0}) = 1 - \frac{2}{3}\log_3 2$ accounting for the gap to
     $H_3(W) = 2$.
2. **Universal $n$-block converse (refuting the Section III-B rate claim, Eq. 8)**:
   - Every $n$-block lossless broadcast message ($n \ge 1$) on `example2Model` satisfies
     $H_3(M) / n \ge 3/2$ (`example2_block_converse_three_halves`), proved via strong
     subadditivity (`entropyBase_submodular`). Consequently, no $n$-block scheme achieves the
     claimed rate $1 + \frac{2}{3}\log_3 2$ (`example2_refutes_vectorBased_rate_claim`).
3. **Single-letter converse functional $R_{\mathrm{con}}$ strictly exceeds $3/2$ (refuting
   Theorem 1's claim that $R_{\mathrm{con}}$ is an $n$-block lower bound)**:
   - Combinatorial fiber-product bound on `example2Model.broadcastGraph`: every independent set
     $A$ and $x \in A$ satisfy $\prod_{i=0}^2 |\{y \in A \mid y_i = x_i\}| \le 4$
     (`example2_indepSet_slice_prod_le_four`).
   - Consequently, every finite joint-recovery channel $P_{X, U}$ satisfies
     $\max_i I_3(X; U \mid X_i) \ge 2 - \frac{2}{3}\log_3 2 > 3/2$, so
     $R_{\mathrm{con}} \ge 2 - \frac{2}{3}\log_3 2 > 3/2$ (`example2_three_halves_lt_converseRate`),
     while the $2$-slot split scheme achieves normalized rate $3/2 < R_{\mathrm{con}}$
     (`theorem1_converseRate_not_block_lower_bound`).
4. **Refutation of Proposition 1 Eq. (13) on Example 2**:
   - Any function $f'$ satisfying $H_3(f' \mid M) = 0$ for every lossless broadcast message $M$ on
     `example2Model` must be constant (`example2_prop1_eq13_forces_const`), hence
     $H_3(f') = 0$ (`example2_prop1_eq13_entropyBase_eq_zero`).

## Main declarations

- `Papers.arxiv_2502_13688.example2Model`,
  `Papers.arxiv_2502_13688.example2Model_nonvacuous`,
  `Papers.arxiv_2502_13688.example2SplitBlockMsg`,
  `Papers.arxiv_2502_13688.example2SplitBlockMsg_satisfiesBlockRecovery`,
  `Papers.arxiv_2502_13688.entropyBase_example2SplitBlockMsg_div_two`,
  `Papers.arxiv_2502_13688.entropyBase_example2Regime`,
  `Papers.arxiv_2502_13688.entropyBase_example2MISW_eq_regime_add_weighted`
- `Papers.arxiv_2502_13688.example2_block_converse_three_halves`,
  `Papers.arxiv_2502_13688.example2_refutes_vectorBased_rate_claim`
- `Papers.arxiv_2502_13688.example2_indepSet_slice_prod_le_four`,
  `Papers.arxiv_2502_13688.example2_le_max_condMutualInfoBase_of_satisfiesJointRecovery`,
  `Papers.arxiv_2502_13688.example2_converseRate_ge`,
  `Papers.arxiv_2502_13688.example2_three_halves_lt_converseRate`,
  `Papers.arxiv_2502_13688.theorem1_converseRate_not_block_lower_bound`
- `Papers.arxiv_2502_13688.example2_prop1_eq13_forces_const`,
  `Papers.arxiv_2502_13688.example2_prop1_eq13_entropyBase_eq_zero`

## Source correspondence

- `main_V_online.tex`:
  - Section III (`\label{ex-linear-comp-jafar}`, unnumbered `\label{ex-lineaer-rate-split}`, Eq. 8):
    `example2Model`, `example2Z12`, `example2Z13`, `example2Z23`, `example2SplitMsg`,
    `example2SplitBlockMsg`, `example2AffineMIS`, `example2MISW`, `example2M1`, `example2M2`,
    `example2Regime`, `example2_block_converse_three_halves`,
    `example2_refutes_vectorBased_rate_claim`
  - Section IV (`\label{theo-inner-and-outer}`, Theorem 1, Eq. 10):
    `example2_indepSet_slice_prod_le_four`,
    `example2_le_max_condMutualInfoBase_of_satisfiesJointRecovery`,
    `example2_converseRate_ge`, `example2_three_halves_lt_converseRate`,
    `theorem1_converseRate_not_block_lower_bound`
  - Section IV (`\label{prop-lower-bound-mutual-info}`, Proposition 1, Eq. 13):
    `example2_prop1_eq13_forces_const`, `example2_prop1_eq13_entropyBase_eq_zero`

## Formalization Notes

See `README.md#formalization-notes` for the three refuted claims verified in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory SimpleGraph

namespace Papers.arxiv_2502_13688

/-! ### 1. Private arithmetic and information-theoretic helpers -/

section Helpers

private lemma log_three_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
private lemma log_three_ne_zero : Real.log (3 : ℝ) ≠ 0 := log_three_pos.ne'

private lemma log_four_eq : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_six_eq : Real.log (6 : ℝ) = Real.log (2 : ℝ) + Real.log (3 : ℝ) := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_nine_eq : Real.log (9 : ℝ) = 2 * Real.log (3 : ℝ) := by
  rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_eighteen_eq : Real.log (18 : ℝ) = Real.log (6 : ℝ) + Real.log (3 : ℝ) := by
  rw [show (18 : ℝ) = 6 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_twenty_seven_eq : Real.log (27 : ℝ) = 3 * Real.log (3 : ℝ) := by
  rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_729_eq : Real.log (729 : ℝ) = 6 * Real.log (3 : ℝ) := by
  rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num

private lemma log_two_div_log_three_lt_three_quarters :
    Real.log (2 : ℝ) / Real.log (3 : ℝ) < (3 : ℝ) / 4 := by
  have h16 : 4 * Real.log (2 : ℝ) < 3 * Real.log (3 : ℝ) := by
    rw [show 4 * Real.log (2 : ℝ) = Real.log (16 : ℝ) by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num,
      ← log_twenty_seven_eq]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [div_lt_div_iff₀ log_three_pos (by norm_num)]
  linarith

/-- Sum of real-valued point masses of a finite `PMF` equals `1`. -/
private lemma pmf_sum_toReal {α : Type*} [Fintype α] (q : PMF α) :
    (∑ a : α, (q a).toReal) = 1 := by
  have hsum : (∑ a : α, q a) = 1 := by simpa [tsum_fintype] using q.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), hsum, ENNReal.toReal_one]

/-- Support-restricted upper bound on `pmfShannonEntropyReal`: if the support of `q` lies in a
nonempty finset `S`, then `pmfShannonEntropyReal q ≤ Real.log S.card`. -/
private lemma pmfShannonEntropyReal_le_log_card_support {α : Type*} [Fintype α]
    (q : PMF α) {S : Finset α} (hS : ∀ a : α, q a ≠ 0 → a ∈ S) (hSne : S.Nonempty) :
    pmfShannonEntropyReal q ≤ Real.log (S.card : ℝ) := by
  have hNpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hzero_out : ∀ a ∉ S, q a = 0 := fun a ha ↦ by
    by_contra hne; exact ha (hS a hne)
  have hsum_q : (∑ a ∈ S, (q a).toReal) = 1 := by
    rw [← pmf_sum_toReal q]
    exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by simp [hzero_out a ha]
  have hent : pmfShannonEntropyReal q = ∑ a ∈ S, Real.negMulLog (q a).toReal := by
    rw [pmfShannonEntropyReal_def]
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by
      simp [hzero_out a ha, Real.negMulLog]
  have hterm : ∀ a ∈ S,
      Real.negMulLog (q a).toReal - (q a).toReal * Real.log (S.card : ℝ) ≤
        (1 : ℝ) / (S.card : ℝ) - (q a).toReal := fun a _ ↦ by
    by_cases hqa : q a = 0
    · simp only [hqa, ENNReal.toReal_zero, Real.negMulLog, zero_mul, neg_zero, sub_zero]
      exact div_nonneg zero_le_one hNpos.le
    · have hp : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hprod_pos : 0 < (q a).toReal * (S.card : ℝ) := mul_pos hp hNpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hprod_pos)
      have hlhs : Real.negMulLog (q a).toReal - (q a).toReal * Real.log (S.card : ℝ) =
          (q a).toReal * Real.log ((1 : ℝ) / ((q a).toReal * (S.card : ℝ))) := by
        rw [Real.negMulLog, Real.log_div one_ne_zero hprod_pos.ne', Real.log_one, zero_sub,
          Real.log_mul hp.ne' hNpos.ne']
        ring
      have hrhs : (q a).toReal * ((1 : ℝ) / ((q a).toReal * (S.card : ℝ)) - 1) =
          (1 : ℝ) / (S.card : ℝ) - (q a).toReal := by
        field_simp [hp.ne', hNpos.ne']
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left hlog hp.le
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_q, one_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, hsum_q, mul_one_div_cancel hNpos.ne', sub_self] at hsum_le
  linarith [hent]

/-- Pushing `PMF.uniformFintype α` forward along an equivalence `e : α ≃ β` yields
`PMF.uniformFintype β`. -/
private lemma pmf_uniformFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a hne
    have hbe : b ≠ e a := fun h ↦ hne (e.injective (by simp [h]))
    simp [hbe]

/-- An i.i.d. product of uniform distributions over `Fin n` is uniform on `Fin n → Ω`. -/
private lemma pmf_pi_uniformFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω] (n : ℕ) :
    (PMF.pi fun _ : Fin n ↦ PMF.uniformFintype Ω) = PMF.uniformFintype (Fin n → Ω) := by
  ext x
  rw [PMF.pi_apply, PMF.uniformFintype_apply]
  simp only [PMF.uniformFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, ← ENNReal.inv_pow, Nat.cast_pow]

/-- If `H_q(U | V) = 0`, then `H_q(U, V) = H_q(V)`. -/
private lemma entropyBase_prod_eq_right_of_condEntropyBase_eq_zero {Ω X Y : Type*}
    [Fintype X] [Fintype Y] {q : ℕ} {p : PMF Ω} {U : Ω → X} {V : Ω → Y}
    (h : condEntropyBase q p U V = 0) :
    entropyBase q p (fun ω ↦ (U ω, V ω)) = entropyBase q p V := by
  linarith [condEntropyBase_def q p U V]

end Helpers

/-! ### 2. Example 2: Model, Compatibility Split Scheme, and MIS -/

section Example2Model

/-- State space $\mathcal{V} = \mathbb{F}_3^3$ (`Fin 3 → ZMod 3`) of Example 2. -/
abbrev Example2Vertex : Type := Fin 3 → ZMod 3

/-- Uniform source distribution $P_{X_{[3]}}$ on `Example2Vertex` ($1/27$ per vertex). -/
def example2PMF : PMF Example2Vertex := PMF.uniformFintype Example2Vertex

/-- Definitional unfolding of `example2PMF`. -/
lemma example2PMF_def : example2PMF = PMF.uniformFintype Example2Vertex := by rfl

/-- `Example2Vertex` has cardinality $3^3 = 27$. -/
theorem card_example2Vertex : Fintype.card Example2Vertex = 27 := by decide

/-- Side information $\mathcal{S}_i(x) = X_i$ (`x i`) for user $i \in [3]$ in Example 2. -/
def example2SideInfo (i : Fin 3) (x : Example2Vertex) : ZMod 3 := x i

/-- Pointwise evaluation of `example2SideInfo`. -/
@[simp] theorem example2SideInfo_apply (i : Fin 3) (x : Example2Vertex) :
    example2SideInfo i x = x i := by rfl

/-- Linear $\mathbb{F}_3$ demand functions of Example 2:
- User 1 (`i = 0`): $f_1(X) = X_2 \oplus_3 X_3$,
- User 2 (`i = 1`): $f_2(X) = X_1 \oplus_3 X_3$,
- User 3 (`i = 2`): $f_3(X) = X_1 \oplus_3 2 X_2$. -/
def example2Demand (i : Fin 3) (x : Example2Vertex) : ZMod 3 :=
  match i with
  | 0 => x 1 + x 2
  | 1 => x 0 + x 2
  | 2 => x 0 + 2 * x 1

/-- The $3$-user linear computation broadcast model over $\mathbb{F}_3$ of Example 2. -/
def example2Model :
    BroadcastModel (Fin 3) Example2Vertex (fun _ ↦ ZMod 3) (fun _ ↦ ZMod 3) where
  base := 3
  two_le_base := by decide
  pmf := example2PMF
  sideInfo := example2SideInfo
  demand := example2Demand

/-- Base alphabet size of `example2Model`. -/
@[simp] theorem example2Model_base : example2Model.base = 3 := by rfl
/-- Source distribution of `example2Model`. -/
@[simp] theorem example2Model_pmf : example2Model.pmf = example2PMF := by rfl
/-- Side information map of `example2Model`. -/
@[simp] theorem example2Model_sideInfo : example2Model.sideInfo = example2SideInfo := by rfl
/-- Demand map of `example2Model`. -/
@[simp] theorem example2Model_demand : example2Model.demand = example2Demand := by rfl

instance instDecidablePredExample2PMFNeZero :
    DecidablePred fun x : Example2Vertex ↦ example2Model.pmf x ≠ 0 :=
  fun x ↦ isTrue (by rw [example2Model_pmf, example2PMF_def]; exact uniformFintype_apply_ne_zero x)

/-! #### Compatibility function-based approach -/

/-- Compatible linear function $Z_{12}(X) = X_1 \oplus_3 X_2 \oplus_3 X_3$ for user pair
$(1, 2)$. -/
def example2Z12 (x : Example2Vertex) : ZMod 3 := x 0 + x 1 + x 2

/-- Compatible linear function $Z_{13}(X) = X_1 \oplus_3 2 X_2 \oplus_3 2 X_3$ for user pair
$(1, 3)$. -/
def example2Z13 (x : Example2Vertex) : ZMod 3 := x 0 + 2 * x 1 + 2 * x 2

/-- Compatible linear function $Z_{23}(X) = X_1 \oplus_3 2 X_2 \oplus_3 X_3$ for user pair
$(2, 3)$. -/
def example2Z23 (x : Example2Vertex) : ZMod 3 := x 0 + 2 * x 1 + x 2

/-- User 1 recovers $f_1(X) = Z_{12}(X) - X_1$ from $(Z_{12}, X_1)$. -/
theorem example2Demand_0_eq_Z12_sub (x : Example2Vertex) :
    example2Demand 0 x = example2Z12 x - example2SideInfo 0 x := by
  dsimp [example2Demand, example2Z12, example2SideInfo]; ring

/-- User 2 recovers $f_2(X) = Z_{12}(X) - X_2$ from $(Z_{12}, X_2)$. -/
theorem example2Demand_1_eq_Z12_sub (x : Example2Vertex) :
    example2Demand 1 x = example2Z12 x - example2SideInfo 1 x := by
  dsimp [example2Demand, example2Z12, example2SideInfo]; ring

/-- User 1 recovers $f_1(X) = 2 (Z_{13}(X) - X_1)$ in $\mathbb{F}_3$ from $(Z_{13}, X_1)$. -/
theorem example2Demand_0_eq_two_mul_Z13_sub (x : Example2Vertex) :
    example2Demand 0 x = 2 * (example2Z13 x - example2SideInfo 0 x) := by
  dsimp [example2Demand, example2Z13, example2SideInfo]
  rw [show (2 : ZMod 3) = -1 from rfl]; ring

/-- User 3 recovers $f_3(X) = Z_{13}(X) - 2 X_3$ from $(Z_{13}, X_3)$. -/
theorem example2Demand_2_eq_Z13_sub (x : Example2Vertex) :
    example2Demand 2 x = example2Z13 x - 2 * example2SideInfo 2 x := by
  dsimp [example2Demand, example2Z13, example2SideInfo]; ring

/-- User 2 recovers $f_2(X) = Z_{23}(X) - 2 X_2$ from $(Z_{23}, X_2)$. -/
theorem example2Demand_1_eq_Z23_sub (x : Example2Vertex) :
    example2Demand 1 x = example2Z23 x - 2 * example2SideInfo 1 x := by
  dsimp [example2Demand, example2Z23, example2SideInfo]; ring

/-- User 3 recovers $f_3(X) = Z_{23}(X) - X_3$ from $(Z_{23}, X_3)$. -/
theorem example2Demand_2_eq_Z23_sub (x : Example2Vertex) :
    example2Demand 2 x = example2Z23 x - example2SideInfo 2 x := by
  dsimp [example2Demand, example2Z23, example2SideInfo]; ring

/-- Compatibility of $Z_{12}$ for User 1: $H_3(f_1 \mid Z_{12}, X_1) = 0$. -/
theorem condEntropyBase_example2_demand0_Z12 :
    condEntropyBase 3 example2PMF (example2Demand 0)
      (fun x ↦ (example2Z12 x, example2SideInfo 0 x)) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := fun zs : ZMod 3 × ZMod 3 ↦ zs.1 - zs.2) 3 _
    fun x _ ↦ example2Demand_0_eq_Z12_sub x

/-- Compatibility of $Z_{12}$ for User 2: $H_3(f_2 \mid Z_{12}, X_2) = 0$. -/
theorem condEntropyBase_example2_demand1_Z12 :
    condEntropyBase 3 example2PMF (example2Demand 1)
      (fun x ↦ (example2Z12 x, example2SideInfo 1 x)) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := fun zs : ZMod 3 × ZMod 3 ↦ zs.1 - zs.2) 3 _
    fun x _ ↦ example2Demand_1_eq_Z12_sub x

/-- Compatibility of $Z_{13}$ for User 1: $H_3(f_1 \mid Z_{13}, X_1) = 0$. -/
theorem condEntropyBase_example2_demand0_Z13 :
    condEntropyBase 3 example2PMF (example2Demand 0)
      (fun x ↦ (example2Z13 x, example2SideInfo 0 x)) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := fun zs : ZMod 3 × ZMod 3 ↦ 2 * (zs.1 - zs.2)) 3 _
    fun x _ ↦ example2Demand_0_eq_two_mul_Z13_sub x

/-- Compatibility of $Z_{13}$ for User 3: $H_3(f_3 \mid Z_{13}, X_3) = 0$. -/
theorem condEntropyBase_example2_demand2_Z13 :
    condEntropyBase 3 example2PMF (example2Demand 2)
      (fun x ↦ (example2Z13 x, example2SideInfo 2 x)) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := fun zs : ZMod 3 × ZMod 3 ↦ zs.1 - 2 * zs.2) 3 _
    fun x _ ↦ example2Demand_2_eq_Z13_sub x

/-- Compatibility of $Z_{23}$ for User 2: $H_3(f_2 \mid Z_{23}, X_2) = 0$. -/
theorem condEntropyBase_example2_demand1_Z23 :
    condEntropyBase 3 example2PMF (example2Demand 1)
      (fun x ↦ (example2Z23 x, example2SideInfo 1 x)) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := fun zs : ZMod 3 × ZMod 3 ↦ zs.1 - 2 * zs.2) 3 _
    fun x _ ↦ example2Demand_1_eq_Z23_sub x

/-- Compatibility of $Z_{23}$ for User 3: $H_3(f_3 \mid Z_{23}, X_3) = 0$. -/
theorem condEntropyBase_example2_demand2_Z23 :
    condEntropyBase 3 example2PMF (example2Demand 2)
      (fun x ↦ (example2Z23 x, example2SideInfo 2 x)) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := fun zs : ZMod 3 × ZMod 3 ↦ zs.1 - zs.2) 3 _
    fun x _ ↦ example2Demand_2_eq_Z23_sub x

/-- Base-$3$ entropy of the compatible function $Z_{12}$: $H_3(Z_{12}) = 1$. -/
theorem entropyBase_example2Z12 : entropyBase 3 example2PMF example2Z12 = 1 := by
  rw [example2PMF_def, entropyBase_uniformFintype_of_const_fiber 3 example2Z12 9 (by decide),
    card_example2Vertex]
  push_cast; rw [log_nine_eq, log_twenty_seven_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Base-$3$ entropy of the compatible function $Z_{13}$: $H_3(Z_{13}) = 1$. -/
theorem entropyBase_example2Z13 : entropyBase 3 example2PMF example2Z13 = 1 := by
  rw [example2PMF_def, entropyBase_uniformFintype_of_const_fiber 3 example2Z13 9 (by decide),
    card_example2Vertex]
  push_cast; rw [log_nine_eq, log_twenty_seven_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Base-$3$ entropy of the compatible function $Z_{23}$: $H_3(Z_{23}) = 1$. -/
theorem entropyBase_example2Z23 : entropyBase 3 example2PMF example2Z23 = 1 := by
  rw [example2PMF_def, entropyBase_uniformFintype_of_const_fiber 3 example2Z23 9 (by decide),
    card_example2Vertex]
  push_cast; rw [log_nine_eq, log_twenty_seven_eq]
  have := log_three_ne_zero; field_simp; ring

/-- **2-slot split broadcast message**:
On two independent realizations $(X^1, X^2) \in \mathbb{F}_3^3 \times \mathbb{F}_3^3$, the master
broadcasts $(Z_{12}^1, Z_{23}^2, Z_{13}^1 \oplus_3 Z_{13}^2)$. -/
def example2SplitMsg (x : Example2Vertex × Example2Vertex) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (example2Z12 x.1, example2Z23 x.2, example2Z13 x.1 + example2Z13 x.2)

/-- Explicit linear decoder for user $i \in [3]$ recovering both slot demands
$(f_i(X^1), f_i(X^2))$ from the split broadcast message
$m = (Z_{12}^1, Z_{23}^2, Z_{13}^1 + Z_{13}^2)$ and two-slot side information
$(s_1, s_2) = (X_i^1, X_i^2)$. -/
def example2SplitDecode (i : Fin 3)
    (ms : (ZMod 3 × ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) : ZMod 3 × ZMod 3 :=
  let z12_1 := ms.1.1
  let z23_2 := ms.1.2.1
  let z13_sum := ms.1.2.2
  let s1 := ms.2.1
  let s2 := ms.2.2
  match i with
  | 0 => (z12_1 - s1, 2 * (z13_sum - (s1 + 2 * (z12_1 - s1)) - s2))
  | 1 => (z12_1 - s1, z23_2 - 2 * s2)
  | 2 => (z13_sum - (z23_2 - s2 + 2 * s2) - 2 * s1, z23_2 - s2)

/-- Every user $i \in [3]$ exactly reconstructs both slot demands $(f_i(X^1), f_i(X^2))$ from
`example2SplitMsg` and $(X_i^1, X_i^2)$ via `example2SplitDecode i`. -/
theorem example2SplitDecode_correct (i : Fin 3) (x : Example2Vertex × Example2Vertex) :
    example2SplitDecode i
        (example2SplitMsg x, (example2SideInfo i x.1, example2SideInfo i x.2)) =
      (example2Demand i x.1, example2Demand i x.2) := by
  fin_cases i <;>
    dsimp [example2SplitDecode, example2SplitMsg, example2Z12, example2Z13, example2Z23,
      example2SideInfo, example2Demand] <;>
    rw [show (2 : ZMod 3) = -1 from rfl] <;>
    ext <;> ring

/-- All three users achieve zero conditional entropy $H_3(f_i^1, f_i^2 \mid M_{\mathrm{split}},
X_i^1, X_i^2) = 0$ under the two-slot split broadcast scheme. -/
theorem condEntropyBase_example2Split_eq_zero (i : Fin 3) :
    condEntropyBase 3 (PMF.uniformFintype (Example2Vertex × Example2Vertex))
      (fun x ↦ (example2Demand i x.1, example2Demand i x.2))
      (fun x ↦ (example2SplitMsg x, (example2SideInfo i x.1, example2SideInfo i x.2))) = 0 :=
  condEntropyBase_eq_zero_of_eq_on_support (g := example2SplitDecode i) 3 _
    fun x _ ↦ (example2SplitDecode_correct i x).symm

/-- Explicit equivalence witnessing that `example2SplitMsg` is a balanced $27$-to-$1$ linear
projection on `Example2Vertex × Example2Vertex`. -/
def example2SplitEquiv :
    (Example2Vertex × Example2Vertex) ≃
      (ZMod 3 × ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3 × ZMod 3) where
  toFun x := (example2SplitMsg x, (x.1 0, x.1 1, x.2 1))
  invFun p :=
    let x1 : Example2Vertex := ![p.2.1, p.2.2.1, p.1.1 - p.2.1 - p.2.2.1]
    let x2_2 := p.1.2.2 - example2Z13 x1 - p.1.2.1
    (x1, ![p.1.2.1 - 2 * p.2.2.2 - x2_2, p.2.2.2, x2_2])
  left_inv x := by
    rcases x with ⟨x1, x2⟩
    ext i
    · fin_cases i <;> dsimp [example2SplitMsg, example2Z12, example2Z13, example2Z23]
      ring
    · fin_cases i <;> dsimp [example2SplitMsg, example2Z12, example2Z13, example2Z23] <;> ring
  right_inv p := by
    rcases p with ⟨⟨z12_1, z23_2, z13_sum⟩, ⟨a, b, c⟩⟩
    dsimp [example2SplitMsg, example2Z12, example2Z13, example2Z23]
    ext <;> ring

/-- The two-slot split broadcast message $(Z_{12}^1, Z_{23}^2, Z_{13}^1 \oplus_3 Z_{13}^2)$ has
joint base-$3$ entropy $3$ across two slots ($1.5$ per slot). -/
theorem entropyBase_example2SplitMsg :
    entropyBase 3 (PMF.uniformFintype (Example2Vertex × Example2Vertex)) example2SplitMsg = 3 := by
  have hfib : ∀ x : Example2Vertex × Example2Vertex,
      (Finset.univ.filter fun x' ↦ example2SplitMsg x' = example2SplitMsg x).card = 27 := fun x ↦
    (card_fiber_of_equiv_prod example2SplitMsg example2SplitEquiv (fun _ ↦ rfl) x).trans (by decide)
  rw [entropyBase_uniformFintype_of_const_fiber 3 example2SplitMsg 27 hfib,
    show Fintype.card (Example2Vertex × Example2Vertex) = 729 by
      rw [Fintype.card_prod, card_example2Vertex]]
  push_cast; rw [log_twenty_seven_eq, log_729_eq]
  have := log_three_ne_zero; field_simp; ring

/-- **Equation**: The normalized per-slot broadcast rate of the
compatibility-based split scheme $(Z_{12}^1, Z_{23}^2, Z_{13}^1 \oplus_3 Z_{13}^2)$ equals
$\frac{3}{2}$. -/
theorem half_entropyBase_example2SplitMsg :
    (1 / 2 : ℝ) *
      entropyBase 3 (PMF.uniformFintype (Example2Vertex × Example2Vertex)) example2SplitMsg =
        3 / 2 := by
  rw [entropyBase_example2SplitMsg]; ring

/-- The two-slot split broadcast scheme packaged as a $2$-block encoder on
`Fin 2 → Example2Vertex`. -/
def example2SplitBlockMsg (x : Fin 2 → Example2Vertex) : ZMod 3 × ZMod 3 × ZMod 3 :=
  example2SplitMsg (x 0, x 1)

/-- `example2SplitBlockMsg` satisfies exact $2$-block lossless recovery on `example2Model`. -/
theorem example2SplitBlockMsg_satisfiesBlockRecovery :
    example2Model.SatisfiesBlockRecovery 2 example2SplitBlockMsg := by
  rw [BroadcastModel.satisfiesBlockRecovery_iff, BroadcastModel.satisfiesRecovery_iff]
  intro i
  rw [BroadcastModel.blockModel_base, example2Model_base]
  refine condEntropyBase_eq_zero_of_eq_on_support
    (g := fun (ms : (ZMod 3 × ZMod 3 × ZMod 3) × (Fin 2 → ZMod 3)) (t : Fin 2) ↦
      match t with
      | 0 => (example2SplitDecode i (ms.1, (ms.2 0, ms.2 1))).1
      | 1 => (example2SplitDecode i (ms.1, (ms.2 0, ms.2 1))).2) 3 _ fun x _ ↦ ?_
  ext t
  have hdec := example2SplitDecode_correct i (x 0, x 1)
  fin_cases t
  · simpa [example2SplitBlockMsg, BroadcastModel.blockModel_demand,
      BroadcastModel.blockModel_sideInfo] using (congrArg Prod.fst hdec).symm
  · simpa [example2SplitBlockMsg, BroadcastModel.blockModel_demand,
      BroadcastModel.blockModel_sideInfo] using (congrArg Prod.snd hdec).symm

/-- The $2$-block split message achieves exact normalized rate $H_3(M) / 2 = 3 / 2$. -/
theorem entropyBase_example2SplitBlockMsg_div_two :
    entropyBase 3 (example2Model.blockModel 2).pmf example2SplitBlockMsg / 2 = 3 / 2 := by
  let e : (Fin 2 → Example2Vertex) ≃ Example2Vertex × Example2Vertex :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpmf : (example2Model.blockModel 2).pmf.map e =
      PMF.uniformFintype (Example2Vertex × Example2Vertex) := by
    rw [BroadcastModel.blockModel_pmf, example2Model_pmf, example2PMF_def,
      pmf_pi_uniformFintype, pmf_uniformFintype_map_equiv]
  have hcomp : example2SplitBlockMsg = example2SplitMsg ∘ e := rfl
  rw [hcomp, ← entropyBase_map, hpmf, entropyBase_example2SplitMsg]

/-! #### Vector-based MIS approach (Section III-B) -/

/-- The $9$ affine $3$-element fibers
$I_{c, s} = \{x \in \mathbb{F}_3^3 \mid x_2 = c \land x_1 + x_2 + x_3 = s\}$ for
$c, s \in \mathbb{F}_3$. -/
def example2AffineMIS (c s : ZMod 3) : Finset Example2Vertex :=
  Finset.univ.filter fun x : Example2Vertex ↦ x 1 = c ∧ x 0 + x 1 + x 2 = s

/-- Membership characterization for `example2AffineMIS`. -/
@[simp] theorem mem_example2AffineMIS_iff (c s : ZMod 3) (x : Example2Vertex) :
    x ∈ example2AffineMIS c s ↔ x 1 = c ∧ x 0 + x 1 + x 2 = s := by
  simp [example2AffineMIS]

/-- Every affine fiber `example2AffineMIS c s` has cardinality $3$. -/
theorem card_example2AffineMIS (c s : ZMod 3) : (example2AffineMIS c s).card = 3 := by
  revert c s; decide

/-- Every affine fiber `example2AffineMIS c s` is a maximal independent set of the Example 2
broadcast graph $G_{\cup_{i=1}^3 f_i}$ (`maxIndepSetFinset example2Model.broadcastGraph`). -/
theorem example2AffineMIS_mem_maxIndepSetFinset (c s : ZMod 3) :
    example2AffineMIS c s ∈ maxIndepSetFinset example2Model.broadcastGraph := by
  rw [mem_maxIndepSetFinset_iff_forall]
  refine ⟨fun u hu v hv huv hadj ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨hu1, hus⟩ := (mem_example2AffineMIS_iff c s u).mp hu
    obtain ⟨hv1, hvs⟩ := (mem_example2AffineMIS_iff c s v).mp hv
    obtain ⟨i, hadj_i⟩ := (example2Model.broadcastGraph_adj u v).mp hadj
    obtain ⟨hd, hs, _, _⟩ := (example2Model.userCharGraph_adj i u v).mp hadj_i
    fin_cases i
    · apply huv; ext j; fin_cases j
      · exact hs
      · exact hu1.trans hv1.symm
      · dsimp [example2Model, example2SideInfo] at hs ⊢
        linear_combination hus - hvs - hs - hu1 + hv1
    · apply hd; dsimp [example2Model, example2Demand]
      linear_combination hus - hvs - hu1 + hv1
    · apply huv; ext j; fin_cases j
      · dsimp [example2Model, example2SideInfo] at hs ⊢
        linear_combination hus - hvs - hu1 + hv1 - hs
      · exact hu1.trans hv1.symm
      · exact hs
  · simp only [mem_example2AffineMIS_iff, not_and] at hv
    by_cases hv1 : v 1 = c
    · refine ⟨![s - c, c, 0], (mem_example2AffineMIS_iff c s _).mpr ⟨rfl, by dsimp; ring⟩,
        (example2Model.broadcastGraph_adj _ _).mpr ⟨1, (example2Model.userCharGraph_adj 1 _ _).mpr
          ⟨fun heq ↦ hv hv1 (by
              dsimp [example2Model, example2Demand] at heq
              linear_combination heq + hv1),
            hv1, uniformFintype_apply_ne_zero _, uniformFintype_apply_ne_zero _⟩⟩⟩
    · by_cases hvs : v 0 + v 1 + v 2 = s
      · refine ⟨![s - c - v 2, c, v 2],
          (mem_example2AffineMIS_iff c s _).mpr ⟨rfl, by dsimp; ring⟩,
          (example2Model.broadcastGraph_adj _ _).mpr ⟨2, (example2Model.userCharGraph_adj 2 _ _).mpr
            ⟨fun heq ↦ hv1 (by
                dsimp [example2Model, example2Demand] at heq
                linear_combination heq - hvs),
              rfl, uniformFintype_apply_ne_zero _, uniformFintype_apply_ne_zero _⟩⟩⟩
      · refine ⟨![v 0, c, s - v 0 - c],
          (mem_example2AffineMIS_iff c s _).mpr ⟨rfl, by dsimp; ring⟩,
          (example2Model.broadcastGraph_adj _ _).mpr ⟨0, (example2Model.userCharGraph_adj 0 _ _).mpr
            ⟨fun heq ↦ hvs (by
                dsimp [example2Model, example2Demand] at heq
                linear_combination heq),
              rfl, uniformFintype_apply_ne_zero _, uniformFintype_apply_ne_zero _⟩⟩⟩

/-- The deterministic vector-based MIS encoding $W(x) = I_{x_2, x_1 + x_2 + x_3}$ partitioning
$\mathbb{F}_3^3$ into $9$ maximal independent sets of $G_{\cup_{i=1}^3 f_i}$. -/
def example2MISW (x : Example2Vertex) : Finset Example2Vertex :=
  example2AffineMIS (x 1) (x 0 + x 1 + x 2)

/-- `example2MISW` is a valid deterministic MIS encoding for `example2Model`. -/
theorem example2MISW_isValidMISEncoding :
    example2Model.IsValidMISEncoding example2MISW := by
  rw [BroadcastModel.isValidMISEncoding_iff]
  intro x _
  exact ⟨example2AffineMIS_mem_maxIndepSetFinset (x 1) (x 0 + x 1 + x 2),
    (mem_example2AffineMIS_iff _ _ x).mpr ⟨rfl, rfl⟩⟩

/-- `example2MISW` satisfies the lossless recovery condition Eq. (1) ($H_3(f_i \mid W, X_i) = 0$
for all $i \in [3]$). -/
theorem example2MISW_satisfiesRecovery :
    example2Model.SatisfiesRecovery example2MISW :=
  BroadcastModel.IsValidMISEncoding.satisfiesRecovery example2Model example2MISW_isValidMISEncoding

/-- Non-vacuity witness for `example2Model`: its base satisfies $2 \le 3$, its state space is
nonempty, and it admits a lossless recovery encoding (`example2MISW`). -/
theorem example2Model_nonvacuous :
    2 ≤ example2Model.base ∧ Nonempty Example2Vertex ∧
      example2Model.SatisfiesRecovery example2MISW :=
  ⟨example2Model.two_le_base, ⟨fun _ ↦ 0⟩, example2MISW_satisfiesRecovery⟩

/-- Unconditional base-$3$ entropy of `example2MISW`: $H_3(W) = 2$. -/
theorem entropyBase_example2MISW : entropyBase 3 example2PMF example2MISW = 2 := by
  rw [example2PMF_def, entropyBase_uniformFintype_of_const_fiber 3 example2MISW 3 (by decide),
    card_example2Vertex]
  push_cast; rw [log_twenty_seven_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Conditional base-$3$ entropy of `example2MISW` given User 1's side information $X_1$:
$H_3(W \mid X_1) = 2$. -/
theorem condEntropyBase_example2MISW_user0 :
    condEntropyBase 3 example2PMF example2MISW (example2Model.sideInfo 0) = 2 := by
  rw [example2PMF_def, condEntropyBase_uniformFintype_of_const_fiber 3 example2MISW
    (example2Model.sideInfo 0) 9 1 (by decide) (by decide)]
  push_cast; rw [Real.log_one, log_nine_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Conditional base-$3$ entropy of `example2MISW` given User 2's side information $X_2$:
$H_3(W \mid X_2) = 1$. -/
theorem condEntropyBase_example2MISW_user1 :
    condEntropyBase 3 example2PMF example2MISW (example2Model.sideInfo 1) = 1 := by
  rw [example2PMF_def, condEntropyBase_uniformFintype_of_const_fiber 3 example2MISW
    (example2Model.sideInfo 1) 9 3 (by decide) (by decide)]
  push_cast; rw [log_nine_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Conditional base-$3$ entropy of `example2MISW` given User 3's side information $X_3$:
$H_3(W \mid X_3) = 2$. -/
theorem condEntropyBase_example2MISW_user2 :
    condEntropyBase 3 example2PMF example2MISW (example2Model.sideInfo 2) = 2 := by
  rw [example2PMF_def, condEntropyBase_uniformFintype_of_const_fiber 3 example2MISW
    (example2Model.sideInfo 2) 9 1 (by decide) (by decide)]
  push_cast; rw [Real.log_one, log_nine_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Conditional regime $X_2 = 0$ (probability $9/27 = 1/3$). -/
abbrev Example2Regime1 : Type := {x : Example2Vertex // x 1 = 0}

scoped instance instNonemptyExample2Regime1 : Nonempty Example2Regime1 := ⟨⟨fun _ ↦ 0, rfl⟩⟩

/-- Message $M_1(x) = X_1 \oplus_3 X_3$ encoding the MIS on the regime $X_2 = 0$. -/
def example2M1 (x : Example2Regime1) : ZMod 3 := x.1 0 + x.1 2

/-- On the $X_2 = 0$ regime, $H_3(M_1) = H_3(X_1 \oplus_3 X_3) = 1$. -/
theorem entropyBase_example2M1 :
    entropyBase 3 (PMF.uniformFintype Example2Regime1) example2M1 = 1 := by
  rw [entropyBase_uniformFintype_of_const_fiber 3 example2M1 3 (by decide),
    (by decide : Fintype.card Example2Regime1 = 9)]
  push_cast; rw [log_nine_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Conditional regime $X_2 \in \{1, 2\}$ ($X_2 \ne 0$, probability $18/27 = 2/3$). -/
abbrev Example2Regime2 : Type := {x : Example2Vertex // x 1 ≠ 0}

scoped instance instNonemptyExample2Regime2 : Nonempty Example2Regime2 := ⟨⟨fun _ ↦ 1, by decide⟩⟩

/-- Message $\mathbf{M}_2(x) = (X_1 \oplus_3 X_2 \oplus_3 X_3, X_2)$ encoding the MIS on the
regime $X_2 \ne 0$. -/
def example2M2 (x : Example2Regime2) : ZMod 3 × ZMod 3 :=
  (x.1 0 + x.1 1 + x.1 2, x.1 1)

/-- On the $X_2 \ne 0$ regime, $H_3(\mathbf{M}_2) = \log_3 6 = 1 + \log_3 2$. -/
theorem entropyBase_example2M2 :
    entropyBase 3 (PMF.uniformFintype Example2Regime2) example2M2 = Real.log 6 / Real.log 3 := by
  rw [entropyBase_uniformFintype_of_const_fiber 3 example2M2 3 (by decide),
    (by decide : Fintype.card Example2Regime2 = 18)]
  push_cast; rw [log_eighteen_eq]; ring

/-- **Section III-B weighted rate identity**:
$$\frac{1}{3} H_3(M_1) + \frac{2}{3} H_3(\mathbf{M}_2)
  = 1 + \frac{2}{3}\frac{\log 2}{\log 3}.$$ -/
theorem example2_vectorBased_weighted_rate_eq :
    (1 / 3 : ℝ) * entropyBase 3 (PMF.uniformFintype Example2Regime1) example2M1 +
      (2 / 3 : ℝ) * entropyBase 3 (PMF.uniformFintype Example2Regime2) example2M2 =
      1 + (2 / 3) * (Real.log 2 / Real.log 3) := by
  rw [entropyBase_example2M1, entropyBase_example2M2, log_six_eq]
  have := log_three_ne_zero; field_simp; ring

/-- The weighted conditional regime rate $\frac{1}{3} H_3(M_1) + \frac{2}{3} H_3(\mathbf{M}_2)$
is strictly less than the $3/2$ rate of the compatibility-based split scheme. -/
theorem example2_vectorBased_weighted_rate_lt :
    (1 / 3 : ℝ) * entropyBase 3 (PMF.uniformFintype Example2Regime1) example2M1 +
      (2 / 3 : ℝ) * entropyBase 3 (PMF.uniformFintype Example2Regime2) example2M2 <
    (1 / 2 : ℝ) *
      entropyBase 3 (PMF.uniformFintype (Example2Vertex × Example2Vertex)) example2SplitMsg := by
  rw [example2_vectorBased_weighted_rate_eq, half_entropyBase_example2SplitMsg]
  linarith [log_two_div_log_three_lt_three_quarters]

/-- Binary regime indicator $\mathbf{1}_{X_2 = 0}$ distinguishing `Example2Regime1` ($X_2 = 0$,
probability $1/3$) from `Example2Regime2` ($X_2 \ne 0$, probability $2/3$). -/
def example2Regime (x : Example2Vertex) : Bool := decide (x 1 = 0)

/-- Base-$3$ entropy of the regime indicator $\mathbf{1}_{X_2 = 0}$ omitted from Eq. (8):
$H_3(\mathbf{1}_{X_2 = 0}) = h_3(1/3) = 1 - \frac{2}{3}\log_3 2$. -/
theorem entropyBase_example2Regime :
    entropyBase 3 example2PMF example2Regime = 1 - (2 / 3) * (Real.log 2 / Real.log 3) := by
  rw [example2PMF_def, entropyBase_uniformFintype_eq, card_example2Vertex]
  let f : Example2Vertex → ℝ := fun x ↦
    Real.log ((Finset.univ.filter fun y : Example2Vertex ↦
      example2Regime y = example2Regime x).card : ℝ)
  have hsplit : (∑ x : Example2Vertex, f x) =
      (∑ x ∈ Finset.univ.filter (fun x : Example2Vertex ↦ x 1 = 0), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : Example2Vertex ↦ ¬ x 1 = 0), f x) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Example2Vertex ↦ x 1 = 0) f).symm
  have hfib1 : ∀ x ∈ Finset.univ.filter (fun x : Example2Vertex ↦ x 1 = 0),
      (Finset.univ.filter fun y : Example2Vertex ↦
        example2Regime y = example2Regime x).card = 9 := by decide
  have hfib2 : ∀ x ∈ Finset.univ.filter (fun x : Example2Vertex ↦ ¬ x 1 = 0),
      (Finset.univ.filter fun y : Example2Vertex ↦
        example2Regime y = example2Regime x).card = 18 := by decide
  have hsum1 : (∑ x ∈ Finset.univ.filter (fun x : Example2Vertex ↦ x 1 = 0), f x) =
      9 * Real.log 9 := by
    trans (∑ _ ∈ Finset.univ.filter (fun x : Example2Vertex ↦ x 1 = 0), Real.log 9)
    · exact Finset.sum_congr rfl fun x hx ↦ by dsimp [f]; rw [hfib1 x hx]; norm_num
    · rw [Finset.sum_const,
        (by decide : (Finset.univ.filter fun x : Example2Vertex ↦ x 1 = 0).card = 9),
        nsmul_eq_mul]; norm_num
  have hsum2 : (∑ x ∈ Finset.univ.filter (fun x : Example2Vertex ↦ ¬ x 1 = 0), f x) =
      18 * Real.log 18 := by
    trans (∑ _ ∈ Finset.univ.filter (fun x : Example2Vertex ↦ ¬ x 1 = 0), Real.log 18)
    · exact Finset.sum_congr rfl fun x hx ↦ by dsimp [f]; rw [hfib2 x hx]; norm_num
    · rw [Finset.sum_const,
        (by decide : (Finset.univ.filter fun x : Example2Vertex ↦ ¬ x 1 = 0).card = 18),
        nsmul_eq_mul]; norm_num
  change (Real.log (27 : ℕ) - (∑ x : Example2Vertex, f x) / (27 : ℕ)) / Real.log (3 : ℕ) = _
  rw [hsplit, hsum1, hsum2]
  push_cast; rw [log_twenty_seven_eq, log_nine_eq, log_eighteen_eq, log_six_eq]
  have := log_three_ne_zero; field_simp; ring

/-- Exact entropy decomposition explaining the omitted term in Eq. (8):
$H_3(W) = H_3(\mathbf{1}_{X_2 = 0}) + \frac{1}{3} H_3(M_1) + \frac{2}{3} H_3(\mathbf{M}_2) = 2$. -/
theorem entropyBase_example2MISW_eq_regime_add_weighted :
    entropyBase 3 example2PMF example2MISW =
      entropyBase 3 example2PMF example2Regime +
        ((1 / 3 : ℝ) * entropyBase 3 (PMF.uniformFintype Example2Regime1) example2M1 +
          (2 / 3 : ℝ) * entropyBase 3 (PMF.uniformFintype Example2Regime2) example2M2) := by
  rw [entropyBase_example2MISW, entropyBase_example2Regime, example2_vectorBased_weighted_rate_eq]
  ring

end Example2Model

/-! ### 3. Case-2 Refuted Claim 1: Universal $n$-Block Converse $H_3(M) / n \ge 3 / 2$ -/

section BlockConverse

private lemma entropyBase_example2_coord (i : Fin 3) :
    entropyBase 3 example2PMF (fun x : Example2Vertex ↦ x i) = 1 := by
  have hfib : ∀ x : Example2Vertex,
      (Finset.univ.filter fun y : Example2Vertex ↦ y i = x i).card = 9 := by revert i; decide
  rw [example2PMF_def, entropyBase_uniformFintype_of_const_fiber 3 _ 9 hfib, card_example2Vertex]
  push_cast; rw [log_nine_eq, log_twenty_seven_eq]
  have := log_three_ne_zero; field_simp; ring

private lemma entropyBase_example2_block_id (n : ℕ) :
    entropyBase 3 (example2Model.blockModel n).pmf id = 3 * (n : ℝ) := by
  have hid1 : entropyBase 3 example2PMF id = 3 := by
    rw [example2PMF_def, entropyBase_uniformFintype_id, card_example2Vertex]
    push_cast; rw [log_twenty_seven_eq]
    have := log_three_ne_zero; field_simp
  rw [BroadcastModel.blockModel_pmf, example2Model_pmf,
    show (id : (Fin n → Example2Vertex) → _) = fun x t ↦ id (x t) from rfl,
    entropyBase_pi_const_map, hid1]
  ring

/-- Shared pairwise submodularity step: if `z : Example2Vertex → ZMod 3` is determined both by
`(f_i, X_i)` and by `(f_j, X_j)`, and `(X_i, X_j, z)` recovers `X`, then
$H_3(M, Z^n) + n \le 2 H_3(M)$ for every $n$-block lossless message `M`. -/
private lemma example2_block_pair_bound {μ : Type*} [Fintype μ] {n : ℕ}
    {M : (Fin n → Example2Vertex) → μ}
    (hM : example2Model.SatisfiesBlockRecovery n M)
    (i j : Fin 3) (z : Example2Vertex → ZMod 3)
    (hi : ∃ g : ZMod 3 × ZMod 3 → ZMod 3,
      ∀ w : Example2Vertex, z w = g (example2Demand i w, w i))
    (hj : ∃ g : ZMod 3 × ZMod 3 → ZMod 3,
      ∀ w : Example2Vertex, z w = g (example2Demand j w, w j))
    (hrec : ∃ dec : ZMod 3 × ZMod 3 × ZMod 3 → Example2Vertex,
      ∀ w : Example2Vertex, dec (w i, w j, z w) = w) :
    entropyBase 3 (example2Model.blockModel n).pmf
        (fun x : Fin n → Example2Vertex ↦ (M x, fun t ↦ z (x t))) + (n : ℝ) ≤
      2 * entropyBase 3 (example2Model.blockModel n).pmf M := by
  set Pn := (example2Model.blockModel n).pmf
  set Xi : (Fin n → Example2Vertex) → (Fin n → ZMod 3) := fun x t ↦ x t i
  set Xj : (Fin n → Example2Vertex) → (Fin n → ZMod 3) := fun x t ↦ x t j
  set Zn : (Fin n → Example2Vertex) → (Fin n → ZMod 3) := fun x t ↦ z (x t)
  have hDet : ∀ (k : Fin 3),
      (∃ g : ZMod 3 × ZMod 3 → ZMod 3,
        ∀ w : Example2Vertex, z w = g (example2Demand k w, w k)) →
      entropyBase 3 Pn (fun x ↦ (fun t ↦ x t k, (M x, Zn x))) =
        entropyBase 3 Pn (fun x ↦ (M x, fun t ↦ x t k)) := fun k ⟨g, hg⟩ ↦ by
    have hrec_k := (BroadcastModel.satisfiesRecovery_iff _ M).mp
      ((BroadcastModel.satisfiesBlockRecovery_iff _ n M).mp hM) k
    rw [BroadcastModel.blockModel_base, example2Model_base] at hrec_k
    have hZ_zero : condEntropyBase 3 Pn Zn (fun x ↦ (M x, fun t ↦ x t k)) = 0 := by
      rw [condEntropyBase_eq_zero_iff_support (by decide : 2 ≤ 3)] at hrec_k ⊢
      intro x₁ x₂ hx₁ hx₂ heq
      have hheq : (M x₁, (example2Model.blockModel n).sideInfo k x₁) =
          (M x₂, (example2Model.blockModel n).sideInfo k x₂) := by
        refine Prod.ext (Prod.mk.injEq .. ▸ heq).1 ?_
        ext t
        simpa [BroadcastModel.blockModel_sideInfo] using congrFun (Prod.mk.injEq .. ▸ heq).2 t
      have hdem := hrec_k x₁ x₂ hx₁ hx₂ hheq
      have hside := (Prod.mk.injEq .. ▸ heq).2
      ext t
      have hdem_t : example2Demand k (x₁ t) = example2Demand k (x₂ t) := by
        simpa [BroadcastModel.blockModel_demand] using congrFun hdem t
      dsimp [Zn]
      rw [hg (x₁ t), hg (x₂ t), hdem_t, congrFun hside t]
    have hprod := entropyBase_prod_eq_right_of_condEntropyBase_eq_zero hZ_zero
    let e : (Fin n → ZMod 3) × (μ × (Fin n → ZMod 3)) ≃
        (Fin n → ZMod 3) × (μ × (Fin n → ZMod 3)) :=
      { toFun := fun a ↦ (a.2.2, (a.2.1, a.1))
        invFun := fun a ↦ (a.2.2, (a.2.1, a.1))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact (entropyBase_comp_equiv 3 Pn (fun x ↦ (fun t ↦ x t k, (M x, Zn x))) e).symm.trans hprod
  have hDet_i := hDet i hi
  have hDet_j := hDet j hj
  have hsub := entropyBase_submodular 3 Pn Xi Xj (fun x ↦ (M x, Zn x))
  have hPn : Pn = PMF.pi fun _ : Fin n ↦ example2PMF :=
    BroadcastModel.blockModel_pmf example2Model n
  have hHi : entropyBase 3 Pn Xi = (n : ℝ) := by
    rw [hPn]
    exact (entropyBase_pi_const_map 3 n example2PMF (fun v ↦ v i)).trans
      (by rw [entropyBase_example2_coord i, mul_one])
  have hHj : entropyBase 3 Pn Xj = (n : ℝ) := by
    rw [hPn]
    exact (entropyBase_pi_const_map 3 n example2PMF (fun v ↦ v j)).trans
      (by rw [entropyBase_example2_coord j, mul_one])
  have hHid : entropyBase 3 Pn id = 3 * (n : ℝ) := entropyBase_example2_block_id n
  obtain ⟨dec, hdec⟩ := hrec
  have hle_joint :
      entropyBase 3 Pn id ≤ entropyBase 3 Pn (fun x ↦ ((Xi x, Xj x), (M x, Zn x))) := by
    let g : ((Fin n → ZMod 3) × (Fin n → ZMod 3)) × (μ × (Fin n → ZMod 3)) →
        (Fin n → Example2Vertex) := fun p t ↦ dec (p.1.1 t, p.1.2 t, p.2.2 t)
    have hcomp : id = g ∘ fun x ↦ ((Xi x, Xj x), (M x, Zn x)) := by
      funext x; ext t k; exact (congrFun (hdec (x t)) k).symm
    rw [hcomp]
    exact entropyBase_comp_le 3 Pn _ g
  have hadd_i := entropyBase_prod_le_add 3 Pn M Xi
  have hadd_j := entropyBase_prod_le_add 3 Pn M Xj
  linarith

/-- **Universal $n$-block converse for Example 2 (refuting Section III-B, Eq. 8)**:
Every $n$-block lossless broadcast message ($n \ge 1$) on `example2Model` has normalized
base-$3$ entropy at least $3 / 2$. -/
theorem example2_block_converse_three_halves {μ : Type*} [Fintype μ]
    {n : ℕ} (hn : 1 ≤ n) {M : (Fin n → Example2Vertex) → μ}
    (hM : example2Model.SatisfiesBlockRecovery n M) :
    (3 / 2 : ℝ) ≤ entropyBase 3 (example2Model.blockModel n).pmf M / (n : ℝ) := by
  set Pn := (example2Model.blockModel n).pmf
  set Z12 : (Fin n → Example2Vertex) → (Fin n → ZMod 3) := fun x t ↦ example2Z12 (x t)
  set Z13 : (Fin n → Example2Vertex) → (Fin n → ZMod 3) := fun x t ↦ example2Z13 (x t)
  set Z23 : (Fin n → Example2Vertex) → (Fin n → ZMod 3) := fun x t ↦ example2Z23 (x t)
  have h12 : entropyBase 3 Pn (fun x ↦ (M x, Z12 x)) + (n : ℝ) ≤ 2 * entropyBase 3 Pn M :=
    example2_block_pair_bound hM 0 1 example2Z12
      ⟨fun p ↦ p.1 + p.2, fun w ↦ by dsimp [example2Z12, example2Demand]; ring⟩
      ⟨fun p ↦ p.1 + p.2, fun w ↦ by dsimp [example2Z12, example2Demand]; ring⟩
      ⟨fun p ↦ ![p.1, p.2.1, p.2.2 - p.1 - p.2.1], fun w ↦ by
        ext k
        fin_cases k
        · rfl
        · rfl
        · dsimp [example2Z12]; ring⟩
  have h13 : entropyBase 3 Pn (fun x ↦ (M x, Z13 x)) + (n : ℝ) ≤ 2 * entropyBase 3 Pn M :=
    example2_block_pair_bound hM 0 2 example2Z13
      ⟨fun p ↦ p.2 + 2 * p.1, fun w ↦ by dsimp [example2Z13, example2Demand]; ring⟩
      ⟨fun p ↦ p.1 + 2 * p.2, fun w ↦ by dsimp [example2Z13, example2Demand]⟩
      ⟨fun p ↦ ![p.1, 2 * (p.2.2 - p.1 - 2 * p.2.1), p.2.1], fun w ↦ by
        ext k
        fin_cases k
        · rfl
        · dsimp [example2Z13]; rw [show (2 : ZMod 3) = -1 from rfl]; ring
        · rfl⟩
  have h23 : entropyBase 3 Pn (fun x ↦ (M x, Z23 x)) + (n : ℝ) ≤ 2 * entropyBase 3 Pn M :=
    example2_block_pair_bound hM 1 2 example2Z23
      ⟨fun p ↦ p.1 + 2 * p.2, fun w ↦ by dsimp [example2Z23, example2Demand]; ring⟩
      ⟨fun p ↦ p.1 + p.2, fun w ↦ by dsimp [example2Z23, example2Demand]⟩
      ⟨fun p ↦ ![p.2.2 - 2 * p.1 - p.2.1, p.1, p.2.1], fun w ↦ by
        ext k
        fin_cases k
        · dsimp [example2Z23]; ring
        · rfl
        · rfl⟩
  have hsub1 := entropyBase_submodular 3 Pn Z12 Z13 M
  have hsub2 := entropyBase_submodular 3 Pn (fun x ↦ (Z12 x, Z13 x)) Z23 M
  have hc12 := entropyBase_prod_comm 3 Pn Z12 M
  have hc13 := entropyBase_prod_comm 3 Pn Z13 M
  have hc23 := entropyBase_prod_comm 3 Pn Z23 M
  have hHid : entropyBase 3 Pn id = 3 * (n : ℝ) := entropyBase_example2_block_id n
  have hinv : entropyBase 3 Pn id ≤
      entropyBase 3 Pn (fun x ↦ (((Z12 x, Z13 x), Z23 x), M x)) := by
    let dec : (((Fin n → ZMod 3) × (Fin n → ZMod 3)) × (Fin n → ZMod 3)) × μ →
        (Fin n → Example2Vertex) :=
      fun p t ↦ ![2 * p.1.1.1 t - p.1.1.2 t, p.1.2 t - p.1.1.1 t, p.1.1.2 t - p.1.2 t]
    have hcomp : id = dec ∘ fun x ↦ (((Z12 x, Z13 x), Z23 x), M x) := by
      funext x; ext t k
      fin_cases k <;> dsimp [dec, Z12, Z13, Z23, example2Z12, example2Z13, example2Z23] <;> ring
    rw [hcomp]
    exact entropyBase_comp_le 3 Pn _ dec
  rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))]
  linarith

/-- **Refutation of the Section III-B vector-based rate claim (`\label{ex-linear-comp-jafar}`,
Eq. 8)**: No $n$-block lossless broadcast scheme ($n \ge 1$) on `example2Model` achieves
normalized rate $\le 1 + \frac{2}{3}\log_3 2$. -/
theorem example2_refutes_vectorBased_rate_claim.{u} :
    ¬ ∃ (n : ℕ) (_ : 1 ≤ n) (μ : Type u) (_ : Fintype μ) (M : (Fin n → Example2Vertex) → μ),
      example2Model.SatisfiesBlockRecovery n M ∧
        entropyBase 3 (example2Model.blockModel n).pmf M / (n : ℝ) ≤
          1 + (2 / 3 : ℝ) * (Real.log 2 / Real.log 3) := by
  rintro ⟨n, hn, μ, _, M, hM, hrate⟩
  linarith [example2_block_converse_three_halves hn hM, log_two_div_log_three_lt_three_quarters]

end BlockConverse

/-! ### 4. Case-2 Refuted Claim 2: Single-Letter $R_{\mathrm{con}} > 3/2$ Exceeds 2-Slot Split -/

section ConverseRefutation

/-- Coordinate-preserving direction vectors in $\mathbb{F}_3^3$:
`example2Dir i` fixes coordinate `i` and lies in the kernel of user `i`'s linear demand. -/
private def example2Dir : Fin 3 → Example2Vertex
  | 0 => ![0, 1, 2]
  | 1 => ![1, 0, 2]
  | 2 => ![1, 1, 0]

private lemma example2_mem_indep_same_coord_eq_add_smul {A : Finset Example2Vertex}
    (hA : example2Model.broadcastGraph.IsIndepSet (A : Set Example2Vertex))
    {x y : Example2Vertex} (hx : x ∈ A) (hy : y ∈ A) (i : Fin 3) (hxy : y i = x i) :
    ∃ t : ZMod 3, y = x + t • example2Dir i := by
  have hdem : example2Demand i y = example2Demand i x :=
    example2Model.demand_eq_of_isIndepSet_broadcastGraph hA i hy hx
      (uniformFintype_apply_ne_zero y) (uniformFintype_apply_ne_zero x) hxy
  fin_cases i
  · refine ⟨y 1 - x 1, ?_⟩; ext k; fin_cases k
    · simpa [example2Dir] using hxy
    · dsimp [example2Dir]; ring
    · dsimp [example2Dir, example2Demand] at hdem ⊢
      rw [show (2 : ZMod 3) = -1 from rfl]; linear_combination hdem
  · refine ⟨y 0 - x 0, ?_⟩; ext k; fin_cases k
    · dsimp [example2Dir]; ring
    · simpa [example2Dir] using hxy
    · dsimp [example2Dir, example2Demand] at hdem ⊢
      rw [show (2 : ZMod 3) = -1 from rfl]; linear_combination hdem
  · refine ⟨y 0 - x 0, ?_⟩; ext k; fin_cases k
    · dsimp [example2Dir]; ring
    · dsimp [example2Dir, example2Demand] at hdem ⊢
      rw [show (2 : ZMod 3) = -1 from rfl] at hdem; linear_combination -hdem
    · simpa [example2Dir] using hxy

private lemma example2_adj_dir_pair (x : Example2Vertex) {i j : Fin 3} (hij : i < j)
    {t : ZMod 3} (ht : t ≠ 0) :
    example2Model.broadcastGraph.Adj (x + t • example2Dir i) (x + t • example2Dir j) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · refine (example2Model.broadcastGraph_adj _ _).mpr
      ⟨2, (example2Model.userCharGraph_adj 2 _ _).mpr
        ⟨fun heq ↦ ht (by
            dsimp [example2Model, example2Demand, example2Dir] at heq
            linear_combination heq),
          by simp [example2Model, example2SideInfo, example2Dir],
          uniformFintype_apply_ne_zero _, uniformFintype_apply_ne_zero _⟩⟩
  · refine (example2Model.broadcastGraph_adj _ _).mpr
      ⟨1, (example2Model.userCharGraph_adj 1 _ _).mpr
        ⟨fun heq ↦ ht (by
            dsimp [example2Model, example2Demand, example2Dir] at heq
            linear_combination heq),
          by simp [example2Model, example2SideInfo, example2Dir],
          uniformFintype_apply_ne_zero _, uniformFintype_apply_ne_zero _⟩⟩
  · refine (example2Model.broadcastGraph_adj _ _).mpr
      ⟨0, (example2Model.userCharGraph_adj 0 _ _).mpr
        ⟨fun heq ↦ ht (by
            dsimp [example2Model, example2Demand, example2Dir] at heq
            linear_combination heq),
          by simp [example2Model, example2SideInfo, example2Dir],
          uniformFintype_apply_ne_zero _, uniformFintype_apply_ne_zero _⟩⟩

private lemma example2_not_both_dir_mem_indep {A : Finset Example2Vertex}
    (hA : example2Model.broadcastGraph.IsIndepSet (A : Set Example2Vertex))
    {x : Example2Vertex} {i j : Fin 3} (hij : i ≠ j) {t : ZMod 3} (ht : t ≠ 0)
    (hi : x + t • example2Dir i ∈ A) (hj : x + t • example2Dir j ∈ A) : False := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := example2_adj_dir_pair x hlt ht
    exact hA hi hj (example2Model.broadcastGraph.ne_of_adj h) h
  · have h := example2_adj_dir_pair x hgt ht
    exact hA hj hi (example2Model.broadcastGraph.ne_of_adj h) h

/-- **Combinatorial fiber-product bound on `example2Model.broadcastGraph`**:
For every independent set $A$ of `example2Model.broadcastGraph` and every vertex $x \in A$, the
product of the three coordinate-slice cardinalities through $x$ is at most $4$. -/
theorem example2_indepSet_slice_prod_le_four {A : Finset Example2Vertex}
    (hA : example2Model.broadcastGraph.IsIndepSet (A : Set Example2Vertex))
    {x : Example2Vertex} (hx : x ∈ A) :
    (A.filter fun y ↦ y 0 = x 0).card *
      (A.filter fun y ↦ y 1 = x 1).card *
      (A.filter fun y ↦ y 2 = x 2).card ≤ 4 := by
  let T : Fin 3 → Finset (ZMod 3) := fun i ↦
    Finset.univ.filter fun t : ZMod 3 ↦ x + t • example2Dir i ∈ A
  have hcard : ∀ i : Fin 3, (A.filter fun y ↦ y i = x i).card = (T i).card := fun i ↦ by
    symm
    refine Finset.card_bij (fun t _ ↦ x + t • example2Dir i) ?_ ?_ ?_
    · intro t ht
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, ?_⟩
      fin_cases i <;> simp [example2Dir]
    · intro t₁ _ t₂ _ heq
      fin_cases i
      · have h1 := congrFun heq 1; dsimp [example2Dir] at h1; linear_combination h1
      · have h0 := congrFun heq 0; dsimp [example2Dir] at h0; linear_combination h0
      · have h0 := congrFun heq 0; dsimp [example2Dir] at h0; linear_combination h0
    · intro y hy
      obtain ⟨hyA, hyi⟩ := Finset.mem_filter.mp hy
      obtain ⟨t, rfl⟩ := example2_mem_indep_same_coord_eq_add_smul hA hx hyA i hyi
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hyA⟩, rfl⟩
  let E : Fin 3 → Finset (ZMod 3) := fun i ↦ (T i).erase 0
  have h0_mem : ∀ i : Fin 3, (0 : ZMod 3) ∈ T i := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hx⟩
  have hTE : ∀ i : Fin 3, (T i).card = (E i).card + 1 := fun i ↦
    (Finset.card_erase_add_one (h0_mem i)).symm
  have hdisj : ∀ (i j : Fin 3), i ≠ j → Disjoint (E i) (E j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]
    intro t hti htj
    exact example2_not_both_dir_mem_indep hA hij (Finset.mem_erase.mp hti).1
      (Finset.mem_filter.mp (Finset.mem_erase.mp hti).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp htj).2).2
  have hsub : E 0 ∪ E 1 ∪ E 2 ⊆ (Finset.univ.erase (0 : ZMod 3)) := by
    intro t ht
    simp only [Finset.mem_union] at ht
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩
    rcases ht with (h0 | h1) | h2
    · exact (Finset.mem_erase.mp h0).1
    · exact (Finset.mem_erase.mp h1).1
    · exact (Finset.mem_erase.mp h2).1
  have hsum_le : (E 0).card + (E 1).card + (E 2).card ≤ 2 := by
    have hcard_u : (E 0 ∪ E 1 ∪ E 2).card = (E 0).card + (E 1).card + (E 2).card := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hdisj 0 1 (by decide))]
      exact Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩
    have hle := Finset.card_le_card hsub
    have h2 : (Finset.univ.erase (0 : ZMod 3)).card = 2 := by decide
    omega
  rw [hcard 0, hcard 1, hcard 2, hTE 0, hTE 1, hTE 2]
  set a := (E 0).card; set b := (E 1).card; set c := (E 2).card
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

private lemma condEntropyBase_example2_id_sideInfo (i : Fin 3) :
    condEntropyBase 3 example2PMF id (example2Model.sideInfo i) = 2 := by
  have hS : ∀ x : Example2Vertex,
      (Finset.univ.filter fun y : Example2Vertex ↦
        example2Model.sideInfo i y = example2Model.sideInfo i x).card = 9 := by revert i; decide
  have hId : ∀ x : Example2Vertex,
      (Finset.univ.filter fun y : Example2Vertex ↦
        y = x ∧ example2Model.sideInfo i y = example2Model.sideInfo i x).card = 1 := by
    revert i; decide
  rw [example2PMF_def,
    condEntropyBase_uniformFintype_of_const_fiber 3 id (example2Model.sideInfo i) 9 1 hS hId]
  push_cast; rw [Real.log_one, log_nine_eq]
  have := log_three_ne_zero; field_simp; ring

private lemma condEntropyBase_example2_joint_le_sum_slice
    {U : Type*} [Fintype U] (P_XU : PMF (Example2Vertex × U)) (i : Fin 3) :
    let A : U → Finset Example2Vertex := fun u ↦ Finset.univ.filter fun x ↦ P_XU (x, u) ≠ 0
    condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo i xu.1)) ≤
      ∑ xu : Example2Vertex × U,
        (P_XU xu).toReal *
          (Real.log (((A xu.2).filter fun y ↦ y i = xu.1 i).card : ℝ) / Real.log 3) := by
  classical
  intro A
  set V : Example2Vertex × U → U × ZMod 3 := fun xu ↦ (xu.2, example2Model.sideInfo i xu.1)
  set ρ := P_XU.map fun xu ↦ (xu.1, V xu)
  have hmapV : ρ.map Prod.snd = P_XU.map V := PMF.map_comp _ P_XU Prod.snd
  rw [condEntropyBase_eq_sum_fiberCond]
  change (∑ uc : U × ZMod 3,
      if h : ρ.map Prod.snd uc ≠ 0 then
        (ρ.map Prod.snd uc).toReal * pmfEntropyBase 3 (ρ.fiberCond Prod.snd uc h)
      else 0) ≤ _
  have hbound : ∀ uc : U × ZMod 3,
      (if h : ρ.map Prod.snd uc ≠ 0 then
        (ρ.map Prod.snd uc).toReal * pmfEntropyBase 3 (ρ.fiberCond Prod.snd uc h)
      else 0) ≤
      (P_XU.map V uc).toReal *
        (Real.log (((A uc.1).filter fun y ↦ y i = uc.2).card : ℝ) / Real.log 3) := fun uc ↦ by
    split_ifs with h
    · rw [hmapV]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def]
      refine div_le_div_of_nonneg_right ?_ log_three_pos.le
      let S : Finset (Example2Vertex × (U × ZMod 3)) :=
        ((A uc.1).filter fun y ↦ y i = uc.2).image fun x ↦ (x, uc)
      have hcardS : S.card = ((A uc.1).filter fun y ↦ y i = uc.2).card :=
        Finset.card_image_of_injective _ fun _ _ heq ↦ (Prod.mk.injEq .. ▸ heq).1
      have hsupp : ∀ z : Example2Vertex × (U × ZMod 3),
          ρ.fiberCond Prod.snd uc h z ≠ 0 → z ∈ S := fun ⟨x, uc'⟩ hz ↦ by
        rw [PMF.fiberCond_apply] at hz
        have huc' : uc' = uc := by
          by_contra hne
          exact hz (by simp [Set.indicator_of_notMem (by simpa using hne :
            (x, uc') ∉ Prod.snd ⁻¹' {uc})])
        subst huc'
        have hρx : ρ (x, uc') ≠ 0 := fun h0 ↦ hz (by simp [h0])
        rw [PMF.map_apply] at hρx
        have hex : ∃ xu : Example2Vertex × U, (x, uc') = (xu.1, V xu) ∧ P_XU xu ≠ 0 := by
          by_contra! hall
          refine hρx (tsum_eq_zero_iff.mpr fun xu ↦ ?_)
          split_ifs with heq
          · exact hall xu heq
          · rfl
        obtain ⟨⟨x', u'⟩, heq, hpne⟩ := hex
        obtain ⟨rfl, hVeq⟩ := Prod.mk.injEq .. ▸ heq
        obtain ⟨rfl, hceq⟩ := Prod.mk.injEq .. ▸ hVeq
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne⟩, hceq.symm⟩, rfl⟩
      have hSne : S.Nonempty := by
        obtain ⟨z, hz⟩ := (ρ.fiberCond Prod.snd uc h).support_nonempty
        exact ⟨z, hsupp z hz⟩
      rw [← hcardS]
      exact pmfShannonEntropyReal_le_log_card_support _ hsupp hSne
    · have h0 : P_XU.map V uc = 0 := by rw [← hmapV]; exact not_not.mp h
      simp [h0]
  refine (Finset.sum_le_sum fun uc _ ↦ hbound uc).trans_eq ?_
  have hmap_toReal : ∀ uc : U × ZMod 3,
      (P_XU.map V uc).toReal =
        ∑ xu ∈ Finset.univ.filter (fun xu : Example2Vertex × U ↦ V xu = uc),
          (P_XU xu).toReal := fun uc ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun xu _ ↦ by
      split_ifs
      · exact P_XU.apply_ne_top xu
      · exact ENNReal.zero_ne_top)]
    have hcongr_ite : (∑ a : Example2Vertex × U,
        (@ite ℝ≥0∞ (uc = V a) (Classical.propDecidable _) (P_XU a) 0).toReal) =
        ∑ a : Example2Vertex × U, if V a = uc then (P_XU a).toReal else 0 :=
      Finset.sum_congr rfl fun xu _ ↦ by
        by_cases hV : V xu = uc
        · simp [hV]
        · simp [hV, Ne.symm hV]
    rw [hcongr_ite, ← Finset.sum_filter]
  simp_rw [hmap_toReal, Finset.sum_mul]
  have hcongr : ∀ uc : U × ZMod 3,
      (∑ xu ∈ Finset.univ.filter (fun xu : Example2Vertex × U ↦ V xu = uc),
        (P_XU xu).toReal *
          (Real.log (((A uc.1).filter fun y ↦ y i = uc.2).card : ℝ) / Real.log 3)) =
      ∑ xu ∈ Finset.univ.filter (fun xu : Example2Vertex × U ↦ V xu = uc),
        (P_XU xu).toReal *
          (Real.log (((A xu.2).filter fun y ↦ y i = xu.1 i).card : ℝ) / Real.log 3) := fun uc ↦
    Finset.sum_congr rfl fun xu hxu ↦ by
      rw [← (Finset.mem_filter.mp hxu).2]; rfl
  simp_rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- **Universal single-letter lower bound on `example2Model`**:
For EVERY finite auxiliary alphabet `U` and joint recovery distribution
`P_XU : PMF (Example2Vertex × U)`,
$$2 - \frac{2}{3}\log_3 2 \le \max_{i \in [3]} I_3(X; U \mid X_i).$$ -/
theorem example2_le_max_condMutualInfoBase_of_satisfiesJointRecovery
    {U : Type*} [Fintype U] {P_XU : PMF (Example2Vertex × U)}
    (hP : example2Model.SatisfiesJointRecovery P_XU) :
    2 - (2 / 3 : ℝ) * (Real.log 2 / Real.log 3) ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
        condMutualInfoBase 3 P_XU Prod.fst Prod.snd (fun xu ↦ example2Model.sideInfo i xu.1) := by
  classical
  let A : U → Finset Example2Vertex := fun u ↦ Finset.univ.filter fun x ↦ P_XU (x, u) ≠ 0
  have hInd : ∀ u : U, example2Model.broadcastGraph.IsIndepSet (A u : Set Example2Vertex) :=
    fun u ↦ by
      have hcoe : (A u : Set Example2Vertex) = {x | P_XU (x, u) ≠ 0} := by ext x; simp [A]
      rw [hcoe]
      exact example2Model.isIndepSet_fiber_of_satisfiesJointRecovery hP u
  have hmarg : P_XU.map Prod.fst = example2PMF :=
    ((example2Model.satisfiesJointRecovery_iff P_XU).mp hP).1
  have hI_eq : ∀ i : Fin 3,
      condMutualInfoBase 3 P_XU Prod.fst Prod.snd (fun xu ↦ example2Model.sideInfo i xu.1) =
        2 - condEntropyBase 3 P_XU Prod.fst
          (fun xu ↦ (xu.2, example2Model.sideInfo i xu.1)) := fun i ↦ by
    rw [condMutualInfoBase_def]
    have hH : condEntropyBase 3 P_XU Prod.fst (fun xu ↦ example2Model.sideInfo i xu.1) = 2 := by
      change condEntropyBase 3 P_XU (id ∘ Prod.fst) (example2Model.sideInfo i ∘ Prod.fst) = 2
      rw [← condEntropyBase_map, hmarg, condEntropyBase_example2_id_sideInfo i]
    rw [hH]
  have hH_le : ∀ i : Fin 3,
      condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo i xu.1)) ≤
        ∑ xu : Example2Vertex × U,
          (P_XU xu).toReal *
            (Real.log (((A xu.2).filter fun y ↦ y i = xu.1 i).card : ℝ) / Real.log 3) :=
    fun i ↦ condEntropyBase_example2_joint_le_sum_slice P_XU i
  have hsum_H :
      condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo 0 xu.1)) +
        condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo 1 xu.1)) +
        condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo 2 xu.1)) ≤
        2 * (Real.log 2 / Real.log 3) := by
    have hadd :
        condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo 0 xu.1)) +
          condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo 1 xu.1)) +
          condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo 2 xu.1)) ≤
        ∑ xu : Example2Vertex × U, (P_XU xu).toReal *
          ((Real.log (((A xu.2).filter fun y ↦ y 0 = xu.1 0).card : ℝ) +
            Real.log (((A xu.2).filter fun y ↦ y 1 = xu.1 1).card : ℝ) +
            Real.log (((A xu.2).filter fun y ↦ y 2 = xu.1 2).card : ℝ)) / Real.log 3) := by
      refine (add_le_add (add_le_add (hH_le 0) (hH_le 1)) (hH_le 2)).trans_eq ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine hadd.trans ?_
    have hpt : ∀ xu : Example2Vertex × U,
        (P_XU xu).toReal *
          ((Real.log (((A xu.2).filter fun y ↦ y 0 = xu.1 0).card : ℝ) +
            Real.log (((A xu.2).filter fun y ↦ y 1 = xu.1 1).card : ℝ) +
            Real.log (((A xu.2).filter fun y ↦ y 2 = xu.1 2).card : ℝ)) / Real.log 3) ≤
        (P_XU xu).toReal * (Real.log 4 / Real.log 3) := fun ⟨x, u⟩ ↦ by
      by_cases hpxu : P_XU (x, u) = 0
      · simp [hpxu]
      · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ log_three_pos.le)
          ENNReal.toReal_nonneg
        have hxA : x ∈ A u := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpxu⟩
        have hpos : ∀ i : Fin 3,
            (0 : ℝ) < (((A u).filter fun y ↦ y i = x i).card : ℝ) := fun i ↦
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, rfl⟩⟩)
        rw [← Real.log_mul (hpos 0).ne' (hpos 1).ne',
          ← Real.log_mul (mul_pos (hpos 0) (hpos 1)).ne' (hpos 2).ne']
        exact Real.log_le_log (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2))
          (by exact_mod_cast example2_indepSet_slice_prod_le_four (hInd u) hxA)
    refine (Finset.sum_le_sum fun xu _ ↦ hpt xu).trans_eq ?_
    rw [← Finset.sum_mul, pmf_sum_toReal, one_mul, log_four_eq]; ring
  set Msup := Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
    condMutualInfoBase 3 P_XU Prod.fst Prod.snd (fun xu ↦ example2Model.sideInfo i xu.1)
  have hle : ∀ i : Fin 3,
      2 - condEntropyBase 3 P_XU Prod.fst (fun xu ↦ (xu.2, example2Model.sideInfo i xu.1)) ≤
        Msup := fun i ↦
    hI_eq i ▸ Finset.le_sup' (f := fun j : Fin 3 ↦
      condMutualInfoBase 3 P_XU Prod.fst Prod.snd (fun xu ↦ example2Model.sideInfo j xu.1))
      (Finset.mem_univ i)
  linarith [hle 0, hle 1, hle 2]

/-- Lower bound on the single-letter converse functional $R_{\mathrm{con}}$ of Example 2:
$2 - \frac{2}{3}\log_3 2 \le R_{\mathrm{con}}$. -/
theorem example2_converseRate_ge :
    2 - (2 / 3 : ℝ) * (Real.log 2 / Real.log 3) ≤ example2Model.converseRate := by
  rw [BroadcastModel.converseRate_def]
  refine le_csInf example2Model.converseRateSet_nonempty fun r hr ↦ ?_
  rw [BroadcastModel.converseRateSet_def, BroadcastModel.mem_converseRateSetOn_iff] at hr
  obtain ⟨P_XU, hP, rfl⟩ := hr
  exact example2_le_max_condMutualInfoBase_of_satisfiesJointRecovery hP

/-- On Example 2, the single-letter converse functional strictly exceeds $3 / 2$:
$\frac{3}{2} < R_{\mathrm{con}}$. -/
theorem example2_three_halves_lt_converseRate :
    (3 / 2 : ℝ) < example2Model.converseRate :=
  (by linarith [log_two_div_log_three_lt_three_quarters] :
      (3 / 2 : ℝ) < 2 - (2 / 3 : ℝ) * (Real.log 2 / Real.log 3)).trans_le
    example2_converseRate_ge

/-- **Refutation of Theorem 1's converse claim (`\label{theo-inner-and-outer}`, Eq. 10)**:
The single-letter converse functional $R_{\mathrm{con}}$ is NOT a valid lower bound on
normalized $n$-block lossless broadcast rates $H_q(M) / n$. On `example2Model`, the $2$-slot
split scheme `example2SplitBlockMsg` satisfies `SatisfiesBlockRecovery 2` with normalized rate
$3 / 2 < R_{\mathrm{con}}$. -/
theorem theorem1_converseRate_not_block_lower_bound :
    ∃ (n : ℕ) (_ : 1 ≤ n) (μ : Type) (_ : Fintype μ) (M : (Fin n → Example2Vertex) → μ),
      example2Model.SatisfiesBlockRecovery n M ∧
        entropyBase 3 (example2Model.blockModel n).pmf M / (n : ℝ) <
          example2Model.converseRate :=
  ⟨2, by decide, ZMod 3 × ZMod 3 × ZMod 3, inferInstance, example2SplitBlockMsg,
    example2SplitBlockMsg_satisfiesBlockRecovery, by
      rw [Nat.cast_ofNat, entropyBase_example2SplitBlockMsg_div_two]
      exact example2_three_halves_lt_converseRate⟩

end ConverseRefutation

/-! ### 5. Case-2 Refuted Claim 3: Proposition 1 Eq. (13) on Example 2 -/

section Prop1Refutation

private lemma example2_not_adj_add_dir (x : Example2Vertex) (k : Fin 3) :
    ¬ example2Model.broadcastGraph.Adj x (x + example2Dir k) := by
  intro hadj
  obtain ⟨i, hadj_i⟩ := (example2Model.broadcastGraph_adj _ _).mp hadj
  obtain ⟨hd, hs, _, _⟩ := (example2Model.userCharGraph_adj i _ _).mp hadj_i
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  fin_cases k <;> fin_cases i <;>
    dsimp [example2Model, example2Demand, example2SideInfo, example2Dir] at hd hs
  · exact hd (by rw [show (2 : ZMod 3) = -1 from rfl]; ring)
  · exact h1 (by linear_combination -hs)
  · exact h2 (by linear_combination -hs)
  · exact h1 (by linear_combination -hs)
  · exact hd (by rw [show (2 : ZMod 3) = -1 from rfl]; ring)
  · exact h2 (by linear_combination -hs)
  · exact h1 (by linear_combination -hs)
  · exact h1 (by linear_combination -hs)
  · exact hd (by rw [show (2 : ZMod 3) = -1 from rfl]; ring)

/-- **Refutation of Proposition 1 Eq. (13) on Example 2**:
If a function $f' : \mathbb{F}_3^3 \to \alpha$ satisfies $H_3(f' \mid M) = 0$ for every lossless
broadcast message $M$ on `example2Model`, then $f'$ must be constant. -/
theorem example2_prop1_eq13_forces_const {α : Type*} [Fintype α]
    (f' : Example2Vertex → α)
    (h13 : ∀ {μ : Type} [Fintype μ] (M : Example2Vertex → μ),
      example2Model.SatisfiesRecovery M → condEntropyBase 3 example2PMF f' M = 0) :
    ∀ x y : Example2Vertex, f' x = f' y := by
  have heq_nonadj : ∀ u v : Example2Vertex,
      ¬ example2Model.broadcastGraph.Adj u v → f' u = f' v := fun u v hnotadj ↦ by
    let M : Example2Vertex → Option Example2Vertex :=
      fun z ↦ if z = u ∨ z = v then none else some z
    have hInd : ∀ m : Option Example2Vertex,
        example2Model.broadcastGraph.IsIndepSet (M ⁻¹' {m}) := fun m a ha b hb hab hadj ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, M] at ha hb
      cases m with
      | none =>
        split_ifs at ha with ha'
        split_ifs at hb with hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact hab rfl
        · exact hnotadj hadj
        · exact hnotadj hadj.symm
        · exact hab rfl
      | some w =>
        split_ifs at ha with ha'
        split_ifs at hb with hb'
        exact hab ((Option.some.inj ha).trans (Option.some.inj hb).symm)
    have hzero := (condEntropyBase_eq_zero_iff_support (by decide : 2 ≤ 3) example2PMF f' M).mp
      (h13 M (example2Model.satisfiesRecovery_of_isIndepSet M hInd))
    exact hzero u v (uniformFintype_apply_ne_zero u) (uniformFintype_apply_ne_zero v)
      (by simp [M])
  have hstep : ∀ (x : Example2Vertex) (k : Fin 3) (t : ZMod 3),
      f' (x + t • example2Dir k) = f' x := fun x k t ↦ by
    have h1 : ∀ z : Example2Vertex, f' (z + example2Dir k) = f' z := fun z ↦
      (heq_nonadj z (z + example2Dir k) (example2_not_adj_add_dir z k)).symm
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by revert t; decide
    rcases ht with rfl | rfl | rfl
    · simp
    · simpa using h1 x
    · have h2 : x + (2 : ZMod 3) • example2Dir k = (x + example2Dir k) + example2Dir k := by
        rw [show (2 : ZMod 3) = 1 + 1 from rfl, add_smul, one_smul, add_assoc]
      rw [h2, h1, h1]
  have hdecomp : ∀ x : Example2Vertex,
      x = ((0 + (x 0 + 2 * x 1 + x 2) • example2Dir 0) +
          (2 * x 0 + x 1 + x 2) • example2Dir 1) +
        (2 * x 0 + 2 * x 1 + 2 * x 2) • example2Dir 2 := by decide
  have hzero : ∀ x : Example2Vertex, f' x = f' 0 := fun x ↦ by
    rw [hdecomp x, hstep _ 2, hstep _ 1, hstep 0 0]
  intro x y
  rw [hzero x, hzero y]

/-- Corollary of `example2_prop1_eq13_forces_const`: any function $f'$ satisfying Eq. (13) for
all lossless broadcast messages on `example2Model` has zero entropy ($H_3(f') = 0$), so Eq. (13)
cannot recover any nontrivial lower bound on `example2Model`. -/
theorem example2_prop1_eq13_entropyBase_eq_zero {α : Type*} [Fintype α]
    (f' : Example2Vertex → α)
    (h13 : ∀ {μ : Type} [Fintype μ] (M : Example2Vertex → μ),
      example2Model.SatisfiesRecovery M → condEntropyBase 3 example2PMF f' M = 0) :
    entropyBase 3 example2PMF f' = 0 := by
  have hconst : f' = fun _ ↦ f' 0 :=
    funext fun x ↦ example2_prop1_eq13_forces_const f' h13 x 0
  rw [hconst, entropyBase_const]

end Prop1Refutation

end Papers.arxiv_2502_13688
