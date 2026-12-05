module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Ahmad Ali Khan, Dionysios
   S. Kalogerias, "Waterfilling at the Edge: Optimal Percentile Resource Allocation via
   Risk-Averse Reduction", arXiv:2507.10838 (v1), https://arxiv.org/abs/2507.10838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.UniformOn
public import PaperLib.Optimization.Conic.WorstCaseCvar
public import PaperLib.Probability.Decision.RiskMeasure

/-!
# SLαQ Utility and Conditional Value-at-Risk Equivalence

System model, sum-of-least-$\alpha$-quantile ($\mathrm{SL}\alpha\mathrm{Q}$) utility, Conditional
Value-at-Risk ($\mathrm{CVaR}$) via `ProbabilityTheory.cvar` on the uniform terminal measure
`ProbabilityTheory.uniformOn`, coherence (`ProbabilityTheory.IsCoherentRiskMeasure`), exact
variational equivalence on discretized quantile levels (**Lemma 1**), and joint concavity of the
$\mathrm{CVaR}$ primal problem.

## Main declarations

- `linkRate`, `rateVec`: AWGN link transmission rate
  $r_i(p_i, \sigma_i^2) = \log(1 + p_i/\sigma_i^2)$ (Equation (1)).
- `terminalMeasure`, `empExpect`: uniform probability measure `ProbabilityTheory.uniformOn` on
  `Fin N_U` and empirical expectation $\mathbb{E}[Z] = \frac{1}{N_U} \sum_i Z_i$.
- `sumLeast`, `slaqFeasible`, `slaqOptimalValue`: $\mathrm{SL}\alpha\mathrm{Q}$ objective and primal
  problem (Equation (2)).
- `cvarCost`, `negCvarNegReward`, `isCoherentRiskMeasure_cvarCost`: upper-tail cost
  $\mathrm{CVaR}^\alpha[Z]$ (`ProbabilityTheory.cvar`), reflected reward
  $-\mathrm{CVaR}^\alpha[-Z]$ (Equations (3)–(4)), and coherence.
- `slaq_eq_negCvarNegReward`, `slaq_policy_eq_negCvarNegReward`: **Lemma 1** exact equivalence
  between normalized $\mathrm{SL}\alpha\mathrm{Q}$ and $-\mathrm{CVaR}^{\bar{\alpha}}[-r]$ at
  discretized $\bar{\alpha} = k/N_U$ (Equation (5)).
- `cvarPrimalObj`, `cvarPrimalFeasible`, `cvarPrimalOptimalValue`, `concaveOn_cvarPrimalObj`,
  `slaqOptimalValue_eq_mul_cvarPrimalOptimalValue`: convex $\mathrm{CVaR}$ primal reformulation
  (Equation (6)) and exact equivalence $P_N^* = N_{\bar{\alpha}} P_R^*$.

## Source correspondence

- `main.tex` (`arXiv:2507.10838v1`), Section 2: Equations (1)–(6)
  (`\label{eqn:rate_function}`, `\label{eqn:khan_problem_formulation}`,
  `\label{eqn:cvar_definition}`, `\label{eqn:cvar_sup_definition}`, `\label{eqn:slaq_cvar_equiv}`,
  `\label{eqn:cvar_problem_formulation}`) and Lemma 1 (`\label{lemma:generalization}`).
-/

public section

namespace Papers.arxiv_2507_10838

open MeasureTheory ProbabilityTheory
open scoped Pointwise

/-! ### System Model, Rate Function, and Uniform Terminal Measure -/

/-- Transmission rate $r(p, \sigma^2) = \log(1 + p / \sigma^2)$ of a point-to-point AWGN link
with transmit power $p \ge 0$ and noise variance $\sigma^2 > 0$ (Equation (1)). -/
noncomputable def linkRate (p σSq : ℝ) : ℝ := Real.log (1 + p / σSq)

theorem linkRate_def (p σSq : ℝ) : linkRate p σSq = Real.log (1 + p / σSq) := by
  rw [linkRate]

@[simp]
theorem linkRate_zero (σSq : ℝ) : linkRate 0 σSq = 0 := by
  simp [linkRate]

theorem linkRate_nonneg {p σSq : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) : 0 ≤ linkRate p σSq := by
  rw [linkRate_def]
  apply Real.log_nonneg
  have : 0 ≤ p / σSq := div_nonneg hp hσ.le
  linarith

theorem linkRate_mono {p₁ p₂ σSq : ℝ} (hp : p₁ ≤ p₂) (hp₁ : 0 ≤ p₁) (hσ : 0 < σSq) :
    linkRate p₁ σSq ≤ linkRate p₂ σSq := by
  rw [linkRate_def, linkRate_def]
  apply Real.log_le_log
  · have : 0 ≤ p₁ / σSq := div_nonneg hp₁ hσ.le
    linarith
  · have : p₁ / σSq ≤ p₂ / σSq := div_le_div_of_nonneg_right hp hσ.le
    linarith

theorem linkRate_exp_sub_one {t σSq : ℝ} (hσ : 0 < σSq) :
    linkRate (σSq * (Real.exp t - 1)) σSq = t := by
  rw [linkRate_def, mul_div_cancel_left₀ _ hσ.ne', add_sub_cancel, Real.log_exp]

theorem concaveOn_linkRate {σSq : ℝ} (hσ : 0 < σSq) :
    ConcaveOn ℝ (Set.Ici 0) (fun p ↦ linkRate p σSq) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, linkRate_def]
  let u := 1 + x / σSq
  let v := 1 + y / σSq
  let m := 1 + (a * x + b * y) / σSq
  have huPos : 0 < u := by dsimp [u]; have := div_nonneg hx hσ.le; linarith
  have hvPos : 0 < v := by dsimp [v]; have := div_nonneg hy hσ.le; linarith
  have hmEq : a * u + b * v = m := by
    dsimp [u, v, m]
    field_simp [hσ.ne']
    nlinarith
  have hmPos : 0 < m := by
    have h1 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    dsimp [m]; have := div_nonneg h1 hσ.le; linarith
  have h1 : Real.log u - Real.log m ≤ u / m - 1 := by
    rw [← Real.log_div huPos.ne' hmPos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos huPos hmPos)
  have h2 : Real.log v - Real.log m ≤ v / m - 1 := by
    rw [← Real.log_div hvPos.ne' hmPos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hvPos hmPos)
  have hSum : a * (Real.log u - Real.log m) + b * (Real.log v - Real.log m) ≤
      a * (u / m - 1) + b * (v / m - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hRhs : a * (u / m - 1) + b * (v / m - 1) = 0 := by
    have hFrac : a * (u / m) + b * (v / m) = (a * u + b * v) / m := by ring
    rw [mul_sub, mul_sub, mul_one, mul_one]
    have hComb : a * (u / m) - a + (b * (v / m) - b) = (a * u + b * v) / m - (a + b) := by ring
    rw [hComb, hmEq, hab, div_self hmPos.ne', sub_self]
  have hLhs : a * (Real.log u - Real.log m) + b * (Real.log v - Real.log m) =
      a * Real.log u + b * Real.log v - (a + b) * Real.log m := by ring
  rw [hLhs, hab, one_mul, hRhs] at hSum
  linarith

/-- Vector of link transmission rates across $N_U$ parallel terminals. -/
noncomputable def rateVec {N_U : ℕ} (p σSq : Fin N_U → ℝ) : Fin N_U → ℝ :=
  fun i ↦ linkRate (p i) (σSq i)

@[simp]
theorem rateVec_apply {N_U : ℕ} (p σSq : Fin N_U → ℝ) (i : Fin N_U) :
    rateVec p σSq i = linkRate (p i) (σSq i) := by
  rw [rateVec]

/-- Canonical uniform probability measure `ProbabilityTheory.uniformOn Set.univ` on the $N_U$
terminals, modeling the fictitious discrete random variable $\sigma^2 \in \Sigma$ of Section 2. -/
noncomputable def terminalMeasure (N_U : ℕ) : Measure (Fin N_U) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin N_U))

theorem terminalMeasure_def (N_U : ℕ) :
    terminalMeasure N_U = ProbabilityTheory.uniformOn (Set.univ : Set (Fin N_U)) := by
  rw [terminalMeasure]

theorem isProbabilityMeasure_terminalMeasure {N_U : ℕ} (hN : 0 < N_U) :
    IsProbabilityMeasure (terminalMeasure N_U) := by
  have : Nonempty (Fin N_U) := Fin.pos_iff_nonempty.mp hN
  rw [terminalMeasure_def]
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Uniform empirical expectation $\mathbb{E}[Z] = \frac{1}{N_U}\sum_{i=1}^{N_U} Z_i$ over the
$N_U$ terminals. -/
noncomputable def empExpect {N_U : ℕ} (Z : Fin N_U → ℝ) : ℝ :=
  (1 / (N_U : ℝ)) * ∑ i : Fin N_U, Z i

theorem empExpect_def {N_U : ℕ} (Z : Fin N_U → ℝ) :
    empExpect Z = (1 / (N_U : ℝ)) * ∑ i : Fin N_U, Z i := by
  rw [empExpect]

/-- Bochner integral under `terminalMeasure N_U` equals `empExpect`. -/
theorem integral_terminalMeasure {N_U : ℕ} (hN : 0 < N_U) (Z : Fin N_U → ℝ) :
    ∫ i, Z i ∂(terminalMeasure N_U) = empExpect Z := by
  have : IsProbabilityMeasure (terminalMeasure N_U) := isProbabilityMeasure_terminalMeasure hN
  rw [integral_fintype Integrable.of_finite, empExpect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [terminalMeasure_def, Measure.real_def, uniformOn_univ,
    Measure.count_singleton' (measurableSet_singleton i),
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    smul_eq_mul]

@[simp]
theorem empExpect_const {N_U : ℕ} (hN : 0 < N_U) (c : ℝ) :
    empExpect (fun _ : Fin N_U ↦ c) = c := by
  have hN' : (N_U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [empExpect, hN']

theorem empExpect_nonneg {N_U : ℕ} {Z : Fin N_U → ℝ} (hZ : ∀ i, 0 ≤ Z i) :
    0 ≤ empExpect Z := by
  rw [empExpect_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hZ i)

theorem empExpect_mono {N_U : ℕ} {Z₁ Z₂ : Fin N_U → ℝ} (h : ∀ i, Z₁ i ≤ Z₂ i) :
    empExpect Z₁ ≤ empExpect Z₂ := by
  rw [empExpect_def, empExpect_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)

theorem empExpect_add {N_U : ℕ} (Z₁ Z₂ : Fin N_U → ℝ) :
    empExpect (fun i ↦ Z₁ i + Z₂ i) = empExpect Z₁ + empExpect Z₂ := by
  simp [empExpect, Finset.sum_add_distrib, mul_add]

theorem empExpect_sub {N_U : ℕ} (Z₁ Z₂ : Fin N_U → ℝ) :
    empExpect (fun i ↦ Z₁ i - Z₂ i) = empExpect Z₁ - empExpect Z₂ := by
  simp [empExpect, Finset.sum_sub_distrib, mul_sub]

theorem empExpect_smul {N_U : ℕ} (c : ℝ) (Z : Fin N_U → ℝ) :
    empExpect (fun i ↦ c * Z i) = c * empExpect Z := by
  simp only [empExpect, ← Finset.mul_sum]
  ring

theorem empExpect_comp_equiv {N_U : ℕ} (Z : Fin N_U → ℝ) (e : Equiv.Perm (Fin N_U)) :
    empExpect (Z ∘ e) = empExpect Z := by
  simp only [empExpect, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp e Z

/-! ### Ascending Order Statistics and SLαQ Utility -/

/-- Components of `x : Fin N_U → ℝ` sorted in ascending order $x_1^\uparrow \le \dots \le
x_{N_U}^\uparrow$. -/
noncomputable def sortAsc {N_U : ℕ} (x : Fin N_U → ℝ) : Fin N_U → ℝ :=
  x ∘ Tuple.sort x

theorem sortAsc_monotone {N_U : ℕ} (x : Fin N_U → ℝ) : Monotone (sortAsc x) :=
  Tuple.monotone_sort x

/-- Sum of the smallest $k$ components $f_k(\boldsymbol{x}) = \sum_{i=1}^k x_i^\uparrow$. -/
noncomputable def sumLeast {N_U : ℕ} (k : ℕ) (x : Fin N_U → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k), sortAsc x j

theorem sumLeast_def {N_U : ℕ} (k : ℕ) (x : Fin N_U → ℝ) :
    sumLeast k x = ∑ j ∈ Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k), sortAsc x j := by
  rw [sumLeast]

theorem sumLeast_of_ge {N_U k : ℕ} (hk : N_U ≤ k) (x : Fin N_U → ℝ) :
    sumLeast k x = ∑ i : Fin N_U, x i := by
  have hFilt : Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [sumLeast_def, hFilt]
  exact Equiv.sum_comp (Tuple.sort x) x

private lemma card_filter_lt {N_U k : ℕ} (hk : k ≤ N_U) :
    (Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k)).card = k := by
  have h : Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k) =
      (Finset.range k).attachFin (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hk) := by
    ext j
    simp [Finset.mem_attachFin]
  rw [h, Finset.card_attachFin, Finset.card_range]

private lemma sum_sdiff_add_sum_inter_eq {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℝ) :
    ∑ a ∈ A \ B, f a + ∑ c ∈ A ∩ B, f c = ∑ a ∈ A, f a := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma sumLeast_le_sum_sub {N_U : ℕ} (x : Fin N_U → ℝ) {S : Finset (Fin N_U)}
    {k : ℕ} (hkS : S.card = k) :
    sumLeast k x ≤ ∑ j ∈ S, sortAsc x j := by
  classical
  let L := Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k)
  have hSLe : S.card ≤ N_U := by simpa using Finset.card_le_univ S
  have hL : L.card = k := card_filter_lt (hkS ▸ hSLe)
  by_cases hLS : L = S
  · simp [sumLeast, L, hLS]
  have hDiffCards : (L \ S).card = (S \ L).card := by
    have h1 := Finset.card_sdiff_add_card_inter L S
    have h2 := Finset.card_sdiff_add_card_inter S L
    rw [Finset.inter_comm] at h2
    omega
  have hNonempty : (L \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hSub : L ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact hLS (Finset.eq_of_subset_of_card_le hSub (by omega))
  let a₀ := (L \ S).max' hNonempty
  have ha₀_mem : a₀ ∈ L \ S := Finset.max'_mem (L \ S) hNonempty
  have ha₀_lt : a₀.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₀_mem).1).2
  have hSumLS : ∑ a ∈ L \ S, sortAsc x a ≤ ((L \ S).card : ℝ) * sortAsc x a₀ := by
    calc ∑ a ∈ L \ S, sortAsc x a
        ≤ ∑ _a ∈ L \ S, sortAsc x a₀ :=
          Finset.sum_le_sum fun a ha ↦ sortAsc_monotone x (Finset.le_max' (L \ S) a ha)
      _ = ((L \ S).card : ℝ) * sortAsc x a₀ := by simp
  have hSumSL : ((S \ L).card : ℝ) * sortAsc x a₀ ≤ ∑ b ∈ S \ L, sortAsc x b := by
    calc ((S \ L).card : ℝ) * sortAsc x a₀
        = ∑ _b ∈ S \ L, sortAsc x a₀ := by simp
      _ ≤ ∑ b ∈ S \ L, sortAsc x b := by
          refine Finset.sum_le_sum fun b hb ↦ sortAsc_monotone x ?_
          have hb_not : b ∉ L := (Finset.mem_sdiff.mp hb).2
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb_not
          exact Fin.le_iff_val_le_val.mpr (le_of_lt (lt_of_lt_of_le ha₀_lt hb_not))
  have hDiffLe : ∑ a ∈ L \ S, sortAsc x a ≤ ∑ b ∈ S \ L, sortAsc x b := by
    rw [hDiffCards] at hSumLS
    exact hSumLS.trans hSumSL
  calc sumLeast k x
      = ∑ a ∈ L \ S, sortAsc x a + ∑ c ∈ L ∩ S, sortAsc x c :=
        (sum_sdiff_add_sum_inter_eq L S (sortAsc x)).symm
    _ ≤ ∑ b ∈ S \ L, sortAsc x b + ∑ c ∈ S ∩ L, sortAsc x c := by
        rw [Finset.inter_comm S L]
        exact add_le_add_left hDiffLe _
    _ = ∑ j ∈ S, sortAsc x j := sum_sdiff_add_sum_inter_eq S L (sortAsc x)

theorem sumLeast_comp_equiv {N_U : ℕ} (k : ℕ) (x : Fin N_U → ℝ) (e : Equiv.Perm (Fin N_U)) :
    sumLeast k (x ∘ e) = sumLeast k x := by
  by_cases hk : k ≤ N_U
  · apply le_antisymm
    · let L := Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k)
      let σ := (Tuple.sort x).trans (e.symm.trans (Tuple.sort (x ∘ e)).symm)
      have hL : L.card = k := card_filter_lt hk
      have hImage : (L.image σ).card = k := by
        rw [Finset.card_image_of_injective L σ.injective, hL]
      calc sumLeast k (x ∘ e)
          ≤ ∑ j ∈ L.image σ, sortAsc (x ∘ e) j := sumLeast_le_sum_sub (x ∘ e) hImage
        _ = ∑ j ∈ L, sortAsc (x ∘ e) (σ j) := Finset.sum_image (fun a _ b _ h ↦ σ.injective h)
        _ = ∑ j ∈ L, sortAsc x j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [sortAsc, σ]
    · let L := Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k)
      let τ := (Tuple.sort (x ∘ e)).trans (e.trans (Tuple.sort x).symm)
      have hL : L.card = k := card_filter_lt hk
      have hImage : (L.image τ).card = k := by
        rw [Finset.card_image_of_injective L τ.injective, hL]
      calc sumLeast k x
          ≤ ∑ j ∈ L.image τ, sortAsc x j := sumLeast_le_sum_sub x hImage
        _ = ∑ j ∈ L, sortAsc x (τ j) := Finset.sum_image (fun a _ b _ h ↦ τ.injective h)
        _ = ∑ j ∈ L, sortAsc (x ∘ e) j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [sortAsc, τ]
  · rw [sumLeast_of_ge (by omega), sumLeast_of_ge (by omega)]
    exact Equiv.sum_comp e x

/-- Primal feasibility predicate for the deterministic $\mathrm{SL}\alpha\mathrm{Q}$ problem
(Equation (2)): $\boldsymbol{p} \succeq \boldsymbol{0}$ and $\sum_{i=1}^{N_U} p_i \le P_0$. -/
def slaqFeasible {N_U : ℕ} (P₀ : ℝ) (p : Fin N_U → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i : Fin N_U, p i ≤ P₀

/-- Optimal value $P_N^*$ of the deterministic $\mathrm{SL}\alpha\mathrm{Q}$ rate
maximization problem (Equation (2)):
$\sup_{\boldsymbol{p} \succeq \boldsymbol{0},\, \|\boldsymbol{p}\|_1 \le P_0}
f_{N_\alpha}(\boldsymbol{r}(\boldsymbol{p}, \boldsymbol{\sigma}^2))$. -/
noncomputable def slaqOptimalValue {N_U : ℕ} (P₀ α : ℝ) (σSq : Fin N_U → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ p : Fin N_U → ℝ, slaqFeasible P₀ p ∧
    v = sumLeast (Nat.ceil (α * N_U)) (rateVec p σSq) }

theorem slaqOptimalValue_bddAbove {N_U : ℕ} {P₀ α : ℝ} {σSq : Fin N_U → ℝ}
    (hσ : ∀ i, 0 < σSq i) :
    BddAbove { v : ℝ | ∃ p : Fin N_U → ℝ, slaqFeasible P₀ p ∧
      v = sumLeast (Nat.ceil (α * N_U)) (rateVec p σSq) } := by
  refine ⟨∑ i : Fin N_U, linkRate P₀ (σSq i), ?_⟩
  rintro v ⟨p, ⟨hp0, hpSum⟩, rfl⟩
  have hpi : ∀ i, p i ≤ P₀ := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)).trans hpSum
  have hSub : ∑ j ∈ Finset.univ.filter (fun j : Fin N_U ↦ j.1 < Nat.ceil (α * N_U)),
      sortAsc (rateVec p σSq) j ≤ ∑ j : Fin N_U, sortAsc (rateVec p σSq) j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ ?_
    exact linkRate_nonneg (hp0 (Tuple.sort (rateVec p σSq) j)) (hσ _)
  calc sumLeast (Nat.ceil (α * N_U)) (rateVec p σSq)
      ≤ ∑ j : Fin N_U, sortAsc (rateVec p σSq) j := hSub
    _ = ∑ i : Fin N_U, rateVec p σSq i := Equiv.sum_comp (Tuple.sort (rateVec p σSq)) _
    _ ≤ ∑ i : Fin N_U, linkRate P₀ (σSq i) :=
        Finset.sum_le_sum fun i _ ↦ linkRate_mono (hpi i) (hp0 i) (hσ i)

/-! ### Conditional Value-at-Risk, Coherence, and Lemma 1 -/

/-- Upper-tail Conditional Value-at-Risk $\mathrm{CVaR}^\alpha[Z] = \inf_{t \in \mathbb{R}}
\{t + \alpha^{-1} \mathbb{E}[(Z - t)_+]\}$ on the canonical uniform terminal measure
`terminalMeasure N_U` via `ProbabilityTheory.cvar` (Equation (3)). -/
noncomputable def cvarCost {N_U : ℕ} (α : ℝ) (Z : Fin N_U → ℝ) : ℝ :=
  ProbabilityTheory.cvar (terminalMeasure N_U) α Z

theorem cvarCost_def {N_U : ℕ} (α : ℝ) (Z : Fin N_U → ℝ) :
    cvarCost α Z = ProbabilityTheory.cvar (terminalMeasure N_U) α Z := by
  rw [cvarCost]

theorem cvarCost_eq_sInf_empExpect {N_U : ℕ} (hN : 0 < N_U) (α : ℝ) (Z : Fin N_U → ℝ) :
    cvarCost α Z = sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z i - t) 0) := by
  rw [cvarCost_def, ProbabilityTheory.cvar_def]
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [integral_terminalMeasure hN]⟩

/-- Reflected lower-tail Conditional Value-at-Risk $-\mathrm{CVaR}^\alpha[-Z] =
\sup_{t \in \mathbb{R}} \{t - \alpha^{-1} \mathbb{E}[(t - Z)_+]\}$ for a random reward $Z$
(Equation (4)). -/
noncomputable def negCvarNegReward {N_U : ℕ} (α : ℝ) (Z : Fin N_U → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ t - α⁻¹ * empExpect fun i ↦ max (t - Z i) 0)

/-- General reflection identity between `ProbabilityTheory.cvar P α (-Z)` and the supremum
formulation of Equation (4) on any probability space $(\Omega, P)$. -/
theorem neg_cvar_neg_eq_sSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (Z : Ω → ℝ) :
    -ProbabilityTheory.cvar P α (-Z) =
      sSup (Set.range fun t : ℝ ↦ t - α⁻¹ * ∫ ω, max (t - Z ω) 0 ∂P) := by
  rw [ProbabilityTheory.cvar_def, Real.sInf_def, Real.sSup_def]
  simp only [neg_neg]
  have hSet : (-Set.range fun t : ℝ ↦ t + α⁻¹ * ∫ ω, max ((-Z) ω - t) 0 ∂P) =
      (Set.range fun t : ℝ ↦ t - α⁻¹ * ∫ ω, max (t - Z ω) 0 ∂P) := by
    refine Set.ext fun y ↦ ?_
    change -y ∈ Set.range _ ↔ y ∈ Set.range _
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨-t, ?_⟩
      have hMax : (fun ω ↦ max (-t - Z ω) 0) = (fun ω ↦ max ((-Z) ω - t) 0) := by
        ext ω; simp [sub_eq_add_neg, add_comm]
      rw [hMax]; linarith
    · rintro ⟨t, ht⟩
      refine ⟨-t, ?_⟩
      have hMax : (fun ω ↦ max ((-Z) ω - -t) 0) = (fun ω ↦ max (t - Z ω) 0) := by
        ext ω; simp [sub_eq_add_neg, add_comm]
      rw [hMax]; linarith
  rw [hSet, ← Real.sSup_def]

/-- Reflection identity between upper-tail cost $\mathrm{CVaR}^\alpha[-Z]$ and lower-tail reward
$-\mathrm{CVaR}^\alpha[-Z]$ on the uniform terminal space (Equation (4)). -/
theorem neg_cvarCost_neg_eq_negCvarNegReward {N_U : ℕ} (hN : 0 < N_U) (α : ℝ)
    (Z : Fin N_U → ℝ) :
    -cvarCost α (-Z) = negCvarNegReward α Z := by
  rw [cvarCost_def, neg_cvar_neg_eq_sSup, negCvarNegReward]
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by rw [integral_terminalMeasure hN]⟩

private lemma bddBelow_cvarCost_range {N_U : ℕ} (hN : 0 < N_U) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (Z : Fin N_U → ℝ) :
    BddBelow (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z i - t) 0) := by
  refine ⟨empExpect Z, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hOneLe : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
  have hExp : empExpect Z - t ≤ empExpect fun i ↦ max (Z i - t) 0 := by
    calc empExpect Z - t = empExpect fun i ↦ Z i - t := by rw [empExpect_sub, empExpect_const hN]
      _ ≤ empExpect fun i ↦ max (Z i - t) 0 := empExpect_mono fun i ↦ le_max_left _ _
  have hNonneg : 0 ≤ empExpect fun i ↦ max (Z i - t) 0 :=
    empExpect_nonneg fun i ↦ le_max_right _ _
  nlinarith

/-- Coherence of `cvarCost α` (Section 2, citing Shapiro–Dentcheva–Ruszczyński): for $N_U > 0$
and $\alpha \in (0, 1]$, `cvarCost α` is a coherent risk measure on `Fin N_U → ℝ`. -/
theorem isCoherentRiskMeasure_cvarCost {N_U : ℕ} (hN : 0 < N_U) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Fin N_U → ℝ) (cvarCost α) := by
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro Z₁ Z₂ hZ
    rw [cvarCost_eq_sInf_empExpect hN, cvarCost_eq_sInf_empExpect hN]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    refine (csInf_le (bddBelow_cvarCost_range hN hα hα1 Z₁) ⟨t, rfl⟩).trans ?_
    have hM : empExpect (fun i ↦ max (Z₁ i - t) 0) ≤ empExpect (fun i ↦ max (Z₂ i - t) 0) :=
      empExpect_mono fun i ↦ max_le_max_right 0 (sub_le_sub_right (hZ i) t)
    nlinarith [inv_pos.mpr hα]
  · intro Z c
    rw [cvarCost_eq_sInf_empExpect hN, cvarCost_eq_sInf_empExpect hN]
    apply le_antisymm
    · have hSub : sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦
          max ((Z + c • (1 : Fin N_U → ℝ)) i - t) 0) - c ≤
          sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z i - t) 0) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        have hLe := csInf_le (bddBelow_cvarCost_range hN hα hα1 (Z + c • 1)) ⟨t + c, rfl⟩
        dsimp only at hLe
        have hFun : (fun i ↦ max ((Z + c • (1 : Fin N_U → ℝ)) i - (t + c)) 0) =
            fun i ↦ max (Z i - t) 0 := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          ring_nf
        rw [hFun] at hLe
        linarith
      linarith
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      have hLe := csInf_le (bddBelow_cvarCost_range hN hα hα1 Z) ⟨t - c, rfl⟩
      dsimp only at hLe
      have hFun : (fun i ↦ max (Z i - (t - c)) 0) =
          fun i ↦ max ((Z + c • (1 : Fin N_U → ℝ)) i - t) 0 := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        ring_nf
      rw [hFun] at hLe
      linarith
  · intro c hc Z
    rcases eq_or_lt_of_le hc with rfl | hcPos
    · simp only [zero_smul, zero_mul]
      rw [cvarCost_eq_sInf_empExpect hN]
      apply le_antisymm
      · refine csInf_le (bddBelow_cvarCost_range hN hα hα1 0) ⟨0, ?_⟩
        simp [empExpect_const hN]
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        have hOneLe : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
        simp only [Pi.zero_apply, zero_sub]
        have hExp : empExpect (fun _ : Fin N_U ↦ max (-t) 0) = max (-t) 0 := empExpect_const hN _
        rw [hExp]
        rcases le_total t 0 with ht | ht
        · rw [max_eq_left (by linarith)]; nlinarith
        · rw [max_eq_right (by linarith)]; linarith
    · rw [cvarCost_eq_sInf_empExpect hN, cvarCost_eq_sInf_empExpect hN]
      apply le_antisymm
      · have hDiv : (sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦
            max ((c • Z) i - t) 0)) / c ≤
            sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z i - t) 0) := by
          refine le_csInf (Set.range_nonempty _) ?_
          rintro _ ⟨t, rfl⟩
          rw [div_le_iff₀ hcPos]
          have hLe := csInf_le (bddBelow_cvarCost_range hN hα hα1 (c • Z)) ⟨c * t, rfl⟩
          dsimp only at hLe
          have hFun : (fun i ↦ max ((c • Z) i - c * t) 0) =
              fun i ↦ c * max (Z i - t) 0 := by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_max_of_nonneg _ _ hcPos.le,
              mul_zero]
          rw [hFun, empExpect_smul] at hLe
          linarith
        linarith [(div_le_iff₀ hcPos).mp hDiv]
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        have hLe := csInf_le (bddBelow_cvarCost_range hN hα hα1 Z) ⟨t / c, rfl⟩
        dsimp only at hLe ⊢
        have hMul := mul_le_mul_of_nonneg_left hLe hcPos.le
        have hFun : (fun i ↦ max ((c • Z) i - t) 0) =
            fun i ↦ c * max (Z i - t / c) 0 := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_max_of_nonneg _ _ hcPos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hcPos.ne']
        rw [hFun, empExpect_smul]
        have hAlg : c * (t / c + α⁻¹ * empExpect fun i ↦ max (Z i - t / c) 0) =
            t + α⁻¹ * (c * empExpect fun i ↦ max (Z i - t / c) 0) := by
          field_simp [hcPos.ne']
        linarith
  · intro Z₁ Z₂
    rw [cvarCost_eq_sInf_empExpect hN, cvarCost_eq_sInf_empExpect hN, cvarCost_eq_sInf_empExpect hN]
    have hStep : ∀ t₁ t₂ : ℝ,
        sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max ((Z₁ + Z₂) i - t) 0) ≤
          (t₁ + α⁻¹ * empExpect fun i ↦ max (Z₁ i - t₁) 0) +
          (t₂ + α⁻¹ * empExpect fun i ↦ max (Z₂ i - t₂) 0) := by
      intro t₁ t₂
      have hLe := csInf_le (bddBelow_cvarCost_range hN hα hα1 (Z₁ + Z₂)) ⟨t₁ + t₂, rfl⟩
      have hMax : empExpect (fun i ↦ max ((Z₁ + Z₂) i - (t₁ + t₂)) 0) ≤
          empExpect (fun i ↦ max (Z₁ i - t₁) 0) + empExpect (fun i ↦ max (Z₂ i - t₂) 0) := by
        rw [← empExpect_add]
        refine empExpect_mono fun i ↦ ?_
        simp only [Pi.add_apply]
        have h1 : Z₁ i - t₁ ≤ max (Z₁ i - t₁) 0 := le_max_left _ _
        have h2 : Z₂ i - t₂ ≤ max (Z₂ i - t₂) 0 := le_max_left _ _
        have h3 : 0 ≤ max (Z₁ i - t₁) 0 := le_max_right _ _
        have h4 : 0 ≤ max (Z₂ i - t₂) 0 := le_max_right _ _
        exact max_le (by linarith) (by linarith)
      nlinarith [inv_pos.mpr hα]
    have h1 : ∀ t₁ : ℝ,
        sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max ((Z₁ + Z₂) i - t) 0) -
          (t₁ + α⁻¹ * empExpect fun i ↦ max (Z₁ i - t₁) 0) ≤
          sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z₂ i - t) 0) := by
      intro t₁
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t₂, rfl⟩
      linarith [hStep t₁ t₂]
    have h2 :
        sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max ((Z₁ + Z₂) i - t) 0) -
          sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z₂ i - t) 0) ≤
          sInf (Set.range fun t : ℝ ↦ t + α⁻¹ * empExpect fun i ↦ max (Z₁ i - t) 0) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t₁, rfl⟩
      linarith [h1 t₁]
    linarith

private lemma sumLeast_mul_inv_le_varObj {N_U k : ℕ} (hN : 0 < N_U) (hk1 : 1 ≤ k)
    (hkN : k ≤ N_U) (Z : Fin N_U → ℝ) (t : ℝ) :
    t - (((k : ℝ) / (N_U : ℝ))⁻¹) * empExpect (fun i ↦ max (t - Z i) 0) ≤
      (1 / (k : ℝ)) * sumLeast k Z := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hN0 : (N_U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hCoeff : (((k : ℝ) / (N_U : ℝ))⁻¹) * empExpect (fun i ↦ max (t - Z i) 0) =
      (1 / (k : ℝ)) * ∑ j : Fin N_U, max (t - sortAsc Z j) 0 := by
    rw [empExpect_def, inv_div, ← Equiv.sum_comp (Tuple.sort Z) (fun i ↦ max (t - Z i) 0)]
    simp only [sortAsc, Function.comp_apply]
    field_simp [hk0, hN0]
  rw [hCoeff]
  let L := Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k)
  have hCardL : L.card = k := card_filter_lt hkN
  have hSumLe : ∑ j ∈ L, (t - sortAsc Z j) ≤ ∑ j : Fin N_U, max (t - sortAsc Z j) 0 := by
    calc ∑ j ∈ L, (t - sortAsc Z j)
        ≤ ∑ j ∈ L, max (t - sortAsc Z j) 0 := Finset.sum_le_sum fun j _ ↦ le_max_left _ _
      _ ≤ ∑ j : Fin N_U, max (t - sortAsc Z j) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ le_max_right _ _
  have hSumL : ∑ j ∈ L, (t - sortAsc Z j) = (k : ℝ) * t - sumLeast k Z := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hCardL, nsmul_eq_mul, sumLeast_def]
  rw [hSumL] at hSumLe
  have hDiv : ((k : ℝ) * t - sumLeast k Z) / (k : ℝ) ≤
      (1 / (k : ℝ)) * ∑ j : Fin N_U, max (t - sortAsc Z j) 0 := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hSumLe hkPos.le
  have hSplit : ((k : ℝ) * t - sumLeast k Z) / (k : ℝ) = t - (1 / (k : ℝ)) * sumLeast k Z := by
    field_simp [hk0]
  linarith

private lemma exists_var_attains_sumLeast {N_U k : ℕ} (hN : 0 < N_U) (hk1 : 1 ≤ k)
    (hkN : k ≤ N_U) (Z : Fin N_U → ℝ) :
    ∃ t : ℝ, t - (((k : ℝ) / (N_U : ℝ))⁻¹) * empExpect (fun i ↦ max (t - Z i) 0) =
      (1 / (k : ℝ)) * sumLeast k Z := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N_U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let idx : Fin N_U := ⟨k - 1, by omega⟩
  refine ⟨sortAsc Z idx, ?_⟩
  have hCoeff : (((k : ℝ) / (N_U : ℝ))⁻¹) * empExpect (fun i ↦ max (sortAsc Z idx - Z i) 0) =
      (1 / (k : ℝ)) * ∑ j : Fin N_U, max (sortAsc Z idx - sortAsc Z j) 0 := by
    rw [empExpect_def, inv_div,
      ← Equiv.sum_comp (Tuple.sort Z) (fun i ↦ max (sortAsc Z idx - Z i) 0)]
    simp only [sortAsc, Function.comp_apply]
    field_simp [hk0, hN0]
  rw [hCoeff]
  let L := Finset.univ.filter (fun j : Fin N_U ↦ j.1 < k)
  have hCardL : L.card = k := card_filter_lt hkN
  have hSplitSum : ∑ j : Fin N_U, max (sortAsc Z idx - sortAsc Z j) 0 =
      ∑ j ∈ L, max (sortAsc Z idx - sortAsc Z j) 0 +
      ∑ j ∈ Finset.univ \ L, max (sortAsc Z idx - sortAsc Z j) 0 :=
    (sum_sdiff_add_sum_inter_eq Finset.univ L _).symm.trans (by
      rw [Finset.univ_inter, add_comm])
  have hLow : ∑ j ∈ L, max (sortAsc Z idx - sortAsc Z j) 0 =
      (k : ℝ) * sortAsc Z idx - sumLeast k Z := by
    have hEq : ∑ j ∈ L, max (sortAsc Z idx - sortAsc Z j) 0 =
        ∑ j ∈ L, (sortAsc Z idx - sortAsc Z j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j.1 < k := (Finset.mem_filter.mp hj).2
      have hLe : sortAsc Z j ≤ sortAsc Z idx :=
        sortAsc_monotone Z (Fin.le_iff_val_le_val.mpr (by dsimp [idx]; omega))
      exact max_eq_left (sub_nonneg.mpr hLe)
    rw [hEq, Finset.sum_sub_distrib, Finset.sum_const, hCardL, nsmul_eq_mul, sumLeast_def]
  have hHigh : ∑ j ∈ Finset.univ \ L, max (sortAsc Z idx - sortAsc Z j) 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not : j ∉ L := (Finset.mem_sdiff.mp hj).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
    have hGe : sortAsc Z idx ≤ sortAsc Z j :=
      sortAsc_monotone Z (Fin.le_iff_val_le_val.mpr (by dsimp [idx]; omega))
    exact max_eq_right (sub_nonpos.mpr hGe)
  rw [hSplitSum, hLow, hHigh, add_zero]
  field_simp [hk0]
  ring

/-- Variational representation of the average of the smallest $k$ components of $Z$ as
$-\mathrm{CVaR}^{k/N_U}[-Z]$. -/
theorem avg_sumLeast_eq_negCvarNegReward {N_U k : ℕ} (hN : 0 < N_U) (hk1 : 1 ≤ k)
    (hkN : k ≤ N_U) (Z : Fin N_U → ℝ) :
    (1 / (k : ℝ)) * sumLeast k Z = negCvarNegReward ((k : ℝ) / (N_U : ℝ)) Z := by
  rw [negCvarNegReward]
  apply le_antisymm
  · obtain ⟨t₀, ht₀⟩ := exists_var_attains_sumLeast hN hk1 hkN Z
    rw [← ht₀]
    exact le_csSup ⟨(1 / (k : ℝ)) * sumLeast k Z, by
      rintro _ ⟨t, rfl⟩; exact sumLeast_mul_inv_le_varObj hN hk1 hkN Z t⟩ ⟨t₀, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact sumLeast_mul_inv_le_varObj hN hk1 hkN Z t

/-- **Lemma 1 (SLαQ via CVaR, `\label{lemma:generalization}`, Equation (5))**:
For a discretized quantile level $\bar{\alpha} = k / N_U$ with $k \in \{1, \dots, N_U\}$ and
$N_{\bar{\alpha}} = \lceil \bar{\alpha} N_U \rceil = k$, the normalized
$\mathrm{SL}\alpha\mathrm{Q}$ rate objective equals
$-\mathrm{CVaR}^{\bar{\alpha}}[-r(\boldsymbol{p}, \boldsymbol{\sigma}^2)]$ using the canonical
`ProbabilityTheory.cvar` on `terminalMeasure N_U`. -/
theorem slaq_eq_negCvarNegReward {N_U k : ℕ} (hN : 0 < N_U) (hk1 : 1 ≤ k) (hkN : k ≤ N_U)
    (p σSq : Fin N_U → ℝ) :
    let αBar : ℝ := (k : ℝ) / (N_U : ℝ)
    let NαBar : ℕ := Nat.ceil (αBar * N_U)
    (1 / (NαBar : ℝ)) * sumLeast NαBar (rateVec p σSq) =
      -cvarCost αBar (-rateVec p σSq) := by
  intro αBar NαBar
  have hN0 : (N_U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hMul : αBar * (N_U : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hN0
  have hCeil : NαBar = k := by
    dsimp [NαBar]
    rw [hMul, Nat.ceil_natCast]
  rw [hCeil, neg_cvarCost_neg_eq_negCvarNegReward hN]
  exact avg_sumLeast_eq_negCvarNegReward hN hk1 hkN (rateVec p σSq)

/-- Policy specialization of **Lemma 1 (`\label{lemma:generalization}`)**: when power is given by
a policy $p(\sigma^2)$ evaluated at $\sigma_i^2$, normalized $\mathrm{SL}\alpha\mathrm{Q}$ equals
$-\mathrm{CVaR}^{\bar{\alpha}}[-r(p(\sigma^2), \sigma^2)]$. -/
theorem slaq_policy_eq_negCvarNegReward {N_U k : ℕ} (hN : 0 < N_U) (hk1 : 1 ≤ k) (hkN : k ≤ N_U)
    (policy : ℝ → ℝ) (σSq : Fin N_U → ℝ) :
    let αBar : ℝ := (k : ℝ) / (N_U : ℝ)
    let NαBar : ℕ := Nat.ceil (αBar * N_U)
    (1 / (NαBar : ℝ)) * sumLeast NαBar (rateVec (fun i ↦ policy (σSq i)) σSq) =
      -cvarCost αBar (-rateVec (fun i ↦ policy (σSq i)) σSq) :=
  slaq_eq_negCvarNegReward hN hk1 hkN (fun i ↦ policy (σSq i)) σSq

/-! ### CVaR Primal Problem (Equation (6)), Concavity, and Equivalence with SLαQ -/

/-- Objective $t - \alpha^{-1}\mathbb{E}[(t - r(p(\sigma^2), \sigma^2))_+]$ of the
$\mathrm{CVaR}$-based primal resource allocation problem (Equation (6)). -/
noncomputable def cvarPrimalObj {N_U : ℕ} (α : ℝ) (σSq : Fin N_U → ℝ)
    (p : Fin N_U → ℝ) (t : ℝ) : ℝ :=
  t - α⁻¹ * empExpect fun i ↦ max (t - linkRate (p i) (σSq i)) 0

theorem cvarPrimalObj_def {N_U : ℕ} (α : ℝ) (σSq : Fin N_U → ℝ)
    (p : Fin N_U → ℝ) (t : ℝ) :
    cvarPrimalObj α σSq p t =
      t - α⁻¹ * empExpect fun i ↦ max (t - linkRate (p i) (σSq i)) 0 := by
  rw [cvarPrimalObj]

/-- Joint concavity of the CVaR primal objective (Section 2, Equation (6)): $(p, t) \mapsto
t - \alpha^{-1} \mathbb{E}[(t - r(p, \sigma^2))_+]$ is jointly concave on
$\{p \succeq 0\} \times \mathbb{R}$, so Problem (6) is a convex maximization problem. -/
theorem concaveOn_cvarPrimalObj {N_U : ℕ} {α : ℝ} (hα : 0 < α) {σSq : Fin N_U → ℝ}
    (hσ : ∀ i, 0 < σSq i) :
    ConcaveOn ℝ ({p : Fin N_U → ℝ | ∀ i, 0 ≤ p i} ×ˢ (Set.univ : Set ℝ))
      (fun pt : (Fin N_U → ℝ) × ℝ ↦ cvarPrimalObj α σSq pt.1 pt.2) := by
  refine ⟨Convex.prod (fun p₁ hp₁ p₂ hp₂ a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hp₁ i)) (mul_nonneg hb (hp₂ i))) convex_univ, ?_⟩
  rintro ⟨p₁, t₁⟩ ⟨hp₁, _⟩ ⟨p₂, t₂⟩ ⟨hp₂, _⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, cvarPrimalObj_def]
  have hTerm : ∀ i : Fin N_U,
      max ((a * t₁ + b * t₂) - linkRate (a * p₁ i + b * p₂ i) (σSq i)) 0 ≤
        a * max (t₁ - linkRate (p₁ i) (σSq i)) 0 +
          b * max (t₂ - linkRate (p₂ i) (σSq i)) 0 := by
    intro i
    have hRate := (concaveOn_linkRate (hσ i)).2 (hp₁ i) (hp₂ i) ha hb hab
    simp only [smul_eq_mul] at hRate
    have h1 : t₁ - linkRate (p₁ i) (σSq i) ≤ max (t₁ - linkRate (p₁ i) (σSq i)) 0 :=
      le_max_left _ _
    have h2 : t₂ - linkRate (p₂ i) (σSq i) ≤ max (t₂ - linkRate (p₂ i) (σSq i)) 0 :=
      le_max_left _ _
    have h3 : 0 ≤ max (t₁ - linkRate (p₁ i) (σSq i)) 0 := le_max_right _ _
    have h4 : 0 ≤ max (t₂ - linkRate (p₂ i) (σSq i)) 0 := le_max_right _ _
    refine max_le ?_ (add_nonneg (mul_nonneg ha h3) (mul_nonneg hb h4))
    nlinarith
  have hExp : empExpect (fun i ↦
      max ((a * t₁ + b * t₂) - linkRate ((a • p₁ + b • p₂) i) (σSq i)) 0) ≤
      a * empExpect (fun i ↦ max (t₁ - linkRate (p₁ i) (σSq i)) 0) +
        b * empExpect (fun i ↦ max (t₂ - linkRate (p₂ i) (σSq i)) 0) := by
    calc empExpect (fun i ↦
          max ((a * t₁ + b * t₂) - linkRate ((a • p₁ + b • p₂) i) (σSq i)) 0)
        ≤ empExpect (fun i ↦ a * max (t₁ - linkRate (p₁ i) (σSq i)) 0 +
            b * max (t₂ - linkRate (p₂ i) (σSq i)) 0) := empExpect_mono hTerm
      _ = a * empExpect (fun i ↦ max (t₁ - linkRate (p₁ i) (σSq i)) 0) +
          b * empExpect (fun i ↦ max (t₂ - linkRate (p₂ i) (σSq i)) 0) := by
          rw [empExpect_add, empExpect_smul, empExpect_smul]
  nlinarith [inv_pos.mpr hα]

/-- Primal feasibility predicate for Equation (6): $p \ge 0$ and
$\mathbb{E}[p(\sigma^2)] \le \bar{P}_0 = P_0 / N_U$. -/
def cvarPrimalFeasible {N_U : ℕ} (P₀ : ℝ) (p : Fin N_U → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ empExpect p ≤ P₀ / (N_U : ℝ)

theorem cvarPrimalFeasible_def {N_U : ℕ} (P₀ : ℝ) (p : Fin N_U → ℝ) :
    cvarPrimalFeasible P₀ p ↔ (∀ i, 0 ≤ p i) ∧ empExpect p ≤ P₀ / (N_U : ℝ) := by
  rw [cvarPrimalFeasible]

theorem cvarPrimalFeasible_iff_slaqFeasible {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ)
    (p : Fin N_U → ℝ) :
    cvarPrimalFeasible P₀ p ↔ slaqFeasible P₀ p := by
  have hNPos : (0 : ℝ) < N_U := Nat.cast_pos.mpr hN
  have hN0 : (N_U : ℝ) ≠ 0 := hNPos.ne'
  simp only [cvarPrimalFeasible, slaqFeasible, empExpect_def, and_congr_right_iff]
  intro _
  constructor
  · intro h
    have hMul := mul_le_mul_of_nonneg_left h hNPos.le
    have hL : (N_U : ℝ) * ((1 / (N_U : ℝ)) * ∑ i : Fin N_U, p i) = ∑ i : Fin N_U, p i := by
      field_simp [hN0]
    have hR : (N_U : ℝ) * (P₀ / (N_U : ℝ)) = P₀ := by field_simp [hN0]
    linarith
  · intro h
    have hDiv := div_le_div_of_nonneg_right h hNPos.le
    simpa [one_div, inv_mul_eq_div] using hDiv

/-- Optimal value $P_R^*$ of the $\mathrm{CVaR}$-based primal resource allocation problem
(Equation (6)). -/
noncomputable def cvarPrimalOptimalValue {N_U : ℕ} (P₀ α : ℝ) (σSq : Fin N_U → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), cvarPrimalFeasible P₀ p ∧
    v = cvarPrimalObj α σSq p t }

theorem cvarPrimalOptimalValue_def {N_U : ℕ} (P₀ α : ℝ) (σSq : Fin N_U → ℝ) :
    cvarPrimalOptimalValue P₀ α σSq =
      sSup { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), cvarPrimalFeasible P₀ p ∧
        v = cvarPrimalObj α σSq p t } := by
  rw [cvarPrimalOptimalValue]

/-- Exact equivalence between the deterministic $\mathrm{SL}\alpha\mathrm{Q}$ optimal value
$P_N^*$ (Equation (2)) and the $\mathrm{CVaR}$ primal optimal value $P_R^*$ (Equation (6)) at
discretized $\bar{\alpha} = k/N_U$: $P_N^* = N_{\bar{\alpha}} P_R^*$. -/
theorem slaqOptimalValue_eq_mul_cvarPrimalOptimalValue {N_U k : ℕ} (hN : 0 < N_U)
    (hk1 : 1 ≤ k) (hkN : k ≤ N_U) {P₀ : ℝ} (hP : 0 ≤ P₀) {σSq : Fin N_U → ℝ}
    (hσ : ∀ i, 0 < σSq i) :
    let αBar : ℝ := (k : ℝ) / (N_U : ℝ)
    let NαBar : ℕ := Nat.ceil (αBar * N_U)
    slaqOptimalValue P₀ αBar σSq = (NαBar : ℝ) * cvarPrimalOptimalValue P₀ αBar σSq := by
  intro αBar NαBar
  have hN0 : (N_U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hMul : αBar * (N_U : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hN0
  have hCeil : Nat.ceil (αBar * (N_U : ℝ)) = k := by
    rw [hMul, Nat.ceil_natCast]
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := hkPos.ne'
  have hBddSlaq : BddAbove { v : ℝ | ∃ p : Fin N_U → ℝ, slaqFeasible P₀ p ∧
      v = sumLeast k (rateVec p σSq) } := by
    have h := slaqOptimalValue_bddAbove (P₀ := P₀) (α := αBar) hσ
    rwa [hCeil] at h
  have hBddCvar : BddAbove { u : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ),
      cvarPrimalFeasible P₀ p ∧ u = cvarPrimalObj αBar σSq p t } := by
    obtain ⟨B, hB⟩ := hBddSlaq
    refine ⟨(1 / (k : ℝ)) * B, ?_⟩
    rintro u ⟨p, t, hp, rfl⟩
    have h1 : cvarPrimalObj αBar σSq p t ≤ (1 / (k : ℝ)) * sumLeast k (rateVec p σSq) :=
      sumLeast_mul_inv_le_varObj hN hk1 hkN (rateVec p σSq) t
    have h2 : sumLeast k (rateVec p σSq) ≤ B :=
      hB ⟨p, (cvarPrimalFeasible_iff_slaqFeasible hN P₀ p).mp hp, rfl⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hNonemptySlaq : { v : ℝ | ∃ p : Fin N_U → ℝ, slaqFeasible P₀ p ∧
      v = sumLeast k (rateVec p σSq) }.Nonempty :=
    ⟨sumLeast k (rateVec (fun _ ↦ 0) σSq), ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, by simpa using hP⟩, rfl⟩⟩
  have hNonemptyCvar : { u : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ),
      cvarPrimalFeasible P₀ p ∧ u = cvarPrimalObj αBar σSq p t }.Nonempty :=
    ⟨cvarPrimalObj αBar σSq (fun _ ↦ 0) 0,
      ⟨fun _ ↦ 0, 0, (cvarPrimalFeasible_iff_slaqFeasible hN P₀ _).mpr
        ⟨fun _ ↦ le_rfl, by simpa using hP⟩, rfl⟩⟩
  dsimp only [NαBar, slaqOptimalValue, cvarPrimalOptimalValue]
  rw [hCeil]
  apply le_antisymm
  · refine csSup_le hNonemptySlaq ?_
    rintro v ⟨p, hp, rfl⟩
    obtain ⟨t₀, ht₀⟩ := exists_var_attains_sumLeast hN hk1 hkN (rateVec p σSq)
    have hMem : cvarPrimalObj αBar σSq p t₀ ∈ { u : ℝ | ∃ (p' : Fin N_U → ℝ) (t' : ℝ),
        cvarPrimalFeasible P₀ p' ∧ u = cvarPrimalObj αBar σSq p' t' } :=
      ⟨p, t₀, (cvarPrimalFeasible_iff_slaqFeasible hN P₀ p).mpr hp, rfl⟩
    have hLe : cvarPrimalObj αBar σSq p t₀ ≤ sSup _ := le_csSup hBddCvar hMem
    have hEq : sumLeast k (rateVec p σSq) = (k : ℝ) * cvarPrimalObj αBar σSq p t₀ := by
      have : cvarPrimalObj αBar σSq p t₀ = (1 / (k : ℝ)) * sumLeast k (rateVec p σSq) := ht₀
      rw [this]
      field_simp [hk0]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hLe hkPos.le
  · have hDiv : sSup { u : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ),
        cvarPrimalFeasible P₀ p ∧ u = cvarPrimalObj αBar σSq p t } ≤
        (1 / (k : ℝ)) * sSup { v : ℝ | ∃ p : Fin N_U → ℝ, slaqFeasible P₀ p ∧
          v = sumLeast k (rateVec p σSq) } := by
      refine csSup_le hNonemptyCvar ?_
      rintro u ⟨p, t, hp, rfl⟩
      have h1 : cvarPrimalObj αBar σSq p t ≤ (1 / (k : ℝ)) * sumLeast k (rateVec p σSq) :=
        sumLeast_mul_inv_le_varObj hN hk1 hkN (rateVec p σSq) t
      have h2 : sumLeast k (rateVec p σSq) ≤ sSup _ :=
        le_csSup hBddSlaq ⟨p, (cvarPrimalFeasible_iff_slaqFeasible hN P₀ p).mp hp, rfl⟩
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (k : ℝ) * sSup _
        ≤ (k : ℝ) * ((1 / (k : ℝ)) * sSup _) := mul_le_mul_of_nonneg_left hDiv hkPos.le
      _ = sSup _ := by field_simp [hk0]

end Papers.arxiv_2507_10838
