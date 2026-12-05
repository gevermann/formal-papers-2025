module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.PrimalCorollaries
public import Papers.arxiv_2503_04226.DualCorollaries

import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Convex Farkas Characterizations for Linear Infinite Systems

This module formalizes Section 4 of Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and
Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria*
(`arXiv:2503.04226v1`), specializing the primal and dual closedness characterizations of convex
Farkas-type consequence relations to linear infinite two-sided inequality systems
$\{\alpha_t \le \langle a'_t, x\rangle \le \beta_t,\; t \in T;\; x \in C\}$ on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

Given an arbitrary index type $T$, a family of weak$^\star$-continuous linear functionals
$a' : T \to \mathrm{WeakDual}\,\mathbb{R}\,X$, interval bounds $\alpha, \beta : T \to \mathbb{R}$,
a subset $C \subseteq X$, and an objective $f : X \to \overline{\mathbb{R}}$, we model the operator
$\mathbb{A} : X \to \mathbb{R}^T$ by `LocallyConvex.evalFamilyCLM a'`, identify
$(\mathbb{R}^T)' \cong \mathbb{R}^{(T)}$ via `LocallyConvex.finsuppWeakDualEquiv T`, evaluate the
support function and barrier cone of $D = \prod_{t \in T} [\alpha_t, \beta_t]$, relate the dual
constraint image $\Lambda$ to the second moment cone $N$, and establish the primal, reduced-primal,
dual, and stable dual closedness characterizations along with genuine-carrier counterexamples for
all three statement discrepancies in Section 4.

## Main declarations

- `Papers.arxiv_2503_04226.LinearInfinitePrimal`,
  `Papers.arxiv_2503_04226.preimage_evalFamilyCLM_pi_Icc`,
  `Papers.arxiv_2503_04226.linearInfinitePrimal_iff_farkasPrimal`: primal consequence relation
  for linear infinite interval systems and its operator-preimage equivalence.
- `Papers.arxiv_2503_04226.supportFun_linearInfiniteBox`,
  `Papers.arxiv_2503_04226.barrierCone_linearInfiniteBox_eq_univ`,
  `Papers.arxiv_2503_04226.weakDualMap_evalFamilyCLM_eq_sum_posPart_sub_negPart`,
  `Papers.arxiv_2503_04226.dualSetLambda_evalFamilyCLM_pi_Icc`,
  `Papers.arxiv_2503_04226.dualSetLambda_evalFamilyCLM_pi_Icc_eq_posPart_add_negPart`: explicit
  support function, whole-space barrier cone, transpose decomposition, and representations of
  $\Lambda$ for $\prod_{t \in T} [\alpha_t, \beta_t]$.
- `Papers.arxiv_2503_04226.secondMomentCone`,
  `Papers.arxiv_2503_04226.mem_secondMomentCone_iff_exists_finsupp`,
  `Papers.arxiv_2503_04226.dualSetLambda_subset_secondMomentCone`,
  `Papers.arxiv_2503_04226.secondMomentGenerators_subset_dualSetLambda`,
  `Papers.arxiv_2503_04226.secondMomentCone_subset_dualSetLambda_add_ray`,
  `Papers.arxiv_2503_04226.dualSetLambda_add_ray_eq_secondMomentCone_add_ray`: the second moment
  cone $N$, its nonnegative finitely supported representation, and the sandwich chain
  $\Lambda \subseteq N \subseteq \Lambda + \{0_{X'}\} \times \mathbb{R}_+ =
  N + \{0_{X'}\} \times \mathbb{R}_+$.
- `Papers.arxiv_2503_04226.LinearInfiniteDual`,
  `Papers.arxiv_2503_04226.linearInfinite_farkas_iff_primalClosedness`,
  `Papers.arxiv_2503_04226.linearInfinite_farkas_iff_primalClosedness_add_neg`,
  `Papers.arxiv_2503_04226.exists_counterexample_cor7_printed_sign`: full dual Farkas certificate,
  repaired first primal closedness characterization, and genuine-carrier counterexample to the
  printed sign.
- `Papers.arxiv_2503_04226.LinearInfiniteSimpleDual`,
  `Papers.arxiv_2503_04226.linearInfinite_simpleFarkas_iff_primalClosedness0`,
  `Papers.arxiv_2503_04226.exists_counterexample_cor8_forall_univ`: reduced dual Farkas
  certificate on $C$, repaired second primal closedness characterization, and genuine-carrier
  counterexample to quantifying over $X$.
- `Papers.arxiv_2503_04226.linearInfiniteConeK`,
  `Papers.arxiv_2503_04226.linearInfinite_farkas_iff_dualClosedness`,
  `Papers.arxiv_2503_04226.linearInfinite_stableFarkas_iff_isClosed`,
  `Papers.arxiv_2503_04226.exists_counterexample_cor10_separate_quantifiers`: dual cone
  $\widetilde{K}$, weak$^\star$-closedness-regarding characterization, uniform stable Farkas
  characterization, and genuine-carrier counterexample to separate quantification.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 4,
lines 2056–2286):

- Equation `(7)` (`\label{7}`, lines 2059–2082): `LinearInfinitePrimal`,
  `preimage_evalFamilyCLM_pi_Icc`, `linearInfinitePrimal_iff_farkasPrimal`.
- Remark 4.1 (`\label{rem4.1}`, lines 2084–2112): `supportFun_linearInfiniteBox`,
  `barrierCone_linearInfiniteBox_eq_univ`, `weakDualMap_evalFamilyCLM_eq_sum_posPart_sub_negPart`,
  `dualSetLambda_evalFamilyCLM_pi_Icc`,
  `dualSetLambda_evalFamilyCLM_pi_Icc_eq_posPart_add_negPart`.
- Equation `(11)` (`\label{11}`, lines 2114–2129): `secondMomentCone`,
  `mem_secondMomentCone_iff_exists_finsupp`.
- Proposition 4.2 (`\label{prop42}`, lines 2131–2176):
  `dualSetLambda_subset_secondMomentCone`, `secondMomentGenerators_subset_dualSetLambda`,
  `secondMomentCone_subset_dualSetLambda_add_ray`,
  `dualSetLambda_add_ray_eq_secondMomentCone_add_ray`.
- Equation `(8)` & Corollary 7 (`\label{8}`, lines 2178–2206):
  `LinearInfiniteDual`, `linearInfiniteDual_iff_farkasDual`,
  `linearInfiniteDual_imp_linearInfinitePrimal`, `linearInfinite_farkas_iff_primalClosedness`,
  `linearInfinite_farkas_iff_primalClosedness_add_neg`, `exists_counterexample_cor7_printed_sign`.
- Equation `(9)` & Corollary 8 (`\label{9}`, lines 2208–2229):
  `LinearInfiniteSimpleDual`, `linearInfiniteSimpleDual_iff_farkasSimpleDual`,
  `linearInfiniteSimpleDual_imp_linearInfinitePrimal`,
  `linearInfinite_simpleFarkas_iff_primalClosedness0`, `exists_counterexample_cor8_forall_univ`.
- Dual cone $\widetilde{K}$ & Corollary 9 (`\label{Cor9}`, lines 2231–2254):
  `linearInfiniteConeK`, `linearInfiniteConeK_eq_dualConeK`,
  `linearInfinite_farkas_iff_dualClosedness`.
- Corollary 10 (`\label{Cor10}`, lines 2256–2286): `LinearInfiniteStablePrimalAt`,
  `LinearInfiniteStableDualAt`, `linearInfinite_stableFarkas_at_iff_isClosedRegarding`,
  `linearInfinite_stableFarkas_iff_isClosed`,
  `exists_counterexample_cor10_separate_quantifiers`.

## Formalization notes

- **Corollary 7 (`\label{Cor7}`, `DGV_25_3_3.tex:2194–2206`)**: Specializing
  $\mathcal{F} = \bigcup_{x \in C}\{(x, \mathbb{A}x, 0)\} + \bigcup_{v \in \mathrm{dom}\,f}
  \{(-v, 0_Y, f(v))\} + \{0_X\} \times (-D) \times \mathbb{R}_+$ from Theorem 1 to
  $D = \prod_{t \in T} [\alpha_t, \beta_t]$ yields $-\{0_X\} \times \prod_{t \in T}
  [\alpha_t, \beta_t] \times \mathbb{R}_-$ (matching the minus sign in Corollary 8, line 2225),
  whereas line 2201 prints $+\{0_X\} \times \prod_{t \in T} [\alpha_t, \beta_t] \times
  \mathbb{R}_-$. With $+$, $(0_X, 0_T, -1)$ already lies in the cone whenever $0 \in C$,
  $0 \in \mathrm{dom}\,f$ with $f(0) = 0$, and $0 \in D$, making closedness regarding
  $\{(0_X, 0_T, -1)\}$ automatic even when Farkas duality fails
  (`exists_counterexample_cor7_printed_sign`). We prove the sharp repaired characterizations in
  `linearInfinite_farkas_iff_primalClosedness` and
  `linearInfinite_farkas_iff_primalClosedness_add_neg`.
- **Equation `(9)` and Corollary 8 (`\label{9}`, `DGV_25_3_3.tex:2208–2229`)**:
  Specializing $(\mathcal{B}_0)$ (`\label{2.0}`, line 1377) requires the inequality in `(9)` to
  hold for all $x \in C$, whereas line 2213 prints $\forall x \in X$. On $X = \mathbb{R}$,
  $C = [1, +\infty)$, $a'_t = 0$, $\alpha_t = \beta_t = 0$, and $f(x) = x$, all hypotheses of
  Corollary 8 and closedness regarding $\{(0_T, -1)\}$ hold while `(9)` with $\forall x \in X$
  fails at $x = -1$ (`exists_counterexample_cor8_forall_univ`). We define
  `LinearInfiniteSimpleDual` with $\forall x \in C$ and prove the sharp equivalence in
  `linearInfinite_simpleFarkas_iff_primalClosedness0`.
- **Corollary 10 (`\label{Cor10}`, `DGV_25_3_3.tex:2256–2286`)**: Inheriting the quantifier
  placement of Proposition 2, $(\mathcal{A}_5)$ places
  $\forall (x', r) \in X' \times \mathbb{R}$ inside $(\mathcal{A}_5)$ (and line 2272 writes
  $\mathrm{dom}(f^\ast - x')$ for $\mathrm{dom}\,f^\ast - x'$). Separately quantifying
  $(\mathcal{A}_5)$ and $(\mathcal{B}_7)$ makes both statements false whenever a feasible point in
  $\mathrm{dom}\,f$ exists (`exists_counterexample_cor10_separate_quantifiers`). We prove the
  intended uniform equivalence $\forall (x', r),\, [(\mathcal{A}_5^{x', r}) \iff
  (\mathcal{B}_7^{x', r})]$ in `linearInfinite_stableFarkas_iff_isClosed`.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Internal algebraic, extended-real, and set helpers -/

section Helpers

private lemma posPart_sub_negPart (c : ℝ) : max c 0 - max (-c) 0 = c := by
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), sub_zero]
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), zero_sub, neg_neg]

private lemma mul_le_posPart_mul_sub_negPart_mul {c a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    c * s ≤ max c 0 * b - max (-c) 0 * a := by
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hsb hc
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), zero_mul, zero_sub, neg_mul, neg_neg]
    exact mul_le_mul_of_nonpos_left has hc

private lemma ereal_add_coe_le_coe_iff (z : EReal) (r s : ℝ) :
    z + (r : EReal) ≤ (s : EReal) ↔ z ≤ ((s - r : ℝ) : EReal) := by
  cases z with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot r), top_le_iff, top_le_iff]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top s), fun h ↦ absurd h (EReal.coe_ne_top (s - r))⟩
  | coe t =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_add_coe_le_zero_iff (z : EReal) (r : ℝ) :
    z + (r : EReal) ≤ 0 ↔ z ≤ ((-r : ℝ) : EReal) := by
  simpa using ereal_add_coe_le_coe_iff z r 0

private lemma ereal_coe_le_add_coe_imp_nonneg {z : EReal} {a b : ℝ} (hab : b ≤ a)
    (hle : (a : EReal) ≤ z + (b : EReal)) :
    (0 : EReal) ≤ z := by
  cases z with
  | bot =>
    rw [EReal.bot_add] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe a))
  | top => exact le_top
  | coe t =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact EReal.coe_nonneg.mpr (by linarith)

private lemma neg_zero_prod_prod_Iic_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : Set Y) :
    -(({(0 : X)} : Set X) ×ˢ D ×ˢ Set.Iic (0 : ℝ)) =
      ({(0 : X)} : Set X) ×ˢ (-D) ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨x, y, r⟩
  simp only [Set.mem_neg, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic, Set.mem_Ici,
    Prod.fst_neg, Prod.snd_neg, neg_eq_zero, neg_nonpos]

private lemma neg_prod_Iic_eq {Y : Type*} [AddCommGroup Y] (D : Set Y) :
    -(D ×ˢ Set.Iic (0 : ℝ)) = (-D) ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨y, r⟩
  simp only [Set.mem_neg, Set.mem_prod, Set.mem_Iic, Set.mem_Ici, Prod.fst_neg, Prod.snd_neg,
    neg_nonpos]

private lemma mem_sub_singleton_iff_add {G : Type*} [AddCommGroup G] {S : Set G} {a b : G} :
    a ∈ S - {b} ↔ a + b ∈ S := by
  rw [Set.mem_sub]
  constructor
  · rintro ⟨s, hs, w, hw, rfl⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    simpa [sub_add_cancel] using hs
  · intro h
    exact ⟨a + b, h, b, Set.mem_singleton b, add_sub_cancel_right a b⟩

private lemma zero_prod_Ici_add_self {Z : Type*} [AddCommGroup Z] :
    (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) +
      (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) =
      ({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z₁, r₁⟩, ⟨rfl : z₁ = 0, hr₁ : 0 ≤ r₁⟩, ⟨z₂, r₂⟩, ⟨rfl : z₂ = 0, hr₂ : 0 ≤ r₂⟩, rfl⟩
    exact ⟨by simp, add_nonneg hr₁ hr₂⟩
  · rintro ⟨z, r⟩ ⟨rfl : z = 0, hr : 0 ≤ r⟩
    have hzr : ((0 : Z), r) ∈ (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) := ⟨rfl, hr⟩
    have h0 : ((0 : Z), (0 : ℝ)) ∈ (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) := ⟨rfl, le_rfl⟩
    simpa using Set.add_mem_add hzr h0

private lemma weakDual_sum_apply {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (s : Finset T) (c : T → ℝ) (a' : T → WeakDual ℝ X) (x : X) :
    (∑ t ∈ s, c t • a' t) x = ∑ t ∈ s, c t * a' t x := by
  change WeakDual.toStrongDual (∑ t ∈ s, c t • a' t) x = _
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  rfl

private lemma convex_parabola : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.2 + b * p₂.2
  have hp₁' : p₁.1 ^ 2 ≤ p₁.2 := hp₁
  have hp₂' : p₂.1 ^ 2 ≤ p₂.2 := hp₂
  have hid : a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
      a * b * (p₁.1 - p₂.1) ^ 2 := by
    linear_combination (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) * hab.symm
  have hsq : 0 ≤ a * b * (p₁.1 - p₂.1) ^ 2 := by positivity
  have ha₁ : a * p₁.1 ^ 2 ≤ a * p₁.2 := mul_le_mul_of_nonneg_left hp₁' ha
  have hb₂ : b * p₂.1 ^ 2 ≤ b * p₂.2 := mul_le_mul_of_nonneg_left hp₂' hb
  linarith

private lemma not_supportFun_parabola_nonpos_of_fst_neg_one
    (v' : WeakDual ℝ (ℝ × ℝ)) (hv10 : v' (1, 0) = -1) :
    ¬ supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) {p : ℝ × ℝ | p.1 ^ 2 ≤
      p.2} v' ≤ 0 := by
  intro hle
  let b : ℝ := v' (0, 1)
  let d : ℝ := |b| + 2
  have hd_pos : 0 < d := by positivity
  let t : ℝ := d⁻¹
  have htC : (-t, t ^ 2) ∈ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
    change (-t) ^ 2 ≤ t ^ 2
    ring_nf
    exact le_rfl
  have hleC := (le_supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) htC v').trans hle
  rw [TauCeti.weakDualPairing_flip_apply] at hleC
  have hdecomp : ((-t, t ^ 2) : ℝ × ℝ) =
      (-t) • ((1 : ℝ), (0 : ℝ)) + (t ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hv_eval : v' (-t, t ^ 2) = t + t ^ 2 * b := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv10]
    ring
  have hv_nonpos : t + t ^ 2 * b ≤ 0 := by
    rw [← hv_eval]
    exact EReal.coe_nonpos.mp hleC
  have hmul_nonpos : d ^ 2 * (t + t ^ 2 * b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hv_nonpos
  have hmul_eq : d ^ 2 * (t + t ^ 2 * b) = d + b := by
    dsimp only [t]
    field_simp [hd_pos.ne']
  rw [hmul_eq] at hmul_nonpos
  linarith [neg_abs_le b]

end Helpers

/-! ### Linear infinite system setup, support functions, and dual constraint image $\Lambda$ -/

section SetupAndRemark

variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The primal Farkas consequence relation for a linear infinite two-sided inequality system:
every $x \in C$ satisfying $\alpha_t \le \langle a'_t, x\rangle \le \beta_t$ for all $t \in T$
satisfies $0 \le f(x)$. -/
def LinearInfinitePrimal (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X) (f : X → EReal) :
    Prop :=
  ∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → (0 : EReal) ≤ f x

/-- Definitional unfolding of `LinearInfinitePrimal`. -/
theorem linearInfinitePrimal_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) :
    LinearInfinitePrimal a' α β C f =
      (∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → (0 : EReal) ≤ f x) := by rfl

@[simp, grind =]
theorem linearInfinitePrimal_iff {a' : T → WeakDual ℝ X} {α β : T → ℝ} {C : Set X}
    {f : X → EReal} :
    LinearInfinitePrimal a' α β C f ↔
      ∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → (0 : EReal) ≤ f x := by rfl

/-- The preimage of the product box $\prod_{t \in T} [\alpha_t, \beta_t]$ under
`LocallyConvex.evalFamilyCLM a'` is the solution set of the two-sided linear infinite system
$\alpha_t \le \langle a'_t, x\rangle \le \beta_t$. -/
theorem preimage_evalFamilyCLM_pi_Icc (a' : T → WeakDual ℝ X) (α β : T → ℝ) :
    (LocallyConvex.evalFamilyCLM a') ⁻¹' (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) =
      {x : X | ∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
    LocallyConvex.evalFamilyCLM_apply, Set.mem_ofPred_eq]

/-- Identification of `LinearInfinitePrimal` with `FarkasPrimal` for the evaluation operator
`LocallyConvex.evalFamilyCLM a'` and product box $\prod_{t \in T} [\alpha_t, \beta_t]$. -/
theorem linearInfinitePrimal_iff_farkasPrimal (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) :
    LinearInfinitePrimal a' α β C f ↔
      FarkasPrimal (LocallyConvex.evalFamilyCLM a') C
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) f := by
  rw [linearInfinitePrimal_iff, farkasPrimal_iff, preimage_evalFamilyCLM_pi_Icc]
  constructor
  · rintro h x ⟨hxC, hbox⟩
    exact h x hxC hbox
  · intro h x hxC hbox
    exact h x ⟨hxC, hbox⟩

/-- Closed-form support function of a nonempty Tychonoff product box
$D = \prod_{t \in T} [\alpha_t, \beta_t]$ on `WeakDual ℝ (T → ℝ)` under
`LocallyConvex.finsuppWeakDualEquiv T`. -/
theorem supportFun_linearInfiniteBox {α β : T → ℝ} (hαβ : ∀ t, α t ≤ β t) (lam : T →₀ ℝ) :
    supportFun ((TauCeti.weakDualPairing ℝ (T → ℝ)).flip)
      (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t))
      (LocallyConvex.finsuppWeakDualEquiv T lam) =
      ((∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) : ℝ) : EReal) :=
  LocallyConvex.supportFun_weakDualPairing_pi_Icc hαβ lam

/-- Because the Tychonoff product $\prod_{t \in T} [\alpha_t, \beta_t]$ is compact, its barrier
cone in `WeakDual ℝ (T → ℝ)` equals the whole dual space. -/
theorem barrierCone_linearInfiniteBox_eq_univ {α β : T → ℝ} (hαβ : ∀ t, α t ≤ β t) :
    barrierCone ((TauCeti.weakDualPairing ℝ (T → ℝ)).flip)
      (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) =
      Set.univ := by
  ext y'
  simp only [Set.mem_univ, iff_true, mem_barrierCone_iff]
  let lam : T →₀ ℝ := (LocallyConvex.finsuppWeakDualEquiv T).symm y'
  have hy' : y' = LocallyConvex.finsuppWeakDualEquiv T lam :=
    ((LocallyConvex.finsuppWeakDualEquiv T).apply_symm_apply y').symm
  rw [hy', supportFun_linearInfiniteBox hαβ lam]
  exact EReal.coe_ne_top _

/-- Positive- and negative-part expansion of the weak$^\star$ transpose
`(LocallyConvex.evalFamilyCLM a').weakDualMap` on `LocallyConvex.finsuppWeakDualEquiv T lam`. -/
theorem weakDualMap_evalFamilyCLM_eq_sum_posPart_sub_negPart (a' : T → WeakDual ℝ X)
    (lam : T →₀ ℝ) :
    (LocallyConvex.evalFamilyCLM a').weakDualMap (LocallyConvex.finsuppWeakDualEquiv T lam) =
      ∑ t ∈ lam.support, (max (lam t) 0 • a' t - max (-lam t) 0 • a' t) := by
  rw [LocallyConvex.weakDualMap_evalFamilyCLM_finsupp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← sub_smul, posPart_sub_negPart]

/-- Explicit representation of the dual constraint image $\Lambda$ for
$\mathbb{A} = \mathrm{evalFamilyCLM}\,a'$ and $D = \prod_{t \in T} [\alpha_t, \beta_t]$ indexed by
finitely supported multipliers $\lambda \in \mathbb{R}^{(T)}$. -/
theorem dualSetLambda_evalFamilyCLM_pi_Icc (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) :
    dualSetLambda (LocallyConvex.evalFamilyCLM a')
      (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) =
      {p : WeakDual ℝ X × ℝ | ∃ lam : T →₀ ℝ,
        p = (∑ t ∈ lam.support, lam t • a' t,
          ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t))} := by
  ext ⟨w', r⟩
  rw [mem_dualSetLambda_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y', rfl, hsup⟩
    let lam : T →₀ ℝ := (LocallyConvex.finsuppWeakDualEquiv T).symm y'
    have hy' : y' = LocallyConvex.finsuppWeakDualEquiv T lam :=
      ((LocallyConvex.finsuppWeakDualEquiv T).apply_symm_apply y').symm
    rw [hy', LocallyConvex.weakDualMap_evalFamilyCLM_finsupp]
    rw [hy', supportFun_linearInfiniteBox hαβ lam] at hsup
    refine ⟨lam, ?_⟩
    ext
    · rfl
    · exact (EReal.coe_eq_coe_iff.mp hsup).symm
  · rintro ⟨lam, hpair⟩
    refine ⟨LocallyConvex.finsuppWeakDualEquiv T lam, ?_, ?_⟩
    · rw [LocallyConvex.weakDualMap_evalFamilyCLM_finsupp]
      exact congr_arg Prod.fst hpair
    · rw [supportFun_linearInfiniteBox hαβ lam]
      exact EReal.coe_eq_coe_iff.mpr (congr_arg Prod.snd hpair).symm

/-- Split generator representation of $\Lambda$ as finite sums of
$\lambda_t^+(a'_t, \beta_t) + \lambda_t^-(-a'_t, -\alpha_t)$ over $\lambda \in \mathbb{R}^{(T)}$. -/
theorem dualSetLambda_evalFamilyCLM_pi_Icc_eq_posPart_add_negPart (a' : T → WeakDual ℝ X)
    {α β : T → ℝ} (hαβ : ∀ t, α t ≤ β t) :
    dualSetLambda (LocallyConvex.evalFamilyCLM a')
      (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) =
      {p : WeakDual ℝ X × ℝ | ∃ lam : T →₀ ℝ,
        p = (∑ t ∈ lam.support, max (lam t) 0 • (a' t, β t)) +
          (∑ t ∈ lam.support, max (-lam t) 0 • (-a' t, -α t))} := by
  rw [dualSetLambda_evalFamilyCLM_pi_Icc a' hαβ]
  ext p
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun lam ↦ ?_
  have hsum :
      (∑ t ∈ lam.support, max (lam t) 0 • (a' t, β t)) +
        (∑ t ∈ lam.support, max (-lam t) 0 • (-a' t, -α t)) =
      (∑ t ∈ lam.support, lam t • a' t,
        ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t)) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ t ∈ lam.support,
        max (lam t) 0 • (a' t, β t) + max (-lam t) 0 • (-a' t, -α t) =
          (lam t • a' t, max (lam t) 0 * β t - max (-lam t) 0 * α t) := by
      intro t _
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_neg, ← sub_eq_add_neg, ← sub_smul,
          posPart_sub_negPart]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_neg, ← sub_eq_add_neg]
    rw [Finset.sum_congr rfl hterm]
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [hsum]

end SetupAndRemark

/-! ### Second moment cone $N$ and relationship between $N$ and $\Lambda$ -/

section SecondMomentCone

variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The second moment cone $N := \mathrm{cone}(\{(a'_t, \beta_t) : t \in T\} \cup
\{(-a'_t, -\alpha_t) : t \in T\}) \subseteq \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ of
the two-sided linear infinite system $\alpha_t \le \langle a'_t, x\rangle \le \beta_t$. -/
noncomputable def secondMomentCone (a' : T → WeakDual ℝ X) (α β : T → ℝ) :
    Set (WeakDual ℝ X × ℝ) :=
  (PointedCone.hull ℝ
    ((Set.range fun t : T ↦ (a' t, β t)) ∪ (Set.range fun t : T ↦ (-a' t, -α t))) :
      Set (WeakDual ℝ X × ℝ))

/-- Definitional unfolding of `secondMomentCone`. -/
theorem secondMomentCone_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) :
    secondMomentCone a' α β =
      (PointedCone.hull ℝ
        ((Set.range fun t : T ↦ (a' t, β t)) ∪ (Set.range fun t : T ↦ (-a' t, -α t))) :
          Set (WeakDual ℝ X × ℝ)) := by rfl

/-- The origin belongs to `secondMomentCone a' α β`. -/
theorem zero_mem_secondMomentCone (a' : T → WeakDual ℝ X) (α β : T → ℝ) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ secondMomentCone a' α β := by
  rw [secondMomentCone_def]
  exact zero_mem _

/-- Closure of `secondMomentCone a' α β` under vector addition. -/
theorem add_mem_secondMomentCone {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {p₁ p₂ : WeakDual ℝ X × ℝ}
    (hp₁ : p₁ ∈ secondMomentCone a' α β) (hp₂ : p₂ ∈ secondMomentCone a' α β) :
    p₁ + p₂ ∈ secondMomentCone a' α β := by
  rw [secondMomentCone_def] at hp₁ hp₂ ⊢
  exact add_mem hp₁ hp₂

/-- Closure of `secondMomentCone a' α β` under nonnegative real scalar multiplication. -/
theorem smul_mem_secondMomentCone {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {c : ℝ} {p : WeakDual ℝ X × ℝ} (hc : 0 ≤ c) (hp : p ∈ secondMomentCone a' α β) :
    c • p ∈ secondMomentCone a' α β := by
  rw [secondMomentCone_def] at hp ⊢
  exact Submodule.smul_mem _ (⟨c, hc⟩ : NNReal) hp

/-- Convexity of `secondMomentCone a' α β`. -/
theorem convex_secondMomentCone (a' : T → WeakDual ℝ X) (α β : T → ℝ) :
    Convex ℝ (secondMomentCone a' α β) :=
  fun _ hp₁ _ hp₂ _ _ ha hb _ ↦
    add_mem_secondMomentCone (smul_mem_secondMomentCone ha hp₁) (smul_mem_secondMomentCone hb hp₂)

private lemma finsupp_sum_smul_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    (g : T → M) (μ₁ μ₂ : T →₀ ℝ) :
    (∑ t ∈ (μ₁ + μ₂).support, (μ₁ + μ₂) t • g t) =
      (∑ t ∈ μ₁.support, μ₁ t • g t) + (∑ t ∈ μ₂.support, μ₂ t • g t) := by
  change (μ₁ + μ₂).sum (fun t c ↦ c • g t) =
    μ₁.sum (fun t c ↦ c • g t) + μ₂.sum (fun t c ↦ c • g t)
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma finsupp_sum_smul_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (g : T → M) (c : ℝ) (μ : T →₀ ℝ) :
    (∑ t ∈ (c • μ).support, (c • μ) t • g t) = c • (∑ t ∈ μ.support, μ t • g t) := by
  rw [Finset.sum_subset Finsupp.support_smul, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
  · intro t _ ht
    rw [Finsupp.notMem_support_iff.mp ht, zero_smul]

/-- Explicit representation of `secondMomentCone a' α β` via pairs of nonnegative finitely
supported weight families $\mu, \eta \in \mathbb{R}_+^{(T)}$. -/
theorem mem_secondMomentCone_iff_exists_finsupp {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {p : WeakDual ℝ X × ℝ} :
    p ∈ secondMomentCone a' α β ↔
      ∃ (μ η : T →₀ ℝ), (∀ t, 0 ≤ μ t) ∧ (∀ t, 0 ≤ η t) ∧
        p = (∑ t ∈ μ.support, μ t • (a' t, β t)) +
          (∑ t ∈ η.support, η t • (-a' t, -α t)) := by
  classical
  let S : Set (WeakDual ℝ X × ℝ) :=
    {q | ∃ (μ η : T →₀ ℝ), (∀ t, 0 ≤ μ t) ∧ (∀ t, 0 ≤ η t) ∧
      q = (∑ t ∈ μ.support, μ t • (a' t, β t)) +
        (∑ t ∈ η.support, η t • (-a' t, -α t))}
  change p ∈ secondMomentCone a' α β ↔ p ∈ S
  constructor
  · intro hp
    rw [secondMomentCone_def] at hp
    let K : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
      PointedCone.ofConeComb S
        ⟨0, 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp⟩
        (by
          rintro q₁ ⟨μ₁, η₁, hμ₁, hη₁, rfl⟩ q₂ ⟨μ₂, η₂, hμ₂, hη₂, rfl⟩ c₁ hc₁ c₂ hc₂
          refine ⟨c₁ • μ₁ + c₂ • μ₂, c₁ • η₁ + c₂ • η₂,
            fun t ↦ add_nonneg (mul_nonneg hc₁ (hμ₁ t)) (mul_nonneg hc₂ (hμ₂ t)),
            fun t ↦ add_nonneg (mul_nonneg hc₁ (hη₁ t)) (mul_nonneg hc₂ (hη₂ t)), ?_⟩
          rw [finsupp_sum_smul_add, finsupp_sum_smul_add, finsupp_sum_smul_smul,
            finsupp_sum_smul_smul, finsupp_sum_smul_smul, finsupp_sum_smul_smul,
            smul_add, smul_add, add_add_add_comm])
    have hle : PointedCone.hull ℝ
        ((Set.range fun t : T ↦ (a' t, β t)) ∪ (Set.range fun t : T ↦ (-a' t, -α t))) ≤ K := by
      refine Submodule.span_le.mpr ?_
      rintro q (⟨t₀, rfl⟩ | ⟨t₀, rfl⟩)
      · refine ⟨Finsupp.single t₀ 1, 0, fun t ↦ ?_, fun _ ↦ le_rfl, ?_⟩
        · by_cases ht : t = t₀ <;> simp [ht]
        · have h1 : (Finsupp.single t₀ (1 : ℝ)).sum (fun t c ↦ c • (a' t, β t)) =
              (a' t₀, β t₀) := by
            rw [Finsupp.sum_single_index] <;> simp
          change _ = (Finsupp.single t₀ (1 : ℝ)).sum (fun t c ↦ c • (a' t, β t)) + 0
          rw [h1, add_zero]
      · refine ⟨0, Finsupp.single t₀ 1, fun _ ↦ le_rfl, fun t ↦ ?_, ?_⟩
        · by_cases ht : t = t₀ <;> simp [ht]
        · have h1 : (Finsupp.single t₀ (1 : ℝ)).sum (fun t c ↦ c • (-a' t, -α t)) =
              (-a' t₀, -α t₀) := by
            rw [Finsupp.sum_single_index] <;> simp
          change _ = 0 + (Finsupp.single t₀ (1 : ℝ)).sum (fun t c ↦ c • (-a' t, -α t))
          rw [h1, zero_add]
    exact hle hp
  · rintro ⟨μ, η, hμ, hη, rfl⟩
    have hsum₁ : (∑ t ∈ μ.support, μ t • (a' t, β t)) ∈ secondMomentCone a' α β := by
      rw [secondMomentCone_def]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      exact Submodule.smul_mem _ (⟨μ t, hμ t⟩ : NNReal)
        (PointedCone.subset_hull (Or.inl ⟨t, rfl⟩))
    have hsum₂ : (∑ t ∈ η.support, η t • (-a' t, -α t)) ∈ secondMomentCone a' α β := by
      rw [secondMomentCone_def]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      exact Submodule.smul_mem _ (⟨η t, hη t⟩ : NNReal)
        (PointedCone.subset_hull (Or.inr ⟨t, rfl⟩))
    exact add_mem_secondMomentCone hsum₁ hsum₂

/-- The dual constraint image $\Lambda$ of the product box $\prod_{t \in T} [\alpha_t, \beta_t]$
is contained in the second moment cone $N$. -/
theorem dualSetLambda_subset_secondMomentCone (a' : T → WeakDual ℝ X) (α β : T → ℝ) :
    dualSetLambda (LocallyConvex.evalFamilyCLM a')
      (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ⊆
      secondMomentCone a' α β := by
  by_cases hαβ : ∀ t, α t ≤ β t
  · rw [dualSetLambda_evalFamilyCLM_pi_Icc_eq_posPart_add_negPart a' hαβ]
    rintro p ⟨lam, rfl⟩
    rw [mem_secondMomentCone_iff_exists_finsupp]
    let μ : T →₀ ℝ := lam.mapRange (fun c ↦ max c 0) (max_self 0)
    let η : T →₀ ℝ := lam.mapRange (fun c ↦ max (-c) 0) (by simp)
    refine ⟨μ, η, fun t ↦ le_max_right (lam t) 0, fun t ↦ le_max_right (-lam t) 0, ?_⟩
    have hμ_sum : (∑ t ∈ μ.support, μ t • (a' t, β t)) =
        ∑ t ∈ lam.support, max (lam t) 0 • (a' t, β t) := by
      change (∑ t ∈ μ.support, μ t • (a' t, β t)) = ∑ t ∈ lam.support, μ t • (a' t, β t)
      refine Finset.sum_subset Finsupp.support_mapRange fun t _ ht ↦ ?_
      rw [Finsupp.notMem_support_iff.mp ht, zero_smul]
    have hη_sum : (∑ t ∈ η.support, η t • (-a' t, -α t)) =
        ∑ t ∈ lam.support, max (-lam t) 0 • (-a' t, -α t) := by
      change (∑ t ∈ η.support, η t • (-a' t, -α t)) = ∑ t ∈ lam.support, η t • (-a' t, -α t)
      refine Finset.sum_subset Finsupp.support_mapRange fun t _ ht ↦ ?_
      rw [Finsupp.notMem_support_iff.mp ht, zero_smul]
    rw [hμ_sum, hη_sum]
  · push Not at hαβ
    rcases hαβ with ⟨t₀, ht₀⟩
    have hempty : (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) = ∅ := by
      ext y
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, Set.mem_empty_iff_false,
        iff_false, not_forall]
      refine ⟨t₀, fun h ↦ not_lt_of_ge (h.1.trans h.2) ht₀⟩
    intro p hp
    rw [hempty, mem_dualSetLambda_iff] at hp
    rcases hp with ⟨y', _, hsup⟩
    rw [supportFun_empty] at hsup
    exact absurd hsup.symm (EReal.coe_ne_bot p.2)

/-- For nonempty compact intervals $[\alpha_t, \beta_t]$ ($\alpha_t \le \beta_t$), all generators
$(a'_t, \beta_t)$ and $(-a'_t, -\alpha_t)$ of the second moment cone $N$ belong to $\Lambda$. -/
theorem secondMomentGenerators_subset_dualSetLambda (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) :
    (Set.range fun t : T ↦ (a' t, β t)) ∪ (Set.range fun t : T ↦ (-a' t, -α t)) ⊆
      dualSetLambda (LocallyConvex.evalFamilyCLM a')
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) := by
  classical
  rw [dualSetLambda_evalFamilyCLM_pi_Icc a' hαβ]
  rintro p (⟨t₀, rfl⟩ | ⟨t₀, rfl⟩)
  · refine ⟨Finsupp.single t₀ 1, ?_⟩
    have h1 : (Finsupp.single t₀ (1 : ℝ)).sum (fun t c ↦ c • a' t) = a' t₀ := by
      rw [Finsupp.sum_single_index] <;> simp
    have h2 : (Finsupp.single t₀ (1 : ℝ)).sum
        (fun t c ↦ max c 0 * β t - max (-c) 0 * α t) = β t₀ := by
      rw [Finsupp.sum_single_index] <;> norm_num
    exact Prod.ext h1.symm h2.symm
  · refine ⟨Finsupp.single t₀ (-1), ?_⟩
    have h1 : (Finsupp.single t₀ (-1 : ℝ)).sum (fun t c ↦ c • a' t) = -a' t₀ := by
      rw [Finsupp.sum_single_index] <;> simp
    have h2 : (Finsupp.single t₀ (-1 : ℝ)).sum
        (fun t c ↦ max c 0 * β t - max (-c) 0 * α t) = -α t₀ := by
      rw [Finsupp.sum_single_index] <;> norm_num
    exact Prod.ext h1.symm h2.symm

/-- For nonempty compact intervals $[\alpha_t, \beta_t]$ ($\alpha_t \le \beta_t$), the second
moment cone $N$ is contained in $\Lambda + (\{0_{X'}\} \times \mathbb{R}_+)$. -/
theorem secondMomentCone_subset_dualSetLambda_add_ray (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) :
    secondMomentCone a' α β ⊆
      dualSetLambda (LocallyConvex.evalFamilyCLM a')
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by
  let D : Set (T → ℝ) := Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)
  have hDne : D.Nonempty := LocallyConvex.nonempty_pi_Icc hαβ
  have hle : PointedCone.hull ℝ
      ((Set.range fun t : T ↦ (a' t, β t)) ∪ (Set.range fun t : T ↦ (-a' t, -α t))) ≤
      dualSetLambdaAddRayCone (LocallyConvex.evalFamilyCLM a') hDne := by
    refine Submodule.span_le.mpr ?_
    rw [coe_dualSetLambdaAddRayCone]
    intro p hp
    have hpL : p ∈ dualSetLambda (LocallyConvex.evalFamilyCLM a') D :=
      secondMomentGenerators_subset_dualSetLambda a' hαβ hp
    have h0R : ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := ⟨rfl, le_rfl⟩
    have hadd : p + ((0 : WeakDual ℝ X), (0 : ℝ)) = p := add_zero p
    rw [← hadd]
    exact Set.add_mem_add hpL h0R
  intro p hp
  rw [secondMomentCone_def] at hp
  exact (mem_dualSetLambdaAddRayCone_iff hDne).mp (hle hp)

/-- Vertical-ray equivalence between $\Lambda$ and the second moment cone $N$: for
$\alpha_t \le \beta_t$, adding $\{0_{X'}\} \times \mathbb{R}_+$ to $\Lambda$ and to $N$ produces
the same convex cone in $\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
theorem dualSetLambda_add_ray_eq_secondMomentCone_add_ray (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) :
    dualSetLambda (LocallyConvex.evalFamilyCLM a')
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) =
      secondMomentCone a' α β +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by
  let ray : Set (WeakDual ℝ X × ℝ) :=
    ({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.add_subset_add_right (dualSetLambda_subset_secondMomentCone a' α β)
  · calc
      secondMomentCone a' α β + ray
          ⊆ (dualSetLambda (LocallyConvex.evalFamilyCLM a')
              (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) + ray) + ray :=
            Set.add_subset_add_right (secondMomentCone_subset_dualSetLambda_add_ray a' hαβ)
      _ = dualSetLambda (LocallyConvex.evalFamilyCLM a')
            (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) + ray := by
            rw [add_assoc, zero_prod_Ici_add_self]

end SecondMomentCone

/-! ### Full dual Farkas certificate and first primal closedness characterization -/

section FirstPrimalCorollary

variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The full dual Farkas certificate for the linear infinite system
$\{\alpha_t \le \langle a'_t, x\rangle \le \beta_t,\; t \in T;\; x \in C\}$: there exist
$u' \in \mathrm{dom}\,f^\star$, $v' \in \beta(C)$, and $\lambda \in \mathbb{R}^{(T)}$ such that
$u' + v' = -\sum_{t \in T} \lambda_t a'_t$ and
$f^\star(u') + \sigma_C(v') \le \sum_{t \in T} (\lambda_t^- \alpha_t - \lambda_t^+ \beta_t)$. -/
def LinearInfiniteDual (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X) (f : X → EReal) :
    Prop :=
  ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
  ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
  ∃ lam : T →₀ ℝ,
    u' + v' = -∑ t ∈ lam.support, lam t • a' t ∧
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≤
      ((∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) : ℝ) : EReal)

/-- Definitional unfolding of `LinearInfiniteDual`. -/
theorem linearInfiniteDual_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) :
    LinearInfiniteDual a' α β C f =
      (∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
       ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
       ∃ lam : T →₀ ℝ,
         u' + v' = -∑ t ∈ lam.support, lam t • a' t ∧
         fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
           supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≤
           ((∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) : ℝ) : EReal)) := by
  rfl

/-- Equivalence of `LinearInfiniteDual` with `FarkasDual` for `LocallyConvex.evalFamilyCLM a'` and
the Tychonoff box $\prod_{t \in T} [\alpha_t, \beta_t]$ when $\alpha_t \le \beta_t$. -/
theorem linearInfiniteDual_iff_farkasDual (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) (C : Set X) (f : X → EReal) :
    LinearInfiniteDual a' α β C f ↔
      FarkasDual (LocallyConvex.evalFamilyCLM a') C
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) f := by
  rw [linearInfiniteDual_def, farkasDual_def, barrierCone_linearInfiniteBox_eq_univ hαβ]
  refine exists_congr fun u' ↦ and_congr_right fun _ ↦
    exists_congr fun v' ↦ and_congr_right fun _ ↦ ?_
  have hneg_sum : ∀ lam : T →₀ ℝ,
      -(∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t)) =
        ∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) := by
    intro lam
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ neg_sub _ _
  constructor
  · rintro ⟨lam, huv, hle⟩
    refine ⟨LocallyConvex.finsuppWeakDualEquiv T lam, trivial, ?_, ?_⟩
    · rw [supportFun_linearInfiniteBox hαβ lam, ereal_add_coe_le_zero_iff, hneg_sum]
      exact hle
    · rwa [LocallyConvex.weakDualMap_evalFamilyCLM_finsupp]
  · rintro ⟨y', _, hle, huv⟩
    let lam : T →₀ ℝ := (LocallyConvex.finsuppWeakDualEquiv T).symm y'
    have hy' : y' = LocallyConvex.finsuppWeakDualEquiv T lam :=
      ((LocallyConvex.finsuppWeakDualEquiv T).apply_symm_apply y').symm
    rw [hy', LocallyConvex.weakDualMap_evalFamilyCLM_finsupp] at huv
    rw [hy', supportFun_linearInfiniteBox hαβ lam, ereal_add_coe_le_zero_iff, hneg_sum] at hle
    exact ⟨lam, huv, hle⟩

/-- Unconditional weak duality: `LinearInfiniteDual` implies `LinearInfinitePrimal`. -/
theorem linearInfiniteDual_imp_linearInfinitePrimal {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal} (hDual : LinearInfiniteDual a' α β C f) :
    LinearInfinitePrimal a' α β C f := by
  rw [linearInfinitePrimal_iff]
  intro x hxC hbox
  have hαβ : ∀ t, α t ≤ β t := fun t ↦ (hbox t).1.trans (hbox t).2
  have hFD : FarkasDual (LocallyConvex.evalFamilyCLM a') C
      (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) f :=
    (linearInfiniteDual_iff_farkasDual a' hαβ C f).mp hDual
  have hFP := farkasDual_imp_farkasPrimal hFD
  exact (linearInfinitePrimal_iff_farkasPrimal a' α β C f).mpr hFP x hxC hbox

section LocallyConvexX

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- **First primal closedness characterization for linear infinite systems (subtraction form).**
Let $X$ be locally convex, $\alpha_t \le \beta_t$ for all $t \in T$, $C \subseteq X$ be nonempty
and convex, and $f : X \to \overline{\mathbb{R}}$ be proper convex. Then `LinearInfinitePrimal`
and `LinearInfiniteDual` are equivalent if and only if
$\mathbb{R}_+\bigl[\bigcup_{x \in C}\{(x, \mathbb{A}x, 0)\} +
\bigcup_{v \in \mathrm{dom}\,f}\{(-v, 0_T, f(v))\} -
(\{0_X\} \times \prod_{t \in T} [\alpha_t, \beta_t] \times \mathbb{R}_-)\bigr]$ is closed regarding
$\{(0_X, 0_T, -1)\}$. -/
theorem linearInfinite_farkas_iff_primalClosedness {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal}
    (hαβ : ∀ t, α t ≤ β t) (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hf : IsProperConvex f) :
    (LinearInfinitePrimal a' α β C f ↔ LinearInfiniteDual a' α β C f) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C, {(x, LocallyConvex.evalFamilyCLM a' x, (0 : ℝ))}) +
          (⋃ v ∈ effectiveDomain f, {(-v, (0 : T → ℝ), (f v).toReal)}) -
          (({(0 : X)} : Set X) ×ˢ (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ×ˢ
            Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : X), (0 : T → ℝ), (-1 : ℝ))} := by
  let D : Set (T → ℝ) := Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)
  have hth1 := farkasPrimal_iff_farkasDual_iff_primalSetF
    (A := LocallyConvex.evalFamilyCLM a') hf hCne hCconv
    (LocallyConvex.nonempty_pi_Icc hαβ) (LocallyConvex.convex_pi_Icc α β)
  rw [← linearInfinitePrimal_iff_farkasPrimal, ← linearInfiniteDual_iff_farkasDual a' hαβ,
    primalSetF_eq_iUnion_add _ _ _ hf.ne_bot, ← neg_zero_prod_prod_Iic_eq (X := X) D,
    ← sub_eq_add_neg] at hth1
  exact hth1

/-- Equivalent Minkowski-addition form of `linearInfinite_farkas_iff_primalClosedness` using
$+\{0_X\} \times (-\prod_{t \in T} [\alpha_t, \beta_t]) \times \mathbb{R}_+$. -/
theorem linearInfinite_farkas_iff_primalClosedness_add_neg {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal}
    (hαβ : ∀ t, α t ≤ β t) (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hf : IsProperConvex f) :
    (LinearInfinitePrimal a' α β C f ↔ LinearInfiniteDual a' α β C f) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C, {(x, LocallyConvex.evalFamilyCLM a' x, (0 : ℝ))}) +
          (⋃ v ∈ effectiveDomain f, {(-v, (0 : T → ℝ), (f v).toReal)}) +
          (({(0 : X)} : Set X) ×ˢ (-(Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t))) ×ˢ
            Set.Ici (0 : ℝ)))).IsClosedRegarding
        {((0 : X), (0 : T → ℝ), (-1 : ℝ))} := by
  rw [linearInfinite_farkas_iff_primalClosedness hαβ hCne hCconv hf, sub_eq_add_neg,
    neg_zero_prod_prod_Iic_eq]

end LocallyConvexX

/-- **Counterexample to the printed plus-sign Minkowski term in the first linear infinite primal
characterization.** On $X = \mathbb{R} \times \mathbb{R}$ and $T = \mathrm{Unit}$ with
$a'_{()} = \mathrm{snd}$, $\alpha_{()} = \beta_{()} = 0$, parabola epigraph
$C = \{(x, y) \mid x^2 \le y\}$, and $f(x, y) = x$, all standing and local hypotheses hold,
`LinearInfinitePrimal` holds while `LinearInfiniteDual` fails, yet $(0, 0, -1)$ belongs directly
to the printed plus-sign cone so that cone is closed regarding $\{(0, 0, -1)\}$. -/
theorem exists_counterexample_cor7_printed_sign :
    ∃ (a' : Unit → WeakDual ℝ (ℝ × ℝ)) (α β : Unit → ℝ) (C : Set (ℝ × ℝ))
      (f : (ℝ × ℝ) → EReal),
      (∀ t, α t ≤ β t) ∧
      C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      InGamma f ∧ IsProperConvex f ∧
      ¬ (LinearInfinitePrimal a' α β C f ↔ LinearInfiniteDual a' α β C f) ∧
      (Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C, {(x, LocallyConvex.evalFamilyCLM a' x, (0 : ℝ))}) +
          (⋃ v ∈ effectiveDomain f, {(-v, (0 : Unit → ℝ), (f v).toReal)}) +
          (({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) ×ˢ (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ×ˢ
            Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : ℝ × ℝ), (0 : Unit → ℝ), (-1 : ℝ))} := by
  let e₁' : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let e₂' : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let a' : Unit → WeakDual ℝ (ℝ × ℝ) := fun _ ↦ e₂'
  let α : Unit → ℝ := fun _ ↦ 0
  let β : Unit → ℝ := fun _ ↦ 0
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}
  let f : (ℝ × ℝ) → EReal := fun p ↦ ((p.1 : ℝ) : EReal)
  have hf_aff : f = fun p : ℝ × ℝ ↦ ((e₁' p + 0 : ℝ) : EReal) := by
    ext p
    have he₁ : e₁' p = p.1 := rfl
    simp [f, he₁]
  have hf_sub : f = fun p : ℝ × ℝ ↦ ((0 - (-e₁') p : ℝ) : EReal) := by
    ext p
    have hneg : (-e₁') p = -p.1 := rfl
    simp [f, hneg]
  have hf_gamma : InGamma f := by
    rw [hf_aff]
    exact inGamma_affine e₁' 0
  refine ⟨a', α, β, C, f, fun _ ↦ le_rfl, ⟨(0, 0), by simp [C]⟩, convex_parabola,
    isClosed_le (continuous_fst.pow 2) continuous_snd, hf_gamma, hf_gamma.isProperConvex, ?_, ?_⟩
  · have hPrimal : LinearInfinitePrimal a' α β C f := by
      rw [linearInfinitePrimal_iff]
      intro p hpC hbox
      have hp2 : p.2 = 0 := le_antisymm (hbox ()).2 (hbox ()).1
      have hp1_sq : p.1 ^ 2 ≤ 0 := by
        have h : p.1 ^ 2 ≤ p.2 := hpC
        rwa [hp2] at h
      have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1]
      simp [f, hp1]
    have hNotDual : ¬ LinearInfiniteDual a' α β C f := by
      rw [linearInfiniteDual_def]
      rintro ⟨u', hu', v', _, lam, huv, hle⟩
      rw [hf_sub, effectiveDomain_fenchelConjugate_sub_linear, Set.mem_singleton_iff,
        neg_neg] at hu'
      subst hu'
      have hfstar : fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f e₁' = 0 := by
        rw [hf_sub]
        simpa using fenchelConjugate_sub_linear_eq_neg_coe (-e₁') 0
      rw [hfstar, zero_add] at hle
      have hrhs : ∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) = 0 := by
        simp [α, β]
      rw [hrhs, EReal.coe_zero] at hle
      have hv10 : v' (1, 0) = -1 := by
        have happ := congr_arg (fun w' : WeakDual ℝ (ℝ × ℝ) ↦ w' (1, 0)) huv
        have h1 : (e₁' + v') (1, 0) = 1 + v' (1, 0) := rfl
        have h2 : (-∑ t ∈ lam.support, lam t • a' t) (1, 0) = 0 := by
          change -(∑ t ∈ lam.support, lam t • a' t) (1, 0) = 0
          rw [weakDual_sum_apply]
          have ha10 : ∀ t : Unit, a' t (1, 0) = 0 := fun _ ↦ rfl
          simp [ha10]
        rw [h1, h2] at happ
        linarith
      exact not_supportFun_parabola_nonpos_of_fst_neg_one v' hv10 hle
    exact fun hiff ↦ hNotDual (hiff.mp hPrimal)
  · rw [Set.isClosedRegarding_singleton_iff]
    intro _
    rw [Set.mem_smul]
    refine ⟨1, Set.mem_Ici.mpr zero_le_one, ((0 : ℝ × ℝ), (0 : Unit → ℝ), (-1 : ℝ)), ?_,
      one_smul ℝ _⟩
    rw [Set.mem_add]
    refine ⟨((0 : ℝ × ℝ), (0 : Unit → ℝ), (0 : ℝ)), ?_,
      ((0 : ℝ × ℝ), (0 : Unit → ℝ), (-1 : ℝ)), ?_, by ext <;> simp⟩
    · rw [Set.mem_add]
      refine ⟨((0 : ℝ × ℝ), (0 : Unit → ℝ), (0 : ℝ)),
        Set.mem_biUnion (x := (0 : ℝ × ℝ)) (by simp [C]) (by simp [map_zero]),
        ((0 : ℝ × ℝ), (0 : Unit → ℝ), (0 : ℝ)),
        Set.mem_biUnion (x := (0 : ℝ × ℝ)) (mem_effectiveDomain_iff.mpr (EReal.coe_ne_top 0))
          (by simp [f]),
        by ext <;> simp⟩
    · exact ⟨rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, by norm_num⟩

end FirstPrimalCorollary

/-! ### Reduced dual Farkas certificate and second primal closedness characterization -/

section SecondPrimalCorollary

variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The reduced dual Farkas certificate on $C$ for the linear infinite system: there exists
$\lambda \in \mathbb{R}^{(T)}$ such that
$\sum_{t \in T} (\lambda_t^+ \beta_t - \lambda_t^- \alpha_t) \le
f(x) + \sum_{t \in T} \lambda_t \langle a'_t, x\rangle$ for every $x \in C$. -/
def LinearInfiniteSimpleDual (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) : Prop :=
  ∃ lam : T →₀ ℝ,
    ∀ x ∈ C,
      ((∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) : ℝ) : EReal) ≤
        f x + ((∑ t ∈ lam.support, lam t * a' t x : ℝ) : EReal)

/-- Definitional unfolding of `LinearInfiniteSimpleDual`. -/
theorem linearInfiniteSimpleDual_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) :
    LinearInfiniteSimpleDual a' α β C f =
      (∃ lam : T →₀ ℝ,
        ∀ x ∈ C,
          ((∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) : ℝ) : EReal) ≤
            f x + ((∑ t ∈ lam.support, lam t * a' t x : ℝ) : EReal)) := by rfl

@[simp, grind =]
theorem linearInfiniteSimpleDual_iff {a' : T → WeakDual ℝ X} {α β : T → ℝ} {C : Set X}
    {f : X → EReal} :
    LinearInfiniteSimpleDual a' α β C f ↔
      ∃ lam : T →₀ ℝ,
        ∀ x ∈ C,
          ((∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) : ℝ) : EReal) ≤
            f x + ((∑ t ∈ lam.support, lam t * a' t x : ℝ) : EReal) := by rfl

/-- Equivalence of `LinearInfiniteSimpleDual` with `FarkasSimpleDual` for
`LocallyConvex.evalFamilyCLM a'` and $\prod_{t \in T} [\alpha_t, \beta_t]$ when
$\alpha_t \le \beta_t$. -/
theorem linearInfiniteSimpleDual_iff_farkasSimpleDual (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) (C : Set X) (f : X → EReal) :
    LinearInfiniteSimpleDual a' α β C f ↔
      FarkasSimpleDual (LocallyConvex.evalFamilyCLM a') C
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) f := by
  rw [linearInfiniteSimpleDual_def, farkasSimpleDual_def, barrierCone_linearInfiniteBox_eq_univ hαβ]
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨LocallyConvex.finsuppWeakDualEquiv T lam, trivial, fun x hxC ↦ ?_⟩
    rw [supportFun_linearInfiniteBox hαβ lam, LocallyConvex.finsuppWeakDualEquiv_apply]
    simpa [LocallyConvex.evalFamilyCLM_apply] using hlam x hxC
  · rintro ⟨y', _, hy'⟩
    let lam : T →₀ ℝ := (LocallyConvex.finsuppWeakDualEquiv T).symm y'
    have hy'_eq : y' = LocallyConvex.finsuppWeakDualEquiv T lam :=
      ((LocallyConvex.finsuppWeakDualEquiv T).apply_symm_apply y').symm
    refine ⟨lam, fun x hxC ↦ ?_⟩
    have h := hy' x hxC
    rw [hy'_eq, supportFun_linearInfiniteBox hαβ lam,
      LocallyConvex.finsuppWeakDualEquiv_apply] at h
    simpa [LocallyConvex.evalFamilyCLM_apply] using h

/-- Unconditional weak duality: `LinearInfiniteSimpleDual` implies `LinearInfinitePrimal`. -/
theorem linearInfiniteSimpleDual_imp_linearInfinitePrimal {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal} (hSimple : LinearInfiniteSimpleDual a' α β C f) :
    LinearInfinitePrimal a' α β C f := by
  rw [linearInfiniteSimpleDual_iff] at hSimple
  rcases hSimple with ⟨lam, hlam⟩
  rw [linearInfinitePrimal_iff]
  intro x hxC hbox
  have hsum_le : ∑ t ∈ lam.support, lam t * a' t x ≤
      ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) :=
    Finset.sum_le_sum fun t _ ↦ mul_le_posPart_mul_sub_negPart_mul (hbox t).1 (hbox t).2
  exact ereal_coe_le_add_coe_imp_nonneg hsum_le (hlam x hxC)

/-- **Second primal closedness characterization for linear infinite systems.** Suppose
$\alpha_t \le \beta_t$ for all $t \in T$, $C \subseteq X$ is convex,
$f : X \to \overline{\mathbb{R}}$ is proper convex, and $C \cap \mathrm{dom}\,f \neq \emptyset$
(with no local-convexity assumption required on $X$). Then `LinearInfinitePrimal` and
`LinearInfiniteSimpleDual` are equivalent if and only if
$\mathbb{R}_+\bigl[\bigcup_{x \in C \cap \mathrm{dom}\,f}\{(\mathbb{A}x, f(x))\} -
(\prod_{t \in T} [\alpha_t, \beta_t] \times \mathbb{R}_-)\bigr]$ is closed regarding
$\{(0_T, -1)\}$. -/
theorem linearInfinite_simpleFarkas_iff_primalClosedness0 {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal}
    (hαβ : ∀ t, α t ≤ β t) (hCconv : Convex ℝ C) (hf : IsProperConvex f)
    (hCdom : (C ∩ effectiveDomain f).Nonempty) :
    (LinearInfinitePrimal a' α β C f ↔ LinearInfiniteSimpleDual a' α β C f) ↔
      (Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C ∩ effectiveDomain f, {(LocallyConvex.evalFamilyCLM a' x, (f x).toReal)}) -
          ((Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ×ˢ Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : T → ℝ), (-1 : ℝ))} := by
  let D : Set (T → ℝ) := Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)
  have hth2 := farkasPrimal_iff_farkasSimpleDual_iff_primalSetF0
    (A := LocallyConvex.evalFamilyCLM a') hCconv (LocallyConvex.nonempty_pi_Icc hαβ)
    (LocallyConvex.convex_pi_Icc α β) hf hCdom
  rw [← linearInfinitePrimal_iff_farkasPrimal,
    ← linearInfiniteSimpleDual_iff_farkasSimpleDual a' hαβ,
    primalSetF0_eq_iUnion_add _ _ _ hf.ne_bot, ← neg_prod_Iic_eq D, ← sub_eq_add_neg] at hth2
  exact hth2

/-- **Counterexample to quantifying over $x \in X$ instead of $x \in C$ in the reduced linear
infinite Farkas characterization.** On $X = \mathbb{R}$ and $T = \mathrm{Unit}$ with $a'_{()} = 0$,
$\alpha_{()} = \beta_{()} = 0$, $C = [1, +\infty)$, and $f(x) = x$, all hypotheses and the
closedness-regarding condition hold and `LinearInfinitePrimal` holds, yet no finitely supported
multiplier satisfies the inequality across all $x \in \mathbb{R}$. -/
theorem exists_counterexample_cor8_forall_univ :
    ∃ (a' : Unit → WeakDual ℝ ℝ) (α β : Unit → ℝ) (C : Set ℝ) (f : ℝ → EReal),
      (∀ t, α t ≤ β t) ∧
      C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      IsProperConvex f ∧ (C ∩ effectiveDomain f).Nonempty ∧
      (Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C ∩ effectiveDomain f, {(LocallyConvex.evalFamilyCLM a' x, (f x).toReal)}) -
          ((Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ×ˢ Set.Iic (0 : ℝ)))).IsClosedRegarding
        {((0 : Unit → ℝ), (-1 : ℝ))} ∧
      LinearInfinitePrimal a' α β C f ∧
      ¬ (∃ lam : Unit →₀ ℝ,
          ∀ x : ℝ,
            ((∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) : ℝ) : EReal) ≤
              f x + ((∑ t ∈ lam.support, lam t * a' t x : ℝ) : EReal)) := by
  let a' : Unit → WeakDual ℝ ℝ := fun _ ↦ 0
  let α : Unit → ℝ := fun _ ↦ 0
  let β : Unit → ℝ := fun _ ↦ 0
  let C : Set ℝ := Set.Ici (1 : ℝ)
  let f : ℝ → EReal := fun x ↦ (x : EReal)
  let id' : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  have hf_aff : f = fun x : ℝ ↦ ((id' x + 0 : ℝ) : EReal) := by
    ext x
    have hid : id' x = x := rfl
    simp [f, hid]
  have hf_prop : IsProperConvex f := by
    rw [hf_aff]
    exact (inGamma_affine id' 0).isProperConvex
  have hCdom : (C ∩ effectiveDomain f).Nonempty :=
    ⟨1, Set.mem_Ici.mpr le_rfl, mem_effectiveDomain_iff.mpr (EReal.coe_ne_top 1)⟩
  refine ⟨a', α, β, C, f, fun _ ↦ le_rfl, ⟨1, Set.mem_Ici.mpr le_rfl⟩, convex_Ici 1, isClosed_Ici,
    hf_prop, hCdom, ?_, ?_, ?_⟩
  · rw [Set.isClosedRegarding_singleton_iff]
    intro hcl
    have hsub : Set.Ici (0 : ℝ) •
        ((⋃ x ∈ C ∩ effectiveDomain f, {(LocallyConvex.evalFamilyCLM a' x, (f x).toReal)}) -
          ((Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ×ˢ Set.Iic (0 : ℝ))) ⊆
        {p : (Unit → ℝ) × ℝ | 0 ≤ p.2} := by
      intro p hp
      rw [Set.mem_smul] at hp
      rcases hp with ⟨θ, hθ, q, hq, rfl⟩
      rw [Set.mem_sub] at hq
      rcases hq with ⟨q₁, hq₁, ⟨y₂, s₂⟩, ⟨_, hs₂⟩, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hq₁
      rcases hq₁ with ⟨x, ⟨hxC, _⟩, rfl⟩
      have hx1 : 1 ≤ x := hxC
      have hs2_le : s₂ ≤ 0 := hs₂
      have hθ_nn : 0 ≤ θ := hθ
      change 0 ≤ θ * ((f x).toReal - s₂)
      have hfx : (f x).toReal = x := EReal.toReal_coe x
      rw [hfx]
      nlinarith
    have hmem := ((isClosed_le continuous_const continuous_snd).closure_subset_iff.mpr hsub) hcl
    change (0 : ℝ) ≤ -1 at hmem
    linarith
  · rw [linearInfinitePrimal_iff]
    intro x hxC _
    have hx1 : (1 : ℝ) ≤ x := hxC
    exact EReal.coe_nonneg.mpr (by linarith)
  · rintro ⟨lam, hall⟩
    have hneg1 := hall (-1)
    have hlhs : ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) = 0 := by
      simp [α, β]
    have hrhs : ∑ t ∈ lam.support, lam t * a' t (-1) = 0 := by
      have ha0 : ∀ t : Unit, a' t (-1) = 0 := fun _ ↦ rfl
      simp [ha0]
    rw [hlhs, hrhs, EReal.coe_zero, add_zero] at hneg1
    change ((0 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) at hneg1
    linarith [EReal.coe_le_coe_iff.mp hneg1]

end SecondPrimalCorollary

/-! ### Dual cone $\widetilde{K}$ and weak$^\star$ / stable Farkas characterizations -/

section DualAndStableCorollaries

variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The explicit characteristic dual cone
$\widetilde{K} := \{(\sum_{t \in T} \lambda_t a'_t, \sum_{t \in T} (\lambda_t^+ \beta_t -
\lambda_t^- \alpha_t)) \mid \lambda \in \mathbb{R}^{(T)}\} + \mathrm{epi}\,\sigma_C \subseteq
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ for the linear infinite system. -/
noncomputable def linearInfiniteConeK (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X) :
    Set (WeakDual ℝ X × ℝ) :=
  {p : WeakDual ℝ X × ℝ | ∃ lam : T →₀ ℝ,
    p = (∑ t ∈ lam.support, lam t • a' t,
      ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t))} +
    epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C)

/-- Definitional unfolding of `linearInfiniteConeK`. -/
theorem linearInfiniteConeK_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X) :
    linearInfiniteConeK a' α β C =
      {p : WeakDual ℝ X × ℝ | ∃ lam : T →₀ ℝ,
        p = (∑ t ∈ lam.support, lam t • a' t,
          ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t))} +
        epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C) := by rfl

/-- When $\alpha_t \le \beta_t$ for all $t \in T$, `linearInfiniteConeK a' α β C` coincides with
`dualConeK (LocallyConvex.evalFamilyCLM a') C (∏ [α_t, β_t])`. -/
theorem linearInfiniteConeK_eq_dualConeK (a' : T → WeakDual ℝ X) {α β : T → ℝ}
    (hαβ : ∀ t, α t ≤ β t) (C : Set X) :
    linearInfiniteConeK a' α β C =
      dualConeK (LocallyConvex.evalFamilyCLM a') C
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) := by
  rw [linearInfiniteConeK_def, dualConeK_def, dualSetLambda_evalFamilyCLM_pi_Icc a' hαβ]

/-- Affine-perturbed primal Farkas statement at $(x', r) \in
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ for the linear infinite system. -/
def LinearInfiniteStablePrimalAt (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ) : Prop :=
  ∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → ((x' x + r : ℝ) : EReal) ≤ f x

/-- Definitional unfolding of `LinearInfiniteStablePrimalAt`. -/
theorem linearInfiniteStablePrimalAt_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ) :
    LinearInfiniteStablePrimalAt a' α β C f x' r =
      (∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → ((x' x + r : ℝ) : EReal) ≤ f x) := by
  rfl

@[simp, grind =]
theorem linearInfiniteStablePrimalAt_iff {a' : T → WeakDual ℝ X} {α β : T → ℝ} {C : Set X}
    {f : X → EReal} {x' : WeakDual ℝ X} {r : ℝ} :
    LinearInfiniteStablePrimalAt a' α β C f x' r ↔
      ∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → ((x' x + r : ℝ) : EReal) ≤ f x := by rfl

/-- Affine-perturbed dual Farkas certificate at $(x', r) \in
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ for the linear infinite system. -/
def LinearInfiniteStableDualAt (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ) : Prop :=
  ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {x'},
  ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
  ∃ lam : T →₀ ℝ,
    u' + v' = -∑ t ∈ lam.support, lam t • a' t ∧
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≤
      ((∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) - r : ℝ) : EReal)

/-- Definitional unfolding of `LinearInfiniteStableDualAt`. -/
theorem linearInfiniteStableDualAt_def (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X)
    (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ) :
    LinearInfiniteStableDualAt a' α β C f x' r =
      (∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {x'},
       ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
       ∃ lam : T →₀ ℝ,
         u' + v' = -∑ t ∈ lam.support, lam t • a' t ∧
         fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
           supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≤
           ((∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) - r : ℝ) :
             EReal)) := by rfl

private lemma linearInfiniteStablePrimalAt_iff_stableFarkasPrimalAt
    (a' : T → WeakDual ℝ X) (α β : T → ℝ) (C : Set X) (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) :
    LinearInfiniteStablePrimalAt a' α β C f x' r ↔
      StableFarkasPrimalAt (LocallyConvex.evalFamilyCLM a') C
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) f x' r := by
  rw [linearInfiniteStablePrimalAt_iff, stableFarkasPrimalAt_iff, preimage_evalFamilyCLM_pi_Icc]
  constructor
  · rintro h x ⟨hxC, hbox⟩
    exact h x hxC hbox
  · intro h x hxC hbox
    exact h x ⟨hxC, hbox⟩

private lemma linearInfiniteStableDualAt_iff_stableFarkasDualAt
    (a' : T → WeakDual ℝ X) {α β : T → ℝ} (hαβ : ∀ t, α t ≤ β t) (C : Set X) (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) :
    LinearInfiniteStableDualAt a' α β C f x' r ↔
      StableFarkasDualAt (LocallyConvex.evalFamilyCLM a') C
        (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) f x' r := by
  rw [linearInfiniteStableDualAt_def, stableFarkasDualAt_def,
    barrierCone_linearInfiniteBox_eq_univ hαβ]
  refine exists_congr fun u' ↦ and_congr_right fun _ ↦
    exists_congr fun v' ↦ and_congr_right fun _ ↦ ?_
  have hsub_sum : ∀ lam : T →₀ ℝ,
      -r - ∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t) =
        ∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) - r := by
    intro lam
    have hneg : -(∑ t ∈ lam.support, (max (lam t) 0 * β t - max (-lam t) 0 * α t)) =
        ∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ neg_sub _ _
    linarith
  constructor
  · rintro ⟨lam, huv, hle⟩
    refine ⟨LocallyConvex.finsuppWeakDualEquiv T lam, trivial, ?_, ?_⟩
    · rwa [LocallyConvex.weakDualMap_evalFamilyCLM_finsupp]
    · rw [supportFun_linearInfiniteBox hαβ lam, ereal_add_coe_le_coe_iff, hsub_sum]
      exact hle
  · rintro ⟨y', _, huv, hle⟩
    let lam : T →₀ ℝ := (LocallyConvex.finsuppWeakDualEquiv T).symm y'
    have hy' : y' = LocallyConvex.finsuppWeakDualEquiv T lam :=
      ((LocallyConvex.finsuppWeakDualEquiv T).apply_symm_apply y').symm
    rw [hy', LocallyConvex.weakDualMap_evalFamilyCLM_finsupp] at huv
    rw [hy', supportFun_linearInfiniteBox hαβ lam, ereal_add_coe_le_coe_iff, hsub_sum] at hle
    exact ⟨lam, huv, hle⟩

/-- Unconditional weak duality at $(x', r)$ for linear infinite systems when $f$ avoids
$-\infty$. -/
theorem linearInfiniteStableDualAt_imp_linearInfiniteStablePrimalAt
    {a' : T → WeakDual ℝ X} {α β : T → ℝ} {C : Set X} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) {x' : WeakDual ℝ X} {r : ℝ}
    (hDual : LinearInfiniteStableDualAt a' α β C f x' r) :
    LinearInfiniteStablePrimalAt a' α β C f x' r := by
  rw [linearInfiniteStablePrimalAt_iff]
  intro x hxC hbox
  have hαβ : ∀ t, α t ≤ β t := fun t ↦ (hbox t).1.trans (hbox t).2
  have hSD := (linearInfiniteStableDualAt_iff_stableFarkasDualAt a' hαβ C f x' r).mp hDual
  have hSP := stableFarkasDualAt_imp_stableFarkasPrimalAt hf_bot hSD
  exact (linearInfiniteStablePrimalAt_iff_stableFarkasPrimalAt a' α β C f x' r).mpr hSP x hxC hbox

private lemma feasible_pi_Icc_of_exists {a' : T → WeakDual ℝ X} {α β : T → ℝ} {C : Set X}
    {f : X → EReal}
    (hfeas : ∃ xBar ∈ C ∩ effectiveDomain f, ∀ t : T, α t ≤ a' t xBar ∧ a' t xBar ≤ β t) :
    (∀ t, α t ≤ β t) ∧
      (C ∩ (LocallyConvex.evalFamilyCLM a') ⁻¹' (Set.pi Set.univ fun t ↦ Set.Icc (α t) (β t)) ∩
        effectiveDomain f).Nonempty := by
  rcases hfeas with ⟨xBar, ⟨hxC, hxdom⟩, hxbox⟩
  exact ⟨fun t ↦ (hxbox t).1.trans (hxbox t).2,
    ⟨xBar, ⟨hxC, (preimage_evalFamilyCLM_pi_Icc a' α β).symm ▸ hxbox⟩, hxdom⟩⟩

section LocallyConvexDual

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- **Dual weak$^\star$-closedness-regarding characterization for linear infinite systems.** Let
$X$ be locally convex, $f \in \Gamma(X)$, and $C \subseteq X$ be convex and closed, and assume
there exists $\bar{x} \in C \cap \mathrm{dom}\,f$ satisfying
$\alpha_t \le \langle a'_t, \bar{x}\rangle \le \beta_t$ for all $t \in T$. Then
`LinearInfinitePrimal` and `LinearInfiniteDual` are equivalent if and only if
$\mathrm{epi}\,f^\star + \widetilde{K}$ is weak$^\star$-closed regarding $\{(0_{X'}, 0)\}$. -/
theorem linearInfinite_farkas_iff_dualClosedness {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hfeas : ∃ xBar ∈ C ∩ effectiveDomain f, ∀ t : T, α t ≤ a' t xBar ∧ a' t xBar ≤ β t) :
    (LinearInfinitePrimal a' α β C f ↔ LinearInfiniteDual a' α β C f) ↔
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        linearInfiniteConeK a' α β C).IsClosedRegarding
        {((0 : WeakDual ℝ X), (0 : ℝ))} := by
  obtain ⟨hαβ, hfeas_op⟩ := feasible_pi_Icc_of_exists hfeas
  have hth3 := farkasPrimal_iff_farkasDual_iff_dualConeK
    hf hCconv hCcl (LocallyConvex.convex_pi_Icc α β) (LocallyConvex.isClosed_pi_Icc α β) hfeas_op
  rwa [← linearInfinitePrimal_iff_farkasPrimal, ← linearInfiniteDual_iff_farkasDual a' hαβ,
    ← linearInfiniteConeK_eq_dualConeK a' hαβ] at hth3

/-- Pointwise affine-perturbed Farkas characterization at $(x', r) \in
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ in terms of weak$^\star$-closedness of
$\mathrm{epi}\,f^\star + \widetilde{K}$ regarding $\{(x', -r)\}$. -/
theorem linearInfinite_stableFarkas_at_iff_isClosedRegarding {a' : T → WeakDual ℝ X}
    {α β : T → ℝ} {C : Set X} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hfeas : ∃ xBar ∈ C ∩ effectiveDomain f, ∀ t : T, α t ≤ a' t xBar ∧ a' t xBar ≤ β t)
    (x' : WeakDual ℝ X) (r : ℝ) :
    (LinearInfiniteStablePrimalAt a' α β C f x' r ↔
      LinearInfiniteStableDualAt a' α β C f x' r) ↔
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        linearInfiniteConeK a' α β C).IsClosedRegarding {(x', -r)} := by
  obtain ⟨hαβ, hfeas_op⟩ := feasible_pi_Icc_of_exists hfeas
  have hpt := stableFarkas_at_iff_isClosedRegarding
    hf hCconv hCcl (LocallyConvex.convex_pi_Icc α β) (LocallyConvex.isClosed_pi_Icc α β)
    hfeas_op x' r
  rwa [← linearInfiniteStablePrimalAt_iff_stableFarkasPrimalAt,
    ← linearInfiniteStableDualAt_iff_stableFarkasDualAt a' hαβ,
    ← linearInfiniteConeK_eq_dualConeK a' hαβ] at hpt

/-- **Characterization of the uniform (stable) Farkas lemma for linear infinite systems.** Let $X$
be locally convex, $f \in \Gamma(X)$, and $C \subseteq X$ be convex and closed, and assume there
exists $\bar{x} \in C \cap \mathrm{dom}\,f$ satisfying
$\alpha_t \le \langle a'_t, \bar{x}\rangle \le \beta_t$ for all $t \in T$. Then the
affine-perturbed primal and dual statements are equivalent for every
$(x', r) \in \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ if and only if
$\mathrm{epi}\,f^\star + \widetilde{K}$ is weak$^\star$-closed. -/
theorem linearInfinite_stableFarkas_iff_isClosed {a' : T → WeakDual ℝ X} {α β : T → ℝ}
    {C : Set X} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hfeas : ∃ xBar ∈ C ∩ effectiveDomain f, ∀ t : T, α t ≤ a' t xBar ∧ a' t xBar ≤ β t) :
    (∀ (x' : WeakDual ℝ X) (r : ℝ),
      ((∀ x ∈ C, (∀ t : T, α t ≤ a' t x ∧ a' t x ≤ β t) → ((x' x + r : ℝ) : EReal) ≤ f x) ↔
        (∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {x'},
          ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
          ∃ lam : T →₀ ℝ,
            u' + v' = -∑ t ∈ lam.support, lam t • a' t ∧
            fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
              supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≤
              ((∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) - r : ℝ) :
                EReal)))) ↔
      IsClosed
        (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
          linearInfiniteConeK a' α β C) := by
  obtain ⟨hαβ, hfeas_op⟩ := feasible_pi_Icc_of_exists hfeas
  have hprop2 := stableFarkas_iff_isClosed_epigraph_add_dualConeK
    hf hCconv hCcl (LocallyConvex.convex_pi_Icc α β) (LocallyConvex.isClosed_pi_Icc α β) hfeas_op
  rw [← linearInfiniteConeK_eq_dualConeK a' hαβ] at hprop2
  refine (forall₂_congr fun x' r ↦ ?_).trans hprop2
  rw [← linearInfiniteStablePrimalAt_def, ← linearInfiniteStableDualAt_def,
    linearInfiniteStablePrimalAt_iff_stableFarkasPrimalAt,
    linearInfiniteStableDualAt_iff_stableFarkasDualAt a' hαβ]

end LocallyConvexDual

/-- **Counterexample to the separately-quantified reading of the stable Farkas characterization for
linear infinite systems.** On $X = \mathbb{R} \times \mathbb{R}$ and $T = \mathrm{Unit}$ with
$a'_{()} = \mathrm{snd}$, $\alpha_{()} = \beta_{()} = 0$, $C = \{(x, y) \mid x^2 \le y\}$, and
$f \equiv 0$, all standing and local hypotheses hold and the separately-quantified equivalence
holds vacuously, yet $\mathrm{epi}\,f^\star + \widetilde{K}$ is not weak$^\star$-closed. -/
theorem exists_counterexample_cor10_separate_quantifiers :
    ∃ (a' : Unit → WeakDual ℝ (ℝ × ℝ)) (α β : Unit → ℝ) (C : Set (ℝ × ℝ))
      (f : (ℝ × ℝ) → EReal),
      InGamma f ∧
      C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      (∃ xBar ∈ C ∩ effectiveDomain f, ∀ t : Unit, α t ≤ a' t xBar ∧ a' t xBar ≤ β t) ∧
      ¬ IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f) +
        linearInfiniteConeK a' α β C) ∧
      ((∀ (x' : WeakDual ℝ (ℝ × ℝ)) (r : ℝ),
          ∀ x ∈ C, (∀ t : Unit, α t ≤ a' t x ∧ a' t x ≤ β t) → ((x' x + r : ℝ) : EReal) ≤ f x) ↔
        (∀ (x' : WeakDual ℝ (ℝ × ℝ)) (r : ℝ),
          ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f) -
            {x'},
          ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) C,
          ∃ lam : Unit →₀ ℝ,
            u' + v' = -∑ t ∈ lam.support, lam t • a' t ∧
            fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f (u' +
              x') +
              supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) C v' ≤
              ((∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) - r : ℝ) :
                EReal))) := by
  let e₁' : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let e₂' : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let a' : Unit → WeakDual ℝ (ℝ × ℝ) := fun _ ↦ e₂'
  let α : Unit → ℝ := fun _ ↦ 0
  let β : Unit → ℝ := fun _ ↦ 0
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}
  let f : (ℝ × ℝ) → EReal := fun _ ↦ (0 : EReal)
  have hf_eq : f = fun p : ℝ × ℝ ↦ (((0 : WeakDual ℝ (ℝ × ℝ)) p + 0 : ℝ) : EReal) := by
    ext p
    have h0 : (0 : WeakDual ℝ (ℝ × ℝ)) p = 0 := rfl
    simp [f, h0]
  have hf_char : f = charIndicator (Set.univ : Set (ℝ × ℝ)) := by
    ext p
    simp [f]
  have hf : InGamma f := by
    rw [hf_eq]
    exact inGamma_affine 0 0
  have hCconv : Convex ℝ C := convex_parabola
  have hCcl : IsClosed C := isClosed_le (continuous_fst.pow 2) continuous_snd
  have hfeas : ∃ xBar ∈ C ∩ effectiveDomain f, ∀ t : Unit, α t ≤ a' t xBar ∧ a' t xBar ≤ β t :=
    ⟨(0, 0), ⟨by simp [C], mem_effectiveDomain_iff.mpr (EReal.coe_ne_top 0)⟩,
      fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨a', α, β, C, f, hf, ⟨(0, 0), by simp [C]⟩, hCconv, hCcl, hfeas, ?_, ?_⟩
  · intro hcl
    have hall := (linearInfinite_stableFarkas_iff_isClosed hf hCconv hCcl hfeas).mpr hcl (-e₁') 0
    have hPrimal : ∀ p ∈ C, (∀ t : Unit, α t ≤ a' t p ∧ a' t p ≤ β t) →
        (((-e₁') p + 0 : ℝ) : EReal) ≤ f p := by
      intro p hpC hbox
      have hp2 : p.2 = 0 := le_antisymm (hbox ()).2 (hbox ()).1
      have hp1_sq : p.1 ^ 2 ≤ 0 := by
        have h : p.1 ^ 2 ≤ p.2 := hpC
        rwa [hp2] at h
      have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1]
      have hneg : (-e₁') p = -p.1 := rfl
      simp [f, hneg, hp1]
    rcases hall.mp hPrimal with ⟨u', hu', v', _, lam, huv, hle⟩
    rw [mem_sub_singleton_iff_add, mem_effectiveDomain_iff, hf_char,
      fenchelConjugate_charIndicator, supportFun_univ_eq_charIndicator_zero,
      ne_eq, charIndicator_eq_top_iff, not_not, Set.mem_singleton_iff] at hu'
    have hu'_eq : u' = e₁' := by
      have h := eq_neg_of_add_eq_zero_left hu'
      simpa using h
    subst hu'_eq
    rw [add_neg_cancel, hf_char, fenchelConjugate_charIndicator,
      supportFun_univ_eq_charIndicator_zero, charIndicator_of_mem (Set.mem_singleton 0),
      zero_add] at hle
    have hrhs : ∑ t ∈ lam.support, (max (-lam t) 0 * α t - max (lam t) 0 * β t) - 0 = 0 := by
      simp [α, β]
    rw [hrhs, EReal.coe_zero] at hle
    have hv10 : v' (1, 0) = -1 := by
      have happ := congr_arg (fun w' : WeakDual ℝ (ℝ × ℝ) ↦ w' (1, 0)) huv
      have h1 : (e₁' + v') (1, 0) = 1 + v' (1, 0) := rfl
      have h2 : (-∑ t ∈ lam.support, lam t • a' t) (1, 0) = 0 := by
        change -(∑ t ∈ lam.support, lam t • a' t) (1, 0) = 0
        rw [weakDual_sum_apply]
        have ha10 : ∀ t : Unit, a' t (1, 0) = 0 := fun _ ↦ rfl
        simp [ha10]
      rw [h1, h2] at happ
      linarith
    exact not_supportFun_parabola_nonpos_of_fst_neg_one v' hv10 hle
  · have hNotPrimal01 : ¬ LinearInfiniteStablePrimalAt a' α β C f 0 1 := by
      rw [linearInfiniteStablePrimalAt_iff]
      intro hall
      have h00 := hall (0, 0) (by simp [C]) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      have h0app : (0 : WeakDual ℝ (ℝ × ℝ)) (0, 0) = 0 := rfl
      rw [h0app, zero_add] at h00
      change ((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at h00
      linarith [EReal.coe_le_coe_iff.mp h00]
    constructor
    · intro hall
      exact absurd (hall 0 1) hNotPrimal01
    · intro hall
      have hDual01 : LinearInfiniteStableDualAt a' α β C f 0 1 := hall 0 1
      exact absurd
        (linearInfiniteStableDualAt_imp_linearInfiniteStablePrimalAt hf.ne_bot hDual01)
        hNotPrimal01

end DualAndStableCorollaries

end Papers.arxiv_2503_04226
