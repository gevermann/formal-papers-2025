module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan A Bergstra, John V Tucker, "Expressing
   entropy and cross-entropy in expansions of common meadows", arXiv:2502.07148 (v1),
   https://arxiv.org/abs/2502.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2502_07148.EntropyExpressions
public import Papers.arxiv_2502_07148.FractermFlattening

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Term Definability of Entropy and Cross-Entropy in Meadow Expansions

Formalizes finitary generalized sums (Definition 3.1), the expansion term-definability framework
for entropy and cross-entropy on finite sample spaces (Definitions 5.1 and 5.2), the incompleteness
of $\mathbb{R}_{\bot, \log_2}$ (Section 1.2 Theorem and Proposition 4.1), the composite operator
analysis for $x \leftmult \log_2 x$ and $x \leftmult x$ (Propositions 5.1 and 5.2), the positive
expressivity theorems for $\mathsf{s}^2(x)$ (Propositions 5.3 and 5.4), the non-definability of
$\leftmult$ over $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$ (Lemma 5.1), and the positive
expressivity theorem for $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ (Proposition 6.1).

## Main declarations

- `finitarySum`, `finitarySum_perm`, `finitarySum_enum_eq`: finitary generalized sums over
  enumerations without repetitions and invariance under reordering.
- `AllowsEntropyExpr`, `AllowsCrossEntropyExpr`: term definability of Shannon entropy and
  cross-entropy on sample spaces of size $n$ over an expansion $\mathbb{R}_{\bot, \log_2, f_1,
  \dots, f_k}$.
- `allowsEntropyExpr_of_allowsCrossEntropyExpr`, `allowsCrossEntropyExpr_one`,
  `allowsEntropyExpr_one`: monotonicity from cross-entropy to entropy and triviality at $n = 1$.
- `not_allowsEntropyExpr_base_two`: $\mathbb{R}_{\bot, \log_2}$ does not allow term definitions of
  entropy for sample spaces of size $n = 2$.
- `allowsEntropyExpr_mulLog2`: $\mathbb{R}_{\bot, \log_2, x \leftmult \log_2 x}$ allows term
  definitions of entropy for all finite sample-space sizes.
- `not_allowsCrossEntropyExpr_mulSelf_two`: $\mathbb{R}_{\bot, \log_2, x \leftmult x}$ does not
  allow term definitions of cross-entropy for sample spaces of size $n = 2$.
- `allowsEntropyExpr_signSq`, `allowsCrossEntropyExpr_signSq`: $\mathbb{R}_{\bot, \log_2,
  \mathsf{s}^2}$ allows term definitions of both entropy and cross-entropy for all finite sizes.
- `not_termDefinable_leftSeqMul_in_signSqLog`: $x \leftmult y$ has no term definition over
  $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$.
- `allowsCrossEntropyExpr_logSqAux`, `allowsEntropyExpr_logSqAux`: $\mathbb{R}_{\bot, \log_2, f}$
  with $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ allows term definitions of both
  cross-entropy and entropy for all finite sizes.

## Source correspondence

In `main.tex` (`arXiv:2502.07148v1`):
- Section 1.2 (`\label{Totality_and_definability}`, unnumbered Theorem) & Section 4,
  Proposition 4.1 (`\label{basic_incompleteness}`): `not_allowsEntropyExpr_base_two`.
- Section 3.1, Definition 3.1 (`\label{preliminaries}`): `finitarySum`, `finitarySum_perm`,
  `finitarySum_enum_eq`.
- Section 5.1, Definitions 5.1 & 5.2: `AllowsEntropyExpr`, `AllowsCrossEntropyExpr`,
  `allowsEntropyExpr_of_allowsCrossEntropyExpr`, `allowsCrossEntropyExpr_one`,
  `allowsEntropyExpr_one`.
- Section 5.2, Propositions 5.1 & 5.2: `allowsEntropyExpr_mulLog2`,
  `not_allowsCrossEntropyExpr_mulSelf_two`.
- Section 5.3, Propositions 5.3 & 5.4, and Lemma 5.1 (`\label{adding_sign}`):
  `allowsEntropyExpr_signSq`, `allowsCrossEntropyExpr_signSq`,
  `not_termDefinable_leftSeqMul_in_signSqLog`.
- Section 6, Proposition 6.1 (`\label{Prop-on-f}`): `allowsCrossEntropyExpr_logSqAux`,
  `allowsEntropyExpr_logSqAux`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07148

open scoped BigOperators CommonMeadow Topology
open Filter PMF

section FinitarySums

variable {K V : Type*}

/-- Finitary generalized sum of a list of common meadow elements (Definition 3.1 of
`arXiv:2502.07148v1`). -/
def finitarySum [Zero K] [Add K] (l : List (CommonMeadow K)) : CommonMeadow K :=
  l.foldr (· + ·) 0

/-- Definitional unfolding of `finitarySum`. -/
lemma finitarySum_def [Zero K] [Add K] (l : List (CommonMeadow K)) :
    finitarySum l = l.foldr (· + ·) 0 := rfl

@[simp]
lemma finitarySum_nil [Zero K] [Add K] :
    (finitarySum [] : CommonMeadow K) = 0 := rfl

@[simp]
lemma finitarySum_cons [Zero K] [Add K] (a : CommonMeadow K) (l : List (CommonMeadow K)) :
    finitarySum (a :: l) = a + finitarySum l := rfl

/-- Finitary generalized sum equals `List.sum` in `CommonMeadow K`. -/
lemma finitarySum_eq_list_sum [Field K] (l : List (CommonMeadow K)) :
    finitarySum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Finitary generalized sum in `CommonMeadow K` is invariant under permutations of the
enumeration. -/
theorem finitarySum_perm [Field K] {l₁ l₂ : List (CommonMeadow K)} (h : l₁.Perm l₂) :
    finitarySum l₁ = finitarySum l₂ := by
  rw [finitarySum_eq_list_sum, finitarySum_eq_list_sum]
  exact h.sum_eq

/-- Evaluating a finitary generalized sum along any enumeration without repetitions of a finite
sample space `V` yields the canonical `Finset.sum` over `V`. -/
theorem finitarySum_enum_eq [Field K] [Fintype V] (f : V → CommonMeadow K)
    (l : List V) (hnodup : l.Nodup) (hmem : ∀ x : V, x ∈ l) :
    finitarySum (l.map f) = ∑ x : V, f x := by
  rw [finitarySum_eq_list_sum]
  have hperm : l.Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList Finset.univ)).2 fun x ↦
      ⟨fun _ ↦ Finset.mem_toList.2 (Finset.mem_univ x), fun _ ↦ hmem x⟩
  rw [(hperm.map f).sum_eq]
  exact @Finset.sum_map_toList V (CommonMeadow K) _ Finset.univ f

end FinitarySums

section DefinabilityFramework

/-- Unary operator interpretation for an expansion $\mathbb{R}_{\bot, \log_2, f_1, \dots, f_k}$:
`none` interprets $\log_2$ and `some op` interprets the extra unary operator `op`. -/
noncomputable def expandOp1 {Op1 : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) :
    Option Op1 → CommonMeadow ℝ → CommonMeadow ℝ
  | none => CommonMeadow.meadowLog2
  | some op => i₁ op

/-- Variable assignment for an entropy expression $\phi^n_H(\alpha)$ over constants $c_0, \dots,
c_{n-1}$ and probability mass function `p : PMF (Fin n)`: `.inl i` evaluates to $c_i$ and
`.inr i` evaluates to $p(i)$. -/
noncomputable def entropyVarEnv {n : ℕ} (c : Fin n ↪ ℝ) (p : PMF (Fin n)) :
    Fin n ⊕ Fin n → CommonMeadow ℝ
  | .inl i => CommonMeadow.ofVal (c i)
  | .inr i => pmfProbMeadow p i

/-- Variable assignment for a cross-entropy expression $\phi^n_H(\alpha, \beta)$ over constants
$c_0, \dots, c_{n-1}$ and probability mass functions `p q : PMF (Fin n)`. -/
noncomputable def crossEntropyVarEnv {n : ℕ} (c : Fin n ↪ ℝ) (p q : PMF (Fin n)) :
    Fin n ⊕ Fin n ⊕ Fin n → CommonMeadow ℝ
  | .inl i => CommonMeadow.ofVal (c i)
  | .inr (.inl i) => pmfProbMeadow p i
  | .inr (.inr i) => pmfProbMeadow q i

/-- Definition 5.1 (`arXiv:2502.07148v1`): an expansion $\mathbb{R}_{\bot, \log_2, f_1, \dots,
f_k}$ allows term expressions for entropy on sample spaces of size `n` if there exists a closed
expression $\phi^n_H(\alpha)$ agreeing with `meadowEntropyInv p` for every $n$-element subset
$V \subseteq \mathbb{R}$, every injective enumeration `c : Fin n ↪ ℝ` of $V$, and every
probability mass function `p : PMF (Fin n)`. -/
def AllowsEntropyExpr {Op1 Op2 : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (n : ℕ) : Prop :=
  ∃ ϕ : MeadowExpr (Option Op1) Op2 (Fin n ⊕ Fin n),
    ∀ (c : Fin n ↪ ℝ) (p : PMF (Fin n)),
      meadowEntropyInv p = ϕ.eval (expandOp1 i₁) i₂ (entropyVarEnv c p)

/-- Definition 5.2 (`arXiv:2502.07148v1`): an expansion $\mathbb{R}_{\bot, \log_2, f_1, \dots,
f_k}$ allows term expressions for cross-entropy on sample spaces of size `n` if there exists a
closed expression $\phi^n_H(\alpha, \beta)$ agreeing with `meadowCrossEntropyInv p q` for every
$n$-element subset $V \subseteq \mathbb{R}$, every injective enumeration `c : Fin n ↪ ℝ` of $V$,
and every pair of probability mass functions `p q : PMF (Fin n)`. -/
def AllowsCrossEntropyExpr {Op1 Op2 : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (n : ℕ) : Prop :=
  ∃ ϕ : MeadowExpr (Option Op1) Op2 (Fin n ⊕ Fin n ⊕ Fin n),
    ∀ (c : Fin n ↪ ℝ) (p q : PMF (Fin n)),
      meadowCrossEntropyInv p q = ϕ.eval (expandOp1 i₁) i₂ (crossEntropyVarEnv c p q)

private def substCrossToEntropy {Op1 Op2 : Type*} {n : ℕ} :
    MeadowExpr (Option Op1) Op2 (Fin n ⊕ Fin n ⊕ Fin n) →
      MeadowExpr (Option Op1) Op2 (Fin n ⊕ Fin n)
  | .zero => .zero
  | .one => .one
  | .bot => .bot
  | .var (.inl i) => .var (.inl i)
  | .var (.inr (.inl i)) => .var (.inr i)
  | .var (.inr (.inr i)) => .var (.inr i)
  | .neg t => .neg (substCrossToEntropy t)
  | .add t₁ t₂ => .add (substCrossToEntropy t₁) (substCrossToEntropy t₂)
  | .mul t₁ t₂ => .mul (substCrossToEntropy t₁) (substCrossToEntropy t₂)
  | .div t₁ t₂ => .div (substCrossToEntropy t₁) (substCrossToEntropy t₂)
  | .ext1 op t => .ext1 op (substCrossToEntropy t)
  | .ext2 op t₁ t₂ => .ext2 op (substCrossToEntropy t₁) (substCrossToEntropy t₂)

private lemma eval_substCrossToEntropy {Op1 Op2 : Type*} {n : ℕ}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (c : Fin n ↪ ℝ) (p : PMF (Fin n))
    (t : MeadowExpr (Option Op1) Op2 (Fin n ⊕ Fin n ⊕ Fin n)) :
    (substCrossToEntropy t).eval (expandOp1 i₁) i₂ (entropyVarEnv c p) =
      t.eval (expandOp1 i₁) i₂ (crossEntropyVarEnv c p p) := by
  induction t with
  | zero | one | bot => rfl
  | var v =>
    rcases v with i | i | i <;> rfl
  | neg t ih => simp [substCrossToEntropy, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [substCrossToEntropy, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [substCrossToEntropy, ih₁, ih₂]
  | div t₁ t₂ ih₁ ih₂ => simp [substCrossToEntropy, ih₁, ih₂]
  | ext1 op t ih => simp [substCrossToEntropy, ih]
  | ext2 op t₁ t₂ ih₁ ih₂ => simp [substCrossToEntropy, ih₁, ih₂]

/-- Section 5.1 (line 610): if an expansion allows term expressions for cross-entropy on sample
spaces of size `n`, then it also allows term expressions for entropy on sample spaces of size
`n`. -/
theorem allowsEntropyExpr_of_allowsCrossEntropyExpr {Op1 Op2 : Type*}
    {i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ}
    {i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ}
    {n : ℕ} (h : AllowsCrossEntropyExpr i₁ i₂ n) :
    AllowsEntropyExpr i₁ i₂ n := by
  rcases h with ⟨ϕ, hϕ⟩
  refine ⟨substCrossToEntropy ϕ, fun c p ↦ ?_⟩
  rw [eval_substCrossToEntropy, ← hϕ c p p]
  rfl

/-- Section 5.1 (line 599): for sample spaces of size `n = 1`, cross-entropy is identically `0`
and therefore definable by the constant term `0` in every expansion. -/
theorem allowsCrossEntropyExpr_one {Op1 Op2 : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) :
    AllowsCrossEntropyExpr i₁ i₂ 1 := by
  refine ⟨.zero, fun _ p q ↦ ?_⟩
  have hp0 : p 0 = 1 := by
    have hsum := p.tsum_coe
    rw [tsum_fintype, Fin.sum_univ_one] at hsum
    exact hsum
  have hq0 : q 0 = 1 := by
    have hsum := q.tsum_coe
    rw [tsum_fintype, Fin.sum_univ_one] at hsum
    exact hsum
  have hsub : p.support ⊆ q.support := by
    intro x _
    fin_cases x
    simp [PMF.mem_support_iff, hq0]
  rw [meadowCrossEntropyInv_eq_ofVal_of_subset hsub, crossEntropyLog2_def, Fin.sum_univ_one,
    hq0, ENNReal.toReal_one, Real.logb_one, mul_zero]
  rfl

/-- Section 5.1 (line 599): for sample spaces of size `n = 1`, entropy is definable by the
constant term `0` in every expansion. -/
theorem allowsEntropyExpr_one {Op1 Op2 : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) :
    AllowsEntropyExpr i₁ i₂ 1 :=
  allowsEntropyExpr_of_allowsCrossEntropyExpr (allowsCrossEntropyExpr_one i₁ i₂)

private def sumTerms {Op1 Op2 α : Type*} :
    List (MeadowExpr Op1 Op2 α) → MeadowExpr Op1 Op2 α
  | [] => .zero
  | t :: ts => .add t (sumTerms ts)

private lemma eval_sumTerms {Op1 Op2 α : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (ρ : α → CommonMeadow ℝ) (ts : List (MeadowExpr Op1 Op2 α)) :
    (sumTerms ts).eval i₁ i₂ ρ = finitarySum (ts.map (·.eval i₁ i₂ ρ)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sumTerms, ih]

end DefinabilityFramework

section IncompletenessBaseTwo

private noncomputable def bernoulliPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype ![ENNReal.ofReal p, ENNReal.ofReal (1 - p)] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

private lemma bernoulliPMF_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF hp0 hp1 0).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

private lemma bernoulliPMF_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF hp0 hp1 1).toReal = 1 - p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private noncomputable def bernoulliBaseEnv (p : ℝ) : Fin 2 ⊕ Fin 2 → CommonMeadow ℝ
  | .inl 0 => CommonMeadow.ofVal 0
  | .inl 1 => CommonMeadow.ofVal 1
  | .inr 0 => CommonMeadow.ofVal p
  | .inr 1 => CommonMeadow.ofVal (1 - p)

private lemma bernoulliBaseEnv_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entropyVarEnv ⟨![(0 : ℝ), 1], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
      (bernoulliPMF hp0 hp1) = bernoulliBaseEnv p := by
  ext v
  rcases v with i | i
  · fin_cases i <;> rfl
  · fin_cases i
    · simp [entropyVarEnv, pmfProbMeadow_def, bernoulliPMF_zero, bernoulliBaseEnv]
    · simp [entropyVarEnv, pmfProbMeadow_def, bernoulliPMF_one, bernoulliBaseEnv]

private lemma baseTerm_differentiableAt_zero
    (t : MeadowExpr (Option Empty) Empty (Fin 2 ⊕ Fin 2))
    (hdef : t.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot) :
    ∃ U ∈ 𝓝 (0 : ℝ), ∃ f : ℝ → ℝ, DifferentiableAt ℝ f 0 ∧
      ∀ p ∈ U, t.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv p) =
        CommonMeadow.ofVal (f p) := by
  induction t with
  | zero =>
    exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, differentiableAt_const 0, fun _ _ ↦ rfl⟩
  | one =>
    exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 1, differentiableAt_const 1, fun _ _ ↦ rfl⟩
  | bot => exact absurd rfl hdef
  | var v =>
    rcases v with i | i
    · fin_cases i
      · exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, differentiableAt_const 0, fun _ _ ↦ rfl⟩
      · exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 1, differentiableAt_const 1, fun _ _ ↦ rfl⟩
    · fin_cases i
      · exact ⟨Set.univ, Filter.univ_mem, id, differentiableAt_id, fun _ _ ↦ rfl⟩
      · refine ⟨Set.univ, Filter.univ_mem, fun p ↦ 1 - p, ?_, fun _ _ ↦ rfl⟩
        exact (differentiableAt_const 1).sub differentiableAt_id
  | neg t ih =>
    have ht0 :
        t.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    rcases ih ht0 with ⟨U, hU, f, hf, hev⟩
    refine ⟨U, hU, fun p ↦ -f p, hf.neg, fun p hp ↦ ?_⟩
    simp [hev p hp]
  | add t₁ t₂ ih₁ ih₂ =>
    have ht1 :
        t₁.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    have ht2 :
        t₂.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    rcases ih₁ ht1 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
    rcases ih₂ ht2 with ⟨U₂, hU₂, f₂, hf₂, hev₂⟩
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun p ↦ f₁ p + f₂ p, hf₁.add hf₂, fun p hp ↦ ?_⟩
    simp [hev₁ p hp.1, hev₂ p hp.2]
  | mul t₁ t₂ ih₁ ih₂ =>
    have ht1 :
        t₁.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    have ht2 :
        t₂.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    rcases ih₁ ht1 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
    rcases ih₂ ht2 with ⟨U₂, hU₂, f₂, hf₂, hev₂⟩
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun p ↦ f₁ p * f₂ p, hf₁.mul hf₂, fun p hp ↦ ?_⟩
    simp [hev₁ p hp.1, hev₂ p hp.2]
  | div t₁ t₂ ih₁ ih₂ =>
    have ht1 :
        t₁.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    have ht2 :
        t₂.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
      intro hbot
      exact hdef (by simp [hbot])
    rcases ih₁ ht1 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
    rcases ih₂ ht2 with ⟨U₂, hU₂, f₂, hf₂, hev₂⟩
    have hf2_ne : f₂ 0 ≠ 0 := by
      intro h0
      have h20 := hev₂ 0 (mem_of_mem_nhds hU₂)
      rw [h0, ← CommonMeadow.zero_eq_ofVal] at h20
      rw [MeadowExpr.eval_div, h20, CommonMeadow.div_zero_right] at hdef
      exact hdef rfl
    have hU₃ : {p : ℝ | f₂ p ≠ 0} ∈ 𝓝 (0 : ℝ) := hf₂.continuousAt.eventually_ne hf2_ne
    refine ⟨U₁ ∩ (U₂ ∩ {p : ℝ | f₂ p ≠ 0}),
      Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃),
      fun p ↦ f₁ p / f₂ p, hf₁.div hf₂ hf2_ne, fun p hp ↦ ?_⟩
    simp only [MeadowExpr.eval_div, hev₁ p hp.1, hev₂ p hp.2.1]
    exact CommonMeadow.div_ofVal_of_ne_zero _ hp.2.2
  | ext1 op t ih =>
    rcases op with _ | op
    · have ht0 :
          t.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
        intro hbot
        exact hdef (by simp [expandOp1, hbot])
      rcases ih ht0 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
      have hf1_pos : 0 < f₁ 0 := by
        by_contra hle
        push Not at hle
        have h10 := hev₁ 0 (mem_of_mem_nhds hU₁)
        exact hdef (by simp [expandOp1, h10, hle])
      have hU₂ : {p : ℝ | 0 < f₁ p} ∈ 𝓝 (0 : ℝ) :=
        hf₁.continuousAt.eventually (Ioi_mem_nhds hf1_pos)
      have hlogb_diff : DifferentiableAt ℝ (fun p ↦ Real.logb 2 (f₁ p)) 0 := by
        have h1 : DifferentiableAt ℝ (fun p ↦ Real.log (f₁ p) / Real.log 2) 0 :=
          ((Real.differentiableAt_log hf1_pos.ne').comp 0 hf₁).div_const (Real.log 2)
        simpa [Real.logb] using h1
      refine ⟨U₁ ∩ {p : ℝ | 0 < f₁ p}, Filter.inter_mem hU₁ hU₂,
        fun p ↦ Real.logb 2 (f₁ p), hlogb_diff, fun p hp ↦ ?_⟩
      simp only [MeadowExpr.eval_ext1, expandOp1, hev₁ p hp.1]
      exact CommonMeadow.meadowLog2_ofVal_of_pos hp.2
    · exact Empty.elim op
  | ext2 op _ _ => exact Empty.elim op

/-- Section 1.2 Theorem & Proposition 4.1 (`\label{basic_incompleteness}`): the algebra
$\mathbb{R}_{\bot, \log_2}$ does not allow entropy of a probability mass function for a sample
space of size $n = 2$ to be defined by a term over $\mathbb{R}_{\bot, \log_2}$. -/
theorem not_allowsEntropyExpr_base_two :
    ¬ AllowsEntropyExpr Empty.elim Empty.elim 2 := by
  rintro ⟨ϕ, hϕ⟩
  let c : Fin 2 ↪ ℝ := ⟨![(0 : ℝ), 1], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hev_all : ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      ϕ.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv p) =
        CommonMeadow.ofVal (-(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))) := by
    intro p hp0 hp1
    have h1 := hϕ c (bernoulliPMF hp0 hp1)
    rw [bernoulliBaseEnv_eq hp0 hp1] at h1
    rw [← h1, meadowEntropyInv_eq_ofVal, shannonEntropyLog2_def, Fin.sum_univ_two,
      bernoulliPMF_zero hp0 hp1, bernoulliPMF_one hp0 hp1, CommonMeadow.ofVal_inj]
    ring
  have hdef0 :
      ϕ.eval (expandOp1 Empty.elim) Empty.elim (bernoulliBaseEnv 0) ≠ CommonMeadow.bot := by
    rw [hev_all le_rfl zero_le_one]
    exact CommonMeadow.ofVal_ne_bot _
  rcases baseTerm_differentiableAt_zero ϕ hdef0 with ⟨U, hU, f, hf, hevU⟩
  let g : ℝ → ℝ := fun p ↦ -(1 - p) * Real.logb 2 (1 - p)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have h1m : DifferentiableAt ℝ (fun p : ℝ ↦ 1 - p) 0 :=
      (differentiableAt_const 1).sub differentiableAt_id
    have hlog1m : DifferentiableAt ℝ (fun p : ℝ ↦ Real.logb 2 (1 - p)) 0 := by
      have h0 : (1 : ℝ) - 0 ≠ 0 := by norm_num
      have h' : DifferentiableAt ℝ (fun p : ℝ ↦ Real.log (1 - p) / Real.log 2) 0 :=
        ((Real.differentiableAt_log h0).comp 0 h1m).div_const (Real.log 2)
      simpa [Real.logb] using h'
    exact h1m.neg.mul hlog1m
  have hfg_diff : DifferentiableAt ℝ (fun p ↦ f p - g p) 0 := hf.sub hg_diff
  have hfg_zero : f 0 - g 0 = 0 := by
    have hf0 : CommonMeadow.ofVal (f 0) = CommonMeadow.ofVal 0 := by
      rw [← hevU 0 (mem_of_mem_nhds hU), hev_all le_rfl zero_le_one]
      simp
    rw [CommonMeadow.ofVal_inj] at hf0
    simp [g, hf0]
  have hslope_tendsto :
      Tendsto (fun h : ℝ ↦ h⁻¹ • ((f (0 + h) - g (0 + h)) - (f 0 - g 0))) (𝓝[>] 0)
        (𝓝 (deriv (fun p ↦ f p - g p) 0)) :=
    (hfg_diff.hasDerivAt.tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev_nhds : ∀ᶠ h : ℝ in 𝓝[>] 0,
      h⁻¹ • ((f (0 + h) - g (0 + h)) - (f 0 - g 0)) = -Real.logb 2 h := by
    have hU_gt : U ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds hU
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hU_gt, hIoo] with h hhU hh01
    have hfh : f h = -(h * Real.logb 2 h + (1 - h) * Real.logb 2 (1 - h)) := by
      have eq1 := hevU h hhU
      rw [hev_all hh01.1.le hh01.2.le, CommonMeadow.ofVal_inj] at eq1
      exact eq1.symm
    rw [zero_add, hfg_zero, sub_zero, hfh, smul_eq_mul, inv_mul_eq_div]
    dsimp only [g]
    have hne : h ≠ 0 := hh01.1.ne'
    field_simp
    ring
  have hneg_logb_tendsto :
      Tendsto (fun h : ℝ ↦ -Real.logb 2 h) (𝓝[>] 0)
        (𝓝 (deriv (fun p ↦ f p - g p) 0)) :=
    hslope_tendsto.congr' hev_nhds
  have hlogb_tendsto_nhds :
      Tendsto (Real.logb 2) (𝓝[>] 0) (𝓝 (-deriv (fun p ↦ f p - g p) 0)) := by
    simpa using hneg_logb_tendsto.neg
  have hlogb_tendsto_atBot : Tendsto (Real.logb 2) (𝓝[>] 0) atBot :=
    (Real.tendsto_logb_nhdsNE_zero (by norm_num)).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  exact not_tendsto_nhds_of_tendsto_atBot hlogb_tendsto_atBot _ hlogb_tendsto_nhds

end IncompletenessBaseTwo

section CompositeOperators

/-- Proposition 5.1 (`arXiv:2502.07148v1`): the expansion $\mathbb{R}_{\bot, \log_2, f}$ with
$f(x) = x \leftmult \log_2 x$ allows term expressions for entropy for all finite sample-space
sizes `n`. -/
theorem allowsEntropyExpr_mulLog2 (n : ℕ) :
    AllowsEntropyExpr (fun (_ : Unit) x ↦ x ⋉ CommonMeadow.meadowLog2 x) Empty.elim n := by
  let ϕ : MeadowExpr (Option Unit) Empty (Fin n ⊕ Fin n) :=
    .neg (sumTerms ((List.finRange n).map fun i ↦ .ext1 (.some ()) (.var (.inr i))))
  refine ⟨ϕ, fun c p ↦ ?_⟩
  rw [meadowEntropyInv_eq_meadowEntropyNeg, meadowEntropyNeg_def]
  simp only [ϕ, MeadowExpr.eval_neg, eval_sumTerms, List.map_map, Function.comp_def,
    MeadowExpr.eval_ext1, expandOp1, MeadowExpr.eval_var, entropyVarEnv]
  rw [finitarySum_enum_eq _ (List.finRange n) (List.nodup_finRange n) List.mem_finRange]

private noncomputable def crossCounterEnv (p : ℝ) : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → CommonMeadow ℝ
  | .inl 0 => CommonMeadow.ofVal 0
  | .inl 1 => CommonMeadow.ofVal 1
  | .inr (.inl 0) => CommonMeadow.ofVal p
  | .inr (.inl 1) => CommonMeadow.ofVal (1 - p)
  | .inr (.inr 0) => CommonMeadow.ofVal 0
  | .inr (.inr 1) => CommonMeadow.ofVal 1

private lemma crossCounterEnv_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    crossEntropyVarEnv ⟨![(0 : ℝ), 1], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
      (bernoulliPMF hp0 hp1) (PMF.pure 1) = crossCounterEnv p := by
  ext v
  rcases v with i | i | i
  · fin_cases i <;> rfl
  · fin_cases i
    · simp [crossEntropyVarEnv, pmfProbMeadow_def, bernoulliPMF_zero, crossCounterEnv]
    · simp [crossEntropyVarEnv, pmfProbMeadow_def, bernoulliPMF_one, crossCounterEnv]
  · fin_cases i
    · simp [crossEntropyVarEnv, pmfProbMeadow_def, PMF.pure_apply, crossCounterEnv]
    · simp [crossEntropyVarEnv, pmfProbMeadow_def, PMF.pure_apply, crossCounterEnv]

private lemma mulSelfTerm_continuousAt_zero
    (t : MeadowExpr (Option Unit) Empty (Fin 2 ⊕ Fin 2 ⊕ Fin 2))
    (hdef : t.eval (expandOp1 fun (_ : Unit) x ↦ x ⋉ x) Empty.elim (crossCounterEnv 0) ≠
      CommonMeadow.bot) :
    ∃ U ∈ 𝓝 (0 : ℝ), ∃ f : ℝ → ℝ, ContinuousAt f 0 ∧
      ∀ p ∈ U, t.eval (expandOp1 fun (_ : Unit) x ↦ x ⋉ x) Empty.elim (crossCounterEnv p) =
        CommonMeadow.ofVal (f p) := by
  let i₁ := expandOp1 fun (_ : Unit) x ↦ x ⋉ x
  induction t with
  | zero => exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, continuousAt_const, fun _ _ ↦ rfl⟩
  | one => exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 1, continuousAt_const, fun _ _ ↦ rfl⟩
  | bot => exact absurd rfl hdef
  | var v =>
    rcases v with i | i | i
    · fin_cases i
      · exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, continuousAt_const, fun _ _ ↦ rfl⟩
      · exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 1, continuousAt_const, fun _ _ ↦ rfl⟩
    · fin_cases i
      · exact ⟨Set.univ, Filter.univ_mem, id, continuousAt_id, fun _ _ ↦ rfl⟩
      · exact ⟨Set.univ, Filter.univ_mem, fun p ↦ 1 - p,
          continuousAt_const.sub continuousAt_id, fun _ _ ↦ rfl⟩
    · fin_cases i
      · exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, continuousAt_const, fun _ _ ↦ rfl⟩
      · exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 1, continuousAt_const, fun _ _ ↦ rfl⟩
  | neg t ih =>
    have ht0 : t.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    rcases ih ht0 with ⟨U, hU, f, hf, hev⟩
    refine ⟨U, hU, fun p ↦ -f p, hf.neg, fun p hp ↦ ?_⟩
    simp [hev p hp]
  | add t₁ t₂ ih₁ ih₂ =>
    have ht1 : t₁.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    have ht2 : t₂.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    rcases ih₁ ht1 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
    rcases ih₂ ht2 with ⟨U₂, hU₂, f₂, hf₂, hev₂⟩
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun p ↦ f₁ p + f₂ p, hf₁.add hf₂, fun p hp ↦ ?_⟩
    simp [hev₁ p hp.1, hev₂ p hp.2]
  | mul t₁ t₂ ih₁ ih₂ =>
    have ht1 : t₁.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    have ht2 : t₂.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    rcases ih₁ ht1 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
    rcases ih₂ ht2 with ⟨U₂, hU₂, f₂, hf₂, hev₂⟩
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun p ↦ f₁ p * f₂ p, hf₁.mul hf₂, fun p hp ↦ ?_⟩
    simp [hev₁ p hp.1, hev₂ p hp.2]
  | div t₁ t₂ ih₁ ih₂ =>
    have ht1 : t₁.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    have ht2 : t₂.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
      intro hbot; exact hdef (by simp [i₁, hbot])
    rcases ih₁ ht1 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
    rcases ih₂ ht2 with ⟨U₂, hU₂, f₂, hf₂, hev₂⟩
    have hf2_ne : f₂ 0 ≠ 0 := by
      intro h0
      have h20 := hev₂ 0 (mem_of_mem_nhds hU₂)
      rw [h0, ← CommonMeadow.zero_eq_ofVal] at h20
      rw [MeadowExpr.eval_div, h20, CommonMeadow.div_zero_right] at hdef
      exact hdef rfl
    have hU₃ : {p : ℝ | f₂ p ≠ 0} ∈ 𝓝 (0 : ℝ) := hf₂.eventually_ne hf2_ne
    refine ⟨U₁ ∩ (U₂ ∩ {p : ℝ | f₂ p ≠ 0}),
      Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃),
      fun p ↦ f₁ p / f₂ p, hf₁.div hf₂ hf2_ne, fun p hp ↦ ?_⟩
    simp only [MeadowExpr.eval_div, hev₁ p hp.1, hev₂ p hp.2.1]
    exact CommonMeadow.div_ofVal_of_ne_zero _ hp.2.2
  | ext1 op t ih =>
    rcases op with _ | _
    · have ht0 : t.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
        intro hbot; exact hdef (by simp [i₁, expandOp1, hbot])
      rcases ih ht0 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
      have hf1_pos : 0 < f₁ 0 := by
        by_contra hle
        push Not at hle
        have h10 := hev₁ 0 (mem_of_mem_nhds hU₁)
        exact hdef (by simp [expandOp1, h10, hle])
      have hU₂ : {p : ℝ | 0 < f₁ p} ∈ 𝓝 (0 : ℝ) := hf₁.eventually (Ioi_mem_nhds hf1_pos)
      have hlogb_cont : ContinuousAt (fun p ↦ Real.logb 2 (f₁ p)) 0 := by
        have h1 : ContinuousAt (fun p ↦ Real.log (f₁ p) / Real.log 2) 0 :=
          ((Real.continuousAt_log hf1_pos.ne').comp hf₁).div_const (Real.log 2)
        simpa [Real.logb] using h1
      refine ⟨U₁ ∩ {p : ℝ | 0 < f₁ p}, Filter.inter_mem hU₁ hU₂,
        fun p ↦ Real.logb 2 (f₁ p), hlogb_cont, fun p hp ↦ ?_⟩
      simp only [MeadowExpr.eval_ext1, expandOp1, hev₁ p hp.1]
      exact CommonMeadow.meadowLog2_ofVal_of_pos hp.2
    · have ht0 : t.eval i₁ Empty.elim (crossCounterEnv 0) ≠ CommonMeadow.bot := by
        intro hbot; exact hdef (by simp [i₁, expandOp1, hbot])
      rcases ih ht0 with ⟨U₁, hU₁, f₁, hf₁, hev₁⟩
      refine ⟨U₁, hU₁, fun p ↦ f₁ p * f₁ p, hf₁.mul hf₁, fun p hp ↦ ?_⟩
      simp only [MeadowExpr.eval_ext1, expandOp1, hev₁ p hp]
      by_cases hfp : f₁ p = 0
      · rw [hfp, mul_zero, ← CommonMeadow.zero_eq_ofVal, CommonMeadow.leftSeqMul_zero_left]
      · simp [hfp]
  | ext2 op _ _ => exact Empty.elim op

/-- Proposition 5.2 (`arXiv:2502.07148v1`): the expansion $\mathbb{R}_{\bot, \log_2, f}$ with
$f(x) = x \leftmult x$ does not allow a term expression for cross-entropy for sample spaces of
size $n = 2$. -/
theorem not_allowsCrossEntropyExpr_mulSelf_two :
    ¬ AllowsCrossEntropyExpr (fun (_ : Unit) x ↦ x ⋉ x) Empty.elim 2 := by
  rintro ⟨ϕ, hϕ⟩
  let c : Fin 2 ↪ ℝ := ⟨![(0 : ℝ), 1], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hev_zero :
      ϕ.eval (expandOp1 fun (_ : Unit) x ↦ x ⋉ x) Empty.elim (crossCounterEnv 0) = 0 := by
    have h1 := hϕ c (bernoulliPMF le_rfl zero_le_one) (PMF.pure 1)
    rw [crossCounterEnv_eq le_rfl zero_le_one] at h1
    rw [← h1]
    have hsub : (bernoulliPMF le_rfl zero_le_one).support ⊆ (PMF.pure (1 : Fin 2)).support := by
      intro i hi
      fin_cases i
      · simp [bernoulliPMF] at hi
      · simp
    rw [meadowCrossEntropyInv_eq_ofVal_of_subset hsub, crossEntropyLog2_def, Fin.sum_univ_two,
      bernoulliPMF_zero le_rfl zero_le_one, bernoulliPMF_one le_rfl zero_le_one]
    simp [PMF.pure_apply, CommonMeadow.zero_eq_ofVal]
  have hdef0 :
      ϕ.eval (expandOp1 fun (_ : Unit) x ↦ x ⋉ x) Empty.elim (crossCounterEnv 0) ≠
        CommonMeadow.bot := by
    rw [hev_zero]
    exact CommonMeadow.zero_ne_bot
  rcases mulSelfTerm_continuousAt_zero ϕ hdef0 with ⟨U, hU, f, _, hevU⟩
  rcases Metric.mem_nhds_iff.1 hU with ⟨ε, hε, hball⟩
  let p : ℝ := min (ε / 2) (1 / 2)
  have hp_pos : 0 < p := lt_min (half_pos hε) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hpU : p ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hbot :
      ϕ.eval (expandOp1 fun (_ : Unit) x ↦ x ⋉ x) Empty.elim (crossCounterEnv p) =
        CommonMeadow.bot := by
    have h1 := hϕ c (bernoulliPMF hp_pos.le hp1) (PMF.pure 1)
    rw [crossCounterEnv_eq hp_pos.le hp1] at h1
    rw [← h1, meadowCrossEntropyInv_eq_bot_iff, Set.not_subset]
    refine ⟨0, ?_, ?_⟩
    · simp only [bernoulliPMF, PMF.mem_support_iff, PMF.ofFintype_apply,
        Matrix.cons_val_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hp_pos
    · simp
  rw [hevU p hpU] at hbot
  exact CommonMeadow.ofVal_ne_bot (f p) hbot

end CompositeOperators

section SignSqAndLogSqAux

private lemma meadow_zero_mul_ofVal {K : Type*} [Field K] (x : K) :
    (0 : CommonMeadow K) * CommonMeadow.ofVal x = 0 := by
  simp [CommonMeadow.zero_eq_ofVal]

private def signSqLastNonzeroTerm {Op2 α : Type*} {n : ℕ} (atom : Fin (n + 1) → α) :
    (k : ℕ) → k < n + 1 → MeadowExpr (Option Unit) Op2 α
  | 0, hk => .var (atom ⟨0, hk⟩)
  | k + 1, hk =>
    let xk : MeadowExpr (Option Unit) Op2 α := .var (atom ⟨k + 1, hk⟩)
    let sxk : MeadowExpr (Option Unit) Op2 α := .ext1 (.some ()) xk
    .add (.mul sxk xk)
      (.mul (.add .one (.neg sxk)) (signSqLastNonzeroTerm atom k (Nat.lt_of_succ_lt hk)))

private lemma eval_signSqLastNonzeroTerm_eq_zero {Op2 α : Type*} {n : ℕ}
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (atom : Fin (n + 1) → α) (ρ : α → CommonMeadow ℝ)
    (p : PMF (Fin (n + 1))) (hatom : ∀ i : Fin (n + 1), ρ (atom i) = pmfProbMeadow p i)
    (k : ℕ) (hk : k < n + 1)
    (hnone : ∀ j : Fin (n + 1), j.1 ≤ k → p j = 0) :
    (signSqLastNonzeroTerm atom k hk).eval
      (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) i₂ ρ = 0 := by
  induction k with
  | zero =>
    simp only [signSqLastNonzeroTerm, MeadowExpr.eval_var, hatom, pmfProbMeadow_eq_zero_iff]
    exact hnone ⟨0, hk⟩ le_rfl
  | succ k ih =>
    have hpk : p ⟨k + 1, hk⟩ = 0 := hnone ⟨k + 1, hk⟩ le_rfl
    have h0k : ρ (atom ⟨k + 1, hk⟩) = 0 := by
      rw [hatom, pmfProbMeadow_eq_zero_iff]
      exact hpk
    have ih_eq := ih (Nat.lt_of_succ_lt hk) fun j hj ↦ hnone j (Nat.le_succ_of_le hj)
    simp only [signSqLastNonzeroTerm, MeadowExpr.eval_add, MeadowExpr.eval_mul,
      MeadowExpr.eval_ext1, expandOp1, MeadowExpr.eval_var, MeadowExpr.eval_one,
      MeadowExpr.eval_neg, h0k, CommonMeadow.meadowSignSq_zero, ih_eq]
    rw [CommonMeadow.zero_eq_ofVal, CommonMeadow.one_eq_ofVal]
    simp

private lemma eval_signSqLastNonzeroTerm_pos {Op2 α : Type*} {n : ℕ}
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (atom : Fin (n + 1) → α) (ρ : α → CommonMeadow ℝ)
    (p : PMF (Fin (n + 1))) (hatom : ∀ i : Fin (n + 1), ρ (atom i) = pmfProbMeadow p i)
    (k : ℕ) (hk : k < n + 1) :
    (∃ j : Fin (n + 1), j.1 ≤ k ∧ p j ≠ 0) →
      ∃ r : ℝ, 0 < r ∧
        (signSqLastNonzeroTerm atom k hk).eval
          (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) i₂ ρ =
          CommonMeadow.ofVal r := by
  induction k with
  | zero =>
    rintro ⟨j, hj0, hpj⟩
    have hj_eq : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
    subst hj_eq
    refine ⟨(p ⟨0, hk⟩).toReal, ENNReal.toReal_pos hpj (p.apply_ne_top _), ?_⟩
    simp [signSqLastNonzeroTerm, hatom, pmfProbMeadow_def]
  | succ k ih =>
    rintro ⟨j, hjk, hpj⟩
    let idx : Fin (n + 1) := ⟨k + 1, hk⟩
    by_cases hp_idx : p idx = 0
    · have hj_ne : j ≠ idx := fun h ↦ hpj (h ▸ hp_idx)
      have hj_le : j.1 ≤ k := Nat.lt_succ_iff.mp (lt_of_le_of_ne hjk (Fin.val_ne_of_ne hj_ne))
      rcases ih (Nat.lt_of_succ_lt hk) ⟨j, hj_le, hpj⟩ with ⟨r, hr_pos, hr_eq⟩
      refine ⟨r, hr_pos, ?_⟩
      have h0 : ρ (atom idx) = 0 := by
        rw [hatom idx, pmfProbMeadow_eq_zero_iff]
        exact hp_idx
      simp only [signSqLastNonzeroTerm, MeadowExpr.eval_add, MeadowExpr.eval_mul,
        MeadowExpr.eval_ext1, expandOp1, MeadowExpr.eval_var, MeadowExpr.eval_one,
        MeadowExpr.eval_neg, idx, h0, CommonMeadow.meadowSignSq_zero, hr_eq]
      rw [CommonMeadow.zero_eq_ofVal, CommonMeadow.one_eq_ofVal, CommonMeadow.mul_ofVal,
        zero_mul, CommonMeadow.neg_ofVal, neg_zero, CommonMeadow.add_ofVal, _root_.add_zero,
        CommonMeadow.mul_ofVal, one_mul, CommonMeadow.add_ofVal, _root_.zero_add]
    · have hidx_pos : 0 < (p idx).toReal := ENNReal.toReal_pos hp_idx (p.apply_ne_top idx)
      refine ⟨(p idx).toReal, hidx_pos, ?_⟩
      have hval : ρ (atom idx) = CommonMeadow.ofVal (p idx).toReal := by
        rw [hatom idx, pmfProbMeadow_def]
      by_cases h_ex : ∃ j' : Fin (n + 1), j'.1 ≤ k ∧ p j' ≠ 0
      · rcases ih (Nat.lt_of_succ_lt hk) h_ex with ⟨r, _, hr_eq⟩
        simp only [signSqLastNonzeroTerm, MeadowExpr.eval_add, MeadowExpr.eval_mul,
          MeadowExpr.eval_ext1, expandOp1, MeadowExpr.eval_var, MeadowExpr.eval_one,
          MeadowExpr.eval_neg, idx, hval, CommonMeadow.meadowSignSq_ofVal_of_ne_zero hidx_pos.ne',
          CommonMeadow.one_mul, hr_eq]
        rw [CommonMeadow.one_eq_ofVal, ← CommonMeadow.sub_eq_add_neg, CommonMeadow.sub_ofVal,
          sub_self, ← CommonMeadow.zero_eq_ofVal, meadow_zero_mul_ofVal, CommonMeadow.add_zero]
      · have hnone : ∀ j' : Fin (n + 1), j'.1 ≤ k → p j' = 0 := by
          intro j' hj'
          by_contra hne
          exact h_ex ⟨j', hj', hne⟩
        have hprev_zero := eval_signSqLastNonzeroTerm_eq_zero i₂ atom ρ p hatom k
          (Nat.lt_of_succ_lt hk) hnone
        simp only [signSqLastNonzeroTerm, MeadowExpr.eval_add, MeadowExpr.eval_mul,
          MeadowExpr.eval_ext1, expandOp1, MeadowExpr.eval_var, MeadowExpr.eval_one,
          MeadowExpr.eval_neg, idx, hval, CommonMeadow.meadowSignSq_ofVal_of_ne_zero hidx_pos.ne',
          CommonMeadow.one_mul, hprev_zero]
        rw [CommonMeadow.one_eq_ofVal, CommonMeadow.zero_eq_ofVal, CommonMeadow.neg_ofVal,
          CommonMeadow.add_ofVal, add_neg_cancel, CommonMeadow.mul_ofVal, zero_mul,
          CommonMeadow.add_ofVal, _root_.add_zero]

/-- Proposition 5.4 (`arXiv:2502.07148v1`): the expansion $\mathbb{R}_{\bot, \log_2,
\mathsf{s}^2}$ allows term expressions for cross-entropy for all finite sample-space sizes `n`. -/
theorem allowsCrossEntropyExpr_signSq (n : ℕ) :
    AllowsCrossEntropyExpr (fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim n := by
  cases n with
  | zero =>
    refine ⟨.zero, fun _ p _ ↦ ?_⟩
    have hsum := p.tsum_coe
    simp at hsum
  | succ m =>
    let tn := signSqLastNonzeroTerm (Op2 := Empty) (fun i : Fin (m + 1) ↦
      (Sum.inr (Sum.inl i) : Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)))
      m (Nat.lt_succ_self m)
    let ϕ : MeadowExpr (Option Unit) Empty (Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)) :=
      .neg (sumTerms ((List.finRange (m + 1)).map fun i ↦
        let ai : MeadowExpr (Option Unit) Empty (Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)) :=
          .var (.inr (.inl i))
        let bi : MeadowExpr (Option Unit) Empty (Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)) :=
          .var (.inr (.inr i))
        let sai : MeadowExpr (Option Unit) Empty (Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)) :=
          .ext1 (.some ()) ai
        .mul ai (.ext1 none (.add (.mul sai bi) (.mul (.add .one (.neg sai)) tn)))))
    refine ⟨ϕ, fun c p q ↦ ?_⟩
    have hex_pos : ∃ j : Fin (m + 1), j.1 ≤ m ∧ p j ≠ 0 := by
      have hne_all : ¬ ∀ j : Fin (m + 1), p j = 0 := by
        intro hall
        have hsum := p.tsum_coe
        rw [tsum_fintype] at hsum
        simp [hall] at hsum
      push Not at hne_all
      rcases hne_all with ⟨j, hpj⟩
      exact ⟨j, Nat.le_of_lt_succ j.2, hpj⟩
    rcases eval_signSqLastNonzeroTerm_pos Empty.elim
      (fun i : Fin (m + 1) ↦ (Sum.inr (Sum.inl i) : Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)))
      (crossEntropyVarEnv c p q) p (fun _ ↦ rfl) m (Nat.lt_succ_self m) hex_pos with
      ⟨r, hr_pos, htn⟩
    rw [meadowCrossEntropyInv_eq_meadowCrossEntropyNeg, meadowCrossEntropyNeg_def]
    simp only [ϕ, MeadowExpr.eval_neg, eval_sumTerms, List.map_map, Function.comp_def,
      MeadowExpr.eval_mul, MeadowExpr.eval_ext1, expandOp1, MeadowExpr.eval_var,
      MeadowExpr.eval_add, MeadowExpr.eval_one, crossEntropyVarEnv]
    rw [finitarySum_enum_eq _ (List.finRange (m + 1)) (List.nodup_finRange (m + 1))
      List.mem_finRange]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : p i = 0
    · have hp0 : pmfProbMeadow p i = 0 := (pmfProbMeadow_eq_zero_iff p i).2 hpi
      have htn' : tn.eval (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim
          (crossEntropyVarEnv c p q) = CommonMeadow.ofVal r := htn
      rw [hp0, CommonMeadow.meadowSignSq_zero, CommonMeadow.leftSeqMul_zero_left, htn',
        pmfProbMeadow_def, CommonMeadow.zero_eq_ofVal, CommonMeadow.one_eq_ofVal,
        CommonMeadow.mul_ofVal, zero_mul, ← CommonMeadow.sub_eq_add_neg, CommonMeadow.sub_ofVal,
        sub_zero, CommonMeadow.mul_ofVal, one_mul, CommonMeadow.add_ofVal, _root_.zero_add,
        CommonMeadow.meadowLog2_ofVal_of_pos hr_pos, CommonMeadow.mul_ofVal, zero_mul]
    · have hp_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi (p.apply_ne_top i)
      have htn' : tn.eval (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim
          (crossEntropyVarEnv c p q) = CommonMeadow.ofVal r := htn
      rw [pmfProbMeadow_def, CommonMeadow.meadowSignSq_ofVal_of_ne_zero hp_pos.ne',
        CommonMeadow.one_mul, CommonMeadow.one_eq_ofVal, ← CommonMeadow.sub_eq_add_neg,
        CommonMeadow.sub_ofVal, sub_self, ← CommonMeadow.zero_eq_ofVal, htn',
        CommonMeadow.zero_eq_ofVal, CommonMeadow.mul_ofVal, zero_mul,
        ← CommonMeadow.zero_eq_ofVal, CommonMeadow.add_zero,
        CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne']

/-- Proposition 5.3 (`arXiv:2502.07148v1`): the expansion $\mathbb{R}_{\bot, \log_2,
\mathsf{s}^2}$ allows term expressions for entropy for all finite sample-space sizes `n`. -/
theorem allowsEntropyExpr_signSq (n : ℕ) :
    AllowsEntropyExpr (fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim n :=
  allowsEntropyExpr_of_allowsCrossEntropyExpr (allowsCrossEntropyExpr_signSq n)

private def exprHasVar {Op1 Op2 α : Type*} (x : α) : MeadowExpr Op1 Op2 α → Prop
  | .zero | .one | .bot => False
  | .var y => y = x
  | .neg t | .ext1 _ t => exprHasVar x t
  | .add t₁ t₂ | .mul t₁ t₂ | .div t₁ t₂ | .ext2 _ t₁ t₂ => exprHasVar x t₁ ∨ exprHasVar x t₂

private lemma eval_eq_of_eq_on_hasVar {Op1 Op2 α : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    {ρ₁ ρ₂ : α → CommonMeadow ℝ} (t : MeadowExpr Op1 Op2 α)
    (h : ∀ x, exprHasVar x t → ρ₁ x = ρ₂ x) :
    t.eval i₁ i₂ ρ₁ = t.eval i₁ i₂ ρ₂ := by
  induction t with
  | zero | one | bot => rfl
  | var y => exact h y rfl
  | neg t ih => simp [ih fun x hx ↦ h x hx]
  | add t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ fun x hx ↦ h x (Or.inl hx), ih₂ fun x hx ↦ h x (Or.inr hx)]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ fun x hx ↦ h x (Or.inl hx), ih₂ fun x hx ↦ h x (Or.inr hx)]
  | div t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ fun x hx ↦ h x (Or.inl hx), ih₂ fun x hx ↦ h x (Or.inr hx)]
  | ext1 op t ih => simp [ih fun x hx ↦ h x hx]
  | ext2 op t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ fun x hx ↦ h x (Or.inl hx), ih₂ fun x hx ↦ h x (Or.inr hx)]

private lemma signSqLogTerm_bot_of_hasVar {α : Type*}
    (t : MeadowExpr (Option Unit) Empty α) (ρ : α → CommonMeadow ℝ)
    {x : α} (hx : exprHasVar x t) (hbot : ρ x = CommonMeadow.bot) :
    t.eval (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim ρ =
      CommonMeadow.bot := by
  induction t with
  | zero | one | bot => exact False.elim hx
  | var y =>
    have hy : y = x := hx
    subst hy
    exact hbot
  | neg t ih => simp [ih hx]
  | add t₁ t₂ ih₁ ih₂ =>
    rcases hx with hx₁ | hx₂
    · simp [ih₁ hx₁]
    · simp [ih₂ hx₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases hx with hx₁ | hx₂
    · simp [ih₁ hx₁]
    · simp [ih₂ hx₂]
  | div t₁ t₂ ih₁ ih₂ =>
    rcases hx with hx₁ | hx₂
    · simp [ih₁ hx₁]
    · simp [ih₂ hx₂]
  | ext1 op t ih =>
    rcases op with _ | _ <;> simp [expandOp1, ih hx]
  | ext2 op _ _ => exact Empty.elim op

/-- Lemma 5.1 (second part, `arXiv:2502.07148v1`): left-sequential multiplication $x \leftmult y$
has no term definition over $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$. -/
theorem not_termDefinable_leftSeqMul_in_signSqLog :
    ¬ ∃ t : MeadowExpr (Option Unit) Empty (Fin 2),
      ∀ x y : CommonMeadow ℝ,
        x ⋉ y =
          t.eval (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim ![x, y] := by
  rintro ⟨t, ht⟩
  have hno1 : ¬ exprHasVar (1 : Fin 2) t := by
    intro h1
    have h0 : (0 : CommonMeadow ℝ) ⋉ CommonMeadow.bot = CommonMeadow.bot := by
      rw [ht 0 CommonMeadow.bot]
      exact signSqLogTerm_bot_of_hasVar t ![0, CommonMeadow.bot] h1 rfl
    simp at h0
  have heq :
      t.eval (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim
        ![1, CommonMeadow.bot] =
      t.eval (expandOp1 fun (_ : Unit) ↦ CommonMeadow.meadowSignSq) Empty.elim ![1, 0] := by
    refine eval_eq_of_eq_on_hasVar _ _ t fun i hi ↦ ?_
    fin_cases i
    · rfl
    · exact absurd hi hno1
  have h1bot := ht 1 CommonMeadow.bot
  have h1zero := ht 1 0
  rw [heq, ← h1zero] at h1bot
  simp at h1bot

/-- Proposition 6.1 (`\label{Prop-on-f}`, cross-entropy): the expansion $\mathbb{R}_{\bot,
\log_2, f}$ with $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ allows term definitions
of cross-entropy for sample spaces of all finite sizes `n`. -/
theorem allowsCrossEntropyExpr_logSqAux (n : ℕ) :
    AllowsCrossEntropyExpr Empty.elim (fun (_ : Unit) x y ↦ CommonMeadow.logSqAux x y) n := by
  let ϕ : MeadowExpr (Option Empty) Unit (Fin n ⊕ Fin n ⊕ Fin n) :=
    .neg (sumTerms ((List.finRange n).map fun i ↦
      .ext2 () (.var (.inr (.inl i))) (.var (.inr (.inr i)))))
  refine ⟨ϕ, fun c p q ↦ ?_⟩
  rw [meadowCrossEntropyInv_eq_meadowCrossEntropyNeg, meadowCrossEntropyNeg_def]
  simp only [ϕ, MeadowExpr.eval_neg, eval_sumTerms, List.map_map, Function.comp_def,
    MeadowExpr.eval_ext2, MeadowExpr.eval_var, crossEntropyVarEnv]
  rw [finitarySum_enum_eq _ (List.finRange n) (List.nodup_finRange n) List.mem_finRange]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · have hp0 : pmfProbMeadow p i = 0 := (pmfProbMeadow_eq_zero_iff p i).2 hpi
    rw [hp0, pmfProbMeadow_def, CommonMeadow.logSqAux_zero_ofVal, CommonMeadow.leftSeqMul_zero_left]
  · have hp_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi (p.apply_ne_top i)
    by_cases hqi : q i = 0
    · have hq0 : pmfProbMeadow q i = 0 := (pmfProbMeadow_eq_zero_iff q i).2 hqi
      rw [pmfProbMeadow_def, hq0, CommonMeadow.logSqAux_ofVal_zero hp_pos.ne',
        CommonMeadow.meadowLog2_zero, CommonMeadow.leftSeqMul_bot_right_of_ne_zero hp_pos.ne']
    · have hq_pos : 0 < (q i).toReal := ENNReal.toReal_pos hqi (q.apply_ne_top i)
      rw [pmfProbMeadow_def, pmfProbMeadow_def,
        CommonMeadow.logSqAux_ofVal_of_ne_zero hp_pos.ne' hq_pos.ne',
        CommonMeadow.meadowLog2_ofVal_of_pos hq_pos,
        CommonMeadow.leftSeqMul_ofVal_of_ne_zero hp_pos.ne', CommonMeadow.mul_ofVal,
        CommonMeadow.ofVal_inj]
      have hlog_sq : Real.logb 2 ((q i).toReal ^ 2) / 2 = Real.logb 2 (q i).toReal := by
        rw [sq, Real.logb_mul hq_pos.ne' hq_pos.ne']
        ring
      rw [hlog_sq]

/-- Proposition 6.1 (`\label{Prop-on-f}`, entropy): the expansion $\mathbb{R}_{\bot, \log_2, f}$
with $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ allows term definitions of entropy for
sample spaces of all finite sizes `n`. -/
theorem allowsEntropyExpr_logSqAux (n : ℕ) :
    AllowsEntropyExpr Empty.elim (fun (_ : Unit) x y ↦ CommonMeadow.logSqAux x y) n :=
  allowsEntropyExpr_of_allowsCrossEntropyExpr (allowsCrossEntropyExpr_logSqAux n)

end SignSqAndLogSqAux

end Papers.arxiv_2502_07148
