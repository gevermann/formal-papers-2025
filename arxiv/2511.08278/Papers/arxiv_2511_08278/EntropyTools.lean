module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Base-$q$ Entropy Calculus and One-Time Pad Uniformity Tools

This module provides reusable $q$-ary Shannon entropy, conditional entropy, mutual information,
and conditional mutual information wrappers over a finite alphabet `F`, deterministic-function
and finite-tuple entropy calculus, and uniformity / one-time-pad independence lemmas used in
the formalization of arXiv:2511.08278v1 under standard Lean axioms.

## Main declarations

- `qaryEntropyRV`, `qaryCondEntropyRV`, `qaryMutualInfoRV`, `qaryCondMutualInfoRV` and their
  `_def` lemmas, nonnegativity, cardinality upper bounds, conditioning-reduces-entropy, and
  chain rules.
- `shannonEntropyRVReal_pi_finset_le_sum`, `condEntropyRVReal_eq_zero_trans`,
  `condEntropyRVReal_eq_zero_of_subset`, `condEntropyRVReal_eq_zero_coord`,
  `shannonEntropyRVReal_le_of_condEntropy_eq_zero`, `toReal_mutualInfoRV_le_of_condEntropy_eq_zero`,
  `mutualInfoRV_eq_zero_of_condEntropy_eq_zero`, `mutualInfoRV_prod_eq_zero_of_indep`,
  `condEntropyRVReal_pi_eq_zero_of_forall`, `condEntropyRVReal_add_left_eq`,
  `condEntropyRVReal_sub_eq_zero`.
- `shannonEntropyRVReal_of_map_eq_uniformFintype`, `qaryEntropyRV_uniform_pi`,
  `map_add_and_indepFun_of_uniform_indepFun`, `indepFun_of_bij_uniform`,
  `map_uniformFintype_of_prod`, `map_uniformFintype_comp_bij`.

## Source correspondence

Supports the base-$q$ information-theoretic inequalities, deterministic dependency chains, and
one-time-pad security arguments throughout Sections II–V of `arXiv:2511.08278v1`
(`rdcds.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2511_08278

/-! ### Base-$q$ entropy and mutual information wrappers -/

section QaryEntropy

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]

/-- Base-$q$ Shannon entropy $H_q(U) = H(U) / \log |F|$ of a random variable $U : \Omega \to X$
measured in $q$-ary units with $q = |F|$. -/
def qaryEntropyRV (F : Type*) [Fintype F] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryEntropyRV`. -/
lemma qaryEntropyRV_def (F : Type*) [Fintype F] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    qaryEntropyRV F U P = shannonEntropyRVReal U P / Real.log (Fintype.card F) := rfl

/-- Base-$q$ conditional Shannon entropy $H_q(U \mid V) = H(U \mid V) / \log |F|$. -/
def qaryCondEntropyRV (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryCondEntropyRV`. -/
lemma qaryCondEntropyRV_def (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryCondEntropyRV F U V P = condEntropyRVReal U V P / Real.log (Fintype.card F) := rfl

/-- Base-$q$ mutual information $I_q(U; V) = I(U; V)_{\mathbb{R}} / \log |F|$. -/
def qaryMutualInfoRV (F : Type*) [Fintype F] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryMutualInfoRV`. -/
lemma qaryMutualInfoRV_def (F : Type*) [Fintype F] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryMutualInfoRV F U V P = (mutualInfoRV U V P).toReal / Real.log (Fintype.card F) := rfl

/-- Base-$q$ conditional mutual information $I_q(U; V \mid W) = I(U; V \mid W) / \log |F|$. -/
def qaryCondMutualInfoRV (F : Type*) [Fintype F] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryCondMutualInfoRV`. -/
lemma qaryCondMutualInfoRV_def (F : Type*) [Fintype F] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    qaryCondMutualInfoRV F U V W P =
      condMutualInfoRVReal U V W P / Real.log (Fintype.card F) := rfl

private lemma log_card_nonneg (F : Type*) [Fintype F] : 0 ≤ Real.log (Fintype.card F) := by
  rcases eq_or_ne (Fintype.card F) 0 with h0 | hne
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hne))

private lemma log_card_pos {F : Type*} [Fintype F] (hcard : 2 ≤ Fintype.card F) :
    0 < Real.log (Fintype.card F) :=
  Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hcard))

/-- Base-$q$ Shannon entropy of a random variable under a probability measure is nonnegative. -/
theorem qaryEntropyRV_nonneg (F : Type*) [Fintype F] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ qaryEntropyRV F U P :=
  div_nonneg (shannonEntropyReal_nonneg _) (log_card_nonneg F)

/-- Base-$q$ conditional Shannon entropy under a probability measure is nonnegative. -/
theorem qaryCondEntropyRV_nonneg (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ qaryCondEntropyRV F U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) (log_card_nonneg F)

/-- Base-$q$ mutual information is nonnegative. -/
theorem qaryMutualInfoRV_nonneg (F : Type*) [Fintype F] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ qaryMutualInfoRV F U V P :=
  div_nonneg ENNReal.toReal_nonneg (log_card_nonneg F)

/-- Base-$q$ conditional mutual information under a probability measure is nonnegative. -/
theorem qaryCondMutualInfoRV_nonneg (F : Type*) [Fintype F] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    0 ≤ qaryCondMutualInfoRV F U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (log_card_nonneg F)

/-- Base-$q$ Shannon entropy is bounded above by $\log |X| / \log |F|$. -/
theorem qaryEntropyRV_le_log_card (F : Type*) [Fintype F] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    qaryEntropyRV F U P ≤ Real.log (Fintype.card X) / Real.log (Fintype.card F) :=
  div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card _) (log_card_nonneg F)

/-- Base-$q$ Shannon entropy of a tuple of $|\iota|$ symbols from `F` is at most $|\iota|$. -/
theorem qaryEntropyRV_pi_le (F : Type*) {ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace F] [MeasurableSingletonClass F] (U : Ω → (ι → F)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryEntropyRV F U P ≤ Fintype.card ι := by
  have hle := qaryEntropyRV_le_log_card F U P
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow] at hle
  by_cases h0 : Real.log (Fintype.card F) = 0
  · simp only [qaryEntropyRV_def, h0, div_zero] at hle ⊢
    exact le_trans hle (Nat.cast_nonneg _)
  · rwa [mul_div_cancel_right₀ _ h0] at hle

/-- Base-$q$ Shannon entropy of an `m`-symbol vector over `F` is at most `m`. -/
theorem qaryEntropyRV_fin_le (F : Type*) [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {m : ℕ} (U : Ω → (Fin m → F)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryEntropyRV F U P ≤ m := by
  simpa using qaryEntropyRV_pi_le F U P

/-- Conditioning reduces base-$q$ Shannon entropy: $H_q(U \mid V) \le H_q(U)$. -/
theorem qaryCondEntropyRV_le_qaryEntropyRV (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    qaryCondEntropyRV F U V P ≤ qaryEntropyRV F U P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV) (log_card_nonneg F)

/-- Base-$q$ mutual information identity $I_q(U; V) = H_q(U) - H_q(U \mid V)$. -/
theorem qaryMutualInfoRV_eq_sub_qaryCondEntropyRV (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    qaryMutualInfoRV F U V P = qaryEntropyRV F U P - qaryCondEntropyRV F U V P := by
  rw [qaryMutualInfoRV_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div,
    qaryEntropyRV_def, qaryCondEntropyRV_def]

/-- Base-$q$ conditional mutual information identity
$I_q(U; V \mid W) = H_q(U \mid W) - H_q(U \mid V, W)$. -/
theorem qaryCondMutualInfoRV_eq_sub (F : Type*) [Fintype F] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    qaryCondMutualInfoRV F U V W P =
      qaryCondEntropyRV F U W P - qaryCondEntropyRV F U (fun ω ↦ (V ω, W ω)) P := by
  rw [qaryCondMutualInfoRV_def, condMutualInfoRVReal_eq_cond_sub hU hV hW, sub_div,
    qaryCondEntropyRV_def, qaryCondEntropyRV_def]

/-- Base-$q$ chain rule for joint entropy: $H_q(U, V) = H_q(V) + H_q(U \mid V)$. -/
theorem qaryEntropyRV_prod_eq_right (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    qaryEntropyRV F (fun ω ↦ (U ω, V ω)) P = qaryEntropyRV F V P + qaryCondEntropyRV F U V P := by
  rw [qaryEntropyRV_def, shannonEntropyRVReal_prod_eq_right hU hV, add_div,
    qaryEntropyRV_def, qaryCondEntropyRV_def]

/-- Base-$q$ conditional chain rule: $H_q(U, V \mid W) = H_q(V \mid W) + H_q(U \mid V, W)$. -/
theorem qaryCondEntropyRV_prod_left (F : Type*) [Fintype F] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    qaryCondEntropyRV F (fun ω ↦ (U ω, V ω)) W P =
      qaryCondEntropyRV F V W P + qaryCondEntropyRV F U (fun ω ↦ (V ω, W ω)) P := by
  rw [qaryCondEntropyRV_def, condEntropyRVReal_prod_left hU hV hW, add_div,
    qaryCondEntropyRV_def, qaryCondEntropyRV_def]

/-- Base-$q$ subadditivity of joint entropy: $H_q(U, V) \le H_q(U) + H_q(V)$. -/
theorem qaryEntropyRV_prod_le_add (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    qaryEntropyRV F (fun ω ↦ (U ω, V ω)) P ≤ qaryEntropyRV F U P + qaryEntropyRV F V P := by
  rw [qaryEntropyRV_def, qaryEntropyRV_def, qaryEntropyRV_def, ← add_div]
  exact div_le_div_of_nonneg_right (shannonEntropyRVReal_prod_le_add hU hV) (log_card_nonneg F)

/-- Base-$q$ conditional entropy is zero iff real-valued conditional entropy is zero
(for $|F| \ge 2$). -/
theorem qaryCondEntropyRV_eq_zero_iff {F : Type*} [Fintype F] (hcard : 2 ≤ Fintype.card F)
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryCondEntropyRV F U V P = 0 ↔ condEntropyRVReal U V P = 0 := by
  rw [qaryCondEntropyRV_def, div_eq_zero_iff, or_iff_left (log_card_pos hcard).ne']

/-- Base-$q$ mutual information is zero iff `mutualInfoRV` is zero (for $|F| \ge 2$). -/
theorem qaryMutualInfoRV_eq_zero_iff {F : Type*} [Fintype F] (hcard : 2 ≤ Fintype.card F)
    [Finite X] [Finite Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsFiniteMeasure P] :
    qaryMutualInfoRV F U V P = 0 ↔ mutualInfoRV U V P = 0 := by
  rw [qaryMutualInfoRV_def, div_eq_zero_iff, or_iff_left (log_card_pos hcard).ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfoRV_ne_top_of_fintype U V P)]

/-- Base-$q$ mutual information is symmetric: $I_q(U; V) = I_q(V; U)$. -/
theorem qaryMutualInfoRV_comm (F : Type*) [Fintype F] [MeasurableSpace X] [MeasurableSpace Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    qaryMutualInfoRV F U V P = qaryMutualInfoRV F V U P := by
  rw [qaryMutualInfoRV_def, mutualInfoRV_comm hU hV, qaryMutualInfoRV_def]

/-- Base-$q$ conditional mutual information is symmetric in its first two arguments. -/
theorem qaryCondMutualInfoRV_comm (F : Type*) [Fintype F] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    qaryCondMutualInfoRV F U V W P = qaryCondMutualInfoRV F V U W P := by
  rw [qaryCondMutualInfoRV_def, condMutualInfoRVReal_comm hU hV hW, qaryCondMutualInfoRV_def]

/-- Base-$q$ conditional mutual information is at most base-$q$ conditional entropy:
$I_q(U; V \mid W) \le H_q(U \mid W)$. -/
theorem qaryCondMutualInfoRV_le_qaryCondEntropyRV (F : Type*) [Fintype F] [Fintype X] [Fintype Y]
    [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    qaryCondMutualInfoRV F U V W P ≤ qaryCondEntropyRV F U W P := by
  rw [qaryCondMutualInfoRV_eq_sub F hU hV hW]
  exact sub_le_self _ (qaryCondEntropyRV_nonneg F U (fun ω ↦ (V ω, W ω)) P)

end QaryEntropy

/-! ### Finite-tuple and deterministic-function entropy calculus -/

section DeterministicCalculus

private def finsetInsertEquiv {I : Type*} [DecidableEq I] (α : I → Type*)
    {a : I} {s : Finset I} (has : a ∉ s) :
    (∀ i : ↥(insert a s), α i.1) ≃ α a × (∀ j : ↥s, α j.1) where
  toFun f := (f ⟨a, Finset.mem_insert_self a s⟩, fun j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
  invFun p i := if h : i.1 = a then cast (congrArg α h.symm) p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := by
    ext ⟨i, hi⟩; dsimp only
    by_cases h : i = a
    · subst h; rw [dite_eq_left_of_eq_true (eq_true rfl), cast_eq]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
  right_inv := fun ⟨x, g⟩ ↦ by
    ext1
    · dsimp only; rw [dite_eq_left_of_eq_true (eq_true rfl), cast_eq]
    · funext ⟨j, hj⟩; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (fun h' : j = a ↦ has (h' ▸ hj)))]

private def finsetInsertMeasEquiv {I : Type*} [DecidableEq I] (α : I → Type*)
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {a : I} {s : Finset I} (has : a ∉ s) :
    (∀ i : ↥(insert a s), α i.1) ≃ᵐ α a × (∀ j : ↥s, α j.1) where
  toEquiv := finsetInsertEquiv α has
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- **Subadditivity over a finite index subset**: for any finite set `S : Finset I` and random
variables `(U i)_{i \in I}`, $H((U_i)_{i \in S}) \le \sum_{i \in S} H(U_i)$. -/
theorem shannonEntropyRVReal_pi_finset_le_sum {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (S : Finset I) (U : ∀ i : I, Ω → α i)
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) :
    shannonEntropyRVReal (fun ω (i : S) ↦ U i.1 ω) P ≤
      ∑ i ∈ S, shannonEntropyRVReal (U i) P := by
  induction S using Finset.induction_on with
  | empty =>
    let x₀ : ∀ i : ↥(∅ : Finset I), α i.1 := fun i ↦ False.elim (Finset.notMem_empty _ i.2)
    rw [show (fun ω (i : ↥(∅ : Finset I)) ↦ U i.1 ω) = fun _ ↦ x₀ by
        funext ω i; exact False.elim (Finset.notMem_empty _ i.2),
      shannonEntropyRVReal_const, Finset.sum_empty]
  | insert a s has ih =>
    let e := finsetInsertMeasEquiv α has
    have hcomp : (e ∘ fun ω (i : ↥(insert a s)) ↦ U i.1 ω) =
        fun ω ↦ (U a ω, fun j : ↥s ↦ U j.1 ω) := rfl
    rw [← shannonEntropyRVReal_comp_equiv e (AEMeasurable.of_eval fun i ↦ hU i.1), hcomp,
      Finset.sum_insert has]
    exact (shannonEntropyRVReal_prod_le_add (hU a) (AEMeasurable.of_eval fun j ↦ hU j.1)).trans
      (add_le_add_right ih _)

/-- Base-$q$ subadditivity over a finite index subset:
$H_q((U_i)_{i \in S}) \le \sum_{i \in S} H_q(U_i)$. -/
theorem qaryEntropyRV_pi_finset_le_sum (F : Type*) [Fintype F] {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (S : Finset I) (U : ∀ i : I, Ω → α i)
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) :
    qaryEntropyRV F (fun ω (i : S) ↦ U i.1 ω) P ≤ ∑ i ∈ S, qaryEntropyRV F (U i) P := by
  simp only [qaryEntropyRV_def, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (shannonEntropyRVReal_pi_finset_le_sum S U hU)
    (log_card_nonneg F)

section ZeroAndMonotonicity

variable {Ω X Y Z W_ty : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace W_ty] [MeasurableSingletonClass W_ty]

/-- Left projection bound for conditional entropy:
$H(U \mid W) \le H((U, V) \mid W)$. -/
theorem condEntropyRVReal_le_prod_left [Fintype Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntropyRVReal U W P ≤ condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := by
  have hswap : condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRVReal (fun ω ↦ (V ω, U ω)) W P := by
    change _ = condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, V ω)) W P
    exact (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hV) hW).symm
  rw [hswap, condEntropyRVReal_prod_left hV hU hW]
  exact le_add_of_nonneg_right (condEntropyRVReal_nonneg V (fun ω ↦ (U ω, W ω)) P)

/-- If $H(U \mid W) = 0$ and $H(V \mid W) = 0$, then $H((U, V) \mid W) = 0$. -/
theorem condEntropyRVReal_prod_left_eq_zero [Fintype Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hUW : condEntropyRVReal U W P = 0)
    (hVW : condEntropyRVReal V W P = 0) :
    condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P = 0 := by
  have h0 : condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = 0 := le_antisymm
    ((condEntropyRVReal_prod_right_le hU hV hW).trans_eq hUW) (condEntropyRVReal_nonneg U _ P)
  rw [condEntropyRVReal_prod_left hU hV hW, hVW, h0, add_zero]

/-- **Transitivity of deterministic determination**: if $H(U \mid V) = 0$ and $H(V \mid W) = 0$,
then $H(U \mid W) = 0$. -/
theorem condEntropyRVReal_eq_zero_trans [Fintype Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hUV : condEntropyRVReal U V P = 0)
    (hVW : condEntropyRVReal V W P = 0) :
    condEntropyRVReal U W P = 0 := by
  have hswap : condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P =
      condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P := by
    change _ = condEntropyRVReal U (MeasurableEquiv.prodComm ∘ fun ω ↦ (V ω, W ω)) P
    exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hV.prodMk hW)).symm
  have hdrop0 : condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = 0 := le_antisymm
    ((hswap ▸ condEntropyRVReal_prod_right_le hU hW hV).trans_eq hUV)
    (condEntropyRVReal_nonneg U _ P)
  have hpair0 : condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P = 0 := by
    rw [condEntropyRVReal_prod_left hU hV hW, hVW, hdrop0, add_zero]
  exact le_antisymm ((condEntropyRVReal_le_prod_left hU hV hW).trans_eq hpair0)
    (condEntropyRVReal_nonneg U W P)

/-- Deterministic post-processing preserves zero conditional entropy: if $H(U \mid V) = 0$ and
`f : X → Z` is measurable, then $H(f \circ U \mid V) = 0$. -/
theorem condEntropyRVReal_comp_of_condEntropy_eq_zero [Fintype Z] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : X → Z} (hf : Measurable f) (hUV : condEntropyRVReal U V P = 0) :
    condEntropyRVReal (f ∘ U) V P = 0 :=
  condEntropyRVReal_eq_zero_trans (hf.comp_aemeasurable hU) hU hV
    (condEntropyRVReal_comp_self hf hU) hUV

/-- Conditional Shannon entropy is bounded above by the conditioning variable's Shannon entropy
whenever $H(U \mid V) = 0$: $H(U) \le H(V)$. -/
theorem shannonEntropyRVReal_le_of_condEntropy_eq_zero {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV : condEntropyRVReal U V P = 0) :
    shannonEntropyRVReal U P ≤ shannonEntropyRVReal V P := by
  linarith [shannonEntropyRVReal_prod_eq_left hU hV, shannonEntropyRVReal_prod_eq_right hU hV,
    condEntropyRVReal_nonneg V U P]

/-- Base-$q$ version of `shannonEntropyRVReal_le_of_condEntropy_eq_zero`: if $H(U \mid V) = 0$,
then $H_q(U) \le H_q(V)$. -/
theorem qaryEntropyRV_le_of_condEntropy_eq_zero (F : Type*) [Fintype F] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV : condEntropyRVReal U V P = 0) :
    qaryEntropyRV F U P ≤ qaryEntropyRV F V P :=
  div_le_div_of_nonneg_right (shannonEntropyRVReal_le_of_condEntropy_eq_zero hU hV hUV)
    (log_card_nonneg F)

/-- Data-processing monotonicity of mutual information under deterministic conditional vanishing:
if $H(U \mid V) = 0$, then $I(U; W)_{\mathbb{R}} \le I(V; W)_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_le_of_condEntropy_eq_zero [Finite Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) (hUV : condEntropyRVReal U V P = 0) :
    (mutualInfoRV U W P).toReal ≤ (mutualInfoRV V W P).toReal := by
  let _ : Fintype Z := Fintype.ofFinite Z
  have hdpi : mutualInfoRV U W P ≤ mutualInfoRV (fun ω ↦ (U ω, V ω)) W P :=
    mutualInfoRV_comp_le (hU.prodMk hV) hW measurable_fst measurable_id
  have hdpi_real := ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ P) hdpi
  linarith [toReal_mutualInfoRV_eq_add_sub_joint (hU.prodMk hV) hW,
    shannonEntropyRVReal_prod_eq_right hU hV, shannonEntropyRVReal_prod_eq_right (hU.prodMk hV) hW,
    condEntropyRVReal_prod_left hU hV hW, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hW,
    condEntropyRVReal_nonneg U (fun ω ↦ (V ω, W ω)) P]

/-- Base-$q$ mutual information monotonicity under deterministic conditional vanishing:
if $H(U \mid V) = 0$, then $I_q(U; W) \le I_q(V; W)$. -/
theorem qaryMutualInfoRV_le_of_condEntropy_eq_zero (F : Type*) [Fintype F] [Finite Z] {U : Ω → X}
    {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) (hUV : condEntropyRVReal U V P = 0) :
    qaryMutualInfoRV F U W P ≤ qaryMutualInfoRV F V W P :=
  div_le_div_of_nonneg_right (toReal_mutualInfoRV_le_of_condEntropy_eq_zero hU hV hW hUV)
    (log_card_nonneg F)

/-- If $I(V; W) = 0$ and $H(U \mid V) = 0$, then $I(U; W) = 0$. -/
theorem mutualInfoRV_eq_zero_of_condEntropy_eq_zero [Finite Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) (hVW : mutualInfoRV V W P = 0)
    (hUV : condEntropyRVReal U V P = 0) :
    mutualInfoRV U W P = 0 := by
  have hle := toReal_mutualInfoRV_le_of_condEntropy_eq_zero hU hV hW hUV
  rw [hVW, ENNReal.toReal_zero] at hle
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right
    (mutualInfoRV_ne_top_of_fintype U W P)

/-- If $I(V; W) = 0$, $H(U_1 \mid V) = 0$, and $H(U_2 \mid V) = 0$, then
$I((U_1, U_2); W) = 0$. -/
theorem mutualInfoRV_prod_eq_zero_of_indep [Fintype Z] [Finite W_ty] {U₁ : Ω → X} {U₂ : Ω → Y}
    {V : Ω → Z} {W : Ω → W_ty} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hVW : mutualInfoRV V W P = 0) (hU₁V : condEntropyRVReal U₁ V P = 0)
    (hU₂V : condEntropyRVReal U₂ V P = 0) :
    mutualInfoRV (fun ω ↦ (U₁ ω, U₂ ω)) W P = 0 :=
  mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hU₁.prodMk hU₂) hV hW hVW
    (condEntropyRVReal_prod_left_eq_zero hU₁ hU₂ hV hU₁V hU₂V)

/-- Chain rule for mutual information in the second argument:
$I(U; (V, W))_{\mathbb{R}} = I(U; W)_{\mathbb{R}} + I(U; V \mid W)$. -/
theorem toReal_mutualInfoRV_prod_right [Fintype Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U W P).toReal + condMutualInfoRVReal U V W P := by
  have hcm : condMutualInfoRVReal U V W P =
      condEntropyRVReal V W P - condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P := by
    rw [condMutualInfoRVReal_comm hU hV hW, condMutualInfoRVReal_eq_cond_sub hV hU hW]
  have hswap : condEntropyRVReal V (fun ω ↦ (W ω, U ω)) P =
      condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P := by
    change condEntropyRVReal V (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, W ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hV (hU.prodMk hW)
  linarith [toReal_mutualInfoRV_eq_add_sub_joint hU (hV.prodMk hW),
    shannonEntropyRVReal_prod_eq_right hV hW, shannonEntropyRVReal_prod_eq_left hU (hV.prodMk hW),
    condEntropyRVReal_prod_left hV hW hU, toReal_mutualInfoRV_eq_add_sub_joint hU hW,
    shannonEntropyRVReal_prod_eq_left hU hW]

/-- Base-$q$ mutual information chain rule:
$I_q(U; (V, W)) = I_q(U; W) + I_q(U; V \mid W)$. -/
theorem qaryMutualInfoRV_prod_right (F : Type*) [Fintype F] [Fintype Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    qaryMutualInfoRV F U (fun ω ↦ (V ω, W ω)) P =
      qaryMutualInfoRV F U W P + qaryCondMutualInfoRV F U V W P := by
  rw [qaryMutualInfoRV_def, qaryMutualInfoRV_def, qaryCondMutualInfoRV_def, ← add_div,
    toReal_mutualInfoRV_prod_right hU hV hW]

/-- Conditional mutual information never exceeds the corresponding conditional entropy:
$I(U; V \mid W) \le H(U \mid W)$. -/
theorem condMutualInfoRVReal_le_condEntropyRVReal [Fintype Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P ≤ condEntropyRVReal U W P := by
  linarith [condMutualInfoRVReal_eq_cond_sub hU hV hW,
    condEntropyRVReal_nonneg U (fun ω ↦ (V ω, W ω)) P]

end ZeroAndMonotonicity

section SubsetAndGroupCalculus

/-- Projection onto a subset of coordinates has zero conditional entropy given the larger subset:
if $S_1 \subseteq S_2$, then $H((U_i)_{i \in S_1} \mid (U_i)_{i \in S_2}) = 0$. -/
theorem condEntropyRVReal_eq_zero_of_subset {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {S₁ S₂ : Finset I} (hsub : S₁ ⊆ S₂)
    (U : ∀ i : I, Ω → α i) {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) :
    condEntropyRVReal (fun ω (i : S₁) ↦ U i.1 ω) (fun ω (i : S₂) ↦ U i.1 ω) P = 0 := by
  change condEntropyRVReal (Finset.restrict₂ (π := α) hsub ∘ fun ω (i : S₂) ↦ U i.1 ω)
    (fun ω (i : S₂) ↦ U i.1 ω) P = 0
  exact condEntropyRVReal_comp_self Measurable.of_discrete (AEMeasurable.of_eval fun j ↦ hU j.1)

/-- Single coordinate has zero conditional entropy given any subset containing it:
if $i \in S$, then $H(U_i \mid (U_j)_{j \in S}) = 0$. -/
theorem condEntropyRVReal_eq_zero_coord {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {S : Finset I} {i : I} (hi : i ∈ S)
    (U : ∀ j : I, Ω → α j) {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ j, AEMeasurable (U j) P) :
    condEntropyRVReal (U i) (fun ω (j : S) ↦ U j.1 ω) P = 0 := by
  change condEntropyRVReal
    ((fun f : ∀ j : S, α j.1 ↦ f ⟨i, hi⟩) ∘ fun ω (j : S) ↦ U j.1 ω)
    (fun ω (j : S) ↦ U j.1 ω) P = 0
  exact condEntropyRVReal_comp_self (measurable_pi_apply (⟨i, hi⟩ : ↥S))
    (AEMeasurable.of_eval fun j ↦ hU j.1)

/-- **Tuple conditional determinism**: if every coordinate $U_i$ ($i \in S$) satisfies
$H(U_i \mid V) = 0$, then $H((U_i)_{i \in S} \mid V) = 0$. -/
theorem condEntropyRVReal_pi_eq_zero_of_forall {Ω I Y : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {S : Finset I} {U : ∀ i : I, Ω → α i} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P)
    (hV : AEMeasurable V P) (h0 : ∀ i : S, condEntropyRVReal (U i.1) V P = 0) :
    condEntropyRVReal (fun ω (i : S) ↦ U i.1 ω) V P = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    let x₀ : ∀ i : ↥(∅ : Finset I), α i.1 := fun i ↦ False.elim (Finset.notMem_empty _ i.2)
    have hconst : (fun ω (i : ↥(∅ : Finset I)) ↦ U i.1 ω) = fun _ ↦ x₀ := by
      funext ω i; exact False.elim (Finset.notMem_empty _ i.2)
    rw [hconst, condEntropyRVReal_const_left x₀ hV]
  | insert a s has ih =>
    let e := finsetInsertMeasEquiv α has
    have hcomp : (e ∘ fun ω (i : ↥(insert a s)) ↦ U i.1 ω) =
        fun ω ↦ (U a ω, fun j : ↥s ↦ U j.1 ω) := rfl
    rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval fun i ↦ hU i.1) hV, hcomp]
    refine condEntropyRVReal_prod_left_eq_zero (hU a) (AEMeasurable.of_eval fun j ↦ hU j.1) hV
      (h0 ⟨a, Finset.mem_insert_self a s⟩) ?_
    exact ih fun j ↦ h0 ⟨j.1, Finset.mem_insert_of_mem j.2⟩

/-- Coordinatewise conditional determinism on a finite subset: if $H(U_i \mid V_i) = 0$ for all
$i \in S$, then $H((U_i)_{i \in S} \mid (V_i)_{i \in S}) = 0$. -/
theorem condEntropyRVReal_pi_pi_eq_zero_of_forall {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {α β : I → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)] {S : Finset I} {U : ∀ i : I, Ω → α i}
    {V : ∀ i : I, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (h0 : ∀ i : S, condEntropyRVReal (U i.1) (V i.1) P = 0) :
    condEntropyRVReal (fun ω (i : S) ↦ U i.1 ω) (fun ω (i : S) ↦ V i.1 ω) P = 0 := by
  refine condEntropyRVReal_pi_eq_zero_of_forall hU (AEMeasurable.of_eval fun j ↦ hV j.1) fun i ↦ ?_
  exact condEntropyRVReal_eq_zero_trans (hU i.1) (hV i.1) (AEMeasurable.of_eval fun j ↦ hV j.1)
    (h0 i) (condEntropyRVReal_eq_zero_coord i.2 V hV)

private def addShiftMeasEquiv {G β : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : β → G) : G × β ≃ᵐ G × β :=
  ⟨⟨fun p ↦ (p.1 + f p.2, p.2), fun p ↦ (p.1 - f p.2, p.2),
      fun _ ↦ by simp, fun _ ↦ by simp⟩,
    Measurable.of_discrete, Measurable.of_discrete⟩

private lemma aemeasurable_add {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {X Y : Ω → G} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ X ω + Y ω) P :=
  show AEMeasurable ((fun p : G × G ↦ p.1 + p.2) ∘ fun ω ↦ (X ω, Y ω)) P from
    Measurable.of_discrete.comp_aemeasurable (hX.prodMk hY)

/-- **Additive shift invariance of conditional entropy**:
$H(X + Y \mid Y, W) = H(X \mid Y, W)$ for random variables taking values in a finite
additive commutative group `G`. -/
theorem condEntropyRVReal_add_left_eq {Ω G Z : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {X Y : Ω → G} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P) :
    condEntropyRVReal (fun ω ↦ X ω + Y ω) (fun ω ↦ (Y ω, W ω)) P =
      condEntropyRVReal X (fun ω ↦ (Y ω, W ω)) P := by
  have hent := shannonEntropyRVReal_comp_equiv
    (addShiftMeasEquiv (G := G) (β := G × Z) Prod.fst) (hX.prodMk (hY.prodMk hW))
  change shannonEntropyRVReal (fun ω ↦ (X ω + Y ω, (Y ω, W ω))) P = _ at hent
  linarith [hent, shannonEntropyRVReal_prod_eq_right (aemeasurable_add hX hY) (hY.prodMk hW),
    shannonEntropyRVReal_prod_eq_right hX (hY.prodMk hW)]

/-- Additive shift invariance without auxiliary conditioning: $H(X + Y \mid Y) = H(X \mid Y)$. -/
theorem condEntropyRVReal_add_left_eq_self {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {X Y : Ω → G} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyRVReal (fun ω ↦ X ω + Y ω) Y P = condEntropyRVReal X Y P := by
  have hent := shannonEntropyRVReal_comp_equiv
    (addShiftMeasEquiv (G := G) (β := G) id) (hX.prodMk hY)
  change shannonEntropyRVReal (fun ω ↦ (X ω + Y ω, Y ω)) P = _ at hent
  linarith [hent, shannonEntropyRVReal_prod_eq_right (aemeasurable_add hX hY) hY,
    shannonEntropyRVReal_prod_eq_right hX hY]

/-- Recovering a summand from the sum and the other summand: $H(X \mid X + Y, Y) = 0$. -/
theorem condEntropyRVReal_sub_eq_zero {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {X Y : Ω → G} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyRVReal X (fun ω ↦ (X ω + Y ω, Y ω)) P = 0 := by
  simpa [show ((fun p : G × G ↦ p.1 - p.2) ∘ fun ω ↦ (X ω + Y ω, Y ω)) = X by funext ω; simp]
    using condEntropyRVReal_comp_self (g := fun p : G × G ↦ p.1 - p.2) Measurable.of_discrete
      ((aemeasurable_add hX hY).prodMk hY)

/-- Recovering the second summand from the sum and the first summand:
$H(Y \mid X + Y, X) = 0$. -/
theorem condEntropyRVReal_add_sub_eq_zero {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {X Y : Ω → G} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condEntropyRVReal Y (fun ω ↦ (X ω + Y ω, X ω)) P = 0 := by
  simpa [show ((fun p : G × G ↦ p.1 - p.2) ∘ fun ω ↦ (X ω + Y ω, X ω)) = Y by funext ω; simp]
    using condEntropyRVReal_comp_self (g := fun p : G × G ↦ p.1 - p.2) Measurable.of_discrete
      ((aemeasurable_add hX hY).prodMk hX)

end SubsetAndGroupCalculus

end DeterministicCalculus

/-! ### Uniformity and one-time-pad independence lemmas -/

section UniformityAndOTP

/-- Real-valued Shannon entropy of a uniformly distributed random variable on a finite type
`α` equals $\log |\alpha|$. -/
theorem shannonEntropyRVReal_of_map_eq_uniformFintype {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → α} {P : Measure Ω} (hunif : P.map X = (PMF.uniformFintype α).toMeasure) :
    shannonEntropyRVReal X P = Real.log (Fintype.card α) := by
  rw [shannonEntropyRVReal_def, hunif, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]

/-- Base-$q$ Shannon entropy of a uniformly distributed tuple in `ι → F` equals $|\iota|$
whenever $2 \le |F|$. -/
theorem qaryEntropyRV_uniform_fun {Ω ι F : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (hcard : 2 ≤ Fintype.card F) {X : Ω → (ι → F)} {P : Measure Ω}
    (hunif : P.map X = (PMF.uniformFintype (ι → F)).toMeasure) :
    qaryEntropyRV F X P = Fintype.card ι := by
  rw [qaryEntropyRV_def, shannonEntropyRVReal_of_map_eq_uniformFintype hunif,
    Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (log_card_pos hcard).ne']

/-- Base-$q$ Shannon entropy of a uniformly distributed length-$L$ vector in `Fin L → F` equals $L$
whenever $2 \le |F|$. -/
theorem qaryEntropyRV_uniform_pi {Ω F : Type*} [MeasurableSpace Ω] {L : ℕ}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (hcard : 2 ≤ Fintype.card F) {X : Ω → (Fin L → F)} {P : Measure Ω}
    (hunif : P.map X = (PMF.uniformFintype (Fin L → F)).toMeasure) :
    qaryEntropyRV F X P = L := by
  simpa using qaryEntropyRV_uniform_fun hcard hunif

private lemma uniformFintype_toMeasure_preimage_equiv {A B : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (e : A ≃ B) (T : Set B) :
    (PMF.uniformFintype A).toMeasure (e ⁻¹' T) = (PMF.uniformFintype B).toMeasure T := by
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr e
  rw [(PMF.uniformFintype A).toMeasure_apply MeasurableSet.of_discrete,
    (PMF.uniformFintype B).toMeasure_apply MeasurableSet.of_discrete,
    tsum_fintype, tsum_fintype, ← e.sum_comp fun b ↦ T.indicator (PMF.uniformFintype B) b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : e a ∈ T
  · rw [Set.indicator_of_mem (Set.mem_preimage.2 ha), Set.indicator_of_mem ha,
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, hcard]
  · rw [Set.indicator_of_notMem (mt Set.mem_preimage.1 ha), Set.indicator_of_notMem ha]

/-- Pushing forward the uniform distribution on `A` along a bijection `e : A ≃ B` yields the
uniform distribution on `B`. -/
theorem map_uniformFintype_equiv {A B : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (e : A ≃ B) :
    (PMF.uniformFintype A).toMeasure.map e = (PMF.uniformFintype B).toMeasure := by
  ext T hT
  rw [Measure.map_apply Measurable.of_discrete hT]
  exact uniformFintype_toMeasure_preimage_equiv e T

/-- Pushing forward a uniformly distributed random variable along a bijection `e : A ≃ B` yields
a uniformly distributed random variable on `B`. -/
theorem map_uniformFintype_comp_bij {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {X : Ω → A} {P : Measure Ω} (hX : AEMeasurable X P)
    (hunif : P.map X = (PMF.uniformFintype A).toMeasure) (e : A ≃ B) :
    P.map (e ∘ X) = (PMF.uniformFintype B).toMeasure := by
  rw [← AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete (α := A) (β := B)).aemeasurable
    hX, hunif]
  exact map_uniformFintype_equiv e

/-- **One-time-pad bijection theorem**: if `(X, Z)` has law `(P.map X).prod uniform(A)` and for
each `x`, `φ x : A → B` is bijective, then `(X, φ X Z)` has law `(P.map X).prod uniform(B)`,
so `X` and `φ X Z` are independent and have zero mutual information. -/
theorem indepFun_of_bij_uniform {Ω X_ty A B : Type*} [MeasurableSpace Ω] [MeasurableSpace X_ty]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {X : Ω → X_ty} {Z : Ω → A} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    (hmap : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (PMF.uniformFintype A).toMeasure)
    {φ : X_ty → A → B} (hφ_bij : ∀ x, Function.Bijective (φ x))
    (hφ_meas : Measurable (fun p : X_ty × A ↦ φ p.1 p.2)) :
    P.map (fun ω ↦ (X ω, φ (X ω) (Z ω))) = (P.map X).prod (PMF.uniformFintype B).toMeasure ∧
      X ⟂ᵢ[P] (fun ω ↦ φ (X ω) (Z ω)) ∧
      mutualInfoRV X (fun ω ↦ φ (X ω) (Z ω)) P = 0 := by
  let g : X_ty × A → X_ty × B := fun p ↦ (p.1, φ p.1 p.2)
  have hg : Measurable g := measurable_fst.prodMk hφ_meas
  have hφXZ : AEMeasurable (fun ω ↦ φ (X ω) (Z ω)) P := hφ_meas.comp_aemeasurable (hX.prodMk hZ)
  have hlaw : P.map (fun ω ↦ (X ω, φ (X ω) (Z ω))) =
      (P.map X).prod (PMF.uniformFintype B).toMeasure := by
    rw [show (fun ω ↦ (X ω, φ (X ω) (Z ω))) = g ∘ fun ω ↦ (X ω, Z ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hX.prodMk hZ), hmap]
    refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
    rw [Measure.map_apply hg (hS.prod hT), Measure.prod_apply (hg (hS.prod hT))]
    have hfiber : ∀ x : X_ty,
        (PMF.uniformFintype A).toMeasure (Prod.mk x ⁻¹' (g ⁻¹' (S ×ˢ T))) =
          S.indicator (fun _ ↦ (PMF.uniformFintype B).toMeasure T) x := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' (g ⁻¹' (S ×ˢ T)) =
            (Equiv.ofBijective (φ x) (hφ_bij x)) ⁻¹' T by ext a; simp [g, hx]]
        exact uniformFintype_toMeasure_preimage_equiv (Equiv.ofBijective (φ x) (hφ_bij x)) T
      · rw [Set.indicator_of_notMem hx,
          show Prod.mk x ⁻¹' (g ⁻¹' (S ×ˢ T)) = ∅ by ext a; simp [g, hx], measure_empty]
    simp_rw [hfiber]
    rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hsnd : P.map (fun ω ↦ φ (X ω) (Z ω)) = (PMF.uniformFintype B).toMeasure := by
    have h := congrArg Measure.snd hlaw
    rwa [Measure.snd_map_prodMk₀ hX hφXZ, Measure.snd_prod] at h
  have hindep : X ⟂ᵢ[P] (fun ω ↦ φ (X ω) (Z ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hφXZ).2 (by rw [hlaw, hsnd])
  exact ⟨hlaw, hindep, (mutualInfoRV_eq_zero_iff_indepFun hX hφXZ).2 hindep⟩

/-- **Additive one-time-pad theorem**: if `Δ` is uniform on a finite additive commutative group `G`
and independent of `(U, W)`, then `W + Δ` is also uniform on `G`, independent of `(U, W)`, and
has zero mutual information with `U`. -/
theorem map_add_and_indepFun_of_uniform_indepFun {Ω G Z : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Z] {Δ W : Ω → G} {U : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) (hΔ : AEMeasurable Δ P)
    (hunif : P.map Δ = (PMF.uniformFintype G).toMeasure)
    (hindep : (fun ω ↦ (U ω, W ω)) ⟂ᵢ[P] Δ) :
    P.map (fun ω ↦ W ω + Δ ω) = (PMF.uniformFintype G).toMeasure ∧
      (fun ω ↦ (U ω, W ω)) ⟂ᵢ[P] (fun ω ↦ W ω + Δ ω) ∧
      mutualInfoRV U (fun ω ↦ W ω + Δ ω) P = 0 := by
  have hUW : AEMeasurable (fun ω ↦ (U ω, W ω)) P := hU.prodMk hW
  have hmap : P.map (fun ω ↦ ((U ω, W ω), Δ ω)) =
      (P.map (fun ω ↦ (U ω, W ω))).prod (PMF.uniformFintype G).toMeasure := by
    rw [← hunif]; exact (indepFun_iff_map_prod_eq_prod_map_map hUW hΔ).1 hindep
  let φ : (Z × G) → G → G := fun p d ↦ p.2 + d
  have hφ_meas : Measurable (fun q : (Z × G) × G ↦ φ q.1 q.2) :=
    show Measurable ((fun p : G × G ↦ p.1 + p.2) ∘ fun q : (Z × G) × G ↦ (q.1.2, q.2)) from
      Measurable.of_discrete.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hlaw, hind, _⟩ :=
    indepFun_of_bij_uniform hUW hΔ hmap (fun p ↦ (Equiv.addLeft p.2).bijective) hφ_meas
  have hadd := aemeasurable_add hW hΔ
  have hunif_add : P.map (fun ω ↦ W ω + Δ ω) = (PMF.uniformFintype G).toMeasure := by
    have h := congrArg Measure.snd hlaw; dsimp only [φ] at h
    simpa [Measure.snd_map_prodMk₀ hUW hadd, Measure.snd_prod] using h
  exact ⟨hunif_add, hind,
    (mutualInfoRV_eq_zero_iff_indepFun hU hadd).2 (hind.comp measurable_fst measurable_id)⟩

/-- The product of two uniform measures on finite nonempty types is uniform on the product. -/
theorem uniformFintype_toMeasure_prod (A B : Type*)
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] :
    (PMF.uniformFintype A).toMeasure.prod (PMF.uniformFintype B).toMeasure =
      (PMF.uniformFintype (A × B)).toMeasure := by
  rw [← ((PMF.uniformFintype A).toMeasure.prod (PMF.uniformFintype B).toMeasure).toPMF_toMeasure,
    PMF.toMeasure_inj]
  ext ⟨a, b⟩
  rw [Measure.toPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
    (PMF.uniformFintype A).toMeasure_apply_singleton a (measurableSet_singleton a),
    (PMF.uniformFintype B).toMeasure_apply_singleton b (measurableSet_singleton b),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- The joint law of two independent uniformly distributed random variables is the uniform
distribution on the product space. -/
theorem map_uniformFintype_of_prod {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {X : Ω → A} {Y : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hunifX : P.map X = (PMF.uniformFintype A).toMeasure)
    (hunifY : P.map Y = (PMF.uniformFintype B).toMeasure) (hindep : X ⟂ᵢ[P] Y) :
    P.map (fun ω ↦ (X ω, Y ω)) = (PMF.uniformFintype (A × B)).toMeasure := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hindep, hunifX, hunifY]
  exact uniformFintype_toMeasure_prod A B

/-- A pair `(U, V)` uniformly distributed on `A × B` has independent uniform marginals. -/
theorem indepFun_of_map_prod_eq_uniformFintype {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {U : Ω → A} {V : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hmap : P.map (fun ω ↦ (U ω, V ω)) = (PMF.uniformFintype (A × B)).toMeasure) :
    P.map U = (PMF.uniformFintype A).toMeasure ∧
      P.map V = (PMF.uniformFintype B).toMeasure ∧ U ⟂ᵢ[P] V := by
  rw [← uniformFintype_toMeasure_prod A B] at hmap
  have hU_eq : P.map U = (PMF.uniformFintype A).toMeasure := by
    simpa [Measure.fst_map_prodMk₀ hU hV, Measure.fst_prod] using congrArg Measure.fst hmap
  have hV_eq : P.map V = (PMF.uniformFintype B).toMeasure := by
    simpa [Measure.snd_map_prodMk₀ hU hV, Measure.snd_prod] using congrArg Measure.snd hmap
  exact ⟨hU_eq, hV_eq, (indepFun_iff_map_prod_eq_prod_map_map hU hV).2 (by rw [hmap, hU_eq, hV_eq])⟩

/-- Independence-hypotheses form of `indepFun_of_bij_uniform`: assuming `X ⟂ᵢ[P] Z` and
`P.map Z = uniform(A)` gives `(X, φ X Z)` distributed as `(P.map X).prod uniform(B)`. -/
theorem indepFun_of_bij_indep_uniform {Ω X_ty A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X_ty]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {X : Ω → X_ty} {Z : Ω → A} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hindep : X ⟂ᵢ[P] Z)
    (hunif : P.map Z = (PMF.uniformFintype A).toMeasure) {φ : X_ty → A → B}
    (hφ_bij : ∀ x, Function.Bijective (φ x))
    (hφ_meas : Measurable (fun p : X_ty × A ↦ φ p.1 p.2)) :
    P.map (fun ω ↦ (X ω, φ (X ω) (Z ω))) = (P.map X).prod (PMF.uniformFintype B).toMeasure ∧
      X ⟂ᵢ[P] (fun ω ↦ φ (X ω) (Z ω)) ∧ mutualInfoRV X (fun ω ↦ φ (X ω) (Z ω)) P = 0 :=
  indepFun_of_bij_uniform hX hZ
    (hunif ▸ (indepFun_iff_map_prod_eq_prod_map_map hX hZ).1 hindep) hφ_bij hφ_meas

/-- The finite product of uniform measures equals the uniform measure on the product type. -/
theorem uniformFintype_toMeasure_pi {I : Type*} [Fintype I] [DecidableEq I] (α : I → Type*)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] :
    Measure.pi (fun i ↦ (PMF.uniformFintype (α i)).toMeasure) =
      (PMF.uniformFintype (∀ i : I, α i)).toMeasure := by
  rw [← (Measure.pi fun i ↦ (PMF.uniformFintype (α i)).toMeasure).toPMF_toMeasure,
    PMF.toMeasure_inj]
  ext f
  have hsing : ({f} : Set (∀ i : I, α i)) = Set.univ.pi fun i ↦ {f i} := by ext g; simp [funext_iff]
  have hprod_inv : ∀ s : Finset I,
      (∏ i ∈ s, (Fintype.card (α i) : ℝ≥0∞)⁻¹) = (∏ i ∈ s, (Fintype.card (α i) : ℝ≥0∞))⁻¹ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, ih, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [Measure.toPMF_apply, hsing, Measure.pi_pi]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_pi, Nat.cast_prod]
  exact hprod_inv Finset.univ

/-- The joint law of mutually independent uniform random variables is uniform on the product. -/
theorem map_uniformFintype_of_iIndepFun {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : I, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P)
    (hunif : ∀ i, P.map (X i) = (PMF.uniformFintype (α i)).toMeasure) (hindep : iIndepFun X P) :
    P.map (fun ω i ↦ X i ω) = (PMF.uniformFintype (∀ i : I, α i)).toMeasure := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map hX).1 hindep]; simp_rw [hunif]
  exact uniformFintype_toMeasure_pi α

/-- Coordinates of a uniformly distributed tuple are mutually independent and uniform. -/
theorem iIndepFun_of_map_eq_uniformFintype {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i : I, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : P.map (fun ω i ↦ X i ω) = (PMF.uniformFintype (∀ i : I, α i)).toMeasure) :
    (∀ i, P.map (X i) = (PMF.uniformFintype (α i)).toMeasure) ∧ iIndepFun X P := by
  have hmarg : ∀ i, P.map (X i) = (PMF.uniformFintype (α i)).toMeasure := fun i ↦ by
    have hcomp : P.map (X i) = (P.map fun ω j ↦ X j ω).map (Function.eval i) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable (.of_eval hX)]
      rfl
    rw [hcomp, hmap, ← uniformFintype_toMeasure_pi α]
    exact (measurePreserving_eval (fun j ↦ (PMF.uniformFintype (α j)).toMeasure) i).map_eq
  refine ⟨hmarg, (iIndepFun_iff_map_fun_eq_pi_map hX).2 ?_⟩
  simp_rw [hmarg]; rw [hmap, uniformFintype_toMeasure_pi α]

end UniformityAndOTP

end Papers.arxiv_2511_08278

end
