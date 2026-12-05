module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16384.ISACConverse
import Papers.arxiv_2507_16384.FeedbackTypicality

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Expurgated Empirical Distributions and Subsequence Entropy Limit (Lemma 3)

Formalization of Appendix D and Lemma 3 from
Section 3 of *Typicality with Feedback* (`arXiv:2507.16384v1`), under standard Lean axioms:

- **Time-averaged input and triple empirical distributions (`main.tex:808-825`)**:
  `expurgatedAvgInputType` ($\bar{p}_{X,n}$) and `expurgatedAvgTripleType` ($\bar{p}_{XYS,n}$)
  under the expurgated joint law `expurgatedJointPMF`, with uniform $\mu$-closeness
  `abs_expurgatedAvgTripleType_sub_le` to $\bar{p}_{X,n}(x) P_S(s) P_{Y \mid X, S}(y \mid x, s)$.
- **Conditional output entropy lower bound and Lemma 3 (`\label{lemm4}`,
  `main.tex:525-533, 805-910`)**: `condEntropyRVReal_tildeY_ge` establishing the finite-blocklength
  lower bound on $\frac{1}{n} H(\tilde{Y}^n \mid \tilde{M})$, and `lemma3_subsequence_limit`
  extracting a convergent subsequence $(n_i)_{i \ge 1}$ and input law $P_X$ via Bolzano–Weierstrass
  compactness.

## Main declarations

- `expurgatedAvgInputType`, `expurgatedAvgInputType_def`, `expurgatedAvgInputType_nonneg`,
  `sum_expurgatedAvgInputType_eq_one`.
- `expurgatedAvgTripleType`, `expurgatedAvgTripleType_def`, `expurgatedAvgTripleType_nonneg`,
  `abs_expurgatedAvgTripleType_sub_le`.
- `condEntropyRVReal_tildeY_ge`, `lemma3_subsequence_limit`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Appendix D (`\label{proof:lemma3}`, eqs. `\eqref{eq:upper}`, `\eqref{eq:lower}`,
  `\eqref{eq:last}`, `\eqref{eq:2p}`, `main.tex:805-910`): `expurgatedAvgInputType`,
  `expurgatedAvgTripleType`, `condEntropyRVReal_tildeY_ge`.
- Lemma 3 (`\label{lemm4}`, eqs. `\eqref{eq:tildeISACcond2}`, `\eqref{H}`, `main.tex:525-533`):
  `lemma3_subsequence_limit`.

## Formalization Notes

None for Lemma 3 or Appendix D.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2507_16384

private lemma toReal_map_snd_prod {α β : Type*} [Fintype α] [Finite β]
    (q : PMF (α × β)) (y : β) :
    (q.map Prod.snd y).toReal = ∑ s : α, (q (s, y)).toReal := by
  classical
  let _ := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun sy _ ↦ by split_ifs <;> [exact q.apply_ne_top sy; exact by simp],
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'; simp [hy'.symm]
  · intro hy_mem; exact False.elim (hy_mem (Finset.mem_univ y))

/-! ### Time-averaged input and triple empirical distributions -/

section AvgEmpiricalTypes

/-- Time-averaged input empirical distribution `\bar{p}_{X, n}(x)` (`main.tex:821-824`). -/
@[expose] def expurgatedAvgInputType {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (x : X) : ℝ :=
  ∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y : Fin n → Y,
    (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y)).toReal *
      empType (isacInputSeq C m.1 y) x

/-- Definitional unfolding of `expurgatedAvgInputType`. -/
lemma expurgatedAvgInputType_def {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (x : X) :
    expurgatedAvgInputType pS W d C D η μ hG hΔ x =
      ∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y : Fin n → Y,
        (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y)).toReal *
          empType (isacInputSeq C m.1 y) x := rfl

/-- `expurgatedAvgInputType` is pointwise nonnegative. -/
theorem expurgatedAvgInputType_nonneg {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (x : X) :
    0 ≤ expurgatedAvgInputType pS W d C D η μ hG hΔ x := by
  rw [expurgatedAvgInputType_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (empType_nonneg _ _)

/-- For `0 < n`, `expurgatedAvgInputType` sums to `1` over `x : X`. -/
theorem sum_expurgatedAvgInputType_eq_one {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (hn : 0 < n)
    (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    ∑ x : X, expurgatedAvgInputType pS W d C D η μ hG hΔ x = 1 := by
  simp_rw [expurgatedAvgInputType_def]
  rw [Finset.sum_comm]
  have hm : ∀ m : ↥(goodMessages pS W d C D η),
      (∑ x : X, ∑ s : Fin n → S, ∑ y : Fin n → Y,
        (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y)).toReal *
          empType (isacInputSeq C m.1 y) x) =
      ∑ s : Fin n → S, ∑ y : Fin n → Y,
        (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y)).toReal := fun m ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum, sum_empType_eq_one hn, mul_one]
  simp_rw [hm]
  have hprod :
      (∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y : Fin n → Y,
        (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y)).toReal) =
      ∑ z : ↥(goodMessages pS W d C D η) × (Fin n → S) × (Fin n → Y),
        (expurgatedJointPMF pS W d C D η μ hG hΔ z).toReal := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_prod_type]
  rw [hprod, (expurgatedJointPMF pS W d C D η μ hG hΔ).sum_toReal_eq_one]

/-- Time-averaged triple empirical law
`P_{\tilde{X}_{T_n}, \tilde{Y}_{T_n}, \tilde{S}_{T_n}}(x, y, s)` under `expurgatedJointPMF`
(`main.tex:810-814`). -/
@[expose] def expurgatedAvgTripleType {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (xys : X × Y × S) : ℝ :=
  ∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S, ∑ y' : Fin n → Y,
    (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s', y')).toReal *
      tripleEmpType (isacInputSeq C m.1 y') y' s' xys.1 xys.2.1 xys.2.2

/-- Definitional unfolding of `expurgatedAvgTripleType`. -/
lemma expurgatedAvgTripleType_def {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (xys : X × Y × S) :
    expurgatedAvgTripleType pS W d C D η μ hG hΔ xys =
      ∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S, ∑ y' : Fin n → Y,
        (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s', y')).toReal *
          tripleEmpType (isacInputSeq C m.1 y') y' s' xys.1 xys.2.1 xys.2.2 := rfl

/-- `expurgatedAvgTripleType` is pointwise nonnegative. -/
theorem expurgatedAvgTripleType_nonneg {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (xys : X × Y × S) :
    0 ≤ expurgatedAvgTripleType pS W d C D η μ hG hΔ xys := by
  rw [expurgatedAvgTripleType_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (empType_nonneg _ _)

/-- **Uniform `μ`-closeness (`eqs. (eq:upper)–(eq:lower)`, `main.tex:814-820`)**:
`|P_{\tilde{X}_{T_n}, \tilde{Y}_{T_n}, \tilde{S}_{T_n}}(x, y, s) -
  \bar{p}_{X, n}(x) P_S(s) P_{Y|XS}(y|x, s)| ≤ μ`. -/
theorem abs_expurgatedAvgTripleType_sub_le {X Y S : Type*} [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (x : X) (y : Y) (s : S) :
    |expurgatedAvgTripleType pS W d C D η μ hG hΔ (x, y, s) -
        expurgatedAvgInputType pS W d C D η μ hG hΔ x * (pS s).toReal * (W s x y).toReal| ≤ μ := by
  let pExp := expurgatedJointPMF pS W d C D η μ hG hΔ
  have hdiff :
      expurgatedAvgTripleType pS W d C D η μ hG hΔ (x, y, s) -
          expurgatedAvgInputType pS W d C D η μ hG hΔ x * (pS s).toReal * (W s x y).toReal =
        ∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S, ∑ y' : Fin n → Y,
          (pExp (m, s', y')).toReal *
            (tripleEmpType (isacInputSeq C m.1 y') y' s' x y s -
              empType (isacInputSeq C m.1 y') x * (pS s).toReal * (W s x y).toReal) := by
    rw [expurgatedAvgTripleType_def, expurgatedAvgInputType_def, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [pExp]
    ring
  rw [hdiff]
  have hpt : ∀ (m : ↥(goodMessages pS W d C D η)) (s' : Fin n → S) (y' : Fin n → Y),
      |(pExp (m, s', y')).toReal *
          (tripleEmpType (isacInputSeq C m.1 y') y' s' x y s -
            empType (isacInputSeq C m.1 y') x * (pS s).toReal * (W s x y).toReal)| ≤
        (pExp (m, s', y')).toReal * μ := fun m s' y' ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hp0 : pExp (m, s', y') = 0
    · simp [hp0]
    · exact mul_le_mul_of_nonneg_left
        ((expurgatedJointPMF_decoder_eq pS W d C D η μ hG hΔ hp0).2.2 x y s)
        ENNReal.toReal_nonneg
  calc |∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S, ∑ y' : Fin n → Y,
          (pExp (m, s', y')).toReal *
            (tripleEmpType (isacInputSeq C m.1 y') y' s' x y s -
              empType (isacInputSeq C m.1 y') x * (pS s).toReal * (W s x y).toReal)|
      ≤ ∑ m : ↥(goodMessages pS W d C D η),
          |∑ s' : Fin n → S, ∑ y' : Fin n → Y,
            (pExp (m, s', y')).toReal *
              (tripleEmpType (isacInputSeq C m.1 y') y' s' x y s -
                empType (isacInputSeq C m.1 y') x * (pS s).toReal * (W s x y).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S,
          |∑ y' : Fin n → Y,
            (pExp (m, s', y')).toReal *
              (tripleEmpType (isacInputSeq C m.1 y') y' s' x y s -
                empType (isacInputSeq C m.1 y') x * (pS s).toReal * (W s x y).toReal)| :=
        Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S, ∑ y' : Fin n → Y,
          |(pExp (m, s', y')).toReal *
            (tripleEmpType (isacInputSeq C m.1 y') y' s' x y s -
              empType (isacInputSeq C m.1 y') x * (pS s).toReal * (W s x y).toReal)| :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun s' _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : ↥(goodMessages pS W d C D η), ∑ s' : Fin n → S, ∑ y' : Fin n → Y,
          (pExp (m, s', y')).toReal * μ :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun s' _ ↦ Finset.sum_le_sum fun y' _ ↦
          hpt m s' y'
    _ = (∑ z : ↥(goodMessages pS W d C D η) × (Fin n → S) × (Fin n → Y), (pExp z).toReal) * μ := by
        rw [Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Fintype.sum_prod_type]
    _ = μ := by rw [pExp.sum_toReal_eq_one, one_mul]

end AvgEmpiricalTypes

/-! ### Conditional output entropy bound and Lemma 3 (`lemm4`, `proof:lemma3`) -/

section Lemma3

private lemma tendsto_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {c : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds (c x))) :
    Tendsto (fun i : ℕ ↦ ∑ x ∈ s, f x i) atTop (nhds (∑ x ∈ s, c x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))


private lemma toReal_marginalStateChannel_apply {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (a : X) (b : Y) :
    (marginalStateChannel pS W a b).toReal = ∑ c : S, (pS c).toReal * (W c a b).toReal := by
  rw [marginalStateChannel_apply_fintype,
    ENNReal.toReal_sum fun c _ ↦ ENNReal.mul_ne_top (pS.apply_ne_top c) ((W c a).apply_ne_top b)]
  exact Finset.sum_congr rfl fun c _ ↦ ENNReal.toReal_mul

private lemma condEntropyRVReal_tildeY_eq_avg {X Y S : Type*} [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    let P_exp := (expurgatedJointPMF pS W d C D η μ hG hΔ).toMeasure
    condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1) P_exp =
      ((goodMessages pS W d C D η).card : ℝ)⁻¹ *
        ∑ m : ↥(goodMessages pS W d C D η),
          pmfShannonEntropyReal
            ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map Prod.snd) := by
  classical
  dsimp only
  let G := goodMessages pS W d C D η
  let pExp := expurgatedJointPMF pS W d C D η μ hG hΔ
  let P_exp := pExp.toMeasure
  let U := fun z : ↥G × (Fin n → S) × (Fin n → Y) ↦ z.1
  let V := fun z : ↥G × (Fin n → S) × (Fin n → Y) ↦ z.2.2
  have : Nonempty ↥G := hG.to_subtype
  have hG_ne : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.card_pos.ne'
  rw [condEntropyRVReal_def, condEntropyReal_def]
  set ρ := P_exp.map (fun z ↦ (V z, U z))
  have hmeas_vu : Measurable (fun z : ↥G × (Fin n → S) × (Fin n → Y) ↦ (V z, U z)) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hsnd : ∀ m : ↥G, ρ.snd.real {m} = (G.card : ℝ)⁻¹ := fun m ↦ by
    have hmap : ρ.snd = P_exp.map U := by
      dsimp [ρ]
      rw [Measure.snd, Measure.map_map measurable_snd hmeas_vu]
      rfl
    rw [hmap, PMF.toMeasure_map U pExp measurable_fst, expurgatedJointPMF_map_fst,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
      PMF.uniformFintype_apply, Fintype.card_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsing : ∀ (m : ↥G) (y : Fin n → Y),
      ρ.real {(y, m)} =
        (G.card : ℝ)⁻¹ *
          ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map Prod.snd y).toReal := fun m y ↦ by
    dsimp [ρ]
    rw [Measure.real, Measure.map_apply hmeas_vu (measurableSet_singleton _),
      pExp.toMeasure_apply (MeasurableSet.of_discrete)]
    let S_ym : Set (↥G × (Fin n → S) × (Fin n → Y)) :=
      (fun z ↦ (V z, U z)) ⁻¹' ({(y, m)} : Set ((Fin n → Y) × ↥G))
    have hsum_fin : (∑' z, S_ym.indicator (fun z ↦ pExp z) z) =
        ∑ z : ↥G × (Fin n → S) × (Fin n → Y), if z ∈ S_ym then pExp z else 0 := by
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ S_ym <;> simp [hz]
    rw [hsum_fin,
      ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> [exact pExp.apply_ne_top z; exact by simp]]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hy_sum : ∀ y' : Fin n → Y,
          (∑ s : Fin n → S,
            if (m, s, y') ∈ S_ym then (pExp (m, s, y')).toReal else 0) =
          if y' = y then
            (G.card : ℝ)⁻¹ *
              ∑ s : Fin n → S,
                (expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2) (s, y)).toReal
          else 0 := fun y' ↦ by
        by_cases hy' : y' = y
        · subst hy'
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hmem : (m, s, y') ∈ S_ym := by simp [S_ym, U, V]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), toReal_expurgatedJointPMF_apply]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy' h)]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hnot : (m, s, y') ∉ S_ym := by simp [S_ym, U, V, hy']
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
      simp_rw [hy_sum, Finset.sum_ite_eq' Finset.univ y,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ y))]
      congr 1
      exact (toReal_map_snd_prod _ y).symm
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun sy _ ↦ ?_
      have hnot : (m', sy) ∉ S_ym := by simp [S_ym, U, hm']
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
    · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ m))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hsnd m, hsing m y]
  set q := ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map Prod.snd y).toReal
  by_cases hq : q = 0
  · simp [hq]
  · have hdiv : (G.card : ℝ)⁻¹ / ((G.card : ℝ)⁻¹ * q) = q⁻¹ := by
      field_simp [hG_ne, hq]
    rw [hdiv, Real.log_inv, Real.negMulLog]
    ring

private lemma single_message_cond_entropy_ge {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (hn : 0 < n) (C : ISACCode X Y S n M) {D μ B_Δ : ℝ} (m : Fin M)
    (hΔ_lb : B_Δ ≤ isacTypicalProb pS W d C D μ m)
    (hΔ : 0 < isacTypicalProb pS W d C D μ m)
    (hB : 0 < B_Δ) :
    let qCond := expurgatedCondPMF pS W d C D μ m hΔ
    let qY := qCond.map Prod.snd
    (∑ a : X,
        (∑ y : Fin n → Y, (qY y).toReal * empType (isacInputSeq C m y) a) *
          pmfShannonEntropyReal (marginalStateChannel pS W a)) +
      Real.log B_Δ / (n : ℝ) +
      (Fintype.card S : ℝ) * μ *
        ∑ a : X, ∑ b : Y,
          (if 0 < (marginalStateChannel pS W a b).toReal then
            Real.log (marginalStateChannel pS W a b).toReal
          else 0) ≤
      (n : ℝ)⁻¹ * pmfShannonEntropyReal qY := by
  dsimp only
  let qCond := expurgatedCondPMF pS W d C D μ m hΔ
  let qY := qCond.map Prod.snd
  let W_Y := marginalStateChannel pS W
  let L : X → Y → ℝ := fun a b ↦
    -(if 0 < (W_Y a b).toReal then Real.log (W_Y a b).toReal else 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_nonneg : ∀ a b, 0 ≤ L a b := fun a b ↦ by
    dsimp [L]
    split_ifs with hpos
    · have hle1 : (W_Y a b).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (ENNReal.ofReal_one.symm ▸ PMF.coe_le_one (W_Y a) b)
      linarith [Real.log_nonpos hpos.le hle1]
    · norm_num
  have hqY_eq : ∀ y : Fin n → Y,
      (qY y).toReal = ∑ s : Fin n → S, (qCond (s, y)).toReal := fun y ↦
    toReal_map_snd_prod qCond y
  have hpt_y : ∀ y : Fin n → Y,
      (qY y).toReal *
          ((∑ a : X, empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) +
            Real.log B_Δ / (n : ℝ) -
            (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b) ≤
        (n : ℝ)⁻¹ * Real.negMulLog (qY y).toReal := fun y ↦ by
    by_cases hq0 : (qY y).toReal = 0
    · simp [hq0]
    · have hq_pos : 0 < (qY y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
      have hex_s : ∃ s : Fin n → S, (s, y) ∈ isacTypicalSet pS W d C D μ m := by
        by_contra hno
        push Not at hno
        apply hq0
        rw [hqY_eq y]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [toReal_expurgatedCondPMF_apply,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hno s h), zero_div]
      obtain ⟨s₀, hs₀⟩ := hex_s
      have hcond3 := (mem_isacTypicalSet_iff pS W d C D μ m s₀ y).mp hs₀ |>.2.2
      have hjoint_ge : ∀ (a : X) (b : Y),
          empType (isacInputSeq C m y) a * (W_Y a b).toReal - (Fintype.card S : ℝ) * μ ≤
            jointEmpType (isacInputSeq C m y) y a b := fun a b ↦ by
        rw [← sum_tripleEmpType_thd (isacInputSeq C m y) y s₀ a b,
          toReal_marginalStateChannel_apply, Finset.mul_sum]
        have hsub_le :
            (∑ c : S,
              (empType (isacInputSeq C m y) a * ((pS c).toReal * (W c a b).toReal) - μ)) ≤
            ∑ c : S, tripleEmpType (isacInputSeq C m y) y s₀ a b c := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hc := (abs_sub_le_iff.mp (hcond3 a b c)).2
          linarith [show empType (isacInputSeq C m y) a * ((pS c).toReal * (W c a b).toReal) =
            empType (isacInputSeq C m y) a * (pS c).toReal * (W c a b).toReal by ring]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsub_le
        exact hsub_le
      have hq_le_div :
          (qY y).toReal ≤
            (feedbackOutputPMF W_Y (C.encoder m) y).toReal / B_Δ := by
        have h1 : (qY y).toReal ≤
            (feedbackOutputPMF W_Y (C.encoder m) y).toReal / isacTypicalProb pS W d C D μ m := by
          rw [hqY_eq y, ← isacCondPMF_marginal_y,
            ENNReal.toReal_sum fun s _ ↦ (isacCondPMF pS W C m).apply_ne_top (s, y),
            Finset.sum_div]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [toReal_expurgatedCondPMF_apply]
          refine div_le_div_of_nonneg_right ?_ hΔ.le
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        exact h1.trans (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hB hΔ_lb)
      set wY := (feedbackOutputPMF W_Y (C.encoder m) y).toReal
      have hw_pos : 0 < wY := by
        by_contra hw_le
        push Not at hw_le
        have hw0 : wY = 0 := le_antisymm hw_le ENNReal.toReal_nonneg
        rw [hw0, zero_div] at hq_le_div
        linarith
      have hfac_pos : ∀ j : Fin n, 0 < (W_Y (isacInputSeq C m y j) (y j)).toReal := by
        intro j
        by_contra hj_le
        push Not at hj_le
        have hj0 : (W_Y (isacInputSeq C m y j) (y j)).toReal = 0 :=
          le_antisymm hj_le ENNReal.toReal_nonneg
        have hw0 : wY = 0 := by
          dsimp [wY]
          rw [ENNReal.toReal_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
        exact hw_pos.ne' hw0
      have hlog_w :
          Real.log wY =
            ∑ j : Fin n, Real.log (W_Y (isacInputSeq C m y j) (y j)).toReal := by
        dsimp [wY]
        rw [ENNReal.toReal_prod]
        exact Real.log_prod fun j _ ↦ (hfac_pos j).ne'
      have hnegMul :
          (n : ℝ)⁻¹ * Real.negMulLog (qY y).toReal ≥
            (qY y).toReal *
              (Real.log B_Δ / (n : ℝ) -
                (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (W_Y (isacInputSeq C m y j) (y j)).toReal) := by
        have hlog_le : Real.log (qY y).toReal ≤ Real.log wY - Real.log B_Δ := by
          rw [← Real.log_div hw_pos.ne' hB.ne']
          exact Real.log_le_log hq_pos hq_le_div
        rw [Real.negMulLog]
        have hmul_le := mul_le_mul_of_nonneg_left hlog_le hq_pos.le
        rw [hlog_w] at hmul_le
        have hinv_le := mul_le_mul_of_nonneg_left (neg_le_neg hmul_le) (inv_nonneg.mpr hn_pos.le)
        have h_eq :
            (qY y).toReal *
              (Real.log B_Δ / (n : ℝ) -
                (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (W_Y (isacInputSeq C m y j) (y j)).toReal) =
            (n : ℝ)⁻¹ * (-((qY y).toReal *
                ((∑ j : Fin n, Real.log (W_Y (isacInputSeq C m y j) (y j)).toReal) -
                  Real.log B_Δ))) := by ring
        have h_eq2 :
            (n : ℝ)⁻¹ * (-(qY y).toReal * Real.log (qY y).toReal) =
            (n : ℝ)⁻¹ * (-((qY y).toReal * Real.log (qY y).toReal)) := by ring
        change (qY y).toReal * _ ≤ (n : ℝ)⁻¹ * (-(qY y).toReal * Real.log (qY y).toReal)
        rw [h_eq, h_eq2]
        exact hinv_le
      have hsum_L :
          -((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (W_Y (isacInputSeq C m y j) (y j)).toReal) =
            ∑ a : X, ∑ b : Y, jointEmpType (isacInputSeq C m y) y a b * L a b := by
        simp_rw [jointEmpType_eq_div_sum_ite, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_comm, ← mul_neg]
        congr 1
        simp_rw [Finset.sum_mul]
        have hswap1 :
            (∑ b : Y, ∑ a : X, ∑ i : Fin n,
              (if isacInputSeq C m y i = a ∧ y i = b then (1 : ℝ) else 0) * L a b) =
            ∑ i : Fin n, ∑ a : X, ∑ b : Y,
              (if isacInputSeq C m y i = a ∧ y i = b then (1 : ℝ) else 0) * L a b := by
          rw [Finset.sum_comm]
          have hinner :
              (∑ a : X, ∑ b : Y, ∑ i : Fin n,
                (if isacInputSeq C m y i = a ∧ y i = b then (1 : ℝ) else 0) * L a b) =
              ∑ a : X, ∑ i : Fin n, ∑ b : Y,
                (if isacInputSeq C m y i = a ∧ y i = b then (1 : ℝ) else 0) * L a b :=
            Finset.sum_congr rfl fun a _ ↦
              Finset.sum_comm (f := fun (b : Y) (i : Fin n) ↦
                (if isacInputSeq C m y i = a ∧ y i = b then (1 : ℝ) else 0) * L a b)
          rw [hinner, Finset.sum_comm]
        rw [hswap1, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpt_j :
            (∑ a : X, ∑ b : Y,
              (if isacInputSeq C m y j = a ∧ y j = b then (1 : ℝ) else 0) * L a b) =
            L (isacInputSeq C m y j) (y j) := by
          rw [Finset.sum_eq_single (isacInputSeq C m y j)]
          · rw [Finset.sum_eq_single (y j)]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hb; exact False.elim (hb (Finset.mem_univ (y j)))
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [ha.symm]
          · intro ha; exact False.elim (ha (Finset.mem_univ (isacInputSeq C m y j)))
        rw [hpt_j]
        dsimp [L]
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hfac_pos j))]
      have h_ent_bound :
          (∑ a : X, empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) -
              (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b ≤
            ∑ a : X, ∑ b : Y, jointEmpType (isacInputSeq C m y) y a b * L a b := by
        have h1 :
            (∑ a : X, ∑ b : Y,
              (empType (isacInputSeq C m y) a * (W_Y a b).toReal - (Fintype.card S : ℝ) * μ) *
                L a b) ≤
            ∑ a : X, ∑ b : Y, jointEmpType (isacInputSeq C m y) y a b * L a b :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (hjoint_ge a b) (hL_nonneg a b)
        have h2 :
            (∑ a : X, ∑ b : Y,
              (empType (isacInputSeq C m y) a * (W_Y a b).toReal - (Fintype.card S : ℝ) * μ) *
                L a b) =
            (∑ a : X, empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) -
              (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [pmfShannonEntropyReal_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp [L]
          by_cases hb : 0 < (W_Y a b).toReal
          · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hb), Real.negMulLog]
            ring
          · have hb0 : (W_Y a b).toReal = 0 := le_antisymm (not_lt.mp hb) ENNReal.toReal_nonneg
            simp [hb0]
        linarith
      calc (qY y).toReal *
            ((∑ a : X, empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) +
              Real.log B_Δ / (n : ℝ) -
              (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b)
          ≤ (qY y).toReal *
              ((∑ a : X, ∑ b : Y, jointEmpType (isacInputSeq C m y) y a b * L a b) +
                Real.log B_Δ / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
            linarith
        _ = (qY y).toReal *
              (Real.log B_Δ / (n : ℝ) -
                (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (W_Y (isacInputSeq C m y j) (y j)).toReal) := by
            rw [← hsum_L]
            ring
        _ ≤ (n : ℝ)⁻¹ * Real.negMulLog (qY y).toReal := hnegMul
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt_y y
  have hleft :
      (∑ y : Fin n → Y,
        (qY y).toReal *
          ((∑ a : X, empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) +
            Real.log B_Δ / (n : ℝ) -
            (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b)) =
      (∑ a : X,
          (∑ y : Fin n → Y, (qY y).toReal * empType (isacInputSeq C m y) a) *
            pmfShannonEntropyReal (W_Y a)) +
        Real.log B_Δ / (n : ℝ) +
        (Fintype.card S : ℝ) * μ *
          ∑ a : X, ∑ b : Y,
            if 0 < (W_Y a b).toReal then Real.log (W_Y a b).toReal else 0 := by
    have hdistrib : ∀ y : Fin n → Y,
        (qY y).toReal *
          ((∑ a : X, empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) +
            Real.log B_Δ / (n : ℝ) -
            (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b) =
        (∑ a : X,
          ((qY y).toReal * empType (isacInputSeq C m y) a) * pmfShannonEntropyReal (W_Y a)) +
        (qY y).toReal *
          (Real.log B_Δ / (n : ℝ) -
            (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b) := fun y ↦ by
      rw [mul_sub, mul_add, Finset.mul_sum]
      have hterm : ∀ a : X,
          (qY y).toReal * (empType (isacInputSeq C m y) a * pmfShannonEntropyReal (W_Y a)) =
          ((qY y).toReal * empType (isacInputSeq C m y) a) * pmfShannonEntropyReal (W_Y a) :=
        fun a ↦ by ring
      simp_rw [hterm]
      ring
    simp_rw [hdistrib, Finset.sum_add_distrib, ← Finset.sum_mul, qY.sum_toReal_eq_one, one_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hL_neg :
        -(∑ a : X, ∑ b : Y, L a b) =
          ∑ a : X, ∑ b : Y, if 0 < (W_Y a b).toReal then Real.log (W_Y a b).toReal else 0 := by
      dsimp [L]
      simp_rw [Finset.sum_neg_distrib, neg_neg]
    have hmul_neg :
        (Fintype.card S : ℝ) * μ * ∑ a : X, ∑ b : Y, L a b =
          -((Fintype.card S : ℝ) * μ * -(∑ a : X, ∑ b : Y, L a b)) := by ring
    rw [hmul_neg, hL_neg]
    ring
  rw [hleft, ← Finset.mul_sum] at hsum
  rw [pmfShannonEntropyReal_def]
  exact hsum

/-- **Finite-blocklength conditional output entropy lower bound (`eq:last`, `main.tex:837-894`)**:
for `0 < n`, `0 < μ`, `0 < B_Δ`, and `B_Δ ≤ \Delta_{n, m}` on `goodMessages`,
`\frac{1}{n} H(\tilde{Y}^n \mid \tilde{M}) \ge \sum_{a \in \mathcal{X}} \bar{p}_{X,n}(a)
H(Y \mid X = a) + \frac{\log B_\Delta}{n} + |\mathcal{S}| \mu
\sum_{P_{Y|X}(b|a)>0} \log P_{Y|X}(b|a)`. -/
theorem condEntropyRVReal_tildeY_ge {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (hn : 0 < n) (C : ISACCode X Y S n M) {D η μ B_Δ : ℝ}
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ_lb : ∀ m ∈ goodMessages pS W d C D η, B_Δ ≤ isacTypicalProb pS W d C D μ m)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (hB : 0 < B_Δ) :
    let P_exp := (expurgatedJointPMF pS W d C D η μ hG hΔ).toMeasure
    (∑ a : X, expurgatedAvgInputType pS W d C D η μ hG hΔ a *
        pmfShannonEntropyReal (marginalStateChannel pS W a)) +
      Real.log B_Δ / (n : ℝ) +
      (Fintype.card S : ℝ) * μ *
        ∑ a : X, ∑ b : Y,
          (if 0 < (marginalStateChannel pS W a b).toReal then
            Real.log (marginalStateChannel pS W a b).toReal
          else 0) ≤
      (n : ℝ)⁻¹ * condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1) P_exp := by
  classical
  dsimp only
  let G := goodMessages pS W d C D η
  have hG_pos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
  have hG_ne : (G.card : ℝ) ≠ 0 := hG_pos.ne'
  rw [condEntropyRVReal_tildeY_eq_avg]
  have hsum :=
    Finset.sum_le_sum fun (m : ↥G) (_ : m ∈ Finset.univ) ↦
      single_message_cond_entropy_ge pS W d hn C m.1 (hΔ_lb m.1 m.2) (hΔ m.1 m.2) hB
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hG_pos.le)
  have havg_eq :
      (G.card : ℝ)⁻¹ *
          ∑ m : ↥G, ∑ a : X,
            (∑ y : Fin n → Y,
              ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map Prod.snd y).toReal *
                empType (isacInputSeq C m.1 y) a) *
              pmfShannonEntropyReal (marginalStateChannel pS W a) =
        ∑ a : X, expurgatedAvgInputType pS W d C D η μ hG hΔ a *
          pmfShannonEntropyReal (marginalStateChannel pS W a) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    rw [Finset.mul_sum, expurgatedAvgInputType_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    rw [toReal_map_snd_prod]
    simp_rw [toReal_expurgatedJointPMF_apply, ← Finset.mul_sum]
    rfl
  have h1 :
      (G.card : ℝ)⁻¹ * ((G.card : ℝ) * (Real.log B_Δ / (n : ℝ))) = Real.log B_Δ / (n : ℝ) := by
    field_simp [hG_ne]
  have h2 :
      (G.card : ℝ)⁻¹ *
          ((G.card : ℝ) *
            ((Fintype.card S : ℝ) * μ *
              ∑ a : X, ∑ b : Y,
                if 0 < (marginalStateChannel pS W a b).toReal then
                  Real.log (marginalStateChannel pS W a b).toReal
                else 0)) =
        (Fintype.card S : ℝ) * μ *
          ∑ a : X, ∑ b : Y,
            if 0 < (marginalStateChannel pS W a b).toReal then
              Real.log (marginalStateChannel pS W a b).toReal
            else 0 := by
    field_simp [hG_ne]
  rw [mul_add, mul_add, havg_eq, h1, h2] at hmul
  calc _ ≤ (G.card : ℝ)⁻¹ *
          ((n : ℝ)⁻¹ *
            ∑ m : ↥G,
              pmfShannonEntropyReal
                ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map Prod.snd)) := hmul
    _ = (n : ℝ)⁻¹ *
          ((G.card : ℝ)⁻¹ *
            ∑ m : ↥G,
              pmfShannonEntropyReal
                ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map Prod.snd)) := by ring

/-- **Lemma 3 (`\label{lemm4}`, `main.tex:525-533`)**: for sequences of blocklengths, codes,
distortion thresholds `D_n`, and typicality tolerances `μ_n → 0` with `n μ_n^2 → ∞`, there exist
a strictly increasing subsequence `φ : ℕ → ℕ` and an input distribution `pX : PMF X` such that
`expurgatedAvgTripleType` converges to `(pX x).toReal * (pS s).toReal * (W s x y).toReal` and
`\liminf_{i \to \infty} \frac{1}{\varphi(i)} H(\tilde{Y}^{\varphi(i)} \mid \tilde{M}) \ge
\sum_{a \in \mathcal{X}} P_X(a) H(Y \mid X = a)`. -/
theorem lemma3_subsequence_limit {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ)
    (M : ℕ → ℕ) (C : ∀ n : ℕ, ISACCode X Y S n (M n)) (D μ : ℕ → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hμ_pos : ∀ n : ℕ, 0 < μ n)
    (hμ_zero : Tendsto μ atTop (nhds 0))
    (hnμ2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (μ n) ^ 2) atTop atTop)
    (hG_ev : ∀ᶠ n in atTop, (goodMessages pS W d (C n) (D n) η).Nonempty)
    (hΔ_ev : ∀ᶠ n in atTop, ∀ m ∈ goodMessages pS W d (C n) (D n) η,
      0 < isacTypicalProb pS W d (C n) (D n) (μ n) m) :
    ∃ (φ : ℕ → ℕ) (pX : PMF X)
      (hG_sub : ∀ i : ℕ, (goodMessages pS W d (C (φ i)) (D (φ i)) η).Nonempty)
      (hΔ_sub : ∀ i : ℕ, ∀ m ∈ goodMessages pS W d (C (φ i)) (D (φ i)) η,
        0 < isacTypicalProb pS W d (C (φ i)) (D (φ i)) (μ (φ i)) m),
      StrictMono φ ∧ (∀ i : ℕ, 0 < φ i) ∧
        (∀ (x : X) (y : Y) (s : S),
          Tendsto
            (fun i : ℕ ↦
              expurgatedAvgTripleType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
                (hG_sub i) (hΔ_sub i) (x, y, s))
            atTop (nhds ((pX x).toReal * (pS s).toReal * (W s x y).toReal))) ∧
        ∑ a : X, (pX a).toReal * pmfShannonEntropyReal (marginalStateChannel pS W a) ≤
          Filter.liminf
            (fun i : ℕ ↦
              ((φ i : ℝ))⁻¹ *
                condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
                  (expurgatedJointPMF pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
                    (hG_sub i) (hΔ_sub i)).toMeasure)
            atTop := by
  let K : ℝ := (Fintype.card X * Fintype.card Y * Fintype.card S : ℝ)
  have hB_ev : ∀ᶠ (n : ℕ) in atTop,
      η / 2 ≤ (η - K * (1 / (4 * (n : ℝ) * (μ n) ^ 2))) := by
    have h4 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) * (μ n) ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hnμ2
    have hinv : Tendsto (fun n : ℕ ↦ K * (4 * ((n : ℝ) * (μ n) ^ 2))⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h4).const_mul K
    filter_upwards [hinv.eventually (gt_mem_nhds (half_pos hη0))] with n hn_lt
    have hmul_eq : K * (1 / (4 * (n : ℝ) * (μ n) ^ 2)) = K * (4 * ((n : ℝ) * (μ n) ^ 2))⁻¹ := by
      ring
    linarith
  have hall_ev : ∀ᶠ n in atTop,
      0 < n ∧
      (goodMessages pS W d (C n) (D n) η).Nonempty ∧
      (∀ m ∈ goodMessages pS W d (C n) (D n) η,
        0 < isacTypicalProb pS W d (C n) (D n) (μ n) m) ∧
      (∀ m ∈ goodMessages pS W d (C n) (D n) η,
        η / 2 ≤ isacTypicalProb pS W d (C n) (D n) (μ n) m) := by
    filter_upwards [eventually_gt_atTop 0, hG_ev, hΔ_ev, hB_ev] with n hn0 hGn hΔn hBn
    refine ⟨hn0, hGn, hΔn, fun m hm ↦ ?_⟩
    have hdl := delta_lower_bound pS W d (C n) hm
      (fun a b c ↦ sdmc_triple_type_concentrate pS W hn0 (C n) m (hμ_pos n) a b c)
    exact hBn.trans hdl
  rw [eventually_atTop] at hall_ev
  obtain ⟨N₀, hN₀⟩ := hall_ev
  let u : ℕ → (X → ℝ) := fun k x ↦
    expurgatedAvgInputType pS W d (C (k + N₀)) (D (k + N₀)) η (μ (k + N₀))
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.1
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.2.1 x
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ 1) := fun k ↦ by
    have hk_pos : 0 < k + N₀ := (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
    refine ⟨fun x ↦ expurgatedAvgInputType_nonneg _ _ _ _ _ _ _ _ _ x, fun x ↦ ?_⟩
    calc u k x ≤ ∑ a : X, u k a :=
          Finset.single_le_sum (fun a _ ↦ expurgatedAvgInputType_nonneg _ _ _ _ _ _ _ _ _ a)
            (Finset.mem_univ x)
      _ = 1 := sum_expurgatedAvgInputType_eq_one pS W d hk_pos _ _ _ _ _ _
  obtain ⟨pVec, hpVec_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_Icc.isSeqCompact hu_mem)
  let φ : ℕ → ℕ := fun i ↦ ψ i + N₀
  have hφ_mono : StrictMono φ := fun i j hij ↦ Nat.add_lt_add_right (hψ_mono hij) N₀
  have hG_sub : ∀ i : ℕ, (goodMessages pS W d (C (φ i)) (D (φ i)) η).Nonempty := fun i ↦
    (hN₀ (φ i) (Nat.le_add_left N₀ (ψ i))).2.1
  have hΔ_sub : ∀ i : ℕ, ∀ m ∈ goodMessages pS W d (C (φ i)) (D (φ i)) η,
      0 < isacTypicalProb pS W d (C (φ i)) (D (φ i)) (μ (φ i)) m := fun i ↦
    (hN₀ (φ i) (Nat.le_add_left N₀ (ψ i))).2.2.1
  have hΔ_lb_sub : ∀ i : ℕ, ∀ m ∈ goodMessages pS W d (C (φ i)) (D (φ i)) η,
      η / 2 ≤ isacTypicalProb pS W d (C (φ i)) (D (φ i)) (μ (φ i)) m := fun i ↦
    (hN₀ (φ i) (Nat.le_add_left N₀ (ψ i))).2.2.2
  have hφ_pos : ∀ i : ℕ, 0 < φ i := fun i ↦ (hN₀ (φ i) (Nat.le_add_left N₀ (ψ i))).1
  have havgX_lim : ∀ x : X,
      Tendsto
        (fun i : ℕ ↦
          expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
            (hG_sub i) (hΔ_sub i) x)
        atTop (nhds (pVec x)) := fun x ↦
    (tendsto_pi_nhds.mp hψ_lim) x
  have hpVec_sum : ∑ x : X, pVec x = 1 := by
    have hsum_lim :
        Tendsto
          (fun i : ℕ ↦
            ∑ x : X,
              expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
                (hG_sub i) (hΔ_sub i) x)
          atTop (nhds (∑ x : X, pVec x)) :=
      tendsto_finset_sum_local Finset.univ fun x _ ↦ havgX_lim x
    have hconst1 :
        (fun i : ℕ ↦
          ∑ x : X,
            expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
              (hG_sub i) (hΔ_sub i) x) = fun _ ↦ 1 :=
      funext fun i ↦ sum_expurgatedAvgInputType_eq_one pS W d (hφ_pos i) _ _ _ _ _ _
    rw [hconst1] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  let pX : PMF X :=
    PMF.ofFintype (fun x : X ↦ ENNReal.ofReal (pVec x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hpVec_mem.1 x, hpVec_sum, ENNReal.ofReal_one])
  have hpX_toReal : ∀ x : X, (pX x).toReal = pVec x := fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hpVec_mem.1 x)]
  refine ⟨φ, pX, hG_sub, hΔ_sub, hφ_mono, hφ_pos, ?_, ?_⟩
  · intro x y s
    rw [hpX_toReal x]
    have hprod_lim :
        Tendsto
          (fun i : ℕ ↦
            expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
              (hG_sub i) (hΔ_sub i) x * (pS s).toReal * (W s x y).toReal)
          atTop (nhds (pVec x * (pS s).toReal * (W s x y).toReal)) :=
      ((havgX_lim x).mul tendsto_const_nhds).mul tendsto_const_nhds
    have hμ_sub : Tendsto (fun i : ℕ ↦ μ (φ i)) atTop (nhds 0) :=
      hμ_zero.comp hφ_mono.tendsto_atTop
    have hlo :
        Tendsto
          (fun i : ℕ ↦
            expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
              (hG_sub i) (hΔ_sub i) x * (pS s).toReal * (W s x y).toReal - μ (φ i))
          atTop (nhds (pVec x * (pS s).toReal * (W s x y).toReal)) := by
      simpa using hprod_lim.sub hμ_sub
    have hhi :
        Tendsto
          (fun i : ℕ ↦
            expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
              (hG_sub i) (hΔ_sub i) x * (pS s).toReal * (W s x y).toReal + μ (φ i))
          atTop (nhds (pVec x * (pS s).toReal * (W s x y).toReal)) := by
      simpa using hprod_lim.add hμ_sub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun i ↦ ?_) (fun i ↦ ?_)
    · have habs := abs_expurgatedAvgTripleType_sub_le pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
        (hG_sub i) (hΔ_sub i) x y s
      linarith [(abs_sub_le_iff.mp habs).2]
    · have habs := abs_expurgatedAvgTripleType_sub_le pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
        (hG_sub i) (hΔ_sub i) x y s
      linarith [(abs_sub_le_iff.mp habs).1]
  · let C_log : ℝ :=
      ∑ a : X, ∑ b : Y,
        if 0 < (marginalStateChannel pS W a b).toReal then
          Real.log (marginalStateChannel pS W a b).toReal
        else 0
    let L_seq : ℕ → ℝ := fun i ↦
      (∑ a : X,
          expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
            (hG_sub i) (hΔ_sub i) a *
          pmfShannonEntropyReal (marginalStateChannel pS W a)) +
        Real.log (η / 2) / (φ i : ℝ) +
        (Fintype.card S : ℝ) * μ (φ i) * C_log
    let R_seq : ℕ → ℝ := fun i ↦
      ((φ i : ℝ))⁻¹ *
        condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1)
          (expurgatedJointPMF pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
            (hG_sub i) (hΔ_sub i)).toMeasure
    have hL_lim :
        Tendsto L_seq atTop
          (nhds (∑ a : X,
            (pX a).toReal * pmfShannonEntropyReal (marginalStateChannel pS W a))) := by
      have h1 :
          Tendsto
            (fun i : ℕ ↦
              ∑ a : X,
                expurgatedAvgInputType pS W d (C (φ i)) (D (φ i)) η (μ (φ i))
                  (hG_sub i) (hΔ_sub i) a *
                pmfShannonEntropyReal (marginalStateChannel pS W a))
            atTop
            (nhds (∑ a : X,
            (pX a).toReal * pmfShannonEntropyReal (marginalStateChannel pS W a))) := by
        refine tendsto_finset_sum_local Finset.univ fun a _ ↦ ?_
        rw [hpX_toReal a]
        exact (havgX_lim a).mul tendsto_const_nhds
      have hφ_cast : Tendsto (fun i : ℕ ↦ (φ i : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have h2 : Tendsto (fun i : ℕ ↦ Real.log (η / 2) / (φ i : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp hφ_cast).const_mul (Real.log (η / 2))
      have h3 : Tendsto (fun i : ℕ ↦ (Fintype.card S : ℝ) * μ (φ i) * C_log) atTop (nhds 0) := by
        have hμ' :=
          ((hμ_zero.comp hφ_mono.tendsto_atTop).const_mul (Fintype.card S : ℝ)).mul_const C_log
        simpa using hμ'
      simpa [L_seq] using (h1.add h2).add h3
    have hLR : ∀ i : ℕ, L_seq i ≤ R_seq i := fun i ↦
      condEntropyRVReal_tildeY_ge pS W d (hφ_pos i) (C (φ i)) (hG_sub i) (hΔ_lb_sub i)
        (hΔ_sub i) (half_pos hη0)
    have hR_ub : ∀ i : ℕ, R_seq i ≤ Real.log (Fintype.card Y : ℝ) := fun i ↦ by
      have : Nonempty Y := by
        obtain ⟨m, _⟩ := hG_sub i
        obtain ⟨sy, hsy⟩ := (expurgatedCondPMF pS W d (C (φ i)) (D (φ i)) (μ (φ i)) m
          (hΔ_sub i m ‹_›)).support_nonempty
        exact ⟨sy.2 ⟨0, hφ_pos i⟩⟩
      have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
      have hn_pos : (0 : ℝ) < φ i := Nat.cast_pos.mpr (hφ_pos i)
      let Gi := goodMessages pS W d (C (φ i)) (D (φ i)) η
      have hGi_pos : (0 : ℝ) < Gi.card := Nat.cast_pos.mpr (hG_sub i).card_pos
      dsimp [R_seq]
      rw [condEntropyRVReal_tildeY_eq_avg]
      have hterm : ∀ m : ↥Gi,
          pmfShannonEntropyReal
            ((expurgatedCondPMF pS W d (C (φ i)) (D (φ i)) (μ (φ i)) m.1
              (hΔ_sub i m.1 m.2)).map Prod.snd) ≤ (φ i : ℝ) * Real.log (Fintype.card Y : ℝ) :=
        fun m ↦ by
          calc _ ≤ Real.log (Fintype.card (Fin (φ i) → Y) : ℝ) :=
                pmfShannonEntropyReal_le_log_card _
          _ = Real.log ((Fintype.card Y : ℝ) ^ (φ i)) := by
              rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          _ = (φ i : ℝ) * Real.log (Fintype.card Y : ℝ) := Real.log_pow _ _
      have hsum_le :
          (∑ m : ↥Gi,
            pmfShannonEntropyReal
              ((expurgatedCondPMF pS W d (C (φ i)) (D (φ i)) (μ (φ i)) m.1
                (hΔ_sub i m.1 m.2)).map Prod.snd)) ≤
            (Gi.card : ℝ) * ((φ i : ℝ) * Real.log (Fintype.card Y : ℝ)) := by
        calc _ ≤ ∑ _m : ↥Gi, (φ i : ℝ) * Real.log (Fintype.card Y : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ hterm m
          _ = (Gi.card : ℝ) * ((φ i : ℝ) * Real.log (Fintype.card Y : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hGi_pos.le)
      rw [inv_mul_cancel_left₀ hGi_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
      rwa [inv_mul_cancel_left₀ hn_pos.ne'] at h2
    have hR_bdd : IsBoundedUnder (· ≤ ·) atTop R_seq :=
      ⟨Real.log (Fintype.card Y : ℝ), Filter.eventually_map.mpr (Eventually.of_forall hR_ub)⟩
    rw [← hL_lim.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall hLR) hL_lim.isBoundedUnder_ge
      hR_bdd.isCoboundedUnder_ge

end Lemma3


end Papers.arxiv_2507_16384

end
