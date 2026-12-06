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

public import Papers.arxiv_2507_16384.ISACModel
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Expurgated Joint Distribution, Typicality Lower Bound, and Appendix C Rate Inequality

Formalization of the expurgated typical set, the typicality probability lower bound, the
expurgated joint probability law, and the Appendix C Fano-type rate upper bound from Section 3.1
and Appendix C of *Typicality with Feedback* (`arXiv:2507.16384v1`), under standard Lean axioms:

- **Expurgated typical set (`eqs. (ISACcond1)-(ISACcond3)`, `main.tex:448-452, 469, 480`)**:
  `isacTypicalSet` ($\mathcal{D}_{n,m}$) of state-output trajectories $(s^n, y^n)$ satisfying
  correct decoding $g^{(n)}(y^n) = m$, distortion bound $\mathrm{dist}^n(\hat{s}^n, s^n) \le D$,
  and joint empirical type concentration within $\mu$; and its conditional probability mass
  `isacTypicalProb` ($\Delta_{n,m}$).
- **Typicality probability lower bound (`eq:upper_bound_Delta`, `main.tex:483-510`)**:
  `delta_lower_bound` showing $\Delta_{n,m} \ge \eta - |\mathcal{X}||\mathcal{Y}||\mathcal{S}| B$
  for every good message $m \in \tilde{\mathcal{M}}_n$ given single-triple exceedance bound $B$.
- **Expurgated conditional and joint PMFs (`main.tex:461, 473-479`)**: `expurgatedCondPMF`
  ($P_{\tilde{S}^n, \tilde{Y}^n \mid \tilde{M} = m}$), `expurgatedJointPMF`
  ($P_{\tilde{M}, \tilde{S}^n, \tilde{Y}^n}$), and support membership
  `expurgatedJointPMF_decoder_eq` showing zero decoding error, bounded distortion, and empirical
  type concentration on the support.
- **Time-averaged output marginal and Appendix C rate bound (`app:ineqR`, `eq:ISACravantlimite`,
  `main.tex:772-801`)**: `tildeYCoordPMF`, `tildeYAvgPMF` ($P_{\tilde{Y}_{T_n}}$), and
  `rate_fano_upper_bound` establishing
  $\log M \le n H(\tilde{Y}_{T_n}) - H(\tilde{Y}^n \mid \tilde{M}) - \log \gamma$.

## Main declarations

- `isacTypicalSet`, `mem_isacTypicalSet_iff`, `isacTypicalProb`, `isacTypicalProb_nonneg`,
  `isacTypicalProb_le_one`.
- `delta_lower_bound`.
- `expurgatedCondPMF`, `expurgatedCondPMF_apply`, `toReal_expurgatedCondPMF_apply`,
  `expurgatedJointPMF`, `expurgatedJointPMF_apply`, `toReal_expurgatedJointPMF_apply`,
  `expurgatedJointPMF_mem_isacTypicalSet`, `expurgatedJointPMF_decoder_eq`,
  `expurgatedJointPMF_map_fst`.
- `tildeYCoordPMF`, `tildeYAvgPMF`, `toReal_tildeYAvgPMF_apply`,
  `shannonEntropyRVReal_tildeY_avg_le`, `rate_fano_upper_bound`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Conditions `(ISACcond1)`–`(ISACcond3)` and `\mathcal{D}_{n,m}`, `\Delta_{n,m}`
  (`main.tex:448-452, 469, 480`): `isacTypicalSet`, `isacTypicalProb`.
- Lower bound `eq:upper_bound_Delta` (`main.tex:483-510`): `delta_lower_bound`.
- Expurgated PMFs (`main.tex:461, 473-479`): `expurgatedCondPMF`, `expurgatedJointPMF`,
  `expurgatedJointPMF_decoder_eq`.
- Appendix C (`app:ineqR`, eq. `eq:ISACravantlimite`, `main.tex:772-801`):
  `tildeYAvgPMF`, `rate_fano_upper_bound`.

## Formalization Notes

None for the expurgated typical set, `eq:upper_bound_Delta`, or Appendix C.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_16384

/-! ### Expurgated typical set `\mathcal{D}_{n,m}` and probability `\Delta_{n,m}` -/

section TypicalSet

/-- Expurgated typical set `\mathcal{D}_{n,m}` (`eqs. (ISACcond1)-(ISACcond3)`,
`main.tex:448-452, 469`) of state-output pairs `(s, y)` for message `m` satisfying:
1. `C.decoder y = m`,
2. `avgDistortion d (C.estimator (isacInputSeq C m y) y) s ≤ D`, and
3. `|tripleEmpType (isacInputSeq C m y) y s a b c -
      empType (isacInputSeq C m y) a * (pS c).toReal * (W c a b).toReal| ≤ μ`
   for all `(a, b, c) : X × Y × S`. -/
@[nolint defsWithUnderscore]
def isacTypicalSet {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M) :
    Finset ((Fin n → S) × (Fin n → Y)) :=
  let P : (Fin n → S) × (Fin n → Y) → Prop := fun sy ↦
    C.decoder sy.2 = m ∧
      avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1 ≤ D ∧
      ∀ (a : X) (b : Y) (c : S),
        |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
          empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| ≤ μ
  have : DecidablePred P := Classical.decPred P
  Finset.univ.filter P

/-- Membership characterization for `isacTypicalSet`. -/
@[simp, grind =]
theorem mem_isacTypicalSet_iff {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M)
    (s : Fin n → S) (y : Fin n → Y) :
    (s, y) ∈ isacTypicalSet pS W d C D μ m ↔
      C.decoder y = m ∧
        avgDistortion d (C.estimator (isacInputSeq C m y) y) s ≤ D ∧
        ∀ (a : X) (b : Y) (c : S),
          |tripleEmpType (isacInputSeq C m y) y s a b c -
            empType (isacInputSeq C m y) a * (pS c).toReal * (W c a b).toReal| ≤ μ := by
  exact show (s, y) ∈ isacTypicalSet pS W d C D μ m ↔ _ from by
    rw [isacTypicalSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Conditional probability `\Delta_{n,m} = P((S^n, Y^n) \in \mathcal{D}_{n,m} \mid M = m)`
(`main.tex:480`). -/
@[nolint defsWithUnderscore]
def isacTypicalProb {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M) : ℝ :=
  ∑ sy ∈ isacTypicalSet pS W d C D μ m, (isacCondPMF pS W C m sy).toReal

/-- `isacTypicalProb` is nonnegative. -/
theorem isacTypicalProb_nonneg {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M) :
    0 ≤ isacTypicalProb pS W d C D μ m :=
  Finset.sum_nonneg (s := isacTypicalSet pS W d C D μ m) fun _ _ ↦ ENNReal.toReal_nonneg

/-- `isacTypicalProb` is at most `1`. -/
theorem isacTypicalProb_le_one {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M) :
    isacTypicalProb pS W d C D μ m ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
    (isacCondPMF pS W C m).sum_toReal_eq_one

/-- **Lower bound on `\Delta_{n,m}` (`eq:upper_bound_Delta`, `main.tex:483-510`)**:
for any good message `m ∈ goodMessages pS W d C D η` and any per-triple exceedance bound `B`,
`\Delta_{n,m} \ge \eta - |\mathcal{X}| |\mathcal{Y}| |\mathcal{S}| B`. -/
theorem delta_lower_bound {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) {D η μ B : ℝ} {m : Fin M}
    (hm : m ∈ goodMessages pS W d C D η)
    (htyp : ∀ (a : X) (b : Y) (c : S),
      (∑ sy : (Fin n → S) × (Fin n → Y),
        if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
            empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
        then (isacCondPMF pS W C m sy).toReal else 0) ≤ B) :
    η - (Fintype.card X * Fintype.card Y * Fintype.card S : ℝ) * B ≤
      isacTypicalProb pS W d C D μ m := by
  let Dset := isacTypicalSet pS W d C D μ m
  have hcompl_eq :
      1 - isacTypicalProb pS W d C D μ m =
        ∑ sy : (Fin n → S) × (Fin n → Y),
          if sy ∉ Dset then (isacCondPMF pS W C m sy).toReal else 0 := by
    have hsum1 :
        (∑ sy : (Fin n → S) × (Fin n → Y),
          if sy ∈ Dset then (isacCondPMF pS W C m sy).toReal else 0) +
        (∑ sy : (Fin n → S) × (Fin n → Y),
          if sy ∉ Dset then (isacCondPMF pS W C m sy).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hite : ∀ sy : (Fin n → S) × (Fin n → Y),
          (if sy ∈ Dset then (isacCondPMF pS W C m sy).toReal else 0) +
            (if sy ∉ Dset then (isacCondPMF pS W C m sy).toReal else 0) =
            (isacCondPMF pS W C m sy).toReal := fun sy ↦ by split_ifs <;> simp
      simp_rw [hite, (isacCondPMF pS W C m).sum_toReal_eq_one]
    have htyp_eq :
        isacTypicalProb pS W d C D μ m =
          ∑ sy : (Fin n → S) × (Fin n → Y),
            if sy ∈ Dset then (isacCondPMF pS W C m sy).toReal else 0 := by
      rw [isacTypicalProb, Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  have hpoint : ∀ sy : (Fin n → S) × (Fin n → Y),
      (if sy ∉ Dset then (isacCondPMF pS W C m sy).toReal else 0) ≤
        (if C.decoder sy.2 ≠ m ∨
            D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1
          then (isacCondPMF pS W C m sy).toReal else 0) +
          ∑ a : X, ∑ b : Y, ∑ c : S,
            (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
                empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
              then (isacCondPMF pS W C m sy).toReal else 0) := by
    intro ⟨s, y⟩
    have hnn_sum :
        0 ≤ ∑ a : X, ∑ b : Y, ∑ c : S,
          (if |tripleEmpType (isacInputSeq C m y) y s a b c -
              empType (isacInputSeq C m y) a * (pS c).toReal * (W c a b).toReal| > μ
            then (isacCondPMF pS W C m (s, y)).toReal else 0) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    by_cases hmem : (s, y) ∈ Dset
    · simp only [hmem, not_true_eq_false, ↓reduceIte]
      have hbad0 :
          0 ≤ if C.decoder y ≠ m ∨
              D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s
            then (isacCondPMF pS W C m (s, y)).toReal else 0 := by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      linarith
    · simp only [hmem, not_false_eq_true, ↓reduceIte]
      have hnot := (mem_isacTypicalSet_iff pS W d C D μ m s y).not.mp hmem
      push Not at hnot
      by_cases hdec : C.decoder y ≠ m
      · have hcond :
            C.decoder y ≠ m ∨
              D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s := Or.inl hdec
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]
        linarith
      · push Not at hdec
        by_cases hdist : D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s
        · have hcond :
              C.decoder y ≠ m ∨
                D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s := Or.inr hdist
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]
          linarith
        · push Not at hdist
          obtain ⟨a₀, b₀, c₀, hgt⟩ := hnot hdec hdist
          have hbad0 :
              0 ≤ if C.decoder y ≠ m ∨
                  D < avgDistortion d (C.estimator (isacInputSeq C m y) y) s
                then (isacCondPMF pS W C m (s, y)).toReal else 0 := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          let f : X → Y → S → ℝ := fun a b c ↦
            if |tripleEmpType (isacInputSeq C m y) y s a b c -
                empType (isacInputSeq C m y) a * (pS c).toReal * (W c a b).toReal| > μ
            then (isacCondPMF pS W C m (s, y)).toReal else 0
          have hf_nn : ∀ a b c, 0 ≤ f a b c := fun a b c ↦ by
            dsimp [f]
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          have h1 : (isacCondPMF pS W C m (s, y)).toReal ≤ ∑ c : S, f a₀ b₀ c := by
            have heval : (isacCondPMF pS W C m (s, y)).toReal = f a₀ b₀ c₀ := by
              dsimp [f]
              exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)).symm
            rw [heval]
            exact Finset.single_le_sum (f := fun c : S ↦ f a₀ b₀ c)
              (fun c _ ↦ hf_nn a₀ b₀ c) (Finset.mem_univ c₀)
          have h2 : (∑ c : S, f a₀ b₀ c) ≤ ∑ b : Y, ∑ c : S, f a₀ b c :=
            Finset.single_le_sum (f := fun b : Y ↦ ∑ c : S, f a₀ b c)
              (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hf_nn a₀ b c) (Finset.mem_univ b₀)
          have h3 : (∑ b : Y, ∑ c : S, f a₀ b c) ≤ ∑ a : X, ∑ b : Y, ∑ c : S, f a b c :=
            Finset.single_le_sum (f := fun a : X ↦ ∑ b : Y, ∑ c : S, f a b c)
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hf_nn a b c)
              (Finset.mem_univ a₀)
          have htriple_le := h1.trans (h2.trans h3)
          dsimp [f] at htriple_le
          linarith
  have hsum_le :
      1 - isacTypicalProb pS W d C D μ m ≤
        isacCodewordBadProb pS W d C D m +
          ∑ a : X, ∑ b : Y, ∑ c : S,
            ∑ sy : (Fin n → S) × (Fin n → Y),
              (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
                  empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
                then (isacCondPMF pS W C m sy).toReal else 0) := by
    rw [hcompl_eq]
    calc ∑ sy : (Fin n → S) × (Fin n → Y),
          (if sy ∉ Dset then (isacCondPMF pS W C m sy).toReal else 0)
        ≤ ∑ sy : (Fin n → S) × (Fin n → Y),
            ((if C.decoder sy.2 ≠ m ∨
                D < avgDistortion d (C.estimator (isacInputSeq C m sy.2) sy.2) sy.1
              then (isacCondPMF pS W C m sy).toReal else 0) +
              ∑ a : X, ∑ b : Y, ∑ c : S,
                (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
                    empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
                  then (isacCondPMF pS W C m sy).toReal else 0)) :=
          Finset.sum_le_sum fun sy _ ↦ hpoint sy
      _ = isacCodewordBadProb pS W d C D m +
            ∑ sy : (Fin n → S) × (Fin n → Y), ∑ a : X, ∑ b : Y, ∑ c : S,
              (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
                  empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
                then (isacCondPMF pS W C m sy).toReal else 0) := by
          rw [Finset.sum_add_distrib, isacCodewordBadProb_def]
      _ = isacCodewordBadProb pS W d C D m +
            ∑ a : X, ∑ b : Y, ∑ c : S, ∑ sy : (Fin n → S) × (Fin n → Y),
              (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
                  empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
                then (isacCondPMF pS W C m sy).toReal else 0) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
  have hbad_le : isacCodewordBadProb pS W d C D m ≤ 1 - η :=
    (mem_goodMessages_iff pS W d C D η m).mp hm
  have htyp_sum_le :
      (∑ a : X, ∑ b : Y, ∑ c : S, ∑ sy : (Fin n → S) × (Fin n → Y),
        (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
            empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
          then (isacCondPMF pS W C m sy).toReal else 0)) ≤
        (Fintype.card X * Fintype.card Y * Fintype.card S : ℝ) * B := by
    calc ∑ a : X, ∑ b : Y, ∑ c : S, ∑ sy : (Fin n → S) × (Fin n → Y),
          (if |tripleEmpType (isacInputSeq C m sy.2) sy.2 sy.1 a b c -
              empType (isacInputSeq C m sy.2) a * (pS c).toReal * (W c a b).toReal| > μ
            then (isacCondPMF pS W C m sy).toReal else 0)
        ≤ ∑ _a : X, ∑ _b : Y, ∑ _c : S, B :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ htyp a b c
      _ = (Fintype.card X * Fintype.card Y * Fintype.card S : ℝ) * B := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  linarith

end TypicalSet

/-! ### Expurgated conditional and joint PMFs (`main.tex:461, 473-479`) -/

section ExpurgatedDistribution

private lemma sum_expurgatedCond_weight_eq_one {X Y S : Type*} [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M)
    (D μ : ℝ) (m : Fin M) (hΔ : 0 < isacTypicalProb pS W d C D μ m) :
    ∑ sy : (Fin n → S) × (Fin n → Y),
      ENNReal.ofReal
        ((if sy ∈ isacTypicalSet pS W d C D μ m then (isacCondPMF pS W C m sy).toReal else 0) /
          isacTypicalProb pS W d C D μ m) = 1 := by
  have hnn : ∀ sy : (Fin n → S) × (Fin n → Y),
      0 ≤ (if sy ∈ isacTypicalSet pS W d C D μ m then (isacCondPMF pS W C m sy).toReal else 0) /
        isacTypicalProb pS W d C D μ m := fun sy ↦
    div_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hΔ.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun sy _ ↦ hnn sy, ← Finset.sum_div, Finset.sum_ite_mem,
    Finset.univ_inter, ← isacTypicalProb, div_self hΔ.ne', ENNReal.ofReal_one]

/-- Expurgated conditional distribution `P_{\tilde{S}^n, \tilde{Y}^n \mid \tilde{M} = m}`
(`main.tex:473-479`) obtained by conditioning `isacCondPMF pS W C m` on `isacTypicalSet`. -/
@[nolint defsWithUnderscore]
def expurgatedCondPMF {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M)
    (hΔ : 0 < isacTypicalProb pS W d C D μ m) :
    PMF ((Fin n → S) × (Fin n → Y)) :=
  PMF.ofFintype
    (fun sy ↦ ENNReal.ofReal
      ((if sy ∈ isacTypicalSet pS W d C D μ m then (isacCondPMF pS W C m sy).toReal else 0) /
        isacTypicalProb pS W d C D μ m))
    (sum_expurgatedCond_weight_eq_one pS W d C D μ m hΔ)

/-- Pointwise evaluation of `expurgatedCondPMF`. -/
@[simp, grind =]
theorem expurgatedCondPMF_apply {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M)
    (hΔ : 0 < isacTypicalProb pS W d C D μ m) (sy : (Fin n → S) × (Fin n → Y)) :
    expurgatedCondPMF pS W d C D μ m hΔ sy =
      ENNReal.ofReal
        ((if sy ∈ isacTypicalSet pS W d C D μ m then (isacCondPMF pS W C m sy).toReal else 0) /
          isacTypicalProb pS W d C D μ m) := by
  exact show expurgatedCondPMF pS W d C D μ m hΔ sy = _ from by
    rw [expurgatedCondPMF, PMF.ofFintype_apply]

/-- Real-valued pointwise evaluation of `expurgatedCondPMF`. -/
theorem toReal_expurgatedCondPMF_apply {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D μ : ℝ) (m : Fin M)
    (hΔ : 0 < isacTypicalProb pS W d C D μ m) (sy : (Fin n → S) × (Fin n → Y)) :
    (expurgatedCondPMF pS W d C D μ m hΔ sy).toReal =
      (if sy ∈ isacTypicalSet pS W d C D μ m then (isacCondPMF pS W C m sy).toReal else 0) /
        isacTypicalProb pS W d C D μ m := by
  rw [expurgatedCondPMF_apply pS W d C D μ m hΔ sy, ENNReal.toReal_ofReal]
  exact div_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hΔ.le

/-- Expurgated joint distribution `P_{\tilde{M}, \tilde{S}^n, \tilde{Y}^n}`
(`main.tex:461, 473-479`) with `\tilde{M}` uniform on `goodMessages pS W d C D η` and conditional
trajectory distribution `expurgatedCondPMF`. -/
@[nolint defsWithUnderscore]
def expurgatedJointPMF {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D η μ : ℝ) (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    PMF (↥(goodMessages pS W d C D η) × (Fin n → S) × (Fin n → Y)) :=
  have : Nonempty ↥(goodMessages pS W d C D η) := hG.to_subtype
  (PMF.uniformFintype ↥(goodMessages pS W d C D η)).bind fun m ↦
    (expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map fun sy ↦ (m, sy)

/-- Pointwise evaluation of `expurgatedJointPMF`. -/
@[simp, grind =]
theorem expurgatedJointPMF_apply {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (m : ↥(goodMessages pS W d C D η)) (s : Fin n → S) (y : Fin n → Y) :
    expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y) =
      ((goodMessages pS W d C D η).card : ℝ≥0∞)⁻¹ *
        expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2) (s, y) := by
  have : Nonempty ↥(goodMessages pS W d C D η) := hG.to_subtype
  rw [expurgatedJointPMF, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.uniformFintype_apply, Fintype.card_coe, PMF.map_apply, tsum_eq_single (s, y)]
    · simp
    · intro sy hsy
      have hne : (m, s, y) ≠ (m, sy) := fun h ↦ hsy (Prod.mk.inj h).2.symm
      simp [hne]
  · intro m' hm'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun sy ↦ by simp [hm'.symm], mul_zero]

/-- Real-valued pointwise evaluation of `expurgatedJointPMF`. -/
theorem toReal_expurgatedJointPMF_apply {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    (m : ↥(goodMessages pS W d C D η)) (s : Fin n → S) (y : Fin n → Y) :
    (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y)).toReal =
      ((goodMessages pS W d C D η).card : ℝ)⁻¹ *
        (expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2) (s, y)).toReal := by
  rw [expurgatedJointPMF_apply pS W d C D η μ hG hΔ m s y,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- First-coordinate marginal of `expurgatedJointPMF` is uniform over `goodMessages`. -/
theorem expurgatedJointPMF_map_fst {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    (expurgatedJointPMF pS W d C D η μ hG hΔ).map Prod.fst =
      @PMF.uniformFintype ↥(goodMessages pS W d C D η) _ hG.to_subtype := by
  have : Nonempty ↥(goodMessages pS W d C D η) := hG.to_subtype
  rw [expurgatedJointPMF, PMF.map_bind]
  have hcomp :
      (fun m : ↥(goodMessages pS W d C D η) ↦
        ((expurgatedCondPMF pS W d C D μ m.1 (hΔ m.1 m.2)).map fun sy ↦ (m, sy)).map Prod.fst) =
        PMF.pure := by
    funext m
    rw [PMF.map_comp]
    exact PMF.map_const _ m
  rw [hcomp, PMF.bind_pure]

/-- Any point `(m, s, y)` in the support of `expurgatedJointPMF` satisfies
`(s, y) ∈ isacTypicalSet pS W d C D μ m.1`. -/
theorem expurgatedJointPMF_mem_isacTypicalSet {X Y S : Type*} [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    {m : ↥(goodMessages pS W d C D η)} {s : Fin n → S} {y : Fin n → Y}
    (hne : expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y) ≠ 0) :
    (s, y) ∈ isacTypicalSet pS W d C D μ m.1 := by
  by_contra hnot
  apply hne
  rw [expurgatedJointPMF_apply pS W d C D η μ hG hΔ, expurgatedCondPMF_apply,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_div, ENNReal.ofReal_zero, mul_zero]

/-- On every `(m, s, y)` with `expurgatedJointPMF ... (m, s, y) ≠ 0`, exact decoding
`C.decoder y = m.1`, block distortion `≤ D`, and joint empirical type concentration within `μ`
all hold (`eqs. (ISACcond1)-(ISACcond3)`). -/
theorem expurgatedJointPMF_decoder_eq {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m)
    {m : ↥(goodMessages pS W d C D η)} {s : Fin n → S} {y : Fin n → Y}
    (hne : expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y) ≠ 0) :
    C.decoder y = m.1 ∧
      avgDistortion d (C.estimator (isacInputSeq C m.1 y) y) s ≤ D ∧
      ∀ (a : X) (b : Y) (c : S),
        |tripleEmpType (isacInputSeq C m.1 y) y s a b c -
          empType (isacInputSeq C m.1 y) a * (pS c).toReal * (W c a b).toReal| ≤ μ :=
  (mem_isacTypicalSet_iff pS W d C D μ m.1 s y).mp
    (expurgatedJointPMF_mem_isacTypicalSet pS W d C D η μ hG hΔ hne)

end ExpurgatedDistribution

/-! ### Time-averaged output law `P_{\tilde{Y}_{T_n}}` and Appendix C rate bound -/

section AppendixCRateBound

/-- Marginal PMF of the `i`-th channel output `\tilde{Y}_i` under `expurgatedJointPMF`. -/
@[nolint defsWithUnderscore]
def tildeYCoordPMF {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D η μ : ℝ) (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) (i : Fin n) :
    PMF Y :=
  (expurgatedJointPMF pS W d C D η μ hG hΔ).map fun z ↦ z.2.2 i

/-- Real-valued evaluation of `tildeYCoordPMF` as a finite sum over `(m, s, y')`. -/
theorem toReal_tildeYCoordPMF_apply {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) (i : Fin n)
    (y : Y) :
    (tildeYCoordPMF pS W d C D η μ hG hΔ i y).toReal =
      ∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y' : Fin n → Y,
        if y' i = y then (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y')).toReal else 0 := by
  let pExp := expurgatedJointPMF pS W d C D η μ hG hΔ
  rw [tildeYCoordPMF, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> [exact pExp.apply_ne_top z; exact by simp],
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exact False.elim (h2 (Eq.symm h1))
  · exact False.elim (h1 (Eq.symm h3))
  · exact ENNReal.toReal_zero

private def tildeYAvgWeight {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (C : ISACCode X Y S n M) (D η μ : ℝ) (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) (y : Y) : ℝ :=
  ∑ i : Fin n, (n : ℝ)⁻¹ *
    ∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y' : Fin n → Y,
      if y' i = y then (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y')).toReal else 0

private lemma tildeYAvgWeight_nonneg {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) (y : Y) :
    0 ≤ tildeYAvgWeight pS W d C D η μ hG hΔ y := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun y' _ ↦ ?_
  split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma sum_tildeYAvgWeight_eq_one {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (hn : 0 < n) (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    ∑ y : Y, ENNReal.ofReal (tildeYAvgWeight pS W d C D η μ hG hΔ y) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ tildeYAvgWeight_nonneg pS W d C D η μ hG hΔ y]
  have hsum_y : (∑ y : Y, tildeYAvgWeight pS W d C D η μ hG hΔ y) = 1 := by
    dsimp only [tildeYAvgWeight]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ y : Y, (n : ℝ)⁻¹ *
          ∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y' : Fin n → Y,
            if y' i = y then (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y')).toReal else 0) =
          (n : ℝ)⁻¹ := fun i ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hm_sum :
          (∑ m : ↥(goodMessages pS W d C D η), ∑ y : Y, ∑ s : Fin n → S, ∑ y' : Fin n → Y,
            if y' i = y then (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y')).toReal else 0) =
            ∑ z : ↥(goodMessages pS W d C D η) × (Fin n → S) × (Fin n → Y),
              (expurgatedJointPMF pS W d C D η μ hG hΔ z).toReal := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_ite_eq]
        simp
      rw [hm_sum, (expurgatedJointPMF pS W d C D η μ hG hΔ).sum_toReal_eq_one, mul_one]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  rw [hsum_y, ENNReal.ofReal_one]

/-- Time-averaged output distribution `P_{\tilde{Y}_{T_n}}` (`main.tex:666, 797`) where `T_n` is
uniform over `Fin n` (`0 < n`) and independent of `(\tilde{M}, \tilde{S}^n, \tilde{Y}^n)`. -/
@[nolint defsWithUnderscore]
def tildeYAvgPMF {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (hn : 0 < n) (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    PMF Y :=
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (tildeYAvgWeight pS W d C D η μ hG hΔ y))
    (sum_tildeYAvgWeight_eq_one pS W d hn C D η μ hG hΔ)

/-- Real-valued pointwise evaluation of `tildeYAvgPMF`. -/
theorem toReal_tildeYAvgPMF_apply {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] (pS : PMF S) (W : S → DiscreteChannel X Y)
    (d : S → S → ℝ) {n M : ℕ} (hn : 0 < n) (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) (y : Y) :
    (tildeYAvgPMF pS W d hn C D η μ hG hΔ y).toReal =
      ∑ i : Fin n, (n : ℝ)⁻¹ *
        ∑ m : ↥(goodMessages pS W d C D η), ∑ s : Fin n → S, ∑ y' : Fin n → Y,
          if y' i = y then (expurgatedJointPMF pS W d C D η μ hG hΔ (m, s, y')).toReal else 0 := by
  rw [tildeYAvgPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (tildeYAvgWeight_nonneg pS W d C D η μ hG hΔ y)]
  rfl

/-- Concavity inequality `(1 / n) \sum_{i=1}^n H(\tilde{Y}_i) \le H(\tilde{Y}_{T_n})`
(`main.tex:796-800`). -/
theorem shannonEntropyRVReal_tildeY_avg_le {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace S] (pS : PMF S) (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (hn : 0 < n) (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    (n : ℝ)⁻¹ *
        ∑ i : Fin n,
          shannonEntropyRVReal (fun z ↦ z.2.2 i)
            (expurgatedJointPMF pS W d C D η μ hG hΔ).toMeasure ≤
      pmfShannonEntropyReal (tildeYAvgPMF pS W d hn C D η μ hG hΔ) := by
  let pExp := expurgatedJointPMF pS W d C D η μ hG hΔ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoord_ent : ∀ i : Fin n,
      shannonEntropyRVReal (fun z ↦ z.2.2 i) pExp.toMeasure =
        pmfShannonEntropyReal (tildeYCoordPMF pS W d C D η μ hG hΔ i) := fun i ↦ by
    have hmeas : Measurable (fun z : ↥(goodMessages pS W d C D η) × (Fin n → S) × (Fin n → Y) ↦
        z.2.2 i) := (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ pExp hmeas, shannonEntropyReal_toMeasure]
    rfl
  change (n : ℝ)⁻¹ * ∑ i : Fin n, shannonEntropyRVReal (fun z ↦ z.2.2 i) pExp.toMeasure ≤ _
  simp_rw [hcoord_ent]
  simp_rw [pmfShannonEntropyReal_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← Finset.mul_sum, Finset.mul_sum]
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (p := fun i : Fin n ↦ (tildeYCoordPMF pS W d C D η μ hG hΔ i y).toReal)
    (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
  have havg_y :
      (∑ i : Fin n, (n : ℝ)⁻¹ * (tildeYCoordPMF pS W d C D η μ hG hΔ i y).toReal) =
        (tildeYAvgPMF pS W d hn C D η μ hG hΔ y).toReal := by
    rw [toReal_tildeYAvgPMF_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toReal_tildeYCoordPMF_apply]
  simp_rw [smul_eq_mul] at hjensen
  rw [havg_y] at hjensen
  exact hjensen

/-- **Appendix C Fano-type rate upper bound (`app:ineqR`, `eq:ISACravantlimite`,
`main.tex:772-801`)**: for `0 < n`, `0 < M`, nonempty `goodMessages`, and positive typicality
probabilities, letting `\gamma = |\tilde{\mathcal{M}}_n| / M`,
`\log M \le n H(\tilde{Y}_{T_n}) - H(\tilde{Y}^n \mid \tilde{M}) - \log \gamma`. -/
theorem rate_fano_upper_bound {X Y S : Type*} [Fintype Y] [Fintype S] [DecidableEq X]
    [DecidableEq Y] [DecidableEq S] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (d : S → S → ℝ) {n M : ℕ}
    (hn : 0 < n) (hM : 0 < M) (C : ISACCode X Y S n M) (D η μ : ℝ)
    (hG : (goodMessages pS W d C D η).Nonempty)
    (hΔ : ∀ m ∈ goodMessages pS W d C D η, 0 < isacTypicalProb pS W d C D μ m) :
    let P_exp := (expurgatedJointPMF pS W d C D η μ hG hΔ).toMeasure
    let γ : ℝ := ((goodMessages pS W d C D η).card : ℝ) / (M : ℝ)
    Real.log (M : ℝ) ≤
      (n : ℝ) * pmfShannonEntropyReal (tildeYAvgPMF pS W d hn C D η μ hG hΔ) -
        condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1) P_exp - Real.log γ := by
  dsimp only
  let G := goodMessages pS W d C D η
  let pExp := expurgatedJointPMF pS W d C D η μ hG hΔ
  let P_exp := pExp.toMeasure
  let γ : ℝ := (G.card : ℝ) / (M : ℝ)
  let U := fun z : ↥G × (Fin n → S) × (Fin n → Y) ↦ z.1
  let V := fun z : ↥G × (Fin n → S) × (Fin n → Y) ↦ z.2.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hG_pos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
  have hU_m : Measurable U := measurable_fst
  have hV_m : Measurable V := measurable_snd.comp measurable_snd
  have hU_meas : AEMeasurable U P_exp := hU_m.aemeasurable
  have hV_meas : AEMeasurable V P_exp := hV_m.aemeasurable
  have hHM : shannonEntropyRVReal U P_exp = Real.log γ + Real.log (M : ℝ) := by
    have : Nonempty ↥G := hG.to_subtype
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map U pExp hU_m,
      expurgatedJointPMF_map_fst, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ↥G)).mpr rfl, Fintype.card_coe]
    dsimp [γ]
    rw [Real.log_div hG_pos.ne' hM_pos.ne']
    ring
  have hcond_zero : condEntropyRVReal U V P_exp = 0 := by
    rw [condEntropyRVReal_eq_zero_iff hU_meas hV_meas]
    intro y hyV
    have hy_pmf : pExp.map V y ≠ 0 := by
      intro h0
      apply hyV
      rw [PMF.toMeasure_map V pExp hV_m,
        PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), h0]
    obtain ⟨z₀, hz₀_supp, hz₀_eq⟩ :=
      (PMF.mem_support_map_iff V pExp y).mp (((pExp.map V).mem_support_iff y).mpr hy_pmf)
    rcases z₀ with ⟨m₀', s₀', y₀'⟩
    dsimp only [V] at hz₀_eq
    subst hz₀_eq
    have hdec₀ :=
      (expurgatedJointPMF_decoder_eq pS W d C D η μ hG hΔ ((pExp.mem_support_iff _).mp hz₀_supp)).1
    let m₀ : ↥G := ⟨C.decoder y₀', hdec₀ ▸ m₀'.2⟩
    refine ⟨m₀, ?_⟩
    have hset_eq : (fun z ↦ (U z, V z)) ⁻¹' ({(m₀, y₀')} : Set (↥G × (Fin n → Y))) =
        V ⁻¹' ({y₀'} : Set (Fin n → Y)) \
          {z : ↥G × (Fin n → S) × (Fin n → Y) | V z = y₀' ∧ U z ≠ m₀} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_sdiff,
        Set.mem_ofPred_eq]
      tauto
    have hnull_diff :
        P_exp {z : ↥G × (Fin n → S) × (Fin n → Y) | V z = y₀' ∧ U z ≠ m₀} = 0 := by
      rw [pExp.toMeasure_apply (MeasurableSet.of_discrete)]
      refine tsum_eq_zero_iff.mpr fun z ↦ ?_
      by_cases hmem : z ∈ {z : ↥G × (Fin n → S) × (Fin n → Y) | V z = y₀' ∧ U z ≠ m₀}
      · rw [Set.indicator_of_mem hmem]
        rcases z with ⟨m', s', y'⟩
        simp only [U, V] at hmem
        rcases hmem with ⟨rfl, hm_ne⟩
        by_contra hp_ne
        have hdec' := (expurgatedJointPMF_decoder_eq pS W d C D η μ hG hΔ hp_ne).1
        apply hm_ne
        ext
        dsimp only [m₀]
        exact congrArg Fin.val hdec'.symm
      · rw [Set.indicator_of_notMem hmem]
    rw [Measure.map_apply (hU_m.prodMk hV_m) (measurableSet_singleton _),
      Measure.map_apply hV_m (measurableSet_singleton _),
      hset_eq, measure_sdiff_null hnull_diff]
  have hmutual :
      shannonEntropyRVReal U P_exp =
        shannonEntropyRVReal V P_exp - condEntropyRVReal V U P_exp := by
    have h1 := shannonEntropyRVReal_prod_eq_right hU_meas hV_meas (P := P_exp)
    have h2 := shannonEntropyRVReal_prod_eq_left hU_meas hV_meas (P := P_exp)
    linarith
  have hchain :
      shannonEntropyRVReal V P_exp ≤ ∑ i : Fin n, shannonEntropyRVReal (fun z ↦ z.2.2 i) P_exp := by
    have hpi := shannonEntropyRVReal_pi_fin (P := P_exp)
      (U := fun (i : Fin n) (z : ↥G × (Fin n → S) × (Fin n → Y)) ↦ z.2.2 i)
      fun i : Fin n ↦ ((measurable_pi_apply i).comp hV_m).aemeasurable
    rw [show shannonEntropyRVReal V P_exp =
        shannonEntropyRVReal (fun z (i : Fin n) ↦ z.2.2 i) P_exp from rfl, hpi]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact condEntropyRVReal_le_shannonEntropyRVReal
      ((measurable_pi_apply i).comp hV_m).aemeasurable
      (Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp hV_m).aemeasurable
  have havg_mul :
      (∑ i : Fin n, shannonEntropyRVReal (fun z ↦ z.2.2 i) P_exp) ≤
        (n : ℝ) * pmfShannonEntropyReal (tildeYAvgPMF pS W d hn C D η μ hG hΔ) := by
    have havg := shannonEntropyRVReal_tildeY_avg_le pS W d hn C D η μ hG hΔ
    have hmul := mul_le_mul_of_nonneg_left havg hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  linarith

end AppendixCRateBound

end Papers.arxiv_2507_16384

end
