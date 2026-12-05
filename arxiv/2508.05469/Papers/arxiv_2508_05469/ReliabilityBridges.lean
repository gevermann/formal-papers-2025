module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.Agreement
public import PaperLib.Statistics.Classification.ConfusionMetrics
public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2508_05469.TvdAndChannels

/-!
# Inter-Rater Agreement, Cohen's Kappa, Youden's Index, and ROC-AUC Bridges

This module formalizes Appendix F.1 (`\label{appendix:reliability}`, lines 1151–1222) of
Zachary Robertson and Sanmi Koyejo, *Let's Measure Information Step-by-Step: AI-Based Evaluation
Beyond Vibes* (`arXiv:2508.05469v4`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), connecting normalized total-variation mutual information (`tvdMutualInfo`) to
inter-rater agreement (`observedAgreement`, `chanceAgreement`), Cohen's $\kappa$ (`cohenKappa`),
Youden's $J$ statistic (`youdenJ`), and conditional distributional ROC-AUC (`distributionalAuc`).

## Main declarations

* **Multi-category Cohen's $\kappa$ and TVD-MI bounds and equivalences**:
  `one_sub_chanceAgreement_mul_abs_cohenKappa_le_tvdMutualInfo`,
  `half_mul_one_sub_chanceAgreement_mul_abs_cohenKappa_le_tvdMutualInfo`,
  `abs_cohenKappa_le_tvdMutualInfo_div`, `abs_cohenKappa_le_two_mul_tvdMutualInfo_div`,
  `abs_cohenKappa_le_two_mul_tvdMutualInfo_div_iff` (`Lets_Measure.tex:1179`), and
  `cohenKappa_le_two_mul_tvdMutualInfo_div_iff` (`Lets_Measure.tex:1197`).
* **Binary Youden's $J$ and TVD-MI identities**:
  `tvdMutualInfo_bool_prod_eq` (general unbalanced prevalence),
  `tvdMutualInfo_bool_prod_eq_half_abs_youdenJ` (balanced prevalence), and
  `tvdMutualInfo_bool_prod_eq_half_youdenJ` (balanced prevalence with `0 ≤ youdenJ P`).
* **Conditional ROC-AUC and unified balanced bridge**:
  `youdenJ_eq_two_mul_auc_sub_half` and `tvdMutualInfo_youdenJ_auc_kappa_bridge`.
* **Concrete non-vacuity, sign-gap, and refutation witnesses**:
  `reliability_bridge_nonvacuity_witness` (evaluated on `balancedSymmChannel`),
  `balanced_youdenJ_neg_counterexample` (inverted balanced channel witnessing `youdenJ P < 0`
  at `Lets_Measure.tex:1210`), `balanced_youdenJ_unsigned_refuted` (universal refutation of the
  unsigned balanced claim at `Lets_Measure.tex:1210`), and `balanced_neg_kappa_agreement_gap`
  (witnessing why `(p_o - p_e) / 2 = |κ|(1 - p_e) / 2` at `Lets_Measure.tex:1190-1191` fails
  when `κ < 0` while the boxed inequality holds).

## Source correspondence

Formalizes `Lets_Measure.tex` (`arXiv:2508.05469v4`),
Appendix F.1 (`\label{appendix:reliability}`, lines 1151–1222):
- Multi-category lower/upper inequalities and boxed equivalences (`1179`, `1197`) relating
  $|\kappa|$, $\kappa$, $1 - p_e$, and $\mathrm{TVD}(P_{X,Y}, P_X P_Y) = I_{\mathrm{TVD}}(P)$, plus
  the sign-gap witness for lines `1190-1191`.
- Unification with binary informativeness (Youden's $J$) and conditional ROC-AUC:
  $I_{\mathrm{TVD}}(P) = 2 \Pr(X = 1)\Pr(X = 0) |J|$, specializing to $|J| / 2$ under balanced
  prevalence (and refuting the unsigned balanced identity at line `1210`), together with
  $J = 2(\mathrm{AUC} - 1/2)$ and $\kappa = J$.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_05469

/-! ### Multi-category Cohen's kappa and TVD-MI inequalities -/

section CohenKappaTvdBridges

/-- **Kappa lower bound on TVD-MI (sharp factor-1 form)**: on countable discrete spaces,
`(1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal`. -/
theorem one_sub_chanceAgreement_mul_abs_cohenKappa_le_tvdMutualInfo {ι : Type*}
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure (ι × ι)) [IsProbabilityMeasure P] :
    (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist P

/-- **Kappa lower bound on TVD-MI (half-scaled form)**: on countable discrete spaces,
`(1 / 2) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal`. -/
theorem half_mul_one_sub_chanceAgreement_mul_abs_cohenKappa_le_tvdMutualInfo {ι : Type*}
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure (ι × ι)) [IsProbabilityMeasure P] :
    (1 / 2 : ℝ) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact half_mul_one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist P

/-- **Normalized kappa upper bound via TVD-MI (factor-1 form)**: when `chanceAgreement P < 1`
on a countable discrete space,
`|cohenKappa P| ≤ (tvdMutualInfo P).toReal / (1 - chanceAgreement P)`. -/
theorem abs_cohenKappa_le_tvdMutualInfo_div {ι : Type*}
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure (ι × ι)) [IsProbabilityMeasure P] (h : chanceAgreement P < 1) :
    |cohenKappa P| ≤ (tvdMutualInfo P).toReal / (1 - chanceAgreement P) := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact abs_cohenKappa_le_probTvDist_div P h

/-- **Normalized kappa upper bound via TVD-MI (factor-2 form)**: when `chanceAgreement P < 1`
on a countable discrete space,
`|cohenKappa P| ≤ 2 * (tvdMutualInfo P).toReal / (1 - chanceAgreement P)`. -/
theorem abs_cohenKappa_le_two_mul_tvdMutualInfo_div {ι : Type*}
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure (ι × ι)) [IsProbabilityMeasure P] (h : chanceAgreement P < 1) :
    |cohenKappa P| ≤ 2 * (tvdMutualInfo P).toReal / (1 - chanceAgreement P) := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact abs_cohenKappa_le_two_mul_probTvDist_div P h

/-- **Boxed equivalence for normalized $|\kappa|$ bound** (`Lets_Measure.tex:1179`): whenever
`chanceAgreement P < 1`,
`|cohenKappa P| ≤ 2 * (tvdMutualInfo P).toReal / (1 - chanceAgreement P)` holds if and only if
`(1 / 2) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal`. -/
theorem abs_cohenKappa_le_two_mul_tvdMutualInfo_div_iff {ι : Type*} [MeasurableSpace ι]
    (P : Measure (ι × ι)) (h : chanceAgreement P < 1) :
    |cohenKappa P| ≤ 2 * (tvdMutualInfo P).toReal / (1 - chanceAgreement P) ↔
      (1 / 2 : ℝ) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal := by
  rw [le_div_iff₀ (sub_pos.mpr h), mul_comm |cohenKappa P| (1 - chanceAgreement P), mul_assoc]
  constructor <;> intro hle <;> linarith

/-- **Boxed equivalence for signed $\kappa$ bound** (`Lets_Measure.tex:1197`): whenever
`chanceAgreement P < 1`,
`cohenKappa P ≤ 2 * (tvdMutualInfo P).toReal / (1 - chanceAgreement P)` holds if and only if
`(1 / 2) * (1 - chanceAgreement P) * cohenKappa P ≤ (tvdMutualInfo P).toReal`. -/
theorem cohenKappa_le_two_mul_tvdMutualInfo_div_iff {ι : Type*} [MeasurableSpace ι]
    (P : Measure (ι × ι)) (h : chanceAgreement P < 1) :
    cohenKappa P ≤ 2 * (tvdMutualInfo P).toReal / (1 - chanceAgreement P) ↔
      (1 / 2 : ℝ) * (1 - chanceAgreement P) * cohenKappa P ≤ (tvdMutualInfo P).toReal := by
  rw [le_div_iff₀ (sub_pos.mpr h), mul_comm (cohenKappa P) (1 - chanceAgreement P), mul_assoc]
  constructor <;> intro hle <;> linarith

end CohenKappaTvdBridges

/-! ### Binary Youden's J, conditional ROC-AUC, and unified reliability bridge -/

section BinaryYoudenAucBridges

/-- **General unbalanced binary TVD-MI and Youden's $J$ identity**: for any probability measure
`P` on `Bool × Bool` with nonzero ground-truth marginals `P.fst.real {true} ≠ 0` and
`P.fst.real {false} ≠ 0`,
`(tvdMutualInfo P).toReal = 2 * P.fst.real {true} * P.fst.real {false} * |youdenJ P|`. -/
theorem tvdMutualInfo_bool_prod_eq (P : Measure (Bool × Bool)) [IsProbabilityMeasure P]
    (htrue : P.fst.real {true} ≠ 0) (hfalse : P.fst.real {false} ≠ 0) :
    (tvdMutualInfo P).toReal =
      2 * P.fst.real {true} * P.fst.real {false} * |youdenJ P| := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact probTvDist_bool_prod_eq P htrue hfalse

/-- **Balanced binary TVD-MI and Youden's $J$ identity**: when `P` is a probability measure on
`Bool × Bool` with balanced ground-truth prevalence `P.fst.real {true} = 1 / 2`,
`(tvdMutualInfo P).toReal = |youdenJ P| / 2`. -/
theorem tvdMutualInfo_bool_prod_eq_half_abs_youdenJ (P : Measure (Bool × Bool))
    [IsProbabilityMeasure P] (hbal : P.fst.real {true} = 1 / 2) :
    (tvdMutualInfo P).toReal = |youdenJ P| / 2 := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact probTvDist_bool_prod_eq_half_abs_youdenJ P hbal

/-- **Nonnegative balanced binary TVD-MI and Youden's $J$ identity**: when `P.fst.real {true} =
1 / 2` and `0 ≤ youdenJ P`, `(tvdMutualInfo P).toReal = youdenJ P / 2`. -/
theorem tvdMutualInfo_bool_prod_eq_half_youdenJ (P : Measure (Bool × Bool))
    [IsProbabilityMeasure P] (hbal : P.fst.real {true} = 1 / 2) (hy : 0 ≤ youdenJ P) :
    (tvdMutualInfo P).toReal = youdenJ P / 2 := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact probTvDist_bool_prod_eq_half_youdenJ P hbal hy

/-- **Youden's $J$ and conditional distributional ROC-AUC bridge**: for any finite measure `P` on
`Bool × Bool` with positive ground-truth class masses `P.fst {true} ≠ 0` and `P.fst {false} ≠ 0`,
`youdenJ P = 2 * (distributionalAuc P₁ P₀ - 1 / 2)` for the conditional prediction-indicator
laws `P₁` and `P₀`. -/
theorem youdenJ_eq_two_mul_auc_sub_half (P : Measure (Bool × Bool))
    [IsFiniteMeasure P] (htrue : P.fst {true} ≠ 0) (hfalse : P.fst {false} ≠ 0) :
    youdenJ P =
      2 * (distributionalAuc
        ((P[|{p : Bool × Bool | p.1 = true}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0))
        ((P[|{p : Bool × Bool | p.1 = false}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0)) -
        1 / 2) :=
  youdenJ_eq_two_mul_distributionalAuc_boolCond_sub_half P htrue hfalse

/-- **Unified balanced binary bridge (`tvdMutualInfo`, `youdenJ`, `distributionalAuc`,
`cohenKappa`)**: for any probability measure `P` on `Bool × Bool` with balanced ground-truth
prevalence `P.fst.real {true} = 1 / 2`, chance agreement is `1 / 2`, Cohen's $\kappa$ equals
Youden's $J$, `(tvdMutualInfo P).toReal = |youdenJ P| / 2`, and `youdenJ P` equals
`2 * (AUC - 1 / 2)` for the conditional-score ROC-AUC. -/
theorem tvdMutualInfo_youdenJ_auc_kappa_bridge (P : Measure (Bool × Bool))
    [IsProbabilityMeasure P] (hbal : P.fst.real {true} = 1 / 2) :
    chanceAgreement P = 1 / 2 ∧
      cohenKappa P = youdenJ P ∧
      (tvdMutualInfo P).toReal = |youdenJ P| / 2 ∧
      youdenJ P = 2 * (distributionalAuc
        ((P[|{p : Bool × Bool | p.1 = true}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0))
        ((P[|{p : Bool × Bool | p.1 = false}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0)) -
        1 / 2) := by
  have hfst_sum : P.fst.real {true} + P.fst.real {false} = 1 := by
    rw [← measureReal_union (by simp) (measurableSet_singleton false),
      show ({true} : Set Bool) ∪ {false} = Set.univ by ext x; cases x <;> simp, probReal_univ]
  have hfalse : P.fst.real {false} = 1 / 2 := by linarith
  have hsnd_sum : P.snd.real {true} + P.snd.real {false} = 1 := by
    rw [← measureReal_union (by simp) (measurableSet_singleton false),
      show ({true} : Set Bool) ∪ {false} = Set.univ by ext x; cases x <;> simp, probReal_univ]
  have hch : chanceAgreement P = 1 / 2 := by
    rw [chanceAgreement_eq_sum, Fintype.sum_bool, hbal, hfalse]
    linarith
  have hkap : cohenKappa P = youdenJ P := by
    rw [cohenKappa_def, observedAgreement_eq_sum, Fintype.sum_bool, hch, youdenJ_def,
      binaryTpr_def, binaryTnr_def, hbal, hfalse]
    ring
  have htv : (tvdMutualInfo P).toReal = |youdenJ P| / 2 :=
    tvdMutualInfo_bool_prod_eq_half_abs_youdenJ P hbal
  have htrue_ne : P.fst {true} ≠ 0 := fun h0 ↦ by
    have h : P.fst.real {true} = 0 := by simp [measureReal_def, h0]
    linarith
  have hfalse_ne : P.fst {false} ≠ 0 := fun h0 ↦ by
    have h : P.fst.real {false} = 0 := by simp [measureReal_def, h0]
    linarith
  have hauc := youdenJ_eq_two_mul_auc_sub_half P htrue_ne hfalse_ne
  exact ⟨hch, hkap, htv, hauc⟩

end BinaryYoudenAucBridges

/-! ### Concrete non-vacuity witness -/

section NonvacuityWitness

/-- **Concrete non-vacuity witness for the reliability bridges**: on `balancedSymmChannel`
(`3 / 8` diagonal, `1 / 8` off-diagonal), `P` is a balanced binary probability measure with
`chanceAgreement P = 1 / 2`, `cohenKappa P = 1 / 2`, `youdenJ P = 1 / 2`,
`(tvdMutualInfo P).toReal = 1 / 4`, and conditional distributional ROC-AUC `3 / 4`. -/
theorem reliability_bridge_nonvacuity_witness :
    let P : Measure (Bool × Bool) := balancedSymmChannel
    IsProbabilityMeasure P ∧
      P.fst.real {true} = 1 / 2 ∧
      chanceAgreement P = 1 / 2 ∧
      cohenKappa P = 1 / 2 ∧
      youdenJ P = 1 / 2 ∧
      (tvdMutualInfo P).toReal = 1 / 4 ∧
      distributionalAuc
        ((P[|{p : Bool × Bool | p.1 = true}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0))
        ((P[|{p : Bool × Bool | p.1 = false}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0)) =
        3 / 4 := by
  let P : Measure (Bool × Bool) := balancedSymmChannel
  have hprob : IsProbabilityMeasure P := inferInstance
  have hbal : P.fst.real {true} = 1 / 2 := balancedSymmChannel_fst_real true
  have hfalse : P.fst.real {false} = 1 / 2 := balancedSymmChannel_fst_real false
  have htpr : binaryTpr P = 3 / 4 := by
    rw [binaryTpr_def, balancedSymmChannel_real_singleton, hbal]
    norm_num
  have htnr : binaryTnr P = 3 / 4 := by
    rw [binaryTnr_def, balancedSymmChannel_real_singleton, hfalse]
    norm_num
  have hyou : youdenJ P = 1 / 2 := by
    rw [youdenJ_def, htpr, htnr]
    norm_num
  obtain ⟨hch, hkap_eq, htv_eq, hauc_eq⟩ := tvdMutualInfo_youdenJ_auc_kappa_bridge P hbal
  have hkap : cohenKappa P = 1 / 2 := hkap_eq.trans hyou
  have htv : (tvdMutualInfo P).toReal = 1 / 4 := by
    rw [htv_eq, hyou]
    norm_num
  have hauc :
      distributionalAuc
        ((P[|{p : Bool × Bool | p.1 = true}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0))
        ((P[|{p : Bool × Bool | p.1 = false}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0)) =
        3 / 4 := by
    linarith
  exact ⟨hprob, hbal, hch, hkap, hyou, htv, hauc⟩

/-- **Counterexample to the unsigned balanced binary identity** (`Lets_Measure.tex:1210`):
for the full-support inverted balanced channel `P` assigning mass `1 / 8` to diagonal pairs and
`3 / 8` to off-diagonal pairs, `P.fst.real {true} = 1 / 2`, `youdenJ P = -1 / 2 < 0`,
`(tvdMutualInfo P).toReal = 1 / 4`, and `(tvdMutualInfo P).toReal ≠ youdenJ P / 2`, whereas
`(tvdMutualInfo P).toReal = |youdenJ P| / 2`. -/
theorem balanced_youdenJ_neg_counterexample :
    let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then (1 / 8 : ℝ) else (3 / 8 : ℝ)
    let P : Measure (Bool × Bool) := finWeightMeasure w
    IsProbabilityMeasure P ∧
      P.fst.real {true} = 1 / 2 ∧
      youdenJ P = -1 / 2 ∧
      (tvdMutualInfo P).toReal = 1 / 4 ∧
      (tvdMutualInfo P).toReal ≠ youdenJ P / 2 ∧
      (tvdMutualInfo P).toReal = |youdenJ P| / 2 := by
  let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then (1 / 8 : ℝ) else (3 / 8 : ℝ)
  have hw : ∀ p : Bool × Bool, 0 ≤ w p := fun p ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsum : ∑ p : Bool × Bool, w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w]
    norm_num
  let P : Measure (Bool × Bool) := finWeightMeasure w
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_finWeightMeasure hw hsum
  have hsing (a b : Bool) : P.real {(a, b)} = w (a, b) :=
    finWeightMeasure_real_singleton hw (a, b)
  have hfst (a : Bool) : P.fst.real {a} = 1 / 2 := by
    have hpre : Prod.fst ⁻¹' {a} = ({(a, true)} : Set (Bool × Bool)) ∪ {(a, false)} := by
      ext ⟨x, y⟩; cases y <;> simp
    rw [measureReal_def, Measure.fst_apply (measurableSet_singleton a), hpre,
      measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change P.real {(a, true)} + P.real {(a, false)} = 1 / 2
    rw [hsing, hsing]
    cases a <;> norm_num [w]
  have hbal : P.fst.real {true} = 1 / 2 := hfst true
  have hfalse : P.fst.real {false} = 1 / 2 := hfst false
  have htpr : binaryTpr P = 1 / 4 := by
    rw [binaryTpr_def, hsing, hbal]
    norm_num [w]
  have htnr : binaryTnr P = 1 / 4 := by
    rw [binaryTnr_def, hsing, hfalse]
    norm_num [w]
  have hyou : youdenJ P = -1 / 2 := by
    rw [youdenJ_def, htpr, htnr]
    norm_num
  have htv_abs : (tvdMutualInfo P).toReal = |youdenJ P| / 2 :=
    tvdMutualInfo_bool_prod_eq_half_abs_youdenJ P hbal
  have htv : (tvdMutualInfo P).toReal = 1 / 4 := by
    rw [htv_abs, hyou]
    norm_num
  have hne : (tvdMutualInfo P).toReal ≠ youdenJ P / 2 := by
    rw [htv, hyou]
    norm_num
  exact ⟨hP, hbal, hyou, htv, hne, htv_abs⟩

/-- **Universal refutation of the unsigned balanced binary claim** (`Lets_Measure.tex:1210`):
even under full support and balanced ground-truth prevalence, `(tvdMutualInfo P).toReal` does not
universally equal `youdenJ P / 2`. -/
theorem balanced_youdenJ_unsigned_refuted :
    ¬ (∀ (P : Measure (Bool × Bool)) [IsProbabilityMeasure P],
        (∀ a b : Bool, 0 < P.real {(a, b)}) →
        P.fst.real {true} = 1 / 2 →
        (tvdMutualInfo P).toReal = youdenJ P / 2) := by
  intro h
  let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then (1 / 8 : ℝ) else (3 / 8 : ℝ)
  let P : Measure (Bool × Bool) := finWeightMeasure w
  obtain ⟨hP, hbal, _, _, hne, _⟩ := balanced_youdenJ_neg_counterexample
  have hw : ∀ p : Bool × Bool, 0 ≤ w p := fun p ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hpos : ∀ a b : Bool, 0 < P.real {(a, b)} := by
    intro a b
    rw [finWeightMeasure_real_singleton hw (a, b)]
    dsimp only [w]
    split_ifs <;> norm_num
  exact hne (@h P hP hpos hbal)

/-- **Counterexample witness to the signed agreement equality when $\kappa < 0$**
(`Lets_Measure.tex:1190-1191`): on the full-support inverted balanced channel `P`,
`cohenKappa P = -1 / 2 < 0` so `(1 / 2) * (observedAgreement P - chanceAgreement P) = -1 / 8 ≠
1 / 8 = (1 / 2) * |cohenKappa P| * (1 - chanceAgreement P)`, while the boxed inequality
`(1 / 2) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal` still holds. -/
theorem balanced_neg_kappa_agreement_gap :
    let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then (1 / 8 : ℝ) else (3 / 8 : ℝ)
    let P : Measure (Bool × Bool) := finWeightMeasure w
    IsProbabilityMeasure P ∧
      observedAgreement P = 1 / 4 ∧
      chanceAgreement P = 1 / 2 ∧
      cohenKappa P = -1 / 2 ∧
      (1 / 2 : ℝ) * (observedAgreement P - chanceAgreement P) = -1 / 8 ∧
      (1 / 2 : ℝ) * |cohenKappa P| * (1 - chanceAgreement P) = 1 / 8 ∧
      (1 / 2 : ℝ) * (observedAgreement P - chanceAgreement P) ≠
        (1 / 2 : ℝ) * |cohenKappa P| * (1 - chanceAgreement P) ∧
      (1 / 2 : ℝ) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal := by
  let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then (1 / 8 : ℝ) else (3 / 8 : ℝ)
  let P : Measure (Bool × Bool) := finWeightMeasure w
  obtain ⟨hP, hbal, hyou, _, _, _⟩ := balanced_youdenJ_neg_counterexample
  have hw : ∀ p : Bool × Bool, 0 ≤ w p := fun p ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsing (a b : Bool) : P.real {(a, b)} = w (a, b) :=
    finWeightMeasure_real_singleton hw (a, b)
  have : IsProbabilityMeasure P := hP
  have hobs : observedAgreement P = 1 / 4 := by
    rw [observedAgreement_eq_sum, Fintype.sum_bool, hsing, hsing]
    norm_num [w]
  obtain ⟨hch, hkap_eq, _, _⟩ := tvdMutualInfo_youdenJ_auc_kappa_bridge P hbal
  have hkap : cohenKappa P = -1 / 2 := hkap_eq.trans hyou
  have hlhs : (1 / 2 : ℝ) * (observedAgreement P - chanceAgreement P) = -1 / 8 := by
    rw [hobs, hch]
    norm_num
  have hrhs : (1 / 2 : ℝ) * |cohenKappa P| * (1 - chanceAgreement P) = 1 / 8 := by
    rw [hkap, hch]
    norm_num
  have hne :
      (1 / 2 : ℝ) * (observedAgreement P - chanceAgreement P) ≠
        (1 / 2 : ℝ) * |cohenKappa P| * (1 - chanceAgreement P) := by
    rw [hlhs, hrhs]
    norm_num
  have hbox : (1 / 2 : ℝ) * (1 - chanceAgreement P) * |cohenKappa P| ≤ (tvdMutualInfo P).toReal :=
    half_mul_one_sub_chanceAgreement_mul_abs_cohenKappa_le_tvdMutualInfo P
  exact ⟨hP, hobs, hch, hkap, hlhs, hrhs, hne, hbox⟩

end NonvacuityWitness

end Papers.arxiv_2508_05469
