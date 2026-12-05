module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.HerbrandBS
public import Papers.arxiv_2512_05772.NonRE
public import Papers.arxiv_2512_05772.SatDecidability
public import Papers.arxiv_2512_05772.ValidDecidability
import Mathlib.Analysis.Real.Cardinality

/-!
# Joint Non-Vacuity Witnesses and Concrete Instantiations

This module provides unconditional, non-degenerate intended-domain witnesses for the headline
theorems of the paper across all five regimes of Gödel truth-value sets (finite, uncountable with
isolated `0`, uncountable with uncountable neighborhoods of `0`, countable infinite, and
uncountable with non-isolated `0` having a countable neighborhood), together with the r.e.
sub-theory consequence of BS validity decidability (Remark, `main.tex:1052-1056`).

## Main results

- `rePred_bs_valid`: for every Gödel set `V`, BS validity is recursively enumerable (Remark,
  `main.tex:1052-1056`), yielding an r.e. decidable BS sub-theory even for non-r.e. logics such as
  `G_↑` and `G_↓`.
- `rePred_valid_VFin_three`, `rePred_valid_VStd`, `rePred_valid_VUncIso0`,
  `not_rePred_valid_VUp`, `not_rePred_valid_VDown`, `not_rePred_valid_VUncNonIsoCountNbhd`:
  concrete non-degenerate witnesses inhabiting every positive and negative branch of the
  Baaz–Preining–Zach characterization theorem `rePred_valid_iff`.
- `witness_gluing_VFin_three`, `witness_bs_valid_sentence`, `witness_bs_sat₁_sentence`,
  `witness_skolemValid_bs`, `witness_monadic_sat₁_VUp`: non-degenerate joint-hypothesis witnesses
  for the Gluing Lemma, Skolemization Lemma, and BS / monadic decidability theorems.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language Topology

/-! ### Remark (`main.tex:1052-1056`): r.e. BS sub-theory of every Gödel logic -/

/-- **Remark** (`main.tex:1052-1056`):
For every Gödel logic `G_V` (including non-r.e. logics such as `G_↑` and `G_↓`), the Bernays–
Schönfinkel validity fragment is decidable and hence recursively enumerable. -/
theorem rePred_bs_valid (V : GoedelSet) :
    REPred (fun φ : GSentence stdLang ↦ φ.IsBSValid ∧ Valid V φ) :=
  (computablePred_bs_valid V).to_re

/-! ### Non-degenerate witnesses for all five regimes of `rePred_valid_iff` -/

/-- Uncountable Gödel set `{0} ∪ [1/2, 1]` with `0` isolated (witnessing condition 2 of
`rePred_valid_iff`). -/
noncomputable def VUncIso0 : GoedelSet where
  carrier := ({0} : Set ℝ) ∪ Set.Icc (1 / 2 : ℝ) 1
  isClosed := isClosed_singleton.union isClosed_Icc
  subset_Icc := fun x hx ↦ by
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · constructor <;> linarith
  zero_mem := Or.inl rfl
  one_mem := Or.inr ⟨by norm_num, le_rfl⟩

theorem VUncIso0_uncountable : ¬VUncIso0.carrier.Countable := fun hc ↦ by
  have hle : Cardinal.mk (Set.Icc (1 / 2 : ℝ) 1) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (hc.mono Set.subset_union_right)
  rw [Cardinal.mk_Icc_real (by norm_num : (1 / 2 : ℝ) < 1)] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

theorem isIsolatedIn_zero_VUncIso0 : IsIsolatedIn VUncIso0 0 :=
  (isIsolatedIn_zero_iff VUncIso0).mpr ⟨1 / 2, by norm_num, fun x hx hpos ↦ by
    rcases hx with rfl | ⟨h1, _⟩
    · exact (lt_irrefl _ hpos).elim
    · exact h1⟩

/-- Uncountable Gödel set `V_↓ ∪ [1/2, 1]` where `0` is non-isolated yet admits a countable
neighborhood `(-1/4, 1/4)` in `V` (witnessing the second non-r.e. regime of `rePred_valid_iff`). -/
noncomputable def VUncNonIsoCountNbhd : GoedelSet where
  carrier := VDown.carrier ∪ Set.Icc (1 / 2 : ℝ) 1
  isClosed := VDown.isClosed.union isClosed_Icc
  subset_Icc := fun x hx ↦ by
    rcases hx with hx | ⟨h1, h2⟩
    · exact VDown.subset_Icc hx
    · constructor <;> linarith
  zero_mem := Or.inl VDown.zero_mem
  one_mem := Or.inr ⟨by norm_num, le_rfl⟩

theorem VUncNonIsoCountNbhd_not_isolated_zero : ¬IsIsolatedIn VUncNonIsoCountNbhd 0 := by
  rw [isIsolatedIn_zero_iff]
  push Not
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((n : ℝ) + 1), Or.inl (mem_VDown_iff.mpr (Or.inr ⟨n, rfl⟩)), by positivity, hn⟩

theorem VUncNonIsoCountNbhd_countable_nbhd_zero :
    ∃ U ∈ 𝓝 (0 : ℝ), (U ∩ VUncNonIsoCountNbhd.carrier).Countable := by
  refine ⟨Metric.ball (0 : ℝ) (1 / 4), Metric.ball_mem_nhds 0 (by norm_num), ?_⟩
  refine VDown_countable.mono fun x hx ↦ ?_
  rcases hx.2 with hvd | ⟨h1, _⟩
  · exact hvd
  · have hlt : |x| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hx.1
    have hnonneg : 0 ≤ x := by linarith
    rw [abs_of_nonneg hnonneg] at hlt
    linarith

/-- Positive witness for case 1 (finite `V`) of `rePred_valid_iff`: `G_3` validity is r.e. -/
theorem rePred_valid_VFin_three : REPred (Valid (L := stdLang) (VFin 3 (by omega))) :=
  (rePred_valid_iff _).mpr (Or.inl (VFin_finite 3 (by omega)))

/-- Positive witness for case 2 (uncountable `V`, `0` isolated) of `rePred_valid_iff`. -/
theorem rePred_valid_VUncIso0 : REPred (Valid (L := stdLang) VUncIso0) :=
  (rePred_valid_iff _).mpr (Or.inr (Or.inl ⟨VUncIso0_uncountable, isIsolatedIn_zero_VUncIso0⟩))

/-- Positive witness for case 3 (`V = [0, 1]`, every neighborhood of `0` uncountable) of
`rePred_valid_iff`. -/
theorem rePred_valid_VStd : REPred (Valid (L := stdLang) VStd) := by
  refine (rePred_valid_iff VStd).mpr (Or.inr (Or.inr ⟨VStd_uncountable, fun U hU hcount ↦ ?_⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hsub : Set.Icc (0 : ℝ) δ ⊆ U ∩ VStd.carrier := fun x hx ↦ by
    refine ⟨hball ?_, mem_VStd_iff.mpr ⟨hx.1, le_trans hx.2 (min_le_right _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (le_trans hx.2 (min_le_left _ _)) (by linarith)
  have hle : Cardinal.mk (Set.Icc (0 : ℝ) δ) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (hcount.mono hsub)
  rw [Cardinal.mk_Icc_real hδ_pos] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- Negative witness (countable infinite `V_↑`) of `rePred_valid_iff`, paired with decidable
(hence r.e.) BS validity fragment (`rePred_bs_valid VUp`). -/
theorem not_rePred_valid_VUp : ¬REPred (Valid (L := stdLang) VUp) :=
  not_rePred_valid_of_countable_infinite VUp_countable VUp_infinite

/-- Negative witness (countable infinite `V_↓`) of `rePred_valid_iff`. -/
theorem not_rePred_valid_VDown : ¬REPred (Valid (L := stdLang) VDown) :=
  not_rePred_valid_of_countable_infinite VDown_countable VDown_infinite

/-- Negative witness (uncountable `V` with non-isolated `0` and countable neighborhood of `0`)
of `rePred_valid_iff`. -/
theorem not_rePred_valid_VUncNonIsoCountNbhd :
    ¬REPred (Valid (L := stdLang) VUncNonIsoCountNbhd) :=
  not_rePred_valid_of_countable_nhds_zero VUncNonIsoCountNbhd_not_isolated_zero
    VUncNonIsoCountNbhd_countable_nbhd_zero

/-! ### Non-degenerate joint-hypothesis witnesses for BS, Skolemization, Gluing, and Monadic -/

/-- Non-trivial `∀∃` Bernays–Schönfinkel sentence
`∀ x, ∃ y, (P(x) ⊃ Q(y)) ∨ (Q(y) ⊃ P(x))` over `stdLang` (two distinct unary predicates `0`, `1`),
valid in every Gödel logic by prelinearity. -/
def witnessBSValidSentence : GSentence stdLang :=
  .all (.ex (.or (.imp (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)])
      (.rel (1 : stdLang.Relations 1) ![Term.var (.inr 1)]))
    (.imp (.rel (1 : stdLang.Relations 1) ![Term.var (.inr 1)])
      (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)]))))

/-- Non-trivial `∃∀` Bernays–Schönfinkel 1-satisfiability sentence
`∃ x, ∀ y, P(x) ⊃ P(y)` over `stdLang`, 1-satisfiable in every Gödel logic. -/
def witnessBSSatSentence : GSentence stdLang :=
  .ex (.all (.imp (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)])
    (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 1)])))

theorem witness_bs_valid_sentence (V : GoedelSet) :
    witnessBSValidSentence.IsBSValid ∧ Valid V witnessBSValidSentence := by
  refine ⟨?_, ?_⟩
  · rw [GFormula.isBSValid_iff]
    refine ⟨.all (.of_ex (.ex (.of_isQF ?_))), ?_⟩
    · simp [GFormula.isQF_or_iff, GFormula.isQF_imp_iff]
    · simp [witnessBSValidSentence, GFormula.isFuncFree_or_iff, GFormula.isFuncFree_imp_iff,
        GFormula.isFuncFree_rel_iff]
  · rw [valid_iff]
    intro M _ I
    rw [GInterp.evalSentence_eq, witnessBSValidSentence, GInterp.eval_all_eq_one_iff]
    intro x
    apply le_antisymm (I.eval_le_one _ _ _)
    rw [GInterp.eval_ex]
    have hge := le_csSup (V.bddAbove_range (f := fun y : M ↦ I.eval Empty.elim
      (Fin.snoc (Fin.snoc Fin.elim0 x) y)
      (.or (.imp (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)])
          (.rel (1 : stdLang.Relations 1) ![Term.var (.inr 1)]))
        (.imp (.rel (1 : stdLang.Relations 1) ![Term.var (.inr 1)])
          (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)]))))
      fun y ↦ I.eval_mem _ _ _) ⟨x, rfl⟩
    refine le_trans ?_ hge
    dsimp only
    simp only [GInterp.eval_or, GInterp.eval_imp, GInterp.eval_rel]
    rcases le_total
      (I.relMap (0 : stdLang.Relations 1) fun i ↦
        I.realizeTerm (Sum.elim Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 x) x))
          (![Term.var (Sum.inr 0)] i))
      (I.relMap (1 : stdLang.Relations 1) fun i ↦
        I.realizeTerm (Sum.elim Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 x) x))
          (![Term.var (Sum.inr 1)] i)) with hle | hle
    · rw [goedelImp_of_le hle]; exact le_max_left _ _
    · rw [goedelImp_of_le hle]; exact le_max_right _ _

theorem witness_bs_sat₁_sentence (V : GoedelSet) :
    witnessBSSatSentence.IsBSSat ∧ Sat₁ V witnessBSSatSentence := by
  refine ⟨?_, ?_⟩
  · rw [GFormula.isBSSat_iff]
    refine ⟨.ex (.of_all (.all (.of_isQF ?_))), ?_⟩
    · simp [GFormula.isQF_imp_iff]
    · simp [witnessBSSatSentence, GFormula.isFuncFree_imp_iff, GFormula.isFuncFree_rel_iff]
  · rw [sat₁_iff]
    let I : GInterp stdLang V (Fin 2) :=
      { funMap := fun _ _ ↦ 0
        relMap := fun {n} R xs ↦
          if h : n = 1 ∧ R = 0 then if xs ⟨0, by rw [h.1]; omega⟩ = 0 then 0 else 1 else 1
        relMap_mem := fun _ _ ↦ by split_ifs <;> first | exact V.zero_mem | exact V.one_mem }
    refine ⟨Fin 2, inferInstance, I, ?_⟩
    rw [GInterp.evalSentence_eq, witnessBSSatSentence, GInterp.eval_ex]
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩; exact I.eval_le_one _ _ _
    · have hge := le_csSup (V.bddAbove_range (f := fun x : Fin 2 ↦
        I.eval Empty.elim (Fin.snoc Fin.elim0 x)
          (.all (.imp (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)])
            (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 1)]))))
        fun x ↦ I.eval_mem _ _ _) ⟨0, rfl⟩
      refine le_trans ?_ hge
      dsimp only
      rw [(GInterp.eval_all_eq_one_iff _ _ _ _).mpr fun y ↦ ?_]
      simp only [GInterp.eval_imp, GInterp.eval_rel]
      have h0 : I.relMap (0 : stdLang.Relations 1) (fun i ↦
          I.realizeTerm (Sum.elim Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 (0 : Fin 2)) y))
            (![Term.var (Sum.inr 0)] i)) = 0 := by
        simp only [I, and_self, ↓reduceDIte]
        have hsnoc : Fin.snoc (α := fun _ ↦ Fin 2)
            (Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0) y 0 = 0 := by
          change Fin.snoc (α := fun _ ↦ Fin 2)
            (Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0) y (Fin.castSucc 0) = 0
          rw [Fin.snoc_castSucc]; exact Fin.snoc_last (α := fun _ ↦ Fin 2) 0 Fin.elim0
        simp [GInterp.realizeTerm_var, hsnoc]
      rw [h0, goedelImp_zero_left (V.nonneg (I.relMap_mem _ _))]

/-- Joint witness for Validity Skolemization (`valid_prenex_iff_skolemValid`) on a non-trivial
`∀∃` formula over `VStd`. -/
theorem witness_skolemValid_bs :
    Valid VStd (skolemValid witnessBSValidSentence) :=
  (valid_prenex_iff_skolemValid VStd (witness_bs_valid_sentence VStd).1.isPrenex).mp
    (witness_bs_valid_sentence VStd).2

/-- Joint witness for the Gluing Lemma (`GInterp.eval_glue_of_isIsolatedAbove`) on the 3-valued
Gödel set `VFin 3` with cut `ω = 0` and a non-trivial 2-element interpretation where `P(0) = 1`
and `P(1) = 1/2`: gluing `0` lifts `I(∀ x, P(x)) = 1/2` to `(I.glue 0)(∀ x, P(x)) = 1`. -/
theorem witness_gluing_VFin_three :
    let V := VFin 3 (by omega)
    let I : GInterp stdLang V (Fin 2) :=
      { funMap := fun _ _ ↦ 0
        relMap := fun {n} R xs ↦
          if h : n = 1 ∧ R = 0 then if xs ⟨0, by rw [h.1]; omega⟩ = 0 then 1 else 1 / 2 else 0
        relMap_mem := fun _ _ ↦ by
          split_ifs
          · exact V.one_mem
          · exact (mem_VFin_iff (hm := by omega)).mpr (Or.inr ⟨1, by omega, by norm_num⟩)
          · exact V.zero_mem }
    let φ : GSentence stdLang := .all (.rel (0 : stdLang.Relations 1) ![Term.var (.inr 0)])
    I.evalSentence φ = 1 / 2 ∧ (I.glue 0).evalSentence φ = 1 := by
  intro V I φ
  have hI : I.evalSentence φ = 1 / 2 := by
    rw [GInterp.evalSentence_eq]
    simp only [φ, GInterp.eval_all, GInterp.eval_rel]
    have h0 : I.relMap (0 : stdLang.Relations 1) (fun i ↦
        I.realizeTerm (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (0 : Fin 2)))
          (![Term.var (Sum.inr 0)] i)) = 1 := by
      simp only [I, and_self, ↓reduceDIte]
      have hsnoc : Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0 0 = 0 :=
        Fin.snoc_last (α := fun _ ↦ Fin 2) 0 Fin.elim0
      simp [GInterp.realizeTerm_var, hsnoc]
    have h1 : I.relMap (0 : stdLang.Relations 1) (fun i ↦
        I.realizeTerm (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (1 : Fin 2)))
          (![Term.var (Sum.inr 0)] i)) = 1 / 2 := by
      simp only [I, and_self, ↓reduceDIte]
      have hsnoc : Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 1 0 = 1 :=
        Fin.snoc_last (α := fun _ ↦ Fin 2) 1 Fin.elim0
      simp [GInterp.realizeTerm_var, hsnoc]
    apply le_antisymm
    · have hle := csInf_le (V.bddBelow_range (f := fun u : Fin 2 ↦
        I.relMap (0 : stdLang.Relations 1) (fun i ↦
          I.realizeTerm (Sum.elim Empty.elim (Fin.snoc Fin.elim0 u))
            (![Term.var (Sum.inr 0)] i))) fun _ ↦ I.relMap_mem _ _) ⟨1, rfl⟩
      dsimp only at hle; rwa [h1] at hle
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      dsimp only
      fin_cases u
      · change (1 / 2 : ℝ) ≤ I.relMap (0 : stdLang.Relations 1) (fun i ↦
            I.realizeTerm (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (0 : Fin 2)))
              (![Term.var (Sum.inr 0)] i))
        rw [h0]; norm_num
      · change (1 / 2 : ℝ) ≤ I.relMap (0 : stdLang.Relations 1) (fun i ↦
            I.realizeTerm (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (1 : Fin 2)))
              (![Term.var (Sum.inr 0)] i))
        rw [h1]
  refine ⟨hI, ?_⟩
  rw [GInterp.evalSentence_eq, GInterp.eval_glue_of_isIsolatedAbove I le_rfl
    (isIsolatedAboveIn_of_finite (VFin_finite 3 (by omega)) 0),
    ← GInterp.evalSentence_eq, hI, glue_of_gt (by norm_num)]

/-- Joint witness for Corollary 1 (`computablePred_monadic_sat₁`) on the infinite Gödel logic
`G_↑` (where `0` is isolated), together with a non-trivial monadic 1-satisfiable sentence. -/
theorem witness_monadic_sat₁_VUp :
    ComputablePred (fun φ : GSentence stdLang ↦ φ.IsMonadic ∧ Sat₁ VUp φ) ∧
    witnessBSSatSentence.IsMonadic ∧ Sat₁ VUp witnessBSSatSentence := by
  have hiso : IsIsolatedIn VUp 0 :=
    (isIsolatedIn_zero_iff VUp).mpr ⟨1 / 2, by norm_num, fun x hx hpos ↦ by
      rcases mem_VUp_iff.mp hx with rfl | ⟨k, rfl⟩
      · norm_num
      · cases k with
        | zero => simp at hpos
        | succ k =>
          have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h2 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
          have h3 : (1 : ℝ) - 1 / ((k : ℝ) + 1 + 1) = 1 - 1 / ((k : ℝ) + 2) := by ring
          push_cast
          linarith⟩
  refine ⟨computablePred_monadic_sat₁ hiso, ?_, (witness_bs_sat₁_sentence VUp).2⟩
  simp [witnessBSSatSentence, GFormula.isMonadic_imp_iff, GFormula.isMonadic_rel_iff]

end Papers.arxiv_2512_05772
