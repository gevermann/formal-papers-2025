module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.Aumann
public import Papers.arxiv_2512_23584.Preliminaries

import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Measurable Selections, Envelopes, and the Set-Valued Riemann–Liouville Integral

Formalizes the second part of Section 2 (`\section{Preliminaries}`,
`New_Arxiv_Version.tex:237-299`) of Subhash Chandra and Syed Abbas, *Set-valued Riemann-Liouville
integral and some regular selections* (`arXiv:2512.23584v2`), together with envelope-selection
properties used in Section 3:

- **Definition 2.12 (`New_Arxiv_Version.tex:237-239`), Example 2.13 (`240-244`), and Remark 2.14
  (`246-264`)**: Borel-measurable set-valued maps (`IsBorelSetValuedOn`), integrably bounded
  set-valued maps (`IsIntegrablyBoundedOn`), Example $F(u) = [-u, u]$ on $[0, 1]$
  (`isIntegrablyBoundedOn_Icc_neg_id`), implication from bounded to integrably bounded
  (`IsBoundedSetValuedOn.isIntegrablyBoundedOn`), and the v2 Remark 2.14 witness
  $F(0) = \{0\}$, $F(u) = [0, u^{-1/2}]$ on $(0, 1]$ (`remark_unbounded_of_inv_sqrt`).
- **Definition 2.15 (`New_Arxiv_Version.tex:266-269`) and Proposition 2.16 (`\label{Prop1}`,
  `271-273`)**: Analytic set-valued mappings (`IsAnalyticSetValuedOn`) and Aumann's measurable
  selection proposition (`exists_measurable_selection_of_isAnalyticSetValuedOn`).
- **Lower and upper envelope selections (`lowerEnvelope`, `upperEnvelope`)**: Measurability
  (`aestronglyMeasurable_lowerEnvelope`, `aestronglyMeasurable_upperEnvelope`), integrable-selection
  certificates (`isIntegrableSelectionOn_lowerEnvelope`, `isIntegrableSelectionOn_upperEnvelope`),
  Hausdorff distance stability (`abs_sInf_sub_sInf_le_hausdorffDist`,
  `abs_sSup_sub_sSup_le_hausdorffDist`, `abs_lowerEnvelope_sub_le_hausdorffDist`,
  `abs_upperEnvelope_sub_le_hausdorffDist`), and total variation bounds
  (`eVariationOn_lowerEnvelope_le_setValuedEVariationOn`,
  `eVariationOn_upperEnvelope_le_setValuedEVariationOn`).
- **Definition 2.18 (`New_Arxiv_Version.tex:294-299`)**: Set-valued Riemann–Liouville fractional
  integral ${}_a\mathfrak{J}^\rho F(u)$ (`setValuedRLIntegral`) over almost-everywhere integrable
  selections `IsIntegrableAESelectionOn`, with its pointwise equivalence when $F$ has nonempty
  values (`setValuedRLIntegral_eq_pointwise`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definition 2.12, Example 2.13, and Remark 2.14: Borel measurability and integrable
boundedness -/

/-- Definition 2.12 (`New_Arxiv_Version.tex:237-239`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is Borel-measurable on $[a, b]$ if its graph
$\mathrm{Gr}(F)$ is a Borel subset of $[a, b] \times \mathbb{R}$. -/
def IsBorelSetValuedOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  MeasurableSet (setValuedGraphOn F a b)

lemma isBorelSetValuedOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsBorelSetValuedOn F a b = MeasurableSet (setValuedGraphOn F a b) := by rfl

@[simp]
theorem isBorelSetValuedOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsBorelSetValuedOn F a b ↔ MeasurableSet (setValuedGraphOn F a b) := by rfl

/-- Definition 2.12 (`New_Arxiv_Version.tex:237-239`): a set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ is integrably bounded on $[a, b]$ if there exists an
integrable function $h : [a, b] \to \mathbb{R}$ such that $|x| \le h(u)$ for all $u \in [a, b]$
and $x \in F(u)$. -/
def IsIntegrablyBoundedOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) volume ∧
    ∀ u ∈ Icc a b, ∀ x ∈ F u, |x| ≤ h u

lemma isIntegrablyBoundedOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsIntegrablyBoundedOn F a b =
      (∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) volume ∧
        ∀ u ∈ Icc a b, ∀ x ∈ F u, |x| ≤ h u) := by rfl

@[simp]
theorem isIntegrablyBoundedOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsIntegrablyBoundedOn F a b ↔
      ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) volume ∧
        ∀ u ∈ Icc a b, ∀ x ∈ F u, |x| ≤ h u := by rfl

/-- Example 2.13 (`New_Arxiv_Version.tex:240-244`): the set-valued map $F(u) = [-u, u]$ on
$[0, 1]$ is integrably bounded by $h(u) = u$. -/
theorem isIntegrablyBoundedOn_Icc_neg_id :
    IsIntegrablyBoundedOn (fun u : ℝ ↦ Icc (-u) u) 0 1 := by
  refine ⟨id, continuous_id.integrableOn_Icc, fun u _ x hx ↦ ?_⟩
  exact abs_le.mpr hx

/-- Remark 2.14 (`New_Arxiv_Version.tex:246-250`): every bounded set-valued map
$F : [a, b] \rightrightarrows \mathbb{R}$ (with nonempty values on $[a, b]$) is integrably
bounded on $[a, b]$ by a constant function $h(u) = \mathcal{M}$. -/
theorem IsBoundedSetValuedOn.isIntegrablyBoundedOn {F : ℝ → Set ℝ} {a b : ℝ}
    (hne : ∀ u ∈ Icc a b, (F u).Nonempty) (hF : IsBoundedSetValuedOn F a b) :
    IsIntegrablyBoundedOn F a b := by
  obtain ⟨M, _, hM⟩ := (isBoundedSetValuedOn_iff_exists_abs_le hne).mp hF
  exact ⟨fun _ ↦ M, integrableOn_const isCompact_Icc.measure_lt_top.ne, hM⟩

/-- Remark 2.14 (`New_Arxiv_Version.tex:250-264`): the set-valued map $F : [0, 1] \rightrightarrows
\mathbb{R}$ given by $F(0) = \{0\}$ and $F(u) = [0, u^{-1/2}]$ for $u \in (0, 1]$ has nonempty
compact convex values, is Borel-measurable, and is integrably bounded by $h(0) = 0$,
$h(u) = u^{-1/2}$ (with $\int_0^1 h(u)\,\mathrm{d}u = 2$), yet is not bounded on $[0, 1]$. -/
theorem remark_unbounded_of_inv_sqrt :
    let h : ℝ → ℝ := fun u ↦ if u ∈ Ioc (0 : ℝ) 1 then u ^ (-(1 / 2 : ℝ)) else 0
    let F : ℝ → Set ℝ := fun u ↦ if u = 0 then {0} else Icc 0 (u ^ (-(1 / 2 : ℝ)))
    (∀ u ∈ Icc (0 : ℝ) 1, (F u).Nonempty ∧ IsCompact (F u) ∧ Convex ℝ (F u)) ∧
    IsBorelSetValuedOn F 0 1 ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ F u, |x| ≤ h u) ∧
    (∫ u in (0 : ℝ)..1, h u) = 2 ∧
    IsIntegrablyBoundedOn F 0 1 ∧
    ¬ IsBoundedSetValuedOn F 0 1 := by
  intro h F
  have h_nn : ∀ u : ℝ, 0 ≤ h u := fun u ↦ by
    dsimp only [h]
    split_ifs with hu
    · exact Real.rpow_nonneg hu.1.le _
    · exact le_rfl
  have h_meas : Measurable h :=
    Measurable.ite measurableSet_Ioc (measurable_id.pow_const _) measurable_const
  have h_int_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h_int_Ioc : IntegrableOn h (Ioc 0 1) volume := by
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h_int_rpow
    refine h0.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    dsimp only [h]
    exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)).symm
  have h_int : IntegrableOn h (Icc 0 1) volume := by
    refine h_int_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have h_int_val : (∫ u in (0 : ℝ)..1, h u) = 2 := by
    have heq : ∫ u in (0 : ℝ)..1, h u = ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      dsimp only [h]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)
    rw [heq, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h_dom : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ F u, |x| ≤ h u := by
    intro u hu x hx
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp only [F, ↓reduceIte, mem_singleton_iff] at hx
      subst hx
      simp [abs_zero, h_nn]
    · have hu_ioc : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu.2⟩
      have hx' : x ∈ Icc 0 (u ^ (-(1 / 2 : ℝ))) := by
        simpa [F, hu0.ne'] using hx
      dsimp only [h]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu_ioc), abs_of_nonneg hx'.1]
      exact hx'.2
  have h_geom : ∀ u ∈ Icc (0 : ℝ) 1,
      (F u).Nonempty ∧ IsCompact (F u) ∧ Convex ℝ (F u) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp only [F, ↓reduceIte]
      exact ⟨singleton_nonempty 0, isCompact_singleton, convex_singleton 0⟩
    · simp only [F, hu0.ne', ↓reduceIte]
      exact ⟨nonempty_Icc.mpr (Real.rpow_nonneg hu0.le _), isCompact_Icc, convex_Icc _ _⟩
  have h_borel : IsBorelSetValuedOn F 0 1 := by
    rw [isBorelSetValuedOn_iff]
    have hgr : setValuedGraphOn F 0 1 =
        ({((0 : ℝ), (0 : ℝ))} ∪
          ((Ioc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∩
            (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ (-(1 / 2 : ℝ))) ⁻¹' Iic 0)) := by
      ext ⟨u, x⟩
      simp only [mem_setValuedGraphOn_iff, mem_Icc, mem_union, mem_singleton_iff,
        Prod.ext_iff, mem_inter_iff, mem_prod, mem_Ioc, mem_Ici, mem_preimage, mem_Iic,
        sub_nonpos]
      constructor
      · rintro ⟨⟨hu0, hu1⟩, hx⟩
        rcases eq_or_lt_of_le hu0 with rfl | hpos
        · simp only [F, ↓reduceIte, mem_singleton_iff] at hx
          exact Or.inl ⟨rfl, hx⟩
        · simp only [F, hpos.ne', ↓reduceIte, mem_Icc] at hx
          exact Or.inr ⟨⟨⟨hpos, hu1⟩, hx.1⟩, hx.2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨hpos, hu1⟩, hx0⟩, hx_le⟩)
        · simp [F]
        · refine ⟨⟨hpos.le, hu1⟩, ?_⟩
          dsimp only [F]
          rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hpos.ne' heq)]
          exact ⟨hx0, hx_le⟩
    rw [hgr]
    exact (measurableSet_singleton _).union
      ((measurableSet_Ioc.prod measurableSet_Ici).inter
        ((measurable_snd.sub (measurable_fst.pow_const _)) measurableSet_Iic))
  refine ⟨h_geom, h_borel, h_dom, h_int_val, ⟨h, h_int, h_dom⟩, ?_⟩
  rw [isBoundedSetValuedOn_iff_exists_abs_le fun u hu ↦ (h_geom u hu).1]
  rintro ⟨M, hM_nn, hM⟩
  set δ := min (1 : ℝ) ((M + 1) ^ (-(2 : ℝ)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_pow : δ ≤ (M + 1) ^ (-(2 : ℝ)) := min_le_right _ _
  have hmem_F : δ ^ (-(1 / 2 : ℝ)) ∈ F δ := by
    simp only [F, hδ_pos.ne', ↓reduceIte, mem_Icc]
    exact ⟨Real.rpow_nonneg hδ_pos.le _, le_rfl⟩
  have hle := hM δ ⟨hδ_pos.le, hδ_le1⟩ _ hmem_F
  have hge : M + 1 ≤ δ ^ (-(1 / 2 : ℝ)) := by
    have hpow : ((M + 1) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) = M + 1 := by
      rw [← Real.rpow_mul (by linarith)]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le_pow (by norm_num)
  rw [abs_of_nonneg (Real.rpow_nonneg hδ_pos.le _)] at hle
  linarith

/-! ### Definition 2.15 and Proposition 2.16: Analytic set-valued maps and
measurable selections -/

/-- Definition 2.15 (`New_Arxiv_Version.tex:266-269`): a set-valued mapping
$F : [a, b] \rightrightarrows \mathbb{R}$ is analytic on $[a, b]$ if its graph $\mathrm{Gr}(F)$
is an analytic subset of $[a, b] \times \mathbb{R}$ (equivalently of
$\mathbb{R} \times \mathbb{R}$). -/
def IsAnalyticSetValuedOn (F : ℝ → Set ℝ) (a b : ℝ) : Prop :=
  AnalyticSet (setValuedGraphOn F a b)

lemma isAnalyticSetValuedOn_def (F : ℝ → Set ℝ) (a b : ℝ) :
    IsAnalyticSetValuedOn F a b = AnalyticSet (setValuedGraphOn F a b) := by rfl

@[simp]
theorem isAnalyticSetValuedOn_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsAnalyticSetValuedOn F a b ↔ AnalyticSet (setValuedGraphOn F a b) := by rfl

/-- Every Borel-measurable set-valued map on $[a, b]$ is an analytic set-valued map on $[a, b]$. -/
theorem IsBorelSetValuedOn.isAnalyticSetValuedOn {F : ℝ → Set ℝ} {a b : ℝ}
    (hF : IsBorelSetValuedOn F a b) : IsAnalyticSetValuedOn F a b :=
  hF.analyticSet

private lemma analyticSet_inter {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  have heq : A ∩ B = ⋂ b : Bool, if b then A else B := by
    ext x
    simp [Bool.forall_bool, And.comm]
  rw [heq]
  exact AnalyticSet.iInter fun b ↦ by cases b <;> assumption

/-- Proposition 2.16 (`\label{Prop1}`, `New_Arxiv_Version.tex:271-273`, citing R. J. Aumann,
*Integrals of set-valued functions*, J. Math. Anal. Appl. 12 (1965), 1–12): if
$F : [a, b] \rightrightarrows \mathbb{R}$ is an analytic set-valued mapping with nonempty values on
$[a, b]$, then there exists a Lebesgue-measurable selection $f : \mathbb{R} \to \mathbb{R}$ of
$F$ on $[a, b]$. -/
theorem exists_measurable_selection_of_isAnalyticSetValuedOn
    {F : ℝ → Set ℝ} {a b : ℝ} (hF : IsAnalyticSetValuedOn F a b)
    (hne : ∀ u ∈ Icc a b, (F u).Nonempty) :
    ∃ f : ℝ → ℝ, NullMeasurable f volume ∧
      AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
      IsSelectionOn F f a b := by
  obtain ⟨f, hf_meas, hf_mem⟩ :=
    MeasureTheory.AnalyticSet.exists_measurable_uniformization (R := setValuedGraphOn F a b) hF
  have hnull_vol : NullMeasurable f volume :=
    TauCeti.MeasureTheory.nullMeasurable_of_measurable_generateFrom_analyticSet volume hf_meas
  have hnull_rest : NullMeasurable f (volume.restrict (Icc a b)) :=
    TauCeti.MeasureTheory.nullMeasurable_of_measurable_generateFrom_analyticSet
      (volume.restrict (Icc a b)) hf_meas
  refine ⟨f, hnull_vol, hnull_rest.aemeasurable.aestronglyMeasurable,
    isSelectionOn_iff.mpr fun u hu ↦ ?_⟩
  obtain ⟨w, hw⟩ := hne u hu
  have hu_fst : u ∈ Prod.fst '' setValuedGraphOn F a b :=
    ⟨(u, w), mem_setValuedGraphOn_iff.mpr ⟨hu, hw⟩, rfl⟩
  exact (mem_setValuedGraphOn_iff.mp (hf_mem u hu_fst)).2

/-- Every Lebesgue-measurable selection of an integrably bounded set-valued map $F$ on $[a, b]$ is
an integrable selection on $[a, b]$ (`MeasureTheory.IsIntegrableSelectionOn`). -/
theorem isIntegrableSelectionOn_of_aestronglyMeasurable {F : ℝ → Set ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf_sel : IsSelectionOn F f a b) (h_ib : IsIntegrablyBoundedOn F a b) :
    IsIntegrableSelectionOn (Icc a b) volume F f := by
  rw [isSelectionOn_iff] at hf_sel
  obtain ⟨h, hh_int, hh_le⟩ := h_ib
  refine ⟨hh_int.mono' hf_meas ?_, hf_sel⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs]
  exact hh_le u hu (f u) (hf_sel u hu)

/-- Every pointwise `IsIntegrableSelectionOn` on $[a, b]$ is an almost-everywhere integrable
selection `IsIntegrableAESelectionOn`. -/
theorem isIntegrableAESelectionOn_of_isIntegrableSelectionOn {F : ℝ → Set ℝ} {a b : ℝ}
    {f : ℝ → ℝ} (hf : IsIntegrableSelectionOn (Icc a b) volume F f) :
    IsIntegrableAESelectionOn F f a b :=
  isIntegrableAESelectionOn_iff.mpr ⟨hf.1, ae_restrict_of_forall_mem measurableSet_Icc hf.2⟩

/-- Every measurable almost-everywhere selection `IsMeasurableSelectionOn` of an integrably
bounded set-valued map $F$ on $[a, b]$ is an integrable selection `IsIntegrableAESelectionOn`. -/
theorem isIntegrableAESelectionOn_of_measurableSelection {F : ℝ → Set ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsMeasurableSelectionOn F f a b) (h_ib : IsIntegrablyBoundedOn F a b) :
    IsIntegrableAESelectionOn F f a b := by
  obtain ⟨hf_meas, hf_ae⟩ := isMeasurableSelectionOn_iff.mp hf
  obtain ⟨h, hh_int, hh_le⟩ := h_ib
  refine isIntegrableAESelectionOn_iff.mpr ⟨hh_int.mono' hf_meas ?_, hf_ae⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae] with u hu hfu
  rw [Real.norm_eq_abs]
  exact hh_le u hu (f u) hfu

/-! ### Lower and upper envelope selections $\underline{f}(u) = \inf F(u)$ and
$\overline{f}(u) = \sup F(u)$ -/

/-- Lower envelope $\underline{f}(u) := \inf F(u)$ of a set-valued map $F : \mathbb{R} \to
\mathrm{Set}\ \mathbb{R}$ (`New_Arxiv_Version.tex:605`, `858-861`). -/
def lowerEnvelope (F : ℝ → Set ℝ) (u : ℝ) : ℝ :=
  sInf (F u)

lemma lowerEnvelope_def (F : ℝ → Set ℝ) (u : ℝ) :
    lowerEnvelope F u = sInf (F u) := by rfl

/-- Upper envelope $\overline{f}(u) := \sup F(u)$ of a set-valued map $F : \mathbb{R} \to
\mathrm{Set}\ \mathbb{R}$ (`New_Arxiv_Version.tex:605`, `858-861`). -/
def upperEnvelope (F : ℝ → Set ℝ) (u : ℝ) : ℝ :=
  sSup (F u)

lemma upperEnvelope_def (F : ℝ → Set ℝ) (u : ℝ) :
    upperEnvelope F u = sSup (F u) := by rfl

/-- For nonempty compact $F(u)$, $\underline{f}(u) \in F(u)$. -/
theorem lowerEnvelope_mem {F : ℝ → Set ℝ} {u : ℝ} (hne : (F u).Nonempty)
    (hcomp : IsCompact (F u)) : lowerEnvelope F u ∈ F u :=
  hcomp.sInf_mem hne

/-- For nonempty compact $F(u)$, $\overline{f}(u) \in F(u)$. -/
theorem upperEnvelope_mem {F : ℝ → Set ℝ} {u : ℝ} (hne : (F u).Nonempty)
    (hcomp : IsCompact (F u)) : upperEnvelope F u ∈ F u :=
  hcomp.sSup_mem hne

/-- For compact $F(u)$ and $x \in F(u)$, $\underline{f}(u) \le x$. -/
theorem lowerEnvelope_le {F : ℝ → Set ℝ} {u x : ℝ} (hcomp : IsCompact (F u)) (hx : x ∈ F u) :
    lowerEnvelope F u ≤ x :=
  csInf_le hcomp.bddBelow hx

/-- For compact $F(u)$ and $x \in F(u)$, $x \le \overline{f}(u)$. -/
theorem le_upperEnvelope {F : ℝ → Set ℝ} {u x : ℝ} (hcomp : IsCompact (F u)) (hx : x ∈ F u) :
    x ≤ upperEnvelope F u :=
  le_csSup hcomp.bddAbove hx

/-- For nonempty compact $F(u)$, $\underline{f}(u) \le \overline{f}(u)$. -/
theorem lowerEnvelope_le_upperEnvelope {F : ℝ → Set ℝ} {u : ℝ} (hne : (F u).Nonempty)
    (hcomp : IsCompact (F u)) : lowerEnvelope F u ≤ upperEnvelope F u :=
  lowerEnvelope_le hcomp (upperEnvelope_mem hne hcomp)

/-- If $F(u)$ is nonempty, compact, and convex in $\mathbb{R}$, then
$F(u) = [\underline{f}(u), \overline{f}(u)]$ (`New_Arxiv_Version.tex:607`). -/
theorem set_eq_Icc_lowerEnvelope_upperEnvelope {F : ℝ → Set ℝ} {u : ℝ} (hne : (F u).Nonempty)
    (hcomp : IsCompact (F u)) (hconv : Convex ℝ (F u)) :
    F u = Icc (lowerEnvelope F u) (upperEnvelope F u) := by
  apply Subset.antisymm
  · exact fun x hx ↦ ⟨lowerEnvelope_le hcomp hx, le_upperEnvelope hcomp hx⟩
  · exact hconv.ordConnected.out (lowerEnvelope_mem hne hcomp) (upperEnvelope_mem hne hcomp)

/-- For any two nonempty compact subsets $A, B \subseteq \mathbb{R}$,
$|\inf A - \inf B| \le H_d(A, B)$. -/
theorem abs_sInf_sub_sInf_le_hausdorffDist {A B : Set ℝ} (hA_ne : A.Nonempty)
    (hA_comp : IsCompact A) (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    |sInf A - sInf B| ≤ hausdorffDist A B := by
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_comp.isBounded hB_comp.isBounded
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have h1 : sInf B - sInf A ≤ hausdorffDist A B := by
    obtain ⟨b, hbB, hdist⟩ := hB_comp.exists_infDist_eq_dist hB_ne (sInf A)
    have hle_b : sInf B ≤ b := csInf_le hB_comp.bddBelow hbB
    have hinf_le : infDist (sInf A) B ≤ hausdorffDist A B :=
      infDist_le_hausdorffDist_of_mem (hA_comp.sInf_mem hA_ne) hfin
    rw [hdist, Real.dist_eq] at hinf_le
    linarith [(abs_le.mp hinf_le).1]
  have h2 : sInf A - sInf B ≤ hausdorffDist A B := by
    obtain ⟨a, haA, hdist⟩ := hA_comp.exists_infDist_eq_dist hA_ne (sInf B)
    have hle_a : sInf A ≤ a := csInf_le hA_comp.bddBelow haA
    have hinf_le : infDist (sInf B) A ≤ hausdorffDist B A :=
      infDist_le_hausdorffDist_of_mem (hB_comp.sInf_mem hB_ne) hfin'
    rw [hdist, Real.dist_eq, hausdorffDist_comm] at hinf_le
    linarith [(abs_le.mp hinf_le).1]
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- For any two nonempty compact subsets $A, B \subseteq \mathbb{R}$,
$|\sup A - \sup B| \le H_d(A, B)$. -/
theorem abs_sSup_sub_sSup_le_hausdorffDist {A B : Set ℝ} (hA_ne : A.Nonempty)
    (hA_comp : IsCompact A) (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    |sSup A - sSup B| ≤ hausdorffDist A B := by
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_comp.isBounded hB_comp.isBounded
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have h1 : sSup A - sSup B ≤ hausdorffDist A B := by
    obtain ⟨b, hbB, hdist⟩ := hB_comp.exists_infDist_eq_dist hB_ne (sSup A)
    have hle_b : b ≤ sSup B := le_csSup hB_comp.bddAbove hbB
    have hinf_le : infDist (sSup A) B ≤ hausdorffDist A B :=
      infDist_le_hausdorffDist_of_mem (hA_comp.sSup_mem hA_ne) hfin
    rw [hdist, Real.dist_eq] at hinf_le
    linarith [(abs_le.mp hinf_le).2]
  have h2 : sSup B - sSup A ≤ hausdorffDist A B := by
    obtain ⟨a, haA, hdist⟩ := hA_comp.exists_infDist_eq_dist hA_ne (sSup B)
    have hle_a : a ≤ sSup A := le_csSup hA_comp.bddAbove haA
    have hinf_le : infDist (sSup B) A ≤ hausdorffDist B A :=
      infDist_le_hausdorffDist_of_mem (hB_comp.sSup_mem hB_ne) hfin'
    rw [hdist, Real.dist_eq, hausdorffDist_comm] at hinf_le
    linarith [(abs_le.mp hinf_le).2]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Pointwise Hausdorff distance stability of `lowerEnvelope`:
$|\underline{f}(u) - \underline{f}(v)| \le H_d(F(u), F(v))$. -/
theorem abs_lowerEnvelope_sub_le_hausdorffDist {F : ℝ → Set ℝ} {u v : ℝ}
    (hu_ne : (F u).Nonempty) (hu_comp : IsCompact (F u))
    (hv_ne : (F v).Nonempty) (hv_comp : IsCompact (F v)) :
    |lowerEnvelope F u - lowerEnvelope F v| ≤ hausdorffDist (F u) (F v) :=
  abs_sInf_sub_sInf_le_hausdorffDist hu_ne hu_comp hv_ne hv_comp

/-- Pointwise Hausdorff distance stability of `upperEnvelope`:
$|\overline{f}(u) - \overline{f}(v)| \le H_d(F(u), F(v))$. -/
theorem abs_upperEnvelope_sub_le_hausdorffDist {F : ℝ → Set ℝ} {u v : ℝ}
    (hu_ne : (F u).Nonempty) (hu_comp : IsCompact (F u))
    (hv_ne : (F v).Nonempty) (hv_comp : IsCompact (F v)) :
    |upperEnvelope F u - upperEnvelope F v| ≤ hausdorffDist (F u) (F v) :=
  abs_sSup_sub_sSup_le_hausdorffDist hu_ne hu_comp hv_ne hv_comp

/-- For a nonempty compact-valued map $F$ on $s$, the total variation of `lowerEnvelope F` on $s$
is bounded by `setValuedEVariationOn F s` (`New_Arxiv_Version.tex:621`, `868-870`). -/
theorem eVariationOn_lowerEnvelope_le_setValuedEVariationOn {F : ℝ → Set ℝ} {s : Set ℝ}
    (hne : ∀ u ∈ s, (F u).Nonempty) (hcomp : ∀ u ∈ s, IsCompact (F u)) :
    eVariationOn (lowerEnvelope F) s ≤ setValuedEVariationOn F s := by
  rw [eVariationOn, setValuedEVariationOn_def]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } ↦
      ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i)))
      ⟨n, u, hu_mono, hu_mem⟩)
  rw [edist_dist, Real.dist_eq]
  exact (ENNReal.ofReal_le_ofReal
    (abs_lowerEnvelope_sub_le_hausdorffDist
      (hne _ (hu_mem (i + 1))) (hcomp _ (hu_mem (i + 1)))
      (hne _ (hu_mem i)) (hcomp _ (hu_mem i)))).trans ENNReal.ofReal_toReal_le

/-- For a nonempty compact-valued map $F$ on $s$, the total variation of `upperEnvelope F` on $s$
is bounded by `setValuedEVariationOn F s` (`New_Arxiv_Version.tex:621`, `868-870`). -/
theorem eVariationOn_upperEnvelope_le_setValuedEVariationOn {F : ℝ → Set ℝ} {s : Set ℝ}
    (hne : ∀ u ∈ s, (F u).Nonempty) (hcomp : ∀ u ∈ s, IsCompact (F u)) :
    eVariationOn (upperEnvelope F) s ≤ setValuedEVariationOn F s := by
  rw [eVariationOn, setValuedEVariationOn_def]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } ↦
      ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i)))
      ⟨n, u, hu_mono, hu_mem⟩)
  rw [edist_dist, Real.dist_eq]
  exact (ENNReal.ofReal_le_ofReal
    (abs_upperEnvelope_sub_le_hausdorffDist
      (hne _ (hu_mem (i + 1))) (hcomp _ (hu_mem (i + 1)))
      (hne _ (hu_mem i)) (hcomp _ (hu_mem i)))).trans ENNReal.ofReal_toReal_le

/-- If $F$ is analytic on $[a, b]$ with nonempty compact values, its lower envelope $\underline{f}$
is a Lebesgue-measurable (`AEStronglyMeasurable`) selection of $F$ on $[a, b]$. -/
theorem aestronglyMeasurable_lowerEnvelope {F : ℝ → Set ℝ} {a b : ℝ}
    (hF : IsAnalyticSetValuedOn F a b) (hne : ∀ u ∈ Icc a b, (F u).Nonempty)
    (hcomp : ∀ u ∈ Icc a b, IsCompact (F u)) :
    AEStronglyMeasurable (lowerEnvelope F) (volume.restrict (Icc a b)) := by
  let g : ℝ → ℝ := fun u ↦ if u ∈ Icc a b then lowerEnvelope F u else 0
  have hg_eq : EqOn g (lowerEnvelope F) (Icc a b) := fun u hu ↦ by
    dsimp only [g]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)
  suffices hnull : NullMeasurable g (volume.restrict (Icc a b)) by
    exact hnull.aemeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hg_eq hu)
  refine nullMeasurable_of_Iic fun c ↦ ?_
  have hsub : {u ∈ Icc a b | lowerEnvelope F u ≤ c} =
      Prod.fst '' (setValuedGraphOn F a b ∩ (univ ×ˢ Iic c)) := by
    ext u
    constructor
    · rintro ⟨hu, hle⟩
      exact ⟨(u, lowerEnvelope F u),
        ⟨mem_setValuedGraphOn_iff.mpr ⟨hu, lowerEnvelope_mem (hne u hu) (hcomp u hu)⟩,
          trivial, hle⟩, rfl⟩
    · rintro ⟨⟨u', x⟩, ⟨hgr, -, hxc⟩, rfl⟩
      obtain ⟨hu', hx⟩ := mem_setValuedGraphOn_iff.mp hgr
      exact ⟨hu', (lowerEnvelope_le (hcomp u' hu') hx).trans hxc⟩
  have han : AnalyticSet {u ∈ Icc a b | lowerEnvelope F u ≤ c} := by
    rw [hsub]
    exact (analyticSet_inter hF (isClosed_univ.prod isClosed_Iic).analyticSet).image_of_continuous
      continuous_fst
  have hnm : NullMeasurableSet {u ∈ Icc a b | lowerEnvelope F u ≤ c}
      (volume.restrict (Icc a b)) :=
    han.nullMeasurableSet _
  by_cases hc : 0 ≤ c
  · have hpre : g ⁻¹' Iic c = (Icc a b)ᶜ ∪ {u ∈ Icc a b | lowerEnvelope F u ≤ c} := by
      ext u
      simp only [g, mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_ofPred_eq]
      split_ifs with hu
      · simp [hu]
      · simp [hu, hc]
    rw [hpre]
    exact isClosed_Icc.measurableSet.compl.nullMeasurableSet.union hnm
  · have hpre : g ⁻¹' Iic c = {u ∈ Icc a b | lowerEnvelope F u ≤ c} := by
      ext u
      simp only [g, mem_preimage, mem_Iic, mem_ofPred_eq]
      split_ifs with hu
      · simp [hu]
      · simp [hu, hc]
    rw [hpre]
    exact hnm

/-- If $F$ is analytic on $[a, b]$ with nonempty compact values, its upper envelope $\overline{f}$
is a Lebesgue-measurable (`AEStronglyMeasurable`) selection of $F$ on $[a, b]$. -/
theorem aestronglyMeasurable_upperEnvelope {F : ℝ → Set ℝ} {a b : ℝ}
    (hF : IsAnalyticSetValuedOn F a b) (hne : ∀ u ∈ Icc a b, (F u).Nonempty)
    (hcomp : ∀ u ∈ Icc a b, IsCompact (F u)) :
    AEStronglyMeasurable (upperEnvelope F) (volume.restrict (Icc a b)) := by
  let g : ℝ → ℝ := fun u ↦ if u ∈ Icc a b then upperEnvelope F u else 0
  have hg_eq : EqOn g (upperEnvelope F) (Icc a b) := fun u hu ↦ by
    dsimp only [g]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu)
  suffices hnull : NullMeasurable g (volume.restrict (Icc a b)) by
    exact hnull.aemeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hg_eq hu)
  refine nullMeasurable_of_Ioi fun c ↦ ?_
  have hsub : {u ∈ Icc a b | c < upperEnvelope F u} =
      Prod.fst '' (setValuedGraphOn F a b ∩ (univ ×ˢ Ioi c)) := by
    ext u
    constructor
    · rintro ⟨hu, hlt⟩
      exact ⟨(u, upperEnvelope F u),
        ⟨mem_setValuedGraphOn_iff.mpr ⟨hu, upperEnvelope_mem (hne u hu) (hcomp u hu)⟩,
          trivial, hlt⟩, rfl⟩
    · rintro ⟨⟨u', x⟩, ⟨hgr, -, hcx⟩, rfl⟩
      obtain ⟨hu', hx⟩ := mem_setValuedGraphOn_iff.mp hgr
      exact ⟨hu', hcx.trans_le (le_upperEnvelope (hcomp u' hu') hx)⟩
  have han : AnalyticSet {u ∈ Icc a b | c < upperEnvelope F u} := by
    rw [hsub]
    exact (analyticSet_inter hF
      (isOpen_univ.prod isOpen_Ioi).measurableSet.analyticSet).image_of_continuous continuous_fst
  have hnm : NullMeasurableSet {u ∈ Icc a b | c < upperEnvelope F u}
      (volume.restrict (Icc a b)) :=
    han.nullMeasurableSet _
  by_cases hc : c < 0
  · have hpre : g ⁻¹' Ioi c = (Icc a b)ᶜ ∪ {u ∈ Icc a b | c < upperEnvelope F u} := by
      ext u
      simp only [g, mem_preimage, mem_Ioi, mem_union, mem_compl_iff, mem_ofPred_eq]
      split_ifs with hu
      · simp [hu]
      · simp [hu, hc]
    rw [hpre]
    exact isClosed_Icc.measurableSet.compl.nullMeasurableSet.union hnm
  · have hpre : g ⁻¹' Ioi c = {u ∈ Icc a b | c < upperEnvelope F u} := by
      ext u
      simp only [g, mem_preimage, mem_Ioi, mem_ofPred_eq]
      split_ifs with hu
      · simp [hu]
      · simp [hu, hc]
    rw [hpre]
    exact hnm

/-- If $F$ is analytic and integrably bounded on $[a, b]$ with nonempty compact values, then
$\underline{f}(u) = \inf F(u)$ is an integrable selection of $F$ on $[a, b]$. -/
theorem isIntegrableSelectionOn_lowerEnvelope {F : ℝ → Set ℝ} {a b : ℝ}
    (hF : IsAnalyticSetValuedOn F a b) (hne : ∀ u ∈ Icc a b, (F u).Nonempty)
    (hcomp : ∀ u ∈ Icc a b, IsCompact (F u)) (hib : IsIntegrablyBoundedOn F a b) :
    IsIntegrableSelectionOn (Icc a b) volume F (lowerEnvelope F) :=
  isIntegrableSelectionOn_of_aestronglyMeasurable
    (aestronglyMeasurable_lowerEnvelope hF hne hcomp)
    (isSelectionOn_iff.mpr fun u hu ↦ lowerEnvelope_mem (hne u hu) (hcomp u hu)) hib

/-- If $F$ is analytic and integrably bounded on $[a, b]$ with nonempty compact values, then
$\overline{f}(u) = \sup F(u)$ is an integrable selection of $F$ on $[a, b]$. -/
theorem isIntegrableSelectionOn_upperEnvelope {F : ℝ → Set ℝ} {a b : ℝ}
    (hF : IsAnalyticSetValuedOn F a b) (hne : ∀ u ∈ Icc a b, (F u).Nonempty)
    (hcomp : ∀ u ∈ Icc a b, IsCompact (F u)) (hib : IsIntegrablyBoundedOn F a b) :
    IsIntegrableSelectionOn (Icc a b) volume F (upperEnvelope F) :=
  isIntegrableSelectionOn_of_aestronglyMeasurable
    (aestronglyMeasurable_upperEnvelope hF hne hcomp)
    (isSelectionOn_iff.mpr fun u hu ↦ upperEnvelope_mem (hne u hu) (hcomp u hu)) hib

/-! ### Definition 2.18: Set-valued Riemann–Liouville fractional integral -/

/-- Definition 2.18 (`New_Arxiv_Version.tex:294-299`): the set-valued Riemann–Liouville
fractional integral
$${}_a\mathfrak{J}^\rho F(u) = \left\{\frac{1}{\Gamma(\rho)}
  \int_a^u (u - t)^{\rho - 1} f(t)\,\mathrm{d}t : f \in \mathfrak{F}\right\}$$
of order $\rho > 0$ of a set-valued mapping $F : [a, b] \rightrightarrows \mathbb{R}$, where
$\mathfrak{F}$ is the collection of all integrable selections $f$ of $F$ on $[a, b]$
(`IsIntegrableAESelectionOn F f a b`, i.e., $f \in L^1([a, b])$ and $f(t) \in F(t)$ a.e. per v2
Definition 2.11) for which the Riemann–Liouville fractional integral at $u$ is well-defined and
finite (`MeasureTheory.RiemannLiouvilleIntegrable ρ a f u`). -/
def setValuedRLIntegral (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) : Set ℝ :=
  {y : ℝ | ∃ f : ℝ → ℝ,
    IsIntegrableAESelectionOn F f a b ∧
    RiemannLiouvilleIntegrable ρ a f u ∧
    riemannLiouvilleIntegral ρ a f u = y}

lemma setValuedRLIntegral_def (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    setValuedRLIntegral ρ a b F u =
      {y : ℝ | ∃ f : ℝ → ℝ,
        IsIntegrableAESelectionOn F f a b ∧
        RiemannLiouvilleIntegrable ρ a f u ∧
        riemannLiouvilleIntegral ρ a f u = y} := by rfl

@[simp]
theorem mem_setValuedRLIntegral_iff {ρ a b : ℝ} {F : ℝ → Set ℝ} {u y : ℝ} :
    y ∈ setValuedRLIntegral ρ a b F u ↔
      ∃ f : ℝ → ℝ,
        IsIntegrableAESelectionOn F f a b ∧
        RiemannLiouvilleIntegrable ρ a f u ∧
        riemannLiouvilleIntegral ρ a f u = y := by rfl

/-- For every integrable selection $f$ of $F$ on $[a, b]$ (pointwise `IsIntegrableSelectionOn`)
that is Riemann–Liouville integrable at $u$, `riemannLiouvilleIntegral ρ a f u` belongs to
`setValuedRLIntegral ρ a b F u`. -/
theorem riemannLiouvilleIntegral_mem_setValuedRLIntegral {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    {f : ℝ → ℝ} (hf : IsIntegrableSelectionOn (Icc a b) volume F f)
    (h_rl : RiemannLiouvilleIntegrable ρ a f u) :
    riemannLiouvilleIntegral ρ a f u ∈ setValuedRLIntegral ρ a b F u :=
  ⟨f, isIntegrableAESelectionOn_of_isIntegrableSelectionOn hf, h_rl, rfl⟩

/-- For every almost-everywhere integrable selection $f$ of $F$ on $[a, b]$ that is
Riemann–Liouville integrable at $u$, `riemannLiouvilleIntegral ρ a f u` belongs to
`setValuedRLIntegral ρ a b F u`. -/
theorem riemannLiouvilleIntegral_mem_setValuedRLIntegral_ae {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    {f : ℝ → ℝ} (hf : IsIntegrableAESelectionOn F f a b)
    (h_rl : RiemannLiouvilleIntegrable ρ a f u) :
    riemannLiouvilleIntegral ρ a f u ∈ setValuedRLIntegral ρ a b F u :=
  ⟨f, hf, h_rl, rfl⟩

/-- Whenever $F$ has nonempty values on $[a, b]$, every almost-everywhere integrable selection $f$
agrees a.e. on $[a, b]$ with an everywhere selection $g$ (`IsIntegrableSelectionOn`), so the
a.e.-selection definition of `setValuedRLIntegral` coincides with the pointwise-selection set. -/
theorem setValuedRLIntegral_eq_pointwise {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) :
    setValuedRLIntegral ρ a b F u =
      {y : ℝ | ∃ g : ℝ → ℝ,
        IsIntegrableSelectionOn (Icc a b) volume F g ∧
        RiemannLiouvilleIntegrable ρ a g u ∧
        riemannLiouvilleIntegral ρ a g u = y} := by
  ext y
  rw [mem_setValuedRLIntegral_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hf_rl, rfl⟩
    obtain ⟨hf_int, hf_ae⟩ := isIntegrableAESelectionOn_iff.mp hf
    classical
    let g : ℝ → ℝ := fun t ↦
      if ht : t ∈ Icc a b then (if f t ∈ F t then f t else (hne t ht).some) else f t
    have hf_ae_univ : ∀ᵐ t ∂volume, t ∈ Icc a b → f t ∈ F t :=
      (ae_restrict_iff' measurableSet_Icc).mp hf_ae
    have hfg_univ : f =ᵐ[volume] g := by
      filter_upwards [hf_ae_univ] with t ht
      dsimp only [g]
      split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 (ht h1))
      · rfl
    have hfg_icc : f =ᵐ[volume.restrict (Icc a b)] g := hfg_univ.filter_mono ae_restrict_le
    have hg_int : IntegrableOn g (Icc a b) volume := hf_int.congr_fun_ae hfg_icc
    have hg_sel : ∀ t ∈ Icc a b, g t ∈ F t := fun t ht ↦ by
      dsimp only [g]
      split_ifs <;> first | assumption | exact (hne t ht).some_mem
    have hfg_ioo : f =ᵐ[volume.restrict (Ioo a u)] g := hfg_univ.filter_mono ae_restrict_le
    have hg_rl : RiemannLiouvilleIntegrable ρ a g u := by
      rw [riemannLiouvilleIntegrable_iff] at hf_rl ⊢
      refine hf_rl.congr_fun_ae ?_
      filter_upwards [hfg_ioo] with t ht
      rw [ht]
    have hval : riemannLiouvilleIntegral ρ a g u = riemannLiouvilleIntegral ρ a f u := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [hfg_ioo] with t ht
      rw [ht]
    exact ⟨g, ⟨hg_int, hg_sel⟩, hg_rl, hval⟩
  · rintro ⟨g, hg, hgrl, rfl⟩
    exact ⟨g, isIntegrableAESelectionOn_of_isIntegrableSelectionOn hg, hgrl, rfl⟩

/-- When the collection of integrable selections of $F$ on $[a, b]$ is nonempty,
${}_a\mathfrak{J}^\rho F(a) = \{0\}$ (`New_Arxiv_Version.tex:404-405`). -/
theorem setValuedRLIntegral_self_eq_singleton_zero {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hF : ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn F f a b) :
    setValuedRLIntegral ρ a b F a = {0} := by
  ext y
  rw [mem_setValuedRLIntegral_iff, mem_singleton_iff]
  constructor
  · rintro ⟨f, -, -, rfl⟩
    exact riemannLiouvilleIntegral_same ρ a f
  · rintro rfl
    obtain ⟨f, hf⟩ := hF
    exact ⟨f, hf, riemannLiouvilleIntegrable_of_le le_rfl f, riemannLiouvilleIntegral_same ρ a f⟩

/-- When $\rho \ge 1$ and $u \in [a, b]$, every function $f$ integrable on $[a, b]$ is
Riemann–Liouville integrable of order $\rho$ at $u$. -/
theorem riemannLiouvilleIntegrable_of_integrableOn_of_one_le {ρ a b u : ℝ} {f : ℝ → ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b) (hf : IntegrableOn f (Icc a b) volume) :
    RiemannLiouvilleIntegrable ρ a f u := by
  rw [riemannLiouvilleIntegrable_iff]
  have hf_sub : IntegrableOn f (Ioo a u) volume :=
    hf.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2))
  have hdom : IntegrableOn (fun t ↦ ((u - a) ^ (ρ - 1) / Real.Gamma ρ) * ‖f t‖) (Ioo a u) volume :=
    hf_sub.norm.const_mul _
  have hmeas : AEStronglyMeasurable (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) • f t)
      (volume.restrict (Ioo a u)) := by
    refine (((measurable_const.sub measurable_id).pow_const (ρ - 1)).div_const _
      |>.aestronglyMeasurable).smul hf_sub.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos (zero_lt_one.trans_le hρ)
  have hut : 0 ≤ u - t := (sub_pos.mpr ht.2).le
  have hle : (u - t) ^ (ρ - 1) ≤ (u - a) ^ (ρ - 1) :=
    Real.rpow_le_rpow hut (by linarith [ht.1]) (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hut _),
    abs_of_pos hG]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hG.le) (norm_nonneg _)

/-- When $\rho > 0$ and $a \le u$, every measurable function $f$ almost everywhere bounded by $M$
on $(a, u)$ is Riemann–Liouville integrable of order $\rho$ at $u$. -/
theorem riemannLiouvilleIntegrable_of_abs_le_ae {ρ a u M : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hau : a ≤ u)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a u)))
    (hM : ∀ᵐ t ∂(volume.restrict (Ioo a u)), |f t| ≤ M) :
    RiemannLiouvilleIntegrable ρ a f u := by
  rw [riemannLiouvilleIntegrable_iff]
  have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (ρ - 1)) volume 0 (u - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (u - t) ^ (ρ - 1)) volume a u := by
    simpa [sub_self] using (h0.comp_sub_left u).symm
  have hker : IntegrableOn (fun t : ℝ ↦ (u - t) ^ (ρ - 1)) (Ioo a u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hau).mp h1
  have hdom : IntegrableOn (fun t : ℝ ↦ (M / Real.Gamma ρ) * (u - t) ^ (ρ - 1)) (Ioo a u) volume :=
    hker.const_mul _
  have hmeas : AEStronglyMeasurable (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) • f t)
      (volume.restrict (Ioo a u)) :=
    (((measurable_const.sub measurable_id).pow_const (ρ - 1)).div_const _
      |>.aestronglyMeasurable).smul hf_meas
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hM] with t ht hft_le
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have hut : 0 < u - t := sub_pos.mpr ht.2
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hut _), abs_of_pos hG, div_mul_eq_mul_div,
    mul_comm ((u - t) ^ _), ← div_mul_eq_mul_div]
  gcongr

/-- When $\rho > 0$ and $a \le u$, every measurable function $f$ bounded on $(a, u)$ is
Riemann–Liouville integrable of order $\rho$ at $u$. -/
theorem riemannLiouvilleIntegrable_of_abs_le {ρ a u M : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hau : a ≤ u)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a u)))
    (hM : ∀ t ∈ Ioo a u, |f t| ≤ M) :
    RiemannLiouvilleIntegrable ρ a f u :=
  riemannLiouvilleIntegrable_of_abs_le_ae hρ hau hf_meas
    (ae_restrict_of_forall_mem measurableSet_Ioo hM)

/-- When $\rho > 0$, $u \in [a, b]$, and $F$ is bounded on $[a, b]$, every pointwise integrable
selection $f$ of $F$ on $[a, b]$ is Riemann–Liouville integrable of order $\rho$ at $u$. -/
theorem riemannLiouvilleIntegrable_of_isBoundedSetValuedOn {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    {f : ℝ → ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc a b) (hbdd : IsBoundedSetValuedOn F a b)
    (hf : IsIntegrableSelectionOn (Icc a b) volume F f) :
    RiemannLiouvilleIntegrable ρ a f u := by
  have hne : ∀ t ∈ Icc a b, (F t).Nonempty := fun t ht ↦ ⟨f t, hf.2 t ht⟩
  obtain ⟨M, _, hM⟩ := (isBoundedSetValuedOn_iff_exists_abs_le hne).mp hbdd
  have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  exact riemannLiouvilleIntegrable_of_abs_le hρ hu.1
    (hf.1.aestronglyMeasurable.mono_set hsub)
    (fun t ht ↦ hM t (hsub ht) (f t) (hf.2 t (hsub ht)))

/-- When $\rho > 0$, $u \in [a, b]$, and $F$ is bounded on $[a, b]$, every almost-everywhere
integrable selection $f$ of $F$ on $[a, b]$ is Riemann–Liouville integrable of order $\rho$ at
$u$. -/
theorem riemannLiouvilleIntegrable_of_isBoundedSetValuedOn_ae {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    {f : ℝ → ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc a b) (hbdd : IsBoundedSetValuedOn F a b)
    (hf : IsIntegrableAESelectionOn F f a b) :
    RiemannLiouvilleIntegrable ρ a f u := by
  have hne : ∀ t ∈ Icc a b, (F t).Nonempty := fun _ ht ↦ hbdd.nonempty_of_mem ht
  obtain ⟨M, _, hM⟩ := (isBoundedSetValuedOn_iff_exists_abs_le hne).mp hbdd
  have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  have h_ae : ∀ᵐ t ∂(volume.restrict (Ioo a u)), |f t| ≤ M := by
    have hf_ioo : ∀ᵐ t ∂(volume.restrict (Ioo a u)), f t ∈ F t :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_mem
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
    exact hM t (hsub ht) (f t) hft
  exact riemannLiouvilleIntegrable_of_abs_le_ae hρ hu.1
    (hf.integrableOn.aestronglyMeasurable.mono_set hsub) h_ae

/-- For $\rho \ge 1$ and $u \in [a, b]$, membership in `setValuedRLIntegral ρ a b F u` reduces to
being the fractional integral of an integrable selection of $F$ on $[a, b]$. -/
theorem mem_setValuedRLIntegral_iff_of_one_le {ρ a b u y : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b) :
    y ∈ setValuedRLIntegral ρ a b F u ↔
      ∃ f : ℝ → ℝ,
        IsIntegrableAESelectionOn F f a b ∧
        riemannLiouvilleIntegral ρ a f u = y := by
  rw [mem_setValuedRLIntegral_iff]
  exact exists_congr fun f ↦
    ⟨fun ⟨hf, _, hy⟩ ↦ ⟨hf, hy⟩,
      fun ⟨hf, hy⟩ ↦ ⟨hf,
        riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hf.integrableOn, hy⟩⟩

/-- For $\rho > 0$, $u \in [a, b]$, and $F$ bounded on $[a, b]$, membership in
`setValuedRLIntegral ρ a b F u` reduces to being the fractional integral of an integrable selection
of $F$ on $[a, b]$. -/
theorem mem_setValuedRLIntegral_iff_of_isBoundedSetValuedOn {ρ a b u y : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b) (hbdd : IsBoundedSetValuedOn F a b) :
    y ∈ setValuedRLIntegral ρ a b F u ↔
      ∃ f : ℝ → ℝ,
        IsIntegrableAESelectionOn F f a b ∧
        riemannLiouvilleIntegral ρ a f u = y := by
  rw [mem_setValuedRLIntegral_iff]
  exact exists_congr fun f ↦
    ⟨fun ⟨hf, _, hy⟩ ↦ ⟨hf, hy⟩,
      fun ⟨hf, hy⟩ ↦
        ⟨hf, riemannLiouvilleIntegrable_of_isBoundedSetValuedOn_ae hρ hu hbdd hf, hy⟩⟩

/-- If $h$ is Riemann–Liouville integrable of order $\rho > 0$ at $u$, $f$ is almost everywhere
strongly measurable on $(a, u)$, and $|f(t)| \le h(t)$ on $(a, u)$, then $f$ is Riemann–Liouville
integrable of order $\rho$ at $u$. -/
theorem riemannLiouvilleIntegrable_of_bound {ρ a u : ℝ} {f h : ℝ → ℝ}
    (hρ : 0 < ρ) (hh : RiemannLiouvilleIntegrable ρ a h u)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a u)))
    (hbd : ∀ t ∈ Ioo a u, |f t| ≤ h t) :
    RiemannLiouvilleIntegrable ρ a f u := by
  rw [riemannLiouvilleIntegrable_iff] at hh ⊢
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) • f t) (volume.restrict (Ioo a u)) :=
    (((measurable_const.sub measurable_id).pow_const (ρ - 1)).div_const _
      |>.aestronglyMeasurable).smul hf
  refine hh.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have hut : 0 < u - t := sub_pos.mpr ht.2
  have hkern : 0 < (u - t) ^ (ρ - 1) / Real.Gamma ρ :=
    div_pos (Real.rpow_pos_of_pos hut _) hG
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hkern, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hbd t ht) hkern.le

/-- Monotonicity of `riemannLiouvilleIntegral` under an almost-everywhere inequality on $(a, x)$. -/
theorem riemannLiouvilleIntegral_mono_ae {α a x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrable α a f x)
    (hg : RiemannLiouvilleIntegrable α a g x)
    (hfg : ∀ᵐ t ∂(volume.restrict (Ioo a x)), f t ≤ g t) :
    riemannLiouvilleIntegral α a f x ≤ riemannLiouvilleIntegral α a g x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine setIntegral_mono_ae_restrict hf hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hfg] with t ht hle
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hut : 0 < x - t := sub_pos.mpr ht.2
  have hkern : 0 ≤ (x - t) ^ (α - 1) / Real.Gamma α :=
    div_nonneg (Real.rpow_nonneg hut.le _) hG.le
  simpa only [smul_eq_mul] using mul_le_mul_of_nonneg_left hle hkern

/-- The cutoff selection $f_s(t) = \overline{f}(t)$ for $t \le s$ and $\underline{f}(t)$ for
$t > s$, which interpolates continuously in $L^1$ between $\underline{f}$ and $\overline{f}$ while
taking values in $\{\underline{f}(t), \overline{f}(t)\} \subseteq F(t)$. -/
noncomputable def cutoffSelection (F : ℝ → Set ℝ) (s : ℝ) : ℝ → ℝ :=
  (Iic s).piecewise (upperEnvelope F) (lowerEnvelope F)

/-- Defining equation for `cutoffSelection`. -/
theorem cutoffSelection_def (F : ℝ → Set ℝ) (s : ℝ) :
    cutoffSelection F s = (Iic s).piecewise (upperEnvelope F) (lowerEnvelope F) := by
  rfl

/-- Pointwise evaluation of `cutoffSelection`. -/
@[simp]
theorem cutoffSelection_apply (F : ℝ → Set ℝ) (s t : ℝ) :
    cutoffSelection F s t = if t ≤ s then upperEnvelope F t else lowerEnvelope F t := by
  rfl

/-- For every $s \in \mathbb{R}$, `cutoffSelection F s` is an integrable selection of $F$ on
$[a, b]$. -/
theorem isIntegrableSelectionOn_cutoffSelection {a b : ℝ} {F : ℝ → Set ℝ} (s : ℝ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    IsIntegrableSelectionOn (Icc a b) volume F (cutoffSelection F s) := by
  have hsel : IsSelectionOn F (cutoffSelection F s) a b := by
    rw [isSelectionOn_iff]
    intro t ht
    rw [cutoffSelection_apply]
    split_ifs
    · exact upperEnvelope_mem (hne t ht) (hcomp t ht)
    · exact lowerEnvelope_mem (hne t ht) (hcomp t ht)
  have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
  have hpiece : cutoffSelection F s =
      (Iic s).indicator (upperEnvelope F) + (Ioi s).indicator (lowerEnvelope F) := by
    ext t
    by_cases ht : t ≤ s
    · simp [cutoffSelection_apply, ht, not_lt.mpr ht]
    · simp [cutoffSelection_apply, ht, lt_of_not_ge ht]
  have hmeas : AEStronglyMeasurable (cutoffSelection F s) (volume.restrict (Icc a b)) := by
    rw [hpiece]
    exact ((aestronglyMeasurable_upperEnvelope han hne hcomp).indicator measurableSet_Iic).add
      ((aestronglyMeasurable_lowerEnvelope han hne hcomp).indicator measurableSet_Ioi)
  exact isIntegrableSelectionOn_of_aestronglyMeasurable hmeas hsel hIB

/-- Monotonicity between the fractional integrals of the lower and upper envelopes under a
Riemann–Liouville integrable bound. -/
theorem riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} {h : ℝ → ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hh_rl : RiemannLiouvilleIntegrable ρ a h u)
    (hh_bd : ∀ t ∈ Icc a b, ∀ y ∈ F t, |y| ≤ h t) :
    riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
      riemannLiouvilleIntegral ρ a (upperEnvelope F) u := by
  have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
  have hlow_rl : RiemannLiouvilleIntegrable ρ a (lowerEnvelope F) u :=
    riemannLiouvilleIntegrable_of_bound hρ hh_rl
      ((aestronglyMeasurable_lowerEnvelope han hne hcomp).mono_set hsub)
      (fun t ht ↦ hh_bd t (hsub ht) _ (lowerEnvelope_mem (hne t (hsub ht)) (hcomp t (hsub ht))))
  have hupp_rl : RiemannLiouvilleIntegrable ρ a (upperEnvelope F) u :=
    riemannLiouvilleIntegrable_of_bound hρ hh_rl
      ((aestronglyMeasurable_upperEnvelope han hne hcomp).mono_set hsub)
      (fun t ht ↦ hh_bd t (hsub ht) _ (upperEnvelope_mem (hne t (hsub ht)) (hcomp t (hsub ht))))
  refine riemannLiouvilleIntegral_mono_on hρ hlow_rl hupp_rl ?_
  intro t ht
  exact lowerEnvelope_le_upperEnvelope (hne t (hsub ht)) (hcomp t (hsub ht))

/-- Exact interval representation of the set-valued Riemann–Liouville fractional integral when the
dominating bound $h$ is Riemann–Liouville integrable at $u$:
$${}_a\mathfrak{J}^\rho F(u) = \left[({}_a J^\rho \underline{f})(u),\,
  ({}_a J^\rho \overline{f})(u)\right].$$ -/
theorem setValuedRLIntegral_eq_Icc_of_bound_riemannLiouvilleIntegrable
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} {h : ℝ → ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hh_int : IntegrableOn h (Icc a b) volume)
    (hh_rl : RiemannLiouvilleIntegrable ρ a h u)
    (hh_bd : ∀ t ∈ Icc a b, ∀ y ∈ F t, |y| ≤ h t) :
    setValuedRLIntegral ρ a b F u =
      Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope F) u)
        (riemannLiouvilleIntegral ρ a (upperEnvelope F) u) := by
  have hsub : Ioo a u ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
  have hIB : IsIntegrablyBoundedOn F a b := isIntegrablyBoundedOn_iff.mpr ⟨h, hh_int, hh_bd⟩
  have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
  have hlow_rl : RiemannLiouvilleIntegrable ρ a (lowerEnvelope F) u :=
    riemannLiouvilleIntegrable_of_bound hρ hh_rl
      ((aestronglyMeasurable_lowerEnvelope han hne hcomp).mono_set hsub)
      (fun t ht ↦ hh_bd t (hsub ht) _ (lowerEnvelope_mem (hne t (hsub ht)) (hcomp t (hsub ht))))
  have hupp_rl : RiemannLiouvilleIntegrable ρ a (upperEnvelope F) u :=
    riemannLiouvilleIntegrable_of_bound hρ hh_rl
      ((aestronglyMeasurable_upperEnvelope han hne hcomp).mono_set hsub)
      (fun t ht ↦ hh_bd t (hsub ht) _ (upperEnvelope_mem (hne t (hsub ht)) (hcomp t (hsub ht))))
  refine Subset.antisymm ?_ ?_
  · rintro y hy
    rcases (mem_setValuedRLIntegral_iff.mp hy) with ⟨f, hf, hfrl, rfl⟩
    have hf_ioo : ∀ᵐ t ∂(volume.restrict (Ioo a u)), f t ∈ F t :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_mem
    refine ⟨riemannLiouvilleIntegral_mono_ae hρ hlow_rl hfrl ?_,
      riemannLiouvilleIntegral_mono_ae hρ hfrl hupp_rl ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
      exact lowerEnvelope_le (hcomp t (hsub ht)) hft
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
      exact le_upperEnvelope (hcomp t (hsub ht)) hft
  · have hcut_rl : ∀ s : ℝ, RiemannLiouvilleIntegrable ρ a (cutoffSelection F s) u := by
      intro s
      have hsel := isIntegrableSelectionOn_cutoffSelection s hne hcomp hB hIB
      exact riemannLiouvilleIntegrable_of_bound hρ hh_rl
        (hsel.1.aestronglyMeasurable.mono_set hsub)
        (fun t ht ↦ hh_bd t (hsub ht) _ (hsel.2 t (hsub ht)))
    have h_at_a : riemannLiouvilleIntegral ρ a (cutoffSelection F a) u =
        riemannLiouvilleIntegral ρ a (lowerEnvelope F) u := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [cutoffSelection_apply, not_le.mpr ht.1]
    have h_at_u : riemannLiouvilleIntegral ρ a (cutoffSelection F u) u =
        riemannLiouvilleIntegral ρ a (upperEnvelope F) u := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [cutoffSelection_apply, ht.2.le]
    have hcont : Continuous (fun s ↦ riemannLiouvilleIntegral ρ a (cutoffSelection F s) u) := by
      rw [continuous_iff_continuousAt]
      intro s₀
      simp only [riemannLiouvilleIntegral_def]
      have hh_dom : IntegrableOn
          (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * h t) (Ioo a u) volume := by
        simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using hh_rl
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ ((u - t) ^ (ρ - 1) / Real.Gamma ρ) * h t) ?_ ?_ hh_dom ?_
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        exact ((riemannLiouvilleIntegrable_iff.mp (hcut_rl s))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
        have hut : 0 < u - t := sub_pos.mpr ht.2
        have hkern : 0 < (u - t) ^ (ρ - 1) / Real.Gamma ρ :=
          div_pos (Real.rpow_pos_of_pos hut _) hG
        have hsel := isIntegrableSelectionOn_cutoffSelection s hne hcomp hB hIB
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hkern]
        exact mul_le_mul_of_nonneg_left (hh_bd t (hsub ht) _ (hsel.2 t (hsub ht))) hkern.le
      · have hne_s₀ : ∀ᵐ t ∂volume.restrict (Ioo a u), t ≠ s₀ :=
          ae_restrict_of_ae (by simp [ae_iff])
        filter_upwards [hne_s₀] with t ht
        apply Filter.Tendsto.const_smul
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_nhds hlt] with s hs
          simp [cutoffSelection_apply, hlt.le, hs.le]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_lt_nhds hgt] with s hs
          simp [cutoffSelection_apply, not_le.mpr hgt, not_le.mpr hs]
    intro y hy
    rw [← h_at_a, ← h_at_u] at hy
    obtain ⟨s, _, rfl⟩ := intermediate_value_Icc hu.1 hcont.continuousOn hy
    exact riemannLiouvilleIntegral_mem_setValuedRLIntegral
      (isIntegrableSelectionOn_cutoffSelection s hne hcomp hB hIB) (hcut_rl s)

/-- For $\rho \ge 1$ and $u \in [a, b]$, under nonempty compact values, Borel graph, and integrable
boundedness, the set-valued Riemann–Liouville fractional integral equals the closed interval between
the fractional integrals of the lower and upper envelopes:
$${}_a\mathfrak{J}^\rho F(u) = \left[({}_a J^\rho \underline{f})(u),\,
  ({}_a J^\rho \overline{f})(u)\right].$$ -/
theorem setValuedRLIntegral_eq_Icc_of_one_le
    {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    setValuedRLIntegral ρ a b F u =
      Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope F) u)
        (riemannLiouvilleIntegral ρ a (upperEnvelope F) u) := by
  obtain ⟨h, hh_int, hh_bd⟩ := isIntegrablyBoundedOn_iff.mp hIB
  exact setValuedRLIntegral_eq_Icc_of_bound_riemannLiouvilleIntegrable
    (zero_lt_one.trans_le hρ) hu hne hcomp hB hh_int
    (riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hh_int) hh_bd

/-- For $\rho > 0$ and $u \in [a, b]$, under nonempty compact values, Borel graph, and boundedness
of $F$ on $[a, b]$, the set-valued Riemann–Liouville fractional integral equals the closed interval
between the fractional integrals of the lower and upper envelopes:
$${}_a\mathfrak{J}^\rho F(u) = \left[({}_a J^\rho \underline{f})(u),\,
  ({}_a J^\rho \overline{f})(u)\right].$$ -/
theorem setValuedRLIntegral_eq_Icc_of_isBoundedSetValuedOn
    {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) :
    setValuedRLIntegral ρ a b F u =
      Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope F) u)
        (riemannLiouvilleIntegral ρ a (upperEnvelope F) u) := by
  obtain ⟨M, _, hM⟩ := (isBoundedSetValuedOn_iff_exists_abs_le hne).mp hbdd
  have hM_int : IntegrableOn (fun _ ↦ M) (Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hM_rl : RiemannLiouvilleIntegrable ρ a (fun _ ↦ M) u :=
    riemannLiouvilleIntegrable_of_abs_le (M := |M|) hρ hu.1 aestronglyMeasurable_const
      (fun _ _ ↦ le_refl |M|)
  exact setValuedRLIntegral_eq_Icc_of_bound_riemannLiouvilleIntegrable
    hρ hu hne hcomp hB hM_int hM_rl hM

end Papers.arxiv_2512_23584

end


