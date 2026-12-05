module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chugg, Tyron Lardy, Aaditya Ramdas,
   Peter Grünwald, "On admissibility in post-hoc hypothesis testing", arXiv:2508.00770,
   https://arxiv.org/abs/2508.00770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2508_00770.Properties

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# $\mathbf{U}$-Admissibility and Rao–Blackwellization

Classification of $\mathbf{U}$-admissible randomized and binary post-hoc test families and
Rao–Blackwellization for randomized e-variable tests from Chugg, Lardy, Ramdas, and Grünwald
(`arXiv:2508.00770`, Sections 5.1–5.2, Appendices A.11–A.12): Theorems 5.1 and 5.4, Corollary 5.3,
Remark 5.2, and Proposition 5.5 (randomized claim). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Uniformly canonical predicates and single-loss failure of `(C1)`–`(C2)` -/

section UniformlyCanonical

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- Uniform-in-$b$ canonical representation for randomized test families. -/
def IsUniformlyCanonicalRandomized (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ b : ℬ, δ x b = min 1 (eValueOfTest L δ x / L.typeI b)

/-- Definitional expansion of `IsUniformlyCanonicalRandomized`. -/
lemma isUniformlyCanonicalRandomized_def (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    IsUniformlyCanonicalRandomized P L δ =
      ∀ᵐ x ∂P, ∀ b : ℬ, δ x b = min 1 (eValueOfTest L δ x / L.typeI b) := (rfl)

/-- Equivalence characterization of `IsUniformlyCanonicalRandomized`. -/
@[simp] lemma isUniformlyCanonicalRandomized_iff {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} : IsUniformlyCanonicalRandomized P L δ ↔
      ∀ᵐ x ∂P, ∀ b : ℬ, δ x b = min 1 (eValueOfTest L δ x / L.typeI b) := (Iff.rfl)

/-- Uniform canonicity implies pointwise-in-$b$ canonicity for randomized test families. -/
lemma IsUniformlyCanonicalRandomized.isCanonicalRandomized {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (h : IsUniformlyCanonicalRandomized P L δ) : IsCanonicalRandomized P L δ :=
  isCanonicalRandomized_iff.mpr fun b ↦ (isUniformlyCanonicalRandomized_iff.mp h).mono fun _ ↦ (· b)

/-- For countable `ℬ`, uniform and pointwise-in-$b$ canonicity coincide for randomized tests. -/
lemma isUniformlyCanonicalRandomized_iff_isCanonicalRandomized [Countable ℬ] {P : Measure 𝒳}
    {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} :
    IsUniformlyCanonicalRandomized P L δ ↔ IsCanonicalRandomized P L δ :=
  isUniformlyCanonicalRandomized_iff.trans (ae_all_iff.trans isCanonicalRandomized_iff.symm)

/-- `randomizedTestOfE L E` is uniformly canonical when $E \ge 0$ $P$-a.s. and recovered by
`eValueOfTest`. -/
lemma isUniformlyCanonicalRandomized_randomizedTestOfE {P : Measure 𝒳} {L : LossFamily ℬ}
    {E : 𝒳 → ℝ} (hnn : 0 ≤ᵐ[P] E) (heq : eValueOfTest L (randomizedTestOfE L E) =ᵐ[P] E) :
    IsUniformlyCanonicalRandomized P L (randomizedTestOfE L E) :=
  isUniformlyCanonicalRandomized_iff.mpr <| by
    filter_upwards [hnn, heq] with x hx hxeq b; rw [hxeq, randomizedTestOfE_of_nonneg L hx b]

/-- Uniform-in-$b$ canonical representation for binary test families. -/
def IsUniformlyCanonicalBinary (P : Measure 𝒳) (L : LossFamily ℬ) (φ : 𝒳 → ℬ → ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0

/-- Definitional expansion of `IsUniformlyCanonicalBinary`. -/
lemma isUniformlyCanonicalBinary_def (P : Measure 𝒳) (L : LossFamily ℬ) (φ : 𝒳 → ℬ → ℝ) :
    IsUniformlyCanonicalBinary P L φ =
      ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 := (rfl)

/-- Equivalence characterization of `IsUniformlyCanonicalBinary`. -/
@[simp] lemma isUniformlyCanonicalBinary_iff {P : Measure 𝒳} {L : LossFamily ℬ}
    {φ : 𝒳 → ℬ → ℝ} : IsUniformlyCanonicalBinary P L φ ↔
      ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 := (Iff.rfl)

/-- Uniform canonicity implies pointwise-in-$b$ canonicity for binary test families. -/
lemma IsUniformlyCanonicalBinary.isCanonicalBinary {P : Measure 𝒳} {L : LossFamily ℬ}
    {φ : 𝒳 → ℬ → ℝ} (h : IsUniformlyCanonicalBinary P L φ) : IsCanonicalBinary P L φ :=
  isCanonicalBinary_iff.mpr fun b ↦ (isUniformlyCanonicalBinary_iff.mp h).mono fun _ hx ↦ hx b

/-- For countable `ℬ`, uniform and pointwise-in-$b$ canonicity coincide for binary tests. -/
lemma isUniformlyCanonicalBinary_iff_isCanonicalBinary [Countable ℬ] {P : Measure 𝒳}
    {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ} :
    IsUniformlyCanonicalBinary P L φ ↔ IsCanonicalBinary P L φ :=
  isUniformlyCanonicalBinary_iff.trans (ae_all_iff.trans isCanonicalBinary_iff.symm)

/-- `binaryTestOfE L E` is uniformly canonical when recovered by `eValueOfTest`. -/
lemma isUniformlyCanonicalBinary_binaryTestOfE {P : Measure 𝒳} {L : LossFamily ℬ} {E : 𝒳 → ℝ}
    (heq : eValueOfTest L (binaryTestOfE L E) =ᵐ[P] E) :
    IsUniformlyCanonicalBinary P L (binaryTestOfE L E) :=
  isUniformlyCanonicalBinary_iff.mpr <| by
    filter_upwards [heq] with x hxeq b; rw [hxeq, binaryTestOfE_def]

end UniformlyCanonical

section SingleLossFailure

variable {ℬ : Type*} [Preorder ℬ]

/-- Condition `(C1)` fails for any singleton scenario space (Remark 5.2). -/
theorem not_satisfiesC1_of_subsingleton [Subsingleton ℬ] [Nonempty ℬ] (L : LossFamily ℬ) :
    ¬ SatisfiesC1 L := by
  rw [satisfiesC1_def]; intro hC1; obtain ⟨b₀⟩ := ‹Nonempty ℬ›
  obtain ⟨b, _, hlt⟩ := hC1 _ (div_pos (L.typeII_pos b₀) (L.typeI_pos b₀)) b₀
  rw [Subsingleton.elim b b₀] at hlt; exact lt_irrefl _ hlt

/-- Condition `(C2)` fails for any subsingleton scenario space. -/
theorem not_satisfiesC2_of_subsingleton [Subsingleton ℬ] (L : LossFamily ℬ) :
    ¬ SatisfiesC2 L := by
  rw [satisfiesC2_def]; rintro ⟨M, _, _, hdense⟩
  have hss : (lossSpan L).Subsingleton := fun _ hy₁ _ hy₂ ↦ by
    obtain ⟨b₁, rfl⟩ := mem_lossSpan_iff.mp hy₁; obtain ⟨b₂, rfl⟩ := mem_lossSpan_iff.mp hy₂
    rw [Subsingleton.elim b₁ b₂]
  linarith [hss.closure (hdense le_rfl) (hdense (show M ≤ M + 1 by linarith))]

end SingleLossFailure

/-! ### Private measure-theoretic helpers for $\mathbf{U}$-admissibility -/

section PrivateHelpers

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

private lemma typeIIRisk_le_of_ae_le {Q : Measure 𝒳} {L : LossFamily ℬ} {φ δ : 𝒳 → ℬ → ℝ}
    {B : 𝒳 → ℬ} (hle : ∀ᵐ x ∂Q, δ x (B x) ≤ φ x (B x)) :
    typeIIRisk Q L φ B ≤ typeIIRisk Q L δ B :=
  (typeIIRisk_def Q L φ B).symm ▸ (typeIIRisk_def Q L δ B).symm ▸ lintegral_mono_ae
    (hle.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith) (L.typeII_nonneg _)))

private lemma integrable_typeII_sub {Q : Measure 𝒳} [IsFiniteMeasure Q] {L : LossFamily ℬ}
    {δ φ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (hφ : IsTestFamily φ) (b : ℬ) :
    Integrable (fun x ↦ L.typeII b * (δ x b - φ x b)) Q :=
  (((isTestFamily_iff.mp hδ b).integrable Q).sub
    ((isTestFamily_iff.mp hφ b).integrable Q)).const_mul _

private lemma ae_eq_of_isSharp_of_ae_le {P : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hf : IsSharpEVariable f P) (hg : IsEVariable g P) (hle : f ≤ᵐ[P] g) : f =ᵐ[P] g := by
  obtain ⟨hfE, hf1⟩ := isSharpEVariable_iff.mp hf
  have hnn : 0 ≤ᵐ[P] fun x ↦ g x - f x := hle.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hle0 : ∫ x, (g x - f x) ∂P ≤ 0 := by
    rw [integral_sub hg.integrable hfE.integrable, hf1]; linarith [hg.integral_le_one]
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn (hg.integrable.sub hfE.integrable)).mp
    (le_antisymm hle0 (integral_nonneg_of_ae hnn))).mono fun _ hx ↦ (sub_eq_zero.mp hx).symm

private lemma isSharpEVariable_congr_ae {P : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hf : IsSharpEVariable f P) (heq : f =ᵐ[P] g) : IsSharpEVariable g P := by
  rw [isSharpEVariable_iff, isEVariable_iff] at hf ⊢
  exact ⟨⟨hf.1.1.congr heq, hf.1.2.1.trans_eq heq, (integral_congr_ae heq).symm ▸ hf.1.2.2⟩,
    (integral_congr_ae heq).symm ▸ hf.2⟩

private lemma isSimpleTypeIRiskSafe_of_ae_eq_test {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ φ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (hφ : IsSimpleTypeIRiskSafe P L φ)
    (haeq : ∀ᵐ x ∂P, ∀ b : ℬ, δ x b = φ x b) :
    IsSimpleTypeIRiskSafe P L δ ∧ eValueOfTest L δ =ᵐ[P] eValueOfTest L φ := by
  have hφs := isSimpleTypeIRiskSafe_iff.mp hφ
  have hev : eValueENNReal L δ =ᵐ[P] eValueENNReal L φ := haeq.mono fun _ hx ↦ by
    rw [eValueENNReal_def, eValueENNReal_def]; exact iSup_congr fun b ↦ by rw [hx b]
  exact ⟨isSimpleTypeIRiskSafe_iff.mpr ⟨hδ, hφs.2.1.congr hev.symm, by
      rw [typeIRisk_def, lintegral_congr_ae hev, ← typeIRisk_def]; exact hφs.2.2⟩,
    hev.mono fun _ hx ↦ by simp only [eValueOfTest_def, hx]⟩

private lemma pos_measure_lt_of_ae_eq {Q : Measure 𝒳} {f f' g g' : 𝒳 → ℝ}
    (hf : f' =ᵐ[Q] f) (hg : g' =ᵐ[Q] g) (hpos : Q {x | f x < g x} ≠ 0) :
    0 < Q {x | f' x < g' x} :=
  pos_iff_ne_zero.mpr fun h0 ↦ hpos (measure_mono_null (t :=
      {x | f' x < g' x} ∪ {x | f' x ≠ f x} ∪ {x | g' x ≠ g x}) (fun _ hx ↦ by
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_ne_iff] at hnot
    exact not_lt.mpr (hnot.1.2 ▸ hnot.2 ▸ hnot.1.1) hx)
    (measure_union_null (measure_union_null h0 (ae_iff.mp hf)) (ae_iff.mp hg)))

private lemma exists_rat_strip_pos {Q : Measure 𝒳} {f g : 𝒳 → ℝ} {c : ℝ}
    (hpos : 0 < Q ({x | f x < g x} ∩ {x | c < g x})) :
    ∃ q₁ q₂ : ℚ, c < (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧
      0 < Q {x | f x ≤ (q₁ : ℝ) ∧ (q₂ : ℝ) ≤ g x} := by
  by_contra hall; push Not at hall
  exact hpos.ne' (measure_mono_null (t := ⋃ p : {p : ℚ × ℚ // c < (p.1 : ℝ) ∧ p.1 < p.2},
      {x | f x ≤ (p.1.1 : ℝ) ∧ (p.1.2 : ℝ) ≤ g x}) (fun _ ⟨hx1, hx2⟩ ↦ by
    obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (max_lt (mem_ofPred_eq.mp hx2) (mem_ofPred_eq.mp hx1))
    obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn h2
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), lt_of_le_of_lt (le_max_left _ _) h1, Rat.cast_lt.mp h3⟩,
      (lt_of_le_of_lt (le_max_right _ _) h1).le, h4.le⟩) (measure_iUnion_null fun p ↦
    le_antisymm (hall p.1.1 p.1.2 p.2.1 (Rat.cast_lt.mpr p.2.2)) zero_le))

private lemma exists_nat_mul_measureReal_lt {Q : Measure 𝒳} [IsFiniteMeasure Q]
    {S : Set 𝒳} (hS : MeasurableSet S) {f : 𝒳 → ℝ} (hf : Measurable f)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ M : ℕ, c * Q.real (S ∩ {x | (M : ℝ) < f x}) < ε := by
  let T : ℕ → Set 𝒳 := fun M ↦ S ∩ {x | (M : ℝ) < f x}
  have hTiInter : ⋂ M : ℕ, T M = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨M, hM⟩ := exists_nat_gt (f x); not_lt.mpr hM.le (mem_ofPred_eq.mp (mem_iInter.mp hx M).2)
  have htend := tendsto_measure_iInter_atTop
    (fun M ↦ (hS.inter (measurableSet_lt measurable_const hf)).nullMeasurableSet)
    (fun _ _ hmn _ hx ↦ ⟨hx.1, mem_ofPred_eq.mpr
      (lt_of_le_of_lt (Nat.cast_le.mpr hmn) (mem_ofPred_eq.mp hx.2))⟩) ⟨0, measure_ne_top Q (T 0)⟩
  rw [hTiInter, measure_empty] at htend
  have htend_r : Tendsto (fun M ↦ Q.real (T M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
  obtain ⟨M, hM⟩ := (htend_r.eventually (Iio_mem_nhds (div_pos hε hc))).exists
  exact ⟨M, (lt_div_iff₀' hc).mp hM⟩

private lemma mk_ae_eq {P Q : Measure 𝒳} {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} (hQP : Q ≪ P)
    (h : AEMeasurable (eValueENNReal L δ) P) :
    (fun x ↦ (h.mk (eValueENNReal L δ) x).toReal) =ᵐ[Q] eValueOfTest L δ :=
  hQP (h.ae_eq_mk.mono fun _ hx ↦ by simp only [← hx, eValueOfTest_def])

private lemma twoValued_typeIIRisk_lt {Q : Measure 𝒳} [IsFiniteMeasure Q]
    {L : LossFamily ℬ} {δ φ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (hφ : IsTestFamily φ)
    {S₄ : Set 𝒳} (hS4m : MeasurableSet S₄) {E' : 𝒳 → ℝ} (hE'm : Measurable E') (M : ℝ)
    (b₂ b₄ : ℬ) {a₁ a₂ : ℝ}
    (hS4 : a₁ ≤ ∫ x in S₄, L.typeII b₄ * (δ x b₄ - φ x b₄) ∂Q)
    (hAM : a₂ ≤ ∫ x in S₄ᶜ ∩ {x | E' x ≤ M}, L.typeII b₂ * (δ x b₂ - φ x b₂) ∂Q)
    (hTM : L.typeII b₄ * Q.real (S₄ᶜ ∩ {x | M < E' x}) < a₁ + a₂) :
    ∃ B : 𝒳 → ℬ, (∀ [MeasurableSpace ℬ], Measurable B) ∧
      typeIIRisk Q L δ B < typeIIRisk Q L φ B := by
  classical
  let A : Set 𝒳 := S₄ᶜ ∩ {x | E' x ≤ M}; let T : Set 𝒳 := S₄ᶜ ∩ {x | M < E' x}
  have hAm : MeasurableSet A := hS4m.compl.inter (measurableSet_le hE'm measurable_const)
  have hTm : MeasurableSet T := hS4m.compl.inter (measurableSet_lt measurable_const hE'm)
  let B : 𝒳 → ℬ := fun x ↦ if x ∈ A then b₂ else b₄
  refine ⟨B, fun {_} ↦ measurable_const.ite hAm measurable_const, ?_⟩
  let fδ : 𝒳 → ℝ := fun x ↦ L.typeII (B x) * (1 - δ x (B x))
  let fφ : 𝒳 → ℝ := fun x ↦ L.typeII (B x) * (1 - φ x (B x))
  have hint_p : ∀ {ψ : 𝒳 → ℬ → ℝ}, IsTestFamily ψ →
      Integrable (fun x ↦ L.typeII (B x) * (1 - ψ x (B x))) Q := fun {ψ} hψ ↦ by
    have hp : ∀ b, Integrable (fun x ↦ L.typeII b * (1 - ψ x b)) Q := fun b ↦
      ((integrable_const (1 : ℝ)).sub ((isTestFamily_iff.mp hψ b).integrable Q)).const_mul _
    refine (Integrable.piecewise hAm.nullMeasurableSet (hp b₂).integrableOn
      (hp b₄).integrableOn).congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [B, Set.piecewise, hx]
  have hintδ := hint_p hδ; have hintφ := hint_p hφ
  let g : 𝒳 → ℝ := fun x ↦ fφ x - fδ x; have hg_int : Integrable g Q := hintφ.sub hintδ
  have hg_eq : ∀ x, g x = L.typeII (B x) * (δ x (B x) - φ x (B x)) := fun _ ↦ by
    dsimp only [g, fφ, fδ]; ring
  have hS4' : a₁ ≤ ∫ x in S₄, g x ∂Q := hS4.trans_eq <| setIntegral_congr_fun hS4m fun x hx ↦ by
    rw [hg_eq, show B x = b₄ from ite_eq_right_iff.mpr fun h ↦ absurd h fun hA ↦ hA.1 hx]
  have hAM' : a₂ ≤ ∫ x in A, g x ∂Q := hAM.trans_eq <| setIntegral_congr_fun hAm fun x hx ↦ by
    rw [hg_eq, show B x = b₂ from ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hTM' : -(L.typeII b₄ * Q.real T) ≤ ∫ x in T, g x ∂Q :=
    (show -(L.typeII b₄ * Q.real T) = ∫ _ in T, -(L.typeII b₄) ∂Q by
      rw [setIntegral_const, smul_eq_mul]; ring).trans_le <|
    integral_mono_ae (integrable_const _) hg_int.integrableOn
      ((ae_restrict_iff' hTm).mpr (Eventually.of_forall fun x hx ↦ by
        rw [hg_eq, show B x = b₄ from ite_eq_right_iff.mpr fun h ↦ absurd h fun hA ↦
          not_lt.mpr (mem_ofPred_eq.mp hA.2) (mem_ofPred_eq.mp hx.2)]
        have : -1 ≤ δ x b₄ - φ x b₄ := by linarith [hδ.nonneg x b₄, hφ.le_one x b₄]
        nlinarith [L.typeII_nonneg b₄]))
  have hpart : ∫ x, g x ∂Q = (∫ x in S₄, g x ∂Q) + (∫ x in A, g x ∂Q) + (∫ x in T, g x ∂Q) := by
    have huniv : S₄ ∪ A ∪ T = univ := eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ S₄
      · exact Or.inl (Or.inl hx)
      · exact (le_or_gt (E' x) M).elim (fun h ↦ Or.inl (Or.inr ⟨hx, h⟩)) (fun h ↦ Or.inr ⟨hx, h⟩)
    have hd1 : Disjoint (S₄ ∪ A) T := disjoint_left.mpr fun _ ha hb ↦ ha.elim (fun h ↦ hb.1 h)
      fun h ↦ not_lt.mpr (mem_ofPred_eq.mp h.2) (mem_ofPred_eq.mp hb.2)
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union hd1 hTm hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union (show Disjoint S₄ A from disjoint_left.mpr fun _ ha hb ↦ hb.1 ha) hAm
        hg_int.integrableOn hg_int.integrableOn]
  have hlt_int : ∫ x, fδ x ∂Q < ∫ x, fφ x ∂Q := by
    have : ∫ x, g x ∂Q = ∫ x, fφ x ∂Q - ∫ x, fδ x ∂Q := integral_sub hintφ hintδ; linarith
  have hnn : ∀ {ψ : 𝒳 → ℬ → ℝ}, IsTestFamily ψ →
      0 ≤ᵐ[Q] fun x ↦ L.typeII (B x) * (1 - ψ x (B x)) := fun hψ ↦ Eventually.of_forall fun x ↦
    mul_nonneg (L.typeII_nonneg (B x)) (sub_nonneg.mpr (hψ.le_one x (B x)))
  rw [typeIIRisk_def, typeIIRisk_def, ← ofReal_integral_eq_lintegral_ofReal hintδ (hnn hδ),
    ← ofReal_integral_eq_lintegral_ofReal hintφ (hnn hφ)]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt (integral_nonneg_of_ae (hnn hδ)) hlt_int)).mpr hlt_int

private lemma isStrictlyPreferable_all_of_ae_le_of_pos_exists_lt
    [StandardBorelSpace 𝒳] [MeasurableSpace ℬ] [StandardBorelSpace ℬ]
    {P Q : Measure 𝒳} [IsFiniteMeasure Q] {L : LossFamily ℬ}
    (hL2 : Measurable L.typeII) {δ φ : 𝒳 → ℬ → ℝ}
    (hδ : IsTestFamily δ) (hφ : IsTestFamily φ)
    (hδm : Measurable (Function.uncurry δ)) (hφm : Measurable (Function.uncurry φ))
    (hφ_safe : IsSimpleTypeIRiskSafe P L φ)
    (hle : ∀ᵐ x ∂Q, ∀ b : ℬ, δ x b ≤ φ x b)
    (hpos : 0 < Q {x | ∃ b : ℬ, δ x b < φ x b}) :
    IsStrictlyPreferable {P} {Q} L (allAdversaries 𝒳 ℬ) φ δ := by
  classical
  have hne : Nonempty ℬ := by
    by_contra h
    have hempty : {x : 𝒳 | ∃ b : ℬ, δ x b < φ x b} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨b, _⟩ ↦ h ⟨b⟩
    rw [hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨t𝒳, _, _⟩ := StandardBorelSpace.polish (α := 𝒳)
  obtain ⟨tℬ, _, _⟩ := StandardBorelSpace.polish (α := ℬ)
  let R : ℕ → Set (𝒳 × ℬ) := fun k ↦ {p | δ p.1 p.2 < φ p.1 p.2 ∧ L.typeII p.2 ≤ (k : ℝ)}
  have hRm : ∀ k, MeasurableSet (R k) := fun k ↦
    (measurableSet_lt hδm hφm).inter (measurableSet_le (hL2.comp measurable_snd) measurable_const)
  have hunion : {x | ∃ b : ℬ, δ x b < φ x b} = ⋃ k : ℕ, Prod.fst '' R k := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, exists_and_right, exists_eq_right,
      R]
    exact ⟨fun ⟨b, hb⟩ ↦ let ⟨k, hk⟩ := exists_nat_ge (L.typeII b); ⟨k, b, hb, hk⟩,
      fun ⟨_, b, hb, _⟩ ↦ ⟨b, hb⟩⟩
  have hexk : ∃ k : ℕ, 0 < Q (Prod.fst '' R k) := by
    by_contra h; push Not at h; rw [hunion] at hpos
    exact hpos.ne' (measure_iUnion_null fun k ↦ le_antisymm (h k) zero_le)
  obtain ⟨k, hk_pos⟩ := hexk
  obtain ⟨f, hfm, hf_ae⟩ := (hRm k).analyticSet.exists_measurable_ae_uniformization Q
  let A : Set 𝒳 := {x | (x, f x) ∈ R k}
  have hAm : MeasurableSet A := (hRm k).preimage (measurable_id.prodMk hfm)
  have hA_pos : 0 < Q A := pos_iff_ne_zero.mpr fun hA0 ↦ hk_pos.ne' <|
    measure_mono_null (t := A ∪ {x | ¬ (x ∈ Prod.fst '' R k → (x, f x) ∈ R k)})
      (fun x hx ↦ by
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr fun h ↦ hxA (h hx))
      (measure_union_null hA0 (ae_iff.mp hf_ae))
  let b₀ : ℬ := Classical.arbitrary ℬ
  let B : 𝒳 → ℬ := fun x ↦ if x ∈ A then f x else b₀
  have hBm : Measurable B := hfm.ite hAm measurable_const
  let C : ℝ := max (k : ℝ) (L.typeII b₀)
  have hB_le : ∀ x, L.typeII (B x) ≤ C := fun x ↦ by
    dsimp only [B]; split_ifs with hx
    · exact hx.2.trans (le_max_left _ _)
    · exact le_max_right (k : ℝ) (L.typeII b₀)
  have hint_fn : ∀ {ψ : 𝒳 → ℬ → ℝ}, IsTestFamily ψ → Measurable (Function.uncurry ψ) →
      Integrable (fun x ↦ L.typeII (B x) * (1 - ψ x (B x))) Q := fun {ψ} hψ hψm ↦ by
    have hm : Measurable (fun x ↦ L.typeII (B x) * (1 - ψ x (B x))) :=
      (hL2.comp hBm).mul (measurable_const.sub (hψm.comp (measurable_id.prodMk hBm)))
    refine (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ L.typeII (B x) * (1 - ψ x (B x)) :=
      mul_nonneg (L.typeII_nonneg _) (sub_nonneg.mpr (hψ.le_one x (B x)))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (mul_le_of_le_one_right (L.typeII_nonneg _) (by linarith [hψ.nonneg x (B x)])).trans
      (hB_le x)
  have hintφ := hint_fn hφ hφm; have hintδ := hint_fn hδ hδm
  have hle_g : (fun x ↦ L.typeII (B x) * (1 - φ x (B x))) ≤ᵐ[Q]
      fun x ↦ L.typeII (B x) * (1 - δ x (B x)) :=
    hle.mono fun x hx ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hx (B x)) 1) (L.typeII_nonneg _)
  have hlt_pos : 0 < Q {x | L.typeII (B x) * (1 - φ x (B x)) <
      L.typeII (B x) * (1 - δ x (B x))} :=
    lt_of_lt_of_le hA_pos <| measure_mono fun x hx ↦ by
      have hBx : B x = f x := ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [mem_ofPred_eq, hBx]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left hx.1 1) (L.typeII_pos _)
  have hlt_int : ∫ x, L.typeII (B x) * (1 - φ x (B x)) ∂Q <
      ∫ x, L.typeII (B x) * (1 - δ x (B x)) ∂Q := by
    have hnn_sub : 0 ≤ᵐ[Q] fun x ↦
        L.typeII (B x) * (1 - δ x (B x)) - L.typeII (B x) * (1 - φ x (B x)) :=
      hle_g.mono fun _ hx ↦ sub_nonneg.mpr hx
    have hne0 : ∫ x, (L.typeII (B x) * (1 - δ x (B x)) -
        L.typeII (B x) * (1 - φ x (B x))) ∂Q ≠ 0 := fun h0 ↦ hlt_pos.ne' <|
      measure_mono_null (fun x hx ↦ by
        simp only [mem_ofPred_eq, Pi.zero_apply] at hx ⊢; linarith)
        (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae hnn_sub (hintδ.sub hintφ)).mp h0))
    have hpos_sub : 0 < ∫ x, (L.typeII (B x) * (1 - δ x (B x)) -
        L.typeII (B x) * (1 - φ x (B x))) ∂Q :=
      lt_of_le_of_ne (integral_nonneg_of_ae hnn_sub) (Ne.symm hne0)
    rw [integral_sub hintδ hintφ] at hpos_sub
    linarith
  have hnn_φ : 0 ≤ᵐ[Q] fun x ↦ L.typeII (B x) * (1 - φ x (B x)) :=
    Eventually.of_forall fun x ↦ mul_nonneg (L.typeII_nonneg _) (sub_nonneg.mpr (hφ.le_one x (B x)))
  have hnn_δ : 0 ≤ᵐ[Q] fun x ↦ L.typeII (B x) * (1 - δ x (B x)) :=
    Eventually.of_forall fun x ↦ mul_nonneg (L.typeII_nonneg _) (sub_nonneg.mpr (hδ.le_one x (B x)))
  have hlt_risk : typeIIRisk Q L φ B < typeIIRisk Q L δ B := by
    rw [typeIIRisk_def, typeIIRisk_def, ← ofReal_integral_eq_lintegral_ofReal hintφ hnn_φ,
      ← ofReal_integral_eq_lintegral_ofReal hintδ hnn_δ]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt (integral_nonneg_of_ae hnn_φ) hlt_int)).mpr hlt_int
  refine isStrictlyPreferable_iff.mpr ⟨isWeaklyPreferable_iff.mpr
    ⟨isSimpleTypeIRiskSafe_def P L φ ▸ hφ_safe, fun Q' hQ' B' _ ↦ ?_⟩,
    Q, mem_singleton Q, B, mem_allAdversaries_iff.mpr hBm, hlt_risk⟩
  rcases (mem_singleton_iff.mp hQ').symm with rfl
  exact typeIIRisk_le_of_ae_le (hle.mono fun _ hx ↦ hx _)

end PrivateHelpers

/-! ### $\mathbf{U}$-admissibility for randomized test families (Theorem 5.1, Corollary 5.3) -/

section UniversalRandomized

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℬ] [Preorder ℬ]
variable {P Q : Measure 𝒳} {L : LossFamily ℬ}

/-- Sufficient condition for $\mathbf{U}$-admissibility of a randomized test family under `(C1)`. -/
theorem isGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC1 : SatisfiesC1 L) {δ : 𝒳 → ℬ → ℝ}
    (hsafe : IsSimpleTypeIRiskSafe P L δ) (hsharp : IsSharpEVariable (eValueOfTest L δ) P)
    (hcan : IsUniformlyCanonicalRandomized P L δ) :
    IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) δ := by
  refine isGammaAdmissible_iff.mpr ⟨isSimpleTypeIRiskSafe_def P L δ ▸ hsafe, ?_⟩
  rintro ⟨φ, hstr⟩
  obtain ⟨hweak, Q', hQ', B_str, _, hlt_str⟩ := isStrictlyPreferable_iff.mp hstr
  rcases (mem_singleton_iff.mp hQ').symm with rfl
  obtain ⟨hφsafe', hφle⟩ := isWeaklyPreferable_iff.mp hweak
  have hφsafe : IsSimpleTypeIRiskSafe P L φ := (isSimpleTypeIRiskSafe_def P L φ).symm ▸ hφsafe'
  have hδs := isSimpleTypeIRiskSafe_iff.mp hsafe; have hφs := isSimpleTypeIRiskSafe_iff.mp hφsafe
  by_cases hR4 : Q {x | eValueOfTest L φ x < eValueOfTest L δ x} = 0
  · have hle_P : eValueOfTest L δ ≤ᵐ[P] eValueOfTest L φ := by
      rw [Filter.EventuallyLE, ae_iff]; simpa only [not_le] using hPQ hR4
    exact not_lt_of_ge (typeIIRisk_le_of_ae_le (by
      filter_upwards [hQP (ae_eq_of_isSharp_of_ae_le hsharp hφsafe.isEVariable hle_P),
        hQP (isUniformlyCanonicalRandomized_iff.mp hcan),
        hQP hφsafe.ae_eValueENNReal_ne_top] with x hx hcanx hfinφ
      rw [hcanx (B_str x), hx]
      exact le_min (hφs.1.le_one x (B_str x))
        ((le_div_iff₀' (L.typeI_pos (B_str x))).mpr (mul_le_eValueOfTest hfinφ (B_str x))))) hlt_str
  · let Eδ' : 𝒳 → ℝ := fun x ↦ (hδs.2.1.mk (eValueENNReal L δ) x).toReal
    let Eφ' : 𝒳 → ℝ := fun x ↦ (hφs.2.1.mk (eValueENNReal L φ) x).toReal
    have hEφ'm : Measurable Eφ' := hφs.2.1.measurable_mk.ennreal_toReal
    have hEδ'eq : Eδ' =ᵐ[Q] eValueOfTest L δ := mk_ae_eq hQP hδs.2.1
    have hEφ'eq : Eφ' =ᵐ[Q] eValueOfTest L φ := mk_ae_eq hQP hφs.2.1
    obtain ⟨q₁, q₂, hq1_pos, hq12R, hS4pos⟩ := exists_rat_strip_pos (c := 0)
      (lt_of_lt_of_le (pos_measure_lt_of_ae_eq hEφ'eq hEδ'eq hR4) (measure_mono fun x hx ↦
        ⟨hx, mem_ofPred_eq.mpr (lt_of_le_of_lt ENNReal.toReal_nonneg (mem_ofPred_eq.mp hx))⟩))
    let S₄ : Set 𝒳 := {x | Eφ' x ≤ (q₁ : ℝ) ∧ (q₂ : ℝ) ≤ Eδ' x}
    have hS4m : MeasurableSet S₄ := (measurableSet_le hEφ'm measurable_const).inter
      (measurableSet_le measurable_const hδs.2.1.measurable_mk.ennreal_toReal)
    obtain ⟨x₀, hx₀S, hx₀eq, hx₀fin⟩ :
        ∃ x₀ ∈ S₄, Eδ' x₀ = eValueOfTest L δ x₀ ∧ eValueENNReal L δ x₀ ≠ ∞ := by
      by_contra hnone; push Not at hnone
      exact hS4pos.ne' (measure_mono_null
        (fun x hx ↦ mem_ofPred_eq.mpr fun ⟨h1, h2⟩ ↦ h2 (hnone x hx h1))
        (ae_iff.mp (hEδ'eq.and (hQP hsafe.ae_eValueENNReal_ne_top))))
    obtain ⟨b₄, hb₄_lt⟩ := lt_iSup_iff.mp (supTypeILoss_def L ▸
      calc ENNReal.ofReal (q₁ : ℝ) < ENNReal.ofReal (q₂ : ℝ) :=
            (ENNReal.ofReal_lt_ofReal_iff (hq1_pos.trans hq12R)).mpr hq12R
        _ ≤ ENNReal.ofReal (eValueOfTest L δ x₀) := ENNReal.ofReal_le_ofReal (hx₀eq ▸ hx₀S.2)
        _ = eValueENNReal L δ x₀ := by rw [eValueOfTest_def, ENNReal.ofReal_toReal hx₀fin]
        _ ≤ supTypeILoss L := eValueENNReal_le_supTypeILoss hδs.1 x₀)
    set c : ℝ := min 1 ((q₂ : ℝ) / L.typeI b₄) - (q₁ : ℝ) / L.typeI b₄
    have hc_pos : 0 < c := sub_pos.mpr (lt_min ((div_lt_one (L.typeI_pos b₄)).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b₄)).mp hb₄_lt))
      (div_lt_div_of_pos_right hq12R (L.typeI_pos b₄)))
    set Δ₄ : ℝ := L.typeII b₄ * c * Q.real S₄
    have hΔ4_pos : 0 < Δ₄ := mul_pos (mul_pos (L.typeII_pos b₄) hc_pos)
      (ENNReal.toReal_pos hS4pos.ne' (measure_ne_top Q S₄))
    obtain ⟨M, hM_bound⟩ := exists_nat_mul_measureReal_lt (Q := Q) hS4m.compl hEφ'm
      (L.typeII_pos b₄) (by linarith : 0 < Δ₄ / 2)
    set ε : ℝ := Δ₄ / (4 * ((M : ℝ) + 1) * (Q.real univ + 1))
    have hε_pos : 0 < ε := div_pos hΔ4_pos (by positivity)
    obtain ⟨b₂, _, hb₂_lt⟩ := (satisfiesC1_def L ▸ hC1) ε hε_pos b₄
    have hS4_int : Δ₄ ≤ ∫ x in S₄, L.typeII b₄ * (δ x b₄ - φ x b₄) ∂Q :=
      (show Δ₄ = ∫ _ in S₄, (L.typeII b₄ * c) ∂Q by
        rw [setIntegral_const, smul_eq_mul, mul_comm]).trans_le <|
      integral_mono_ae (integrable_const _) (integrable_typeII_sub hδs.1 hφs.1 b₄).integrableOn
        ((ae_restrict_iff' hS4m).mpr (by
          filter_upwards [hEδ'eq, hEφ'eq, hQP (isUniformlyCanonicalRandomized_iff.mp hcan),
            hQP hφsafe.ae_eValueENNReal_ne_top] with x hxδ hxφ hcanx hfinφ hxS
          have hδ_ge : min 1 ((q₂ : ℝ) / L.typeI b₄) ≤ δ x b₄ := hcanx b₄ ▸ min_le_min_left 1
            (div_le_div_of_nonneg_right (hxδ ▸ hxS.2) (L.typeI_nonneg b₄))
          have hφ_le : φ x b₄ ≤ (q₁ : ℝ) / L.typeI b₄ :=
            ((le_div_iff₀' (L.typeI_pos b₄)).mpr (mul_le_eValueOfTest hfinφ b₄)).trans
              (div_le_div_of_nonneg_right (hxφ ▸ hxS.1) (L.typeI_nonneg b₄))
          exact mul_le_mul_of_nonneg_left (by linarith) (L.typeII_nonneg b₄)))
    have hAM_int : -(Δ₄ / 4) ≤ ∫ x in S₄ᶜ ∩ {x | Eφ' x ≤ (M : ℝ)},
        L.typeII b₂ * (δ x b₂ - φ x b₂) ∂Q := by
      have hQle : Q.real (S₄ᶜ ∩ {x | Eφ' x ≤ (M : ℝ)}) ≤ Q.real univ + 1 :=
        (measureReal_mono (μ := Q) (subset_univ _)).trans (by linarith)
      have hprod : ε * ((M : ℝ) + 1) * Q.real (S₄ᶜ ∩ {x | Eφ' x ≤ (M : ℝ)}) ≤ Δ₄ / 4 :=
        (mul_le_mul_of_nonneg_left hQle (by positivity)).trans_eq (by simp only [ε]; field_simp)
      refine (show -(Δ₄ / 4) ≤ ∫ _ in S₄ᶜ ∩ {x | Eφ' x ≤ (M : ℝ)}, -(ε * ((M : ℝ) + 1)) ∂Q by
        rw [setIntegral_const, smul_eq_mul]; linarith).trans <|
        integral_mono_ae (integrable_const _) (integrable_typeII_sub hδs.1 hφs.1 b₂).integrableOn
          ((ae_restrict_iff' (hS4m.compl.inter (measurableSet_le hEφ'm measurable_const))).mpr (by
            filter_upwards [hEφ'eq, hQP hφsafe.ae_eValueENNReal_ne_top] with x hxφ hfinφ hxA
            have hφ_le : φ x b₂ ≤ (M : ℝ) / L.typeI b₂ :=
              ((le_div_iff₀' (L.typeI_pos b₂)).mpr (mul_le_eValueOfTest hfinφ b₂)).trans
                (div_le_div_of_nonneg_right (hxφ ▸ mem_ofPred_eq.mp hxA.2) (L.typeI_nonneg b₂))
            have hmul : L.typeII b₂ * φ x b₂ ≤ ε * ((M : ℝ) + 1) :=
              ((mul_le_mul_of_nonneg_left hφ_le (L.typeII_nonneg b₂)).trans_eq (by ring)).trans
                (mul_le_mul hb₂_lt.le (by linarith) (Nat.cast_nonneg M) hε_pos.le)
            have := mul_nonneg (L.typeII_nonneg b₂) (hδs.1.nonneg x b₂); linarith))
    obtain ⟨B, hBm, hlt_risk⟩ := twoValued_typeIIRisk_lt hδs.1 hφs.1 hS4m hEφ'm (M : ℝ) b₂ b₄
      hS4_int hAM_int (by linarith)
    exact not_lt_of_ge (hφle Q (mem_singleton Q) B (mem_allAdversaries_iff.mpr hBm)) hlt_risk

/-- Any $\mathbf{U}$-admissible jointly measurable randomized test family on standard Borel spaces
is uniformly canonical. -/
theorem isUniformlyCanonicalRandomized_of_isGammaAdmissible_all
    [StandardBorelSpace 𝒳] [StandardBorelSpace ℬ] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {δ : 𝒳 → ℬ → ℝ} (hδm : Measurable (Function.uncurry δ))
    (hadm : IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) δ) :
    IsUniformlyCanonicalRandomized P L δ := by
  have hsafe : IsSimpleTypeIRiskSafe P L δ :=
    (isSimpleTypeIRiskSafe_def P L δ).symm ▸ (isGammaAdmissible_iff.mp hadm).1
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let E' : 𝒳 → ℝ := fun x ↦ (hs.2.1.mk (eValueENNReal L δ) x).toReal
  have hE'm : Measurable E' := hs.2.1.measurable_mk.ennreal_toReal
  have hE'nn : ∀ x, 0 ≤ E' x := fun _ ↦ ENNReal.toReal_nonneg
  have hE'eq : E' =ᵐ[P] eValueOfTest L δ := mk_ae_eq Measure.AbsolutelyContinuous.rfl hs.2.1
  have hE'_evar : IsEVariable E' P := isEVariable_iff.mpr
    ⟨hsafe.isEVariable.integrable.congr hE'eq.symm, Eventually.of_forall hE'nn,
      (integral_congr_ae hE'eq).trans_le hsafe.isEVariable.integral_le_one⟩
  let φ : 𝒳 → ℬ → ℝ := randomizedTestOfE L E'
  have hφ_safe : IsSimpleTypeIRiskSafe P L φ :=
    isSimpleTypeIRiskSafe_randomizedTestOfE L hE'm hE'nn hE'_evar
  have hφm : Measurable (Function.uncurry φ) := by
    have heq : Function.uncurry φ = fun p : 𝒳 × ℬ ↦ min 1 (max 0 (E' p.1) / L.typeI p.2) :=
      funext fun p ↦ randomizedTestOfE_def L E' p.1 p.2
    rw [heq]
    exact measurable_const.min
      ((measurable_const.max (hE'm.comp measurable_fst)).div (hL1.comp measurable_snd))
  have hle_P : ∀ᵐ x ∂P, ∀ b : ℬ, δ x b ≤ φ x b := by
    filter_upwards [hE'eq, hsafe.ae_eValueENNReal_ne_top] with x hx hfin b
    rw [show φ x b = min 1 (E' x / L.typeI b) from randomizedTestOfE_of_nonneg L (hE'nn x) b, hx]
    exact le_min (hs.1.le_one x b) ((le_div_iff₀' (L.typeI_pos b)).mpr (mul_le_eValueOfTest hfin b))
  by_contra hnot
  have hPpos : P {x | ∃ b : ℬ, δ x b < φ x b} ≠ 0 := fun h0 ↦ hnot <|
    isUniformlyCanonicalRandomized_iff.mpr <| by
      have hnl_ae : ∀ᵐ x ∂P, ¬ ∃ b : ℬ, δ x b < φ x b := by
        rw [ae_iff]; simpa only [not_not] using h0
      filter_upwards [hE'eq, hle_P, hnl_ae] with x hx hle hnl b
      have hφx : φ x b = min 1 (eValueOfTest L δ x / L.typeI b) := by
        rw [show φ x b = min 1 (E' x / L.typeI b) from randomizedTestOfE_of_nonneg L (hE'nn x) b,
          hx]
      exact le_antisymm (hφx ▸ hle b) (hφx ▸ not_lt.mp fun hlt ↦ hnl ⟨b, hlt⟩)
  have hQpos : 0 < Q {x | ∃ b : ℬ, δ x b < φ x b} :=
    pos_iff_ne_zero.mpr fun hQ0 ↦ hPpos (hPQ hQ0)
  exact (isGammaAdmissible_iff.mp hadm).2 ⟨φ,
    isStrictlyPreferable_all_of_ae_le_of_pos_exists_lt hL2 hs.1
      (isTestFamily_randomizedTestOfE L hE'm) hδm hφm hφ_safe (hQP hle_P) hQpos⟩

/-- Characterization of $\mathbf{U}$-admissible jointly measurable randomized test families under
`(C1)` on standard Borel spaces. -/
theorem isGammaAdmissible_all_iff [StandardBorelSpace 𝒳] [StandardBorelSpace ℬ]
    [IsProbabilityMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hL : HasLossGtOne L) (hC1 : SatisfiesC1 L)
    (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {δ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L δ)
    (hδm : Measurable (Function.uncurry δ)) :
    IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) δ ↔
      IsSharpEVariable (eValueOfTest L δ) P ∧ IsUniformlyCanonicalRandomized P L δ :=
  ⟨fun h ↦ ⟨isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ hQP hL
      constAdversaries_subset_allAdversaries h,
    isUniformlyCanonicalRandomized_of_isGammaAdmissible_all hPQ hQP hL1 hL2 hδm h⟩,
  fun ⟨h1, h2⟩ ↦ isGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC1 hsafe h1 h2⟩

/-- Characterization of $\mathbf{U}$-admissible randomized test families under `(C1)` for
countable `ℬ`. -/
theorem isGammaAdmissible_all_iff_of_countable [Countable ℬ] [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L) (hC1 : SatisfiesC1 L)
    {δ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L δ) :
    IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) δ ↔
      IsSharpEVariable (eValueOfTest L δ) P ∧ IsCanonicalRandomized P L δ :=
  ⟨fun h ↦ ⟨isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ hQP hL
      constAdversaries_subset_allAdversaries h,
    isCanonicalRandomized_of_isGammaAdmissible hPQ hQP constAdversaries_subset_allAdversaries h⟩,
  fun ⟨h1, h2⟩ ↦ isGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC1 hsafe h1
    (isUniformlyCanonicalRandomized_iff_isCanonicalRandomized.mpr h2)⟩

/-- Characterization of $\mathbf{U}$-admissibility for `randomizedTestOfE L E` under `(C1)`. -/
theorem isGammaAdmissible_all_randomizedTestOfE_iff [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L) (hC1 : SatisfiesC1 L)
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hnn : ∀ x, 0 ≤ E x) (hE : IsEVariable E P) :
    IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) (randomizedTestOfE L E) ↔
      IsSharpEVariable E P ∧ ∀ᵐ x ∂P, ENNReal.ofReal (E x) ≤ supTypeILoss L :=
  ⟨fun h ↦ ⟨isSharpEVariable_congr_ae (isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ
      hQP hL constAdversaries_subset_allAdversaries h)
      (eValueOfTest_randomizedTestOfE_ae_eq_of_isGammaAdmissible hPQ hQP hL
        constAdversaries_subset_allAdversaries hnn hE h),
    ae_le_supTypeILoss_of_isGammaAdmissible_randomizedTestOfE hPQ hQP hL
      constAdversaries_subset_allAdversaries hnn hE h⟩,
  fun ⟨hs, hsup⟩ ↦ let heq := eValueOfTest_randomizedTestOfE_ae_eq (Eventually.of_forall hnn) hsup
    isGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC1
      (isSimpleTypeIRiskSafe_randomizedTestOfE L hEm hnn hE) (isSharpEVariable_congr_ae hs
        heq.symm) (isUniformlyCanonicalRandomized_randomizedTestOfE (Eventually.of_forall hnn) heq)⟩

/-- Any randomized test family agreeing uniformly $P$-a.e. with `randomizedTestOfE L E` for a
measurable nonnegative sharp e-variable $E \le \sup_b L_b(0, 1)$ is $\mathbf{U}$-admissible. -/
theorem isGammaAdmissible_all_of_ae_eq_randomizedTestOfE [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC1 : SatisfiesC1 L) {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ)
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hnn : ∀ x, 0 ≤ E x) (hsharp : IsSharpEVariable E P)
    (hsup : ∀ᵐ x ∂P, ENNReal.ofReal (E x) ≤ supTypeILoss L)
    (haeq : ∀ᵐ x ∂P, ∀ b : ℬ, δ x b = randomizedTestOfE L E x b) :
    IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) δ := by
  obtain ⟨hsafe, h1⟩ := isSimpleTypeIRiskSafe_of_ae_eq_test hδ
    (isSimpleTypeIRiskSafe_randomizedTestOfE L hEm hnn (isSharpEVariable_iff.mp hsharp).1) haeq
  have hEeq := h1.trans (eValueOfTest_randomizedTestOfE_ae_eq (Eventually.of_forall hnn) hsup)
  exact isGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC1 hsafe
    (isSharpEVariable_congr_ae hsharp hEeq.symm) (isUniformlyCanonicalRandomized_iff.mpr <| by
      filter_upwards [haeq, hEeq] with x hx hxe b
      rw [hx b, hxe, randomizedTestOfE_of_nonneg L (hnn x) b])

/-- Under `(C1)` on standard Borel spaces, a jointly measurable randomized test family is
$\mathbf{U}$-admissible iff it agrees uniformly $P$-a.e. with `randomizedTestOfE L E` for a
measurable nonnegative sharp e-variable $E \le \sup_b L_b(0, 1)$. -/
theorem isGammaAdmissible_all_iff_exists_sharp_eVariable [StandardBorelSpace 𝒳]
    [StandardBorelSpace ℬ] [IsProbabilityMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q)
    (hQP : Q ≪ P) (hL : HasLossGtOne L) (hC1 : SatisfiesC1 L)
    (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (hδm : Measurable (Function.uncurry δ)) :
    IsGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) δ ↔
      ∃ E : 𝒳 → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧ IsSharpEVariable E P ∧
        (∀ᵐ x ∂P, ENNReal.ofReal (E x) ≤ supTypeILoss L) ∧
        ∀ᵐ x ∂P, ∀ b : ℬ, δ x b = randomizedTestOfE L E x b := by
  refine ⟨fun hadm ↦ ?_, fun ⟨E, hEm, hnn, hsharp, hsup, haeq⟩ ↦
    isGammaAdmissible_all_of_ae_eq_randomizedTestOfE hPQ hQP hC1 hδ hEm hnn hsharp hsup haeq⟩
  have hsafe : IsSimpleTypeIRiskSafe P L δ :=
    (isSimpleTypeIRiskSafe_def P L δ).symm ▸ (isGammaAdmissible_iff.mp hadm).1
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let E : 𝒳 → ℝ := fun x ↦ (hs.2.1.mk (eValueENNReal L δ) x).toReal
  have hEeq : eValueOfTest L δ =ᵐ[P] E := (mk_ae_eq Measure.AbsolutelyContinuous.rfl hs.2.1).symm
  have hcan := isUniformlyCanonicalRandomized_of_isGammaAdmissible_all hPQ hQP hL1 hL2 hδm hadm
  refine ⟨E, hs.2.1.measurable_mk.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    isSharpEVariable_congr_ae (isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ hQP hL
      constAdversaries_subset_allAdversaries hadm) hEeq, ?_, ?_⟩
  · filter_upwards [hEeq, hsafe.ae_eValueENNReal_ne_top] with x hx hfin
    exact (by rw [← hx, eValueOfTest_def, ENNReal.ofReal_toReal hfin] :
      ENNReal.ofReal (E x) = eValueENNReal L δ x) ▸ eValueENNReal_le_supTypeILoss hδ x
  · filter_upwards [isUniformlyCanonicalRandomized_iff.mp hcan, hEeq] with x hx hxe b
    rw [hx b, hxe, randomizedTestOfE_of_nonneg L (E := E) ENNReal.toReal_nonneg b]

end UniversalRandomized

/-! ### $\mathbf{U}$-admissibility for binary test families (Theorem 5.4 and Corollary) -/

section UniversalBinary

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℬ] [Preorder ℬ]
variable {P Q : Measure 𝒳} {L : LossFamily ℬ}

/-- Sufficient condition for binary $\mathbf{U}$-admissibility under `(C2)`. -/
theorem isBinaryGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC2 : SatisfiesC2 L) {φ : 𝒳 → ℬ → ℝ}
    (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hsharp : IsSharpEVariable (eValueOfTest L φ) P) (hcan : IsUniformlyCanonicalBinary P L φ) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ := by
  refine isBinaryGammaAdmissible_iff.mpr ⟨hbin, isSimpleTypeIRiskSafe_def P L φ ▸ hsafe, ?_⟩
  rintro ⟨ψ, hψbin, hstr⟩
  obtain ⟨hweak, Q', hQ', B_str, _, hlt_str⟩ := isStrictlyPreferable_iff.mp hstr
  rcases (mem_singleton_iff.mp hQ').symm with rfl
  obtain ⟨hψsafe', hψle⟩ := isWeaklyPreferable_iff.mp hweak
  have hψsafe : IsSimpleTypeIRiskSafe P L ψ := (isSimpleTypeIRiskSafe_def P L ψ).symm ▸ hψsafe'
  have hφs := isSimpleTypeIRiskSafe_iff.mp hsafe; have hψs := isSimpleTypeIRiskSafe_iff.mp hψsafe
  by_cases hR4 : Q {x | eValueOfTest L ψ x < eValueOfTest L φ x} = 0
  · have hle_P : eValueOfTest L φ ≤ᵐ[P] eValueOfTest L ψ := by
      rw [Filter.EventuallyLE, ae_iff]; simpa only [not_le] using hPQ hR4
    exact not_lt_of_ge (typeIIRisk_le_of_ae_le (by
      filter_upwards [hQP (ae_eq_of_isSharp_of_ae_le hsharp hψsafe.isEVariable hle_P),
        hQP (isUniformlyCanonicalBinary_iff.mp hcan),
        hQP hψsafe.ae_eValueENNReal_ne_top] with x hx hcanx hfinψ
      rw [hcanx (B_str x)]; split_ifs with hle
      · exact hψs.1.le_one x (B_str x)
      · rcases hψbin.zero_or_one x (B_str x) with h0 | h1
        · rw [h0]
        · have := mul_le_eValueOfTest hfinψ (B_str x); rw [h1, mul_one, ← hx] at this
          exact absurd this hle)) hlt_str
  · obtain ⟨M, _, hM_sub, hM_dense⟩ := satisfiesC2_def L ▸ hC2
    let Eφ' : 𝒳 → ℝ := fun x ↦ (hφs.2.1.mk (eValueENNReal L φ) x).toReal
    let Eψ' : 𝒳 → ℝ := fun x ↦ (hψs.2.1.mk (eValueENNReal L ψ) x).toReal
    have hEφ'm : Measurable Eφ' := hφs.2.1.measurable_mk.ennreal_toReal
    have hEψ'm : Measurable Eψ' := hψs.2.1.measurable_mk.ennreal_toReal
    have hEφ'eq : Eφ' =ᵐ[Q] eValueOfTest L φ := mk_ae_eq hQP hφs.2.1
    have hEψ'eq : Eψ' =ᵐ[Q] eValueOfTest L ψ := mk_ae_eq hQP hψs.2.1
    let R₄ : Set 𝒳 := {x | Eψ' x < Eφ' x}
    have hR4pos : 0 < Q R₄ := pos_measure_lt_of_ae_eq hEψ'eq hEφ'eq hR4
    have hstep : ∃ S₄ : Set 𝒳, MeasurableSet S₄ ∧ 0 < Q S₄ ∧
        ∃ b₄ : ℬ, ∀ᵐ x ∂(Q.restrict S₄), ψ x b₄ = 0 ∧ φ x b₄ = 1 := by
      by_cases hgtM : 0 < Q (R₄ ∩ {x | M < Eφ' x})
      · obtain ⟨q₁, q₂, hMq1, hq12R, hS4pos⟩ := exists_rat_strip_pos hgtM
        let S₄ : Set 𝒳 := {x | Eψ' x ≤ (q₁ : ℝ) ∧ (q₂ : ℝ) ≤ Eφ' x}
        have hS4m : MeasurableSet S₄ :=
          (measurableSet_le hEψ'm measurable_const).inter (measurableSet_le measurable_const hEφ'm)
        obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp
          (hM_dense (show M ≤ ((q₁ : ℝ) + (q₂ : ℝ)) / 2 by linarith))
          (((q₂ : ℝ) - (q₁ : ℝ)) / 2) (by linarith)
        obtain ⟨b₄, rfl⟩ := mem_lossSpan_iff.mp hy_mem; rw [Real.dist_eq, abs_lt] at hy_dist
        refine ⟨S₄, hS4m, hS4pos, b₄, (ae_restrict_iff' hS4m).mpr ?_⟩
        filter_upwards [hEφ'eq, hEψ'eq, hQP (isUniformlyCanonicalBinary_iff.mp hcan),
          hQP hψsafe.ae_eValueENNReal_ne_top] with x hxφ hxψ hcanx hfinψ hxS
        refine ⟨(hψbin.zero_or_one x b₄).resolve_right fun h1 ↦ ?_,
          by rw [hcanx b₄, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hxS.2, hxφ]) h]⟩
        have := mul_le_eValueOfTest hfinψ b₄; rw [h1, mul_one, ← hxψ] at this; linarith [hxS.1]
      · let S₄ : Set 𝒳 := R₄ ∩ {x | Eφ' x ≤ M}
        have hS4m : MeasurableSet S₄ :=
          (measurableSet_lt hEψ'm hEφ'm).inter (measurableSet_le hEφ'm measurable_const)
        have hS4pos : 0 < Q S₄ := lt_of_lt_of_le hR4pos <| by
          have hle := (measure_mono (μ := Q) (t := S₄ ∪ (R₄ ∩ {x | M < Eφ' x})) fun x hx ↦
            (le_or_gt (Eφ' x) M).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)).trans
            (measure_union_le _ _)
          rwa [le_antisymm (not_lt.mp hgtM) zero_le, add_zero] at hle
        have hae_M : ∀ᵐ x ∂(Q.restrict S₄),
            eValueOfTest L φ x = M ∧ eValueOfTest L ψ x < M ∧ ∃ b : ℬ, L.typeI b = M := by
          rw [ae_restrict_iff' hS4m]
          filter_upwards [hEφ'eq, hEψ'eq, hQP hsafe.ae_eValueENNReal_ne_top] with
            x hxφ hxψ hfinφ hxS
          have h1 : Eψ' x < Eφ' x := mem_ofPred_eq.mp hxS.1
          have h2 : Eφ' x ≤ M := mem_ofPred_eq.mp hxS.2
          have hpos : 0 < eValueENNReal L φ x := by
            rw [← ENNReal.ofReal_toReal hfinφ, ← eValueOfTest_def]
            exact ENNReal.ofReal_pos.mpr (by linarith [eValueOfTest_nonneg L ψ x])
          obtain ⟨b, hb⟩ := lt_iSup_iff.mp (eValueENNReal_def L φ x ▸ hpos)
          have hφ1 := (hbin.zero_or_one x b).resolve_left fun h0 ↦ by
            have := ENNReal.ofReal_pos.mp hb; simp [h0] at this
          have hMle : M ≤ L.typeI b := hM_sub (mem_lossSpan_iff.mpr ⟨b, rfl⟩)
          have hble := mul_le_eValueOfTest hfinφ b; rw [hφ1, mul_one] at hble
          exact ⟨le_antisymm (hxφ ▸ h2) (hMle.trans hble), by linarith,
            ⟨b, le_antisymm (hble.trans (hxφ ▸ h2)) hMle⟩⟩
        obtain ⟨b₄, hb₄M⟩ : ∃ b₄ : ℬ, L.typeI b₄ = M := by
          by_contra hnone; have h0 : (Q.restrict S₄) univ = 0 := by
            simpa using ae_iff.mp (hae_M.mono fun _ h ↦ hnone h.2.2)
          exact hS4pos.ne' (Measure.restrict_apply_univ S₄ ▸ h0)
        refine ⟨S₄, hS4m, hS4pos, b₄, ?_⟩
        filter_upwards [hae_M, ae_restrict_of_ae (hQP (isUniformlyCanonicalBinary_iff.mp hcan)),
          ae_restrict_of_ae (hQP hψsafe.ae_eValueENNReal_ne_top)] with x ⟨hφM, hψM, _⟩ hcanx hfinψ
        refine ⟨(hψbin.zero_or_one x b₄).resolve_right fun h1 ↦ ?_,
          by rw [hcanx b₄, ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hb₄M, hφM]) h]⟩
        have := mul_le_eValueOfTest hfinψ b₄; rw [h1, mul_one, hb₄M] at this; linarith
    obtain ⟨S₄, hS4m, hS4pos, b₄, hS4_ae⟩ := hstep; set Δ₄ : ℝ := L.typeII b₄ * Q.real S₄
    have hΔ4_pos : 0 < Δ₄ :=
      mul_pos (L.typeII_pos b₄) (ENNReal.toReal_pos hS4pos.ne' (measure_ne_top Q S₄))
    obtain ⟨K, hK_bound⟩ :=
      exists_nat_mul_measureReal_lt (Q := Q) hS4m.compl hEψ'm (L.typeII_pos b₄) hΔ4_pos
    obtain ⟨b₂, hb₂_lt⟩ := lt_iSup_iff.mp (supTypeILoss_def L ▸ hC2.supTypeILoss_eq_top.symm ▸
      ENNReal.ofReal_lt_top (r := (K : ℝ)))
    have hK_lt_b2 := (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b₂)).mp hb₂_lt
    have hS4_int : Δ₄ ≤ ∫ x in S₄, L.typeII b₄ * (φ x b₄ - ψ x b₄) ∂Q :=
      (show Δ₄ = ∫ _ in S₄, _ ∂Q by rw [setIntegral_const, smul_eq_mul, mul_comm]).trans_le <|
        integral_mono_ae (integrable_const _) (integrable_typeII_sub hφs.1 hψs.1 b₄).integrableOn
          (hS4_ae.mono fun _ ⟨h0, h1⟩ ↦ by dsimp; rw [h1, h0]; simp)
    have hAK_int : 0 ≤ ∫ x in S₄ᶜ ∩ {x | Eψ' x ≤ (K : ℝ)}, L.typeII b₂ * (φ x b₂ - ψ x b₂) ∂Q :=
      integral_nonneg_of_ae ((ae_restrict_iff'
        (hS4m.compl.inter (measurableSet_le hEψ'm measurable_const))).mpr (by
          filter_upwards [hEψ'eq, hQP hψsafe.ae_eValueENNReal_ne_top] with x hxψ hfinψ hxA
          have hψ0 : ψ x b₂ = 0 := (hψbin.zero_or_one x b₂).resolve_right fun h1 ↦ by
            have := mul_le_eValueOfTest hfinψ b₂
            rw [h1, mul_one, ← hxψ] at this; linarith [mem_ofPred_eq.mp hxA.2]
          rw [hψ0, sub_zero]; exact mul_nonneg (L.typeII_nonneg b₂) (hφs.1.nonneg x b₂)))
    obtain ⟨B, hBm, hlt_risk⟩ := twoValued_typeIIRisk_lt hφs.1 hψs.1 hS4m hEψ'm (K : ℝ) b₂ b₄
      hS4_int hAK_int (by linarith)
    exact not_lt_of_ge (hψle Q (mem_singleton Q) B (mem_allAdversaries_iff.mpr hBm)) hlt_risk

/-- Any binary $\mathbf{U}$-admissible jointly measurable test family on standard Borel spaces is
uniformly canonical. -/
theorem isUniformlyCanonicalBinary_of_isBinaryGammaAdmissible_all
    [StandardBorelSpace 𝒳] [StandardBorelSpace ℬ] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {φ : 𝒳 → ℬ → ℝ} (hφm : Measurable (Function.uncurry φ))
    (hadm : IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ) :
    IsUniformlyCanonicalBinary P L φ := by
  classical
  obtain ⟨hbin, hsafe', hno⟩ := isBinaryGammaAdmissible_iff.mp hadm
  have hsafe : IsSimpleTypeIRiskSafe P L φ := (isSimpleTypeIRiskSafe_def P L φ).symm ▸ hsafe'
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let E' : 𝒳 → ℝ := fun x ↦ (hs.2.1.mk (eValueENNReal L φ) x).toReal
  have hE'm : Measurable E' := hs.2.1.measurable_mk.ennreal_toReal
  have hE'eq : E' =ᵐ[P] eValueOfTest L φ := mk_ae_eq Measure.AbsolutelyContinuous.rfl hs.2.1
  have hE'_evar : IsEVariable E' P := isEVariable_iff.mpr
    ⟨hsafe.isEVariable.integrable.congr hE'eq.symm,
      Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg,
      (integral_congr_ae hE'eq).trans_le hsafe.isEVariable.integral_le_one⟩
  let ψ : 𝒳 → ℬ → ℝ := binaryTestOfE L E'
  have hψ_bin : IsBinaryTestFamily ψ := isBinaryTestFamily_binaryTestOfE L hE'm
  have hψ_safe : IsSimpleTypeIRiskSafe P L ψ := isSimpleTypeIRiskSafe_binaryTestOfE L hE'm hE'_evar
  have hψm : Measurable (Function.uncurry ψ) := by
    have heq : Function.uncurry ψ = fun p : 𝒳 × ℬ ↦ if L.typeI p.2 ≤ E' p.1 then (1 : ℝ) else 0 :=
      funext fun p ↦ binaryTestOfE_def L E' p.1 p.2
    rw [heq]
    exact measurable_const.ite (measurableSet_le (hL1.comp measurable_snd)
      (hE'm.comp measurable_fst)) measurable_const
  have hle_P : ∀ᵐ x ∂P, ∀ b : ℬ, φ x b ≤ ψ x b := by
    filter_upwards [hE'eq, hsafe.ae_eValueENNReal_ne_top] with x hx hfin b
    rw [show ψ x b = if L.typeI b ≤ E' x then 1 else 0 from binaryTestOfE_def L E' x b]
    split_ifs with hle
    · exact hs.1.le_one x b
    · rcases hbin.zero_or_one x b with h0 | h1
      · rw [h0]
      · have hmul := mul_le_eValueOfTest hfin b
        rw [h1, mul_one, ← hx] at hmul
        exact absurd hmul hle
  by_contra hnot
  have hPpos : P {x | ∃ b : ℬ, φ x b < ψ x b} ≠ 0 := fun h0 ↦ hnot <|
    isUniformlyCanonicalBinary_iff.mpr <| by
      have hnl_ae : ∀ᵐ x ∂P, ¬ ∃ b : ℬ, φ x b < ψ x b := by
        rw [ae_iff]; simpa only [not_not] using h0
      filter_upwards [hE'eq, hle_P, hnl_ae] with x hx hle hnl b
      have hψx : ψ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 := by
        rw [show ψ x b = if L.typeI b ≤ E' x then 1 else 0 from binaryTestOfE_def L E' x b, hx]
      exact le_antisymm (hψx ▸ hle b) (hψx ▸ not_lt.mp fun hlt ↦ hnl ⟨b, hlt⟩)
  have hQpos : 0 < Q {x | ∃ b : ℬ, φ x b < ψ x b} :=
    pos_iff_ne_zero.mpr fun hQ0 ↦ hPpos (hPQ hQ0)
  exact hno ⟨ψ, hψ_bin, isStrictlyPreferable_all_of_ae_le_of_pos_exists_lt hL2 hs.1
    hψ_bin.isTestFamily hφm hψm hψ_safe (hQP hle_P) hQpos⟩

/-- Characterization of binary $\mathbf{U}$-admissible jointly measurable test families under
`(C2)` on standard Borel spaces. -/
theorem isBinaryGammaAdmissible_all_iff [StandardBorelSpace 𝒳] [StandardBorelSpace ℬ]
    [IsProbabilityMeasure P] [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hC2 : SatisfiesC2 L) (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hφm : Measurable (Function.uncurry φ)) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ ↔
      IsSharpEVariable (eValueOfTest L φ) P ∧ IsUniformlyCanonicalBinary P L φ :=
  ⟨fun h ↦ ⟨isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hC2.hasLossGtOne
      constAdversaries_subset_allAdversaries h,
    isUniformlyCanonicalBinary_of_isBinaryGammaAdmissible_all hPQ hQP hL1 hL2 hφm h⟩,
  fun ⟨h1, h2⟩ ↦ isBinaryGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC2 hbin
    hsafe h1 h2⟩

/-- Binary $\mathbf{U}$-admissibility under `(C2)` for countable `ℬ`. -/
theorem isBinaryGammaAdmissible_all_iff_of_countable [Countable ℬ] [IsProbabilityMeasure P]
    [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC2 : SatisfiesC2 L)
    {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ ↔
      IsSharpEVariable (eValueOfTest L φ) P ∧ IsCanonicalBinary P L φ :=
  ⟨fun h ↦ ⟨isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hC2.hasLossGtOne
      constAdversaries_subset_allAdversaries h,
    isCanonicalBinary_of_isBinaryGammaAdmissible hPQ hQP constAdversaries_subset_allAdversaries h⟩,
  fun ⟨h1, h2⟩ ↦ isBinaryGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC2 hbin
    hsafe h1 (isUniformlyCanonicalBinary_iff_isCanonicalBinary.mpr h2)⟩

/-- Characterization of binary $\mathbf{U}$-admissibility for `binaryTestOfE L E` under `(C2)`
using left-closure compatibility. -/
theorem isBinaryGammaAdmissible_all_binaryTestOfE_iff [IsProbabilityMeasure P] [IsAtomless P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC2 : SatisfiesC2 L)
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hE : IsEVariable E P) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) (binaryTestOfE L E) ↔
      IsSharpEVariable E P ∧ IsLeftClosureCompatible P L E :=
  ⟨fun h ↦ ⟨isSharpEVariable_congr_ae (isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible
      hPQ hQP hC2.hasLossGtOne constAdversaries_subset_allAdversaries h)
      (eValueOfTest_binaryTestOfE_ae_eq_of_isBinaryGammaAdmissible hPQ hQP hC2.hasLossGtOne
        constAdversaries_subset_allAdversaries hE h),
    isLeftClosureCompatible_of_isBinaryGammaAdmissible_binaryTestOfE hPQ hQP hC2.hasLossGtOne
      constAdversaries_subset_allAdversaries hE h⟩,
  fun ⟨hsharp, hcompat⟩ ↦
    let heq := eValueOfTest_binaryTestOfE_ae_eq_of_isLeftClosureCompatible hE hcompat
    isBinaryGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC2
      (isBinaryTestFamily_binaryTestOfE L hEm) (isSimpleTypeIRiskSafe_binaryTestOfE L hEm hE)
      (isSharpEVariable_congr_ae hsharp heq.symm) (isUniformlyCanonicalBinary_binaryTestOfE heq)⟩

/-- Closed-loss-span characterization of binary $\mathbf{U}$-admissibility for `binaryTestOfE`. -/
theorem isBinaryGammaAdmissible_all_binaryTestOfE_iff_of_isClosed [IsProbabilityMeasure P]
    [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC2 : SatisfiesC2 L)
    (hclosed : IsClosed (lossSpan L)) {E : 𝒳 → ℝ} (hEm : Measurable E) (hE : IsEVariable E P) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) (binaryTestOfE L E) ↔
      IsSharpEVariable E P ∧ IsCompatible P L E :=
  (isBinaryGammaAdmissible_all_binaryTestOfE_iff hPQ hQP hC2 hEm hE).trans
    (and_congr_right fun _ ↦ isLeftClosureCompatible_iff_isCompatible hclosed)

/-- Any binary test family agreeing uniformly $P$-a.e. with `binaryTestOfE L E` for a measurable
sharp left-closure compatible e-variable $E$ is binary $\mathbf{U}$-admissible under `(C2)`. -/
theorem isBinaryGammaAdmissible_all_of_ae_eq_binaryTestOfE [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC2 : SatisfiesC2 L) {φ : 𝒳 → ℬ → ℝ}
    (hbin : IsBinaryTestFamily φ) {E : 𝒳 → ℝ} (hEm : Measurable E) (hsharp : IsSharpEVariable E P)
    (hcompat : IsLeftClosureCompatible P L E)
    (haeq : ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = binaryTestOfE L E x b) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ := by
  have hE := (isSharpEVariable_iff.mp hsharp).1
  obtain ⟨hsafe, h1⟩ := isSimpleTypeIRiskSafe_of_ae_eq_test hbin.isTestFamily
    (isSimpleTypeIRiskSafe_binaryTestOfE L hEm hE) haeq
  have hEeq := h1.trans (eValueOfTest_binaryTestOfE_ae_eq_of_isLeftClosureCompatible hE hcompat)
  exact isBinaryGammaAdmissible_all_of_isSharp_of_isUniformlyCanonical hPQ hQP hC2 hbin hsafe
    (isSharpEVariable_congr_ae hsharp hEeq.symm) (isUniformlyCanonicalBinary_iff.mpr <| by
      filter_upwards [haeq, hEeq] with x hx hxe b; rw [hx b, hxe, binaryTestOfE_def])

/-- Under `(C2)` on standard Borel spaces, a jointly measurable binary test family is binary
$\mathbf{U}$-admissible iff it agrees uniformly $P$-a.e. with `binaryTestOfE L E` for a measurable
sharp left-closure compatible e-variable $E$. -/
theorem isBinaryGammaAdmissible_all_iff_exists_sharp_eVariable [StandardBorelSpace 𝒳]
    [StandardBorelSpace ℬ] [IsProbabilityMeasure P] [IsAtomless P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hC2 : SatisfiesC2 L)
    (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hφm : Measurable (Function.uncurry φ)) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ ↔
      ∃ E : 𝒳 → ℝ, Measurable E ∧ IsSharpEVariable E P ∧ IsLeftClosureCompatible P L E ∧
        ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = binaryTestOfE L E x b := by
  refine ⟨fun hadm ↦ ?_, fun ⟨E, hEm, hsharp, hcompat, haeq⟩ ↦
    isBinaryGammaAdmissible_all_of_ae_eq_binaryTestOfE hPQ hQP hC2 hbin hEm hsharp hcompat haeq⟩
  have hsafe : IsSimpleTypeIRiskSafe P L φ :=
    (isSimpleTypeIRiskSafe_def P L φ).symm ▸ (isBinaryGammaAdmissible_iff.mp hadm).2.1
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let E : 𝒳 → ℝ := fun x ↦ (hs.2.1.mk (eValueENNReal L φ) x).toReal
  have hEeq : eValueOfTest L φ =ᵐ[P] E := (mk_ae_eq Measure.AbsolutelyContinuous.rfl hs.2.1).symm
  have hcan := isUniformlyCanonicalBinary_of_isBinaryGammaAdmissible_all hPQ hQP hL1 hL2 hφm hadm
  have haeq : ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = binaryTestOfE L E x b := by
    filter_upwards [isUniformlyCanonicalBinary_iff.mp hcan, hEeq] with x hx hxe b
    rw [hx b, hxe, binaryTestOfE_def]
  have hcompat : IsLeftClosureCompatible P L E := isLeftClosureCompatible_def P L E ▸ by
    filter_upwards [haeq, hEeq, hsafe.ae_eValueENNReal_ne_top] with x hx hxe hfin
    refine (eValueENNReal_binaryTestOfE_eq_iff (E := E) ENNReal.toReal_nonneg).mp ?_
    have hev : eValueENNReal L (binaryTestOfE L E) x = eValueENNReal L φ x := by
      rw [eValueENNReal_def, eValueENNReal_def]; exact iSup_congr fun b ↦ by rw [hx b]
    rw [hev, ← hxe, eValueOfTest_def, ENNReal.ofReal_toReal hfin]
  exact ⟨E, hs.2.1.measurable_mk.ennreal_toReal,
    isSharpEVariable_congr_ae (isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP
      hC2.hasLossGtOne constAdversaries_subset_allAdversaries hadm) hEeq, hcompat, haeq⟩

/-- Binary $\mathbf{U}$-admissibility characterization on standard Borel spaces when
$\mathcal{L} \subseteq [1, \infty)$ is dense in $[1, \infty)$ (left-closure compatibility). -/
theorem isBinaryGammaAdmissible_all_iff_exists_sharp_eVariable_dense_Ici_one
    [StandardBorelSpace 𝒳] [StandardBorelSpace ℬ] [IsProbabilityMeasure P] [IsAtomless P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hsub : lossSpan L ⊆ Set.Ici (1 : ℝ)) (hdense : Set.Ici (1 : ℝ) ⊆ closure (lossSpan L))
    (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hφm : Measurable (Function.uncurry φ)) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ ↔
      ∃ E : 𝒳 → ℝ, Measurable E ∧ IsSharpEVariable E P ∧ IsLeftClosureCompatible P L E ∧
        ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = binaryTestOfE L E x b :=
  isBinaryGammaAdmissible_all_iff_exists_sharp_eVariable hPQ hQP
    (satisfiesC2_def L ▸ ⟨1, zero_lt_one, hsub, hdense⟩) hL1 hL2 hbin hφm

/-- Closed-loss-span binary $\mathbf{U}$-admissibility characterization on standard Borel spaces
when $\mathcal{L} \subseteq [1, \infty)$ is closed and dense in $[1, \infty)$ (e.g.
$\mathcal{B} = [1, \infty)$). -/
theorem isBinaryGammaAdmissible_all_iff_exists_sharp_eVariable_dense_Ici_one_of_isClosed
    [StandardBorelSpace 𝒳] [StandardBorelSpace ℬ] [IsProbabilityMeasure P] [IsAtomless P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hsub : lossSpan L ⊆ Set.Ici (1 : ℝ)) (hdense : Set.Ici (1 : ℝ) ⊆ closure (lossSpan L))
    (hclosed : IsClosed (lossSpan L)) (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hφm : Measurable (Function.uncurry φ)) :
    IsBinaryGammaAdmissible {P} {Q} L (allAdversaries 𝒳 ℬ) φ ↔
      ∃ E : 𝒳 → ℝ, Measurable E ∧ IsSharpEVariable E P ∧ IsCompatible P L E ∧
        ∀ᵐ x ∂P, ∀ b : ℬ, φ x b = binaryTestOfE L E x b :=
  (isBinaryGammaAdmissible_all_iff_exists_sharp_eVariable_dense_Ici_one hPQ hQP hsub hdense
    hL1 hL2 hbin hφm).trans (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ isLeftClosureCompatible_iff_isCompatible hclosed)

end UniversalBinary

/-! ### Rao–Blackwellization for randomized test families (Proposition 5.5) -/

section RaoBlackwell

variable {𝒳 𝒯 ℬ : Type*} [m𝒳 : MeasurableSpace 𝒳] [m𝒯 : MeasurableSpace 𝒯]

/-- Sufficiency of a measurable statistic $T$ for testing $P$ against $Q$ via factorization of
the likelihood ratio $\Lambda = \mathrm{d}Q / \mathrm{d}P$. -/
def IsSufficientStatistic (P Q : Measure 𝒳) (T : 𝒳 → 𝒯) : Prop :=
  Measurable T ∧ ∃ g : 𝒯 → ℝ, Measurable g ∧ likelihoodRatio P Q =ᵐ[P] g ∘ T

/-- Definitional expansion of `IsSufficientStatistic`. -/
lemma isSufficientStatistic_def (P Q : Measure 𝒳) (T : 𝒳 → 𝒯) :
    IsSufficientStatistic P Q T =
      (Measurable T ∧ ∃ g : 𝒯 → ℝ, Measurable g ∧ likelihoodRatio P Q =ᵐ[P] g ∘ T) := (rfl)

/-- Equivalence characterization of `IsSufficientStatistic`. -/
@[simp] lemma isSufficientStatistic_iff {P Q : Measure 𝒳} {T : 𝒳 → 𝒯} :
    IsSufficientStatistic P Q T ↔
      Measurable T ∧ ∃ g : 𝒯 → ℝ, Measurable g ∧ likelihoodRatio P Q =ᵐ[P] g ∘ T := (Iff.rfl)

/-- Rao–Blackwellized e-variable $S_T(X) = \max(0, \mathbb{E}_P[E(X) \mid \sigma(T)])$. -/
noncomputable def raoBlackwellEValue (P : Measure 𝒳) (T : 𝒳 → 𝒯) (E : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  max 0 ((P[E | MeasurableSpace.comap T m𝒯]) x)

/-- Definitional expansion of `raoBlackwellEValue`. -/
lemma raoBlackwellEValue_def (P : Measure 𝒳) (T : 𝒳 → 𝒯) (E : 𝒳 → ℝ) (x : 𝒳) :
    raoBlackwellEValue P T E x = max 0 ((P[E | MeasurableSpace.comap T m𝒯]) x) := (rfl)

/-- `raoBlackwellEValue` is everywhere nonnegative. -/
lemma raoBlackwellEValue_nonneg (P : Measure 𝒳) (T : 𝒳 → 𝒯) (E : 𝒳 → ℝ) (x : 𝒳) :
    0 ≤ raoBlackwellEValue P T E x := le_max_left 0 _

/-- `raoBlackwellEValue P T E` is $\sigma(T)$-measurable. -/
lemma measurable_raoBlackwellEValue_comap (P : Measure 𝒳) (T : 𝒳 → 𝒯) (E : 𝒳 → ℝ) :
    Measurable[MeasurableSpace.comap T m𝒯] (raoBlackwellEValue P T E) :=
  measurable_const.max stronglyMeasurable_condExp.measurable

/-- `raoBlackwellEValue P T E` is measurable whenever `T` is measurable. -/
lemma measurable_raoBlackwellEValue {P : Measure 𝒳} {T : 𝒳 → 𝒯} (hT : Measurable T) (E : 𝒳 → ℝ) :
    Measurable (raoBlackwellEValue P T E) :=
  (measurable_raoBlackwellEValue_comap P T E).mono hT.comap_le le_rfl

/-- `raoBlackwellEValue P T E` agrees $P$-a.s. with $\mathbb{E}_P[E \mid \sigma(T)]$ when
$E \ge 0$ $P$-a.s. -/
lemma raoBlackwellEValue_ae_eq_condExp {P : Measure 𝒳} {T : 𝒳 → 𝒯} {E : 𝒳 → ℝ}
    (hnn : 0 ≤ᵐ[P] E) : raoBlackwellEValue P T E =ᵐ[P] P[E | MeasurableSpace.comap T m𝒯] :=
  (condExp_nonneg (m := MeasurableSpace.comap T m𝒯) hnn).mono fun _ hx ↦
    (raoBlackwellEValue_def ..).trans (max_eq_right hx)

/-- `raoBlackwellEValue P T E` is an e-variable for any finite measure $P$ and e-variable $E$. -/
lemma isEVariable_raoBlackwellEValue {P : Measure 𝒳} [IsFiniteMeasure P] {T : 𝒳 → 𝒯}
    (hT : Measurable T) {E : 𝒳 → ℝ} (hE : IsEVariable E P) :
    IsEVariable (raoBlackwellEValue P T E) P := by
  have hmT : MeasurableSpace.comap T m𝒯 ≤ m𝒳 := hT.comap_le
  have _ : IsFiniteMeasure (P.trim hmT) :=
    ⟨trim_measurableSet_eq hmT MeasurableSet.univ ▸ measure_lt_top P Set.univ⟩
  have hae := raoBlackwellEValue_ae_eq_condExp (T := T) hE.ae_nonneg
  exact isEVariable_iff.mpr ⟨integrable_condExp.congr hae.symm,
    Eventually.of_forall (raoBlackwellEValue_nonneg P T E),
    (integral_congr_ae hae).trans_le ((integral_condExp hmT).trans_le hE.integral_le_one)⟩

/-- Proposition 5.5 (randomized claim): Rao–Blackwellizing an e-variable $E$ on a sufficient
statistic $T$ weakly improves `randomizedTestOfE L E` over any adversary class $\Gamma$ with
$\sigma(T)$-measurable composed losses. -/
theorem isWeaklyPreferable_raoBlackwell_randomized [Preorder ℬ] {P Q : Measure 𝒳}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQP : Q ≪ P) (L : LossFamily ℬ) {T : 𝒳 → 𝒯}
    (hT : IsSufficientStatistic P Q T) {E : 𝒳 → ℝ} (hE : IsEVariable E P) {Γ : Set (𝒳 → ℬ)}
    (hΓ : ∀ B ∈ Γ, Measurable[MeasurableSpace.comap T m𝒯] (L.typeI ∘ B) ∧
      Measurable[MeasurableSpace.comap T m𝒯] (L.typeII ∘ B)) :
    IsWeaklyPreferable {P} {Q} L Γ
      (randomizedTestOfE L (raoBlackwellEValue P T E)) (randomizedTestOfE L E) := by
  have hmT : MeasurableSpace.comap T m𝒯 ≤ m𝒳 := hT.1.comap_le
  have _ : IsFiniteMeasure (P.trim hmT) :=
    ⟨trim_measurableSet_eq hmT MeasurableSet.univ ▸ measure_lt_top P Set.univ⟩
  let S_T : 𝒳 → ℝ := raoBlackwellEValue P T E
  have hST_evar : IsEVariable S_T P := isEVariable_raoBlackwellEValue hT.1 hE
  obtain ⟨g, hg_m, hΛ_eq⟩ := hT.2
  let g' : 𝒯 → ℝ := fun t ↦ max 0 (g t); have hg'_nn : ∀ t, 0 ≤ g' t := fun _ ↦ le_max_left 0 _
  have hΛ_eq' : likelihoodRatio P Q =ᵐ[P] g' ∘ T := hΛ_eq.mono fun x hx ↦ by
    change likelihoodRatio P Q x = max 0 (g (T x))
    rw [← show likelihoodRatio P Q x = g (T x) from hx, max_eq_right (likelihoodRatio_nonneg P Q x)]
  refine isWeaklyPreferable_iff.mpr ⟨isSimpleTypeIRiskSafe_def P L _ ▸
      isSimpleTypeIRiskSafe_randomizedTestOfE L (measurable_raoBlackwellEValue hT.1 E)
        (raoBlackwellEValue_nonneg P T E) hST_evar, fun Q' hQ' B hB ↦ ?_⟩
  rcases (mem_singleton_iff.mp hQ').symm with rfl; obtain ⟨hB1, hB2⟩ := hΓ B hB
  let w : 𝒳 → ℝ := fun x ↦ g' (T x) * L.typeII (B x)
  have hw_mT : Measurable[MeasurableSpace.comap T m𝒯] w :=
    ((measurable_const.max hg_m).comp (comap_measurable T)).mul hB2
  have hw_m := hw_mT.mono hmT le_rfl; have hB1_m := hB1.mono hmT le_rfl
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (hg'_nn (T x)) (L.typeII_nonneg (B x))
  have hrw : ∀ δ : 𝒳 → ℬ → ℝ, typeIIRisk Q L δ B =
      ∫⁻ x, ENNReal.ofReal (w x * (1 - δ x (B x))) ∂P := fun δ ↦ by
    rw [typeIIRisk_def, ← Measure.withDensity_rnDeriv_eq Q P hQP,
      lintegral_withDensity_eq_lintegral_mul_non_measurable P (Measure.measurable_rnDeriv Q P)
        ((Measure.rnDeriv_ne_top Q P).mono fun _ h ↦ h.lt_top)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top Q P, hΛ_eq'] with x hfin hΛx
    have hrn : Q.rnDeriv P x = ENNReal.ofReal (g' (T x)) := by
      rw [← show likelihoodRatio P Q x = g' (T x) from hΛx, likelihoodRatio_def,
        ENNReal.ofReal_toReal hfin]
    simp only [Pi.mul_apply, w, hrn, ← ENNReal.ofReal_mul (hg'_nn (T x)), mul_assoc]
  rw [hrw (randomizedTestOfE L S_T), hrw (randomizedTestOfE L E)]
  let A : Set 𝒳 := {x | S_T x < L.typeI (B x)}
  have hA_mT : MeasurableSet[MeasurableSpace.comap T m𝒯] A :=
    measurableSet_lt (measurable_raoBlackwellEValue_comap P T E) hB1
  let Ak : ℕ → Set 𝒳 := fun k ↦ A ∩ {x | w x ≤ (k : ℝ) ∧ (L.typeI (B x))⁻¹ ≤ (k : ℝ)}
  have hAk_mT : ∀ k, MeasurableSet[MeasurableSpace.comap T m𝒯] (Ak k) := fun k ↦
    hA_mT.inter ((measurableSet_le hw_mT measurable_const).inter
      (measurableSet_le hB1.inv measurable_const))
  have hAk_m : ∀ k, MeasurableSet (Ak k) := fun k ↦ hmT _ (hAk_mT k)
  have hAk_iUnion : ⋃ k : ℕ, Ak k = A := Subset.antisymm (iUnion_subset fun _ _ h ↦ h.1) fun x hx ↦
    let ⟨k, hk⟩ := exists_nat_gt (max (w x) (L.typeI (B x))⁻¹)
    mem_iUnion.mpr ⟨k, hx, (le_max_left _ _).trans hk.le, (le_max_right _ _).trans hk.le⟩
  have hLHS_eq : ∫⁻ x, ENNReal.ofReal (w x * (1 - randomizedTestOfE L S_T x (B x))) ∂P =
      ⨆ k : ℕ, ∫⁻ x in Ak k, ENNReal.ofReal (w x * (1 - S_T x / L.typeI (B x))) ∂P := by
    rw [← setLIntegral_iUnion_of_directed _ ((show Monotone Ak from fun _ _ h _ hx ↦
        ⟨hx.1, hx.2.1.trans (Nat.cast_le.mpr h), hx.2.2.trans (Nat.cast_le.mpr h)⟩).directed_le),
      hAk_iUnion, ← lintegral_indicator (hmT A hA_mT)]
    refine lintegral_congr fun x ↦ ?_
    rw [randomizedTestOfE_of_nonneg L (raoBlackwellEValue_nonneg P T E x)]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,
        min_eq_right ((div_le_one (L.typeI_pos (B x))).mpr (mem_ofPred_eq.mp hx).le)]
    · rw [indicator_of_notMem hx,
        min_eq_left ((one_le_div (L.typeI_pos (B x))).mpr (not_lt.mp hx)),
        sub_self, mul_zero, ENNReal.ofReal_zero]
  rw [hLHS_eq]; refine iSup_le fun k ↦ le_trans ?_ (setLIntegral_le_lintegral (Ak k) _)
  let u : 𝒳 → ℝ := (Ak k).indicator (fun x ↦ w x / L.typeI (B x))
  have hu_sm : StronglyMeasurable[MeasurableSpace.comap T m𝒯] u :=
    (hw_mT.div hB1).stronglyMeasurable.indicator (hAk_mT k)
  have hu_mul_int : ∀ {f : 𝒳 → ℝ}, Integrable f P → Integrable (fun x ↦ u x * f x) P :=
    fun hf ↦ (hf.norm.const_mul ((k : ℝ) * (k : ℝ))).mono'
      ((hu_sm.mono hmT).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hx : x ∈ Ak k
        · simp only [u, indicator_of_mem hx, Real.norm_eq_abs, div_eq_mul_inv]
          rw [abs_of_nonneg (mul_nonneg (hw_nn x) (inv_nonneg.mpr (L.typeI_nonneg (B x))))]
          exact mul_le_mul hx.2.1 hx.2.2 (inv_nonneg.mpr (L.typeI_nonneg (B x))) (Nat.cast_nonneg k)
        · simp only [u, indicator_of_notMem hx, norm_zero]; positivity)
  have hcond_eq : ∫ x in Ak k, (w x / L.typeI (B x)) * S_T x ∂P =
      ∫ x in Ak k, (w x / L.typeI (B x)) * E x ∂P := by
    have h1 : ∀ f : 𝒳 → ℝ, ∫ x in Ak k, (w x / L.typeI (B x)) * f x ∂P = ∫ x, u x * f x ∂P :=
      fun f ↦ by
        rw [← integral_indicator (hAk_m k)]; congr 1; ext x; by_cases hx : x ∈ Ak k <;> simp [u, hx]
    have hae_prod : (fun x ↦ u x * S_T x) =ᵐ[P] (u * P[E | MeasurableSpace.comap T m𝒯]) :=
      (raoBlackwellEValue_ae_eq_condExp (T := T) hE.ae_nonneg).mono fun _ hx ↦ by
        simp [Pi.mul_apply, S_T, hx]
    rw [h1 S_T, h1 E, integral_congr_ae (hae_prod.trans
      (condExp_mul_of_stronglyMeasurable_left hu_sm (hu_mul_int hE.integrable) hE.integrable).symm),
      integral_condExp hmT]; rfl
  have hw_intOn : IntegrableOn w (Ak k) P := (integrable_const (k : ℝ)).mono'
    hw_m.aestronglyMeasurable ((ae_restrict_iff' (hAk_m k)).mpr (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn x)]; exact hx.2.1))
  have hprod_intOn : ∀ {f : 𝒳 → ℝ}, Integrable f P →
      IntegrableOn (fun x ↦ (w x / L.typeI (B x)) * f x) (Ak k) P := fun hf ↦
    (hu_mul_int hf).integrableOn.congr_fun (fun _ hx ↦ by simp [u, hx]) (hAk_m k)
  have hsub_eq : ∀ f : 𝒳 → ℝ, (fun x ↦ w x * (1 - f x / L.typeI (B x))) =
      fun x ↦ w x - (w x / L.typeI (B x)) * f x := fun _ ↦ by ext x; ring
  have hrand_le : ∀ x, randomizedTestOfE L E x (B x) ≤ 1 := fun x ↦
    (randomizedTestOfE_def L E x (B x)).symm ▸ min_le_left 1 _
  have hrhs : IntegrableOn (fun x ↦ w x * (1 - randomizedTestOfE L E x (B x))) (Ak k) P :=
    (integrable_const (k : ℝ)).mono' (by
        simp_rw [randomizedTestOfE_def]
        exact (hw_m.aemeasurable.mul (aemeasurable_const.sub (aemeasurable_const.min
          ((aemeasurable_const.max hE.integrable.aestronglyMeasurable.aemeasurable.restrict).div
            hB1_m.aemeasurable)))).aestronglyMeasurable)
      ((ae_restrict_iff' (hAk_m k)).mpr (Eventually.of_forall fun x hx ↦ by
        have hnn : 0 ≤ randomizedTestOfE L E x (B x) := (randomizedTestOfE_def L E x (B x)).symm ▸
          le_min zero_le_one (div_nonneg (le_max_left 0 (E x)) (L.typeI_nonneg (B x)))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn x) (sub_nonneg.mpr (hrand_le x)))]
        exact (mul_le_of_le_one_right (hw_nn x) (by linarith)).trans hx.2.1))
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hsub_eq S_T).symm ▸ hw_intOn.sub (hprod_intOn hST_evar.integrable))
      ((ae_restrict_iff' (hAk_m k)).mpr (Eventually.of_forall fun x hx ↦ mul_nonneg (hw_nn x)
        (sub_nonneg.mpr ((div_le_one (L.typeI_pos (B x))).mpr (mem_ofPred_eq.mp hx.1).le)))),
    ← ofReal_integral_eq_lintegral_ofReal hrhs
      (Eventually.of_forall fun x ↦ mul_nonneg (hw_nn x) (sub_nonneg.mpr (hrand_le x)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hsub_eq S_T, integral_sub hw_intOn (hprod_intOn hST_evar.integrable), hcond_eq,
    ← integral_sub hw_intOn (hprod_intOn hE.integrable), ← hsub_eq E]
  refine integral_mono_ae ((hsub_eq E).symm ▸ hw_intOn.sub (hprod_intOn hE.integrable)) hrhs ?_
  filter_upwards [ae_restrict_of_ae hE.ae_nonneg] with x hx
  rw [randomizedTestOfE_of_nonneg L hx (B x)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_right 1 _) 1) (hw_nn x)

/-- Measurable-loss corollary of `isWeaklyPreferable_raoBlackwell_randomized`. -/
theorem isWeaklyPreferable_raoBlackwell_randomized_of_measurable_loss [MeasurableSpace ℬ]
    [Preorder ℬ] {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQP : Q ≪ P)
    (L : LossFamily ℬ) (hL1 : Measurable L.typeI) (hL2 : Measurable L.typeII)
    {T : 𝒳 → 𝒯} (hT : IsSufficientStatistic P Q T) {E : 𝒳 → ℝ} (hE : IsEVariable E P)
    {Γ : Set (𝒳 → ℬ)} (hΓ : ∀ B ∈ Γ, Measurable[MeasurableSpace.comap T m𝒯] B) :
    IsWeaklyPreferable {P} {Q} L Γ
      (randomizedTestOfE L (raoBlackwellEValue P T E)) (randomizedTestOfE L E) :=
  isWeaklyPreferable_raoBlackwell_randomized hQP L hT hE fun B hB ↦
    ⟨hL1.comp (hΓ B hB), hL2.comp (hΓ B hB)⟩

end RaoBlackwell

end Papers.arxiv_2508_00770

end
