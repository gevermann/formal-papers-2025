module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A note on Automatic Baire
   property", arXiv:2505.18626, https://arxiv.org/abs/2505.18626. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18626.AutomaticBaire

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Languages.Language
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Takeuti's Rationality Theorem for Equidistribution Measures

This module formalizes Theorem 12 (`th.takeuti`, Takeuti 2001, Theorem 4.16) from Section 4 of
Ludwig Staiger, *A note on Automatic Baire property* (`arXiv:2505.18626`): the equidistribution
measure `μ_=(F)` of every regular ω-language `F ⊆ X^ω` over a finite alphabet (`|X| ≥ 2`) is a
rational number.

## Main results

* `Papers.arxiv_2505_18626.isOpen_isRegular_exists_regular_hmul_top`: every regular open
  ω-language has the form `W · X^ω` for a regular language `W ⊆ X*`.
* `Papers.arxiv_2505_18626.exists_rat_equidistMeasure_of_regular_language_hmul_top`: for any
  regular language `W ⊆ X*`, `μ_=(W · X^ω)` is rational.
* `Papers.arxiv_2505_18626.exists_rat_equidistMeasure_of_isRegular`: Theorem 12 (`th.takeuti`),
  for every regular ω-language `F ⊆ X^ω`, `μ_=(F)` is rational.
-/

public section

namespace Papers.arxiv_2505_18626

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Every open regular ω-language over a finite alphabet has the form `W · X^ω` for a regular
language `W ⊆ X*`. -/
theorem isOpen_isRegular_exists_regular_hmul_top {X : Type*} [Finite X] {E : ωLanguage X}
    (hEreg : E.IsRegular) (hEopen : IsOpen E.toSet) :
    ∃ W : Language X, W.IsRegular ∧ E = W * (⊤ : ωLanguage X) := by
  let W : Language X := (pref Eᶜ)ᶜ
  have hWreg : W.IsRegular := Language.IsRegular.compl (isRegular_pref (isRegular_compl hEreg))
  refine ⟨W, hWreg, ?_⟩
  apply ωLanguage.mem_ext
  intro ξ
  rw [ωLanguage.mem_hmul]
  constructor
  · intro hξ
    rw [ωSequence.isOpen_iff] at hEopen
    obtain ⟨n, hn⟩ := hEopen ξ hξ
    refine ⟨ξ.take n, ?_, ξ.drop n, ωLanguage.mem_top _, ωSequence.append_take_drop n ξ⟩
    intro hmem
    obtain ⟨η, hη⟩ := mem_pref_iff.mp hmem
    exact hη (hn η)
  · rintro ⟨w, hw, η, -, rfl⟩
    by_contra hnot
    exact hw (mem_pref_iff.mpr ⟨η, hnot⟩)

/-- For any regular language `W ⊆ X*` over a finite alphabet (`|X| ≥ 2`), the equidistribution
measure `μ_=(W · X^ω)` is rational. -/
theorem exists_rat_equidistMeasure_of_regular_language_hmul_top {X : Type*} [Fintype X]
    [Nontrivial X] {W : Language X} (hW : W.IsRegular)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    ∃ q : ℚ, (equidistMeasure X (W * (⊤ : ωLanguage X)).toSet).toReal = (q : ℝ) := by
  classical
  have hprob : IsProbabilityMeasure (equidistMeasure X) := isProbabilityMeasure_equidistMeasure X
  obtain ⟨State, hfinState, da, hda⟩ := Language.IsRegular.iff_dfa.mp hW
  let _ : Fintype State := Fintype.ofFinite State
  let langFrom (q : State) : Language X := { w : List X | da.mtr q w ∈ da.accept }
  let omegaFrom (q : State) : ωLanguage X := langFrom q * (⊤ : ωLanguage X)
  let p (q : State) : ℝ := (equidistMeasure X (omegaFrom q).toSet).toReal
  have homega_open : ∀ q : State, IsOpen (omegaFrom q).toSet := fun q ↦
    isOpen_iff_exists_language_hmul_top.mpr ⟨langFrom q, rfl⟩
  have hstart_eq : omegaFrom da.start = W * (⊤ : ωLanguage X) := by
    have hlang : langFrom da.start = W := by
      rw [← hda]
      rfl
    change langFrom da.start * (⊤ : ωLanguage X) = W * (⊤ : ωLanguage X)
    rw [hlang]
  let dead : Set State := { q : State | ∀ w : List X, da.mtr q w ∉ da.accept }
  have hp_acc : ∀ q ∈ da.accept, p q = 1 := by
    intro q hq
    have htop : omegaFrom q = ⊤ := by
      apply ωLanguage.mem_ext
      intro ξ
      simp only [ωLanguage.mem_top, iff_true, omegaFrom, ωLanguage.mem_hmul]
      refine ⟨[], ?_, ξ, trivial, rfl⟩
      change da.mtr q [] ∈ da.accept
      simpa using hq
    simp only [p, htop, ωLanguage.top_def, ωLanguage.toSet_ofSet, measure_univ, ENNReal.toReal_one]
  have hp_dead : ∀ q ∈ dead, p q = 0 := by
    intro q hq
    have hbot : omegaFrom q = ⊥ := by
      apply ωLanguage.mem_ext
      intro ξ
      simp only [ωLanguage.notMem_bot, iff_false, omegaFrom, ωLanguage.mem_hmul]
      rintro ⟨w, hw, -, -, -⟩
      exact hq w hw
    simp only [p, hbot, ωLanguage.bot_def, ωLanguage.toSet_ofSet, measure_empty,
      ENNReal.toReal_zero]
  have hp_rec : ∀ q ∉ da.accept,
      p q = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, p (da.tr q x) := by
    intro q hq
    have hsplit : (omegaFrom q).toSet =
        ⋃ x : X, (ωSequence.cons x) '' (omegaFrom (da.tr q x)).toSet := by
      ext ξ
      simp only [← ωLanguage.mem_def, omegaFrom, ωLanguage.mem_hmul, ωLanguage.mem_top,
        true_and, mem_iUnion, mem_image]
      constructor
      · rintro ⟨w, hw, η, rfl⟩
        cases w with
        | nil =>
          exact (hq hw).elim
        | cons x w' =>
          refine ⟨x, w' ++ω η, ⟨w', ?_, η, rfl⟩, rfl⟩
          exact hw
      · rintro ⟨x, ζ, ⟨w', hw', η, rfl⟩, rfl⟩
        refine ⟨x :: w', ?_, η, rfl⟩
        exact hw'
    have hdisj : Pairwise (fun x y : X ↦
        Disjoint ((ωSequence.cons x) '' (omegaFrom (da.tr q x)).toSet)
          ((ωSequence.cons y) '' (omegaFrom (da.tr q y)).toSet)) := by
      intro x y hxy
      rw [Set.disjoint_left]
      rintro ξ ⟨η₁, -, rfl⟩ ⟨η₂, -, hEq⟩
      have hhd := congrArg ωSequence.head hEq
      simp only [ωSequence.head_cons] at hhd
      exact hxy hhd.symm
    have hmeas_img : ∀ x : X,
        MeasurableSet ((ωSequence.cons x) '' (omegaFrom (da.tr q x)).toSet) := by
      intro x
      have hopen : IsOpen ((fun η : ωSequence X ↦ [x] ++ω η) '' (omegaFrom (da.tr q x)).toSet) :=
        (isOpenEmbedding_append [x]).isOpenMap _ (homega_open (da.tr q x))
      simpa using hopen.measurableSet
    have hmu : equidistMeasure X (omegaFrom q).toSet =
        ∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ *
          equidistMeasure X (omegaFrom (da.tr q x)).toSet := by
      rw [hsplit, measure_iUnion hdisj hmeas_img, tsum_fintype]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      exact equidistMeasure_cons_image x (homega_open (da.tr q x)).measurableSet
    simp only [p, hmu]
    rw [ENNReal.toReal_sum (fun x _ ↦
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (measure_ne_top _ _))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  -- Define the transient state subtype and rational linear system `A *ᵥ p_trans = b`.
  let Trans := { q : State // q ∉ da.accept ∧ q ∉ dead }
  let _ : Fintype Trans := Subtype.fintype _
  let A : Matrix Trans Trans ℚ := Matrix.of fun q r ↦
    (if q = r then (1 : ℚ) else 0) -
      ((Finset.univ.filter fun x : X ↦ da.tr q.1 x = r.1).card : ℚ) / (Fintype.card X : ℚ)
  let b : Trans → ℚ := fun q ↦
    ((Finset.univ.filter fun x : X ↦ da.tr q.1 x ∈ da.accept).card : ℚ) / (Fintype.card X : ℚ)
  let AR : Matrix Trans Trans ℝ := A.map (Rat.castHom ℝ)
  have hAR_mulVec : ∀ (v : Trans → ℝ) (q : Trans),
      let vExt : State → ℝ := fun s ↦ if h : s ∉ da.accept ∧ s ∉ dead then v ⟨s, h⟩ else 0
      (AR.mulVec v) q = v q - (Fintype.card X : ℝ)⁻¹ * ∑ x : X, vExt (da.tr q.1 x) := by
    intro v q vExt
    have hsum_part : ∑ x : X, vExt (da.tr q.1 x) =
        ∑ r : Trans, ((Finset.univ.filter fun x : X ↦ da.tr q.1 x = r.1).card : ℝ) * v r := by
      have h1 : ∀ r : Trans,
          ((Finset.univ.filter fun x : X ↦ da.tr q.1 x = r.1).card : ℝ) * v r =
          ∑ x : X, if da.tr q.1 x = r.1 then v r else 0 := by
        intro r
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      by_cases hx : da.tr q.1 x ∉ da.accept ∧ da.tr q.1 x ∉ dead
      · simp only [vExt, hx]
        have hiff : ∀ r : Trans, da.tr q.1 x = r.1 ↔ (⟨da.tr q.1 x, hx⟩ : Trans) = r := by
          intro r
          constructor
          · intro hEq
            exact Subtype.ext hEq
          · intro hEq
            exact congrArg Subtype.val hEq
        simp_rw [hiff]
        rw [Finset.sum_ite_eq Finset.univ (⟨da.tr q.1 x, hx⟩ : Trans) v]
        simp
      · simp only [vExt, hx, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero (fun r _ ↦ ?_)
        have hne : da.tr q.1 x ≠ r.1 := fun hEq ↦ hx (hEq ▸ r.2)
        simp [hne]
    have hcast_entry : ∀ r : Trans, AR q r =
        (if q = r then (1 : ℝ) else 0) -
          ((Finset.univ.filter fun x : X ↦ da.tr q.1 x = r.1).card : ℝ) / (Fintype.card X : ℝ) := by
      intro r
      simp only [AR, Matrix.map_apply, A, Matrix.of_apply, map_sub, map_div₀, map_natCast]
      split_ifs <;> simp
    change ∑ r : Trans, AR q r * v r = _
    simp_rw [hcast_entry, sub_mul]
    rw [Finset.sum_sub_distrib]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum_part, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    ring
  have hp_sol : AR.mulVec (fun q : Trans ↦ p q.1) = fun q : Trans ↦ (b q : ℝ) := by
    funext q
    rw [hAR_mulVec (fun r : Trans ↦ p r.1) q]
    have hsplit_sum : ∑ x : X, p (da.tr q.1 x) =
        (∑ x : X, if h : da.tr q.1 x ∉ da.accept ∧ da.tr q.1 x ∉ dead then p (da.tr q.1 x) else 0) +
        ((Finset.univ.filter fun x : X ↦ da.tr q.1 x ∈ da.accept).card : ℝ) := by
      have hcard_eq : ((Finset.univ.filter fun x : X ↦ da.tr q.1 x ∈ da.accept).card : ℝ) =
          ∑ x : X, if da.tr q.1 x ∈ da.accept then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hcard_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      by_cases hacc : da.tr q.1 x ∈ da.accept
      · simp [hacc, hp_acc _ hacc]
      · by_cases hdead : da.tr q.1 x ∈ dead
        · simp [hacc, hdead, hp_dead _ hdead]
        · simp [hacc, hdead]
    have hrec := hp_rec q.1 q.2.1
    rw [hsplit_sum, mul_add] at hrec
    have hb_cast : (b q : ℝ) = (Fintype.card X : ℝ)⁻¹ *
        ((Finset.univ.filter fun x : X ↦ da.tr q.1 x ∈ da.accept).card : ℝ) := by
      simp [b, div_eq_inv_mul]
    rw [hb_cast]
    linarith
  -- Step 2: Show `AR.mulVec` is injective via maximum modulus along an accepting path.
  have hinj : Function.Injective AR.mulVec := by
    have hker : ∀ v : Trans → ℝ, AR.mulVec v = 0 → v = 0 := by
      intro v hv
      by_contra hne
      have htrans_ne : (Finset.univ : Finset Trans).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        funext q
        exact (Finset.notMem_empty q (hempty ▸ Finset.mem_univ q)).elim
      let M : ℝ := Finset.univ.sup' htrans_ne (fun q : Trans ↦ |v q|)
      have hM_ge : ∀ q : Trans, |v q| ≤ M := fun q ↦
        Finset.le_sup' (f := fun r : Trans ↦ |v r|) (Finset.mem_univ q)
      have hM_pos : 0 < M := by
        have hex : ∃ q : Trans, v q ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        obtain ⟨q, hq⟩ := hex
        exact lt_of_lt_of_le (abs_pos.mpr hq) (hM_ge q)
      obtain ⟨q₀, -, hq₀M⟩ := Finset.exists_mem_eq_sup' htrans_ne (fun q : Trans ↦ |v q|)
      let vExt : State → ℝ := fun s ↦ if h : s ∉ da.accept ∧ s ∉ dead then v ⟨s, h⟩ else 0
      have hvExt_le : ∀ s : State, |vExt s| ≤ M := by
        intro s
        by_cases hs : s ∉ da.accept ∧ s ∉ dead
        · simp only [vExt, hs]
          exact hM_ge ⟨s, hs⟩
        · simp only [vExt, hs, ↓reduceDIte, abs_zero]
          exact le_of_lt hM_pos
      have havg : ∀ q : Trans, v q = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, vExt (da.tr q.1 x) := by
        intro q
        have h0 : (AR.mulVec v) q = 0 := congrFun hv q
        rw [hAR_mulVec v q] at h0
        linarith
      have hkill : ∀ (w : List X) (s : State), |vExt s| = M → da.mtr s w ∈ da.accept → False := by
        intro w
        induction w with
        | nil =>
          intro s hsM hacc
          have hnot : ¬ (s ∉ da.accept ∧ s ∉ dead) := fun h ↦ h.1 hacc
          simp only [vExt, hnot, ↓reduceDIte, abs_zero] at hsM
          linarith
        | cons x w' ih =>
          intro s hsM hacc
          have hsT : s ∉ da.accept ∧ s ∉ dead := by
            by_contra hnot
            simp only [vExt, hnot, ↓reduceDIte, abs_zero] at hsM
            linarith
          have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          have hv_eq : v ⟨s, hsT⟩ = (Fintype.card X : ℝ)⁻¹ * ∑ y : X, vExt (da.tr s y) :=
            havg ⟨s, hsT⟩
          have hsum_ge : (Fintype.card X : ℝ) * M ≤ ∑ y : X, |vExt (da.tr s y)| := by
            have h1 : M = |(Fintype.card X : ℝ)⁻¹ * ∑ y : X, vExt (da.tr s y)| := by
              rw [← hv_eq]
              simpa [vExt, hsT] using hsM.symm
            have h2 : M ≤ (Fintype.card X : ℝ)⁻¹ * ∑ y : X, |vExt (da.tr s y)| := by
              rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (le_of_lt (inv_pos.mpr hcard_pos))
            have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hcard_pos)
            rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard_pos), one_mul] at h3
          have hsum_le : ∑ y : X, |vExt (da.tr s y)| ≤ (Fintype.card X : ℝ) * M := by
            calc
              ∑ y : X, |vExt (da.tr s y)| ≤ ∑ _y : X, M :=
                Finset.sum_le_sum (fun y _ ↦ hvExt_le (da.tr s y))
              _ = (Fintype.card X : ℝ) * M := by simp
          have hdiff_zero : ∑ y : X, (M - |vExt (da.tr s y)|) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            linarith
          have hx_zero : M - |vExt (da.tr s x)| = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ sub_nonneg.mpr (hvExt_le (da.tr s y)))).mp
              hdiff_zero x (Finset.mem_univ x)
          exact ih (da.tr s x) (by linarith) hacc
      have hnotdead : ∃ w : List X, da.mtr q₀.1 w ∈ da.accept := by
        have hnd := q₀.2.2
        simp only [dead, mem_ofPred_eq, not_forall, not_not] at hnd
        exact hnd
      obtain ⟨w, hw⟩ := hnotdead
      have hq₀_ext : |vExt q₀.1| = M := by simpa [vExt, q₀.2] using hq₀M.symm
      exact hkill w q₀.1 hq₀_ext hw
    intro v₁ v₂ h12
    have h0 : AR.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, h12, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) h0)
  -- Step 3: Deduce `A.det ≠ 0` over `ℚ` and solve `A *ᵥ r = b` rationally.
  have hAR_det_ne : AR.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det AR).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have hmap : ((A.det : ℚ) : ℝ) = AR.det := RingHom.map_det (Rat.castHom ℝ) A
    rw [h0, Rat.cast_zero] at hmap
    exact hAR_det_ne hmap.symm
  let r : Trans → ℚ := A⁻¹.mulVec b
  have hAr : A.mulVec r = b := by
    dsimp only [r]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det_ne),
      Matrix.one_mulVec]
  have hAR_r : AR.mulVec (fun q : Trans ↦ (r q : ℝ)) = fun q : Trans ↦ (b q : ℝ) := by
    funext q
    have hq := congrFun hAr q
    have hcast := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    simpa [AR, Matrix.mulVec, dotProduct] using hcast
  have hp_eq_r : ∀ q : Trans, p q.1 = (r q : ℝ) := fun q ↦
    congrFun (hinj (hp_sol.trans hAR_r.symm)) q
  rw [← hstart_eq]
  change ∃ q : ℚ, p da.start = (q : ℝ)
  by_cases hacc : da.start ∈ da.accept
  · exact ⟨1, by simpa using hp_acc da.start hacc⟩
  · by_cases hdead : da.start ∈ dead
    · exact ⟨0, by simpa using hp_dead da.start hdead⟩
    · exact ⟨r ⟨da.start, hacc, hdead⟩, hp_eq_r ⟨da.start, hacc, hdead⟩⟩

/-- **Theorem 12 (`th.takeuti`, Takeuti 2001, Theorem 4.16)**: The equidistribution measure
`μ_=(F)` of every regular ω-language `F ⊆ X^ω` over a finite alphabet (`|X| ≥ 2`) is rational. -/
theorem exists_rat_equidistMeasure_of_isRegular {X : Type*} [Fintype X] [Nontrivial X]
    {F : ωLanguage X} (hF : F.IsRegular)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)] :
    ∃ q : ℚ, (equidistMeasure X F.toSet).toReal = (q : ℝ) := by
  obtain ⟨E, F', hEreg, hEopen, hF'reg, hF'meagre, hsub⟩ :=
    hasAutomaticBaireProperty_iff.mp (isRegular_hasAutomaticBaireProperty hF)
  have hF'all := ((measure_category_regular_tfae hF'reg).out 2 3).mp hF'meagre
  have hF'zero : equidistMeasure X F'.toSet = 0 :=
    hF'all (equidistMeasure X) (isFiniteMeasure_equidistMeasure X)
      (support_equidistMeasure X) (isBalancedMeasure_equidistMeasure X)
  have hFE_eq : equidistMeasure X F.toSet = equidistMeasure X E.toSet := by
    apply le_antisymm
    · have h1 : F.toSet ⊆ E.toSet ∪ F'.toSet := fun ξ hξF ↦ by
        by_cases hξE : ξ ∈ E.toSet
        · exact Or.inl hξE
        · exact Or.inr (hsub (Or.inl ⟨hξF, hξE⟩))
      calc
        equidistMeasure X F.toSet ≤ equidistMeasure X E.toSet + equidistMeasure X F'.toSet :=
          le_trans (measure_mono h1) (measure_union_le _ _)
        _ = equidistMeasure X E.toSet := by rw [hF'zero, add_zero]
    · have h2 : E.toSet ⊆ F.toSet ∪ F'.toSet := fun ξ hξE ↦ by
        by_cases hξF : ξ ∈ F.toSet
        · exact Or.inl hξF
        · exact Or.inr (hsub (Or.inr ⟨hξE, hξF⟩))
      calc
        equidistMeasure X E.toSet ≤ equidistMeasure X F.toSet + equidistMeasure X F'.toSet :=
          le_trans (measure_mono h2) (measure_union_le _ _)
        _ = equidistMeasure X F.toSet := by rw [hF'zero, add_zero]
  obtain ⟨W, hWreg, rfl⟩ := isOpen_isRegular_exists_regular_hmul_top hEreg hEopen
  rw [hFE_eq]
  exact exists_rat_equidistMeasure_of_regular_language_hmul_top hWreg

end Papers.arxiv_2505_18626
