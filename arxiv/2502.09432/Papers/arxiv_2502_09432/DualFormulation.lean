module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.RectangularDual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Formulation and Worst Kernels for Non-Rectangular $L_p$ Robust MDPs

This module formalizes the non-rectangular and `s`-rectangular dual formulation theorems and the
non-rectangular worst-kernel theorem from Sections 3.1, 4, and Appendix D of
*Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes* (`arXiv:2502.09432`).

## Main definitions

- `occPolicyMatrix`, `occPolicyMatrixSet`: the occupancy-policy linear operator $D^\pi H^\pi$ and
  dual feasible set $\mathcal{D} = \{D^\pi H^\pi \mid \pi \in \Pi\}$.

## Main results

- `robustReturn_nonRectSet_dual`: Lemma `main:rs:RPE:dual` (`main.tex:390–396`) and Appendix D
  (`main.tex:1180–1192`, repaired from $\min$ to $\max$).
- `nonRectSet_exists_rankOne_worstKernel`: Non-rectangular Worst Kernel Theorem
  (`main.tex:526–532, 717–723`).
- `robustReturn_sRectSet_dual`, `gstd_sRobustValue_dual_identity`,
  `robustReturn_sRectSet_dual_reduced`: Appendix D `s`-rectangular dual lemmas, Equation
  `eq:kappa:srect`, and reduced single-variable form (`main.tex:1144`).
- `optRobustReturn_nonRectSet_dual`: Optimal Robust Return Dual Theorem (`main.tex:404–407`).
- `dual_literal_min_counterexample`: counterexample refuting the literal $\min$ written in
  Appendix D (`main.tex:1129, 1168, 1182, 1217`).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_09432

section NonRectangularAndDualTheorems

variable {S A : Type*}

/-- Helper: `c - γ * sSup (f '' T) = sInf ((fun x ↦ c - γ * f x) '' T)` for `γ ≥ 0`. -/
private theorem sub_mul_sSup_eq_sInf {α : Type*} {T : Set α} {f : α → ℝ} {c γ : ℝ}
    (hT : T.Nonempty) (hBdd : BddAbove (f '' T)) (hγ0 : 0 ≤ γ) :
    c - γ * sSup (f '' T) = sInf ((fun x ↦ c - γ * f x) '' T) := by
  have hBddInf : BddBelow ((fun x ↦ c - γ * f x) '' T) := by
    obtain ⟨M, hM⟩ := hBdd
    refine ⟨c - γ * M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hfx : f x ≤ M := hM ⟨x, hx, rfl⟩
    nlinarith
  apply le_antisymm
  · refine le_csInf (hT.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : f x ≤ sSup (f '' T) := le_csSup hBdd ⟨x, hx, rfl⟩
    nlinarith
  · by_cases hγ : γ = 0
    · subst hγ
      obtain ⟨x₀, hx₀⟩ := hT
      have hle := csInf_le hBddInf ⟨x₀, hx₀, rfl⟩
      simpa using hle
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ)
      have hsup : sSup (f '' T) ≤ (c - sInf ((fun x ↦ c - γ * f x) '' T)) / γ := by
        refine csSup_le (hT.image f) ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [le_div_iff₀ hγpos]
        have hle := csInf_le hBddInf ⟨x, hx, rfl⟩
        linarith
      rw [le_div_iff₀ hγpos] at hsup
      linarith

/-- Helper: joint supremum `sSup_{(b, k) ∈ B × K} f b k = sSup_{b ∈ B} sSup_{k ∈ K} f b k`. -/
private theorem sSup_image_prod_eq {α β : Type*} {B : Set α} {K : Set β} {f : α → β → ℝ}
    {M : ℝ} (hB : B.Nonempty) (hK : K.Nonempty) (hM : ∀ b ∈ B, ∀ k ∈ K, f b k ≤ M) :
    sSup ((fun bk : α × β ↦ f bk.1 bk.2) '' (B ×ˢ K)) =
      sSup ((fun b ↦ sSup ((fun k ↦ f b k) '' K)) '' B) := by
  have hBddProd : BddAbove ((fun bk : α × β ↦ f bk.1 bk.2) '' (B ×ˢ K)) := by
    refine ⟨M, ?_⟩; rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩; exact hM b hb k hk
  have hBddSlice : ∀ b ∈ B, BddAbove ((fun k ↦ f b k) '' K) := fun b hb ↦
    ⟨M, by rintro _ ⟨k, hk, rfl⟩; exact hM b hb k hk⟩
  have hBddOuter : BddAbove ((fun b ↦ sSup ((fun k ↦ f b k) '' K)) '' B) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact csSup_le (hK.image _) (by rintro _ ⟨k, hk, rfl⟩; exact hM b hb k hk)
  apply le_antisymm
  · refine csSup_le ((hB.prod hK).image _) ?_
    rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
    exact (le_csSup (hBddSlice b hb) ⟨k, hk, rfl⟩).trans (le_csSup hBddOuter ⟨b, hb, rfl⟩)
  · refine csSup_le (hB.image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    refine csSup_le (hK.image _) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact le_csSup hBddProd ⟨(b, k), ⟨hb, hk⟩, rfl⟩

/-- **Lemma `main:rs:RPE:dual` (`main.tex:390–396`) and Appendix D Lemma (`main.tex:1180–1192`,
repaired from `\min` to `\max`):**
For any valid non-rectangular `L_p` uncertainty set `U_p(β)` and `1 ≤ p ≤ ∞`,
`J^π_{U_p(β)} = J^π - γ max_{(b, k) ∈ B_p(β) × K_p} dualPenalty Phat R π γ μ b k`. -/
theorem robustReturn_nonRectSet_dual [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn (nonRectSet Phat p β) R π γ μ =
      returnVal Phat R π γ μ -
        γ * sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) ''
          (radiusBallSet p β ×ˢ pertDirSet p)) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  rw [robustReturn_nonRectSet_eq_iInf hPhat hβ hValid hπ hμ hγ0 hγ1]
  have hValid_sa : ∀ b ∈ radiusBallSet p β, ValidUncertaintySet (saRectSet Phat p b) := by
    intro b hb
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [nonRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb hP
  have hEq_img :
      ((fun b ↦ robustReturn (saRectSet Phat p b) R π γ μ) '' radiusBallSet p β) =
      ((fun b ↦ returnVal Phat R π γ μ -
        γ * sSup ((fun k ↦ dualPenalty Phat R π γ μ b k) '' pertDirSet p)) ''
        radiusBallSet p β) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (robustReturn_saRectSet_dual hpq hPhat (mem_radiusBallSet.mp hb).1
        (hValid_sa b hb) R hπ hμ hγ0 hγ1).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, robustReturn_saRectSet_dual hpq hPhat (mem_radiusBallSet.mp hb).1
        (hValid_sa b hb) R hπ hμ hγ0 hγ1⟩
  rw [hEq_img]
  have hcont_pen := continuousOn_dualPenalty Phat R π γ μ
    (T := radiusBallSet p β ×ˢ pertDirSet p)
    fun ⟨b, k⟩ ⟨hb, hk⟩ ↦ ne_of_gt (denom_pos_of_nonRect hPhat hb hValid hk hπ hγ0 hγ1)
  have hcomp : IsCompact (radiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet (S := S) p) :=
    (isCompact_radiusBallSet p β).prod (isCompact_pertDirSet p)
  have hne_prod : (radiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet p).Nonempty :=
    (nonempty_radiusBallSet hβ).prod (nonempty_pertDirSet (S := S) p)
  obtain ⟨⟨b₀, k₀⟩, _, hbk₀_max⟩ := hcomp.exists_isMaxOn hne_prod hcont_pen
  let M := dualPenalty Phat R π γ μ b₀ k₀
  have hM : ∀ b ∈ radiusBallSet p β, ∀ k ∈ pertDirSet p, dualPenalty Phat R π γ μ b k ≤ M :=
    fun b hb k hk ↦ hbk₀_max (a := (b, k)) ⟨hb, hk⟩
  rw [sSup_image_prod_eq (nonempty_radiusBallSet hβ) (nonempty_pertDirSet p) hM]
  have hBddOuter : BddAbove ((fun b ↦ sSup ((fun k ↦ dualPenalty Phat R π γ μ b k) ''
      pertDirSet p)) '' radiusBallSet p β) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact csSup_le ((nonempty_pertDirSet p).image _) (by rintro _ ⟨k, hk, rfl⟩; exact hM b hb k hk)
  exact (sub_mul_sSup_eq_sInf (nonempty_radiusBallSet hβ) hBddOuter hγ0).symm

/-- **Non-rectangular Worst Kernel Theorem (`main.tex:526–532, 717–723`):**
For any policy `π` and valid non-rectangular `L_p` uncertainty set `U_p(β)`, there exists a
maximizer `(b*, k*) ∈ B_p(β) × K_p` of the nominal dual penalty
`J^π_b * ⟨k, v^π_R⟩ / (1 + γ ⟨k, v^π_b⟩)` such that the rank-one perturbation kernel
`P* = Phat - b* k*ᵀ ∈ U_p(β)` attains `J^π_{U_p(β)}`. -/
theorem nonRectSet_exists_rankOne_worstKernel [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ b ∈ radiusBallSet p β, ∃ k ∈ pertDirSet p,
      (∀ b' ∈ radiusBallSet p β, ∀ k' ∈ pertDirSet p,
        dualPenalty Phat R π γ μ b' k' ≤ dualPenalty Phat R π γ μ b k) ∧
      rankOneKernel Phat b k ∈ nonRectSet Phat p β ∧
      returnVal (rankOneKernel Phat b k) R π γ μ = robustReturn (nonRectSet Phat p β) R π γ μ ∧
      ∀ P ∈ nonRectSet Phat p β,
        returnVal (rankOneKernel Phat b k) R π γ μ ≤ returnVal P R π γ μ := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hPhat_ker : IsTransitionKernel Phat :=
    validUncertaintySet_iff.mp hValid Phat (self_mem_nonRectSet hPhat hβ)
  have hcont_pen := continuousOn_dualPenalty Phat R π γ μ
    (T := radiusBallSet p β ×ˢ pertDirSet p)
    fun ⟨b, k⟩ ⟨hb, hk⟩ ↦ ne_of_gt (denom_pos_of_nonRect hPhat hb hValid hk hπ hγ0 hγ1)
  have hcomp : IsCompact (radiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet (S := S) p) :=
    (isCompact_radiusBallSet p β).prod (isCompact_pertDirSet p)
  have hne_prod : (radiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet p).Nonempty :=
    (nonempty_radiusBallSet hβ).prod (nonempty_pertDirSet (S := S) p)
  obtain ⟨⟨bstar, kstar⟩, ⟨hbstar, hkstar⟩, hmax⟩ := hcomp.exists_isMaxOn hne_prod hcont_pen
  have hsup_eq : sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) ''
      (radiusBallSet p β ×ˢ pertDirSet p)) = dualPenalty Phat R π γ μ bstar kstar := by
    apply le_antisymm
    · refine csSup_le (hne_prod.image _) ?_
      rintro _ ⟨⟨b', k'⟩, hbk', rfl⟩
      exact hmax hbk'
    · exact le_csSup ⟨dualPenalty Phat R π γ μ bstar kstar, by
        rintro _ ⟨⟨b', k'⟩, hbk', rfl⟩; exact hmax hbk'⟩
        ⟨(bstar, kstar), ⟨hbstar, hkstar⟩, rfl⟩
  have hden := denom_pos_of_nonRect hPhat hbstar hValid hkstar hπ hγ0 hγ1
  have hret := returnVal_rankOneKernel (R := R) (μ := μ) hPhat_ker hπ hγ0 hγ1 (ne_of_gt hden)
  have hdual := robustReturn_nonRectSet_dual hpq hPhat hβ hValid R hπ hμ hγ0 hγ1
  have hPstar_mem : rankOneKernel Phat bstar kstar ∈ nonRectSet Phat p β :=
    rankOneKernel_mem_nonRectSet hPhat hbstar hkstar
  have hret_eq : returnVal (rankOneKernel Phat bstar kstar) R π γ μ =
      robustReturn (nonRectSet Phat p β) R π γ μ := by
    rw [hdual, hsup_eq, hret]
  refine ⟨bstar, hbstar, kstar, hkstar, fun b' hb' k' hk' ↦ hmax (a := (b', k')) ⟨hb', hk'⟩,
    hPstar_mem, hret_eq, fun P hP ↦ ?_⟩
  rw [hret_eq, robustReturn_eq_sInf]
  have hBdd : BddBelow ((fun Q ↦ returnVal Q R π γ μ) '' nonRectSet Phat p β) := by
    let M : ℝ := ∑ s, ∑ a, |R s a|
    refine ⟨(-M) / (1 - γ), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact (returnVal_bounds (validUncertaintySet_iff.mp hValid Q hQ) hπ hμ (R := R)
      (m := -M) (M := M)
      (fun s a ↦ by
        have habs : |R s a| ≤ M :=
          (Finset.single_le_sum (f := fun a' ↦ |R s a'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ a)).trans
            (Finset.single_le_sum (f := fun s' ↦ ∑ a', |R s' a'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
        linarith [neg_abs_le (R s a)])
      (fun s a ↦ (le_abs_self (R s a)).trans
        ((Finset.single_le_sum (f := fun a' ↦ |R s a'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun s' ↦ ∑ a', |R s' a'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))))
      hγ0 hγ1).1
  exact csInf_le hBdd ⟨P, hP, rfl⟩

/-- **Appendix D `s`-rectangular dual (`main.tex:1127–1132, 1166–1178, 1215–1224`, repaired from
`\min` to `\max` and with the `s`-rectangular constraint `b ∈ B^s_p(β)`):**
`J^π_{U^s_p(β)} = J^π - γ max_{(b, k) ∈ B^s_p(β) × K_p} dualPenalty Phat R π γ μ b k`. -/
theorem robustReturn_sRectSet_dual [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn (sRectSet Phat p β) R π γ μ =
      returnVal Phat R π γ μ -
        γ * sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) ''
          (sRadiusBallSet p β ×ˢ pertDirSet p)) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  rw [robustReturn_sRectSet_eq_iInf hPhat hβ hValid hπ hμ hγ0 hγ1]
  have hValid_sa : ∀ b ∈ sRadiusBallSet p β, ValidUncertaintySet (saRectSet Phat p b) := by
    intro b hb
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [sRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb hP
  have hEq_img :
      ((fun b ↦ robustReturn (saRectSet Phat p b) R π γ μ) '' sRadiusBallSet p β) =
      ((fun b ↦ returnVal Phat R π γ μ -
        γ * sSup ((fun k ↦ dualPenalty Phat R π γ μ b k) '' pertDirSet p)) ''
        sRadiusBallSet p β) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (robustReturn_saRectSet_dual hpq hPhat (mem_sRadiusBallSet.mp hb).1
        (hValid_sa b hb) R hπ hμ hγ0 hγ1).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, robustReturn_saRectSet_dual hpq hPhat (mem_sRadiusBallSet.mp hb).1
        (hValid_sa b hb) R hπ hμ hγ0 hγ1⟩
  rw [hEq_img]
  have hcont_pen := continuousOn_dualPenalty Phat R π γ μ
    (T := sRadiusBallSet p β ×ˢ pertDirSet p)
    fun ⟨b, k⟩ ⟨hb, hk⟩ ↦ ne_of_gt (denom_pos_of_sRect hPhat hb hValid hk hπ hγ0 hγ1)
  have hcomp : IsCompact (sRadiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet (S := S) p) :=
    (isCompact_sRadiusBallSet p β).prod (isCompact_pertDirSet p)
  have hne_prod : (sRadiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet p).Nonempty :=
    (nonempty_sRadiusBallSet hβ).prod (nonempty_pertDirSet (S := S) p)
  obtain ⟨⟨b₀, k₀⟩, _, hbk₀_max⟩ := hcomp.exists_isMaxOn hne_prod hcont_pen
  let M := dualPenalty Phat R π γ μ b₀ k₀
  have hM : ∀ b ∈ sRadiusBallSet p β, ∀ k ∈ pertDirSet p, dualPenalty Phat R π γ μ b k ≤ M :=
    fun b hb k hk ↦ hbk₀_max (a := (b, k)) ⟨hb, hk⟩
  rw [sSup_image_prod_eq (nonempty_sRadiusBallSet hβ) (nonempty_pertDirSet p) hM]
  have hBddOuter : BddAbove ((fun b ↦ sSup ((fun k ↦ dualPenalty Phat R π γ μ b k) ''
      pertDirSet p)) '' sRadiusBallSet p β) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact csSup_le ((nonempty_pertDirSet p).image _) (by rintro _ ⟨k, hk, rfl⟩; exact hM b hb k hk)
  exact (sub_mul_sSup_eq_sInf (nonempty_sRadiusBallSet hβ) hBddOuter hγ0).symm

/-- **Equation `eq:kappa:srect` (`main.tex:1227`)** (noting the factor `β_s` present in
`rs:Lprvi` L829 that was omitted in L1228):
for `γ > 0`, `∑ s, d^π(s) ‖π_s‖_q β_s σ_q(v^π_{U^s_p}) = max_{(b, k) ∈ B^s_p × K_p} dualPenalty`. -/
theorem gstd_sRobustValue_dual_identity [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let v := sRobustValue hpq hPhat hβ hValid R hπ (le_of_lt hγ0) hγ1
    (∑ s, occMeasure Phat π γ μ s * (lpNorm q (π s) * β s)) * gstd q v =
      sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) ''
        (sRadiusBallSet p β ×ˢ pertDirSet p)) := by
  intro v
  have h1 := robustReturn_sRectSet_eq_gstd hpq hPhat hβ hValid R hπ hμ (le_of_lt hγ0) hγ1
  have h2 := robustReturn_sRectSet_dual hpq hPhat hβ hValid R hπ hμ (le_of_lt hγ0) hγ1
  have hEq : γ * (gstd q v * ∑ s, occMeasure Phat π γ μ s * (lpNorm q (π s) * β s)) =
      γ * sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) ''
        (sRadiusBallSet p β ×ˢ pertDirSet p)) := by
    linarith
  have hcancel := mul_left_cancel₀ (ne_of_gt hγ0) hEq
  linarith

/-- **Reduced `s`-rectangular dual (`main.tex:1144`):**
Fixing `β^π(s) = ‖π_s‖_q β_s` yields the single-variable dual over `k ∈ K_p` alone. -/
theorem robustReturn_sRectSet_dual_reduced [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let βπ : S → ℝ := fun s ↦ lpNorm q (π s) * β s
    robustReturn (sRectSet Phat p β) R π γ μ =
      returnVal Phat R π γ μ -
        γ * sSup ((fun k ↦ (occMeasure Phat π γ μ ⬝ᵥ βπ) * (k ⬝ᵥ valueFn Phat R π γ) /
          (1 + γ * (k ⬝ᵥ (occupancyMatrix Phat π γ *ᵥ βπ)))) '' pertDirSet p) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro βπ
  obtain ⟨b, hb_mem, _, _, hb_avg, _, _, _, _⟩ :=
    sRectSet_exists_rankOne_worstKernel hpq hPhat hβ hValid R hπ hγ0 hγ1
  have hValid_sa : ValidUncertaintySet (saRectSet Phat p b) := by
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [sRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb_mem hP
  have hrob_eq : robustReturn (sRectSet Phat p β) R π γ μ =
      robustReturn (saRectSet Phat p b) R π γ μ := by
    have h1 := robustReturn_sRectSet_eq_gstd hpq hPhat hβ hValid R hπ hμ hγ0 hγ1
    have h2 := robustReturn_saRectSet_eq_gstd hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa
      R hπ hμ hγ0 hγ1
    have hv_eq : sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1 =
        saRobustValue hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R hπ hγ0 hγ1 := by
      refine saRobustValue_unique hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R
        hπ hγ0 hγ1 ?_
      have hfp := sRobustValue_eq_bellman hpq hPhat hβ hValid R hπ hγ0 hγ1
      ext s
      have hs := congr_fun hfp s
      rw [sRobustBellman_apply, ← hb_avg s, ← saRobustBellman_apply] at hs
      exact hs
    rw [h1, h2, hv_eq]
    congr 2
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hb_avg s]
  rw [hrob_eq, robustReturn_saRectSet_dual hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa
    R hπ hμ hγ0 hγ1]
  have havg_fn : policyAvg π b = βπ := funext hb_avg
  have hEq_fn : (fun k ↦ dualPenalty Phat R π γ μ b k) =
      fun k ↦ (occMeasure Phat π γ μ ⬝ᵥ βπ) * (k ⬝ᵥ valueFn Phat R π γ) /
        (1 + γ * (k ⬝ᵥ (occupancyMatrix Phat π γ *ᵥ βπ))) := by
    funext k
    rw [dualPenalty_eq, valueFn_eq_mulVec (R := b), havg_fn]
  rw [hEq_fn]

/-- The occupancy-policy linear operator `D^π H^π : Matrix S (S × A) ℝ` from Theorem
(`main.tex:404–407`), mapping `x : S × A → ℝ` to `D^π x^π`. -/
noncomputable def occPolicyMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) : Matrix S (S × A) ℝ :=
  Matrix.of fun s sa ↦ occupancyMatrix Phat π γ s sa.1 * π sa.1 sa.2

/-- Action of `occPolicyMatrix Phat π γ` on any state-action vector `x` equals
`valueFn Phat x π γ`. -/
theorem occPolicyMatrix_mulVec [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) (x : S → A → ℝ) :
    occPolicyMatrix Phat π γ *ᵥ (fun sa : S × A ↦ x sa.1 sa.2) = valueFn Phat x π γ := by
  ext s
  rw [valueFn_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, occPolicyMatrix, Matrix.of_apply, policyAvg_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- The dual feasible set of occupancy-policy matrices `D = {D^π H^π | π ∈ Π}` (`main.tex:406`). -/
def occPolicyMatrixSet [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (γ : ℝ) : Set (Matrix S (S × A) ℝ) :=
  {M | ∃ π ∈ policySet S A, M = occPolicyMatrix Phat π γ}

/-- Helper rewriting the robust return of a single policy in terms of `occPolicyMatrix`. -/
private theorem robustReturn_nonRectSet_eq_occPolicyMatrix_sInf
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let M := occPolicyMatrix Phat π γ
    robustReturn (nonRectSet Phat p β) R π γ μ =
      sInf ((fun bk : (S → A → ℝ) × (S → ℝ) ↦
        μ ⬝ᵥ (M *ᵥ fun sa ↦ R sa.1 sa.2) -
          γ * (μ ⬝ᵥ (M *ᵥ fun sa ↦ bk.1 sa.1 sa.2)) *
            ((bk.2 ⬝ᵥ (M *ᵥ fun sa ↦ R sa.1 sa.2)) /
              (1 + γ * (bk.2 ⬝ᵥ (M *ᵥ fun sa ↦ bk.1 sa.1 sa.2))))) ''
        (radiusBallSet p β ×ˢ pertDirSet p)) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro M
  rw [robustReturn_nonRectSet_dual hpq hPhat hβ hValid R hπ hμ hγ0 hγ1]
  have hcont_pen := continuousOn_dualPenalty Phat R π γ μ
    (T := radiusBallSet p β ×ˢ pertDirSet p)
    fun ⟨b, k⟩ ⟨hb, hk⟩ ↦ ne_of_gt (denom_pos_of_nonRect hPhat hb hValid hk hπ hγ0 hγ1)
  have hne_prod := (nonempty_radiusBallSet (S := S) (A := A) (p := p) hβ).prod
    (nonempty_pertDirSet (S := S) p)
  have hbdd := ((isCompact_radiusBallSet p β).prod (isCompact_pertDirSet p)).image_of_continuousOn
    hcont_pen |>.bddAbove
  rw [sub_mul_sSup_eq_sInf hne_prod hbdd hγ0]
  congr 1
  ext z
  simp only [Set.mem_image]
  refine exists_congr fun ⟨b, k⟩ ↦ and_congr_right fun _ ↦ ?_
  have hMR : M *ᵥ (fun sa : S × A ↦ R sa.1 sa.2) = valueFn Phat R π γ :=
    occPolicyMatrix_mulVec Phat π γ R
  have hMb : M *ᵥ (fun sa : S × A ↦ b sa.1 sa.2) = valueFn Phat b π γ :=
    occPolicyMatrix_mulVec Phat π γ b
  rw [hMR, hMb, ← returnVal_eq_dot (R := R), ← returnVal_eq_dot (R := b),
    dualPenalty_eq_returnVal_mul]
  ring_nf

/-- **Optimal Robust Return Dual Theorem (`main.tex:404–407`):**
`J*_{U_p} = sup_{D ∈ D} inf_{(b, k) ∈ B_p × K_p} [μᵀ D R - γ (μᵀ D b) (kᵀ D R) / (1 + γ kᵀ D b)]`.
(Note: `main.tex:406` contains a missing-`γ` typographical slip writing `D^π = (I - P^π)⁻¹` instead
of `(I - γ P^π)⁻¹`; here `occPolicyMatrix` uses the true `D^π = (I - γ P^π)⁻¹`.) -/
theorem optRobustReturn_nonRectSet_dual [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {μ : S → ℝ} (hμ : IsProbDist μ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optRobustReturn (nonRectSet Phat p β) R γ μ =
      sSup ((fun M : Matrix S (S × A) ℝ ↦
        sInf ((fun bk : (S → A → ℝ) × (S → ℝ) ↦
          μ ⬝ᵥ (M *ᵥ fun sa ↦ R sa.1 sa.2) -
            γ * (μ ⬝ᵥ (M *ᵥ fun sa ↦ bk.1 sa.1 sa.2)) *
              ((bk.2 ⬝ᵥ (M *ᵥ fun sa ↦ R sa.1 sa.2)) /
                (1 + γ * (bk.2 ⬝ᵥ (M *ᵥ fun sa ↦ bk.1 sa.1 sa.2))))) ''
          (radiusBallSet p β ×ˢ pertDirSet p))) '' occPolicyMatrixSet Phat γ) := by
  rw [optRobustReturn_eq_sSup]
  congr 1
  ext y
  simp only [Set.mem_image, occPolicyMatrixSet, Set.mem_ofPred_eq, mem_policySet]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨occPolicyMatrix Phat π γ, ⟨π, hπ, rfl⟩,
      (robustReturn_nonRectSet_eq_occPolicyMatrix_sInf hpq hPhat hβ hValid R hπ hμ hγ0 hγ1).symm⟩
  · rintro ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    exact ⟨π, hπ,
      robustReturn_nonRectSet_eq_occPolicyMatrix_sInf hpq hPhat hβ hValid R hπ hμ hγ0 hγ1⟩

/-- **Counterexample to the literal `\min` typos in Appendix D
(`main.tex:1129, 1168, 1182, 1217`):**
On a valid 2-state, 1-action discounted MDP with `p = q = 2`, `γ = 1/2`, `β = 1/10`,
`Phat(·|s, 0) = (1/2, 1/2)`, `R(0, 0) = 1`, `R(1, 0) = 0`, `μ = (1/2, 1/2)`, the true robust
return satisfies `J^π_{U_2} < J^π`, whereas replacing `\max` with `\min` produces a value strictly
greater than `J^π` (since `k` can be negated to make the penalty strictly negative). -/
theorem dual_literal_min_counterexample :
    ∃ (Phat : Fin 2 → Fin 1 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) (π : Fin 2 → Fin 1 → ℝ)
      (μ : Fin 2 → ℝ),
      IsTransitionKernel Phat ∧ IsPolicy π ∧ IsProbDist μ ∧
      ValidUncertaintySet (nonRectSet Phat 2 (1 / 10)) ∧
      robustReturn (nonRectSet Phat 2 (1 / 10)) R π (1 / 2) μ <
        returnVal Phat R π (1 / 2) μ ∧
      returnVal Phat R π (1 / 2) μ <
        returnVal Phat R π (1 / 2) μ -
          (1 / 2) * sInf ((fun bk : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
            dualPenalty Phat R π (1 / 2) μ bk.1 bk.2) ''
            (radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)) := by
  let Phat : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
  let R : Fin 2 → Fin 1 → ℝ := fun s _ ↦ if s = 0 then 1 else 0
  let π : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hPhat : IsTransitionKernel Phat := by
    rw [isTransitionKernel_iff]
    intro s a; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [Phat], by simp [Phat]⟩
  have hπ : IsPolicy π := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [π], by simp [π]⟩
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num [μ], by simp [μ]⟩
  have hValid : ValidUncertaintySet (nonRectSet Phat 2 (1 / 10)) := by
    rw [validUncertaintySet_iff]
    intro P hP
    rw [isTransitionKernel_iff]
    intro s a
    rw [isProbDist_iff]
    refine ⟨fun s' ↦ ?_, hasUnitRowSums_iff.mp (mem_nonRectSet.mp hP).1 s a⟩
    have hle : |P s a s' - Phat s a s'| ≤ 1 / 10 :=
      (abs_le_lpNorm (p := 2) (fun sas' : (Fin 2 × Fin 1) × Fin 2 ↦
        P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) ((s, a), s')).trans
        (mem_nonRectSet.mp hP).2
    have h2 := neg_abs_le (P s a s' - Phat s a s')
    dsimp only [Phat] at hle h2
    linarith
  have hv_eq : valueFn Phat R π (1 / 2) = ![3 / 2, 1 / 2] := by
    symm
    refine valueFn_unique hPhat hπ R (by norm_num) (by norm_num) ?_
    ext s
    fin_cases s <;>
      simp [Phat, R, π, policyAvg_apply, Matrix.mulVec, dotProduct, policyKernel_apply,
        Fin.sum_univ_two] <;>
      norm_num
  let b₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 20
  have hb₀_mem : b₀ ∈ radiusBallSet 2 (1 / 10) := by
    rw [mem_radiusBallSet]
    refine ⟨fun _ _ ↦ by norm_num [b₀], ?_⟩
    have hsq : lpNorm 2 (fun sa : Fin 2 × Fin 1 ↦ b₀ sa.1 sa.2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [lpNorm_two_sq, Fintype.sum_prod_type]
      simp [b₀]
      norm_num
    nlinarith [lpNorm_nonneg 2 (fun sa : Fin 2 × Fin 1 ↦ b₀ sa.1 sa.2)]
  have hvb_eq : valueFn Phat b₀ π (1 / 2) = ![1 / 10, 1 / 10] := by
    symm
    refine valueFn_unique hPhat hπ b₀ (by norm_num) (by norm_num) ?_
    ext s
    fin_cases s <;>
      simp [Phat, b₀, π, policyAvg_apply, Matrix.mulVec, dotProduct, policyKernel_apply,
        Fin.sum_univ_two] <;>
      norm_num
  have hJb : occMeasure Phat π (1 / 2) μ ⬝ᵥ policyAvg π b₀ = 1 / 10 := by
    rw [← returnVal_eq_dot_occMeasure, returnVal_eq_dot, hvb_eq]
    simp [μ, dotProduct, Fin.sum_univ_two]
    norm_num
  let k_pos : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  have hk_pos_mem : k_pos ∈ pertDirSet 2 := by
    rw [mem_pertDirSet]
    refine ⟨?_, by simp [k_pos, Fin.sum_univ_two]; norm_num⟩
    have hsq : lpNorm 2 k_pos ^ 2 ≤ 1 ^ 2 := by
      rw [lpNorm_two_sq]; simp [k_pos, Fin.sum_univ_two]; norm_num
    nlinarith [lpNorm_nonneg 2 k_pos]
  let k_neg : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  have hk_neg_mem : k_neg ∈ pertDirSet 2 := by
    rw [mem_pertDirSet]
    refine ⟨?_, by simp [k_neg, Fin.sum_univ_two]; norm_num⟩
    have hsq : lpNorm 2 k_neg ^ 2 ≤ 1 ^ 2 := by
      rw [lpNorm_two_sq]; simp [k_neg, Fin.sum_univ_two]; norm_num
    nlinarith [lpNorm_nonneg 2 k_neg]
  have hpen_pos : dualPenalty Phat R π (1 / 2) μ b₀ k_pos = 1 / 20 := by
    rw [dualPenalty_eq, hJb, hv_eq, hvb_eq]
    simp [k_pos, dotProduct, Fin.sum_univ_two]
    norm_num
  have hpen_neg : dualPenalty Phat R π (1 / 2) μ b₀ k_neg = -1 / 20 := by
    rw [dualPenalty_eq, hJb, hv_eq, hvb_eq]
    simp [k_neg, dotProduct, Fin.sum_univ_two]
    norm_num
  have h22 : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ⟨by
      rw [← two_mul, inv_one]
      exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)⟩
  have hdual := robustReturn_nonRectSet_dual (γ := 1 / 2) h22
    hPhat.hasUnitRowSums (by norm_num) hValid R hπ hμ (by norm_num) (by norm_num)
  have hcont_pen := continuousOn_dualPenalty Phat R π (1 / 2) μ
    (T := radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)
    fun ⟨b, k⟩ ⟨hb, hk⟩ ↦
      ne_of_gt (denom_pos_of_nonRect hPhat.hasUnitRowSums hb hValid hk hπ (by norm_num)
        (by norm_num))
  have hcomp_img : IsCompact
      ((fun bk : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ dualPenalty Phat R π (1 / 2) μ bk.1 bk.2) ''
        (radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)) :=
    ((isCompact_radiusBallSet 2 (1 / 10)).prod (isCompact_pertDirSet 2)).image_of_continuousOn
      hcont_pen
  refine ⟨Phat, R, π, μ, hPhat, hπ, hμ, hValid, ?_, ?_⟩
  · rw [hdual]
    have hle : (1 / 20 : ℝ) ≤ sSup ((fun bk : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
        dualPenalty Phat R π (1 / 2) μ bk.1 bk.2) ''
        (radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)) := by
      rw [← hpen_pos]
      exact le_csSup hcomp_img.bddAbove ⟨(b₀, k_pos), ⟨hb₀_mem, hk_pos_mem⟩, rfl⟩
    linarith
  · have hle : sInf ((fun bk : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
        dualPenalty Phat R π (1 / 2) μ bk.1 bk.2) ''
        (radiusBallSet 2 (1 / 10) ×ˢ pertDirSet 2)) ≤ -1 / 20 := by
      rw [← hpen_neg]
      exact csInf_le hcomp_img.bddBelow ⟨(b₀, k_neg), ⟨hb₀_mem, hk_neg_mem⟩, rfl⟩
    linarith

end NonRectangularAndDualTheorems

end Papers.arxiv_2502_09432
