module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Limit cycles
   appearing from the perturbation of a cubic isochronous center", arXiv:2503.09014,
   https://arxiv.org/abs/2503.09014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09014.Defs
public import Papers.arxiv_2503_09014.ReturnMap

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2503_09014.AbelianStructure
import Papers.arxiv_2503_09014.ZeroBound

/-!
# Theorem 1.1: Upper Bound on Limit Cycles Bifurcating from $S_2^*$

Main theorem (Theorem 1.1 of Jihua Yang and Qipeng Zhang, *Limit cycles appearing from the
perturbation of a cubic isochronous center*, `arXiv:2503.09014`) proved under standard Lean
axioms:

## Main declarations

1. **`theorem_1_1_subannulus`**: for any compact level band `levelBand a b` (`0 < a ≤ b < 1`) and
   degree-`≤ n` polynomial perturbation `(f, g)` (`n ≥ 1`) whose Abelian integral `(1.5)` is not
   identically zero on `(0, 1)`, there exists `ε₀ > 0` such that for all `0 < |ε| < ε₀`, the
   perturbed system `(1.3)` has at most `4 * ((n + 1) / 2) + 1` limit cycles in `levelBand a b`.
2. **`theorem_1_1`** and **`theorem_1_1_ncard`**: the same upper bound `4 * ((n + 1) / 2) + 1`
   across every compact subset `K ⊆ s2StarPuncturedAnnulus`, both as a `Finset.card` bound and as
   finiteness + `Nat.card` bound on the full set of limit cycles inside `K`.
3. **`theorem_1_1_nonvacuity_witness`**: concrete non-vacuity verification instantiating
   `theorem_1_1` on `n = 1`, `f = 0`, `g = MvPolynomial.X 1`, and the nonempty compact band
   `levelBand (1 / 4) (3 / 4) ⊆ s2StarPuncturedAnnulus`.

## Source correspondence

- `main.tex:84–85` (Theorem 1.1), `main.tex:199` (zero-count bound).

## Formalization Notes

None in this module (the three Section 2 discrepancies affecting intermediate equations `(2.3)`,
`(2.10)`, and the unnumbered `dI₁/dh` equality (`main.tex:193–198`) at `M = 1` are documented and
repaired in `Papers/arxiv_2503_09014/AbelianStructure.lean` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09014

/-- Subannulus form of Theorem 1.1 (`main.tex:84–85`): if `I(h)` is not identically zero on
`(0, 1)` and `0 < a ≤ b < 1`, then for `0 < |ε| ≪ 1` the perturbed system `(1.3)` has at most
`4 * ((n + 1) / 2) + 1` limit cycles contained in `levelBand a b`. -/
theorem theorem_1_1_subannulus {n : ℕ} (hn : 1 ≤ n) {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hI : ∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral f g h ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ∀ S : Finset (Set (ℝ × ℝ)),
        (∀ Γ ∈ S, Γ ⊆ levelBand a b ∧
          IsPlanarLimitCycle (perturbedS2StarField f g ε) Set.univ Γ) →
        S.card ≤ 4 * ((n + 1) / 2) + 1 := by
  obtain ⟨a', b', δ, Ψ, ha', ha'a, hbb', hb', hδ_pos, hΨ_cd, hΨ_zero, hred⟩ :=
    returnMap_zero_set_reduction f g ha hab hb
  let K_bd : ℕ := 4 * ((n + 1) / 2) + 1
  have hΨ_cd_K : ContDiffOn ℝ (K_bd + 1) (Function.uncurry Ψ) (Ioo a' b' ×ˢ Ioo (-δ) δ) := by
    have hle : ((K_bd + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    simpa using hΨ_cd.of_le hle
  have hbound : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Icc a b → ∀ m : ℝ → ℕ,
      (∀ x ∈ S, 1 ≤ m x ∧ m x ≤ K_bd + 1 ∧ HasVanishingOrderAt (fun y ↦ Ψ y 0) x (m x)) →
      ∑ x ∈ S, m x ≤ K_bd := by
    intro S hSab m hm
    have hS01 : (S : Set ℝ) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨lt_of_lt_of_le ha (hSab hx).1, lt_of_le_of_lt (hSab hx).2 hb⟩
    refine abelianIntegral_vanishing_order_sum_le hn hf hg hI S hS01 m fun x hx ↦ ?_
    refine ⟨(hm x hx).1, ?_⟩
    have hx_ab : x ∈ Ioo a' b' := (Icc_subset_Ioo ha'a hbb') (hSab hx)
    have hnhds : (fun y ↦ Ψ y 0) =ᶠ[𝓝 x] fun y ↦ -abelianIntegral f g y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_ab] with y hy
      exact hΨ_zero y hy
    have hneg : HasVanishingOrderAt (fun y ↦ -abelianIntegral f g y) x (m x) :=
      (HasVanishingOrderAt.congr_nhds hnhds).mp (hm x hx).2.2
    simpa only [neg_neg] using hneg.fun_neg
  obtain ⟨ε₁, hε₁, hpert⟩ := perturbation_zero_count_le hab isOpen_Ioo
    (Icc_subset_Ioo ha'a hbb') hδ_pos hΨ_cd_K hbound
  refine ⟨ε₁, hε₁.1, fun ε hε_pos hε_lt S hS ↦ ?_⟩
  have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
  have hε_in₁ : ε ∈ Ioo (-ε₁) ε₁ := abs_lt.mp hε_lt
  have hε_inδ : ε ∈ Ioo (-δ) δ :=
    Ioo_subset_Ioo (neg_le_neg hε₁.2.le) hε₁.2.le hε_in₁
  obtain ⟨T, hTab, hTzero, hS_le_T⟩ := hred ε hε_inδ hε_ne S fun Γ hΓ ↦
    ⟨(hS Γ hΓ).1, (hS Γ hΓ).2.isNonConstPeriodicOrbit⟩
  exact hS_le_T.trans (hpert ε hε_in₁ T hTab hTzero)

/-- **Theorem 1.1 (`main.tex:84–85`)**: if the Abelian integral `I(h)` of `(1.5)` is not
identically zero on `(0, 1)`, then for any `n ≥ 1` and any compact subset
`K ⊆ s2StarPuncturedAnnulus`, system `(1.3)` has at most `4 * ((n + 1) / 2) + 1` limit cycles
contained in `K` for all sufficiently small `|ε| > 0`. -/
theorem theorem_1_1 {n : ℕ} (hn : 1 ≤ n) {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hI : ∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral f g h ≠ 0)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK_sub : K ⊆ s2StarPuncturedAnnulus) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ∀ S : Finset (Set (ℝ × ℝ)),
        (∀ Γ ∈ S, Γ ⊆ K ∧
          IsPlanarLimitCycle (perturbedS2StarField f g ε) Set.univ Γ) →
        S.card ≤ 4 * ((n + 1) / 2) + 1 := by
  by_cases hKne : K.Nonempty
  · let HK : Set ℝ := firstIntegralH '' K
    have hHK_comp : IsCompact HK :=
      hK.image_of_continuousOn (contDiffOn_firstIntegralH.continuousOn.mono hK_sub)
    have hHK_ne : HK.Nonempty := hKne.image firstIntegralH
    have hHK_sub : HK ⊆ Ioo (0 : ℝ) 1 := by
      rintro _ ⟨p, hpK, rfl⟩
      exact (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp (hK_sub hpK)).2
    let a : ℝ := sInf HK
    let b : ℝ := sSup HK
    have ha_mem : a ∈ HK := hHK_comp.sInf_mem hHK_ne
    have hb_mem : b ∈ HK := hHK_comp.sSup_mem hHK_ne
    have ha_pos : 0 < a := (hHK_sub ha_mem).1
    have hb_lt : b < 1 := (hHK_sub hb_mem).2
    have hab : a ≤ b := csInf_le hHK_comp.bddBelow hb_mem
    have hK_band : K ⊆ levelBand a b := fun p hpK ↦ by
      rw [mem_levelBand_iff]
      refine ⟨hK_sub hpK, ?_, ?_⟩
      · exact csInf_le hHK_comp.bddBelow (mem_image_of_mem firstIntegralH hpK)
      · exact le_csSup hHK_comp.bddAbove (mem_image_of_mem firstIntegralH hpK)
    obtain ⟨ε₀, hε₀, hbound⟩ := theorem_1_1_subannulus hn hf hg hI ha_pos hab hb_lt
    refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt S hS ↦ hbound ε hε_pos hε_lt S fun Γ hΓ ↦ ?_⟩
    exact ⟨(hS Γ hΓ).1.trans hK_band, (hS Γ hΓ).2⟩
  · rw [not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, fun ε _ _ S hS ↦ ?_⟩
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Γ hΓ
      obtain ⟨_, γ, _, _, _, hΓeq⟩ :=
        isNonConstPeriodicOrbit_iff.mp (isPlanarLimitCycle_iff.mp (hS Γ hΓ).2).1
      have hmem : γ 0 ∈ (∅ : Set (ℝ × ℝ)) := hKne ▸ (hS Γ hΓ).1 (hΓeq ▸ ⟨0, rfl⟩)
      exact hmem
    simp [hS_empty]

/-- Cardinality/finiteness form of Theorem 1.1 (`main.tex:84–85`): for all sufficiently small
`|ε| > 0`, the set of limit cycles of `(1.3)` contained in a compact `K ⊆ s2StarPuncturedAnnulus`
is finite of cardinality at most `4 * ((n + 1) / 2) + 1`. -/
theorem theorem_1_1_ncard {n : ℕ} (hn : 1 ≤ n) {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hI : ∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral f g h ≠ 0)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK_sub : K ⊆ s2StarPuncturedAnnulus) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      let L := {Γ : Set (ℝ × ℝ) |
        Γ ⊆ K ∧ IsPlanarLimitCycle (perturbedS2StarField f g ε) Set.univ Γ}
      L.Finite ∧ Nat.card L ≤ 4 * ((n + 1) / 2) + 1 := by
  classical
  obtain ⟨ε₀, hε₀, hbound⟩ := theorem_1_1 hn hf hg hI hK hK_sub
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  dsimp only
  let L : Set (Set (ℝ × ℝ)) :=
    {Γ : Set (ℝ × ℝ) | Γ ⊆ K ∧ IsPlanarLimitCycle (perturbedS2StarField f g ε) Set.univ Γ}
  have hfin : L.Finite := by
    by_contra hnot
    have hinf : L.Infinite := hnot
    obtain ⟨S, hSL, hScard⟩ := hinf.exists_subset_card_eq (4 * ((n + 1) / 2) + 2)
    have hle := hbound ε hε_pos hε_lt S fun Γ hΓ ↦ hSL (Finset.mem_coe.mpr hΓ)
    omega
  refine ⟨hfin, ?_⟩
  let _ : Fintype L := hfin.fintype
  rw [Nat.card_eq_fintype_card, ← hfin.card_toFinset]
  exact hbound ε hε_pos hε_lt hfin.toFinset fun Γ hΓ ↦ hfin.mem_toFinset.mp hΓ

/-- Non-vacuity witness for `theorem_1_1`: the concrete perturbation `n = 1`, `f = 0`,
`g = MvPolynomial.X 1` on the nonempty compact band `K = levelBand (1 / 4) (3 / 4)` satisfies
every hypothesis of `theorem_1_1`, with `abelianIntegral 0 (MvPolynomial.X 1) (1 / 2) = -π ≠ 0`
and upper bound `5`. -/
theorem theorem_1_1_nonvacuity_witness :
    let n : ℕ := 1
    let f : MvPolynomial (Fin 2) ℝ := 0
    let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let K : Set (ℝ × ℝ) := levelBand (1 / 4) (3 / 4)
    1 ≤ n ∧ f.totalDegree ≤ n ∧ g.totalDegree ≤ n ∧
      (∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral f g h ≠ 0) ∧
      IsCompact K ∧ K.Nonempty ∧ K ⊆ s2StarPuncturedAnnulus ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∀ S : Finset (Set (ℝ × ℝ)),
          (∀ Γ ∈ S, Γ ⊆ K ∧
            IsPlanarLimitCycle (perturbedS2StarField f g ε) Set.univ Γ) →
          S.card ≤ 5 := by
  dsimp only
  have h1 : 1 ≤ (1 : ℕ) := le_rfl
  have hf : (0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  have hg : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have hI : ∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral 0 (MvPolynomial.X 1) h ≠ 0 := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [abelianIntegral_zero_X_one (1 / 2) ⟨by norm_num, by norm_num⟩]
    nlinarith [Real.pi_pos]
  have hKc : IsCompact (levelBand (1 / 4) (3 / 4)) :=
    isCompact_levelBand (by norm_num) (by norm_num)
  have hKsub : levelBand (1 / 4) (3 / 4) ⊆ s2StarPuncturedAnnulus :=
    fun _ hp ↦ (mem_levelBand_iff.mp hp).1
  have hKne : (levelBand (1 / 4) (3 / 4)).Nonempty := by
    refine ⟨(Real.sqrt (1 / 2), (0 : ℝ)), ?_⟩
    rw [mem_levelBand_iff]
    have hp_ne : (Real.sqrt (1 / 2), (0 : ℝ)) ≠ (0, 0) := by
      intro h0
      have hfst := congrArg Prod.fst h0
      simp only at hfst
      have hpos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have habs : |Real.sqrt (1 / 2) - (0 : ℝ)| < 1 := by
      rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hH : firstIntegralH (Real.sqrt (1 / 2), (0 : ℝ)) = 1 / 2 := by
      rw [firstIntegralH_apply]
      dsimp only
      rw [zero_pow two_ne_zero, mul_zero, add_zero, add_zero, div_one, hsq]
    exact ⟨mem_s2StarPuncturedAnnulus_iff.mpr ⟨hp_ne, habs⟩, by rw [hH]; norm_num,
      by rw [hH]; norm_num⟩
  obtain ⟨ε₀, hε₀, hbound⟩ := theorem_1_1 h1 hf hg hI hKc hKsub
  refine ⟨h1, hf, hg, hI, hKc, hKne, hKsub, ε₀, hε₀, fun ε hε_pos hε_lt S hS ↦ ?_⟩
  exact (hbound ε hε_pos hε_lt S hS).trans (by norm_num)

end Papers.arxiv_2503_09014

end
