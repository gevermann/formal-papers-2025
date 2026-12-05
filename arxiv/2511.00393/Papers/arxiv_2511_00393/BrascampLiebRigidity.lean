module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi, Chengjie Yu, "Sharp
   Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393, https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntCuboid

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Papers.arxiv_2511_00393.BrascampLiebInequality

/-!
# Discrete Brascamp–Lieb Rigidity and Loomis–Whitney Inequalities on Integer Lattices

This module formalizes the rigidity characterization for the discrete Brascamp–Lieb inequality on
the integer lattice $\mathbb{Z}^n$ (`Fin n → ℤ`, $n \ge 2$) together with the discrete
Loomis–Whitney inequality, its Cartesian-product rigidity characterization, and the
three-dimensional
cube counterexample showing that the exponent $n - 1$ requires coordinate-omitting projections, from
Yongjie Shi and Chengjie Yu, *"Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev
inequality on integer lattices"* (`arXiv:2511.00393v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_00393.ncard_le_prod_ncard_proj`,
  `Papers.arxiv_2511_00393.ncard_eq_prod_ncard_proj_of_eq_pi`,
  `Papers.arxiv_2511_00393.ncard_eq_prod_ncard_proj_iff`: cardinality bound
  $|A| \le \prod_{i=1}^n |\pi_i(A)|$ and Cartesian-product equality characterization for finite
  subsets $A \subseteq \mathbb{Z}^n$.
- `Papers.arxiv_2511_00393.lpNorm_one_coordMax_smul_indicator_of_eq_pi`: exact counting-measure
  $L^1$ norm of `coordMax i (c • A.indicator 1)` for a nonempty finite Cartesian-product subset
  $A \subseteq \mathbb{Z}^n$.
- `Papers.arxiv_2511_00393.lpNorm_eq_prod_coordMax_rpow_iff`: rigidity of the discrete
  Brascamp–Lieb inequality characterizing equality in
  $\|f\|_{n/(n-1)} \le (\prod_{i=1}^n \|f_i\|_1)^{1/n}$ by $f = c \cdot \mathbf{1}_A$ with
  $c > 0$ and $A = \prod_{i=1}^n \pi_i(A)$.
- `Papers.arxiv_2511_00393.ncard_pow_le_prod_ncard_coordDrop`,
  `Papers.arxiv_2511_00393.ncard_pow_eq_prod_ncard_coordDrop_iff`: discrete Loomis–Whitney
  inequality $|A|^{n-1} \le \prod_{i=1}^n |\widehat{\pi}_i(A)|$ in terms of the $(n-1)$-dimensional
  coordinate-omitting projections `coordDrop i '' A`, with equality if and only if
  $A = \prod_{i=1}^n \pi_i(A)$.
- `Papers.arxiv_2511_00393.exists_counterexample_loomis_whitney_proj`: explicit counterexample on
  the unit cube $\{0, 1\}^3 \subseteq \mathbb{Z}^3$ showing that the exponent $n - 1$ cannot be
  paired with the one-dimensional coordinate projections $\pi_i(A)$ for $n \ge 3$.

## Source correspondence

- `Sharp-Gagliardo-Nirenberg-2025-10-30.tex` (`arXiv:2511.00393v1`), Section 1
  (`\label{thm-BL}`, lines 180–202) and Section 3 (proof of `\label{thm-BL}`,
  lines 240–317):
  - Discrete Brascamp–Lieb rigidity (`\label{thm-BL}`, lines 180–188 and
    249–266, 304–317): `Papers.arxiv_2511_00393.lpNorm_eq_prod_coordMax_rpow_iff`,
    `Papers.arxiv_2511_00393.lpNorm_one_coordMax_smul_indicator_of_eq_pi`.
  - Discrete Loomis–Whitney inequality and Cartesian-product rigidity (`\label{eq-LM}`,
    lines 198–202): `Papers.arxiv_2511_00393.ncard_pow_le_prod_ncard_coordDrop`,
    `Papers.arxiv_2511_00393.ncard_pow_eq_prod_ncard_coordDrop_iff`,
    `Papers.arxiv_2511_00393.ncard_le_prod_ncard_proj`,
    `Papers.arxiv_2511_00393.ncard_eq_prod_ncard_proj_of_eq_pi`,
    `Papers.arxiv_2511_00393.ncard_eq_prod_ncard_proj_iff`.

## Formalization Notes

- In Section 1 (`Sharp-Gagliardo-Nirenberg-2025-10-30.tex`, `arXiv:2511.00393v1`,
  lines 198–202), substituting $f = \chi_A$ into `\eqref{eq-BL}` is written as
  $|A|^{n-1} \le \prod_{i=1}^n \pi_i(A)$, whereas Section 2 (line 212) defines
  $\pi_i : \mathbb{Z}^n \to \mathbb{Z}$ as the one-dimensional coordinate projection
  $(z_1, \dots, z_n) \mapsto z_i$. Beyond the omitted cardinality bars around each factor on the
  right-hand side, for $n \ge 3$ the inequality $|A|^{n-1} \le \prod_{i=1}^n |\pi_i(A)|$ does not
  hold for one-dimensional projections: on the discrete cube
  $Q = \{0, 1\}^3 \subseteq \mathbb{Z}^3$
  (`Papers.arxiv_2511_00393.exists_counterexample_loomis_whitney_proj`), $|Q|^{3-1} = 8^2 = 64$
  whereas $\prod_{i=1}^3 |\pi_i(Q)| = 2^3 = 8$. Evaluating `coordMax i (A.indicator 1)` in
  `\eqref{eq-BL}` instead yields the indicator of the $(n-1)$-dimensional coordinate-omitting
  projection $\widehat{\pi}_i(A) = \mathrm{coordDrop}\;i\;''\;A \subseteq \mathbb{Z}^{n-1}$, giving
  the sharp discrete Loomis–Whitney inequality $|A|^{n-1} \le \prod_{i=1}^n |\widehat{\pi}_i(A)|$
  with equality if and only if $A = \prod_{i=1}^n \pi_i(A)$
  (`Papers.arxiv_2511_00393.ncard_pow_le_prod_ncard_coordDrop`,
  `Papers.arxiv_2511_00393.ncard_pow_eq_prod_ncard_coordDrop_iff`), alongside the one-dimensional
  projection bound $|A| \le \prod_{i=1}^n |\pi_i(A)|$
  (`Papers.arxiv_2511_00393.ncard_le_prod_ncard_proj`,
  `Papers.arxiv_2511_00393.ncard_eq_prod_ncard_proj_iff`).
-/

public section

namespace Papers.arxiv_2511_00393

open scoped ENNReal
open Combinatorics.Grid

/-! ### Cartesian-product projection and indicator evaluation -/

section ProductProjection

/-- For any finite subset $A \subseteq \mathbb{Z}^n$, the cardinality $|A|$ is bounded above by the
product $\prod_{i=1}^n |\pi_i(A)|$ of the cardinalities of its one-dimensional coordinate
projections. -/
theorem ncard_le_prod_ncard_proj {n : ℕ} {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    A.ncard ≤ ∏ i : Fin n, ((· i) '' A).ncard := by
  classical
  let S : Fin n → Finset ℤ := fun i ↦ (hA.image (· i)).toFinset
  let F : Finset (Fin n → ℤ) := Fintype.piFinset S
  have hsub : A ⊆ (F : Set (Fin n → ℤ)) := fun z hz ↦ by
    simp only [F, S, Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset, Set.mem_image]
    exact fun i ↦ ⟨z, hz, rfl⟩
  have hle : A.ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub F.finite_toSet
  rw [Fintype.card_piFinset] at hle
  exact hle.trans_eq <|
    Finset.prod_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card _ (hA.image (· i))).symm

/-- For any finite subset $A \subseteq \mathbb{Z}^n$ satisfying $A = \prod_{i=1}^n \pi_i(A)$, the
cardinality $|A|$ equals the product $\prod_{i=1}^n |\pi_i(A)|$ of the cardinalities of its
one-dimensional coordinate projections. -/
theorem ncard_eq_prod_ncard_proj_of_eq_pi {n : ℕ} {A : Set (Fin n → ℤ)} (hA : A.Finite)
    (hprod : A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A) :
    A.ncard = ∏ i : Fin n, ((· i) '' A).ncard := by
  classical
  let S : Fin n → Finset ℤ := fun i ↦ (hA.image (· i)).toFinset
  let F : Finset (Fin n → ℤ) := Fintype.piFinset S
  have hcoe : (F : Set (Fin n → ℤ)) = A := by rw [hprod]; ext z; simp [F, S]
  have hcard : A.ncard = F.card := by rw [← hcoe, Set.ncard_coe_finset]
  rw [hcard, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card _ (hA.image (· i))).symm

/-- For any finite subset $A \subseteq \mathbb{Z}^n$, equality $|A| = \prod_{i=1}^n |\pi_i(A)|$
holds if and only if $A$ equals the Cartesian product $\prod_{i=1}^n \pi_i(A)$ of its
one-dimensional coordinate projections. -/
theorem ncard_eq_prod_ncard_proj_iff {n : ℕ} {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    A.ncard = ∏ i : Fin n, ((· i) '' A).ncard ↔
      A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A := by
  classical
  refine ⟨fun heq ↦ ?_, ncard_eq_prod_ncard_proj_of_eq_pi hA⟩
  let S : Fin n → Finset ℤ := fun i ↦ (hA.image (· i)).toFinset
  let F : Finset (Fin n → ℤ) := Fintype.piFinset S
  have hcoe : (F : Set (Fin n → ℤ)) = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A := by
    ext z; simp [F, S]
  have hsub : A ⊆ (F : Set (Fin n → ℤ)) := by rw [hcoe]; exact fun z hz i _ ↦ ⟨z, hz, rfl⟩
  have hFcard : (F : Set (Fin n → ℤ)).ncard = ∏ i : Fin n, ((· i) '' A).ncard := by
    rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card _ (hA.image (· i))).symm
  rw [← hcoe]
  exact Set.eq_of_subset_of_ncard_le hsub (hFcard.trans heq.symm).le F.finite_toSet

private lemma coordMax_smul_indicator_eq {n : ℕ} (i : Fin n) {c : ℝ} (hc : 0 ≤ c)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    coordMax i (c • A.indicator (1 : (Fin n → ℤ) → ℝ)) =
      c • (coordDrop i '' A).indicator (1 : ({j : Fin n // j ≠ i} → ℤ) → ℝ) := by
  let f : (Fin n → ℤ) → ℝ := c • A.indicator (1 : (Fin n → ℤ) → ℝ)
  have hf : f.support.Finite := hA.subset fun z hz ↦ by
    by_contra hzA; exact hz (by simp [f, hzA])
  have hf0 : 0 ≤ f := fun z ↦
    mul_nonneg hc (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  ext w
  by_cases hw : w ∈ coordDrop i '' A
  · rcases hw with ⟨z, hzA, rfl⟩
    have hle : c ≤ coordMax i f (coordDrop i z) := by
      have hval : f (coordInsert i (coordDrop i z) (z i)) = c := by
        rw [coordInsert_coordDrop]; simp [f, hzA]
      exact hval ▸ le_coordMax i hf (coordDrop i z) (z i)
    obtain ⟨t, ht⟩ := exists_coordInsert_eq_coordMax i hf (coordDrop i z)
    have hge : coordMax i f (coordDrop i z) ≤ c := by
      rw [← ht]
      calc
        f (coordInsert i (coordDrop i z) t)
          = c * A.indicator (1 : (Fin n → ℤ) → ℝ) (coordInsert i (coordDrop i z) t) := rfl
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left
            (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _) hc
        _ = c := mul_one c
    have hmem : coordDrop i z ∈ coordDrop i '' A := ⟨z, hzA, rfl⟩
    simp [f, hmem, le_antisymm hge hle]
  · have hzero : coordMax i f w = 0 := by
      refine (coordMax_eq_zero_iff i hf hf0 w).mpr fun t ↦ ?_
      have hnotA : coordInsert i w t ∉ A := fun hzA ↦
        hw ⟨coordInsert i w t, hzA, coordDrop_coordInsert i w t⟩
      simp [f, hnotA]
    simp [f, hw, hzero]

private lemma lpNorm_one_coordMax_indicator {n : ℕ} (i : Fin n) {A : Set (Fin n → ℤ)}
    (hA : A.Finite) :
    MeasureTheory.lpNorm (coordMax i (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
      MeasureTheory.Measure.count =
      ((coordDrop i '' A).ncard : ℝ) := by
  have h1 : A.indicator (1 : (Fin n → ℤ) → ℝ) = (1 : ℝ) • A.indicator 1 := (one_smul _ _).symm
  rw [h1, coordMax_smul_indicator_eq i zero_le_one hA, one_smul,
    lpNorm_one_indicator_one_count (hA.image (coordDrop i))]

/-- For a nonempty finite subset $A \subseteq \mathbb{Z}^n$ satisfying $A = \prod_{j=1}^n \pi_j(A)$
and $c \ge 0$, the counting-measure $L^1$ norm of `coordMax i (c • A.indicator 1)` equals
$c \prod_{j \ne i} |\pi_j(A)|$. -/
theorem lpNorm_one_coordMax_smul_indicator_of_eq_pi {n : ℕ} (i : Fin n) {c : ℝ} (hc : 0 ≤ c)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty)
    (hprod : A = Set.pi Set.univ fun j : Fin n ↦ (· j) '' A) :
    MeasureTheory.lpNorm (coordMax i (c • A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
      MeasureTheory.Measure.count =
      c * ∏ j ∈ Finset.univ.erase i, (((· j) '' A).ncard : ℝ) := by
  have hc_norm : (‖c‖₊ : ℝ) = c := (coe_nnNorm c).trans (Real.norm_of_nonneg hc)
  rw [coordMax_smul_indicator_eq i hc hA, MeasureTheory.lpNorm_const_smul, hc_norm,
    lpNorm_one_indicator_one_count (hA.image (coordDrop i))]
  congr 1
  have himg : coordSplitEquiv i '' A = (coordDrop i '' A) ×ˢ ((· i) '' A) := by
    ext ⟨w, t⟩
    simp only [Set.mem_image, coordSplitEquiv_apply, Prod.mk.injEq, Set.mem_prod]
    constructor
    · rintro ⟨z, hzA, rfl, rfl⟩
      exact ⟨⟨z, hzA, rfl⟩, ⟨z, hzA, rfl⟩⟩
    · rintro ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, rfl⟩⟩
      refine ⟨coordInsert i (coordDrop i z₁) (z₂ i), ?_,
        coordDrop_coordInsert i (coordDrop i z₁) (z₂ i),
        coordInsert_apply_self i (coordDrop i z₁) (z₂ i)⟩
      rw [hprod]
      intro k _
      by_cases hk : k = i
      · subst hk
        exact ⟨z₂, hz₂, (coordInsert_apply_self k (coordDrop k z₁) (z₂ k)).symm⟩
      · exact ⟨z₁, hz₁, (coordInsert_apply_ne i (coordDrop i z₁) (z₂ i) hk).symm⟩
  have hmul : A.ncard = ((· i) '' A).ncard * (coordDrop i '' A).ncard := by
    rw [← Set.ncard_image_of_injective A (coordSplitEquiv i).injective, himg, Set.ncard_prod,
      mul_comm]
  have hpi := ncard_eq_prod_ncard_proj_of_eq_pi hA hprod
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((· j) '' A).ncard) (Finset.mem_univ i)] at hpi
  have hpos : 0 < ((· i) '' A).ncard := (Set.ncard_pos (hA.image (· i))).mpr (hAne.image (· i))
  have hcard_eq : (coordDrop i '' A).ncard =
      ∏ j ∈ Finset.univ.erase i, ((· j) '' A).ncard :=
    Nat.eq_of_mul_eq_mul_left hpos (hmul.symm.trans hpi)
  rw [hcard_eq, Nat.cast_prod]

end ProductProjection

/-! ### Discrete Brascamp–Lieb rigidity -/

section BrascampLiebRigidity

private lemma eq_coordMax_last_of_sum_snoc_slice_eq {n : ℕ} {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S)) {t : ℤ}
    (heq : ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), f (Fin.snoc x t) =
      MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1 MeasureTheory.Measure.count)
    (x : Fin n → ℤ) :
    f (Fin.snoc x t) = coordMax (Fin.last n) f (fun j ↦ x (j.1.castPred j.2)) := by
  classical
  let U : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ S
  rw [lpNorm_one_coordMax_last_eq_sum hf hfS] at heq
  have hpt_le : ∀ y : Fin n → ℤ,
      f (Fin.snoc y t) ≤ coordMax (Fin.last n) f (fun j ↦ y (j.1.castPred j.2)) :=
    fun y ↦ by rw [← coordInsert_last_eq_snoc]; exact le_coordMax (Fin.last n) hf _ t
  by_cases hxU : x ∈ U
  · exact (Finset.sum_eq_sum_iff_of_le fun y _ ↦ hpt_le y).mp heq x hxU
  · have hzero_max : coordMax (Fin.last n) f (fun j ↦ x (j.1.castPred j.2)) = 0 := by
      refine (coordMax_eq_zero_iff (Fin.last n) hf hf0 _).mpr fun s ↦ ?_
      rw [coordInsert_last_eq_snoc]
      by_contra hne
      apply hxU
      rw [Fintype.mem_piFinset]
      intro i
      have hSi := Fintype.mem_piFinset.mp (hfS (Function.mem_support.mpr hne)) (Fin.castSucc i)
      simpa [Fin.snoc_castSucc] using hSi
    rw [hzero_max]
    exact le_antisymm ((hpt_le x).trans_eq hzero_max) (hf0 _)

private lemma lpNorm_eq_prod_coordMax_rpow_of_eq_smul_indicator {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) {c : ℝ} {A : Set (Fin n → ℤ)}
    (hc : 0 < c) (hprod : A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A)
    (hfeq : f = c • A.indicator (1 : (Fin n → ℤ) → ℝ)) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
        (1 / (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos hnm1_pos
  have hA : A.Finite := hf.subset fun z hzA ↦ by
    rw [hfeq, Function.mem_support]; simp [hzA, hc.ne']
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hf0 : f = 0 := by rw [hfeq]; ext; simp
    rw [hf0, MeasureTheory.lpNorm_zero]
    have hcoord0 : coordMax ⟨0, by omega⟩ (0 : (Fin n → ℤ) → ℝ) = 0 := by
      ext w
      exact (coordMax_eq_zero_iff ⟨0, by omega⟩ (by simp) (le_refl 0) w).mpr fun _ ↦ rfl
    have hprod0 : ∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i (0 : (Fin n → ℤ) → ℝ)) 1
          MeasureTheory.Measure.count = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩)
        (by rw [hcoord0, MeasureTheory.lpNorm_zero])
    rw [hprod0, Real.zero_rpow (one_div_ne_zero hn_pos.ne')]
  · rw [hfeq]
    have hlhs : MeasureTheory.lpNorm (c • A.indicator (1 : (Fin n → ℤ) → ℝ))
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count =
        c * (A.ncard : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      have hc_norm : (‖c‖₊ : ℝ) = c := (coe_nnNorm c).trans (Real.norm_of_nonneg hc.le)
      rw [MeasureTheory.lpNorm_const_smul, hc_norm,
        lpNorm_indicator_one_count hp_pos hA, one_div_div]
    let L : Fin n → ℝ := fun j ↦ (((· j) '' A).ncard : ℝ)
    have hcard_prod : (A.ncard : ℝ) = ∏ j : Fin n, L j := by
      rw [ncard_eq_prod_ncard_proj_of_eq_pi hA hprod, Nat.cast_prod]
    have hA_pos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr hAne)
    have herase_prod : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, L j =
        (A.ncard : ℝ) ^ (n - 1) := by
      apply mul_left_cancel₀ hA_pos.ne'
      calc
        (A.ncard : ℝ) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, L j
          = (∏ i : Fin n, L i) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, L j := by
              rw [hcard_prod]
        _ = ∏ i : Fin n, (L i * ∏ j ∈ Finset.univ.erase i, L j) :=
              Finset.prod_mul_distrib.symm
        _ = ∏ _i : Fin n, (A.ncard : ℝ) := Finset.prod_congr rfl fun i _ ↦ by
              rw [Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i), hcard_prod]
        _ = (A.ncard : ℝ) ^ n := by simp
        _ = (A.ncard : ℝ) * (A.ncard : ℝ) ^ (n - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hrhs_prod : ∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i (c • A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
          MeasureTheory.Measure.count =
        c ^ n * (A.ncard : ℝ) ^ (n - 1) := by
      simp_rw [lpNorm_one_coordMax_smul_indicator_of_eq_pi _ hc.le hA hAne hprod]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        herase_prod]
    rw [hlhs, hrhs_prod, Real.mul_rpow (pow_nonneg hc.le n) (pow_nonneg hA_pos.le _),
      ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le, mul_one_div_cancel hn_pos.ne',
      Real.rpow_one, ← Real.rpow_natCast (A.ncard : ℝ) (n - 1), ← Real.rpow_mul hA_pos.le]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_one, mul_one_div]

private lemma slice_eq_of_succ_lpNorm_eq {n : ℕ} (hn : 2 ≤ n) {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (heq : MeasureTheory.lpNorm f
      (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (∏ k : Fin (n + 1),
        MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
        (1 / ((n + 1 : ℕ) : ℝ)))
    {t : ℤ} (ht : t ∈ (· (Fin.last n)) '' f.support) :
    (MeasureTheory.lpNorm (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count =
      (∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
          MeasureTheory.Measure.count) ^ (1 / (n : ℝ))) ∧
    (∀ x : Fin n → ℤ,
      f (Fin.snoc x t) =
        coordMax (Fin.last n) f (fun j ↦ x (j.1.castPred j.2))) := by
  classical
  let S : Finset ℤ := Finset.univ.biUnion fun k : Fin (n + 1) ↦ hf.toFinset.image (· k)
  have hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S) := fun z hz ↦ by
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun k ↦ Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hz)⟩
  let U : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ S
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp_eq : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)) = ((n : ℝ) + 1) / (n : ℝ) := by
    push_cast; ring
  have hp_pos : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have hprod_nn : 0 ≤ ∏ k : Fin (n + 1),
      MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count :=
    Finset.prod_nonneg fun _ _ ↦ MeasureTheory.lpNorm_nonneg
  have hpow_eq :
      MeasureTheory.lpNorm f
          (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)))
          MeasureTheory.Measure.count ^ (((n : ℝ) + 1) / (n : ℝ)) =
        (∏ k : Fin (n + 1),
          MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
          (1 / (n : ℝ)) := by
    rw [heq, ← Real.rpow_mul hprod_nn]; congr 1; push_cast; field_simp [hn_pos.ne']
  obtain ⟨hstep4, hchain_right⟩ := succ_sum_rpow_chain hn hf hf0 hfS
    (fun hg hg0 ↦ lpNorm_le_prod_coordMax_rpow hn hg hg0)
  have hsum_lhs :
      MeasureTheory.lpNorm f
          (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)))
          MeasureTheory.Measure.count ^ (((n : ℝ) + 1) / (n : ℝ)) =
        ∑ s ∈ S, ∑ x ∈ U, f (Fin.snoc x s) ^ (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [hp_eq, sum_rpow_finSucc_eq hp_pos hf0 hfS]
  have hstep4_eq : ∀ s ∈ S,
      ∑ x ∈ U, f (Fin.snoc x s) ^ (((n : ℝ) + 1) / (n : ℝ)) =
        (∏ i : Fin n,
          MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x s))) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ))) *
          MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ)) :=
    (Finset.sum_eq_sum_iff_of_le hstep4).mp
      (le_antisymm (Finset.sum_le_sum hstep4) (by linarith [hpow_eq, hsum_lhs, hchain_right]))
  rcases ht with ⟨z, hz, rfl⟩
  have htS : z (Fin.last n) ∈ S := Fintype.mem_piFinset.mp (hfS hz) (Fin.last n)
  have hxU : Fin.init z ∈ U :=
    Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp (hfS hz) (Fin.castSucc i)
  have hfz_pos : 0 < f (Fin.snoc (Fin.init z) (z (Fin.last n))) := by
    rw [Fin.snoc_init_self]; exact lt_of_le_of_ne (hf0 z) (Ne.symm hz)
  have hIn1_pos :
      0 < ∑ x ∈ U, f (Fin.snoc x (z (Fin.last n))) ^ (((n : ℝ) + 1) / (n : ℝ)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hfz_pos (((n : ℝ) + 1) / (n : ℝ)))
      (Finset.single_le_sum
        (f := fun x : Fin n → ℤ ↦ f (Fin.snoc x (z (Fin.last n))) ^ (((n : ℝ) + 1) / (n : ℝ)))
        (fun _ _ ↦ Real.rpow_nonneg (hf0 _) _) hxU)
  obtain ⟨h3, h1⟩ := slice_rpow_bound hn hf hf0 hfS
    (fun hg hg0 ↦ lpNorm_le_prod_coordMax_rpow hn hg hg0) (z (Fin.last n))
  have h2 : (∑ x ∈ U, f (Fin.snoc x (z (Fin.last n)))) ^ (1 / (n : ℝ)) ≤
      MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1 MeasureTheory.Measure.count ^
        (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hf0 _)
      (sum_snoc_slice_le_lpNorm_last hf hfS (z (Fin.last n))) (by positivity)
  have hprod_le := mul_le_mul h1 h2
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hf0 _) _)
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
  have hmul_eq := le_antisymm hprod_le (by linarith [h3, hstep4_eq (z (Fin.last n)) htS])
  have hfactors := eq_of_le_of_mul_eq_of_pos
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hf0 _) _) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hf0 _) _)
    h1 h2 hmul_eq (lt_of_lt_of_le hIn1_pos h3)
  constructor
  · have hg_supp : (fun x : Fin n → ℤ ↦ f (Fin.snoc x (z (Fin.last n)))).support ⊆ ↑U :=
      fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ by
        have hSi := Fintype.mem_piFinset.mp (hfS hx) (Fin.castSucc i)
        simpa [Fin.snoc_castSucc] using hSi
    have hpn_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
    rw [lpNorm_count_eq_sum_rpow_of_support_subset hpn_pos hg_supp, one_div_div]
    have hsum_abs :
        ∑ x ∈ U, |f (Fin.snoc x (z (Fin.last n)))| ^ ((n : ℝ) / ((n : ℝ) - 1)) =
          ∑ x ∈ U, f (Fin.snoc x (z (Fin.last n))) ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_nonneg (hf0 _)]
    rw [hsum_abs, hfactors.1, prod_rpow_eq Finset.univ (fun _ _ ↦ MeasureTheory.lpNorm_nonneg)]
  · have hI1_eq := (rpow_eq_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hf0 _)
      MeasureTheory.lpNorm_nonneg (one_div_ne_zero hn_pos.ne')).mp hfactors.2
    exact eq_coordMax_last_of_sum_snoc_slice_eq hf hf0 hfS hI1_eq

private lemma eq_smul_indicator_of_lpNorm_eq {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (heq : MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
        (1 / (n : ℝ))) :
    ∃ (c : ℝ) (A : Set (Fin n → ℤ)),
      0 < c ∧ A = (Set.pi Set.univ fun i : Fin n ↦ (· i) '' A) ∧ f = c • A.indicator 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact eq_smul_indicator_of_lpNorm_eq_two hf hf0 heq
  | succ n hn ih =>
    classical
    by_cases hfzero : f = 0
    · refine ⟨1, ∅, zero_lt_one, empty_eq_pi_proj (by omega), ?_⟩
      rw [hfzero]; ext; simp
    let T : Set ℤ := (· (Fin.last n)) '' f.support
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hfzero
    let t₀ : ℤ := z₀ (Fin.last n)
    have ht₀ : t₀ ∈ T := ⟨z₀, hz₀, rfl⟩
    obtain ⟨c, B, hc, hBprod, hg₀_eq⟩ := ih (support_snoc_slice_finite hf t₀) (fun x ↦ hf0 _)
      (slice_eq_of_succ_lpNorm_eq hn hf hf0 heq ht₀).1
    have hx₀B : Fin.init z₀ ∈ B := by
      by_contra hx₀B
      have hval := congr_fun hg₀_eq (Fin.init z₀)
      simp only [Pi.smul_apply, Set.indicator_of_notMem hx₀B, smul_eq_mul, mul_zero] at hval
      have hfz₀ : f z₀ = 0 := by simpa [t₀, Fin.snoc_init_self] using hval
      exact hz₀ hfz₀
    let A : Set (Fin (n + 1) → ℤ) := {z | Fin.init z ∈ B ∧ z (Fin.last n) ∈ T}
    have hfeq : f = c • A.indicator (1 : (Fin (n + 1) → ℤ) → ℝ) := by
      ext z
      by_cases hzT : z (Fin.last n) ∈ T
      · have hsame : f (Fin.snoc (Fin.init z) (z (Fin.last n))) =
            f (Fin.snoc (Fin.init z) t₀) := by
          rw [(slice_eq_of_succ_lpNorm_eq hn hf hf0 heq hzT).2 (Fin.init z),
            (slice_eq_of_succ_lpNorm_eq hn hf hf0 heq ht₀).2 (Fin.init z)]
        rw [Fin.snoc_init_self] at hsame
        rw [hsame, congr_fun hg₀_eq (Fin.init z)]
        by_cases hzB : Fin.init z ∈ B
        · have hzA : z ∈ A := ⟨hzB, hzT⟩
          simp [hzB, hzA]
        · have hzA : z ∉ A := fun h ↦ hzB h.1
          simp [hzB, hzA]
      · have hzA : z ∉ A := fun h ↦ hzT h.2
        have hfz0 : f z = 0 := by by_contra hne; exact hzT ⟨z, hne, rfl⟩
        simp [hzA, hfz0]
    have hproj_last : (· (Fin.last n)) '' A = T := by
      ext s
      simp only [A, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨by rintro ⟨z, ⟨_, hzT⟩, rfl⟩; exact hzT, fun hsT ↦ ?_⟩
      exact ⟨Fin.snoc (Fin.init z₀) s, by simp [hx₀B, hsT], by simp⟩
    have hproj_cast : ∀ i : Fin n, (· (Fin.castSucc i)) '' A = (· i) '' B := fun i ↦ by
      ext s
      simp only [A, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨z, ⟨hzB, _⟩, rfl⟩; exact ⟨Fin.init z, hzB, rfl⟩,
        by rintro ⟨x, hxB, rfl⟩; exact ⟨Fin.snoc x t₀, by simp [hxB, ht₀], by simp⟩⟩
    refine ⟨c, A, hc, ?_, hfeq⟩
    ext z
    simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨hzB, hzT⟩
      refine Fin.lastCases (by rwa [hproj_last]) fun i ↦ ?_
      rw [hproj_cast i]
      exact ⟨Fin.init z, hzB, rfl⟩
    · intro hz
      refine ⟨?_, ?_⟩
      · rw [hBprod]
        simp only [Set.mem_pi, Set.mem_univ, forall_const]
        intro i
        rw [← hproj_cast i]
        exact hz (Fin.castSucc i)
      · rw [← hproj_last]
        exact hz (Fin.last n)

/-- **Discrete Brascamp–Lieb rigidity** on $\mathbb{Z}^n$: for $n \ge 2$ and any nonnegative
finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$, equality holds in
$$\|f\|_{n/(n-1)} \le \left(\prod_{i=1}^n \|f_i\|_1\right)^{1/n}$$
if and only if $f = c \cdot \mathbf{1}_A$ for some $c > 0$ and some subset
$A \subseteq \mathbb{Z}^n$ equal to the Cartesian product $\prod_{i=1}^n \pi_i(A)$ of its
one-dimensional coordinate projections. -/
theorem lpNorm_eq_prod_coordMax_rpow_iff {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
        (1 / (n : ℝ)) ↔
      ∃ (c : ℝ) (A : Set (Fin n → ℤ)),
        0 < c ∧ A = (Set.pi Set.univ fun i : Fin n ↦ (· i) '' A) ∧
          f = c • A.indicator 1 :=
  ⟨eq_smul_indicator_of_lpNorm_eq hn hf hf0,
    fun ⟨_, _, hc, hprod, hfeq⟩ ↦
      lpNorm_eq_prod_coordMax_rpow_of_eq_smul_indicator hn hf hc hprod hfeq⟩

end BrascampLiebRigidity

/-! ### Discrete Loomis–Whitney inequality, rigidity, and projection counterexample -/

section LoomisWhitney

/-- **Discrete Loomis–Whitney inequality** on $\mathbb{Z}^n$: for $n \ge 2$ and any finite subset
$A \subseteq \mathbb{Z}^n$,
$$|A|^{n-1} \le \prod_{i=1}^n |\widehat{\pi}_i(A)|,$$
where $\widehat{\pi}_i(A) = \mathrm{coordDrop}\;i\;''\;A \subseteq \mathbb{Z}^{\{j \ne i\}}$ is the
$(n-1)$-dimensional coordinate-omitting projection of $A$. -/
theorem ncard_pow_le_prod_ncard_coordDrop {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ℤ)}
    (hA : A.Finite) :
    A.ncard ^ (n - 1) ≤ ∏ i : Fin n, (coordDrop i '' A).ncard := by
  have hf : (A.indicator (1 : (Fin n → ℤ) → ℝ)).support.Finite := hA.subset fun z hz ↦ by
    by_contra hzA; exact hz (Set.indicator_of_notMem hzA _)
  have hf0 : 0 ≤ A.indicator (1 : (Fin n → ℤ) → ℝ) :=
    fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  have hbl := lpNorm_le_prod_coordMax_rpow hn hf hf0
  rw [lpNorm_indicator_one_count hp_pos hA, one_div_div] at hbl
  simp_rw [lpNorm_one_coordMax_indicator _ hA] at hbl
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbl hn_pos.le
  have hexp_lhs : (((n : ℝ) - 1) / (n : ℝ)) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [div_mul_cancel₀ _ hn_pos.ne', Nat.cast_sub (by omega), Nat.cast_one]
  have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin n, ((coordDrop i '' A).ncard : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [← Real.rpow_mul (Nat.cast_nonneg _), hexp_lhs, Real.rpow_natCast,
    ← Real.rpow_mul hprod_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
  exact_mod_cast hpow

/-- **Discrete Loomis–Whitney rigidity** on $\mathbb{Z}^n$: for $n \ge 2$ and any finite subset
$A \subseteq \mathbb{Z}^n$, equality $|A|^{n-1} = \prod_{i=1}^n |\widehat{\pi}_i(A)|$ holds if and
only if $A = \prod_{i=1}^n \pi_i(A)$ is the Cartesian product of its one-dimensional coordinate
projections. -/
theorem ncard_pow_eq_prod_ncard_coordDrop_iff {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ℤ)}
    (hA : A.Finite) :
    A.ncard ^ (n - 1) = ∏ i : Fin n, (coordDrop i '' A).ncard ↔
      A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A := by
  have hf : (A.indicator (1 : (Fin n → ℤ) → ℝ)).support.Finite := hA.subset fun z hz ↦ by
    by_contra hzA; exact hz (Set.indicator_of_notMem hzA _)
  have hf0 : 0 ≤ A.indicator (1 : (Fin n → ℤ) → ℝ) :=
    fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  have hlhs_eq :
      MeasureTheory.lpNorm (A.indicator (1 : (Fin n → ℤ) → ℝ))
          (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
          MeasureTheory.Measure.count ^ (n : ℝ) =
        ((A.ncard ^ (n - 1) : ℕ) : ℝ) := by
    rw [lpNorm_indicator_one_count hp_pos hA, one_div_div, ← Real.rpow_mul (Nat.cast_nonneg _),
      div_mul_cancel₀ _ hn_pos.ne', ← Nat.cast_one, ← Nat.cast_sub (by omega),
      Real.rpow_natCast, Nat.cast_pow]
  have hrhs_eq :
      ((∏ i : Fin n,
          MeasureTheory.lpNorm
            (coordMax i (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
            MeasureTheory.Measure.count) ^
        (1 / (n : ℝ))) ^ (n : ℝ) =
      ((∏ i : Fin n, (coordDrop i '' A).ncard : ℕ) : ℝ) := by
    simp_rw [lpNorm_one_coordMax_indicator _ hA]
    have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin n, ((coordDrop i '' A).ncard : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [← Real.rpow_mul hprod_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one, Nat.cast_prod]
  have hcast_iff : A.ncard ^ (n - 1) = ∏ i : Fin n, (coordDrop i '' A).ncard ↔
      ((A.ncard ^ (n - 1) : ℕ) : ℝ) = ((∏ i : Fin n, (coordDrop i '' A).ncard : ℕ) : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast_iff, ← hlhs_eq, ← hrhs_eq,
    rpow_eq_iff_of_nonneg MeasureTheory.lpNorm_nonneg
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ MeasureTheory.lpNorm_nonneg) _) hn_pos.ne',
    lpNorm_eq_prod_coordMax_rpow_iff hn hf hf0]
  constructor
  · rintro ⟨c, B, hc, hBprod, hfeq⟩
    have hAB : A = B := by
      ext z
      constructor
      · intro hzA
        by_contra hzB
        have hval := congr_fun hfeq z
        simp [hzA, hzB] at hval
      · intro hzB
        by_contra hzA
        have hval := congr_fun hfeq z
        simp [hzA, hzB] at hval
        exact hc.ne' hval.symm
    rwa [hAB]
  · intro hprod
    exact ⟨1, A, zero_lt_one, hprod, (one_smul _ _).symm⟩

/-- On $\mathbb{Z}^3$ ($n = 3 \ge 2$), the discrete unit cube $Q = \{0, 1\}^3$ is a finite integer
cube satisfying $Q = \prod_{i=1}^3 \pi_i(Q)$ with $|Q|^{3-1} = 8^2 = 64 > 8 = \prod_{i=1}^3
|\pi_i(Q)|$, witnessing that the discrete Loomis–Whitney exponent $n - 1$ requires the
$(n-1)$-dimensional coordinate-omitting projections `coordDrop i '' A` rather than the
one-dimensional coordinate projections `(· i) '' A`. -/
theorem exists_counterexample_loomis_whitney_proj :
    ∃ Q : Set (Fin 3 → ℤ),
      IsIntCube Q ∧ Q.Finite ∧
        (Q = Set.pi Set.univ fun i : Fin 3 ↦ (· i) '' Q) ∧
        ¬ (Q.ncard ^ (3 - 1) ≤ ∏ i : Fin 3, ((· i) '' Q).ncard) := by
  let Q : Set (Fin 3 → ℤ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℤ) 1
  have hcube : IsIntCube Q := ⟨0, 1, fun _ ↦ zero_le_one, fun _ _ ↦ rfl, rfl⟩
  have hfin : Q.Finite := hcube.isIntCuboid.finite
  have hprod : Q = Set.pi Set.univ fun i : Fin 3 ↦ (· i) '' Q := hcube.isIntCuboid.eq_pi_proj
  have hcard_real : (Q.ncard : ℝ) = 8 := by
    have h := ncard_pi_Icc_cast (n := 3) (a := 0) (b := 1) (fun _ ↦ zero_le_one)
    norm_num [Q] at h ⊢
    exact h
  have hcard : Q.ncard = 8 := by exact_mod_cast hcard_real
  have hprod_card : ∏ i : Fin 3, ((· i) '' Q).ncard = 8 := by
    rw [← ncard_eq_prod_ncard_proj_of_eq_pi hfin hprod, hcard]
  refine ⟨Q, hcube, hfin, hprod, ?_⟩
  rw [hcard, hprod_card]
  omega

end LoomisWhitney

end Papers.arxiv_2511_00393
