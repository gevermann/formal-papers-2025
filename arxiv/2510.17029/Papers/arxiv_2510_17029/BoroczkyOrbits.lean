module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import Papers.arxiv_2510_17029.BoroczkyGeometry

import Mathlib.Analysis.Real.Sqrt

/-!
# $D_6$-Orbits and Line Incidence Counts of the Böröczky Configuration

This module formalizes the $D_6$-orbit decomposition of Section 3 (`prop: num orbits Bn`,
`prop: formula orbits Bn`, and the reflection/tangent line identifications) and the combinatorial
incidence counts of Section 4 (`lemma: least number of points`, `cor: points of Ln`, and the
$n = 12$ tangent/non-tangent counts) of `arXiv:2510.17029`:

* Exact orbit counts $\mathcal{O}_1(n) = 1$, $\mathcal{O}_3(n) = \lfloor (n - 1)/2 \rfloor - 1$,
  and $\mathcal{O}_6(n)$ (`card_boroczkyOrbitsOfSize_one`, `card_boroczkyOrbitsOfSize_three`,
  `six_mul_card_boroczkyOrbitsOfSize_six`, `card_boroczkyOrbitsOfSize_six_rat`,
  `card_boroczkyOrbitsOfSize_three_of_six_dvd`, `card_boroczkyOrbitsOfSize_six_of_six_dvd`).
* Identification of $L_0, L_{n/3}, L_{2n/3}$ with the reflection lines $l_0, l_2, l_1$ and
  product $-\frac{1}{4} p$, plus tangent-line characterization $j \in \{n/6, n/2, 5n/6\}$.
* Exact triple-point count on each line $L_i$ for even $n \ge 4$ (`card_triplePointsOnLine`),
  yielding `card_triplePointsOnLine_ge_div_three` ($n \ge 8$),
  `card_triplePointsOnLine_ge_div_three_add_one` ($n \ge 14$), and the $n = 12$ incidence bounds
  (`card_triplePointsOnLine_twelve`, `tangentLines_twelve_not_concurrent`,
  `tangentLines_twelve_card_le_two`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

private lemma zmod3_eq : ∀ m : ZMod 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide

private lemma nat_div_three_cast {n : ℕ} (h3 : 3 ∣ n) : ((n / 3 : ℕ) : ℝ) = (n : ℝ) / 3 := by
  rcases h3 with ⟨k, rfl⟩
  simp only [Nat.mul_div_right _ (by omega : 0 < 3), Nat.cast_mul, Nat.cast_ofNat]; ring

private lemma three_mul_div_three_zmod {n : ℕ} (h3 : 3 ∣ n) :
    (3 : ZMod n) * ((n / 3 : ℕ) : ZMod n) = 0 := by
  rw [show (3 : ZMod n) * ((n / 3 : ℕ) : ZMod n) = ((3 * (n / 3) : ℕ) : ZMod n) by
    push_cast; rfl, Nat.mul_div_cancel' h3, ZMod.natCast_self]

/-! ### 4. $D_6$-orbit counts (`prop: num orbits Bn`, `prop: formula orbits Bn`) and observations -/

/-- The set of $D_6$-orbits of size $k$ contained in $\mathcal{B}_n$. -/
def boroczkyOrbitsOfSize (n k : ℕ) : Set (Set ProjPlane) :=
  {O | ∃ P ∈ boroczkyTriplePoints n, O = d6ProjOrbit P ∧ O.ncard = k}

lemma boroczkyOrbitsOfSize_def (n k : ℕ) :
    boroczkyOrbitsOfSize n k =
      {O | ∃ P ∈ boroczkyTriplePoints n, O = d6ProjOrbit P ∧ O.ncard = k} := by
  unfold boroczkyOrbitsOfSize; rfl

@[simp]
lemma mem_boroczkyOrbitsOfSize_iff {n k : ℕ} {O : Set ProjPlane} :
    O ∈ boroczkyOrbitsOfSize n k ↔
      ∃ P ∈ boroczkyTriplePoints n, O = d6ProjOrbit P ∧ O.ncard = k := by
  rw [boroczkyOrbitsOfSize_def]; rfl

/-- Observation: $L_0$ equals the reflection line `reflLine0` ($y = 0$). -/
theorem boroczkyLine_zero_eq_reflLine0 {n : ℕ} (hn : 3 ≤ n) :
    boroczkyLine n ⟨0, by omega⟩ = reflLine0 := by
  rw [boroczkyLine_def, boroczkyLineForm_def, reflLine0_def]; simp

/-- Observation: When $3 \mid n$, $L_{n/3} = \frac{1}{2} (y + \sqrt{3} x) = \frac{1}{2} l_2$. -/
theorem boroczkyLine_div_three_eq_reflLine2 {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    boroczkyLine n ⟨n / 3, by omega⟩ = (1 / 2 : ℂ) • reflLine2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [boroczkyLine_def, boroczkyLineForm_def, reflLine2_def, MvPolynomial.smul_eq_C_mul,
    show 2 * Real.pi * ((n / 3 : ℕ) : ℝ) / (n : ℝ) / 2 = Real.pi / 3 by
      rw [nat_div_three_cast h3]; field_simp [hn_pos.ne'],
    show 3 * (2 * Real.pi * ((n / 3 : ℕ) : ℝ) / (n : ℝ)) / 2 = Real.pi by
      rw [nat_div_three_cast h3]; field_simp [hn_pos.ne'],
    Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi,
    Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_zero, map_zero, zero_mul, sub_zero,
    show ((Real.sqrt 3 : ℝ) : ℂ) / 2 = (1 / 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) by ring, map_mul]
  ring

/-- Observation: When $3 \mid n$, $L_{2n/3} = -\frac{1}{2} (y - \sqrt{3} x) = -\frac{1}{2} l_1$. -/
theorem boroczkyLine_two_mul_div_three_eq_reflLine1 {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    boroczkyLine n ⟨2 * n / 3, by omega⟩ = (-(1 / 2 : ℂ)) • reflLine1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) = 2 * (n : ℝ) / 3 := by
    rcases h3 with ⟨k, rfl⟩; rw [show 2 * (3 * k) / 3 = 2 * k by omega]; push_cast; ring
  rw [boroczkyLine_def, boroczkyLineForm_def, reflLine1_def, MvPolynomial.smul_eq_C_mul,
    show 2 * Real.pi * ((2 * n / 3 : ℕ) : ℝ) / (n : ℝ) / 2 = Real.pi - Real.pi / 3 by
      rw [hdiv]; field_simp [hn_pos.ne']; ring,
    show 3 * (2 * Real.pi * ((2 * n / 3 : ℕ) : ℝ) / (n : ℝ)) / 2 = 2 * Real.pi by
      rw [hdiv]; field_simp [hn_pos.ne'],
    Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.sin_two_pi, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_zero, map_zero, zero_mul, sub_zero,
    show ((Real.sqrt 3 : ℝ) : ℂ) / 2 = (1 / 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) by ring,
    map_mul, map_neg]; ring

/-- Observation: When $3 \mid n$, the product $L_0 L_{n/3} L_{2n/3}$ equals $-\frac{1}{4} p$. -/
theorem boroczkyLine_refl_prod_eq_pPoly {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    boroczkyLine n ⟨0, by omega⟩ * boroczkyLine n ⟨n / 3, by omega⟩ *
        boroczkyLine n ⟨2 * n / 3, by omega⟩ =
      (-(1 / 4 : ℂ)) • pPoly := by
  rw [boroczkyLine_zero_eq_reflLine0 hn, boroczkyLine_div_three_eq_reflLine2 hn h3,
    boroczkyLine_two_mul_div_three_eq_reflLine1 hn h3, pPoly_def]
  simp only [MvPolynomial.smul_eq_C_mul]
  rw [show MvPolynomial.C (-(1 / 4 : ℂ)) =
    MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.C (-(1 / 2 : ℂ)) by rw [← map_mul]; norm_num]; ring

/-- Observation: When $6 \mid n$, $L_j$ is tangent to the unit circle if and only if
$j \in \{n/6, n/2, 5n/6\}$. -/
theorem boroczkyLine_tangent_iff {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) (j : Fin n) :
    circlePoint (2 * Real.pi * (j : ℝ) / n) =
        circlePoint (Real.pi - 2 * (2 * Real.pi * (j : ℝ) / n)) ↔
      j.val = n / 6 ∨ j.val = n / 2 ∨ j.val = 5 * n / 6 := by
  rw [circlePoint_eq_iff]; rcases h6 with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  constructor
  · rintro ⟨k, hk⟩
    have hmul := congr_arg (· * (6 * m : ℝ)) (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hk :
      2 * Real.pi * (j : ℝ) / (6 * m : ℝ) -
        (Real.pi - 2 * (2 * Real.pi * (j : ℝ) / (6 * m : ℝ))) = 2 * (k : ℝ) * Real.pi)
    field_simp [hm_ne] at hmul
    have h3 : (j.val : ℤ) = (2 * k + 1) * (m : ℤ) := by
      exact_mod_cast (show (j.val : ℝ) = (2 * (k : ℝ) + 1) * (m : ℝ) by linarith)
    have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hlow : 0 ≤ 2 * k + 1 :=
      nonneg_of_mul_nonneg_left (by rw [← h3]; exact Nat.cast_nonneg _) hm_z
    have hhigh : 2 * k + 1 < 6 := lt_of_mul_lt_mul_right
      (by rw [← h3]; exact_mod_cast j.isLt : (2 * k + 1) * (m : ℤ) < 6 * (m : ℤ)) hm_z.le
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      [left; (right; left); (right; right)] <;> omega
  · rintro (hj | hj | hj)
    · exact ⟨0, by rw [show (j : ℝ) = (m : ℝ) by exact_mod_cast (show j.val = m by omega),
        Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm_ne]; ring⟩
    · exact ⟨1, by rw [show (j : ℝ) = 3 * (m : ℝ) by exact_mod_cast (show j.val = 3 * m by omega),
        Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm_ne]; ring⟩
    · exact ⟨2, by rw [show (j : ℝ) = 5 * (m : ℝ) by exact_mod_cast (show j.val = 5 * m by omega),
        Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm_ne]; ring⟩

private def originTriple (n : ℕ) (hn : 3 ≤ n) (h3 : 3 ∣ n) : zeroSumTriples n :=
  ⟨{⟨0, by omega⟩, ⟨n / 3, by omega⟩, ⟨2 * n / 3, by omega⟩}, by
    rw [mem_zeroSumTriples_iff]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n / 3, by omega⟩ := by simp [Fin.ext_iff]; omega
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2 * n / 3, by omega⟩ := by simp [Fin.ext_iff]; omega
    have h12 : (⟨n / 3, by omega⟩ : Fin n) ≠ ⟨2 * n / 3, by omega⟩ := by simp [Fin.ext_iff]; omega
    refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, h01, h02, h12, rfl⟩, ?_⟩
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    rcases h3 with ⟨k, rfl⟩; exact ⟨1, by dsimp only; omega⟩⟩

private lemma origin_vanishes_refl {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    vanishesAt (affineEmbed 0) (boroczkyLine n ⟨0, by omega⟩) ∧
      vanishesAt (affineEmbed 0) (boroczkyLine n ⟨n / 3, by omega⟩) ∧
      vanishesAt (affineEmbed 0) (boroczkyLine n ⟨2 * n / 3, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n _),
      boroczkyLine_zero_eq_reflLine0 hn]; simp [reflLine0_def]
  · rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n _),
      boroczkyLine_div_three_eq_reflLine2 hn h3]; simp [reflLine2_def, MvPolynomial.smul_eq_C_mul]
  · rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n _),
      boroczkyLine_two_mul_div_three_eq_reflLine1 hn h3]
    simp [reflLine1_def, MvPolynomial.smul_eq_C_mul]

/-- The origin $[0 : 0 : 1]$ lies in $\mathcal{B}_n$ whenever $n \ge 3$ and $3 \mid n$. -/
theorem origin_mem_boroczkyTriplePoints {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    affineEmbed 0 ∈ boroczkyTriplePoints n := by
  obtain ⟨hv0, hv1, hv2⟩ := origin_vanishes_refl hn h3
  rw [mem_boroczkyTriplePoints_iff, lineMultiplicity_def,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  exact (mem_zeroSumTriples_iff.mp (originTriple n hn h3).2).1 ▸ Finset.card_le_card fun j hj ↦ by
    rw [Set.Finite.mem_toFinset]
    simp only [originTriple, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption

/-- The origin is a fixed point of $D_6$, so its orbit is $\{[0 : 0 : 1]\}$. -/
theorem d6ProjOrbit_origin : d6ProjOrbit (affineEmbed 0) = {affineEmbed 0} := by
  ext Q; simp only [mem_d6ProjOrbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨g, h⟩ ↦ by rw [← h, d6ProjEquiv_affineEmbed, map_zero],
    fun h ↦ ⟨1, by rw [h, d6ProjEquiv_one]⟩⟩

private lemma origin_equiv_eq_originTriple {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    boroczkyTriplePointsEquiv n ⟨affineEmbed 0, origin_mem_boroczkyTriplePoints hn h3⟩ =
      originTriple n hn h3 := by
  obtain ⟨hv0, hv1, hv2⟩ := origin_vanishes_refl hn h3
  ext1
  exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rw [mem_boroczkyTriplePointsEquiv_iff]
      simp only [originTriple, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [(mem_zeroSumTriples_iff.mp (boroczkyTriplePointsEquiv n _).2).1,
      (mem_zeroSumTriples_iff.mp (originTriple n hn h3).2).1])).symm

private lemma d6ProjEquiv_r_one_fix_iff {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    {P : ProjPlane} (hP : P ∈ boroczkyTriplePoints n) :
    d6ProjEquiv (DihedralGroup.r 1) P = P ↔ P = affineEmbed 0 := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ by rw [h, d6ProjEquiv_affineEmbed, map_zero]⟩
  have : NeZero n := ⟨by omega⟩
  set t := boroczkyTriplePointsEquiv n ⟨P, hP⟩
  have htfix : d6TripleAction hn h3 (DihedralGroup.r 1) t = t := by
    have heq := boroczkyTriplePointsEquiv_d6ProjEquiv hn h3 (DihedralGroup.r 1) ⟨P, hP⟩
    rw [show (⟨d6ProjEquiv (DihedralGroup.r 1) P,
      d6ProjEquiv_mem_boroczkyTriplePoints hn h3 _ hP⟩ : boroczkyTriplePoints n) = ⟨P, hP⟩ from
        Subtype.ext hfix] at heq
    exact heq.symm
  set σ := d6LinePerm n hn h3 (DihedralGroup.r 1)
  have hσ_z : ∀ x : Fin n, ((σ x).val : ZMod n) = (x.val : ZMod n) + ((n / 3 : ℕ) : ZMod n) :=
    fun x ↦ by have h1 : (1 : ZMod 3).val = 1 := rfl
               simpa [σ, h1] using d6LinePerm_zmod hn h3 (DihedralGroup.r 1) x
  have h3k := three_mul_div_three_zmod h3
  have hk_ne : ((n / 3 : ℕ) : ZMod n) ≠ 0 := fun h ↦ by
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : n / 3 < n)] at hv; omega
  have hσ_ne : ∀ x : Fin n, σ x ≠ x := fun x h ↦ hk_ne (by
    have hz := congr_arg (fun y : Fin n ↦ (y.val : ZMod n)) h; rw [hσ_z] at hz
    linear_combination hz)
  have hσ2_ne : ∀ x : Fin n, σ (σ x) ≠ x := fun x h ↦ hk_ne (by
    have hz := congr_arg (fun y : Fin n ↦ (y.val : ZMod n)) h; rw [hσ_z, hσ_z] at hz
    linear_combination h3k - hz)
  have hmem : ∀ x ∈ t.1, σ x ∈ t.1 := fun x hx ↦ by
    have : σ x ∈ (d6TripleAction hn h3 (DihedralGroup.r 1) t).1 :=
      (d6TripleAction_val ..).symm ▸ Finset.mem_image_of_mem σ hx
    rwa [htfix] at this
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(mem_zeroSumTriples_iff.mp t.2).1]; omega)
  have hteq : t.1 = {a, σ a, σ (σ a)} :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact ha; exact hmem _ ha; exact hmem _ (hmem _ ha)])
      (by rw [(mem_zeroSumTriples_iff.mp t.2).1, Finset.card_eq_three.mpr
        ⟨_, _, _, (hσ_ne a).symm, (hσ2_ne a).symm, (hσ_ne (σ a)).symm, rfl⟩])).symm
  have hsum : ∑ x ∈ t.1, (x.val : ZMod n) = 0 := by
    rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]; exact (mem_zeroSumTriples_iff.mp t.2).2
  rw [hteq, Finset.sum_insert (by simp [(hσ_ne a).symm, (hσ2_ne a).symm]),
    Finset.sum_insert (by simp [(hσ_ne (σ a)).symm]), Finset.sum_singleton,
    hσ_z, hσ_z, hσ_z] at hsum
  have h3a : (3 : ZMod n) * (a.val : ZMod n) = 0 := by linear_combination hsum - h3k
  have ha_orig : a ∈ (originTriple n hn h3).1 := by
    have hcases := (zmod_three_mul_eq_zero_iff (a.val : ZMod n)).mp h3a
    rw [ZMod.val_natCast_of_lt a.isLt] at hcases
    simp only [originTriple, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have horig_fix : ∀ x ∈ (originTriple n hn h3).1, σ x ∈ (originTriple n hn h3).1 := by
    have hfix0 : d6TripleAction hn h3 (DihedralGroup.r 1) (originTriple n hn h3) =
        originTriple n hn h3 := by
      rw [← origin_equiv_eq_originTriple hn h3, ← boroczkyTriplePointsEquiv_d6ProjEquiv hn h3]
      congr 1; ext1; simp [d6ProjEquiv_affineEmbed]
    intro x hx; rw [← hfix0, d6TripleAction_val]; exact Finset.mem_image_of_mem σ hx
  have ht0 : t = originTriple n hn h3 := by
    ext1; apply Finset.eq_of_subset_of_card_le
    · rw [hteq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact ha_orig; exact horig_fix _ ha_orig; exact horig_fix _ (horig_fix _ ha_orig)]
    · rw [(mem_zeroSumTriples_iff.mp t.2).1,
        (mem_zeroSumTriples_iff.mp (originTriple n hn h3).2).1]
  rw [← origin_equiv_eq_originTriple hn h3] at ht0
  exact congr_arg Subtype.val ((boroczkyTriplePointsEquiv n).injective ht0)

private lemma d6ProjEquiv_r_ne_of_ne_origin {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    {P : ProjPlane} (hP : P ∈ boroczkyTriplePoints n) (hP0 : P ≠ affineEmbed 0) :
    d6ProjEquiv (DihedralGroup.r 1) P ≠ P ∧ d6ProjEquiv (DihedralGroup.r 2) P ≠ P ∧
      d6ProjEquiv (DihedralGroup.r 1) P ≠ d6ProjEquiv (DihedralGroup.r 2) P := by
  have hr1 : d6ProjEquiv (DihedralGroup.r 1) P ≠ P :=
    fun h ↦ hP0 ((d6ProjEquiv_r_one_fix_iff hn h3 hP).mp h)
  have hr2 : d6ProjEquiv (DihedralGroup.r 2) P ≠ P := fun h ↦ hr1 (by
    have h12 : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.r 2 = 1 := by decide
    calc d6ProjEquiv (DihedralGroup.r 1) P
        = d6ProjEquiv (DihedralGroup.r 1) (d6ProjEquiv (DihedralGroup.r 2) P) := by rw [h]
      _ = d6ProjEquiv (DihedralGroup.r 1 * DihedralGroup.r 2) P := (d6ProjEquiv_mul _ _ P).symm
      _ = P := by rw [h12, d6ProjEquiv_one])
  refine ⟨hr1, hr2, fun h ↦ hr1 ?_⟩
  have h' := congr_arg (d6ProjEquiv (DihedralGroup.r 2)) h
  have h21 : DihedralGroup.r (2 : ZMod 3) * DihedralGroup.r 1 = 1 := by decide
  have h22 : DihedralGroup.r (2 : ZMod 3) * DihedralGroup.r 2 = DihedralGroup.r 1 := by decide
  rw [← d6ProjEquiv_mul, ← d6ProjEquiv_mul, h21, h22, d6ProjEquiv_one] at h'; exact h'.symm

private lemma d6ProjOrbit_ncard_of_sr_fix {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    {P : ProjPlane} (hP : P ∈ boroczkyTriplePoints n) (hP0 : P ≠ affineEmbed 0)
    {m : ZMod 3} (hm : d6ProjEquiv (DihedralGroup.sr m) P = P) :
    (d6ProjOrbit P).ncard = 3 := by
  obtain ⟨hr1, hr2, hr12⟩ := d6ProjEquiv_r_ne_of_ne_origin hn h3 hP hP0
  have horb : d6ProjOrbit P =
      {P, d6ProjEquiv (DihedralGroup.r 1) P, d6ProjEquiv (DihedralGroup.r 2) P} := by
    ext Q; simp only [mem_d6ProjOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩; cases g with
      | r i =>
        rcases zmod3_eq i with rfl | rfl | rfl
        · exact Or.inl (d6ProjEquiv_one P)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | sr i =>
        rw [show d6ProjEquiv (DihedralGroup.sr i) P =
          d6ProjEquiv (DihedralGroup.sr i * DihedralGroup.sr m) P by rw [d6ProjEquiv_mul, hm],
          DihedralGroup.sr_mul_sr]
        rcases zmod3_eq (m - i) with h | h | h <;> rw [h]
        · exact Or.inl (d6ProjEquiv_one P)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, d6ProjEquiv_one _⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  rw [horb, Set.ncard_insert_of_notMem (by simp [hr1.symm, hr2.symm]),
    Set.ncard_insert_of_notMem (by simp [hr12]), Set.ncard_singleton]

private lemma d6ProjOrbit_ncard_of_no_sr_fix {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    {P : ProjPlane} (hP : P ∈ boroczkyTriplePoints n) (hP0 : P ≠ affineEmbed 0)
    (hsr : ∀ m : ZMod 3, d6ProjEquiv (DihedralGroup.sr m) P ≠ P) :
    (d6ProjOrbit P).ncard = 6 := by
  obtain ⟨hr1, hr2, _⟩ := d6ProjEquiv_r_ne_of_ne_origin hn h3 hP hP0
  have hinj : Function.Injective (fun g : DihedralGroup 3 ↦ d6ProjEquiv g P) := by
    intro g₁ g₂ heq; dsimp only at heq
    have hinv : d6ProjEquiv (g₁⁻¹ * g₂) P = P := by
      rw [d6ProjEquiv_mul, ← heq, ← d6ProjEquiv_mul, inv_mul_cancel, d6ProjEquiv_one]
    apply eq_of_inv_mul_eq_one
    cases hq : g₁⁻¹ * g₂ with
    | r i =>
      rw [hq] at hinv; rcases zmod3_eq i with rfl | rfl | rfl
      · rfl
      · exact absurd hinv hr1
      · exact absurd hinv hr2
    | sr i => rw [hq] at hinv; exact absurd hinv (hsr i)
  rw [d6ProjOrbit_def, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]; decide

/-- Every $D_6$-orbit in $\mathcal{B}_n$ ($n \ge 3$, $3 \mid n$) has size $1$, $3$, or $6$. -/
theorem d6ProjOrbit_ncard_mem {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    {P : ProjPlane} (hP : P ∈ boroczkyTriplePoints n) :
    (d6ProjOrbit P).ncard = 1 ∨ (d6ProjOrbit P).ncard = 3 ∨ (d6ProjOrbit P).ncard = 6 := by
  by_cases hP0 : P = affineEmbed 0
  · subst hP0; left; rw [d6ProjOrbit_origin, Set.ncard_singleton]
  · by_cases hsr : ∃ m : ZMod 3, d6ProjEquiv (DihedralGroup.sr m) P = P
    · rcases hsr with ⟨m, hm⟩; right; left; exact d6ProjOrbit_ncard_of_sr_fix hn h3 hP hP0 hm
    · push Not at hsr; right; right; exact d6ProjOrbit_ncard_of_no_sr_fix hn h3 hP hP0 hsr

/-- The origin forms the unique $D_6$-orbit of size $1$ in $\mathcal{B}_n$. -/
theorem card_boroczkyOrbitsOfSize_one {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    (boroczkyOrbitsOfSize n 1).ncard = 1 := by
  have heq : boroczkyOrbitsOfSize n 1 = {d6ProjOrbit (affineEmbed 0)} := by
    ext O; simp only [mem_boroczkyOrbitsOfSize_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl, h1⟩
      by_cases hP0 : P = affineEmbed 0
      · rw [hP0]
      · by_cases hsr : ∃ m : ZMod 3, d6ProjEquiv (DihedralGroup.sr m) P = P
        · rcases hsr with ⟨m, hm⟩
          rw [d6ProjOrbit_ncard_of_sr_fix hn h3 hP hP0 hm] at h1; omega
        · push Not at hsr; rw [d6ProjOrbit_ncard_of_no_sr_fix hn h3 hP hP0 hsr] at h1; omega
    · rintro rfl
      exact ⟨affineEmbed 0, origin_mem_boroczkyTriplePoints hn h3, rfl,
        by rw [d6ProjOrbit_origin, Set.ncard_singleton]⟩
  rw [heq, Set.ncard_singleton]

private lemma d6TripleAction_sr_zero_fix_iff {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (t : zeroSumTriples n) :
    d6TripleAction hn h3 (DihedralGroup.sr 0) t = t ↔
      ∃ a : ℕ, 1 ≤ a ∧ a ≤ (n - 1) / 2 ∧
        ∃ ha : a < n, ∃ hna : n - a < n, t.1 = {⟨0, by omega⟩, ⟨a, ha⟩, ⟨n - a, hna⟩} := by
  have : NeZero n := ⟨by omega⟩
  set τ := d6LinePerm n hn h3 (DihedralGroup.sr 0)
  have hτ_val : ∀ x : Fin n, (τ x).val = (n - x.val) % n := d6LinePerm_sr_zero_val hn h3
  have hτ_z : ∀ x : Fin n, ((τ x).val : ZMod n) = -(x.val : ZMod n) := fun x ↦ by
    have h0 : (0 : ZMod 3).val = 0 := rfl
    simpa [τ, h0] using d6LinePerm_zmod hn h3 (DihedralGroup.sr 0) x
  constructor
  · intro hfix
    have hmem : ∀ x ∈ t.1, τ x ∈ t.1 := fun x hx ↦ by
      have : τ x ∈ (d6TripleAction hn h3 (DihedralGroup.sr 0) t).1 :=
        (d6TripleAction_val ..).symm ▸ Finset.mem_image_of_mem τ hx
      rwa [hfix] at this
    have ht3 : t.1.card = 3 := (mem_zeroSumTriples_iff.mp t.2).1
    set F : Finset (Fin n) := {⟨0, by omega⟩, ⟨n / 2, by omega⟩}
    have hnot_sub : ¬ t.1 ⊆ F := fun hsub ↦ by
      have h1 := Finset.card_le_card hsub
      have h2 : F.card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨a, ha, haF⟩ := Finset.not_subset.mp hnot_sub
    have ha_ne : τ a ≠ a := fun hfixa ↦ haF (by
      have hv := congr_arg Fin.val hfixa; rw [hτ_val] at hv
      simp only [F, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      by_cases ha0 : a.val = 0
      · exact Or.inl ha0
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; exact Or.inr (by omega))
    have h1 : ((t.1.erase a).erase (τ a)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha_ne, hmem a ha⟩),
        Finset.card_erase_of_mem ha, ht3]
    rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hc]; simp)).2).1
    have hcτa : c ≠ τ a := (Finset.mem_erase.mp (by rw [hc]; simp)).1
    have ht_ca : t.1 = {c, a, τ a} := by
      rw [← Finset.insert_erase ha, ← Finset.insert_erase
        (Finset.mem_erase.mpr ⟨ha_ne, hmem a ha⟩), hc]; ext x; simp; tauto
    have hc0 : c.val = 0 := by
      have hsum : ∑ x ∈ t.1, (x.val : ZMod n) = 0 := by
        rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]; exact (mem_zeroSumTriples_iff.mp t.2).2
      rw [ht_ca, Finset.sum_insert (by simp [hca, hcτa]),
        Finset.sum_insert (by simp [ha_ne.symm]), Finset.sum_singleton, hτ_z] at hsum
      have hc_z : (c.val : ZMod n) = 0 := by linear_combination hsum
      have hv := congr_arg ZMod.val hc_z
      rwa [ZMod.val_natCast_of_lt c.isLt, ZMod.val_zero] at hv
    have ha0 : a.val ≠ 0 := fun h0 ↦ ha_ne (Fin.ext (by simp [hτ_val, h0]))
    have hτa_val : (τ a).val = n - a.val := by rw [hτ_val, Nat.mod_eq_of_lt (by omega)]
    have ha_ne_half : 2 * a.val ≠ n := fun h2 ↦ ha_ne (Fin.ext (by omega))
    by_cases hlt : a.val ≤ (n - 1) / 2
    · exact ⟨a.val, by omega, hlt, a.isLt, by omega, by
        rw [ht_ca, show c = ⟨0, by omega⟩ from Fin.ext hc0,
          show τ a = ⟨n - a.val, by omega⟩ from Fin.ext hτa_val]⟩
    · refine ⟨n - a.val, by omega, by omega, by omega, by omega, ?_⟩
      rw [ht_ca]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      rw [hc0, hτa_val]; constructor <;> rintro (h | h | h) <;> omega
  · rintro ⟨a, ha1, ha2, ha, hna, hteq⟩
    ext1; rw [d6TripleAction_val, hteq, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton]
    have h0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [hτ_val])
    have h1 : τ ⟨a, ha⟩ = ⟨n - a, hna⟩ :=
      Fin.ext (by rw [hτ_val, Nat.mod_eq_of_lt (by omega)])
    have h2 : τ ⟨n - a, hna⟩ = ⟨a, ha⟩ :=
      Fin.ext (by rw [hτ_val, show n - (n - a) = a by omega, Nat.mod_eq_of_lt ha])
    change {τ ⟨0, _⟩, τ ⟨a, ha⟩, τ ⟨n - a, hna⟩} = _; rw [h0, h1, h2]; ext x; simp; tauto

private lemma d6_sr0_conj_cases (g : DihedralGroup 3) :
    g = 1 ∨ g = DihedralGroup.sr 0 ∨
      g⁻¹ * DihedralGroup.sr 0 * g = DihedralGroup.sr 1 ∨
      g⁻¹ * DihedralGroup.sr 0 * g = DihedralGroup.sr 2 := by
  cases g with
  | r m => rcases zmod3_eq m with rfl | rfl | rfl <;> decide
  | sr m => rcases zmod3_eq m with rfl | rfl | rfl <;> decide

/-- Proposition (`prop: num orbits Bn`, part 1): For $n \ge 3$ with $3 \mid n$,
$\mathcal{O}_3(n) = \lfloor (n - 1)/2 \rfloor - 1$. -/
theorem card_boroczkyOrbitsOfSize_three {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    (boroczkyOrbitsOfSize n 3).ncard = (n - 1) / 2 - 1 := by
  set S : Finset ℕ := (Finset.Icc 1 ((n - 1) / 2)).erase (n / 3)
  have hS_card : S.card = (n - 1) / 2 - 1 := by
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc]; omega
  have ha_lt : ∀ {a : ℕ}, a ∈ S → a < n ∧ n - a < n := fun ha ↦ by
    simp only [S, Finset.mem_erase, Finset.mem_Icc] at ha; omega
  have hmk : ∀ a (ha : a ∈ S),
      ({⟨0, by omega⟩, ⟨a, (ha_lt ha).1⟩, ⟨n - a, (ha_lt ha).2⟩} : Finset (Fin n)) ∈
        zeroSumTriples n := fun a ha ↦ by
    have ha' := ha; simp only [S, Finset.mem_erase, Finset.mem_Icc] at ha'
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨a, (ha_lt ha).1⟩ := by simp [Fin.ext_iff]; omega
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - a, (ha_lt ha).2⟩ := by simp [Fin.ext_iff]; omega
    have h12 : (⟨a, (ha_lt ha).1⟩ : Fin n) ≠ ⟨n - a, (ha_lt ha).2⟩ := by simp [Fin.ext_iff]; omega
    rw [mem_zeroSumTriples_iff]
    refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, h01, h02, h12, rfl⟩, ?_⟩
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]; exact ⟨1, by dsimp only; omega⟩
  let mkT : ∀ a (ha : a ∈ S), zeroSumTriples n := fun a ha ↦
    ⟨{⟨0, by omega⟩, ⟨a, (ha_lt ha).1⟩, ⟨n - a, (ha_lt ha).2⟩}, hmk a ha⟩
  have hPt_props : ∀ a (ha : a ∈ S),
      let P := (boroczkyTriplePointsEquiv n).symm (mkT a ha)
      P.1 ≠ affineEmbed 0 ∧ d6ProjEquiv (DihedralGroup.sr 0) P.1 = P.1 := fun a ha ↦ by
    have ha' := ha; simp only [S, Finset.mem_erase, Finset.mem_Icc] at ha'
    set P := (boroczkyTriplePointsEquiv n).symm (mkT a ha)
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have ht0 : mkT a ha = originTriple n hn h3 := by
        simpa [P, origin_equiv_eq_originTriple hn h3] using
          congr_arg (boroczkyTriplePointsEquiv n)
            (Subtype.ext heq : P = ⟨affineEmbed 0, origin_mem_boroczkyTriplePoints hn h3⟩)
      have hmem : (⟨a, (ha_lt ha).1⟩ : Fin n) ∈ (originTriple n hn h3).1 := by
        rw [← ht0]; simp [mkT]
      simp only [originTriple, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem; omega
    · have htfix := (d6TripleAction_sr_zero_fix_iff hn h3 (mkT a ha)).mpr
        ⟨a, ha'.2.1, ha'.2.2, (ha_lt ha).1, (ha_lt ha).2, rfl⟩
      have heq := boroczkyTriplePointsEquiv_d6ProjEquiv hn h3 (DihedralGroup.sr 0) P
      simp only [P, Equiv.apply_symm_apply] at heq; rw [htfix] at heq
      exact congr_arg Subtype.val ((boroczkyTriplePointsEquiv n).injective
        (heq.trans ((boroczkyTriplePointsEquiv n).apply_symm_apply (mkT a ha)).symm))
  let f : ∀ a ∈ (S : Set ℕ), Set ProjPlane := fun a ha ↦
    d6ProjOrbit ((boroczkyTriplePointsEquiv n).symm (mkT a (Finset.mem_coe.mp ha))).1
  have hncard : (boroczkyOrbitsOfSize n 3).ncard = (S : Set ℕ).ncard := by
    symm; refine Set.ncard_congr f ?_ ?_ ?_
    · intro a ha; obtain ⟨hP0, hsr0⟩ := hPt_props a (Finset.mem_coe.mp ha)
      set P := (boroczkyTriplePointsEquiv n).symm (mkT a (Finset.mem_coe.mp ha))
      exact mem_boroczkyOrbitsOfSize_iff.mpr
        ⟨P.1, P.2, rfl, d6ProjOrbit_ncard_of_sr_fix hn h3 P.2 hP0 hsr0⟩
    · intro a b ha hb hfab
      have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
      obtain ⟨_, hPa_fix⟩ := hPt_props a ha'; obtain ⟨hPb0, hPb_fix⟩ := hPt_props b hb'
      set Pa := (boroczkyTriplePointsEquiv n).symm (mkT a ha')
      set Pb := (boroczkyTriplePointsEquiv n).symm (mkT b hb')
      have hPa_in : Pa.1 ∈ d6ProjOrbit Pb.1 := by
        change Pa.1 ∈ f b hb; rw [← hfab]
        exact mem_d6ProjOrbit_iff.mpr ⟨1, d6ProjEquiv_one _⟩
      rcases mem_d6ProjOrbit_iff.mp hPa_in with ⟨g, hg⟩
      have hconj : d6ProjEquiv (g⁻¹ * DihedralGroup.sr 0 * g) Pb.1 = Pb.1 := by
        rw [d6ProjEquiv_mul, d6ProjEquiv_mul, hg, hPa_fix, ← hg, ← d6ProjEquiv_mul,
          inv_mul_cancel, d6ProjEquiv_one]
      obtain ⟨hr1_ne, hr2_ne, _⟩ := d6ProjEquiv_r_ne_of_ne_origin hn h3 Pb.2 hPb0
      have hPa_eq_Pb : Pa.1 = Pb.1 := by
        rcases d6_sr0_conj_cases g with rfl | rfl | hc | hc
        · simpa using hg.symm
        · rw [← hg, hPb_fix]
        · rw [hc] at hconj
          have h01 : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by
            decide
          exact absurd (by rw [← h01, d6ProjEquiv_mul, hconj, hPb_fix]) hr1_ne
        · rw [hc] at hconj
          have h02 : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.sr 2 = DihedralGroup.r 2 := by
            decide
          exact absurd (by rw [← h02, d6ProjEquiv_mul, hconj, hPb_fix]) hr2_ne
      have htab : mkT a ha' = mkT b hb' := by
        simpa [Pa, Pb] using congr_arg (boroczkyTriplePointsEquiv n)
          (Subtype.ext hPa_eq_Pb : Pa = Pb)
      have hmem : (⟨a, (ha_lt ha').1⟩ : Fin n) ∈ (mkT b hb').1 := by rw [← htab]; simp [mkT]
      simp only [mkT, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
      simp only [S, Finset.mem_erase, Finset.mem_Icc] at ha' hb'; omega
    · intro O hO; rcases mem_boroczkyOrbitsOfSize_iff.mp hO with ⟨P, hP, rfl, hcard3⟩
      have hP0 : P ≠ affineEmbed 0 := fun h ↦ by
        subst h; rw [d6ProjOrbit_origin, Set.ncard_singleton] at hcard3; omega
      have hsr : ∃ m : ZMod 3, d6ProjEquiv (DihedralGroup.sr m) P = P := by
        by_contra hno; push Not at hno
        rw [d6ProjOrbit_ncard_of_no_sr_fix hn h3 hP hP0 hno] at hcard3; omega
      rcases hsr with ⟨m, hm⟩
      set Q : boroczkyTriplePoints n :=
        ⟨d6ProjEquiv (DihedralGroup.r (-m)) P, d6ProjEquiv_mem_boroczkyTriplePoints hn h3 _ hP⟩
      have hQ_orb : d6ProjOrbit Q.1 = d6ProjOrbit P := by
        ext R; simp only [mem_d6ProjOrbit_iff]
        exact ⟨fun ⟨g, h⟩ ↦ ⟨g * DihedralGroup.r (-m), by rwa [d6ProjEquiv_mul]⟩,
          fun ⟨g, h⟩ ↦ ⟨g * (DihedralGroup.r (-m))⁻¹, by
            rw [← d6ProjEquiv_mul, mul_assoc, inv_mul_cancel, mul_one]; exact h⟩⟩
      have hQ_fix : d6ProjEquiv (DihedralGroup.sr 0) Q.1 = Q.1 := by
        have hconj : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r (-m) =
            DihedralGroup.r (-m) * DihedralGroup.sr m := by
          rcases zmod3_eq m with rfl | rfl | rfl <;> decide
        change d6ProjEquiv (DihedralGroup.sr 0) (d6ProjEquiv (DihedralGroup.r (-m)) P) = _
        rw [← d6ProjEquiv_mul, hconj, d6ProjEquiv_mul, hm]
      set t := boroczkyTriplePointsEquiv n Q
      have ht_fix : d6TripleAction hn h3 (DihedralGroup.sr 0) t = t := by
        have heq := boroczkyTriplePointsEquiv_d6ProjEquiv hn h3 (DihedralGroup.sr 0) Q
        rw [show (⟨d6ProjEquiv (DihedralGroup.sr 0) Q.1,
          d6ProjEquiv_mem_boroczkyTriplePoints hn h3 _ Q.2⟩ : boroczkyTriplePoints n) = Q from
            Subtype.ext hQ_fix] at heq
        exact heq.symm
      rcases (d6TripleAction_sr_zero_fix_iff hn h3 t).mp ht_fix with ⟨a, ha1, ha2, _, _, hteq⟩
      have ha_ne : a ≠ n / 3 := fun ha3 ↦ by
        have ht_orig : t = originTriple n hn h3 := by
          ext1; rw [hteq]; subst ha3; simp [originTriple, show n - n / 3 = 2 * n / 3 by omega]
        rw [← origin_equiv_eq_originTriple hn h3] at ht_orig
        have hQ0 := congr_arg Subtype.val ((boroczkyTriplePointsEquiv n).injective ht_orig)
        rw [← hQ_orb, hQ0, d6ProjOrbit_origin, Set.ncard_singleton] at hcard3; omega
      have haS : a ∈ S := by
        simp only [S, Finset.mem_erase, Finset.mem_Icc]; exact ⟨ha_ne, ha1, ha2⟩
      refine ⟨a, Finset.mem_coe.mpr haS, ?_⟩
      dsimp only [f]
      rw [show mkT a haS = t from Subtype.ext (by simp [mkT, hteq]), Equiv.symm_apply_apply,
        hQ_orb]
  rw [hncard, Set.ncard_coe_finset, hS_card]

private lemma d6ProjOrbit_eq_or_disjoint (P Q : ProjPlane) :
    d6ProjOrbit P = d6ProjOrbit Q ∨ Disjoint (d6ProjOrbit P) (d6ProjOrbit Q) := by
  by_cases h : ∃ R, R ∈ d6ProjOrbit P ∧ R ∈ d6ProjOrbit Q
  · left; rcases h with ⟨R, hRP, hRQ⟩
    rcases mem_d6ProjOrbit_iff.mp hRP with ⟨g1, rfl⟩
    rcases mem_d6ProjOrbit_iff.mp hRQ with ⟨g2, hg2⟩
    ext X; simp only [mem_d6ProjOrbit_iff]
    exact ⟨fun ⟨g, h⟩ ↦ ⟨g * g1⁻¹ * g2, by
        rw [d6ProjEquiv_mul, hg2, ← d6ProjEquiv_mul, mul_assoc, inv_mul_cancel, mul_one]
        exact h⟩,
      fun ⟨g, h⟩ ↦ ⟨g * g2⁻¹ * g1, by
        rw [d6ProjEquiv_mul, ← hg2, ← d6ProjEquiv_mul, mul_assoc, inv_mul_cancel, mul_one]
        exact h⟩⟩
  · right; rw [Set.disjoint_left]; exact fun R h1 h2 ↦ h ⟨R, h1, h2⟩

private lemma orbit_partition_add {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    6 * (boroczkyOrbitsOfSize n 6).ncard + 3 * ((n - 1) / 2 - 1) = n * (n - 3) / 6 := by
  classical
  set B_fin : Finset ProjPlane := (boroczkyTriplePoints_finite n).toFinset
  set Orbs : Finset (Set ProjPlane) := B_fin.image d6ProjOrbit
  have hOrbs_mem : ∀ O : Set ProjPlane,
      O ∈ Orbs ↔ ∃ P ∈ boroczkyTriplePoints n, O = d6ProjOrbit P := fun O ↦ by
    simp only [Orbs, B_fin, Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, h.symm⟩, fun ⟨P, hP, h⟩ ↦ ⟨P, hP, h.symm⟩⟩
  have hO_fin : ∀ O ∈ Orbs, O.Finite := fun O hO ↦ by
    rcases (hOrbs_mem O).mp hO with ⟨P, _, rfl⟩; rw [d6ProjOrbit_def]; exact Set.finite_range _
  have hbiUnion : B_fin = Orbs.biUnion (fun O ↦ if h : O.Finite then h.toFinset else ∅) := by
    ext P; simp only [B_fin, Set.Finite.mem_toFinset, Finset.mem_biUnion]
    refine ⟨fun hP ↦ ?_, fun ⟨O, hO, hPO⟩ ↦ ?_⟩
    · have hfin : (d6ProjOrbit P).Finite := by rw [d6ProjOrbit_def]; exact Set.finite_range _
      refine ⟨d6ProjOrbit P, (hOrbs_mem _).mpr ⟨P, hP, rfl⟩, ?_⟩
      simp only [hfin, dite_true, Set.Finite.mem_toFinset]
      exact mem_d6ProjOrbit_iff.mpr ⟨1, d6ProjEquiv_one P⟩
    · simp only [hO_fin O hO, dite_true, Set.Finite.mem_toFinset] at hPO
      rcases (hOrbs_mem O).mp hO with ⟨Q, hQ, rfl⟩
      rcases mem_d6ProjOrbit_iff.mp hPO with ⟨g, rfl⟩
      exact d6ProjEquiv_mem_boroczkyTriplePoints hn h3 g hQ
  have hdisj : (Orbs : Set (Set ProjPlane)).PairwiseDisjoint
      (fun O ↦ if h : O.Finite then h.toFinset else ∅) := fun O1 hO1 O2 hO2 hne ↦ by
    simp only [Function.onFun, hO_fin O1 hO1, hO_fin O2 hO2, dite_true]
    rcases (hOrbs_mem O1).mp hO1 with ⟨P1, _, rfl⟩
    rcases (hOrbs_mem O2).mp hO2 with ⟨P2, _, rfl⟩
    have hd := (d6ProjOrbit_eq_or_disjoint P1 P2).resolve_left hne
    rw [Finset.disjoint_left]; intro R hR1 hR2
    rw [Set.Finite.mem_toFinset] at hR1 hR2; exact Set.disjoint_left.mp hd hR1 hR2
  have hcard_B : (boroczkyTriplePoints n).ncard = ∑ O ∈ Orbs, O.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (boroczkyTriplePoints_finite n)]
    change B_fin.card = _; rw [hbiUnion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun O hO ↦ by
      simp only [hO_fin O hO, dite_true, ← Set.ncard_eq_toFinset_card O (hO_fin O hO)]
  have hpart : Orbs = (Orbs.filter fun O ↦ O.ncard = 1) ∪
      ((Orbs.filter fun O ↦ O.ncard = 3) ∪ (Orbs.filter fun O ↦ O.ncard = 6)) := by
    ext O; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hO ↦ ?_, fun h ↦ by rcases h with ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ <;> exact hO⟩
    rcases (hOrbs_mem O).mp hO with ⟨P, hP, rfl⟩
    rcases d6ProjOrbit_ncard_mem hn h3 hP with h1 | h3' | h6 <;> tauto
  have hcoe : ∀ k, (boroczkyOrbitsOfSize n k).ncard = (Orbs.filter fun O ↦ O.ncard = k).card :=
    fun k ↦ by
      rw [show boroczkyOrbitsOfSize n k = ((Orbs.filter fun O ↦ O.ncard = k) : Set (Set ProjPlane))
        by ext O; simp only [mem_boroczkyOrbitsOfSize_iff, Finset.mem_coe, Finset.mem_filter,
            hOrbs_mem]
           exact ⟨fun ⟨P, hP, h1, h2⟩ ↦ ⟨⟨P, hP, h1⟩, h2⟩,
             fun ⟨⟨P, hP, h1⟩, h2⟩ ↦ ⟨P, hP, h1, h2⟩⟩,
        Set.ncard_coe_finset]
  have hs : ∀ k, ∑ O ∈ Orbs.filter (fun O ↦ O.ncard = k), O.ncard =
      k * (boroczkyOrbitsOfSize n k).ncard := fun k ↦ by
    rw [Finset.sum_congr rfl (fun O hO ↦ (Finset.mem_filter.mp hO).2),
      Finset.sum_const, smul_eq_mul, mul_comm, hcoe k]
  rw [hpart,
    Finset.sum_union (Finset.disjoint_left.mpr fun O h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun O h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; omega),
    hs 1, hs 3, hs 6, card_boroczkyTriplePoints hn, card_boroczkyOrbitsOfSize_one hn h3,
    card_boroczkyOrbitsOfSize_three hn h3] at hcard_B
  omega

/-- Exact natural-number orbit partition identity for $\mathcal{O}_6(n)$ ($n \ge 3$, $3 \mid n$). -/
theorem six_mul_card_boroczkyOrbitsOfSize_six {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    6 * (boroczkyOrbitsOfSize n 6).ncard = n * (n - 3) / 6 - 3 * ((n - 1) / 2 - 1) := by
  have := orbit_partition_add hn h3; omega

/-- Proposition (`prop: num orbits Bn`, part 2): Rational formula for $\mathcal{O}_6(n)$ when
$n \ge 3$ and $3 \mid n$. -/
theorem card_boroczkyOrbitsOfSize_six_rat {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    ((boroczkyOrbitsOfSize n 6).ncard : ℚ) =
      (n * (n - 3) : ℚ) / 36 - (((n - 1) / 2 : ℕ) : ℚ) / 2 + 1 / 2 := by
  have hadd := orbit_partition_add hn h3
  have hq : (6 : ℚ) * ((boroczkyOrbitsOfSize n 6).ncard : ℚ) +
      3 * (((n - 1) / 2 - 1 : ℕ) : ℚ) = ((n * (n - 3) / 6 : ℕ) : ℚ) := by exact_mod_cast hadd
  rw [Nat.cast_sub (by omega : 1 ≤ (n - 1) / 2), Nat.cast_one] at hq
  have h6dvd : 6 ∣ n * (n - 3) := by
    rcases h3 with ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨3 * m * (m + m - 1), by rw [show 3 * (m + m) - 3 = 3 * (m + m - 1) by omega]; ring⟩
    · exact ⟨3 * (2 * m + 1) * m, by rw [show 3 * (2 * m + 1) - 3 = 6 * m by omega]; ring⟩
  have hdivq : ((n * (n - 3) / 6 : ℕ) : ℚ) = (n * (n - 3) : ℚ) / 6 := by
    rcases h6dvd with ⟨m, hm⟩
    rw [show n * (n - 3) / 6 = m by omega]
    have h2 : ((n * (n - 3) : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub hn]; norm_num
    have h3' : ((n * (n - 3) : ℕ) : ℚ) = 6 * (m : ℚ) := by exact_mod_cast hm
    linarith
  linarith

/-- Corollary (`prop: formula orbits Bn`, part 1): For $n \ge 6$ with $6 \mid n$,
$\mathcal{O}_3(n) = n / 2 - 2$. -/
theorem card_boroczkyOrbitsOfSize_three_of_six_dvd {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    (boroczkyOrbitsOfSize n 3).ncard = n / 2 - 2 := by
  rw [card_boroczkyOrbitsOfSize_three (by omega) (dvd_trans (by decide : 3 ∣ 6) h6)]
  rcases h6 with ⟨m, rfl⟩; omega

/-- Corollary (`prop: formula orbits Bn`, part 2): For $n \ge 6$ with $6 \mid n$,
$\mathcal{O}_6(n) = (n - 6)^2 / 36$ and $36 \mid (n - 6)^2$. -/
theorem card_boroczkyOrbitsOfSize_six_of_six_dvd {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    (boroczkyOrbitsOfSize n 6).ncard = (n - 6) ^ 2 / 36 ∧ 36 ∣ (n - 6) ^ 2 := by
  have hadd := orbit_partition_add (by omega) (dvd_trans (by decide : 3 ∣ 6) h6)
  rcases h6 with ⟨m, rfl⟩; have hm : 1 ≤ m := by omega
  have hsq : (6 * m - 6) ^ 2 = 36 * (m - 1) ^ 2 := by
    rw [show 6 * m - 6 = 6 * (m - 1) by omega]; ring
  rw [show 6 * m * (6 * m - 3) / 6 = m * (6 * m - 3) by
      rw [mul_assoc, Nat.mul_div_right _ (by omega : 0 < 6)],
    show (6 * m - 1) / 2 - 1 = 3 * m - 2 by omega] at hadd
  have halg : 6 * (m - 1) ^ 2 + 3 * (3 * m - 2) = m * (6 * m - 3) := by
    zify [hm, show 3 ≤ 6 * m by omega, show 2 ≤ 3 * m by omega]; ring
  exact ⟨by rw [hsq, Nat.mul_div_right _ (by omega : 0 < 36)]; omega, ⟨(m - 1) ^ 2, hsq⟩⟩

/-! ### 5. Triple points per line (`lemma: least number of points`, `cor: points of Ln`) -/

/-- The set of triple intersection points $\mathcal{B}_n$ lying on the $i$-th line $L_i$. -/
def triplePointsOnLine (n : ℕ) (i : Fin n) : Set ProjPlane :=
  {P ∈ boroczkyTriplePoints n | vanishesAt P (boroczkyLine n i)}

lemma triplePointsOnLine_def (n : ℕ) (i : Fin n) :
    triplePointsOnLine n i =
      {P ∈ boroczkyTriplePoints n | vanishesAt P (boroczkyLine n i)} := by
  unfold triplePointsOnLine; rfl

@[simp]
lemma mem_triplePointsOnLine_iff {n : ℕ} {i : Fin n} {P : ProjPlane} :
    P ∈ triplePointsOnLine n i ↔
      P ∈ boroczkyTriplePoints n ∧ vanishesAt P (boroczkyLine n i) := by
  rw [triplePointsOnLine_def]; rfl

theorem triplePointsOnLine_finite (n : ℕ) (i : Fin n) : (triplePointsOnLine n i).Finite :=
  (boroczkyTriplePoints_finite n).subset fun _ h ↦ (mem_triplePointsOnLine_iff.mp h).1

private lemma card_zmodTriples_containing {n m : ℕ} [NeZero n] (hn : n = m + m) (hm : 2 ≤ m)
    (i : Fin n) :
    ((zmodTriples n).filter fun t ↦ (i.val : ZMod n) ∈ t).card =
      if 2 ≤ i.val ∧ Even i.val ∧ 3 * i.val ≠ n ∧ 3 * i.val ≠ 2 * n then m - 2
      else m - 1 := by
  set iZ : ZMod n := (i.val : ZMod n)
  set Ts : Finset (Finset (ZMod n)) := (zmodTriples n).filter fun t ↦ iZ ∈ t
  set GoodJ : Finset (ZMod n) :=
    Finset.univ.filter fun j : ZMod n ↦ j ≠ iZ ∧ 2 * j ≠ -iZ ∧ j ≠ -2 * iZ
  have h2Ts : GoodJ.card = 2 * Ts.card := by
    have hmap : ∀ j ∈ GoodJ, ({iZ, j, -iZ - j} : Finset (ZMod n)) ∈ Ts := by
      intro j hj; simp only [GoodJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hij : iZ ≠ j := hj.1.symm
      have hik : iZ ≠ -iZ - j := fun h ↦ hj.2.2 (by linear_combination h)
      have hjk : j ≠ -iZ - j := fun h ↦ hj.2.1 (by linear_combination h)
      simp only [Ts, Finset.mem_filter, mem_zmodTriples_iff, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, hij, hik, hjk, rfl⟩, ?_⟩
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
        Finset.sum_singleton]; ring
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib2 : ∀ t ∈ Ts,
        (GoodJ.filter fun j ↦ ({iZ, j, -iZ - j} : Finset (ZMod n)) = t).card = 2 := by
      intro t ht; simp only [Ts, Finset.mem_filter, mem_zmodTriples_iff] at ht
      have hset :
          (GoodJ.filter fun j ↦ ({iZ, j, -iZ - j} : Finset (ZMod n)) = t) = t.erase iZ := by
        ext j; simp only [Finset.mem_filter, GoodJ, Finset.mem_univ, true_and, Finset.mem_erase]
        refine ⟨fun ⟨⟨hji, _, _⟩, h3⟩ ↦ ⟨hji, by rw [← h3]; simp⟩, fun ⟨hji, hjt⟩ ↦ ?_⟩
        obtain ⟨hteq, hik, hjk⟩ := zmodTriple_third_eq ht.1.1 ht.1.2 ht.2 hjt hji.symm
        exact ⟨⟨hji, fun h ↦ hjk (by linear_combination h),
          fun h ↦ hik (by linear_combination h)⟩, hteq.symm⟩
      rw [hset, Finset.card_erase_of_mem ht.2, ht.1.1]
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
  set BadJ : Finset (ZMod n) :=
    Finset.univ.filter fun j : ZMod n ↦ j = iZ ∨ 2 * j = -iZ ∨ j = -2 * iZ
  have hGoodBad : GoodJ.card + BadJ.card = n := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
      (p := fun j : ZMod n ↦ j = iZ ∨ 2 * j = -iZ ∨ j = -2 * iZ)
    rw [Finset.card_univ, ZMod.card] at hcomp
    change BadJ.card + _ = n at hcomp
    rw [show GoodJ = Finset.univ.filter
      (fun j : ZMod n ↦ ¬ (j = iZ ∨ 2 * j = -iZ ∨ j = -2 * iZ)) by
        ext j; simp only [GoodJ, Finset.mem_filter, Finset.mem_univ, true_and]; tauto]
    omega
  have h3z : 3 * iZ = 0 ↔ i.val = 0 ∨ 3 * i.val = n ∨ 3 * i.val = 2 * n := by
    simpa [iZ, ZMod.val_natCast_of_lt i.isLt] using zmod_three_mul_eq_zero_iff iZ
  have h2sol : ∀ (t : ℕ), i.val = t + t →
      ∀ j : ZMod n, 2 * j = -iZ ↔
        j = -((t : ℕ) : ZMod n) ∨ j = (m : ZMod n) - ((t : ℕ) : ZMod n) := fun t ht j ↦ by
    have hiZ : iZ = 2 * ((t : ℕ) : ZMod n) := by simp only [iZ, ht, Nat.cast_add]; ring
    have h2m : (2 : ZMod n) * (m : ZMod n) = 0 := by
      calc (2 : ZMod n) * (m : ZMod n) = ((m + m : ℕ) : ZMod n) := by push_cast; ring
        _ = (n : ZMod n) := by rw [hn]
        _ = 0 := ZMod.natCast_self n
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl
      · linear_combination hiZ
      · linear_combination h2m + hiZ⟩
    set y := j + (t : ZMod n)
    have hy : n ∣ 2 * y.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      linear_combination h - hiZ
    rcases hy with ⟨q, hq⟩
    have hylt : y.val < n := ZMod.val_lt y
    have hq2 : q < 2 := by nlinarith
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; have : y = 0 := by
        rw [← ZMod.natCast_zmod_val y, show y.val = 0 by omega, Nat.cast_zero]
      linear_combination this
    · right; have : y = (m : ZMod n) := by
        rw [← ZMod.natCast_zmod_val y, show y.val = m by omega]
      linear_combination this
  have hm_ne : (m : ZMod n) ≠ 0 := fun h ↦ by
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : m < n)] at hv; omega
  have hBad_card : BadJ.card =
      if 2 ≤ i.val ∧ Even i.val ∧ 3 * i.val ≠ n ∧ 3 * i.val ≠ 2 * n then 4 else 2 := by
    split_ifs with hcond
    · rcases hcond with ⟨_, ⟨t, ht⟩, h3ne1, h3ne2⟩
      have h3ne : 3 * iZ ≠ 0 := by rw [ne_eq, h3z]; omega
      set a1 : ZMod n := -((t : ℕ) : ZMod n)
      set a2 : ZMod n := (m : ZMod n) - ((t : ℕ) : ZMod n)
      have hBad_eq : BadJ = {iZ, -2 * iZ, a1, a2} := by
        ext j; simp only [BadJ, Finset.mem_filter, Finset.mem_univ, true_and, h2sol t ht,
          Finset.mem_insert, Finset.mem_singleton]; tauto
      have h2a1 := (h2sol t ht a1).mpr (Or.inl rfl)
      have h2a2 := (h2sol t ht a2).mpr (Or.inr rfl)
      have h12 : iZ ≠ -2 * iZ := fun h ↦ h3ne (by linear_combination h)
      have h13 : iZ ≠ a1 := fun h ↦ h3ne (by linear_combination 2 * h + h2a1)
      have h14 : iZ ≠ a2 := fun h ↦ h3ne (by linear_combination 2 * h + h2a2)
      have h23 : -2 * iZ ≠ a1 := fun h ↦ h3ne (by linear_combination -2 * h - h2a1)
      have h24 : -2 * iZ ≠ a2 := fun h ↦ h3ne (by linear_combination -2 * h - h2a2)
      have h34 : a1 ≠ a2 := fun h ↦ hm_ne (by linear_combination -h)
      rw [hBad_eq,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h34),
        Finset.card_singleton]
    · by_cases hevi : Even i.val
      · rcases hevi with ⟨t, ht⟩
        have h3eq : 3 * iZ = 0 := by
          rw [h3z]; by_contra h; exact hcond ⟨by omega, ⟨t, ht⟩, by omega, by omega⟩
        set a1 : ZMod n := -((t : ℕ) : ZMod n)
        set a2 : ZMod n := (m : ZMod n) - ((t : ℕ) : ZMod n)
        have hi_in : iZ = a1 ∨ iZ = a2 := (h2sol t ht iZ).mp (by linear_combination h3eq)
        have hneg2 : -2 * iZ = iZ := by linear_combination -h3eq
        have hBad_eq : BadJ = {a1, a2} := by
          ext j; simp only [BadJ, Finset.mem_filter, Finset.mem_univ, true_and, h2sol t ht,
            hneg2, Finset.mem_insert, Finset.mem_singleton]
          rcases hi_in with h | h <;> rw [h] <;> tauto
        rw [hBad_eq, Finset.card_pair (fun h ↦ hm_ne (by linear_combination -h))]
      · rcases Nat.not_even_iff_odd.mp hevi with ⟨t, ht⟩
        have hno2 : ∀ j : ZMod n, 2 * j ≠ -iZ := fun j hj ↦ by
          have h0 : ((i.val + 2 * j.val : ℕ) : ZMod n) = 0 := by
            push_cast; rw [ZMod.natCast_zmod_val]; change iZ + 2 * j = 0; linear_combination hj
          rcases (ZMod.natCast_eq_zero_iff _ _).mp h0 with ⟨q, hq⟩
          have : n * q = 2 * (m * q) := by rw [hn]; ring
          omega
        have hne : iZ ≠ -2 * iZ := fun h ↦ by
          have h0 : 3 * iZ = 0 := by linear_combination h
          rw [h3z] at h0; omega
        have hBad_eq : BadJ = {iZ, -2 * iZ} := by
          ext j; simp only [BadJ, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> tauto⟩
          rcases h with rfl | h2 | rfl
          · exact Or.inl rfl
          · exact absurd h2 (hno2 j)
          · exact Or.inr rfl
        rw [hBad_eq, Finset.card_pair hne]
  split_ifs at hBad_card ⊢ <;> omega

/-- Exact count of triple points on each line $L_i$ for even $n \ge 4$
(`lemma: least number of points`). -/
theorem card_triplePointsOnLine {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (i : Fin n) :
    (triplePointsOnLine n i).ncard =
      if 2 ≤ i.val ∧ Even i.val ∧ 3 * i.val ≠ n ∧ 3 * i.val ≠ 2 * n then n / 2 - 2
      else n / 2 - 1 := by
  have : NeZero n := ⟨by omega⟩
  set iZ : ZMod n := finEquivZMod n i
  set Ts : Finset (Finset (ZMod n)) := (zmodTriples n).filter fun t ↦ iZ ∈ t
  have hncard_Ts : (triplePointsOnLine n i).ncard = Ts.card := by
    rw [← Set.ncard_coe_finset Ts]
    refine Set.ncard_congr
      (fun P hP ↦ (boroczkyTriplePointsEquiv n
        ⟨P, (mem_triplePointsOnLine_iff.mp hP).1⟩).1.image (finEquivZMod n)) ?_ ?_ ?_
    · intro P hP; have hP' := mem_triplePointsOnLine_iff.mp hP
      simp only [Ts, Finset.mem_coe, Finset.mem_filter]
      exact ⟨(image_mem_zmodTriples_iff _).mpr (boroczkyTriplePointsEquiv n ⟨P, hP'.1⟩).2,
        Finset.mem_image_of_mem _
          ((mem_boroczkyTriplePointsEquiv_iff ⟨P, hP'.1⟩ i).mpr hP'.2)⟩
    · intro P Q hP hQ h
      have h1 : (boroczkyTriplePointsEquiv n ⟨P, (mem_triplePointsOnLine_iff.mp hP).1⟩).1 =
          (boroczkyTriplePointsEquiv n ⟨Q, (mem_triplePointsOnLine_iff.mp hQ).1⟩).1 := by
        ext j; simpa [(finEquivZMod n).injective.eq_iff] using
          Finset.ext_iff.mp h (finEquivZMod n j)
      exact congr_arg Subtype.val ((boroczkyTriplePointsEquiv n).injective (Subtype.ext h1))
    · intro t ht; simp only [Ts, Finset.mem_coe, Finset.mem_filter] at ht
      have hmem : t.image (finEquivZMod n).symm ∈ zeroSumTriples n :=
        (image_mem_zmodTriples_iff _).mp (by convert ht.1 using 1; ext x; simp)
      set P := (boroczkyTriplePointsEquiv n).symm ⟨t.image (finEquivZMod n).symm, hmem⟩
      refine ⟨P.1, mem_triplePointsOnLine_iff.mpr ⟨P.2, ?_⟩, ?_⟩
      · rw [← mem_boroczkyTriplePointsEquiv_iff P i]
        simp only [P, Equiv.apply_symm_apply, Finset.mem_image]
        exact ⟨iZ, ht.2, (finEquivZMod n).symm_apply_apply i⟩
      · simp only [P]; ext x; simp
  rw [hncard_Ts]
  rcases heven with ⟨m, hm⟩
  have h := card_zmodTriples_containing hm (by omega : 2 ≤ m) i
  simpa [Ts, iZ, finEquivZMod_apply, show n / 2 = m by omega] using h

/-- Lemma (`lemma: least number of points`): For even $n \ge 8$, every line $L_i \in \mathcal{L}_n$
contains at least $\lfloor n / 3 \rfloor$ triple points of $\mathcal{B}_n$. -/
theorem card_triplePointsOnLine_ge_div_three {n : ℕ} (hn : 8 ≤ n) (heven : Even n) (i : Fin n) :
    n / 3 ≤ (triplePointsOnLine n i).ncard := by
  rw [card_triplePointsOnLine (by omega) heven i]
  rcases heven with ⟨m, rfl⟩; split_ifs <;> omega

/-- Corollary (`cor: points of Ln`): For even $n \ge 14$, every line $L_i \in \mathcal{L}_n$
contains at least $\lfloor n / 3 \rfloor + 1$ triple points of $\mathcal{B}_n$. -/
theorem card_triplePointsOnLine_ge_div_three_add_one {n : ℕ} (hn : 14 ≤ n) (heven : Even n)
    (i : Fin n) :
    n / 3 + 1 ≤ (triplePointsOnLine n i).ncard := by
  rw [card_triplePointsOnLine (by omega) heven i]
  rcases heven with ⟨m, rfl⟩; split_ifs <;> omega

/-- Specialization to $n = 12$: the $3$ tangent lines $L_2, L_6, L_{10}$ each contain $4$ triple
points of $\mathcal{B}_{12}$, and the $9$ non-tangent lines each contain $5$ triple points. -/
theorem card_triplePointsOnLine_twelve (i : Fin 12) :
    (triplePointsOnLine 12 i).ncard = if i.val ∈ ({2, 6, 10} : Finset ℕ) then 4 else 5 := by
  rw [card_triplePointsOnLine (by omega) ⟨6, rfl⟩ i]
  have hiff : ∀ k : Fin 12, (2 ≤ k.val ∧ Even k.val ∧ 3 * k.val ≠ 12 ∧ 3 * k.val ≠ 2 * 12) ↔
      k.val ∈ ({2, 6, 10} : Finset ℕ) := by decide
  simp [hiff i]

/-- The three tangent lines $L_2, L_6, L_{10}$ of $B_{12}$ are not concurrent (since
$2 + 6 + 10 = 18$ is not divisible by $12$). -/
theorem tangentLines_twelve_not_concurrent :
    ¬ ∃ P : ProjPlane,
      vanishesAt P (boroczkyLine 12 ⟨2, by omega⟩) ∧
      vanishesAt P (boroczkyLine 12 ⟨6, by omega⟩) ∧
      vanishesAt P (boroczkyLine 12 ⟨10, by omega⟩) := by
  rw [lines_concurrent_iff (by decide) (by decide) (by decide)]; norm_num

/-- Every point $P \in \mathbb{P}^2$ lies on at most $2$ of the $3$ tangent lines
$L_2, L_6, L_{10}$ of $B_{12}$. -/
theorem tangentLines_twelve_card_le_two (P : ProjPlane) :
    ({i : Fin 12 | i.val ∈ ({2, 6, 10} : Finset ℕ) ∧
      vanishesAt P (boroczkyLine 12 i)}).ncard ≤ 2 := by
  set S : Set (Fin 12) :=
    {i : Fin 12 | i.val ∈ ({2, 6, 10} : Finset ℕ) ∧ vanishesAt P (boroczkyLine 12 i)}
  set T : Finset (Fin 12) := {⟨2, by omega⟩, ⟨6, by omega⟩, ⟨10, by omega⟩}
  have hsub : (Set.toFinite S).toFinset ⊆ T := fun i hi ↦ by
    simp only [Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq, T, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff] at hi ⊢; exact hi.1
  have hne : (Set.toFinite S).toFinset ≠ T := fun heq ↦ by
    have hmem : ∀ i ∈ T, vanishesAt P (boroczkyLine 12 i) := fun i hi ↦ by
      have hiS : i ∈ S := (Set.Finite.mem_toFinset (Set.toFinite S)).mp (heq ▸ hi)
      exact hiS.2
    exact tangentLines_twelve_not_concurrent ⟨P,
      hmem ⟨2, by omega⟩ (by simp [T]),
      hmem ⟨6, by omega⟩ (by simp [T]),
      hmem ⟨10, by omega⟩ (by simp [T])⟩
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hT3 : T.card = 3 := by decide
  omega

end Papers.arxiv_2510_17029
