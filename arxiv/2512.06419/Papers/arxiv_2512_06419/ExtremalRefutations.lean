/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, Ming-Sheng Liu, "Multidimensional analogues of the improved Bohr's
   inequality", arXiv:2512.06419, https://arxiv.org/abs/2512.06419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06419.Defs
public import Papers.arxiv_2512_06419.Background1D
public import Papers.arxiv_2512_06419.PolydiskLemmas
public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.Defs

/-!
# Dimension-$n \ge 2$ Extremal Failures for `arXiv:2512.06419`

Formalizes zero-`sorry`, standard-Lean-axioms disproofs of the claimed extremal function
`polydiscExtremal n a` (`Eq-2.2`, `P4-Aha_Maj_Sar-25-11-2025.tex:201–217, 428–598`) in dimensions
`n ≥ 2`:

* `Papers.arxiv_2512_06419.polydiscExtremal_not_boundedByOne`: fails `IsBoundedByOneOnPolydisc n`
  for every `n ≥ 2` and `a ∈ [0, 1)`.
* `Papers.arxiv_2512_06419.polydiscAreaSum_polydiscExtremal_strict_lt`: strict `<` in the
  claimed area-sum evaluations of `L436`, `L528`, `L588` for `n ≥ 2`, `0 < a < 1`.
* `Papers.arxiv_2512_06419.polydiscExtremal_functionalA_lt_one`,
  `Papers.arxiv_2512_06419.polydiscExtremal_functionalA_lt_one_all`,
  `Papers.arxiv_2512_06419.polydiscExtremal_functionalB_lt_one`,
  `Papers.arxiv_2512_06419.polydiscExtremal_functionalB_lt_one_all`: equality fails (`< 1`) in
  Theorems 2.1 and 2.2 for every `n ≥ 2` and `a ∈ [0, 1)`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open Finset.Nat (antidiagonalTuple mem_antidiagonalTuple)

namespace Papers.arxiv_2512_06419

/-- For every `n ≥ 2` and `0 ≤ a < 1`, the paper's extremal function `polydiscExtremal n a`
(`Eq-2.2`, `P4-Aha_Maj_Sar-25-11-2025.tex:203`) fails `IsBoundedByOneOnPolydisc n`. -/
theorem polydiscExtremal_not_boundedByOne {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) : ¬ IsBoundedByOneOnPolydisc n (polydiscExtremal n a) := by
  intro hf
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  let z : Fin n → ℂ := fun j ↦
    (if j = j₀ then -(3 / 4 : ℂ) else 0) + (if j = j₁ then -(3 / 4 : ℂ) else 0)
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ by
      rw [mem_ball_zero_iff]
      by_cases h0 : j = j₀
      · subst h0; simp [z, hne]; norm_num
      · by_cases h1 : j = j₁
        · subst h1; simp [z, hne.symm]; norm_num
        · simp [z, h0, h1]
  have hsum : (∑ j : Fin n, z j) = -(3 / 2 : ℂ) := by
    simp only [z, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hval : ‖polydiscExtremal n a z‖ = (a + 3 / 2) / (1 + 3 * a / 2) := by
    rw [polydiscExtremal_apply, hsum,
      show (a : ℂ) - -(3 / 2 : ℂ) = ((a + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -(3 / 2 : ℂ) = ((1 + 3 * a / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by linarith)]
  have hgt : 1 < ‖polydiscExtremal n a z‖ := by
    rw [hval, lt_div_iff₀ (by linarith)]; linarith
  linarith [hf.norm_le_one hz_mem]

private lemma polydiscExtremal_eq_scaled_comp_smul {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    polydiscExtremal n a = fun z ↦ polydiscExtremalScaled n a ((n : ℂ) • z) := by
  ext z
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [polydiscExtremal_apply, polydiscExtremalScaled_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have h2 : ((a : ℂ) / (n : ℂ)) * ((n : ℂ) * ∑ j : Fin n, z j) = (a : ℂ) * ∑ j : Fin n, z j := by
    field_simp [hn_ne]
  rw [h2]

/-- Standard-Lean-axioms refutation of Eqs. `(436)`, `(528)`, and `(588)`
(`P4-Aha_Maj_Sar-25-11-2025.tex:436, 528, 588`): for all `n ≥ 2`, `0 < a < 1`, and `0 < ρ` with
`n * ρ ≤ 1 / √2`, `polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ)` is strictly smaller than
the claimed `(n * ρ)^2 * (1 - a^2)^2 / (1 - a^2 * (n * ρ)^2)^2`. -/
theorem polydiscAreaSum_polydiscExtremal_strict_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hnr : (n : ℝ) * ρ ≤ 1 / Real.sqrt 2) :
    polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ) <
      ((n : ℝ) * ρ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ((n : ℝ) * ρ) ^ 2) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt := lemma1_part_a_scaledExtremal_strict_lt hn ha0 ha1
    (by positivity : 0 < (n : ℝ) * ρ) hnr
  rw [polydiscAreaSum_const]
  refine (le_of_eq (tsum_congr fun k ↦ ?_)).trans_lt hlt
  have hsum : (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff (polydiscExtremal n a) 0 α‖ ^ 2) =
      (n : ℝ) ^ (2 * (k + 1)) * ∑ α ∈ antidiagonalTuple n (k + 1),
        ‖Complex.holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [polydiscExtremal_eq_scaled_comp_smul hn1, Complex.holomorphicTaylorCoeff_comp_smul _ hc,
      norm_mul, norm_pow, Complex.norm_natCast, mem_antidiagonalTuple.mp hα, mul_pow, ← pow_mul,
      mul_comm (k + 1) 2]
  rw [hsum, mul_pow]
  ring

private noncomputable def natUnitSumPoly (n k : ℕ) : MvPolynomial (Fin n) ℕ :=
  (∑ j : Fin n, MvPolynomial.X j) ^ k

private lemma natUnitSumPoly_isHomogeneous (n k : ℕ) :
    (natUnitSumPoly n k).IsHomogeneous k := by
  simpa [natUnitSumPoly] using (MvPolynomial.IsHomogeneous.sum Finset.univ
    (fun j ↦ MvPolynomial.X j) 1 fun j _ ↦ MvPolynomial.isHomogeneous_X ℕ j).pow k

private lemma eval_natUnitSumPoly_ones (n k : ℕ) :
    ∑ α ∈ antidiagonalTuple n k,
      ((natUnitSumPoly n k).coeff (Finsupp.equivFunOnFinite.symm α) : ℝ) = (n : ℝ) ^ k := by
  let P : MvPolynomial (Fin n) ℝ := MvPolynomial.map (Nat.castRingHom ℝ) (natUnitSumPoly n k)
  have heval : MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℝ)) P = (n : ℝ) ^ k := by
    simp [P, natUnitSumPoly, map_pow, map_sum]
  rw [← heval, MvPolynomial.eval_eq']
  have hsub : P.support ⊆ ((antidiagonalTuple n k).image Finsupp.equivFunOnFinite.symm) := by
    intro d hd
    have hd_nat : d ∈ (natUnitSumPoly n k).support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro h0; apply hd; simp [P, MvPolynomial.coeff_map, h0]
    have hdeg : Finsupp.degree d = k := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hd_nat)
        ((natUnitSumPoly_isHomogeneous n k).coeff_eq_zero hne)
    refine Finset.mem_image.mpr ⟨d, mem_antidiagonalTuple.mpr ?_,
      Finsupp.equivFunOnFinite.symm_apply_apply d⟩
    rw [Finsupp.degree_apply] at hdeg
    rw [← hdeg]
    exact (Finset.sum_subset (Finset.subset_univ d.support)
      fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj).symm
  refine Eq.symm ((Finset.sum_subset hsub fun d _ hnot ↦ ?_).trans ?_)
  · have h0 := MvPolynomial.notMem_support_iff.mp hnot; simp [h0]
  · rw [Finset.sum_image fun α₁ _ α₂ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [P, MvPolynomial.coeff_map]

private lemma holomorphicTaylorCoeff_polydiscExtremalScaled {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : |a| < 1) (k : ℕ) (α : Fin n → ℕ) (hα : α ∈ antidiagonalTuple n (k + 1)) :
    Complex.holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α =
      -(1 - (a : ℂ) ^ 2) * (a : ℂ) ^ k * ((n : ℂ)⁻¹) ^ (k + 1) *
        ((natUnitSumPoly n (k + 1)).coeff (Finsupp.equivFunOnFinite.symm α) : ℂ) := by
  let f := polydiscExtremalScaled n a
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha.le
  let c : ℂ := Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1) * ((n : ℂ)⁻¹) ^ (k + 1)
  let Q₁ : MvPolynomial (Fin n) ℂ := ∑ β ∈ antidiagonalTuple n (k + 1),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (Complex.holomorphicTaylorCoeff f 0 β)
  let Q₂ : MvPolynomial (Fin n) ℂ :=
    c • MvPolynomial.map (Nat.castRingHom ℂ) (natUnitSumPoly n (k + 1))
  have heq : ∀ w ∈ Complex.lpUnitBall ⊤ n,
      MvPolynomial.eval w Q₁ = MvPolynomial.eval w Q₂ := fun w hw ↦ by
    have hw1 : ∀ j, ‖w j‖ ≤ 1 := fun j ↦
      (Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hw j).le
    have hlhs : MvPolynomial.eval w Q₁ = Complex.homogTaylorPoly f (k + 1) w := by
      simp only [Q₁, map_sum, MvPolynomial.eval_monomial, Complex.homogTaylorPoly_def]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hp : (Finsupp.equivFunOnFinite.symm β).prod (fun j e ↦ w j ^ e) =
          ∏ j : Fin n, w j ^ β j := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        rfl
      rw [hp, mul_comm]
    have hrhs : MvPolynomial.eval w Q₂ = c * (∑ j : Fin n, w j) ^ (k + 1) := by
      simp [Q₂, natUnitSumPoly, map_pow, map_sum]
    have hu : ‖(n : ℂ)⁻¹ * ∑ j : Fin n, w j‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (inv_mul_le_one₀ (Nat.cast_pos.mpr hn)).mpr
        ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hw1 j).trans_eq (by simp)))
    have hslice : Complex.homogTaylorPoly f (k + 1) w =
        Complex.taylorCoeffAtZero (fun t : ℂ ↦ f (t • w)) (k + 1) :=
      (taylorCoeffAtZero_slice hf.differentiableOn hw1 (k + 1)).symm
    have hcomp : (fun t : ℂ ↦ f (t • w)) =
        fun t : ℂ ↦ Complex.bohrExtremal a (((n : ℂ)⁻¹ * ∑ j : Fin n, w j) * t) := by
      ext t
      simp only [f, polydiscExtremalScaled_apply, Complex.bohrExtremal_apply, Pi.smul_apply,
        smul_eq_mul, ← Finset.mul_sum, div_eq_mul_inv]
      ring
    rw [hlhs, hrhs, hslice, hcomp,
      Complex.taylorCoeffAtZero_comp_mul (Complex.isUnitDiscSelfMap_bohrExtremal ha).1 hu (k + 1),
      mul_pow]
    dsimp [c]; ring
  have hd_poly (P : MvPolynomial (Fin n) ℂ) :
      DifferentiableOn ℂ (fun w ↦ MvPolynomial.eval w P) (Complex.lpUnitBall ⊤ n) :=
    (by rw [funext fun w ↦ MvPolynomial.eval_eq' w P]; fun_prop :
      Differentiable ℂ (fun w ↦ MvPolynomial.eval w P)).differentiableOn
  have ho := Complex.isOpen_lpUnitBall le_top n
  have hc := Complex.isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top n
  have huniq := (Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (Complex.nonempty_lpUnitBall ENNReal.zero_lt_top n) ho hc (hd_poly Q₁)).unique
    (fun w hw ↦ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt ho hc
      (hd_poly Q₁) hw)
    fun w hw ↦ (heq w hw).symm ▸ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      ho hc (hd_poly Q₂) hw
  have hcoeff := congrArg (· α) huniq
  rw [Complex.holomorphicTaylorCoeff_mvPolynomial_eval,
    Complex.holomorphicTaylorCoeff_mvPolynomial_eval] at hcoeff
  have hQ₁ : Q₁.coeff (Finsupp.equivFunOnFinite.symm α) =
      Complex.holomorphicTaylorCoeff f 0 α := by
    simp only [Q₁, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine (Finset.sum_eq_single α (fun β _ hne ↦ by
      have hne' : Finsupp.equivFunOnFinite.symm β ≠ Finsupp.equivFunOnFinite.symm α :=
        fun h ↦ hne (Finsupp.equivFunOnFinite.symm.injective h)
      simp [hne'])
      (fun h ↦ absurd hα h)).trans (by simp)
  rw [hQ₁] at hcoeff
  rw [hcoeff]
  simp only [Q₂, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul, c,
    Complex.taylorCoeffAtZero_bohrExtremal_succ ha k]
  push_cast
  ring

private lemma polydiscBohrMajorant_polydiscExtremal_eq_scaled {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    polydiscBohrMajorant (polydiscExtremal n a) (fun _ ↦ (ρ : ℂ)) =
      polydiscBohrMajorant (polydiscExtremalScaled n a)
        (fun _ ↦ (((n : ℝ) * ρ : ℝ) : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu0 : 0 ≤ (n : ℝ) * ρ := by positivity
  rw [polydiscBohrMajorant_def, polydiscBohrMajorant_def]
  refine tsum_congr fun α ↦ ?_
  rw [polydiscExtremal_eq_scaled_comp_smul hn, Complex.holomorphicTaylorCoeff_comp_smul _ hn_ne,
    norm_mul, norm_pow, Complex.norm_natCast, mul_comm ((n : ℝ) ^ _), mul_assoc]
  congr 1
  simp only [Complex.norm_of_nonneg hρ0, Complex.norm_of_nonneg hu0, Finset.prod_pow_eq_pow_sum]
  rw [mul_pow]

private lemma polydiscBohrMajorant_polydiscExtremal_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hnr : (n : ℝ) * ρ < 1) :
    polydiscBohrMajorant (polydiscExtremal n a) (fun _ ↦ (ρ : ℂ)) =
      a + (1 - a ^ 2) * ((n : ℝ) * ρ) / (1 - a * ((n : ℝ) * ρ)) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha_abs.le
  let u : ℝ := (n : ℝ) * ρ
  have hu0 : 0 ≤ u := by positivity
  have hu_mem : (fun _ : Fin n ↦ (u : ℂ)) ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun _ _ ↦ by
      rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hu0]
  rw [polydiscBohrMajorant_polydiscExtremal_eq_scaled hn a hρ0,
    show (fun _ : Fin n ↦ (((n : ℝ) * ρ : ℝ) : ℂ)) = fun _ ↦ (u : ℂ) from rfl,
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hu_mem,
    polydiscTailMajorant_const_real _ hu0]
  have hf0 : ‖polydiscExtremalScaled n a 0‖ = a := by
    rw [polydiscExtremalScaled_apply]; simp [abs_of_nonneg ha0]
  rw [hf0]
  have htail_term (k : ℕ) : (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖) * u ^ (k + 1) =
      (1 - a ^ 2) * a ^ k * u ^ (k + 1) := by
    have hcoeff (α : Fin n → ℕ) (hα : α ∈ antidiagonalTuple n (k + 1)) :
        ‖Complex.holomorphicTaylorCoeff (polydiscExtremalScaled n a) 0 α‖ =
          (1 - a ^ 2) * a ^ k * (n : ℝ)⁻¹ ^ (k + 1) *
            ((natUnitSumPoly n (k + 1)).coeff (Finsupp.equivFunOnFinite.symm α) : ℝ) := by
      rw [holomorphicTaylorCoeff_polydiscExtremalScaled hn ha_abs k α hα, norm_mul, norm_mul,
        norm_mul, norm_neg, show (1 - (a : ℂ) ^ 2) = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by nlinarith), norm_pow, Complex.norm_of_nonneg ha0, norm_pow,
        norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, eval_natUnitSumPoly_ones n (k + 1)]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [mul_assoc _ ((n : ℝ)⁻¹ ^ (k + 1)), ← mul_pow, inv_mul_cancel₀ hn_ne, one_pow, mul_one]
  simp_rw [htail_term]
  have hlt : a * u < 1 := by nlinarith
  have hcongr : (∑' k : ℕ, (1 - a ^ 2) * a ^ k * u ^ (k + 1)) =
      (1 - a ^ 2) * u * ∑' k : ℕ, (a * u) ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [hcongr, tsum_geometric_of_lt_one (mul_nonneg ha0 hu0) hlt, div_eq_mul_inv]

private lemma polydiscTailMajorant_polydiscExtremal_eq {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hnr : (n : ℝ) * ρ < 1) :
    polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ (ρ : ℂ)) =
      (1 - a ^ 2) * ((n : ℝ) * ρ) / (1 - a * ((n : ℝ) * ρ)) := by
  have hb := polydiscBohrMajorant_polydiscExtremal_eq hn ha0 ha1 hρ0 hnr
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha_abs.le
  let u : ℝ := (n : ℝ) * ρ
  have hu0 : 0 ≤ u := by positivity
  have hu_mem : (fun _ : Fin n ↦ (u : ℂ)) ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun _ _ ↦ by
      rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hu0]
  have htscale : polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ (ρ : ℂ)) =
      polydiscTailMajorant (polydiscExtremalScaled n a) (fun _ ↦ (u : ℂ)) := by
    rw [polydiscTailMajorant_const_real _ hρ0, polydiscTailMajorant_const_real _ hu0]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [polydiscExtremal_eq_scaled_comp_smul hn, Complex.holomorphicTaylorCoeff_comp_smul _ hn_ne,
      norm_mul, norm_pow, Complex.norm_natCast, mem_antidiagonalTuple.mp hα]
    dsimp [u]; ring
  rw [htscale]
  have hzero : ‖polydiscExtremalScaled n a 0‖ = a := by
    rw [polydiscExtremalScaled_apply]; simp [abs_of_nonneg ha0]
  rw [polydiscBohrMajorant_polydiscExtremal_eq_scaled hn a hρ0,
    show (fun _ : Fin n ↦ (((n : ℝ) * ρ : ℝ) : ℂ)) = fun _ ↦ (u : ℂ) from rfl,
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hu_mem, hzero] at hb
  linarith

private lemma polydiscAreaSum_polydiscExtremal_zero {n : ℕ} {ρ : ℝ} :
    polydiscAreaSum (polydiscExtremal n 0) (fun _ ↦ ρ) = (n : ℝ) * ρ ^ 2 := by
  have hf : polydiscExtremal n 0 = fun z ↦ -∑ j : Fin n, z j := by
    ext z; simp [polydiscExtremal_apply]
  have hP : ∀ z, polydiscExtremal n 0 z =
      MvPolynomial.eval z (-(∑ j : Fin n, MvPolynomial.X j)) := fun z ↦ by
    simp [hf]
  rw [polydiscAreaSum_const]
  have hcoeff0 : (∑ α ∈ antidiagonalTuple n 1,
      ‖Complex.holomorphicTaylorCoeff (polydiscExtremal n 0) 0 α‖ ^ 2) = n := by
    have hitem (α : Fin n → ℕ) (hα : α ∈ antidiagonalTuple n 1) :
        ‖Complex.holomorphicTaylorCoeff (polydiscExtremal n 0) 0 α‖ ^ 2 = 1 := by
      rw [funext hP, Complex.holomorphicTaylorCoeff_mvPolynomial_eval, ← MvPolynomial.lcoeff_apply,
        map_neg, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
      have hm := mem_antidiagonalTuple.mp hα
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, α j₀ = 1 ∧ ∀ j ≠ j₀, α j = 0 := by
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, α j ≠ 0)
        have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ j₀)
        refine ⟨j₀, by omega, fun j hj ↦ ?_⟩
        have hpair := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
        have hle2 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i))
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        omega
      have hα_eq : Finsupp.equivFunOnFinite.symm α = Finsupp.single j₀ 1 := by
        ext j
        by_cases hj : j = j₀
        · simp [hj, hj₀.1]
        · simp [hj₀.2 j hj, Finsupp.single_eq_of_ne hj]
      rw [hα_eq, Finset.sum_eq_single j₀ (fun j _ hj ↦ by
          rw [MvPolynomial.coeff_X]; split_ifs with h
          · exact False.elim (hj (by simpa [Finsupp.single_eq_of_ne hj] using congrArg (· j) h))
          · rfl) (fun h ↦ absurd (Finset.mem_univ j₀) h), MvPolynomial.coeff_X]
      simp
    have himg : antidiagonalTuple n 1 =
        (Finset.univ : Finset (Fin n)).image (fun j ↦ Pi.single j 1) := by
      ext α
      simp only [mem_antidiagonalTuple, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hm ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ by rw [← hj₀]; simp⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, α j ≠ 0)
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ j₀)
      have hzero_rest (j : Fin n) (hj : j ≠ j₀) : α j = 0 := by
        have hpair := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
        have hle2 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i))
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        omega
      refine ⟨j₀, funext fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · rw [hj, Pi.single_eq_same]
        have hpair := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
        have hsum_er : ∑ i ∈ Finset.univ.erase j₀, α i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hzero_rest i (Finset.mem_erase.mp hi).1
        omega
      · rw [Pi.single_eq_of_ne hj, hzero_rest j hj]
    rw [Finset.sum_congr rfl hitem, himg, Finset.sum_image fun j₁ _ j₂ _ h ↦ by
      by_contra hne; have := congr_fun h j₁; simp [Pi.single_eq_of_ne hne] at this]
    simp
  have hzero (k : ℕ) (hk : 1 ≤ k) : (∑ α ∈ antidiagonalTuple n (k + 1),
      ‖Complex.holomorphicTaylorCoeff (polydiscExtremal n 0) 0 α‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [funext hP, Complex.holomorphicTaylorCoeff_mvPolynomial_eval, ← MvPolynomial.lcoeff_apply,
      map_neg, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
    have hm := mem_antidiagonalTuple.mp hα
    have h0 : (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ).coeff
        (Finsupp.equivFunOnFinite.symm α)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [MvPolynomial.coeff_X]; split_ifs with h
      · have hs := congrArg (fun d : Fin n →₀ ℕ ↦ ∑ i : Fin n, d i) h
        simp [hm] at hs; omega
      · rfl
    simp [h0]
  rw [tsum_eq_single 0 (fun k hk ↦ by simp [hzero k (Nat.pos_of_ne_zero hk)])]
  simp [hcoeff0]

private lemma polydiscAreaSum_polydiscExtremal_one_third_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ 1 / (3 * (n : ℝ))) <
      9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 := by
  let ρ : ℝ := 1 / (3 * (n : ℝ))
  have hρ0 : 0 < ρ := by positivity
  have hnr : (n : ℝ) * ρ = 1 / 3 := by
    dsimp [ρ]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rcases eq_or_lt_of_le ha0 with rfl | ha0_pos
  · rw [show (fun _ : Fin n ↦ 1 / (3 * (n : ℝ))) = fun _ ↦ ρ from rfl,
      polydiscAreaSum_polydiscExtremal_zero]
    have hval : (n : ℝ) * ρ ^ 2 = 1 / (9 * (n : ℝ)) := by
      dsimp [ρ]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [hval]; norm_num
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  · refine (polydiscAreaSum_polydiscExtremal_strict_lt hn ha0_pos ha1 hρ0 ?_).trans_eq ?_
    · rw [hnr]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
        ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 3 ^ 2)).le
    · rw [hnr]
      have h1 : 0 < 1 - a ^ 2 * (1 / 3 : ℝ) ^ 2 := by nlinarith
      have h2 : 0 < 9 - a ^ 2 := by nlinarith
      rw [div_eq_div_iff (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne')]; ring

/-- Standard-Lean-axioms refutation of equality attainment for `polydiscExtremal n a` in Theorem 2.1
(`P4-Aha_Maj_Sar-25-11-2025.tex:201–204, 447`): for all `n ≥ 2` and `a ∈ [0, 1)`,
`functionalA (polydiscExtremal n a) z r < 1` at `z_j = 1 / (3n)`, `r_j = 1 / (3n)`. -/
theorem polydiscExtremal_functionalA_lt_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) :
    functionalA (polydiscExtremal n a)
      (fun _ ↦ (1 / (3 * (n : ℝ)) : ℂ)) (fun _ ↦ 1 / (3 * (n : ℝ))) < 1 := by
  let ρ : ℝ := 1 / (3 * (n : ℝ))
  have hρ0 : 0 < ρ := by positivity
  have hnr : (n : ℝ) * ρ = 1 / 3 := by
    dsimp [ρ]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hmaj : polydiscBohrMajorant (polydiscExtremal n a) (fun _ ↦ (ρ : ℂ)) =
      a + (1 - a ^ 2) / (3 - a) := by
    rw [polydiscBohrMajorant_polydiscExtremal_eq (by omega) ha0 ha1 hρ0.le (by rw [hnr]; norm_num),
      hnr]
    have : 3 - a ≠ 0 := by linarith
    field_simp
  have harea_lt := polydiscAreaSum_polydiscExtremal_one_third_lt hn ha0 ha1
  have harea_nn : 0 ≤ polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ) :=
    polydiscAreaSum_nonneg _ _
  have harea_sq_lt : (polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ)) ^ 2 <
      81 * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 :=
    (pow_lt_pow_left₀ harea_lt harea_nn two_ne_zero).trans_eq
      (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num)
  have ha16_lt : (16 / 9 : ℝ) * polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ) <
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 :=
    (mul_lt_mul_of_pos_left harea_lt (by norm_num)).trans_eq (by ring)
  have hlam_lt : lam₁ * (polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ)) ^ 2 <
      81 * lam₁ * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 :=
    (mul_lt_mul_of_pos_left harea_sq_lt lam₁_pos).trans_eq (by ring)
  rw [show (fun _ : Fin n ↦ (1 / (3 * (n : ℝ)) : ℂ)) = fun _ ↦ (ρ : ℂ) by
      ext; dsimp [ρ]; push_cast; rfl,
    show (fun _ : Fin n ↦ 1 / (3 * (n : ℝ))) = fun _ ↦ ρ from rfl,
    functionalA_def, hmaj]
  linarith [theoremC_case1_ineq ha0 ha1.le]

/-- Standard-Lean-axioms refutation of equality attainment for `polydiscExtremal n a` in Theorem 2.2
(`P4-Aha_Maj_Sar-25-11-2025.tex:210, 536`): for all `n ≥ 2` and `a ∈ [0, 1)`,
`functionalB (polydiscExtremal n a) z r < 1` at `z_j = -1 / (3n)`, `r_j = 1 / (3n)`. -/
theorem polydiscExtremal_functionalB_lt_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) :
    functionalB (polydiscExtremal n a)
      (fun _ ↦ -(1 / (3 * (n : ℝ)) : ℂ)) (fun _ ↦ 1 / (3 * (n : ℝ))) < 1 := by
  let ρ : ℝ := 1 / (3 * (n : ℝ))
  have hρ0 : 0 < ρ := by positivity
  have hnr : (n : ℝ) * ρ = 1 / 3 := by
    dsimp [ρ]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hfz : ‖polydiscExtremal n a (fun _ ↦ -(ρ : ℂ))‖ ^ 2 = ((1 + 3 * a) / (3 + a)) ^ 2 := by
    have hsum : (∑ _ : Fin n, -(ρ : ℂ)) = -((1 / 3 : ℝ) : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hnr]
    rw [polydiscExtremal_apply, hsum,
      show (a : ℂ) - -((1 / 3 : ℝ) : ℂ) = ((a + 1 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -((1 / 3 : ℝ) : ℂ) = ((1 + a / 3 : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by linarith)]
    congr 1; field_simp; ring
  have htail : polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ -(ρ : ℂ)) =
      (1 - a ^ 2) / (3 - a) := by
    have hnorm : polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ -(ρ : ℂ)) =
        polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ (ρ : ℂ)) := by
      rw [polydiscTailMajorant_def, polydiscTailMajorant_def]
      exact tsum_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [norm_neg]
    rw [hnorm, polydiscTailMajorant_polydiscExtremal_eq (by omega) ha0 ha1 hρ0.le
      (by rw [hnr]; norm_num), hnr]
    have : 3 - a ≠ 0 := by linarith
    field_simp
  have harea_lt := polydiscAreaSum_polydiscExtremal_one_third_lt hn ha0 ha1
  have harea_nn : 0 ≤ polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ) :=
    polydiscAreaSum_nonneg _ _
  have harea_sq_lt : (polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ)) ^ 2 <
      81 * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 :=
    (pow_lt_pow_left₀ harea_lt harea_nn two_ne_zero).trans_eq
      (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num)
  have ha16_lt : (16 / 9 : ℝ) * polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ) <
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 :=
    (mul_lt_mul_of_pos_left harea_lt (by norm_num)).trans_eq (by ring)
  have hlam_lt : lam₂ * (polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ)) ^ 2 <
      81 * lam₂ * (1 - a ^ 2) ^ 4 / (9 - a ^ 2) ^ 4 :=
    (mul_lt_mul_of_pos_left harea_sq_lt lam₂_pos).trans_eq (by ring)
  rw [show (fun _ : Fin n ↦ -(1 / (3 * (n : ℝ)) : ℂ)) = fun _ ↦ -(ρ : ℂ) by
      ext; dsimp [ρ]; push_cast; rfl,
    show (fun _ : Fin n ↦ 1 / (3 * (n : ℝ))) = fun _ ↦ ρ from rfl,
    functionalB_def, hfz, htail]
  linarith [theoremD_case1_ineq ha0 ha1.le]

private lemma polydiscBohrMajorant_polydiscExtremal_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {z : Fin n → ℂ} {ρ : ℝ} (hz : ∀ j, ‖z j‖ ≤ ρ)
    (hnr : (n : ℝ) * ρ < 1) :
    polydiscBohrMajorant (polydiscExtremal n a) z ≤
      polydiscBohrMajorant (polydiscExtremal n a) (fun _ ↦ ((ρ : ℝ) : ℂ)) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha_abs.le
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ0 : 0 ≤ ρ := (norm_nonneg (z ⟨0, hn⟩)).trans (hz ⟨0, hn⟩)
  have hscale (w : Fin n → ℂ) :
      polydiscBohrMajorant (polydiscExtremal n a) w =
        polydiscBohrMajorant (polydiscExtremalScaled n a) ((n : ℂ) • w) := by
    rw [polydiscBohrMajorant_def, polydiscBohrMajorant_def]
    refine tsum_congr fun α ↦ ?_
    rw [polydiscExtremal_eq_scaled_comp_smul hn, Complex.holomorphicTaylorCoeff_comp_smul _ hn_ne,
      norm_mul, norm_pow, Complex.norm_natCast, mul_comm ((n : ℝ) ^ _), mul_assoc]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hnr0 : 0 ≤ (n : ℝ) * ρ := by positivity
  have hmem : ((n : ℂ) • z) ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ by
      rw [mem_ball_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (hz j) (Nat.cast_nonneg n)).trans_lt hnr
  have hmem_c : ((n : ℂ) • fun _ : Fin n ↦ (ρ : ℂ)) ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun _ _ ↦ by
      rwa [mem_ball_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_of_nonneg hρ0]
  rw [hscale z, hscale (fun _ ↦ (ρ : ℂ)),
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hmem,
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hmem_c]
  have htail_le := polydiscTailMajorant_le_radial hf.differentiableOn
    (z := (n : ℂ) • z) (ρ := (n : ℝ) * ρ) (fun j ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hz j) (Nat.cast_nonneg n)) hnr
  have htail_eq :
      polydiscTailMajorant (polydiscExtremalScaled n a) (fun _ ↦ (((n : ℝ) * ρ : ℝ) : ℂ)) =
        polydiscTailMajorant (polydiscExtremalScaled n a) ((n : ℂ) • fun _ : Fin n ↦ (ρ : ℂ)) :=
    congrArg (polydiscTailMajorant (polydiscExtremalScaled n a)) (by ext j; simp)
  exact add_le_add le_rfl (htail_le.trans_eq htail_eq)

private lemma polydiscTailMajorant_polydiscExtremal_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {z : Fin n → ℂ} {ρ : ℝ} (hz : ∀ j, ‖z j‖ ≤ ρ)
    (hnr : (n : ℝ) * ρ < 1) :
    polydiscTailMajorant (polydiscExtremal n a) z ≤
      polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ ((ρ : ℝ) : ℂ)) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha_abs.le
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale (w : Fin n → ℂ) :
      polydiscTailMajorant (polydiscExtremal n a) w =
        polydiscTailMajorant (polydiscExtremalScaled n a) ((n : ℂ) • w) := by
    rw [polydiscTailMajorant_def, polydiscTailMajorant_def]
    refine tsum_congr fun k ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    rw [polydiscExtremal_eq_scaled_comp_smul hn, Complex.holomorphicTaylorCoeff_comp_smul _ hn_ne,
      norm_mul, norm_pow, Complex.norm_natCast, mul_comm ((n : ℝ) ^ _), mul_assoc]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hscale z, hscale (fun _ ↦ (ρ : ℂ))]
  refine (polydiscTailMajorant_le_radial hf.differentiableOn (z := (n : ℂ) • z)
    (ρ := (n : ℝ) * ρ) (fun j ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hz j) (Nat.cast_nonneg n)) hnr).trans_eq ?_
  exact congrArg (polydiscTailMajorant (polydiscExtremalScaled n a)) (by ext j; simp)

private lemma polydiscAreaSum_polydiscExtremal_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {r : Fin n → ℝ} {ρ : ℝ}
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ ρ) (hnr : (n : ℝ) * ρ < 1) :
    polydiscAreaSum (polydiscExtremal n a) r ≤
      polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ ρ) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hf := isBoundedByOneOnPolydisc_polydiscExtremalScaled hn ha_abs.le
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale (s : Fin n → ℝ) :
      polydiscAreaSum (polydiscExtremal n a) s =
        polydiscAreaSum (polydiscExtremalScaled n a) (fun j ↦ (n : ℝ) * s j) := by
    rw [polydiscAreaSum_def, polydiscAreaSum_def]
    refine tsum_congr fun k ↦ congrArg (((k + 1 : ℕ) : ℝ) * ·)
      (Finset.sum_congr rfl fun α hα ↦ ?_)
    rw [polydiscExtremal_eq_scaled_comp_smul hn, Complex.holomorphicTaylorCoeff_comp_smul _ hn_ne,
      norm_mul, norm_pow, Complex.norm_natCast, mem_antidiagonalTuple.mp hα, mul_pow, ← pow_mul,
      mul_comm (k + 1) 2, mul_comm ((n : ℝ) ^ _), mul_assoc]
    congr 1
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
      mem_antidiagonalTuple.mp hα]
  rw [hscale r, hscale (fun _ ↦ ρ)]
  exact polydiscAreaSum_le_radial hf.differentiableOn (fun j ↦ ⟨mul_nonneg (Nat.cast_nonneg n)
    (hr j).1, mul_le_mul_of_nonneg_left (hr j).2 (Nat.cast_nonneg n)⟩) hnr

private lemma norm_bohrExtremal_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : ℂ}
    (hw : ‖w‖ < 1) :
    ‖Complex.bohrExtremal a w‖ ≤ (a + ‖w‖) / (1 + a * ‖w‖) := by
  have hden : ‖(1 : ℂ) - (a : ℂ) * w‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h ↦ ?_))
    have hle : ‖(a : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ha0]
      nlinarith [norm_nonneg w]
    rw [← h, norm_one] at hle
    exact lt_irrefl 1 hle
  rw [Complex.bohrExtremal_apply, norm_div]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero hden) (by positivity)]
  have hre : 0 ≤ ‖w‖ + w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have hdiff : (a + ‖w‖) ^ 2 * ‖(1 : ℂ) - (a : ℂ) * w‖ ^ 2 -
      ‖(a : ℂ) - w‖ ^ 2 * (1 + a * ‖w‖) ^ 2 =
      2 * a * (‖w‖ + w.re) * (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
    have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 : ‖(a : ℂ) - w‖ ^ 2 = (a - w.re) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖(1 : ℂ) - (a : ℂ) * w‖ ^ 2 = (1 - a * w.re) ^ 2 + (a * w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    linear_combination (a + ‖w‖) ^ 2 * h2 - (1 + a * ‖w‖) ^ 2 * h1 +
      ((1 + a * ‖w‖) ^ 2 - a ^ 2 * (a + ‖w‖) ^ 2) * hw2
  have hnonneg : 0 ≤ 2 * a * (‖w‖ + w.re) * (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hre) h1) h2
  linarith

/-- Standard-Lean-axioms refutation of equality attainment for `polydiscExtremal n a` in Theorem 2.1
for every `(z, r)` satisfying `‖z j‖ ≤ 1 / (3n)` and `0 ≤ r j ≤ 1 / (3n)`
(`n ≥ 2`, `a ∈ [0, 1)`). -/
theorem polydiscExtremal_functionalA_lt_one_all {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    functionalA (polydiscExtremal n a) z r < 1 := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (n : ℝ) * (1 / (3 * (n : ℝ))) < 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [show (n : ℝ) * (1 / (3 * (n : ℝ))) = 1 / 3 by field_simp]; norm_num
  have hmaj := polydiscBohrMajorant_polydiscExtremal_le hn1 ha0 ha1 hz hnr
  have hc : (fun _ : Fin n ↦ ((1 / (3 * (n : ℝ)) : ℝ) : ℂ)) =
      fun _ : Fin n ↦ (1 / (3 * (n : ℝ)) : ℂ) := by ext; push_cast; rfl
  rw [hc] at hmaj
  have harea := polydiscAreaSum_polydiscExtremal_le hn1 ha0 ha1 hr hnr
  have harea_nn : 0 ≤ polydiscAreaSum (polydiscExtremal n a) r := polydiscAreaSum_nonneg _ _
  have harea_sq : (polydiscAreaSum (polydiscExtremal n a) r) ^ 2 ≤
      (polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ 1 / (3 * (n : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ harea_nn harea 2
  have hpt := polydiscExtremal_functionalA_lt_one hn ha0 ha1
  rw [functionalA_def] at hpt ⊢
  linarith [mul_le_mul_of_nonneg_left harea_sq lam₁_pos.le]

/-- Standard-Lean-axioms refutation of equality attainment for `polydiscExtremal n a` in Theorem 2.2
for every `(z, r)` satisfying `‖z j‖ ≤ 1 / (3n)` and `0 ≤ r j ≤ 1 / (3n)`
(`n ≥ 2`, `a ∈ [0, 1)`). -/
theorem polydiscExtremal_functionalB_lt_one_all {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    functionalB (polydiscExtremal n a) z r < 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnr : (n : ℝ) * (1 / (3 * (n : ℝ))) < 1 := by
    rw [show (n : ℝ) * (1 / (3 * (n : ℝ))) = 1 / 3 by field_simp]; norm_num
  let w : ℂ := ∑ j : Fin n, z j
  have hw_le : ‖w‖ ≤ 1 / 3 := (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ hz j).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp))
  have hw_lt : ‖w‖ < 1 := hw_le.trans_lt (by norm_num)
  have hfz : ‖polydiscExtremal n a z‖ ≤ (1 + 3 * a) / (3 + a) := by
    rw [polydiscExtremal_apply, ← Complex.bohrExtremal_apply]
    refine (norm_bohrExtremal_le ha0 ha1 hw_lt).trans ?_
    have hden1 : 0 < 1 + a * ‖w‖ := by positivity
    have hden2 : 0 < 3 + a := by linarith
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw_le) (by nlinarith : 0 ≤ 1 - a ^ 2)]
  have hfz_sq : ‖polydiscExtremal n a z‖ ^ 2 ≤ ((1 + 3 * a) / (3 + a)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfz 2
  have hfz_pt : ‖polydiscExtremal n a (fun _ ↦ -(1 / (3 * (n : ℝ)) : ℂ))‖ =
      (1 + 3 * a) / (3 + a) := by
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (∑ _ : Fin n, -(1 / (3 * (n : ℝ)) : ℂ)) = -((1 / 3 : ℝ) : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    rw [polydiscExtremal_apply, hsum,
      show (a : ℂ) - -((1 / 3 : ℝ) : ℂ) = ((a + 1 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -((1 / 3 : ℝ) : ℂ) = ((1 + a / 3 : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by linarith)]
    field_simp; ring
  have htail_eq : polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ -(1 / (3 * (n : ℝ)) : ℂ)) =
      polydiscTailMajorant (polydiscExtremal n a) (fun _ ↦ (1 / (3 * (n : ℝ)) : ℂ)) := by
    rw [polydiscTailMajorant_def, polydiscTailMajorant_def]
    exact tsum_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [norm_neg]
  have htail := polydiscTailMajorant_polydiscExtremal_le hn1 ha0 ha1 hz hnr
  have hc : (fun _ : Fin n ↦ ((1 / (3 * (n : ℝ)) : ℝ) : ℂ)) =
      fun _ : Fin n ↦ (1 / (3 * (n : ℝ)) : ℂ) := by ext; push_cast; rfl
  rw [hc] at htail
  have harea := polydiscAreaSum_polydiscExtremal_le hn1 ha0 ha1 hr hnr
  have harea_nn : 0 ≤ polydiscAreaSum (polydiscExtremal n a) r := polydiscAreaSum_nonneg _ _
  have harea_sq : (polydiscAreaSum (polydiscExtremal n a) r) ^ 2 ≤
      (polydiscAreaSum (polydiscExtremal n a) (fun _ ↦ 1 / (3 * (n : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ harea_nn harea 2
  have hpt := polydiscExtremal_functionalB_lt_one hn ha0 ha1
  rw [functionalB_def, hfz_pt, htail_eq] at hpt
  rw [functionalB_def]
  linarith [mul_le_mul_of_nonneg_left harea_sq lam₂_pos.le]

end Papers.arxiv_2512_06419
