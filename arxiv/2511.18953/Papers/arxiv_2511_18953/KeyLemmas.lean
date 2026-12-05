module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach
   spaces", arXiv:2511.18953, https://arxiv.org/abs/2511.18953. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachHolomorphic.RankOneSchwarz
public import PaperLib.Analysis.Prestarlike.Basic
public import Mathlib.Analysis.Normed.Module.Dual

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.Bohr.SchwarzPick
import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries, Supporting Functionals, and Cited Key Lemmas (`arXiv:2511.18953`)

Formalizes the Section 1 preliminaries, polydisc homogeneous Taylor polynomial bounds, rank-one
pullback helpers, Kayumov–Khammatova–Ponnusamy Theorem A, and the five Section 2 key lemmas
(`lem1`–`lem4`) for Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr inequalities for
holomorphic mappings in higher-dimensional complex Banach spaces* (`arXiv:2511.18953`).

## Main declarations

- Supporting functionals and polydisc slice helpers:
  `Papers.arxiv_2511_18953.supportingSet`, `Papers.arxiv_2511_18953.supportingSet_def`,
  `Papers.arxiv_2511_18953.mem_supportingSet_iff`,
  `Papers.arxiv_2511_18953.nonempty_supportingSet`,
  `Papers.arxiv_2511_18953.coordSlice`, `Papers.arxiv_2511_18953.coordSlice_def`,
  `Papers.arxiv_2511_18953.coordSlice_apply`, `Papers.arxiv_2511_18953.coordSlice_zero`,
  `Papers.arxiv_2511_18953.differentiableOn_coordSlice`,
  `Papers.arxiv_2511_18953.mapsTo_coordSlice_closedBall`,
  `Papers.arxiv_2511_18953.taylorCoeffZero_coordSlice`,
  `Papers.arxiv_2511_18953.norm_taylorHomogPoly_coord_le`,
  `Papers.arxiv_2511_18953.norm_taylorHomogPoly_le_one_sub_norm_sq`,
  `Papers.arxiv_2511_18953.norm_taylorHomogPoly_le`,
  `Papers.arxiv_2511_18953.taylorHomogPoly_eq_zero_of_norm_zero_eq_one`,
  `Papers.arxiv_2511_18953.summable_norm_taylorHomogPoly`,
  `Papers.arxiv_2511_18953.summable_norm_taylorHomogPoly_sq`,
  `Papers.arxiv_2511_18953.tsum_norm_taylorHomogPoly_le`,
  `Papers.arxiv_2511_18953.tsum_norm_taylorHomogPoly_sq_le`,
  `Papers.arxiv_2511_18953.norm_sub_zero_le_tsum_taylorHomogPoly`,
  `Papers.arxiv_2511_18953.piCompDual`, `Papers.arxiv_2511_18953.piCompDual_def`,
  `Papers.arxiv_2511_18953.piCompDual_apply`,
  `Papers.arxiv_2511_18953.differentiableOn_piCompDual`,
  `Papers.arxiv_2511_18953.mapsTo_piCompDual_closedBall`,
  `Papers.arxiv_2511_18953.taylorHomogPoly_piCompDual`,
  `Papers.arxiv_2511_18953.rankOnePolydiscMap`,
  `Papers.arxiv_2511_18953.rankOnePolydiscMap_def`,
  `Papers.arxiv_2511_18953.rankOnePolydiscMap_apply`,
  `Papers.arxiv_2511_18953.differentiableOn_rankOnePolydiscMap`,
  `Papers.arxiv_2511_18953.mapsTo_closedBall_rankOnePolydiscMap`,
  `Papers.arxiv_2511_18953.taylorHomogPoly_rankOnePolydiscMap`.
- Section 1–2 cited results:
  `Papers.arxiv_2511_18953.bohrRogosinskiRadius`,
  `Papers.arxiv_2511_18953.bohrRogosinskiRadius_mem_Ioo`,
  `Papers.arxiv_2511_18953.bohrRogosinskiRadius_spec`,
  `Papers.arxiv_2511_18953.bohrRogosinskiRadius_unique`,
  `Papers.arxiv_2511_18953.theoremA_bohrRogosinski`,
  `Papers.arxiv_2511_18953.theoremA_bohrRogosinski_sharp`,
  `Papers.arxiv_2511_18953.lemma_2_1_daiPan_deriv_bound`,
  `Papers.arxiv_2511_18953.lemma_2_1_wiener_coeff_bound`,
  `Papers.arxiv_2511_18953.lemma_2_2_kayumovPonnusamy_weighted_sq`,
  `Papers.arxiv_2511_18953.lemma_2_3_pvw_refined_tail`,
  `Papers.arxiv_2511_18953.lemma_2_4_banach_schwarzPick`,
  `Papers.arxiv_2511_18953.lemma_2_4_banach_schwarzPick_sharp`,
  `Papers.arxiv_2511_18953.lemma_2_5_grahamKohr_higherOrder_schwarz`.

## Source correspondence

- `P14_Allu_Biswas_Mandal.tex` (`arXiv:2511.18953`):
  - Section 1 (`L104-L119`, polydisc `‖·‖_∞` and `T(x)`):
    `supportingSet`, `nonempty_supportingSet`, `coordSlice`, `piCompDual`, `rankOnePolydiscMap`.
  - Section 1, Theorem A (`L96-L100`, `\cite[Theorems 1 and 2, p. 3]{KKP2021}`):
    `bohrRogosinskiRadius`, `theoremA_bohrRogosinski`, `theoremA_bohrRogosinski_sharp`.
  - Section 2, Lemma 2.1 (`\label{lem1}`, `L135-L136`, `\cite{DP2008}`):
    `lemma_2_1_daiPan_deriv_bound`, `lemma_2_1_wiener_coeff_bound`.
  - Section 2, Lemma 2.2 (`\label{lem2}`, `L137-L139`, `\cite{KP2017}`):
    `lemma_2_2_kayumovPonnusamy_weighted_sq`.
  - Section 2, Lemma 2.3 (`\label{2lem2}`, `L140-L142`, `\cite{PVW2020}`):
    `lemma_2_3_pvw_refined_tail`.
  - Section 2, Lemma 2.4 (`\label{lem3}`, `L143-L146`, `\cite{CHPV2024}`):
    `lemma_2_4_banach_schwarzPick`, `lemma_2_4_banach_schwarzPick_sharp`.
  - Section 2, Lemma 2.5 (`\label{lem4}`, `L147-L149`, `\cite[Lemma 6.1.28, P. 200]{GK2003}`):
    `lemma_2_5_grahamKohr_higherOrder_schwarz`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2511_18953

section SupportingAndSlices

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Supporting functional set `T(x) = {l ∈ L(X, ℂ) | ‖l‖ = 1 ∧ l x = (‖x‖ : ℂ)}`. -/
def supportingSet (x : X) : Set (StrongDual ℂ X) :=
  {l : StrongDual ℂ X | ‖l‖ = 1 ∧ l x = (‖x‖ : ℂ)}

/-- Definitional expansion of `supportingSet`. -/
theorem supportingSet_def (x : X) :
    supportingSet x = {l : StrongDual ℂ X | ‖l‖ = 1 ∧ l x = (‖x‖ : ℂ)} := by
  unfold supportingSet; rfl

/-- Membership characterization for `supportingSet`. -/
@[simp, grind =]
theorem mem_supportingSet_iff {x : X} {l : StrongDual ℂ X} :
    l ∈ supportingSet x ↔ ‖l‖ = 1 ∧ l x = (‖x‖ : ℂ) := by
  unfold supportingSet; exact Iff.rfl

/-- By the Hahn–Banach theorem, `supportingSet x` is nonempty for every `x ≠ 0`. -/
theorem nonempty_supportingSet {x : X} (hx : x ≠ 0) : (supportingSet x).Nonempty :=
  exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)

private lemma taylorCoeffZero_eq_taylorCoeffAtZero (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero f n = Complex.taylorCoeffAtZero f n := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm]

/-- Scalar slice `t ↦ F (t • z₀) i` of a polydisc-valued mapping `F : X → Fin m → ℂ`. -/
def coordSlice {m : ℕ} (F : X → Fin m → ℂ) (z₀ : X) (i : Fin m) (t : ℂ) : ℂ :=
  F (t • z₀) i

/-- Definitional expansion of `coordSlice`. -/
theorem coordSlice_def {m : ℕ} (F : X → Fin m → ℂ) (z₀ : X) (i : Fin m) :
    coordSlice F z₀ i = fun t : ℂ ↦ F (t • z₀) i := by
  unfold coordSlice; rfl

/-- Evaluation formula for `coordSlice`. -/
@[simp, grind =]
theorem coordSlice_apply {m : ℕ} (F : X → Fin m → ℂ) (z₀ : X) (i : Fin m) (t : ℂ) :
    coordSlice F z₀ i t = F (t • z₀) i := by
  unfold coordSlice; rfl

/-- At `t = 0`, `coordSlice F z₀ i 0 = F 0 i`. -/
theorem coordSlice_zero {m : ℕ} (F : X → Fin m → ℂ) (z₀ : X) (i : Fin m) :
    coordSlice F z₀ i 0 = F 0 i := by
  simp [coordSlice_apply]

/-- Holomorphy of `coordSlice F z₀ i` on `Metric.ball (0 : ℂ) 1` when `‖z₀‖ ≤ 1`. -/
theorem differentiableOn_coordSlice {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1)) {z₀ : X} (hz₀ : ‖z₀‖ ≤ 1) (i : Fin m) :
    DifferentiableOn ℂ (coordSlice F z₀ i) (Metric.ball (0 : ℂ) 1) := by
  have hpi := differentiableOn_pi.mp hF i
  refine hpi.comp (differentiable_id.smul_const z₀).differentiableOn fun t ht ↦ ?_
  rw [mem_ball_zero_iff] at ht ⊢
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg t) hz₀).trans_lt ht

/-- Mapping property of `coordSlice F z₀ i` into `Metric.closedBall (0 : ℂ) 1` when
`F` maps `Metric.ball (0 : X) 1` into `Metric.closedBall (0 : Fin m → ℂ) 1` and `‖z₀‖ ≤ 1`. -/
theorem mapsTo_coordSlice_closedBall {m : ℕ} {F : X → Fin m → ℂ}
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z₀ : X} (hz₀ : ‖z₀‖ ≤ 1) (i : Fin m) :
    Set.MapsTo (coordSlice F z₀ i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  intro t ht
  have htX : t • z₀ ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg t) hz₀).trans_lt ht
  rw [mem_closedBall_zero_iff, coordSlice_apply]
  exact ((pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp (hmaps htX))) i

private lemma isBoundedByOneOnDisc_coordSlice {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z₀ : X} (hz₀ : ‖z₀‖ ≤ 1) (i : Fin m) :
    Complex.IsBoundedByOneOnDisc (coordSlice F z₀ i) :=
  ⟨differentiableOn_coordSlice hF hz₀ i, mapsTo_coordSlice_closedBall hmaps hz₀ i⟩

/-- Maclaurin coefficients of `coordSlice F z₀ i` equal coordinates of `taylorHomogPoly`. -/
theorem taylorCoeffZero_coordSlice {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1)) (z₀ : X) (i : Fin m) (n : ℕ) :
    Complex.taylorCoeffZero (coordSlice F z₀ i) n =
      Complex.taylorHomogPoly F n z₀ i := by
  rw [Complex.taylorHomogPoly_apply_pi (Metric.ball_mem_nhds 0 one_pos) hF n z₀ i,
    Complex.taylorHomogPoly_eq_iteratedDeriv_slice (Metric.ball_mem_nhds 0 one_pos)
      (differentiableOn_pi.mp hF i) n z₀,
    Complex.taylorCoeffZero_def, smul_eq_mul, div_eq_inv_mul, coordSlice_def]

/-- On `Metric.ball (0 : X) 1` with `‖z₀‖ ≤ 1`, every coordinate of `taylorHomogPoly F n z₀`
(`n ≥ 1`) has modulus at most `1 - ‖F 0 i‖ ^ 2`. -/
theorem norm_taylorHomogPoly_coord_le {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z₀ : X} (hz₀ : ‖z₀‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) (i : Fin m) :
    ‖Complex.taylorHomogPoly F n z₀ i‖ ≤ 1 - ‖F 0 i‖ ^ 2 := by
  rw [← taylorCoeffZero_coordSlice hF z₀ i n, taylorCoeffZero_eq_taylorCoeffAtZero]
  simpa [coordSlice_zero] using
    (isBoundedByOneOnDisc_coordSlice hF hmaps hz₀ i).norm_taylorCoeffAtZero_le hn

/-- Under uniform initial modulus `∀ i, ‖F 0 i‖ = ‖F 0‖`,
`‖taylorHomogPoly F n z₀‖ ≤ 1 - ‖F 0‖ ^ 2` for all `‖z₀‖ ≤ 1` and `n ≥ 1`. -/
theorem norm_taylorHomogPoly_le_one_sub_norm_sq {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) {z₀ : X} (hz₀ : ‖z₀‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorHomogPoly F n z₀‖ ≤ 1 - ‖F 0‖ ^ 2 := by
  have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hnn : 0 ≤ 1 - ‖F 0‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h0_le)
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  simpa [ha i] using norm_taylorHomogPoly_coord_le hF hmaps hz₀ hn i

/-- Radial Wiener estimate: under `∀ i, ‖F 0 i‖ = ‖F 0‖`, `‖taylorHomogPoly F n z‖ ≤
(1 - ‖F 0‖ ^ 2) * ‖z‖ ^ n` for all `z : X` and `n ≥ 1`. -/
theorem norm_taylorHomogPoly_le {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) (z : X) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorHomogPoly F n z‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ n := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [(Complex.taylorHomogPoly F n).map_zero (by omega), norm_zero, norm_zero,
      zero_pow (by omega), mul_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let z₀ : X := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hz_eq : ((‖z‖ : ℝ) : ℂ) • z₀ = z := by
      simp [z₀, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    calc ‖Complex.taylorHomogPoly F n z‖
        = ‖Complex.taylorHomogPoly F n (((‖z‖ : ℝ) : ℂ) • z₀)‖ := by rw [hz_eq]
      _ = ‖z‖ ^ n * ‖Complex.taylorHomogPoly F n z₀‖ := by
          rw [Complex.taylorHomogPoly_smul, norm_smul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hz_pos.le]
      _ ≤ ‖z‖ ^ n * (1 - ‖F 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (norm_taylorHomogPoly_le_one_sub_norm_sq hF hmaps ha hz₀_norm.le hn)
            (pow_nonneg hz_pos.le n)
      _ = (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ n := mul_comm _ _

/-- If `‖F 0‖ = 1` and `∀ i, ‖F 0 i‖ = ‖F 0‖`, then `taylorHomogPoly F n z = 0` for
every `n ≥ 1` and every `z : X`. -/
theorem taylorHomogPoly_eq_zero_of_norm_zero_eq_one {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) (h1 : ‖F 0‖ = 1) (z : X) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorHomogPoly F n z = 0 := by
  have hle := norm_taylorHomogPoly_le hF hmaps ha z hn
  rw [h1, one_pow, sub_self, zero_mul] at hle
  exact norm_le_zero_iff.mp hle

/-- Summability of `∑' n, ‖taylorHomogPoly F (n + 1) z‖` on `Metric.ball (0 : X) 1`. -/
theorem summable_norm_taylorHomogPoly {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable fun n : ℕ ↦ ‖Complex.taylorHomogPoly F (n + 1) z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hzero : (fun n : ℕ ↦ ‖Complex.taylorHomogPoly F (n + 1) 0‖) = fun _ ↦ 0 :=
      funext fun n ↦ by
        rw [(Complex.taylorHomogPoly F (n + 1)).map_zero (Nat.succ_pos n), norm_zero]
    rw [hzero]
    exact summable_zero
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let z₀ : X := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hz_eq : ((‖z‖ : ℝ) : ℂ) • z₀ = z := by
      simp [z₀, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    have hbound : ∀ n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ≤ ‖z‖ ^ (n + 1) := by
      intro n
      have hcoord : ∀ i : Fin m, ‖Complex.taylorHomogPoly F (n + 1) z₀ i‖ ≤ 1 := by
        intro i
        have hi := norm_taylorHomogPoly_coord_le hF hmaps hz₀_norm.le (Nat.succ_pos n) i
        linarith [sq_nonneg ‖F 0 i‖]
      have hnorm_z₀ : ‖Complex.taylorHomogPoly F (n + 1) z₀‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr hcoord
      calc ‖Complex.taylorHomogPoly F (n + 1) z‖
          = ‖Complex.taylorHomogPoly F (n + 1) (((‖z‖ : ℝ) : ℂ) • z₀)‖ := by rw [hz_eq]
        _ = ‖z‖ ^ (n + 1) * ‖Complex.taylorHomogPoly F (n + 1) z₀‖ := by
            rw [Complex.taylorHomogPoly_smul, norm_smul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hz_pos.le]
        _ ≤ ‖z‖ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hnorm_z₀ (pow_nonneg hz_pos.le _)
        _ = ‖z‖ ^ (n + 1) := mul_one _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound ?_
    exact ((summable_geometric_of_lt_one hz_pos.le hz_lt).mul_left ‖z‖).congr
      fun n ↦ by rw [pow_succ']

/-- Summability of `∑' n, ‖taylorHomogPoly F (n + 1) z‖ ^ 2` on `Metric.ball (0 : X) 1`. -/
theorem summable_norm_taylorHomogPoly_sq {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable fun n : ℕ ↦ ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  have hs := summable_norm_taylorHomogPoly hF hmaps hz
  have hle : ∀ n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤
      (∑' k : ℕ, ‖Complex.taylorHomogPoly F (k + 1) z‖) *
        ‖Complex.taylorHomogPoly F (n + 1) z‖ := fun n ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (hs.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hs.mul_left _)

/-- Geometric upper bound on `∑' n, ‖taylorHomogPoly F (n + 1) z‖` under
`∀ i, ‖F 0 i‖ = ‖F 0‖`. -/
theorem tsum_norm_taylorHomogPoly_le {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ≤
      (1 - ‖F 0‖ ^ 2) * ‖z‖ / (1 - ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hc_nn : 0 ≤ 1 - ‖F 0‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h0_le)
  have hsum : Summable fun n : ℕ ↦ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ (n + 1) := by
    exact ((summable_geometric_of_lt_one hz_nn hz_lt).mul_left ((1 - ‖F 0‖ ^ 2) * ‖z‖)).congr
      fun n ↦ by rw [pow_succ']; ring
  have hle := (summable_norm_taylorHomogPoly hF hmaps hz).tsum_le_tsum
    (fun n ↦ norm_taylorHomogPoly_le hF hmaps ha z (Nat.succ_pos n)) hsum
  refine hle.trans_eq ?_
  rw [show (fun n : ℕ ↦ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ (n + 1)) =
      fun n ↦ ((1 - ‖F 0‖ ^ 2) * ‖z‖) * ‖z‖ ^ n from funext fun n ↦ by
    rw [pow_succ']; ring,
    tsum_mul_left, tsum_geometric_of_lt_one hz_nn hz_lt, div_eq_mul_inv]

/-- Geometric upper bound on `∑' n, ‖taylorHomogPoly F (n + 1) z‖ ^ 2` under
`∀ i, ‖F 0 i‖ = ‖F 0‖`. -/
theorem tsum_norm_taylorHomogPoly_sq_le {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤
      (1 - ‖F 0‖ ^ 2) ^ 2 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2_lt : ‖z‖ ^ 2 < 1 := pow_lt_one₀ hz_nn hz_lt two_ne_zero
  have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hc_nn : 0 ≤ 1 - ‖F 0‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h0_le)
  have hsum : Summable fun n : ℕ ↦ (1 - ‖F 0‖ ^ 2) ^ 2 * (‖z‖ ^ 2) ^ (n + 1) := by
    exact ((summable_geometric_of_lt_one (sq_nonneg _) hz2_lt).mul_left
      ((1 - ‖F 0‖ ^ 2) ^ 2 * ‖z‖ ^ 2)).congr fun n ↦ by rw [pow_succ']; ring
  have hterm : ∀ n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤
      (1 - ‖F 0‖ ^ 2) ^ 2 * (‖z‖ ^ 2) ^ (n + 1) := fun n ↦ by
    have h1 := norm_taylorHomogPoly_le hF hmaps ha z (Nat.succ_pos n)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul] at h2
  have hle := (summable_norm_taylorHomogPoly_sq hF hmaps hz).tsum_le_tsum hterm hsum
  refine hle.trans_eq ?_
  rw [show (fun n : ℕ ↦ (1 - ‖F 0‖ ^ 2) ^ 2 * (‖z‖ ^ 2) ^ (n + 1)) =
      fun n ↦ ((1 - ‖F 0‖ ^ 2) ^ 2 * ‖z‖ ^ 2) * (‖z‖ ^ 2) ^ n from funext fun n ↦ by
    rw [pow_succ']; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hz2_lt, div_eq_mul_inv]

/-- Bound `‖F z - F 0‖ ≤ ∑' n, ‖taylorHomogPoly F (n + 1) z‖` on `Metric.ball (0 : X) 1`. -/
theorem norm_sub_zero_le_tsum_taylorHomogPoly {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ‖F z - F 0‖ ≤ ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ := by
  have hsum := Complex.hasSum_taylorHomogPoly_ball one_pos hF hz
  have htail : HasSum (fun n : ℕ ↦ Complex.taylorHomogPoly F (n + 1) z) (F z - F 0) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n ↦ Complex.taylorHomogPoly F n z) 1).mpr hsum
    simpa [Finset.sum_range_one, Complex.taylorHomogPoly_zero_degree] using h1
  rw [← htail.tsum_eq]
  exact norm_tsum_le_tsum_norm (summable_norm_taylorHomogPoly hF hmaps hz)

/-- Pullback of a coordinatewise disc map `g : Fin m → ℂ → ℂ` along a continuous linear
functional `l : StrongDual ℂ X`, sending `z ↦ fun i ↦ g i (l z)`. -/
def piCompDual {m : ℕ} (g : Fin m → ℂ → ℂ) (l : StrongDual ℂ X) (z : X) (i : Fin m) : ℂ :=
  g i (l z)

/-- Definitional expansion of `piCompDual`. -/
theorem piCompDual_def {m : ℕ} (g : Fin m → ℂ → ℂ) (l : StrongDual ℂ X) :
    piCompDual g l = fun z i ↦ g i (l z) := by
  unfold piCompDual; rfl

/-- Evaluation formula for `piCompDual`. -/
@[simp, grind =]
theorem piCompDual_apply {m : ℕ} (g : Fin m → ℂ → ℂ) (l : StrongDual ℂ X)
    (z : X) (i : Fin m) :
    piCompDual g l z i = g i (l z) := by
  unfold piCompDual; rfl

/-- Holomorphy of `piCompDual g l` on `Metric.ball (0 : X) 1` when `‖l‖ ≤ 1`. -/
theorem differentiableOn_piCompDual {m : ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ i : Fin m, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1))
    {l : StrongDual ℂ X} (hl : ‖l‖ ≤ 1) :
    DifferentiableOn ℂ (piCompDual g l) (Metric.ball (0 : X) 1) := by
  rw [differentiableOn_pi]
  intro i
  refine (hg i).comp l.differentiable.differentiableOn fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz ⊢
  calc ‖l z‖ ≤ ‖l‖ * ‖z‖ := l.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz

/-- Mapping property of `piCompDual g l` into `Metric.closedBall (0 : Fin m → ℂ) 1` when
`‖l‖ ≤ 1` and each `g i` maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`. -/
theorem mapsTo_piCompDual_closedBall {m : ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ i : Fin m, Set.MapsTo (g i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {l : StrongDual ℂ X} (hl : ‖l‖ ≤ 1) :
    Set.MapsTo (piCompDual g l) (Metric.ball (0 : X) 1)
      (Metric.closedBall (0 : Fin m → ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hlz : l z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    calc ‖l z‖ ≤ ‖l‖ * ‖z‖ := l.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact mem_closedBall_zero_iff.mp (hg i hlz)

/-- Homogeneous Taylor polynomials of `piCompDual g l`. -/
theorem taylorHomogPoly_piCompDual {m : ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ i : Fin m, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1))
    {l : StrongDual ℂ X} (hl : ‖l‖ ≤ 1) (k : ℕ) (z : X) (i : Fin m) :
    Complex.taylorHomogPoly (piCompDual g l) k z i =
      Complex.taylorCoeffZero (g i) k * (l z) ^ k := by
  rw [Complex.taylorHomogPoly_apply_pi (Metric.ball_mem_nhds 0 one_pos)
    (differentiableOn_piCompDual hg hl) k z i]
  have hcomp : (fun w : X ↦ piCompDual g l w i) = (g i) ∘ l := rfl
  rw [hcomp, Complex.taylorHomogPoly_comp_clm (Metric.ball_mem_nhds 0 one_pos) (hg i) l k z]
  conv_lhs => rw [← mul_one (l z), ← smul_eq_mul, Complex.taylorHomogPoly_smul]
  rw [smul_eq_mul,
    Complex.taylorHomogPoly_eq_iteratedDeriv_slice (Metric.ball_mem_nhds 0 one_pos) (hg i) k 1]
  have hid : (fun t : ℂ ↦ g i (t • (1 : ℂ))) = g i := funext fun t ↦ by rw [smul_eq_mul, mul_one]
  rw [hid, smul_eq_mul, Complex.taylorCoeffZero_def, div_eq_inv_mul, mul_comm]

/-- Rank-one polydisc pullback `z ↦ g (l z) • u` (`g : ℂ → ℂ`, `l : StrongDual ℂ X`,
`u : Fin m → ℂ`). -/
def rankOnePolydiscMap {m : ℕ} (g : ℂ → ℂ) (l : StrongDual ℂ X) (u : Fin m → ℂ) :
    X → Fin m → ℂ :=
  piCompDual (fun i t ↦ g t * u i) l

/-- Definitional expansion of `rankOnePolydiscMap`. -/
theorem rankOnePolydiscMap_def {m : ℕ} (g : ℂ → ℂ) (l : StrongDual ℂ X) (u : Fin m → ℂ) :
    rankOnePolydiscMap g l u = fun z i ↦ g (l z) * u i := by
  unfold rankOnePolydiscMap piCompDual; rfl

/-- Evaluation formula for `rankOnePolydiscMap`. -/
@[simp, grind =]
theorem rankOnePolydiscMap_apply {m : ℕ} (g : ℂ → ℂ) (l : StrongDual ℂ X) (u : Fin m → ℂ)
    (z : X) (i : Fin m) :
    rankOnePolydiscMap g l u z i = g (l z) * u i := by
  unfold rankOnePolydiscMap piCompDual; rfl

/-- Holomorphy of `rankOnePolydiscMap g l u` on `Metric.ball (0 : X) 1`. -/
theorem differentiableOn_rankOnePolydiscMap {m : ℕ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {l : StrongDual ℂ X} (hl : ‖l‖ ≤ 1) (u : Fin m → ℂ) :
    DifferentiableOn ℂ (rankOnePolydiscMap g l u) (Metric.ball (0 : X) 1) :=
  differentiableOn_piCompDual (fun i ↦ hg.mul_const (u i)) hl

/-- Mapping property of `rankOnePolydiscMap g l u` into `Metric.closedBall (0 : Fin m → ℂ) 1`. -/
theorem mapsTo_closedBall_rankOnePolydiscMap {m : ℕ} {g : ℂ → ℂ}
    (hg : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {l : StrongDual ℂ X} (hl : ‖l‖ ≤ 1) {u : Fin m → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Set.MapsTo (rankOnePolydiscMap g l u) (Metric.ball (0 : X) 1)
      (Metric.closedBall (0 : Fin m → ℂ) 1) := by
  refine mapsTo_piCompDual_closedBall (fun i t ht ↦ ?_) hl
  rw [mem_closedBall_zero_iff, norm_mul]
  calc ‖g t‖ * ‖u i‖ ≤ 1 * ‖u i‖ :=
        mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hg ht)) (norm_nonneg _)
    _ = ‖u i‖ := one_mul _
    _ ≤ 1 := hu i

/-- Homogeneous Taylor polynomials of `rankOnePolydiscMap g l u`. -/
theorem taylorHomogPoly_rankOnePolydiscMap {m : ℕ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {l : StrongDual ℂ X} (hl : ‖l‖ ≤ 1) (u : Fin m → ℂ) (n : ℕ) (z : X) (i : Fin m) :
    Complex.taylorHomogPoly (rankOnePolydiscMap g l u) n z i =
      Complex.taylorCoeffZero g n * (l z) ^ n * u i := by
  rw [show rankOnePolydiscMap g l u = piCompDual (fun j t ↦ g t * u j) l from rfl,
    taylorHomogPoly_piCompDual (fun j ↦ hg.mul_const (u j)) hl n z i]
  have hcoeff : Complex.taylorCoeffZero (fun t : ℂ ↦ g t * u i) n =
      Complex.taylorCoeffZero g n * u i := by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    have hlin : (fun t : ℂ ↦ g t * u i) = fun t ↦ u i * g t := funext fun t ↦ mul_comm _ _
    rw [hlin, iteratedDeriv_const_mul_field]
    ring
  rw [hcoeff]
  ring

end SupportingAndSlices

section SectionOneAndTwo

/-- Defining polynomial-like function `(2 / p) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k)`
for Theorem A (`KKP2021`). -/
private noncomputable def kkpFn (k M p : ℕ) (r : ℝ) : ℝ :=
  (2 / (p : ℝ)) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k)

private lemma continuous_kkpFn (k M p : ℕ) : Continuous (kkpFn k M p) := by
  unfold kkpFn; fun_prop

private lemma kkpFn_zero {k M : ℕ} (p : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) : kkpFn k M p 0 = -1 := by
  simp [kkpFn, zero_pow (by omega : M ≠ 0), zero_pow (by omega : k ≠ 0)]

private lemma kkpFn_one (k M p : ℕ) : kkpFn k M p 1 = 4 / (p : ℝ) := by
  simp [kkpFn]; ring

private lemma kkpFn_strictMono {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p) :
    StrictMonoOn (kkpFn k M p) (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : (2 / (p : ℝ)) * r₁ ^ M * (1 + r₁ ^ k) < (2 / (p : ℝ)) * r₂ ^ M * (1 + r₂ ^ k) := by
    have hr₁0 : 0 ≤ r₁ := hr₁.1
    have hr₂0 : 0 ≤ r₂ := hr₂.1
    have hp_pos : (0 : ℝ) < (2 / (p : ℝ)) := by positivity
    have hM_lt : r₁ ^ M < r₂ ^ M := pow_lt_pow_left₀ hlt hr₁0 (by omega)
    have hk_le : 1 + r₁ ^ k ≤ 1 + r₂ ^ k :=
      add_le_add_right (pow_le_pow_left₀ hr₁0 hlt.le k) 1
    calc (2 / (p : ℝ)) * r₁ ^ M * (1 + r₁ ^ k)
        < (2 / (p : ℝ)) * r₂ ^ M * (1 + r₁ ^ k) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hM_lt hp_pos) (by positivity)
      _ ≤ (2 / (p : ℝ)) * r₂ ^ M * (1 + r₂ ^ k) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
  have h2 : (1 - r₂) * (1 - r₂ ^ k) < (1 - r₁) * (1 - r₁ ^ k) := by
    have hk_lt : r₁ ^ k < r₂ ^ k := pow_lt_pow_left₀ hlt hr₁.1 (by omega)
    have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr (hlt.trans_le hr₂.2)
    have h1r₂ : 0 ≤ 1 - r₂ := sub_nonneg.mpr hr₂.2
    have h1rk₂ : 0 ≤ 1 - r₂ ^ k := sub_nonneg.mpr (pow_le_one₀ hr₂.1 hr₂.2)
    nlinarith
  dsimp only [kkpFn]
  linarith

private lemma exists_bohrRogosinskiRadius {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, kkpFn k M p r = 0 := by
  refine intermediate_value_Ioo (a := (0 : ℝ)) (b := 1) zero_le_one
    (continuous_kkpFn k M p).continuousOn ?_
  rw [kkpFn_zero p hk hM, kkpFn_one k M p]
  exact ⟨by norm_num, div_pos (by norm_num) (Nat.cast_pos.mpr hp)⟩

/-- The Bohr–Rogosinski radius `r_{k,p,M} ∈ (0, 1)` from Theorem A (`KKP2021`), defined as the
unique root in `(0, 1)` of `(2 / p) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k) = 0`. -/
noncomputable def bohrRogosinskiRadius (k M p : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ 1 ≤ M ∧ 1 ≤ p then
    Classical.choose (exists_bohrRogosinskiRadius h.1 h.2.1 h.2.2)
  else 0

/-- Membership `bohrRogosinskiRadius k M p ∈ Set.Ioo 0 1` when `1 ≤ k`, `1 ≤ M`, `1 ≤ p`. -/
theorem bohrRogosinskiRadius_mem_Ioo {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p) :
    bohrRogosinskiRadius k M p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bohrRogosinskiRadius]
  split_ifs with h
  · exact (Classical.choose_spec (exists_bohrRogosinskiRadius h.1 h.2.1 h.2.2)).1
  · exact absurd ⟨hk, hM, hp⟩ h

/-- Root equation satisfied by `bohrRogosinskiRadius k M p`. -/
theorem bohrRogosinskiRadius_spec {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p) :
    (2 / (p : ℝ)) * (bohrRogosinskiRadius k M p) ^ M * (1 + (bohrRogosinskiRadius k M p) ^ k) -
      (1 - bohrRogosinskiRadius k M p) * (1 - (bohrRogosinskiRadius k M p) ^ k) = 0 := by
  rw [bohrRogosinskiRadius]
  split_ifs with h
  · exact (Classical.choose_spec (exists_bohrRogosinskiRadius h.1 h.2.1 h.2.2)).2
  · exact absurd ⟨hk, hM, hp⟩ h

/-- Uniqueness of the root `bohrRogosinskiRadius k M p` in `[0, 1]`. -/
theorem bohrRogosinskiRadius_unique {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (heq : (2 / (p : ℝ)) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k) = 0) :
    r = bohrRogosinskiRadius k M p := by
  have hr0 := bohrRogosinskiRadius_mem_Ioo hk hM hp
  have hs := bohrRogosinskiRadius_spec hk hM hp
  exact (kkpFn_strictMono hk hM hp).injOn hr (Ioo_subset_Icc_self hr0)
    (by simpa [kkpFn] using heq.trans hs.symm)

private lemma kkpFn_nonpos_of_le {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ bohrRogosinskiRadius k M p) :
    (2 / (p : ℝ)) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k) ≤ 0 := by
  have hr0_mem := bohrRogosinskiRadius_mem_Ioo hk hM hp
  have hs := bohrRogosinskiRadius_spec hk hM hp
  have hmono := (kkpFn_strictMono hk hM hp).monotoneOn
  have hle := hmono ⟨hr0, hr.trans hr0_mem.2.le⟩ ⟨hr0_mem.1.le, hr0_mem.2.le⟩ hr
  simpa [kkpFn, hs] using hle

private lemma kkpFn_pos_of_gt {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : 1 ≤ p)
    {r : ℝ} (hr : bohrRogosinskiRadius k M p < r) (hr1 : r ≤ 1) :
    0 < (2 / (p : ℝ)) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k) := by
  have hr0_mem := bohrRogosinskiRadius_mem_Ioo hk hM hp
  have hs := bohrRogosinskiRadius_spec hk hM hp
  have hlt := kkpFn_strictMono hk hM hp ⟨hr0_mem.1.le, hr0_mem.2.le⟩
    ⟨hr0_mem.1.le.trans hr.le, hr1⟩ hr
  simpa [kkpFn, hs] using hlt

/-- **Lemma 2.1 (Dai–Pan Schwarz–Pick derivative bound)** (`\label{lem1}`, part 1):
for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f w‖ ≤ 1`, `n ≥ 1`, and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv n f z‖ / n! ≤ (1 - ‖f z‖^2) / ((1 - ‖z‖)^(n - 1) * (1 - ‖z‖^2))`. -/
theorem lemma_2_1_daiPan_deriv_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) :=
  Complex.norm_iteratedDeriv_div_factorial_le hf (fun w hw ↦ mem_closedBall_zero_iff.mpr (hbd w hw))
    hz hn

/-- **Lemma 2.1 (Wiener's coefficient bound)** (`\label{lem1}`, part 2):
for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f w‖ ≤ 1` and `n ≥ 1`,
`‖taylorCoeffZero f n‖ ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem lemma_2_1_wiener_coeff_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  rw [taylorCoeffZero_eq_taylorCoeffAtZero]
  exact Complex.IsBoundedByOneOnDisc.norm_taylorCoeffAtZero_le
    ⟨hf, fun w hw ↦ mem_closedBall_zero_iff.mpr (hbd w hw)⟩ hn

/-- **Lemma 2.2 (Kayumov–Ponnusamy weighted quadratic inequality)**:
for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f w‖ ≤ 1`, `‖f 0‖ < 1`,
`p ≥ 1`, and `0 < r ≤ 1`,
`∑' n, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (p * (n + 1)) ≤`
`r ^ p * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ p)`. -/
theorem lemma_2_2_kayumovPonnusamy_weighted_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1) (ha0 : ‖f 0‖ < 1)
    {p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (p * (n + 1)) ≤
      r ^ p * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ p) := by
  have hp_nonneg : (0 : ℝ) ≤ p := by exact_mod_cast (zero_le_one.trans hp)
  have hmain := Complex.IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le
    ⟨hf, fun w hw ↦ mem_closedBall_zero_iff.mpr (hbd w hw)⟩ ha0 (p := (p : ℝ)) hr0 hr1
    hp_nonneg
  simp_rw [taylorCoeffZero_eq_taylorCoeffAtZero]
  have hfn : (fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (p * (n + 1))) =
      fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ ((p : ℝ) * (n + 1 : ℝ)) := by
    funext n
    congr 1
    rw [← Real.rpow_natCast r (p * (n + 1))]
    push_cast
    rfl
  rw [hfn]
  simpa [Real.rpow_natCast] using hmain

/-- **Lemma 2.3 (Ponnusamy–Vijayakumar–Wirths refined Bohr tail inequality)**:
for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f w‖ ≤ 1` and `0 ≤ r < 1`,
`(∑' n, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) +`
`(1 / (1 + ‖f 0‖) + r / (1 - r)) * (∑' n, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)))`
`≤ (1 - ‖f 0‖ ^ 2) * r / (1 - r)`. -/
theorem lemma_2_3_pvw_refined_tail {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * r / (1 - r) :=
  Complex.refined_bohr_tail_one_le hf (fun w hw ↦ mem_closedBall_zero_iff.mpr (hbd w hw)) hr0 hr1

/-- **Lemma 2.4 (Chen–Hamada–Ponnusamy–Vijayakumar Banach-space Schwarz–Pick lemma)**: for
complex normed spaces `X`, `Y` and holomorphic
`f : Metric.ball (0 : X) 1 → Metric.closedBall (0 : Y) 1`,
`‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)` for every `z ∈ Metric.ball (0 : X) 1`. -/
theorem lemma_2_4_banach_schwarzPick {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : X → Y} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Y) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) :=
  Complex.norm_le_add_norm_zero_div_one_add_mul hf hmaps hz

/-- **Lemma 2.4 sharpness**: when `Y` is nontrivial, for every `a ∈ [0, 1]` and
`z ∈ Metric.ball (0 : X) 1`, there exists `f : X → Y` holomorphic from `Metric.ball (0 : X) 1` into
`Metric.closedBall (0 : Y) 1` with `‖f 0‖ = a` and `‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖)`. -/
theorem lemma_2_4_banach_schwarzPick_sharp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Nontrivial Y]
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ∃ f : X → Y, DifferentiableOn ℂ f (Metric.ball (0 : X) 1) ∧
      Set.MapsTo f (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Y) 1) ∧
      ‖f 0‖ = a ∧ ‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖) :=
  Complex.exists_mapsTo_closedBall_norm_zero_eq_and_norm_eq ha hz

/-- **Lemma 2.5 (Graham–Kohr higher-order Schwarz lemma)**:
for a complex normed space `X`, complex Banach space `Y`, `0 < M`, `1 ≤ k`, and
`f : X → Y` holomorphic on `Metric.ball (0 : X) 1` with `iteratedFDeriv ℂ j f 0 = 0` for `j < k`
and `‖f z‖ < M` on `Metric.ball (0 : X) 1`, we have `‖f z‖ ≤ M * ‖z‖ ^ k` on
`Metric.ball (0 : X) 1`. -/
theorem lemma_2_5_grahamKohr_higherOrder_schwarz {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 1 ≤ k) {f : X → Y}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    (hderiv : ∀ j < k, iteratedFDeriv ℂ j f 0 = 0)
    (hbound : ∀ z ∈ Metric.ball (0 : X) 1, ‖f z‖ < M)
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ‖f z‖ ≤ M * ‖z‖ ^ k := by
  rcases eq_or_ne z 0 with rfl | _
  · have hf0 : f 0 = 0 := by
      simpa [iteratedFDeriv_zero_apply] using DFunLike.congr_fun (hderiv 0 hk) (fun _ : Fin 0 ↦ 0)
    rw [hf0, norm_zero]
    positivity
  · exact Complex.norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero hM.le k hf hderiv
      (fun w hw ↦ (hbound w hw).le) hz

/-- **Theorem A (Kayumov–Khammatova–Ponnusamy Bohr–Rogosinski inequality)**:
for `k ≥ 1`, `M ≥ 1`, `p ∈ {1, 2}`, and `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` with
`‖f w‖ ≤ 1`, we have `‖f (z ^ k)‖ ^ p + ∑' n, ‖taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M) ≤ 1`
whenever `‖z‖ ≤ bohrRogosinskiRadius k M p`. -/
theorem theoremA_bohrRogosinski {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hp : p = 1 ∨ p = 2)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRogosinskiRadius k M p) :
    ‖f (z ^ k)‖ ^ p + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M) ≤ 1 := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> omega
  have hr_mem := bohrRogosinskiRadius_mem_Ioo hk hM hp1
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz.trans_lt hr_mem.2
  have hzk_ball : z ^ k ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ hr0 hr1 (by omega)
  have hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun w hw ↦ mem_closedBall_zero_iff.mpr (hbd w hw)
  have h0_le : ‖f 0‖ ≤ 1 := hbd 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le h0_le with h01 | ha_lt
  · have hcoef0 : ∀ n : ℕ, Complex.taylorCoeffZero f (n + M) = 0 := fun n ↦
      Complex.taylorCoeffZero_eq_zero_of_mapsTo_closedBall_of_norm_zero_eq_one hf hmaps h01
        (by omega)
    have hfp : ‖f (z ^ k)‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) (hbd _ hzk_ball)
    simp [hcoef0, hfp]
  · set a : ℝ := ‖f 0‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hsp : ‖f (z ^ k)‖ ≤ (a + r ^ k) / (1 + a * r ^ k) := by
      have h1 := Complex.norm_le_add_norm_zero_div_one_add_mul hf hmaps hzk_ball
      simpa [a, r, norm_pow] using h1
    have htail : ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * r ^ (n + M) ≤
        (1 - a ^ 2) * r ^ M / (1 - r) := by
      have hterm : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * r ^ (n + M) ≤
          (1 - a ^ 2) * r ^ (n + M) := fun n ↦
        mul_le_mul_of_nonneg_right (lemma_2_1_wiener_coeff_bound hf hbd (by omega))
          (pow_nonneg hr0 _)
      have hs1 : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + M)‖ * r ^ (n + M) :=
        (Complex.summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hr0 hr1).comp_injective
          (add_left_injective M)
      have hs2 : Summable fun n : ℕ ↦ (1 - a ^ 2) * r ^ (n + M) :=
        (((summable_geometric_of_lt_one hr0 hr1).mul_right (r ^ M)).mul_left (1 - a ^ 2)).congr
          fun n ↦ by rw [pow_add]
      refine (hs1.tsum_le_tsum hterm hs2).trans_eq ?_
      rw [show (fun n : ℕ ↦ (1 - a ^ 2) * r ^ (n + M)) =
          fun n ↦ ((1 - a ^ 2) * r ^ M) * r ^ n from funext fun n ↦ by
        rw [pow_add]; ring,
        tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    have hkkp := kkpFn_nonpos_of_le hk hM hp1 hr0 hz
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1rk_pos : 0 < 1 + r ^ k := by positivity
    have h1ark_pos : 0 < 1 + a * r ^ k := by positivity
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
    have h1a2_pos : 0 < 1 - a ^ 2 := sub_pos.mpr (pow_lt_one₀ ha0 ha_lt two_ne_zero)
    rcases hp with rfl | rfl
    · rw [pow_one]
      have hsp1 : (a + r ^ k) / (1 + a * r ^ k) =
          1 - (1 - a) * (1 - r ^ k) / (1 + a * r ^ k) := by
        field_simp [h1ark_pos.ne']; ring
      have hden_le : 1 + a * r ^ k ≤ 1 + r ^ k := by
        gcongr; exact mul_le_of_le_one_left (pow_nonneg hr0 k) ha_lt.le
      have hrk_nn : 0 ≤ 1 - r ^ k := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
      have hcmp1 : (1 - r ^ k) / (1 + r ^ k) ≤ (1 - r ^ k) / (1 + a * r ^ k) :=
        div_le_div_of_nonneg_left hrk_nn h1ark_pos hden_le
      have hcmp2 : (1 + a) * r ^ M / (1 - r) ≤ 2 * r ^ M / (1 - r) := by
        refine div_le_div_of_nonneg_right ?_ h1r_pos.le
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 M)
      have hbr : (2 / ((1 : ℕ) : ℝ)) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k) ≤ 0 := hkkp
      simp only [Nat.cast_one, div_one] at hbr
      have hfrac : 2 * r ^ M / (1 - r) ≤ (1 - r ^ k) / (1 + r ^ k) := by
        rw [div_le_div_iff₀ h1r_pos h1rk_pos]; linarith
      have hcomb : (1 + a) * r ^ M / (1 - r) ≤ (1 - r ^ k) / (1 + a * r ^ k) :=
        hcmp2.trans (hfrac.trans hcmp1)
      have hcomb2 : (1 - a ^ 2) * r ^ M / (1 - r) ≤ (1 - a) * (1 - r ^ k) / (1 + a * r ^ k) := by
        calc (1 - a ^ 2) * r ^ M / (1 - r)
            = (1 - a) * ((1 + a) * r ^ M / (1 - r)) := by ring
          _ ≤ (1 - a) * ((1 - r ^ k) / (1 + a * r ^ k)) :=
              mul_le_mul_of_nonneg_left hcomb h1a_pos.le
          _ = (1 - a) * (1 - r ^ k) / (1 + a * r ^ k) := by ring
      calc ‖f (z ^ k)‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * r ^ (n + M)
          ≤ (a + r ^ k) / (1 + a * r ^ k) + (1 - a ^ 2) * r ^ M / (1 - r) :=
            add_le_add hsp htail
        _ = 1 - (1 - a) * (1 - r ^ k) / (1 + a * r ^ k) + (1 - a ^ 2) * r ^ M / (1 - r) := by
            rw [hsp1]
        _ ≤ 1 := by linarith [hcomb2]
    · have hsp2 : ‖f (z ^ k)‖ ^ 2 ≤ ((a + r ^ k) / (1 + a * r ^ k)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsp 2
      have hid : ((a + r ^ k) / (1 + a * r ^ k)) ^ 2 =
          1 - (1 - a ^ 2) * ((1 - r ^ k) * (1 + r ^ k) / (1 + a * r ^ k) ^ 2) := by
        field_simp [h1ark_pos.ne']; ring
      have hden_le : (1 + a * r ^ k) ^ 2 ≤ (1 + r ^ k) ^ 2 :=
        pow_le_pow_left₀ h1ark_pos.le
          (by gcongr; exact mul_le_of_le_one_left (pow_nonneg hr0 k) ha_lt.le) 2
      have hnum_nn : 0 ≤ (1 - r ^ k) * (1 + r ^ k) :=
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)) (by positivity)
      have hcmp1 : (1 - r ^ k) / (1 + r ^ k) ≤
          (1 - r ^ k) * (1 + r ^ k) / (1 + a * r ^ k) ^ 2 := by
        calc (1 - r ^ k) / (1 + r ^ k)
            = (1 - r ^ k) * (1 + r ^ k) / (1 + r ^ k) ^ 2 := by
                field_simp [h1rk_pos.ne']
          _ ≤ (1 - r ^ k) * (1 + r ^ k) / (1 + a * r ^ k) ^ 2 :=
              div_le_div_of_nonneg_left hnum_nn (pow_pos h1ark_pos 2) hden_le
      have hbr : (2 / ((2 : ℕ) : ℝ)) * r ^ M * (1 + r ^ k) - (1 - r) * (1 - r ^ k) ≤ 0 := hkkp
      norm_num at hbr
      have hfrac : r ^ M / (1 - r) ≤ (1 - r ^ k) / (1 + r ^ k) := by
        rw [div_le_div_iff₀ h1r_pos h1rk_pos]; linarith
      have htail2 : (1 - a ^ 2) * r ^ M / (1 - r) ≤
          (1 - a ^ 2) * ((1 - r ^ k) * (1 + r ^ k) / (1 + a * r ^ k) ^ 2) := by
        calc (1 - a ^ 2) * r ^ M / (1 - r)
            = (1 - a ^ 2) * (r ^ M / (1 - r)) := by ring
          _ ≤ (1 - a ^ 2) * ((1 - r ^ k) * (1 + r ^ k) / (1 + a * r ^ k) ^ 2) :=
              mul_le_mul_of_nonneg_left (hfrac.trans hcmp1) h1a2_pos.le
      calc ‖f (z ^ k)‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * r ^ (n + M)
          ≤ ((a + r ^ k) / (1 + a * r ^ k)) ^ 2 + (1 - a ^ 2) * r ^ M / (1 - r) :=
            add_le_add hsp2 htail
        _ = 1 - (1 - a ^ 2) * ((1 - r ^ k) * (1 + r ^ k) / (1 + a * r ^ k) ^ 2) +
              (1 - a ^ 2) * r ^ M / (1 - r) := by rw [hid]
        _ ≤ 1 := by linarith [htail2]

/-- **Sharpness of Theorem A**: for every `k ≥ 1`, `M ≥ 1`, `p ∈ {1, 2}`, and
`r ∈ (bohrRogosinskiRadius k M p, 1)`, there exist `f : ℂ → ℂ` holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f w‖ ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`
such that `1 < ‖f (z ^ k)‖ ^ p + ∑' n, ‖taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M)`. -/
theorem theoremA_bohrRogosinski_sharp {k M p : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hp : p = 1 ∨ p = 2) {r : ℝ} (hr_gt : bohrRogosinskiRadius k M p < r) (hr1 : r < 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1) ∧ z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖z‖ = r ∧
      1 < ‖f (z ^ k)‖ ^ p + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M) := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> omega
  have hr_mem := bohrRogosinskiRadius_mem_Ioo hk hM hp1
  have hr0 : 0 < r := hr_mem.1.trans hr_gt
  have hpos := kkpFn_pos_of_gt hk hM hp1 hr_gt hr1.le
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1rk_pos : 0 < 1 + r ^ k := by positivity
  have hterm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
      let f := Complex.blaschkeInvol a
      let z : ℂ := Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * (r : ℂ)
      ‖z‖ = r ∧ z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖f (z ^ k)‖ ^ p + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M) =
        ((a + r ^ k) / (1 + a * r ^ k)) ^ p +
          (1 - a ^ 2) * a ^ (M - 1) * r ^ M / (1 - a * r) := by
    intro f z
    have hzk_norm : ‖Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (Real.pi / (k : ℝ))
    have hz_norm : ‖z‖ = r := by
      rw [norm_mul, hzk_norm, one_mul, Complex.norm_of_nonneg hr0.le]
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz_norm]; exact hr1
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzk : z ^ k = -((r : ℂ) ^ k) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast,
        show (k : ℂ) * ((Real.pi : ℂ) / (k : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
          field_simp [hk_ne],
        Complex.exp_pi_mul_I, neg_one_mul]
    have hval : f (z ^ k) = (((a + r ^ k) / (1 + a * r ^ k) : ℝ) : ℂ) := by
      dsimp only [f]
      rw [hzk, Complex.blaschkeInvol_apply]
      push_cast
      ring
    have hnorm : ‖f (z ^ k)‖ = (a + r ^ k) / (1 + a * r ^ k) := by
      rw [hval, Complex.norm_of_nonneg (by positivity)]
    have har1 : a * r < 1 := by nlinarith [ha0, ha1, hr0, hr1]
    have htail : ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M) =
        (1 - a ^ 2) * a ^ (M - 1) * r ^ M / (1 - a * r) := by
      have hcoeff (n : ℕ) : ‖Complex.taylorCoeffZero f (n + M)‖ * ‖z‖ ^ (n + M) =
          ((1 - a ^ 2) * a ^ (M - 1) * r ^ M) * (a * r) ^ n := by
        have htc := Complex.taylorCoeffZero_blaschkeInvol a (show 1 ≤ n + M by omega)
        change ‖Complex.taylorCoeffZero (Complex.blaschkeInvol a) (n + M)‖ * ‖z‖ ^ (n + M) = _
        rw [htc, hz_norm, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg ha0.le]
        have h1 : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
          rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_of_nonneg (by nlinarith)]
        rw [h1, show n + M - 1 = (M - 1) + n by omega, pow_add, pow_add, mul_pow]
        ring
      simp_rw [hcoeff, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha0.le hr0.le) har1,
        div_eq_mul_inv]
    exact ⟨hz_norm, hz_mem, by rw [hnorm, htail]⟩
  let g : ℝ → ℝ := fun a ↦
    ((a + r ^ k) / (1 + a * r ^ k)) ^ p + (1 - a ^ 2) * a ^ (M - 1) * r ^ M / (1 - a * r)
  let d : ℝ → ℝ := fun a ↦ (g a - 1) / (1 - a)
  have hlim_tail : Tendsto (fun a : ℝ ↦ (1 + a) * a ^ (M - 1) * r ^ M / (1 - a * r))
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * r ^ M / (1 - r))) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ (1 + a) * a ^ (M - 1) * r ^ M / (1 - a * r)) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa using sub_ne_zero.mpr hr1.ne'
    simpa [one_add_one_eq_two, one_pow, mul_one, one_mul] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hexists_pos : ∃ a ∈ Set.Ioo (0 : ℝ) 1, 1 < g a := by
    rcases hp with rfl | rfl
    · have hq : 0 < 2 * r ^ M / (1 - r) - (1 - r ^ k) / (1 + r ^ k) := by
        simp only [Nat.cast_one, div_one] at hpos
        rw [sub_pos, div_lt_div_iff₀ h1rk_pos h1r_pos]; linarith
      have hcont1 : ContinuousAt (fun a : ℝ ↦ -(1 - r ^ k) / (1 + a * r ^ k)) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ),
          d a = -(1 - r ^ k) / (1 + a * r ^ k) +
            (1 + a) * a ^ (M - 1) * r ^ M / (1 - a * r) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
        have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
        have har : 1 - a * r ≠ 0 := sub_ne_zero.mpr (by nlinarith [ha.1, ha.2, hr0, hr1])
        have hark : 1 + a * r ^ k ≠ 0 := by
          have : 0 ≤ a * r ^ k := mul_nonneg ha.1.le (pow_nonneg hr0.le k)
          linarith
        dsimp only [d, g]
        rw [pow_one]
        field_simp [h1a, har, hark]
        ring
      have hlim1 : Tendsto (fun a : ℝ ↦ -(1 - r ^ k) / (1 + a * r ^ k)) (𝓝[<] (1 : ℝ))
          (𝓝 (-(1 - r ^ k) / (1 + r ^ k))) := by
        simpa using hcont1.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_d : Tendsto d (𝓝[<] (1 : ℝ))
          (𝓝 (-(1 - r ^ k) / (1 + r ^ k) + 2 * r ^ M / (1 - r))) :=
        (hlim1.add hlim_tail).congr' (hev.mono fun _ h ↦ h.symm)
      have hpos1 : 0 < -(1 - r ^ k) / (1 + r ^ k) + 2 * r ^ M / (1 - r) := by
        rw [neg_div]; linarith
      have hev_pos : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < d a :=
        hlim_d.eventually (lt_mem_nhds hpos1)
      obtain ⟨a, ha_pos, ha_mem⟩ := (hev_pos.and (Ioo_mem_nhdsLT zero_lt_one)).exists
      refine ⟨a, ha_mem, ?_⟩
      have hmul := (lt_div_iff₀ (sub_pos.mpr ha_mem.2)).mp ha_pos
      linarith
    · have hq : 0 < 2 * r ^ M / (1 - r) - 2 * (1 - r ^ k) / (1 + r ^ k) := by
        simp only [Nat.cast_ofNat] at hpos
        rw [sub_pos, div_lt_div_iff₀ h1rk_pos h1r_pos]; linarith
      have hcont2 : ContinuousAt
          (fun a : ℝ ↦ -(1 + a) * (1 - r ^ (2 * k)) / (1 + a * r ^ k) ^ 2) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ),
          d a = -(1 + a) * (1 - r ^ (2 * k)) / (1 + a * r ^ k) ^ 2 +
            (1 + a) * a ^ (M - 1) * r ^ M / (1 - a * r) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
        have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
        have har : 1 - a * r ≠ 0 := sub_ne_zero.mpr (by nlinarith [ha.1, ha.2, hr0, hr1])
        have hark : 1 + a * r ^ k ≠ 0 := by
          have : 0 ≤ a * r ^ k := mul_nonneg ha.1.le (pow_nonneg hr0.le k)
          linarith
        dsimp only [d, g]
        field_simp [h1a, har, hark]
        ring
      have hlim2 : Tendsto (fun a : ℝ ↦ -(1 + a) * (1 - r ^ (2 * k)) / (1 + a * r ^ k) ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 (-2 * (1 - r ^ (2 * k)) / (1 + r ^ k) ^ 2)) := by
        simpa [one_add_one_eq_two] using hcont2.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_eq : -2 * (1 - r ^ (2 * k)) / (1 + r ^ k) ^ 2 = -2 * (1 - r ^ k) / (1 + r ^ k) := by
        rw [show 2 * k = k * 2 by ring, pow_mul]
        field_simp [h1rk_pos.ne']
        ring
      have hlim_d : Tendsto d (𝓝[<] (1 : ℝ))
          (𝓝 (-2 * (1 - r ^ k) / (1 + r ^ k) + 2 * r ^ M / (1 - r))) :=
        (hlim_eq ▸ hlim2.add hlim_tail).congr' (hev.mono fun _ h ↦ h.symm)
      have hpos2 : 0 < -2 * (1 - r ^ k) / (1 + r ^ k) + 2 * r ^ M / (1 - r) := by
        rw [show -2 * (1 - r ^ k) / (1 + r ^ k) = -(2 * (1 - r ^ k) / (1 + r ^ k)) by ring]
        linarith
      have hev_pos : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < d a :=
        hlim_d.eventually (lt_mem_nhds hpos2)
      obtain ⟨a, ha_pos, ha_mem⟩ := (hev_pos.and (Ioo_mem_nhdsLT zero_lt_one)).exists
      refine ⟨a, ha_mem, ?_⟩
      have hmul := (lt_div_iff₀ (sub_pos.mpr ha_mem.2)).mp ha_pos
      linarith
  obtain ⟨a, ha_mem, hg_gt⟩ := hexists_pos
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_mem.1]; exact ha_mem.2
  obtain ⟨hz_norm, hz_mem, hsum_eq⟩ := hterm a ha_mem.1 ha_mem.2
  refine ⟨Complex.blaschkeInvol a,
    Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) * (r : ℂ),
    Complex.differentiableOn_blaschkeInvol ha_abs,
    fun w hw ↦ mem_closedBall_zero_iff.mp (Complex.mapsTo_closedBall_blaschkeInvol ha_abs hw),
    hz_mem, hz_norm, ?_⟩
  rw [hsum_eq]
  exact hg_gt

end SectionOneAndTwo

end Papers.arxiv_2511_18953
