module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_00978/README.md. -/

public import Papers.arxiv_2512_00978.Defs
public import Papers.arxiv_2512_00978.FalseTheta

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Truncated MacMahon-Type $q$-Series Identities

Formalizes Theorems 1 (`\label{T1}`, lines 323–333, 500–582) and 2 (`\label{TT2}`, lines 349–359,
584–666) of `arXiv:2512.00978v1` (`elsarticle-template-num-names_1.tex`) in
`namespace Papers.arxiv_2512_00978` under standard Lean axioms: `seriesHWPowerSeries`
($H_{k,m}(X^2, X^2)$), formal & analytic Theorem 1 (with `q = ±1/2` counterexamples for $|q| < 1$),
and formal & analytic Theorem 2 for all $\lVert q \rVert < 1$. -/

public section

namespace Papers.arxiv_2512_00978

open scoped Polynomial PowerSeries PowerSeries.WithPiTopology
open TauCeti (qPochhammer qPochhammerInf)

private lemma ps_unit_pow_mul_nat (ε : ℤˣ) (a b : ℕ) :
    (ε : ℤ⟦X⟧) ^ a * (b : ℤ⟦X⟧) = PowerSeries.C ((ε : ℤ) ^ a * (b : ℤ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
private lemma ps_neg_unit_pow_mul_nat (ε : ℤˣ) (a b : ℕ) : (-ε : ℤ⟦X⟧) ^ a * (b : ℤ⟦X⟧) =
    PowerSeries.C ((-(ε : ℤ)) ^ a * (b : ℤ)) := by simp
private lemma norm_unit_intCast {𝕜 : Type*} [NormedField 𝕜] (ε : ℤˣ) : ‖((ε : ℤ) : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-! ### Formal lift $H_{k,m}(X^2, X^2)$ and analytic evaluation -/

section SeriesHW

/-- Formal power series $H_{k,m}(X^2, X^2) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def seriesHWPowerSeries (k m : ℕ) : ℤ⟦X⟧ :=
  if m = 0 then (if k = 0 then 1 else 0) else PowerSeries.mk fun n ↦
    ∑ j ∈ Finset.range (n + 1), ((QAnalogue.polyQBinom ℤ (m - 1 + j) j *
      QAnalogue.polyQBinom ℤ (m - 1 + k + j) (k + j)).comp (Polynomial.X ^ 2) *
      (Polynomial.X : ℤ[X]) ^ (2 * j)).coeff n

/-- Definitional unfolding of `seriesHWPowerSeries`. -/
theorem seriesHWPowerSeries_def (k m : ℕ) : seriesHWPowerSeries k m = if m = 0 then
    (if k = 0 then 1 else 0) else PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n + 1),
      ((QAnalogue.polyQBinom ℤ (m - 1 + j) j * QAnalogue.polyQBinom ℤ (m - 1 + k + j)
        (k + j)).comp (Polynomial.X ^ 2) * (Polynomial.X : ℤ[X]) ^ (2 * j)).coeff n := by rfl

/-- Boundary evaluation of `seriesHWPowerSeries` at $m = 0$. -/
@[simp, grind =] theorem seriesHWPowerSeries_zero_right (k : ℕ) :
    seriesHWPowerSeries k 0 = if k = 0 then 1 else 0 := by simp [seriesHWPowerSeries_def]

private noncomputable def seriesHWTermPoly (k m j : ℕ) : ℤ[X] :=
  (QAnalogue.polyQBinom ℤ (m - 1 + j) j * QAnalogue.polyQBinom ℤ (m - 1 + k + j) (k + j)).comp
    (Polynomial.X ^ 2) * (Polynomial.X : ℤ[X]) ^ (2 * j)
private lemma coeff_seriesHWTermPoly_nonneg (k m j n : ℕ) :
    0 ≤ (seriesHWTermPoly k m j).coeff n := by
  rw [show seriesHWTermPoly k m j = ((QAnalogue.polyQBinom ℕ (m - 1 + j) j *
      QAnalogue.polyQBinom ℕ (m - 1 + k + j) (k + j)).comp (Polynomial.X ^ 2) *
      (Polynomial.X : ℕ[X]) ^ (2 * j)).map (Int.ofNatHom : ℕ →+* ℤ) by
    simp only [seriesHWTermPoly, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
      Polynomial.map_X, QAnalogue.map_polyQBinom], Polynomial.coeff_map]; exact Int.natCast_nonneg _

/-- Every coefficient of `seriesHWPowerSeries k m` is nonnegative. -/
theorem coeff_seriesHWPowerSeries_nonneg (k m n : ℕ) : 0 ≤ (seriesHWPowerSeries k m).coeff n := by
  rw [seriesHWPowerSeries_def]; rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne k 0 with rfl | hk <;> [rcases n with _ | n; skip] <;> simp [*]
  · simp only [hm, ↓reduceIte, PowerSeries.coeff_mk]
    exact Finset.sum_nonneg fun j _ ↦ coeff_seriesHWTermPoly_nonneg k m j n

private lemma norm_intCast_le_of_nonneg' {𝕜 : Type*} [NormedField 𝕜] {z : ℤ} (hz : 0 ≤ z) :
    ‖(z : 𝕜)‖ ≤ (z : ℝ) := by lift z to ℕ using hz; simpa using Nat.norm_cast_le (α := 𝕜) z
private lemma norm_intCast_le_abs' {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ ((|z| : ℤ) : ℝ) := by
  rcases le_total 0 z with h | h <;> [rw [abs_of_nonneg h]; rw [← norm_neg, abs_of_nonpos h,
    ← Int.cast_neg]] <;> exact norm_intCast_le_of_nonneg' (by omega)
private lemma norm_intCast_mul_pow_le {𝕜 : Type*} [NormedField 𝕜] {z : ℤ} (hz : 0 ≤ z) (q : 𝕜)
    (n : ℕ) : ‖(z : 𝕜) * q ^ n‖ ≤ (z : ℝ) * ‖q‖ ^ n := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_intCast_le_of_nonneg' hz) (pow_nonneg (norm_nonneg q) n)
private lemma hasSum_eval_poly_coeff {𝕜 : Type*} [NormedField 𝕜] (P : ℤ[X]) (q : 𝕜) :
    HasSum (fun n : ℕ ↦ (P.coeff n : 𝕜) * q ^ n) (Polynomial.aeval q P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  simpa using hasSum_sum_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun n hn ↦ by
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hn)]
private lemma tsum_eval_seriesHWTermPoly {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) : (∑' n : ℕ, ((seriesHWTermPoly k m j).coeff n : 𝕜) * q ^ n) =
      (qPochhammer ((q ^ 2) ^ m) (q ^ 2) j / qPochhammer (q ^ 2) (q ^ 2) j) * (qPochhammer
        ((q ^ 2) ^ m) (q ^ 2) (k + j) / qPochhammer (q ^ 2) (q ^ 2) (k + j)) * (q ^ 2) ^ j := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [(hasSum_eval_poly_coeff (seriesHWTermPoly k m j) q).tsum_eq]; dsimp only [seriesHWTermPoly]
  rw [map_mul, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, map_mul,
    QAnalogue.aeval_polyQBinom, QAnalogue.aeval_polyQBinom, map_pow, Polynomial.aeval_X, pow_mul,
    ← qBinomInt_natCast, ← qBinomInt_natCast,
    show ((m - 1 + j : ℕ) : ℤ) = (m : ℤ) - 1 + j by omega,
    show ((m - 1 + k + j : ℕ) : ℤ) = (m : ℤ) - 1 + (k + j : ℕ) by omega,
    qBinomInt_sub_one_add_eq_qPochhammer_div hm j hq2,
    qBinomInt_sub_one_add_eq_qPochhammer_div hm (k + j) hq2]

/-- Analytic `HasSum` evaluation of `seriesHWPowerSeries k m` at $q$ for $\lVert q \rVert < 1$. -/
theorem hasSum_seriesHWPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k m : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) : HasSum (fun n : ℕ ↦
      ((seriesHWPowerSeries k m).coeff n : 𝕜) * q ^ n) (seriesH k m (q ^ 2) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [seriesHWPowerSeries_zero_right, seriesH_zero_right k hq2]
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hasSum_single (f := fun n : ℕ ↦ (((1 : ℤ⟦X⟧).coeff n : 𝕜) * q ^ n)) 0
        fun n hn ↦ by rcases n with _ | n <;> simp_all
    · simp [hk0, hasSum_zero]
  · have hm := Nat.pos_of_ne_zero hm0; have hr0 := norm_nonneg q
    have hr_n : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have hr2_n : ‖‖q‖ ^ 2‖ < 1 := norm_pow ‖q‖ 2 ▸ pow_lt_one₀ (norm_nonneg _) hr_n two_ne_zero
    have hsum : Summable fun p : ℕ × ℕ ↦
        ‖(((seriesHWTermPoly k m p.1 : ℤ⟦X⟧)).coeff p.2 : 𝕜) * q ^ p.2‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
        rw [Polynomial.coeff_coe]
        exact norm_intCast_mul_pow_le (coeff_seriesHWTermPoly_nonneg k m p.1 p.2) q p.2)
        ((summable_prod_of_nonneg fun p ↦ mul_nonneg (Int.cast_nonneg
          (coeff_seriesHWTermPoly_nonneg k m p.1 p.2)) (pow_nonneg hr0 p.2)).mpr
          ⟨fun j ↦ (hasSum_eval_poly_coeff (seriesHWTermPoly k m j) ‖q‖).summable,
            (summable_seriesH_term k m hr2_n hr2_n).congr fun j ↦
              (tsum_eval_seriesHWTermPoly k hm j hr_n).symm⟩)
    obtain ⟨_, hg_sum, hrow⟩ := hasSum_eval_intPowerSeries (g := seriesHWPowerSeries k m)
      (f := fun j ↦ (seriesHWTermPoly k m j : ℤ⟦X⟧)) (fun n ↦ ⟨n + 1, fun j hj ↦ by
        dsimp only [seriesHWTermPoly]; rw [Polynomial.coeff_coe]
        simp [Polynomial.coeff_mul_X_pow', show ¬ 2 * j ≤ n by omega],
        by rw [seriesHWPowerSeries_def]; simp only [hm0, ↓reduceIte, PowerSeries.coeff_mk,
          seriesHWTermPoly, Polynomial.coeff_coe]⟩) hsum
    have hrow' := hrow.congr_fun fun j ↦ by
      simpa only [Polynomial.coeff_coe] using (tsum_eval_seriesHWTermPoly k hm j hq).symm
    exact (show (∑' n : ℕ, ((seriesHWPowerSeries k m).coeff n : 𝕜) * q ^ n) =
      seriesH k m (q ^ 2) (q ^ 2) by rw [seriesH_def, hrow'.tsum_eq]) ▸ hg_sum.hasSum

/-- Norm summability of `seriesHWPowerSeries k m` evaluated at $q$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_seriesHWPowerSeries {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ ‖((seriesHWPowerSeries k m).coeff n : 𝕜) * q ^ n‖ :=
  (hasSum_seriesHWPowerSeries k m (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq :
      ‖‖q‖‖ < 1)).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
    norm_intCast_mul_pow_le (coeff_seriesHWPowerSeries_nonneg k m n) q n

/-- Analytic `tsum` evaluation of `seriesHWPowerSeries k m` at $q$ for $\lVert q \rVert < 1$. -/
theorem tsum_seriesHWPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k m : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((seriesHWPowerSeries k m).coeff n : 𝕜) * q ^ n) = seriesH k m (q ^ 2) (q ^ 2) :=
  (hasSum_seriesHWPowerSeries k m hq).tsum_eq

/-- Uniform absolute-norm bound on `seriesHWPowerSeries k m` at $q$ for $\lVert q \rVert < 1$. -/
theorem tsum_norm_seriesHWPowerSeries_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ k m : ℕ,
      (∑' n : ℕ, ‖((seriesHWPowerSeries k m).coeff n : 𝕜) * q ^ n‖) ≤ C := by
  set r := ‖q‖; set s := r ^ 2; have hr0 := norm_nonneg q; have hs0 := sq_nonneg r
  have hs1 : s < 1 := pow_lt_one₀ hr0 hq two_ne_zero
  have hs_n : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
  have hqb a b : 0 ≤ qPochhammer (s ^ a) s b ∧ qPochhammer (s ^ a) s b ≤ 1 := by
    have hf j : 0 ≤ 1 - s ^ a * s ^ j ∧ 1 - s ^ a * s ^ j ≤ 1 := ⟨sub_nonneg.mpr
      (pow_add s a j ▸ pow_le_one₀ hs0 hs1.le), sub_le_self _ (by positivity)⟩
    rw [TauCeti.qPochhammer_def]; exact ⟨Finset.prod_nonneg fun j _ ↦ (hf j).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hf j).1) fun j _ ↦ (hf j).2⟩
  have hqp t := (TauCeti.qPochhammer_pos hs1 hs0 hs1.le t).le
  have hinf_pos : 0 < qPochhammerInf s s := lt_of_le_of_ne (ge_of_tendsto
    (TauCeti.tendsto_qPochhammer hs_n s) (Filter.Eventually.of_forall hqp))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs_n hs_n).symm
  refine ⟨(qPochhammerInf s s ^ 2 * (1 - s))⁻¹, by positivity, fun k m ↦ ?_⟩
  have hreal := hasSum_seriesHWPowerSeries k m (by rwa [Real.norm_of_nonneg hr0] : ‖r‖ < 1)
  refine ((summable_norm_seriesHWPowerSeries k m hq).tsum_le_tsum (fun n ↦
    norm_intCast_mul_pow_le (coeff_seriesHWPowerSeries_nonneg k m n) q n) hreal.summable).trans ?_
  rw [hreal.tsum_eq, seriesH_def, mul_inv, ← tsum_geometric_of_lt_one hs0 hs1, ← tsum_mul_left]
  refine (summable_seriesH_term k m hs_n hs_n).tsum_le_tsum (fun j ↦ ?_)
    ((summable_geometric_of_lt_one hs0 hs1).mul_left _)
  have hb t : qPochhammer (s ^ m) s t / qPochhammer s s t ≤ (qPochhammerInf s s)⁻¹ :=
    (div_le_div₀ zero_le_one (hqb m t).2 hinf_pos (TauCeti.qPochhammerInf_eq_qPochhammer_mul hs_n
      s t ▸ mul_le_of_le_one_right (hqp t) (le_of_tendsto (TauCeti.tendsto_qPochhammer hs_n _)
      (Filter.Eventually.of_forall fun M ↦ pow_succ' s t ▸ (hqb (t + 1) M).2)))).trans_eq
      (one_div _)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (hb j) (hb (k + j)) (div_nonneg (hqb m _).1
    (hqp _)) (inv_nonneg.mpr hinf_pos.le)).trans_eq (by rw [sq (qPochhammerInf _ _), mul_inv]))
    (pow_nonneg hs0 j)

end SeriesHW

/-! ### Formal Laurent generating-function identities -/

section FormalTheorem1

open LaurentPolynomial (T T_pow T_add T_apply)
open PowerSeries (coeff_mk coeff_mul coeff_mul_C coeff_C_mul coeff_X_pow_mul' coeff_one coeff_map
  map_X)
local notation "LP" => LaurentPolynomial ℤ
local notation "LPS" => (LaurentPolynomial ℤ)⟦X⟧
local notation "LC" => (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
local notation "LX" => (PowerSeries.X : (LaurentPolynomial ℤ)⟦X⟧)
local notation "LPC" => (PowerSeries.C : LaurentPolynomial ℤ →+* (LaurentPolynomial ℤ)⟦X⟧)
local notation "PX" => (PowerSeries.X : ℤ⟦X⟧)
local notation "ZX" => (Polynomial.X : ℤ[X])
local notation "PQ" => QAnalogue.polyQBinom ℤ

private lemma laurent_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (d : ℤ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction with | empty => simp | insert _ _ h _ => simp [h]
private noncomputable def cauchyPoly (d s a : ℕ) : ℤ[X] := (PQ (d + a) a).comp (ZX ^ s) * ZX ^ a
private lemma cauchyPoly_succ_succ (d s b : ℕ) : cauchyPoly (d + 1) s (b + 1) =
    cauchyPoly d s (b + 1) + ZX ^ (s * (d + 1) + 1) * cauchyPoly (d + 1) s b := by
  dsimp only [cauchyPoly]; rw [show PQ (d + 1 + (b + 1)) (b + 1) = PQ (d + (b + 1)) (b + 1) +
      ZX ^ (d + 1) * PQ (d + 1 + b) b by
    simpa only [QAnalogue.polyQBinom_def, show d + 1 + (b + 1) = (d + 1 + b) + 1 by omega,
      show d + 1 + b - b = d + 1 by omega, show d + (b + 1) = d + 1 + b by omega] using
      QAnalogue.qBinom_succ_succ' ZX (d + 1 + b) b,
    Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
    pow_succ' ZX b]; ring_nf
private noncomputable def cauchyFormal (m s : ℕ) (U : LP) : LPS :=
  if m = 0 then 1 else PowerSeries.mk fun n ↦
    ∑ a ∈ Finset.range (n + 1), LC ((cauchyPoly (m - 1) s a).coeff n) * U ^ a
private lemma cauchyFormal_succ_mul (m s : ℕ) (U : LP) :
    cauchyFormal (m + 1) s U * (1 - LX ^ (s * m + 1) * LPC U) = cauchyFormal m s U := by
  rcases m with _ | d
  · have hc n : (cauchyFormal 1 s U).coeff n = U ^ n := by
      simp only [cauchyFormal, Nat.one_ne_zero, ↓reduceIte, coeff_mk, Nat.sub_self, cauchyPoly,
        zero_add, QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, Polynomial.one_comp, one_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single n (fun _ _ hne ↦ by simp [hne.symm]) (by simp)]; simp
    refine PowerSeries.ext fun n ↦ ?_; rw [mul_sub, mul_one, map_sub,
      mul_comm (cauchyFormal _ _ _), mul_assoc, coeff_X_pow_mul']
    rcases n with _ | n <;> simp [show cauchyFormal 0 s U = 1 by simp [cauchyFormal], hc,
      pow_succ, mul_comm (LPC U), coeff_mul_C]
  · set M := s * (d + 1) + 1; refine PowerSeries.ext fun n ↦ ?_
    rw [mul_sub, mul_one, map_sub, mul_comm (cauchyFormal _ _ _), mul_assoc, coeff_X_pow_mul',
      mul_comm (LPC U)]
    simp only [coeff_mul_C, cauchyFormal, Nat.add_one_ne_zero, ↓reduceIte, coeff_mk,
      Nat.add_sub_cancel, Finset.sum_range_succ' _ n, pow_zero, mul_one,
      show cauchyPoly (d + 1) s 0 = 1 by simp [cauchyPoly],
      show cauchyPoly d s 0 = 1 by simp [cauchyPoly]]
    simp_rw [cauchyPoly_succ_succ, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
    by_cases hMn : M ≤ n; swap
    · simp [hMn, show ¬ s * (d + 1) + 1 ≤ n from hMn, Polynomial.coeff_X_pow_mul']
    simp only [hMn, ↓reduceIte, Finset.sum_mul]
    rw [show (∑ b ∈ Finset.range n, LC ((ZX ^ M * cauchyPoly (d + 1) s b).coeff n) *
        U ^ (b + 1)) = ∑ b ∈ Finset.range (n - M + 1),
          LC ((cauchyPoly (d + 1) s b).coeff (n - M)) * U ^ b * U by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n - M + 1 ≤ n)) fun b _ hn ↦ by
        simp [Polynomial.coeff_X_pow_mul', hMn, cauchyPoly, Polynomial.coeff_mul_X_pow',
          show ¬ b ≤ n - M by simpa [Finset.mem_range] using hn]]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp [Polynomial.coeff_X_pow_mul', hMn, pow_succ, mul_assoc]]; ring
private lemma cauchyFormal_mul_prod (m s : ℕ) (U : LP) :
    cauchyFormal m s U * (∏ r ∈ Finset.Icc 1 m, (1 - LX ^ (s * (r - 1) + 1) * LPC U)) = 1 := by
  induction m with | zero => simp [cauchyFormal] | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, mul_right_comm (cauchyFormal _ _ _),
      Nat.add_sub_cancel, cauchyFormal_succ_mul, ih]
private noncomputable def genFormal (V : ℕ → ℤ⟦X⟧) (U : LP) : LPS :=
  PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n + 1), LC ((V j).coeff n) * U ^ j
private lemma genFormal_step {V_next V_prev : ℕ → ℤ⟦X⟧} {d : ℤ⟦X⟧}
    (hnext : ∀ j, PX ^ j ∣ V_next j) (hd0 : d.coeff 0 = 0) (h0 : V_next 0 = V_prev 0)
    (hstep : ∀ j, V_next (j + 1) = V_prev (j + 1) + d * V_next j) (U : LP) :
    genFormal V_next U * (1 - PowerSeries.map LC d * LPC U) = genFormal V_prev U := by
  refine PowerSeries.ext fun n ↦ ?_; rw [mul_sub, mul_one, map_sub, coeff_mul]
  simp only [genFormal, coeff_mk, coeff_mul_C, coeff_map, Finset.sum_mul]
  have hs pq (hpq : pq ∈ Finset.antidiagonal n) : (∑ j ∈ Finset.range (pq.1 + 1), LC
      ((V_next j).coeff pq.1) * U ^ j * (LC (d.coeff pq.2) * U)) = ∑ j ∈ Finset.range n,
      LC ((V_next j).coeff pq.1 * d.coeff pq.2) * U ^ (j + 1) := by
    rw [Finset.mem_antidiagonal] at hpq; by_cases hq0 : pq.2 = 0; · simp [hq0, hd0]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : pq.1 + 1 ≤ n)) fun j _ hnot ↦ by
      simp [PowerSeries.X_pow_dvd_iff.mp (hnext j) pq.1 (by simpa using hnot)]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, pow_succ]; ring
  rw [Finset.sum_congr rfl hs, Finset.sum_comm]; simp_rw [← Finset.sum_mul, ← map_sum,
    ← coeff_mul, Finset.sum_range_succ' _ n, h0, pow_zero, mul_one, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm _ d, hstep j, map_add, map_add, add_mul]; ring
private lemma factor_id_laurent (ε : ℤˣ) {r : ℕ} (hr : 1 ≤ r) :
    (1 - (ε : LPS) * LX ^ r) ^ 2 * (1 - PowerSeries.map LC (divisorFactorSeries ε r) *
      LPC ((T 1 - LC (ε : ℤ) * T (-1)) ^ 2)) =
      (1 - LX ^ r * LPC (T 2)) * (1 - LX ^ r * LPC (T (-2))) := by
  have hε2 : (ε : ℤ) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hdiv := congrArg (PowerSeries.map LC) (one_sub_mul_X_pow_sq_mul_divisorFactorSeries ε hr)
  simp only [map_mul, map_pow, map_sub, map_one, map_intCast, map_X] at hdiv
  have hU : (T 1 - LC (ε : ℤ) * T (-1) : LP) ^ 2 = T 2 - 2 * LC (ε : ℤ) + T (-2) := by
    rw [sub_sq, mul_pow, ← map_pow, hε2, map_one, one_mul, T_pow, T_pow,
      show ((2 : ℕ) : ℤ) * 1 = 2 by rfl, show ((2 : ℕ) : ℤ) * -1 = -2 by rfl]
    linear_combination -2 * LC (ε : ℤ) * (by rw [← T_add]; simp : (T 1 : LP) * T (-1) = 1)
  rw [mul_sub, mul_one, ← mul_assoc _ (PowerSeries.map _ _), hdiv, hU, map_add, map_sub, map_mul,
    show (ε : LPS) = LPC (LC (ε : ℤ)) by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp,
    map_ofNat, sub_sq, mul_pow, ← map_pow, ← map_pow, hε2, map_one, map_one, one_mul]
  linear_combination -(LX ^ r) ^ 2 * (by rw [← map_mul, ← T_add]; simp :
    LPC (T 2 : LP) * LPC (T (-2)) = 1)
private lemma partGenFormal_eq (ε : ℤˣ) (m s : ℕ) (V : ℕ → ℕ → ℤ⟦X⟧)
    (hV_zero : ∀ j, V j 0 = if j = 0 then 1 else 0) (hV_left : ∀ m', V 0 m' = 1)
    (hV_dvd : ∀ j m', PX ^ j ∣ V j m') (hV_rec : ∀ k m', V k (m' + 1) =
      ∑ j ∈ Finset.range (k + 1), V j m' * divisorFactorSeries ε (s * m' + 1) ^ (k - j)) :
    let Uε : LP := (T 1 - LC (ε : ℤ) * T (-1)) ^ 2
    genFormal (fun j ↦ V j m) Uε = (∏ r ∈ Finset.Icc 1 m, (1 - (ε : LPS) *
      LX ^ (s * (r - 1) + 1)) ^ 2) * cauchyFormal m s (T 2) * cauchyFormal m s (T (-2)) := by
  intro Uε; set D : LPS := ∏ r ∈ Finset.Icc 1 m, (1 - PowerSeries.map LC
    (divisorFactorSeries ε (s * (r - 1) + 1)) * LPC Uε)
  set P : LPS := ∏ r ∈ Finset.Icc 1 m, (1 - (ε : LPS) * LX ^ (s * (r - 1) + 1)) ^ 2
  have hD : genFormal (fun j ↦ V j m) Uε * D = 1 := by
    dsimp only [D]; induction m with
    | zero =>
      refine PowerSeries.ext fun n ↦ ?_; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.prod_empty, mul_one, genFormal, coeff_mk]
      rw [Finset.sum_eq_single 0 (fun _ _ hj ↦ by simp [hV_zero, hj]) (by simp)]
      simp [hV_zero, coeff_one]
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, mul_right_comm (genFormal _ _),
        Nat.add_sub_cancel, genFormal_step (V_prev := fun j ↦ V j m) (fun j ↦ hV_dvd j (m + 1))
        (by simp [coeff_divisorFactorSeries]) ((hV_left (m + 1)).trans (hV_left m).symm)
        (fun j ↦ by
          rw [hV_rec (j + 1) m, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
            hV_rec j m, Finset.mul_sum, add_comm]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [show j + 1 - i = (j - i) + 1 by have := Finset.mem_range.mp hi; omega, pow_succ']
            ring), ih]
  rw [← mul_one (genFormal _ _), ← (by dsimp only [P, D]; rw [← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun r _ ↦ factor_id_laurent ε (by omega), Finset.prod_mul_distrib,
    mul_comm, mul_mul_mul_comm, cauchyFormal_mul_prod, cauchyFormal_mul_prod, one_mul] :
    P * D * (cauchyFormal m s (T 2) * cauchyFormal m s (T (-2))) = 1)]
  linear_combination (P * cauchyFormal m s (T 2) * cauchyFormal m s (T (-2))) * hD
private lemma coeff_Uε_pow (ε : ℤˣ) (j k : ℕ) :
    (((T 1 - LC (ε : ℤ) * T (-1) : LP) ^ 2) ^ j).coeff (2 * k : ℤ) =
      if k ≤ j then (-(ε : ℤ)) ^ (j - k) * ((2 * j).choose (j - k) : ℤ) else 0 := by
  rw [← pow_mul, sub_eq_add_neg, add_comm, add_pow, laurent_coeff_sum]
  trans ∑ l ∈ Finset.range (2 * j + 1),
      if l = j - k ∧ k ≤ j then (-(ε : ℤ)) ^ l * ((2 * j).choose l : ℤ) else 0
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (-(LC (ε : ℤ) * T (-1))) ^ l * (T 1 : LP) ^ (2 * j - l) * ↑((2 * j).choose l) =
        LC ((-(ε : ℤ)) ^ l * ((2 * j).choose l : ℤ)) * T ((l : ℤ) * -1 + (2 * j - l : ℕ)) by
      rw [show -(LC (ε : ℤ) * T (-1)) = LC (-(ε : ℤ)) * T (-1) by simp, mul_pow, ← map_pow,
        T_pow, T_pow, mul_one, ← map_natCast LC, map_mul, mul_assoc (LC _), ← T_add]; ring,
      LaurentPolynomial.coeff_C_mul, T_apply]
    by_cases hc : l = j - k ∧ k ≤ j
    · rcases hc with ⟨rfl, hkj⟩; simp only [show ((j - k : ℕ) : ℤ) * -1 +
        (2 * j - (j - k) : ℕ) = 2 * k by omega, ↓reduceIte, hkj, and_self, mul_one]
    · simp only [show (l : ℤ) * -1 + (2 * j - l : ℕ) ≠ 2 * k by omega, ↓reduceIte, hc, mul_zero]
  · by_cases hkj : k ≤ j <;> simp [hkj, Finset.sum_ite_eq']; omega
private lemma coeff_laurent_C_mul_T2_mul (c₁ c₂ : ℤ) (a b k : ℕ) :
    (LC c₁ * (T 2 : LP) ^ a * (LC c₂ * (T (-2) : LP) ^ b)).coeff (2 * k : ℤ) =
      if a = k + b then c₁ * c₂ else 0 := by
  rw [show LC c₁ * (T 2 : LP) ^ a * (LC c₂ * (T (-2) : LP) ^ b) = LC (c₁ * c₂) *
      T (2 * (a : ℤ) - 2 * (b : ℤ)) by
    rw [T_pow, T_pow, map_mul, mul_mul_mul_comm, ← T_add]; congr 2; omega,
    LaurentPolynomial.coeff_C_mul, T_apply]
  simp [show (2 * (a : ℤ) - 2 * (b : ℤ) = (2 * k : ℤ)) ↔ a = k + b by omega]
private lemma coeff_cauchyFormal_mul_T_two_mul (m s k q : ℕ) :
    ((cauchyFormal m s (T 2) * cauchyFormal m s (T (-2))).coeff q).coeff (2 * k : ℤ) =
      if m = 0 then (if k = 0 ∧ q = 0 then 1 else 0) else if k ≤ q then
        ∑ b ∈ Finset.range (q - k + 1), ((PQ (m - 1 + b) b * PQ (m - 1 + k + b) (k + b)).comp
          (ZX ^ s) * ZX ^ (2 * b)).coeff (q - k)
      else 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp only [cauchyFormal, ↓reduceIte, mul_one, coeff_one]
    rcases eq_or_ne q 0 with rfl | hq <;> rcases eq_or_ne k 0 with rfl | hk <;> simp_all
  simp only [hm0, ↓reduceIte]; rw [coeff_mul, laurent_coeff_sum]
  have hprod pq (hpq : pq ∈ Finset.antidiagonal q) : ((cauchyFormal m s (T 2)).coeff pq.1 *
      (cauchyFormal m s (T (-2))).coeff pq.2).coeff (2 * k : ℤ) = ∑ b ∈ Finset.range (q + 1),
      (cauchyPoly (m - 1) s (k + b)).coeff pq.1 * (cauchyPoly (m - 1) s b).coeff pq.2 := by
    rw [Finset.mem_antidiagonal] at hpq; simp only [cauchyFormal, hm0, ↓reduceIte, coeff_mk,
      Finset.sum_mul, Finset.mul_sum, laurent_coeff_sum, coeff_laurent_C_mul_T2_mul,
      Finset.sum_ite_eq']
    rw [← Finset.sum_subset (Finset.range_mono (by omega : pq.2 + 1 ≤ q + 1)) fun b _ hn ↦ by
      simp [cauchyPoly, Polynomial.coeff_mul_X_pow',
        show ¬ b ≤ pq.2 by have := Finset.mem_range.not.mp hn; omega]]
    exact Finset.sum_congr rfl fun b _ ↦ by by_cases hkb : k + b ≤ pq.1 <;> simp
      [Finset.mem_range, cauchyPoly, Polynomial.coeff_mul_X_pow',
        show k + b < pq.1 + 1 ↔ k + b ≤ pq.1 by omega, hkb]
  rw [Finset.sum_congr rfl hprod, Finset.sum_comm]
  have hpoly b : (∑ pq ∈ Finset.antidiagonal q, (cauchyPoly (m - 1) s (k + b)).coeff pq.1 *
      (cauchyPoly (m - 1) s b).coeff pq.2) = (ZX ^ k * ((PQ (m - 1 + b) b *
        PQ (m - 1 + k + b) (k + b)).comp (ZX ^ s) * ZX ^ (2 * b))).coeff q := by
    rw [← Polynomial.coeff_mul]; congr 2; dsimp only [cauchyPoly]; rw [Polynomial.mul_comp,
      pow_add, show 2 * b = b + b by omega, pow_add,
      show m - 1 + (k + b) = m - 1 + k + b by omega]; ring
  simp_rw [hpoly, Polynomial.coeff_X_pow_mul']; by_cases hkq : k ≤ q; swap; · simp [hkq]
  simp only [hkq, ↓reduceIte]; exact (Finset.sum_subset (Finset.range_mono (by omega :
    q - k + 1 ≤ q + 1)) fun b _ hn ↦ by simp [Polynomial.coeff_mul_X_pow',
      show ¬ 2 * b ≤ q - k by have := Finset.mem_range.not.mp hn; omega]).symm
private lemma hasSum_coeff_choose_mul (ε : ℤˣ) (k n : ℕ) {V : ℕ → ℤ⟦X⟧} (hV : ∀ j, PX ^ j ∣ V j) :
    HasSum (fun j : ℕ ↦ (if k ≤ j then (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) *
      V j else 0).coeff n) (∑ j ∈ Finset.Icc k n, (-(ε : ℤ)) ^ (j - k) *
      ((2 * j).choose (j - k) : ℤ) * (V j).coeff n) := by
  have h0 : HasSum (fun j : ℕ ↦ (if k ≤ j then (-ε : ℤ⟦X⟧) ^ (j - k) *
      ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0).coeff n) (∑ j ∈ Finset.Icc k n,
      (if k ≤ j then (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) *
      V j else 0).coeff n) := hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; by_cases hkj : k ≤ j; swap; · simp [hkj]
    simp only [hkj, ↓reduceIte, ps_neg_unit_pow_mul_nat, coeff_C_mul]
    rw [PowerSeries.X_pow_dvd_iff.mp (hV j) n (by omega), mul_zero]
  convert h0 using 1; exact Finset.sum_congr rfl fun j hj ↦ by
    simp only [(Finset.mem_Icc.mp hj).1, ↓reduceIte, ps_neg_unit_pow_mul_nat, coeff_C_mul]
private lemma hasSum_choose_mul_trunc_of_rec (ε : ℤˣ) (k m s : ℕ) (e : ℕ → ℕ)
    (he : ∀ r, 1 ≤ r → e r = s * (r - 1) + 1) (V : ℕ → ℕ → ℤ⟦X⟧) (H : ℤ⟦X⟧)
    (hV_zero : ∀ j, V j 0 = if j = 0 then 1 else 0) (hV_left : ∀ m', V 0 m' = 1)
    (hV_dvd : ∀ j m', PX ^ j ∣ V j m') (hV_rec : ∀ k' m', V k' (m' + 1) = ∑ j ∈
      Finset.range (k' + 1), V j m' * divisorFactorSeries ε (s * m' + 1) ^ (k' - j))
    (hH_zero : m = 0 → H = if k = 0 then 1 else 0) (hH_pos : m ≠ 0 → ∀ q : ℕ, H.coeff q =
      ∑ b ∈ Finset.range (q + 1), ((PQ (m - 1 + b) b * PQ (m - 1 + k + b) (k + b)).comp
        (ZX ^ s) * ZX ^ (2 * b)).coeff q) : HasSum (fun j : ℕ ↦ if k ≤ j then
      (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j m else 0)
      ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PX ^ (e r)) ^ 2) * PX ^ k * H) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  convert hasSum_coeff_choose_mul ε k n (hV_dvd · m) using 1; symm
  rw [← (show ((genFormal (fun j ↦ V j m) ((T 1 - LC (ε : ℤ) * T (-1)) ^ 2)).coeff n).coeff
      (2 * k : ℤ) = ∑ j ∈ Finset.Icc k n,
        (-(ε : ℤ)) ^ (j - k) * ((2 * j).choose (j - k) : ℤ) * (V j m).coeff n by
    simp only [genFormal, coeff_mk, laurent_coeff_sum, LaurentPolynomial.coeff_C_mul, coeff_Uε_pow,
      show Finset.Icc k n = (Finset.range (n + 1)).filter (k ≤ ·) by ext; simp; omega,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring)]
  rw [partGenFormal_eq ε m s V hV_zero hV_left hV_dvd hV_rec, mul_assoc _ (cauchyFormal m s _),
    (show (∏ r ∈ Finset.Icc 1 m, (1 - (ε : LPS) * LX ^ (s * (r - 1) + 1)) ^ 2) =
      PowerSeries.map LC (∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PX ^ (e r)) ^ 2) by
      simp only [map_prod, map_pow, map_sub, map_one, map_mul, map_intCast, map_X]
      exact Finset.prod_congr rfl fun r hr ↦ by rw [he r (Finset.mem_Icc.mp hr).1]),
    coeff_mul, laurent_coeff_sum, mul_assoc (∏ r ∈ Finset.Icc 1 m, _), coeff_mul]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [coeff_map, LaurentPolynomial.coeff_C_mul, coeff_cauchyFormal_mul_T_two_mul, coeff_X_pow_mul']
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [hH_zero rfl]; rcases eq_or_ne k 0 with rfl | hk0 <;>
      rcases eq_or_ne pq.2 0 with hq0 | hq0 <;> simp [coeff_one, *]
  · simp only [hm0, ↓reduceIte, hH_pos hm0]

/-- Formal truncated MacMahon binomial-inversion identity for $V_{k,m}^\pm(X)$. -/
theorem hasSum_choose_mul_vTruncSeries (ε : ℤˣ) (k m : ℕ) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * vTruncSeries ε j m else 0)
      ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ r) ^ 2) *
        PowerSeries.X ^ k * seriesHPowerSeries k m) :=
  hasSum_choose_mul_trunc_of_rec ε k m 1 (fun r ↦ r) (fun _ _ ↦ by omega) (vTruncSeries ε)
    (seriesHPowerSeries k m)
    (fun j ↦ by ext _; rcases j with _ | j <;> simp [vTruncCoeff_zero_mid, coeff_one])
    (fun _ ↦ by ext _; simp [vTruncCoeff_zero_left, coeff_one]) (X_pow_dvd_vTruncSeries ε)
    (fun k' m' ↦ by rw [one_mul]; exact vTruncSeries_succ_right ε k' m')
    (fun hm0 ↦ hm0 ▸ seriesHPowerSeries_zero_right k)
    (fun hm0 q ↦ by rw [seriesHPowerSeries_def]; simp [hm0])

/-- Formal truncated MacMahon binomial-inversion identity for $W_{k,m}^\pm(X)$. -/
theorem hasSum_choose_mul_wTruncSeries (ε : ℤˣ) (k m : ℕ) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * wTruncSeries ε j m else 0)
      ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ (2 * r - 1)) ^ 2) *
        PowerSeries.X ^ k * seriesHWPowerSeries k m) :=
  hasSum_choose_mul_trunc_of_rec ε k m 2 (fun r ↦ 2 * r - 1) (fun _ _ ↦ by omega) (wTruncSeries ε)
    (seriesHWPowerSeries k m)
    (fun j ↦ by ext _; rcases j with _ | j <;> simp [wTruncCoeff_zero_mid, coeff_one])
    (fun _ ↦ by ext _; simp [wTruncCoeff_zero_left, coeff_one]) (X_pow_dvd_wTruncSeries ε)
    (wTruncSeries_succ_right ε) (fun hm0 ↦ hm0 ▸ seriesHWPowerSeries_zero_right k)
    (fun hm0 q ↦ by rw [seriesHWPowerSeries_def]; simp [hm0])

private lemma coeff_mul_nonneg {F G : ℤ⟦X⟧} (hF : ∀ n, 0 ≤ F.coeff n) (hG : ∀ n, 0 ≤ G.coeff n)
    (n : ℕ) : 0 ≤ (F * G).coeff n := by
  rw [coeff_mul]; exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hF pq.1) (hG pq.2)
private lemma coeff_sum_choose_mul_neg_one_nonneg_aux (k m n : ℕ) (e : ℕ → ℕ)
    {V : ℕ → ℤ⟦X⟧} {H : ℤ⟦X⟧} (hV_dvd : ∀ j, PX ^ j ∣ V j) (hH_nn : ∀ t, 0 ≤ H.coeff t)
    (hsum : HasSum (fun j : ℕ ↦ if k ≤ j then
        (-(-1 : ℤˣ) : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0)
      ((∏ r ∈ Finset.Icc 1 m, (1 - ((-1 : ℤˣ) : ℤ⟦X⟧) * PX ^ (e r)) ^ 2) * PX ^ k * H)) :
    0 ≤ ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * (V j).coeff n := by
  have hfin := hasSum_coeff_choose_mul (-1) k n hV_dvd
  simp_rw [show ∀ j, (-((-1 : ℤˣ) : ℤ)) ^ (j - k) = 1 from fun _ ↦ by norm_num, one_mul]
    at hfin
  rw [← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hsum n).unique hfin, mul_assoc]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    sub_neg_eq_add]
  have hfac r v : 0 ≤ (1 + PX ^ (e r)).coeff v := by
    rw [map_add, coeff_one, PowerSeries.coeff_X_pow]; split_ifs <;> omega
  refine coeff_mul_nonneg (Finset.prod_induction _ (fun P : ℤ⟦X⟧ ↦ ∀ t, 0 ≤ P.coeff t)
    (fun _ _ ↦ coeff_mul_nonneg) (fun t ↦ by rw [coeff_one]; split_ifs <;> omega)
    fun r _ u ↦ by rw [sq]; exact coeff_mul_nonneg (hfac r) (hfac r) u)
    (coeff_mul_nonneg (fun t ↦ by rw [PowerSeries.coeff_X_pow]; split_ifs <;> omega) hH_nn) n

/-- Nonnegativity of $\sum_{j=k}^n \binom{2j}{j-k} v_{j,m}^-(n)$ for all $k,m,n$. -/
theorem coeff_sum_choose_mul_vTruncSeries_neg_one_nonneg (k m n : ℕ) :
    0 ≤ ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * vTruncCoeff (-1) j m n := by
  simpa only [coeff_vTruncSeries] using coeff_sum_choose_mul_neg_one_nonneg_aux k m n (fun r ↦ r)
    (fun j ↦ X_pow_dvd_vTruncSeries (-1) j m) (coeff_seriesHPowerSeries_nonneg k m)
    (hasSum_choose_mul_vTruncSeries (-1) k m)

/-- Nonnegativity of $\sum_{j=k}^n \binom{2j}{j-k} w_{j,m}^-(n)$ for all $k,m,n$. -/
theorem coeff_sum_choose_mul_wTruncSeries_neg_one_nonneg (k m n : ℕ) :
    0 ≤ ∑ j ∈ Finset.Icc k n, ((2 * j).choose (j - k) : ℤ) * wTruncCoeff (-1) j m n := by
  simpa only [coeff_wTruncSeries] using coeff_sum_choose_mul_neg_one_nonneg_aux k m n
    (fun r ↦ 2 * r - 1) (fun j ↦ X_pow_dvd_wTruncSeries (-1) j m)
    (coeff_seriesHWPowerSeries_nonneg k m) (hasSum_choose_mul_wTruncSeries (-1) k m)

end FormalTheorem1

/-! ### Analytic sharp radius and divergence counterexamples -/

section AnalyticTheorem1

open PowerSeries (coeff_C_mul coeff_X_pow_mul' coeff_mul)

/-- Equivalence between $4r < (1 - r)^2$ and $r < 3 - 2\sqrt{2}$ for $r < 1$. -/
theorem four_mul_lt_one_sub_sq_iff {r : ℝ} (hr1 : r < 1) :
    4 * r < (1 - r) ^ 2 ↔ r < 3 - 2 * Real.sqrt 2 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h := sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt 2) (by linarith : 0 ≤ 3 - r)
  exact ⟨fun _ ↦ by linarith [h.mp (by linarith)], fun _ ↦ by linarith [h.mpr (by linarith)]⟩

/-- Finite $q$-Pochhammer $(a q; q)_m = \prod_{r=1}^m (1 - a q^r)$ in any commutative ring. -/
theorem qPochhammer_mul_eq_prod {R : Type*} [CommRing R] (a q : R) (m : ℕ) :
    TauCeti.qPochhammer (a * q) q m = ∏ r ∈ Finset.Icc 1 m, (1 - a * q ^ r) := by
  induction m with | zero => simp | succ m ih =>
    rw [TauCeti.qPochhammer_succ, ih, Finset.prod_Icc_succ_top (by omega), pow_succ', mul_assoc]

/-- Finite $q$-Pochhammer $(a q; q^2)_m = \prod_{r=1}^m (1 - a q^{2r-1})$ in any ring. -/
theorem qPochhammer_mul_sq_eq_prod {R : Type*} [CommRing R] (a q : R) (m : ℕ) :
    TauCeti.qPochhammer (a * q) (q ^ 2) m = ∏ r ∈ Finset.Icc 1 m, (1 - a * q ^ (2 * r - 1)) := by
  induction m with | zero => simp | succ m ih =>
    rw [TauCeti.qPochhammer_succ, ih, Finset.prod_Icc_succ_top (by omega),
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, ← pow_mul, pow_succ]; ring

private lemma abs_sum_unit_pow_le {j : ℕ} (ε : ℤˣ) (s : Finset ((Fin j → ℕ) × (Fin j → ℕ))) :
    |∑ p ∈ s, (ε : ℤ) ^ ((∑ i, p.2 i) + j) * ∏ i, (p.2 i : ℤ)| ≤
      ∑ p ∈ s, (1 : ℤ) ^ ((∑ i, p.2 i) + j) * ∏ i, (p.2 i : ℤ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
    have hε : |(ε : ℤ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    simp [abs_mul, abs_pow, hε,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Int.natCast_nonneg _)])

private lemma summable_four_pow_trunc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrad : 4 * r < (1 - r) ^ 2) (s : ℕ) (V : ℕ → ℕ → ℝ) (hV0 : ∀ j, V j 0 = if j = 0 then 1 else 0)
    (hVrec : ∀ m j, V j (m + 1) = ∑ i ∈ Finset.range (j + 1), V i m * (r ^ (s * m + 1) /
      (1 - r ^ (s * m + 1)) ^ 2) ^ (j - i)) (m : ℕ) : Summable fun j : ℕ ↦ (4 : ℝ) ^ j * V j m := by
  let c m : ℝ := 4 * (r ^ (s * m + 1) / (1 - r ^ (s * m + 1)) ^ 2)
  have hc m : 0 ≤ c m ∧ c m < 1 := by
    have hrt1 : r ^ (s * m + 1) ≤ r := by
      simpa using pow_le_pow_of_le_one hr0 hr1.le (by omega : 1 ≤ s * m + 1)
    have hden1 : 0 < 1 - r := sub_pos.mpr hr1
    have hdiv := div_le_div₀ (by positivity) hrt1 (sq_pos_of_pos hden1)
      (pow_le_pow_left₀ hden1.le (sub_le_sub_left hrt1 1) 2)
    have hlt1 : 4 * (r / (1 - r) ^ 2) < 1 :=
      ((div_lt_one (sq_pos_of_pos hden1)).mpr hrad).trans_eq' (by ring)
    exact ⟨by positivity, by dsimp only [c]; linarith⟩
  suffices ∀ m', (∀ j, 0 ≤ (4 : ℝ) ^ j * V j m') ∧ Summable fun j ↦ (4 : ℝ) ^ j * V j m' from
    (this m).2
  intro m'; induction m' with
  | zero => exact ⟨fun j ↦ by rw [hV0]; split_ifs <;> positivity, summable_of_ne_finset_zero
      (s := {0}) fun j hj ↦ by simp [hV0, show j ≠ 0 from by simpa using hj]⟩
  | succ m' ih =>
    have hrec j : (4 : ℝ) ^ j * V j (m' + 1) =
        ∑ i ∈ Finset.range (j + 1), ((4 : ℝ) ^ i * V i m') * c m' ^ (j - i) := by
      rw [hVrec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [mul_pow, show (4 : ℝ) ^ j = 4 ^ i * 4 ^ (j - i) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]]; ring
    have hcs := summable_geometric_of_lt_one (hc m').1 (hc m').2
    exact ⟨fun j ↦ (hrec j).symm ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih.1 i)
      (pow_nonneg (hc m').1 _), (summable_sum_mul_antidiagonal_of_summable_norm'
      (ih.2.congr fun i ↦ (Real.norm_of_nonneg (ih.1 i)).symm) ih.2 (hcs.congr fun n ↦
      (Real.norm_of_nonneg (pow_nonneg (hc m').1 n)).symm) hcs).congr fun j ↦ by
      rw [hrec]; exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i d ↦ (4 : ℝ) ^ i * V i m' * c m' ^ d) j⟩

private lemma choose_le_four_pow (j l : ℕ) : ((2 * j).choose l : ℝ) ≤ 4 ^ j := by
  by_cases hlj : l ≤ 2 * j
  · exact_mod_cast (Nat.sum_range_choose (2 * j) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (by rw [pow_mul]; norm_num)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]; positivity

private lemma hasEvalAt_qPochhammer_prod {𝕜 : Type*} [NormedField 𝕜] (ε : ℤˣ) (m : ℕ) (e : ℕ → ℕ)
    {q Pval : 𝕜} (hP : (∏ r ∈ Finset.Icc 1 m, (1 - (ε : 𝕜) * q ^ (e r)) ^ 2) = Pval) :
    HasEvalAt (∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ (e r)) ^ 2) q Pval := by
  rw [← hP]; refine HasEvalAt.finset_prod _ fun r _ ↦ HasEvalAt.pow ((HasEvalAt.one q).sub ?_) 2
  simpa [Algebra.smul_def] using HasEvalAt.int_smul (ε : ℤ) (HasEvalAt.X_pow (e r) q)

private lemma hasSum_choose_mul_macMahon_aux {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (k m s : ℕ) (e : ℕ → ℕ) {q Pval Hval : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) (V V_one : ℕ → ℤ⟦X⟧) (v_eval : ℕ → 𝕜) (V1 : ℕ → ℕ → ℝ)
    (H_ser : ℤ⟦X⟧) (habs : ∀ j n, |(V j).coeff n| ≤ (V_one j).coeff n)
    (hV_eval : ∀ j, HasEvalAt (V j) q (v_eval j)) (hV_one : ∀ j, HasEvalAt (V_one j) ‖q‖ (V1 j m))
    (hV1_0 : ∀ j, V1 j 0 = if j = 0 then 1 else 0) (hV1_rec : ∀ m' j, V1 j (m' + 1) = ∑ i ∈
      Finset.range (j + 1), V1 i m' * (‖q‖ ^ (s * m' + 1) / (1 - ‖q‖ ^ (s * m' + 1)) ^ 2) ^
      (j - i)) (hP : (∏ r ∈ Finset.Icc 1 m, (1 - (ε : 𝕜) * q ^ (e r)) ^ 2) = Pval)
    (hH : HasEvalAt H_ser q Hval) (hformal : HasSum (fun j : ℕ ↦ if k ≤ j then (-ε : ℤ⟦X⟧) ^
      (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0) ((∏ r ∈ Finset.Icc 1 m,
      (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ (e r)) ^ 2) * PowerSeries.X ^ k * H_ser)) :
    HasSum (fun j : ℕ ↦ if k ≤ j then (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) *
      v_eval j else 0) (Pval * q ^ k * Hval) := by
  let f j : ℤ⟦X⟧ := if k ≤ j then
    (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0
  have hnn (p : ℕ × ℕ) : 0 ≤ (4 : ℝ) ^ p.1 * (((V_one p.1).coeff p.2 : ℝ) * ‖q‖ ^ p.2) :=
    mul_nonneg (by positivity) (mul_nonneg
      (by exact_mod_cast (abs_nonneg _).trans (habs p.1 p.2)) (pow_nonneg (norm_nonneg q) p.2))
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖ := by
    refine ((summable_prod_of_nonneg hnn).mpr ⟨fun j ↦ (hV_one j).summable.mul_left ((4 : ℝ) ^ j),
      (summable_four_pow_trunc (norm_nonneg q) hq hq_rad s V1 hV1_0 hV1_rec m).congr fun j ↦ by
        dsimp only; rw [tsum_mul_left, (hV_one j).tsum_eq]⟩).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun p ↦ ?_
    dsimp only [f]; by_cases hkp : k ≤ p.1
    · simp only [hkp, ↓reduceIte, ps_neg_unit_pow_mul_nat, coeff_C_mul, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_natCast, norm_mul, norm_pow, norm_neg, norm_unit_intCast, one_pow,
        one_mul]
      have hch : ‖((2 * p.1).choose (p.1 - k) : 𝕜)‖ ≤ 4 ^ p.1 :=
        (Nat.norm_cast_le (α := 𝕜) ((2 * p.1).choose (p.1 - k))).trans
          (by rw [norm_one, mul_one]; exact choose_le_four_pow p.1 (p.1 - k))
      have hvn : ‖((V p.1).coeff p.2 : 𝕜)‖ ≤ ((V_one p.1).coeff p.2 : ℝ) :=
        (norm_intCast_le_abs' ((V p.1).coeff p.2)).trans (by exact_mod_cast habs p.1 p.2)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hch hvn (norm_nonneg _) (by positivity))
        (pow_nonneg (norm_nonneg q) p.2)).trans_eq (by ring)
    · simp only [hkp, ↓reduceIte, map_zero, Int.cast_zero, zero_mul, norm_zero]; exact hnn p
  obtain ⟨_, _, hrow⟩ := hasSum_eval_intPowerSeries_of_hasSum hformal hsum
  rw [(((hasEvalAt_qPochhammer_prod ε m e hP).mul (HasEvalAt.X_pow k q)).mul hH).tsum_eq] at hrow
  refine hrow.congr_fun fun j ↦ ?_; by_cases hkj : k ≤ j; swap; · simp [hkj]
  simp only [hkj, ↓reduceIte, ps_neg_unit_pow_mul_nat, coeff_C_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_natCast]; simp_rw [mul_assoc]
  rw [tsum_mul_left, tsum_mul_left, (hV_eval j).tsum_eq, ← mul_assoc]

/-- Analytic binomial inversion (`HasSum`) for $V_{j,m}^\pm(q)$ on the sharp radius. -/
theorem hasSum_choose_mul_macMahonVTrunc {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonVTrunc ε j m q else 0)
      (TauCeti.qPochhammer ((ε : 𝕜) * q) q m ^ 2 * q ^ k * seriesH k m q (q ^ 2)) :=
  hasSum_choose_mul_macMahon_aux ε k m 1 (fun r ↦ r) hq hq_rad (vTruncSeries ε · m)
    (vTruncSeries 1 · m) (macMahonVTrunc ε · m q) (macMahonVTrunc 1 · · ‖q‖)
    (seriesHPowerSeries k m)
    (fun j n ↦ by simp only [coeff_vTruncSeries, vTruncCoeff_def]; exact abs_sum_unit_pow_le ε _)
    (hasEvalAt_vTruncSeries ε · m hq) (fun j ↦ hasEvalAt_vTruncSeries 1 j m
      (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq)) (macMahonVTrunc_zero_right 1 · ‖q‖)
    (fun m' j ↦ by rw [macMahonVTrunc_succ_right, one_mul]; simp [Units.val_one])
    (by rw [Finset.prod_pow, qPochhammer_mul_eq_prod])
    ⟨summable_norm_seriesHPowerSeries k m hq, hasSum_seriesHPowerSeries k m hq⟩
    (hasSum_choose_mul_vTruncSeries ε k m)

/-- Analytic binomial inversion (`tsum`) for $V_{j,m}^\pm(q)$ on the sharp radius. -/
theorem tsum_choose_mul_macMahonVTrunc {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonVTrunc ε j m q else 0) =
      TauCeti.qPochhammer ((ε : 𝕜) * q) q m ^ 2 * q ^ k * seriesH k m q (q ^ 2) :=
  (hasSum_choose_mul_macMahonVTrunc ε k m hq hq_rad).tsum_eq

/-- Analytic binomial inversion (`HasSum`) for $W_{j,m}^\pm(q)$ on the sharp radius. -/
theorem hasSum_choose_mul_macMahonWTrunc {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonWTrunc ε j m q else 0)
      (TauCeti.qPochhammer ((ε : 𝕜) * q) (q ^ 2) m ^ 2 * q ^ k * seriesH k m (q ^ 2) (q ^ 2)) :=
  hasSum_choose_mul_macMahon_aux ε k m 2 (fun r ↦ 2 * r - 1) hq hq_rad (wTruncSeries ε · m)
    (wTruncSeries 1 · m) (macMahonWTrunc ε · m q) (macMahonWTrunc 1 · · ‖q‖)
    (seriesHWPowerSeries k m)
    (fun j n ↦ by simp only [coeff_wTruncSeries, wTruncCoeff_def]; exact abs_sum_unit_pow_le ε _)
    (hasEvalAt_wTruncSeries ε · m hq) (fun j ↦ hasEvalAt_wTruncSeries 1 j m
      (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq)) (macMahonWTrunc_zero_right 1 · ‖q‖)
    (fun m' j ↦ by rw [macMahonWTrunc_succ_right]; simp [Units.val_one])
    (by rw [Finset.prod_pow, qPochhammer_mul_sq_eq_prod])
    ⟨summable_norm_seriesHWPowerSeries k m hq, hasSum_seriesHWPowerSeries k m hq⟩
    (hasSum_choose_mul_wTruncSeries ε k m)

/-- Analytic binomial inversion (`tsum`) for $W_{j,m}^\pm(q)$ on the sharp radius. -/
theorem tsum_choose_mul_macMahonWTrunc {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonWTrunc ε j m q else 0) =
      TauCeti.qPochhammer ((ε : 𝕜) * q) (q ^ 2) m ^ 2 * q ^ k * seriesH k m (q ^ 2) (q ^ 2) :=
  (hasSum_choose_mul_macMahonWTrunc ε k m hq hq_rad).tsum_eq

private lemma truncWeaklyIncFinset_one_right (j : ℕ) :
    truncWeaklyIncFinset j 1 = {fun _ : Fin j ↦ 1} := by
  ext f; simp only [mem_truncWeaklyIncFinset, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ funext fun i ↦ by have := h i; omega,
    fun h ↦ h ▸ ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩⟩

private lemma ce_trunc_half {sgn a base r0 : ℝ} (hsgn : ‖sgn‖ = 1) (hb : ‖base‖ < 1)
    (hr20 : 0 ≤ r0 ^ 2) (hr21 : r0 ^ 2 < 1) {V : ℕ → ℝ} (hV : ∀ j, ‖V j‖ = 2 ^ j)
    (ha : 1 - a ≠ 0) : ¬ Summable (fun j : ℕ ↦ sgn ^ j * ((2 * j).choose j : ℝ) * V j) ∧
      (∑' j : ℕ, sgn ^ j * ((2 * j).choose j : ℝ) * V j) ≠
        qPochhammer a base 1 ^ 2 * r0 ^ 0 * seriesH 0 1 base (r0 ^ 2) := by
  have hns : ¬ Summable (fun j : ℕ ↦ sgn ^ j * ((2 * j).choose j : ℝ) * V j) := fun hs ↦ by
    have hge j : 1 ≤ ‖sgn ^ j * ((2 * j).choose j : ℝ) * V j‖ := by
      rw [norm_mul, norm_mul, norm_pow, hsgn, one_pow, one_mul,
        Real.norm_of_nonneg (Nat.cast_nonneg _), hV j]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j))
        (one_le_pow₀ (by norm_num))
    linarith [ge_of_tendsto (by simpa using hs.tendsto_atTop_zero.norm)
      (Filter.Eventually.of_forall hge)]
  have hH : seriesH 0 1 base (r0 ^ 2) = (1 - r0 ^ 2)⁻¹ := by
    rw [seriesH_eq_tsum_qBinomInt 0 le_rfl hb]
    simpa [qBinomInt_natCast] using tsum_geometric_of_lt_one hr20 hr21
  rw [tsum_eq_zero_of_not_summable hns, TauCeti.qPochhammer_one, pow_zero, mul_one, hH]
  exact ⟨hns, Ne.symm <| mul_ne_zero (pow_ne_zero 2 ha) (inv_ne_zero (sub_ne_zero.mpr hr21.ne'))⟩

/-- Counterexample showing $V_{j,1}^+(1/2) = 2^j$ diverges despite $\lVert 1/2 \rVert < 1$. -/
theorem theorem1_v_not_summable_at_half : ‖(1 / 2 : ℝ)‖ < 1 ∧ ¬ Summable (fun j : ℕ ↦
      (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonVTrunc 1 j 1 (1 / 2 : ℝ)) ∧
    (∑' j : ℕ, (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonVTrunc 1 j 1 (1 / 2 : ℝ)) ≠
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2 : ℝ) 1 ^ 2 * (1 / 2 : ℝ) ^ 0 *
        seriesH 0 1 (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) :=
  ⟨by norm_num, ce_trunc_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j ↦ by
    rw [macMahonVTrunc_def, truncWeaklyIncFinset_one_right, Finset.sum_singleton, Finset.prod_const,
      Finset.card_fin]; norm_num) (by norm_num)⟩

/-- Counterexample showing $W_{j,1}^+(1/2) = 2^j$ diverges despite $\lVert 1/2 \rVert < 1$. -/
theorem theorem1_w_not_summable_at_half : ‖(1 / 2 : ℝ)‖ < 1 ∧ ¬ Summable (fun j : ℕ ↦
      (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonWTrunc 1 j 1 (1 / 2 : ℝ)) ∧
    (∑' j : ℕ, (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonWTrunc 1 j 1 (1 / 2 : ℝ)) ≠
      TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) 1 ^ 2 * (1 / 2 : ℝ) ^ 0 *
        seriesH 0 1 ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) :=
  ⟨by norm_num, ce_trunc_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j ↦ by
    rw [macMahonWTrunc_def, truncWeaklyIncFinset_one_right, Finset.sum_singleton, Finset.prod_const,
      Finset.card_fin]; norm_num) (by norm_num)⟩

/-- Counterexample showing $V_{j,1}^-(-1/2) = (-2)^j$ diverges for $\lVert -1/2 \rVert < 1$. -/
theorem theorem1_v_neg_not_summable_at_neg_half : ‖(-1 / 2 : ℝ)‖ < 1 ∧ ¬ Summable (fun j : ℕ ↦
      (1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonVTrunc (-1) j 1 (-1 / 2 : ℝ)) ∧
    (∑' j : ℕ, (1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonVTrunc (-1) j 1 (-1 / 2 : ℝ)) ≠
      TauCeti.qPochhammer (((-1 : ℤˣ) : ℝ) * (-1 / 2 : ℝ)) (-1 / 2 : ℝ) 1 ^ 2 *
        (-1 / 2 : ℝ) ^ 0 * seriesH 0 1 (-1 / 2 : ℝ) ((-1 / 2 : ℝ) ^ 2) :=
  ⟨by norm_num, ce_trunc_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j ↦ by
    rw [macMahonVTrunc_def, truncWeaklyIncFinset_one_right, Finset.sum_singleton, Finset.prod_const,
      Finset.card_fin]; norm_num [abs_pow]) (by norm_num)⟩

end AnalyticTheorem1

/-! ### Formal and analytic inverse identities on the full open unit disk -/

section Theorem2

open PowerSeries (coeff_C_mul coeff_X_pow_mul' coeff_mul)

private lemma invCoeffB_truncRhs (ε : ℤˣ) (j : ℕ) {V R : ℕ → ℤ⟦X⟧}
    (hV : ∀ k, (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ V k) (hsum : ∀ k, HasSum (fun t : ℕ ↦ if k ≤ t then
      (-ε : ℤ⟦X⟧) ^ (t - k) * ((2 * t).choose (t - k) : ℤ⟦X⟧) * V t else 0) (R k)) :
    HasSum (fun k : ℕ ↦ if j ≤ k then
      (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) * R k else 0) (V j) :=
  ((macMahonInversion_series_int (sgn := (ε : ℤ)) hV fun k ↦ (hsum k).congr_fun fun t ↦ by
    by_cases h : k ≤ t <;> simp [h]).2 j).congr_fun fun k ↦ by by_cases h : j ≤ k <;> simp [h]

/-- Formal Chebyshev–Catalan inverse (`HasSum`) for $V_{j,m}^\pm(X)$. -/
theorem hasSum_invCoeffB_mul_vTruncRhs_series (ε : ℤˣ) (j m : ℕ) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
        ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ r) ^ 2) *
          PowerSeries.X ^ k * seriesHPowerSeries k m) else 0) (vTruncSeries ε j m) :=
  invCoeffB_truncRhs ε j (X_pow_dvd_vTruncSeries ε · m) (hasSum_choose_mul_vTruncSeries ε · m)

/-- Formal Chebyshev–Catalan inverse (`tsum`) for $V_{j,m}^\pm(X)$. -/
theorem vTruncSeries_eq_tsum_invCoeffB (ε : ℤˣ) (j m : ℕ) :
    vTruncSeries ε j m = ∑' k : ℕ, if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
      ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ r) ^ 2) *
        PowerSeries.X ^ k * seriesHPowerSeries k m) else 0 :=
  (hasSum_invCoeffB_mul_vTruncRhs_series ε j m).tsum_eq.symm

/-- Formal Chebyshev–Catalan inverse (`HasSum`) for $W_{j,m}^\pm(X)$. -/
theorem hasSum_invCoeffB_mul_wTruncRhs_series (ε : ℤˣ) (j m : ℕ) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
        ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ (2 * r - 1)) ^ 2) *
          PowerSeries.X ^ k * seriesHWPowerSeries k m) else 0) (wTruncSeries ε j m) :=
  invCoeffB_truncRhs ε j (X_pow_dvd_wTruncSeries ε · m) (hasSum_choose_mul_wTruncSeries ε · m)

/-- Formal Chebyshev–Catalan inverse (`tsum`) for $W_{j,m}^\pm(X)$. -/
theorem wTruncSeries_eq_tsum_invCoeffB (ε : ℤˣ) (j m : ℕ) :
    wTruncSeries ε j m = ∑' k : ℕ, if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
      ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ (2 * r - 1)) ^ 2) *
        PowerSeries.X ^ k * seriesHWPowerSeries k m) else 0 :=
  (hasSum_invCoeffB_mul_wTruncRhs_series ε j m).tsum_eq.symm

private lemma summable_prod_invCoeffB_mul_eval {𝕜 : Type*} [NormedField 𝕜] (ε : ℤˣ) (j : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) {Q : ℤ⟦X⟧} {Qval : 𝕜} (hQ : HasEvalAt Q q Qval) {H : ℕ → ℤ⟦X⟧}
    {hval : ℕ → 𝕜} (hH : ∀ k, HasEvalAt (H k) q (hval k)) (hH_bdd : ∃ B ≥ (0 : ℝ), ∀ k : ℕ,
      (∑' n : ℕ, ‖((H k).coeff n : 𝕜) * q ^ n‖) ≤ B) :
    let f : ℕ → ℤ⟦X⟧ := fun k ↦ if j ≤ k then
      (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) * (Q * PowerSeries.X ^ k * H k) else 0
    Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖ := by
  intro f; obtain ⟨B, _, hB⟩ := hH_bdd
  have hf_sm k : Summable fun n : ℕ ↦ ‖((f k).coeff n : 𝕜) * q ^ n‖ := by
    by_cases hjk : j ≤ k
    · simpa only [f, hjk, ↓reduceIte, ps_unit_pow_mul_nat, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast] using ((HasEvalAt.const ((ε : ℤ) ^ (k - j) * (invCoeffB k j : ℤ))
        q).mul ((hQ.mul (HasEvalAt.X_pow k q)).mul (hH k))).1
    · simp [f, hjk]
  refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hf_sm,
    ((summable_norm_invCoeffB_mul_pow j hq).mul_right ((∑' n, ‖(Q.coeff n : 𝕜) * q ^ n‖) *
      B)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_⟩
  by_cases hjk : j ≤ k; swap
  · rw [show (∑' n : ℕ, ‖((f k).coeff n : 𝕜) * q ^ n‖) = 0 by simp [f, hjk]]; positivity
  have hfk : f k = PowerSeries.C ((ε : ℤ) ^ (k - j) * (invCoeffB k j : ℤ)) *
      (PowerSeries.X ^ k * (Q * H k)) := by
    dsimp only [f]; simp only [hjk, ↓reduceIte, ps_unit_pow_mul_nat]; ring
  have hsm := summable_sum_mul_antidiagonal_of_summable_norm'
    hQ.1.norm hQ.1 (hH k).1.norm (hH k).1
  rw [← (hf_sm k).sum_add_tsum_nat_add k, Finset.sum_eq_zero fun i hi ↦ by
    simp only [hfk, coeff_C_mul, coeff_X_pow_mul', not_le.mpr (Finset.mem_range.mp hi),
      ↓reduceIte, mul_zero, Int.cast_zero, zero_mul, norm_zero], zero_add]
  refine ((((summable_nat_add_iff k).mpr (hf_sm k)).tsum_le_tsum (fun d ↦ ?_)
    (hsm.mul_left _)).trans_eq (by rw [tsum_mul_left,
      ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm'
        hQ.1.norm hQ.1 (hH k).1.norm (hH k).1])).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hB k) (tsum_nonneg fun _ ↦ norm_nonneg _)) (norm_nonneg _))
  rw [hfk, coeff_C_mul, coeff_X_pow_mul']
  simp only [Nat.le_add_left, ↓reduceIte, add_tsub_cancel_right, coeff_mul, Int.cast_mul,
    Int.cast_sum, Finset.mul_sum, Finset.sum_mul, norm_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab hab ↦ ?_)
  rw [show q ^ (d + k) = q ^ k * (q ^ ab.1 * q ^ ab.2) by
    rw [← pow_add, ← pow_add, Finset.mem_antidiagonal.mp hab, add_comm d k]]
  simp only [Int.cast_pow, Int.cast_natCast, norm_mul, norm_pow, norm_unit_intCast, one_pow,
    one_mul]; exact le_of_eq (by ring)

private lemma hasSum_theorem2_analytic_aux {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q base : 𝕜} (hq : ‖q‖ < 1) (e : ℕ → ℕ) (he : (∏ r ∈ Finset.Icc 1 m,
      (1 - (ε : 𝕜) * q ^ (e r)) ^ 2) = qPochhammer ((ε : 𝕜) * q) base m ^ 2) {H : ℕ → ℤ⟦X⟧}
    {hval : ℕ → 𝕜} (hH : ∀ k, HasEvalAt (H k) q (hval k)) (hH_bdd : ∃ B ≥ (0 : ℝ), ∀ k : ℕ,
      (∑' n : ℕ, ‖((H k).coeff n : 𝕜) * q ^ n‖) ≤ B) {V : ℤ⟦X⟧} {vval : 𝕜}
    (hV : HasEvalAt V q vval) (hformal : HasSum (fun k : ℕ ↦ if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) *
      (invCoeffB k j : ℤ⟦X⟧) * ((∏ r ∈ Finset.Icc 1 m, (1 - (ε : ℤ⟦X⟧) *
      PowerSeries.X ^ (e r)) ^ 2) * PowerSeries.X ^ k * H k) else 0) V) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
      (qPochhammer ((ε : 𝕜) * q) base m ^ 2 * q ^ k * hval k) else 0) vval := by
  have hQ := hasEvalAt_qPochhammer_prod ε m e he
  obtain ⟨_, _, hrow⟩ := hasSum_eval_intPowerSeries_of_hasSum hformal
    (summable_prod_invCoeffB_mul_eval ε j hq hQ hH hH_bdd)
  rw [hV.tsum_eq] at hrow; refine hrow.congr_fun fun k ↦ ?_
  by_cases hjk : j ≤ k; swap; · simp [hjk]
  simp only [hjk, ↓reduceIte, ps_unit_pow_mul_nat, coeff_C_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast]; simp_rw [mul_assoc]
  rw [tsum_mul_left, tsum_mul_left, (hQ.mul ((HasEvalAt.X_pow k q).mul (hH k))).tsum_eq]

private lemma eq_tsum_invCoeffB_pair {𝕜 : Type*} [NormedField 𝕜] (ε : ℤˣ) {q base v : 𝕜}
    (hq : ‖q‖ < 1) (hb : ‖base‖ ≤ 1) (m j : ℕ) (hval : ℕ → 𝕜) (h : HasSum (fun k : ℕ ↦
      if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
        (qPochhammer ((ε : 𝕜) * q) base m ^ 2 * q ^ k * hval k) else 0) v) :
    (v = qPochhammer ((ε : 𝕜) * q) base m ^ 2 * ∑' k : ℕ, if j ≤ k then
      (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * (q ^ k * hval k) else 0) ∧
    (v = qPochhammer ((ε : 𝕜) * q) base m ^ 2 * ∑' k : {k : ℕ // j ≤ k},
      (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * (q ^ (k : ℕ) * hval k)) := by
  set P := qPochhammer ((ε : 𝕜) * q) base m ^ 2
  have hP0 : P ≠ 0 := pow_ne_zero 2 <| TauCeti.qPochhammer_ne_zero_iff.mpr fun r _ heq ↦
    ((show ‖(ε : 𝕜) * q * base ^ r‖ < 1 by
      rw [norm_mul, norm_mul, norm_pow, norm_unit_intCast, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg base) hb)).trans_lt
        hq).ne) (by rw [heq, norm_one])
  have hnat : v = P * ∑' k : ℕ, if j ≤ k then
      (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * (q ^ k * hval k) else 0 := by
    rw [← h.tsum_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by split_ifs <;> ring
  exact ⟨hnat, hnat.trans <| congrArg (P * ·) ((((Subtype.val_injective (p := fun k : ℕ ↦
    j ≤ k)).hasSum_iff fun k hk ↦ by simp [show ¬ j ≤ k from fun hjk ↦ hk ⟨⟨k, hjk⟩, rfl⟩]).mpr
    ((h.summable.mul_left P⁻¹).congr fun k ↦ by
      split_ifs <;> [field_simp [hP0]; simp]).hasSum).congr_fun fun k ↦ by simp [k.2]).tsum_eq.symm⟩

/-- Analytic Chebyshev–Catalan inverse (`HasSum`) for $V_{j,m}^\pm(q)$, $\lVert q \rVert < 1$. -/
theorem hasSum_invCoeffB_mul_seriesH {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
        (TauCeti.qPochhammer ((ε : 𝕜) * q) q m ^ 2 * q ^ k * seriesH k m q (q ^ 2)) else 0)
      (macMahonVTrunc ε j m q) :=
  have ⟨B, hB0, hB⟩ := tsum_norm_seriesHPowerSeries_le (𝕜 := 𝕜) hq
  hasSum_theorem2_analytic_aux ε j m hq (fun r ↦ r) (by rw [Finset.prod_pow,
    qPochhammer_mul_eq_prod]) (fun k ↦ ⟨summable_norm_seriesHPowerSeries k m hq,
    hasSum_seriesHPowerSeries k m hq⟩) ⟨B, hB0, fun k ↦ hB k m⟩
    (hasEvalAt_vTruncSeries ε j m hq) (hasSum_invCoeffB_mul_vTruncRhs_series ε j m)

/-- Analytic Chebyshev–Catalan inverse (`ℕ`-`tsum`) for $V_{j,m}^\pm(q)$. -/
theorem macMahonVTrunc_eq_tsum_nat_invCoeffB {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonVTrunc ε j m q = TauCeti.qPochhammer ((ε : 𝕜) * q) q m ^ 2 * ∑' k : ℕ,
      if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * (q ^ k * seriesH k m q (q ^ 2))
      else 0 :=
  (eq_tsum_invCoeffB_pair ε hq hq.le m j _ (hasSum_invCoeffB_mul_seriesH ε j m hq)).1

/-- Analytic Chebyshev–Catalan inverse (`tsum`) for $V_{j,m}^\pm(q)$ on $\lVert q \rVert < 1$. -/
theorem macMahonVTrunc_eq_tsum_invCoeffB {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonVTrunc ε j m q = TauCeti.qPochhammer ((ε : 𝕜) * q) q m ^ 2 *
      ∑' k : {k : ℕ // j ≤ k}, (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) *
        (q ^ (k : ℕ) * seriesH (k : ℕ) m q (q ^ 2)) :=
  (eq_tsum_invCoeffB_pair ε hq hq.le m j _ (hasSum_invCoeffB_mul_seriesH ε j m hq)).2

/-- Analytic Chebyshev–Catalan inverse (`HasSum`) for $W_{j,m}^\pm(q)$, $\lVert q \rVert < 1$. -/
theorem hasSum_invCoeffB_mul_seriesHW {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
        (TauCeti.qPochhammer ((ε : 𝕜) * q) (q ^ 2) m ^ 2 * q ^ k * seriesH k m (q ^ 2) (q ^ 2))
      else 0) (macMahonWTrunc ε j m q) :=
  have ⟨B, hB0, hB⟩ := tsum_norm_seriesHWPowerSeries_le (𝕜 := 𝕜) hq
  hasSum_theorem2_analytic_aux ε j m hq (fun r ↦ 2 * r - 1) (by rw [Finset.prod_pow,
    qPochhammer_mul_sq_eq_prod]) (fun k ↦ ⟨summable_norm_seriesHWPowerSeries k m hq,
    hasSum_seriesHWPowerSeries k m hq⟩) ⟨B, hB0, fun k ↦ hB k m⟩
    (hasEvalAt_wTruncSeries ε j m hq) (hasSum_invCoeffB_mul_wTruncRhs_series ε j m)

/-- Analytic Chebyshev–Catalan inverse (`ℕ`-`tsum`) for $W_{j,m}^\pm(q)$. -/
theorem macMahonWTrunc_eq_tsum_nat_invCoeffB {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonWTrunc ε j m q = TauCeti.qPochhammer ((ε : 𝕜) * q) (q ^ 2) m ^ 2 * ∑' k : ℕ,
      if j ≤ k then
        (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * (q ^ k * seriesH k m (q ^ 2) (q ^ 2))
      else 0 :=
  (eq_tsum_invCoeffB_pair ε hq (norm_pow q 2 ▸ pow_le_one₀ (norm_nonneg q) hq.le) m j _
    (hasSum_invCoeffB_mul_seriesHW ε j m hq)).1

/-- Analytic Chebyshev–Catalan inverse (`tsum`) for $W_{j,m}^\pm(q)$ on $\lVert q \rVert < 1$. -/
theorem macMahonWTrunc_eq_tsum_invCoeffB {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (j m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonWTrunc ε j m q = TauCeti.qPochhammer ((ε : 𝕜) * q) (q ^ 2) m ^ 2 *
      ∑' k : {k : ℕ // j ≤ k}, (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) *
        (q ^ (k : ℕ) * seriesH (k : ℕ) m (q ^ 2) (q ^ 2)) :=
  (eq_tsum_invCoeffB_pair ε hq (norm_pow q 2 ▸ pow_le_one₀ (norm_nonneg q) hq.le) m j _
    (hasSum_invCoeffB_mul_seriesHW ε j m hq)).2

end Theorem2

end Papers.arxiv_2512_00978
