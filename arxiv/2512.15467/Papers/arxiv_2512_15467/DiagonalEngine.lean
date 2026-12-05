module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.FiniteDimCompression
public import Papers.arxiv_2512_15467.BlaschkeDiagonal

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Abstract Continuous Orthonormal Diagonalization Engine

Reusable inductive engine for rank-one quadratic-form refinement, exact unit-vector perturbation,
and continuous orthonormal-basis diagonalization of continuous operator families on `[0, 1]` for
Vladimir Müller and Yuri Tomilov, *On regularity of compressions and diagonals of operator
functions* (`arXiv:2512.15467`, `continuous_parameter22.tex`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».twoVal`, `Papers.«arxiv-2512.15467».twoVal_zero`,
  `Papers.«arxiv-2512.15467».twoVal_two_pow_mul_odd`
- `Papers.«arxiv-2512.15467».isClosed_span_singleton_sup_of_isClosed`
- `Papers.«arxiv-2512.15467».approx_unit_diagonal_of_realize`,
  `Papers.«arxiv-2512.15467».exact_unit_diagonal_of_realize`
- `Papers.«arxiv-2512.15467».continuous_orthonormal_diagonal_of_local`

## Source correspondence

- `continuous_parameter22.tex`: Section 6 (`\label{6.1}`,
  `lines 1561–1665`; `\label{T12}`, `lines 1671–1706`; `\label{diagonal_intro}` proof,
  `lines 1713–1948`) and Section 7 (`\label{diagonalself}`, `lines 2131–2146`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2512_15467

section DyadicValuation

/-- The 2-adic valuation `r` of a natural number (`0` at `0`, and exponent of `2` in `n > 0`). -/
def twoVal : ℕ → ℕ | 0 => 0 | n + 1 => if (n + 1) % 2 = 0 then twoVal ((n + 1) / 2) + 1 else 0

/-- `twoVal` vanishes at `0`. -/
@[simp] theorem twoVal_zero : twoVal 0 = 0 := by rw [twoVal]

/-- On any positive integer `2 ^ m * (2 * i + 1)`, `twoVal` recovers the exponent `m`. -/
@[simp] theorem twoVal_two_pow_mul_odd (m i : ℕ) : twoVal (2 ^ m * (2 * i + 1)) = m := by
  induction m with
  | zero => simp [twoVal, Nat.add_mod]
  | succ m ih =>
    set q := 2 ^ m * (2 * i + 1)
    have hq : 0 < q := Nat.mul_pos (Nat.two_pow_pos m) (Nat.succ_pos _)
    rw [show 2 ^ (m + 1) * (2 * i + 1) = (2 * q - 1) + 1 by rw [pow_succ', mul_assoc]; omega,
      twoVal]
    simp [show (2 * q - 1 + 1) % 2 = 0 by omega, show (2 * q - 1 + 1) / 2 = q by omega, ih]

private noncomputable def diagEtaSeq (η : ℝ) (k : ℕ) : ℝ := η / Real.sqrt (k + 1)
private lemma diagEtaSeq_le {η : ℝ} (hη : 0 ≤ η) (k : ℕ) : diagEtaSeq η k ≤ η :=
  div_le_self hη <| Real.sqrt_one ▸ Real.sqrt_le_sqrt (by simp)
private lemma diagEtaSeq_tendsto_zero (η : ℝ) :
    Filter.Tendsto (diagEtaSeq η) Filter.atTop (nhds 0) :=
  show Filter.Tendsto (fun k : ℕ ↦ η / Real.sqrt (k + 1)) Filter.atTop (nhds 0) from by
    simpa [div_eq_mul_inv, Real.sqrt_inv] using ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop))).const_mul η
private noncomputable def diagBProd (η : ℝ) (m k : ℕ) : ℝ :=
  ∏ j ∈ (Finset.range k).filter (fun j ↦ twoVal (j + 1) = m), (1 - diagEtaSeq η j ^ 2 / 4)
private lemma factor_bds {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (j : ℕ) :
    0 < 1 - diagEtaSeq η j ^ 2 / 4 ∧ 1 - diagEtaSeq η j ^ 2 / 4 ≤ 1 :=
  have := diagEtaSeq_le hη0.le j; have : 0 < diagEtaSeq η j := div_pos hη0 (by positivity)
  ⟨by nlinarith, by nlinarith⟩
private lemma diagBProd_pos {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (m k : ℕ) :
    0 < diagBProd η m k := Finset.prod_pos fun j _ ↦ (factor_bds hη0 hη4 j).1
private lemma diagBProd_succ (η : ℝ) {m k : ℕ} (hm : twoVal (k + 1) = m) :
    diagBProd η m (k + 1) = diagBProd η m k * (1 - diagEtaSeq η k ^ 2 / 4) := by
  simp [diagBProd, Finset.range_add_one, Finset.filter_insert, hm, Finset.prod_insert, mul_comm]

private lemma diagBProd_tendsto_zero {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (m : ℕ) :
    Filter.Tendsto (diagBProd η m) Filter.atTop (nhds 0) := by
  classical
  have hle_exp (k : ℕ) : diagBProd η m k ≤ Real.exp (-∑ j ∈
      (Finset.range k).filter (fun j ↦ twoVal (j + 1) = m), diagEtaSeq η j ^ 2 / 4) := by
    set s := (Finset.range k).filter (fun j ↦ twoVal (j + 1) = m)
    change ∏ j ∈ s, (1 - diagEtaSeq η j ^ 2 / 4) ≤ Real.exp (-∑ j ∈ s, diagEtaSeq η j ^ 2 / 4)
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_add, Real.exp_add]
      exact mul_le_mul (Real.one_sub_le_exp_neg _) ih
        (Finset.prod_nonneg fun j _ ↦ (factor_bds hη0 hη4 j).1.le) (Real.exp_nonneg _)
  let idx (i : ℕ) : ℕ := 2 ^ m * (2 * i + 1) - 1
  have hidx_succ (i : ℕ) : idx i + 1 = 2 ^ m * (2 * i + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos m) (Nat.succ_pos _))
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ by
    have h1 := congrArg (· + 1) h; rw [hidx_succ, hidx_succ] at h1
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) h1; omega
  let c : ℝ := η ^ 2 / (8 * (2 : ℝ) ^ m); rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S, hS⟩ : ∃ S : ℕ, Real.log (1 / ε) < ∑ i ∈ Finset.range S, c * (1 / (i + 1 : ℝ)) := by
    by_contra hbdd; push Not at hbdd
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp <| (by
      simpa [inv_mul_cancel_left₀ (show 0 < c by positivity).ne'] using
        (summable_of_sum_range_le (fun _ ↦ by positivity) hbdd).mul_left c⁻¹ :
        Summable (fun i : ℕ ↦ (1 : ℝ) / (i + 1 : ℝ))).congr fun n ↦ by push_cast; rw [one_div])
  have hsum_le : ∑ i ∈ Finset.range S, c * (1 / (i + 1 : ℝ)) ≤ ∑ j ∈
      (Finset.range (idx S + 1)).filter (fun j ↦ twoVal (j + 1) = m), diagEtaSeq η j ^ 2 / 4 :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [diagEtaSeq, div_pow, Real.sq_sqrt (by positivity),
        show ((idx i : ℝ) + 1) = ((idx i + 1 : ℕ) : ℝ) by push_cast; ring, hidx_succ]
      push_cast; dsimp [c]; rw [mul_one_div, div_div, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
        (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])).trans <|
      (Finset.sum_image (f := fun j ↦ diagEtaSeq η j ^ 2 / 4)
        (fun _ _ _ _ h ↦ hidx_inj h)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_range, hidx_succ i, twoVal_two_pow_mul_odd]
          have := Nat.mul_lt_mul_of_pos_left (show 2 * i + 1 < 2 * S + 1 by
            have := Finset.mem_range.mp hi; omega) (Nat.two_pow_pos m)
          exact ⟨by dsimp [idx]; omega, rfl⟩) fun _ _ _ ↦ by positivity)
  refine ⟨idx S + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (diagBProd_pos hη0 hη4 m n)]
  have hmono : ∑ j ∈ (Finset.range (idx S + 1)).filter (fun j ↦ twoVal (j + 1) = m),
      diagEtaSeq η j ^ 2 / 4 ≤ ∑ j ∈ (Finset.range n).filter (fun j ↦ twoVal (j + 1) = m),
      diagEtaSeq η j ^ 2 / 4 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.range_mono hn)) fun _ _ _ ↦ by positivity
  refine (hle_exp n).trans_lt ((Real.exp_lt_exp.mpr ?_).trans_eq (Real.exp_log hε))
  rw [one_div, Real.log_inv] at hS; linarith
end DyadicValuation

section SubspaceAndEquiHelpers
private lemma equicontinuous_of_uniform_approx {H : Type*} [SeminormedAddCommGroup H]
    {u v : ℕ → C(Set.Icc (0 : ℝ) 1, H)} {δ' : ℝ → ℝ}
    (hu : IsEquicontinuousWith (fun k t ↦ u k t) δ') {c : ℕ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds 0)) (huv : ∀ k t, ‖v k t - u k t‖ ≤ c k) :
    Equicontinuous (fun k t ↦ v k t) := fun t₀ ↦ by
  rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc (ε / 3) (by positivity)
  obtain ⟨η₁, hη₁, hδ'_lt⟩ := hu.1.exists_pos_lt (by positivity : 0 < ε / 3)
  have hfin := exists_common_modulus_of_finset_continuousMap (Finset.range K) v
  obtain ⟨η₂, hη₂, hfin_lt⟩ := hfin.1.exists_pos_lt hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ht k ↦ ?_⟩; by_cases hk : k < K
  · exact ((hfin.2 k (Finset.mem_range.mpr hk)).dist_le t₀ t).trans_lt
      (hfin_lt (dist t₀ t) dist_nonneg (dist_comm t t₀ ▸ ht.trans_le (min_le_right _ _)))
  · linarith [dist_triangle4 (v k t₀) (u k t₀) (u k t) (v k t), hu.dist_le k t₀ t,
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hK k (Nat.le_of_not_lt hk)),
      hδ'_lt (dist t₀ t) dist_nonneg (dist_comm t t₀ ▸ ht.trans_le (min_le_left _ _)),
      dist_eq_norm (v k t₀) (u k t₀) ▸ huv k t₀,
      dist_comm (u k t) (v k t) ▸ dist_eq_norm (v k t) (u k t) ▸ huv k t]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Adding the one-dimensional span `Submodule.span ℂ {x}` to a closed subspace `M ≤ H` of a
complex Hilbert space yields a closed subspace of `H`. -/
theorem isClosed_span_singleton_sup_of_isClosed {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (x : H) : IsClosed ((Submodule.span ℂ {x} ⊔ M : Submodule ℂ H) : Set H) :=
  have : FiniteDimensional ℂ (Submodule.span ℂ {x}) := FiniteDimensional.span_of_finite ℂ (by simp)
  sup_comm (Submodule.span ℂ {x}) M ▸ Submodule.isClosed_sup_finiteDimensional M _ hM
end SubspaceAndEquiHelpers

section PerturbationEngine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma real_combo_bounds {c₁ c₂ δ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsq : c₁ ^ 2 + c₂ ^ 2 = 1) (hc₁₂ : c₁ * c₂ ≤ 1 / 2) {v r : H} (hv : ‖v‖ = 1)
    (hr : ‖r‖ = 1) (hvr : ‖⟪v, r⟫_ℂ‖ ≤ δ) (hδ : δ ≤ 1 / 8) :
    let w : H := (c₁ : ℂ) • v + (c₂ : ℂ) • r
    ‖w - v‖ ≤ 2 * c₂ ∧ |1 - ‖w‖| ≤ δ ∧ 7 / 8 ≤ ‖w‖ ^ 2 := by
  intro w; have hwsq : ‖w‖ ^ 2 = 1 + 2 * (⟪(c₁ : ℂ) • v, (c₂ : ℂ) • r⟫_ℂ).re := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂, hv, hr, mul_one, mul_one,
      RCLike.re_to_complex]; linarith
  have hre : |(⟪(c₁ : ℂ) • v, (c₂ : ℂ) • r⟫_ℂ).re| ≤ δ / 2 := (Complex.abs_re_le_norm _).trans <| by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂,
      ← mul_assoc]; exact (mul_le_mul hc₁₂ hvr (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsq_diff : |1 - ‖w‖ ^ 2| ≤ δ := by
    rw [hwsq, show 1 - (1 + 2 * (⟪(c₁ : ℂ) • v, (c₂ : ℂ) • r⟫_ℂ).re) =
      -(2 * (⟪(c₁ : ℂ) • v, (c₂ : ℂ) • r⟫_ℂ).re) by ring, abs_neg, abs_mul,
      abs_of_pos zero_lt_two]; linarith
  refine ⟨?_, ?_, by linarith [(abs_le.mp hsq_diff).2]⟩
  · rw [show w - v = (c₁ - 1 : ℝ) • v + c₂ • r by
      dsimp [w]; rw [sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, hv, hr, mul_one, abs_of_nonneg hc₂,
      abs_of_nonpos (show c₁ - 1 ≤ 0 by nlinarith [sq_nonneg c₂])]
    nlinarith [show (1 - c₁) * (1 + c₁) = c₂ ^ 2 by nlinarith]
  · have : |1 - ‖w‖| * (1 + ‖w‖) = |1 - ‖w‖ ^ 2| := by
      rw [← abs_of_pos (show 0 < 1 + ‖w‖ by positivity), ← abs_mul]; congr 1; ring
    nlinarith [norm_nonneg w, abs_nonneg (1 - ‖w‖)]

omit [CompleteSpace H] in
private lemma diag_approx_step_expand {A₀ : H →L[ℂ] H} {v r : H} {ε θ a c₁ c₂ δ₀ : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) (ha_eq : a = ε / θ) (ha_lt : a < 1) (hc₁_nn : 0 ≤ c₁)
    (hc₂_nn : 0 ≤ c₂) (hc₁_sq : c₁ ^ 2 = 1 - a) (hc₂_sq : c₂ ^ 2 = a) (hc₁₂ : c₁ * c₂ ≤ 1 / 2)
    (hrr : ‖⟪r, A₀ r⟫_ℂ - (((ε - θ) / ε : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ‖ ≤ δ₀)
    (hvr : ‖⟪v, A₀ r⟫_ℂ‖ ≤ δ₀) (hrv : ‖⟪r, A₀ v⟫_ℂ‖ ≤ δ₀) :
    ‖⟪(c₁ : ℂ) • v + (c₂ : ℂ) • r, A₀ ((c₁ : ℂ) • v + (c₂ : ℂ) • r)⟫_ℂ‖ ≤ 2 * δ₀ := by
  have hcancel : (1 - a) + a * ((ε - θ) / ε) = 0 := by rw [ha_eq]; field_simp [hε.ne', hθ.ne']; ring
  have hexp : ⟪(c₁ : ℂ) • v + (c₂ : ℂ) • r, A₀ ((c₁ : ℂ) • v + (c₂ : ℂ) • r)⟫_ℂ =
      (a : ℂ) * (⟪r, A₀ r⟫_ℂ - (((ε - θ) / ε : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ) +
      ((c₁ * c₂ : ℝ) : ℂ) * ⟪v, A₀ r⟫_ℂ + ((c₁ * c₂ : ℝ) : ℂ) * ⟪r, A₀ v⟫_ℂ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, mul_add]
    rw [show (c₁ : ℂ) * ((c₁ : ℂ) * ⟪v, A₀ v⟫_ℂ) = ((1 - a : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, hc₁_sq],
      show (c₂ : ℂ) * ((c₂ : ℂ) * ⟪r, A₀ r⟫_ℂ) = (a : ℂ) * ⟪r, A₀ r⟫_ℂ by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, hc₂_sq],
      show ((1 - a : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ + (c₁ : ℂ) * ((c₂ : ℂ) * ⟪r, A₀ v⟫_ℂ) +
          ((c₂ : ℂ) * ((c₁ : ℂ) * ⟪v, A₀ r⟫_ℂ) + (a : ℂ) * ⟪r, A₀ r⟫_ℂ) =
        (((1 - a) + a * ((ε - θ) / ε) : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ +
          (a : ℂ) * (⟪r, A₀ r⟫_ℂ - (((ε - θ) / ε : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ) +
          ((c₁ * c₂ : ℝ) : ℂ) * ⟪v, A₀ r⟫_ℂ + ((c₁ * c₂ : ℝ) : ℂ) * ⟪r, A₀ v⟫_ℂ by
        push_cast; ring, hcancel]; simp
  have hbd {r₀ M : ℝ} (x : ℂ) (hr₀ : 0 ≤ r₀) (hM : r₀ ≤ M) (hx : ‖x‖ ≤ δ₀) :
      ‖(r₀ : ℂ) * x‖ ≤ M * δ₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀]
    exact mul_le_mul hM hx (norm_nonneg _) (hr₀.trans hM)
  rw [hexp]; linarith [norm_add_le ((a : ℂ) * (⟪r, A₀ r⟫_ℂ - (((ε - θ) / ε : ℝ) : ℂ) *
    ⟪v, A₀ v⟫_ℂ) + ((c₁ * c₂ : ℝ) : ℂ) * ⟪v, A₀ r⟫_ℂ) (((c₁ * c₂ : ℝ) : ℂ) * ⟪r, A₀ v⟫_ℂ),
    norm_add_le ((a : ℂ) * (⟪r, A₀ r⟫_ℂ - (((ε - θ) / ε : ℝ) : ℂ) * ⟪v, A₀ v⟫_ℂ))
    (((c₁ * c₂ : ℝ) : ℂ) * ⟪v, A₀ r⟫_ℂ), hbd _ (ha_eq ▸ (div_pos hε hθ).le) ha_lt.le hrr,
    hbd _ (mul_nonneg hc₁_nn hc₂_nn) hc₁₂ hvr, hbd _ (mul_nonneg hc₁_nn hc₂_nn) hc₁₂ hrv]

/-- Abstract rank-one approximate perturbation theorem: if continuous unit-vector realizations are
available with arbitrary tolerance on closed finite-codimension subspaces of `M`, then any unit
curve `v` with quadratic-form error `≤ ε < θ` can be perturbed within `3 * √(ε / θ)` inside
`Submodule.span ℂ {v t} ⊔ N₀.map M.subtype` to achieve arbitrary tolerance `ε' > 0`. -/
theorem approx_unit_diagonal_of_realize
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    {θ ε ε' : ℝ} (hε : 0 < ε) (hεθ : ε < θ) (hε' : 0 < ε')
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - d t‖ ≤ ε) (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (N₀ : Submodule ℂ M) (hN₀ : IsClosed (N₀ : Set M)) [FiniteDimensional ℂ (M ⧸ N₀)]
    (hrealize : ∀ (N : Submodule ℂ M), IsClosed (N : Set M) → FiniteDimensional ℂ (M ⧸ N) →
      ∀ (d_tilde : C(Set.Icc (0 : ℝ) 1, ℂ)), (∀ t, ‖d_tilde t - d t‖ < θ) →
        (∀ t, (∀ x : H, (⟪x, A t x⟫_ℂ).im = 0) → (d t).im = 0 → (d_tilde t).im = 0) →
        ∀ η > 0, ∃ r : C(Set.Icc (0 : ℝ) 1, M), (∀ t, r t ∈ N) ∧ (∀ t, ‖r t‖ = 1) ∧
          (∀ t, ‖⟪(r t : H), A t (r t : H)⟫_ℂ - d_tilde t‖ ≤ η)) :
    ∃ v_tilde : C(Set.Icc (0 : ℝ) 1, H), (∀ t, ‖v_tilde t‖ = 1) ∧
      (∀ t, ‖⟪v_tilde t, A t (v_tilde t)⟫_ℂ - d t‖ ≤ ε') ∧
      (∀ t, ‖v_tilde t - v t‖ ≤ 3 * Real.sqrt (ε / θ)) ∧
      (∀ t, v_tilde t ∈ Submodule.span ℂ {v t} ⊔ N₀.map M.subtype) := by
  have hθ : 0 < θ := hε.trans hεθ; have : CompleteSpace M := hM.completeSpace_coe
  have : M.HasOrthogonalProjection := .ofCompleteSpace M
  let A₀ : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H) := ⟨fun t ↦ A t - d t • 1, by fun_prop⟩
  have hA₀_quad (t) {x : H} (hx : ‖x‖ = 1) : ⟪x, A₀ t x⟫_ℂ = ⟪x, A t x⟫_ℂ - d t := by
    change ⟪x, A t x - d t • x⟫_ℂ = _; simp [hx]
  have ha_lt : ε / θ < 1 := (div_lt_one hθ).mpr hεθ
  let δ₀ : ℝ := min (ε' / 4) (min (Real.sqrt (ε / θ) / 2) (1 / 8))
  let P_M : H →L[ℂ] M := M.orthogonalProjectionOnto
  obtain ⟨N, hN_le, hN_cl, hN_codim, hN_orth⟩ := comp_near_orthogonal
    ((isCompact_range (P_M.continuous.comp v.continuous)).union
      (isCompact_range (P_M.continuous.comp (A₀.continuous.clm_apply v.continuous))) |>.union
      (isCompact_range (P_M.continuous.comp
        ((ContinuousLinearMap.adjoint.continuous.comp A₀.continuous).clm_apply v.continuous))))
    hN₀ (by positivity : 0 < δ₀)
  let d_tilde : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ d t + (((ε - θ) / ε : ℝ) : ℂ) * (⟪v t, A t (v t)⟫_ℂ - d t), by fun_prop⟩
  obtain ⟨r_M, hr_mem, hr_unit_M, hr_err_A⟩ := hrealize N hN_cl hN_codim d_tilde (fun t ↦ by
    change ‖d t + (((ε - θ) / ε : ℝ) : ℂ) * (⟪v t, A t (v t)⟫_ℂ - d t) - d t‖ < θ
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, show |(ε - θ) / ε| =
      (θ - ε) / ε by
        rw [← abs_neg, show -((ε - θ) / ε) = (θ - ε) / ε by ring]
        exact abs_of_pos (div_pos (sub_pos.mpr hεθ) hε)]
    have := mul_le_mul_of_nonneg_left (hv_err t) (div_nonneg (sub_nonneg.mpr hεθ.le) hε.le)
    rw [div_mul_cancel₀ _ hε.ne'] at this; linarith) (fun t hA hd ↦ by
      simp [d_tilde, Complex.add_im, Complex.mul_im, hA (v t), hd]) δ₀ (by positivity)
  let c₁ : ℝ := Real.sqrt (1 - ε / θ); let c₂ : ℝ := Real.sqrt (ε / θ)
  have hc₁c₂ : c₁ * c₂ ≤ 1 / 2 := by
    have := Real.sq_sqrt (sub_nonneg.mpr ha_lt.le); have := Real.sq_sqrt (div_pos hε hθ).le
    nlinarith [sq_nonneg (c₁ - c₂)]
  let v' : C(Set.Icc (0 : ℝ) 1, H) := (c₁ : ℂ) • v + (c₂ : ℂ) • ⟨fun t ↦ (r_M t : H), by fun_prop⟩
  have hv'_quad (t) : ‖⟪v' t, A₀ t (v' t)⟫_ℂ‖ ≤ 2 * δ₀ :=
    diag_approx_step_expand hε hθ rfl ha_lt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sq_sqrt (sub_nonneg.mpr ha_lt.le)) (Real.sq_sqrt (div_pos hε hθ).le) hc₁c₂ (by
        change ‖⟪(r_M t : H), A₀ t (r_M t : H)⟫_ℂ -
          (((ε - θ) / ε : ℝ) : ℂ) * ⟪v t, A₀ t (v t)⟫_ℂ‖ ≤ _
        rw [hA₀_quad t (x := (r_M t : H)) (by simpa using hr_unit_M t), hA₀_quad t (hv_unit t)]
        exact (show (⟪(r_M t : H), A t (r_M t : H)⟫_ℂ - d t) - (((ε - θ) / ε : ℝ) : ℂ) *
          (⟪v t, A t (v t)⟫_ℂ - d t) = ⟪(r_M t : H), A t (r_M t : H)⟫_ℂ - d_tilde t by
            dsimp [d_tilde]; ring) ▸ hr_err_A t)
      (by change ‖⟪v t, A₀ t (r_M t : H)⟫_ℂ‖ ≤ δ₀; rw [← ContinuousLinearMap.adjoint_inner_left,
            ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (r_M t)]
          exact hN_orth (r_M t) (hr_mem t) (hr_unit_M t) _ (Or.inr ⟨t, rfl⟩))
      (by change ‖⟪(r_M t : H), A₀ t (v t)⟫_ℂ‖ ≤ δ₀; rw [← norm_inner_symm,
            ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (r_M t)]
          exact hN_orth (r_M t) (hr_mem t) (hr_unit_M t) _ (Or.inl (Or.inr ⟨t, rfl⟩)))
  have hv'_bds (t) : ‖v' t - v t‖ ≤ 2 * c₂ ∧ |1 - ‖v' t‖| ≤ δ₀ ∧ 7 / 8 ≤ ‖v' t‖ ^ 2 :=
    real_combo_bounds (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (sub_nonneg.mpr ha_lt.le), Real.sq_sqrt (div_pos hε hθ).le]; ring)
      hc₁c₂ (hv_unit t) (hr_unit_M t) (by
        change ‖⟪v t, (r_M t : H)⟫_ℂ‖ ≤ δ₀
        rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (r_M t) (v t)]
        exact hN_orth (r_M t) (hr_mem t) (hr_unit_M t) _ (Or.inl (Or.inl ⟨t, rfl⟩)))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hv'_ne (t) : v' t ≠ 0 := fun h0 ↦ by have := (hv'_bds t).2.2; simp [h0] at this; linarith
  let v_tilde : C(Set.Icc (0 : ℝ) 1, H) := ⟨fun t ↦ ((‖v' t‖⁻¹ : ℝ) : ℂ) • v' t,
    by fun_prop (disch := intro t; exact norm_ne_zero_iff.mpr (hv'_ne t))⟩
  have hvt_unit (t) : ‖v_tilde t‖ = 1 := by
    simp [v_tilde, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv'_ne t))]
  refine ⟨v_tilde, hvt_unit, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ Submodule.smul_mem _ _
    (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (v t)))
      (Submodule.smul_mem _ _ ⟨r_M t, hN_le (hr_mem t), rfl⟩))⟩
  · have hscale : ⟪v_tilde t, A₀ t (v_tilde t)⟫_ℂ =
        (((‖v' t‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪v' t, A₀ t (v' t)⟫_ℂ := by
      change ⟪((‖v' t‖⁻¹ : ℝ) : ℂ) • v' t, A₀ t (((‖v' t‖⁻¹ : ℝ) : ℂ) • v' t)⟫_ℂ = _
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← inv_pow, sq]
    rw [← hA₀_quad t (hvt_unit t), hscale, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hinv_le : (‖v' t‖ ^ 2)⁻¹ ≤ 2 :=
      (inv_le_comm₀ (by linarith [(hv'_bds t).2.2]) zero_lt_two).mpr
        (by linarith [(hv'_bds t).2.2])
    linarith [mul_le_mul hinv_le (hv'_quad t) (norm_nonneg _) zero_le_two,
      min_le_left (ε' / 4) (min (Real.sqrt (ε / θ) / 2) (1 / 8))]
  · have hpos : 0 < ‖v' t‖ := norm_pos_iff.mpr (hv'_ne t)
    have h1 : ‖v_tilde t - v' t‖ = |1 - ‖v' t‖| := by
      change ‖((‖v' t‖⁻¹ : ℝ) : ℂ) • v' t - v' t‖ = _
      rw [show ((‖v' t‖⁻¹ : ℝ) : ℂ) • v' t - v' t = ((‖v' t‖⁻¹ - 1 : ℝ) : ℂ) • v' t by
          rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul], norm_smul,
        Complex.norm_real, Real.norm_eq_abs, show |‖v' t‖⁻¹ - 1| * ‖v' t‖ =
          |(‖v' t‖⁻¹ - 1) * ‖v' t‖| by rw [abs_mul, abs_of_pos hpos],
        sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    have hδ₀_le : δ₀ ≤ Real.sqrt (ε / θ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [norm_sub_le_norm_sub_add_norm_sub (v_tilde t) (v' t) (v t), (hv'_bds t).1,
      (hv'_bds t).2.1, h1, hδ₀_le, Real.sqrt_nonneg (ε / θ)]

/-- Abstract exact unit-vector perturbation theorem: iterating `approx_unit_diagonal_of_realize`
with dyadic tolerances `ε / 2 ^ n` produces a continuous unit-vector curve `u` realizing `d`
exactly within `12 * √(ε / θ)` of `v` inside `Submodule.span ℂ {v t} ⊔ N₀.map M.subtype`. -/
theorem exact_unit_diagonal_of_realize
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    {θ ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ) (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - d t‖ ≤ ε) (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (N₀ : Submodule ℂ M) (hN₀ : IsClosed (N₀ : Set M)) [FiniteDimensional ℂ (M ⧸ N₀)]
    (hrealize : ∀ (N : Submodule ℂ M), IsClosed (N : Set M) → FiniteDimensional ℂ (M ⧸ N) →
      ∀ (d_tilde : C(Set.Icc (0 : ℝ) 1, ℂ)), (∀ t, ‖d_tilde t - d t‖ < θ) →
        (∀ t, (∀ x : H, (⟪x, A t x⟫_ℂ).im = 0) → (d t).im = 0 → (d_tilde t).im = 0) →
        ∀ η > 0, ∃ r : C(Set.Icc (0 : ℝ) 1, M), (∀ t, r t ∈ N) ∧ (∀ t, ‖r t‖ = 1) ∧
          (∀ t, ‖⟪(r t : H), A t (r t : H)⟫_ℂ - d_tilde t‖ ≤ η)) :
    ∃ u : C(Set.Icc (0 : ℝ) 1, H), (∀ t, ‖u t‖ = 1) ∧ (∀ t, ⟪u t, A t (u t)⟫_ℂ = d t) ∧
      (∀ t, ‖u t - v t‖ ≤ 12 * Real.sqrt (ε / θ)) ∧
      (∀ t, u t ∈ Submodule.span ℂ {v t} ⊔ N₀.map M.subtype) := by
  have hθ : 0 < θ := hε.trans hεθ
  let Stage (n : ℕ) := { w : C(Set.Icc (0 : ℝ) 1, H) // (∀ t, ‖w t‖ = 1) ∧
    (∀ t, ‖⟪w t, A t (w t)⟫_ℂ - d t‖ ≤ ε / (2 : ℝ) ^ n) ∧
    (∀ t, w t ∈ Submodule.span ℂ {v t} ⊔ N₀.map M.subtype) }
  let step (n : ℕ) (st : Stage n) : { st' : Stage (n + 1) //
      ∀ t, ‖st'.1 t - st.1 t‖ ≤ 3 * Real.sqrt (ε / θ) * (1 / Real.sqrt 2) ^ n } := by
    have hex := approx_unit_diagonal_of_realize A d (by positivity)
      ((div_le_self hε.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt hεθ)
      (by positivity : 0 < ε / (2 : ℝ) ^ (n + 1)) st.1 st.2.1 st.2.2.1 M hM N₀ hN₀ hrealize
    let hs := Classical.choose_spec hex
    refine ⟨⟨Classical.choose hex, hs.1, hs.2.1, fun t ↦ (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (st.2.2.2 t)) le_sup_right) (hs.2.2.2 t)⟩,
      fun t ↦ (hs.2.2.1 t).trans_eq ?_⟩
    rw [show ε / (2 : ℝ) ^ n / θ = (ε / θ) * ((1 / Real.sqrt 2) ^ n) ^ 2 by
      rw [← pow_right_comm, show (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two], one_div, inv_pow]; ring,
      Real.sqrt_mul (div_nonneg hε.le hθ.le), Real.sqrt_sq (by positivity)]; ring
  let stSeq : ∀ n : ℕ, Stage n := fun n ↦ Nat.rec ⟨v, hv_unit, fun t ↦ by simpa using hv_err t,
    fun t ↦ Submodule.mem_sup_left (Submodule.mem_span_singleton_self (v t))⟩
    (fun m prev ↦ (step m prev).1) n
  let v_seq : ℕ → C(Set.Icc (0 : ℝ) 1, H) := fun n ↦ (stSeq n).1
  have hq_lt : (1 : ℝ) / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr <| by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hdist_step (n : ℕ) : dist (v_seq n) (v_seq (n + 1)) ≤
      (3 * Real.sqrt (ε / θ)) * (1 / Real.sqrt 2) ^ n := by
    rw [dist_comm, dist_eq_norm]; exact (ContinuousMap.norm_le _ (by positivity)).mpr (step n _).2
  obtain ⟨u, hu_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq_lt hdist_step)
  have hpt_lim (t) : Filter.Tendsto (fun n ↦ v_seq n t) Filter.atTop (nhds (u t)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun _ ↦ ContinuousMap.dist_apply_le_dist t) (tendsto_iff_dist_tendsto_zero.mp hu_lim)
  refine ⟨u, fun t ↦ tendsto_nhds_unique ((continuous_norm.tendsto (u t)).comp (hpt_lim t))
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ((stSeq n).2.1 t).symm)),
    fun t ↦ tendsto_nhds_unique (((continuous_id.inner (𝕜 := ℂ) (A t).continuous).tendsto
        (u t)).comp (hpt_lim t)) (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (stSeq n).2.2.1 t) <| by
        have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul ε
        rw [mul_zero] at hg; exact hg.congr fun n ↦ by rw [one_div, inv_pow, div_eq_mul_inv]),
    fun t ↦ ?_, fun t ↦ (isClosed_span_singleton_sup_of_isClosed
      (hM.isClosedEmbedding_subtypeVal.isClosedMap _ hN₀) (v t)).mem_of_tendsto (hpt_lim t)
      (Filter.Eventually.of_forall fun n ↦ (stSeq n).2.2.2 t)⟩
  have hd_le : ‖u t - v t‖ ≤ (3 * Real.sqrt (ε / θ)) / (1 - 1 / Real.sqrt 2) :=
    (norm_sub_rev (u t) (v t) ▸ dist_eq_norm (v t) (u t) ▸ ContinuousMap.dist_apply_le_dist
      (f := v_seq 0) (g := u) t).trans <| by
        simpa using dist_le_of_le_geometric_of_tendsto _ _ hq_lt hdist_step hu_lim 0
  have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq_le : (1 : ℝ) / Real.sqrt 2 ≤ 1 / 1.4 := one_div_le_one_div_of_le (by norm_num) hsqrt2.le
  refine hd_le.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.sqrt_nonneg (ε / θ)]))
end PerturbationEngine

section ContinuousDiagonalEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_dense_unit_seq [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ y : ℕ → H, (∀ m, ‖y m‖ = 1) ∧ (Submodule.span ℂ (Set.range y)).topologicalClosure = ⊤ := by
  have ⟨w₀, hw₀⟩ : ∃ w : H, w ≠ 0 := by
    by_contra h; push Not at h
    exact hinf (have : Subsingleton H := ⟨fun x y ↦ (h x).trans (h y).symm⟩; inferInstance)
  obtain ⟨z, hz_dense⟩ := TopologicalSpace.exists_dense_seq H; classical
  let y : ℕ → H := fun m ↦ if z m = 0 then ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀ else ((‖z m‖⁻¹ : ℝ) : ℂ) • z m
  refine ⟨y, fun m ↦ by dsimp [y]; split_ifs with hm <;>
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ‹_›)], ?_⟩
  let K : Submodule ℂ H := (Submodule.span ℂ (Set.range y)).topologicalClosure
  have hz_mem (m : ℕ) : z m ∈ K := by
    by_cases hm : z m = 0
    · simp [hm]
    · exact (show z m = (‖z m‖ : ℂ) • y m by
        dsimp [y]; rw [ite_eq_right hm, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm), one_smul]) ▸ K.smul_mem _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩))
  rw [eq_top_iff]; exact fun x _ ↦ (Submodule.isClosed_topologicalClosure _).closure_subset_iff.mpr
    (Set.range_subset_iff.mpr hz_mem) (hz_dense x)

private def diagAmbSpan (M : ℕ → Submodule ℂ H) (y_dense : ℕ → H) (k : ℕ) : Submodule ℂ H :=
  (⨆ j ∈ Finset.range k, M j) ⊔ (⨆ j ∈ Finset.range k, Submodule.span ℂ {y_dense (twoVal (j + 1))})

private def diagPrefixInv (M : ℕ → Submodule ℂ H) (y_dense : ℕ → H) (η : ℝ)
    (k : ℕ) (f : Fin k → C(Set.Icc (0 : ℝ) 1, H)) : Prop :=
  (∀ t, Orthonormal ℂ (fun i : Fin k ↦ f i t)) ∧
  (∀ (i : Fin k) (t), f i t ∈ diagAmbSpan M y_dense k) ∧
  (∀ (m : ℕ) (t), ‖y_dense m - ∑ i : Fin k, ⟪f i t, y_dense m⟫_ℂ • f i t‖ ^ 2 ≤ diagBProd η m k)

private lemma mem_orthogonal_of_ortho_subspaces_and_y
    {M : ℕ → Submodule ℂ H} (hM : ∀ k, IsClosed (M k : Set H))
    (hM_ortho : Pairwise (fun j k ↦ M j ⟂ M k)) (y_dense : ℕ → H) (k : ℕ) :
    have : CompleteSpace (M k) := (hM k).completeSpace_coe
    have : (M k).HasOrthogonalProjection := .ofCompleteSpace (M k)
    let F_y : Submodule ℂ (M k) := Submodule.span ℂ
      (Set.range fun j : Fin (k + 1) ↦ (M k).orthogonalProjectionOnto (y_dense (twoVal (j.1 + 1))))
    ∀ m ∈ F_yᗮ, ∀ z ∈ (⨆ j ∈ Finset.range k, M j) ⊔
      (⨆ j ∈ Finset.range (k + 1), Submodule.span ℂ {y_dense (twoVal (j + 1))}),
      ⟪z, (m : H)⟫_ℂ = 0 := by
  intro _ _ F_y m hm z hz
  have hle : (⨆ j ∈ Finset.range k, M j) ⊔
      (⨆ j ∈ Finset.range (k + 1), Submodule.span ℂ {y_dense (twoVal (j + 1))}) ≤
      (Submodule.span ℂ {(m : H)})ᗮ := sup_le
    (iSup₂_le fun j hj x hx ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      ((hM_ortho (Nat.ne_of_lt (Finset.mem_range.mp hj))).inner_eq hx m.2))
    (iSup₂_le fun j hj ↦ by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_left,
        ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right m]
      exact hm _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩))
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hz)

omit [CompleteSpace H] in
private lemma diag_bprod_drop {η η_k b_k : ℝ} (hηk_pos : 0 < η_k) (hηk_le4 : η_k ≤ 1 / 4)
    {m k : ℕ} (hbk_sq : b_k ^ 2 = diagBProd η m k * (1 - η_k ^ 2 / 4)) (yk vk uk2 : H)
    (hprev : ‖yk‖ ^ 2 ≤ diagBProd η m k) (hvk_dist : ‖vk - uk2‖ ≤ η_k / 2)
    (huk2_yk : b_k < ‖yk‖ → ⟪uk2, yk⟫_ℂ = ((η_k * ‖yk‖ : ℝ) : ℂ)) :
    ‖yk‖ ^ 2 - ‖⟪vk, yk⟫_ℂ‖ ^ 2 ≤ diagBProd η m k * (1 - η_k ^ 2 / 4) := by
  by_cases hyb : ‖yk‖ ≤ b_k
  · nlinarith [(pow_le_pow_left₀ (norm_nonneg _) hyb 2).trans_eq hbk_sq, sq_nonneg ‖⟪vk, yk⟫_ℂ‖]
  · push Not at hyb
    have hnorm : ‖⟪uk2, yk⟫_ℂ‖ = η_k * ‖yk‖ := by
      rw [huk2_yk hyb, Complex.norm_real]
      exact Real.norm_of_nonneg (mul_nonneg hηk_pos.le (norm_nonneg _))
    have hdiff : ‖⟪uk2, yk⟫_ℂ - ⟪vk, yk⟫_ℂ‖ ≤ (η_k / 2) * ‖yk‖ := by
      rw [← inner_sub_left]; exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_sub_rev vk uk2 ▸ hvk_dist) (norm_nonneg _))
    have hge : (η_k / 2) * ‖yk‖ ≤ ‖⟪vk, yk⟫_ℂ‖ := by
      linarith [show ‖⟪uk2, yk⟫_ℂ‖ ≤ ‖⟪uk2, yk⟫_ℂ - ⟪vk, yk⟫_ℂ‖ + ‖⟪vk, yk⟫_ℂ‖ by
        simpa only [sub_add_cancel] using norm_add_le (⟪uk2, yk⟫_ℂ - ⟪vk, yk⟫_ℂ) ⟪vk, yk⟫_ℂ]
    have := pow_le_pow_left₀ (mul_nonneg (by positivity) (norm_nonneg _)) hge 2
    nlinarith [show ((η_k / 2) * ‖yk‖) ^ 2 = (η_k ^ 2 / 4) * ‖yk‖ ^ 2 by ring,
      show 0 ≤ 1 - η_k ^ 2 / 4 by nlinarith]

omit [CompleteSpace H] in
private lemma diag_uk2_step_bounds {A : H →L[ℂ] H} {dk d_tilde : ℂ} {uk1 yk : H}
    {bk η_k c₁ den δ_k : ℝ} (hbk : 0 < bk) (hy : ‖yk‖ ≤ bk) (hden : 0 < den)
    (hη_pos : 0 < η_k) (hη4 : η_k ≤ 1 / 4) (hc₁_nn : 0 ≤ c₁)
    (hc₁_sq : c₁ ^ 2 = 1 - (η_k * ‖yk‖ / bk) ^ 2) (huk1_unit : ‖uk1‖ = 1)
    (hy_orth : ⟪uk1, yk⟫_ℂ = 0) (hden_eq : den = bk ^ 2 - η_k ^ 2 * ‖yk‖ ^ 2)
    (hd_eq : d_tilde = ((bk ^ 2 / den : ℝ) : ℂ) * dk - ((η_k ^ 2 / den : ℝ) : ℂ) * ⟪yk, A yk⟫_ℂ)
    (hquad : ⟪uk1, A uk1⟫_ℂ = d_tilde) (hcr1 : ‖⟪uk1, ((bk⁻¹ : ℝ) : ℂ) • A yk⟫_ℂ‖ ≤ δ_k)
    (hcr2 : ‖⟪((bk⁻¹ : ℝ) : ℂ) • yk, A uk1⟫_ℂ‖ ≤ δ_k) :
    let uk2 : H := (c₁ : ℂ) • uk1 + ((η_k / bk : ℝ) : ℂ) • yk
    ‖uk2‖ = 1 ∧ ‖uk2 - uk1‖ ≤ 2 * η_k ∧ ‖⟪uk2, A uk2⟫_ℂ - dk‖ ≤ 2 * δ_k := by
  intro uk2
  have hq_nn : 0 ≤ η_k * ‖yk‖ / bk := div_nonneg (mul_nonneg hη_pos.le (norm_nonneg _)) hbk.le
  have hq_le : η_k * ‖yk‖ / bk ≤ η_k :=
    (div_le_iff₀ hbk).mpr (mul_le_mul_of_nonneg_left hy hη_pos.le)
  have hc₁_le1 : c₁ ≤ 1 := by nlinarith [hc₁_sq, sq_nonneg (η_k * ‖yk‖ / bk)]
  have ho : ⟪(c₁ : ℂ) • uk1, ((η_k / bk : ℝ) : ℂ) • yk⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, hy_orth, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖uk2‖ ^ 2 = 1 := by
      change ‖(c₁ : ℂ) • uk1 + ((η_k / bk : ℝ) : ℂ) • yk‖ ^ 2 = 1
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho]
      rw [← sq, ← sq, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hc₁_nn, Real.norm_of_nonneg (div_nonneg hη_pos.le hbk.le),
        huk1_unit, mul_one, hc₁_sq,
        show (η_k * ‖yk‖ / bk) ^ 2 = η_k ^ 2 * ‖yk‖ ^ 2 / bk ^ 2 by ring]
      field_simp [hbk.ne']; ring
    nlinarith [norm_nonneg uk2]
  · rw [show uk2 - uk1 = ((c₁ - 1 : ℝ) : ℂ) • uk1 + ((η_k / bk : ℝ) : ℂ) • yk by
      dsimp [uk2]; rw [sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, huk1_unit, mul_one,
      abs_of_nonneg (div_nonneg hη_pos.le hbk.le), abs_of_nonpos (show c₁ - 1 ≤ 0 by linarith),
      show η_k / bk * ‖yk‖ = η_k * ‖yk‖ / bk by ring]
    nlinarith [show (1 - c₁) * (1 + c₁) = (η_k * ‖yk‖ / bk) ^ 2 by nlinarith [hc₁_sq]]
  · have hne1 : ((bk : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbk.ne'
    have hne2 : ((den : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
    have h1 : (c₁ : ℂ) * ((c₁ : ℂ) * d_tilde) = ((den / bk ^ 2 : ℝ) : ℂ) * d_tilde := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, hc₁_sq]; congr 1; rw [hden_eq]; field_simp
    have hcancel : ((den / bk ^ 2 : ℝ) : ℂ) * d_tilde +
        ((η_k / bk : ℝ) : ℂ) * (((η_k / bk : ℝ) : ℂ) * ⟪yk, A yk⟫_ℂ) - dk = 0 := by
      rw [hd_eq]; push_cast; field_simp [hne1, hne2]; ring
    have hexp : ⟪uk2, A uk2⟫_ℂ - dk = ((c₁ * η_k : ℝ) : ℂ) * ⟪uk1, ((bk⁻¹ : ℝ) : ℂ) • A yk⟫_ℂ +
        ((c₁ * η_k : ℝ) : ℂ) * ⟪((bk⁻¹ : ℝ) : ℂ) • yk, A uk1⟫_ℂ := by
      change ⟪(c₁ : ℂ) • uk1 + ((η_k / bk : ℝ) : ℂ) • yk,
        A ((c₁ : ℂ) • uk1 + ((η_k / bk : ℝ) : ℂ) • yk)⟫_ℂ - dk = _
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [hquad, h1]
      linear_combination hcancel + (by push_cast; field_simp [hne1]; ring :
        ((den / bk ^ 2 : ℝ) : ℂ) * d_tilde + (c₁ : ℂ) * (((η_k / bk : ℝ) : ℂ) * ⟪yk, A uk1⟫_ℂ) +
        ((η_k / bk : ℝ) : ℂ) * ((c₁ : ℂ) * ⟪uk1, A yk⟫_ℂ +
          ((η_k / bk : ℝ) : ℂ) * ⟪yk, A yk⟫_ℂ) - dk - (((den / bk ^ 2 : ℝ) : ℂ) * d_tilde +
        ((η_k / bk : ℝ) : ℂ) * (((η_k / bk : ℝ) : ℂ) * ⟪yk, A yk⟫_ℂ) - dk) -
        ((c₁ * η_k : ℝ) : ℂ) * (((bk⁻¹ : ℝ) : ℂ) * ⟪uk1, A yk⟫_ℂ) -
        ((c₁ * η_k : ℝ) : ℂ) * (((bk⁻¹ : ℝ) : ℂ) * ⟪yk, A uk1⟫_ℂ) = 0)
    rw [hexp]; refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc₁_nn hη_pos.le)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)).trans hcr1)
      ((mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)).trans hcr2) |>.trans_eq (by ring)

omit [CompleteSpace H] in
private lemma diag_dtilde_bound {A : H →L[ℂ] H} {dk : ℂ} {yk : H} {C_A bk η_k den : ℝ}
    (hA : ‖A‖ ≤ C_A) (hdk : ‖dk‖ ≤ C_A) (hbk : ‖yk‖ ≤ bk) (hden : (15 / 16) * bk ^ 2 ≤ den)
    (hden_eq : den = bk ^ 2 - η_k ^ 2 * ‖yk‖ ^ 2) (hdp : 0 < den) :
    ‖((bk ^ 2 / den : ℝ) : ℂ) * dk - ((η_k ^ 2 / den : ℝ) : ℂ) * ⟪yk, A yk⟫_ℂ - dk‖ ≤
      4 * C_A * η_k ^ 2 := by
  have hrew : ((bk ^ 2 / den : ℝ) : ℂ) * dk - ((η_k ^ 2 / den : ℝ) : ℂ) * ⟪yk, A yk⟫_ℂ - dk =
      ((η_k ^ 2 / den : ℝ) : ℂ) * (((‖yk‖ ^ 2 : ℝ) : ℂ) * dk - ⟪yk, A yk⟫_ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdp.ne']; rw [hden_eq]; push_cast; ring
  have hnum : ‖((‖yk‖ ^ 2 : ℝ) : ℂ) * dk - ⟪yk, A yk⟫_ℂ‖ ≤ 2 * C_A * ‖yk‖ ^ 2 := by
    have ha := (norm_inner_le_norm (𝕜 := ℂ) yk (A yk)).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm yk) (norm_nonneg _))
    have h1 : ‖((‖yk‖ ^ 2 : ℝ) : ℂ) * dk‖ ≤ C_A * ‖yk‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ‖yk‖]
    exact (norm_sub_le _ _).trans (by nlinarith [sq_nonneg ‖yk‖])
  have hquot : ‖yk‖ ^ 2 / den ≤ 2 :=
    (div_le_iff₀ hdp).mpr (by linarith [pow_le_pow_left₀ (norm_nonneg _) hbk 2, sq_nonneg bk])
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg η_k) hdp.le)]
  exact (mul_le_mul_of_nonneg_left hnum (div_nonneg (sq_nonneg η_k) hdp.le)).trans <| by
    rw [show η_k ^ 2 / den * (2 * C_A * ‖yk‖ ^ 2) = 2 * C_A * η_k ^ 2 * (‖yk‖ ^ 2 / den) by ring]
    exact (mul_le_mul_of_nonneg_left hquot
      (mul_nonneg (mul_nonneg zero_le_two ((norm_nonneg _).trans hA)) (sq_nonneg η_k))).trans_eq
      (by ring)

private lemma diag_single_step
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (dk : C(Set.Icc (0 : ℝ) 1, ℂ))
    {C_A θ η : ℝ} (hCA_pos : 0 < C_A) (hA_le : ∀ t, ‖A t‖ ≤ C_A) (hdk_le : ∀ t, ‖dk t‖ ≤ C_A)
    (hθ : 0 < θ) (hη_pos : 0 < η) (hη_le4 : η ≤ 1 / 4) (hη_le_θ : 4 * C_A * η ^ 2 ≤ θ / 4)
    (M : ℕ → Submodule ℂ H) (hM : ∀ j, IsClosed (M j : Set H))
    (hM_ortho : Pairwise (fun j l ↦ M j ⟂ M l)) (y_dense : ℕ → H) (k : ℕ) {mod_k : ℝ → ℝ}
    (hexact_k : ∀ (N : Submodule ℂ (M k)), IsClosed (N : Set (M k)) →
      FiniteDimensional ℂ (M k ⧸ N) → ∃ u : C(Set.Icc (0 : ℝ) 1, M k),
        (∀ t, u t ∈ N) ∧ (∀ t, ‖u t‖ = 1) ∧ (∀ t, ⟪(u t : H), A t (u t : H)⟫_ℂ = dk t) ∧
        HasModulusOfContinuity (fun t ↦ (u t : H)) mod_k)
    (happrox_k : ∀ (N : Submodule ℂ (M k)), IsClosed (N : Set (M k)) →
      FiniteDimensional ℂ (M k ⧸ N) → ∀ (d' : C(Set.Icc (0 : ℝ) 1, ℂ)), (∀ t, ‖d' t - dk t‖ < θ) →
        (∀ t, (∀ x : H, (⟪x, A t x⟫_ℂ).im = 0) → (dk t).im = 0 → (d' t).im = 0) →
        ∀ η₀ > 0, ∃ r : C(Set.Icc (0 : ℝ) 1, M k), (∀ t, r t ∈ N) ∧ (∀ t, ‖r t‖ = 1) ∧
          (∀ t, ‖⟪(r t : H), A t (r t : H)⟫_ℂ - d' t‖ ≤ η₀))
    (f : Fin k → C(Set.Icc (0 : ℝ) 1, H)) (hinv : diagPrefixInv M y_dense η k f) :
    ∃ (v_k u_k : C(Set.Icc (0 : ℝ) 1, H)), diagPrefixInv M y_dense η (k + 1) (Fin.snoc f v_k) ∧
      (∀ t, ⟪v_k t, A t (v_k t)⟫_ℂ = dk t) ∧ HasModulusOfContinuity u_k mod_k ∧
      (∀ t, ‖v_k t - u_k t‖ ≤ (5 / 2 + 12 * Real.sqrt (8 * C_A / θ)) * diagEtaSeq η k) := by
  obtain ⟨hf_orth, hf_amb, hf_prod⟩ := hinv
  have : CompleteSpace (M k) := (hM k).completeSpace_coe
  have : (M k).HasOrthogonalProjection := .ofCompleteSpace (M k)
  let y_k : C(Set.Icc (0 : ℝ) 1, H) := ⟨fun t ↦ y_dense (twoVal (k + 1)) -
    ∑ i : Fin k, ⟪f i t, y_dense (twoVal (k + 1))⟫_ℂ • f i t, by fun_prop⟩
  have hyk_orth_f (t) (i₀ : Fin k) : ⟪f i₀ t, y_k t⟫_ℂ = 0 := by
    change ⟪f i₀ t, y_dense _ - ∑ i : Fin k, ⟪f i t, y_dense _⟫_ℂ • f i t⟫_ℂ = 0
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single i₀]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, (hf_orth t).1 i₀]; simp
    · intro i _ hne; rw [inner_smul_right, (hf_orth t).2 hne.symm, mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i₀))
  let η_k : ℝ := diagEtaSeq η k; have hηk_pos : 0 < η_k := div_pos hη_pos (by positivity)
  have hηk_le4 : η_k ≤ 1 / 4 := (diagEtaSeq_le hη_pos.le k).trans hη_le4
  let b_k : ℝ := Real.sqrt (diagBProd η (twoVal (k + 1)) k * (1 - η_k ^ 2 / 4))
  have hbk_sq : b_k ^ 2 = diagBProd η (twoVal (k + 1)) k * (1 - η_k ^ 2 / 4) := Real.sq_sqrt
    (mul_nonneg (diagBProd_pos hη_pos hη_le4 _ k).le (factor_bds hη_pos hη_le4 k).1.le)
  have hbk_pos : 0 < b_k := Real.sqrt_pos.mpr
    (mul_pos (diagBProd_pos hη_pos hη_le4 _ k) (factor_bds hη_pos hη_le4 k).1)
  let bk_fn : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ max b_k ‖y_k t‖, by fun_prop⟩
  let δ_k : ℝ := (θ / 2) * (η_k / 24) ^ 2; let P_Mk : H →L[ℂ] M k := (M k).orthogonalProjectionOnto
  let F_y : Submodule ℂ (M k) := Submodule.span ℂ
    (Set.range fun j : Fin (k + 1) ↦ P_Mk (y_dense (twoVal (j.1 + 1))))
  have : FiniteDimensional ℂ F_y := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : FiniteDimensional ℂ (M k ⧸ F_yᗮ) := finiteDimensional_quotient_orthogonal F_y
  have hinv_c : Continuous (fun t ↦ (((bk_fn t : ℝ) : ℂ)⁻¹)) :=
    (Complex.ofRealCLM.continuous.comp bk_fn.continuous).inv₀
      fun t ↦ Complex.ofReal_ne_zero.mpr (hbk_pos.trans_le (le_max_left _ _)).ne'
  obtain ⟨N_k, hNk_le, hNk_cl, hNk_codim, hNk_near⟩ := comp_near_orthogonal
    ((isCompact_range (P_Mk.continuous.comp
      (Continuous.smul hinv_c (A.continuous.clm_apply y_k.continuous)))).union
      (isCompact_range (P_Mk.continuous.comp (Continuous.smul hinv_c
        ((ContinuousLinearMap.adjoint.continuous.comp A.continuous).clm_apply y_k.continuous)))))
    F_y.isClosed_orthogonal (by positivity : 0 < δ_k)
  obtain ⟨u_M, huM_mem, huM_unit, huM_quad, huM_mod⟩ := hexact_k N_k hNk_cl hNk_codim
  let u_k : C(Set.Icc (0 : ℝ) 1, H) := ⟨fun t ↦ (u_M t : H), by fun_prop⟩
  let den_fn : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ bk_fn t ^ 2 - η_k ^ 2 * ‖y_k t‖ ^ 2, by fun_prop⟩
  have hden_ge (t) : (15 / 16) * bk_fn t ^ 2 ≤ den_fn t := by
    have hyb : ‖y_k t‖ ≤ bk_fn t := le_max_right b_k ‖y_k t‖
    have hsq : ‖y_k t‖ ^ 2 ≤ bk_fn t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyb 2
    have hη2 : η_k ^ 2 ≤ 1 / 16 := by nlinarith
    change (15 / 16) * bk_fn t ^ 2 ≤ bk_fn t ^ 2 - η_k ^ 2 * ‖y_k t‖ ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg η_k), sq_nonneg (bk_fn t)]
  have hden_pos (t) : 0 < den_fn t := (mul_pos (by norm_num)
    (sq_pos_of_pos (hbk_pos.trans_le (le_max_left _ _)))).trans_le (hden_ge t)
  let d_tilde_k : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun t ↦ ((bk_fn t ^ 2 / den_fn t : ℝ) : ℂ) * dk t -
    ((η_k ^ 2 / den_fn t : ℝ) : ℂ) * ⟪y_k t, A t (y_k t)⟫_ℂ,
    by fun_prop (disch := intro t; exact (hden_pos t).ne')⟩
  have hd_tilde_diff (t) : ‖d_tilde_k t - dk t‖ ≤ 4 * C_A * η_k ^ 2 :=
    diag_dtilde_bound (hA_le t) (hdk_le t) (le_max_right _ _) (hden_ge t) rfl (hden_pos t)
  have hε_step_lt : 4 * C_A * η_k ^ 2 < θ / 2 := by
    have hsq_le : η_k ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hηk_pos.le (diagEtaSeq_le hη_pos.le k) 2
    have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 4 * C_A by positivity); linarith
  obtain ⟨uk1, huk1_unit, huk1_quad, huk1_dist, huk1_mem_sup⟩ :=
    exact_unit_diagonal_of_realize A d_tilde_k (ε := 4 * C_A * η_k ^ 2) (θ := θ / 2)
      (by positivity) hε_step_lt u_k huM_unit
      (fun t ↦ by change ‖⟪(u_M t : H), A t (u_M t : H)⟫_ℂ - d_tilde_k t‖ ≤ _
                  rw [huM_quad t, norm_sub_rev]; exact hd_tilde_diff t) (M k) (hM k) N_k hNk_cl
      fun N hN_c hN_f d' hd'_lt hd'_im η₀ hη₀ ↦ happrox_k N hN_c hN_f d'
        (fun t ↦ (norm_sub_le_norm_sub_add_norm_sub (d' t) (d_tilde_k t) (dk t)).trans_lt
          (by linarith [hd'_lt t, hd_tilde_diff t]))
        (fun t hA_im hdk_im ↦ hd'_im t hA_im <| by
          change (((bk_fn t ^ 2 / den_fn t : ℝ) : ℂ) * dk t -
            ((η_k ^ 2 / den_fn t : ℝ) : ℂ) * ⟪y_k t, A t (y_k t)⟫_ℂ).im = 0
          rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_im,
            hdk_im, hA_im (y_k t)]; ring) η₀ hη₀
  have huk1_in_Nk (t) : ∃ m ∈ N_k, (m : H) = uk1 t := by
    have hle : Submodule.span ℂ {u_k t} ≤ N_k.map (M k).subtype :=
      (Submodule.span_singleton_le_iff_mem (u_k t) _).mpr ⟨u_M t, huM_mem t, rfl⟩
    exact Submodule.mem_map.mp ((sup_eq_right.mpr hle) ▸ huk1_mem_sup t)
  let U_k : Submodule ℂ H := (⨆ j ∈ Finset.range k, M j) ⊔
    (⨆ j ∈ Finset.range (k + 1), Submodule.span ℂ {y_dense (twoVal (j + 1))})
  have hamb_le_Uk : diagAmbSpan M y_dense k ≤ U_k := sup_le le_sup_left <| le_sup_of_le_right <|
    iSup₂_le fun j hj ↦ le_biSup (fun i ↦ Submodule.span ℂ {y_dense (twoVal (i + 1))})
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  have hyk_in_U (t) : y_k t ∈ U_k := Submodule.sub_mem _ (Submodule.mem_sup_right <| le_biSup
    (fun i ↦ Submodule.span ℂ {y_dense (twoVal (i + 1))})
    (Finset.mem_range.mpr (Nat.lt_succ_self k)) (Submodule.mem_span_singleton_self _))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hamb_le_Uk (hf_amb i t)))
  have horth_U_Nk : ∀ z ∈ U_k, ∀ w ∈ N_k.map (M k).subtype, ⟪z, w⟫_ℂ = 0 := by
    rintro z hz _ ⟨m, hm, rfl⟩
    exact mem_orthogonal_of_ortho_subspaces_and_y hM hM_ortho y_dense k m (hNk_le hm) z hz
  have hyk_orth_uk1 (t) : ⟪uk1 t, y_k t⟫_ℂ = 0 := let ⟨m, hm, hm_eq⟩ := huk1_in_Nk t
    inner_eq_zero_symm.mp (horth_U_Nk (y_k t) (hyk_in_U t) (uk1 t) ⟨m, hm, hm_eq⟩)
  let c1_fn : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ Real.sqrt (1 - (η_k * ‖y_k t‖ / bk_fn t) ^ 2),
    by fun_prop (disch := intro t; exact (hbk_pos.trans_le (le_max_left _ _)).ne')⟩
  let uk2 : C(Set.Icc (0 : ℝ) 1, H) := ⟨fun t ↦ ((c1_fn t : ℝ) : ℂ) • uk1 t +
    ((η_k / bk_fn t : ℝ) : ℂ) • y_k t,
    by fun_prop (disch := intro t; exact (hbk_pos.trans_le (le_max_left _ _)).ne')⟩
  have huk2_bds (t) : ‖uk2 t‖ = 1 ∧ ‖uk2 t - uk1 t‖ ≤ 2 * η_k ∧
      ‖⟪uk2 t, A t (uk2 t)⟫_ℂ - dk t‖ ≤ 2 * δ_k := by
    have hbk_t : 0 < bk_fn t := hbk_pos.trans_le (le_max_left _ _)
    have hc1_sq : c1_fn t ^ 2 = 1 - (η_k * ‖y_k t‖ / bk_fn t) ^ 2 := Real.sq_sqrt (by
      have := div_nonneg (mul_nonneg hηk_pos.le (norm_nonneg (y_k t))) hbk_t.le
      have := (div_le_iff₀ hbk_t).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hηk_pos.le)
      nlinarith)
    obtain ⟨m₁, hm₁, hm₁_eq⟩ := huk1_in_Nk t
    have hm₁_unit : ‖m₁‖ = 1 := by rw [← Submodule.norm_coe, hm₁_eq, huk1_unit t]
    exact diag_uk2_step_bounds hbk_t (le_max_right _ _) (hden_pos t) hηk_pos hηk_le4
      (Real.sqrt_nonneg _) hc1_sq (huk1_unit t) (hyk_orth_uk1 t) rfl rfl (huk1_quad t)
      (by rw [← hm₁_eq, ← norm_inner_symm, Complex.ofReal_inv,
            ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
          exact hNk_near m₁ hm₁ hm₁_unit _ (Or.inl ⟨t, rfl⟩))
      (by rw [← ContinuousLinearMap.adjoint_inner_left, map_smul, ← hm₁_eq, Complex.ofReal_inv,
            ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
          exact hNk_near m₁ hm₁ hm₁_unit _ (Or.inr ⟨t, rfl⟩))
  obtain ⟨v_k, hvk_unit, hvk_quad, hvk_dist_uk2, hvk_mem_sup⟩ :=
    exact_unit_diagonal_of_realize A dk (by positivity)
      (by dsimp [δ_k]; nlinarith [show (η_k / 24) ^ 2 < 1 by nlinarith]) uk2
      (fun t ↦ (huk2_bds t).1) (fun t ↦ (huk2_bds t).2.2) (M k) (hM k) N_k hNk_cl happrox_k
  have hvk_dist_half (t) : ‖v_k t - uk2 t‖ ≤ η_k / 2 := (hvk_dist_uk2 t).trans_eq <| by
    rw [show 2 * δ_k / θ = (η_k / 24) ^ 2 by dsimp [δ_k]; field_simp [hθ.ne'],
      Real.sqrt_sq (by positivity)]; ring
  have hvk_in_sub (t) : v_k t ∈ Submodule.span ℂ {y_k t} ⊔ N_k.map (M k).subtype := by
    obtain ⟨m₁, hm₁, hm₁_eq⟩ := huk1_in_Nk t
    have hle : Submodule.span ℂ {uk2 t} ≤ Submodule.span ℂ {y_k t} ⊔ N_k.map (M k).subtype :=
      (Submodule.span_singleton_le_iff_mem (uk2 t) _).mpr <| Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨m₁, hm₁, hm₁_eq⟩))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    exact (sup_le hle le_sup_right) (hvk_mem_sup t)
  have hvk_orth_f (t) (i₀ : Fin k) : ⟪f i₀ t, v_k t⟫_ℂ = 0 := by
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp (hvk_in_sub t)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [← heq, inner_add_right, inner_smul_right, hyk_orth_f t i₀,
      horth_U_Nk (f i₀ t) (hamb_le_Uk (hf_amb i₀ t)) w hw, mul_zero, add_zero]
  let f' : Fin (k + 1) → C(Set.Icc (0 : ℝ) 1, H) := Fin.snoc f v_k
  refine ⟨v_k, u_k, ⟨fun t ↦ ?_, fun i t ↦ ?_, fun m t ↦ ?_⟩, hvk_quad, huM_mod, fun t ↦ ?_⟩
  · refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [inner_self_eq_norm_sq_to_K, hvk_unit t]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
      exact inner_eq_zero_symm.mp (hvk_orth_f t j')
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
      exact hvk_orth_f t i'
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact orthonormal_iff_ite.mp (hf_orth t) i' j'
  · have hUk_le : U_k ≤ diagAmbSpan M y_dense (k + 1) := sup_le_sup (iSup₂_le fun j hj ↦
      le_biSup M (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))) le_rfl
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hUk_le (hyk_in_U t))) <| by
        rintro _ ⟨m, -, rfl⟩
        exact Submodule.mem_sup_left (le_biSup M (Finset.mem_range.mpr (Nat.lt_succ_self k)) m.2))
        (hvk_in_sub t)
    · simp only [Fin.snoc_castSucc]; exact hUk_le (hamb_le_Uk (hf_amb i' t))
  · let err_k : H := y_dense m - ∑ i : Fin k, ⟪f i t, y_dense m⟫_ℂ • f i t
    have herr_step : y_dense m - ∑ i : Fin (k + 1), ⟪f' i t, y_dense m⟫_ℂ • f' i t =
        err_k - ⟪v_k t, err_k⟫_ℂ • v_k t := by
      rw [Fin.sum_univ_castSucc]; simp only [f', Fin.snoc_castSucc, Fin.snoc_last]
      have : ⟪v_k t, err_k⟫_ℂ = ⟪v_k t, y_dense m⟫_ℂ := by
        dsimp [err_k]; rw [inner_sub_right, inner_sum, Finset.sum_eq_zero fun i _ ↦ by
          rw [inner_smul_right, inner_eq_zero_symm.mp (hvk_orth_f t i), mul_zero], sub_zero]
      rw [this]; dsimp [err_k]; abel
    change ‖y_dense m - ∑ i : Fin (k + 1), ⟪f' i t, y_dense m⟫_ℂ • f' i t‖ ^ 2 ≤ _
    rw [herr_step, norm_sub_unit_proj_sq_eq (hvk_unit t) err_k]
    by_cases hm : twoVal (k + 1) = m
    · rw [diagBProd_succ η hm, show err_k = y_k t by subst hm; rfl]
      refine diag_bprod_drop hηk_pos hηk_le4 (hm ▸ hbk_sq) (y_k t) (v_k t) (uk2 t)
        (hm ▸ hf_prod (twoVal (k + 1)) t) (hvk_dist_half t) fun hyb ↦ ?_
      change ⟪((c1_fn t : ℝ) : ℂ) • uk1 t + ((η_k / bk_fn t : ℝ) : ℂ) • y_k t, y_k t⟫_ℂ = _
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        Complex.conj_ofReal, hyk_orth_uk1 t, mul_zero, zero_add, inner_self_eq_norm_sq_to_K,
        show bk_fn t = ‖y_k t‖ from max_eq_right hyb.le, Complex.ofReal_div, Complex.ofReal_mul, sq]
      field_simp [Complex.ofReal_ne_zero.mpr (hbk_pos.trans hyb).ne']; rfl
    · rw [show diagBProd η m (k + 1) = diagBProd η m k by
        simp [diagBProd, Finset.range_add_one, Finset.filter_insert, hm]]
      nlinarith [hf_prod m t, sq_nonneg ‖⟪v_k t, err_k⟫_ℂ‖]
  · have hd1 : ‖uk1 t - u_k t‖ ≤ 12 * Real.sqrt (8 * C_A / θ) * η_k := (huk1_dist t).trans_eq <| by
      rw [show 4 * C_A * η_k ^ 2 / (θ / 2) = (8 * C_A / θ) * η_k ^ 2 by field_simp [hθ.ne']; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hηk_pos.le]; ring
    linarith [norm_sub_le_norm_sub_add_norm_sub (v_k t) (uk2 t) (u_k t),
      norm_sub_le_norm_sub_add_norm_sub (uk2 t) (uk1 t) (u_k t), hvk_dist_half t, (huk2_bds t).2.1]

/-- Abstract continuous orthonormal diagonalization engine: given pairwise orthogonal closed
subspaces `M k` carrying exact 1D realizations with modulus control (`hexact`) and approximate 1D
realizations on `< θ`-balls around `d k` (`happrox`), constructs a sequence of continuous maps
`v : ℕ → C(Set.Icc (0 : ℝ) 1, H)` forming an orthonormal basis at every `t ∈ [0, 1]`, realizing
`⟪v n t, A t (v n t)⟫_ℂ = d n t`, and preserving equicontinuity. -/
theorem continuous_orthonormal_diagonal_of_local [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H)
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd_le : ∀ n t, ‖d n t‖ ≤ ‖A t‖) {θ : ℝ} (hθ : 0 < θ)
    (M : ℕ → Submodule ℂ H) (hM : ∀ k, IsClosed (M k : Set H))
    (hM_ortho : Pairwise (fun j k ↦ M j ⟂ M k))
    (mod_fn : (ℝ → ℝ) → (ℝ → ℝ))
    (hmod_fn : ∀ {δ}, IsModulusOfContinuity δ → IsModulusOfContinuity (mod_fn δ))
    (hexact : ∀ (k : ℕ) {δ_d : ℝ → ℝ}, HasModulusOfContinuity (d k) δ_d →
      ∀ (N : Submodule ℂ (M k)), IsClosed (N : Set (M k)) → FiniteDimensional ℂ (M k ⧸ N) →
        ∃ u : C(Set.Icc (0 : ℝ) 1, M k), (∀ t, u t ∈ N) ∧ (∀ t, ‖u t‖ = 1) ∧
          (∀ t, ⟪(u t : H), A t (u t : H)⟫_ℂ = d k t) ∧
          HasModulusOfContinuity (fun t ↦ (u t : H)) (mod_fn δ_d))
    (happrox : ∀ (k : ℕ) (N : Submodule ℂ (M k)),
      IsClosed (N : Set (M k)) → FiniteDimensional ℂ (M k ⧸ N) →
      ∀ (d' : C(Set.Icc (0 : ℝ) 1, ℂ)), (∀ t, ‖d' t - d k t‖ < θ) →
        (∀ _t, (∀ x : H, (⟪x, A _t x⟫_ℂ).im = 0) → (d k _t).im = 0 → (d' _t).im = 0) →
        ∀ η > 0, ∃ r : C(Set.Icc (0 : ℝ) 1, M k), (∀ t, r t ∈ N) ∧ (∀ t, ‖r t‖ = 1) ∧
          (∀ t, ‖⟪(r t : H), A t (r t : H)⟫_ℂ - d' t‖ ≤ η)) :
    ∃ v : ℕ → C(Set.Icc (0 : ℝ) 1, H), (∀ t, Orthonormal ℂ (fun n ↦ v n t)) ∧
      (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤) ∧
      (∃ b : Set.Icc (0 : ℝ) 1 → HilbertBasis ℕ ℂ H, ∀ t n, b t n = v n t) ∧
      (∀ n t, ⟪v n t, A t (v n t)⟫_ℂ = d n t) ∧
      (Equicontinuous (fun n t ↦ d n t) → Equicontinuous (fun n t ↦ v n t)) := by
  classical
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨y_dense, hy_unit, hy_span⟩ := exists_dense_unit_seq hinf
  have hA_bdd := (isCompact_range (continuous_norm.comp A.continuous)).bddAbove
  let C_A : ℝ := max 1 (sSup (Set.range fun t ↦ ‖A t‖))
  have hCA_pos : 0 < C_A := zero_lt_one.trans_le (le_max_left _ _)
  have hA_le (t) : ‖A t‖ ≤ C_A := (le_csSup hA_bdd ⟨t, rfl⟩).trans (le_max_right _ _)
  let η : ℝ := min (Real.sqrt (θ / C_A) / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_θ : 4 * C_A * η ^ 2 ≤ θ / 4 := by
    have h1 := pow_le_pow_left₀ hη_pos.le (min_le_left (Real.sqrt (θ / C_A) / 4) (1 / 4)) 2
    rw [div_pow, Real.sq_sqrt (div_nonneg hθ.le hCA_pos.le)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * C_A by positivity)
    rw [show 4 * C_A * (θ / C_A / 4 ^ 2) = θ / 4 by field_simp [hCA_pos.ne']] at h2; linarith
  let δ_used (k : ℕ) : ℝ → ℝ := if h : Equicontinuous (fun n t ↦ d n t) then
    Classical.choose (isEquicontinuousWith_of_equicontinuous h) else (d k).modulusOfContinuity
  have hδ_used (k : ℕ) : HasModulusOfContinuity (d k) (δ_used k) := by
    dsimp [δ_used]; split_ifs with h
    · exact (Classical.choose_spec
        (isEquicontinuousWith_of_equicontinuous h)).hasModulusOfContinuity k
    · exact hasModulusOfContinuity_modulusOfContinuity (d k)
  let C_diff : ℝ := 5 / 2 + 12 * Real.sqrt (8 * C_A / θ)
  let Pair (_ : ℕ) := C(Set.Icc (0 : ℝ) 1, H) × C(Set.Icc (0 : ℝ) 1, H)
  let StepSpec (k : ℕ) (prev : ∀ j : Fin k, Pair j) (cur : Pair k) : Prop :=
    let f : Fin k → C(Set.Icc (0 : ℝ) 1, H) := fun i ↦ (prev i).1
    diagPrefixInv M y_dense η k f → diagPrefixInv M y_dense η (k + 1) (Fin.snoc f cur.1) ∧
      (∀ t, ⟪cur.1 t, A t (cur.1 t)⟫_ℂ = d k t) ∧ HasModulusOfContinuity cur.2 (mod_fn (δ_used k)) ∧
      (∀ t, ‖cur.1 t - cur.2 t‖ ≤ C_diff * diagEtaSeq η k)
  obtain ⟨seq, hseq⟩ := exists_dep_seq_of_fin_step (X := Pair) (P := StepSpec) fun k prev ↦ by
    by_cases hinv : diagPrefixInv M y_dense η k (fun i ↦ (prev i).1)
    · obtain ⟨v_k, u_k, h1, h2, h3, h4⟩ := diag_single_step A (d k) hCA_pos hA_le
        (fun t ↦ (hd_le k t).trans (hA_le t)) hθ hη_pos (min_le_right _ _) hη_le_θ M hM hM_ortho
        y_dense k (hexact k (hδ_used k)) (happrox k) (fun i ↦ (prev i).1) hinv
      exact ⟨(v_k, u_k), fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨(0, 0), fun h ↦ False.elim (hinv h)⟩
  let v (k : ℕ) : C(Set.Icc (0 : ℝ) 1, H) := (seq k).1
  have hinv_all (k : ℕ) : diagPrefixInv M y_dense η k (fun i : Fin k ↦ v i) := by
    induction k with
    | zero => exact ⟨fun _ ↦ orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun m _ ↦ by simp [diagBProd, hy_unit m]⟩
    | succ k ih => exact (show Fin.snoc (fun i : Fin k ↦ v i) (v k) = fun i : Fin (k + 1) ↦ v i
        by ext i t; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp) ▸ ((hseq k) ih).1
  have hv_orth (t) : Orthonormal ℂ (fun n ↦ v n t) := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [Fin.ext_iff] using orthonormal_iff_ite.mp ((hinv_all (max i j + 1)).1 t)
      ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  have hv_dense (t) : (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤ := by
    let K_t : Submodule ℂ H := (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure
    rw [eq_top_iff, ← hy_span]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun m ↦ ?_)) (Submodule.isClosed_topologicalClosure _)
    change y_dense m ∈ (K_t : Set H); rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (diagBProd_tendsto_zero hη_pos (min_le_right _ _) m)
      (ε ^ 2) (sq_pos_of_pos hε)
    have hlt : diagBProd η m k < ε ^ 2 := by
      have hd := hk k le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (diagBProd_pos hη_pos (min_le_right _ _) m k)] at hd
    refine ⟨∑ i : Fin k, ⟪v i t, y_dense m⟫_ℂ • v i t, Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩), ?_⟩
    rw [dist_eq_norm]; have := ((hinv_all k).2.2 m t).trans_lt hlt
    nlinarith [norm_nonneg (y_dense m - ∑ i : Fin k, ⟪v i t, y_dense m⟫_ℂ • v i t)]
  refine ⟨v, hv_orth, hv_dense, ⟨fun t ↦ HilbertBasis.mk (hv_orth t) (by rw [hv_dense t]),
    fun t n ↦ by rw [HilbertBasis.coe_mk]⟩, fun k t ↦ ((hseq k) (hinv_all k)).2.1 t,
    fun hd_equi ↦ ?_⟩
  have hu_equi : IsEquicontinuousWith (fun k t ↦ (seq k).2 t)
      (mod_fn (Classical.choose (isEquicontinuousWith_of_equicontinuous hd_equi))) := by
    refine ⟨hmod_fn (Classical.choose_spec (isEquicontinuousWith_of_equicontinuous hd_equi)).1,
      fun k t₁ t₂ ↦ ?_⟩
    have hmod_k := ((hseq k) (hinv_all k)).2.2.1
    simp only [δ_used, hd_equi, ↓reduceDIte] at hmod_k; exact hmod_k.dist_le t₁ t₂
  exact equicontinuous_of_uniform_approx hu_equi
    (by simpa using (diagEtaSeq_tendsto_zero η).const_mul C_diff)
    fun k t ↦ ((hseq k) (hinv_all k)).2.2.2 t

end ContinuousDiagonalEngine

end Papers.arxiv_2512_15467
