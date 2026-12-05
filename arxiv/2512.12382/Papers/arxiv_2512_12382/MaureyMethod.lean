module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, Isiaka Aremua, "Spectral
   Barron spaces of vector-valued functions on compact groups", arXiv:2512.12382,
   https://arxiv.org/abs/2512.12382v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Maurey Empirical Method and Rademacher Type-2 Banach Spaces

This module provides the elementary Hilbert-space Maurey empirical approximation lemma
(`maurey_hilbert_approx`), the Rademacher type-2 predicate `IsRademacherType2` for complex Banach
spaces, preservation of Rademacher type `2` under `L²(μ, B)` (`IsRademacherType2.lp_two_measure`),
and the Banach-space Maurey empirical approximation theorem (`maurey_rademacherType2_approx`) via
Pisier's symmetrization, supporting Section 4 and Remark 4.2(ii) of Yaogan Mensah and Isiaka
Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*
(`arXiv:2512.12382v4`).

## Main definitions

* `Papers.arxiv_2512_12382.IsRademacherType2`: Rademacher type-2 constant predicate for complex
  Banach spaces.

## Main statements

* `Papers.arxiv_2512_12382.maurey_hilbert_approx`: elementary Hilbert-space Maurey empirical
  approximation lemma over an arbitrary discrete index type `K`.
* `Papers.arxiv_2512_12382.isRademacherType2_hilbert`: every complex inner product space has
  Rademacher type `2` with constant `C = 1`.
* `Papers.arxiv_2512_12382.IsRademacherType2.lp_two_measure`: preservation of Rademacher type `2`
  with constant `C` under passing from `B` to `MeasureTheory.Lp B 2 μ` for any measure `μ`.
* `Papers.arxiv_2512_12382.maurey_rademacherType2_approx`: Maurey empirical approximation in
  complex Banach spaces of Rademacher type `2` via Pisier's symmetrization.

## References

* Y. Mensah, I. Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*,
  arXiv:2512.12382v4 (2026).
* G. Pisier, *Remarques sur un résultat non publié de B. Maurey*, Sém. Analyse Fonctionnelle
  (1980--1981), Exp. V.
* G. Pisier, *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge Univ. Press
  (1989).
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

/-! ### Elementary Hilbert-space Maurey empirical approximation -/

section MaureyHilbert

private theorem summable_mul_bounded {α : Type*} {w g : α → ℝ} (hw : Summable w)
    (hw0 : ∀ x, 0 ≤ w x) {M : ℝ} (hg : ∀ x, |g x| ≤ M) : Summable fun x ↦ w x * g x := by
  refine (hw.mul_left M).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hg x) (hw0 x)

private noncomputable def prodWeight {K : Type*} (p : K → ℝ) {n : ℕ} (ω : Fin n → K) : ℝ :=
  ∏ ℓ : Fin n, p (ω ℓ)

private theorem prodWeight_insertNth {K : Type*} (p : K → ℝ) {n : ℕ}
    (ℓ : Fin (n + 1)) (k : K) (ω' : Fin n → K) :
    prodWeight p (ℓ.insertNth k ω') = p k * prodWeight p ω' := by
  simp [prodWeight, Fin.prod_univ_succAbove _ ℓ]

private theorem prodWeight_nonneg {K : Type*} {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    {n : ℕ} (ω : Fin n → K) : 0 ≤ prodWeight p ω :=
  Finset.prod_nonneg fun ℓ _ ↦ hp0 (ω ℓ)

private theorem prodWeight_pos_iff {K : Type*} {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    {n : ℕ} {ω : Fin n → K} : 0 < prodWeight p ω ↔ ∀ ℓ, 0 < p (ω ℓ) := by
  refine ⟨fun h ℓ ↦ ?_, fun h ↦ Finset.prod_pos fun ℓ _ ↦ h ℓ⟩
  by_contra hle
  have hprod0 : prodWeight p ω = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ℓ) (le_antisymm (not_lt.mp hle) (hp0 (ω ℓ)))
  linarith

private theorem summable_and_tsum_prodWeight {K : Type*} {p : K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1) :
    ∀ n : ℕ, Summable (prodWeight p (n := n)) ∧ (∑' ω : Fin n → K, prodWeight p ω) = 1
  | 0 => ⟨Summable.of_finite, by simp [prodWeight]⟩
  | n + 1 => by
    obtain ⟨ih_sum, ih_one⟩ := summable_and_tsum_prodWeight hp0 hp_sum hp_one n
    let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ K) 0
    have hcomp : ∀ z : K × (Fin n → K), prodWeight p (e z) = p z.1 * prodWeight p z.2 :=
      fun ⟨k, ω'⟩ ↦ prodWeight_insertNth p 0 k ω'
    have hprod_sum : Summable (fun z : K × (Fin n → K) ↦ p z.1 * prodWeight p z.2) :=
      summable_mul_of_summable_norm hp_sum.norm ih_sum.norm
    have hprod_tsum : ∑' z : K × (Fin n → K), p z.1 * prodWeight p z.2 = 1 := by
      rw [← tsum_mul_tsum_of_summable_norm hp_sum.norm ih_sum.norm, hp_one, ih_one, mul_one]
    exact ⟨e.summable_iff.mp (by simpa only [Function.comp_def, hcomp] using hprod_sum),
      by rw [← e.tsum_eq]; simp_rw [hcomp, hprod_tsum]⟩

private theorem abs_re_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) {C : ℝ} (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) : |RCLike.re ⟪u, v⟫_ℂ| ≤ C ^ 2 := by
  calc
    |RCLike.re ⟪u, v⟫_ℂ| ≤ ‖⟪u, v⟫_ℂ‖ := by
      simpa [RCLike.re_eq_complex_re] using Complex.abs_re_le_norm ⟪u, v⟫_ℂ
    _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    _ ≤ C * C := mul_le_mul hu hv (norm_nonneg v) ((norm_nonneg u).trans hu)
    _ = C ^ 2 := (sq C).symm

private theorem tsum_prodWeight_marginal {K : Type*} {p : K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {n : ℕ} (ℓ : Fin (n + 1)) (F : K → (Fin n → K) → ℝ)
    {M : ℝ} (hF : ∀ k ω', |F k ω'| ≤ M) :
    ∑' ω : Fin (n + 1) → K, prodWeight p ω * F (ω ℓ) (ℓ.removeNth ω) =
      ∑' ω' : Fin n → K, prodWeight p ω' * ∑' k : K, p k * F k ω' := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ K) ℓ
  have hsum_P := (summable_and_tsum_prodWeight hp0 hp_sum hp_one n).1
  have hprod_sum := summable_mul_bounded (M := M)
    (summable_mul_of_summable_norm hp_sum.norm hsum_P.norm)
    (fun z : K × (Fin n → K) ↦ mul_nonneg (hp0 z.1) (prodWeight_nonneg hp0 z.2))
    fun z ↦ hF z.1 z.2
  have hfiber_k : ∀ k : K, Summable (fun ω' : Fin n → K ↦ p k * prodWeight p ω' * F k ω') :=
    fun k ↦ summable_mul_bounded (M := M) (hsum_P.mul_left (p k))
      (fun ω' ↦ mul_nonneg (hp0 k) (prodWeight_nonneg hp0 ω')) fun ω' ↦ hF k ω'
  have hfiber_ω' : ∀ ω' : Fin n → K,
      Summable (fun k : K ↦ prodWeight p ω' * (p k * F k ω')) := fun ω' ↦ by
    simpa only [mul_assoc, mul_left_comm (prodWeight p ω')] using
      summable_mul_bounded (M := M) (hp_sum.mul_left (prodWeight p ω'))
        (fun k ↦ mul_nonneg (prodWeight_nonneg hp0 ω') (hp0 k)) fun k ↦ hF k ω'
  rw [← e.tsum_eq]
  have hrew :
      (fun z : K × (Fin n → K) ↦ prodWeight p (e z) * F ((e z) ℓ) (ℓ.removeNth (e z))) =
      fun z : K × (Fin n → K) ↦ p z.1 * prodWeight p z.2 * F z.1 z.2 := by
    ext ⟨k, ω'⟩; simp [e, prodWeight_insertNth]
  rw [hrew, hprod_sum.tsum_prod' hfiber_k,
    ← Summable.tsum_comm' hprod_sum hfiber_k fun ω' ↦ by
      simpa only [mul_assoc, mul_left_comm (p _)] using hfiber_ω' ω']
  exact tsum_congr fun ω' ↦ by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

private theorem tsum_prob_inner_eq {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : K → ℝ} (_hp_sum : Summable p)
    {ψ : K → H} {g : H} (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) (u : H) :
    HasSum (fun k ↦ p k * RCLike.re ⟪ψ k, u⟫_ℂ) (RCLike.re ⟪g, u⟫_ℂ) := by
  let L : H →L[ℝ] ℝ :=
    { toFun := fun v ↦ RCLike.re ⟪v, u⟫_ℂ
      map_add' := fun v₁ v₂ ↦ by simp [inner_add_left]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul]
      cont := Complex.reCLM.continuous.comp (Continuous.inner continuous_id continuous_const) }
  have hgR : HasSum (fun k ↦ p k • ψ k) g := by
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact hg
  refine (hgR.mapL L).congr_fun fun k ↦ ?_
  change p k * RCLike.re ⟪ψ k, u⟫_ℂ = RCLike.re ⟪p k • ψ k, u⟫_ℂ
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul]

private theorem tsum_centered_inner_zero {K H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {p : K → ℝ} (hp_sum : Summable p)
    (hp_one : ∑' k, p k = 1) {ψ : K → H} {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) (u : H) :
    ∑' k : K, p k * RCLike.re ⟪ψ k - g, u⟫_ℂ = 0 := by
  have hsub := (tsum_prob_inner_eq hp_sum hg u).sub
    (by simpa only [hp_one, one_mul] using hp_sum.hasSum.mul_right (RCLike.re ⟪g, u⟫_ℂ))
  rw [sub_self] at hsub
  refine Eq.trans (tsum_congr fun k ↦ ?_) hsub.tsum_eq
  rw [inner_sub_left, map_sub, mul_sub]

private theorem tsum_variance_le_one {K H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p)
    (hp_one : ∑' k, p k = 1) {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) :
    ∑' k : K, p k * ‖ψ k - g‖ ^ 2 ≤ 1 := by
  have hnorm_sum : Summable fun k ↦ p k * ‖ψ k‖ ^ 2 :=
    hp_sum.of_nonneg_of_le (fun k ↦ mul_nonneg (hp0 k) (sq_nonneg _)) fun k ↦
      mul_le_of_le_one_right (hp0 k) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hψ k) 2)
  have hin_sum : Summable fun k ↦ p k * RCLike.re ⟪ψ k, g⟫_ℂ :=
    (tsum_prob_inner_eq hp_sum hg g).summable
  have hg_sum : Summable fun k ↦ p k * ‖g‖ ^ 2 := hp_sum.mul_right _
  have hexp : ∀ k, p k * ‖ψ k - g‖ ^ 2 =
      p k * ‖ψ k‖ ^ 2 - 2 * (p k * RCLike.re ⟪ψ k, g⟫_ℂ) + p k * ‖g‖ ^ 2 := fun k ↦ by
    rw [norm_sub_sq (𝕜 := ℂ)]; ring
  simp_rw [hexp]
  rw [Summable.tsum_add (hnorm_sum.sub (hin_sum.mul_left 2)) hg_sum,
    Summable.tsum_sub hnorm_sum (hin_sum.mul_left 2), tsum_mul_left,
    (tsum_prob_inner_eq hp_sum hg g).tsum_eq, tsum_mul_right, hp_one, one_mul,
    inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hle1 : ∑' k, p k * ‖ψ k‖ ^ 2 ≤ 1 :=
    (hnorm_sum.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (hp0 k)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hψ k) 2)) hp_sum).trans_eq hp_one
  linarith [sq_nonneg ‖g‖]

private theorem exists_omega_le_of_tsum_le {K : Type*} {p : K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {n : ℕ} {f : (Fin n → K) → ℝ} {B M : ℝ}
    (hf_bdd : ∀ ω, |f ω| ≤ M)
    (htsum : ∑' ω : Fin n → K, prodWeight p ω * f ω ≤ B) :
    ∃ ω : Fin n → K, (∀ ℓ, 0 < p (ω ℓ)) ∧ f ω ≤ B := by
  have hP := summable_and_tsum_prodWeight hp0 hp_sum hp_one n
  have hsum_f := summable_mul_bounded hP.1 (prodWeight_nonneg hp0) hf_bdd
  have hsum_B : Summable (fun ω : Fin n → K ↦ prodWeight p ω * B) := hP.1.mul_right B
  by_contra hcontra; push Not at hcontra
  have hle : ∀ ω, prodWeight p ω * B ≤ prodWeight p ω * f ω := fun ω ↦ by
    rcases eq_or_lt_of_le (prodWeight_nonneg hp0 ω) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left
        (hcontra ω ((prodWeight_pos_iff hp0).mp hpos)).le hpos.le
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, prodWeight p ω₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑' ω : Fin n → K, prodWeight p ω = 0 := by
      rw [show (fun ω : Fin n → K ↦ prodWeight p ω) = fun _ ↦ 0 from funext hall, tsum_zero]
    linarith [hP.2]
  have hω₀_pos : 0 < prodWeight p ω₀ := lt_of_le_of_ne (prodWeight_nonneg hp0 ω₀) hω₀.symm
  have hlt := mul_lt_mul_of_pos_left (hcontra ω₀ ((prodWeight_pos_iff hp0).mp hω₀_pos)) hω₀_pos
  have hstrict := hsum_B.tsum_lt_tsum hle hlt hsum_f
  rw [tsum_mul_right, hP.2, one_mul] at hstrict
  linarith

private noncomputable def empAvg {K H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ψ : K → H) {m : ℕ} (ω : Fin (m + 1) → K) : H :=
  ((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) • ∑ ℓ : Fin (m + 1), ψ (ω ℓ)

private theorem avg_norm_le_one {K H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {m : ℕ} (ω : Fin (m + 1) → K) :
    ‖empAvg ψ ω‖ ≤ 1 := by
  have hN_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcard : ∑ _ : Fin (m + 1), (1 : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
  rw [empAvg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
  calc
    ((m + 1 : ℕ) : ℝ)⁻¹ * ‖∑ ℓ : Fin (m + 1), ψ (ω ℓ)‖
        ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ ℓ : Fin (m + 1), ‖ψ (ω ℓ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (m + 1), (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hψ (ω ℓ)) (inv_nonneg.mpr hN_pos.le)
    _ = 1 := by rw [hcard, inv_mul_cancel₀ hN_pos.ne']

/-- **Elementary Hilbert-space Maurey empirical approximation lemma**: given a probability mass
function `p : K → ℝ` (`p ≥ 0`, `∑' k, p k = 1`) and vectors `ψ : K → H` with `‖ψ k‖ ≤ 1` in a
complex inner product space `H` having barycenter `HasSum (fun k ↦ (p k : ℂ) • ψ k) g`, for every
`n > 0` there exists `ω : Fin n → K` in the support of `p` (`∀ ℓ, 0 < p (ω ℓ)`) satisfying
`‖n⁻¹ • ∑ ℓ, ψ (ω ℓ) - g‖ ≤ 1 / √n`. -/
theorem maurey_hilbert_approx
    {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) {n : ℕ} (hn : 0 < n) :
    ∃ ω : Fin n → K, (∀ ℓ, 0 < p (ω ℓ)) ∧
      ‖((n : ℝ)⁻¹ : ℂ) • ∑ ℓ : Fin n, ψ (ω ℓ) - g‖ ≤ 1 / Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  let ϕ : K → H := fun k ↦ ψ k - g
  have hϕ_bound : ∀ k, ‖ϕ k‖ ≤ 1 + ‖g‖ := fun k ↦
    (norm_sub_le (ψ k) g).trans (by linarith [hψ k])
  let pairTerm : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → K) → ℝ :=
    fun ℓ₁ ℓ₂ ω ↦ RCLike.re ⟪ϕ (ω ℓ₁), ϕ (ω ℓ₂)⟫_ℂ
  have hP := (summable_and_tsum_prodWeight hp0 hp_sum hp_one (m + 1)).1
  have hpair_sum : ∀ ℓ₁ ℓ₂,
      Summable (fun ω : Fin (m + 1) → K ↦ prodWeight p ω * pairTerm ℓ₁ ℓ₂ ω) :=
    fun ℓ₁ ℓ₂ ↦ summable_mul_bounded hP (prodWeight_nonneg hp0) fun ω ↦
      abs_re_inner_le (ϕ (ω ℓ₁)) (ϕ (ω ℓ₂)) (hϕ_bound _) (hϕ_bound _)
  have hdiag : ∀ ℓ : Fin (m + 1),
      ∑' ω : Fin (m + 1) → K, prodWeight p ω * pairTerm ℓ ℓ ω ≤ 1 := fun ℓ ↦ by
    have hrew : (fun ω : Fin (m + 1) → K ↦ prodWeight p ω * pairTerm ℓ ℓ ω) =
        fun ω ↦ prodWeight p ω * (fun k (_ : Fin m → K) ↦ ‖ϕ k‖ ^ 2) (ω ℓ) (ℓ.removeNth ω) := by
      ext ω; simp only [pairTerm, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [hrew, tsum_prodWeight_marginal hp0 hp_sum hp_one ℓ (fun k _ ↦ ‖ϕ k‖ ^ 2) (fun k _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hϕ_bound k) 2)]
    simp_rw [tsum_mul_right, (summable_and_tsum_prodWeight hp0 hp_sum hp_one m).2, one_mul]
    exact tsum_variance_le_one hp0 hp_sum hp_one hψ hg
  have hoff : ∀ ℓ₁ ℓ₂ : Fin (m + 1), ℓ₁ ≠ ℓ₂ →
      ∑' ω : Fin (m + 1) → K, prodWeight p ω * pairTerm ℓ₁ ℓ₂ ω = 0 := by
    intro ℓ₁ ℓ₂ hne
    obtain ⟨ℓ₂', rfl⟩ := Fin.exists_succAbove_eq hne.symm
    let F : K → (Fin m → K) → ℝ := fun k ω' ↦ RCLike.re ⟪ϕ k, ϕ (ω' ℓ₂')⟫_ℂ
    have hrew : (fun ω : Fin (m + 1) → K ↦ prodWeight p ω * pairTerm ℓ₁ (ℓ₁.succAbove ℓ₂') ω) =
        fun ω ↦ prodWeight p ω * F (ω ℓ₁) (ℓ₁.removeNth ω) := by
      ext ω; simp only [pairTerm, F, Fin.removeNth_apply]
    rw [hrew, tsum_prodWeight_marginal hp0 hp_sum hp_one ℓ₁ F fun k ω' ↦
      abs_re_inner_le _ _ (hϕ_bound k) (hϕ_bound _)]
    dsimp only [F, ϕ]; simp_rw [tsum_centered_inner_zero hp_sum hp_one hg _, mul_zero, tsum_zero]
  have hnorm_expand : ∀ ω : Fin (m + 1) → K, ‖empAvg ψ ω - g‖ ^ 2 =
      N⁻¹ ^ 2 * ∑ ℓ₁ : Fin (m + 1), ∑ ℓ₂ : Fin (m + 1), pairTerm ℓ₁ ℓ₂ ω := fun ω ↦ by
    have hg_eq : ((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) • ∑ _ : Fin (m + 1), g = g := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hN_pos.ne'), one_smul]
    have hdiff : empAvg ψ ω - g = ((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) • ∑ ℓ, ϕ (ω ℓ) := by
      unfold empAvg; conv_lhs => rw [← hg_eq, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
      mul_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp only [map_sum, inner_sum, pairTerm, N]
  have hexp_sum : ∑' ω : Fin (m + 1) → K, prodWeight p ω * ‖empAvg ψ ω - g‖ ^ 2 ≤ N⁻¹ := by
    simp_rw [hnorm_expand]
    have hsw : ∀ ω, prodWeight p ω * (N⁻¹ ^ 2 * ∑ ℓ₁, ∑ ℓ₂, pairTerm ℓ₁ ℓ₂ ω) =
        N⁻¹ ^ 2 * ∑ ℓ₁, ∑ ℓ₂, prodWeight p ω * pairTerm ℓ₁ ℓ₂ ω := fun ω ↦ by
      simp only [Finset.mul_sum]; ring_nf
    simp_rw [hsw, tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun ℓ₁ _ ↦ summable_sum fun ℓ₂ _ ↦ hpair_sum ℓ₁ ℓ₂)]
    simp_rw [Summable.tsum_finsetSum (fun ℓ₂ _ ↦ hpair_sum _ ℓ₂)]
    have hsum_pair : ∑ ℓ₁ : Fin (m + 1), ∑ ℓ₂ : Fin (m + 1),
        ∑' ω : Fin (m + 1) → K, prodWeight p ω * pairTerm ℓ₁ ℓ₂ ω ≤ N := by
      calc
        ∑ ℓ₁, ∑ ℓ₂, ∑' ω, prodWeight p ω * pairTerm ℓ₁ ℓ₂ ω
            ≤ ∑ _ : Fin (m + 1), (1 : ℝ) := Finset.sum_le_sum fun ℓ₁ _ ↦ by
          rw [Finset.sum_eq_single ℓ₁]
          · exact hdiag ℓ₁
          · exact fun ℓ₂ _ hne ↦ hoff ℓ₁ ℓ₂ hne.symm
          · exact fun hmem ↦ absurd (Finset.mem_univ ℓ₁) hmem
        _ = N := by simp [N]
    calc
      N⁻¹ ^ 2 * ∑ ℓ₁, ∑ ℓ₂, ∑' ω, prodWeight p ω * pairTerm ℓ₁ ℓ₂ ω
          ≤ N⁻¹ ^ 2 * N := mul_le_mul_of_nonneg_left hsum_pair (sq_nonneg _)
      _ = N⁻¹ := by field_simp [hN_pos.ne']
  have hsq_bdd : ∀ ω : Fin (m + 1) → K, |‖empAvg ψ ω - g‖ ^ 2| ≤ (1 + ‖g‖) ^ 2 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by linarith [avg_norm_le_one hψ ω, norm_sub_le (empAvg ψ ω) g]) 2
  obtain ⟨ω, hω_pos, hω_le⟩ := exists_omega_le_of_tsum_le hp0 hp_sum hp_one hsq_bdd hexp_sum
  refine ⟨ω, hω_pos, ?_⟩
  have hsqrt := Real.sqrt_le_sqrt hω_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv, ← one_div] at hsqrt

end MaureyHilbert

/-! ### Rademacher type-2 Banach spaces and Pisier symmetrization -/

section RademacherType2

/-- Predicate asserting that a complex Banach space `B` has (uncentered) Rademacher type `2` with
constant `C ≥ 0`:
`(2⁻¹)^m ∑_{ε ∈ {±1}^m} ‖∑_{ℓ=1}^m ε_ℓ x_ℓ‖² ≤ C² ∑_{ℓ=1}^m ‖x_ℓ‖²`. -/
def IsRademacherType2 (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {m : ℕ} (x : Fin m → B),
    (2⁻¹ : ℝ) ^ m *
        ∑ ε : Fin m → Bool, ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ‖ ^ 2 ≤
      C ^ 2 * ∑ ℓ : Fin m, ‖x ℓ‖ ^ 2

/-- Equivalence characterizing `IsRademacherType2 B C`. -/
theorem isRademacherType2_iff (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] (C : ℝ) :
    IsRademacherType2 B C ↔
      0 ≤ C ∧ ∀ {m : ℕ} (x : Fin m → B),
        (2⁻¹ : ℝ) ^ m *
            ∑ ε : Fin m → Bool, ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ‖ ^ 2 ≤
          C ^ 2 * ∑ ℓ : Fin m, ‖x ℓ‖ ^ 2 := by
  unfold IsRademacherType2; rfl

private def rSign (b : Bool) : ℝ := if b then 1 else -1

private theorem sum_rSign_mul_rSign {m : ℕ} (ℓ₁ ℓ₂ : Fin m) :
    ∑ ε : Fin m → Bool, rSign (ε ℓ₁) * rSign (ε ℓ₂) =
      if ℓ₁ = ℓ₂ then (2 : ℝ) ^ m else 0 := by
  by_cases h : ℓ₁ = ℓ₂
  · subst h
    have hsq : ∀ b : Bool, rSign b * rSign b = 1 := fun b ↦ by cases b <;> norm_num [rSign]
    simp [hsq]
  · simp only [h, ↓reduceIte]
    let flip : (Fin m → Bool) → (Fin m → Bool) := fun ε ↦ Function.update ε ℓ₁ (!ε ℓ₁)
    have hflip_inv : Function.Involutive flip := fun ε ↦ by
      ext i; by_cases hi : i = ℓ₁ <;> simp [flip, hi]
    let e := hflip_inv.toPerm
    have hflip_neg : ∀ ε, rSign ((e ε) ℓ₁) * rSign ((e ε) ℓ₂) = -(rSign (ε ℓ₁) * rSign (ε ℓ₂)) :=
      fun ε ↦ by
        simp only [e, Function.Involutive.coe_toPerm, flip, Function.update_self,
          Function.update_of_ne (Ne.symm h)]
        cases ε ℓ₁ <;> cases ε ℓ₂ <;> norm_num [rSign]
    have hsum_eq := (Equiv.sum_comp e fun ε ↦ rSign (ε ℓ₁) * rSign (ε ℓ₂)).symm
    simp_rw [hflip_neg, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- Every complex inner product space has Rademacher type `2` with constant `C = 1`. -/
theorem isRademacherType2_hilbert (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :
    IsRademacherType2 A 1 := by
  refine ⟨zero_le_one, fun {m} x ↦ ?_⟩
  have hexp : ∀ ε : Fin m → Bool,
      ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ‖ ^ 2 =
        ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
          (rSign (ε ℓ₁) * rSign (ε ℓ₂)) * RCLike.re ⟪x ℓ₁, x ℓ₂⟫_ℂ := fun ε ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp only [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
    change RCLike.re ⟪rSign (ε ℓ₁) • x ℓ₁, rSign (ε ℓ₂) • x ℓ₂⟫_ℂ = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul, mul_assoc]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hsw :
      (∑ ℓ₁ : Fin m, ∑ ε : Fin m → Bool, ∑ ℓ₂ : Fin m,
        (rSign (ε ℓ₁) * rSign (ε ℓ₂)) * RCLike.re ⟪x ℓ₁, x ℓ₂⟫_ℂ) =
      ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
        (∑ ε : Fin m → Bool, rSign (ε ℓ₁) * rSign (ε ℓ₂)) * RCLike.re ⟪x ℓ₁, x ℓ₂⟫_ℂ :=
    Finset.sum_congr rfl fun ℓ₁ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ℓ₂ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsw]
  simp_rw [sum_rSign_mul_rSign]
  have hdiag : ∀ ℓ₁ : Fin m,
      (∑ ℓ₂ : Fin m, (if ℓ₁ = ℓ₂ then (2 : ℝ) ^ m else 0) * RCLike.re ⟪x ℓ₁, x ℓ₂⟫_ℂ) =
        (2 : ℝ) ^ m * ‖x ℓ₁‖ ^ 2 := fun ℓ₁ ↦ by
    rw [Finset.sum_eq_single ℓ₁]
    · simp only [↓reduceIte, inner_self_eq_norm_sq (𝕜 := ℂ)]
    · exact fun ℓ₂ _ hne ↦ by simp [hne.symm]
    · exact fun hmem ↦ absurd (Finset.mem_univ ℓ₁) hmem
  simp_rw [hdiag]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_pow, one_mul, one_pow, one_mul]

private theorem lp_coeFn_sum {G B : Type*} [MeasurableSpace G] [NormedAddCommGroup B]
    {p : ℝ≥0∞} {μ : Measure G} {κ : Type*} (S : Finset κ) (f : κ → MeasureTheory.Lp B p μ) :
    ((∑ ℓ ∈ S, f ℓ : MeasureTheory.Lp B p μ) : G → B) =ᵐ[μ] fun x ↦ ∑ ℓ ∈ S, f ℓ x := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero B p μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ ℓ ∈ s, f ℓ), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private theorem lp_real_smul_coeFn {G B : Type*} [MeasurableSpace G] [NormedAddCommGroup B]
    [NormedSpace ℂ B] {μ : Measure G} (r : ℝ) (y : MeasureTheory.Lp B 2 μ) :
    ((r • y : MeasureTheory.Lp B 2 μ) : G → B) =ᵐ[μ] fun g ↦ r • y g := by
  filter_upwards [Lp.coeFn_smul (algebraMap ℝ ℂ r) y] with g hg
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hg, Pi.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]

private theorem lp_rademacher_coeFn {G B : Type*} [MeasurableSpace G] [NormedAddCommGroup B]
    [NormedSpace ℂ B] {μ : Measure G} {m : ℕ} (x : Fin m → MeasureTheory.Lp B 2 μ)
    (ε : Fin m → Bool) :
    ((∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ : MeasureTheory.Lp B 2 μ) : G → B)
      =ᵐ[μ] fun g ↦ ∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ g := by
  refine (lp_coeFn_sum Finset.univ (fun ℓ ↦ (if ε ℓ then (1 : ℝ) else -1) • x ℓ)).trans ?_
  filter_upwards [ae_all_iff.mpr fun ℓ ↦ lp_real_smul_coeFn _ (x ℓ)] with g hg
  exact Finset.sum_congr rfl fun ℓ _ ↦ hg ℓ

private theorem lp_two_norm_sq_eq_integral {G B : Type*} [MeasurableSpace G]
    [NormedAddCommGroup B] {μ : Measure G} (y : MeasureTheory.Lp B 2 μ) :
    ‖y‖ ^ 2 = ∫ x, ‖y x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable y)]
  have htoReal : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [htoReal, ← Real.rpow_natCast ((∫ x, ‖y x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹)]
  simp_rw [Real.rpow_two]
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

/-- If `B` has Rademacher type `2` with constant `C`, then `MeasureTheory.Lp B 2 μ` also has
Rademacher type `2` with the same constant `C` for any measure `μ`. -/
theorem IsRademacherType2.lp_two_measure
    {G B : Type*} [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    [NormedAddCommGroup B] [NormedSpace ℂ B] {C : ℝ} (hB : IsRademacherType2 B C) :
    IsRademacherType2 (MeasureTheory.Lp B 2 μ) C := by
  refine ⟨hB.1, fun {m} x ↦ ?_⟩
  have hint_x : ∀ ℓ : Fin m, Integrable (fun g ↦ ‖x ℓ g‖ ^ 2) μ := fun ℓ ↦
    (Lp.memLp (x ℓ)).integrable_norm_pow (by norm_num)
  have hint_sum : ∀ ε : Fin m → Bool,
      Integrable (fun g ↦ ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ g‖ ^ 2) μ :=
    fun ε ↦
      ((Lp.memLp (∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ)).integrable_norm_pow
        (by norm_num)).congr ((lp_rademacher_coeFn x ε).mono fun g hg ↦ by simp only [hg])
  have hterm : ∀ ε : Fin m → Bool,
      ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ‖ ^ 2 =
        ∫ g, ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ g‖ ^ 2 ∂μ := fun ε ↦ by
    rw [lp_two_norm_sq_eq_integral]
    exact integral_congr_ae ((lp_rademacher_coeFn x ε).mono fun g hg ↦ by simp only [hg])
  calc
    (2⁻¹ : ℝ) ^ m *
        ∑ ε : Fin m → Bool, ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ‖ ^ 2
      = ∫ g, (2⁻¹ : ℝ) ^ m *
          ∑ ε : Fin m → Bool, ‖∑ ℓ : Fin m, (if ε ℓ then (1 : ℝ) else -1) • x ℓ g‖ ^ 2 ∂μ := by
        simp_rw [hterm]
        rw [← integral_finsetSum _ (fun ε _ ↦ hint_sum ε), ← integral_const_mul]
    _ ≤ ∫ g, C ^ 2 * ∑ ℓ : Fin m, ‖x ℓ g‖ ^ 2 ∂μ :=
      integral_mono ((integrable_finsetSum _ fun ε _ ↦ hint_sum ε).const_mul _)
        ((integrable_finsetSum _ fun ℓ _ ↦ hint_x ℓ).const_mul _) (fun g ↦ hB.2 (fun ℓ ↦ x ℓ g))
    _ = C ^ 2 * ∑ ℓ : Fin m, ‖x ℓ‖ ^ 2 := by
        simp_rw [lp_two_norm_sq_eq_integral]
        rw [← integral_finsetSum _ (fun ℓ _ ↦ hint_x ℓ), ← integral_const_mul]

section MaureyRademacher

variable {K H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem hasSum_prodWeight_eval_coord [CompleteSpace H]
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) {n : ℕ} (ℓ : Fin (n + 1)) :
    HasSum (fun ω : Fin (n + 1) → K ↦ prodWeight p ω • ψ (ω ℓ)) g := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ K) ℓ
  have hP_m := summable_and_tsum_prodWeight hp0 hp_sum hp_one n
  have hprod_sum :
      Summable (fun z : K × (Fin n → K) ↦ (p z.1 * prodWeight p z.2) • ψ z.1) := by
    refine (summable_mul_of_summable_norm hp_sum.norm hP_m.1.norm).of_norm_bounded fun ⟨k, ω'⟩ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hp0 k) (prodWeight_nonneg hp0 ω'))]
    exact mul_le_of_le_one_right (mul_nonneg (hp0 k) (prodWeight_nonneg hp0 ω')) (hψ k)
  have hfiber : ∀ ω' : Fin n → K,
      HasSum (fun k : K ↦ (p k * prodWeight p ω') • ψ k) (prodWeight p ω' • g) := fun ω' ↦ by
    have hgR : HasSum (fun k ↦ p k • ψ k) g := by
      simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact hg
    exact (hgR.mapL (prodWeight p ω' • ContinuousLinearMap.id ℝ H)).congr_fun fun k ↦ by
      simp [smul_smul]
  have hsw : Summable (fun z : (Fin n → K) × K ↦ (p z.2 * prodWeight p z.1) • ψ z.2) :=
    (Equiv.prodComm K (Fin n → K)).summable_iff.mp hprod_sum
  have hfib_prod : HasSum (fun ω' : Fin n → K ↦ ∑' k : K, (p k * prodWeight p ω') • ψ k) g :=
    (show HasSum (fun ω' : Fin n → K ↦ prodWeight p ω' • g) g by
      simpa only [hP_m.2, one_smul] using hP_m.1.hasSum.smul_const g).congr_fun
      fun ω' ↦ (hfiber ω').tsum_eq
  have heq_t : ∑' z : (Fin n → K) × K, (p z.2 * prodWeight p z.1) • ψ z.2 = g := by
    rw [hsw.tsum_prod' (fun ω' ↦ (hfiber ω').summable), hfib_prod.tsum_eq]
  have hhas_z : HasSum (fun z : K × (Fin n → K) ↦ (p z.1 * prodWeight p z.2) • ψ z.1) g :=
    ((Equiv.prodComm K (Fin n → K)).hasSum_iff
      (f := fun z : (Fin n → K) × K ↦ (p z.2 * prodWeight p z.1) • ψ z.2)).mpr
      (heq_t ▸ hsw.hasSum)
  have hcomp_e :
      ((fun ω : Fin (n + 1) → K ↦ prodWeight p ω • ψ (ω ℓ)) ∘ e) =
        fun z : K × (Fin n → K) ↦ (p z.1 * prodWeight p z.2) • ψ z.1 := by
    ext ⟨k, ω'⟩; simp [e, prodWeight_insertNth]
  exact (e.hasSum_iff (f := fun ω : Fin (n + 1) → K ↦ prodWeight p ω • ψ (ω ℓ))).mp
    (hcomp_e ▸ hhas_z)

private theorem tsum_jensen_sq {ι' : Type*} {w : ι' → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw_sum : Summable w) (hw_one : ∑' i, w i = 1) {f : ι' → ℝ} {M : ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_bdd : ∀ i, f i ≤ M) :
    (∑' i, w i * f i) ^ 2 ≤ ∑' i, w i * f i ^ 2 := by
  have hwf := summable_mul_bounded (g := f) (M := M) hw_sum hw0
    fun i ↦ (abs_of_nonneg (hf_nn i)).trans_le (hf_bdd i)
  have hwf2 := summable_mul_bounded (g := fun i ↦ f i ^ 2) (M := M ^ 2) hw_sum hw0
    fun i ↦ (abs_of_nonneg (sq_nonneg (f i))).trans_le (pow_le_pow_left₀ (hf_nn i) (hf_bdd i) 2)
  set m := ∑' i, w i * f i
  have hsq_nn : 0 ≤ ∑' i, w i * (f i - m) ^ 2 :=
    tsum_nonneg fun i ↦ mul_nonneg (hw0 i) (sq_nonneg _)
  have hexp : ∀ i, w i * (f i - m) ^ 2 = w i * f i ^ 2 - 2 * m * (w i * f i) + m ^ 2 * w i :=
    fun i ↦ by ring
  simp_rw [hexp] at hsq_nn
  rw [Summable.tsum_add (hwf2.sub (hwf.mul_left (2 * m))) (hw_sum.mul_left (m ^ 2)),
    Summable.tsum_sub hwf2 (hwf.mul_left (2 * m)), tsum_mul_left, tsum_mul_left, hw_one,
    mul_one] at hsq_nn
  have hm : ∑' i, w i * f i = m := rfl
  rw [hm] at hsq_nn
  linarith

private theorem hasSum_prodWeight_empAvg [CompleteSpace H]
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) (m : ℕ) :
    HasSum (fun ω : Fin (m + 1) → K ↦ prodWeight p ω • empAvg ψ ω) g := by
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hcoord : ∀ ℓ : Fin (m + 1),
      HasSum (fun ω' : Fin (m + 1) → K ↦ prodWeight p ω' • (N⁻¹ • ψ (ω' ℓ))) (N⁻¹ • g) :=
    fun ℓ ↦ ((hasSum_prodWeight_eval_coord hp0 hp_sum hp_one hψ hg ℓ).mapL
      (N⁻¹ • ContinuousLinearMap.id ℝ H)).congr_fun fun ω' ↦ by
        simp [smul_comm (prodWeight p ω') N⁻¹]
  have hsum_ℓ := hasSum_sum (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun ℓ ω' ↦ prodWeight p ω' • (N⁻¹ • ψ (ω' ℓ))) (fun ℓ _ ↦ hcoord ℓ)
  have hrhs : ∑ _ : Fin (m + 1), (N⁻¹ • g) = g := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, N]
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  rw [hrhs] at hsum_ℓ
  have halg (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, RCLike.ofReal_re])
      (by rw [Complex.ofReal_im, ← RCLike.im_eq_complex_im, RCLike.ofReal_im])
  refine hsum_ℓ.congr_fun fun ω' ↦ ?_
  simp only [empAvg, RCLike.real_smul_eq_coe_smul (K := ℂ), Finset.smul_sum,
    map_inv₀ (algebraMap ℝ ℂ), halg, N]

private theorem norm_barycenter_le_one [CompleteSpace H]
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) : ‖g‖ ≤ 1 := by
  have h0 := hasSum_prodWeight_eval_coord hp0 hp_sum hp_one hψ hg (n := 0) 0
  have hP1 := summable_and_tsum_prodWeight hp0 hp_sum hp_one 1
  have hnorm_sum : Summable fun ω : Fin 1 → K ↦ ‖prodWeight p ω • ψ (ω 0)‖ :=
    hP1.1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (prodWeight_nonneg hp0 ω)]
      exact mul_le_of_le_one_right (prodWeight_nonneg hp0 ω) (hψ (ω 0))
  have hts := norm_tsum_le_tsum_norm hnorm_sum
  rw [h0.tsum_eq] at hts
  refine hts.trans ((hnorm_sum.tsum_le_tsum (fun ω ↦ ?_) hP1.1).trans_eq hP1.2)
  rw [norm_smul, Real.norm_of_nonneg (prodWeight_nonneg hp0 ω)]
  exact mul_le_of_le_one_right (prodWeight_nonneg hp0 ω) (hψ (ω 0))

private theorem pisier_symmetrize_sq [CompleteSpace H]
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) (m : ℕ) :
    ∑' ω : Fin (m + 1) → K, prodWeight p ω * ‖empAvg ψ ω - g‖ ^ 2 ≤
      ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2 := by
  have hP := summable_and_tsum_prodWeight hp0 hp_sum hp_one (m + 1)
  have hX_hasSum := hasSum_prodWeight_empAvg hp0 hp_sum hp_one hψ hg m
  have hsub2 : ∀ ω ω' : Fin (m + 1) → K, ‖empAvg ψ ω - empAvg ψ ω'‖ ≤ 2 := fun ω ω' ↦ by
    linarith [norm_sub_le (empAvg ψ ω) (empAvg ψ ω'),
      avg_norm_le_one (m := m) hψ ω, avg_norm_le_one (m := m) hψ ω']
  have hsym_pt : ∀ ω : Fin (m + 1) → K, ‖empAvg ψ ω - g‖ ^ 2 ≤
      ∑' ω' : Fin (m + 1) → K, prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ ^ 2 := by
    intro ω
    have hconst : HasSum (fun ω' : Fin (m + 1) → K ↦ prodWeight p ω' • empAvg ψ ω)
        (empAvg ψ ω) := by simpa only [hP.2, one_smul] using hP.1.hasSum.smul_const (empAvg ψ ω)
    have hdiff_sum :
        HasSum (fun ω' : Fin (m + 1) → K ↦ prodWeight p ω' • (empAvg ψ ω - empAvg ψ ω'))
          (empAvg ψ ω - g) := by
      simpa only [smul_sub] using hconst.sub hX_hasSum
    have hdiff_norm : Summable fun ω' : Fin (m + 1) → K ↦
        ‖prodWeight p ω' • (empAvg ψ ω - empAvg ψ ω')‖ :=
      (hP.1.mul_right 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ω' ↦ by
        rw [norm_smul, Real.norm_of_nonneg (prodWeight_nonneg hp0 ω')]
        exact mul_le_mul_of_nonneg_left (hsub2 ω ω') (prodWeight_nonneg hp0 ω')
    have hnorm_le : ‖empAvg ψ ω - g‖ ≤
        ∑' ω' : Fin (m + 1) → K, prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ := by
      have hts := norm_tsum_le_tsum_norm hdiff_norm
      rw [hdiff_sum.tsum_eq] at hts
      exact hts.trans_eq (tsum_congr fun ω' ↦ by
        rw [norm_smul, Real.norm_of_nonneg (prodWeight_nonneg hp0 ω')])
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (tsum_jensen_sq (prodWeight_nonneg hp0) hP.1 hP.2 (fun _ ↦ norm_nonneg _) (hsub2 ω))
  have hP2_sum := summable_mul_of_summable_norm hP.1.norm hP.1.norm
  have hXX_sum : Summable (fun z : (Fin (m + 1) → K) × (Fin (m + 1) → K) ↦
      prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2) :=
    summable_mul_bounded hP2_sum (M := 4)
      (fun z ↦ mul_nonneg (prodWeight_nonneg hp0 z.1) (prodWeight_nonneg hp0 z.2)) fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hsub2 z.1 z.2) 2).trans_eq (by norm_num)
  have hg_norm := norm_barycenter_le_one hp0 hp_sum hp_one hψ hg
  have hXg_sum := summable_mul_bounded hP.1 (prodWeight_nonneg hp0) (M := 4)
    fun (ω : Fin (m + 1) → K) ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h2 : ‖empAvg ψ ω - g‖ ≤ 2 := by
        linarith [norm_sub_le (empAvg ψ ω) g, avg_norm_le_one (m := m) hψ ω, hg_norm]
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)
  have houter_sum : Summable fun ω : Fin (m + 1) → K ↦
      prodWeight p ω *
        ∑' ω' : Fin (m + 1) → K, prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ ^ 2 := by
    have heq : (fun ω : Fin (m + 1) → K ↦ prodWeight p ω *
        ∑' ω' : Fin (m + 1) → K, prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ ^ 2) =
      fun ω ↦ ∑' ω', prodWeight p ω * prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ ^ 2 :=
      funext fun ω ↦ by rw [← tsum_mul_left]; exact tsum_congr fun ω' ↦ by ring
    rw [heq]; exact hXX_sum.prod
  calc
    ∑' ω, prodWeight p ω * ‖empAvg ψ ω - g‖ ^ 2
        ≤ ∑' ω, prodWeight p ω * ∑' ω', prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ ^ 2 :=
      hXg_sum.tsum_le_tsum (fun ω ↦ mul_le_mul_of_nonneg_left (hsym_pt ω)
        (prodWeight_nonneg hp0 ω)) houter_sum
    _ = ∑' ω, ∑' ω', prodWeight p ω * prodWeight p ω' * ‖empAvg ψ ω - empAvg ψ ω'‖ ^ 2 :=
      tsum_congr fun ω ↦ by rw [← tsum_mul_left]; exact tsum_congr fun ω' ↦ by ring
    _ = ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
          prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2 :=
      hXX_sum.tsum_prod.symm

private noncomputable def rademacherDiffAvg (ψ : K → H) {m : ℕ} (ε : Fin (m + 1) → Bool)
    (z : (Fin (m + 1) → K) × (Fin (m + 1) → K)) : ℝ :=
  ‖((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) •
    ∑ ℓ : Fin (m + 1), rSign (ε ℓ) • (ψ (z.1 ℓ) - ψ (z.2 ℓ))‖ ^ 2

private noncomputable def rademacherSumSq (ψ : K → H) {m : ℕ}
    (z : (Fin (m + 1) → K) × (Fin (m + 1) → K)) : ℝ :=
  ∑ ε : Fin (m + 1) → Bool, rademacherDiffAvg ψ ε z

private theorem rademacherDiffAvg_le_four {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {m : ℕ}
    (ε : Fin (m + 1) → Bool) (z : (Fin (m + 1) → K) × (Fin (m + 1) → K)) :
    rademacherDiffAvg ψ ε z ≤ 4 := by
  have hN_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcard : ∑ _ : Fin (m + 1), (2 : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by simp [mul_comm]
  have hnorm : ‖((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) •
      ∑ ℓ : Fin (m + 1), rSign (ε ℓ) • (ψ (z.1 ℓ) - ψ (z.2 ℓ))‖ ≤ 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
    calc
      ((m + 1 : ℕ) : ℝ)⁻¹ * ‖∑ ℓ, rSign (ε ℓ) • (ψ (z.1 ℓ) - ψ (z.2 ℓ))‖
          ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ ℓ, ‖rSign (ε ℓ) • (ψ (z.1 ℓ) - ψ (z.2 ℓ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (m + 1), (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have hr : |rSign (ε ℓ)| = 1 := by cases ε ℓ <;> norm_num [rSign]
          rw [hr, one_mul]
          linarith [norm_sub_le (ψ (z.1 ℓ)) (ψ (z.2 ℓ)), hψ (z.1 ℓ), hψ (z.2 ℓ)])
          (inv_nonneg.mpr hN_pos.le)
      _ = 2 := by rw [hcard, ← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ)⁻¹ 2, mul_assoc,
        inv_mul_cancel₀ hN_pos.ne', mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by norm_num)

private theorem prodWeight_swap_rademacher (p : K → ℝ) (ψ : K → H) {m : ℕ}
    (ε : Fin (m + 1) → Bool) :
    ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2 =
      ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * rademacherDiffAvg ψ ε z := by
  let swap : (Fin (m + 1) → K) × (Fin (m + 1) → K) →
      (Fin (m + 1) → K) × (Fin (m + 1) → K) :=
    fun z ↦ (fun ℓ ↦ if ε ℓ then z.1 ℓ else z.2 ℓ, fun ℓ ↦ if ε ℓ then z.2 ℓ else z.1 ℓ)
  have hinv : Function.Involutive swap := fun ⟨ω, ω'⟩ ↦ by
    ext ℓ <;> by_cases hε : ε ℓ <;> simp [swap, hε]
  let eSwap := hinv.toPerm
  rw [← eSwap.tsum_eq]
  refine tsum_congr fun ⟨ω, ω'⟩ ↦ ?_
  have hpw : prodWeight p (eSwap (ω, ω')).1 * prodWeight p (eSwap (ω, ω')).2 =
      prodWeight p ω * prodWeight p ω' := by
    simp only [eSwap, Function.Involutive.coe_toPerm, swap, prodWeight]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by cases ε ℓ <;> simp [mul_comm]
  have hXdiff : empAvg ψ (eSwap (ω, ω')).1 - empAvg ψ (eSwap (ω, ω')).2 =
      ((((m + 1 : ℕ) : ℝ)⁻¹ : ℂ)) •
        ∑ ℓ : Fin (m + 1), rSign (ε ℓ) • (ψ (ω ℓ) - ψ (ω' ℓ)) := by
    simp only [empAvg, eSwap, Function.Involutive.coe_toPerm, swap, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by cases ε ℓ <;> simp [rSign, neg_sub]
  rw [hpw, hXdiff, rademacherDiffAvg]

private theorem rademacher_pair_bound {C : ℝ} (hH : IsRademacherType2 H C)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {m : ℕ}
    (z : (Fin (m + 1) → K) × (Fin (m + 1) → K)) :
    (2⁻¹ : ℝ) ^ (m + 1) * rademacherSumSq ψ z ≤ (2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
  have hN_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hN_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
  have hnorm_pull : ∀ ε : Fin (m + 1) → Bool, rademacherDiffAvg ψ ε z =
      ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖∑ ℓ : Fin (m + 1), (if ε ℓ then (1 : ℝ) else -1) •
        (ψ (z.1 ℓ) - ψ (z.2 ℓ))‖ ^ 2 := fun ε ↦ by
    rw [rademacherDiffAvg, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hN_pos.le, mul_pow]; rfl
  have hsum4 : ∑ ℓ : Fin (m + 1), ‖ψ (z.1 ℓ) - ψ (z.2 ℓ)‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * 4 := by
    calc
      ∑ ℓ : Fin (m + 1), ‖ψ (z.1 ℓ) - ψ (z.2 ℓ)‖ ^ 2 ≤ ∑ _ : Fin (m + 1), (4 : ℝ) :=
        Finset.sum_le_sum fun ℓ _ ↦ by
          have h2 : ‖ψ (z.1 ℓ) - ψ (z.2 ℓ)‖ ≤ 2 := by
            linarith [norm_sub_le (ψ (z.1 ℓ)) (ψ (z.2 ℓ)), hψ (z.1 ℓ), hψ (z.2 ℓ)]
          exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)
      _ = ((m + 1 : ℕ) : ℝ) * 4 := by simp
  calc
    (2⁻¹ : ℝ) ^ (m + 1) * rademacherSumSq ψ z
        = ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ((2⁻¹ : ℝ) ^ (m + 1) * ∑ ε : Fin (m + 1) → Bool,
            ‖∑ ℓ, (if ε ℓ then (1 : ℝ) else -1) • (ψ (z.1 ℓ) - ψ (z.2 ℓ))‖ ^ 2) := by
      simp only [rademacherSumSq]; simp_rw [hnorm_pull]; rw [← Finset.mul_sum]; ring
    _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (C ^ 2 * ∑ ℓ, ‖ψ (z.1 ℓ) - ψ (z.2 ℓ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hH.2 _) (sq_nonneg _)
    _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (C ^ 2 * (((m + 1 : ℕ) : ℝ) * 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum4 (sq_nonneg _)) (sq_nonneg _)
    _ = (2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ) := by field_simp [hN_ne]; ring

private theorem rademacher_symmetrize_avg_eq
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) (m : ℕ) :
    ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2 =
      ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * ((2⁻¹ : ℝ) ^ (m + 1) * rademacherSumSq ψ z) := by
  have hP := (summable_and_tsum_prodWeight hp0 hp_sum hp_one (m + 1)).1
  have hP2_sum := summable_mul_of_summable_norm hP.norm hP.norm
  have hrad_sum : ∀ ε : Fin (m + 1) → Bool,
      Summable (fun z : (Fin (m + 1) → K) × (Fin (m + 1) → K) ↦
        prodWeight p z.1 * prodWeight p z.2 * rademacherDiffAvg ψ ε z) := fun ε ↦
    summable_mul_bounded hP2_sum (M := 4)
      (fun z ↦ mul_nonneg (prodWeight_nonneg hp0 z.1) (prodWeight_nonneg hp0 z.2))
      fun z ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (rademacherDiffAvg_le_four hψ ε z)
  have havg : (2⁻¹ : ℝ) ^ (m + 1) * ∑ _ : Fin (m + 1) → Bool,
      ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2 =
      ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
        prodWeight p z.1 * prodWeight p z.2 * ‖empAvg ψ z.1 - empAvg ψ z.2‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  rw [← havg, Finset.sum_congr rfl fun ε _ ↦ prodWeight_swap_rademacher p ψ ε,
    ← Summable.tsum_finsetSum (fun ε _ ↦ hrad_sum ε), ← tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  rw [rademacherSumSq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ε _ ↦ by ring

/-- **Banach-space Maurey empirical approximation lemma (Rademacher type `2`)**: given a
probability mass function `p : K → ℝ` (`p ≥ 0`, `∑' k, p k = 1`) and vectors `ψ : K → H` with
`‖ψ k‖ ≤ 1` in a complex Banach space `H` of Rademacher type `2` with constant `C` having
barycenter `HasSum (fun k ↦ (p k : ℂ) • ψ k) g`, for every `n > 0` there exists `ω : Fin n → K`
in the support of `p` (`∀ ℓ, 0 < p (ω ℓ)`) satisfying `‖n⁻¹ • ∑ ℓ, ψ (ω ℓ) - g‖ ≤ 2 * C / √n`. -/
theorem maurey_rademacherType2_approx [CompleteSpace H]
    {C : ℝ} (hH : IsRademacherType2 H C)
    {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k, p k = 1)
    {ψ : K → H} (hψ : ∀ k, ‖ψ k‖ ≤ 1) {g : H}
    (hg : HasSum (fun k ↦ (p k : ℂ) • ψ k) g) {n : ℕ} (hn : 0 < n) :
    ∃ ω : Fin n → K, (∀ ℓ, 0 < p (ω ℓ)) ∧
      ‖((n : ℝ)⁻¹ : ℂ) • ∑ ℓ : Fin n, ψ (ω ℓ) - g‖ ≤ 2 * C / Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hP := summable_and_tsum_prodWeight hp0 hp_sum hp_one (m + 1)
  have hP2_sum := summable_mul_of_summable_norm hP.1.norm hP.1.norm
  have hP2_one : ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
      prodWeight p z.1 * prodWeight p z.2 = 1 := by
    rw [← tsum_mul_tsum_of_summable_norm hP.1.norm hP.1.norm, hP.2, mul_one]
  have hS2_le : ∀ z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
      (2⁻¹ : ℝ) ^ (m + 1) * rademacherSumSq ψ z ≤ (2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ) :=
    fun z ↦ rademacher_pair_bound hH hψ z
  have hS2_sum : Summable fun z : (Fin (m + 1) → K) × (Fin (m + 1) → K) ↦
      prodWeight p z.1 * prodWeight p z.2 * ((2⁻¹ : ℝ) ^ (m + 1) * rademacherSumSq ψ z) :=
    summable_mul_bounded hP2_sum (M := (2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ))
      (fun z ↦ mul_nonneg (prodWeight_nonneg hp0 z.1) (prodWeight_nonneg hp0 z.2))
      fun z ↦ (abs_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_le (hS2_le z)
  have hexp_bound : ∑' ω : Fin (m + 1) → K, prodWeight p ω * ‖empAvg ψ ω - g‖ ^ 2 ≤
      (2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ) := calc
    ∑' ω, prodWeight p ω * ‖empAvg ψ ω - g‖ ^ 2
        ≤ ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
            prodWeight p z.1 * prodWeight p z.2 * ((2⁻¹ : ℝ) ^ (m + 1) * rademacherSumSq ψ z) :=
      (pisier_symmetrize_sq hp0 hp_sum hp_one hψ hg m).trans_eq
        (rademacher_symmetrize_avg_eq hp0 hp_sum hp_one hψ m)
    _ ≤ ∑' z : (Fin (m + 1) → K) × (Fin (m + 1) → K),
          prodWeight p z.1 * prodWeight p z.2 * ((2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ)) :=
      hS2_sum.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_left (hS2_le z)
        (mul_nonneg (prodWeight_nonneg hp0 z.1) (prodWeight_nonneg hp0 z.2)))
        (hP2_sum.mul_right _)
    _ = (2 * C) ^ 2 / ((m + 1 : ℕ) : ℝ) := by rw [tsum_mul_right, hP2_one, one_mul]
  have hg_norm := norm_barycenter_le_one hp0 hp_sum hp_one hψ hg
  have hsq_bdd : ∀ ω : Fin (m + 1) → K, |‖empAvg ψ ω - g‖ ^ 2| ≤ 4 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h2 : ‖empAvg ψ ω - g‖ ≤ 2 := by
      linarith [norm_sub_le (empAvg ψ ω) g, avg_norm_le_one (m := m) hψ ω, hg_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)
  obtain ⟨ω, hω_pos, hω_le⟩ := exists_omega_le_of_tsum_le hp0 hp_sum hp_one hsq_bdd hexp_bound
  refine ⟨ω, hω_pos, ?_⟩
  have hsqrt := Real.sqrt_le_sqrt hω_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg zero_le_two hH.1)] at hsqrt

end MaureyRademacher

end RademacherType2

end Papers.arxiv_2512_12382
