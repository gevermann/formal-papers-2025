module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2511_15086.Defs
public import Papers.arxiv_2511_15086.PureStateDichotomy

import PaperLib.Analysis.PositiveTrace

/-!
# Equivalence of Quasi-Strong and Ordinary Birkhoff–James Orthogonality on Compact Operators

Formalization of Theorem 4.1 (`\label{Ex-Thm}`) from Daptari, Igarashi, Nakamura, and Tanaka
(`arXiv:2511.15086`): for a separable infinite-dimensional complex Hilbert space $H$ and a
(possibly non-unital) $C^*$-algebra $\mathcal{K}(H) \subseteq A \subseteq \mathcal{B}(H)$,
quasi-strong Birkhoff–James orthogonality $\perp_q$ and ordinary Birkhoff–James orthogonality
$\perp_{BJ}$ coincide on $A$ if and only if $A = \mathcal{K}(H)$.

## Main declarations

- `Papers.«arxiv-2511.15086».bjEquivQuasiStrong_iff_eq_compactOperators`: Theorem 4.1
  (`\label{Ex-Thm}`).

## Source correspondence

- `main.tex` (`arXiv:2511.15086`):
  - Section 4 (`\label{Ex-Thm}`, Theorem 4.1):
    `bjEquivQuasiStrong_iff_eq_compactOperators`.
-/

public section

open Filter InnerProductSpace Set Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace

namespace Papers.arxiv_2511_15086

/-! ### Theorem 4.1 (`\label{Ex-Thm}`) -/

section SeparableCounterexample

private lemma exists_orthonormal_nat_zero_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {ξ₁ : H} (hξ₁ : ‖ξ₁‖ = 1) :
    ∃ b : ℕ → H, Orthonormal ℂ b ∧ b 0 = ξ₁ ∧ ∀ x : H, (∀ n : ℕ, ⟪b n, x⟫_ℂ = 0) → x = 0 := by
  have hs : Orthonormal ℂ ((↑) : ({ξ₁} : Set H) → H) :=
    ⟨fun ⟨_, hx⟩ ↦ (Set.mem_singleton_iff.mp hx) ▸ hξ₁,
     fun ⟨_, hx⟩ ⟨_, hy⟩ hne ↦ absurd (Subtype.ext ((Set.mem_singleton_iff.mp hx).trans
       (Set.mem_singleton_iff.mp hy).symm)) hne⟩
  obtain ⟨w, b₀, hsw, hb₀_coe⟩ := hs.exists_hilbertBasis_extension
  have hw_cnt : Countable w := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have : Countable D := hD_cnt.to_subtype
    choose f hf using fun i : w ↦ Metric.mem_closure_iff.mp
      (hD_dense.closure_eq ▸ Set.mem_univ (b₀ i)) (1 / 2 : ℝ) (by norm_num)
    refine Function.Injective.countable (f := fun i : w ↦ (⟨f i, (hf i).1⟩ : D)) fun i j hij ↦ ?_
    by_contra hne
    have hdist_sq : dist (b₀ i) (b₀ j) ^ 2 = 2 := by
      rw [dist_eq_norm, sub_eq_add_neg, norm_add_sq_complex, norm_neg, b₀.orthonormal.1 i,
        b₀.orthonormal.1 j, inner_neg_right, b₀.orthonormal.2 hne]; norm_num
    have hfi : f i = f j := congrArg Subtype.val hij
    have htri : dist (b₀ i) (b₀ j) < 1 := by
      calc dist (b₀ i) (b₀ j) ≤ dist (b₀ i) (f j) + dist (f j) (b₀ j) :=
            dist_triangle (b₀ i) (f j) (b₀ j)
        _ = dist (b₀ i) (f i) + dist (b₀ j) (f j) := by rw [hfi, dist_comm (f j) (b₀ j)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i).2 (hf j).2
        _ = 1 := by norm_num
    nlinarith [dist_nonneg (x := b₀ i) (y := b₀ j)]
  have hw_inf : Infinite w := by
    rw [← not_finite_iff_infinite]; intro hfin; have : Finite w := hfin
    let e_fin : (w → ℂ) ≃ₗ[ℂ] lp (fun _ : w ↦ ℂ) 2 :=
      { toFun := fun f ↦ ⟨f, memℓp_gen Summable.of_finite⟩, invFun := fun f ↦ f.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact hH (Module.Finite.equiv (e_fin.trans b₀.repr.symm.toLinearEquiv))
  let _ : Denumerable w := @Denumerable.ofEncodableOfInfinite w (Encodable.ofCountable w) hw_inf
  let e₀ : ℕ ≃ w := (Denumerable.eqv w).symm
  let e : ℕ ≃ w := (Equiv.swap 0 (e₀.symm ⟨ξ₁, hsw (Set.mem_singleton ξ₁)⟩)).trans e₀
  refine ⟨fun n ↦ b₀ (e n), b₀.orthonormal.comp e e.injective, by simp [e, hb₀_coe], fun x hx ↦ ?_⟩
  apply b₀.repr.injective; ext i
  rw [map_zero, b₀.repr_apply_apply]; simpa [e.apply_symm_apply] using hx (e.symm i)

private noncomputable def tailDiagTerm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : ℕ → H) (n : ℕ) : H →L[ℂ] H :=
  ((1 / (n + 2 : ℝ) : ℝ) : ℂ) • rankOne ℂ (b (n + 1)) (b (n + 1))

private lemma summable_tailDiagTerm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℕ → H} (hb : Orthonormal ℂ b) : Summable (tailDiagTerm b) := by
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨Finset.range N, fun s hs t ht ↦ ?_⟩; rw [dist_eq_norm]
  let D : H →L[ℂ] H := ∑ n ∈ s, tailDiagTerm b n - ∑ n ∈ t, tailDiagTerm b n
  have hsa_term (n : ℕ) : IsSelfAdjoint (tailDiagTerm b n) := by
    rw [IsSelfAdjoint, tailDiagTerm, star_smul, Complex.star_def, Complex.conj_ofReal,
      (rankOne_self_isSelfAdjoint (b (n + 1))).star_eq]
  have hD_sa : IsSelfAdjoint D :=
    (isSelfAdjoint_sum s _ fun n _ ↦ hsa_term n).sub (isSelfAdjoint_sum t _ fun n _ ↦ hsa_term n)
  rw [← hD_sa.numericalRadius_eq_opNorm]
  refine ((ContinuousLinearMap.numericalRadius_le_iff (by positivity)).mpr fun x hx ↦ ?_).trans_lt
    (half_lt_self hε)
  let S_fn : Finset ℕ → ℝ := fun u ↦ ∑ n ∈ u, 1 / (n + 2 : ℝ) * ‖⟪b (n + 1), x⟫_ℂ‖ ^ 2
  have hinner_D : ⟪x, D x⟫_ℂ = ((S_fn s - S_fn t : ℝ) : ℂ) := by
    simp only [D, S_fn, tailDiagTerm, sub_apply, sum_apply, smul_apply, inner_sub_right, inner_sum,
      inner_smul_right, inner_self_rankOne_self, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_sum]
  have hbound : ∀ u : Finset ℕ, Finset.range N ⊆ u →
      0 ≤ S_fn u - S_fn (Finset.range N) ∧ S_fn u - S_fn (Finset.range N) ≤ 1 / (N + 2 : ℝ) := by
    intro u hu; dsimp [S_fn]; rw [← Finset.sum_sdiff hu, add_sub_cancel_right]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
    have hbessel : ∑ n ∈ u \ Finset.range N, ‖⟪b (n + 1), x⟫_ℂ‖ ^ 2 ≤ 1 := by
      have hb1 : Orthonormal ℂ (fun n : ℕ ↦ b (n + 1)) :=
        hb.comp (fun n : ℕ ↦ n + 1) Nat.succ_injective
      simpa [hx] using hb1.sum_inner_products_le x (s := u \ Finset.range N)
    calc ∑ n ∈ u \ Finset.range N, 1 / (n + 2 : ℝ) * ‖⟪b (n + 1), x⟫_ℂ‖ ^ 2
      _ ≤ ∑ n ∈ u \ Finset.range N, 1 / (N + 2 : ℝ) * ‖⟪b (n + 1), x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun n hn ↦ by
            have hn_ge : N ≤ n := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2)
            gcongr
      _ ≤ 1 / (N + 2 : ℝ) := by
          rw [← Finset.mul_sum]; nlinarith [show (0 : ℝ) ≤ 1 / (N + 2) by positivity]
  rw [hinner_D, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hs_lo, hs_up⟩ := hbound s hs; obtain ⟨ht_lo, ht_up⟩ := hbound t ht
  have hN_lt : 1 / (N + 2 : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have h1 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN; nlinarith
  exact ((abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hN_lt).le

private noncomputable def tailDiagCompactOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : ℕ → H) : H →L[ℂ] H := ∑' n : ℕ, tailDiagTerm b n

private lemma tailDiagCompactOp_mem_compactTwoSidedIdeal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℕ → H} (hb : Orthonormal ℂ b) : tailDiagCompactOp b ∈ KIdeal H :=
  ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal.mem_of_tendsto
    (summable_tailDiagTerm hb).hasSum (Eventually.of_forall fun _ ↦ sum_mem fun n _ ↦
      (KIdeal H).smul_mem_of_isClosed _ (rankOne_mem_compactTwoSidedIdeal (b (n + 1)) (b (n + 1))))

private lemma tailDiagCompactOp_apply_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℕ → H} (hb : Orthonormal ℂ b) : tailDiagCompactOp b (b 0) = 0 := by
  have hsum := (summable_tailDiagTerm hb).hasSum.mapL (ContinuousLinearMap.apply ℂ H (b 0))
  have hzero : (fun n : ℕ ↦ (ContinuousLinearMap.apply ℂ H (b 0)) (tailDiagTerm b n)) =
      fun _ ↦ 0 := funext fun n ↦ by
    simp [tailDiagTerm, rankOne_apply, hb.2 (by omega : n + 1 ≠ 0)]
  rw [hzero] at hsum; exact hsum.unique hasSum_zero

private lemma hasSum_inner_tailDiagCompactOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℕ → H} (hb : Orthonormal ℂ b) (x : H) :
    HasSum (fun n : ℕ ↦ 1 / (n + 2 : ℝ) * ‖⟪b (n + 1), x⟫_ℂ‖ ^ 2)
      (⟪x, tailDiagCompactOp b x⟫_ℂ).re := by
  simpa [tailDiagCompactOp, tailDiagTerm] using
    hasSum_inner_of_hasSum_rankOne (summable_tailDiagTerm hb).hasSum x

private lemma tailDiagCompactOp_nonneg_and_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℕ → H} (hb : Orthonormal ℂ b) :
    (0 : H →L[ℂ] H) ≤ tailDiagCompactOp b ∧ tailDiagCompactOp b ≤ 1 := by
  have hsa : IsSelfAdjoint (tailDiagCompactOp b) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ (toDual ℂ H).injective
      (ContinuousLinearMap.ext fun x ↦ ?_)
    change ⟪ContinuousLinearMap.adjoint (tailDiagCompactOp b) y, x⟫_ℂ =
      ⟪tailDiagCompactOp b y, x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 := ((summable_tailDiagTerm hb).hasSum.mapL
      (ContinuousLinearMap.apply ℂ H y)).mapL (innerSL ℂ x)
    have h2 := (((summable_tailDiagTerm hb).hasSum.mapL
      (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ y)).map
      Complex.conjCLE Complex.conjCLE.continuous
    have h2c : HasSum (fun n : ℕ ↦ ⟪x, tailDiagTerm b n y⟫_ℂ)
        (starRingEnd ℂ ⟪y, tailDiagCompactOp b x⟫_ℂ) :=
      h2.congr_fun fun n ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
          Complex.conjCLE_apply, tailDiagTerm, smul_apply, inner_smul_right, rankOne_apply,
          map_mul, Complex.conj_ofReal, inner_conj_symm]; ring
    have h_eq := congrArg (starRingEnd ℂ) (h1.unique h2c).symm
    simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply] at h_eq
    change starRingEnd ℂ (starRingEnd ℂ ⟪y, tailDiagCompactOp b x⟫_ℂ) =
      starRingEnd ℂ ⟪x, tailDiagCompactOp b y⟫_ℂ at h_eq
    rw [starRingEnd_self_apply] at h_eq
    exact h_eq.trans (inner_conj_symm _ _)
  refine ⟨clm_nonneg_of_re_inner_nonneg hsa fun x ↦
      HasSum.nonneg (fun _ ↦ by positivity) (hasSum_inner_tailDiagCompactOp hb x), ?_⟩
  rw [← sub_nonneg]
  refine clm_nonneg_of_re_inner_nonneg ((IsSelfAdjoint.one _).sub hsa) fun x ↦ ?_
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, sub_nonneg]
  obtain ⟨hs_x, ht_x⟩ := orthonormal_tsum_inner_sq_le
    (hb.comp (fun n : ℕ ↦ n + 1) Nat.succ_injective) x
  rw [← (hasSum_inner_tailDiagCompactOp hb x).tsum_eq]
  refine (Summable.tsum_le_tsum (fun n : ℕ ↦ ?_)
    (hasSum_inner_tailDiagCompactOp hb x).summable hs_x).trans ht_x
  dsimp only [Function.comp_apply]
  have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  nlinarith [sq_nonneg ‖⟪b (n + 1), x⟫_ℂ‖]

private lemma exists_quotient_unit_lift_contraction_of_nontrivial
    {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] [Nontrivial (B ⧸ I)] :
    ∃ B₀ : B, 0 ≤ B₀ ∧ ‖B₀‖ = 1 ∧ ‖TwoSidedIdeal.Quotient.mk I B₀‖ = 1 := by
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : B ⧸ I)
  let q₁ : B ⧸ I := star q₀ * q₀
  have hq₁_sa : IsSelfAdjoint q₁ := show star (star q₀ * q₀) = star q₀ * q₀ by simp
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hq₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [sq, ← CStarRing.norm_star_mul_self, show star q₀ * q₀ = q₁ from rfl, h0, norm_zero])))
  obtain ⟨T₁, hT₁_sa, hπT₁, hT₁_norm⟩ :=
    TwoSidedIdeal.Quotient.exists_isSelfAdjoint_lift_norm_eq I hq₁_sa
  have hn₁_pos : 0 < ‖T₁‖ := hT₁_norm ▸ norm_pos_iff.mpr hq₁_ne
  let T₀ : B := ((‖T₁‖⁻¹ : ℝ) : ℂ) • T₁
  have hT₀_sa : IsSelfAdjoint T₀ := by simp [IsSelfAdjoint, T₀, hT₁_sa.star_eq]
  have hT₀_norm : ‖T₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn₁_pos.le),
      inv_mul_cancel₀ hn₁_pos.ne']
  let πI : B →⋆ₙₐ[ℂ] B ⧸ I := TwoSidedIdeal.Quotient.mkStarAlgHom I
  have hπT₀_le : ‖πI T₀‖ ≤ 1 := (TwoSidedIdeal.Quotient.mkStarAlgHom_apply I T₀ ▸
    TwoSidedIdeal.Quotient.norm_mk_le I T₀).trans_eq hT₀_norm
  have hπT₀_ge : 1 ≤ ‖πI T₀‖ := by
    obtain ⟨S, _, hπS, hS_norm⟩ :=
      TwoSidedIdeal.Quotient.exists_isSelfAdjoint_lift_norm_eq I (hT₀_sa.map πI)
    have hπ_scaled : πI (((‖T₁‖ : ℝ) : ℂ) • S) = q₁ := by
      have h1 : πI T₀ = ((‖T₁‖⁻¹ : ℝ) : ℂ) • q₁ := by
        change (TwoSidedIdeal.Quotient.mkStarAlgHom I) (((‖T₁‖⁻¹ : ℝ) : ℂ) • T₁) = _
        rw [map_smul (TwoSidedIdeal.Quotient.mkStarAlgHom I), hπT₁]
      have h2 : πI (((‖T₁‖ : ℝ) : ℂ) • S) = ((‖T₁‖ : ℝ) : ℂ) • πI S :=
        map_smul (TwoSidedIdeal.Quotient.mkStarAlgHom I) _ _
      rw [h2, hπS, h1, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn₁_pos.ne',
        Complex.ofReal_one, one_smul]
    have hnorm : ‖q₁‖ ≤ ‖T₁‖ * ‖πI T₀‖ := by
      rw [← hπ_scaled, ← hS_norm]
      exact (TwoSidedIdeal.Quotient.mkStarAlgHom_apply I _ ▸
        TwoSidedIdeal.Quotient.norm_mk_le I _).trans (by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hn₁_pos.le])
    rw [← hT₁_norm] at hnorm
    exact (mul_le_mul_iff_of_pos_left hn₁_pos).mp (by simpa using hnorm)
  have hπT₀_norm : ‖πI T₀‖ = 1 := le_antisymm hπT₀_le hπT₀_ge
  let B₀ : B := T₀ * T₀
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp [B₀]; nth_rw 1 [← hT₀_sa.star_eq]; exact star_mul_self_nonneg T₀
  have hB₀_norm : ‖B₀‖ = 1 := by
    have hn := CStarRing.norm_star_mul_self (x := T₀)
    rwa [hT₀_sa.star_eq, hT₀_norm, one_mul] at hn
  have hπB₀_norm : ‖TwoSidedIdeal.Quotient.mk I B₀‖ = 1 := by
    rw [← TwoSidedIdeal.Quotient.mkStarAlgHom_apply I B₀]
    dsimp [B₀]; rw [map_mul]
    have hπsa : star (πI T₀) = πI T₀ := by rw [← map_star, hT₀_sa.star_eq]
    have hn := CStarRing.norm_star_mul_self (x := πI T₀)
    rw [hπsa, hπT₀_norm, one_mul] at hn
    exact hn
  exact ⟨B₀, hB₀_nn, hB₀_norm, hπB₀_norm⟩

private lemma quotient_mk_eq_of_sub_mem {B : Type*} [NonUnitalCStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] {x y : B} (h : x - y ∈ I) :
    TwoSidedIdeal.Quotient.mk I x = TwoSidedIdeal.Quotient.mk I y := by
  have h0 : TwoSidedIdeal.Quotient.mkStarAlgHom I (x - y) = 0 := by
    rw [TwoSidedIdeal.Quotient.coe_mkStarAlgHom]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sub] at h0
  simpa [TwoSidedIdeal.Quotient.coe_mkStarAlgHom] using sub_eq_zero.mp h0

private lemma exists_quotient_unit_lift_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hKφ : (KIdeal H : Set (H →L[ℂ] H)) ⊆ Set.range φ)
    (h_ne : Set.range φ ≠ (KIdeal H : Set (H →L[ℂ] H))) :
    ∃ (I : TwoSidedIdeal B) (B₀ : B),
      IsClosed (I : Set B) ∧ Nontrivial (B ⧸ I) ∧
      I = (KIdeal H).comap φ ∧
      0 ≤ B₀ ∧ φ B₀ ≤ 1 ∧ ‖B₀‖ = 1 ∧ ‖TwoSidedIdeal.Quotient.mk I B₀‖ = 1 := by
  obtain ⟨x₀, hx₀_notK⟩ : ∃ x₀ : B, φ x₀ ∉ KIdeal H := by
    by_contra h_all; push Not at h_all
    refine h_ne (Set.Subset.antisymm ?_ hKφ)
    rintro _ ⟨x, rfl⟩; exact h_all x
  let I : TwoSidedIdeal B := (KIdeal H).comap φ
  have hφ_cont : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun b ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ b
  have hI_closed : IsClosed (I : Set B) := by
    have hset : (I : Set B) = φ ⁻¹' (KIdeal H : Set (H →L[ℂ] H)) :=
      Set.ext fun b ↦ TwoSidedIdeal.mem_comap (f := φ)
    rw [hset]; exact ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal.preimage hφ_cont
  have hI_nt : Nontrivial (B ⧸ I) :=
    ⟨⟨TwoSidedIdeal.Quotient.mk I x₀, 0, fun h0 ↦ hx₀_notK (by
      have hm : x₀ ∈ I := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0
      exact (TwoSidedIdeal.mem_comap (f := φ)).mp hm)⟩⟩
  obtain ⟨B₀, hB₀_nn, hB₀_norm, hπB₀_norm⟩ :=
    exists_quotient_unit_lift_contraction_of_nontrivial I
  have hB₀_le_one : φ B₀ ≤ 1 := by
    rw [← sub_nonneg]
    refine clm_nonneg_of_re_inner_nonneg
      ((IsSelfAdjoint.one _).sub (map_nonneg φ hB₀_nn).isSelfAdjoint)
      fun x ↦ ?_
    have hb : (⟪φ B₀ x, x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
      calc (⟪φ B₀ x, x⟫_ℂ).re
        _ ≤ ‖φ B₀ x‖ * ‖x‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (‖φ B₀‖ * ‖x‖) * ‖x‖ := by gcongr; exact (φ B₀).le_opNorm x
        _ ≤ (‖B₀‖ * ‖x‖) * ‖x‖ := by
            gcongr; exact NonUnitalStarAlgHom.norm_apply_le φ B₀
        _ = ‖x‖ ^ 2 := by rw [hB₀_norm]; ring
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, ← inner_conj_symm x (φ B₀ x),
      Complex.conj_re]
    linarith
  exact ⟨I, B₀, hI_closed, hI_nt, rfl, hB₀_nn, hB₀_le_one, hB₀_norm, hπB₀_norm⟩

private lemma exists_counterexample_operators_of_ne_compactOperators
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hφ_norm : ∀ b : B, ‖φ b‖ = ‖b‖) (hφ_pos : ∀ b : B, 0 ≤ b ↔ 0 ≤ φ b)
    (hKφ : (KIdeal H : Set (H →L[ℂ] H)) ⊆ Set.range φ)
    (h_ne : Set.range φ ≠ (KIdeal H : Set (H →L[ℂ] H))) :
    ∃ (I : TwoSidedIdeal B) (ξ₁ : H) (b : ℕ → H) (E B_sqrt K_tail C : B),
      IsClosed (I : Set B) ∧ Nontrivial (B ⧸ I) ∧
      I = (KIdeal H).comap φ ∧
      ‖ξ₁‖ = 1 ∧ Orthonormal ℂ b ∧ b 0 = ξ₁ ∧
      (∀ x : H, (∀ n : ℕ, ⟪b n, x⟫_ℂ = 0) → x = 0) ∧
      φ E = rankOne ℂ ξ₁ ξ₁ ∧ E ∈ I ∧
      0 ≤ B_sqrt ∧ IsSelfAdjoint B_sqrt ∧ ‖B_sqrt‖ ≤ 1 ∧ φ B_sqrt ξ₁ = ξ₁ ∧
      φ K_tail = tailDiagCompactOp b ∧
      0 ≤ C ∧ φ C ≤ 1 ∧ ‖C‖ = 1 ∧ φ C ξ₁ = ξ₁ ∧
      ‖TwoSidedIdeal.Quotient.mk I C‖ = 1 ∧
      φ C = φ B_sqrt * (1 - φ K_tail) * φ B_sqrt := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ hH inferInstance
  obtain ⟨I, B₀, hI_closed, hI_nt, hI_eq, hB₀_nn, hB₀_le_one, _, hπB₀_norm⟩ :=
    exists_quotient_unit_lift_contraction φ hKφ h_ne
  obtain ⟨ξ₀, hξ₀_ne⟩ := exists_ne (0 : H)
  let ξ₁ : H := unitize ξ₀; have hξ₁_norm : ‖ξ₁‖ = 1 := norm_unitize hξ₀_ne
  obtain ⟨b, hb, hb₀, hb_complete⟩ := exists_orthonormal_nat_zero_eq hH hξ₁_norm
  let E_op : H →L[ℂ] H := rankOne ℂ ξ₁ ξ₁
  have hE_mem_K : E_op ∈ KIdeal H := rankOne_mem_compactTwoSidedIdeal ξ₁ ξ₁
  obtain ⟨E, hE_coe⟩ := hKφ hE_mem_K
  have hE_mem_I : E ∈ I := by
    rw [hI_eq, TwoSidedIdeal.mem_comap]; exact hE_coe ▸ hE_mem_K
  let B_el : B := B₀ - E * B₀ - B₀ * E + E * B₀ * E + E
  have hB_coe : φ B_el = (1 - E_op) * φ B₀ * (1 - E_op) + E_op := by
    dsimp [B_el]; simp only [map_add, map_sub, map_mul, hE_coe]; noncomm_ring
  have hB_sub_I : B_el - B₀ ∈ I := by
    rw [show B_el - B₀ = -(E * B₀) - B₀ * E + E * B₀ * E + E by dsimp [B_el]; abel]
    exact I.add_mem (I.add_mem (I.sub_mem (I.neg_mem (I.mul_mem_right _ B₀ hE_mem_I))
      (I.mul_mem_left B₀ _ hE_mem_I))
      (I.mul_mem_right _ _ (I.mul_mem_right _ B₀ hE_mem_I))) hE_mem_I
  have hB_nn : 0 ≤ B_el := by
    refine (hφ_pos B_el).mpr ?_
    rw [hB_coe]
    exact add_nonneg
      (conj_nonneg_of_nonneg (map_nonneg φ hB₀_nn)
        ((IsSelfAdjoint.one _).sub (rankOne_self_isSelfAdjoint ξ₁)))
      (by have hE_sq : E_op * E_op = E_op := rankOne_self_idempotent hξ₁_norm
          have hE_sa' : star E_op = E_op := (rankOne_self_isSelfAdjoint ξ₁).star_eq
          rw [← hE_sq]; nth_rw 1 [← hE_sa']; exact star_mul_self_nonneg E_op)
  let B_sqrt : B := CFC.sqrt B_el
  have hBs_nn : 0 ≤ B_sqrt := CFC.sqrt_nonneg B_el
  have hBs_sa : IsSelfAdjoint B_sqrt := hBs_nn.isSelfAdjoint
  have hBs_mul : B_sqrt * B_sqrt = B_el := CFC.sqrt_mul_sqrt_self B_el hB_nn
  have hB_le_one : φ B_el ≤ 1 := by
    rw [← sub_nonneg, hB_coe, show (1 : H →L[ℂ] H) -
        ((1 - E_op) * φ B₀ * (1 - E_op) + E_op) =
        (1 - E_op) * (1 - φ B₀) * (1 - E_op) by
      noncomm_ring; rw [rankOne_self_idempotent hξ₁_norm]; abel]
    exact conj_nonneg_of_nonneg (sub_nonneg.mpr hB₀_le_one)
      ((IsSelfAdjoint.one _).sub (rankOne_self_isSelfAdjoint ξ₁))
  have hB_ξ₁ : φ B_el ξ₁ = ξ₁ := by
    have hEξ₁ : E_op ξ₁ = ξ₁ := (rankOne_self_norm_and_apply hξ₁_norm).2
    have h1Eξ₁ : (1 - E_op) ξ₁ = 0 := by rw [sub_apply, one_apply_eq_self, hEξ₁, sub_self]
    rw [hB_coe]; simp [mul_apply_eq_comp, h1Eξ₁, hEξ₁]
  have hBs_norm : ‖B_sqrt‖ ≤ 1 := by
    have hB_op_norm : ‖φ B_el‖ ≤ 1 :=
      norm_le_one_of_nonneg_le_one_clm (map_nonneg φ hB_nn) hB_le_one
    have hsq_norm : ‖B_sqrt‖ ^ 2 ≤ 1 := by
      calc ‖B_sqrt‖ ^ 2 = ‖star B_sqrt * B_sqrt‖ := by
            rw [sq, CStarRing.norm_star_mul_self]
        _ = ‖B_el‖ := by rw [hBs_sa.star_eq, hBs_mul]
        _ = ‖φ B_el‖ := (hφ_norm B_el).symm
        _ ≤ 1 := hB_op_norm
    nlinarith [norm_nonneg B_sqrt]
  have hBs_ξ₁ : φ B_sqrt ξ₁ = ξ₁ := by
    have hBs_sq_ξ₁ : φ B_sqrt (φ B_sqrt ξ₁) = ξ₁ := by
      have h2 := DFunLike.congr_fun (congrArg φ hBs_mul) ξ₁
      rw [hB_ξ₁] at h2; rwa [map_mul, mul_apply_eq_comp] at h2
    let w : H := (1 - φ B_sqrt) ξ₁
    have hw_zero : (1 + φ B_sqrt) w = 0 := by
      dsimp [w]; rw [add_apply, one_apply_eq_self, sub_apply, one_apply_eq_self, map_sub, hBs_sq_ξ₁]
      abel
    have hinner0 : (⟪w, (1 + φ B_sqrt) w⟫_ℂ).re = 0 := by
      rw [hw_zero, inner_zero_right, Complex.zero_re]
    rw [add_apply, one_apply_eq_self, inner_add_right, Complex.add_re,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hinner0
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hBs_nn
    have hBsw_nn : 0 ≤ (⟪w, φ B_sqrt w⟫_ℂ).re := by
      have h1 : φ B_sqrt = star (φ S) * φ S := by rw [← map_star, ← map_mul, ← hS]
      rw [h1, inner_star_mul_self_apply, Complex.ofReal_re]; positivity
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖w‖]))
    dsimp [w] at hw0; rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hw0; exact hw0.symm
  let K_tail_op : H →L[ℂ] H := tailDiagCompactOp b
  obtain ⟨K_tail, hK_coe⟩ := hKφ (tailDiagCompactOp_mem_compactTwoSidedIdeal hb)
  have hK_tail_I : K_tail ∈ I := by
    rw [hI_eq, TwoSidedIdeal.mem_comap]
    exact hK_coe ▸ tailDiagCompactOp_mem_compactTwoSidedIdeal hb
  let C : B := B_el - B_sqrt * K_tail * B_sqrt
  have hC_coe : φ C = φ B_sqrt * (1 - φ K_tail) * φ B_sqrt := by
    have h1 : φ C = φ B_el - φ B_sqrt * φ K_tail * φ B_sqrt := by
      dsimp [C]; simp only [map_sub, map_mul]
    have h2 : φ B_el = φ B_sqrt * φ B_sqrt := by rw [← map_mul, hBs_mul]
    rw [h1, h2]; noncomm_ring
  have hCB_mem : C - B_el ∈ I := by
    rw [show C - B_el = -(B_sqrt * K_tail * B_sqrt) by dsimp [C]; abel]
    exact I.neg_mem (I.mul_mem_right _ _ (I.mul_mem_left B_sqrt _ hK_tail_I))
  have hπC_norm : ‖TwoSidedIdeal.Quotient.mk I C‖ = 1 := by
    have hCB₀ : C - B₀ ∈ I := by
      rw [show C - B₀ = (C - B_el) + (B_el - B₀) by abel]
      exact I.add_mem hCB_mem hB_sub_I
    rw [quotient_mk_eq_of_sub_mem I hCB₀, hπB₀_norm]
  have hC_nn : 0 ≤ C := by
    refine (hφ_pos C).mpr ?_
    rw [hC_coe, hK_coe]
    exact conj_nonneg_of_nonneg (sub_nonneg.mpr (tailDiagCompactOp_nonneg_and_le_one hb).2)
      (map_nonneg φ hBs_nn).isSelfAdjoint
  have hC_le_one : φ C ≤ 1 := by
    have hleB : φ C ≤ φ B_el := by
      rw [← sub_nonneg, show φ B_el - φ C =
          φ B_sqrt * K_tail_op * φ B_sqrt by
        have h1 : φ C = φ B_el - φ B_sqrt * φ K_tail * φ B_sqrt := by
          dsimp [C]; simp only [map_sub, map_mul]
        rw [h1, hK_coe]; abel]
      exact conj_nonneg_of_nonneg (tailDiagCompactOp_nonneg_and_le_one hb).1
        (map_nonneg φ hBs_nn).isSelfAdjoint
    exact hleB.trans hB_le_one
  have hC_norm : ‖C‖ = 1 := le_antisymm
    ((hφ_norm C).symm.trans_le (norm_le_one_of_nonneg_le_one_clm (map_nonneg φ hC_nn) hC_le_one))
    (hπC_norm ▸ TwoSidedIdeal.Quotient.norm_mk_le I C)
  have hC_ξ₁ : φ C ξ₁ = ξ₁ := by
    have hK0 : K_tail_op ξ₁ = 0 := hb₀ ▸ tailDiagCompactOp_apply_zero hb
    rw [hC_coe, hK_coe]; simp [mul_apply_eq_comp, hBs_ξ₁, hK0, K_tail_op]
  exact ⟨I, ξ₁, b, E, B_sqrt, K_tail, C, hI_closed, hI_nt, hI_eq, hξ₁_norm, hb, hb₀, hb_complete,
    hE_coe, hE_mem_I, hBs_nn, hBs_sa, hBs_norm, hBs_ξ₁, hK_coe, hC_nn, hC_le_one, hC_norm, hC_ξ₁,
    hπC_norm, hC_coe⟩

private lemma birkhoffJamesOrthogonal_counterexample
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    {I : TwoSidedIdeal B} [IsClosed (I : Set B)] {ξ₁ : H} {E C : B}
    (hξ₁_norm : ‖ξ₁‖ = 1) (hE_coe : φ E = rankOne ℂ ξ₁ ξ₁) (hE_mem_I : E ∈ I)
    (hC_nn : 0 ≤ C) (hC_norm : ‖C‖ = 1) (hC_ξ₁ : φ C ξ₁ = ξ₁)
    (hπC_norm : ‖TwoSidedIdeal.Quotient.mk I C‖ = 1) :
    BirkhoffJamesOrthogonal ℂ C (C - (2 : ℂ) • E) := by
  let πI : B →⋆ₙₐ[ℂ] B ⧸ I := TwoSidedIdeal.Quotient.mkStarAlgHom I
  let D : B := C - (2 : ℂ) • E
  let _ : PartialOrder (B ⧸ I) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (B ⧸ I) := CStarAlgebra.spectralOrderedRing _
  let qC : Unitization ℂ (B ⧸ I) := (πI C : Unitization ℂ (B ⧸ I))
  have hqC_nn : 0 ≤ qC :=
    Unitization.inr_nonneg_iff.mpr (map_nonneg πI hC_nn)
  have _ : Nontrivial (Unitization ℂ (B ⧸ I)) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun z : Unitization ℂ (B ⧸ I) ↦ z.fst) h)⟩⟩
  obtain ⟨τ₀, hτ₀_pure, hτ₀_val⟩ :=
    TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm hqC_nn
  rw [Unitization.norm_inr, TwoSidedIdeal.Quotient.mkStarAlgHom_apply, hπC_norm] at hτ₀_val
  let π₁ : B →⋆ₙₐ[ℂ] Unitization ℂ (B ⧸ I) :=
    (Unitization.inrNonUnitalStarAlgHom ℂ (B ⧸ I)).comp πI
  let τ : WeakDual ℂ B := TauCeti.pullbackFunctional B π₁ τ₀
  have hτ_apply (X : B) : τ X = τ₀ (π₁ X) := TauCeti.pullbackFunctional_apply π₁ τ₀ X
  have hτ_E : τ E = 0 := by
    rw [hτ_apply]
    change τ₀ ((πI E : B ⧸ I) : Unitization ℂ (B ⧸ I)) = 0
    rw [show πI E = 0 by
      rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact hE_mem_I, Unitization.inr_zero, map_zero]
  have hτ_C : τ C = 1 := by
    rw [hτ_apply]; exact hτ₀_val
  have hτ_mem : τ ∈ TauCeti.stateSpace B := by
    refine TauCeti.mem_stateSpace_iff.mpr ⟨fun X hX ↦ ?_, le_antisymm ?_ ?_⟩
    · rw [hτ_apply]
      exact TauCeti.map_nonneg_of_mem_stateSpace hτ₀_pure.1
        (Unitization.inr_nonneg_iff.mpr (map_nonneg πI hX))
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
      rw [one_mul, WeakDual.toStrongDual_apply, hτ_apply]
      refine (TauCeti.norm_apply_le_of_mem_stateSpace hτ₀_pure.1 _).trans ?_
      change ‖((πI X : B ⧸ I) : Unitization ℂ (B ⧸ I))‖ ≤ ‖X‖
      rw [Unitization.norm_inr, TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
      exact TwoSidedIdeal.Quotient.norm_mk_le I X
    · have hle := (WeakDual.toStrongDual τ).le_opNorm C
      rw [WeakDual.toStrongDual_apply, hτ_C, norm_one, hC_norm, mul_one] at hle
      exact hle
  let ω₁ : WeakDual ℂ B := mkWeakDualOfBound
    { toFun := fun X ↦ ⟪ξ₁, φ X ξ₁⟫_ℂ
      map_add' := fun X Y ↦ by rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c X ↦ by rw [map_smul, smul_apply, inner_smul_right]; rfl }
    1 fun X ↦ by
      rw [one_mul]
      calc ‖⟪ξ₁, φ X ξ₁⟫_ℂ‖ ≤ ‖ξ₁‖ * ‖φ X ξ₁‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖φ X‖ * 1) := by
            rw [hξ₁_norm, one_mul]
            exact (φ X).le_opNorm ξ₁ |>.trans_eq (by rw [hξ₁_norm, mul_one, one_mul])
        _ ≤ ‖X‖ := by rw [one_mul, mul_one]; exact NonUnitalStarAlgHom.norm_apply_le φ X
  have hω₁_C : ω₁ C = 1 := by
    rw [mkWeakDualOfBound_apply]; dsimp; rw [hC_ξ₁, inner_self_eq_norm_sq_to_K, hξ₁_norm]; norm_num
  have hω₁_E : ω₁ E = 1 := by
    rw [mkWeakDualOfBound_apply]; dsimp; rw [hE_coe, (rankOne_self_norm_and_apply hξ₁_norm).2,
      inner_self_eq_norm_sq_to_K, hξ₁_norm]; norm_num
  have hω₁_mem : ω₁ ∈ TauCeti.stateSpace B := by
    refine TauCeti.mem_stateSpace_iff.mpr ⟨fun X hX ↦ ?_, le_antisymm ?_ ?_⟩
    · rw [mkWeakDualOfBound_apply]; dsimp
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg φ hX)).inner_nonneg_right ξ₁
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
      rw [one_mul, WeakDual.toStrongDual_apply, mkWeakDualOfBound_apply]; dsimp
      calc ‖⟪ξ₁, φ X ξ₁⟫_ℂ‖ ≤ ‖ξ₁‖ * ‖φ X ξ₁‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖φ X‖ * 1) := by
            rw [hξ₁_norm, one_mul]
            exact (φ X).le_opNorm ξ₁ |>.trans_eq (by rw [hξ₁_norm, mul_one, one_mul])
        _ ≤ ‖X‖ := by rw [one_mul, mul_one]; exact NonUnitalStarAlgHom.norm_apply_le φ X
    · have hle := (WeakDual.toStrongDual ω₁).le_opNorm C
      rw [WeakDual.toStrongDual_apply, hω₁_C, norm_one, hC_norm, mul_one] at hle
      exact hle
  let ψ : WeakDual ℂ B := (2⁻¹ : ℝ) • ω₁ + (2⁻¹ : ℝ) • τ
  have hψ_mem : ψ ∈ TauCeti.stateSpace B :=
    TauCeti.convex_stateSpace hω₁_mem hτ_mem (by norm_num) (by norm_num) (by norm_num)
  have hψ_C : ψ C = 1 := by
    change (2⁻¹ : ℝ) • ω₁ C + (2⁻¹ : ℝ) • τ C = 1
    rw [hω₁_C, hτ_C]; norm_num
  have hψ_D : ψ D = 0 := by
    rw [weakDual_sub, weakDual_smul, hψ_C, show ψ E = (2⁻¹ : ℂ) by
      change (2⁻¹ : ℝ) • ω₁ E + (2⁻¹ : ℝ) • τ E = (2⁻¹ : ℂ)
      rw [hω₁_E, hτ_E]; norm_num]; norm_num
  intro z
  have hlin : ψ (C + z • D) = 1 := by rw [weakDual_add, weakDual_smul, hψ_C, hψ_D]; simp
  rw [hC_norm, show (1 : ℝ) = ‖ψ (C + z • D)‖ by rw [hlin, norm_one]]
  exact TauCeti.norm_apply_le_of_mem_stateSpace hψ_mem (C + z • D)

private lemma not_quasiStrongBirkhoffJamesOrthogonal_counterexample
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hφ_pos : ∀ b : B, 0 ≤ b ↔ 0 ≤ φ b)
    (h_dich : ∀ {ρ : WeakDual ℂ B}, ρ ∈ extremePoints ℝ (TauCeti.stateSpace B) →
      (∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ X : B, ρ X = ⟪ξ, φ X ξ⟫_ℂ) ∨
      (∀ X : B, IsCompactOperator (φ X) → ρ X = 0))
    {I : TwoSidedIdeal B} {ξ₁ : H} {b : ℕ → H} {E B_sqrt K_tail C : B}
    (hI_eq : I = (KIdeal H).comap φ)
    (hξ₁_norm : ‖ξ₁‖ = 1) (hb : Orthonormal ℂ b) (hb₀ : b 0 = ξ₁)
    (hb_complete : ∀ x : H, (∀ n : ℕ, ⟪b n, x⟫_ℂ = 0) → x = 0)
    (hE_coe : φ E = rankOne ℂ ξ₁ ξ₁) (hE_mem_I : E ∈ I)
    (hBs_sa : IsSelfAdjoint B_sqrt) (hBs_norm : ‖B_sqrt‖ ≤ 1)
    (hBs_ξ₁ : φ B_sqrt ξ₁ = ξ₁)
    (hK_coe : φ K_tail = tailDiagCompactOp b)
    (hC_nn : 0 ≤ C) (hC_le_one : φ C ≤ 1) (hC_norm : ‖C‖ = 1)
    (hC_coe : φ C = φ B_sqrt * (1 - φ K_tail) * φ B_sqrt) :
    ¬ QuasiStrongBirkhoffJamesOrthogonal B C (C - (2 : ℂ) • E) := by
  let D : B := C - (2 : ℂ) • E
  rintro ⟨ρ, hρ, hρCC, hρCD⟩
  have hC_sa : IsSelfAdjoint C := hC_nn.isSelfAdjoint
  have hρC2 : ρ (C * C) = 1 := by
    nth_rw 1 [← hC_sa.star_eq]; rw [← cstarInner_self_apply, hρCC, hC_norm]; simp
  have hρC : ρ C = 1 := by
    have hC2_le_C : C * C ≤ C := by
      rw [← sub_nonneg, hφ_pos]
      rw [map_sub, map_mul]
      let C_sqrt : B := CFC.sqrt C
      have hCs_nn : 0 ≤ C_sqrt := CFC.sqrt_nonneg C
      have hCs_sa : IsSelfAdjoint (φ C_sqrt) := (map_nonneg φ hCs_nn).isSelfAdjoint
      have hCs_mul : φ C_sqrt * φ C_sqrt = φ C := by
        rw [← map_mul]; exact congrArg φ (CFC.sqrt_mul_sqrt_self C hC_nn)
      rw [show φ C - φ C * φ C = φ C_sqrt * (1 - φ C) * φ C_sqrt by
        calc φ C - φ C * φ C
          _ = φ C_sqrt * φ C_sqrt - (φ C_sqrt * φ C_sqrt) * (φ C_sqrt * φ C_sqrt) := by
                rw [hCs_mul]
          _ = φ C_sqrt * (1 - φ C_sqrt * φ C_sqrt) * φ C_sqrt := by noncomm_ring
          _ = φ C_sqrt * (1 - φ C) * φ C_sqrt := by rw [hCs_mul]]
      exact conj_nonneg_of_nonneg (sub_nonneg.mpr hC_le_one) hCs_sa
    have hdiff_nn := TauCeti.map_nonneg_of_mem_stateSpace hρ.1 (sub_nonneg.mpr hC2_le_C)
    rw [weakDual_sub, hρC2] at hdiff_nn
    have hre_ge : 1 ≤ (ρ C).re := by
      have h1 := (Complex.nonneg_iff.mp hdiff_nn).1
      rwa [Complex.sub_re, Complex.one_re, sub_nonneg] at h1
    have hre_le : (ρ C).re ≤ 1 := (Complex.re_le_norm _).trans
      ((TauCeti.norm_apply_le_of_mem_stateSpace hρ.1 C).trans_eq hC_norm)
    exact Complex.ext (le_antisymm hre_le hre_ge)
      (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hρ.1 hC_nn)).2.symm
  rcases h_dich hρ with ⟨ξ, hξ_norm, hρ_eval⟩ | hρ_van
  · let v : H := φ B_sqrt ξ
    have hCξ_inner : ⟪ξ, φ C ξ⟫_ℂ = 1 := (hρ_eval C).symm.trans hρC
    have hCξ_v : ⟪ξ, φ C ξ⟫_ℂ = ⟪v, v⟫_ℂ - ⟪v, tailDiagCompactOp b v⟫_ℂ := by
      have hC_coe' : φ C = φ B_sqrt * (1 - tailDiagCompactOp b) * φ B_sqrt := by
        rw [hC_coe, hK_coe]
      have hφBs_sa : star (φ B_sqrt) = φ B_sqrt := by rw [← map_star, hBs_sa.star_eq]
      rw [hC_coe', inner_self_conj_mul_apply hφBs_sa,
        sub_apply, one_apply_eq_self, inner_sub_right]
    have hre_split : ‖v‖ ^ 2 - (⟪v, tailDiagCompactOp b v⟫_ℂ).re = 1 := by
      have hre := congrArg Complex.re (hCξ_v.symm.trans hCξ_inner)
      simp only [Complex.sub_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hKv_re_nn : 0 ≤ (⟪v, tailDiagCompactOp b v⟫_ℂ).re :=
      HasSum.nonneg (fun _ ↦ by positivity) (hasSum_inner_tailDiagCompactOp hb v)
    have hv_norm_le : ‖v‖ ≤ 1 :=
      ((φ B_sqrt).le_opNorm ξ).trans (by
        have h1 : ‖φ B_sqrt‖ ≤ 1 :=
          (NonUnitalStarAlgHom.norm_apply_le φ B_sqrt).trans hBs_norm
        nlinarith [norm_nonneg (φ B_sqrt), norm_nonneg ξ])
    have hv_sq_one : ‖v‖ ^ 2 = 1 := by nlinarith [norm_nonneg v]
    have hKv_re_zero : (⟪v, tailDiagCompactOp b v⟫_ℂ).re = 0 := by linarith
    have hinner_tail_zero : ∀ n : ℕ, ⟪b (n + 1), v⟫_ℂ = 0 := fun n ↦ by
      have hsum := hasSum_inner_tailDiagCompactOp hb v; rw [hKv_re_zero] at hsum
      have hterm0 : 1 / ((n : ℝ) + 2) * ‖⟪b (n + 1), v⟫_ℂ‖ ^ 2 = 0 :=
        le_antisymm (le_hasSum hsum n fun m _ ↦ by positivity) (by positivity)
      exact norm_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (by positivity)))
    have hv_eq_αξ₁ : v = ⟪ξ₁, v⟫_ℂ • ξ₁ := by
      rw [← sub_eq_zero]; refine hb_complete (v - ⟪ξ₁, v⟫_ℂ • ξ₁) fun m ↦ ?_
      rcases m with _ | n
      · rw [hb₀, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ₁_norm]
        simp
      · rw [inner_sub_right, inner_smul_right, hinner_tail_zero n, zero_sub, neg_eq_zero,
          mul_eq_zero]; right; rw [← hb₀]; exact hb.2 (by omega : n + 1 ≠ 0)
    let α : ℂ := ⟪ξ₁, v⟫_ℂ
    have hα_norm : ‖α‖ = 1 := by
      have h1 : ‖v‖ = ‖α‖ := by rw [hv_eq_αξ₁, norm_smul, hξ₁_norm, mul_one]
      nlinarith [norm_nonneg α, show ‖α‖ ^ 2 = 1 by rw [← h1]; exact hv_sq_one]
    have hCξ_eq : φ C ξ = α • ξ₁ := by
      have hKv0 : tailDiagCompactOp b v = 0 := by
        rw [hv_eq_αξ₁, map_smul, ← hb₀, tailDiagCompactOp_apply_zero hb, smul_zero]
      have h1 : φ C ξ = φ B_sqrt ((1 - tailDiagCompactOp b) v) := by
        rw [hC_coe]; dsimp [v]; simp [mul_apply_eq_comp, hK_coe]
      rw [h1, sub_apply, one_apply_eq_self, hKv0, sub_zero, hv_eq_αξ₁, map_smul, hBs_ξ₁]
    have hval_CD : ρ (cstarInner B C D) = -1 := by
      have hDξ : φ D ξ = φ C ξ - (2 : ℂ) • rankOne ℂ ξ₁ ξ₁ ξ := by
        dsimp [D]; rw [map_sub, map_smul, hE_coe]; rfl
      rw [hρ_eval, cstarInner_self_apply, map_mul, map_star,
        mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_star, hDξ,
        inner_sub_right, inner_smul_right]
      have hECξ : rankOne ℂ ξ₁ ξ₁ (φ C ξ) = φ C ξ := by
        rw [hCξ_eq, map_smul, (rankOne_self_norm_and_apply hξ₁_norm).2]
      have hCE : ⟪φ C ξ, rankOne ℂ ξ₁ ξ₁ ξ⟫_ℂ = 1 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          (rankOne_self_isSelfAdjoint ξ₁).star_eq, hECξ,
          ← inner_conj_symm (φ C ξ) ξ, hCξ_inner, map_one]
      have hCC : ⟪φ C ξ, φ C ξ⟫_ℂ = 1 := by
        rw [hCξ_eq, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ₁_norm,
          ← mul_assoc, Complex.conj_mul', hα_norm]; simp
      rw [hCC, hCE]; norm_num
    rw [hρCD] at hval_CD; norm_num at hval_CD
  · have hE_mem_K : φ E ∈ KIdeal H := by
      have hm := hE_mem_I; rwa [hI_eq, TwoSidedIdeal.mem_comap] at hm
    have hρE : ρ E = 0 :=
      hρ_van E (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp hE_mem_K)
    have hρCE : ρ (C * E) = 0 := by
      have hCE_mem : C * E ∈ I := I.mul_mem_left C E hE_mem_I
      rw [hI_eq, TwoSidedIdeal.mem_comap] at hCE_mem
      exact hρ_van (C * E) (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp hCE_mem)
    have hCD_eq : C * D = C * C - (2 : ℂ) • (C * E) := by
      dsimp [D]; rw [mul_sub, mul_smul_comm]
    have hval_CD : ρ (cstarInner B C D) = 1 := by
      calc ρ (cstarInner B C D) = ρ (star C * D) := by rw [cstarInner_self_apply]
        _ = ρ (C * C - (2 : ℂ) • (C * E)) := by rw [hC_sa.star_eq, hCD_eq]
        _ = ρ (C * C) - (2 : ℂ) * ρ (C * E) := by rw [weakDual_sub, weakDual_smul]
        _ = 1 := by rw [hρC2, hρCE, mul_zero, sub_zero]
    rw [hρCD] at hval_CD; exact zero_ne_one hval_CD

private lemma not_bjEquivQuasiStrong_of_ne_compactOperators
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)} [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (KIdeal H : Set (H →L[ℂ] H)) ⊆ A)
    (h_ne : (A : Set (H →L[ℂ] H)) ≠ (KIdeal H : Set (H →L[ℂ] H))) :
    ¬ BJEquivQuasiStrong A A := by
  intro hBJ
  let φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := NonUnitalStarSubalgebraClass.subtype A
  have hrange : Set.range φ = (A : Set (H →L[ℂ] H)) := Subtype.range_coe
  obtain ⟨I, ξ₁, b, E, B_sqrt, K_tail, C, hI_closed, hI_nt, hI_eq, hξ₁_norm, hb, hb₀,
    hb_complete, hE_coe, hE_mem_I, _, hBs_sa, hBs_norm, hBs_ξ₁, hK_coe, hC_nn, hC_le_one,
    hC_norm, hC_ξ₁, hπC_norm, hC_coe⟩ :=
    exists_counterexample_operators_of_ne_compactOperators hH φ
      (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) (hrange ▸ hKA) (hrange ▸ h_ne)
  exact not_quasiStrongBirkhoffJamesOrthogonal_counterexample φ (fun _ ↦ Iff.rfl)
    (fun hρ ↦ (pure_state_dichotomy_compactOperators_le A hKA hρ).imp
      (fun ⟨ξ, hξ, hv⟩ ↦ ⟨ξ, hξ, fun X ↦ hv X⟩)
      (fun hvan X hX ↦ hvan X hX X.2))
    hI_eq hξ₁_norm hb hb₀ hb_complete hE_coe hE_mem_I hBs_sa hBs_norm hBs_ξ₁ hK_coe
    hC_nn hC_le_one hC_norm hC_coe
    ((hBJ C (C - (2 : ℂ) • E)).mpr
      (@birkhoffJamesOrthogonal_counterexample _ _ _ _ A _ _ _ φ I hI_closed ξ₁ E C
        hξ₁_norm hE_coe hE_mem_I hC_nn hC_norm hC_ξ₁ hπC_norm))

private lemma bjEquivQuasiStrong_of_eq_compactOperators
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)} [IsClosed (A : Set (H →L[ℂ] H))]
    (h_eq : (A : Set (H →L[ℂ] H)) = (KIdeal H : Set (H →L[ℂ] H))) :
    BJEquivQuasiStrong A A := by
  let e : A ≃⋆ₐ[ℂ] CompactIdealSub H :=
    { toFun := fun a ↦ ⟨a.1, (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr
        ((Set.ext_iff.mp h_eq a.1).mp a.2)⟩,
      invFun := fun k ↦ ⟨k.1, (Set.ext_iff.mp h_eq k.1).mpr
        ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp k.2)⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  exact bjEquivQuasiStrong_of_starAlgEquiv e.symm (fun _ ↦ rfl)
    (fun k ↦ (Subtype.coe_le_coe (x := (0 : A)) (y := e.symm k)).trans
      (Subtype.coe_le_coe (x := (0 : CompactIdealSub H)) (y := k)).symm)
    (compactIdealSub_bjEquivQuasiStrong H)

/-- **Theorem 4.1 (`\label{Ex-Thm}`)**: let `H` be a separable infinite-dimensional complex Hilbert
space and let `A ⊆ B(H)` be a (possibly non-unital) $C^*$-algebra containing `K(H)`. Then
quasi-strong and ordinary Birkhoff–James orthogonality are equivalent on `A` if and only if
`A = K(H)`. -/
theorem bjEquivQuasiStrong_iff_eq_compactOperators
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ A) :
    @BJEquivQuasiStrong A A (NonUnitalStarSubalgebra.nonUnitalCStarAlgebra A)
      (Subtype.partialOrder _) _ _ _
      (@CStarModule.instMulOpposite A (NonUnitalStarSubalgebra.nonUnitalCStarAlgebra A)
        (Subtype.partialOrder _) (Subtype.starOrderedRing A)) ↔
      (A : Set (H →L[ℂ] H)) = (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ hH inferInstance
  exact ⟨fun hBJ ↦ by_contra fun h_ne ↦
      not_bjEquivQuasiStrong_of_ne_compactOperators hH hKA h_ne hBJ,
    bjEquivQuasiStrong_of_eq_compactOperators⟩

end SeparableCounterexample

end Papers.arxiv_2511_15086
