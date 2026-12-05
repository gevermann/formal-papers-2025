module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.GaussianSmallAlphaBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Small-`α` Gaussian Local Optimality Bounds (Lemma 3.3)

Formalization of Steps 6–8 of Section 3.2 of `arXiv:2511.03353v1`
(`localopt_with_CM_all.tex`, Lemma 3.3 `lem:smallalpha`):
- Uniform lattice tail and low-layer moment estimates (`LatticeBounds`).
- Small-`α` quantitative Gaussian energy bounds (`exists_small_alpha_bounds`, Lemma 3.3
  `lem:smallalpha`, `LowerboundAlphaSmall` and `quantitativealphaSMALL_2`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal Matrix

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Part 4: Lattice Tail and Low-Layer Moment Bounds (Steps 7 and 8) -/

section LatticeBounds

private lemma pow_le_factorial_mul_exp (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ p ≤ (p.factorial : ℝ) * Real.exp x := by
  have h2 := (Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans
      (Real.sum_le_exp_of_nonneg hx (p + 1))
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos p : (0 : ℝ) < (p.factorial : ℝ))] at h2
  linarith

private lemma exists_tsum_nat_pow_exp_le (p : ℕ) {β_max : ℝ} (hβm : 0 < β_max) :
    ∃ C > 0, ∀ β : ℝ, 0 < β → β ≤ β_max →
      Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ p) * Real.exp (-β * (n + 1 : ℝ) ^ 2)) ∧
      ∑' n : ℕ, ((n + 1 : ℝ) ^ p) * Real.exp (-β * (n + 1 : ℝ) ^ 2) ≤
        C * (Real.sqrt β)⁻¹ ^ (p + 1) := by
  have hbase : Summable fun q : ℕ ↦ ((q + 1 : ℝ) ^ p) * Real.exp (-((q : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).mul_left
          ((p.factorial : ℝ) * Real.exp 2))
    have hpow := pow_le_factorial_mul_exp p (show (0 : ℝ) ≤ (q : ℝ) + 1 by positivity)
    have hq2 : 2 * (q : ℝ) - 1 ≤ (q : ℝ) ^ 2 := by nlinarith [sq_nonneg ((q : ℝ) - 1)]
    have hexp_eq : Real.exp ((q : ℝ) + 1) * Real.exp (-((q : ℝ) ^ 2)) ≤
        Real.exp 2 * (Real.exp (-1)) ^ q := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-((q : ℝ) ^ 2))).le
    have h2 := mul_le_mul_of_nonneg_left hexp_eq (by positivity : (0 : ℝ) ≤ (p.factorial : ℝ))
    linarith
  let S₀ : ℝ := ∑' q : ℕ, ((q + 1 : ℝ) ^ p) * Real.exp (-((q : ℝ) ^ 2))
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le (by positivity)
    (Summable.le_tsum hbase 0 fun _ _ ↦ by positivity)
  refine ⟨(1 + Real.sqrt β_max) ^ (p + 1) * S₀, by positivity, fun β hβ hβ_le ↦ ?_⟩
  let L : ℕ := Nat.floor (1 / Real.sqrt β) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_le : (L : ℝ) ≤ (1 + Real.sqrt β_max) * (Real.sqrt β)⁻¹ := by
    have h1 : (L : ℝ) ≤ 1 / Real.sqrt β + 1 := by
      dsimp only [L]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 1 / Real.sqrt β)]
    have h2 : (1 : ℝ) ≤ Real.sqrt β_max * (Real.sqrt β)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hβ)]; exact Real.sqrt_le_sqrt hβ_le
    rw [one_div] at h1; linarith
  have hβL2 : 1 ≤ β * (L : ℝ) ^ 2 := by
    have hL_gt : 1 / Real.sqrt β < (L : ℝ) := by
      dsimp only [L]; push_cast; exact Nat.lt_floor_add_one _
    have hs : 1 ≤ Real.sqrt β * (L : ℝ) := by
      rw [one_div, inv_lt_iff_one_lt_mul₀' (Real.sqrt_pos.mpr hβ)] at hL_gt; linarith
    simpa [mul_pow, Real.sq_sqrt hβ.le] using pow_le_pow_left₀ zero_le_one hs 2
  let eL : ℕ × Fin L ≃ ℕ :=
    { toFun := fun qr ↦ qr.1 * L + qr.2.1
      invFun := fun n ↦ (n / L, ⟨n % L, Nat.mod_lt n hL_pos⟩)
      left_inv := fun ⟨q, r⟩ ↦ Prod.ext
        (by dsimp only; rw [mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt r.2, add_zero])
        (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]))
      right_inv := fun n ↦ by dsimp only; simpa [mul_comm] using Nat.div_add_mod n L }
  have hdom : Summable fun qr : ℕ × Fin L ↦
      (L : ℝ) ^ p * (((qr.1 + 1 : ℝ) ^ p) * Real.exp (-((qr.1 : ℝ) ^ 2))) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (hbase.mul_left ((L : ℝ) ^ p)).mul_left (L : ℝ)
  have hle_pt : ∀ qr : ℕ × Fin L,
      ((eL qr + 1 : ℝ) ^ p) * Real.exp (-β * (eL qr + 1 : ℝ) ^ 2) ≤
        (L : ℝ) ^ p * (((qr.1 + 1 : ℝ) ^ p) * Real.exp (-((qr.1 : ℝ) ^ 2))) := fun ⟨q, r⟩ ↦ by
    have hlo : (q : ℝ) * (L : ℝ) ≤ (eL (q, r) : ℝ) + 1 := by
      change (q : ℝ) * (L : ℝ) ≤ ((q * L + r.1 : ℕ) : ℝ) + 1
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r.1]
    have hhi : (eL (q, r) : ℝ) + 1 ≤ ((q : ℝ) + 1) * (L : ℝ) := by
      change ((q * L + r.1 : ℕ) : ℝ) + 1 ≤ ((q : ℝ) + 1) * (L : ℝ)
      have hr' : (r.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast r.2
      push_cast; nlinarith
    have hpow_le : ((eL (q, r) + 1 : ℝ) ^ p) ≤ (L : ℝ) ^ p * ((q + 1 : ℝ) ^ p) := by
      rw [← mul_comm ((q + 1 : ℝ) ^ p), ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hhi p
    have hexp_le : Real.exp (-β * (eL (q, r) + 1 : ℝ) ^ 2) ≤ Real.exp (-((q : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq := pow_le_pow_left₀ (by positivity) hlo 2
      have hqL : (q : ℝ) ^ 2 ≤ β * ((q : ℝ) * (L : ℝ)) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (q : ℝ)]
      nlinarith
    simpa [mul_assoc] using mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
  have hs_prod : Summable fun qr : ℕ × Fin L ↦
      ((eL qr + 1 : ℝ) ^ p) * Real.exp (-β * (eL qr + 1 : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_pt hdom
  refine ⟨eL.summable_iff.mp hs_prod, ?_⟩
  rw [← eL.tsum_eq]
  have h1 := Summable.tsum_le_tsum hle_pt hs_prod hdom
  rw [Summable.tsum_prod' hdom (fun _ ↦ Summable.of_finite)] at h1
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    tsum_mul_left] at h1
  rw [show ∑' q : ℕ, ((q + 1 : ℝ) ^ p) * Real.exp (-((q : ℝ) ^ 2)) = S₀ from rfl,
    show (L : ℝ) * ((L : ℝ) ^ p * S₀) = (L : ℝ) ^ (p + 1) * S₀ by rw [pow_succ]; ring] at h1
  have hLpow : (L : ℝ) ^ (p + 1) ≤ (1 + Real.sqrt β_max) ^ (p + 1) * (Real.sqrt β)⁻¹ ^ (p + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL_le (p + 1)
  exact h1.trans (by nlinarith)

private lemma norm_hexPoint_bounds' (a b : ℤ) :
    (rStar / 2) * ((max a.natAbs b.natAbs : ℕ) : ℝ) ≤ ‖(hexPoint a b : R2)‖ ∧
    ‖(hexPoint a b : R2)‖ ≤ (2 * rStar) * ((max a.natAbs b.natAbs : ℕ) : ℝ) := by
  have hsq : ‖(hexPoint a b : R2)‖ ^ 2 =
      rStar ^ 2 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
    rw [hexPoint_def]; dsimp only
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
  rw [show ((max a.natAbs b.natAbs : ℕ) : ℝ) = max |(a : ℝ)| |(b : ℝ)| by
    rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]]
  have hlo : (1 / 4 : ℝ) * (max |(a : ℝ)| |(b : ℝ)|) ^ 2 ≤
      (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
    rcases le_total |(a : ℝ)| |(b : ℝ)| with hle | hle
    · rw [max_eq_right hle, sq_abs]
      nlinarith [sq_nonneg ((a : ℝ) + (b : ℝ) / 2), sq_nonneg (b : ℝ)]
    · rw [max_eq_left hle, sq_abs]
      nlinarith [sq_nonneg ((b : ℝ) + (a : ℝ) / 2), sq_nonneg (a : ℝ)]
  have hhi : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≤
      4 * (max |(a : ℝ)| |(b : ℝ)|) ^ 2 := by
    have h1 := le_max_left |(a : ℝ)| |(b : ℝ)|; have h2 := le_max_right |(a : ℝ)| |(b : ℝ)|
    have hab : (a : ℝ) * (b : ℝ) ≤ |(a : ℝ)| * |(b : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
    rw [← sq_abs (a : ℝ), ← sq_abs (b : ℝ)]; nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  have hm0 : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg (a : ℝ))
  have hsq_lo : ((rStar / 2) * max |(a : ℝ)| |(b : ℝ)|) ^ 2 ≤ ‖(hexPoint a b : R2)‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg rStar]
  have hsq_hi : ‖(hexPoint a b : R2)‖ ^ 2 ≤ ((2 * rStar) * max |(a : ℝ)| |(b : ℝ)|) ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg rStar]
  exact ⟨by nlinarith [norm_nonneg (hexPoint a b : R2), rStar_pos],
    by nlinarith [norm_nonneg (hexPoint a b : R2), rStar_pos,
      mul_nonneg (by positivity [rStar_pos] : (0 : ℝ) ≤ 2 * rStar) hm0]⟩

private lemma exists_hexSubmodule_pow_exp_le (m : ℕ) {c_exp αL : ℝ} (hc : 0 < c_exp)
    (hαL : 0 < αL) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α ≤ αL →
      Summable (fun x : {x : hexSubmodule // x ≠ 0} ↦
        ‖(x.1 : R2)‖ ^ (2 * m) * Real.exp (-(c_exp * α) * ‖(x.1 : R2)‖ ^ 2)) ∧
      ∑' x : {x : hexSubmodule // x ≠ 0},
        ‖(x.1 : R2)‖ ^ (2 * m) * Real.exp (-(c_exp * α) * ‖(x.1 : R2)‖ ^ 2) ≤
          C * α⁻¹ ^ (m + 1) := by
  let κ : ℝ := c_exp * rStar ^ 2 / 4
  have hκ : 0 < κ := by positivity [rStar_pos]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_tsum_nat_pow_exp_le (2 * m + 1) (β_max := κ * αL)
    (by positivity)
  refine ⟨12 * (2 * rStar) ^ (2 * m) * C₁ * κ⁻¹ ^ (m + 1), by positivity [rStar_pos],
    fun α hα hα_le ↦ ?_⟩
  obtain ⟨hs_nat, hts_nat⟩ := hC₁ (κ * α) (by positivity) (by nlinarith)
  let φ : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    ‖(x.1 : R2)‖ ^ (2 * m) * Real.exp (-(c_exp * α) * ‖(x.1 : R2)‖ ^ 2)
  have hshell_le : ∀ n : ℕ, ∑ q : sqShell (n + 1), φ (hexShellEquiv ⟨n, q⟩) ≤
      12 * (2 * rStar) ^ (2 * m) *
        (((n + 1 : ℝ) ^ (2 * m + 1)) * Real.exp (-(κ * α) * (n + 1 : ℝ) ^ 2)) := fun n ↦ by
    have hpt : ∀ q : sqShell (n + 1), φ (hexShellEquiv ⟨n, q⟩) ≤
        (2 * rStar) ^ (2 * m) * ((n + 1 : ℝ) ^ (2 * m)) *
          Real.exp (-(κ * α) * (n + 1 : ℝ) ^ 2) := fun q ↦ by
      dsimp only [φ]; rw [hexShellEquiv_coe]
      have hb := norm_hexPoint_bounds' q.1.1 q.1.2
      rw [mem_sqShell.mp q.2] at hb; push_cast at hb
      have hpow : ‖(hexPoint q.1.1 q.1.2 : R2)‖ ^ (2 * m) ≤
          (2 * rStar) ^ (2 * m) * ((n + 1 : ℝ) ^ (2 * m)) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb.2 (2 * m)
      have hexp : Real.exp (-(c_exp * α) * ‖(hexPoint q.1.1 q.1.2 : R2)‖ ^ 2) ≤
          Real.exp (-(κ * α) * (n + 1 : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq := pow_le_pow_left₀ (by positivity [rStar_pos] : 0 ≤ (rStar / 2) * ((n : ℝ) + 1))
          hb.1 2
        dsimp only [κ]; nlinarith [mul_pos hc hα]
      exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity [rStar_pos])
    calc ∑ q : sqShell (n + 1), φ (hexShellEquiv ⟨n, q⟩)
        ≤ ((sqShell (n + 1)).card : ℝ) * ((2 * rStar) ^ (2 * m) * ((n + 1 : ℝ) ^ (2 * m)) *
            Real.exp (-(κ * α) * (n + 1 : ℝ) ^ 2)) := by
          have := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset (sqShell (n + 1)))) ↦
            hpt q
          rwa [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
      _ ≤ (12 * ((n + 1 : ℕ) : ℝ)) * ((2 * rStar) ^ (2 * m) * ((n + 1 : ℝ) ^ (2 * m)) *
            Real.exp (-(κ * α) * (n + 1 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (sqShell_card_bounds (Nat.succ_pos n)).2)
            (by positivity [rStar_pos])
      _ = 12 * (2 * rStar) ^ (2 * m) *
            (((n + 1 : ℝ) ^ (2 * m + 1)) * Real.exp (-(κ * α) * (n + 1 : ℝ) ^ 2)) := by
          push_cast; rw [pow_succ]; ring
  have hs_shell : Summable fun n : ℕ ↦ ∑ q : sqShell (n + 1), φ (hexShellEquiv ⟨n, q⟩) :=
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hshell_le
      (hs_nat.mul_left _)
  have hs_φ : Summable φ := (summable_hexSubmodule_iff_shell (fun _ ↦ by positivity)).mpr hs_shell
  refine ⟨hs_φ, ?_⟩
  have hs_sig : Summable fun p : Σ n : ℕ, sqShell (n + 1) ↦ φ (hexShellEquiv p) :=
    hexShellEquiv.summable_iff.mpr hs_φ
  change ∑' x : {x : hexSubmodule // x ≠ 0}, φ x ≤ _
  rw [← hexShellEquiv.tsum_eq, Summable.tsum_sigma' (fun _ ↦ Summable.of_finite) hs_sig]
  simp_rw [tsum_fintype]
  have hle1 := Summable.tsum_le_tsum hshell_le hs_shell (hs_nat.mul_left _)
  rw [tsum_mul_left] at hle1
  rw [show (Real.sqrt (κ * α))⁻¹ ^ (2 * m + 1 + 1) = κ⁻¹ ^ (m + 1) * α⁻¹ ^ (m + 1) by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ κ * α), mul_inv, mul_pow]] at hts_nat
  exact (hle1.trans (mul_le_mul_of_nonneg_left hts_nat (by positivity [rStar_pos]))).trans_eq
    (by ring)

private noncomputable def hexClosedBall (R : ℝ) : Finset hexSubmodule :=
  (hexBallFinset' (R + 1)).filter (fun x ↦ ‖(x : R2)‖ ≤ R)

private lemma mem_hexClosedBall {R : ℝ} {x : hexSubmodule} :
    x ∈ hexClosedBall R ↔ ‖(x : R2)‖ ≤ R := by
  simp only [hexClosedBall, Finset.mem_filter, mem_hexBallFinset', and_iff_right_iff_imp]
  intro h; linarith

private lemma sum_hexClosedBall_norm_sq_le {R : ℝ} (hR : 0 ≤ R) :
    ∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2 ≤ (4 * R / rStar + 1) ^ 2 * R ^ 2 := by
  let K : ℕ := Nat.floor (2 * R / rStar)
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hI_card : I.card = 2 * K + 1 := by simp [I, Int.card_Icc]; omega
  have hcard : (hexClosedBall R).card ≤ (2 * K + 1) ^ 2 := by
    have hinj : Set.InjOn hexCoord (hexClosedBall R : Set hexSubmodule) := fun x _ y _ h ↦ by
      rw [← hexPoint_hexCoord x, ← hexPoint_hexCoord y, h]
    have hsub : (hexClosedBall R).image hexCoord ⊆ I ×ˢ I := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      have hb := (norm_hexPoint_bounds' (hexCoord x).1 (hexCoord x).2).1
      rw [hexPoint_hexCoord x] at hb
      have hmax_K : max (hexCoord x).1.natAbs (hexCoord x).2.natAbs ≤ K :=
        Nat.le_floor (by rw [le_div_iff₀ rStar_pos]; linarith [mem_hexClosedBall.mp hx])
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      all_goals omega
    calc (hexClosedBall R).card = ((hexClosedBall R).image hexCoord).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (I ×ˢ I).card := Finset.card_le_card hsub
      _ = (2 * K + 1) ^ 2 := by rw [Finset.card_product, hI_card, sq]
  have hK_le : 2 * (K : ℝ) + 1 ≤ 4 * R / rStar + 1 := by
    have h1 : (K : ℝ) ≤ 2 * R / rStar := Nat.floor_le (by positivity [rStar_pos])
    linarith [show 2 * (2 * R / rStar) = 4 * R / rStar by ring]
  have hsum : ∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2 ≤ ((hexClosedBall R).card : ℝ) * R ^ 2 := by
    have := Finset.sum_le_sum fun x (hx : x ∈ hexClosedBall R) ↦
      pow_le_pow_left₀ (norm_nonneg _) (mem_hexClosedBall.mp hx) 2
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  exact hsum.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg R)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK_le 2) (sq_nonneg R)))

private lemma tsum_split_hexClosedBall {f : hexSubmodule → ℝ} (hf : Summable f) (R : ℝ) :
    ∑' x : hexSubmodule, f x =
      (∑ x ∈ hexClosedBall R, f x) + ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖}, f x.1 := by
  let S : Set hexSubmodule := (hexClosedBall R : Set hexSubmodule)
  let T : Set hexSubmodule := {x : hexSubmodule | R < ‖(x : R2)‖}
  have hf_eq : ∀ x, f x = S.indicator f x + T.indicator f x := fun x ↦ by
    by_cases h : ‖(x : R2)‖ ≤ R
    · rw [Set.indicator_of_mem (show x ∈ S from mem_hexClosedBall.mpr h),
        Set.indicator_of_notMem (show x ∉ T from not_lt.mpr h), add_zero]
    · rw [Set.indicator_of_notMem (show x ∉ S from fun hx ↦ h (mem_hexClosedBall.mp hx)),
        Set.indicator_of_mem (show x ∈ T from lt_of_not_ge h), zero_add]
  rw [tsum_congr hf_eq, Summable.tsum_add (summable_subtype_iff_indicator.mp (hf.subtype _))
      (summable_subtype_iff_indicator.mp (hf.subtype _)),
    tsum_eq_sum (s := hexClosedBall R) (fun x hx ↦ Set.indicator_of_notMem hx f),
    Finset.sum_congr rfl (fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) f),
    ← tsum_subtype T f]
  rfl

private def hexNeZeroEquivNormPos :
    {x : hexSubmodule // x ≠ 0} ≃ {x : hexSubmodule // (0 : ℝ) < ‖(x : R2)‖} where
  toFun x := ⟨x.1, norm_pos_iff.mpr (by simpa using x.2)⟩
  invFun x := ⟨x.1, fun h ↦ by have := x.2; simp [h] at this⟩
  left_inv _ := rfl
  right_inv _ := rfl

end LatticeBounds

/-! ### Part 5: Lemma 3.3 (`lem:smallalpha`) -/

section SmallAlphaMain

private lemma gaussianEnergy_diff_eq_tsum_pos {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → R2} (hp_per : IsLatticePeriodic N p)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    (gaussianEnergy α (perturbedLattice p)).toReal -
      (gaussianEnergy α (hexSubmodule : Set R2)).toReal =
      ∑' x : {x : hexSubmodule // (0 : ℝ) < ‖(x : R2)‖},
        ∫ u, (gaussianFn α ((x.1 : R2) + u) - gaussianFn α (x.1 : R2))
          ∂(relDispMeasure N p x.1) := by
  have hM : rStar / 20 < rStar / 2 := by linarith [rStar_pos]
  rw [gaussianEnergy_perturbedLattice_of_periodic hα hN hp_per hM hp,
    gaussianEnergy_hexSubmodule hα, EReal.toReal_coe, EReal.toReal_coe]
  obtain ⟨hs1, hs2⟩ := summable_relDispMeasure_gaussianPot hα hN hp
  rw [← Summable.tsum_sub hs1 hs2, ← hexNeZeroEquivNormPos.tsum_eq]
  exact tsum_congr fun x ↦ integral_gaussianFn_diff_eq_sub hN x.1

private lemma gaussianEnergy_diff_eq_tsum {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → R2} (hp_per : IsLatticePeriodic N p)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    (gaussianEnergy α (perturbedLattice p)).toReal -
      (gaussianEnergy α (hexSubmodule : Set R2)).toReal =
      ∑' x : hexSubmodule,
        ∫ u, (gaussianFn α ((x : R2) + u) - gaussianFn α (x : R2))
          ∂(relDispMeasure N p x) := by
  rw [gaussianEnergy_diff_eq_tsum_pos hα hN hp_per hp,
    tsum_split_hexClosedBall (summable_integral_gaussianFn_diff_hexSubmodule hα hN hp) 0]
  have h0ball : hexClosedBall 0 = {0} := by
    ext x; rw [mem_hexClosedBall, Finset.mem_singleton]
    exact ⟨fun h ↦ Subtype.ext (norm_le_zero_iff.mp h), fun h ↦ by simp [h]⟩
  rw [h0ball, Finset.sum_singleton, relDispMeasure_zero hN p, integral_dirac]; simp

private noncomputable abbrev hessQuad (α : ℝ) (x u : R2) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, hessGaussianEntry α a b x * u a * u b

private lemma summable_hessian_integral {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → R2} (hp_per : IsLatticePeriodic N p) :
    Summable fun x : hexSubmodule ↦ ∫ u, hessQuad α (x : R2) u ∂(relDispMeasure N p x) := by
  have hs4 : Summable fun x : hexSubmodule ↦
      ‖(x : R2)‖ ^ 4 * Real.exp (-(Real.pi * α) * ‖(x : R2)‖ ^ 2) := by
    have hs := ZLattice.summable_exp_neg_mul_norm_add_sq (L := hexSubmodule)
      (c := Real.pi * α / 2) (by positivity [Real.pi_pos]) (0 : R2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
      (hs.mul_left (8 / (Real.pi * α) ^ 2))
    have hpow := pow_le_factorial_mul_exp 2
      (show 0 ≤ (Real.pi * α / 2) * ‖(x : R2)‖ ^ 2 by positivity [Real.pi_pos])
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-(Real.pi * α) * ‖(x : R2)‖ ^ 2)).le
    rw [show Real.exp (-(Real.pi * α) * ‖(x : R2)‖ ^ 2) *
        (2 * Real.exp (Real.pi * α / 2 * ‖(x : R2)‖ ^ 2)) =
        2 * Real.exp (-(Real.pi * α / 2) * ‖(x : R2)‖ ^ 2) by
      rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]; congr 2; ring,
      show ((Real.pi * α / 2) * ‖(x : R2)‖ ^ 2) ^ 2 = (Real.pi * α) ^ 2 / 4 * ‖(x : R2)‖ ^ 4 by
        ring] at hmul
    simpa [zero_add] using show ‖(x : R2)‖ ^ 4 * Real.exp (-(Real.pi * α) * ‖(x : R2)‖ ^ 2) ≤
      (8 / (Real.pi * α) ^ 2) * Real.exp (-(Real.pi * α / 2) * ‖(x : R2)‖ ^ 2) by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity [Real.pi_pos] : 0 < (Real.pi * α) ^ 2)]
      linarith
  have hs2 := summable_norm_sq_exp_hexSubmodule (c := Real.pi * α) (by positivity [Real.pi_pos])
  refine Summable.of_norm_bounded ((hs4.mul_left (32 * Real.pi ^ 4 * α ^ 2 * spectralSize N p)).add
    (hs2.mul_left (16 * Real.pi ^ 3 * α * spectralSize N p))) fun x ↦ ?_
  rw [Real.norm_eq_abs, integral_relDispMeasure, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)]
  set C_x := (4 * Real.pi ^ 2 * α ^ 2 * ‖(x : R2)‖ ^ 2 + 2 * Real.pi * α) *
    Real.exp (-(Real.pi * α) * ‖(x : R2)‖ ^ 2)
  have hpt : ∀ u : R2, |hessQuad α (x : R2) u| ≤ C_x * ‖u‖ ^ 2 := fun u ↦ by
    dsimp only [hessQuad, C_x]
    rw [sum_hessGaussianEntry_mul, gaussianFn_def, abs_mul, abs_mul,
      abs_of_nonneg (by positivity [Real.pi_pos] : 0 ≤ 2 * Real.pi * α),
      abs_of_nonneg (Real.exp_pos _).le,
      show -Real.pi * α * ‖(x : R2)‖ ^ 2 = -(Real.pi * α) * ‖(x : R2)‖ ^ 2 by ring]
    have hcs : ⟪(x : R2), u⟫_ℝ ^ 2 ≤ ‖(x : R2)‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have habs : |2 * Real.pi * α * ⟪(x : R2), u⟫_ℝ ^ 2 - ‖u‖ ^ 2| ≤
        (2 * Real.pi * α * ‖(x : R2)‖ ^ 2 + 1) * ‖u‖ ^ 2 := by
      have h1 := abs_sub_le (2 * Real.pi * α * ⟪(x : R2), u⟫_ℝ ^ 2) 0 (‖u‖ ^ 2)
      rw [sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity [Real.pi_pos] : 0 ≤ 2 * Real.pi * α * ⟪(x : R2), u⟫_ℝ ^ 2),
        abs_of_nonneg (sq_nonneg ‖u‖)] at h1
      nlinarith [mul_pos Real.pi_pos hα]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs (by positivity [Real.pi_pos] : 0 ≤ 2 * Real.pi * α))
      (Real.exp_pos (-(Real.pi * α) * ‖(x : R2)‖ ^ 2)).le
    linarith
  have hsum_abs : |∑ x' ∈ periodFundDomain N, hessQuad α (x : R2) (p (x' + x) - p x')| ≤
      C_x * ∑ x' ∈ periodFundDomain N, ‖p (x' + x) - p x'‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ ↦ hpt _)
  have hsm := integral_norm_sq_relDispMeasure_le_spectralSize hN hp_per x
  rw [integral_relDispMeasure, smul_eq_mul] at hsm
  have h1 := mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)
  have h2 := mul_le_mul_of_nonneg_left hsm (by positivity [Real.pi_pos] : 0 ≤ C_x)
  rw [← mul_assoc, mul_comm (((N : ℝ) ^ 2)⁻¹) C_x, mul_assoc] at h1
  exact (h1.trans h2).trans_eq (by dsimp only [C_x]; ring)

private lemma low_plus_high_lb {α αL : ℝ} (hα : 0 < α) (hα_le : α ≤ αL) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → R2} (hp_per : IsLatticePeriodic N p)
    {B : ℝ} (hB0 : 0 ≤ B) (hB20 : B ≤ rStar / 20) (hpB : ∀ x : hexSubmodule, ‖p x‖ ≤ B)
    {R : ℝ} (hR : 0 ≤ R) :
    mainLow α N p -
      112 * Real.pi ^ 4 * α ^ (3 / 2 : ℝ) * B * (∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2) *
        spectralSize N p -
      (16 * Real.pi ^ 4 * αL ^ 2 + 8 * Real.pi ^ 3 * αL / rStar ^ 2) *
        (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) *
        spectralSize N p ≤
    (gaussianEnergy α (perturbedLattice p)).toReal -
      (gaussianEnergy α (hexSubmodule : Set R2)).toReal := by
  have hp20 : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20 := fun x ↦ (hpB x).trans hB20
  rw [gaussianEnergy_diff_eq_tsum hα hN hp_per hp20,
    tsum_split_hexClosedBall (summable_integral_gaussianFn_diff_hexSubmodule hα hN hp20) R]
  have hlow_step1 : (1 / 2 : ℝ) * (∑ x ∈ hexClosedBall R,
        ∫ u, hessQuad α (x : R2) u ∂(relDispMeasure N p x)) -
      112 * Real.pi ^ 4 * α ^ (3 / 2 : ℝ) * B * (∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2) *
        spectralSize N p ≤
      ∑ x ∈ hexClosedBall R,
        ∫ u, (gaussianFn α ((x : R2) + u) - gaussianFn α (x : R2)) ∂(relDispMeasure N p x) := by
    rw [show (1 / 2 : ℝ) * (∑ x ∈ hexClosedBall R,
          ∫ u, hessQuad α (x : R2) u ∂(relDispMeasure N p x)) -
        112 * Real.pi ^ 4 * α ^ (3 / 2 : ℝ) * B * (∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2) *
          spectralSize N p =
      ∑ x ∈ hexClosedBall R, ((1 / 2 : ℝ) * ∫ u, hessQuad α (x : R2) u ∂(relDispMeasure N p x) -
        112 * Real.pi ^ 4 * α ^ (3 / 2 : ℝ) * B * ‖(x : R2)‖ ^ 2 * spectralSize N p) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hpt : ∀ x' : hexSubmodule,
        (1 / 2 : ℝ) * hessQuad α (x : R2) (p (x' + x) - p x') -
          14 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) * B * ‖p (x' + x) - p x'‖ ^ 2 ≤
        gaussianFn α ((x : R2) + (p (x' + x) - p x')) - gaussianFn α (x : R2) -
          (-2 * Real.pi * α * ⟪(x : R2), p (x' + x) - p x'⟫_ℝ * gaussianFn α (x : R2)) :=
      fun x' ↦ by
        set u := p (x' + x) - p x'
        have hu_le : ‖u‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hpB (x' + x), hpB x'])
        have ht3 := (abs_le.mp (gaussianFn_taylor3_abs_le hα (x : R2) u)).1
        have hcub : ‖u‖ ^ 3 ≤ 2 * B * ‖u‖ ^ 2 := by
          rw [show ‖u‖ ^ 3 = ‖u‖ * ‖u‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hu_le (sq_nonneg _)
        have hfac : 0 ≤ 7 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) := by positivity [Real.pi_pos]
        nlinarith
    have havg : (1 / 2 : ℝ) * ∫ u, hessQuad α (x : R2) u ∂(relDispMeasure N p x) -
          14 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) * B * (∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x)) ≤
        ∫ u, (gaussianFn α ((x : R2) + u) - gaussianFn α (x : R2)) ∂(relDispMeasure N p x) := by
      rw [← sub_zero (∫ u, (gaussianFn α ((x : R2) + u) - gaussianFn α (x : R2))
        ∂(relDispMeasure N p x)), ← integral_grad_relDispMeasure_eq_zero α hN hp_per x,
        integral_relDispMeasure, integral_relDispMeasure, integral_relDispMeasure,
        integral_relDispMeasure, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show (1 / 2 : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
            hessQuad α (x : R2) (p (x' + x) - p x')) -
          14 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) * B *
            (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖p (x' + x) - p x'‖ ^ 2) =
          ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
            ((1 / 2 : ℝ) * hessQuad α (x : R2) (p (x' + x) - p x') -
              14 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) * B * ‖p (x' + x) - p x'‖ ^ 2) by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring,
        ← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦ hpt x') (by positivity)
    have hsm := integral_norm_sq_relDispMeasure_le_spectralSize hN hp_per x
    have hfac : 0 ≤ 14 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) * B := by positivity [Real.pi_pos]
    nlinarith
  have hmain_split : mainLow α N p =
      (1 / 2 : ℝ) * (∑ x ∈ hexClosedBall R, ∫ u, hessQuad α (x : R2) u ∂(relDispMeasure N p x)) +
      (1 / 2 : ℝ) * ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ∫ u, hessQuad α (x.1 : R2) u ∂(relDispMeasure N p x.1) := by
    rw [mainLow_def, tsum_split_hexClosedBall (summable_hessian_integral hα hN hp_per) R, mul_add]
  let emb : {x : hexSubmodule // R < ‖(x : R2)‖} → {x : hexSubmodule // x ≠ 0} :=
    fun x ↦ ⟨x.1, fun h ↦ by have := x.2; simp [h] at this; linarith⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : {x : hexSubmodule // x ≠ 0} → hexSubmodule) h)
  have hs4_tail : Summable fun x : {x : hexSubmodule // R < ‖(x : R2)‖} ↦
      ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) := by
    obtain ⟨_, _, h4⟩ := exists_hexSubmodule_pow_exp_le 2 (c_exp := Real.pi / 2) (αL := α)
      (by positivity [Real.pi_pos]) hα
    exact ((h4 α hα le_rfl).1.comp_injective hemb_inj).congr fun x ↦ by
      dsimp only [Function.comp_apply, emb]; congr 1; congr 1; ring
  have hhess_tail : (1 / 2 : ℝ) * ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ∫ u, hessQuad α (x.1 : R2) u ∂(relDispMeasure N p x.1) ≤
      16 * Real.pi ^ 4 * αL ^ 2 *
        (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) *
        spectralSize N p := by
    rw [show 16 * Real.pi ^ 4 * αL ^ 2 *
          (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
            ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) *
          spectralSize N p =
        (1 / 2 : ℝ) * ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          (32 * Real.pi ^ 4 * αL ^ 2 * spectralSize N p) *
            (‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) by
      rw [tsum_mul_left]; ring]
    refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun x ↦ ?_)
      ((summable_hessian_integral hα hN hp_per).subtype _) (hs4_tail.mul_left _)) (by norm_num)
    have hpt : ∀ u : R2, hessQuad α (x.1 : R2) u ≤
        4 * Real.pi ^ 2 * α ^ 2 * ‖(x.1 : R2)‖ ^ 2 *
          Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) * ‖u‖ ^ 2 := fun u ↦ by
      dsimp only [hessQuad]; rw [sum_hessGaussianEntry_mul, gaussianFn_def]
      have hcs : ⟪(x.1 : R2), u⟫_ℝ ^ 2 ≤ ‖(x.1 : R2)‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have hexp : Real.exp (-Real.pi * α * ‖(x.1 : R2)‖ ^ 2) ≤
          Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos hα, sq_nonneg ‖(x.1 : R2)‖])
      have h1 : 2 * Real.pi * α * (2 * Real.pi * α * ⟪(x.1 : R2), u⟫_ℝ ^ 2 - ‖u‖ ^ 2) ≤
          4 * Real.pi ^ 2 * α ^ 2 * ‖(x.1 : R2)‖ ^ 2 * ‖u‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (2 * Real.pi * α)),
          mul_pos Real.pi_pos hα, sq_nonneg ‖u‖]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-Real.pi * α * ‖(x.1 : R2)‖ ^ 2)).le
      have h3 := mul_le_mul_of_nonneg_left hexp
        (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi ^ 2 * α ^ 2 * ‖(x.1 : R2)‖ ^ 2 * ‖u‖ ^ 2)
      linarith
    have hint_le : ∫ u, hessQuad α (x.1 : R2) u ∂(relDispMeasure N p x.1) ≤
        4 * Real.pi ^ 2 * α ^ 2 * ‖(x.1 : R2)‖ ^ 2 *
          Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) *
          (∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x.1)) := by
      rw [integral_relDispMeasure, integral_relDispMeasure, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, mul_comm (_ * Real.exp _) (((N : ℝ) ^ 2)⁻¹), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ hpt _
    have hsm := integral_norm_sq_relDispMeasure_le_spectralSize hN hp_per x.1
    have hα2 : α ^ 2 ≤ αL ^ 2 := pow_le_pow_left₀ hα.le hα_le 2
    have hle1 := hint_le.trans (mul_le_mul_of_nonneg_left hsm (by positivity [Real.pi_pos]))
    have hrest : 0 ≤ 32 * Real.pi ^ 4 * spectralSize N p *
        (‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) :=
      mul_nonneg (mul_nonneg (by positivity) (spectralSize_nonneg N p)) (by positivity)
    nlinarith
  obtain ⟨hs_w, _, hhigh⟩ := highLayers_lb hα hN hp_per hp20 R hR
  have hw_le_w4 : 8 * Real.pi ^ 3 * α *
      (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) *
      spectralSize N p ≤
      (8 * Real.pi ^ 3 * αL / rStar ^ 2) *
        (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) *
        spectralSize N p := by
    have hsum_le : ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) ≤
        (rStar ^ 2)⁻¹ * ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun x ↦ ?_) hs_w (hs4_tail.mul_left _)
      have hx0 : (x.1 : R2) ≠ 0 := fun h0 ↦ by have := x.2; rw [h0, norm_zero] at this; linarith
      have hxr : rStar ^ 2 ≤ ‖(x.1 : R2)‖ ^ 2 :=
        pow_le_pow_left₀ rStar_pos.le (rStar_le_norm_of_mem_hexSubmodule x.1.2 hx0) 2
      have h1 : ‖(x.1 : R2)‖ ^ 2 ≤ (rStar ^ 2)⁻¹ * ‖(x.1 : R2)‖ ^ 4 := by
        rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos rStar_pos)]
        nlinarith [sq_nonneg ‖(x.1 : R2)‖]
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.exp_pos (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)).le
      linarith
    have hαL_pos : 0 < αL := lt_of_lt_of_le hα hα_le
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by positivity [Real.pi_pos]))
      hsum_le (tsum_nonneg fun _ ↦ by positivity)
      (by positivity [Real.pi_pos] : 0 ≤ 8 * Real.pi ^ 3 * αL)
    exact (mul_le_mul_of_nonneg_right h1 (spectralSize_nonneg N p)).trans_eq (by ring)
  linarith

private lemma inv_pow_mul_exp_neg_div_le (k : ℕ) {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) :
    α⁻¹ ^ k * Real.exp (-(Δ / α)) ≤ (k.factorial : ℝ) / Δ ^ k := by
  have hpow := pow_le_factorial_mul_exp k (show 0 ≤ Δ / α by positivity)
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(Δ / α))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    div_pow, div_eq_mul_inv] at hmul
  rw [le_div_iff₀ (pow_pos hΔ k),
    show α⁻¹ ^ k * Real.exp (-(Δ / α)) * Δ ^ k =
      Δ ^ k * (α ^ k)⁻¹ * Real.exp (-(Δ / α)) by rw [inv_pow]; ring]
  linarith

private lemma tail_sum_fourth_le {α αL C₄ c_low K_tail Δ_req M R : ℝ}
    (hα : 0 < α) (hK_tail_pos : 0 < K_tail) (hK_tail_eq : K_tail =
      (16 * Real.pi ^ 4 * αL ^ 2 + 8 * Real.pi ^ 3 * αL / rStar ^ 2) * C₄)
    (hc_low_pos : 0 < c_low) (hΔ_ge1 : 1 ≤ Δ_req) (hΔ_ge2 : 24 * K_tail / c_low ≤ Δ_req)
    (hΔ_eq : Real.pi * M ^ 2 / 4 - Real.pi * rStar ^ 2 = Δ_req)
    (hR : 0 ≤ R) (hR_eq : R = M / α) (hαL : 0 < αL)
    (hs4 : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      ‖(x.1 : R2)‖ ^ (2 * 2) * Real.exp (-(Real.pi / 4 * α) * ‖(x.1 : R2)‖ ^ 2))
    (hts4 : ∑' x : {x : hexSubmodule // x ≠ 0},
      ‖(x.1 : R2)‖ ^ (2 * 2) * Real.exp (-(Real.pi / 4 * α) * ‖(x.1 : R2)‖ ^ 2) ≤
      C₄ * α⁻¹ ^ 3) :
    (16 * Real.pi ^ 4 * αL ^ 2 + 8 * Real.pi ^ 3 * αL / rStar ^ 2) *
      (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) ≤
      (c_low / 4) * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
  have hΔ_pos : 0 < Δ_req := by linarith
  let emb : {x : hexSubmodule // R < ‖(x : R2)‖} → {x : hexSubmodule // x ≠ 0} :=
    fun x ↦ ⟨x.1, fun h ↦ by have := x.2; simp [h] at this; linarith⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : {x : hexSubmodule // x ≠ 0} → hexSubmodule) h)
  have hs4_R : Summable fun x : {x : hexSubmodule // R < ‖(x : R2)‖} ↦
      ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 4) * ‖(x.1 : R2)‖ ^ 2) :=
    (hs4.comp_injective hemb_inj).congr fun x ↦ by
      dsimp only [Function.comp_apply, emb]; congr 1; congr 1; ring
  have hpt_split : ∀ x : {x : hexSubmodule // R < ‖(x : R2)‖},
      ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) ≤
        Real.exp (-(Real.pi * M ^ 2 / (4 * α))) *
          (‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 4) * ‖(x.1 : R2)‖ ^ 2)) := fun x ↦ by
    have hxsq : R ^ 2 ≤ ‖(x.1 : R2)‖ ^ 2 := pow_le_pow_left₀ hR x.2.le 2
    have hRsq : (Real.pi * α / 4) * R ^ 2 = Real.pi * M ^ 2 / (4 * α) := by
      rw [hR_eq]; field_simp [hα.ne']
    have hexp : Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) ≤
        Real.exp (-(Real.pi * M ^ 2 / (4 * α))) *
          Real.exp (-(Real.pi * α / 4) * ‖(x.1 : R2)‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos hα])
    linarith [mul_le_mul_of_nonneg_left hexp (pow_nonneg (norm_nonneg (x.1 : R2)) 4)]
  have hts4_split : ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) ≤
      Real.exp (-(Real.pi * M ^ 2 / (4 * α))) *
        ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 4) * ‖(x.1 : R2)‖ ^ 2) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt_split
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt_split (hs4_R.mul_left _))
      (hs4_R.mul_left _)
  have hts4_sub : ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 4) * ‖(x.1 : R2)‖ ^ 2) ≤
      C₄ * α⁻¹ ^ 3 := by
    let g : {x : hexSubmodule // x ≠ 0} → ℝ :=
      fun y ↦ ‖(y.1 : R2)‖ ^ (2 * 2) * Real.exp (-(Real.pi / 4 * α) * ‖(y.1 : R2)‖ ^ 2)
    have hcongr : ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 4) * ‖(x.1 : R2)‖ ^ 2) =
        ∑' y : {x : hexSubmodule // x ≠ 0}, (Set.range emb).indicator g y := by
      rw [← tsum_subtype (Set.range emb) g,
        ← (Equiv.ofInjective emb hemb_inj).tsum_eq (fun z : Set.range emb ↦ g z.1)]
      exact tsum_congr fun x ↦ by
        simp only [Equiv.ofInjective_apply, g, emb]; congr 1; congr 1; ring
    rw [hcongr]
    exact (Summable.tsum_le_tsum (fun y ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) y)
      (hs4.indicator _) hs4).trans hts4
  have hα_exp : α⁻¹ ^ 3 * Real.exp (-(Δ_req / α)) ≤ 6 / Δ_req ^ 3 := by
    simpa [Nat.factorial] using inv_pow_mul_exp_neg_div_le 3 hα hΔ_pos
  have hexp_split : Real.exp (-(Real.pi * M ^ 2 / (4 * α))) =
      Real.exp (-(Δ_req / α)) * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
    rw [← Real.exp_add]; congr 1
    have := congrArg (· / α) hΔ_eq; field_simp [hα.ne'] at this ⊢; linarith
  have hK_le : K_tail * (6 / Δ_req ^ 3) ≤ c_low / 4 := by
    have h1 : 24 * K_tail ≤ Δ_req * c_low := (div_le_iff₀ hc_low_pos).mp hΔ_ge2
    have hΔ13 : Δ_req ≤ Δ_req ^ 3 := by nlinarith [sq_nonneg (Δ_req - 1)]
    have h2 : 24 * K_tail ≤ c_low * Δ_req ^ 3 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hΔ_pos 3)]; linarith
  calc (16 * Real.pi ^ 4 * αL ^ 2 + 8 * Real.pi ^ 3 * αL / rStar ^ 2) *
        ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 4 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)
      ≤ K_tail * (α⁻¹ ^ 3 * Real.exp (-(Δ_req / α))) *
          Real.exp (-(Real.pi / α) * rStar ^ 2) :=
        (mul_le_mul_of_nonneg_left
          (hts4_split.trans (mul_le_mul_of_nonneg_left hts4_sub (Real.exp_pos _).le))
          (by positivity [Real.pi_pos, rStar_pos] :
            0 ≤ 16 * Real.pi ^ 4 * αL ^ 2 + 8 * Real.pi ^ 3 * αL / rStar ^ 2)).trans_eq
          (by rw [hK_tail_eq, hexp_split]; ring)
    _ ≤ (c_low / 4) * Real.exp (-(Real.pi / α) * rStar ^ 2) :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hα_exp hK_tail_pos.le) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le)

private lemma low_err_term_le {α αL c c_low K_low M R : ℝ}
    (hα : 0 < α) (hα_le : α ≤ αL) (hc_pos : 0 < c) (hM_pos : 0 < M)
    (hR : 0 ≤ R) (hR_eq : R = M / α) (hK_low_pos : 0 < K_low)
    (hK_low_eq : K_low = 112 * Real.pi ^ 4 * αL ^ (3 / 2 : ℝ) *
      ((4 / rStar + αL / M) ^ 2 * M ^ 4) * (24 / (Real.pi * rStar ^ 2) ^ 4))
    (hc_le_low : c ≤ c_low / (4 * K_low)) :
    112 * Real.pi ^ 4 * α ^ (3 / 2 : ℝ) *
      (c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)) *
      (∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2) ≤
      (c_low / 4) * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
  have hαL_pos : 0 < αL := lt_of_lt_of_le hα hα_le
  have hα32 : α ^ (3 / 2 : ℝ) ≤ αL ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hα.le hα_le (by norm_num)
  have hsum_R : ∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2 ≤
      ((4 / rStar + αL / M) ^ 2 * M ^ 4) * α⁻¹ ^ 4 := by
    have h2 : 4 * R / rStar + 1 ≤ (4 / rStar + αL / M) * (M * α⁻¹) := by
      rw [hR_eq]
      have hαM : (1 : ℝ) ≤ (αL / M) * (M * α⁻¹) := by
        rw [show (αL / M) * (M * α⁻¹) = αL / α by field_simp [hM_pos.ne', hα.ne']]
        exact (one_le_div hα).mpr hα_le
      linarith [show 4 * (M / α) / rStar = (4 / rStar) * (M * α⁻¹) by ring]
    exact (sum_hexClosedBall_norm_sq_le hR).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity [rStar_pos]) h2 2)
        (sq_nonneg R)).trans_eq (by rw [hR_eq, div_eq_mul_inv, mul_pow]; ring))
  have hα4_exp : α⁻¹ ^ 4 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      24 / (Real.pi * rStar ^ 2) ^ 4 := by
    have h := inv_pow_mul_exp_neg_div_le 4 hα (by positivity [Real.pi_pos, rStar_pos] :
      0 < Real.pi * rStar ^ 2)
    rw [show -(Real.pi * rStar ^ 2 / α) = -(Real.pi / α) * rStar ^ 2 by ring] at h
    simpa [Nat.factorial] using h
  have hexp2 : Real.exp (-(2 * Real.pi / α) * rStar ^ 2) =
      Real.exp (-(Real.pi / α) * rStar ^ 2) * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcK : c * K_low ≤ c_low / 4 :=
    (mul_le_mul_of_nonneg_right hc_le_low hK_low_pos.le).trans_eq (by field_simp [hK_low_pos.ne'])
  have h1 := mul_le_mul
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα32 (by positivity : (0 : ℝ) ≤ 112 * Real.pi ^ 4))
      (by positivity : 0 ≤ c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)))
    hsum_R (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  calc 112 * Real.pi ^ 4 * α ^ (3 / 2 : ℝ) *
        (c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)) *
        (∑ x ∈ hexClosedBall R, ‖(x : R2)‖ ^ 2)
      ≤ c * (112 * Real.pi ^ 4 * αL ^ (3 / 2 : ℝ) * ((4 / rStar + αL / M) ^ 2 * M ^ 4)) *
          (α⁻¹ ^ 4 * Real.exp (-(Real.pi / α) * rStar ^ 2)) *
          Real.exp (-(Real.pi / α) * rStar ^ 2) := h1.trans_eq (by rw [hexp2]; ring)
    _ ≤ (c * K_low) * Real.exp (-(Real.pi / α) * rStar ^ 2) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα4_exp
          (by positivity [Real.pi_pos, rStar_pos])) (Real.exp_pos _).le).trans_eq
          (by rw [hK_low_eq]; ring)
    _ ≤ (c_low / 4) * Real.exp (-(Real.pi / α) * rStar ^ 2) :=
        mul_le_mul_of_nonneg_right hcK (Real.exp_pos _).le

/-- Lemma 3.3 (`lem:smallalpha`, `LowerboundAlphaSmall` and `quantitativealphaSMALL_2`):
quantitative small-`α` lower bounds on `E_α(A₂ + p) - E_α(A₂)` uniformly for `0 < α ≤ αL`. -/
theorem exists_small_alpha_bounds (αL : ℝ) (hαL : 1 ≤ αL) :
    ∃ c > 0, ∃ C > 0,
      c * Real.exp (-(2 * Real.pi / αL) * rStar ^ 2) ≤ rStar / 20 ∧
      ∀ α, 0 < α → α ≤ αL → ∀ {N : ℕ}, 0 < N →
        ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
          ((∀ x : hexSubmodule, ‖p x‖ ≤ c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)) →
            c * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p ≤
              (gaussianEnergy α (perturbedLattice p)).toReal -
                (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) ∧
          ((∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) →
            -(C * α⁻¹ * spectralSize N p) ≤
              (gaussianEnergy α (perturbedLattice p)).toReal -
                (gaussianEnergy α (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal) := by
  have hαL_pos : 0 < αL := by linarith
  obtain ⟨c_low, hc_low_pos, hc_low⟩ := exists_mainLow_coercive αL hαL
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_hexSubmodule_pow_exp_le 1 (c_exp := Real.pi / 2) (αL := αL)
    (by positivity [Real.pi_pos]) hαL_pos
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_hexSubmodule_pow_exp_le 2 (c_exp := Real.pi / 4) (αL := αL)
    (by positivity [Real.pi_pos]) hαL_pos
  obtain ⟨K_tail, hK_tail_eq⟩ : ∃ x : ℝ,
      x = (16 * Real.pi ^ 4 * αL ^ 2 + 8 * Real.pi ^ 3 * αL / rStar ^ 2) * C₄ := ⟨_, rfl⟩
  have hK_tail_pos : 0 < K_tail := by rw [hK_tail_eq]; positivity [Real.pi_pos, rStar_pos]
  obtain ⟨Δ_req, hΔ_req_eq⟩ : ∃ x : ℝ, x = max 1 (24 * K_tail / c_low) := ⟨_, rfl⟩
  have hΔ_req_ge1 : 1 ≤ Δ_req := hΔ_req_eq ▸ le_max_left _ _
  have hΔ_req_ge2 : 24 * K_tail / c_low ≤ Δ_req := hΔ_req_eq ▸ le_max_right _ _
  have hΔ_req_pos : 0 < Δ_req := by linarith
  obtain ⟨M, hM_eq⟩ : ∃ x : ℝ, x = Real.sqrt (4 * (rStar ^ 2 + Δ_req / Real.pi)) := ⟨_, rfl⟩
  have hM_sq : M ^ 2 = 4 * (rStar ^ 2 + Δ_req / Real.pi) :=
    hM_eq ▸ Real.sq_sqrt (by positivity [Real.pi_pos, rStar_pos])
  have hM_pos : 0 < M := hM_eq ▸ Real.sqrt_pos.mpr (by positivity [Real.pi_pos, rStar_pos])
  have hΔ_eq : Real.pi * M ^ 2 / 4 - Real.pi * rStar ^ 2 = Δ_req := by
    rw [hM_sq]; field_simp [Real.pi_pos.ne']; ring
  obtain ⟨K_low, hK_low_eq⟩ : ∃ x : ℝ, x = 112 * Real.pi ^ 4 * αL ^ (3 / 2 : ℝ) *
      ((4 / rStar + αL / M) ^ 2 * M ^ 4) * (24 / (Real.pi * rStar ^ 2) ^ 4) := ⟨_, rfl⟩
  have hK_low_pos : 0 < K_low := by rw [hK_low_eq]; positivity [Real.pi_pos, rStar_pos]
  obtain ⟨c, hc_eq⟩ : ∃ x : ℝ, x = min (c_low / 2)
      (min (c_low / (4 * K_low)) (rStar / 20 * Real.exp ((2 * Real.pi / αL) * rStar ^ 2))) :=
    ⟨_, rfl⟩
  have hc_pos : 0 < c := by
    rw [hc_eq]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity [rStar_pos]))
  have hc_le_half : c ≤ c_low / 2 := hc_eq ▸ min_le_left _ _
  have hc_le_low : c ≤ c_low / (4 * K_low) := hc_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc_cap : c * Real.exp (-(2 * Real.pi / αL) * rStar ^ 2) ≤ rStar / 20 := by
    have h1 : c ≤ rStar / 20 * Real.exp ((2 * Real.pi / αL) * rStar ^ 2) :=
      hc_eq ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(2 * Real.pi / αL) * rStar ^ 2)).le
    rwa [mul_assoc, ← Real.exp_add, show (2 * Real.pi / αL) * rStar ^ 2 +
      -(2 * Real.pi / αL) * rStar ^ 2 = 0 by ring, Real.exp_zero, mul_one] at h2
  refine ⟨c, hc_pos, 8 * Real.pi ^ 3 * C₂, by positivity [Real.pi_pos], hc_cap,
    fun α hα hα_le N hN p hp_per ↦ ⟨fun hp_small ↦ ?_, fun hp20 ↦ ?_⟩⟩
  · have hB_le20 : c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2) ≤ rStar / 20 := by
      have hexp : Real.exp (-(2 * Real.pi / α) * rStar ^ 2) ≤
          Real.exp (-(2 * Real.pi / αL) * rStar ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 * Real.pi / αL ≤ 2 * Real.pi / α := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hα hα_le) (by positivity [Real.pi_pos])
        nlinarith [sq_nonneg rStar]
      exact (mul_le_mul_of_nonneg_left hexp hc_pos.le).trans hc_cap
    obtain ⟨R, hR_eq⟩ : ∃ x : ℝ, x = M / α := ⟨_, rfl⟩
    have hR : 0 ≤ R := by rw [hR_eq]; positivity
    have hcomb := low_plus_high_lb hα hα_le hN hp_per
      (B := c * Real.exp (-(2 * Real.pi / α) * rStar ^ 2)) (by positivity) hB_le20 hp_small hR
    have hmain := hc_low α hα hα_le hN hp_per
    obtain ⟨hs4, hts4⟩ := hC₄ α hα hα_le
    have htail_le := tail_sum_fourth_le hα hK_tail_pos hK_tail_eq hc_low_pos hΔ_req_ge1
      hΔ_req_ge2 hΔ_eq hR hR_eq hαL_pos hs4 hts4
    have hlow_err_le := low_err_term_le hα hα_le hc_pos hM_pos hR hR_eq hK_low_pos hK_low_eq
      hc_le_low
    have hsm_nn := spectralSize_nonneg N p
    have h1 := mul_le_mul_of_nonneg_right htail_le hsm_nn
    have h2 := mul_le_mul_of_nonneg_right hlow_err_le hsm_nn
    have h3 : c * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p ≤
        (c_low / 2) * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le_half (Real.exp_pos _).le) hsm_nn
    linarith
  · rw [gaussianEnergy_diff_eq_tsum_pos hα hN hp_per hp20]
    obtain ⟨_, _, hhigh0⟩ := highLayers_lb hα hN hp_per hp20 0 le_rfl
    obtain ⟨_, hts2⟩ := hC₂ α hα hα_le
    have hts_eq : ∑' x : {x : hexSubmodule // (0 : ℝ) < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) =
        ∑' x : {x : hexSubmodule // x ≠ 0},
          ‖(x.1 : R2)‖ ^ (2 * 1) * Real.exp (-(Real.pi / 2 * α) * ‖(x.1 : R2)‖ ^ 2) := by
      rw [← hexNeZeroEquivNormPos.tsum_eq]
      refine tsum_congr fun x ↦ ?_
      change ‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) =
        ‖(x.1 : R2)‖ ^ (2 * 1) * Real.exp (-(Real.pi / 2 * α) * ‖(x.1 : R2)‖ ^ 2)
      simp only [mul_one]; congr 1; congr 1; ring
    rw [hts_eq] at hhigh0
    have hbound : 8 * Real.pi ^ 3 * α * (C₂ * α⁻¹ ^ (1 + 1)) = 8 * Real.pi ^ 3 * C₂ * α⁻¹ := by
      rw [pow_two]; field_simp [hα.ne']
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hts2 (by positivity [Real.pi_pos] : 0 ≤ 8 * Real.pi ^ 3 * α))
      (spectralSize_nonneg N p)
    rw [hbound] at hmul
    linarith

end SmallAlphaMain

end Papers.arxiv_2511_03353
