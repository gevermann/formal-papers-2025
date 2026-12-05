module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.Density

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shifted Jacobi Matrix $J^{(1)}$, Isometric Shift Transport, and Zero Sets $Z(F)_{v_0}$

This module formalizes the shifted-Jacobi correspondence from Section 3 of `arXiv:2510.04690v2`
(`besz10v2.tex:465-466`) together with the full zero-set characterization $Z(F)_{v_0}$ from
Section 1 (`besz10v2.tex:192-193`):

1. **Shifted Jacobi parameters `shiftSeq`**: `orthoPoly (shiftSeq a) (shiftSeq b) n =
   C (a 0) * secondKindPoly a b (n + 1)` (`q_{n+1}/q_1`) and inheritance of indeterminacy
   `isIndeterminate_shift`.
2. **Shift operators on $\ell^2$**: isometric right shift `rightShiftOp : ℓ² →ₗᵢ[ℂ] ℓ²` with range
   `{e₀}ᗮ` and continuous left shift `leftShiftOp : ℓ² →L[ℂ] ℓ²`.
3. **Nevanlinna & domain transport**: `nevD_shift_eq`, closure-domain preservation under
   `rightShiftOp`, `nevB_shift_eq_neg_nevC`, and the exact isometric identification
   `map_rightShiftOp_subspaceP_at_shift`:
   `rightShiftOp '' P^{(1)}(v₀) = Q(v₀)`.
4. **Infinite real zero sets**: `infinite_real_zeros_nevA` via `nevD_shift_eq`, Wronskian and Rolle
   interlacing of `nevA(·, v₀)` and `nevC(·, v₀)`, `infinite_real_zeros_nevC`, and the complete
   countably-infinite real zero-set theorem for all four functions $A, B, C, D$.

## Main declarations

* `Papers.arxiv_2510_04690.shiftSeq`, `Papers.arxiv_2510_04690.orthoPoly_shift`,
  `Papers.arxiv_2510_04690.isIndeterminate_shift`.
* `Papers.arxiv_2510_04690.rightShiftOp`, `Papers.arxiv_2510_04690.leftShiftOp`,
  `Papers.arxiv_2510_04690.range_rightShiftOp_eq_orthogonal_e0`.
* `Papers.arxiv_2510_04690.nevD_shift_eq`,
  `Papers.arxiv_2510_04690.map_rightShiftOp_subspaceP_at_shift`.
* `Papers.arxiv_2510_04690.infinite_real_zeros_nevA`,
  `Papers.arxiv_2510_04690.interlacing_real_zeros_nevA_nevC`,
  `Papers.arxiv_2510_04690.infinite_real_zeros_nevC`.

## Source correspondence

Corresponds to `besz10v2.tex` (`arXiv:2510.04690v2`):
* Section 1 (`besz10v2.tex:192-193`): countably infinite real zero sets $Z(F)_{v_0}$ for
  $F \in \{A, B, C, D\}$.
* Section 3 (`besz10v2.tex:465-466`): truncated Jacobi matrix $J^{(1)}$ and relation between
  $P^{(1)}(v_0)$ and $Q(v_0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Shifted Sequences, Shifted Polynomials, and Indeterminacy -/

/-- Shifted Jacobi coefficient sequence $s^{(1)}(n) = s(n + 1)$ obtaining the truncated matrix
$J^{(1)}$ (`besz10v2.tex:465-466`). -/
def shiftSeq (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s (n + 1)

@[simp]
lemma shiftSeq_apply (s : ℕ → ℝ) (n : ℕ) : shiftSeq s n = s (n + 1) := by rfl

lemma shiftSeq_pos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) : ∀ n, 0 < shiftSeq a n := fun n ↦
  ha (n + 1)

/-- Orthonormal polynomials of the truncated matrix $J^{(1)}$ equal $q_{n+1} / q_1 = a_0 q_{n+1}$
(`besz10v2.tex:466`). -/
theorem orthoPoly_shift {a : ℕ → ℝ} (b : ℕ → ℝ) (ha0 : a 0 ≠ 0) (n : ℕ) :
    orthoPoly (shiftSeq a) (shiftSeq b) n = C (a 0) * secondKindPoly a b (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [orthoPoly_zero, secondKindPoly_one, ← C.map_mul, mul_inv_cancel₀ ha0, C_1]
  | one =>
    rw [orthoPoly_one, secondKindPoly_add_two, secondKindPoly_one, secondKindPoly_zero,
      mul_zero, sub_zero, shiftSeq_apply, shiftSeq_apply, Nat.zero_add]
    have haC : C (a 0) * C (a 0)⁻¹ = 1 := by
      rw [← C.map_mul, mul_inv_cancel₀ ha0, C_1]
    calc
      C (a 1)⁻¹ * (X - C (b 1)) = C (a 1)⁻¹ * (X - C (b 1)) * (C (a 0) * C (a 0)⁻¹) := by
        rw [haC, mul_one]
      _ = C (a 0) * (C (a 1)⁻¹ * ((X - C (b 1)) * C (a 0)⁻¹)) := by ring
  | more k ih0 ih1 =>
    rw [orthoPoly_add_two, secondKindPoly_add_two, ih0, ih1]
    simp only [shiftSeq_apply]
    ring

/-- Indeterminacy passes from $(a, b)$ to $(a^{(1)}, b^{(1)})$ via square-summability of
$q_{n+1}(i)$. -/
theorem isIndeterminate_shift {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    IsIndeterminate (shiftSeq a) (shiftSeq b) := by
  have hqI := memℓp_secondKindPoly_of_isIndeterminate ha hind Complex.I
  have hq_sum : Summable (fun n : ℕ ↦ ‖aeval Complex.I (secondKindPoly a b n)‖ ^ 2) := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hqI
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hqI
  have hq1_sum : Summable (fun n : ℕ ↦ ‖aeval Complex.I (secondKindPoly a b (n + 1))‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hq_sum
  have hp1_sum : Summable (fun n : ℕ ↦
      ‖aeval Complex.I (orthoPoly (shiftSeq a) (shiftSeq b) n)‖ ^ 2) := by
    have heq : (fun n : ℕ ↦ ‖aeval Complex.I (orthoPoly (shiftSeq a) (shiftSeq b) n)‖ ^ 2) =
        fun n : ℕ ↦ |a 0| ^ 2 * ‖aeval Complex.I (secondKindPoly a b (n + 1))‖ ^ 2 := by
      ext n
      rw [orthoPoly_shift b (ha 0).ne', map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rw [heq]
    exact hq1_sum.mul_left _
  have hp1_mem : Memℓp (fun n ↦ aeval Complex.I (orthoPoly (shiftSeq a) (shiftSeq b) n)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hp1_sum
  exact isIndeterminate_of_memℓp_orthoPoly_I (shiftSeq_pos ha) hp1_mem

/-! ### Isometric Right Shift and Continuous Left Shift on $\ell^2$ -/

private def rightShiftFun (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => c n

private lemma memℓp_rightShiftFun {c : ℕ → ℂ} (hc : Memℓp c 2) :
    Memℓp (rightShiftFun c) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hc ⊢
  refine (summable_nat_add_iff 1).mp ?_
  simpa only [rightShiftFun] using hc

private lemma memℓp_leftShiftFun {c : ℕ → ℂ} (hc : Memℓp c 2) :
    Memℓp (fun n : ℕ ↦ c (n + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hc ⊢
  exact (summable_nat_add_iff 1).mpr hc

/-- Isometric right shift $(c_0, c_1, \dots) \mapsto (0, c_0, c_1, \dots)$ on $\ell^2$. -/
def rightShiftOp : ℓ² →ₗᵢ[ℂ] ℓ² where
  toFun c := ⟨rightShiftFun c, memℓp_rightShiftFun c.2⟩
  map_add' c d := by
    ext n
    cases n with
    | zero => exact (add_zero (0 : ℂ)).symm
    | succ _ => rfl
  map_smul' α c := by
    ext n
    cases n with
    | zero => exact (smul_zero α).symm
    | succ _ => rfl
  norm_map' c := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hL := lp.norm_rpow_eq_tsum h2 ⟨rightShiftFun c, memℓp_rightShiftFun c.2⟩
    have hR := lp.norm_rpow_eq_tsum h2 c
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hL hR
    have hsum : Summable (fun n : ℕ ↦ ‖rightShiftFun c n‖ ^ 2) := by
      have hm := memℓp_rightShiftFun c.2
      rw [memℓp_gen_iff h2] at hm
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
    have hts : ∑' n : ℕ, ‖rightShiftFun c n‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
      rw [hsum.tsum_eq_zero_add]
      simp [rightShiftFun]
    have hsq : ‖(⟨rightShiftFun c, memℓp_rightShiftFun c.2⟩ : ℓ²)‖ ^ 2 = ‖c‖ ^ 2 := by
      simpa only [hL, hR] using hts
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
lemma rightShiftOp_apply_zero (c : ℓ²) : rightShiftOp c 0 = 0 := by rfl

@[simp]
lemma rightShiftOp_apply_succ (c : ℓ²) (n : ℕ) : rightShiftOp c (n + 1) = c n := by rfl

/-- Continuous left shift $(c_0, c_1, \dots) \mapsto (c_1, c_2, \dots)$ on $\ell^2$. -/
def leftShiftOp : ℓ² →L[ℂ] ℓ² :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun n ↦ c (n + 1), memℓp_leftShiftFun c.2⟩
      map_add' := fun c d ↦ by ext n; rfl
      map_smul' := fun α c ↦ by ext n; rfl }
    1
    (fun c ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) := by
        have hm : Memℓp (c : ℕ → ℂ) 2 := lp.memℓp c
        rw [memℓp_gen_iff h2] at hm
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
      have hL := lp.norm_rpow_eq_tsum h2 ⟨fun n ↦ c (n + 1), memℓp_leftShiftFun c.2⟩
      have hR := lp.norm_rpow_eq_tsum h2 c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hL hR
      have hle : ‖(⟨fun n ↦ c (n + 1), memℓp_leftShiftFun c.2⟩ : ℓ²)‖ ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [hL, hR, hc_sum.tsum_eq_zero_add]
        exact le_add_of_nonneg_left (sq_nonneg _)
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle)

@[simp]
lemma leftShiftOp_apply (c : ℓ²) (n : ℕ) : leftShiftOp c n = c (n + 1) := by rfl

@[simp]
lemma leftShiftOp_rightShiftOp (c : ℓ²) : leftShiftOp (rightShiftOp c) = c := by
  ext n; simp

lemma rightShiftOp_leftShiftOp (c : ℓ²) :
    rightShiftOp (leftShiftOp c) = c - c 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) := by
  ext n
  cases n with
  | zero =>
    change (0 : ℂ) = c 0 - c 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) 0
    simp [lp.single_apply]
  | succ k =>
    change c (k + 1) = c (k + 1) - c 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) (k + 1)
    simp [lp.single_apply]

/-- The range of `rightShiftOp` equals `{e₀}ᗮ`. -/
theorem range_rightShiftOp_eq_orthogonal_e0 :
    LinearMap.range rightShiftOp.toLinearMap =
      (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨x, rfl⟩ w hw
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun u v _ _ ihu ihv ↦ by rw [inner_add_left, ihu, ihv, add_zero])
      (fun α u _ ihu ↦ by rw [inner_smul_left, ihu, mul_zero]) hw
    rintro _ rfl
    rw [lp.inner_single_left]
    simp
  · intro hy
    have hy0 : y 0 = 0 := by
      have h := hy _ (Submodule.subset_span (Set.mem_singleton _))
      simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using h
    refine ⟨leftShiftOp y, ?_⟩
    change rightShiftOp (leftShiftOp y) = y
    rw [rightShiftOp_leftShiftOp, hy0, zero_smul, sub_zero]

/-! ### Shifted Nevanlinna Functions, Domain Transport, and `Q(v₀)` Identity -/

/-- Under the shift $J \mapsto J^{(1)}$, $\mathfrak{p}_z^{(1)}$ shifts to $a_0 \mathfrak{q}_z$. -/
theorem rightShiftOp_vecP_shift (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (z : ℂ) :
    rightShiftOp (vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
      (isIndeterminate_shift ha hind) z) = (a 0 : ℂ) • vecQ a b ha hind z := by
  ext n
  cases n with
  | zero =>
    change (0 : ℂ) = (a 0 : ℂ) • vecQ a b ha hind z 0
    rw [vecQ_apply, secondKindPoly_zero, map_zero, smul_zero]
  | succ k =>
    rw [rightShiftOp_apply_succ, vecP_apply, orthoPoly_shift b (ha 0).ne', lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, vecQ_apply, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one]

/-- Fundamental identity $D^{(1)}(u, v) = a_0^2 A(u, v)$. -/
theorem nevD_shift_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u v : ℂ) :
    nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha) (isIndeterminate_shift ha hind) u v =
      (a 0 : ℂ) ^ 2 * nevA a b ha hind u v := by
  rw [nevD_def, nevA_def, ← rightShiftOp.inner_map_map]
  have hconj : conjVec (rightShiftOp (vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) u)) =
      rightShiftOp (conjVec (vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) u)) := by
    ext n
    cases n with
    | zero => rw [conjVec_apply, rightShiftOp_apply_zero, rightShiftOp_apply_zero, star_zero]
    | succ k => rw [conjVec_apply, rightShiftOp_apply_succ, rightShiftOp_apply_succ, conjVec_apply]
  rw [← hconj, rightShiftOp_vecP_shift a b ha hind u, rightShiftOp_vecP_shift a b ha hind v,
    conjVec_smul, Complex.star_def, Complex.conj_ofReal, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  ring

private lemma rightShiftOp_mem_finiteSupport {c : ℓ²} (hc : c ∈ finiteSupportSubmodule) :
    rightShiftOp c ∈ finiteSupportSubmodule := by
  rw [mem_finiteSupportSubmodule_iff] at hc ⊢
  refine (hc.image (· + 1)).subset fun n hn ↦ ?_
  cases n with
  | zero => simp [Function.mem_support] at hn
  | succ k => exact ⟨k, by simpa [Function.mem_support] using hn, rfl⟩

private lemma minimalHalfLineJacobi_rightShiftOp (a b : ℕ → ℝ) {c : ℓ²}
    (hc : c ∈ (minimalHalfLineJacobi (shiftSeq a) (shiftSeq b)).domain)
    (hcR : rightShiftOp c ∈ (minimalHalfLineJacobi a b).domain) :
    minimalHalfLineJacobi a b ⟨rightShiftOp c, hcR⟩ =
      ((a 0 : ℂ) * c 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
        rightShiftOp (minimalHalfLineJacobi (shiftSeq a) (shiftSeq b) ⟨c, hc⟩) := by
  ext n
  change (minimalHalfLineJacobi a b ⟨rightShiftOp c, hcR⟩ : ℓ²) n =
    ((a 0 : ℂ) * c 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) n +
      rightShiftOp (minimalHalfLineJacobi (shiftSeq a) (shiftSeq b) ⟨c, hc⟩) n
  cases n with
  | zero =>
    rw [minimalHalfLineJacobi_apply, halfLineFormalDiff_zero, rightShiftOp_apply_zero,
      lp.single_apply]
    simp
  | succ k =>
    rw [minimalHalfLineJacobi_apply, rightShiftOp_apply_succ, minimalHalfLineJacobi_apply,
      lp.single_apply]
    cases k with
    | zero =>
      simp [halfLineFormalDiff_succ, halfLineFormalDiff_zero, shiftSeq_apply]
    | succ m =>
      simp [halfLineFormalDiff_succ, shiftSeq_apply]

/-- `rightShiftOp` maps $D(T^{(1)})$ into $D(T)$. -/
theorem rightShiftOp_mem_jacobiClosure_domain {a b : ℕ → ℝ} {c : ℓ²}
    (hc : c ∈ (jacobiClosure (shiftSeq a) (shiftSeq b)).domain) :
    rightShiftOp c ∈ (jacobiClosure a b).domain := by
  obtain ⟨seq, hdom, hc_tend, hd_tend⟩ :=
    (mem_jacobiClosure_iff (shiftSeq a) (shiftSeq b) c
      (jacobiClosure (shiftSeq a) (shiftSeq b) ⟨c, hc⟩)).mp ⟨hc, rfl⟩
  have hdomR : ∀ k, rightShiftOp (seq k) ∈ (minimalHalfLineJacobi a b).domain := fun k ↦ by
    rw [minimalHalfLineJacobi_domain]
    exact rightShiftOp_mem_finiteSupport ((minimalHalfLineJacobi_domain _ _).symm ▸ hdom k)
  suffices h : ∃ hcR : rightShiftOp c ∈ (jacobiClosure a b).domain,
      jacobiClosure a b ⟨rightShiftOp c, hcR⟩ =
        ((a 0 : ℂ) * c 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
          rightShiftOp (jacobiClosure (shiftSeq a) (shiftSeq b) ⟨c, hc⟩) from h.1
  rw [mem_jacobiClosure_iff]
  refine ⟨fun k ↦ rightShiftOp (seq k), hdomR,
    rightShiftOp.continuous.tendsto c |>.comp hc_tend, ?_⟩
  have heval0 : Tendsto (fun k : ℕ ↦ seq k 0) atTop (𝓝 (c 0)) := by
    have hcont : Continuous fun x : ℓ² ↦
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), x⟫_ℂ :=
      continuous_const.inner continuous_id
    have h0 : ∀ x : ℓ², ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), x⟫_ℂ = x 0 := fun x ↦ by
      rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    rw [← h0 c]
    exact ((hcont.tendsto c).comp hc_tend).congr fun k ↦ h0 (seq k)
  have hterm1 : Tendsto (fun k : ℕ ↦
        ((a 0 : ℂ) * seq k 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) atTop
      (𝓝 (((a 0 : ℂ) * c 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))) :=
    (tendsto_const_nhds.mul heval0).smul tendsto_const_nhds
  have hterm2 : Tendsto (fun k : ℕ ↦
        rightShiftOp (minimalHalfLineJacobi (shiftSeq a) (shiftSeq b) ⟨seq k, hdom k⟩)) atTop
      (𝓝 (rightShiftOp (jacobiClosure (shiftSeq a) (shiftSeq b) ⟨c, hc⟩))) :=
    rightShiftOp.continuous.tendsto _ |>.comp hd_tend
  have heq : (fun k : ℕ ↦ minimalHalfLineJacobi a b ⟨rightShiftOp (seq k), hdomR k⟩) =
      fun k : ℕ ↦
        ((a 0 : ℂ) * seq k 0) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
          rightShiftOp (minimalHalfLineJacobi (shiftSeq a) (shiftSeq b) ⟨seq k, hdom k⟩) :=
    funext fun k ↦ minimalHalfLineJacobi_rightShiftOp a b (hdom k) (hdomR k)
  rw [heq]
  exact hterm1.add hterm2

/-- Whenever $A(u, v) = 0$, $B^{(1)}(u, v) = -C(u, v)$. -/
theorem nevB_shift_eq_neg_nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    {u v : ℂ} (hA : nevA a b ha hind u v = 0) :
    nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha) (isIndeterminate_shift ha hind) u v =
      -nevC a b ha hind u v := by
  have hD' : nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha) (isIndeterminate_shift ha hind)
      u v = 0 := by
    rw [nevD_shift_eq a b ha hind, hA, mul_zero]
  have hw' := vecP_add_nevB_smul_vecP_mem_domain (shiftSeq_pos ha)
    (isIndeterminate_shift ha hind) hD'
  have hw := rightShiftOp_mem_jacobiClosure_domain hw'
  have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha 0).ne'
  have hscaled : vecQ a b ha hind u +
      nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha) (isIndeterminate_shift ha hind) u v •
        vecQ a b ha hind v ∈ (jacobiClosure a b).domain := by
    have heq : rightShiftOp (vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
          (isIndeterminate_shift ha hind) u +
        nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha) (isIndeterminate_shift ha hind) u v •
          vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
            (isIndeterminate_shift ha hind) v) =
        (a 0 : ℂ) • (vecQ a b ha hind u +
          nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha) (isIndeterminate_shift ha hind) u v •
            vecQ a b ha hind v) := by
      rw [map_add, map_smul, rightShiftOp_vecP_shift a b ha hind u,
        rightShiftOp_vecP_shift a b ha hind v, smul_add, smul_comm]
    rw [heq] at hw
    have hfin := (jacobiClosure a b).domain.smul_mem (a 0 : ℂ)⁻¹ hw
    rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at hfin
  exact eq_neg_nevC_of_vecQ_add_smul_vecQ_mem_domain ha hind hscaled

/-- Exact image identity: `rightShiftOp` maps $P^{(1)}(v_0)$ onto $Q(v_0)$. -/
theorem map_rightShiftOp_subspaceP_at_shift (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    (subspaceP_at (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) v₀).map rightShiftOp.toLinearMap =
      subspaceQ_at a b ha hind v₀ := by
  have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha 0).ne'
  rw [subspaceP_at_def, subspaceQ_at_def]
  apply le_antisymm
  · rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨u, huD, hune, rfl⟩, rfl⟩
    have huA : nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 := by
      rw [nevD_shift_eq a b ha hind] at huD
      exact (mul_eq_zero.mp huD).resolve_left (pow_ne_zero 2 ha0)
    have hB' := nevB_shift_eq_neg_nevC a b ha hind huA
    change rightShiftOp _ ∈ Submodule.span ℂ _
    rw [map_add, map_smul, rightShiftOp_vecP_shift a b ha hind (u : ℂ),
      rightShiftOp_vecP_shift a b ha hind (v₀ : ℂ), hB', smul_comm, neg_smul,
      ← smul_add, ← sub_eq_add_neg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, huA, hune, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, huA, hune, rfl⟩
    have huD : nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) = 0 := by
      rw [nevD_shift_eq a b ha hind, huA, mul_zero]
    have hB' := nevB_shift_eq_neg_nevC a b ha hind huA
    let w' : ℓ² := vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) (u : ℂ) +
      nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) •
          vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
            (isIndeterminate_shift ha hind) (v₀ : ℂ)
    have hw'_mem : w' ∈ Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
        nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
          (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧
        w = vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
            (isIndeterminate_shift ha hind) (u : ℂ) +
          nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
            (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) •
            vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
              (isIndeterminate_shift ha hind) (v₀ : ℂ)} :=
      Submodule.subset_span ⟨u, huD, hune, rfl⟩
    have himg : rightShiftOp ((a 0 : ℂ)⁻¹ • w') ∈
        (Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
          nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
            (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ v₀ ∧
          w = vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
              (isIndeterminate_shift ha hind) (u : ℂ) +
            nevB (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
              (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) •
              vecP (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
                (isIndeterminate_shift ha hind) (v₀ : ℂ)}).map
          rightShiftOp.toLinearMap :=
      Submodule.mem_map_of_mem (Submodule.smul_mem _ (a 0 : ℂ)⁻¹ hw'_mem)
    have hval : rightShiftOp ((a 0 : ℂ)⁻¹ • w') =
        vecQ a b ha hind (u : ℂ) -
          nevC a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ) := by
      dsimp only [w']
      rw [map_smul, map_add, map_smul, rightShiftOp_vecP_shift a b ha hind (u : ℂ),
        rightShiftOp_vecP_shift a b ha hind (v₀ : ℂ), hB', smul_comm, ← smul_add,
        smul_smul, inv_mul_cancel₀ ha0, one_smul, neg_smul, ← sub_eq_add_neg]
    rwa [← hval]

/-! ### Infinite Real Zero Sets for `nevA` and `nevC`, and Full $Z(F)_{v_0}$ Characterization -/

/-- Infinitude of the real zero set $\{u \in \mathbb{R} \mid A(u, v_0) = 0\}$
(`besz10v2.tex:192-193`). -/
theorem infinite_real_zeros_nevA (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : {u : ℝ | nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Infinite := by
  have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha 0).ne'
  have heq : {u : ℝ | nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0} =
      {u : ℝ | nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
        (isIndeterminate_shift ha hind) (u : ℂ) (v₀ : ℂ) = 0} := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, nevD_shift_eq a b ha hind, mul_eq_zero]
    simp [ha0]
  rw [heq]
  exact infinite_real_zeros_nevD (shiftSeq a) (shiftSeq b) (shiftSeq_pos ha)
    (isIndeterminate_shift ha hind) v₀

/-- Wronskian identity for $u \mapsto A(u, v_0)$ and $u \mapsto C(u, v_0)$ at $u = w$. -/
theorem deriv_nevA_mul_nevC_sub (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ w : ℂ) :
    deriv (fun u : ℂ ↦ nevA a b ha hind u v₀) w * nevC a b ha hind w v₀ -
      deriv (fun u : ℂ ↦ nevC a b ha hind u v₀) w * nevA a b ha hind w v₀ =
      entireG a b ha hind (vecQ a b ha hind w) w := by
  have heq : (fun u : ℂ ↦ nevA a b ha hind u w) = fun u : ℂ ↦
      nevA a b ha hind u v₀ * nevC a b ha hind w v₀ -
        nevC a b ha hind u v₀ * nevA a b ha hind w v₀ := by
    ext u
    rw [nevA_comp a b ha hind u v₀ w, nevA_swap a b ha hind w v₀, nevB_swap a b ha hind w v₀]
    ring
  have hd1 := hasDerivAt_nevA_fst_self a b ha hind w
  have hd2 : HasDerivAt (fun u : ℂ ↦
        nevA a b ha hind u v₀ * nevC a b ha hind w v₀ -
          nevC a b ha hind u v₀ * nevA a b ha hind w v₀)
      (deriv (fun u : ℂ ↦ nevA a b ha hind u v₀) w * nevC a b ha hind w v₀ -
        deriv (fun u : ℂ ↦ nevC a b ha hind u v₀) w * nevA a b ha hind w v₀) w :=
    ((differentiable_nevA_fst a b ha hind v₀ w).hasDerivAt.mul_const _).sub
      ((differentiable_nevC_fst a b ha hind v₀ w).hasDerivAt.mul_const _)
  rw [← heq] at hd2
  exact hd2.unique hd1

/-- Strict interlacing: between any two real zeros of $A(\cdot, v_0)$ lies a real zero of
$C(\cdot, v_0)$. -/
theorem interlacing_real_zeros_nevA_nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : nevA a b ha hind (u₁ : ℂ) (v₀ : ℂ) = 0)
    (hu₂ : nevA a b ha hind (u₂ : ℂ) (v₀ : ℂ) = 0) (hlt : u₁ < u₂) :
    ∃ w : ℝ, nevC a b ha hind (w : ℂ) (v₀ : ℂ) = 0 ∧ u₁ < w ∧ w < u₂ := by
  by_contra hno
  push Not at hno
  have hne_end : ∀ u : ℝ, nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0 →
      nevC a b ha hind (u : ℂ) (v₀ : ℂ) ≠ 0 := by
    intro u huA hC
    have hdet := nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind (u : ℂ) (v₀ : ℂ)
    rw [huA, hC, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hne_Icc : ∀ x ∈ Set.Icc u₁ u₂, nevC a b ha hind (x : ℂ) (v₀ : ℂ) ≠ 0 := by
    intro x hx hC0
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · exact hne_end u₁ hu₁ (h1 ▸ hC0)
    · rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact hne_end u₂ hu₂ (h2 ▸ hC0)
      · exact (hno x hC0 h1).not_gt h2
  let f : ℝ → ℝ := fun x ↦
    (nevA a b ha hind (x : ℂ) (v₀ : ℂ) / nevC a b ha hind (x : ℂ) (v₀ : ℂ)).re
  have hf_cont : ContinuousOn f (Set.Icc u₁ u₂) := by
    refine Complex.continuous_re.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.div
      ((differentiable_nevA_fst a b ha hind (v₀ : ℂ)).continuous.comp
        Complex.continuous_ofReal).continuousOn
      ((differentiable_nevC_fst a b ha hind (v₀ : ℂ)).continuous.comp
        Complex.continuous_ofReal).continuousOn
      hne_Icc
  have hfa : f u₁ = 0 := by simp [f, hu₁]
  have hfb : f u₂ = 0 := by simp [f, hu₂]
  have hf_deriv : ∀ x ∈ Set.Ioo u₁ u₂, HasDerivAt f
      (((deriv (fun u : ℂ ↦ nevA a b ha hind u (v₀ : ℂ)) (x : ℂ) *
            nevC a b ha hind (x : ℂ) (v₀ : ℂ) -
          nevA a b ha hind (x : ℂ) (v₀ : ℂ) *
            deriv (fun u : ℂ ↦ nevC a b ha hind u (v₀ : ℂ)) (x : ℂ)) /
        (nevC a b ha hind (x : ℂ) (v₀ : ℂ)) ^ 2).re) x := fun x hx ↦ by
    have h1 := (differentiable_nevA_fst a b ha hind (v₀ : ℂ) (x : ℂ)).hasDerivAt
    have h2 := (differentiable_nevC_fst a b ha hind (v₀ : ℂ) (x : ℂ)).hasDerivAt
    have hdiv := (h1.div h2 (hne_Icc x (Set.Ioo_subset_Icc_self hx))).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiv
  obtain ⟨w, hw, hdw⟩ := exists_hasDerivAt_eq_zero hlt hf_cont (hfa.trans hfb.symm) hf_deriv
  have hwr := deriv_nevA_mul_nevC_sub a b ha hind (v₀ : ℂ) (w : ℂ)
  have hG : entireG a b ha hind (vecQ a b ha hind (w : ℂ)) (w : ℂ) =
      ((‖vecQ a b ha hind (w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [entireG_def, conjVec_vecQ, Complex.star_def, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    simp
  have hnum : deriv (fun u : ℂ ↦ nevA a b ha hind u (v₀ : ℂ)) (w : ℂ) *
        nevC a b ha hind (w : ℂ) (v₀ : ℂ) -
      nevA a b ha hind (w : ℂ) (v₀ : ℂ) *
        deriv (fun u : ℂ ↦ nevC a b ha hind u (v₀ : ℂ)) (w : ℂ) =
      ((‖vecQ a b ha hind (w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm (nevA a b ha hind (w : ℂ) (v₀ : ℂ)), hwr, hG]
  have him : (nevC a b ha hind (w : ℂ) (v₀ : ℂ)).im = 0 := nevC_real_im a b ha hind w v₀
  have hden_real : (nevC a b ha hind (w : ℂ) (v₀ : ℂ)) ^ 2 =
      (((nevC a b ha hind (w : ℂ) (v₀ : ℂ)).re ^ 2 : ℝ) : ℂ) := by
    have hre : nevC a b ha hind (w : ℂ) (v₀ : ℂ) =
        ((nevC a b ha hind (w : ℂ) (v₀ : ℂ)).re : ℂ) := Complex.ext rfl him
    conv_lhs => rw [hre, ← Complex.ofReal_pow]
  rw [hnum, hden_real, ← Complex.ofReal_div, Complex.ofReal_re] at hdw
  have hden0 : (nevC a b ha hind (w : ℂ) (v₀ : ℂ)).re ≠ 0 := fun h0 ↦
    hne_Icc w (Set.Ioo_subset_Icc_self hw) (Complex.ext h0 him)
  have hq0 : ‖vecQ a b ha hind (w : ℂ)‖ ^ 2 = 0 :=
    (div_eq_zero_iff.mp hdw).resolve_right (pow_ne_zero 2 hden0)
  exact (pow_pos (norm_vecQ_pos a b ha hind (w : ℂ)) 2).ne' hq0

/-- Infinitude of the real zero set $\{u \in \mathbb{R} \mid C(u, v_0) = 0\}$
(`besz10v2.tex:192-193`). -/
theorem infinite_real_zeros_nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : {u : ℝ | nevC a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Infinite := by
  classical
  intro hfin
  let F : Finset ℝ := hfin.toFinset
  let Z : Set ℝ := {u : ℝ | nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0}
  let φ : Z → Fin (F.card + 1) := fun u ↦
    ⟨(F.filter (· ≤ u.1)).card,
      Nat.lt_succ_of_le (Finset.card_filter_le F (· ≤ u.1))⟩
  have hinj : Function.Injective φ := by
    intro u₁ u₂ hφ
    have hcard : (F.filter (· ≤ u₁.1)).card = (F.filter (· ≤ u₂.1)).card :=
      congrArg Fin.val hφ
    by_contra hne
    have hne' : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · obtain ⟨w, hwC, hw1, hw2⟩ := interlacing_real_zeros_nevA_nevC a b ha hind v₀ u₁.2 u₂.2 hlt
      have hwF : w ∈ F := hfin.mem_toFinset.mpr hwC
      have hss : F.filter (· ≤ u₁.1) ⊂ F.filter (· ≤ u₂.1) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w, Finset.mem_filter.mpr ⟨hwF, hw2.le⟩,
            fun h ↦ hw1.not_ge (Finset.mem_filter.mp h).2⟩
        · intro x hx
          obtain ⟨hxF, hxu⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxF, hxu.trans hlt.le⟩
      exact (Finset.card_lt_card hss).ne hcard
    · obtain ⟨w, hwC, hw1, hw2⟩ := interlacing_real_zeros_nevA_nevC a b ha hind v₀ u₂.2 u₁.2 hgt
      have hwF : w ∈ F := hfin.mem_toFinset.mpr hwC
      have hss : F.filter (· ≤ u₂.1) ⊂ F.filter (· ≤ u₁.1) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w, Finset.mem_filter.mpr ⟨hwF, hw2.le⟩,
            fun h ↦ hw1.not_ge (Finset.mem_filter.mp h).2⟩
        · intro x hx
          obtain ⟨hxF, hxu⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxF, hxu.trans hgt.le⟩
      exact (Finset.card_lt_card hss).ne hcard.symm
  have _ : Finite Z := Finite.of_injective φ hinj
  exact (infinite_real_zeros_nevA a b ha hind v₀) (Set.toFinite Z)

/-- Full $Z(F)_{v_0}$ characterization (`besz10v2.tex:192-193`) for $F = A, B, C, D$: the complex
zero set $\{u \in \mathbb{C} \mid F(u, v_0) = 0\}$ is a countably infinite subset of
$\mathbb{R}$. -/
theorem zeroSet_complex_countable_infinite_real (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    let Z_A : Set ℂ := {u : ℂ | nevA a b ha hind u (v₀ : ℂ) = 0}
    let Z_B : Set ℂ := {u : ℂ | nevB a b ha hind u (v₀ : ℂ) = 0}
    let Z_C : Set ℂ := {u : ℂ | nevC a b ha hind u (v₀ : ℂ) = 0}
    let Z_D : Set ℂ := {u : ℂ | nevD a b ha hind u (v₀ : ℂ) = 0}
    (Z_A ⊆ Set.range Complex.ofReal ∧ Z_A.Countable ∧ Z_A.Infinite) ∧
    (Z_B ⊆ Set.range Complex.ofReal ∧ Z_B.Countable ∧ Z_B.Infinite) ∧
    (Z_C ⊆ Set.range Complex.ofReal ∧ Z_C.Countable ∧ Z_C.Infinite) ∧
    (Z_D ⊆ Set.range Complex.ofReal ∧ Z_D.Countable ∧ Z_D.Infinite) := by
  have real_char : ∀ {F : ℂ → ℂ},
      (∀ u : ℂ, F u = 0 → u.im = 0) →
      {x : ℝ | F (x : ℂ) = 0}.Countable → {x : ℝ | F (x : ℂ) = 0}.Infinite →
      {u : ℂ | F u = 0} ⊆ Set.range Complex.ofReal ∧
        {u : ℂ | F u = 0}.Countable ∧ {u : ℂ | F u = 0}.Infinite := by
    intro F him hcnt hinf
    have himg : {u : ℂ | F u = 0} = Complex.ofReal '' {x : ℝ | F (x : ℂ) = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hu
        have hre : (u.re : ℂ) = u := Complex.ext rfl (him u hu).symm
        exact ⟨u.re, hre.symm ▸ hu, hre⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      exact ⟨u.re, Complex.ext rfl (him u hu).symm⟩
    · rw [himg]; exact hcnt.image Complex.ofReal
    · rw [himg]; exact hinf.image Complex.ofReal_injective.injOn
  exact
    ⟨real_char (fun u hu ↦ nevA_eq_zero_im_eq_zero hu)
        (countable_real_zeros_nevA a b ha hind v₀) (infinite_real_zeros_nevA a b ha hind v₀),
      real_char (fun u hu ↦ nevB_eq_zero_im_eq_zero hu)
        (countable_real_zeros_nevB a b ha hind v₀) (infinite_real_zeros_nevB a b ha hind v₀),
      real_char (fun u hu ↦ nevC_eq_zero_im_eq_zero hu)
        (countable_real_zeros_nevC a b ha hind v₀) (infinite_real_zeros_nevC a b ha hind v₀),
      real_char (fun u hu ↦ nevD_eq_zero_im_eq_zero hu)
        (countable_real_zeros_nevD a b ha hind v₀) (infinite_real_zeros_nevD a b ha hind v₀)⟩

end Papers.arxiv_2510_04690

end
