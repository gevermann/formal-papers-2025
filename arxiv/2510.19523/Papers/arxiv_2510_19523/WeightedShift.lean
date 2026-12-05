module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.Spectra
public import Papers.arxiv_2510_19523.RightHolomorphic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Backward Unilateral Weighted Shift Operators and Example 3.15

Formalizes Section 3.3 of `arXiv:2510.19523` under standard Lean axioms, including a compiling
counterexample and sharp repair for the erratum in Proposition 3.14:

1. **Backward unilateral weighted shifts** (`shiftWeightProd`, `backwardWeightedShift`,
   `standardBackwardShift`, `norm_backwardWeightedShift_pow`,
   `sSpectralRadius_backwardWeightedShift`).
2. **Lemma 3.12 (`backwardWeightedShift_unitarilyEquiv_norm`)**: unitary equivalence with the
   positive-weight shift $n \mapsto \|w_n\|$.
3. **Lemma 3.13 (`backwardWeightedShift_sEigenvector_coord`)**: closed-form coordinate formula for
   $S$-eigenvectors of positive-weight shifts at non-real $s$.
4. **Proposition 3.14**: exact $S$-point spectral radius
   (`sPointSpectralRadius_backwardWeightedShift`), erratum counterexample
   (`exists_backwardWeightedShift_not_isQuatCowenDouglas_of_sPointSpectralRadius`), and repaired
   Cowen--Douglas theorem via `lowerShiftRadius` (`lowerShiftRadius_le_sPointSpectralRadius`,
   `backwardWeightedShift_isQuatCowenDouglas_lowerRadius`,
   `standardBackwardShift_isQuatCowenDouglas`).
5. **Example 3.15**: `shiftedStandardBackwardShift` ($T + \frac{i}{2} I$) lies in both
   $B_1^s(\Omega_1)$ and $B_2^s(\Omega_2)$.

## Formalization Notes
1. **Proposition 3.14 Part 2 (lines 1000--1005, 1029--1037)**: $r_{sp}(T) > 0$ does not guarantee
   surjectivity of $Q_s(T)$ for $|s| < r_{sp}(T)$; weights $w_n = 1/2$ on $4^k \le n < 4^k + k$
   ($k \ge 1$) and $1$ elsewhere give $r_{sp}(T) = 1$ with $Q_{i/2}(T)$ non-surjective. Replacing
   $r_{sp}(T)$ with `lowerShiftRadius w` $= \sup_{N \ge 1} \inf_k (\prod_{j<N} w_{k+j})^{1/N}$
   repairs the theorem.
2. **Example 3.15 proof (line 1079)**: $\boldsymbol{v}_3$ omits the left factor $\mathbf{j}$; the
   actual right $\omega$-eigenvector is $n \mapsto \mathbf{j} (\omega + i/2)^n$.
-/

public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal

namespace Papers.arxiv_2510_19523

/-! ### 0. Shared Helpers -/

section Helpers

private theorem mkQuatL2CLM_cont (L : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2) (C : ℝ)
    (hC : ∀ x : QuatL2, ‖L x‖ ≤ C * ‖x‖) : Continuous L :=
  (LinearMap.mkContinuous
    ({ toFun := L, map_add' := L.map_add, map_smul' := fun (r : ℝ) x ↦ by
        have hr : ∀ y : QuatL2, r • y = op (r : ℍ) • y := fun y ↦ by
          rw [show (r : ℍ) = r • (1 : ℍ) from Algebra.algebraMap_eq_smul_one r,
            op_smul, smul_assoc, op_one, one_smul]
        change L (r • x) = r • L x; rw [hr x, L.map_smul, ← hr] } : QuatL2 →ₗ[ℝ] QuatL2)
    C hC).continuous

private theorem lp2_summable_sq {E : Type*} [NormedAddCommGroup E] (x : lp (fun _ : ℕ ↦ E) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by simpa using (lp.memℓp x).summable (by norm_num)

private theorem lp2_norm_sq_eq_tsum {E : Type*} [NormedAddCommGroup E] (x : lp (fun _ : ℕ ↦ E) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

private theorem coeComplex_pow_quat (z : ℂ) (n : ℕ) : ((z ^ n : ℂ) : ℍ) = (z : ℍ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Quaternion.coeComplex_mul, ih]

private theorem norm_coeComplex_quat' (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ :=
  Quaternion.sliceEmbed_imI z ▸ Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere z

private theorem coe_stdUpperHalfRep_mem_sAxialSphere' (s : ℍ) :
    (Quaternion.stdUpperHalfRep s : ℍ) ∈ Quaternion.sAxialSphere s := by
  rw [Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq]
  refine ⟨Quaternion.re_stdUpperHalfRep s, ?_⟩
  rw [show (Quaternion.stdUpperHalfRep s : ℍ).im =
      (Quaternion.stdUpperHalfRep s).im • (⟨0, 1, 0, 0⟩ : ℍ) by ext <;> simp,
    norm_smul, Real.norm_of_nonneg (Quaternion.im_stdUpperHalfRep s ▸ Real.sqrt_nonneg _),
    Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere,
    mul_one, im_stdUpperHalfRep_eq_norm_im]

/-- Embedding a bounded positive real weight sequence into `ℍ` preserves norm-boundedness. -/
theorem bddAbove_range_norm_coe_real {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) : BddAbove (Set.range fun n ↦ ‖(w n : ℍ)‖) := by
  obtain ⟨M, hM⟩ := hw
  exact ⟨M, fun _ ⟨n, h⟩ ↦ h ▸ by
    dsimp only; rw [Quaternion.norm_coe, Real.norm_of_nonneg (hw_pos n).le]; exact hM ⟨n, rfl⟩⟩

private theorem prod_le_pow_max {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n) {M : ℝ}
    (hM : M ∈ upperBounds (Set.range w)) (k n : ℕ) :
    ∏ j ∈ Finset.range n, w (k + j) ≤ (max M 1) ^ n := by
  simpa using Finset.prod_le_prod₀ (s := Finset.range n) (f := fun j ↦ w (k + j))
    (g := fun _ ↦ max M 1) (fun j _ ↦ (hw_pos (k + j)).le)
    (fun j _ ↦ (hM ⟨k + j, rfl⟩).trans (le_max_left _ _))

private theorem pow_le_of_le_rpow_inv {a P : ℝ} {n : ℕ} (ha : 0 ≤ a) (hP : 0 ≤ P) (hn : 0 < n)
    (h : a ≤ P ^ ((n : ℝ)⁻¹)) : a ^ n ≤ P := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 := Real.rpow_le_rpow ha h hn'.le
  rwa [← Real.rpow_mul hP, inv_mul_cancel₀ hn'.ne', Real.rpow_one, Real.rpow_natCast] at h1

private theorem mem_ker_sQuadraticPencil_of_mem_rightEigenspace (T : QuatL2 →L[ℍᵐᵒᵖ] QuatL2)
    {s : ℍ} {v : QuatL2} (hv : v ∈ rightEigenspace T s) :
    v ∈ (LinearMap.ker ((Quaternion.sQuadraticPencil s T : QuatL2 →L[ℍᵐᵒᵖ] QuatL2) :
      QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2) : Set QuatL2) := by
  rw [SetLike.mem_coe, LinearMap.mem_ker]; change Quaternion.sQuadraticPencil s T v = 0
  rw [sQuadraticPencil_apply_eq_rightShift_comp_star, mem_rightEigenspace_iff.mp hv,
    sub_self, map_zero, smul_zero, sub_self]

private theorem isCoboundedUnder_rpow_prod {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) := by
  obtain ⟨M, hM⟩ := hw
  exact Filter.isCoboundedUnder_ge_of_le atTop (x := max M 1) fun n ↦ by
    cases n with
    | zero => simp [le_max_right M 1]
    | succ m =>
      have hn : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      exact (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)
        (by simpa using prod_le_pow_max hw_pos hM 0 (m + 1)) (by positivity)).trans_eq <| by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM1.le, mul_inv_cancel₀ hn.ne', Real.rpow_one]

private theorem norm_lp2_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    (x : lp (fun _ : ℕ ↦ E) 2) : Filter.Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) :=
  ((Real.continuous_sqrt.tendsto 0).comp
    (Nat.cofinite_eq_atTop ▸ (lp2_summable_sq x).tendsto_cofinite_zero)).congr
    (fun n ↦ Real.sqrt_sq (norm_nonneg (x n))) |> fun h ↦ by simpa [Real.sqrt_zero] using h

private theorem lp2_norm_le_of_mul_shift {E : Type*} [NormedAddCommGroup E]
    {y x : lp (fun _ : ℕ ↦ E) 2} {C : ℝ} (hC0 : 0 ≤ C) (m : ℕ)
    (hpt : ∀ n, ‖y n‖ ≤ C * ‖x (n + m)‖) : ‖y‖ ≤ C * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg y) (mul_nonneg hC0 (norm_nonneg x))).mp ?_
  rw [lp2_norm_sq_eq_tsum y, mul_pow, lp2_norm_sq_eq_tsum x, ← tsum_mul_left]
  have hsx := (lp2_summable_sq x).mul_left (C ^ 2)
  refine ((lp2_summable_sq y).tsum_le_tsum (fun n ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpt n) 2)
    ((summable_nat_add_iff m).mpr hsx)).trans ?_
  rw [← hsx.sum_add_tsum_nat_add m]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)

private noncomputable def shiftMulQuatL2 (d : ℕ → ℍ) (m : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ n, ‖d n‖ ≤ C) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 := by
  have hmem : ∀ x : QuatL2, Memℓp (fun n ↦ d n * x (n + m)) 2 := fun x ↦
    memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      simpa [norm_mul, mul_pow] using mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (sq_nonneg ‖x (n + m)‖))
      (((summable_nat_add_iff m).mpr (lp2_summable_sq x)).mul_left (C ^ 2)))
  let L : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2 :=
    { toFun := fun x ↦ ⟨fun n ↦ d n * x (n + m), hmem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ mul_add (d n) (x (n + m)) (y (n + m)))
      map_smul' := fun r x ↦ lp.ext (funext fun n ↦ (mul_assoc (d n) (x (n + m)) (unop r)).symm) }
  exact ⟨L, mkQuatL2CLM_cont L C fun x ↦ lp2_norm_le_of_mul_shift hC0 m fun n ↦ by
    change ‖d n * x (n + m)‖ ≤ C * ‖x (n + m)‖
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)⟩

private theorem powerSeries_coeff_eq_zero_of_eqOn_open {a : ℕ → ℍ} {z₀ : ℂ} {r C : ℝ}
    (hr : 0 < r) (ha : ∀ n, ‖a n‖ * r ^ n ≤ C) {U : Set ℂ} (hU_sub : U ⊆ Metric.ball z₀ r)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hf0 : Set.EqOn (fun z ↦ ∑' n : ℕ, a n <• (((z - z₀) ^ n : ℂ) : ℍ)) (fun _ ↦ 0) U)
    (n : ℕ) : a n = 0 := by
  set f : ℂ → ℍ := fun z ↦ ∑' k : ℕ, a k <• (((z - z₀) ^ k : ℂ) : ℍ)
  obtain ⟨_, hf_hol, hf_deriv⟩ := isRightHolomorphicOn_tsum_powerSeries_of_bound hr ha
  have hball := hf_hol.eqOn_of_eqOn_nonempty_open Metric.isOpen_ball
    (convex_ball z₀ r).isPreconnected (isRightHolomorphicOn_const 0 _) hU_sub hU_open hU_ne hf0
  have hev : (fun w ↦ ComplexRep.ofQuat (f w)) =ᶠ[𝓝 z₀] (fun _ ↦ (0 : ComplexRep ℍ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball z₀ r, Metric.ball_mem_nhds z₀ hr,
      fun w hw ↦ by change ComplexRep.ofQuat (f w) = 0; rw [show f w = 0 from hball hw]; rfl⟩
  have hder0 : iteratedRightHolomDeriv n f z₀ = 0 := by
    rw [iteratedRightHolomDeriv_def, hev.iteratedDeriv_eq n]
    cases n with
    | zero => simp
    | succ m => rw [iteratedDeriv_succ']; simp
  rw [hf_deriv n] at hder0
  exact (smul_eq_zero.mp hder0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

private theorem rank_subspace_eq_two_of_leftJ {K : Submodule ℂ (ComplexRep QuatL2)}
    {v₁ v₂ : QuatL2} (hv₁ : ComplexRep.ofQuat v₁ ∈ K) (hv₂ : ComplexRep.ofQuat v₂ ∈ K)
    (hv₁0 : v₁ 0 = 1) (hv₂0 : v₂ 0 = (⟨0, 0, 1, 0⟩ : ℍ))
    (hspan : ∀ u : K, ∀ n : ℕ,
      v₁ n * (quatLeftJst (u.1.toQuat 0) : ℍ) + v₂ n * (quatLeftJSnd (u.1.toQuat 0) : ℍ) =
        u.1.toQuat n) : Module.rank ℂ K = (2 : Cardinal) := by
  let e : (Fin 2 → ℂ) ≃ₗ[ℂ] K :=
    { toFun := fun c ↦ ⟨c 0 • ComplexRep.ofQuat v₁ + c 1 • ComplexRep.ofQuat v₂,
        K.add_mem (K.smul_mem _ hv₁) (K.smul_mem _ hv₂)⟩
      map_add' := fun c d ↦ Subtype.ext (by
        change (c 0 + d 0) • _ + (c 1 + d 1) • _ = (c 0 • _ + c 1 • _) + (d 0 • _ + d 1 • _)
        simp only [add_smul]; abel)
      map_smul' := fun a c ↦ Subtype.ext (by
        change (a * c 0) • _ + (a * c 1) • _ = a • (c 0 • _ + c 1 • _)
        rw [smul_add, smul_smul, smul_smul])
      invFun := fun u ↦ ![quatLeftJst (u.1.toQuat 0), quatLeftJSnd (u.1.toQuat 0)]
      left_inv := fun c ↦ by
        have h0 : (c 0 • ComplexRep.ofQuat v₁ + c 1 • ComplexRep.ofQuat v₂).toQuat 0 =
            (c 0 : ℍ) + (⟨0, 0, 1, 0⟩ : ℍ) * (c 1 : ℍ) := by
          change v₁ 0 * (c 0 : ℍ) + v₂ 0 * (c 1 : ℍ) = _; rw [hv₁0, hv₂0, one_mul]
        ext i; fin_cases i
        · change quatLeftJst _ = c 0; rw [h0, quatLeftJst_def]; apply Complex.ext <;> simp
        · change quatLeftJSnd _ = c 1; rw [h0, quatLeftJSnd_def]; apply Complex.ext <;> simp
      right_inv := fun u ↦ Subtype.ext (ComplexRep.ext (lp.ext (funext (hspan u)))) }
  rw [← e.rank_eq, rank_fun']; simp
end Helpers

/-! ### 1. Backward Unilateral Weighted Shift, Powers, and $S$-Spectral Radius -/

section ShiftDefinitions

/-- Noncommutative consecutive weight product `w i * w (i + 1) * ... * w (i + m - 1)`. -/
@[expose] def shiftWeightProd (w : ℕ → ℍ) : ℕ → ℕ → ℍ
  | _, 0 => 1
  | i, m + 1 => w i * shiftWeightProd w (i + 1) m
/-- Zero-length `shiftWeightProd` equals `1`. -/
@[simp, grind =] theorem shiftWeightProd_zero (w : ℕ → ℍ) (i : ℕ) : shiftWeightProd w i 0 = 1 := rfl
/-- Successor recursion for `shiftWeightProd`. -/
@[simp, grind =] theorem shiftWeightProd_succ (w : ℕ → ℍ) (i m : ℕ) :
    shiftWeightProd w i (m + 1) = w i * shiftWeightProd w (i + 1) m := rfl
/-- Length-one `shiftWeightProd` equals `w i`. -/
@[grind =] theorem shiftWeightProd_one (w : ℕ → ℍ) (i : ℕ) :
    shiftWeightProd w i 1 = w i := by simp
/-- Right-splitting recursion for `shiftWeightProd`. -/
theorem shiftWeightProd_succ_right (w : ℕ → ℍ) (i m : ℕ) :
    shiftWeightProd w i (m + 1) = shiftWeightProd w i m * w (i + m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [shiftWeightProd_succ, ih (i + 1), shiftWeightProd_succ, mul_assoc,
      show i + 1 + m = i + (m + 1) by omega]
/-- Norm of `shiftWeightProd w i m` equals `∏ j ∈ Finset.range m, ‖w (i + j)‖`. -/
theorem norm_shiftWeightProd (w : ℕ → ℍ) (i m : ℕ) :
    ‖shiftWeightProd w i m‖ = ∏ j ∈ Finset.range m, ‖w (i + j)‖ := by
  induction m generalizing i with
  | zero => simp
  | succ m ih => rw [shiftWeightProd_succ_right, norm_mul, ih, Finset.prod_range_succ]
/-- For real-valued weights embedded in `ℍ`, `shiftWeightProd` is the real finite product. -/
theorem shiftWeightProd_coe_real (w : ℕ → ℝ) (i m : ℕ) :
    shiftWeightProd (fun n ↦ (w n : ℍ)) i m = ((∏ j ∈ Finset.range m, w (i + j) : ℝ) : ℍ) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih => rw [shiftWeightProd_succ_right, ih, Finset.prod_range_succ, Quaternion.coe_mul]
/-- Boundedness of the weight sequence implies boundedness of all length-`m` products. -/
theorem bddAbove_range_norm_shiftWeightProd {w : ℕ → ℍ}
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (m : ℕ) :
    BddAbove (Set.range fun i : ℕ ↦ ‖shiftWeightProd w i m‖) := by
  obtain ⟨M, hM⟩ := hw; refine ⟨M ^ m, fun _ ⟨i, hi⟩ ↦ hi ▸ ?_⟩
  dsimp only; rw [norm_shiftWeightProd]
  simpa using Finset.prod_le_prod₀ (s := Finset.range m) (f := fun j ↦ ‖w (i + j)‖)
    (g := fun _ ↦ M) (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hM ⟨i + j, rfl⟩)
/-- Backward unilateral weighted shift operator on `QuatL2` with bounded weight sequence
`w : ℕ → ℍ`, acting coordinatewise by `(T x) n = w n * x (n + 1)`. -/
noncomputable def backwardWeightedShift (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 := by
  have hM : ∃ C ≥ 0, ∀ n, ‖w n‖ ≤ C := by
    obtain ⟨M, hM⟩ := hw
    exact ⟨max M 0, le_max_right _ _, fun n ↦ (hM ⟨n, rfl⟩).trans (le_max_left _ _)⟩
  exact shiftMulQuatL2 w 1 (Classical.choose hM) (Classical.choose_spec hM).1
    (Classical.choose_spec hM).2
/-- Coordinatewise evaluation of `backwardWeightedShift`. -/
@[simp, grind =] theorem backwardWeightedShift_apply_coord (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (x : QuatL2) (n : ℕ) :
    backwardWeightedShift w hw x n = w n * x (n + 1) := by rfl
/-- Action of `backwardWeightedShift` on the zeroth canonical basis vector `e_0`. -/
@[simp, grind =] theorem backwardWeightedShift_basis_zero (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    backwardWeightedShift w hw (quatL2Basis 0) = 0 :=
  lp.ext (funext fun n ↦ by simp [backwardWeightedShift_apply_coord, quatL2Basis_apply])
/-- Action of `backwardWeightedShift` on `quatL2Basis (n + 1)`. -/
@[simp, grind =] theorem backwardWeightedShift_basis_succ (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (n : ℕ) :
    backwardWeightedShift w hw (quatL2Basis (n + 1)) = quatL2Basis n <• w n :=
  lp.ext (funext fun k ↦ by
    change w k * quatL2Basis (n + 1) (k + 1) = quatL2Basis n k * w n
    rw [quatL2Basis_apply, quatL2Basis_apply]; by_cases h : k = n <;> simp [h])
/-- Standard backward unilateral shift operator `S^*` (all weights equal to `1`). -/
noncomputable def standardBackwardShift : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 :=
  backwardWeightedShift (fun _ ↦ (1 : ℍ)) ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩
/-- Definitional unfolding of `standardBackwardShift`. -/
theorem standardBackwardShift_def :
    standardBackwardShift =
      backwardWeightedShift (fun _ ↦ (1 : ℍ)) ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩ := by rfl
/-- Coordinatewise evaluation of `standardBackwardShift`. -/
@[simp, grind =] theorem standardBackwardShift_apply_coord (x : QuatL2) (n : ℕ) :
    standardBackwardShift x n = x (n + 1) := by
  simpa [standardBackwardShift_def] using
    backwardWeightedShift_apply_coord (fun _ ↦ (1 : ℍ)) ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩ x n
/-- Coordinatewise power formula for `backwardWeightedShift`. -/
@[simp, grind =] theorem backwardWeightedShift_pow_apply_coord (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (m : ℕ) (x : QuatL2) (n : ℕ) :
    ((backwardWeightedShift w hw) ^ m) x n = shiftWeightProd w n m * x (n + m) := by
  induction m generalizing x n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change backwardWeightedShift w hw (((backwardWeightedShift w hw) ^ m) x) n = _
    rw [backwardWeightedShift_apply_coord, ih, shiftWeightProd_succ, mul_assoc,
      show n + 1 + m = n + (m + 1) by omega]

open scoped TauCeti.RingOpNorm in
/-- Operator norm of `((backwardWeightedShift w hw) ^ m)` equals
`⨆ i : ℕ, ‖shiftWeightProd w i m‖`. -/
theorem norm_backwardWeightedShift_pow (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (m : ℕ) :
    ‖(backwardWeightedShift w hw) ^ m‖ = ⨆ i : ℕ, ‖shiftWeightProd w i m‖ := by
  set S : ℝ := ⨆ i : ℕ, ‖shiftWeightProd w i m‖
  have hS_ge : ∀ i : ℕ, ‖shiftWeightProd w i m‖ ≤ S := le_ciSup
    (bddAbove_range_norm_shiftWeightProd hw m)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS_ge 0)
  refine le_antisymm (ContinuousLinearMap.ringOpNorm_le_bound _ hS0 fun x ↦
    lp2_norm_le_of_mul_shift hS0 m fun n ↦ by
      rw [backwardWeightedShift_pow_apply_coord, norm_mul]
      exact mul_le_mul_of_nonneg_right (hS_ge n) (norm_nonneg _)) (ciSup_le fun i ↦ ?_)
  have hact : ((backwardWeightedShift w hw) ^ m) (quatL2Basis (i + m)) =
      quatL2Basis i <• shiftWeightProd w i m := lp.ext (funext fun k ↦ by
    rw [backwardWeightedShift_pow_apply_coord]
    change shiftWeightProd w k m * quatL2Basis (i + m) (k + m) =
      quatL2Basis i k * shiftWeightProd w i m
    rw [quatL2Basis_apply, quatL2Basis_apply]; by_cases hk : k = i <;> simp [hk])
  have hle := ContinuousLinearMap.le_ringOpNorm ((backwardWeightedShift w hw) ^ m)
    (quatL2Basis (i + m))
  rwa [hact, norm_smul, norm_op, norm_quatL2Basis, norm_quatL2Basis, mul_one, mul_one] at hle

/-- $S$-spectral radius limit formula for `backwardWeightedShift` via Theorem 2.7:
`lim_{m → ∞} (sup_i ‖w_i ⋯ w_{i+m-1}‖)^(1/m) = r_s(T)`. -/
theorem sSpectralRadius_backwardWeightedShift (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    Filter.Tendsto (fun m : ℕ ↦ (⨆ i : ℕ, ‖shiftWeightProd w i m‖) ^ ((m : ℝ)⁻¹))
      Filter.atTop (𝓝 (sSpectralRadius (backwardWeightedShift w hw))) :=
  (tendsto_norm_pow_rpow_inv_sSpectralRadius (backwardWeightedShift w hw)).congr fun m ↦ by
    rw [norm_backwardWeightedShift_pow]
end ShiftDefinitions

/-! ### 2. Lemma 3.12: Unitary Equivalence with Positive-Weight Shift -/

section Lemma312

private noncomputable def shiftUnitaryPhase (w : ℕ → ℍ) : ℕ → ℍ
  | 0 => 1
  | n + 1 => (‖w n‖⁻¹ • star (w n)) * shiftUnitaryPhase w n

/-- Lemma 3.12: every backward unilateral weighted shift operator with nonzero
bounded quaternionic weight sequence `w` is quaternionic unitarily equivalent to the backward
weighted shift with positive real weight sequence `n ↦ ‖w n‖`. -/
theorem backwardWeightedShift_unitarilyEquiv_norm (w : ℕ → ℍ)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (hw0 : ∀ n, w n ≠ 0) :
    IsQuatUnitarilyEquiv (backwardWeightedShift w hw)
      (backwardWeightedShift (fun n ↦ (‖w n‖ : ℍ))
        (by simpa [Quaternion.norm_coe, Real.norm_of_nonneg (norm_nonneg _)] using hw)) := by
  set u := shiftUnitaryPhase w
  have hu : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    induction n with
    | zero => simp [u, shiftUnitaryPhase]
    | succ n ih =>
      change ‖(‖w n‖⁻¹ • star (w n)) * u n‖ = 1
      rw [norm_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        norm_star, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0 n)), ih, mul_one]
  let U := shiftMulQuatL2 u 0 1 zero_le_one (fun n ↦ (hu n).le)
  have hU : IsQuatUnitary U := (isQuatUnitary_iff U).mpr
    ⟨fun y ↦ ⟨shiftMulQuatL2 (fun n ↦ star (u n)) 0 1 zero_le_one
        (fun n ↦ by rw [norm_star, hu n]) y, lp.ext (funext fun n ↦ by
          change u n * (star (u n) * y n) = y n
          rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu n,
            mul_one, Quaternion.coe_one, one_mul])⟩,
      fun x y ↦ by
        rw [quatInner_quatL2, quatInner_quatL2]; refine tsum_congr fun n ↦ ?_
        change star (u n * y n) * (u n * x n) = star (y n) * x n
        rw [star_mul, mul_assoc, ← mul_assoc (star (u n)) (u n), Quaternion.star_mul_self,
          Quaternion.normSq_eq_norm_mul_self, hu n, mul_one, Quaternion.coe_one, one_mul]⟩
  refine IsQuatUnitarilyEquiv.symm
    ⟨U, hU, ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun n ↦ ?_)⟩
  change u n * ((‖w n‖ : ℍ) * x (n + 1)) = w n * (u (n + 1) * x (n + 1))
  rw [← mul_assoc, ← mul_assoc, show w n * u (n + 1) = u n * (‖w n‖ : ℍ) by
    rw [show u (n + 1) = (‖w n‖⁻¹ • star (w n)) * u n from rfl, ← mul_assoc, mul_smul_comm,
      Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (hw0 n)),
      ← Quaternion.coe_commutes ‖w n‖]]

end Lemma312

/-! ### 3. Lemma 3.13: $S$-Eigenvector Coordinate Formula -/

section Lemma313

private theorem quat_pow_recurrences (s : ℍ) (n : ℕ) :
    (s ^ (n + 2) - star s ^ (n + 2) =
      (2 * s.re : ℝ) • (s ^ (n + 1) - star s ^ (n + 1)) - (‖s‖ ^ 2 : ℝ) • (s ^ n - star s ^ n)) ∧
    (s ^ (n + 2) * star s - s * star s ^ (n + 2) =
      (2 * s.re : ℝ) • (s ^ (n + 1) * star s - s * star s ^ (n + 1)) -
        (‖s‖ ^ 2 : ℝ) • (s ^ n * star s - s * star s ^ n)) := by
  have hcomm : s * star s = star s * s := by rw [Quaternion.self_mul_star, Quaternion.star_mul_self]
  have hadd : s + star s = ((2 * s.re : ℝ) : ℍ) := by ext <;> simp [two_mul]
  have hmul : s * star s = ((‖s‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have hmain : ∀ k, s ^ (k + 2) - star s ^ (k + 2) =
      (2 * s.re : ℝ) • (s ^ (k + 1) - star s ^ (k + 1)) -
        (‖s‖ ^ 2 : ℝ) • (s ^ k - star s ^ k) := fun k ↦ by
    rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, ← hadd, ← hmul]
    have h1 : s * star s * s ^ k = star s * s ^ (k + 1) := by rw [hcomm, mul_assoc, ← pow_succ']
    have h2 : s * star s * star s ^ k = s * star s ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
    symm; calc
      (s + star s) * (s ^ (k + 1) - star s ^ (k + 1)) - s * star s * (s ^ k - star s ^ k)
          = s * s ^ (k + 1) - s * star s ^ (k + 1) + star s * s ^ (k + 1) -
              star s * star s ^ (k + 1) - (s * star s * s ^ k - s * star s * star s ^ k) := by
                simp only [add_mul, mul_sub]; abel
        _ = s ^ (k + 2) - star s ^ (k + 2) := by rw [h1, h2, ← pow_succ', ← pow_succ']; abel
  refine ⟨hmain n, ?_⟩
  have hpow : ∀ k, s ^ k * star s = star s * s ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hcomm, ← mul_assoc, ih, mul_assoc]
  have hfac : ∀ k, s ^ (k + 1) * star s - s * star s ^ (k + 1) =
      (‖s‖ ^ 2 : ℝ) • (s ^ k - star s ^ k) := fun k ↦ by
    rw [← Quaternion.coe_mul_eq_smul, ← hmul, mul_sub, mul_assoc s (star s) (star s ^ k),
      ← pow_succ' (star s) k, hcomm, mul_assoc (star s) s (s ^ k), ← pow_succ' s k, ← hpow]
  cases n with
  | zero =>
    rw [hfac 1, hfac 0]; simp only [pow_zero, sub_self, smul_zero, pow_one, mul_one, one_mul,
      zero_sub]; rw [← neg_sub s (star s), smul_neg, neg_neg]
  | succ k =>
    rw [hfac (k + 2), hfac (k + 1), hfac k, hmain k, smul_sub,
      smul_comm (‖s‖ ^ 2) (2 * s.re), smul_comm (‖s‖ ^ 2) (‖s‖ ^ 2)]

/-- Coordinate recurrence for `Quaternion.sQuadraticPencil s T x = 0` on a positive-weight
backward shift `T`. -/
theorem backwardWeightedShift_sQuadraticPencil_coord (w : ℕ → ℝ)
    (hw : BddAbove (Set.range fun n ↦ ‖(w n : ℍ)‖)) (s : ℍ) (x : QuatL2) (k : ℕ) :
    Quaternion.sQuadraticPencil s (backwardWeightedShift (fun n ↦ (w n : ℍ)) hw) x k =
      ((w k * w (k + 1) : ℝ) : ℍ) * x (k + 2) -
        ((2 * s.re * w k : ℝ) : ℍ) * x (k + 1) + ((‖s‖ ^ 2 : ℝ) : ℍ) * x k := by
  rw [Quaternion.sQuadraticPencil_def]
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_add, lp.coeFn_sub,
    lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, backwardWeightedShift_pow_apply_coord,
    backwardWeightedShift_apply_coord, shiftWeightProd_succ, shiftWeightProd_zero, mul_one]
  rw [← Quaternion.coe_mul, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
    ← mul_assoc, ← Quaternion.coe_mul]

/-- Lemma 3.13: for a backward unilateral weighted shift with bounded positive
real weights `w`, non-real `s`, and `x ∈ ker Q_s(T)`, every coordinate `x n` (`1 ≤ n`, matching
paper's `x_{n+1}` for `n ≥ 1`) satisfies the closed-form formula in terms of `x 0` and `x 1`. -/
theorem backwardWeightedShift_sEigenvector_coord (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range fun n ↦ ‖(w n : ℍ)‖)) {s : ℍ} (hs_im : s.im ≠ 0) {x : QuatL2}
    (hx : Quaternion.sQuadraticPencil s (backwardWeightedShift (fun n ↦ (w n : ℍ)) hw) x = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    x n = ((∏ k ∈ Finset.range n, w k)⁻¹ : ℝ) •
      (((s ^ n - star s ^ n) * (s - star s)⁻¹) * (w 0 • x 1) -
        ((s ^ n * star s - s * star s ^ n) * (s - star s)⁻¹) * x 0) := by
  have hd : s - star s ≠ 0 := fun h0 ↦ hs_im <| by
    rw [show s - star s = (2 : ℝ) • s.im by ext <;> simp [two_mul]] at h0
    exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
  have hcomm : s * star s = star s * s := by rw [Quaternion.self_mul_star, Quaternion.star_mul_self]
  suffices hmul : ∀ m : ℕ, 1 ≤ m → (∏ k ∈ Finset.range m, w k) • x m =
      ((s ^ m - star s ^ m) * (s - star s)⁻¹) * (w 0 • x 1) -
        ((s ^ m * star s - s * star s ^ m) * (s - star s)⁻¹) * x 0 by
    rw [← hmul n hn, inv_smul_smul₀ (Finset.prod_pos fun k _ ↦ hw_pos k).ne']
  have hstep : ∀ k : ℕ, (w k * w (k + 1)) • x (k + 2) =
      (2 * s.re : ℝ) • (w k • x (k + 1)) - (‖s‖ ^ 2 : ℝ) • x k := fun k ↦ by
    have hk := congrArg (fun f : QuatL2 ↦ f k) hx
    rw [backwardWeightedShift_sQuadraticPencil_coord] at hk
    simp only [lp.coeFn_zero, Pi.zero_apply] at hk
    rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_mul]
    exact eq_sub_of_add_eq (sub_eq_zero.mp (by rw [← hk]; abel))
  intro m hm; induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => omega
    | 1 => simp [mul_inv_cancel₀ hd, hcomm]
    | 2 =>
      rw [Finset.prod_range_succ, Finset.prod_range_one,
        show (s ^ 2 - star s ^ 2) * (s - star s)⁻¹ = ((2 * s.re : ℝ) : ℍ) by
          rw [show ((2 * s.re : ℝ) : ℍ) = s + star s by ext <;> simp [two_mul],
            show s ^ 2 - star s ^ 2 = (s + star s) * (s - star s) by
              rw [pow_two, pow_two, add_mul, mul_sub, mul_sub, hcomm]; abel,
            mul_assoc, mul_inv_cancel₀ hd, mul_one],
        show (s ^ 2 * star s - s * star s ^ 2) * (s - star s)⁻¹ = ((‖s‖ ^ 2 : ℝ) : ℍ) by
          rw [show ((‖s‖ ^ 2 : ℝ) : ℍ) = s * star s by
                rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq],
            show s ^ 2 * star s - s * star s ^ 2 = (s * star s) * (s - star s) by
              rw [pow_two, pow_two, mul_sub, mul_assoc, mul_assoc, ← hcomm]
              congr 1; rw [← mul_assoc, hcomm, mul_assoc],
            mul_assoc, mul_inv_cancel₀ hd, mul_one],
        Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]
      exact hstep 0
    | k + 3 =>
      set P : ℝ := ∏ j ∈ Finset.range (k + 1), w j
      have hP2 : ∏ j ∈ Finset.range (k + 2), w j = P * w (k + 1) := Finset.prod_range_succ w (k + 1)
      have ⟨hr1, hr2⟩ := quat_pow_recurrences s (k + 1)
      rw [Finset.prod_range_succ, hP2, mul_assoc, mul_smul, hstep (k + 1), smul_sub,
        smul_comm P (2 * s.re), smul_comm P (‖s‖ ^ 2), ← mul_smul P (w (k + 1)), ← hP2,
        ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega), hr1, hr2]
      simp only [sub_mul, smul_mul_assoc, smul_sub]; abel

end Lemma313

/-! ### 4. Proposition 3.14: $S$-Point Spectral Radius, Erratum Counterexample, and Repair -/

section Proposition314

private noncomputable def shiftRightEigenvector {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n) {s : ℍ}
    (hs : ‖s‖ < Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop) :
    QuatL2 :=
  ⟨fun n ↦ (∏ k ∈ Finset.range n, w k)⁻¹ • s ^ n, by
    obtain ⟨r, hsr, hr_lt⟩ := exists_between hs
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg s) hsr
    have hbd : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) _)⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hr_lt hbd)
    have hq1 : (‖s‖ / r) ^ 2 < 1 := by
      have := (div_lt_one hr_pos).mpr hsr; have := div_nonneg (norm_nonneg s) hr_pos.le; nlinarith
    apply memℓp_gen; rw [← summable_nat_add_iff (N + 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff (N + 1)).mpr (summable_geometric_of_lt_one (sq_nonneg _) hq1))
    set n := m + (N + 1)
    have hP_pos : 0 < ∏ k ∈ Finset.range n, w k := Finset.prod_pos fun k _ ↦ hw_pos k
    have hrpow : r ^ n ≤ ∏ k ∈ Finset.range n, w k :=
      pow_le_of_le_rpow_inv hr_pos.le hP_pos.le (by omega) (hN n (by omega)).le
    have hle : ((∏ k ∈ Finset.range n, w k)⁻¹) ^ 2 * (‖s‖ ^ n) ^ 2 ≤ ((‖s‖ / r) ^ 2) ^ n :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hP_pos.le) (inv_anti₀ (pow_pos hr_pos n) hrpow) 2)
        (sq_nonneg _)).trans_eq (by
          rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_pow, ← pow_mul, ← pow_mul,
            mul_comm 2 n, div_eq_inv_mul])
    simpa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le), norm_pow, mul_pow] using hle⟩

private theorem shiftRightEigenvector_mem_rightEigenspace {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) {s : ℍ}
    (hs : ‖s‖ < Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop) :
    shiftRightEigenvector hw_pos hs ∈
      rightEigenspace (backwardWeightedShift (fun n ↦ (w n : ℍ))
        (bddAbove_range_norm_coe_real hw_pos hw)) s := by
  rw [mem_rightEigenspace_iff]; refine lp.ext (funext fun n ↦ ?_)
  rw [backwardWeightedShift_apply_coord]
  change (w n : ℍ) * ((∏ k ∈ Finset.range (n + 1), w k)⁻¹ • s ^ (n + 1)) =
    ((∏ k ∈ Finset.range n, w k)⁻¹ • s ^ n) * s
  rw [Quaternion.coe_mul_eq_smul, smul_smul, Finset.prod_range_succ, mul_inv,
    mul_comm (∏ k ∈ Finset.range n, w k)⁻¹ (w n)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (hw_pos n).ne', one_mul, pow_succ, smul_mul_assoc]

private theorem rightEigenspace_coord_eq {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) {s : ℍ} {x : QuatL2}
    (hx : x ∈ rightEigenspace (backwardWeightedShift (fun n ↦ (w n : ℍ))
      (bddAbove_range_norm_coe_real hw_pos hw)) s) (n : ℕ) :
    x n = (∏ k ∈ Finset.range n, w k)⁻¹ • (x 0 * s ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := congrArg (fun f : QuatL2 ↦ f n) hx; rw [backwardWeightedShift_apply_coord] at hn
    have h1 : w n • x (n + 1) = x n * s := by simpa [Quaternion.coe_mul_eq_smul] using hn
    rw [show x (n + 1) = (w n)⁻¹ • (x n * s) by rw [← h1, inv_smul_smul₀ (hw_pos n).ne'],
      ih, smul_mul_assoc, smul_smul, Finset.prod_range_succ, mul_inv, mul_comm, pow_succ, mul_assoc]

/-- For `‖s‖ < liminf (∏_{k<n} w_k)^{1/n}`, `s` belongs to `sPointSpectrum T`. -/
theorem mem_sPointSpectrum_backwardWeightedShift_of_norm_lt {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) {s : ℍ}
    (hs : ‖s‖ < Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop) :
    s ∈ sPointSpectrum (backwardWeightedShift (fun n ↦ (w n : ℍ))
      (bddAbove_range_norm_coe_real hw_pos hw)) := by
  rw [← rightEigenvalues_eq_sPointSpectrum, mem_rightEigenvalues_iff]
  exact ⟨shiftRightEigenvector hw_pos hs, fun h0 ↦ by
    simpa [shiftRightEigenvector] using congrArg (fun f : QuatL2 ↦ f 0) h0,
    shiftRightEigenvector_mem_rightEigenspace hw_pos hw hs⟩

/-- For `liminf (∏_{k<n} w_k)^{1/n} < ‖s‖`, `s` does not belong to `sPointSpectrum T`. -/
theorem notMem_sPointSpectrum_backwardWeightedShift_of_lt_norm {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) {s : ℍ}
    (hs : Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop < ‖s‖) :
    s ∉ sPointSpectrum (backwardWeightedShift (fun n ↦ (w n : ℍ))
      (bddAbove_range_norm_coe_real hw_pos hw)) := by
  rw [← rightEigenvalues_eq_sPointSpectrum, mem_rightEigenvalues_iff]; rintro ⟨x, hx0, hx⟩
  have hcoord := rightEigenspace_coord_eq hw_pos hw hx
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx0 (lp.ext (funext fun n ↦ by simp [hcoord n, h0]))
  obtain ⟨n, hlt_n, hxn_lt, hn1⟩ := ((Filter.frequently_lt_of_liminf_lt
    (isCoboundedUnder_rpow_prod hw_pos hw) hs).and_eventually
    (((norm_lp2_tendsto_zero x).eventually (Iio_mem_nhds (norm_pos_iff.mpr hx0_ne))).and
      (Filter.eventually_ge_atTop 1))).exists
  have hn_pos : (0 : ℝ) < n := by positivity
  have hP_pos : 0 < ∏ k ∈ Finset.range n, w k := Finset.prod_pos fun k _ ↦ hw_pos k
  have hP_lt : ∏ k ∈ Finset.range n, w k < ‖s‖ ^ n := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hP_pos.le _) hlt_n hn_pos
    rwa [← Real.rpow_mul hP_pos.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
  have hge : ‖x 0‖ ≤ ‖x n‖ := by
    rw [hcoord n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le), norm_mul, norm_pow,
      ← mul_assoc, mul_comm (∏ k ∈ Finset.range n, w k)⁻¹, mul_assoc]
    simpa using mul_le_mul_of_nonneg_left
      (show 1 ≤ (∏ k ∈ Finset.range n, w k)⁻¹ * ‖s‖ ^ n by
        rw [← div_eq_inv_mul, one_le_div hP_pos]; exact hP_lt.le) (norm_nonneg (x 0))
  exact not_lt_of_ge hge hxn_lt

/-- For bounded positive weights and non-real `s` with `‖s‖ < liminf (∏_{k<n} w_k)^{1/n}`,
`ker Q_s(T)` has right quaternionic rank `2`. -/
theorem rank_ker_sQuadraticPencil_backwardWeightedShift_eq_two {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) {s : ℍ} (hs_im : s.im ≠ 0)
    (hs : ‖s‖ < Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop) :
    Module.rank ℍᵐᵒᵖ
      (LinearMap.ker ((Quaternion.sQuadraticPencil s
        (backwardWeightedShift (fun n ↦ (w n : ℍ)) (bddAbove_range_norm_coe_real hw_pos hw)) :
          QuatL2 →L[ℍᵐᵒᵖ] QuatL2) : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2)) = (2 : Cardinal) := by
  set T := backwardWeightedShift (fun n ↦ (w n : ℍ)) (bddAbove_range_norm_coe_real hw_pos hw)
  set z : ℂ := Quaternion.stdUpperHalfRep s
  rw [← ker_sQuadraticPencil_eq_of_mem_sAxialSphere T (coe_stdUpperHalfRep_mem_sAxialSphere' s),
    rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM T
      (by rw [im_stdUpperHalfRep_eq_norm_im]; exact norm_ne_zero_iff.mpr hs_im)]
  have hz_norm : ‖(z : ℍ)‖ <
      Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop := by
    rwa [norm_coeComplex_quat', Quaternion.norm_stdUpperHalfRep]
  set v : QuatL2 := shiftRightEigenvector hw_pos hz_norm
  have hv_eig := shiftRightEigenvector_mem_rightEigenspace hw_pos hw hz_norm
  set vJ : QuatL2 := ⟨fun n ↦ (⟨0, 0, 1, 0⟩ : ℍ) * v n, memℓp_gen (by
    simpa [norm_mul, Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere
      Quaternion.imJ_mem_imaginaryUnitSphere] using (lp.memℓp v).summable (by norm_num))⟩
  have hvJ_eig : vJ ∈ rightEigenspace T (z : ℍ) := by
    rw [mem_rightEigenspace_iff]; refine lp.ext (funext fun n ↦ ?_)
    have hv_eq : (w n : ℍ) * v (n + 1) = v n * (z : ℍ) := congrArg (fun f : QuatL2 ↦ f n) hv_eig
    change (w n : ℍ) * ((⟨0, 0, 1, 0⟩ : ℍ) * v (n + 1)) = ((⟨0, 0, 1, 0⟩ : ℍ) * v n) * (z : ℍ)
    rw [← mul_assoc, Quaternion.coe_commutes (w n), mul_assoc, hv_eq, mul_assoc]
  have hv0 : v 0 = 1 := by simp [v, shiftRightEigenvector]
  refine rank_subspace_eq_two_of_leftJ ((mem_ker_toComplexCLM_sub_iff T z _).mpr hv_eig)
    ((mem_ker_toComplexCLM_sub_iff T z _).mpr hvJ_eig)
    hv0 (by change (⟨0, 0, 1, 0⟩ : ℍ) * v 0 = _; rw [hv0, mul_one]) fun u n ↦ ?_
  have hcoord := rightEigenspace_coord_eq hw_pos hw
    ((mem_ker_toComplexCLM_sub_iff T z u.1).mp u.2) n
  have hcomm_c : ∀ a : ℂ, (z : ℍ) ^ n * (a : ℍ) = (a : ℍ) * (z : ℍ) ^ n := fun a ↦ by
    rw [← coeComplex_pow_quat, ← Quaternion.coeComplex_mul, mul_comm (z ^ n) a,
      Quaternion.coeComplex_mul]
  change ((∏ j ∈ Finset.range n, w j)⁻¹ • (z : ℍ) ^ n) * (quatLeftJst (u.1.toQuat 0) : ℍ) +
      ((⟨0, 0, 1, 0⟩ : ℍ) * ((∏ j ∈ Finset.range n, w j)⁻¹ • (z : ℍ) ^ n)) *
        (quatLeftJSnd (u.1.toQuat 0) : ℍ) = u.1.toQuat n
  rw [hcoord, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_add,
    mul_assoc (⟨0, 0, 1, 0⟩ : ℍ), hcomm_c, hcomm_c, ← mul_assoc (⟨0, 0, 1, 0⟩ : ℍ),
    ← add_mul, coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd]

/-- Proposition 3.14 Part 1: the $S$-point spectral radius of a backward unilateral
weighted shift with bounded positive real weights `w` equals
`Filter.liminf (fun n ↦ (∏ k ∈ Finset.range n, w k) ^ (n⁻¹)) atTop`. -/
theorem sPointSpectralRadius_backwardWeightedShift (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) :
    sPointSpectralRadius (backwardWeightedShift (fun n ↦ (w n : ℍ))
      (bddAbove_range_norm_coe_real hw_pos hw)) =
      Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop := by
  set T := backwardWeightedShift (fun n ↦ (w n : ℍ)) (bddAbove_range_norm_coe_real hw_pos hw)
  set L : ℝ := Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop
  have hL_nonneg : 0 ≤ L := Filter.le_liminf_of_le (isCoboundedUnder_rpow_prod hw_pos hw)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) _)
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [sPointSpectralRadius_def]
    refine Real.sSup_le (fun _ ⟨s, hs, hEq⟩ ↦ ?_) hL_nonneg
    rw [← hEq]; by_contra hgt
    exact notMem_sPointSpectrum_backwardWeightedShift_of_lt_norm hw_pos hw (not_le.mp hgt) hs
  · rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
    · rw [← hL0]; linarith [sPointSpectralRadius_nonneg T]
    · set r : ℝ := max (L - ε) 0; have hr0 : 0 ≤ r := le_max_right _ _
      have hr_mem : (r : ℍ) ∈ sPointSpectrum T :=
        mem_sPointSpectrum_backwardWeightedShift_of_norm_lt hw_pos hw <| by
          rw [Quaternion.norm_coe, Real.norm_of_nonneg hr0]; exact max_lt (by linarith) hL_pos
      have hr_le : r ≤ sPointSpectralRadius T := by
        simpa [Quaternion.norm_coe, Real.norm_of_nonneg hr0, sPointSpectralRadius_def] using
          le_csSup ((bddAbove_norm_image_sSpectrum T).mono
            (Set.image_mono (sPointSpectrum_subset_sSpectrum T))) ⟨(r : ℍ), hr_mem, rfl⟩
      linarith [le_max_left (L - ε) 0]

/-! #### Erratum Counterexample to Proposition 3.14 Part 2 -/

private noncomputable def prop314CounterexampleWeight (n : ℕ) : ℝ :=
  if ∃ k ∈ Finset.range (n + 1), 1 ≤ k ∧ 4 ^ k ≤ n ∧ n < 4 ^ k + k then (1 / 2 : ℝ) else 1
private theorem prop314CounterexampleWeight_pos (n : ℕ) : 0 < prop314CounterexampleWeight n := by
  unfold prop314CounterexampleWeight; split_ifs <;> norm_num
private theorem prop314CounterexampleWeight_le_one (n : ℕ) : prop314CounterexampleWeight n ≤ 1 := by
  unfold prop314CounterexampleWeight; split_ifs <;> norm_num
private theorem prop314CounterexampleWeight_on_block {k m : ℕ} (hk : 1 ≤ k) (hm : m < k) :
    prop314CounterexampleWeight (4 ^ k + m) = 1 / 2 := by
  have h4 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
  unfold prop314CounterexampleWeight; split_ifs with h
  · rfl
  · exact absurd ⟨k, Finset.mem_range.mpr (by omega), hk, Nat.le_add_right _ _, by omega⟩ h

private theorem sPointSpectralRadius_prop314Counterexample :
    sPointSpectralRadius (backwardWeightedShift (fun n ↦ (prop314CounterexampleWeight n : ℍ))
      (bddAbove_range_norm_coe_real prop314CounterexampleWeight_pos
        ⟨1, fun _ ⟨n, h⟩ ↦ h ▸ prop314CounterexampleWeight_le_one n⟩)) = 1 := by
  rw [sPointSpectralRadius_backwardWeightedShift _ prop314CounterexampleWeight_pos
    ⟨1, fun _ ⟨n, h⟩ ↦ h ▸ prop314CounterexampleWeight_le_one n⟩]
  have hprod_lb : ∀ n : ℕ, ((1 / 2 : ℝ) ^ (Nat.clog 4 (n + 1)) ^ 2) ≤
      ∏ j ∈ Finset.range n, prop314CounterexampleWeight j := fun n ↦ by
    set B := (Finset.range n).filter (fun j ↦ prop314CounterexampleWeight j = 1 / 2)
    have hprod : ∏ j ∈ Finset.range n, prop314CounterexampleWeight j = (1 / 2 : ℝ) ^ B.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
        (fun j ↦ prop314CounterexampleWeight j = 1 / 2),
        Finset.prod_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2), Finset.prod_const,
        Finset.prod_eq_one fun j hj ↦ ?_, mul_one]
      have hne := (Finset.mem_filter.mp hj).2
      unfold prop314CounterexampleWeight at hne ⊢
      split_ifs at hne ⊢ <;> [exact absurd rfl hne; rfl]
    rw [hprod]; set L := Nat.clog 4 (n + 1)
    have hsub : B ⊆ (Finset.range L).biUnion
        (fun k ↦ (Finset.range k).image (fun m ↦ 4 ^ k + m)) := fun j hj ↦ by
      obtain ⟨hjn, hval⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at hjn
      have hex : ∃ k ∈ Finset.range (j + 1), 1 ≤ k ∧ 4 ^ k ≤ j ∧ j < 4 ^ k + k := by
        unfold prop314CounterexampleWeight at hval
        split_ifs at hval with h <;> [exact h; norm_num at hval]
      obtain ⟨k, _, hk1, hk_le, hk_lt⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_,
        Finset.mem_image.mpr ⟨j - 4 ^ k, Finset.mem_range.mpr (by omega), by omega⟩⟩
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 4) (not_lt.mp hge)
      have : n + 1 ≤ 4 ^ L := Nat.le_pow_clog (by norm_num : 1 < 4) (n + 1); omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) <|
      (Finset.card_le_card hsub).trans <| (Finset.card_biUnion_le).trans <|
        (Finset.sum_le_sum fun k hk ↦ (Finset.card_image_le).trans <| by
          simpa using (Finset.mem_range.mp hk).le).trans (by simp [sq])
  have hclog : Filter.Tendsto (fun n : ℕ ↦ ((Nat.clog 4 (n + 1) : ℝ) ^ 2) / (n : ℝ))
      atTop (𝓝 0) := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h3 : Filter.Tendsto (fun y : ℝ ↦
        2 * ((Real.log 4)⁻¹ * (Real.log y / y ^ (1 / 2 : ℝ)) + 1 / y ^ (1 / 2 : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      simpa using (((h1.const_mul (Real.log 4)⁻¹).add h2).pow 2).const_mul 2
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (h3.comp (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    set k := Nat.clog 4 (n + 1)
    have hk_pos : 0 < k := Nat.clog_pos (by norm_num) (by omega)
    have hlog_n : (k : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 4 + 1 := by
      have hreal : (4 : ℝ) ^ (k - 1) < (n : ℝ) + 1 := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 4)).mp (by omega : k - 1 < k)
      have hle : ((k - 1 : ℕ) : ℝ) * Real.log 4 ≤ Real.log ((n : ℝ) + 1) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hreal.le
      have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = k - 1 + 1)
      linarith [(le_div_iff₀ hlog4).mpr hle]
    have hsq_half : (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    dsimp only [Function.comp_def]
    rw [show 2 * ((Real.log 4)⁻¹ * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) +
        1 / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 =
        (Real.log ((n : ℝ) + 1) / Real.log 4 + 1) ^ 2 * (2 / ((n : ℝ) + 1)) by
      rw [show (Real.log 4)⁻¹ * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) +
          1 / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) =
          (Real.log ((n : ℝ) + 1) / Real.log 4 + 1) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) by ring,
        div_pow, hsq_half]; ring, div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hlog_n 2)
      (by rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith) (by positivity) (by positivity)
  have h_lower : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (((Nat.clog 4 (n + 1) : ℝ) ^ 2) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_const_rpow (a := (1 / 2 : ℝ)) (by norm_num)).tendsto.comp hclog
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ by
      have h1 := Real.rpow_le_rpow (by positivity) (hprod_lb n) (by positivity : 0 ≤ (n : ℝ)⁻¹)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_pow,
        ← div_eq_mul_inv] at h1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ by
      simpa using Real.rpow_le_rpow
        (Finset.prod_nonneg fun k _ ↦ (prop314CounterexampleWeight_pos k).le)
        (Finset.prod_le_one₀ (fun k _ ↦ (prop314CounterexampleWeight_pos k).le)
          (fun k _ ↦ prop314CounterexampleWeight_le_one k)) (by positivity)⟩)).liminf_eq

/-- Erratum counterexample to Proposition 3.14 Part 2: there exists a bounded
positive real weight sequence `w` whose backward unilateral weighted shift `T` has
`sPointSpectralRadius T = 1 > 0`, yet `Q_{i/2}(T)` is not surjective, so
`T ∉ B_2^s({s ∈ ℍ \ ℝ | ‖s‖ < sPointSpectralRadius T})`. -/
theorem exists_backwardWeightedShift_not_isQuatCowenDouglas_of_sPointSpectralRadius :
    ∃ (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n) (hw : BddAbove (Set.range w)),
      let T := backwardWeightedShift (fun n ↦ (w n : ℍ))
        (bddAbove_range_norm_coe_real hw_pos hw)
      sPointSpectralRadius T = 1 ∧
      ¬ IsQuatCowenDouglas 2 {s : ℍ | s.im ≠ 0 ∧ ‖s‖ < sPointSpectralRadius T} T := by
  have hbdd : BddAbove (Set.range prop314CounterexampleWeight) :=
    ⟨1, fun _ ⟨n, h⟩ ↦ h ▸ prop314CounterexampleWeight_le_one n⟩
  refine ⟨prop314CounterexampleWeight, prop314CounterexampleWeight_pos, hbdd,
    sPointSpectralRadius_prop314Counterexample, fun hCD ↦ ?_⟩
  set T := backwardWeightedShift (fun n ↦ (prop314CounterexampleWeight n : ℍ))
    (bddAbove_range_norm_coe_real prop314CounterexampleWeight_pos hbdd)
  set z : ℂ := Complex.I / 2
  have hz_mem : (z : ℍ) ∈ {s : ℍ | s.im ≠ 0 ∧ ‖s‖ < sPointSpectralRadius T} :=
    ⟨fun h0 ↦ by simpa [z] using congrArg QuaternionAlgebra.imI h0, by
      rw [sPointSpectralRadius_prop314Counterexample, norm_coeComplex_quat']; simp [z]; norm_num⟩
  set A : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2 :=
    toComplexCLM T - z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)
  obtain ⟨C, _, hopen⟩ := A.exists_preimage_norm_le
    ((surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil T z).mpr (hCD.surjective hz_mem))
  have hadj_coord : ∀ (x : QuatL2) (n : ℕ),
      (ContinuousLinearMap.adjoint A (ComplexRep.ofQuat x)).toQuat n =
        (match n with | 0 => 0 | m + 1 => (prop314CounterexampleWeight m : ℍ) * x m) -
          x n * ((star z : ℂ) : ℍ) := fun x n ↦ by
    rw [show ContinuousLinearMap.adjoint A = toComplexCLM (quatAdjoint T) -
        star z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2) by
      dsimp only [A]; rw [map_sub, map_smulₛₗ, adjoint_toComplexCLM, starRingEnd_apply]
      congr 2; exact ContinuousLinearMap.adjoint_id]
    change quatAdjoint T x n - x n * ((star z : ℂ) : ℍ) = _
    rw [← quatInner_left_quatL2Basis, ← quatInner_apply_right]
    cases n with
    | zero => rw [backwardWeightedShift_basis_zero, quatInner_zero_right]
    | succ m =>
      rw [backwardWeightedShift_basis_succ, quatInner_op_smul_right, quatInner_left_quatL2Basis,
        Quaternion.star_coe]
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  set k : ℕ := max N 1; have hk1 : 1 ≤ k := le_max_right _ _
  have h4k_pos : 0 < 4 ^ k := pow_pos (by norm_num) k
  have hk_gt : C ^ 2 < (k : ℝ) := hN.trans_le (by exact_mod_cast le_max_left N 1)
  let vf : ℕ → ℍ := fun n ↦
    if 4 ^ k ≤ n ∧ n < 4 ^ k + k then (((Complex.I ^ (n - 4 ^ k) : ℂ) : ℍ)) else 0
  let v : QuatL2 := ⟨vf, memℓp_gen <|
    summable_of_ne_finset_zero (s := Finset.range (4 ^ k + k)) fun n hn ↦ by
      rw [Finset.mem_range] at hn; simp [vf, show ¬ (4 ^ k ≤ n ∧ n < 4 ^ k + k) by omega]⟩
  have hv_norm_sq : ‖v‖ ^ 2 = (k : ℝ) := by
    rw [lp2_norm_sq_eq_tsum v, tsum_eq_sum (s := (Finset.range k).image (fun m ↦ 4 ^ k + m))
      fun n hn ↦ by
        have hnot : ¬ (4 ^ k ≤ n ∧ n < 4 ^ k + k) := fun ⟨h1, h2⟩ ↦
          hn (Finset.mem_image.mpr ⟨n - 4 ^ k, Finset.mem_range.mpr (by omega), by omega⟩)
        change ‖vf n‖ ^ 2 = 0; simp [vf, hnot],
      Finset.sum_image (fun _ _ _ _ hab ↦ by omega)]
    rw [Finset.sum_congr rfl fun m hm ↦ show ‖v (4 ^ k + m)‖ ^ 2 = 1 by
      rw [Finset.mem_range] at hm; change ‖vf (4 ^ k + m)‖ ^ 2 = 1
      simp [vf, hm, norm_coeComplex_quat']]; simp
  set y : QuatL2 := (ContinuousLinearMap.adjoint A (ComplexRep.ofQuat v)).toQuat
  have hy_succ : ∀ m : ℕ,
      y (m + 1) = (prop314CounterexampleWeight m : ℍ) * vf m - vf (m + 1) * ((star z : ℂ) : ℍ) :=
    fun m ↦ hadj_coord v (m + 1)
  have hy_norm_sq : ‖y‖ ^ 2 ≤ 1 := by
    rw [lp2_norm_sq_eq_tsum y, tsum_eq_sum (s := {4 ^ k, 4 ^ k + k}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      suffices y n = 0 by simp [this]
      cases n with
      | zero => rw [show y 0 = 0 - vf 0 * ((star z : ℂ) : ℍ) from hadj_coord v 0]; simp [vf]
      | succ m =>
        rw [hy_succ m]
        by_cases hm_in : 4 ^ k ≤ m ∧ m < 4 ^ k + k
        · have hm1_in : 4 ^ k ≤ m + 1 ∧ m + 1 < 4 ^ k + k := ⟨by omega, by omega⟩
          have hw_m := prop314CounterexampleWeight_on_block hk1 (m := m - 4 ^ k) (by omega)
          rw [show 4 ^ k + (m - 4 ^ k) = m by omega] at hw_m
          rw [hw_m, show ((star z : ℂ) : ℍ) = ((-Complex.I / 2 : ℂ) : ℍ) by congr 1; simp [z]]
          simp only [vf, hm_in, hm1_in, and_self, ↓reduceIte,
            show m + 1 - 4 ^ k = m - 4 ^ k + 1 by omega]
          rw [show ((1 / 2 : ℝ) : ℍ) = (((1 / 2 : ℝ) : ℂ) : ℍ) from rfl,
            ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, sub_eq_zero]
          congr 1; rw [pow_succ, mul_assoc, show Complex.I * (-Complex.I / 2) = (1 / 2 : ℝ) by
            rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; push_cast; ring]; ring
        · simp [vf, hm_in, show ¬ (4 ^ k ≤ m + 1 ∧ m + 1 < 4 ^ k + k) by omega],
      Finset.sum_pair (by omega : 4 ^ k ≠ 4 ^ k + k)]
    have hval1 : ‖y (4 ^ k)‖ ^ 2 ≤ 1 / 4 := by
      have h := hy_succ (4 ^ k - 1); rw [show 4 ^ k - 1 + 1 = 4 ^ k by omega] at h
      rw [show y (4 ^ k) = -((star z : ℂ) : ℍ) by
        simpa [vf, show ¬ (4 ^ k ≤ 4 ^ k - 1 ∧ 4 ^ k - 1 < 4 ^ k + k) by omega,
          show 4 ^ k ≤ 4 ^ k ∧ 4 ^ k < 4 ^ k + k by omega] using h,
        norm_neg, norm_coeComplex_quat', norm_star]; simp [z]; norm_num
    have hval2 : ‖y (4 ^ k + k)‖ ^ 2 ≤ 1 / 4 := by
      have h := hy_succ (4 ^ k + k - 1)
      have hw_last := prop314CounterexampleWeight_on_block hk1 (m := k - 1) (by omega)
      rw [show 4 ^ k + (k - 1) = 4 ^ k + k - 1 by omega] at hw_last
      rw [show 4 ^ k + k - 1 + 1 = 4 ^ k + k by omega, hw_last] at h
      rw [show y (4 ^ k + k) = ((1 / 2 : ℝ) : ℍ) * (((Complex.I ^ (k - 1) : ℂ) : ℍ)) by
        simpa [vf, show ¬ (4 ^ k ≤ 4 ^ k + k ∧ 4 ^ k + k < 4 ^ k + k) by omega,
          show 4 ^ k ≤ 4 ^ k + k - 1 ∧ 4 ^ k + k - 1 < 4 ^ k + k by omega,
          show 4 ^ k + k - 1 - 4 ^ k = k - 1 by omega] using h,
        norm_mul, Quaternion.norm_coe, norm_coeComplex_quat']; simp; norm_num
    linarith
  set vC : ComplexRep QuatL2 := ComplexRep.ofQuat v
  obtain ⟨u, hu_eq, hu_le⟩ := hopen vC
  have hsq : ‖vC‖ ^ 2 ≤ (C * ‖vC‖) * ‖ContinuousLinearMap.adjoint A vC‖ :=
    calc ‖vC‖ ^ 2 = RCLike.re (⟪vC, vC⟫_ℂ : ℂ) := (inner_self_eq_norm_sq (𝕜 := ℂ) vC).symm
      _ = RCLike.re (⟪u, ContinuousLinearMap.adjoint A vC⟫_ℂ : ℂ) := by
            rw [← hu_eq, ContinuousLinearMap.adjoint_inner_right]
      _ ≤ ‖⟪u, ContinuousLinearMap.adjoint A vC⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖u‖ * ‖ContinuousLinearMap.adjoint A vC‖ :=
            @norm_inner_le_norm ℂ (ComplexRep QuatL2) _ _ _ u _
      _ ≤ (C * ‖vC‖) * ‖ContinuousLinearMap.adjoint A vC‖ :=
            mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hv_pos : 0 < ‖v‖ := by nlinarith [hv_norm_sq, norm_nonneg v]
  rw [ComplexRep.norm_ofQuat, ← ComplexRep.norm_toQuat] at hsq
  have h1 : ‖v‖ ≤ C * ‖y‖ := le_of_mul_le_mul_right (by linarith [sq ‖v‖]) hv_pos
  have h2 := pow_le_pow_left₀ (norm_nonneg v) h1 2
  rw [mul_pow, hv_norm_sq] at h2
  linarith [h2.trans (by nlinarith [sq_nonneg C] : C ^ 2 * ‖y‖ ^ 2 ≤ C ^ 2)]

/-! #### Repaired Proposition 3.14 Part 2 (`lowerShiftRadius`) -/

/-- Lower shift radius `sup_{N ≥ 1} inf_{k : ℕ} (∏_{j < N} w (k + j))^(1/N)` controlling
surjectivity and quaternionic Cowen--Douglas membership of a positive-weight backward shift. -/
noncomputable def lowerShiftRadius (w : ℕ → ℝ) : ℝ :=
  ⨆ (N : ℕ) (_ : 0 < N), ⨅ k : ℕ, (∏ j ∈ Finset.range N, w (k + j)) ^ ((N : ℝ)⁻¹)
/-- Definitional unfolding of `lowerShiftRadius`. -/
theorem lowerShiftRadius_def (w : ℕ → ℝ) :
    lowerShiftRadius w =
      ⨆ (N : ℕ) (_ : 0 < N), ⨅ k : ℕ, (∏ j ∈ Finset.range N, w (k + j)) ^ ((N : ℝ)⁻¹) := by rfl

private theorem bddBelow_range_block_rpow {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n) (N : ℕ) :
    BddBelow (Set.range fun k : ℕ ↦ (∏ j ∈ Finset.range N, w (k + j)) ^ ((N : ℝ)⁻¹)) :=
  ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) _⟩

/-- `lowerShiftRadius w` is always bounded above by `sPointSpectralRadius T`. -/
theorem lowerShiftRadius_le_sPointSpectralRadius (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) :
    lowerShiftRadius w ≤
      sPointSpectralRadius (backwardWeightedShift (fun n ↦ (w n : ℍ))
        (bddAbove_range_norm_coe_real hw_pos hw)) := by
  rw [sPointSpectralRadius_backwardWeightedShift w hw_pos hw, lowerShiftRadius_def]
  have hcob := isCoboundedUnder_rpow_prod hw_pos hw; obtain ⟨M, hM⟩ := hw
  have hMpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlim_nonneg : 0 ≤ Filter.liminf
      (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop :=
    Filter.le_liminf_of_le hcob (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) _)
  refine ciSup_le fun N ↦ ?_
  by_cases hN : 0 < N
  · rw [ciSup_pos hN]
    set c : ℝ := ⨅ k : ℕ, (∏ j ∈ Finset.range N, w (k + j)) ^ ((N : ℝ)⁻¹)
    have hc0 : 0 ≤ c := le_ciInf fun _ ↦
      Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) _
    rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
    · rwa [← hc_zero]
    · have htail : ∀ q : ℕ, c ^ (q * N) ≤ ∏ k ∈ Finset.range (q * N), w k := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, pow_add, Finset.prod_range_add]
          exact mul_le_mul ih (pow_le_of_le_rpow_inv hc_pos.le
            (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) hN
            (ciInf_le (bddBelow_range_block_rpow hw_pos N) (q * N)))
            (by positivity) (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)
      refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      set K : ℝ := (min c 1 / max M 1) ^ N
      have hK_pos : 0 < K := by have := lt_min hc_pos zero_lt_one; positivity
      have htendK : Filter.Tendsto (fun n : ℕ ↦ K ^ ((n : ℝ)⁻¹) * c) atTop (𝓝 c) := by
        simpa [Function.comp_def] using ((Real.continuousAt_const_rpow hK_pos.ne').tendsto.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const c
      refine Filter.le_liminf_of_le hcob ?_
      filter_upwards [htendK.eventually (Ioi_mem_nhds hr), Filter.eventually_ge_atTop 1]
        with n hnr hn
      refine hnr.le.trans ?_; set q := n / N + 1
      have hqN : q * N = n / N * N + N := by dsimp [q]; rw [Nat.add_mul, one_mul]
      have hqn : n ≤ q * N := hqN ▸ (Nat.lt_div_mul_add hN).le
      have hdiff : q * N - n ≤ N := by have := Nat.div_mul_le_self n N; omega
      have hprod_ge : K * c ^ n ≤ ∏ k ∈ Finset.range n, w k := by
        have hsplit : ∏ k ∈ Finset.range (q * N), w k =
            (∏ k ∈ Finset.range n, w k) * ∏ j ∈ Finset.range (q * N - n), w (n + j) := by
          conv_lhs => rw [show q * N = n + (q * N - n) by omega, Finset.prod_range_add]
        have hc_pow : c ^ n * (min c 1) ^ N ≤ c ^ (q * N) := by
          rw [show c ^ (q * N) = c ^ n * c ^ (q * N - n) by rw [← pow_add, Nat.add_sub_of_le hqn]]
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_of_le_one (le_min hc_pos.le zero_le_one) (min_le_right _ _) hdiff).trans
              (pow_le_pow_left₀ (le_min hc_pos.le zero_le_one) (min_le_left _ _) _)) (by positivity)
        rw [show K * c ^ n = c ^ n * (min c 1) ^ N / (max M 1) ^ N by simp only [K, div_pow]; ring]
        exact (div_le_iff₀ (pow_pos hMpos N)).mpr (hc_pow.trans ((htail q).trans (hsplit ▸
          mul_le_mul_of_nonneg_left ((prod_le_pow_max hw_pos hM n (q * N - n)).trans
            (pow_le_pow_right₀ (le_max_right M 1) hdiff))
            (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le))))
      have hn_pos : (0 : ℝ) < n := by positivity
      calc K ^ ((n : ℝ)⁻¹) * c = (K * c ^ n) ^ ((n : ℝ)⁻¹) := by
              rw [Real.mul_rpow hK_pos.le (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul hc_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
        _ ≤ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)
  · rw [ciSup_neg hN, Real.sSup_empty]; exact hlim_nonneg

private theorem surjective_toComplexCLM_sub_of_norm_lt_lowerShiftRadius {w : ℕ → ℝ}
    (hw_pos : ∀ n, 0 < w n) (hw : BddAbove (Set.range w)) {z : ℂ}
    (hz : ‖z‖ < lowerShiftRadius w) :
    Function.Surjective
      (toComplexCLM (backwardWeightedShift (fun n ↦ (w n : ℍ))
        (bddAbove_range_norm_coe_real hw_pos hw)) -
        z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) := by
  set T := backwardWeightedShift (fun n ↦ (w n : ℍ)) (bddAbove_range_norm_coe_real hw_pos hw)
  obtain ⟨ρ, hzρ, hρ_lt⟩ := exists_between hz
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg z) hzρ
  rw [lowerShiftRadius_def] at hρ_lt; obtain ⟨N, hN_gt⟩ := exists_lt_of_lt_ciSup hρ_lt
  have hN : 0 < N := by
    by_contra h0; rw [ciSup_neg h0, Real.sSup_empty] at hN_gt; linarith
  rw [ciSup_pos hN] at hN_gt
  have hblock : ∀ k : ℕ, ρ ^ N ≤ ∏ j ∈ Finset.range N, w (k + j) := fun k ↦
    pow_le_of_le_rpow_inv hρ_pos.le (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le) hN
      (hN_gt.le.trans (ciInf_le (bddBelow_range_block_rpow hw_pos N) k))
  let rfun : QuatL2 → ℕ → ℍ := fun x n ↦
    if N ≤ n then (∏ j ∈ Finset.range N, w (n - N + j))⁻¹ • x (n - N) else 0
  have hpt : ∀ (x : QuatL2) (k : ℕ), ‖rfun x (k + N)‖ ^ 2 ≤ ((ρ ^ N)⁻¹) ^ 2 * ‖x k‖ ^ 2 :=
    fun x k ↦ by
      have hP_pos : 0 < ∏ j ∈ Finset.range N, w (k + j) := Finset.prod_pos fun _ _ ↦ hw_pos _
      simp only [rfun, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hP_pos.le) (inv_anti₀ (pow_pos hρ_pos N) (hblock k)) 2)
        (sq_nonneg _)
  have hmem : ∀ x : QuatL2, Memℓp (rfun x) 2 := fun x ↦ by
    apply memℓp_gen; rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by simpa using hpt x k)
      ((lp2_summable_sq x).mul_left (((ρ ^ N)⁻¹) ^ 2))
  have hnorm_R : ∀ x : QuatL2, ‖(⟨rfun x, hmem x⟩ : QuatL2)‖ ≤ (ρ ^ N)⁻¹ * ‖x‖ := fun x ↦ by
    set y : QuatL2 := ⟨rfun x, hmem x⟩
    refine (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp ?_
    rw [lp2_norm_sq_eq_tsum y, mul_pow, lp2_norm_sq_eq_tsum x, ← tsum_mul_left,
      ← (lp2_summable_sq y).sum_add_tsum_nat_add N, Finset.sum_eq_zero fun n hn ↦ by
        change ‖rfun x n‖ ^ 2 = 0; simp [rfun, not_le.mpr (Finset.mem_range.mp hn)], zero_add]
    exact ((summable_nat_add_iff N).mpr (lp2_summable_sq y)).tsum_le_tsum (hpt x)
      ((lp2_summable_sq x).mul_left ((ρ ^ N)⁻¹ ^ 2))
  let RL : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2 :=
    { toFun := fun x ↦ ⟨rfun x, hmem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        change rfun (x + y) n = rfun x n + rfun y n; dsimp only [rfun]; split_ifs <;> simp)
      map_smul' := fun q x ↦ lp.ext (funext fun n ↦ by
        change rfun (q • x) n = rfun x n * unop q; dsimp only [rfun]; split_ifs <;> simp) }
  let R : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 := ⟨RL, mkQuatL2CLM_cont RL (ρ ^ N)⁻¹ hnorm_R⟩
  have hTR : T ^ N * R = 1 := by
    ext x : 1; refine lp.ext (funext fun k ↦ ?_); change ((T ^ N) (R x)) k = x k
    rw [backwardWeightedShift_pow_apply_coord, shiftWeightProd_coe_real]
    change ((∏ j ∈ Finset.range N, w (k + j) : ℝ) : ℍ) * rfun x (k + N) = x k
    simp only [rfun, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Quaternion.coe_mul_eq_smul,
      smul_smul, mul_inv_cancel₀ (Finset.prod_pos fun _ _ ↦ hw_pos _).ne', one_smul]
  set A : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2 := toComplexCLM T
  set B : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2 := (z ^ N) • toComplexCLM R
  have hB_norm : ‖B‖ < 1 :=
    calc ‖B‖ = ‖z‖ ^ N * ContinuousLinearMap.ringOpNorm R := by
          rw [norm_smul, norm_pow, norm_toComplexCLM]
      _ ≤ ‖z‖ ^ N * (ρ ^ N)⁻¹ := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.ringOpNorm_le_bound R (by positivity) hnorm_R) (by positivity)
      _ = (‖z‖ / ρ) ^ N := by rw [div_pow, div_eq_mul_inv]
      _ < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hρ_pos).mpr hzρ) hN.ne'
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one hB_norm
  have hfac : ∀ M : ℕ, A ^ M - (z ^ M) • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2) =
      (A - z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) *
        ∑ j ∈ Finset.range M, (z ^ (M - 1 - j)) • A ^ j := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : ∑ j ∈ Finset.range (M + 1), (z ^ (M + 1 - 1 - j)) • A ^ j =
          A ^ M + z • ∑ j ∈ Finset.range M, (z ^ (M - 1 - j)) • A ^ j := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, add_comm,
          Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_smul, ← pow_succ', show M - 1 - j + 1 = M - j by
          have := Finset.mem_range.mp hj; omega]
      rw [hsplit, mul_add, Algebra.mul_smul_comm, ← ih, sub_mul, smul_sub, Algebra.smul_mul_assoc,
        one_mul, pow_succ', pow_succ', smul_smul]; abel
  intro y; set x0 := (↑U⁻¹ : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2) y
  refine ⟨(∑ j ∈ Finset.range N, (z ^ (N - 1 - j)) • A ^ j) (toComplexCLM R x0), ?_⟩
  change ((A - z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) *
    (∑ j ∈ Finset.range N, (z ^ (N - 1 - j)) • A ^ j) * toComplexCLM R) x0 = y
  rw [← hfac N, sub_mul, ← toComplexCLM_pow, ← toComplexCLM_mul, hTR, toComplexCLM_one,
    Algebra.smul_mul_assoc, one_mul, ← hU]
  exact DFunLike.congr_fun U.mul_inv y

/-- Repaired Proposition 3.14 Part 2: if `0 < lowerShiftRadius w`, then the positive-weight
backward unilateral shift belongs to `B_2^s({s ∈ ℍ \ ℝ | ‖s‖ < lowerShiftRadius w})`. -/
theorem backwardWeightedShift_isQuatCowenDouglas_lowerRadius (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw : BddAbove (Set.range w)) (hr : 0 < lowerShiftRadius w) :
    IsQuatCowenDouglas 2 {s : ℍ | s.im ≠ 0 ∧ ‖s‖ < lowerShiftRadius w}
      (backwardWeightedShift (fun n ↦ (w n : ℍ)) (bddAbove_range_norm_coe_real hw_pos hw)) := by
  set T := backwardWeightedShift (fun n ↦ (w n : ℍ)) (bddAbove_range_norm_coe_real hw_pos hw)
  have hr_lim : lowerShiftRadius w ≤
      Filter.liminf (fun n : ℕ ↦ (∏ k ∈ Finset.range n, w k) ^ ((n : ℝ)⁻¹)) atTop := by
    rw [← sPointSpectralRadius_backwardWeightedShift w hw_pos hw]
    exact lowerShiftRadius_le_sPointSpectralRadius w hw_pos hw
  rw [isQuatCowenDouglas_iff]
  refine ⟨fun s hs ↦ sPointSpectrum_subset_sSpectrum T
      (mem_sPointSpectrum_backwardWeightedShift_of_norm_lt hw_pos hw (hs.2.trans_le hr_lim)),
    fun s hs ↦ by
      rw [← Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere
        (coe_stdUpperHalfRep_mem_sAxialSphere' s) T, LinearMap.range_eq_top]
      exact (surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil T _).mp
        (surjective_toComplexCLM_sub_of_norm_lt_lowerShiftRadius hw_pos hw
          (by rw [Quaternion.norm_stdUpperHalfRep]; exact hs.2)),
    ?_, fun s hs ↦ rank_ker_sQuadraticPencil_backwardWeightedShift_eq_two hw_pos hw hs.1
      (hs.2.trans_le hr_lim)⟩
  rw [quatClosedSpan_eq_top_iff]; intro x hx
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := exists_between hr
  set a : ℕ → ℍ := fun n ↦ (∏ k ∈ Finset.range n, w k)⁻¹ • star (x n)
  set v_r1 : QuatL2 := shiftRightEigenvector hw_pos (s := (r₁ : ℍ)) <| by
    rw [Quaternion.norm_coe, Real.norm_of_nonneg hr₁_pos.le]; exact hr₁_lt.trans_le hr_lim
  have ha_bound : ∀ n : ℕ, ‖a n‖ * r₁ ^ n ≤ ‖v_r1‖ * ‖x‖ := fun n ↦ by
    have hP_pos : 0 < ∏ k ∈ Finset.range n, w k := Finset.prod_pos fun _ _ ↦ hw_pos _
    have h2 : (∏ k ∈ Finset.range n, w k)⁻¹ * r₁ ^ n ≤ ‖v_r1‖ := by
      simpa [v_r1, shiftRightEigenvector, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le),
        norm_pow, Quaternion.norm_coe, Real.norm_of_nonneg hr₁_pos.le] using
        lp.norm_apply_le_norm (by norm_num) v_r1 n
    calc ‖a n‖ * r₁ ^ n = ((∏ k ∈ Finset.range n, w k)⁻¹ * r₁ ^ n) * ‖x n‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le), norm_star]; ring
      _ ≤ ‖v_r1‖ * ‖x‖ := mul_le_mul h2 (lp.norm_apply_le_norm (by norm_num) x n)
          (norm_nonneg _) (norm_nonneg _)
  have hf0 : Set.EqOn (fun z ↦ ∑' n : ℕ, a n <• (((z - 0) ^ n : ℂ) : ℍ)) (fun _ ↦ 0)
      (Metric.ball 0 r₁ ∩ {z : ℂ | 0 < z.im}) := fun z hz ↦ by
    have hz_norm : ‖(z : ℍ)‖ < lowerShiftRadius w := by
      rw [norm_coeComplex_quat']
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hz.1 : ‖z‖ < r₁).trans hr₁_lt
    have hz_im : ((z : ℍ)).im ≠ 0 := fun h0 ↦ by
      have h1 : z.im = 0 := by simpa using congrArg QuaternionAlgebra.imI h0
      have h2 : 0 < z.im := hz.2; linarith
    have horth := hx _ (Set.mem_biUnion ⟨hz_im, hz_norm⟩
      (mem_ker_sQuadraticPencil_of_mem_rightEigenspace T
        (shiftRightEigenvector_mem_rightEigenspace hw_pos hw (hz_norm.trans_le hr_lim))))
    rw [quatInner_quatL2] at horth; refine (tsum_congr fun n ↦ ?_).trans horth
    change ((∏ k ∈ Finset.range n, w k)⁻¹ • star (x n)) * (((z - 0) ^ n : ℂ) : ℍ) =
      star (x n) * ((∏ k ∈ Finset.range n, w k)⁻¹ • (z : ℍ) ^ n)
    rw [sub_zero, coeComplex_pow_quat, smul_mul_assoc, mul_smul_comm]
  refine lp.ext (funext fun n ↦ star_eq_zero.mp <| (smul_eq_zero.mp <|
    powerSeries_coeff_eq_zero_of_eqOn_open hr₁_pos ha_bound Set.inter_subset_left
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
      ⟨((r₁ / 2 : ℝ) : ℂ) * Complex.I, ⟨by
        simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ r₁ / 2), Complex.norm_I, mul_one]; linarith,
        by simp [hr₁_pos]⟩⟩ hf0 n).resolve_left
      (inv_ne_zero (Finset.prod_pos fun _ _ ↦ hw_pos _).ne'))

private theorem lowerShiftRadius_const_one : lowerShiftRadius (fun _ : ℕ ↦ (1 : ℝ)) = 1 := by
  rw [lowerShiftRadius_def]
  refine le_antisymm (ciSup_le fun N ↦ by
    by_cases hN : 0 < N <;> [simp [ciSup_pos hN]; simp [ciSup_neg hN, Real.sSup_empty]]) ?_
  have hbdd : BddAbove (Set.range fun N : ℕ ↦
      ⨆ (_ : 0 < N), ⨅ _k : ℕ, (∏ _j ∈ Finset.range N, (1 : ℝ)) ^ ((N : ℝ)⁻¹)) :=
    ⟨1, fun _ ⟨N, h⟩ ↦ h ▸ by
      by_cases hN : 0 < N <;> [simp [ciSup_pos hN]; simp [ciSup_neg hN, Real.sSup_empty]]⟩
  exact (show (1 : ℝ) ≤ ⨆ (_ : 0 < (1 : ℕ)),
      ⨅ _k : ℕ, (∏ _j ∈ Finset.range 1, (1 : ℝ)) ^ (((1 : ℕ) : ℝ)⁻¹) by simp).trans
    (le_ciSup hbdd 1)

private theorem standardBackwardShift_eq_real_one :
    standardBackwardShift = backwardWeightedShift (fun _ ↦ ((1 : ℝ) : ℍ))
      (bddAbove_range_norm_coe_real (fun _ ↦ zero_lt_one)
        ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) :=
  ContinuousLinearMap.ext fun _ ↦ lp.ext (funext fun _ ↦ by simp)

/-- Corollary of repaired Proposition 3.14: the standard backward unilateral shift `S^*`
belongs to `B_2^s({s ∈ ℍ \ ℝ | ‖s‖ < 1})`. -/
theorem standardBackwardShift_isQuatCowenDouglas :
    IsQuatCowenDouglas 2 {s : ℍ | s.im ≠ 0 ∧ ‖s‖ < 1} standardBackwardShift := by
  have h := backwardWeightedShift_isQuatCowenDouglas_lowerRadius (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    (by rw [lowerShiftRadius_const_one]; exact zero_lt_one)
  rwa [lowerShiftRadius_const_one, ← standardBackwardShift_eq_real_one] at h

end Proposition314

/-! ### 5. Example 3.15: Multiplicity Jump for $T + \frac{i}{2} I$ -/

section Example315

/-- Bounded right-linear left-multiplication operator `(L_q x) n = q * x n` on `QuatL2`. -/
noncomputable def leftMulQuatL2 (q : ℍ) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 :=
  shiftMulQuatL2 (fun _ ↦ q) 0 ‖q‖ (norm_nonneg q) (fun _ ↦ le_rfl)
/-- Coordinatewise evaluation of `leftMulQuatL2`. -/
@[simp, grind =] theorem leftMulQuatL2_apply_coord (q : ℍ) (x : QuatL2) (n : ℕ) :
    leftMulQuatL2 q x n = q * x n := by rfl

/-- Example 3.15 operator $T + \frac{i}{2} I$ on `QuatL2`, acting coordinatewise by
`(A x) n = (i / 2) * x n + x (n + 1)`. -/
noncomputable def shiftedStandardBackwardShift : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 :=
  leftMulQuatL2 (((Complex.I / 2 : ℂ) : ℍ)) + standardBackwardShift
/-- Definitional unfolding of `shiftedStandardBackwardShift`. -/
theorem shiftedStandardBackwardShift_def :
    shiftedStandardBackwardShift =
      leftMulQuatL2 (((Complex.I / 2 : ℂ) : ℍ)) + standardBackwardShift := by rfl
/-- Coordinatewise evaluation of `shiftedStandardBackwardShift`. -/
@[simp, grind =] theorem shiftedStandardBackwardShift_apply_coord (x : QuatL2) (n : ℕ) :
    shiftedStandardBackwardShift x n = (((Complex.I / 2 : ℂ) : ℍ)) * x n + x (n + 1) := by
  rw [shiftedStandardBackwardShift_def, add_apply, lp.coeFn_add, Pi.add_apply,
    leftMulQuatL2_apply_coord, standardBackwardShift_apply_coord]

/-- First upper-half-plane domain of Example 3.15:
`Ω₁ = {z ∈ ℂ | ‖z - i/2‖ < 1 ∧ 1 < ‖z + i/2‖ ∧ 0 < z.im}`. -/
@[expose] def example315Omega1 : Set ℂ :=
  {z : ℂ | ‖z - Complex.I / 2‖ < 1 ∧ 1 < ‖z + Complex.I / 2‖ ∧ 0 < z.im}
/-- Definitional unfolding of `example315Omega1`. -/
theorem example315Omega1_def :
    example315Omega1 =
      {z : ℂ | ‖z - Complex.I / 2‖ < 1 ∧ 1 < ‖z + Complex.I / 2‖ ∧ 0 < z.im} := rfl
/-- Membership characterization for `example315Omega1`. -/
@[simp, grind =] theorem mem_example315Omega1_iff {z : ℂ} :
    z ∈ example315Omega1 ↔ ‖z - Complex.I / 2‖ < 1 ∧ 1 < ‖z + Complex.I / 2‖ ∧ 0 < z.im := Iff.rfl

/-- Second upper-half-plane domain of Example 3.15:
`Ω₂ = {z ∈ ℂ | ‖z - i/2‖ < 1 ∧ ‖z + i/2‖ < 1 ∧ 0 < z.im}`. -/
@[expose] def example315Omega2 : Set ℂ :=
  {z : ℂ | ‖z - Complex.I / 2‖ < 1 ∧ ‖z + Complex.I / 2‖ < 1 ∧ 0 < z.im}
/-- Definitional unfolding of `example315Omega2`. -/
theorem example315Omega2_def :
    example315Omega2 =
      {z : ℂ | ‖z - Complex.I / 2‖ < 1 ∧ ‖z + Complex.I / 2‖ < 1 ∧ 0 < z.im} := rfl
/-- Membership characterization for `example315Omega2`. -/
@[simp, grind =] theorem mem_example315Omega2_iff {z : ℂ} :
    z ∈ example315Omega2 ↔ ‖z - Complex.I / 2‖ < 1 ∧ ‖z + Complex.I / 2‖ < 1 ∧ 0 < z.im := Iff.rfl

/-- `example315Omega1` is nonempty (contains `Complex.I`). -/
theorem example315Omega1_nonempty : example315Omega1.Nonempty := by
  refine ⟨Complex.I, ?_, ?_, by simp⟩
  · rw [show Complex.I - Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]; norm_num
  · rw [show Complex.I + Complex.I / 2 = ((3 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]; norm_num

/-- `example315Omega1` is open in `ℂ`. -/
theorem isOpen_example315Omega1 : IsOpen example315Omega1 :=
  (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))).inter
      (isOpen_lt continuous_const Complex.continuous_im))

/-- `example315Omega2` is nonempty (contains `(1 / 4) * Complex.I`). -/
theorem example315Omega2_nonempty : example315Omega2.Nonempty := by
  refine ⟨((1 / 4 : ℝ) : ℂ) * Complex.I, ?_, ?_, by simp⟩
  · rw [show ((1 / 4 : ℝ) : ℂ) * Complex.I - Complex.I / 2 =
      ((-1 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]; norm_num
  · rw [show ((1 / 4 : ℝ) : ℂ) * Complex.I + Complex.I / 2 =
      ((3 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]; norm_num

/-- `example315Omega2` is open in `ℂ`. -/
theorem isOpen_example315Omega2 : IsOpen example315Omega2 :=
  (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

private theorem shiftedStandardBackwardShift_leftJ_coords (x : QuatL2) (z : ℂ) (n : ℕ) :
    quatLeftJst (shiftedStandardBackwardShift x n - x n * (z : ℍ)) =
      quatLeftJst (x (n + 1)) - (z - Complex.I / 2) * quatLeftJst (x n) ∧
    quatLeftJSnd (shiftedStandardBackwardShift x n - x n * (z : ℍ)) =
      quatLeftJSnd (x (n + 1)) - (z + Complex.I / 2) * quatLeftJSnd (x n) := by
  rw [shiftedStandardBackwardShift_apply_coord]; constructor
  · rw [quatLeftJst_def, quatLeftJst_def, quatLeftJst_def]; apply Complex.ext <;> simp <;> ring
  · rw [quatLeftJSnd_def, quatLeftJSnd_def, quatLeftJSnd_def]; apply Complex.ext <;> simp <;> ring

private theorem complexShift_sub_surjective {μ : ℂ} (hμ : ‖μ‖ ≠ 1) (b : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ a : lp (fun _ : ℕ ↦ ℂ) 2, ∀ n : ℕ, a (n + 1) - μ * a n = b n := by
  have hS_surj : Function.Surjective (toComplexCLM standardBackwardShift -
      μ • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) := by
    rcases lt_or_gt_of_ne hμ with hlt | hgt
    · rw [standardBackwardShift_eq_real_one]
      exact surjective_toComplexCLM_sub_of_norm_lt_lowerShiftRadius (fun _ ↦ zero_lt_one)
        ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ (by rw [lowerShiftRadius_const_one]; exact hlt)
    · have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith
      set S := toComplexCLM standardBackwardShift
      have hinv : ‖μ⁻¹ • S‖ < 1 := by
        rw [norm_smul, norm_inv, norm_toComplexCLM]
        exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.ringOpNorm_le_bound _ zero_le_one
          fun x ↦ lp2_norm_le_of_mul_shift zero_le_one 1 fun _ ↦ by simp) (by positivity)).trans_lt
          (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hgt)
      obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one hinv
      intro y; refine ⟨(-μ)⁻¹ • ((↑U⁻¹ : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2) y), ?_⟩
      rw [show S - μ • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2) = (-μ) • (1 - μ⁻¹ • S) by
            ext v : 1; change S v - μ • v = (-μ) • (v - μ⁻¹ • S v)
            rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hμ0, neg_one_smul, neg_smul,
              sub_neg_eq_add, add_comm, sub_eq_add_neg],
        smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hμ0), one_smul, ← hU]
      exact DFunLike.congr_fun U.mul_inv y
  obtain ⟨x, hx⟩ := hS_surj (quatL2ComplexEquiv.symm (WithLp.toLp 2 (b, 0)))
  refine ⟨quatL2LeftPart x.toQuat, fun n ↦ ?_⟩
  have h1 := congrArg quatLeftJst (show x.toQuat (n + 1) - x.toQuat n * (μ : ℍ) =
      (quatL2ComplexEquiv.symm (WithLp.toLp 2 (b, 0))).toQuat n by
    have h := congrArg (fun f : ComplexRep QuatL2 ↦ f.toQuat n) hx
    change standardBackwardShift x.toQuat n - x.toQuat n * (μ : ℍ) = _ at h
    simpa [standardBackwardShift_apply_coord] using h)
  have hrhs : quatLeftJst ((quatL2ComplexEquiv.symm (WithLp.toLp 2 (b, 0))).toQuat n) = b n :=
    congrArg (fun p : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
      (WithLp.ofLp p).1 n) (quatL2ComplexEquiv.apply_symm_apply (WithLp.toLp 2 (b, 0)))
  exact (show quatLeftJst (x.toQuat (n + 1) - x.toQuat n * (μ : ℍ)) =
      quatLeftJst (x.toQuat (n + 1)) - μ * quatLeftJst (x.toQuat n) by
    rw [quatLeftJst_def, quatLeftJst_def, quatLeftJst_def]
    apply Complex.ext <;> simp <;> ring).symm.trans (h1.trans hrhs)

private noncomputable def geomQuatL2 (c : ℍ) {μ : ℂ} (hμ : ‖μ‖ < 1) : QuatL2 :=
  ⟨fun n ↦ c * ((μ ^ n : ℂ) : ℍ), memℓp_gen <|
    ((summable_geometric_of_lt_one (sq_nonneg _)
      (by have := norm_nonneg μ; nlinarith)).mul_left (‖c‖ ^ 2)).congr fun n ↦ by
        simp [norm_mul, mul_pow, norm_coeComplex_quat', norm_pow, ← pow_mul, mul_comm 2 n]⟩

private theorem geomQuatL2_one_mem_rightEigenspace {z : ℂ} (hz : ‖z - Complex.I / 2‖ < 1) :
    geomQuatL2 1 hz ∈ rightEigenspace shiftedStandardBackwardShift (z : ℍ) := by
  rw [mem_rightEigenspace_iff]; refine lp.ext (funext fun n ↦ ?_)
  rw [shiftedStandardBackwardShift_apply_coord]
  change (((Complex.I / 2 : ℂ) : ℍ)) * (1 * (((z - Complex.I / 2) ^ n : ℂ) : ℍ)) +
      1 * (((z - Complex.I / 2) ^ (n + 1) : ℂ) : ℍ) =
    (1 * (((z - Complex.I / 2) ^ n : ℂ) : ℍ)) * (z : ℍ)
  rw [one_mul, one_mul, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add,
    ← Quaternion.coeComplex_mul]; congr 1; rw [pow_succ]; ring

private theorem geomQuatL2_j_mem_rightEigenspace {z : ℂ} (hz : ‖z + Complex.I / 2‖ < 1) :
    geomQuatL2 ⟨0, 0, 1, 0⟩ hz ∈ rightEigenspace shiftedStandardBackwardShift (z : ℍ) := by
  rw [mem_rightEigenspace_iff]; refine lp.ext (funext fun n ↦ ?_)
  rw [shiftedStandardBackwardShift_apply_coord]
  change (((Complex.I / 2 : ℂ) : ℍ)) *
      ((⟨0, 0, 1, 0⟩ : ℍ) * (((z + Complex.I / 2) ^ n : ℂ) : ℍ)) +
      (⟨0, 0, 1, 0⟩ : ℍ) * (((z + Complex.I / 2) ^ (n + 1) : ℂ) : ℍ) =
    ((⟨0, 0, 1, 0⟩ : ℍ) * (((z + Complex.I / 2) ^ n : ℂ) : ℍ)) * (z : ℍ)
  rw [← mul_assoc, show (((Complex.I / 2 : ℂ) : ℍ)) * (⟨0, 0, 1, 0⟩ : ℍ) =
      (⟨0, 0, 1, 0⟩ : ℍ) * (((-Complex.I / 2 : ℂ) : ℍ)) by ext <;> simp; ring,
    mul_assoc, ← mul_add, mul_assoc, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add,
    ← Quaternion.coeComplex_mul]; congr 2; rw [pow_succ]; ring

private theorem example315_isQuatCowenDouglasRed_of_rank {m : ℕ} {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_sub : ∀ z ∈ Ω, ‖z - Complex.I / 2‖ < 1 ∧ ‖z + Complex.I / 2‖ ≠ 1)
    (hrank : ∀ z ∈ Ω, Module.rank ℍᵐᵒᵖ (LinearMap.ker
      ((Quaternion.sQuadraticPencil (z : ℍ) shiftedStandardBackwardShift :
        QuatL2 →L[ℍᵐᵒᵖ] QuatL2) : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2)) = (m : Cardinal)) :
    IsQuatCowenDouglasRed m Ω shiftedStandardBackwardShift := by
  rw [isQuatCowenDouglasRed_iff]
  refine ⟨fun z hz ↦ sPointSpectrum_subset_sSpectrum _ <| by
      rw [← rightEigenvalues_eq_sPointSpectrum, mem_rightEigenvalues_iff]
      exact ⟨geomQuatL2 1 (hΩ_sub z hz).1, fun h0 ↦ by
        simpa [geomQuatL2] using congrArg (fun f : QuatL2 ↦ f 0) h0,
        geomQuatL2_one_mem_rightEigenspace (hΩ_sub z hz).1⟩,
    fun z hz ↦ LinearMap.range_eq_top.mpr <|
      (surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil _ z).mp fun y ↦ by
        obtain ⟨a, ha⟩ := complexShift_sub_surjective (hΩ_sub z hz).1.ne (quatL2LeftPart y.toQuat)
        obtain ⟨b, hb⟩ := complexShift_sub_surjective (hΩ_sub z hz).2 (quatL2RightPart y.toQuat)
        set x : ComplexRep QuatL2 := quatL2ComplexEquiv.symm (WithLp.toLp 2 (a, b))
        have hxy := quatL2ComplexEquiv.apply_symm_apply (WithLp.toLp 2 (a, b))
        refine ⟨x, ComplexRep.ext (lp.ext (funext fun n ↦ ?_))⟩
        have hx1 : ∀ k, quatLeftJst (x.toQuat k) = a k := fun k ↦
          congrArg (fun p : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
            (WithLp.ofLp p).1 k) hxy
        have hx2 : ∀ k, quatLeftJSnd (x.toQuat k) = b k := fun k ↦
          congrArg (fun p : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
            (WithLp.ofLp p).2 k) hxy
        have hcoords := shiftedStandardBackwardShift_leftJ_coords x.toQuat z n
        change shiftedStandardBackwardShift x.toQuat n - x.toQuat n * (z : ℍ) = y.toQuat n
        rw [← coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd
          (shiftedStandardBackwardShift x.toQuat n - x.toQuat n * (z : ℍ)),
          hcoords.1, hcoords.2, hx1 (n + 1), hx1 n, hx2 (n + 1), hx2 n, ha n, hb n]
        exact coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd (y.toQuat n),
    ?_, hrank⟩
  rw [quatClosedSpan_eq_top_iff]; intro x hx
  have hf0 : Set.EqOn (fun z ↦ ∑' n : ℕ, star (x n) <• (((z - Complex.I / 2) ^ n : ℂ) : ℍ))
      (fun _ ↦ 0) Ω := fun z hz ↦ by
    have horth := hx _ (Set.mem_biUnion hz
      (mem_ker_sQuadraticPencil_of_mem_rightEigenspace _
        (geomQuatL2_one_mem_rightEigenspace (hΩ_sub z hz).1)))
    rw [quatInner_quatL2] at horth; refine (tsum_congr fun n ↦ ?_).trans horth
    change star (x n) * (((z - Complex.I / 2) ^ n : ℂ) : ℍ) =
      star (x n) * (1 * (((z - Complex.I / 2) ^ n : ℂ) : ℍ)); rw [one_mul]
  refine lp.ext (funext fun n ↦ star_eq_zero.mp <|
    powerSeries_coeff_eq_zero_of_eqOn_open zero_lt_one
      (fun m ↦ by rw [one_pow, mul_one, norm_star]; exact lp.norm_apply_le_norm (by norm_num) x m)
      (fun z hz ↦ by simpa [Metric.mem_ball, dist_eq_norm] using (hΩ_sub z hz).1)
      hΩ_open hΩ_ne hf0 n)

private theorem mem_ker_shiftedStandardBackwardShift_coords {z : ℂ} {u : ComplexRep QuatL2}
    (hu : u ∈ LinearMap.ker ((toComplexCLM shiftedStandardBackwardShift -
      z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
      ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2)) :
    ∀ n : ℕ,
      quatLeftJst (u.toQuat n) = (z - Complex.I / 2) ^ n * quatLeftJst (u.toQuat 0) ∧
      quatLeftJSnd (u.toQuat n) = (z + Complex.I / 2) ^ n * quatLeftJSnd (u.toQuat 0) := by
  have huR := (mem_ker_toComplexCLM_sub_iff shiftedStandardBackwardShift z u).mp hu
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hsub0 : shiftedStandardBackwardShift u.toQuat n - u.toQuat n * (z : ℍ) = 0 :=
      sub_eq_zero.mpr (congrArg (fun f : QuatL2 ↦ f n) huR)
    have hcoords := shiftedStandardBackwardShift_leftJ_coords u.toQuat z n
    rw [hsub0, quatLeftJst_zero, quatLeftJSnd_zero] at hcoords
    exact ⟨by rw [sub_eq_zero.mp hcoords.1.symm, ih.1, pow_succ']; ring,
      by rw [sub_eq_zero.mp hcoords.2.symm, ih.2, pow_succ']; ring⟩

/-- Example 3.15 (`\label{TCI}`, Part 1): `shiftedStandardBackwardShift ∈ B_1^s(Ω₁)`. -/
theorem shiftedStandardBackwardShift_isQuatCowenDouglasRed_one :
    IsQuatCowenDouglasRed 1 example315Omega1 shiftedStandardBackwardShift := by
  refine example315_isQuatCowenDouglasRed_of_rank isOpen_example315Omega1
    example315Omega1_nonempty (fun _ hz ↦ ⟨hz.1, hz.2.1.ne'⟩) fun z hz ↦ ?_
  rw [rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM _ hz.2.2.ne']
  set K_C := LinearMap.ker ((toComplexCLM shiftedStandardBackwardShift -
    z • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
    ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2)
  have hv1_mem : ComplexRep.ofQuat (geomQuatL2 1 hz.1) ∈ K_C :=
    (mem_ker_toComplexCLM_sub_iff _ z _).mpr (geomQuatL2_one_mem_rightEigenspace hz.1)
  let e : ℂ ≃ₗ[ℂ] K_C :=
    { toFun := fun c ↦ ⟨c • ComplexRep.ofQuat (geomQuatL2 1 hz.1), K_C.smul_mem c hv1_mem⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b _)
      invFun := fun u ↦ quatLeftJst (u.1.toQuat 0)
      left_inv := fun c ↦ by
        change quatLeftJst ((1 * (((1 : ℂ) : ℍ))) * (c : ℍ)) = c
        rw [one_mul, Quaternion.coeComplex_one, one_mul, quatLeftJst_def]
        apply Complex.ext <;> simp
      right_inv := fun u ↦ Subtype.ext (ComplexRep.ext (lp.ext (funext fun n ↦ by
        have hcoords := mem_ker_shiftedStandardBackwardShift_coords u.2
        have hb0 : quatLeftJSnd (u.1.toQuat 0) = 0 := by
          by_contra hb_ne
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
            ((norm_lp2_tendsto_zero (quatL2RightPart u.1.toQuat)).eventually
              (Iio_mem_nhds (norm_pos_iff.mpr hb_ne)))
          have hlt : ‖quatLeftJSnd (u.1.toQuat N)‖ < ‖quatLeftJSnd (u.1.toQuat 0)‖ := hN N le_rfl
          rw [(hcoords N).2, norm_mul, norm_pow] at hlt
          nlinarith [one_le_pow₀ hz.2.1.le (n := N), norm_nonneg (quatLeftJSnd (u.1.toQuat 0))]
        change (1 * (((z - Complex.I / 2) ^ n : ℂ) : ℍ)) * (quatLeftJst (u.1.toQuat 0) : ℍ) =
          u.1.toQuat n
        rw [one_mul, ← Quaternion.coeComplex_mul,
          ← coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd (u.1.toQuat n),
          (hcoords n).1, (hcoords n).2, hb0, mul_zero, Quaternion.coeComplex_zero, mul_zero,
          add_zero]))) }
  rw [← e.rank_eq, Module.rank_self]; simp

/-- Example 3.15 (`\label{TCI}`, Part 2): `shiftedStandardBackwardShift ∈ B_2^s(Ω₂)`. -/
theorem shiftedStandardBackwardShift_isQuatCowenDouglasRed_two :
    IsQuatCowenDouglasRed 2 example315Omega2 shiftedStandardBackwardShift := by
  refine example315_isQuatCowenDouglasRed_of_rank isOpen_example315Omega2
    example315Omega2_nonempty (fun _ hz ↦ ⟨hz.1, hz.2.1.ne⟩) fun z hz ↦ ?_
  rw [rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM _ hz.2.2.ne']
  refine rank_subspace_eq_two_of_leftJ
    ((mem_ker_toComplexCLM_sub_iff _ z _).mpr (geomQuatL2_one_mem_rightEigenspace hz.1))
    ((mem_ker_toComplexCLM_sub_iff _ z _).mpr (geomQuatL2_j_mem_rightEigenspace hz.2.1))
    (by simp) (by simp) fun u n ↦ ?_
  have hcoords := mem_ker_shiftedStandardBackwardShift_coords u.2
  change (1 * (((z - Complex.I / 2) ^ n : ℂ) : ℍ)) * (quatLeftJst (u.1.toQuat 0) : ℍ) +
      ((⟨0, 0, 1, 0⟩ : ℍ) * (((z + Complex.I / 2) ^ n : ℂ) : ℍ)) *
        (quatLeftJSnd (u.1.toQuat 0) : ℍ) = u.1.toQuat n
  rw [one_mul, mul_assoc (⟨0, 0, 1, 0⟩ : ℍ), ← Quaternion.coeComplex_mul,
    ← Quaternion.coeComplex_mul, ← coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd (u.1.toQuat n),
    (hcoords n).1, (hcoords n).2]

end Example315

end Papers.arxiv_2510_19523
