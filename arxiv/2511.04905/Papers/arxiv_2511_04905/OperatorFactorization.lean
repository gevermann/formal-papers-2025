module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Canonical Factorization and Block-Toeplitz Operator Algebra

Canonical spectral factorizations and lower-triangular block-Toeplitz operator factorizations
for periodically stationary generalized multiple increment forecasting.

Corresponds to `ArXiv-Luz-Mokl-Extrapol.tex` (`arXiv:2511.04905`), Section 3.2 (`\label{fakt1}`--
`\label{fakt3}`, `\label{remark_density_adjoint}`, `\label{lema_fact_2}`, `\label{lema_fact_1}`,
`\label{remark_operator_PTa}`). Spectral characteristic transformations and factorized MSE
identities live in `FactorizedMSE.lean`.
-/

public section

open ComplexConjugate MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Fourier Mode Integrals and Convolution Helpers -/

section FourierHelpers
variable {m n r : ℕ}

lemma summable_norm_mul_right {ι α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {f : ι → α} {g : ι → β} {C : ℝ}
    (hf : Summable fun i ↦ ‖f i‖) (hC : ∀ i, ‖g i‖ ≤ C) : Summable fun i ↦ ‖f i‖ * ‖g i‖ :=
  (hf.mul_right C).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
    mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)
lemma summable_norm_mul_left {ι α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {f : ι → α} {g : ι → β} {C : ℝ}
    (hg : Summable fun i ↦ ‖g i‖) (hC : ∀ i, ‖f i‖ ≤ C) : Summable fun i ↦ ‖f i‖ * ‖g i‖ :=
  (summable_norm_mul_right hg hC).congr fun _ ↦ mul_comm _ _
private lemma tsum_norm_mul_le {ι α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {f : ι → α} {g : ι → β} {C : ℝ}
    (hf : Summable fun i ↦ ‖f i‖) (hC : ∀ i, ‖g i‖ ≤ C) :
    (∑' i, ‖f i‖ * ‖g i‖) ≤ (∑' i, ‖f i‖) * C := by
  rw [← tsum_mul_right]
  exact (summable_norm_mul_right hf hC).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)) (hf.mul_right C)
private lemma tsum_eq_sum_range {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} (N : ℕ) (hf : ∀ k, N < k → f k = 0) :
    (∑' k : ℕ, f k) = ∑ k ∈ Finset.range (N + 1), f k :=
  tsum_eq_sum fun k hk ↦ hf k (by rw [Finset.mem_range, not_lt] at hk; omega)
private lemma summable_of_gt_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} (N : ℕ) (hf : ∀ k, N < k → f k = 0) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦
    hf k (by rw [Finset.mem_range, not_lt] at hk; omega)
private lemma norm_exp_I_int (lam : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (lam : ℂ) * (k : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma norm_exp_neg_I_nat (lam : ℝ) (k : ℕ) :
    ‖Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := by
  simpa [mul_neg, neg_mul] using norm_exp_I_int lam (-(k : ℤ))
private lemma inv_two_pi_integral_exp_int (n : ℤ) : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (lam : ℂ))) =
    if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  · simp only [hn, ↓reduceIte,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn))]
    rw [show Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) by
        rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) = Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) +
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one], sub_self, zero_div, mul_zero]
lemma intervalIntegral_congr_ae_Icc {f g : ℝ → ℂ}
    (h : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)), f lam = g lam) :
    (∫ lam in (-Real.pi)..Real.pi, f lam) = ∫ lam in (-Real.pi)..Real.pi, g lam :=
  intervalIntegral.integral_congr_ae <| ((ae_restrict_iff' measurableSet_Icc).mp h).mono fun _ hlam
    hm ↦ hlam (by rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hm; exact ⟨hm.1.le, hm.2⟩)
private lemma matrix_tsum_entry {ι : Type*} {F : ι → Matrix (Fin m) (Fin n) ℂ}
    (hF : ∀ a b, Summable fun l ↦ F l a b) (a : Fin m) (b : Fin n) :
    (∑' l : ι, F l) a b = ∑' l : ι, F l a b :=
  congrFun (congrFun (Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ (hF i j).hasSum).tsum_eq a) b
lemma vec_tsum_entry {ι : Type*} {F : ι → Fin m → ℂ}
    (hF : ∀ a, Summable fun l ↦ F l a) (a : Fin m) : (∑' l : ι, F l) a = ∑' l : ι, F l a :=
  congrFun (Pi.hasSum.mpr fun i ↦ (hF i).hasSum).tsum_eq a
lemma tsum_ite_le {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (j : ℕ) (f : ℕ → α) : (∑' l : ℕ, if j ≤ l then f (l - j) else 0) = ∑' m : ℕ, f m := by
  let e : ℕ ≃ {l : ℕ // j ≤ l} := ⟨fun m ↦ ⟨m + j, by omega⟩, fun l ↦ l.1 - j,
    fun _ ↦ by dsimp; omega, fun ⟨_, _⟩ ↦ Subtype.ext (by dsimp; omega)⟩
  rw [← tsum_subtype_eq_of_support_subset (s := {l : ℕ | j ≤ l}) fun _ hl ↦ by
    by_contra h; exact hl (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)]
  exact (e.tsum_eq _).symm.trans (tsum_congr fun _ ↦ by simp [e])
lemma tsum_int_of_nonneg {h : ℤ → ℂ} (h0 : ∀ m : ℤ, m < 0 → h m = 0) :
    (∑' m : ℤ, h m) = ∑' n : ℕ, h (n : ℤ) := by
  let e : ℕ ≃ {m : ℤ // 0 ≤ m} := ⟨fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩, fun m ↦ m.1.toNat,
    Int.toNat_natCast, fun ⟨_, hm⟩ ↦ Subtype.ext (Int.toNat_of_nonneg hm)⟩
  rw [← tsum_subtype_eq_of_support_subset (s := {m : ℤ | 0 ≤ m}) fun m hm ↦ by
    by_contra hlt; exact hm (h0 m (not_le.mp hlt))]
  exact (e.tsum_eq _).symm
private lemma tsum_int_of_nonpos {h : ℤ → ℂ} (h0 : ∀ m : ℤ, 0 < m → h m = 0) :
    (∑' m : ℤ, h m) = ∑' n : ℕ, h (-(n : ℤ)) := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  simpa using tsum_int_of_nonneg (h := fun m ↦ h (-m)) fun m hm ↦ h0 _ (by omega)
lemma tsum_int_split {h : ℤ → ℂ} (hh : Summable fun m : ℤ ↦ ‖h m‖) :
    (∑' m : ℤ, h m) = (∑' n : ℕ, h (n : ℤ)) + ∑' m : ℕ, h (-((m + 1 : ℕ) : ℤ)) := by
  have hi : ∀ p : ℤ → Prop, [DecidablePred p] → Summable fun m : ℤ ↦ if p m then h m else 0 :=
    fun _ _ ↦ Summable.of_norm <| hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by
      split_ifs <;> simp
  have hs : Summable fun n : ℕ ↦ if -(n : ℤ) < 0 then h (-(n : ℤ)) else 0 :=
    (((Equiv.neg ℤ).summable_iff.mpr (hi (· < 0))).comp_injective Int.ofNat_injective).congr
      fun _ ↦ rfl
  rw [tsum_congr (fun m ↦ show h m = (if 0 ≤ m then h m else 0) + (if m < 0 then h m else 0) by
      by_cases hm : 0 ≤ m <;> simp [hm, not_lt.mpr, not_le.mp]), (hi (0 ≤ ·)).tsum_add (hi (· < 0)),
    tsum_int_of_nonneg (fun _ hm ↦ by simp [not_le.mpr hm]),
    tsum_int_of_nonpos (fun _ hm ↦ ite_eq_right_iff.mpr (by omega)), hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, neg_zero, lt_self_iff_false, ↓reduceIte, zero_add]
  exact congrArg₂ (· + ·) (tsum_congr fun _ ↦ by simp)
    (tsum_congr fun _ ↦ ite_eq_left_iff.mpr (by omega))
lemma summable_int_ite_nonneg {f : ℕ → ℝ} (hf : Summable f) :
    Summable fun m : ℤ ↦ if 0 ≤ m then f m.toNat else 0 :=
  summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hf,
    summable_of_gt_zero 0 fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ by omega⟩
private lemma scalar_twoSided_conj (g : ℤ → ℂ) (lam : ℝ) :
    star (∑' m : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ)) * g m) =
      ∑' m : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ)) * star (g (-m)) := by
  rw [RCLike.star_def, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun _ ↦ by
    simp only [Equiv.neg_apply, map_mul, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, map_neg, map_intCast, Int.cast_neg]; ring_nf
private lemma scalar_twoSided_conv {f g : ℤ → ℂ}
    (hf : Summable fun k : ℤ ↦ ‖f k‖) (hg : Summable fun m : ℤ ↦ ‖g m‖) :
    (∀ n : ℤ, Summable fun k : ℤ ↦ ‖f k * g (n - k)‖) ∧
      (Summable fun n : ℤ ↦ ‖∑' k : ℤ, f k * g (n - k)‖) ∧
      ∀ lam : ℝ, (∑' k : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * f k) *
          (∑' m : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ)) * g m) =
        ∑' n : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (n : ℂ)) * ∑' k : ℤ, f k * g (n - k) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.1 + p.2, p.1), fun p ↦ (p.2, p.1 - p.2),
    fun _ ↦ Prod.ext rfl (by ring), fun _ ↦ Prod.ext (by ring) rfl⟩
  have hprod : Summable fun p : ℤ × ℤ ↦ ‖f p.2‖ * ‖g (p.1 - p.2)‖ := e.summable_iff.mp <|
    (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun _ ↦ by simp [e]
  have ⟨hrow, houter⟩ := (summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hprod
  have hrow' : ∀ n, Summable fun k ↦ ‖f k * g (n - k)‖ :=
    fun n ↦ (hrow n).congr fun _ ↦ (norm_mul _ _).symm
  refine ⟨hrow', houter.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
    (norm_tsum_le_tsum_norm (hrow' n)).trans (le_of_eq (tsum_congr fun _ ↦ norm_mul _ _)),
    fun lam ↦ ?_⟩
  let F : ℤ × ℤ → ℂ := fun p ↦
    Complex.exp (Complex.I * (lam : ℂ) * (p.1 : ℂ)) * (f p.2 * g (p.1 - p.2))
  have hF : Summable F := Summable.of_norm <| hprod.congr fun _ ↦ by simp [F, norm_exp_I_int lam]
  rw [tsum_mul_tsum_of_summable_norm (by simpa [norm_exp_I_int lam] using hf)
      (by simpa [norm_exp_I_int lam] using hg),
    show (∑' p : ℤ × ℤ, _) = ∑' p : ℤ × ℤ, F p from (tsum_congr fun ⟨k, m⟩ ↦ by
      simp only [F, e, Equiv.coe_fn_mk, add_sub_cancel_left]
      rw [show _ * f k * (_ * g m) = (Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) *
          Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ))) * (f k * g m) by ring,
        ← Complex.exp_add]; congr 2; push_cast; ring).trans (e.tsum_eq F),
    Summable.tsum_prod' hF fun n ↦ hF.comp_injective (Prod.mk_right_injective n)]
  exact tsum_congr fun _ ↦ by dsimp [F]; rw [← tsum_mul_left]
private lemma scalar_twoSided_extract {h : ℤ → ℂ} (hh : Summable fun m : ℤ ↦ ‖h m‖) (r : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (r : ℂ) * (lam : ℂ)) *
        ∑' m : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (m : ℂ)) * h m) = h (-r) := by
  let g : ℤ → C(ℝ, ℂ) := fun m ↦ ⟨fun lam ↦
    h m * Complex.exp (Complex.I * (((r + m : ℤ) : ℂ)) * (lam : ℂ)), by fun_prop⟩
  have hterm : ∀ m, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi, g m lam) =
      h m * if r + m = 0 then 1 else 0 := fun m ↦ by
    dsimp [g]; rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc, inv_two_pi_integral_exp_int (r + m)]
  rw [intervalIntegral.integral_congr (g := fun lam ↦ ∑' m : ℤ, g m lam) fun lam _ ↦ (by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
          dsimp [g]; rw [mul_comm (h m), ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring),
    (intervalIntegral.hasSum_intervalIntegral_of_summable_norm (f := g)
      (hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ (ContinuousMap.norm_le _
        (norm_nonneg _)).mpr fun x ↦ by dsimp [g]; rw [norm_mul, show Complex.I *
          (((r + m : ℤ) : ℂ)) * (x.1 : ℂ) = Complex.I * (x.1 : ℂ) * (((r + m : ℤ) : ℂ)) by ring,
          norm_exp_I_int x.1, mul_one])).tsum_eq.symm,
    ← tsum_mul_left, tsum_eq_single (-r) fun m hm ↦ by
      rw [hterm, ite_eq_right_iff.mpr (by omega), mul_zero], hterm]; simp
/-- Two-sided matrix Fourier series $\sum_{k \in \mathbb{Z}} e^{i \lambda k} A(k)$. -/
noncomputable def twoSidedMat (A : ℤ → Matrix (Fin m) (Fin n) ℂ) (lam : ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun a b ↦ ∑' k : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * A k a b
lemma twoSidedMat_apply (A : ℤ → Matrix (Fin m) (Fin n) ℂ) (lam : ℝ) (a : Fin m) (b : Fin n) :
    twoSidedMat A lam a b = ∑' k : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * A k a b :=
  by rfl
private noncomputable def twoSidedMatConv (A : ℤ → Matrix (Fin m) (Fin r) ℂ)
    (B : ℤ → Matrix (Fin r) (Fin n) ℂ) (k : ℤ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun a b ↦ ∑ u : Fin r, ∑' l : ℤ, A l a u * B (k - l) u b
private lemma twoSidedMat_conj (A : ℤ → Matrix (Fin m) (Fin n) ℂ) (lam : ℝ) :
    (twoSidedMat A lam).map star = twoSidedMat (fun k ↦ (A (-k)).map star) lam := by
  ext a b; exact scalar_twoSided_conj (fun k ↦ A k a b) lam
private lemma twoSidedMat_mul {A : ℤ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℤ → Matrix (Fin r) (Fin n) ℂ} (hA : ∀ a u, Summable fun k : ℤ ↦ ‖A k a u‖)
    (hB : ∀ u b, Summable fun k : ℤ ↦ ‖B k u b‖) :
    (∀ a b, Summable fun k : ℤ ↦ ‖twoSidedMatConv A B k a b‖) ∧
      ∀ lam : ℝ, twoSidedMat A lam * twoSidedMat B lam = twoSidedMat (twoSidedMatConv A B) lam := by
  refine ⟨fun a b ↦ (summable_sum fun u _ ↦ (scalar_twoSided_conv (hA a u) (hB u b)).2.1
      ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by
        dsimp [twoSidedMatConv]; exact norm_sum_le _ _, fun lam ↦ ?_⟩
  ext a b; simp only [Matrix.mul_apply, twoSidedMat, Matrix.of_apply, twoSidedMatConv]
  simp_rw [(scalar_twoSided_conv (hA a _) (hB _ b)).2.2]
  rw [← Summable.tsum_finsetSum fun u _ ↦ Summable.of_norm <|
    ((scalar_twoSided_conv (hA a u) (hB u b)).2.1).congr fun _ ↦ by
      rw [norm_mul, norm_exp_I_int lam, one_mul]]
  exact tsum_congr fun _ ↦ by rw [Finset.mul_sum]
/-- Two-sided vector Fourier series $\sum_{k \in \mathbb{Z}} e^{i \lambda k} v(k)$. -/
noncomputable def twoSidedVec (v : ℤ → Fin m → ℂ) (lam : ℝ) : Fin m → ℂ :=
  fun a ↦ ∑' k : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k a
lemma twoSidedVec_apply (v : ℤ → Fin m → ℂ) (lam : ℝ) (a : Fin m) :
    twoSidedVec v lam a =
      ∑' k : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) * v k a := by rfl
/-- Two-sided matrix-vector discrete convolution $(A * v)(k)$. -/
noncomputable def twoSidedVecConv (A : ℤ → Matrix (Fin m) (Fin n) ℂ)
    (v : ℤ → Fin n → ℂ) (k : ℤ) : Fin m → ℂ :=
  fun a ↦ ∑ u : Fin n, ∑' l : ℤ, A l a u * v (k - l) u
lemma twoSidedVecConv_apply (A : ℤ → Matrix (Fin m) (Fin n) ℂ)
    (v : ℤ → Fin n → ℂ) (k : ℤ) (a : Fin m) :
    twoSidedVecConv A v k a = ∑ u : Fin n, ∑' l : ℤ, A l a u * v (k - l) u := by rfl
lemma twoSidedMat_mulVec {A : ℤ → Matrix (Fin m) (Fin n) ℂ} {v : ℤ → Fin n → ℂ}
    (hA : ∀ a u, Summable fun k : ℤ ↦ ‖A k a u‖) (hv : ∀ u, Summable fun k : ℤ ↦ ‖v k u‖) :
    (∀ a, Summable fun k : ℤ ↦ ‖twoSidedVecConv A v k a‖) ∧ ∀ lam : ℝ,
      twoSidedMat A lam *ᵥ twoSidedVec v lam = twoSidedVec (twoSidedVecConv A v) lam :=
  let ⟨hs, hm⟩ := twoSidedMat_mul (B := fun k ↦ Matrix.of fun u (_ : Fin 1) ↦ v k u) hA
    fun u _ ↦ hv u
  ⟨fun a ↦ hs a 0, fun lam ↦ funext fun a ↦ congrFun (congrFun (hm lam) a) 0⟩
lemma twoSidedVec_parseval {u v : ℤ → Fin m → ℂ}
    (hu : ∀ a, Summable fun k : ℤ ↦ ‖u k a‖) (hv : ∀ a, Summable fun k : ℤ ↦ ‖v k a‖) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ lam in (-Real.pi)..Real.pi, twoSidedVec u lam ⬝ᵥ star (twoSidedVec v lam)) =
      ∑' k : ℤ, ∑ a : Fin m, u k a * star (v k a) := by
  have hc : ∀ (w : ℤ → Fin m → ℂ), (∀ a, Summable fun k : ℤ ↦ ‖w k a‖) → ∀ a,
      Continuous fun lam : ℝ ↦ twoSidedVec w lam a := fun _ hw a ↦ continuous_tsum
    (fun _ ↦ by fun_prop) (hw a) fun _ lam ↦ by rw [norm_mul, norm_exp_I_int lam, one_mul]
  have hsp : ∀ a, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
      twoSidedVec u lam a * star (twoSidedVec v lam a)) =
        ∑' k : ℤ, u k a * star (v k a) := fun a ↦ by
    have ⟨_, hcs, hconv⟩ := scalar_twoSided_conv (g := fun m ↦ star (v (-m) a)) (hu a)
      (((Equiv.neg ℤ).summable_iff.mpr (hv a)).congr fun _ ↦ by simp)
    rw [intervalIntegral.integral_congr (g := fun lam ↦ Complex.exp (Complex.I * ((0 : ℤ) : ℂ) *
        (lam : ℂ)) * ∑' n : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (n : ℂ)) *
          ∑' k : ℤ, u k a * star (v (-(n - k)) a)) fun lam _ ↦ by
        rw [twoSidedVec, twoSidedVec, scalar_twoSided_conj, hconv lam]; simp,
      scalar_twoSided_extract hcs 0]
    exact tsum_congr fun _ ↦ by simp
  simp_rw [dotProduct, Pi.star_apply]
  rw [intervalIntegral.integral_finsetSum (f := fun a lam ↦ twoSidedVec u lam a *
      star (twoSidedVec v lam a)) fun a _ ↦
        ((hc u hu a).mul (hc v hv a).star).intervalIntegrable _ _, Finset.mul_sum]
  simp_rw [hsp]
  exact (Summable.tsum_finsetSum fun a _ ↦ Summable.of_norm <| (summable_norm_mul_right (hu a)
    (C := ∑' j : ℤ, ‖v j a‖) fun k ↦ by
      simpa using Summable.le_tsum (hv a) k fun _ _ ↦ norm_nonneg _).congr fun _ ↦ by simp).symm
lemma scalar_triple_sum_swap {s : ℕ} {f : Fin r → Fin s → ℕ → ℕ → ℂ}
    (h : ∀ u v, Summable fun lp : ℕ × ℕ ↦ ‖f u v lp.1 lp.2‖) :
    (∑ v, ∑' p, ∑ u, ∑' l, f u v l p) = ∑ u, ∑' l, ∑ v, ∑' p, f u v l p := by
  have hp := fun u v ↦ (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp (h u v)
  have hswp := fun u v ↦ (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (h u v))
  have hL : ∀ v, (∑' p, ∑ u, ∑' l, f u v l p) = ∑ u, ∑' p, ∑' l, f u v l p := fun v ↦
    Summable.tsum_finsetSum fun u _ ↦ Summable.of_norm <| (hswp u v).2.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ norm_tsum_le_tsum_norm ((hswp u v).1 p)
  have hR : ∀ u, (∑' l, ∑ v, ∑' p, f u v l p) = ∑ v, ∑' l, ∑' p, f u v l p := fun u ↦
    Summable.tsum_finsetSum fun v _ ↦ Summable.of_norm <| (hp u v).2.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun l ↦ norm_tsum_le_tsum_norm ((hp u v).1 l)
  simp_rw [hL, hR]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Summable.tsum_comm' (Summable.of_norm (h u v)) (fun l ↦ Summable.of_norm ((hp u v).1 l))
      (fun p ↦ Summable.of_norm ((hswp u v).1 p))
end FourierHelpers

/-! ### Section 2: Canonical Spectral Factorizations and Adjoint Remark -/

section CanonicalFactorizations
variable {m n r T q q' : ℕ}

/-- Entrywise $\ell^1$ summability $\sum_{k=0}^{\infty} \sum_{a,b} \|c(k)_{a,b}\| < \infty$. -/
def IsSummableMatrixSeq (c : ℕ → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  Summable fun k : ℕ ↦ ∑ a : Fin m, ∑ b : Fin n, ‖c k a b‖
/-- Causal matrix Fourier series $\sum_{k=0}^{\infty} c(k) e^{-i\lambda k}$. -/
noncomputable def causalMatrixSeries (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (lam : ℝ) :
    Matrix (Fin m) (Fin n) ℂ := ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) • c k
/-- Canonical spectral factorization of the weighted combined spectral density. -/
def IsCanonicalFactorCombined (d s : Fin r → ℕ) (μ : Fin r → ℤ)
    (f g : ℝ → Matrix (Fin T) (Fin T) ℂ) (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) : Prop :=
  IsSummableMatrixSeq θ ∧ ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
    (gmSpectralWeight d s μ lam : ℂ) • combinedSpectralDensity d s f g lam =
      causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ
/-- Canonical spectral factorization of the inverse weighted combined spectral density. -/
def IsCanonicalFactorInv (d s : Fin r → ℕ) (μ : Fin r → ℤ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) : Prop :=
  IsSummableMatrixSeq ψ ∧ ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
      (combinedSpectralDensity d s f g lam)⁻¹ =
        (causalMatrixSeries ψ lam)ᴴ * causalMatrixSeries ψ lam
/-- Canonical spectral factorization of the stationary noise spectral density. -/
def IsCanonicalFactorNoise (g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) : Prop :=
  IsSummableMatrixSeq φ ∧ ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
    g lam = causalMatrixSeries φ lam * (causalMatrixSeries φ lam)ᴴ
/-- Left-inverse relation $\Psi_{\overline{\mu}}(e^{-i\lambda})
\Theta_{\overline{\mu}}(e^{-i\lambda}) = I_q$. -/
def IsLeftInverseFactor (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) : Prop :=
  ∀ lam : ℝ, causalMatrixSeries ψ lam * causalMatrixSeries θ lam = 1
/-- Two-sided inverse relation $\Psi_{\overline{\mu}}\Theta_{\overline{\mu}} = I_q$ and
$\Theta_{\overline{\mu}}\Psi_{\overline{\mu}} = I_T$. -/
def IsTwoSidedInverseFactor (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (θ : ℕ → Matrix (Fin T) (Fin q) ℂ) : Prop :=
  IsLeftInverseFactor ψ θ ∧ ∀ lam : ℝ, causalMatrixSeries θ lam * causalMatrixSeries ψ lam = 1

lemma causalMatrixSeries_def (c : ℕ → Matrix (Fin m) (Fin n) ℂ) : causalMatrixSeries c =
    fun lam : ℝ ↦ ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) • c k := by rfl
@[simp] lemma causalMatrixSeries_apply (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (lam : ℝ) :
    causalMatrixSeries c lam =
      ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) • c k := by rfl

section
variable {d s : Fin r → ℕ} {μ : Fin r → ℤ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
  {c : ℕ → Matrix (Fin m) (Fin n) ℂ} {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ}
  {θ : ℕ → Matrix (Fin T) (Fin q) ℂ} {φ : ℕ → Matrix (Fin T) (Fin q') ℂ}
@[simp] lemma isSummableMatrixSeq_iff :
    IsSummableMatrixSeq c ↔ Summable fun k : ℕ ↦ ∑ a : Fin m, ∑ b : Fin n, ‖c k a b‖ := by rfl
lemma IsSummableMatrixSeq.summable_entry_norm (hc : IsSummableMatrixSeq c) (a : Fin m) (b : Fin n) :
    Summable fun k : ℕ ↦ ‖c k a b‖ := hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
  (Finset.single_le_sum (fun j _ ↦ norm_nonneg (c k a j)) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (c k i j))
      (Finset.mem_univ a))
lemma IsSummableMatrixSeq.transpose (hc : IsSummableMatrixSeq c) :
    IsSummableMatrixSeq (fun k ↦ (c k)ᵀ) := hc.congr fun _ ↦ Finset.sum_comm
lemma IsSummableMatrixSeq.map_star (hc : IsSummableMatrixSeq c) :
    IsSummableMatrixSeq (fun k ↦ (c k).map star) := by simpa [isSummableMatrixSeq_iff] using hc
lemma IsSummableMatrixSeq.conjTranspose (hc : IsSummableMatrixSeq c) :
    IsSummableMatrixSeq (fun k ↦ (c k)ᴴ) := hc.map_star.transpose
lemma causalMatrixSeries_entry (hc : IsSummableMatrixSeq c) (lam : ℝ) (a : Fin m) (b : Fin n) :
    causalMatrixSeries c lam a b =
      ∑' k : ℕ, Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) * c k a b :=
  matrix_tsum_entry (fun i j ↦ Summable.of_norm <| (hc.summable_entry_norm i j).congr fun k ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_exp_neg_I_nat lam, one_mul]) a b
@[simp] lemma isCanonicalFactorCombined_iff : IsCanonicalFactorCombined d s μ f g θ ↔
    IsSummableMatrixSeq θ ∧ ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      (gmSpectralWeight d s μ lam : ℂ) • combinedSpectralDensity d s f g lam =
        causalMatrixSeries θ lam * (causalMatrixSeries θ lam)ᴴ := by rfl
@[simp] lemma isCanonicalFactorInv_iff : IsCanonicalFactorInv d s μ f g ψ ↔
    IsSummableMatrixSeq ψ ∧ ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s μ lam‖ ^ 2 : ℝ) : ℂ) •
        (combinedSpectralDensity d s f g lam)⁻¹ =
          (causalMatrixSeries ψ lam)ᴴ * causalMatrixSeries ψ lam := by rfl
@[simp] lemma isCanonicalFactorNoise_iff : IsCanonicalFactorNoise g φ ↔
    IsSummableMatrixSeq φ ∧ ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      g lam = causalMatrixSeries φ lam * (causalMatrixSeries φ lam)ᴴ := by rfl
@[simp] lemma isLeftInverseFactor_iff : IsLeftInverseFactor ψ θ ↔
    ∀ lam : ℝ, causalMatrixSeries ψ lam * causalMatrixSeries θ lam = 1 := by rfl
@[simp] lemma isTwoSidedInverseFactor_iff : IsTwoSidedInverseFactor ψ θ ↔
    IsLeftInverseFactor ψ θ ∧ ∀ lam : ℝ, causalMatrixSeries θ lam * causalMatrixSeries ψ lam = 1 :=
  by rfl
/-- Two-sided coefficient sequence placing $c(k)$ at index $-k \le 0$. -/
def causalNegCoeff (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (k : ℤ) : Matrix (Fin m) (Fin n) ℂ :=
  if k ≤ 0 then c (-k).toNat else 0
lemma causalNegCoeff_apply (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (k : ℤ) :
    causalNegCoeff c k = if k ≤ 0 then c (-k).toNat else 0 := by rfl
/-- Two-sided coefficient sequence placing $\overline{c(k)}$ at index $k \ge 0$. -/
def causalPosConjCoeff (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (k : ℤ) : Matrix (Fin m) (Fin n) ℂ :=
  if 0 ≤ k then (c k.toNat).map star else 0
lemma causalPosConjCoeff_apply (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (k : ℤ) :
    causalPosConjCoeff c k = if 0 ≤ k then (c k.toNat).map star else 0 := by rfl
lemma summable_causalNegCoeff (hc : IsSummableMatrixSeq c) (a : Fin m) (b : Fin n) :
    Summable fun k : ℤ ↦ ‖causalNegCoeff c k a b‖ :=
  ((Equiv.neg ℤ).summable_iff.mpr (summable_int_ite_nonneg (hc.summable_entry_norm a b))).congr
    fun k ↦ by by_cases hk : k ≤ 0 <;> simp [causalNegCoeff, hk]
lemma summable_causalPosConjCoeff (hc : IsSummableMatrixSeq c) (a : Fin m) (b : Fin n) :
    Summable fun k : ℤ ↦ ‖causalPosConjCoeff c k a b‖ :=
  (summable_int_ite_nonneg (hc.summable_entry_norm a b)).congr fun k ↦ by
    by_cases hk : 0 ≤ k <;> simp [causalPosConjCoeff, hk]
lemma causalNegCoeff_tsum_mul (a : Fin m) (b : Fin n) (h : ℤ → ℂ) :
    (∑' l : ℤ, causalNegCoeff c l a b * h l) = ∑' k : ℕ, c k a b * h (-(k : ℤ)) := by
  rw [tsum_int_of_nonpos fun _ hl ↦ by simp [causalNegCoeff, not_le.mpr hl]]
  exact tsum_congr fun k ↦ by simp [causalNegCoeff, show -(k : ℤ) ≤ 0 by omega]
lemma causalPosConjCoeff_tsum_mul (a : Fin m) (b : Fin n) (h : ℤ → ℂ) :
    (∑' l : ℤ, causalPosConjCoeff c l a b * h l) = ∑' k : ℕ, (c k).map star a b * h k := by
  rw [tsum_int_of_nonneg fun _ hl ↦ by simp [causalPosConjCoeff, not_le.mpr hl]]
  exact tsum_congr fun _ ↦ by simp [causalPosConjCoeff]
private lemma causalMatrixSeries_eq_twoSided (hc : IsSummableMatrixSeq c) (lam : ℝ) :
    causalMatrixSeries c lam = twoSidedMat (causalNegCoeff c) lam := by
  ext a b; rw [causalMatrixSeries_entry hc, twoSidedMat, Matrix.of_apply,
    tsum_int_of_nonpos fun _ hk ↦ by simp [causalNegCoeff, not_le.mpr hk]]
  exact tsum_congr fun k ↦ by
    simp only [causalNegCoeff, show -(k : ℤ) ≤ 0 by omega, ↓reduceIte, neg_neg, Int.toNat_natCast,
      Int.cast_neg, Int.cast_natCast]; ring_nf
lemma causalMatrixSeries_conj_eq_twoSided (hc : IsSummableMatrixSeq c) (lam : ℝ) :
    (causalMatrixSeries c lam).map star = twoSidedMat (causalPosConjCoeff c) lam := by
  rw [causalMatrixSeries_eq_twoSided hc, twoSidedMat_conj]
  exact congrArg (fun M ↦ twoSidedMat M lam) <| funext fun k ↦ by
    dsimp [causalNegCoeff, causalPosConjCoeff]; by_cases hk : 0 ≤ k <;> simp [hk]
private lemma causalMatrixSeries_conjTranspose_eq_twoSided (hc : IsSummableMatrixSeq c) (lam : ℝ) :
    (causalMatrixSeries c lam)ᴴ = twoSidedMat (fun k ↦ (causalPosConjCoeff c k)ᵀ) lam := by
  ext a b; simpa [Matrix.conjTranspose_apply, twoSidedMat] using
    congrFun (congrFun (causalMatrixSeries_conj_eq_twoSided hc lam) b) a
lemma causalMatrixSeries_transpose_eq_twoSided (hc : IsSummableMatrixSeq c) (lam : ℝ) :
    (causalMatrixSeries c lam)ᵀ = twoSidedMat (fun k ↦ (causalNegCoeff c k)ᵀ) lam := by
  ext a b; simpa [twoSidedMat] using congrFun (congrFun (causalMatrixSeries_eq_twoSided hc lam) b) a
end

/-- In the square case $q = T$, left-invertibility implies two-sided invertibility. -/
theorem isTwoSidedInverseFactor_of_leftInverse_sq {ψ θ : ℕ → Matrix (Fin T) (Fin T) ℂ}
    (h : IsLeftInverseFactor ψ θ) : IsTwoSidedInverseFactor ψ θ :=
  ⟨h, fun lam ↦ mul_eq_one_comm.mp (h lam)⟩
/-- For any Hermitian complex matrix $M$, its transpose equals its entrywise conjugate. -/
theorem transpose_eq_map_star_of_isHermitian {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.IsHermitian) :
    Mᵀ = M.map star := by
  ext i j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using
    (congrFun (congrFun hM j) i).symm
/-- For any Hermitian complex matrix $M$, $M^{-1}$ is Hermitian with
$(M^{-1})^{\top} = \overline{M^{-1}}$. -/
theorem isHermitian_inv_and_transpose_eq_map_star {M : Matrix (Fin T) (Fin T) ℂ}
    (hM : M.IsHermitian) : M⁻¹.IsHermitian ∧ (M⁻¹)ᵀ = (M⁻¹).map star :=
  ⟨hM.inv, transpose_eq_map_star_of_isHermitian hM.inv⟩
/-- Derivation of the inverse canonical factorization from the forward factorization and
left-invertibility when $q = T$. -/
theorem isCanonicalFactorInv_of_leftInverse {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {θ ψ : ℕ → Matrix (Fin T) (Fin T) ℂ}
    (hθ : IsCanonicalFactorCombined d s μ f g θ) (hψ : IsSummableMatrixSeq ψ)
    (hinv : IsLeftInverseFactor ψ θ)
    (hw : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      gmFreqChar d s μ lam ≠ 0 ∧ gmBeta d s lam ≠ 0) : IsCanonicalFactorInv d s μ f g ψ := by
  refine ⟨hψ, (hθ.2.and hw).mono fun lam ⟨hfac, hchi, hbeta⟩ ↦ ?_⟩
  have hinv_eq : (combinedSpectralDensity d s f g lam)⁻¹ = (gmSpectralWeight d s μ lam : ℂ) •
      ((causalMatrixSeries ψ lam)ᴴ * causalMatrixSeries ψ lam) := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, hfac, Matrix.mul_assoc,
      ← Matrix.mul_assoc (causalMatrixSeries θ lam)ᴴ, ← Matrix.conjTranspose_mul, hinv lam,
      Matrix.conjTranspose_one, Matrix.one_mul, (isTwoSidedInverseFactor_of_leftInverse_sq hinv).2]
  rw [hinv_eq, smul_smul, gmSpectralWeight_def, ← Complex.ofReal_mul,
    div_mul_div_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hchi)).ne',
    div_self (sq_pos_of_pos (norm_pos_iff.mpr hbeta)).ne', Complex.ofReal_one, one_smul]
end CanonicalFactorizations

/-! ### Section 3: Lower-Triangular Block-Toeplitz Operators and Factorizations -/

section BlockToeplitzOperators
variable {m n r s T q q' : ℕ}

/-- Lower-triangular block-Toeplitz kernel $(L_c)_{k,j} = c(k - j)$ for $j \le k$, else $0$. -/
def lowerBlockToeplitz (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (k j : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  if j ≤ k then c (k - j) else 0
lemma lowerBlockToeplitz_def (c : ℕ → Matrix (Fin m) (Fin n) ℂ) :
    lowerBlockToeplitz c = fun k j ↦ if j ≤ k then c (k - j) else 0 := by rfl
@[simp] lemma lowerBlockToeplitz_apply (c : ℕ → Matrix (Fin m) (Fin n) ℂ) (k j : ℕ) :
    lowerBlockToeplitz c k j = if j ≤ k then c (k - j) else 0 := by rfl
/-- Infinite block-matrix multiplication $(A B)_{i,j} = \sum_{l=0}^{\infty} A_{i,l} B_{l,j}$. -/
noncomputable def blockMatMul (A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ)
    (B : ℕ → ℕ → Matrix (Fin r) (Fin n) ℂ) (i j : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  ∑' l : ℕ, A i l * B l j
lemma blockMatMul_def (A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ)
    (B : ℕ → ℕ → Matrix (Fin r) (Fin n) ℂ) :
    blockMatMul A B = fun i j ↦ ∑' l : ℕ, A i l * B l j := by rfl
@[simp] lemma blockMatMul_apply (A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ)
    (B : ℕ → ℕ → Matrix (Fin r) (Fin n) ℂ) (i j : ℕ) :
    blockMatMul A B i j = ∑' l : ℕ, A i l * B l j := by rfl
/-- Block-matrix transpose $(A^{\top})_{i,j} = (A_{j,i})^{\top}$. -/
def blockTranspose (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (i j : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  (A j i)ᵀ
lemma blockTranspose_def (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) :
    blockTranspose A = fun i j ↦ (A j i)ᵀ := by rfl
@[simp] lemma blockTranspose_apply (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (i j : ℕ) :
    blockTranspose A i j = (A j i)ᵀ := by rfl
/-- Block-matrix entrywise complex conjugate $(\overline{A})_{i,j} = \overline{A_{i,j}}$. -/
def blockConj (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (i j : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  (A i j).map star
lemma blockConj_def (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) :
    blockConj A = fun i j ↦ (A i j).map star := by rfl
@[simp] lemma blockConj_apply (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (i j : ℕ) :
    blockConj A i j = (A i j).map star := by rfl
/-- Block-matrix action on vector sequences $(A x)_i = \sum_{j=0}^{\infty} A_{i,j} x_j$. -/
noncomputable def blockMulVec (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (x : ℕ → Fin n → ℂ) (i : ℕ) :
    Fin m → ℂ := ∑' j : ℕ, A i j *ᵥ x j
lemma blockMulVec_def (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (x : ℕ → Fin n → ℂ) :
    blockMulVec A x = fun i ↦ ∑' j : ℕ, A i j *ᵥ x j := by rfl
@[simp] lemma blockMulVec_apply (A : ℕ → ℕ → Matrix (Fin m) (Fin n) ℂ) (x : ℕ → Fin n → ℂ) (i : ℕ) :
    blockMulVec A x i = ∑' j : ℕ, A i j *ᵥ x j := by rfl
/-- Noise autocovariance coefficient $g(k) = \sum_{m=\max\{0,-k\}}^{\infty} \phi(m)\phi^*(k+m)$. -/
noncomputable def noiseAutocovCoeff (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (k : ℤ) :
    Matrix (Fin T) (Fin T) ℂ :=
  ∑' m : ℕ, if 0 ≤ (m : ℤ) + k then φ m * (φ ((m : ℤ) + k).toNat)ᴴ else 0
lemma noiseAutocovCoeff_def (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (k : ℤ) :
    noiseAutocovCoeff φ k =
      ∑' m : ℕ, if 0 ≤ (m : ℤ) + k then φ m * (φ ((m : ℤ) + k).toNat)ᴴ else 0 := by rfl
/-- Block operator $(\mathbf{Z}_{\overline{\mu}})_{k,j} =
\sum_{l=j}^{\infty} \overline{\psi}_{\overline{\mu}}(l - j) \overline{g}(l - k)$. -/
noncomputable def blockZ (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (k j : ℕ) : Matrix (Fin q) (Fin T) ℂ :=
  ∑' l : ℕ, if j ≤ l then (ψ (l - j)).map star * (noiseAutocovCoeff φ ((l : ℤ) - (k : ℤ))).map star
    else 0
lemma blockZ_def (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) :
    blockZ ψ φ = fun k j : ℕ ↦ ∑' l : ℕ, if j ≤ l then
      (ψ (l - j)).map star * (noiseAutocovCoeff φ ((l : ℤ) - (k : ℤ))).map star else 0 := by rfl
@[simp] lemma blockZ_apply (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ)
    (k j : ℕ) : blockZ ψ φ k j = ∑' l : ℕ, if j ≤ l then
      (ψ (l - j)).map star * (noiseAutocovCoeff φ ((l : ℤ) - (k : ℤ))).map star else 0 := by rfl

section
variable {d s' : Fin r → ℕ} {μ : Fin r → ℤ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
  {ψ : ℕ → Matrix (Fin q) (Fin T) ℂ} {θ : ℕ → Matrix (Fin T) (Fin q) ℂ}
  {φ : ℕ → Matrix (Fin T) (Fin q') ℂ} {x : ℕ → Fin T → ℂ}

private lemma summable_matrix_mul_entry {F : ℕ → Matrix (Fin m) (Fin r) ℂ}
    {G : ℕ → Matrix (Fin r) (Fin n) ℂ} (h : ∀ a u b, Summable fun l ↦ ‖F l a u‖ * ‖G l u b‖)
    (a : Fin m) (b : Fin n) : Summable fun l ↦ (F l * G l) a b :=
  Summable.of_norm <| (summable_sum fun u _ ↦ h a u b).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun _ ↦ by
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _)
lemma matrix_tsum_mul_entry {F : ℕ → Matrix (Fin m) (Fin r) ℂ}
    {G : ℕ → Matrix (Fin r) (Fin n) ℂ} (h : ∀ a u b, Summable fun l ↦ ‖F l a u‖ * ‖G l u b‖)
    (a : Fin m) (b : Fin n) :
    (∑' l : ℕ, F l * G l) a b = ∑ u : Fin r, ∑' l : ℕ, F l a u * G l u b := by
  rw [matrix_tsum_entry (summable_matrix_mul_entry h) a b, ← Summable.tsum_finsetSum fun u _ ↦
    Summable.of_norm ((h a u b).congr fun _ ↦ (norm_mul _ _).symm)]
  exact tsum_congr fun _ ↦ by rw [Matrix.mul_apply]
private lemma summable_vec_mulVec {F : ℕ → Matrix (Fin m) (Fin n) ℂ} {v : ℕ → Fin n → ℂ}
    (h : ∀ a u, Summable fun l ↦ ‖F l a u‖ * ‖v l u‖) (a : Fin m) :
    Summable fun l ↦ (F l *ᵥ v l) a :=
  summable_matrix_mul_entry (G := fun l ↦ Matrix.of fun u (_ : Fin 1) ↦ v l u)
    (fun a u _ ↦ h a u) a 0
lemma vec_tsum_mulVec_entry {F : ℕ → Matrix (Fin m) (Fin n) ℂ} {v : ℕ → Fin n → ℂ}
    (h : ∀ a u, Summable fun l ↦ ‖F l a u‖ * ‖v l u‖) (a : Fin m) :
    (∑' l : ℕ, F l *ᵥ v l) a = ∑ u : Fin n, ∑' l : ℕ, F l a u * v l u := by
  rw [vec_tsum_entry (summable_vec_mulVec h) a, ← Summable.tsum_finsetSum fun u _ ↦
    Summable.of_norm ((h a u).congr fun _ ↦ (norm_mul _ _).symm)]; rfl
private lemma norm_blockMatMul_le {A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℕ → ℕ → Matrix (Fin r) (Fin n) ℂ} {i j : ℕ}
    (h : ∀ a u b, Summable fun l ↦ ‖A i l a u‖ * ‖B l j u b‖) (a : Fin m) (b : Fin n) :
    ‖blockMatMul A B i j a b‖ ≤ ∑ u : Fin r, ∑' l : ℕ, ‖A i l a u‖ * ‖B l j u b‖ := by
  rw [blockMatMul_apply, matrix_tsum_mul_entry h a b]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ (norm_tsum_le_tsum_norm
    ((h a u b).congr fun _ ↦ (norm_mul _ _).symm)).trans
      (le_of_eq (tsum_congr fun _ ↦ norm_mul _ _)))

/-- Associativity $(A B) C = A (B C)$ of infinite block-matrix multiplication under entrywise
absolute summability. -/
theorem blockMatMul_assoc {A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℕ → ℕ → Matrix (Fin r) (Fin s) ℂ} {C : ℕ → ℕ → Matrix (Fin s) (Fin n) ℂ} {i j : ℕ}
    (hsum : ∀ a u v b,
      Summable fun lp : ℕ × ℕ ↦ ‖A i lp.1 a u‖ * ‖B lp.1 lp.2 u v‖ * ‖C lp.2 j v b‖)
    (hA_B : ∀ p a u v, Summable fun l ↦ ‖A i l a u‖ * ‖B l p u v‖)
    (hB_C : ∀ l u v b, Summable fun p ↦ ‖B l p u v‖ * ‖C p j v b‖) :
    blockMatMul (blockMatMul A B) C i j = blockMatMul A (blockMatMul B C) i j := by
  have hLs : ∀ a v b, Summable fun p ↦ ‖blockMatMul A B i p a v‖ * ‖C p j v b‖ := fun a v b ↦
    (summable_sum fun u _ ↦ ((summable_prod_of_nonneg fun _ ↦ by dsimp; positivity).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hsum a u v b))).2).of_nonneg_of_le
        (fun _ ↦ by positivity) fun p ↦
          (mul_le_mul_of_nonneg_right (norm_blockMatMul_le (hA_B p) a v)
            (norm_nonneg _)).trans <| by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun _ _ ↦ by rw [← tsum_mul_right]; exact le_rfl
  have hRs : ∀ a u b, Summable fun l ↦ ‖A i l a u‖ * ‖blockMatMul B C l j u b‖ := fun a u b ↦
    (summable_sum fun v _ ↦ ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp (hsum a u v b)).2
      ).of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦
        (mul_le_mul_of_nonneg_left (norm_blockMatMul_le (hB_C l) u b) (norm_nonneg _)).trans <| by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ by
            rw [← tsum_mul_left]; exact le_of_eq (tsum_congr fun _ ↦ by dsimp; ring)
  ext a b; rw [blockMatMul_apply, blockMatMul_apply, matrix_tsum_mul_entry hLs a b,
    matrix_tsum_mul_entry hRs a b]
  simp_rw [blockMatMul_apply, matrix_tsum_mul_entry (hA_B _) a, matrix_tsum_mul_entry (hB_C _) _ b,
    Finset.sum_mul, Finset.mul_sum, ← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  exact scalar_triple_sum_swap fun u v ↦ (hsum a u v b).congr fun _ ↦ by simp

private lemma rowSum_transpose_lower {c : ℕ → Matrix (Fin m) (Fin n) ℂ} (hc : IsSummableMatrixSeq c)
    (a : Fin n) (u : Fin m) : ∃ C, 0 ≤ C ∧ ∀ l,
      Summable (fun p ↦ ‖blockTranspose (lowerBlockToeplitz c) l p a u‖) ∧
        (∑' p, ‖blockTranspose (lowerBlockToeplitz c) l p a u‖) ≤ C :=
  ⟨∑' k, ‖c k u a‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun l ↦
    ⟨(summable_nat_add_iff l).mp <| (hc.summable_entry_norm u a).congr fun _ ↦ by simp,
     by rw [show (∑' p, ‖blockTranspose (lowerBlockToeplitz c) l p a u‖) =
          ∑' p, if l ≤ p then ‖c (p - l) u a‖ else 0 from tsum_congr fun p ↦ by
            by_cases h : l ≤ p <;> simp [h], tsum_ite_le l (fun k ↦ ‖c k u a‖)]⟩⟩
private lemma rowSum_conj_lower {c : ℕ → Matrix (Fin m) (Fin n) ℂ} (hc : IsSummableMatrixSeq c)
    (a : Fin m) (u : Fin n) : ∃ C, 0 ≤ C ∧ ∀ l,
      Summable (fun p ↦ ‖blockConj (lowerBlockToeplitz c) l p a u‖) ∧
        (∑' p, ‖blockConj (lowerBlockToeplitz c) l p a u‖) ≤ C :=
  ⟨∑' k, ‖c k a u‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun l ↦
    ⟨summable_of_gt_zero l fun _ hp ↦ by simp [not_le.mpr hp],
     by rw [tsum_eq_sum_range l fun _ hp ↦ by simp [not_le.mpr hp],
          show (∑ p ∈ Finset.range (l + 1), ‖blockConj (lowerBlockToeplitz c) l p a u‖) =
            ∑ k ∈ Finset.range (l + 1), ‖c k a u‖ by
              rw [← Finset.sum_range_reflect (fun k ↦ ‖c k a u‖) (l + 1)]
              exact Finset.sum_congr rfl fun p hp ↦ by
                rw [Finset.mem_range] at hp; simp [show p ≤ l by omega]]
        exact (hc.summable_entry_norm a u).sum_le_tsum _ fun _ _ ↦ norm_nonneg _⟩⟩
private lemma blockMatMul_entry_bound {A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℕ → ℕ → Matrix (Fin r) (Fin n) ℂ}
    (hA : ∀ a u, ∃ CA, 0 ≤ CA ∧ ∀ i, Summable (fun l ↦ ‖A i l a u‖) ∧ (∑' l, ‖A i l a u‖) ≤ CA)
    (hB : ∀ u b, ∃ CB, 0 ≤ CB ∧ ∀ l j, ‖B l j u b‖ ≤ CB) (a : Fin m) (b : Fin n) :
    ∃ C, 0 ≤ C ∧ ∀ i j, ‖blockMatMul A B i j a b‖ ≤ C := by
  choose CA hCA0 hCAr using fun u ↦ hA a u; choose CB hCB0 hCBb using fun u ↦ hB u b
  exact ⟨∑ u, CA u * CB u, Finset.sum_nonneg fun u _ ↦ mul_nonneg (hCA0 u) (hCB0 u), fun i j ↦
    (norm_blockMatMul_le (fun a' u b' ↦ let ⟨_, _, hr⟩ := hA a' u; let ⟨_, _, hb⟩ := hB u b'
      summable_norm_mul_right (hr i).1 fun l ↦ hb l j) a b).trans <| Finset.sum_le_sum fun u _ ↦
        (tsum_norm_mul_le (hCAr u i).1 (fun l ↦ hCBb u l j)).trans
          (mul_le_mul_of_nonneg_right (hCAr u i).2 (hCB0 u))⟩
private lemma blockMatMul_assoc_rowSum_bd {A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℕ → ℕ → Matrix (Fin r) (Fin s) ℂ} {C : ℕ → ℕ → Matrix (Fin s) (Fin n) ℂ} {i j : ℕ}
    (hA : ∀ a u, Summable fun l ↦ ‖A i l a u‖)
    (hB : ∀ u v, ∃ CB, 0 ≤ CB ∧ ∀ l, Summable (fun p ↦ ‖B l p u v‖) ∧ (∑' p, ‖B l p u v‖) ≤ CB)
    (hC : ∀ v b, ∃ CC, 0 ≤ CC ∧ ∀ p, ‖C p j v b‖ ≤ CC) :
    blockMatMul (blockMatMul A B) C i j = blockMatMul A (blockMatMul B C) i j :=
  blockMatMul_assoc (fun a u v b ↦ by
      obtain ⟨CB, _, hBr⟩ := hB u v; obtain ⟨CC, hCC0, hCb⟩ := hC v b
      refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
        ⟨fun l ↦ ((summable_norm_mul_right (hBr l).1 hCb).mul_left ‖A i l a u‖).congr fun _ ↦
            (mul_assoc _ _ _).symm,
         ((hA a u).mul_right (CB * CC)).of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ by
           dsimp only; simp_rw [mul_assoc, tsum_mul_left]
           exact mul_le_mul_of_nonneg_left ((tsum_norm_mul_le (hBr l).1 hCb).trans
             (mul_le_mul_of_nonneg_right (hBr l).2 hCC0)) (norm_nonneg _)⟩)
    (fun p a u v ↦ let ⟨_, _, hBr⟩ := hB u v
      summable_norm_mul_right (hA a u) fun l ↦
        (Summable.le_tsum (hBr l).1 p fun _ _ ↦ norm_nonneg _).trans (hBr l).2)
    (fun l u v b ↦ let ⟨_, _, hBr⟩ := hB u v; let ⟨_, _, hCb⟩ := hC v b
      summable_norm_mul_right (hBr l).1 hCb)
private lemma blockMatMul_assoc_right_upper {A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℕ → ℕ → Matrix (Fin r) (Fin s) ℂ} {C : ℕ → ℕ → Matrix (Fin s) (Fin n) ℂ} {i j : ℕ}
    (hC : ∀ p, j < p → C p j = 0) (hAB : ∀ p a u v, Summable fun l ↦ ‖A i l a u‖ * ‖B l p u v‖) :
    blockMatMul (blockMatMul A B) C i j = blockMatMul A (blockMatMul B C) i j :=
  blockMatMul_assoc (fun a u v b ↦ (Equiv.prodComm ℕ ℕ).summable_iff.mp <|
      (summable_prod_of_nonneg fun _ ↦ by dsimp; positivity).mpr
        ⟨fun p ↦ (hAB p a u v).mul_right ‖C p j v b‖,
         summable_of_gt_zero j fun p hp ↦ by simp [hC p hp]⟩)
    hAB (fun _ _ _ _ ↦ summable_of_gt_zero j fun p hp ↦ by simp [hC p hp])
lemma blockMulVec_lowerTri_mul {A : ℕ → ℕ → Matrix (Fin m) (Fin r) ℂ}
    {B : ℕ → ℕ → Matrix (Fin r) (Fin n) ℂ} {v : ℕ → Fin n → ℂ} {i : ℕ}
    (hA : ∀ l, i < l → A i l = 0) (hBx : ∀ l a u, Summable fun j ↦ ‖B l j a u‖ * ‖v j u‖) :
    blockMulVec (blockMatMul A B) v i = blockMulVec A (blockMulVec B v) i := by
  have hbl : ∀ l u, Summable fun j ↦ (B l j *ᵥ v j) u := fun l u ↦ summable_vec_mulVec (hBx l) u
  have hterm : ∀ l a, Summable fun j ↦ (A i l *ᵥ (B l j *ᵥ v j)) a := fun l a ↦ by
    simp only [Matrix.mulVec, dotProduct]; exact summable_sum fun u _ ↦ (hbl l u).mul_left _
  have hAB : ∀ j a, (blockMatMul A B i j *ᵥ v j) a =
      ∑ l ∈ Finset.range (i + 1), (A i l *ᵥ (B l j *ᵥ v j)) a := fun j a ↦ by
    rw [blockMatMul_apply, tsum_eq_sum_range i fun l hl ↦ by simp [hA l hl]]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Matrix.mul_apply,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  ext a; rw [blockMulVec_apply, vec_tsum_entry (fun a' ↦ by
      simp_rw [hAB]; exact summable_sum fun l _ ↦ hterm l a') a,
    blockMulVec_apply, show (∑' l, A i l *ᵥ blockMulVec B v l) =
      ∑ l ∈ Finset.range (i + 1), A i l *ᵥ blockMulVec B v l from
        tsum_eq_sum_range i fun l hl ↦ by simp [hA l hl], Finset.sum_apply]
  simp_rw [hAB]; rw [Summable.tsum_finsetSum fun l _ ↦ hterm l a]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [Matrix.mulVec, dotProduct, blockMulVec_apply, vec_tsum_entry (hbl l), ← tsum_mul_left]
  exact Summable.tsum_finsetSum fun u _ ↦ (hbl l u).mul_left (A i l a u)

/-- Multiplication of lower-triangular block-Toeplitz kernels reduces to discrete convolution. -/
theorem blockMatMul_lowerBlockToeplitz (c : ℕ → Matrix (Fin m) (Fin r) ℂ)
    (d : ℕ → Matrix (Fin r) (Fin n) ℂ) (i j : ℕ) :
    blockMatMul (lowerBlockToeplitz c) (lowerBlockToeplitz d) i j =
      if j ≤ i then ∑ k ∈ Finset.range (i - j + 1), c k * d (i - j - k) else 0 := by
  rw [blockMatMul_apply]; by_cases hij : j ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, tsum_eq_sum (s := Finset.Icc j i) fun _ hl ↦ by
      rcases not_and_or.mp (mt Finset.mem_Icc.mpr hl) with h | h <;> simp [h]]
    exact Finset.sum_bij (fun l _ ↦ i - l)
      (fun _ hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
      (fun _ hl₁ _ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun k hk ↦ ⟨i - k, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hk; omega, by omega⟩,
        by rw [Finset.mem_range] at hk; omega⟩)
      fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; simp [hl.1, hl.2, show i - j - (i - l) = l - j by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact (tsum_congr fun l ↦ by by_cases hjl : j ≤ l <;>
      simp [hjl, show j ≤ l → ¬ l ≤ i by omega]).trans tsum_zero

private lemma causal_conv_aux {c : ℕ → Matrix (Fin m) (Fin r) ℂ} {d : ℕ → Matrix (Fin r) (Fin n) ℂ}
    (hc : IsSummableMatrixSeq c) (hd : IsSummableMatrixSeq d) :
    IsSummableMatrixSeq (fun j ↦ ∑ k ∈ Finset.range (j + 1), c k * d (j - k)) ∧
      ∀ lam : ℝ, causalMatrixSeries c lam * causalMatrixSeries d lam =
        causalMatrixSeries (fun j ↦ ∑ k ∈ Finset.range (j + 1), c k * d (j - k)) lam := by
  have ⟨hCs, hC⟩ := twoSidedMat_mul (summable_causalNegCoeff hc) (summable_causalNegCoeff hd)
  let conv : ℕ → Matrix (Fin m) (Fin n) ℂ := fun j ↦ ∑ p ∈ Finset.range (j + 1), c p * d (j - p)
  have hCeq : ∀ k : ℤ, twoSidedMatConv (causalNegCoeff c) (causalNegCoeff d) k =
      causalNegCoeff conv k := fun k ↦ by
    ext a b; dsimp only [twoSidedMatConv, Matrix.of_apply]; by_cases hk : k ≤ 0
    · rw [show causalNegCoeff conv k a b = ∑ p ∈ Finset.range ((-k).toNat + 1),
          ∑ u : Fin r, c p a u * d ((-k).toNat - p) u b by
            simp [causalNegCoeff, hk, conv, Matrix.sum_apply, Matrix.mul_apply], Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [causalNegCoeff_tsum_mul, tsum_eq_sum_range (-k).toNat fun p hp ↦ by
        simp [causalNegCoeff, show ¬ k + (p : ℤ) ≤ 0 by omega]]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [Finset.mem_range] at hp; simp only [causalNegCoeff, show k - -(p : ℤ) ≤ 0 by omega,
          ↓reduceIte]; congr 2; omega
    · simp only [causalNegCoeff, hk, ↓reduceIte, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ (tsum_congr fun l ↦ by
        by_cases hl : l ≤ 0 <;> simp [hl, show l ≤ 0 → ¬ k - l ≤ 0 by omega]).trans tsum_zero
  have hcs : IsSummableMatrixSeq conv := summable_sum fun a _ ↦ summable_sum fun b _ ↦
    (((Equiv.neg ℤ).summable_iff.mpr (hCs a b)).comp_injective Int.ofNat_injective).congr fun _ ↦ by
      simp [hCeq, causalNegCoeff]
  exact ⟨hcs, fun lam ↦ by
    rw [causalMatrixSeries_eq_twoSided hc, causalMatrixSeries_eq_twoSided hd, hC,
      causalMatrixSeries_eq_twoSided hcs]; exact congrArg (fun M ↦ twoSidedMat M lam) (funext hCeq)⟩

/-- Cauchy product of summable causal matrix Fourier series. -/
theorem causalMatrixSeries_mul {c : ℕ → Matrix (Fin m) (Fin r) ℂ} {d : ℕ → Matrix (Fin r) (Fin n) ℂ}
    (hc : IsSummableMatrixSeq c) (hd : IsSummableMatrixSeq d) (lam : ℝ) :
    causalMatrixSeries c lam * causalMatrixSeries d lam =
      causalMatrixSeries (fun j ↦ ∑ k ∈ Finset.range (j + 1), c k * d (j - k)) lam :=
  (causal_conv_aux hc hd).2 lam

/-- Lower-triangular block-Toeplitz left-inverse identity
$\Psi_{\overline{\mu}} \Theta_{\overline{\mu}} = I$. -/
theorem blockMatMul_lowerBlockToeplitz_eq_delta (hψ : IsSummableMatrixSeq ψ)
    (hθ : IsSummableMatrixSeq θ) (hinv : IsLeftInverseFactor ψ θ) (i j : ℕ) :
    blockMatMul (lowerBlockToeplitz ψ) (lowerBlockToeplitz θ) i j = if i = j then 1 else 0 := by
  let conv := fun m ↦ ∑ k ∈ Finset.range (m + 1), ψ k * θ (m - k)
  have hcs : IsSummableMatrixSeq conv := (causal_conv_aux hψ hθ).1
  have hcoeff : ∀ m : ℕ, conv m = if m = 0 then 1 else 0 := fun m ↦ by
    ext a b; have hex := scalar_twoSided_extract (summable_causalNegCoeff hcs a b) m
    have hser : ∀ lam : ℝ, twoSidedMat (causalNegCoeff conv) lam a b =
        (1 : Matrix (Fin q) (Fin q) ℂ) a b := fun lam ↦ by
      rw [← causalMatrixSeries_eq_twoSided hcs, ← causalMatrixSeries_mul hψ hθ, hinv lam]
    simp_rw [show ∀ lam : ℝ, (∑' k : ℤ, Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) *
        causalNegCoeff conv k a b) = (1 : Matrix (Fin q) (Fin q) ℂ) a b from hser] at hex
    rw [show causalNegCoeff conv (-(m : ℤ)) a b = conv m a b by simp [causalNegCoeff]] at hex
    rw [← hex]; by_cases hab : a = b
    · subst hab; by_cases hm : m = 0 <;>
        simpa [hm, Matrix.one_apply_eq] using inv_two_pi_integral_exp_int (m : ℤ)
    · by_cases hm : m = 0 <;> simp [hm, Matrix.one_apply_ne hab]
  rw [blockMatMul_lowerBlockToeplitz]; by_cases hij : j ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]; change conv (i - j) = _; rw [hcoeff]
    by_cases heq : i = j <;> simp [heq, show i ≠ j → i - j ≠ 0 by omega]
  · simp [hij, show i ≠ j by omega]

private lemma blockMatMul_lowerConj_delta (hψ : IsSummableMatrixSeq ψ) (hθ : IsSummableMatrixSeq θ)
    (hinv : IsLeftInverseFactor ψ θ) (i j : ℕ) :
    blockMatMul (blockConj (lowerBlockToeplitz ψ)) (blockConj (lowerBlockToeplitz θ)) i j =
      if i = j then 1 else 0 := by
  have heq : blockMatMul (blockConj (lowerBlockToeplitz ψ)) (blockConj (lowerBlockToeplitz θ)) i j =
      (blockMatMul (lowerBlockToeplitz ψ) (lowerBlockToeplitz θ) i j).map star := by
    rw [blockMatMul_apply, blockMatMul_apply,
      tsum_eq_sum_range i fun _ hl ↦ by simp [not_le.mpr hl],
      tsum_eq_sum_range i fun _ hl ↦ by simp [not_le.mpr hl]]
    ext a b; simp [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply]
  rw [heq, blockMatMul_lowerBlockToeplitz_eq_delta hψ hθ hinv i j]
  by_cases hij : i = j <;> simp [hij]
private lemma blockMatMul_lowerTranspose_delta (hψ : IsSummableMatrixSeq ψ)
    (hθ : IsSummableMatrixSeq θ) (hinv : IsLeftInverseFactor ψ θ) (i j : ℕ) :
    blockMatMul (blockTranspose (lowerBlockToeplitz θ))
      (blockTranspose (lowerBlockToeplitz ψ)) i j = if i = j then 1 else 0 := by
  have heq : blockMatMul (blockTranspose (lowerBlockToeplitz θ))
      (blockTranspose (lowerBlockToeplitz ψ)) i j =
      (blockMatMul (lowerBlockToeplitz ψ) (lowerBlockToeplitz θ) j i)ᵀ := by
    rw [blockMatMul_apply, blockMatMul_apply,
      tsum_eq_sum_range j fun _ hl ↦ by simp [not_le.mpr hl],
      tsum_eq_sum_range j fun _ hl ↦ by simp [not_le.mpr hl]]
    ext b a; simp [Matrix.sum_apply, Matrix.mul_apply, mul_comm]
  rw [heq, blockMatMul_lowerBlockToeplitz_eq_delta hψ hθ hinv j i]
  by_cases hij : i = j <;> simp [hij, eq_comm]
lemma isCanonicalFactorInv_transpose (hψ : IsCanonicalFactorInv d s' μ f g ψ) :
    ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      ((‖gmBeta d s' lam‖ ^ 2 / ‖gmFreqChar d s' μ lam‖ ^ 2 : ℝ) : ℂ) •
        (combinedSpectralDensity d s' f g lam)⁻¹ᵀ =
      (causalMatrixSeries ψ lam)ᵀ * (causalMatrixSeries ψ lam).map star :=
  hψ.2.mono fun _ hfac ↦ by
    have hct : ∀ A : Matrix (Fin q) (Fin T) ℂ, Aᴴᵀ = A.map star := fun _ ↦ by
      ext i j; simp [Matrix.conjTranspose_apply]
    simpa only [Matrix.transpose_smul, Matrix.transpose_mul, hct] using
      congrArg Matrix.transpose hfac
private lemma fourier_matrix_causal_twoSided {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {B : ℤ → Matrix (Fin q) (Fin T) ℂ} (hψ : IsSummableMatrixSeq ψ)
    (hB : ∀ u b, Summable fun m : ℤ ↦ ‖B m u b‖)
    (hae : ∀ᵐ lam ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      M lam = (causalMatrixSeries ψ lam)ᵀ * twoSidedMat B lam) (i j : ℕ) :
    matrixFourierCoeff M i j = blockMatMul (blockTranspose (lowerBlockToeplitz ψ))
      (fun l j' ↦ B ((l : ℤ) - (j' : ℤ))) i j := by
  have ⟨hCs, hC⟩ := twoSidedMat_mul (A := fun k ↦ (causalNegCoeff ψ k)ᵀ)
    (fun a u ↦ summable_causalNegCoeff hψ u a) hB
  ext a b; set δ : ℤ := (j : ℤ) - (i : ℤ)
  rw [matrixFourierCoeff_apply, blockMatMul_apply,
    matrix_tsum_mul_entry (fun a' u b' ↦ let ⟨_, _, hr⟩ := rowSum_transpose_lower hψ a' u
      summable_norm_mul_right (hr i).1 fun _ ↦
        Summable.le_tsum (hB u b') _ fun _ _ ↦ norm_nonneg _),
    intervalIntegral_congr_ae_Icc (g := fun lam ↦ Complex.exp (Complex.I * (δ : ℂ) * (lam : ℂ)) *
      twoSidedMat (twoSidedMatConv (fun k ↦ (causalNegCoeff ψ k)ᵀ) B) lam a b)
      (hae.mono fun lam hlam ↦ by
        rw [hlam, causalMatrixSeries_transpose_eq_twoSided hψ, hC]; congr 2; simp [δ]; ring)]
  simp_rw [twoSidedMat, Matrix.of_apply]; rw [scalar_twoSided_extract (hCs a b) δ]
  simp only [twoSidedMatConv, Matrix.of_apply, δ, neg_sub]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [Matrix.transpose_apply]
  rw [causalNegCoeff_tsum_mul,
    ← tsum_ite_le i fun k ↦ ψ k u a * B ((i : ℤ) - (j : ℤ) - -(k : ℤ)) u b]
  exact tsum_congr fun l ↦ by
    by_cases hil : i ≤ l
    · simp only [hil, ↓reduceIte, blockTranspose_apply, Matrix.transpose_apply,
        lowerBlockToeplitz_apply]; congr 2; omega
    · simp [hil]

/-- Factorization $\mathbf{P}_{\overline{\mu}} =
\Psi_{\overline{\mu}}^{\top} \overline{\Psi}_{\overline{\mu}}$ of the Fourier block operator. -/
theorem fourierP_eq_blockMatMul_lowerBlockToeplitz (hψ : IsCanonicalFactorInv d s' μ f g ψ)
    (i j : ℕ) : fourierP d s' μ f g i j = blockMatMul (blockTranspose (lowerBlockToeplitz ψ))
      (blockConj (lowerBlockToeplitz ψ)) i j := by
  rw [fourierP_def, fourier_matrix_causal_twoSided hψ.1 (summable_causalPosConjCoeff hψ.1)
    ((isCanonicalFactorInv_transpose hψ).mono fun _ h ↦ by
      rwa [causalMatrixSeries_conj_eq_twoSided hψ.1] at h) i j,
    blockMatMul_apply, blockMatMul_apply]
  exact tsum_congr fun l ↦ congrArg _ (by
    ext x y; dsimp [causalPosConjCoeff]; by_cases hjl : j ≤ l <;>
      simp [hjl, show j ≤ l → ((l : ℤ) - (j : ℤ)).toNat = l - j by omega])

/-- Two-sided inverse factorization $\mathbf{P}_{\overline{\mu}}^{-1} =
\overline{\Theta}_{\overline{\mu}}\Theta_{\overline{\mu}}^{\top}$ of the Fourier block operator. -/
theorem fourierP_inv_eq_blockMatMul_lowerBlockToeplitz (hψ : IsCanonicalFactorInv d s' μ f g ψ)
    (hθ : IsSummableMatrixSeq θ) (htwo : IsTwoSidedInverseFactor ψ θ) (i j : ℕ) :
    let Q := blockMatMul (blockConj (lowerBlockToeplitz θ)) (blockTranspose (lowerBlockToeplitz θ))
    blockMatMul (fourierP d s' μ f g) Q i j = (if i = j then 1 else 0) ∧
      blockMatMul Q (fourierP d s' μ f g) i j = (if i = j then 1 else 0) := by
  intro Q
  have hPeq : fourierP d s' μ f g =
      blockMatMul (blockTranspose (lowerBlockToeplitz ψ)) (blockConj (lowerBlockToeplitz ψ)) :=
    funext fun x ↦ funext fun y ↦ fourierP_eq_blockMatMul_lowerBlockToeplitz hψ x y
  have hbd : ∀ {m₁ n₁} {c : ℕ → Matrix (Fin m₁) (Fin n₁) ℂ}, IsSummableMatrixSeq c →
      ∀ a b, ∃ C, 0 ≤ C ∧ ∀ l p, ‖blockConj (lowerBlockToeplitz c) l p a b‖ ≤ C := fun hc a b ↦
    let ⟨C, hC0, hC⟩ := rowSum_conj_lower hc a b
    ⟨C, hC0, fun l p ↦ (Summable.le_tsum (hC l).1 p fun _ _ ↦ norm_nonneg _).trans (hC l).2⟩
  have hPbd := hPeq ▸ blockMatMul_entry_bound (rowSum_transpose_lower hψ.1) (hbd hψ.1)
  refine ⟨?_, ?_⟩
  · have h1 : ∀ p, blockMatMul (fourierP d s' μ f g) (blockConj (lowerBlockToeplitz θ)) i p =
        blockTranspose (lowerBlockToeplitz ψ) i p := fun p ↦ by
      rw [hPeq, blockMatMul_assoc_rowSum_bd
          (fun a u ↦ let ⟨_, _, h⟩ := rowSum_transpose_lower hψ.1 a u; (h i).1)
          (rowSum_conj_lower hψ.1)
          (fun v b ↦ let ⟨C, hC0, hC⟩ := hbd hθ v b; ⟨C, hC0, fun l ↦ hC l p⟩),
        blockMatMul_apply, tsum_eq_single p fun _ hlp ↦ by
          rw [blockMatMul_lowerConj_delta hψ.1 hθ htwo.1]; simp [hlp],
        blockMatMul_lowerConj_delta hψ.1 hθ htwo.1]; simp
    rw [← blockMatMul_assoc_right_upper (fun p hp ↦ by simp [not_le.mpr hp])
        (fun p a u b ↦ let ⟨C, _, hC⟩ := hPbd a u; let ⟨_, _, hΘ⟩ := rowSum_transpose_lower hθ b u
          summable_norm_mul_left ((hΘ p).1.congr fun l ↦ by
            by_cases h : p ≤ l <;> simp [h]) fun l ↦ hC i l),
      blockMatMul_apply, tsum_congr fun p ↦ by rw [h1 p], ← blockMatMul_apply,
      blockMatMul_lowerTranspose_delta hθ hψ.1 htwo.2 i j]
  · have h2 : ∀ p, blockMatMul (blockTranspose (lowerBlockToeplitz θ)) (fourierP d s' μ f g) p j =
        blockConj (lowerBlockToeplitz ψ) p j := fun p ↦ by
      rw [hPeq, ← blockMatMul_assoc_rowSum_bd
          (fun a u ↦ let ⟨_, _, h⟩ := rowSum_transpose_lower hθ a u; (h p).1)
          (rowSum_transpose_lower hψ.1)
          (fun v b ↦ let ⟨C, hC0, hC⟩ := hbd hψ.1 v b; ⟨C, hC0, fun l ↦ hC l j⟩),
        blockMatMul_apply, tsum_eq_single p fun _ hlp ↦ by
          rw [blockMatMul_lowerTranspose_delta hψ.1 hθ htwo.1]; simp [Ne.symm hlp],
        blockMatMul_lowerTranspose_delta hψ.1 hθ htwo.1]; simp
    rw [blockMatMul_assoc_rowSum_bd (fun a u ↦ let ⟨_, _, h⟩ := rowSum_conj_lower hθ a u; (h i).1)
        (rowSum_transpose_lower hθ)
        (fun v b ↦ let ⟨C, hC0, hC⟩ := hPbd v b; ⟨C, hC0, fun l ↦ hC l j⟩),
      blockMatMul_apply, tsum_congr fun p ↦ by rw [h2 p], ← blockMatMul_apply,
      blockMatMul_lowerConj_delta hθ hψ.1 htwo.2 i j]

lemma causalMatrixSeries_mul_conjTranspose_eq_noiseAutocov (hφ : IsSummableMatrixSeq φ) :
    (∀ a b, Summable fun k : ℤ ↦ ‖noiseAutocovCoeff φ k a b‖) ∧
      ∀ lam : ℝ, causalMatrixSeries φ lam * (causalMatrixSeries φ lam)ᴴ =
        twoSidedMat (noiseAutocovCoeff φ) lam := by
  have hA := summable_causalNegCoeff hφ
  have hB : ∀ u b, Summable fun m : ℤ ↦ ‖(causalPosConjCoeff φ m)ᵀ u b‖ :=
    fun u b ↦ summable_causalPosConjCoeff hφ b u
  have ⟨hCs, hC⟩ := twoSidedMat_mul hA hB
  have hCeq : ∀ k : ℤ, twoSidedMatConv (causalNegCoeff φ)
      (fun m ↦ (causalPosConjCoeff φ m)ᵀ) k = noiseAutocovCoeff φ k := fun k ↦ by
    have hrow : ∀ a u b, Summable fun m : ℕ ↦
        ‖φ m a u‖ * ‖(if 0 ≤ (m : ℤ) + k then (φ ((m : ℤ) + k).toNat)ᴴ else 0) u b‖ := fun a u b ↦
      (((Equiv.neg ℤ).summable_iff.mpr ((scalar_twoSided_conv (hA a u) (hB u b)).1 k)
        ).comp_injective Int.ofNat_injective).congr fun m ↦ by
          simp only [Function.comp_apply, Equiv.neg_apply, Int.ofNat_eq_natCast, norm_mul,
            causalNegCoeff, causalPosConjCoeff, Matrix.transpose_apply, sub_neg_eq_add,
            show -(m : ℤ) ≤ 0 by omega, ↓reduceIte, neg_neg, Int.toNat_natCast, add_comm k (m : ℤ)]
          by_cases hm : 0 ≤ (m : ℤ) + k <;> simp [hm, Matrix.conjTranspose_apply]
    ext a b; rw [noiseAutocovCoeff_def, show (∑' m : ℕ, if 0 ≤ (m : ℤ) + k then
        φ m * (φ ((m : ℤ) + k).toNat)ᴴ else 0) = ∑' m : ℕ, φ m *
        (if 0 ≤ (m : ℤ) + k then (φ ((m : ℤ) + k).toNat)ᴴ else 0) from
      tsum_congr fun _ ↦ by split_ifs <;> simp, matrix_tsum_mul_entry hrow a b]
    simp only [twoSidedMatConv, Matrix.of_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [causalNegCoeff_tsum_mul]; exact tsum_congr fun m ↦ by
      simp only [causalPosConjCoeff, Matrix.transpose_apply, sub_neg_eq_add, add_comm k (m : ℤ)]
      by_cases hm : 0 ≤ (m : ℤ) + k <;> simp [hm, Matrix.conjTranspose_apply]
  exact ⟨fun a b ↦ (hCs a b).congr fun _ ↦ by rw [hCeq], fun lam ↦ by
    rw [causalMatrixSeries_conjTranspose_eq_twoSided hφ, causalMatrixSeries_eq_twoSided hφ, hC]
    exact congrArg (fun M ↦ twoSidedMat M lam) (funext hCeq)⟩
/-- Two-sided Toeplitz symbol sequence $z(k) = \sum_{l=0}^{\infty} \overline{\psi(l)}
\overline{g(l - k)}$ representing $\mathbf{Z}_{\overline{\mu}}$. -/
noncomputable def zSeq (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ)
    (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (k : ℤ) : Matrix (Fin q) (Fin T) ℂ :=
  ∑' l : ℕ, (ψ l).map star * (noiseAutocovCoeff φ ((l : ℤ) - k)).map star
lemma zSeq_def (ψ : ℕ → Matrix (Fin q) (Fin T) ℂ) (φ : ℕ → Matrix (Fin T) (Fin q') ℂ) (k : ℤ) :
    zSeq ψ φ k = ∑' l : ℕ, (ψ l).map star * (noiseAutocovCoeff φ ((l : ℤ) - k)).map star :=
  by rfl
lemma psi_conj_mul_g_conj_eq_zSeq_series (hψ : IsSummableMatrixSeq ψ)
    (hφ : IsSummableMatrixSeq φ) :
    (∀ a b, Summable fun k : ℤ ↦ ‖zSeq ψ φ k a b‖) ∧
      (∀ k j, blockZ ψ φ k j = zSeq ψ φ ((k : ℤ) - (j : ℤ))) ∧
      ∀ lam : ℝ, (causalMatrixSeries ψ lam).map star *
          (causalMatrixSeries φ lam * (causalMatrixSeries φ lam)ᴴ).map star =
        twoSidedMat (zSeq ψ φ) lam := by
  have ⟨hg_sum, hg_ser⟩ := causalMatrixSeries_mul_conjTranspose_eq_noiseAutocov hφ
  have hA := summable_causalPosConjCoeff hψ
  let B : ℤ → Matrix (Fin T) (Fin T) ℂ := fun m ↦ (noiseAutocovCoeff φ (-m)).map star
  have hB : ∀ u b, Summable fun m : ℤ ↦ ‖B m u b‖ :=
    fun u b ↦ ((Equiv.neg ℤ).summable_iff.mpr (hg_sum u b)).congr fun _ ↦ by simp [B]
  have ⟨hCs, hC⟩ := twoSidedMat_mul hA hB
  have hzeq : ∀ k : ℤ, twoSidedMatConv (causalPosConjCoeff ψ) B k = zSeq ψ φ k := fun k ↦ by
    ext a b; rw [zSeq, matrix_tsum_mul_entry (fun a u b ↦
      (((scalar_twoSided_conv (hA a u) (hB u b)).1 k).comp_injective Int.ofNat_injective).congr
        fun _ ↦ by simp [causalPosConjCoeff, B, neg_sub]) a b]
    simp only [twoSidedMatConv, Matrix.of_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [causalPosConjCoeff_tsum_mul]; exact tsum_congr fun _ ↦ by simp [B, neg_sub]
  have hbz : ∀ k j, blockZ ψ φ k j = zSeq ψ φ ((k : ℤ) - (j : ℤ)) := fun k j ↦ by
    rw [blockZ_apply, zSeq, ← tsum_ite_le j fun m ↦
      (ψ m).map star * (noiseAutocovCoeff φ ((m : ℤ) - ((k : ℤ) - (j : ℤ)))).map star]
    exact tsum_congr fun l ↦ by
      by_cases hjl : j ≤ l
      · simp only [hjl, ↓reduceIte,
          show ((l - j : ℕ) : ℤ) - ((k : ℤ) - (j : ℤ)) = (l : ℤ) - k by omega]
      · simp [hjl]
  exact ⟨fun a b ↦ (hCs a b).congr fun _ ↦ by rw [hzeq], hbz, fun lam ↦ by
    rw [causalMatrixSeries_conj_eq_twoSided hψ, hg_ser lam, twoSidedMat_conj, hC]
    exact congrArg (fun M ↦ twoSidedMat M lam) (funext hzeq)⟩

/-- Factorization $\mathbf{T}_{\overline{\mu}} =
\Psi_{\overline{\mu}}^{\top} \mathbf{Z}_{\overline{\mu}}$ of the noise-cross Fourier operator. -/
theorem fourierT_eq_blockMatMul_lowerBlockToeplitz_blockZ (hψ : IsCanonicalFactorInv d s' μ f g ψ)
    (hφ : IsCanonicalFactorNoise g φ) (i j : ℕ) : fourierT d s' μ f g i j =
      blockMatMul (blockTranspose (lowerBlockToeplitz ψ)) (blockZ ψ φ) i j := by
  have ⟨hz_sum, hbz, hz_ser⟩ := psi_conj_mul_g_conj_eq_zSeq_series hψ.1 hφ.1
  rw [fourierT_def, fourier_matrix_causal_twoSided hψ.1 hz_sum
    (((isCanonicalFactorInv_transpose hψ).and hφ.2).mono fun lam ⟨htr, hg⟩ ↦ by
      rw [Matrix.transpose_mul, ← Matrix.smul_mul, htr, hg,
        transpose_eq_map_star_of_isHermitian (Matrix.isHermitian_mul_conjTranspose_self _),
        Matrix.mul_assoc, hz_ser lam]) i j, blockMatMul_apply, blockMatMul_apply]
  exact tsum_congr fun l ↦ by rw [hbz l j]

/-- Operator cancellation identity
$(\overline{\Theta}_{\overline{\mu}}\Theta_{\overline{\mu}}^{\top})\mathbf{T}_{\overline{\mu}} =
\overline{\Theta}_{\overline{\mu}}\mathbf{Z}_{\overline{\mu}}$. -/
theorem blockMatMul_fourierPInv_fourierT (hψ : IsCanonicalFactorInv d s' μ f g ψ)
    (hθ : IsSummableMatrixSeq θ) (hφ : IsCanonicalFactorNoise g φ)
    (hinv : IsLeftInverseFactor ψ θ) (i j : ℕ) :
    blockMatMul
        (blockMatMul (blockConj (lowerBlockToeplitz θ)) (blockTranspose (lowerBlockToeplitz θ)))
        (fourierT d s' μ f g) i j =
      blockMatMul (blockConj (lowerBlockToeplitz θ)) (blockZ ψ φ) i j := by
  have ⟨hz_sum, hbz, _⟩ := psi_conj_mul_g_conj_eq_zSeq_series hψ.1 hφ.1
  have hZbd : ∀ u b, ∃ C, 0 ≤ C ∧ ∀ p l, ‖blockZ ψ φ p l u b‖ ≤ C := fun u b ↦
    ⟨∑' n : ℤ, ‖zSeq ψ φ n u b‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun p l ↦ by
      rw [hbz]; exact Summable.le_tsum (hz_sum u b) _ fun _ _ ↦ norm_nonneg _⟩
  have hTeq : fourierT d s' μ f g =
      blockMatMul (blockTranspose (lowerBlockToeplitz ψ)) (blockZ ψ φ) :=
    funext fun k ↦ funext fun l ↦ fourierT_eq_blockMatMul_lowerBlockToeplitz_blockZ hψ hφ k l
  have hTbd := blockMatMul_entry_bound (rowSum_transpose_lower hψ.1) hZbd
  rw [hTeq, blockMatMul_assoc_rowSum_bd
      (fun a u ↦ let ⟨_, _, h⟩ := rowSum_conj_lower hθ a u; (h i).1) (rowSum_transpose_lower hθ)
      (fun v b ↦ let ⟨C, hC0, hC⟩ := hTbd v b; ⟨C, hC0, fun p ↦ hC p j⟩),
    blockMatMul_apply, blockMatMul_apply]
  refine tsum_congr fun k ↦ congrArg _ ?_
  rw [← blockMatMul_assoc_rowSum_bd
      (fun a u ↦ let ⟨_, _, h⟩ := rowSum_transpose_lower hθ a u; (h k).1)
      (rowSum_transpose_lower hψ.1)
      (fun v b ↦ let ⟨C, hC0, hC⟩ := hZbd v b; ⟨C, hC0, fun p ↦ hC p j⟩),
    blockMatMul_apply, tsum_eq_single k fun _ hpk ↦ by
      rw [blockMatMul_lowerTranspose_delta hψ.1 hθ hinv]; simp [Ne.symm hpk],
    blockMatMul_lowerTranspose_delta hψ.1 hθ hinv]; simp

/-- Vector form of the operator cancellation identity:
$(\mathbf{P}_{\overline{\mu}}^{-1}\mathbf{T}_{\overline{\mu}}\mathbf{x})_i =
(\overline{\Theta}_{\overline{\mu}}(\mathbf{Z}_{\overline{\mu}}\mathbf{x}))_i$. -/
theorem blockMulVec_fourierPInv_fourierT (hψ : IsCanonicalFactorInv d s' μ f g ψ)
    (hθ : IsSummableMatrixSeq θ) (hφ : IsCanonicalFactorNoise g φ)
    (hinv : IsLeftInverseFactor ψ θ) (hx : ∀ b : Fin T, Summable fun j : ℕ ↦ ‖x j b‖) (i : ℕ) :
    blockMulVec (blockMatMul (blockMatMul (blockConj (lowerBlockToeplitz θ))
        (blockTranspose (lowerBlockToeplitz θ))) (fourierT d s' μ f g)) x i =
      blockMulVec (blockConj (lowerBlockToeplitz θ)) (blockMulVec (blockZ ψ φ) x) i := by
  have ⟨hz_sum, hbz, _⟩ := psi_conj_mul_g_conj_eq_zSeq_series hψ.1 hφ.1
  rw [show blockMulVec _ x i = blockMulVec (blockMatMul (blockConj (lowerBlockToeplitz θ))
      (blockZ ψ φ)) x i from tsum_congr fun j ↦ by
        rw [blockMatMul_fourierPInv_fourierT hψ hθ hφ hinv i j]]
  exact blockMulVec_lowerTri_mul (fun _ hl ↦ by simp [not_le.mpr hl]) fun l a u ↦
    summable_norm_mul_left (hx u) fun j ↦ by
      rw [hbz l j]; exact Summable.le_tsum (hz_sum a u) _ fun _ _ ↦ norm_nonneg _
end
end BlockToeplitzOperators


end Papers.arxiv_2511_04905
