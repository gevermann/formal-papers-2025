module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16813.BergmanCusp
public import Papers.arxiv_2508_16813.LpConcentration

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.NumberTheory.Automorphic.HyperbolicLattice.ModularGroupCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Statement Comparisons and Gamma-Ratio Asymptotics

Concrete witnesses comparing two intermediate formulas in `arXiv:2508.16813v1` with their sharp
forms, together with Stirling bounds bridging the half-integer and exact $L^p$ moment factors:

1. **Parabolic remainder at `z = 2i ∈ ModularGroup.fd`**: isolating $\pm S$ along $k = 4 m$ at
$z = 2i$ gives remainder
   $\ge (4 / 5)^{4 m}$, refuting $O((1 + y / 3)^{-k + 5})$ (repaired to $(1 + y / 8)^{-k + 5}$).
2. **Spherical cap tail and $L^2$ Parseval comparison**: at $N = 2$,
   $\theta = \pi / 3$, the cap tail is $3 / 4 \ne \sqrt{3} / 2$, and at $k = 24$, $p = 2$ on
   `ModularGroup.fd`, Parseval gives $1 \ne \sqrt{4 / 3}$ ($2 N - 3 \mapsto 2 N - 2$).
3. **Stirling bounds and $O(1 / \sqrt{N})$ Gamma-factor equivalence**: $\asymp \sqrt{p}$ bounds
for `exactGammaFactor` and
   $|sourceGammaFactor N p - exactGammaFactor N p| \le 3 / \sqrt{N}$ for $N \ge 1, p \ge 2$.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_16813

open Complex MeasureTheory Metric ProbabilityTheory Real Set
open UpperHalfPlane hiding I
open PaperLib
open scoped ComplexConjugate MatrixGroups ModularForm Topology

/-! ### 1. Parabolic Remainder Comparison at `z = 2i ∈ ModularGroup.fd` -/

/-- The point $2i$ in the upper half-plane $\mathbb{H}$. -/
def twoI : ℍ := ⟨⟨0, 2⟩, by norm_num⟩

/-- Unfolding lemma for `twoI`. -/
theorem twoI_def : twoI = ⟨⟨0, 2⟩, by norm_num⟩ := by rfl

@[simp, grind =] theorem twoI_re : twoI.re = 0 := by rfl
@[simp, grind =] theorem twoI_im : twoI.im = 2 := by rfl
theorem twoI_coe : (twoI : ℂ) = 2 * Complex.I := by apply Complex.ext <;> simp [twoI_def]

/-- The point `twoI` lies in the standard modular fundamental domain `ModularGroup.fd`. -/
theorem twoI_mem_fd : twoI ∈ ModularGroup.fd :=
  ⟨by rw [Complex.normSq_apply]; simp [twoI_def]; norm_num, by simp [twoI_def]⟩

private lemma sl2z_parabolic_cases {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) :
    γ = ModularGroup.T ^ (γ 0 1) ∨ γ = -(ModularGroup.T ^ (-γ 0 1)) := by
  have hdet := γ.det_coe; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, ha, hd]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, ha, hd]

private lemma tsum_parabolic_eq_gamma {k : ℕ} (hk_even : Even k) (hk : 4 ≤ k) (z : ℍ) :
    (∑' γ : SL(2, ℤ), if γ 1 0 = 0 then CuspForm.normBergmanFactor γ z z ^ k else 0) =
      (((2 * (4 * Real.pi * z.im) ^ k / Real.Gamma k) *
        ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im) : ℝ) : ℂ) := by
  let f_par : SL(2, ℤ) → ℂ := fun γ ↦ if γ 1 0 = 0 then CuspForm.normBergmanFactor γ z z ^ k else 0
  let g : ℤ ⊕ ℤ → SL(2, ℤ) := Sum.elim (ModularGroup.T ^ ·) (fun n ↦ -(ModularGroup.T ^ n))
  have hg_inj : Function.Injective g := by
    rintro (m | m) (n | n) h
    · simpa [g, ModularGroup.coe_T_zpow] using congrArg (fun γ : SL(2, ℤ) ↦ γ 0 1) h
    · exfalso; simpa [g, ModularGroup.coe_T_zpow] using congrArg (fun γ : SL(2, ℤ) ↦ γ 0 0) h
    · exfalso; simpa [g, ModularGroup.coe_T_zpow] using congrArg (fun γ : SL(2, ℤ) ↦ γ 0 0) h
    · have h1 := congrArg (fun γ : SL(2, ℤ) ↦ γ 0 1) h
      simp only [g, Sum.elim_inr, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_inj] at h1
      exact congrArg Sum.inr h1
  have hsupp : Function.support f_par ⊆ Set.range g := fun γ hγ ↦ by
    have hc : γ 1 0 = 0 := by by_contra hc; exact hγ (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    exact (sl2z_parabolic_cases hc).elim (fun h ↦ ⟨Sum.inl (γ 0 1), h.symm⟩)
      fun h ↦ ⟨Sum.inr (-γ 0 1), h.symm⟩
  obtain ⟨hsumm_z, _, hpoisson⟩ := poisson_gamma_tsum_identity (by omega : 3 ≤ k) z.im_pos
  have hT (n : ℤ) : CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k =
      (1 + Complex.I * ((-n : ℤ) : ℂ) / (2 * (z.im : ℂ))) ^ (-(k : ℤ)) := by
    rw [CuspForm.normBergmanFactor_parabolic, Int.cast_neg, mul_neg, neg_div, ← sub_eq_add_neg,
      zpow_neg, zpow_natCast, inv_pow]
  have hsum_inl : Summable (fun n : ℤ ↦ CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k) :=
    ((Equiv.neg ℤ).summable_iff.mpr hsumm_z).congr fun n ↦ (hT n).symm
  have hinr (n : ℤ) : CuspForm.normBergmanFactor (-(ModularGroup.T ^ n)) z z ^ k =
      CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k := by
    rw [CuspForm.normBergmanFactor_neg, hk_even.neg_pow]
  let g_elim : ℤ ⊕ ℤ → ℂ := Sum.elim
    (fun n ↦ CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k)
    (fun n ↦ CuspForm.normBergmanFactor (-(ModularGroup.T ^ n)) z z ^ k)
  have hfg : (fun s : ℤ ⊕ ℤ ↦ f_par (g s)) = g_elim := by
    ext (n | n) <;> simp [f_par, g, g_elim, ModularGroup.coe_T_zpow]
  have hT_eq : (∑' n : ℤ, CuspForm.normBergmanFactor (ModularGroup.T ^ n) z z ^ k) =
      ∑' n : ℤ, (1 + Complex.I * (n : ℂ) / (2 * (z.im : ℂ))) ^ (-(k : ℤ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun n ↦ by simpa only [Equiv.neg_apply, neg_neg] using hT (-n)
  have hnat_c : (∑' m : ℕ, ((m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im) : ℂ)) =
      ((∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun m ↦ by push_cast; rfl
  have hG_eq : Real.Gamma (k : ℝ) = (Nat.factorial (k - 1) : ℝ) := by
    rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
  set S₁ : ℂ := ∑' n : ℤ, (1 + Complex.I * (n : ℂ) / (2 * (z.im : ℂ))) ^ (-(k : ℤ))
  set S₂ : ℝ := ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)
  have hsolve : S₁ = ((4 * (Real.pi : ℂ) * (z.im : ℂ)) ^ k / (Nat.factorial (k - 1) : ℂ)) * S₂ := by
    rw [← hpoisson.trans hnat_c, ← mul_assoc,
      div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      div_self (pow_ne_zero _ (by exact_mod_cast (show 0 < 4 * Real.pi * z.im by positivity).ne')),
      one_mul]
  change ∑' γ : SL(2, ℤ), f_par γ = (((2 * (4 * Real.pi * z.im) ^ k / Real.Gamma k) * S₂ : ℝ) : ℂ)
  rw [hG_eq, ← hg_inj.tsum_eq hsupp, hfg,
    Summable.tsum_sum (f := g_elim) hsum_inl (hsum_inl.congr fun n ↦ (hinr n).symm)]
  dsimp only [g_elim, Sum.elim_inl, Sum.elim_inr]
  rw [tsum_congr hinr, ← two_mul, hT_eq, hsolve]; push_cast; ring

private lemma entry_S :
    (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 ∧ (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 ∧
      (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 ∧ (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by decide

private lemma S_ne_neg_S : (ModularGroup.S : SL(2, ℤ)) ≠ -ModularGroup.S := fun h ↦ by
  simpa [entry_S.2.2.1] using congrArg (fun γ : SL(2, ℤ) ↦ γ 1 0) h

private lemma normBergmanFactor_S_twoI :
    CuspForm.normBergmanFactor ModularGroup.S twoI twoI = -((4 / 5 : ℂ) * Complex.I) := by
  have hS_smul : ((ModularGroup.S • twoI : ℍ) : ℂ) = -(twoI : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp
  rw [CuspForm.normBergmanFactor_def, CuspForm.bergmanFactor_def, UpperHalfPlane.coe_J_smul,
    hS_smul, ModularGroup.denom_apply, entry_S.2.2.1, entry_S.2.2.2, twoI_im, twoI_coe,
    Real.sqrt_mul_self zero_le_two]
  simp only [Complex.ofReal_ofNat, Int.cast_one, Int.cast_zero, one_mul, add_zero, map_mul,
    Complex.conj_ofNat, Complex.conj_I, mul_neg, neg_neg]
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private lemma normBergmanFactor_S_pow_four_mul_re (m : ℕ) :
    (CuspForm.normBergmanFactor ModularGroup.S twoI twoI ^ (4 * m)).re = (4 / 5 : ℝ) ^ (4 * m) ∧
      (CuspForm.normBergmanFactor (-ModularGroup.S) twoI twoI ^ (4 * m)).re =
        (4 / 5 : ℝ) ^ (4 * m) := by
  have h1 : CuspForm.normBergmanFactor ModularGroup.S twoI twoI ^ (4 * m) =
      (((4 / 5 : ℝ) ^ (4 * m) : ℝ) : ℂ) := by
    rw [normBergmanFactor_S_twoI, pow_mul, show (-((4 / 5 : ℂ) * Complex.I)) ^ 4 = (4 / 5 : ℂ) ^ 4
      by rw [neg_pow, mul_pow, Complex.I_pow_four]; norm_num, ← pow_mul]; push_cast; rfl
  have h2 : CuspForm.normBergmanFactor (-ModularGroup.S) twoI twoI ^ (4 * m) =
      (((4 / 5 : ℝ) ^ (4 * m) : ℝ) : ℂ) := by
    rw [CuspForm.normBergmanFactor_neg, Even.neg_pow ⟨2 * m, by omega⟩, h1]
  rw [h1, h2, Complex.ofReal_re]; exact ⟨rfl, rfl⟩

private lemma one_add_hypInvariant_twoI_ge_seven_quarters {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0)
    (hS : γ ≠ ModularGroup.S) (hnS : γ ≠ -ModularGroup.S) :
    (7 / 4 : ℝ) ≤ 1 + UpperHalfPlane.hypInvariant twoI (γ • twoI) := by
  have hquad := UpperHalfPlane.four_mul_hypInvariant_sl2z_smul_add_two twoI γ
  simp only [twoI_re, twoI_im, mul_zero, zero_pow two_ne_zero, sub_zero, zero_add] at hquad
  have h16 : 16 * (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI)) =
      ((4 * γ 0 0 ^ 2 + γ 0 1 ^ 2 + 16 * γ 1 0 ^ 2 + 4 * γ 1 1 ^ 2 + 8 : ℤ) : ℝ) := by
    push_cast; linarith
  suffices hint : (28 : ℤ) ≤ 4 * γ 0 0 ^ 2 + γ 0 1 ^ 2 + 16 * γ 1 0 ^ 2 + 4 * γ 1 1 ^ 2 + 8 by
    linarith [show (28 : ℝ) ≤ 16 * (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI)) by
      rw [h16]; exact_mod_cast hint]
  have hdet := γ.det_coe; rw [Matrix.det_fin_two] at hdet
  have hc_sq : 1 ≤ γ 1 0 ^ 2 := by nlinarith [Int.one_le_abs hc, sq_abs (γ 1 0)]
  by_cases had : γ 0 0 = 0 ∧ γ 1 1 = 0
  · obtain ⟨ha0, hd0⟩ := had; rw [ha0, hd0, zero_mul, zero_sub] at hdet
    have hbc : γ 0 1 * γ 1 0 = -1 := by omega
    have hb_ne : γ 0 1 ≠ 0 := fun hb0 ↦ by rw [hb0, zero_mul] at hbc; omega
    have hc_sq1 : γ 1 0 ^ 2 = 1 := by
      nlinarith [Int.one_le_abs hb_ne, sq_abs (γ 0 1),
        show γ 0 1 ^ 2 * γ 1 0 ^ 2 = 1 by rw [← mul_pow, hbc]; norm_num]
    rcases sq_eq_one_iff.mp hc_sq1 with hc_1 | hc_m1
    · have hb_m1 : γ 0 1 = -1 := by rw [hc_1] at hbc; omega
      exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb_m1, hc_1, hd0]) hS
    · have hb_1 : γ 0 1 = 1 := by rw [hc_m1] at hbc; omega
      exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb_1, hc_m1, hd0]) hnS
  · rcases ne_or_eq (γ 0 0) 0 with ha | ha
    · nlinarith [Int.one_le_abs ha, sq_abs (γ 0 0), sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)]
    · nlinarith [Int.one_le_abs (fun hd ↦ had ⟨ha, hd⟩), sq_abs (γ 1 1), sq_nonneg (γ 0 0),
        sq_nonneg (γ 0 1)]

private lemma nonparabolic_diff_twoI_ge {m : ℕ} (hm : 41000 ≤ m) :
    (4 / 5 : ℝ) ^ (4 * m) ≤
      |(CuspForm.normBergmanKernel (4 * m) twoI twoI).re -
        (2 * (4 * Real.pi * twoI.im) ^ (4 * m) / Real.Gamma ((4 * m : ℕ) : ℝ)) *
          ∑' n : ℕ, (n : ℝ) ^ (4 * m - 1) * Real.exp (-4 * Real.pi * n * twoI.im)| := by
  have hk3 : 3 ≤ 4 * m := by omega
  let f : SL(2, ℤ) → ℂ := fun γ ↦ CuspForm.normBergmanFactor γ twoI twoI ^ (4 * m)
  have hsum_all : Summable f := CuspForm.summable_normBergmanFactor_pow hk3 twoI twoI
  let f_par : SL(2, ℤ) → ℂ := fun γ ↦ if γ 1 0 = 0 then f γ else 0
  let f_S : SL(2, ℤ) → ℂ := fun γ ↦ if γ = ModularGroup.S ∨ γ = -ModularGroup.S then f γ else 0
  let f_rem : SL(2, ℤ) → ℂ := fun γ ↦
    if γ 1 0 = 0 ∨ γ = ModularGroup.S ∨ γ = -ModularGroup.S then 0 else f γ
  have hsum_par : Summable f_par := hsum_all.norm.of_norm_bounded fun γ ↦ by
    dsimp only [f_par]; split_ifs <;> [exact le_rfl; simp]
  have hsupp_S : ∀ γ ∉ ({ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)), f_S γ = 0 :=
    fun γ hγ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hγ)
  have hsum_S : Summable f_S := summable_of_ne_finset_zero hsupp_S
  have hsum_rem : Summable f_rem := hsum_all.norm.of_norm_bounded fun γ ↦ by
    dsimp only [f_rem]; split_ifs <;> [simp; exact le_rfl]
  have htsum_eq : CuspForm.normBergmanKernel (4 * m) twoI twoI - ∑' γ, f_par γ =
      (∑' γ, f_S γ) + ∑' γ, f_rem γ := by
    rw [CuspForm.normBergmanKernel_eq_tsum_normBergmanFactor hk3]; change (∑' γ, f γ) - _ = _
    have hf_split (γ : SL(2, ℤ)) : f γ = f_par γ + (f_S γ + f_rem γ) := by
      dsimp only [f_par, f_S, f_rem]; by_cases hc : γ 1 0 = 0
      · have hnotS : ¬(γ = ModularGroup.S ∨ γ = -ModularGroup.S) := by
          rintro (rfl | rfl) <;> simp [entry_S.2.2.1] at hc
        simp [hc, hnotS]
      · by_cases hpm : γ = ModularGroup.S ∨ γ = -ModularGroup.S <;> simp [hc, hpm]
    simp_rw [hf_split]
    rw [hsum_par.tsum_add (hsum_S.add hsum_rem), hsum_S.tsum_add hsum_rem, add_sub_cancel_left]
  have hS_val : (∑' γ, f_S γ).re = 2 * (4 / 5 : ℝ) ^ (4 * m) := by
    rw [tsum_eq_sum hsupp_S, Finset.sum_pair S_ne_neg_S]; dsimp only [f_S, f]
    simp only [true_or, or_true, ↓reduceIte, Complex.add_re,
      (normBergmanFactor_S_pow_four_mul_re m).1, (normBergmanFactor_S_pow_four_mul_re m).2]; ring
  have hrem_term (γ : SL(2, ℤ)) : ‖f_rem γ‖ ≤
      (4 / 7 : ℝ) ^ (2 * m - 2) * (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI))⁻¹ ^ 2 := by
    dsimp only [f_rem, f]; split_ifs with hcond
    · rw [norm_zero]; positivity
    · push Not at hcond; obtain ⟨hc, hS, hnS⟩ := hcond
      have hu := one_add_hypInvariant_twoI_ge_seven_quarters hc hS hnS
      have hu_pos : 0 < 1 + UpperHalfPlane.hypInvariant twoI (γ • twoI) := by linarith
      have hsplit : (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI)) ^
            (-(1 / 2 : ℝ) * ((4 * m : ℕ) : ℝ)) =
          (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI)) ^ (-((2 * m - 2 : ℕ) : ℝ)) *
            (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI))⁻¹ ^ 2 := by
        rw [show -(1 / 2 : ℝ) * ((4 * m : ℕ) : ℝ) = -((2 * m - 2 : ℕ) : ℝ) + -((2 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring, Real.rpow_add hu_pos]
        congr 1; rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast, inv_pow]
      rw [norm_pow, CuspForm.norm_normBergmanFactor, ← Real.rpow_natCast,
        ← Real.rpow_mul hu_pos.le, hsplit]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (by norm_num) hu
        (neg_nonpos.mpr (Nat.cast_nonneg _))).trans_eq
        (by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]; norm_num)) (sq_nonneg _)
  have hsum_2 : Summable fun γ : SL(2, ℤ) ↦
      (1 + UpperHalfPlane.hypInvariant twoI (γ • twoI))⁻¹ ^ 2 :=
    (ModularGroup.summable_one_add_hypInvariant_rpow twoI twoI (by norm_num : (1 : ℝ) < 2)).congr
      fun γ ↦ by
        have hp : 0 < 1 + UpperHalfPlane.hypInvariant twoI (γ • twoI) := by
          linarith [UpperHalfPlane.hypInvariant_nonneg twoI (γ • twoI)]
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le,
          Real.rpow_natCast, inv_pow]
  have hz_sqrt3 : Real.sqrt 3 / 2 ≤ twoI.im := by
    rw [twoI_im]
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
  have hrem_norm : ‖∑' γ, f_rem γ‖ ≤ 3200 * (4 / 7 : ℝ) ^ (2 * m - 2) :=
    (norm_tsum_le_tsum_norm hsum_rem.norm).trans
      ((hsum_rem.norm.tsum_le_tsum hrem_term (hsum_2.mul_left _)).trans
        (tsum_mul_left.trans_le ((mul_le_mul_of_nonneg_left
          (ModularGroup.tsum_one_add_hypInvariant_sq_inv_le hz_sqrt3)
          (by positivity : 0 ≤ (4 / 7 : ℝ) ^ (2 * m - 2))).trans_eq (by rw [twoI_im]; ring))))
  have hrem_small : 3200 * (4 / 7 : ℝ) ^ (2 * m - 2) ≤ (4 / 5 : ℝ) ^ (4 * m) := by
    have hbern : (9800 : ℝ) ≤ (28 / 25 : ℝ) ^ (2 * m) := by
      have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3 / 25) (2 * m)
      have hm_r : (82000 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 82000 ≤ 2 * m)
      rw [show (28 / 25 : ℝ) = 1 + 3 / 25 by norm_num]; linarith
    have hpow_id : (4 / 7 : ℝ) ^ (2 * m - 2) * (28 / 25 : ℝ) ^ (2 * m) =
        (49 / 16 : ℝ) * (4 / 5 : ℝ) ^ (4 * m) := by
      calc (4 / 7 : ℝ) ^ (2 * m - 2) * (28 / 25 : ℝ) ^ (2 * m)
          = (49 / 16 : ℝ) * ((4 / 7 : ℝ) ^ (2 * m - 2) * (4 / 7 : ℝ) ^ 2) *
              (28 / 25 : ℝ) ^ (2 * m) := by ring
        _ = (49 / 16 : ℝ) * (4 / 5 : ℝ) ^ (4 * m) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * m), mul_assoc, ← mul_pow,
              show (4 / 7 : ℝ) * (28 / 25) = (4 / 5 : ℝ) ^ 2 by norm_num, ← pow_mul,
              show 2 * (2 * m) = 4 * m by ring]
    linarith [mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ (4 / 7 : ℝ) ^ (2 * m - 2))]
  have hre_diff := congrArg Complex.re htsum_eq
  rw [tsum_parabolic_eq_gamma ⟨2 * m, by omega⟩ (by omega) twoI, Complex.sub_re, Complex.ofReal_re,
    Complex.add_re] at hre_diff
  have hre_rem : -((4 / 5 : ℝ) ^ (4 * m)) ≤ (∑' γ, f_rem γ).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (hrem_norm.trans hrem_small))).1
  exact (by linarith [hre_diff, hS_val, hre_rem] : (4 / 5 : ℝ) ^ (4 * m) ≤ _).trans (le_abs_self _)

/-- At `z = twoI` ($\mathrm{Im}\, z = 2$, $z \in \mathcal{D}$), the parabolic Fourier approximation
of $R_k(z, z)$ does not satisfy an $O((1 + \mathrm{Im}\, z / 3)^{-k + 5})$ error bound. -/
theorem not_lem_transform_unrepaired_at_twoI :
    ¬ ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k →
      |(CuspForm.normBergmanKernel k twoI twoI).re -
        (2 * (4 * Real.pi * twoI.im) ^ k / Real.Gamma k) *
          ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * twoI.im)| ≤
        C * (1 + twoI.im / 3) ^ (-(k : ℝ) + 5) := by
  rintro ⟨C, _, hbd⟩
  let n₀ : ℕ := ⌊C * (5 / 3 : ℝ) ^ 5⌋₊
  let m : ℕ := max 41000 (n₀ + 1)
  have hm_ge_n : ((n₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 41000 (n₀ + 1))
  rw [Nat.cast_add, Nat.cast_one] at hm_ge_n
  have hmC : C * (5 / 3 : ℝ) ^ 5 < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le hm_ge_n
  have hlo := nonparabolic_diff_twoI_ge (le_max_left _ _ : 41000 ≤ m)
  have hhi := hbd (k := 4 * m) ⟨2 * m, by omega⟩ (by omega)
  rw [twoI_im, show (1 + (2 : ℝ) / 3) = 5 / 3 by norm_num,
    show -((4 * m : ℕ) : ℝ) + 5 = ((5 : ℕ) : ℝ) + -((4 * m : ℕ) : ℝ) by norm_num; ring,
    Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, ← inv_pow, show ((5 / 3 : ℝ)⁻¹) = 3 / 5 by norm_num] at hhi
  have h43 : (4 / 3 : ℝ) ^ (4 * m) ≤ C * (5 / 3 : ℝ) ^ 5 := by
    have hmul := mul_le_mul_of_nonneg_right (hlo.trans hhi)
      (by positivity : 0 ≤ (5 / 3 : ℝ) ^ (4 * m))
    rwa [show (4 / 5 : ℝ) ^ (4 * m) * (5 / 3 : ℝ) ^ (4 * m) = (4 / 3 : ℝ) ^ (4 * m) by
        rw [← mul_pow]; norm_num,
      show C * ((5 / 3 : ℝ) ^ 5 * (3 / 5 : ℝ) ^ (4 * m)) * (5 / 3 : ℝ) ^ (4 * m) =
        C * (5 / 3 : ℝ) ^ 5 by rw [mul_assoc, mul_assoc, ← mul_pow]; norm_num] at hmul
  have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) (4 * m)
  rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at hbern
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  linarith [show ((4 * m : ℕ) : ℝ) * (1 / 3) = (4 / 3 : ℝ) * (m : ℝ) by push_cast; ring]

/-- Negation of the unrefined $(1 + \mathrm{Im}\, z / 3)^{-k + 5}$ remainder bound. -/
theorem not_lem_transform_unrepaired :
    ¬ ∃ C > 0, ∀ {k : ℕ}, Even k → 4 ≤ k → ∀ {z : ℍ}, 2 ≤ z.im →
      |(CuspForm.normBergmanKernel k z z).re -
        (2 * (4 * Real.pi * z.im) ^ k / Real.Gamma k) *
          ∑' m : ℕ, (m : ℝ) ^ (k - 1) * Real.exp (-4 * Real.pi * m * z.im)| ≤
        C * (1 + z.im / 3) ^ (-(k : ℝ) + 5) := fun ⟨C, hC, h⟩ ↦
  not_lem_transform_unrepaired_at_twoI ⟨C, hC, fun hk hk4 ↦ h hk hk4 (by simp)⟩

/-! ### 2. Complex Sphere Cap Tail (`N = 2, θ = π / 3`) and Cusp-Form `L²` Comparison (`k = 24`) -/

/-- Exact spherical-cap coordinate tail on $S_{\mathbb{C}}^3 \subset \mathbb{C}^2$ ($N = 2$) at
$\theta = \pi / 3$: $\mathbb{P}(|a_1| > \cos(\pi / 3)) = (\sin(\pi / 3))^2 = 3 / 4$. -/
theorem sphereProb_two_cos_pi_div_three_lt_norm_eq :
    (sphereProb 2).real
        {u : SphereSample 2 | Real.cos (Real.pi / 3) < ‖complexSphereSample u 0‖} =
      Real.sin (Real.pi / 3) ^ 2 := by
  simpa [Fintype.card_fin] using
    ProbabilityTheory.uniformSphereMeasure_cos_lt_norm_complexSphereSample (ι := Fin 2) 0
      (θ := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])

/-- At $N = 2$ ($2 N - 3 = 1 > 0$) and $\theta = \pi / 3$, the coordinate tail equals $3 / 4$ and
differs from $(\sin(\pi / 3))^{2 \cdot 2 - 3} = \sqrt{3} / 2$. -/
theorem sphereProb_two_cos_pi_div_three_lt_norm_ne_unrepaired :
    (sphereProb 2).real
        {u : SphereSample 2 | Real.cos (Real.pi / 3) < ‖complexSphereSample u 0‖} ≠
      Real.sin (Real.pi / 3) ^ (2 * 2 - 3) := by
  rw [sphereProb_two_cos_pi_div_three_lt_norm_eq, show 2 * 2 - 3 = 1 by omega, pow_one,
    Real.sin_pi_div_three]; intro heq
  have hlhs : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hlhs] at heq
  have hsq : ((3 / 4 : ℝ)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := congrArg (· ^ 2) heq
  rw [hlhs] at hsq; norm_num at hsq

/-- Negation of the exponent $2 N - 3$ formula for complex unit-sphere coordinate tails. -/
theorem not_sphereProb_cos_lt_norm_eq_sin_pow_two_mul_sub_three :
    ¬ ∀ (N : ℕ), 2 ≤ N → ∀ i₀ : Fin N, ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi / 2 →
      (sphereProb N).real {u : SphereSample N | Real.cos θ < ‖complexSphereSample u i₀‖} =
        Real.sin θ ^ (2 * N - 3) := fun h ↦
  sphereProb_two_cos_pi_div_three_lt_norm_ne_unrepaired
    (h 2 le_rfl 0 (by positivity) (by linarith [Real.pi_pos]))

/-- The space of level-one cusp forms of weight $24$ has complex dimension $2$. -/
@[simp] theorem dimCuspForm_24 : dimCuspForm 24 = 2 := by rw [dimCuspForm_eq ⟨12, rfl⟩]; decide

/-- Concrete weight-$24$ ($N_{24} = 2$), $p = 2$ counterexample on `ModularGroup.fd` to the
half-integer Gamma factor in the $L^p$ moment identity. -/
theorem not_lem_lpAsymp_unrepaired_at_24 :
    (∫ u, lpNormOn 2 ModularGroup.fd
        (normalizedRandomCuspForm 24 (peterssonBasis 24) u) ^ (2 : ℝ)
        ∂sphereProb (dimCuspForm 24)) ^ (1 / (2 : ℝ)) ≠
      lpNormOn 2 ModularGroup.fd
        (fun z ↦ (Real.sqrt (covarDiag 24 (peterssonBasis 24) z) : ℂ)) *
        Real.sqrt (dimCuspForm 24) *
        (Real.Gamma ((2 : ℝ) / 2 + 1) * Real.Gamma ((2 * (dimCuspForm 24 : ℝ) - 1) / 2) /
          Real.Gamma (((2 : ℝ) + 2 * (dimCuspForm 24 : ℝ) - 1) / 2)) ^ (1 / (2 : ℝ)) :=
  (lpAsymp_unrepaired_gamma_ne_at_two ⟨12, rfl⟩ (by norm_num) (by norm_num)
    (peterssonBasis_isPeterssonONB 24)).2.2

/-- Negation of the half-integer Gamma $L^p$ moment identity across even weights. -/
theorem not_lem_lpAsymp_unrepaired :
    ¬ ∀ {k : ℕ}, Even k → 1 ≤ dimCuspForm k →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B → ∀ {p : ℝ}, 1 ≤ p →
      ∀ {D' : Set ℍ}, MeasurableSet D' → D' ⊆ ModularGroup.fd →
        (∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ^ p
            ∂sphereProb (dimCuspForm k)) ^ (1 / p) =
          lpNormOn p D' (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) * Real.sqrt (dimCuspForm k) *
            (Real.Gamma (p / 2 + 1) * Real.Gamma ((2 * (dimCuspForm k : ℝ) - 1) / 2) /
              Real.Gamma ((p + 2 * (dimCuspForm k : ℝ) - 1) / 2)) ^ (1 / p) := fun h ↦
  not_lem_lpAsymp_unrepaired_at_24
    (h ⟨12, rfl⟩ (by simp) (peterssonBasis_isPeterssonONB 24) one_le_two
      ModularGroup.isClosed_fd.measurableSet Subset.rfl)

/-! ### 3. Stirling Bounds and $O(1 / \sqrt{N})$ Equivalence of the Gamma Factors -/

/-- Exact complex unit-sphere $L^p$ moment factor
$\sqrt{N} (\Gamma(p / 2 + 1) \Gamma(N) / \Gamma(p / 2 + N))^{1 / p}$. -/
def exactGammaFactor (N : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt N * (Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + (N : ℝ))) ^ (1 / p)

/-- Unfolding lemma for `exactGammaFactor`. -/
theorem exactGammaFactor_def : exactGammaFactor = fun (N : ℕ) (p : ℝ) ↦ Real.sqrt N *
    (Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + (N : ℝ))) ^ (1 / p) := by rfl

@[simp, grind =] theorem exactGammaFactor_apply (N : ℕ) (p : ℝ) : exactGammaFactor N p =
    Real.sqrt N *
      (Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + (N : ℝ))) ^ (1 / p) := by rfl

/-- Half-integer Gamma factor
$\sqrt{N} (\Gamma(p / 2 + 1) \Gamma((2 N - 1) / 2) / \Gamma((p + 2 N - 1) / 2))^{1 / p}$. -/
def sourceGammaFactor (N : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt N * (Real.Gamma (p / 2 + 1) * Real.Gamma ((2 * (N : ℝ) - 1) / 2) /
    Real.Gamma ((p + 2 * (N : ℝ) - 1) / 2)) ^ (1 / p)

/-- Unfolding lemma for `sourceGammaFactor`. -/
theorem sourceGammaFactor_def : sourceGammaFactor = fun (N : ℕ) (p : ℝ) ↦
    Real.sqrt N * (Real.Gamma (p / 2 + 1) * Real.Gamma ((2 * (N : ℝ) - 1) / 2) /
      Real.Gamma ((p + 2 * (N : ℝ) - 1) / 2)) ^ (1 / p) := by rfl

@[simp, grind =] theorem sourceGammaFactor_apply (N : ℕ) (p : ℝ) : sourceGammaFactor N p =
    Real.sqrt N * (Real.Gamma (p / 2 + 1) * Real.Gamma ((2 * (N : ℝ) - 1) / 2) /
      Real.Gamma ((p + 2 * (N : ℝ) - 1) / 2)) ^ (1 / p) := by rfl

/-- Positivity of `exactGammaFactor N p` for `1 ≤ N` and `0 < p`. -/
theorem exactGammaFactor_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    0 < exactGammaFactor N p := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [exactGammaFactor_apply]
  exact mul_pos (Real.sqrt_pos.mpr hN0) (Real.rpow_pos_of_pos
    (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hN0))
      (Real.Gamma_pos_of_pos (by positivity))) _)

/-- Positivity of `sourceGammaFactor N p` for `1 ≤ N` and `0 < p`. -/
theorem sourceGammaFactor_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    0 < sourceGammaFactor N p := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; rw [sourceGammaFactor_apply]
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.rpow_pos_of_pos
    (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))) _)

/-- Uniform upper bound `exactGammaFactor N p ≤ √N` for `1 ≤ N` and `0 < p`. -/
theorem exactGammaFactor_le_sqrt_nat_of_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    exactGammaFactor N p ≤ Real.sqrt N := by
  have hprod : ∀ m : ℕ, 1 ≤ m →
      Real.Gamma (p / 2 + 1) * Real.Gamma m ≤ Real.Gamma (p / 2 + (m : ℝ)) := by
    refine Nat.le_induction (by simp) fun m hm ih ↦ ?_
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    conv_lhs => rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hm0.ne']
    conv_rhs => rw [Nat.cast_add, Nat.cast_one,
      show p / 2 + ((m : ℝ) + 1) = (p / 2 + (m : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    exact (by ring : _ = (m : ℝ) * (Real.Gamma (p / 2 + 1) * Real.Gamma m)).trans_le
      (mul_le_mul (by linarith) ih (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos hm0).le) (by positivity))
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hGpN : 0 < Real.Gamma (p / 2 + (N : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  rw [exactGammaFactor_apply]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one
    (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos hN0).le) hGpN.le)
    ((div_le_one hGpN).mpr (hprod N hN)) (one_div_nonneg.mpr hp.le))

/-- For `1 ≤ N` and `1 ≤ p`, `exactGammaFactor N p ≤ √N`. -/
theorem exactGammaFactor_le_sqrt_nat {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p) :
    exactGammaFactor N p ≤ Real.sqrt N :=
  exactGammaFactor_le_sqrt_nat_of_pos hN (by linarith)

/-- Explicit Stirling upper bound `exactGammaFactor N p ≤ 3 * √p` for `1 ≤ N` and `2 ≤ p`. -/
theorem exactGammaFactor_le_three_mul_sqrt {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    exactGammaFactor N p ≤ 3 * Real.sqrt p := by
  have hp0 : 0 < p := by linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hG_nn : 0 ≤ Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + (N : ℝ)) :=
    div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos hN0).le) (Real.Gamma_pos_of_pos (by positivity)).le
  have hpow := Real.rpow_le_rpow hG_nn (Real.gamma_div_gamma_add_lt_two_mul_rpow hp0 hN1).le
    (one_div_nonneg.mpr hp0.le)
  rw [show 2 * ((N : ℝ) ^ (-p / 2) * Real.Gamma (p / 2 + 1)) =
      (N : ℝ) ^ (-p / 2) * (2 * Real.Gamma (p / 2 + 1)) by ring,
    Real.mul_rpow (Real.rpow_nonneg hN0.le _)
      (mul_nonneg zero_le_two (Real.Gamma_pos_of_pos (by positivity)).le),
    ← Real.rpow_mul hN0.le, show (-p / 2) * (1 / p) = -(1 / 2 : ℝ) by field_simp [hp0.ne'],
    Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow] at hpow
  rw [exactGammaFactor_apply]
  exact (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)).trans
    ((by rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hN0).ne', one_mul] :
      Real.sqrt N * ((Real.sqrt N)⁻¹ * (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p)) =
        (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p)).trans_le (rpow_two_mul_gamma_half_add_one_le hp))

/-- Uniform upper bound `exactGammaFactor N p ≪ √p` across all `1 ≤ N` and `2 ≤ p`. -/
theorem exactGammaFactor_le_mul_sqrt :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {p : ℝ}, 2 ≤ p → exactGammaFactor N p ≤ C * Real.sqrt p :=
  ⟨3, by norm_num, fun hN _ hp ↦ exactGammaFactor_le_three_mul_sqrt hN hp⟩

/-- Uniform lower bound `exactGammaFactor N p ≫ √p` across all `1 ≤ N` and `2 ≤ p ≤ 2 * N`. -/
theorem mul_sqrt_le_exactGammaFactor :
    ∃ c > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {p : ℝ}, 2 ≤ p → p ≤ 2 * (N : ℝ) →
      c * Real.sqrt p ≤ exactGammaFactor N p := by
  refine ⟨Real.exp (-1) / Real.sqrt (2 * Real.exp 1), by positivity, fun {N} hN {p} hp hpN ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hratio := (Real.exp_mul_rpow_lt_gamma_div_gamma_add (by linarith : 1 ≤ p) hN1).le
  have hexp_ge : Real.exp (-p) ≤
      Real.exp (-((p / 2) * (p / 2 - 1 / 2) / (N : ℝ) + 1 / (12 * ((N : ℝ) + p / 2)))) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (p / 2) * (p / 2 - 1 / 2) / (N : ℝ) ≤ p / 2 := by rw [div_le_iff₀ hN0]; nlinarith
    have h2 : 1 / (12 * ((N : ℝ) + p / 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hG_lo : (p / (2 * Real.exp 1)) ^ (p / 2) ≤ Real.Gamma (p / 2 + 1) := by
    have hst := Real.sqrt_two_pi_mul_rpow_le_Gamma (by positivity : 0 < p / 2 + 1)
    have hpref : 1 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (p / 2 + 1) * Real.exp (-1) := by
      have hsq : Real.exp 1 ^ 2 ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt (p / 2 + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [Real.exp_one_lt_d9, Real.pi_gt_three, Real.exp_pos 1]
      have hle : Real.exp 1 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (p / 2 + 1) := by
        nlinarith [Real.exp_pos 1,
          mul_nonneg (Real.sqrt_nonneg (2 * Real.pi)) (Real.sqrt_nonneg (p / 2 + 1))]
      exact (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
        (1 : ℝ) = Real.exp 1 * Real.exp (-1)).trans_le
        (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
    have hsplit : Real.sqrt (2 * Real.pi) * (p / 2 + 1) ^ (p / 2 + 1 - 1 / 2) *
          Real.exp (-(p / 2 + 1)) = (Real.sqrt (2 * Real.pi) * Real.sqrt (p / 2 + 1) *
          Real.exp (-1)) * ((p / 2 + 1) ^ (p / 2) * Real.exp (-(p / 2))) := by
      rw [show p / 2 + 1 - 1 / 2 = (1 / 2 : ℝ) + p / 2 by ring, Real.rpow_add (by positivity),
        ← Real.sqrt_eq_rpow, show -(p / 2 + 1) = -1 + -(p / 2) by ring, Real.exp_add]; ring
    have hbase :
        (p / (2 * Real.exp 1)) ^ (p / 2) ≤ (p / 2 + 1) ^ (p / 2) * Real.exp (-(p / 2)) := by
      rw [show p / (2 * Real.exp 1) = (p / 2) * Real.exp (-1) by rw [Real.exp_neg]; ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show -1 * (p / 2) = -(p / 2) by ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (Real.exp_pos _).le
    exact (le_mul_of_one_le_left (by positivity) hpref).trans
      ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans (by rwa [← hsplit]))
  have hcomb := (mul_le_mul hexp_ge (mul_le_mul_of_nonneg_left hG_lo (Real.rpow_nonneg hN0.le _))
    (by positivity) (Real.exp_pos _).le).trans hratio
  have hpow := Real.rpow_le_rpow (by positivity) hcomb (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hN0.le _) (by positivity), ← Real.exp_mul,
    show -p * (1 / p) = -1 by field_simp [hp0.ne'], ← Real.rpow_mul hN0.le,
    show (-p / 2) * (1 / p) = -(1 / 2 : ℝ) by field_simp [hp0.ne'], Real.rpow_neg hN0.le,
    ← Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp0.ne'], ← Real.sqrt_eq_rpow,
    Real.sqrt_div hp0.le] at hpow
  rw [exactGammaFactor_apply]
  exact (show (Real.exp (-1) / Real.sqrt (2 * Real.exp 1)) * Real.sqrt p = Real.sqrt N *
      (Real.exp (-1) * ((Real.sqrt N)⁻¹ * (Real.sqrt p / Real.sqrt (2 * Real.exp 1)))) by
      field_simp [(Real.sqrt_pos.mpr hN0).ne']).trans_le
    (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _))

private lemma gamma_sub_half_div_gamma_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(1 / (12 * x))) / Real.sqrt x ≤ Real.Gamma (x - 1 / 2) / Real.Gamma x ∧
      Real.Gamma (x - 1 / 2) / Real.Gamma x ≤ Real.exp (2 / (3 * x)) / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x - 1 / 2 := by linarith
  have h2x : 0 < 2 * x - 1 := by linarith
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  set E : ℝ := (x - 1) * Real.log ((x - 1 / 2) / x) + 1 / 2
  have hE_lo : 0 ≤ E := by
    have hlog_ub : Real.log (x / (x - 1 / 2)) ≤ 1 / (2 * x - 1) :=
      (Real.log_le_sub_one_of_pos (div_pos hx0 hxh)).trans_eq
        (by rw [div_sub_one hxh.ne']; field_simp [hxh.ne', h2x.ne']; ring)
    have h1 := mul_le_mul_of_nonneg_left hlog_ub (by linarith : 0 ≤ x - 1)
    have h4x : 2 * (2 * x - 1) ≠ 0 := by positivity
    have halg : 1 / 2 - (x - 1) * (1 / (2 * x - 1)) = 1 / (2 * (2 * x - 1)) := by
      field_simp [h2x.ne', h4x]; ring
    dsimp only [E]; rw [← inv_div, Real.log_inv]
    linarith [show 0 < 1 / (2 * (2 * x - 1)) by positivity]
  have hE_hi : E ≤ 1 / (2 * x) := by
    have hlog_ub : Real.log ((x - 1 / 2) / x) ≤ -(1 / (2 * x)) :=
      (Real.log_le_sub_one_of_pos (div_pos hxh hx0)).trans_eq
        (by rw [div_sub_one hx0.ne']; field_simp [hx0.ne']; ring)
    have hmul := mul_le_mul_of_nonneg_left hlog_ub (by linarith : 0 ≤ x - 1)
    dsimp only [E]; linarith [show (x - 1) * (-(1 / (2 * x))) + 1 / 2 = 1 / (2 * x) by
      field_simp [hx0.ne']; ring]
  let S : ℝ → ℝ := fun t ↦ Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)
  have hSx : 0 < S x := by dsimp only [S]; positivity
  have hSxh : 0 < S (x - 1 / 2) := by dsimp only [S]; positivity
  have hS_div : S (x - 1 / 2) / S x = Real.exp E / Real.sqrt x := by
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsimp : S (x - 1 / 2) / S x = ((x - 1 / 2) ^ (x - 1) * Real.exp (-(x - 1 / 2))) /
        (x ^ (x - 1 / 2) * Real.exp (-x)) := by
      dsimp only [S]; rw [show x - 1 / 2 - 1 / 2 = x - 1 by ring]; field_simp [hpi]
    rw [hsimp, Real.rpow_def_of_pos hxh, Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_sub]
    congr 1; dsimp only [E]; rw [Real.log_div hxh.ne' hx0.ne']; ring
  refine ⟨?_, ?_⟩
  · have hdiv : S (x - 1 / 2) / (S x * Real.exp (1 / (12 * x))) ≤
        Real.Gamma (x - 1 / 2) / Real.Gamma x :=
      (div_le_div_of_nonneg_left hSxh.le hGx (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hx0).le).trans
        (div_le_div_of_nonneg_right (Real.sqrt_two_pi_mul_rpow_lt_Gamma hxh).le hGx.le)
    rw [← div_div, hS_div, div_div, mul_comm (Real.sqrt x), ← div_div, ← Real.exp_sub] at hdiv
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (Real.sqrt_nonneg _)).trans hdiv
  · have hdiv : Real.Gamma (x - 1 / 2) / Real.Gamma x ≤
        (S (x - 1 / 2) * Real.exp (1 / (12 * (x - 1 / 2)))) / S x :=
      (div_le_div_of_nonneg_right (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hxh).le hGx.le).trans
        (div_le_div_of_nonneg_left (by positivity) hSx (Real.sqrt_two_pi_mul_rpow_lt_Gamma hx0).le)
    rw [mul_div_right_comm, hS_div, div_mul_eq_mul_div, ← Real.exp_add] at hdiv
    have h12 : 1 / (12 * (x - 1 / 2)) ≤ 1 / (6 * x) :=
      (one_div_le_one_div (by positivity) (by positivity)).mpr (by linarith)
    exact hdiv.trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [show 1 / (2 * x) + 1 / (6 * x) = 2 / (3 * x) by ring]))
      (Real.sqrt_nonneg _))

private lemma exp_le_one_add_three_mul {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + 3 * t := by
  have h1 : 1 - t / 2 ≤ Real.exp (-(t / 2)) := by linarith [Real.add_one_le_exp (-(t / 2))]
  have h2 : Real.exp (t / 2) ≤ 1 + t := by
    rw [show t / 2 = -(-(t / 2)) by ring, Real.exp_neg]
    exact (inv_anti₀ (by linarith) h1).trans
      (by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith)
  rw [show Real.exp t = Real.exp (t / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
  nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le h2 2]

private lemma div_exp_div_sqrt_eq (a b : ℝ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (Real.exp a / Real.sqrt x₁) / (Real.exp b / Real.sqrt x₂) =
      Real.exp (a - b) * Real.sqrt (x₂ / x₁) := by
  rw [Real.sqrt_div hx₂.le, Real.exp_sub]
  field_simp [(Real.sqrt_pos.mpr hx₁).ne', (Real.sqrt_pos.mpr hx₂).ne', (Real.exp_pos b).ne']

/-- Explicit $O(1 / \sqrt{N})$ error bound between `sourceGammaFactor` and `exactGammaFactor`
uniformly across all `1 ≤ N` and `2 ≤ p`. -/
theorem abs_sourceGammaFactor_sub_exactGammaFactor_le_explicit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 2 ≤ p) :
    |sourceGammaFactor N p - exactGammaFactor N p| ≤ 3 / Real.sqrt N := by
  have hp0 : 0 < p := by linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x₂ : ℝ := p / 2 + (N : ℝ) with hx₂_def
  have hx₂0 : 0 < x₂ := by linarith [hx₂_def]
  obtain ⟨hlo₁, hhi₁⟩ := gamma_sub_half_div_gamma_bounds hN1
  obtain ⟨hlo₂, hhi₂⟩ := gamma_sub_half_div_gamma_bounds (by linarith [hx₂_def] : 1 ≤ x₂)
  have hq₁_pos : 0 < Real.Gamma ((N : ℝ) - 1 / 2) / Real.Gamma N :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hN0)
  have hq₂_pos : 0 < Real.Gamma (x₂ - 1 / 2) / Real.Gamma x₂ :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hx₂0)
  let R : ℝ := (Real.Gamma ((N : ℝ) - 1 / 2) / Real.Gamma N) /
    (Real.Gamma (x₂ - 1 / 2) / Real.Gamma x₂)
  have hR_pos : 0 < R := div_pos hq₁_pos hq₂_pos
  have hfac : sourceGammaFactor N p = exactGammaFactor N p * R ^ (1 / p) := by
    rw [sourceGammaFactor_apply, exactGammaFactor_apply, mul_assoc]; congr 1
    have hG_pos : 0 < Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + (N : ℝ)) :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hN0))
        (Real.Gamma_pos_of_pos (by positivity))
    rw [← Real.mul_rpow hG_pos.le hR_pos.le]; congr 1; dsimp only [R, x₂]
    rw [show (2 * (N : ℝ) - 1) / 2 = (N : ℝ) - 1 / 2 by ring,
      show (p + 2 * (N : ℝ) - 1) / 2 = p / 2 + (N : ℝ) - 1 / 2 by ring]
    field_simp [(Real.Gamma_pos_of_pos hN0).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < p / 2 + (N : ℝ))).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < p / 2 + (N : ℝ) - 1 / 2)).ne']
  have hR_hi : R ≤ Real.exp (3 / (4 * (N : ℝ)) + p / (4 * (N : ℝ))) := by
    have hdiv := ((div_le_div_of_nonneg_right hhi₁ hq₂_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo₂)).trans_eq
        (div_exp_div_sqrt_eq _ _ hN0 hx₂0)
    have hsqrt_le : Real.sqrt (x₂ / (N : ℝ)) ≤ Real.exp (p / (4 * (N : ℝ))) := by
      have h1 : x₂ / (N : ℝ) ≤ Real.exp (p / (2 * (N : ℝ))) := by
        rw [show x₂ / (N : ℝ) = 1 + p / (2 * (N : ℝ)) by rw [hx₂_def]; field_simp [hN0.ne']; ring]
        linarith [Real.add_one_le_exp (p / (2 * (N : ℝ)))]
      exact (Real.sqrt_le_sqrt h1).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring)
    have h12 : 1 / (12 * x₂) ≤ 1 / (12 * (N : ℝ)) :=
      (one_div_le_one_div (by positivity) (by positivity)).mpr (by linarith [hx₂_def])
    have hexp_le : 2 / (3 * (N : ℝ)) - -(1 / (12 * x₂)) ≤ 3 / (4 * (N : ℝ)) := by
      linarith [show 2 / (3 * (N : ℝ)) + 1 / (12 * (N : ℝ)) = 3 / (4 * (N : ℝ)) by ring]
    exact hdiv.trans ((mul_le_mul (Real.exp_le_exp.mpr hexp_le) hsqrt_le
      (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)
  have hR_lo : Real.exp (-(3 / (4 * (N : ℝ)))) ≤ R := by
    have hdiv := (div_exp_div_sqrt_eq _ _ hN0 hx₂0).symm.trans_le
      ((div_le_div_of_nonneg_right hlo₁ (by positivity)).trans
        (div_le_div_of_nonneg_left hq₁_pos.le hq₂_pos hhi₂))
    have hsqrt_ge : 1 ≤ Real.sqrt (x₂ / (N : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow, le_div_iff₀ hN0]; linarith [hx₂_def]
    have h3 : 2 / (3 * x₂) ≤ 2 / (3 * (N : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [hx₂_def]
    have hexp_ge : -(3 / (4 * (N : ℝ))) ≤ -(1 / (12 * (N : ℝ))) - 2 / (3 * x₂) := by
      linarith [show -(1 / (12 * (N : ℝ))) - 2 / (3 * (N : ℝ)) = -(3 / (4 * (N : ℝ))) by ring]
    exact (Real.exp_le_exp.mpr hexp_ge).trans
      ((le_mul_of_one_le_right (Real.exp_pos _).le hsqrt_ge).trans hdiv)
  have hRp_hi : R ^ (1 / p) ≤ 1 + 3 / (N : ℝ) := by
    have hp_pow := (Real.rpow_le_rpow hR_pos.le hR_hi (one_div_nonneg.mpr hp0.le)).trans_eq
      (Real.exp_mul _ _).symm
    have h2 : 3 / (4 * p) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hexp_arg : (3 / (4 * (N : ℝ)) + p / (4 * (N : ℝ))) * (1 / p) ≤ 1 / (N : ℝ) := by
      rw [show (3 / (4 * (N : ℝ)) + p / (4 * (N : ℝ))) * (1 / p) =
          (3 / (4 * p) + 1 / 4) / (N : ℝ) by field_simp [hp0.ne', hN0.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hN0.le
    exact hp_pow.trans ((Real.exp_le_exp.mpr hexp_arg).trans
      ((exp_le_one_add_three_mul (by positivity) ((div_le_one hN0).mpr hN1)).trans_eq (by ring)))
  have hRp_lo : 1 - 3 / (N : ℝ) ≤ R ^ (1 / p) := by
    have hp_pow := (Real.exp_mul (-(3 / (4 * (N : ℝ)))) (1 / p)).trans_le
      (Real.rpow_le_rpow (Real.exp_pos _).le hR_lo (one_div_nonneg.mpr hp0.le))
    have h2 : 3 / (4 * p) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hexp_arg : -(1 / (N : ℝ)) ≤ -(3 / (4 * (N : ℝ))) * (1 / p) := by
      rw [show -(3 / (4 * (N : ℝ))) * (1 / p) = -((3 / (4 * p)) / (N : ℝ)) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right h2 hN0.le
    have h13 : 1 - 3 / (N : ℝ) ≤ 1 - 1 / (N : ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hN0.le) 1
    have hexp1 : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / (N : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
    exact h13.trans (hexp1.trans ((Real.exp_le_exp.mpr hexp_arg).trans hp_pow))
  have habs_R : |R ^ (1 / p) - 1| ≤ 3 / (N : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hfac, show exactGammaFactor N p * R ^ (1 / p) - exactGammaFactor N p =
      exactGammaFactor N p * (R ^ (1 / p) - 1) by ring, abs_mul,
    abs_of_nonneg (exactGammaFactor_pos hN hp0).le]
  refine (mul_le_mul (exactGammaFactor_le_sqrt_nat hN (by linarith)) habs_R
    (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp [(Real.sqrt_pos.mpr hN0).ne', hN0.ne']; rw [Real.sq_sqrt hN0.le]

/-- Uniform $O(1 / \sqrt{N})$ asymptotic equivalence between `sourceGammaFactor` and
`exactGammaFactor` for `1 ≤ N` and `2 ≤ p`. -/
theorem abs_sourceGammaFactor_sub_exactGammaFactor_le :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {p : ℝ}, 2 ≤ p →
      |sourceGammaFactor N p - exactGammaFactor N p| ≤ C / Real.sqrt N :=
  ⟨3, by norm_num, fun hN _ hp ↦ abs_sourceGammaFactor_sub_exactGammaFactor_le_explicit hN hp⟩

/-- Specialization of `abs_sourceGammaFactor_sub_exactGammaFactor_le_explicit` to
`N = dimCuspForm k` for even `k ≥ 12` (`k ≠ 14`), giving an $O(1 / \sqrt{k})$ bound. -/
theorem abs_sourceGammaFactor_sub_exactGammaFactor_dimCuspForm_le {k : ℕ} (hk : Even k)
    (hk12 : 12 ≤ k) (hk14 : k ≠ 14) {p : ℝ} (hp : 2 ≤ p) :
    |sourceGammaFactor (dimCuspForm k) p - exactGammaFactor (dimCuspForm k) p| ≤
      18 / Real.sqrt k := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt : Real.sqrt k / 6 ≤ Real.sqrt (dimCuspForm k) := Real.le_sqrt_of_sq_le
    (by rw [div_pow, Real.sq_sqrt hk_pos.le]; linarith [div_26_le_dimCuspForm hk hk12 hk14])
  exact (abs_sourceGammaFactor_sub_exactGammaFactor_le_explicit hN hp).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt).trans_eq (by ring))

end Papers.arxiv_2508_16813
