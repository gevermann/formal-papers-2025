module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15789.RadicalGalois
public import Papers.arxiv_2503_15789.TwoPowerGaps
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Positivity

/-!
# Sums of $d$-th Roots Modulo One

Formalization of the upper bound, greedy approximation algorithm, positive-coefficient shift, and
main theorem for sums of $d$-th roots modulo one, together with the improved exponent $\gamma^*(k,
d)$, from Siddharth Iyer, *Distribution of $\theta$-powers and their sums* (`arXiv:2503.15789v1`,
2025).

## Main declarations

* `Papers.arxiv_2503_15789.exists_radicalLatticeNonzero_distInt_le`: pigeonhole upper bound
  $\|w\| \le n^{1 - d^\xi}$ with $w \in S_\xi^*$ and $M(w) \le n$.
* `Papers.arxiv_2503_15789.exists_radicalLattice_sub_fract_le`: greedy approximation of
  $\alpha \in [0, 1)$ by $\{w\}$ for $w \in S_\xi$ with $M(w) \le n$ and
  $0 \le \alpha - \{w\} \ll n^{1 - d^\xi}$.
* `Papers.arxiv_2503_15789.exists_pos_coeff_radicalEval_distInt_le`: positive-coefficient shift
  $1 \le c_f \le n$ achieving $\|\sum_{f \in P_\xi^*} c_f \sqrt[d]{f} - \alpha\| \ll n^{1 - d^\xi}$.
* `Papers.arxiv_2503_15789.rootSumGapExponent`: the exponent
  $\gamma(k, d) = (d^{\lfloor \log_d(k + 1) \rfloor} - 1) / d$, with floor-`logb` equivalence,
  `rootSumGapExponent_ge`, `rootSumGapExponent_two_ge`, and `rootSumGapExponent_two_pow_sub_one`.
* `Papers.arxiv_2503_15789.exists_root_sum_distInt_le`: main modulo-one approximation theorem
  for $\sum_{j=1}^k \sqrt[d]{b_j} - \alpha$ with $1 \le b_j \le n$.
* `Papers.arxiv_2503_15789.improvedRootSumGapExponent`,
  `Papers.arxiv_2503_15789.improvedRootSumGapExponent_two_two`,
  `Papers.arxiv_2503_15789.exists_root_sum_distInt_le_improved`: the improved exponent
  $\gamma^*(k, d)$ combining `exists_single_rpow_distInt_le`, `exists_two_rpow_distInt_le`, and
  `exists_root_sum_distInt_le`.

## Source correspondence

`main.tex` (`arXiv:2503.15789v1`):

* Section 3, Lemma `\ref{UpperBound}` (lines 427–440): `exists_radicalLatticeNonzero_distInt_le`.
* Section 3, Lemma `\ref{AlgorithmicIdea}` (lines 442–524): `exists_radicalLattice_sub_fract_le`.
* Section 3, Lemma `\ref{LastOne}` (lines 526–551): `exists_pos_coeff_radicalEval_distInt_le`.
* Section 1, Theorem `\ref{main}` (lines 268–277) & Section 3 (lines 552–572):
  `rootSumGapExponent`, `rootSumGapExponent_eq_floor_logb`, `rootSumGapExponent_ge`,
  `rootSumGapExponent_two_ge`, `rootSumGapExponent_two_pow_sub_one`, `exists_root_sum_distInt_le`.
* Section 1 (line 285): `improvedRootSumGapExponent`, `improvedRootSumGapExponent_two_two`,
  `exists_root_sum_distInt_le_improved`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15789

/-! ### Pigeonhole upper bound on $S_\xi^*$ -/

private lemma one_sub_pow_nonpos {ξ d : ℕ} (hd : 1 ≤ d) : 1 - (d ^ ξ : ℝ) ≤ 0 := by
  have h1 : (1 : ℝ) ≤ (d ^ ξ : ℝ) := by exact_mod_cast Nat.one_le_pow ξ d hd
  linarith

private lemma rpow_one_sub_pow_eq_inv {d ξ m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 - (d ^ ξ : ℝ)) = ((m : ℝ) ^ (d ^ ξ - 1))⁻¹ := by
  have h1 : 1 ≤ d ^ ξ := Nat.one_le_pow ξ d hd
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp : -((d ^ ξ - 1 : ℕ) : ℝ) = 1 - (d ^ ξ : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_pow]
    ring
  rw [← Real.rpow_natCast (m : ℝ) (d ^ ξ - 1), ← Real.rpow_neg hm0.le, hexp]

private lemma distInt_pos_of_mem_radicalLatticeNonzero {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d)
    {w : ℝ} (hw : w ∈ radicalLatticeNonzero ξ d) : 0 < Real.distInt w := by
  obtain ⟨A, hA, hbound⟩ := exists_pos_mul_rpow_le_distInt_radicalLatticeNonzero hξ hd
  have hM : (0 : ℝ) < (coeffSupNorm ξ d w : ℝ) := by
    exact_mod_cast one_le_coeffSupNorm hw
  exact (mul_pos hA (Real.rpow_pos_of_pos hM _)).trans_le (hbound w hw)

private lemma coeffSupNorm_neg {ξ d : ℕ} (hd : 2 ≤ d) (w : ℝ) :
    coeffSupNorm ξ d (-w) = coeffSupNorm ξ d w := by
  classical
  by_cases hw : w ∈ radicalLattice ξ d
  · obtain ⟨c, rfl⟩ := mem_radicalLattice_iff.mp hw
    rw [← radicalEval_neg, coeffSupNorm_radicalEval hd, coeffSupNorm_radicalEval hd]
    exact Finset.sup_congr rfl fun f _ ↦ by simp
  · have hnw : -w ∉ radicalLattice ξ d := fun h ↦ hw (by simpa using neg_mem_radicalLattice h)
    rw [coeffSupNorm_def, coeffSupNorm_def, coeffOf_def, coeffOf_def]
    simp [hw, hnw]

/-- For every $\xi \ge 1$, $d \ge 2$, and $n \ge 1$, there exists a nonzero element
$w \in S_\xi^*$ with $M(w) \le n$ and $\|w\| \le n^{1 - d^\xi}$. -/
theorem exists_radicalLatticeNonzero_distInt_le {ξ d n : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d)
    (hn : 1 ≤ n) :
    ∃ w ∈ radicalLatticeNonzero ξ d,
      coeffSupNorm ξ d w ≤ n ∧ Real.distInt w ≤ (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
  classical
  let Box := primePowerSetPos ξ d → Finset.Icc (1 : ℤ) n
  let toInt : Box → (primePowerSetPos ξ d → ℤ) := fun c f ↦ (c f).1
  have htoInt_inj : Function.Injective toInt := fun _ _ h ↦
    funext fun f ↦ Subtype.ext (congrFun h f)
  have htoInt_ne : ∀ c : Box, toInt c ≠ 0 := fun c h0 ↦ by
    obtain ⟨f₀, hf₀⟩ := primePowerSetPos_nonempty hξ hd
    have hmem := Finset.mem_Icc.mp (c ⟨f₀, hf₀⟩).2
    have hz : (c ⟨f₀, hf₀⟩).1 = 0 := congrFun h0 ⟨f₀, hf₀⟩
    omega
  let N : ℕ := n ^ (d ^ ξ - 1)
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ hn
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hcard_Box : Fintype.card Box = N := by
    have hcard_Icc : (Finset.Icc (1 : ℤ) n).card = n := by rw [Int.card_Icc]; omega
    rw [Fintype.card_fun, Fintype.card_coe, hcard_Icc, Fintype.card_coe,
      card_primePowerSetPos hξ hd]
  have hN_inv : (1 : ℝ) / (N : ℝ) = (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
    rw [one_div, show (N : ℝ) = (n : ℝ) ^ (d ^ ξ - 1) by push_cast [N]; rfl,
      ← rpow_one_sub_pow_eq_inv (by omega) hn]
  let φ : Box → ℝ := fun c ↦ Int.fract (radicalEval ξ d (toInt c))
  by_cases hbucket0 : ∃ c : Box, φ c < 1 / (N : ℝ)
  · obtain ⟨c, hc⟩ := hbucket0
    let w : ℝ := radicalEval ξ d (toInt c)
    have hw_ne : w ≠ 0 := fun hw0 ↦
      htoInt_ne c (radicalEval_injective hd (by simpa [w, radicalEval_zero] using hw0))
    refine ⟨w, mem_radicalLatticeNonzero_iff.mpr ⟨mem_radicalLattice_iff.mpr ⟨_, rfl⟩, hw_ne⟩,
      ?_, ?_⟩
    · rw [coeffSupNorm_radicalEval hd (toInt c)]
      refine Finset.sup_le fun f _ ↦ ?_
      have hmem := Finset.mem_Icc.mp (c f).2
      dsimp [toInt]
      omega
    · have hw_eq : w - (⌊w⌋ : ℝ) = φ c := rfl
      have hdist : Real.distInt w ≤ |w - (⌊w⌋ : ℝ)| := Real.distInt_le_abs_sub_int w ⌊w⌋
      rw [← hN_inv]
      calc Real.distInt w ≤ |w - (⌊w⌋ : ℝ)| := hdist
        _ = φ c := by rw [hw_eq, abs_of_nonneg (Int.fract_nonneg _)]
        _ ≤ 1 / (N : ℝ) := hc.le
  · push Not at hbucket0
    let bucket : Box → Finset.Ico 1 N := fun c ↦
      ⟨⌊(N : ℝ) * φ c⌋₊, Finset.mem_Ico.mpr ⟨Nat.le_floor (by
        have h := mul_le_mul_of_nonneg_left (hbucket0 c) hN_real_pos.le
        rw [one_div, mul_inv_cancel₀ hN_real_pos.ne'] at h
        exact_mod_cast h),
        (Nat.floor_lt (mul_nonneg hN_real_pos.le (Int.fract_nonneg _))).mpr
          (by nlinarith [Int.fract_lt_one (radicalEval ξ d (toInt c))])⟩⟩
    have hcard_lt : Fintype.card (Finset.Ico 1 N) < Fintype.card Box := by
      rw [Fintype.card_coe, Nat.card_Ico, hcard_Box]
      omega
    obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
    have hfloor_eq : ⌊(N : ℝ) * φ c₁⌋₊ = ⌊(N : ℝ) * φ c₂⌋₊ := congrArg Subtype.val heq
    let k : ℕ := ⌊(N : ℝ) * φ c₁⌋₊
    have hk1_le : (k : ℝ) ≤ (N : ℝ) * φ c₁ :=
      Nat.floor_le (mul_nonneg hN_real_pos.le (Int.fract_nonneg _))
    have hk1_lt : (N : ℝ) * φ c₁ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk2_le : (k : ℝ) ≤ (N : ℝ) * φ c₂ := by
      rw [show k = ⌊(N : ℝ) * φ c₂⌋₊ from hfloor_eq]
      exact Nat.floor_le (mul_nonneg hN_real_pos.le (Int.fract_nonneg _))
    have hk2_lt : (N : ℝ) * φ c₂ < (k : ℝ) + 1 := by
      rw [show k = ⌊(N : ℝ) * φ c₂⌋₊ from hfloor_eq]
      exact Nat.lt_floor_add_one _
    have hdiff_lt : |φ c₁ - φ c₂| < 1 / (N : ℝ) := by
      have hN_diff : (N : ℝ) * |φ c₁ - φ c₂| < 1 := by
        rw [← abs_of_pos hN_real_pos, ← abs_mul, mul_sub, abs_lt]
        constructor <;> linarith
      exact (lt_div_iff₀' hN_real_pos).mpr hN_diff
    have hc_ne : toInt c₁ - toInt c₂ ≠ 0 := fun h0 ↦ hne (htoInt_inj (sub_eq_zero.mp h0))
    let w : ℝ := radicalEval ξ d (toInt c₁ - toInt c₂)
    have hw_ne : w ≠ 0 := fun hw0 ↦
      hc_ne (radicalEval_injective hd (by simpa [w, radicalEval_zero] using hw0))
    refine ⟨w, mem_radicalLatticeNonzero_iff.mpr ⟨mem_radicalLattice_iff.mpr ⟨_, rfl⟩, hw_ne⟩,
      ?_, ?_⟩
    · rw [coeffSupNorm_radicalEval hd (toInt c₁ - toInt c₂)]
      refine Finset.sup_le fun f _ ↦ ?_
      have h1 := Finset.mem_Icc.mp (c₁ f).2
      have h2 := Finset.mem_Icc.mp (c₂ f).2
      dsimp [toInt]
      omega
    · let m₁ : ℤ := ⌊radicalEval ξ d (toInt c₁)⌋
      let m₂ : ℤ := ⌊radicalEval ξ d (toInt c₂)⌋
      have hw_split : w = (φ c₁ - φ c₂) + ((m₁ - m₂ : ℤ) : ℝ) := by
        have h1 : radicalEval ξ d (toInt c₁) = (m₁ : ℝ) + φ c₁ := (Int.floor_add_fract _).symm
        have h2 : radicalEval ξ d (toInt c₂) = (m₂ : ℝ) + φ c₂ := (Int.floor_add_fract _).symm
        dsimp [w]
        rw [radicalEval_sub, h1, h2]
        push_cast
        ring
      rw [hw_split, Real.distInt_add_intCast, ← hN_inv]
      have h0 : Real.distInt (φ c₁ - φ c₂) ≤ |φ c₁ - φ c₂| := by
        simpa using Real.distInt_le_abs_sub_int (φ c₁ - φ c₂) 0
      exact h0.trans hdiff_lt.le

/-! ### Greedy fractional-part approximation on $S_\xi$ -/

private lemma exists_sign_fract_eq_distInt {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d)
    {w : ℝ} (hw : w ∈ radicalLatticeNonzero ξ d) :
    ∃ x ∈ radicalLatticeNonzero ξ d,
      coeffSupNorm ξ d x = coeffSupNorm ξ d w ∧
        Int.fract x = Real.distInt x ∧ Real.distInt x = Real.distInt w := by
  have hpos : 0 < Real.distInt w := distInt_pos_of_mem_radicalLatticeNonzero hξ hd hw
  have hhalf : Real.distInt w ≤ 1 / 2 := Real.distInt_le_half w
  rcases le_or_gt 0 (w - (round w : ℝ)) with hge | hlt
  · rw [Real.distInt_def, abs_of_nonneg hge] at hpos hhalf
    have hfl : ⌊w⌋ = round w := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨w, hw, rfl, ?_, rfl⟩
    rw [Int.fract, hfl, Real.distInt_def, abs_of_nonneg hge]
  · rw [Real.distInt_def, abs_of_neg hlt] at hpos hhalf
    have hfl : ⌊-w⌋ = -round w :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rcases mem_radicalLatticeNonzero_iff.mp hw with ⟨hw_lat, hw_ne⟩
    refine ⟨-w, mem_radicalLatticeNonzero_iff.mpr ⟨neg_mem_radicalLattice hw_lat,
      neg_ne_zero.mpr hw_ne⟩, coeffSupNorm_neg hd w, ?_, Real.distInt_neg w⟩
    rw [Int.fract, hfl, Real.distInt_neg, Real.distInt_def, abs_of_neg hlt]
    push_cast
    ring

private lemma sum_two_pow_succ_le (t : ℕ) :
    ∑ h ∈ Finset.range t, 2 ^ (h + 1) ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, pow_succ 2 (t + 1)]; omega

private lemma radicalEval_sum {ξ d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → primePowerSetPos ξ d → ℤ) :
    radicalEval ξ d (∑ i ∈ s, g i) = ∑ i ∈ s, radicalEval ξ d (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radicalEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, radicalEval_add, ih, Finset.sum_insert ha]

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private noncomputable def greedyAlpha (x : ℕ → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => α
  | h + 1 =>
    greedyAlpha x α h -
      (⌊greedyAlpha x α h / Int.fract (x (h + 1))⌋₊ : ℝ) * Int.fract (x (h + 1))

private noncomputable def greedyCoeff (x : ℕ → ℝ) (α : ℝ) (h : ℕ) : ℕ :=
  ⌊greedyAlpha x α h / Int.fract (x (h + 1))⌋₊

private lemma greedyAlpha_succ (x : ℕ → ℝ) (α : ℝ) (h : ℕ) :
    greedyAlpha x α (h + 1) =
      greedyAlpha x α h - (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1)) := rfl

private lemma greedyAlpha_bounds {ξ d : ℕ} (x : ℕ → ℝ) (hx_pos : ∀ j, 0 < Int.fract (x j))
    (hx_high : ∀ j, Int.fract (x j) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (h : ℕ) :
    0 ≤ greedyAlpha x α h ∧ greedyAlpha x α h ≤ ((2 ^ h : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
  induction h with
  | zero =>
    simp only [greedyAlpha, pow_zero, Nat.cast_one, Real.one_rpow]
    exact ⟨hα0, hα1.le⟩
  | succ h ih =>
    rw [greedyAlpha_succ]
    have hδ : 0 < Int.fract (x (h + 1)) := hx_pos (h + 1)
    have hfl_le := Nat.floor_le (div_nonneg ih.1 hδ.le)
    have hlt_fl := Nat.lt_floor_add_one (greedyAlpha x α h / Int.fract (x (h + 1)))
    have hmul_le : (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1)) ≤ greedyAlpha x α h :=
      (le_div_iff₀ hδ).mp hfl_le
    have hlt_mul : greedyAlpha x α h < ((greedyCoeff x α h : ℝ) + 1) * Int.fract (x (h + 1)) :=
      (div_lt_iff₀ hδ).mp hlt_fl
    exact ⟨sub_nonneg.mpr hmul_le, (by linarith :
      greedyAlpha x α h - (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1)) ≤
        Int.fract (x (h + 1))).trans (hx_high (h + 1))⟩

private lemma greedyAlpha_eq_sub_sum (x : ℕ → ℝ) (α : ℝ) (t : ℕ) :
    greedyAlpha x α t =
      α - ∑ h ∈ Finset.range t, (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1)) := by
  induction t with
  | zero => simp [greedyAlpha]
  | succ t ih => rw [greedyAlpha_succ, ih, Finset.sum_range_succ]; ring

/-- Greedy approximation of $\alpha \in [0, 1)$ by $\{w\}$ for $w \in S_\xi$ with $M(w) \le n$
and $0 \le \alpha - \{w\} \ll n^{1 - d^\xi}$. -/
theorem exists_radicalLattice_sub_fract_le {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) (α : ℝ), 1 ≤ n → 0 ≤ α → α < 1 →
      ∃ w ∈ radicalLattice ξ d,
        coeffSupNorm ξ d w ≤ n ∧
          0 ≤ α - Int.fract w ∧ α - Int.fract w ≤ C * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
  obtain ⟨A, hA, hlow⟩ := exists_pos_mul_rpow_le_distInt_radicalLatticeNonzero hξ hd
  have hpow_nonpos : 1 - (d ^ ξ : ℝ) ≤ 0 := one_sub_pow_nonpos (by omega)
  let β : ℕ := ⌈(2 : ℝ) ^ (d ^ ξ - 1) / A⌉₊
  have hβ_ge1 : 1 ≤ β := Nat.one_le_ceil_iff.mpr (div_pos (pow_pos (by norm_num) _) hA)
  have hβ_bound : (2 : ℝ) ^ (d ^ ξ - 1) / A ≤ (β : ℝ) := Nat.le_ceil _
  let C : ℝ := ((4 * β : ℕ) : ℝ) ^ ((d ^ ξ : ℝ) - 1)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < 4 * β)) _
  have hx_spec : ∀ j : ℕ, ∃ x ∈ radicalLatticeNonzero ξ d,
      coeffSupNorm ξ d x ≤ 2 ^ j ∧
        A * ((2 ^ j : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤ Int.fract x ∧
          Int.fract x ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
    intro j
    obtain ⟨w, hw_mem, hw_sup, hw_dist⟩ :=
      exists_radicalLatticeNonzero_distInt_le hξ hd (Nat.one_le_two_pow (n := j))
    obtain ⟨x, hx_mem, hx_sup, hx_fract, hx_dist⟩ := exists_sign_fract_eq_distInt hξ hd hw_mem
    refine ⟨x, hx_mem, hx_sup.symm ▸ hw_sup, ?_, hx_fract ▸ hx_dist ▸ hw_dist⟩
    have hrpow : ((2 ^ j : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤
        (coeffSupNorm ξ d x : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast one_le_coeffSupNorm hx_mem)
        (by exact_mod_cast hx_sup.symm ▸ hw_sup) hpow_nonpos
    exact (mul_le_mul_of_nonneg_left hrpow hA.le).trans ((hlow x hx_mem).trans hx_fract.symm.le)
  let x : ℕ → ℝ := fun j ↦ Classical.choose (hx_spec j)
  have hx_mem : ∀ j, x j ∈ radicalLatticeNonzero ξ d :=
    fun j ↦ (Classical.choose_spec (hx_spec j)).1
  have hx_sup : ∀ j, coeffSupNorm ξ d (x j) ≤ 2 ^ j :=
    fun j ↦ (Classical.choose_spec (hx_spec j)).2.1
  have hx_low : ∀ j, A * ((2 ^ j : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤ Int.fract (x j) :=
    fun j ↦ (Classical.choose_spec (hx_spec j)).2.2.1
  have hx_high : ∀ j, Int.fract (x j) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
    fun j ↦ (Classical.choose_spec (hx_spec j)).2.2.2
  have hx_pos : ∀ j, 0 < Int.fract (x j) := fun j ↦
    (mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast (Nat.one_le_two_pow (n := j))) _)).trans_le
      (hx_low j)
  refine ⟨C, hC_pos, fun n α hn hα0 hα1 ↦ ?_⟩
  rcases lt_or_ge n (4 * β) with hn_small | hn_large
  · refine ⟨0, zero_mem_radicalLattice ξ d, ?_, by simp [hα0], ?_⟩
    · rw [← radicalEval_zero ξ d, coeffSupNorm_radicalEval hd 0]; simp
    · simp only [Int.fract_zero, sub_zero]
      have hpow : ((4 * β : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤ (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast hn_small.le)
          hpow_nonpos
      have hCeq : C * ((4 * β : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) = 1 := by
        dsimp [C]
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < 4 * β))]
        norm_num
      calc α ≤ 1 := hα1.le
        _ = C * ((4 * β : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := hCeq.symm
        _ ≤ C * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := mul_le_mul_of_nonneg_left hpow hC_pos.le
  · let t : ℕ := Nat.log 2 (n / (2 * β))
    let ω : ℝ := ∑ h ∈ Finset.range t, ((greedyCoeff x α h : ℤ) : ℝ) * x (h + 1)
    let c_ω : primePowerSetPos ξ d → ℤ :=
      ∑ h ∈ Finset.range t, (greedyCoeff x α h : ℤ) • coeffOf ξ d (x (h + 1))
    have hω_eval : radicalEval ξ d c_ω = ω := by
      dsimp [c_ω, ω]
      rw [radicalEval_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [radicalEval_zsmul,
        radicalEval_coeffOf (mem_radicalLatticeNonzero_iff.mp (hx_mem (h + 1))).1]
    have hy_le : ∀ h : ℕ, greedyCoeff x α h ≤ β := fun h ↦ by
      have ha_succ := greedyAlpha_bounds x hx_pos hx_high hα0 hα1 (h + 1)
      have ha_h := greedyAlpha_bounds x hx_pos hx_high hα0 hα1 h
      rw [greedyAlpha_succ] at ha_succ
      have hsplit : ((2 ^ (h + 1) : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) =
          (2 : ℝ) ^ (1 - (d ^ ξ : ℝ)) * ((2 ^ h : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
        rw [show ((2 ^ (h + 1) : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ h : ℕ) : ℝ) by
          push_cast [pow_succ']; rfl, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      have h1 : (greedyCoeff x α h : ℝ) * (A * (2 : ℝ) ^ (1 - (d ^ ξ : ℝ))) *
          ((2 ^ h : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤ ((2 ^ h : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
        calc (greedyCoeff x α h : ℝ) * (A * (2 : ℝ) ^ (1 - (d ^ ξ : ℝ))) *
              ((2 ^ h : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ))
            = (greedyCoeff x α h : ℝ) * (A * ((2 ^ (h + 1) : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ))) := by
              rw [hsplit]; ring
          _ ≤ (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1)) :=
              mul_le_mul_of_nonneg_left (hx_low (h + 1)) (Nat.cast_nonneg _)
          _ ≤ greedyAlpha x α h := by linarith [ha_succ.1]
          _ ≤ ((2 ^ h : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := ha_h.2
      have h2_le : (greedyCoeff x α h : ℝ) * (A * (2 : ℝ) ^ (1 - (d ^ ξ : ℝ))) ≤ 1 :=
        le_of_mul_le_mul_right (by simpa [one_mul] using h1)
          (Real.rpow_pos_of_pos (by exact_mod_cast (Nat.one_le_two_pow (n := h))) _)
      have hden_pos : 0 < A * (2 : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
        mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
      have hinv : (A * (2 : ℝ) ^ (1 - (d ^ ξ : ℝ)))⁻¹ = (2 : ℝ) ^ (d ^ ξ - 1) / A := by
        have h1_le : 1 ≤ d ^ ξ := Nat.one_le_pow ξ d (by omega)
        have hpow_eq : ((2 : ℝ) ^ (1 - (d ^ ξ : ℝ)))⁻¹ = (2 : ℝ) ^ (d ^ ξ - 1) := by
          rw [← Real.rpow_neg (by norm_num), neg_sub, ← Real.rpow_natCast (2 : ℝ) (d ^ ξ - 1),
            Nat.cast_sub h1_le, Nat.cast_one, Nat.cast_pow]
        rw [mul_inv, inv_mul_eq_div, hpow_eq]
      exact Nat.cast_le.mp <| calc (greedyCoeff x α h : ℝ)
          ≤ 1 / (A * (2 : ℝ) ^ (1 - (d ^ ξ : ℝ))) := (le_div_iff₀ hden_pos).mpr h2_le
        _ = (2 : ℝ) ^ (d ^ ξ - 1) / A := by rw [one_div, hinv]
        _ ≤ (β : ℝ) := hβ_bound
    have hω_sup : coeffSupNorm ξ d ω ≤ n := by
      rw [← hω_eval, coeffSupNorm_radicalEval hd c_ω]
      refine Finset.sup_le fun f _ ↦ ?_
      have hsum_abs : (c_ω f).natAbs ≤ ∑ h ∈ Finset.range t,
          ((greedyCoeff x α h : ℤ) * coeffOf ξ d (x (h + 1)) f).natAbs := by
        simpa [c_ω, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          natAbs_sum_le (Finset.range t)
            (fun h ↦ (greedyCoeff x α h : ℤ) * coeffOf ξ d (x (h + 1)) f)
      have hterm_le : ∀ h ∈ Finset.range t,
          ((greedyCoeff x α h : ℤ) * coeffOf ξ d (x (h + 1)) f).natAbs ≤ β * 2 ^ (h + 1) := by
        intro h _
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (hy_le h)
          ((natAbs_coeffOf_le_coeffSupNorm (x (h + 1)) f).trans (hx_sup (h + 1)))
      have hm_le : 2 ^ t ≤ n / (2 * β) :=
        Nat.pow_log_le_self 2 (by
          have : 2 ≤ n / (2 * β) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega)
      calc (c_ω f).natAbs
          ≤ ∑ h ∈ Finset.range t,
              ((greedyCoeff x α h : ℤ) * coeffOf ξ d (x (h + 1)) f).natAbs := hsum_abs
        _ ≤ ∑ h ∈ Finset.range t, β * 2 ^ (h + 1) := Finset.sum_le_sum hterm_le
        _ = β * ∑ h ∈ Finset.range t, 2 ^ (h + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ β * 2 ^ (t + 1) := Nat.mul_le_mul_left β (sum_two_pow_succ_le t)
        _ = (2 * β) * 2 ^ t := by ring
        _ ≤ (2 * β) * (n / (2 * β)) := Nat.mul_le_mul_left _ hm_le
        _ ≤ n := Nat.mul_div_le n (2 * β)
    have hω_fract : Int.fract ω =
        ∑ h ∈ Finset.range t, (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1)) := by
      let s : ℝ := ∑ h ∈ Finset.range t, (greedyCoeff x α h : ℝ) * Int.fract (x (h + 1))
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun h _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hx_pos (h + 1)).le
      have hαt := greedyAlpha_bounds (ξ := ξ) (d := d) x hx_pos hx_high hα0 hα1 t
      have hs1 : s < 1 := by
        have heq : greedyAlpha x α t = α - s := greedyAlpha_eq_sub_sum x α t
        linarith [hαt.1]
      let m : ℤ := ∑ h ∈ Finset.range t, (greedyCoeff x α h : ℤ) * ⌊x (h + 1)⌋
      have hω_eq : ω = s + (m : ℝ) := by
        dsimp [ω, s, m]
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hfl : Int.fract (x (h + 1)) + (⌊x (h + 1)⌋ : ℝ) = x (h + 1) := by
          rw [Int.fract]; ring
        rw [← mul_add, hfl]
      rw [hω_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hs0, hs1⟩]
    have hsub_eq : α - Int.fract ω = greedyAlpha x α t := by
      rw [hω_fract, greedyAlpha_eq_sub_sum]
    have hαt := greedyAlpha_bounds (ξ := ξ) (d := d) x hx_pos hx_high hα0 hα1 t
    refine ⟨ω, mem_radicalLattice_iff.mpr ⟨c_ω, hω_eval⟩, hω_sup, hsub_eq.symm ▸ hαt.1, ?_⟩
    rw [hsub_eq]
    have hn_le : n ≤ 2 ^ t * (4 * β) := by
      have hm_lt : n / (2 * β) < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / (2 * β))
      have hdiv := Nat.div_add_mod n (2 * β)
      have hmod := Nat.mod_lt n (by omega : 0 < 2 * β)
      exact Nat.le_of_lt <| calc n < (2 * β) * (n / (2 * β) + 1) := by linarith
        _ ≤ (2 * β) * 2 ^ (t + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ t * (4 * β) := by ring
    have hdiv_le : (n : ℝ) / ((4 * β : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 4 * β))]
      exact_mod_cast hn_le
    have hpow_le : ((2 ^ t : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤
        ((n : ℝ) / ((4 * β : ℕ) : ℝ)) ^ (1 - (d ^ ξ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos
        (div_pos (by exact_mod_cast hn) (by exact_mod_cast (by omega : 0 < 4 * β)))
        hdiv_le hpow_nonpos
    have hrhs_eq : ((n : ℝ) / ((4 * β : ℕ) : ℝ)) ^ (1 - (d ^ ξ : ℝ)) =
        C * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)),
        Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub,
        mul_comm]
    exact hαt.2.trans (hpow_le.trans_eq hrhs_eq)

/-! ### Positive-coefficient shift -/

/-- For every $\xi \ge 1$ and $d \ge 2$, there exists $C > 0$ such that for all $n \ge 1$ and
$\alpha \in \mathbb{R}$, there exist positive integers $0 < c_f \le n$ with
$\|\sum_{f \in P_\xi^*} c_f \sqrt[d]{f} - \alpha\| \le C n^{1 - d^\xi}$. -/
theorem exists_pos_coeff_radicalEval_distInt_le {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) (α : ℝ), 1 ≤ n →
      ∃ c : primePowerSetPos ξ d → ℤ,
        (∀ f, 0 < c f ∧ c f ≤ (n : ℤ)) ∧
          Real.distInt (radicalEval ξ d c - α) ≤ C * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
  obtain ⟨C₁, hC₁, hgreedy⟩ := exists_radicalLattice_sub_fract_le hξ hd
  have hpow_nonpos : 1 - (d ^ ξ : ℝ) ≤ 0 := one_sub_pow_nonpos (by omega)
  let C : ℝ := max ((1 / 2 : ℝ) * (6 : ℝ) ^ ((d ^ ξ : ℝ) - 1))
    (C₁ * (4 : ℝ) ^ ((d ^ ξ : ℝ) - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n α hn ↦ ?_⟩
  rcases lt_or_ge n 6 with hn6 | hn6
  · refine ⟨fun _ ↦ (1 : ℤ), fun _ ↦ ⟨zero_lt_one, Int.ofNat_le.mpr hn⟩, ?_⟩
    have hpow : (6 : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤ (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast hn6.le) hpow_nonpos
    have hhalf_eq : (1 / 2 : ℝ) = ((1 / 2 : ℝ) * (6 : ℝ) ^ ((d ^ ξ : ℝ) - 1)) *
        (6 : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
      norm_num
    calc Real.distInt (radicalEval ξ d (fun _ ↦ 1) - α)
        ≤ 1 / 2 := Real.distInt_le_half _
      _ = ((1 / 2 : ℝ) * (6 : ℝ) ^ ((d ^ ξ : ℝ) - 1)) * (6 : ℝ) ^ (1 - (d ^ ξ : ℝ)) := hhalf_eq
      _ ≤ C * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
          mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC_pos.le
  · let ρ : ℝ := radicalEval ξ d (fun _ ↦ ((n / 2 : ℕ) : ℤ))
    let α₀ : ℝ := Int.fract (α - ρ)
    obtain ⟨κ, hκ_lat, hκ_sup, hκ0, hκ_le⟩ :=
      hgreedy (n / 3) α₀ (by omega) (Int.fract_nonneg _) (Int.fract_lt_one _)
    let c : primePowerSetPos ξ d → ℤ := coeffOf ξ d κ + fun _ ↦ ((n / 2 : ℕ) : ℤ)
    refine ⟨c, fun f ↦ ?_, ?_⟩
    · have hcf : (coeffOf ξ d κ f).natAbs ≤ n / 3 :=
        (natAbs_coeffOf_le_coeffSupNorm κ f).trans hκ_sup
      have habs : |coeffOf ξ d κ f| ≤ ((n / 3 : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr hcf
      have hbound := abs_le.mp habs
      dsimp [c]
      omega
    · have hc_eval : radicalEval ξ d c = κ + ρ := by
        dsimp [c, ρ]
        rw [radicalEval_add, radicalEval_coeffOf hκ_lat]
      have hdiff_eq : radicalEval ξ d c - α =
          (Int.fract κ - α₀) + ((⌊κ⌋ - ⌊α - ρ⌋ : ℤ) : ℝ) := by
        have hκ_eq : κ = (⌊κ⌋ : ℝ) + Int.fract κ := (Int.floor_add_fract κ).symm
        have hα_eq : α - ρ = (⌊α - ρ⌋ : ℝ) + α₀ := (Int.floor_add_fract (α - ρ)).symm
        rw [hc_eval]; push_cast; linarith
      rw [hdiff_eq, Real.distInt_add_intCast, ← Real.distInt_neg, neg_sub]
      have hdist_le : Real.distInt (α₀ - Int.fract κ) ≤ α₀ - Int.fract κ := by
        have h0 := Real.distInt_le_abs_sub_int (α₀ - Int.fract κ) 0
        rwa [Int.cast_zero, sub_zero, abs_of_nonneg hκ0] at h0
      have hdiv_le : (n : ℝ) / 4 ≤ ((n / 3 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by omega : n ≤ (n / 3) * 4)
      have hpow_le : ((n / 3 : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤
          ((n : ℝ) / 4) ^ (1 - (d ^ ξ : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_le hpow_nonpos
      have hrhs_eq : C₁ * ((n : ℝ) / 4) ^ (1 - (d ^ ξ : ℝ)) =
          (C₁ * (4 : ℝ) ^ ((d ^ ξ : ℝ) - 1)) * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
        ring
      calc Real.distInt (α₀ - Int.fract κ)
          ≤ α₀ - Int.fract κ := hdist_le
        _ ≤ C₁ * ((n / 3 : ℕ) : ℝ) ^ (1 - (d ^ ξ : ℝ)) := hκ_le
        _ ≤ C₁ * ((n : ℝ) / 4) ^ (1 - (d ^ ξ : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC₁.le
        _ = (C₁ * (4 : ℝ) ^ ((d ^ ξ : ℝ) - 1)) * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := hrhs_eq
        _ ≤ C * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ### Exponent $\gamma(k, d)$ and Theorem `\ref{main}` -/

/-- The modulo-one approximation exponent
$\gamma(k, d) = (d^{\lfloor \log_d(k + 1) \rfloor} - 1) / d$. -/
@[expose] noncomputable def rootSumGapExponent (k d : ℕ) : ℝ :=
  ((d : ℝ) ^ Nat.log d (k + 1) - 1) / (d : ℝ)

/-- Definitional equality for `rootSumGapExponent`. -/
theorem rootSumGapExponent_def (k d : ℕ) :
    rootSumGapExponent k d = ((d : ℝ) ^ Nat.log d (k + 1) - 1) / (d : ℝ) := by rfl

/-- Equivalence of `rootSumGapExponent` with the real floor-logarithm formula
$(d^{\lfloor \log_d(k + 1) \rfloor} - 1) / d$ for $d \ge 2$. -/
theorem rootSumGapExponent_eq_floor_logb {k d : ℕ} (hd : 2 ≤ d) :
    rootSumGapExponent k d =
      ((d : ℝ) ^ ⌊Real.logb (d : ℝ) ((k + 1 : ℕ) : ℝ)⌋₊ - 1) / (d : ℝ) := by
  let ξ : ℕ := Nat.log d (k + 1)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hle_logb : (ξ : ℝ) ≤ Real.logb (d : ℝ) ((k + 1 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le hd_gt1 hk_pos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self d (by omega)
  have hlogb_lt : Real.logb (d : ℝ) ((k + 1 : ℕ) : ℝ) < (ξ : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow hd_gt1 hk_pos, ← Nat.cast_add_one, Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega) (k + 1)
  have hfloor : ⌊Real.logb (d : ℝ) ((k + 1 : ℕ) : ℝ)⌋₊ = ξ :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg ξ) hle_logb)).mpr ⟨hle_logb, hlogb_lt⟩
  rw [rootSumGapExponent_def, hfloor]

/-- Lower bound $\gamma(k, d) \ge (k - d + 1) / d^2$ for $d \ge 2$. -/
theorem rootSumGapExponent_ge {k d : ℕ} (hd : 2 ≤ d) :
    ((k : ℝ) - (d : ℝ) + 1) / (d : ℝ) ^ 2 ≤ rootSumGapExponent k d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlt_r : (k : ℝ) + 1 ≤ (d : ℝ) * (d : ℝ) ^ Nat.log d (k + 1) := by
    have hlt' : k + 1 ≤ d * d ^ Nat.log d (k + 1) := by
      rw [← pow_succ']
      exact (Nat.lt_pow_succ_log_self (by omega) (k + 1)).le
    exact_mod_cast hlt'
  have hnum : (k : ℝ) - (d : ℝ) + 1 ≤ (d : ℝ) * ((d : ℝ) ^ Nat.log d (k + 1) - 1) := by linarith
  rw [rootSumGapExponent_def]
  calc ((k : ℝ) - (d : ℝ) + 1) / (d : ℝ) ^ 2
      ≤ ((d : ℝ) * ((d : ℝ) ^ Nat.log d (k + 1) - 1)) / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((d : ℝ) ^ Nat.log d (k + 1) - 1) / (d : ℝ) := by field_simp [hd_pos.ne']

/-- For $d = 2$, $\gamma(k, 2) \ge (k - 1) / 4$. -/
theorem rootSumGapExponent_two_ge (k : ℕ) :
    ((k : ℝ) - 1) / 4 ≤ rootSumGapExponent k 2 := by
  have h := rootSumGapExponent_ge (k := k) (by norm_num : 2 ≤ 2)
  norm_num at h
  linarith

/-- For $d = 2$ and $k = 2^m - 1$, $\gamma(k, 2) = k / 2$. -/
theorem rootSumGapExponent_two_pow_sub_one (m : ℕ) :
    rootSumGapExponent (2 ^ m - 1) 2 = ((2 ^ m - 1 : ℕ) : ℝ) / 2 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [rootSumGapExponent_def, Nat.sub_add_cancel h1, Nat.log_pow (by decide : 1 < 2)]
  push_cast [h1]
  norm_num

/-- Main modulo-one approximation theorem for sums of $d$-th roots: for $k \ge 1$ and $d \ge 2$,
there exists $C > 0$ such that for all $\alpha \in \mathbb{R}$ and $n \ge 1$, there exist
integers $1 \le b_1, \dots, b_k \le n$ with
$\|\sum_{j=1}^k \sqrt[d]{b_j} - \alpha\| \le C n^{-\gamma(k, d)}$. -/
theorem exists_root_sum_distInt_le {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (α : ℝ) (n : ℕ), 1 ≤ n →
      ∃ b : Fin k → ℕ, (∀ j, 1 ≤ b j ∧ b j ≤ n) ∧
        Real.distInt ((∑ j : Fin k, (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ))) - α) ≤
          C * (n : ℝ) ^ (-rootSumGapExponent k d) := by
  classical
  let ξ : ℕ := Nat.log d (k + 1)
  rcases Nat.eq_zero_or_pos ξ with hξ0 | hξ_pos
  · refine ⟨1, zero_lt_one, fun α n hn ↦ ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hn⟩, ?_⟩⟩
    have hγ0 : rootSumGapExponent k d = 0 := by
      rw [rootSumGapExponent_def, show Nat.log d (k + 1) = 0 from hξ0]
      simp
    rw [hγ0, neg_zero, Real.rpow_zero, mul_one]
    exact (Real.distInt_le_half _).trans (by norm_num)
  · have hξ : 1 ≤ ξ := hξ_pos
    obtain ⟨C₁, hC₁, hlast⟩ := exists_pos_coeff_radicalEval_distInt_le hξ hd
    let P : ℕ := ∏ j : Fin ξ, nthPrime (j.1 + 1) ^ (d - 1)
    have hP_pos : 1 ≤ P := Finset.one_le_prod fun j _ ↦
      pow_pos (nthPrime_prime (Nat.le_add_left 1 j.1)).pos _
    have hP_real_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
    have hf_le_P : ∀ f ∈ primePowerSet ξ d, f ≤ P := fun f hf ↦ by
      rcases mem_primePowerSet_iff.mp hf with ⟨a, ha_lt, rfl⟩
      exact Finset.prod_le_prod fun j _ ↦
        Nat.pow_le_pow_right (nthPrime_prime (Nat.le_add_left 1 j.1)).pos
          (by have := ha_lt j; omega)
    have hγ_nonneg : 0 ≤ rootSumGapExponent k d := by
      rw [rootSumGapExponent_def]
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))))
        (Nat.cast_nonneg d)
    let C : ℝ := max ((1 / 2 : ℝ) * ((2 ^ d * P : ℕ) : ℝ) ^ rootSumGapExponent k d)
      (C₁ * (2 * (P : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d ^ ξ : ℝ) - 1))
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C, hC_pos, fun α n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rcases lt_or_ge n (2 ^ d * P) with hn_small | hn_large
    · refine ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hn⟩, ?_⟩
      have hpow_le : ((2 ^ d * P : ℕ) : ℝ) ^ (-rootSumGapExponent k d) ≤
          (n : ℝ) ^ (-rootSumGapExponent k d) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast hn_small.le)
          (neg_nonpos.mpr hγ_nonneg)
      have hhalf_eq : (1 / 2 : ℝ) = ((1 / 2 : ℝ) * ((2 ^ d * P : ℕ) : ℝ) ^ rootSumGapExponent k d) *
          ((2 ^ d * P : ℕ) : ℝ) ^ (-rootSumGapExponent k d) := by
        rw [mul_assoc,
          ← Real.rpow_add (by exact_mod_cast (mul_pos (pow_pos (by norm_num) d) hP_pos))]
        simp
      calc Real.distInt ((∑ _ : Fin k, ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) - α)
          ≤ 1 / 2 := Real.distInt_le_half _
        _ = ((1 / 2 : ℝ) * ((2 ^ d * P : ℕ) : ℝ) ^ rootSumGapExponent k d) *
              ((2 ^ d * P : ℕ) : ℝ) ^ (-rootSumGapExponent k d) := hhalf_eq
        _ ≤ C * (n : ℝ) ^ (-rootSumGapExponent k d) :=
            mul_le_mul (le_max_left _ _) hpow_le
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC_pos.le
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      let N : ℕ := ⌊((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ))⌋₊
      have hN_ge2 : 2 ≤ N := Nat.le_floor <| by
        have h2d : (2 : ℝ) ^ d ≤ (n : ℝ) / (P : ℝ) := by
          rw [le_div_iff₀ hP_real_pos]; exact_mod_cast hn_large
        have hpow := Real.rpow_le_rpow (by positivity) h2d (one_div_nonneg.mpr hd_pos.le)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hpow
      have hN_pos : 1 ≤ N := by omega
      obtain ⟨c, hc_pos, hc_dist⟩ := hlast N α hN_pos
      have hpow_k : d ^ ξ ≤ k + 1 := Nat.pow_log_le_self d (by omega)
      have hcard_pos : (primePowerSetPos ξ d).card = d ^ ξ - 1 := card_primePowerSetPos hξ hd
      let e : primePowerSetPos ξ d ≃ Fin (d ^ ξ - 1) :=
        (Fintype.equivFin (primePowerSetPos ξ d)).trans
          (finCongr (by rw [Fintype.card_coe, hcard_pos]))
      let b : Fin k → ℕ := fun j ↦
        if hj : j.1 < d ^ ξ - 1 then
          (c (e.symm ⟨j.1, hj⟩)).natAbs ^ d * (e.symm ⟨j.1, hj⟩).1
        else 1
      have hNdP_le_n : N ^ d * P ≤ n := by
        have hN_le : (N : ℝ) ≤ ((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Nat.floor_le (Real.rpow_nonneg (div_nonneg hn_pos.le hP_real_pos.le) _)
        have hNd : (N : ℝ) ^ d ≤ (n : ℝ) / (P : ℝ) := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (Nat.cast_nonneg d)
          rwa [Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hn_pos.le hP_real_pos.le),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one] at h1
        have hcast : ((N ^ d * P : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast
          exact (le_div_iff₀ hP_real_pos).mp hNd
        exact Nat.cast_le.mp hcast
      refine ⟨b, fun j ↦ ?_, ?_⟩
      · dsimp [b]
        split_ifs with hj
        · let f := e.symm ⟨j.1, hj⟩
          have hf_pos : 1 ≤ f.1 := by
            rcases mem_primePowerSet_iff.mp (mem_primePowerSetPos_iff.mp f.2).1 with ⟨a, _, ha_eq⟩
            rw [← ha_eq]
            exact Finset.one_le_prod fun i _ ↦
              pow_pos (nthPrime_prime (Nat.le_add_left 1 i.1)).pos _
          have hf_le : f.1 ≤ P := hf_le_P f.1 (mem_primePowerSetPos_iff.mp f.2).1
          have hc_range := hc_pos f
          have hc_nat_pos : 1 ≤ (c f).natAbs := by omega
          have hc_nat_le : (c f).natAbs ≤ N := by omega
          refine ⟨Nat.mul_pos (pow_pos hc_nat_pos d) hf_pos, ?_⟩
          exact (Nat.mul_le_mul (Nat.pow_le_pow_left hc_nat_le d) hf_le).trans hNdP_le_n
        · exact ⟨le_rfl, hn⟩
      · have hsum_eq : (∑ j : Fin k, (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ))) =
            radicalEval ξ d c +
              (((Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < d ^ ξ - 1)).card : ℕ) : ℤ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.1 < d ^ ξ - 1)]
          congr 1
          · rw [radicalEval_def]
            refine Finset.sum_bij (fun j hj ↦ e.symm ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
            · intro j₁ hj₁ j₂ hj₂ h
              exact Fin.ext (congrArg (fun x : Fin (d ^ ξ - 1) ↦ x.1) (e.symm.injective h))
            · intro f _
              exact ⟨⟨(e f).1, by have := (e f).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e f).2⟩, by simp⟩
            · intro j hj
              have hj' : j.1 < d ^ ξ - 1 := (Finset.mem_filter.mp hj).2
              let f := e.symm ⟨j.1, hj'⟩
              have hb_j : b j = (c f).natAbs ^ d * f.1 := dite_eq_left hj'
              rw [hb_j]
              push_cast
              rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _),
                ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
                mul_one_div_cancel hd_pos.ne', Real.rpow_one,
                ← Int.cast_natCast, Int.natAbs_of_nonneg (hc_pos f).1.le]
          · have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < d ^ ξ - 1),
                (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
                ∑ _ ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < d ^ ξ - 1), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [show b j = 1 from dite_eq_right (Finset.mem_filter.mp hj).2,
                Nat.cast_one, Real.one_rpow]
            rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]; simp
        rw [hsum_eq, show radicalEval ξ d c +
            (((Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < d ^ ξ - 1)).card : ℕ) : ℤ) - α =
            (radicalEval ξ d c - α) +
              (((Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < d ^ ξ - 1)).card : ℕ) : ℤ) by ring,
          Real.distInt_add_intCast]
        have hN_low : ((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / 2 ≤ (N : ℝ) := by
          have hlt := Nat.lt_floor_add_one (((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
          have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
          linarith
        have hN_rpow : (N : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤
            (((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / 2) ^ (1 - (d ^ ξ : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_low (one_sub_pow_nonpos (by omega))
        have hrhs_eq : C₁ * (((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / 2) ^ (1 - (d ^ ξ : ℝ)) =
            (C₁ * (2 * (P : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d ^ ξ : ℝ) - 1)) *
              (n : ℝ) ^ (-rootSumGapExponent k d) := by
          have hbase_eq : ((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / 2 =
              (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 * (P : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
            rw [Real.div_rpow hn_pos.le hP_real_pos.le]; ring
          have hexp_eq : ((1 : ℝ) / (d : ℝ)) * (1 - (d ^ ξ : ℝ)) = -rootSumGapExponent k d := by
            rw [rootSumGapExponent_def]
            change ((1 : ℝ) / (d : ℝ)) * (1 - (d ^ ξ : ℝ)) = -(((d : ℝ) ^ ξ - 1) / (d : ℝ))
            ring
          rw [hbase_eq, Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub,
            ← Real.rpow_mul hn_pos.le, hexp_eq]
          ring
        calc Real.distInt (radicalEval ξ d c - α)
            ≤ C₁ * (N : ℝ) ^ (1 - (d ^ ξ : ℝ)) := hc_dist
          _ ≤ C₁ * (((n : ℝ) / (P : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / 2) ^ (1 - (d ^ ξ : ℝ)) :=
              mul_le_mul_of_nonneg_left hN_rpow hC₁.le
          _ = (C₁ * (2 * (P : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d ^ ξ : ℝ) - 1)) *
                (n : ℝ) ^ (-rootSumGapExponent k d) := hrhs_eq
          _ ≤ C * (n : ℝ) ^ (-rootSumGapExponent k d) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)

/-! ### Improved exponent $\gamma^*(k, d)$ -/

/-- The improved modulo-one approximation exponent $\gamma^*(k, d)$, equal to $1 - 1/d$ for
$k = 1$, $3/2 - 1/d$ for $k = 2$, and $\max(3/2 - 1/d, \gamma(k, d))$ for $k \ge 3$. -/
@[expose] noncomputable def improvedRootSumGapExponent (k d : ℕ) : ℝ :=
  if k = 1 then 1 - 1 / (d : ℝ)
  else if k = 2 then 3 / 2 - 1 / (d : ℝ)
  else max (3 / 2 - 1 / (d : ℝ)) (rootSumGapExponent k d)

/-- Definitional equality for `improvedRootSumGapExponent`. -/
theorem improvedRootSumGapExponent_def (k d : ℕ) :
    improvedRootSumGapExponent k d =
      if k = 1 then 1 - 1 / (d : ℝ)
      else if k = 2 then 3 / 2 - 1 / (d : ℝ)
      else max (3 / 2 - 1 / (d : ℝ)) (rootSumGapExponent k d) := by rfl

/-- For $k = 2$ and $d = 2$, $\gamma^*(2, 2) = 1$. -/
theorem improvedRootSumGapExponent_two_two : improvedRootSumGapExponent 2 2 = 1 := by
  rw [improvedRootSumGapExponent_def]
  norm_num

private lemma exists_root_sum_distInt_le_three_halves {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (α : ℝ) (n : ℕ), 1 ≤ n →
      ∃ b : Fin k → ℕ, (∀ j, 1 ≤ b j ∧ b j ≤ n) ∧
        Real.distInt ((∑ j : Fin k, (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ))) - α) ≤
          C * (n : ℝ) ^ (-(3 / 2 - 1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hθ0 : (0 : ℝ) < (1 : ℝ) / (d : ℝ) := one_div_pos.mpr hd_pos
  have hθ_le : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  obtain ⟨C, hC, htwo⟩ := exists_two_rpow_distInt_le hθ0 (by linarith) (by linarith)
  refine ⟨C, hC, fun α n hn ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := htwo n α hn
  rw [Finset.mem_Icc] at hu hv
  let b : Fin k → ℕ := fun j ↦ if j.1 = 0 then u else if j.1 = 1 then v else 1
  refine ⟨b, fun j ↦ by dsimp [b]; split_ifs <;> [exact hu; exact hv; exact ⟨le_rfl, hn⟩], ?_⟩
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hj01 : j1 ≠ j0 := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [j0, j1] at hv
    omega
  have hsum_eq : (∑ j : Fin k, (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ))) =
      (u : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + (v : ℝ) ^ ((1 : ℝ) / (d : ℝ)) +
        (((Finset.univ.erase j0).erase j1).card : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase (Finset.univ.erase j0) _
        (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j1⟩)]
    have hb0 : b j0 = u := by simp [b, j0]
    have hb1 : b j1 = v := by simp [b, j1]
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
        (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
        (((Finset.univ.erase j0).erase j1).card : ℤ) := by
      have hconst : ∑ j ∈ (Finset.univ.erase j0).erase j1,
          (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
          ∑ _ ∈ (Finset.univ.erase j0).erase j1, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hval0 : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        have hval1 : j.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
        have hbj : b j = 1 := by
          dsimp [b]
          rw [ite_eq_right hval0, ite_eq_right hval1]
        rw [hbj, Nat.cast_one, Real.one_rpow]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, Int.cast_natCast]
    rw [hb0, hb1, hrest, add_assoc]
  rw [hsum_eq, show (u : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + (v : ℝ) ^ ((1 : ℝ) / (d : ℝ)) +
      ((((Finset.univ.erase j0).erase j1).card : ℤ) : ℝ) - α =
      ((u : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + (v : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - α) +
        ((((Finset.univ.erase j0).erase j1).card : ℤ) : ℝ) by ring,
    Real.distInt_add_intCast]
  simpa [show (1 : ℝ) / (d : ℝ) - 3 / 2 = -(3 / 2 - 1 / (d : ℝ)) by ring] using huv

/-- Improved modulo-one approximation theorem for sums of $d$-th roots with exponent
$\gamma^*(k, d)$. -/
theorem exists_root_sum_distInt_le_improved {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (α : ℝ) (n : ℕ), 1 ≤ n →
      ∃ b : Fin k → ℕ, (∀ j, 1 ≤ b j ∧ b j ≤ n) ∧
        Real.distInt ((∑ j : Fin k, (b j : ℝ) ^ ((1 : ℝ) / (d : ℝ))) - α) ≤
          C * (n : ℝ) ^ (-improvedRootSumGapExponent k d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hθ0 : (0 : ℝ) < (1 : ℝ) / (d : ℝ) := one_div_pos.mpr hd_pos
  have hθ1 : (1 : ℝ) / (d : ℝ) < 1 :=
    (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : 1 < d))
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨C, hC, hsingle⟩ := exists_single_rpow_distInt_le hθ0 hθ1
    refine ⟨C, hC, fun α n hn ↦ ?_⟩
    obtain ⟨a, ha, hda⟩ := hsingle n α hn
    refine ⟨fun _ ↦ a, fun _ ↦ Finset.mem_Icc.mp ha, ?_⟩
    rw [Fin.sum_univ_one, improvedRootSumGapExponent_def, ite_eq_left rfl]
    simpa [show (1 : ℝ) / (d : ℝ) - 1 = -(1 - 1 / (d : ℝ)) by ring] using hda
  · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
    · obtain ⟨C, hC, htwo⟩ := exists_root_sum_distInt_le_three_halves (k := 2) le_rfl hd
      refine ⟨C, hC, fun α n hn ↦ ?_⟩
      obtain ⟨b, hb, hdb⟩ := htwo α n hn
      refine ⟨b, hb, ?_⟩
      rw [improvedRootSumGapExponent_def, ite_eq_right (by norm_num), ite_eq_left rfl]
      exact hdb
    · have hk1 : k ≠ 1 := by omega
      have hk2' : k ≠ 2 := by omega
      rcases le_total (3 / 2 - 1 / (d : ℝ)) (rootSumGapExponent k d) with hle | hge
      · obtain ⟨C, hC, hmain⟩ := exists_root_sum_distInt_le hk hd
        refine ⟨C, hC, fun α n hn ↦ ?_⟩
        obtain ⟨b, hb, hdb⟩ := hmain α n hn
        refine ⟨b, hb, ?_⟩
        rw [improvedRootSumGapExponent_def, ite_eq_right hk1, ite_eq_right hk2',
          max_eq_right hle]
        exact hdb
      · obtain ⟨C, hC, htwo⟩ := exists_root_sum_distInt_le_three_halves (by omega : 2 ≤ k) hd
        refine ⟨C, hC, fun α n hn ↦ ?_⟩
        obtain ⟨b, hb, hdb⟩ := htwo α n hn
        refine ⟨b, hb, ?_⟩
        rw [improvedRootSumGapExponent_def, ite_eq_right hk1, ite_eq_right hk2',
          max_eq_left hge]
        exact hdb

end Papers.arxiv_2503_15789
