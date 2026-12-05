module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "MacWilliams Theory over Zk and nu-functions over Lattices", arXiv:2504.17589 (v1),
   https://arxiv.org/abs/2504.17589v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17589.Defs
public import Papers.arxiv_2504_17589.LatticeNuFunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# Section 4 Counterexamples and Source Erratum

Formalization of Solé's 1995 conjectured MacWilliams-type identity for the lattice $\nu$-function
(Equation (1.7)), closed-form one-dimensional $\nu$-function formulas on $k\mathbb{Z}$ and
$(1/k)\mathbb{Z}$, the Section 4 counterexamples at $k = 5$ and $k = 3$, and a counterexample to
the printed homogeneous Klemm identity (Equation (1.4)), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_17589.soleNuConjecture`: Solé's 1995 conjectured $\nu$-function identity
  (Equation (1.7)).
* `Papers.arxiv_2504_17589.nuFunction_smul_constructionALattice_one_bot`,
  `Papers.arxiv_2504_17589.nuFunction_constructionALattice_bot_oneDim`, and
  `Papers.arxiv_2504_17589.nuFunction_dual_constructionALattice_bot_oneDim`: closed-form
  formulas for $\nu_{c\mathbb{Z}}(z)$ on $A_k(\{0\})$ and its dual in dimension one.
* `Papers.arxiv_2504_17589.soleNuConjecture_counterexample_k5` and
  `Papers.arxiv_2504_17589.soleNuConjecture_counterexample_k3`: explicit counterexamples to
  Solé's conjecture for $A_5(\{0\})$ and $A_3(\{0\})$ (Section 4).
* `Papers.arxiv_2504_17589.klemm_homogeneous_printed_false`: counterexample to the printed
  homogeneous Klemm identity with swapped polynomial arguments (Equation (1.4)).

## Source correspondence

* `main.tex` line 58 (printed Equation (1.4) argument swap).
* `main.tex` lines 104–107 (Solé's conjecture, Equation (1.7)).
* `main.tex` lines 492–547 (Section 4, Equation (4.1), Table 1).
-/

public section

namespace Papers.arxiv_2504_17589

open scoped BigOperators Pointwise

section ConjecturePredicate

/-- Solé's conjectured MacWilliams-type relation between the $\nu$-function of a rank-$n$
lattice $\Lambda \subset \mathbb{R}^n$ and that of its dual lattice $\Lambda^*$. -/
def soleNuConjecture {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (α β : ℝ) : Prop :=
  (2 : ℝ) ^ ((n : ℝ) / 2) * nuFunction (ZLattice.dual Λ) (Real.tanh (β / 2) ^ (2 : ℝ)) =
    ZLattice.covolume Λ * Real.sinh (2 * β) ^ ((n : ℝ) / 2) * nuFunction Λ (Real.tanh (α / 2))

@[simp]
theorem soleNuConjecture_iff {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (α β : ℝ) :
    soleNuConjecture Λ α β ↔
      (2 : ℝ) ^ ((n : ℝ) / 2) * nuFunction (ZLattice.dual Λ) (Real.tanh (β / 2) ^ (2 : ℝ)) =
        ZLattice.covolume Λ * Real.sinh (2 * β) ^ ((n : ℝ) / 2) *
          nuFunction Λ (Real.tanh (α / 2)) :=
  Iff.rfl

end ConjecturePredicate

section OneDimensionalNuFunction

/-- The standard one-dimensional integer lattice viewed as Construction $A_1(\{0\})$. -/
private noncomputable def unitLatticeOneDim : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
  constructionALattice 1 (⊥ : Submodule (ZMod 1) (Fin 1 → ZMod 1))

private noncomputable instance : DiscreteTopology unitLatticeOneDim :=
  instDiscreteTopologyConstructionALattice 1 (⊥ : Submodule (ZMod 1) (Fin 1 → ZMod 1))

private noncomputable instance : IsZLattice ℝ unitLatticeOneDim :=
  instIsZLatticeConstructionALattice 1 (⊥ : Submodule (ZMod 1) (Fin 1 → ZMod 1))

private lemma mem_unitLatticeOneDim (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitLatticeOneDim ↔
      ∃ m : ℤ, x = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (m : ℝ)) := by
  rw [unitLatticeOneDim, mem_constructionALattice]
  constructor
  · rintro ⟨z, -, rfl⟩
    exact ⟨z 0, by ext i; fin_cases i; rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨fun _ ↦ m, ?_, rfl⟩
    rw [Submodule.mem_bot]
    ext i
    exact Subsingleton.elim _ _

private lemma dual_unitLatticeOneDim : ZLattice.dual unitLatticeOneDim = unitLatticeOneDim := by
  ext x
  rw [ZLattice.mem_dual, mem_unitLatticeOneDim]
  constructor
  · intro hx
    let e₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    have he₁ : e₁ ∈ unitLatticeOneDim :=
      (mem_unitLatticeOneDim e₁).mpr ⟨1, by ext i; simp [e₁]⟩
    obtain ⟨m, hm⟩ := hx e₁ he₁
    have hinner : inner ℝ x e₁ = x 0 := by simp [PiLp.inner_apply, e₁]
    refine ⟨m, ?_⟩
    ext i
    fin_cases i
    change x.ofLp 0 = (m : ℝ)
    linarith
  · rintro ⟨m, rfl⟩ y hy
    obtain ⟨r, rfl⟩ := (mem_unitLatticeOneDim y).mp hy
    refine ⟨m * r, ?_⟩
    simp [PiLp.inner_apply, mul_comm]

private lemma covolume_unitLatticeOneDim : ZLattice.covolume unitLatticeOneDim = 1 := by
  have htop : (⊥ : Submodule (ZMod 1) (Fin 1 → ZMod 1)) = ⊤ := Subsingleton.elim _ _
  have hspan :
      unitLatticeOneDim = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ)) := by
    rw [unitLatticeOneDim, htop, constructionALattice_top_eq_span_basisFun 1 1]
  have hfd : MeasureTheory.IsAddFundamentalDomain unitLatticeOneDim
      (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis)
      MeasureTheory.volume := by
    rw [hspan]
    exact ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      MeasureTheory.volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain unitLatticeOneDim MeasureTheory.volume hfd,
    (EuclideanSpace.basisFun (Fin 1) ℝ).volume_real_fundamentalDomain]

private lemma constructionALattice_bot_oneDim_eq_smul (k : ℕ) :
    constructionALattice k (⊥ : Submodule (ZMod k) (Fin 1 → ZMod k)) =
      (k : ℝ) • unitLatticeOneDim := by
  ext x
  rw [mem_constructionALattice, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : (z 0 : ZMod k) = 0 := congrFun ((Submodule.mem_bot _).mp hz) 0
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0) k).mp hz0
    refine ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (m : ℝ)),
      (mem_unitLatticeOneDim _).mpr ⟨m, rfl⟩, ?_⟩
    ext i
    fin_cases i
    simp [hm]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := (mem_unitLatticeOneDim y).mp hy
    refine ⟨fun _ ↦ (k : ℤ) * m, ?_, ?_⟩
    · rw [Submodule.mem_bot]; ext i; simp
    · ext i; simp

private lemma dual_constructionALattice_bot_oneDim (k : ℕ) [NeZero k] :
    ZLattice.dual (constructionALattice k (⊥ : Submodule (ZMod k) (Fin 1 → ZMod k))) =
      (k : ℝ)⁻¹ • unitLatticeOneDim := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [constructionALattice_bot_oneDim_eq_smul k, ZLattice.dual_smul unitLatticeOneDim hk,
    dual_unitLatticeOneDim]

private lemma covolume_constructionALattice_bot_oneDim (k : ℕ) :
    ZLattice.covolume (constructionALattice k (⊥ : Submodule (ZMod k) (Fin 1 → ZMod k))) =
      (k : ℝ) := by
  rw [constructionALattice_bot_oneDim_eq_smul k,
    ZLattice.covolume_smul unitLatticeOneDim MeasureTheory.volume, covolume_unitLatticeOneDim]
  simp

private noncomputable def smulUnitLatticeEquiv {c : ℝ} (hc : c ≠ 0) :
    ℤ ≃ ↥((c : ℝ) • unitLatticeOneDim) where
  toFun m :=
    ⟨c • (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (m : ℝ)),
      Submodule.smul_mem_pointwise_smul _ c unitLatticeOneDim
        ((mem_unitLatticeOneDim _).mpr ⟨m, rfl⟩)⟩
  invFun x := ⌊c⁻¹ * (x : EuclideanSpace ℝ (Fin 1)) 0⌋
  left_inv m := by simp [inv_mul_cancel_left₀ hc]
  right_inv x := Subtype.ext <| by
    obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.2
    obtain ⟨m, rfl⟩ := (mem_unitLatticeOneDim y).mp hy
    ext i
    fin_cases i
    simp [inv_mul_cancel_left₀ hc, ← hxy]

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' m : ℤ, f m) = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (Int.negSucc k) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq f]
  exact Summable.tsum_sum (hf.comp_injective Nat.cast_injective)
    (hf.comp_injective fun _ _ h ↦ Int.negSucc.inj h)

private lemma tsum_int_natAbs_pow {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (∑' m : ℤ, w ^ m.natAbs) = (1 + w) / (1 - w) := by
  have hsummable : Summable fun m : ℤ ↦ w ^ m.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨summable_geometric_of_lt_one hw0 hw1,
      by simpa using summable_geometric_of_lt_one hw0 hw1⟩
  rw [tsum_int_split hsummable]
  have hpos : (∑' k : ℕ, w ^ (k : ℤ).natAbs) = (1 - w)⁻¹ := by
    simpa using tsum_geometric_of_lt_one hw0 hw1
  have hneg : (∑' k : ℕ, w ^ (Int.negSucc k).natAbs) = w * (1 - w)⁻¹ := by
    have hpow : ∀ k : ℕ, w ^ (Int.negSucc k).natAbs = w * w ^ k := fun k ↦ by
      simp [Int.natAbs_negSucc, pow_succ']
    simp_rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hw0 hw1]
  rw [hpos, hneg]
  have hd : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.ne'
  field_simp [hd]

private lemma nuFunction_of_equiv_int {S : Submodule ℤ (EuclideanSpace ℝ (Fin 1))}
    (e : ℤ ≃ S) {c z : ℝ} (hc : 0 < c) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hl1 : ∀ m : ℤ, l1Norm ((e m : EuclideanSpace ℝ (Fin 1))) = c * (m.natAbs : ℝ)) :
    nuFunction S z = (1 + z ^ c) / (1 - z ^ c) := by
  rw [nuFunction_apply, ← e.tsum_eq]
  have hterm : ∀ m : ℤ, z ^ l1Norm ((e m : EuclideanSpace ℝ (Fin 1))) = (z ^ c) ^ m.natAbs :=
    fun m ↦ by rw [hl1 m, Real.rpow_mul hz0, Real.rpow_natCast]
  simp_rw [hterm]
  exact tsum_int_natAbs_pow (Real.rpow_nonneg hz0 c) (Real.rpow_lt_one hz0 hz1 hc)

/-- Closed-form $\nu$-function of the scaled one-dimensional integer lattice $c\mathbb{Z}$ for
$c > 0$ and $0 \le z < 1$: $\nu_{c\mathbb{Z}}(z) = (1 + z^c) / (1 - z^c)$. -/
theorem nuFunction_smul_constructionALattice_one_bot {c z : ℝ} (hc : 0 < c) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    nuFunction ((c : ℝ) • constructionALattice 1 (⊥ : Submodule (ZMod 1) (Fin 1 → ZMod 1))) z =
      (1 + z ^ c) / (1 - z ^ c) := by
  change nuFunction ((c : ℝ) • unitLatticeOneDim) z = _
  refine nuFunction_of_equiv_int (smulUnitLatticeEquiv hc.ne') hc hz0 hz1 fun m ↦ ?_
  have hcoord : ((smulUnitLatticeEquiv hc.ne' m : EuclideanSpace ℝ (Fin 1)) 0) = c * (m : ℝ) := rfl
  rw [l1Norm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcoord,
    abs_mul, abs_of_pos hc, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Closed-form $\nu$-function of the one-dimensional Construction $A_k(\{0\}) = k\mathbb{Z}$
lattice for $k \ge 1$ and $0 \le z < 1$. -/
theorem nuFunction_constructionALattice_bot_oneDim (k : ℕ) [NeZero k] {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    nuFunction (constructionALattice k (⊥ : Submodule (ZMod k) (Fin 1 → ZMod k))) z =
      (1 + z ^ (k : ℝ)) / (1 - z ^ (k : ℝ)) := by
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  rw [constructionALattice_bot_oneDim_eq_smul k]
  exact nuFunction_smul_constructionALattice_one_bot hk hz0 hz1

/-- Closed-form $\nu$-function of the dual lattice $A_k(\{0\})^* = (1/k)\mathbb{Z}$ in dimension
one for $k \ge 1$ and $0 \le z < 1$. -/
theorem nuFunction_dual_constructionALattice_bot_oneDim (k : ℕ) [NeZero k] {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    nuFunction (ZLattice.dual (constructionALattice k (⊥ : Submodule (ZMod k) (Fin 1 → ZMod k))))
        z =
      (1 + z ^ ((k : ℝ)⁻¹)) / (1 - z ^ ((k : ℝ)⁻¹)) := by
  have hk : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  rw [dual_constructionALattice_bot_oneDim k]
  exact nuFunction_smul_constructionALattice_one_bot hk hz0 hz1

end OneDimensionalNuFunction

section HyperbolicBounds

private lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2719 / 1000 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma tanh_one_bounds : (761 / 1000 : ℝ) < Real.tanh 1 ∧ Real.tanh 1 < 763 / 1000 := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have htanh : Real.tanh 1 = (Real.exp 1 ^ 2 - 1) / (Real.exp 1 ^ 2 + 1) := by
    rw [Real.tanh_eq, Real.exp_neg, sq]
    field_simp [he_pos.ne']
  have hsq_lo : (2718 / 1000 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have hsq_hi : Real.exp 1 ^ 2 < (2719 / 1000 : ℝ) ^ 2 := by nlinarith
  rw [htanh]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

private lemma tanh_half_one_bounds :
    (461 / 1000 : ℝ) < Real.tanh (1 / 2) ∧ Real.tanh (1 / 2) < 463 / 1000 := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he2_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have htanh : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq, Real.exp_neg, ← hsq]
    field_simp [he2_pos.ne']
  rw [htanh]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

private lemma tanh_neg_half_log_tanh_one_eq :
    Real.tanh ((-Real.log (Real.tanh 1) / 2) / 2) =
      (1 - Real.sqrt (Real.tanh 1)) / (1 + Real.sqrt (Real.tanh 1)) := by
  set t := Real.tanh 1
  have ht_pos : 0 < t := by linarith [tanh_one_bounds.1]
  set β := -Real.log t / 2
  have hexp_half_pos : 0 < Real.exp (β / 2) := Real.exp_pos _
  have hexp_sq : Real.exp (β / 2) ^ 2 = Real.exp β := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have htanh : Real.tanh (β / 2) = (Real.exp β - 1) / (Real.exp β + 1) := by
    rw [Real.tanh_eq, Real.exp_neg, ← hexp_sq]
    field_simp [hexp_half_pos.ne']
  have hexp_beta : Real.exp β = (Real.sqrt t)⁻¹ := by
    rw [show β = -(Real.log t / 2) by dsimp [β]; ring, Real.exp_neg]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos]
    ring_nf
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  rw [htanh, hexp_beta]
  field_simp [hs_pos.ne']

private lemma sqrt_tanh_one_bounds :
    (872 / 1000 : ℝ) < Real.sqrt (Real.tanh 1) ∧ Real.sqrt (Real.tanh 1) < 874 / 1000 := by
  obtain ⟨ht_lo, ht_hi⟩ := tanh_one_bounds
  have hs_nonneg : 0 ≤ Real.sqrt (Real.tanh 1) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (Real.tanh 1) ^ 2 = Real.tanh 1 := Real.sq_sqrt (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma tanh_neg_half_log_tanh_one_bounds :
    (67 / 1000 : ℝ) < Real.tanh ((-Real.log (Real.tanh 1) / 2) / 2) ∧
      Real.tanh ((-Real.log (Real.tanh 1) / 2) / 2) < 69 / 1000 := by
  rw [tanh_neg_half_log_tanh_one_eq]
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_tanh_one_bounds
  set s := Real.sqrt (Real.tanh 1)
  exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith,
    by rw [div_lt_iff₀ (by linarith)]; linarith⟩

private lemma sinh_neg_log_tanh_one_bounds :
    (273 / 1000 : ℝ) < Real.sinh (2 * (-Real.log (Real.tanh 1) / 2)) ∧
      Real.sinh (2 * (-Real.log (Real.tanh 1) / 2)) < 277 / 1000 := by
  obtain ⟨ht_lo, ht_hi⟩ := tanh_one_bounds
  set t := Real.tanh 1
  have ht_pos : 0 < t := by linarith
  have h2β : 2 * (-Real.log t / 2) = -Real.log t := by ring
  rw [h2β, Real.sinh_eq, Real.exp_neg, neg_neg, Real.exp_log ht_pos]
  have hinv : (t⁻¹ - t) / 2 = (1 - t ^ 2) / (2 * t) := by
    field_simp [ht_pos.ne']
  rw [hinv]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

private lemma sinh_two_bounds : (362 / 100 : ℝ) < Real.sinh 2 ∧ Real.sinh 2 < 364 / 100 := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsinh : Real.sinh 2 = (Real.exp 1 ^ 4 - 1) / (2 * Real.exp 1 ^ 2) := by
    rw [Real.sinh_eq, Real.exp_neg,
      show Real.exp 2 = Real.exp 1 ^ 2 by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]]
    field_simp [he_pos.ne']
  have he2_lo : (2718 / 1000 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have he2_hi : Real.exp 1 ^ 2 < (2719 / 1000 : ℝ) ^ 2 := by nlinarith
  have he4_lo : (2718 / 1000 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by nlinarith
  have he4_hi : Real.exp 1 ^ 4 < (2719 / 1000 : ℝ) ^ 4 := by nlinarith
  rw [hsinh]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

private lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  have hs_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

end HyperbolicBounds

section Counterexamples

/-- Section 4 main counterexample: for $n = 1$, $k = 5$, $C = \{0\} \subseteq \mathbb{Z}_5^1$,
$\Lambda = A_5(C) = 5\mathbb{Z}$, $\alpha = 1$, and $\beta = -\frac{1}{2}\log(\tanh 1)$ (so
$e^{-2\beta} = \tanh \alpha$), Solé's conjectured relation fails. -/
theorem soleNuConjecture_counterexample_k5 :
    let C : Submodule (ZMod 5) (Fin 1 → ZMod 5) := ⊥
    ¬ soleNuConjecture (constructionALattice 5 C) 1 (-Real.log (Real.tanh 1) / 2) := by
  dsimp only
  set C : Submodule (ZMod 5) (Fin 1 → ZMod 5) := ⊥
  set Λ := constructionALattice 5 C
  set β : ℝ := -Real.log (Real.tanh 1) / 2
  intro hconj
  rw [soleNuConjecture_iff] at hconj
  have hu_bounds := tanh_half_one_bounds
  have hu0 : 0 ≤ Real.tanh (1 / 2) := by linarith
  have hu1 : Real.tanh (1 / 2) < 1 := by linarith
  have hnu_Λ : nuFunction Λ (Real.tanh (1 / 2)) =
      (1 + Real.tanh (1 / 2) ^ (5 : ℝ)) / (1 - Real.tanh (1 / 2) ^ (5 : ℝ)) :=
    nuFunction_constructionALattice_bot_oneDim 5 hu0 hu1
  set w : ℝ := Real.tanh (β / 2) ^ (2 : ℝ)
  have hw_eq : w = Real.tanh (β / 2) ^ 2 := Real.rpow_two (Real.tanh (β / 2))
  have hw0 : 0 ≤ w := by rw [hw_eq]; exact sq_nonneg _
  have hw1 : w < 1 := by
    rw [hw_eq, sq_lt_one_iff_abs_lt_one]
    exact Real.abs_tanh_lt_one (β / 2)
  have hnu_dual : nuFunction (ZLattice.dual Λ) w =
      (1 + w ^ ((5 : ℝ)⁻¹)) / (1 - w ^ ((5 : ℝ)⁻¹)) :=
    nuFunction_dual_constructionALattice_bot_oneDim 5 hw0 hw1
  have hcov : ZLattice.covolume Λ = 5 := by
    simpa [Λ, C] using covolume_constructionALattice_bot_oneDim 5
  have h2pow : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt 2 := by
    norm_num [Real.sqrt_eq_rpow]
  have hsinh_nonneg : 0 ≤ Real.sinh (2 * β) := by linarith [sinh_neg_log_tanh_one_bounds]
  have hsinh_pow : Real.sinh (2 * β) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (Real.sinh (2 * β)) := by
    norm_num [Real.sqrt_eq_rpow]
  rw [h2pow, hnu_dual, hcov, hsinh_pow, hnu_Λ] at hconj
  set r : ℝ := w ^ ((5 : ℝ)⁻¹)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hw0 _
  have hr5 : r ^ 5 = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]
    norm_num
  have hβ_half := tanh_neg_half_log_tanh_one_bounds
  have hw_bounds : (67 / 1000 : ℝ) ^ 2 < w ∧ w < (69 / 1000 : ℝ) ^ 2 := by
    rw [hw_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  have hr_lo : (339 / 1000 : ℝ) < r := by
    by_contra hle
    push Not at hle
    have hp : r ^ 5 ≤ (339 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ hr0 hle 5
    linarith [hw_bounds.1, hr5]
  have hr_hi : r < 344 / 1000 := by
    by_contra hge
    push Not at hge
    have hp : (344 / 1000 : ℝ) ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
    linarith [hw_bounds.2, hr5]
  have hleft_factor_lo : (2025 / 1000 : ℝ) < (1 + r) / (1 - r) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hlhs_lo : (286 / 100 : ℝ) < Real.sqrt 2 * ((1 + r) / (1 - r)) := by
    have hsqrt2 := sqrt_two_bounds
    nlinarith
  have hu_pow5_hi : Real.tanh (1 / 2) ^ (5 : ℝ) < 11 / 500 := by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    have hpow : Real.tanh (1 / 2) ^ 5 < (463 / 1000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hu_bounds.2 hu0 (by decide)
    linarith
  have hu_pow5_nonneg : 0 ≤ Real.tanh (1 / 2) ^ (5 : ℝ) := Real.rpow_nonneg hu0 _
  have hright_nu_hi :
      (1 + Real.tanh (1 / 2) ^ (5 : ℝ)) / (1 - Real.tanh (1 / 2) ^ (5 : ℝ)) < 105 / 100 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hsqrt_sinh_hi : Real.sqrt (Real.sinh (2 * β)) < 527 / 1000 := by
    have hsq : Real.sqrt (Real.sinh (2 * β)) ^ 2 = Real.sinh (2 * β) := Real.sq_sqrt hsinh_nonneg
    have hnonneg : 0 ≤ Real.sqrt (Real.sinh (2 * β)) := Real.sqrt_nonneg _
    nlinarith [sinh_neg_log_tanh_one_bounds.2]
  have hsqrt_sinh_nonneg : 0 ≤ Real.sqrt (Real.sinh (2 * β)) := Real.sqrt_nonneg _
  have hrhs_hi : 5 * Real.sqrt (Real.sinh (2 * β)) *
      ((1 + Real.tanh (1 / 2) ^ (5 : ℝ)) / (1 - Real.tanh (1 / 2) ^ (5 : ℝ))) < 277 / 100 := by
    nlinarith
  linarith

/-- Section 4 Table 1 counterexample at $k = 3$: for $n = 1$, $k = 3$,
$C = \{0\} \subseteq \mathbb{Z}_3^1$, $\Lambda = A_3(C) = 3\mathbb{Z}$, $\beta = 1$, and
$\alpha = -\frac{1}{2}\log(\tanh 1)$ (so $e^{-2\alpha} = \tanh \beta$), Solé's conjectured
relation fails. -/
theorem soleNuConjecture_counterexample_k3 :
    let C : Submodule (ZMod 3) (Fin 1 → ZMod 3) := ⊥
    ¬ soleNuConjecture (constructionALattice 3 C) (-Real.log (Real.tanh 1) / 2) 1 := by
  dsimp only
  set C : Submodule (ZMod 3) (Fin 1 → ZMod 3) := ⊥
  set Λ := constructionALattice 3 C
  set α : ℝ := -Real.log (Real.tanh 1) / 2
  intro hconj
  rw [soleNuConjecture_iff] at hconj
  have hα_bounds := tanh_neg_half_log_tanh_one_bounds
  have hα0 : 0 ≤ Real.tanh (α / 2) := by linarith
  have hα1 : Real.tanh (α / 2) < 1 := by linarith
  have hnu_Λ : nuFunction Λ (Real.tanh (α / 2)) =
      (1 + Real.tanh (α / 2) ^ (3 : ℝ)) / (1 - Real.tanh (α / 2) ^ (3 : ℝ)) :=
    nuFunction_constructionALattice_bot_oneDim 3 hα0 hα1
  set w : ℝ := Real.tanh (1 / 2) ^ (2 : ℝ)
  have hw_eq : w = Real.tanh (1 / 2) ^ 2 := Real.rpow_two (Real.tanh (1 / 2))
  have hu_bounds := tanh_half_one_bounds
  have hu0 : 0 ≤ Real.tanh (1 / 2) := by linarith
  have hw0 : 0 ≤ w := by rw [hw_eq]; exact sq_nonneg _
  have hw1 : w < 1 := by
    rw [hw_eq, sq_lt_one_iff_abs_lt_one]
    exact Real.abs_tanh_lt_one (1 / 2)
  have hnu_dual : nuFunction (ZLattice.dual Λ) w =
      (1 + w ^ ((3 : ℝ)⁻¹)) / (1 - w ^ ((3 : ℝ)⁻¹)) :=
    nuFunction_dual_constructionALattice_bot_oneDim 3 hw0 hw1
  have hcov : ZLattice.covolume Λ = 3 := by
    simpa [Λ, C] using covolume_constructionALattice_bot_oneDim 3
  have h2pow : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt 2 := by
    norm_num [Real.sqrt_eq_rpow]
  have hsinh2_bounds := sinh_two_bounds
  have hsinh_nonneg : 0 ≤ Real.sinh 2 := by linarith
  have hsinh_pow : Real.sinh (2 * 1) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (Real.sinh 2) := by
    norm_num [Real.sqrt_eq_rpow]
  rw [h2pow, hnu_dual, hcov, hsinh_pow, hnu_Λ] at hconj
  set r : ℝ := w ^ ((3 : ℝ)⁻¹)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hw0 _
  have hr3 : r ^ 3 = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]
    norm_num
  have hw_bounds : (461 / 1000 : ℝ) ^ 2 < w ∧ w < (463 / 1000 : ℝ) ^ 2 := by
    rw [hw_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  have hr_lo : (596 / 1000 : ℝ) < r := by
    by_contra hle
    push Not at hle
    have hp : r ^ 3 ≤ (596 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hr0 hle 3
    linarith [hw_bounds.1, hr3]
  have hr_hi : r < 599 / 1000 := by
    by_contra hge
    push Not at hge
    have hp : (599 / 1000 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith [hw_bounds.2, hr3]
  have hleft_factor_hi : (1 + r) / (1 - r) < 3988 / 1000 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hlhs_hi : Real.sqrt 2 * ((1 + r) / (1 - r)) < 5644 / 1000 := by
    have hsqrt2 := sqrt_two_bounds
    have hfac_nonneg : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by linarith) (by linarith)
    nlinarith
  have hv_cube_pos : 0 < Real.tanh (α / 2) ^ (3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hv_cube_lt : Real.tanh (α / 2) ^ (3 : ℝ) < 1 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact pow_lt_one₀ hα0 hα1 (by decide)
  have hright_nu_lo :
      1 < (1 + Real.tanh (α / 2) ^ (3 : ℝ)) / (1 - Real.tanh (α / 2) ^ (3 : ℝ)) := by
    rw [lt_div_iff₀ (by linarith), one_mul]
    linarith
  have hsqrt_sinh_lo : (1902 / 1000 : ℝ) < Real.sqrt (Real.sinh 2) := by
    have hsq : Real.sqrt (Real.sinh 2) ^ 2 = Real.sinh 2 := Real.sq_sqrt hsinh_nonneg
    have hnonneg : 0 ≤ Real.sqrt (Real.sinh 2) := Real.sqrt_nonneg _
    nlinarith
  have hrhs_lo : (5706 / 1000 : ℝ) < 3 * Real.sqrt (Real.sinh 2) *
      ((1 + Real.tanh (α / 2) ^ (3 : ℝ)) / (1 - Real.tanh (α / 2) ^ (3 : ℝ))) := by
    nlinarith
  linarith

/-- Source erratum witness: swapping the two polynomial variables in the homogeneous Klemm
MacWilliams identity fails for $n = 1$, $k = 2$, $C = \{0\} \subseteq \mathbb{Z}_2^1$,
$z_1 = 1$, and $z_2 = 0$. -/
theorem klemm_homogeneous_printed_false :
    let C : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊥
    homogWeightEnum 2 C.euclideanDual (1 : ℚ) 0 ≠
      (Nat.card C : ℚ)⁻¹ * homogWeightEnum 2 C (0 + ((2 : ℚ) - 1) * 1) (0 - 1) := by
  classical
  dsimp only
  set C : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊥
  have hcard : Nat.card C = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  have hdual_top : C.euclideanDual = ⊤ := by
    ext x
    simp [C]
  have hlhs : homogWeightEnum 2 C.euclideanDual (1 : ℚ) 0 = 1 := by
    rw [hdual_top, homogWeightEnum_eq_sum]
    have htop_sum : (∑ x : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)),
        (1 : ℚ) ^ hammingNorm (x : Fin 1 → ZMod 2) *
          (0 : ℚ) ^ (1 - hammingNorm (x : Fin 1 → ZMod 2))) =
        ∑ x : Fin 1 → ZMod 2,
          (1 : ℚ) ^ hammingNorm x * (0 : ℚ) ^ (1 - hammingNorm x) :=
      Fintype.sum_equiv (Submodule.topEquiv.toEquiv) _ _ (fun _ ↦ rfl)
    have hsum : ∑ x : Fin 1 → ZMod 2,
        (1 : ℚ) ^ hammingNorm x * (0 : ℚ) ^ (1 - hammingNorm x) =
        ∑ a : Fin 2, (1 : ℚ) ^ hammingNorm (fun _ : Fin 1 ↦ (a : ZMod 2)) *
          (0 : ℚ) ^ (1 - hammingNorm (fun _ : Fin 1 ↦ (a : ZMod 2))) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun _ ↦ rfl)
    rw [htop_sum, hsum, Fin.sum_univ_two]
    simp [hammingNorm]
  have hrhs : homogWeightEnum 2 C (0 + ((2 : ℚ) - 1) * 1) (0 - 1) = -1 := by
    rw [homogWeightEnum_eq_sum]
    have huniq : ∀ x : C, x = 0 := fun x ↦ Subtype.ext ((Submodule.mem_bot _).mp x.2)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      exact False.elim (hb (huniq b))
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  rw [hcard, hlhs, hrhs]
  norm_num

end Counterexamples

end Papers.arxiv_2504_17589
