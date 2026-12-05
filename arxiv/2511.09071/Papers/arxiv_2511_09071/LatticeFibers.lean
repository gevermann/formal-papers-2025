module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mou Cai, Josef Dick, Takashi Goda, "A
   lattice algorithm with multiple shifts for function approximation in Korobov spaces",
   arXiv:2511.09071, https://arxiv.org/abs/2511.09071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09071.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Rank-1 Lattice Fibers, Algorithm Equivalence, and Generating-Vector Bounds

This module establishes the lattice orthogonality and fiber partition identities, the Remark 2 and
Algorithm 1 least-squares equivalences, Lemma 3 (`lem:prob`), Lemma 2 (`lem_rho`), the Bernoulli
closed form and DKP22 Theorem 3.7 coordinate-by-coordinate error bound for `korobovP`, and Lemma 4
(`lem_g_exist`) bounding `maxFiberLength` via dyadic binning for `arXiv:2511.09071`.

## Main declarations

* Section 1: `avg_mFourier_shifted_rankOneLattice`, `maxFiberLength_le_card_hypCross`.
* Section 2: `shiftKorobov`, `discreteFourierCoeff_eq_tsum`, `fiberCoeffRand_isUniqueMinimizer`.
* Section 3: `measureReal_unifGenVec_dvd_intDot_le`, `measureReal_unifGenVec_le_meritRho`.
* Section 4: `inv_meritRho_sq_lt_korobovP`, `korobovP_eq_bernoulli`, `korobovP_rpow_le_of_step_min`.
* Section 5: `maxFiberLength_le_of_le_meritRho`, `m_lt_one_add_logb_two`.

## Source correspondence

* `Lat_Approx2.tex`:
  * Section 2.2 (L374–415): shifted lattice orthogonality and fiber partition.
  * Section 3.1–3.3 (L432–553, L678–685): Remark 2, expectation over `Δ`, least-squares equivalence.
  * Section 3.4–3.6 (L715–935): Lemmata 2, 3, 4, Bernoulli form, and DKP22 Theorem 3.7.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator
open Finset MeasureTheory UnitAddTorus

namespace Papers.arxiv_2511_09071

/-! ### 1. Shifted Lattice Orthogonality and Fiber Partition -/

/-- Shifted rank-1 lattice character orthogonality from Section 2.2 (`subsec:lattice`). -/
theorem avg_mFourier_shifted_rankOneLattice {d N : ℕ} (hN : 0 < N)
    (k g : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    ((N : ℂ)⁻¹) *
        ∑ n : Fin N, UnitAddTorus.mFourier k (QMC.rankOneLatticePoint N g n + y) =
      if (N : ℤ) ∣ QMC.intDot k g then UnitAddTorus.mFourier k y else 0 := by
  rw [show (∑ n : Fin N, UnitAddTorus.mFourier k (QMC.rankOneLatticePoint N g n + y)) =
      (∑ n : Fin N, UnitAddTorus.mFourier k (QMC.rankOneLatticePoint N g n)) *
        UnitAddTorus.mFourier k y from by
      simp_rw [UnitAddTorus.mFourier_apply_add]; rw [← Finset.sum_mul],
    ← mul_assoc, QMC.avg_mFourier_rankOneLattice hN k g]; split_ifs <;> simp

/-- Fiber set representation `Γ_{α, γ, N}(ℓ; g) = A_{α, γ, M} ∩ (ℓ + L_N^⊥(g))` `(fiber2)`. -/
theorem coe_fiber_eq (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (l : Fin d → ℤ) :
    (fiber d α γ N g M l : Set (Fin d → ℤ)) =
      (hypCross d α γ M : Set (Fin d → ℤ)) ∩
        ((fun k ↦ l + k) '' dualLattice d N g) := by
  ext k; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_fiber, Set.mem_image, mem_dualLattice]
  exact ⟨fun ⟨hk, hd⟩ ↦ ⟨hk, k - l, hd, add_sub_cancel l k⟩,
    fun ⟨hk, v, hv, h⟩ ↦ ⟨hk, by simpa [← h, add_sub_cancel_left] using hv⟩⟩

/-- Fibers of congruent frequencies modulo `dualLattice d N g` coincide. -/
theorem fiber_eq_fiber_of_sub_mem_dualLattice {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} {k l : Fin d → ℤ} (hkl : k - l ∈ dualLattice d N g) :
    fiber d α γ N g M k = fiber d α γ N g M l := by
  rw [← residueFiber_eq_fiber, ← residueFiber_eq_fiber]
  rw [mem_dualLattice, QMC.intDot_sub_left, ← dvd_sub_comm,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub] at hkl
  rw [hkl]

/-- Fiber lengths of congruent frequencies modulo `dualLattice d N g` coincide. -/
theorem fiberLength_eq_of_sub_mem_dualLattice {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} {k l : Fin d → ℤ} (hkl : k - l ∈ dualLattice d N g) :
    fiberLength d α γ N g M k = fiberLength d α γ N g M l := by
  rw [fiberLength_def, fiberLength_def, fiber_eq_fiber_of_sub_mem_dualLattice hkl]

/-- Whenever `hypCross d α γ M` is nonempty, `maxFiberLength` is attained at some element. -/
theorem exists_mem_hypCross_fiberLength_eq_maxFiberLength {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M : ℝ} (hne : (hypCross d α γ M).Nonempty) :
    ∃ l ∈ hypCross d α γ M, fiberLength d α γ N g M l = maxFiberLength d α γ N g M := by
  rw [maxFiberLength_def]
  exact (Finset.exists_mem_eq_sup (hypCross d α γ M) hne
    (fun l ↦ fiberLength d α γ N g M l)).imp fun l hl ↦ ⟨hl.1, hl.2.symm⟩

/-- `maxFiberLength` equals the global supremum `⨆ l : Fin d → ℤ, fiberLength ... l`. -/
theorem iSup_fiberLength_eq_maxFiberLength (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ)
    (g : Fin d → ℤ) (M : ℝ) :
    (⨆ l : Fin d → ℤ, fiberLength d α γ N g M l) = maxFiberLength d α γ N g M := by
  by_cases hne : (hypCross d α γ M).Nonempty
  · refine le_antisymm (ciSup_le fun l ↦ fiberLength_le_maxFiberLength l) ?_
    obtain ⟨l, _, hl⟩ := exists_mem_hypCross_fiberLength_eq_maxFiberLength (N := N) (g := g) hne
    exact hl ▸ le_ciSup ⟨maxFiberLength d α γ N g M, by
      rintro _ ⟨l', rfl⟩; exact fiberLength_le_maxFiberLength l'⟩ l
  · simp [fiberLength_def, fiber_def, maxFiberLength_def, Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Distinct residue classes yield disjoint residue fibers. -/
theorem pairwiseDisjoint_residueFiber (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ)
    (g : Fin d → ℤ) (M : ℝ) :
    (Set.univ : Set (ZMod N)).PairwiseDisjoint (residueFiber d α γ N g M) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦ hne <|
    (mem_residueFiber.mp hk₁).2.symm.trans (mem_residueFiber.mp hk₂).2

/-- Residue fibers partition `hypCross d α γ M`. -/
theorem biUnion_residueFiber (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ)
    (g : Fin d → ℤ) (M : ℝ) :
    (fiberResidues d α γ N g M).biUnion (residueFiber d α γ N g M) = hypCross d α γ M := by
  ext k; simp only [Finset.mem_biUnion, mem_residueFiber, fiberResidues_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦ ⟨(QMC.intDot k g : ZMod N), ⟨k, hk, rfl⟩, hk, rfl⟩⟩

/-- Remark (L410–415): cardinality of `hypCross` equals the sum of residue-fiber sizes. -/
theorem card_hypCross_eq_sum_card_residueFiber (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ)
    (g : Fin d → ℤ) (M : ℝ) :
    (hypCross d α γ M).card =
      ∑ r ∈ fiberResidues d α γ N g M, (residueFiber d α γ N g M r).card := by
  rw [← biUnion_residueFiber d α γ N g M]
  exact Finset.card_biUnion fun r₁ _ r₂ _ hne ↦
    pairwiseDisjoint_residueFiber d α γ N g M (Set.mem_univ r₁) (Set.mem_univ r₂) hne

/-- Remark (L413): `maxFiberLength` is bounded above by `(hypCross d α γ M).card`. -/
theorem maxFiberLength_le_card_hypCross (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ)
    (g : Fin d → ℤ) (M : ℝ) :
    maxFiberLength d α γ N g M ≤ (hypCross d α γ M).card :=
  maxFiberLength_def d α γ N g M ▸ Finset.sup_le fun l _ ↦ by
    rw [fiberLength_def, fiber_def]; exact Finset.card_le_card (Finset.filter_subset _ _)

/-! ### 2. Algorithm 1 Equivalence and Remark 2 -/

/-- Shifted Korobov function `f_y(x) = f(x + y)` in `KorobovSpace d α γ` (Remark 2, L455). -/
def shiftKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (y : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) : KorobovSpace d α γ where
  coeff k := f.coeff k * UnitAddTorus.mFourier k y
  summable_weighted_sq := f.summable_weighted_sq.congr fun k ↦ by
    simp [UnitAddTorus.norm_mFourier_apply]

@[simp] theorem coeff_shiftKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (y : UnitAddTorus (Fin d)) (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    (shiftKorobov y f).coeff k = f.coeff k * UnitAddTorus.mFourier k y := by rfl

/-- Pointwise evaluation of `shiftKorobov y f` equals `f(· + y)`. -/
theorem evalFun_shiftKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (y : UnitAddTorus (Fin d)) (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    WeightedFourierSpace.evalFun (shiftKorobov y f) x =
      WeightedFourierSpace.evalFun f (x + y) := by
  simp only [WeightedFourierSpace.evalFun_apply, coeff_shiftKorobov]
  exact tsum_congr fun k ↦ by
    rw [UnitAddTorus.mFourier_apply_add, mul_assoc, mul_comm (UnitAddTorus.mFourier k y)]

/-- Remark 2 (L483): relation between `shiftedDiscreteFourierCoeff` and `discreteFourierCoeff`. -/
theorem shiftedDiscreteFourierCoeff_eq_mul_discreteFourierCoeff {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (N : ℕ) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (l : Fin d → ℤ)
    (y : UnitAddTorus (Fin d)) :
    shiftedDiscreteFourierCoeff N g f l y =
      UnitAddTorus.mFourier (-l) y * discreteFourierCoeff N g f l y := by
  rw [shiftedDiscreteFourierCoeff_def, discreteFourierCoeff_def, mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [UnitAddTorus.mFourier_apply_add]; ring

/-- Remark 2 (L455): `discreteFourierCoeff` at shift `y` equals the unshifted coefficient of
`shiftKorobov y f`. -/
theorem discreteFourierCoeff_shift {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (N : ℕ) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (l : Fin d → ℤ)
    (y : UnitAddTorus (Fin d)) :
    discreteFourierCoeff N g f l y = discreteFourierCoeff N g (shiftKorobov y f) l 0 := by
  rw [discreteFourierCoeff_def, discreteFourierCoeff_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [add_zero, evalFun_shiftKorobov]

/-- Aliasing series expansion `(L437, L464, L1103)` for `discreteFourierCoeff`. -/
theorem discreteFourierCoeff_eq_tsum {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (l : Fin d → ℤ)
    (y : UnitAddTorus (Fin d)) :
    discreteFourierCoeff N g f l y =
      ∑' k : Fin d → ℤ,
        if (N : ℤ) ∣ QMC.intDot (k - l) g then
          f.coeff k * UnitAddTorus.mFourier k y
        else 0 := by
  rw [discreteFourierCoeff_def]
  have hterm :
      (fun n : Fin N ↦ WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N g n + y) *
          UnitAddTorus.mFourier (-l) (QMC.rankOneLatticePoint N g n)) =
        fun n : Fin N ↦ ∑' k : Fin d → ℤ, (f.coeff k * UnitAddTorus.mFourier k y) *
          UnitAddTorus.mFourier (k - l) (QMC.rankOneLatticePoint N g n) := by
    ext n; rw [WeightedFourierSpace.evalFun_apply,
      ← (WeightedFourierSpace.summable_coeff_mul_mFourier f _).tsum_mul_right]
    exact tsum_congr fun k ↦ by
      rw [UnitAddTorus.mFourier_apply_add, sub_eq_add_neg, UnitAddTorus.mFourier_add]; ring
  have hsum_k (n : Fin N) : Summable fun k : Fin d → ℤ ↦
      (f.coeff k * UnitAddTorus.mFourier k y) *
        UnitAddTorus.mFourier (k - l) (QMC.rankOneLatticePoint N g n) := Summable.of_norm <| by
    simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using
      WeightedFourierSpace.summable_norm_coeff f
  rw [hterm, ← Summable.tsum_finsetSum (fun n _ ↦ hsum_k n), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.mul_sum Finset.univ _ (f.coeff k * UnitAddTorus.mFourier k y),
    mul_left_comm ((N : ℂ)⁻¹), QMC.avg_mFourier_rankOneLattice hN (k - l) g]
  split_ifs <;> simp

/-- Aliasing series expansion `(L516, L1237)` for `shiftedDiscreteFourierCoeff`. -/
theorem shiftedDiscreteFourierCoeff_eq_tsum {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (l : Fin d → ℤ)
    (y : UnitAddTorus (Fin d)) :
    shiftedDiscreteFourierCoeff N g f l y =
      ∑' k : Fin d → ℤ,
        if (N : ℤ) ∣ QMC.intDot (k - l) g then
          f.coeff k * UnitAddTorus.mFourier (k - l) y
        else 0 := by
  rw [shiftedDiscreteFourierCoeff_eq_mul_discreteFourierCoeff,
    discreteFourierCoeff_eq_tsum hN g f l y, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    split_ifs <;> [rw [← mul_assoc, mul_comm (UnitAddTorus.mFourier (-l) y), mul_assoc,
      ← UnitAddTorus.mFourier_add, neg_add_eq_sub]; simp]

/-- Unbiasedness of `shiftedDiscreteFourierCoeff` under uniform torus shift `Δ` `(L524)`. -/
theorem integral_shiftedDiscreteFourierCoeff {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    [Fact (∀ k, 0 < korobovSqWeight α γ k)]
    [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]
    {N : ℕ} (hN : 0 < N) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (l : Fin d → ℤ)
    (y : UnitAddTorus (Fin d)) :
    ∫ Δ : UnitAddTorus (Fin d), shiftedDiscreteFourierCoeff N g f l (y + Δ) ∂volume =
      f.coeff l := by
  let F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun k Δ ↦
    if (N : ℤ) ∣ QMC.intDot (k - l) g then f.coeff k * UnitAddTorus.mFourier (k - l) (y + Δ)
    else 0
  have hF_int (k : Fin d → ℤ) : Integrable (F k) volume :=
    Continuous.integrable_of_hasCompactSupport (by
      by_cases hk : (N : ℤ) ∣ QMC.intDot (k - l) g <;> simp only [F, hk, ↓reduceIte]
      · exact continuous_const.mul ((UnitAddTorus.mFourier (k - l)).continuous.comp
          (continuous_const.add continuous_id))
      · exact continuous_const) (.of_compactSpace _)
  have hF_sum : Summable fun k : Fin d → ℤ ↦ ∫ Δ : UnitAddTorus (Fin d), ‖F k Δ‖ ∂volume :=
    (WeightedFourierSpace.summable_norm_coeff f).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const ‖f.coeff k‖) (Filter.Eventually.of_forall fun Δ ↦ by
          by_cases hk : (N : ℤ) ∣ QMC.intDot (k - l) g <;>
            simp [F, hk, UnitAddTorus.norm_mFourier_apply])).trans_eq
        (by simp [MeasureTheory.probReal_univ])
  rw [show (fun Δ ↦ shiftedDiscreteFourierCoeff N g f l (y + Δ)) = fun Δ ↦ ∑' k, F k Δ from
      funext fun Δ ↦ shiftedDiscreteFourierCoeff_eq_tsum hN g f l (y + Δ),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single l]
  · simp [F, UnitAddTorus.mFourier_zero, MeasureTheory.probReal_univ]
  · intro k hk; by_cases hmem : (N : ℤ) ∣ QMC.intDot (k - l) g
    · simp only [F, hmem, ↓reduceIte, UnitAddTorus.mFourier_apply_add, ← mul_assoc,
        integral_const_mul]
      have hm0 : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier (d := Fin d) 0) (-(k - l)) =
          ∫ Δ : UnitAddTorus (Fin d), UnitAddTorus.mFourier (k - l) Δ ∂volume :=
        (TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume _ _).trans <|
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            simp [UnitAddTorus.mFourier_zero])
      rw [← hm0, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      simp [neg_sub, sub_ne_zero.mpr hk.symm]
    · simp [F, hmem]

/-- Equivalence between Algorithm 1 RHS `algFiberRHSVec` and the phased
`shiftedDiscreteFourierCoeff` from Section 3.2 `(L526)`. -/
theorem algFiberRHSVec_eq_mul_shiftedDiscreteFourierCoeff {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (N : ℕ) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ}
    (hR : Γ.card ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (m : Fin Γ.card) (s : Fin S) :
    algFiberRHSVec N g f Γ hR y Δ (m, s) =
      UnitAddTorus.mFourier (fiberEnum Γ m).1 (y (Fin.castLE hR m) s + Δ) *
        shiftedDiscreteFourierCoeff N g f (fiberEnum Γ m).1 (y (Fin.castLE hR m) s + Δ) := by
  rw [algFiberRHSVec_apply, shiftedDiscreteFourierCoeff_eq_mul_discreteFourierCoeff,
    ← mul_assoc, ← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_mul]

/-- Hermitian transpose of `shiftDiagMatrix` equals `shiftDiagMatrix Γ (-Δ)`. -/
theorem shiftDiagMatrix_conjTranspose {d : ℕ} (Γ : Finset (Fin d → ℤ))
    (Δ : UnitAddTorus (Fin d)) :
    (shiftDiagMatrix Γ Δ)ᴴ =
      Matrix.diagonal fun i ↦ UnitAddTorus.mFourier (-(fiberEnum Γ i).1) Δ := by
  ext i j; rw [Matrix.conjTranspose_apply, shiftDiagMatrix_def]
  by_cases hij : i = j <;> [subst hij; simp [eq_comm, hij]]
  simp [RCLike.star_def, UnitAddTorus.mFourier_neg]

/-- `(shiftDiagMatrix Γ Δ)ᴴ * shiftDiagMatrix Γ Δ = 1`. -/
theorem shiftDiagMatrix_conjTranspose_mul_self {d : ℕ} (Γ : Finset (Fin d → ℤ))
    (Δ : UnitAddTorus (Fin d)) :
    (shiftDiagMatrix Γ Δ)ᴴ * shiftDiagMatrix Γ Δ = 1 := by
  rw [shiftDiagMatrix_conjTranspose, shiftDiagMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext i; simp [← UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_zero]

/-- `shiftDiagMatrix Γ Δ * (shiftDiagMatrix Γ Δ)ᴴ = 1`. -/
theorem shiftDiagMatrix_mul_conjTranspose_self {d : ℕ} (Γ : Finset (Fin d → ℤ))
    (Δ : UnitAddTorus (Fin d)) :
    shiftDiagMatrix Γ Δ * (shiftDiagMatrix Γ Δ)ᴴ = 1 := by
  rw [shiftDiagMatrix_conjTranspose, shiftDiagMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext i; simp [← UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_zero]

/-- `shiftDiagMatrix Γ Δ` belongs to the unitary group. -/
theorem shiftDiagMatrix_mem_unitaryGroup {d : ℕ} (Γ : Finset (Fin d → ℤ))
    (Δ : UnitAddTorus (Fin d)) :
    shiftDiagMatrix Γ Δ ∈ Matrix.unitaryGroup (Fin Γ.card) ℂ :=
  ⟨shiftDiagMatrix_conjTranspose_mul_self Γ Δ, shiftDiagMatrix_mul_conjTranspose_self Γ Δ⟩

/-- `shiftDiagMatrix Γ Δ` is invertible. -/
theorem isUnit_shiftDiagMatrix {d : ℕ} (Γ : Finset (Fin d → ℤ)) (Δ : UnitAddTorus (Fin d)) :
    IsUnit (shiftDiagMatrix Γ Δ) :=
  ⟨⟨shiftDiagMatrix Γ Δ, (shiftDiagMatrix Γ Δ)ᴴ,
    shiftDiagMatrix_mul_conjTranspose_self Γ Δ, shiftDiagMatrix_conjTranspose_mul_self Γ Δ⟩, rfl⟩

/-- `(shiftDiagMatrix Γ Δ)⁻¹ = (shiftDiagMatrix Γ Δ)ᴴ`. -/
theorem shiftDiagMatrix_inv_eq_conjTranspose {d : ℕ} (Γ : Finset (Fin d → ℤ))
    (Δ : UnitAddTorus (Fin d)) :
    (shiftDiagMatrix Γ Δ)⁻¹ = (shiftDiagMatrix Γ Δ)ᴴ :=
  Matrix.inv_eq_right_inv (shiftDiagMatrix_mul_conjTranspose_self Γ Δ)

/-- `shiftDiagMatrix Γ Δ` preserves Euclidean 2-norms on `Fin Γ.card → ℂ`. -/
theorem norm_toLp_shiftDiagMatrix_mulVec {d : ℕ} (Γ : Finset (Fin d → ℤ))
    (Δ : UnitAddTorus (Fin d)) (v : Fin Γ.card → ℂ) :
    ‖WithLp.toLp 2 (shiftDiagMatrix Γ Δ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2, shiftDiagMatrix_def,
      Matrix.mulVec_diagonal, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]

/-- Normal equations for Algorithm 1's fiber least-squares estimator `fiberCoeffRand`. -/
theorem fiberCoeffRand_normal_eq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (N : ℕ) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ}
    (hR : Γ.card ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (hG : IsUnit (fiberGram Γ hR y)) :
    ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ)ᴴ *
        (fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ)) *ᵥ fiberCoeffRand N g f Γ hR y Δ =
      (fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ)ᴴ *ᵥ algFiberRHSVec N g f Γ hR y Δ := by
  set B := fiberMatrix Γ hR y; set D := shiftDiagMatrix Γ Δ
  set q := algFiberRHSVec N g f Γ hR y Δ; set G := fiberGram Γ hR y
  have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_shiftDiagMatrix Γ Δ)
  have hGdet := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [fiberCoeffRand_def, Matrix.conjTranspose_mul]
  change (Dᴴ * Bᴴ * (B * D)) *ᵥ (D⁻¹ *ᵥ (G⁻¹ *ᵥ (Bᴴ *ᵥ q))) = (Dᴴ * Bᴴ) *ᵥ q
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᴴ B, ← fiberGram_def, ← Matrix.mul_assoc D,
    Matrix.mul_nonsing_inv D hDdet, Matrix.one_mul, ← Matrix.mul_assoc G,
    Matrix.mul_nonsing_inv G hGdet, Matrix.one_mul]

/-- Orthogonal (Pythagorean) decomposition of the least-squares residual in Algorithm 1 `(L678)`. -/
theorem fiberCoeffRand_pythagoras {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (N : ℕ) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ}
    (hR : Γ.card ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (hG : IsUnit (fiberGram Γ hR y)) (c : Fin Γ.card → ℂ) :
    ‖WithLp.toLp 2
        ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ c - algFiberRHSVec N g f Γ hR y Δ)‖ ^ 2 =
      ‖WithLp.toLp 2
          ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ fiberCoeffRand N g f Γ hR y Δ -
            algFiberRHSVec N g f Γ hR y Δ)‖ ^ 2 +
        ‖WithLp.toLp 2
          ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ
            (c - fiberCoeffRand N g f Γ hR y Δ))‖ ^ 2 := by
  set A := fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ
  set q := algFiberRHSVec N g f Γ hR y Δ; set cStar := fiberCoeffRand N g f Γ hR y Δ
  set u := WithLp.toLp 2 (A *ᵥ (c - cStar)); set r := WithLp.toLp 2 (A *ᵥ cStar - q)
  have hsplit : WithLp.toLp 2 (A *ᵥ c - q) = u + r := by
    ext ms; change (A *ᵥ c - q) ms = (A *ᵥ (c - cStar)) ms + (A *ᵥ cStar - q) ms
    rw [Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_sub]; simp only [Pi.sub_apply]; ring
  have horth : ⟪u, r⟫_ℂ = 0 := by
    have hres : Aᴴ *ᵥ (A *ᵥ cStar - q) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec cStar Aᴴ A,
        fiberCoeffRand_normal_eq N g f Γ hR y Δ hG, sub_self]
    have hinner :
        ⟪u, r⟫_ℂ = ∑ i : Fin Γ.card, star (c i - cStar i) * (Aᴴ *ᵥ (A *ᵥ cStar - q)) i := by
      simp only [u, r, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Matrix.mulVec,
        dotProduct, Pi.sub_apply, star_sum, star_mul', Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ms _ ↦ by ring
    rw [hinner, hres, Finset.sum_eq_zero fun _ _ ↦ by simp]
  rw [hsplit, norm_add_sq (𝕜 := ℂ) u r, horth, RCLike.zero_re, mul_zero, add_zero, add_comm]

/-- Algorithm 1 equivalence `(L678–685)`: whenever `fiberGram Γ hR y` is invertible,
`fiberCoeffRand` is the unique Euclidean 2-norm minimizer of `‖B D c - q‖₂`. -/
theorem fiberCoeffRand_isUniqueMinimizer {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (N : ℕ) (g : Fin d → ℤ) (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ}
    (hR : Γ.card ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (hG : IsUnit (fiberGram Γ hR y)) :
    (∀ c : Fin Γ.card → ℂ,
      ‖WithLp.toLp 2 ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ fiberCoeffRand N g f Γ hR y Δ -
          algFiberRHSVec N g f Γ hR y Δ)‖ ≤
        ‖WithLp.toLp 2 ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ c -
          algFiberRHSVec N g f Γ hR y Δ)‖) ∧
    (∀ c : Fin Γ.card → ℂ,
      ‖WithLp.toLp 2 ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ c -
          algFiberRHSVec N g f Γ hR y Δ)‖ =
        ‖WithLp.toLp 2 ((fiberMatrix Γ hR y * shiftDiagMatrix Γ Δ) *ᵥ
          fiberCoeffRand N g f Γ hR y Δ - algFiberRHSVec N g f Γ hR y Δ)‖ →
      c = fiberCoeffRand N g f Γ hR y Δ) := by
  set B := fiberMatrix Γ hR y; set D := shiftDiagMatrix Γ Δ; set A := B * D
  set q := algFiberRHSVec N g f Γ hR y Δ; set cStar := fiberCoeffRand N g f Γ hR y Δ
  refine ⟨fun c ↦ ?_, fun c hc ↦ ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [fiberCoeffRand_pythagoras N g f Γ hR y Δ hG c,
        sq_nonneg ‖WithLp.toLp 2 (A *ᵥ (c - cStar))‖])
  · have hvec0 : A *ᵥ (c - cStar) = 0 := by
      have hzero : ‖WithLp.toLp 2 (A *ᵥ (c - cStar))‖ = 0 := sq_eq_zero_iff.mp
        (by nlinarith [fiberCoeffRand_pythagoras N g f Γ hR y Δ hG c, congrArg (· ^ 2) hc])
      ext ms; simpa using congrArg (fun v : EuclideanSpace ℂ (Fin Γ.card × Fin S) ↦ v ms)
        (norm_eq_zero.mp hzero)
    have hAtA : IsUnit (Aᴴ * A) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B D, ← fiberGram_def,
        ← Matrix.mul_assoc]
      exact IsUnit.mul (IsUnit.mul ⟨⟨Dᴴ, D, shiftDiagMatrix_conjTranspose_mul_self Γ Δ,
        shiftDiagMatrix_mul_conjTranspose_self Γ Δ⟩, rfl⟩ hG) (isUnit_shiftDiagMatrix Γ Δ)
    rw [← sub_eq_zero, ← Matrix.one_mulVec (c - cStar),
      ← Matrix.nonsing_inv_mul (Aᴴ * A) ((Matrix.isUnit_iff_isUnit_det _).mp hAtA),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec (c - cStar) Aᴴ A, hvec0,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-! ### 3. Lemma 3 (`lem:prob`) and Lemma 2 (`lem_rho`) -/

private theorem dvd_of_prime_dvd_mul_left {N : ℕ} (hNp : Nat.Prime N) {a b : ℤ}
    (ha : ¬ (N : ℤ) ∣ a) (hab : (N : ℤ) ∣ a * b) : (N : ℤ) ∣ b := by
  have h1 : N ∣ a.natAbs * b.natAbs := by rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hab
  rcases hNp.dvd_mul.mp h1 with hda | hdb
  · exact absurd (Int.natCast_dvd.mpr hda) ha
  · exact Int.natCast_dvd.mpr hdb

/-- Lemma 3 (`lem:prob`, L733–744): for prime `N` and `k` not divisible by `N`,
`ℙ(k · g ≡ 0 mod N) ≤ 1 / (N - 1)`. -/
theorem measureReal_unifGenVec_dvd_intDot_le {d N : ℕ} (hNp : Nat.Prime N)
    (k : Fin d → ℤ) (hk : ∃ j : Fin d, ¬ (N : ℤ) ∣ k j) :
    (unifGenVecMeasure d N).real {g : Fin d → ℤ | (N : ℤ) ∣ QMC.intDot k g} ≤
      ((N : ℝ) - 1)⁻¹ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hk; have hN2 := hNp.two_le; have hd := j₀.pos
  let S := (genVecFinset d N).filter fun g ↦ (N : ℤ) ∣ QMC.intDot k g
  let B := Fintype.piFinset fun j : Fin d ↦
    if j = j₀ then ({0} : Finset ℤ) else Finset.Ico (1 : ℤ) (N : ℤ)
  let π : (Fin d → ℤ) → (Fin d → ℤ) := fun g ↦ Function.update g j₀ 0
  have hsub : S.image π ⊆ B := fun _ hh ↦ by
    rcases Finset.mem_image.mp hh with ⟨g, hg, rfl⟩
    rw [Finset.mem_filter, mem_genVecFinset] at hg; rw [Fintype.mem_piFinset]
    exact fun j ↦ by by_cases hj : j = j₀ <;> simp [π, hj, Finset.mem_Ico, hg.1 j]
  have hinj : Set.InjOn π S := fun g₁ hg₁ g₂ hg₂ hpi ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, mem_genVecFinset] at hg₁ hg₂
    have hne (j : Fin d) (hj : j ≠ j₀) : g₁ j = g₂ j := by
      simpa [π, Function.update_of_ne hj] using congrFun hpi j
    have hdvd : (N : ℤ) ∣ k j₀ * (g₁ j₀ - g₂ j₀) := by
      have hdot : k j₀ * (g₁ j₀ - g₂ j₀) = QMC.intDot k g₁ - QMC.intDot k g₂ := by
        rw [QMC.intDot_def, QMC.intDot_def, ← Finset.sum_sub_distrib, mul_sub]; symm
        exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hne j hj])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
      exact hdot ▸ dvd_sub hg₁.2 hg₂.2
    obtain ⟨q, hq⟩ := dvd_of_prime_dvd_mul_left hNp hj₀ hdvd
    have hq0 : q = 0 := by have := hg₁.1 j₀; have := hg₂.1 j₀; nlinarith
    subst hq0; ext j; by_cases hj : j = j₀ <;> [subst hj; exact hne j hj]; omega
  have hBcard : B.card = (N - 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte, Finset.card_singleton, one_mul]
    rw [Finset.prod_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj), Int.card_Ico],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    congr 1; omega
  have hScard : S.card ≤ (N - 1) ^ (d - 1) :=
    (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans_eq hBcard)
  rw [Measure.real_def, unifGenVecMeasure_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, card_genVecFinset (by omega), Nat.cast_pow,
    Nat.cast_sub (by omega), Nat.cast_one]
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hNp.one_lt)
  rw [div_le_iff₀ (pow_pos hNm1_pos d), show ((N : ℝ) - 1)⁻¹ * ((N : ℝ) - 1) ^ d =
    ((N : ℝ) - 1) ^ (d - 1) from by
      conv_lhs => rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm, pow_succ',
        ← mul_assoc, inv_mul_cancel₀ hNm1_pos.ne', one_mul]]
  refine le_trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (t := S) fun g hg ↦ ?_))
    (by simpa [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ N)] using
      Nat.cast_le (α := ℝ).mpr hScard)
  rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _] at hg; exact Finset.mem_filter.mpr hg

/-- Second inequality of Lemma 3 (`lem:prob`, L736): `ℙ(k · g ≡ 0 mod N) ≤ 2 / N`. -/
theorem measureReal_unifGenVec_dvd_intDot_le_two_div {d N : ℕ} (hNp : Nat.Prime N)
    (k : Fin d → ℤ) (hk : ∃ j : Fin d, ¬ (N : ℤ) ∣ k j) :
    (unifGenVecMeasure d N).real {g : Fin d → ℤ | (N : ℤ) ∣ QMC.intDot k g} ≤ 2 / (N : ℝ) := by
  refine (measureReal_unifGenVec_dvd_intDot_le hNp k hk).trans ?_
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNp.two_le
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private theorem rWeight_mul_nat_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 ≤ α)
    (hγ : ∀ j, 0 < γ j) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h : Fin d → ℤ) :
    rWeight α γ (fun j ↦ (a : ℤ) * h j) ≤ rWeight α γ (fun j ↦ (b : ℤ) * h j) := by
  have hsupp (c : ℕ) (hc : c ≠ 0) :
      QMC.intVecSupport (fun j ↦ (c : ℤ) * h j) = QMC.intVecSupport h := by
    ext j; simp [QMC.mem_intVecSupport, mul_eq_zero, hc]
  rw [rWeight_def, rWeight_def, hsupp a (by omega), hsupp b (by omega)]
  refine Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (hγ j).le) fun j _ ↦ div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (by
      push_cast; rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (abs_nonneg _)) hα) (hγ j).le

/-- Every nonzero `k ∈ hypCross d α γ M` has a coordinate not divisible by `N` when
`|hypCross| < N` `(L749)`. -/
theorem exists_not_dvd_of_mem_hypCross_ne_zero {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ} {M : ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (hcard : (hypCross d α γ M).card < N) {k : Fin d → ℤ}
    (hk_mem : k ∈ hypCross d α γ M) (hk_ne : k ≠ 0) :
    ∃ j : Fin d, ¬ (N : ℤ) ∣ k j := by
  by_contra hcon; push Not at hcon
  let h : Fin d → ℤ := fun j ↦ k j / (N : ℤ)
  have hk_eq : k = fun j ↦ (N : ℤ) * h j := funext fun j ↦ (Int.mul_ediv_cancel' (hcon j)).symm
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp
    (show h ≠ 0 from fun hh0 ↦ hk_ne (by rw [hk_eq, hh0]; ext j; simp))
  let q : Fin N → (Fin d → ℤ) := fun i j ↦ ((i.1 + 1 : ℕ) : ℤ) * h j
  have hq_inj : Function.Injective q := fun i₁ i₂ heq ↦ Fin.ext <| by
    have := mul_right_cancel₀ hj₀ (congrFun heq j₀); omega
  have hNle : N ≤ (hypCross d α γ M).card := by
    rw [← Finset.card_fin N, ← Finset.card_image_of_injective Finset.univ hq_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ (mem_hypCross hα hγ).mpr <|
      lt_of_le_of_lt (hk_eq ▸ rWeight_mul_nat_le hα.le hγ (by omega) (by omega) h)
        ((mem_hypCross hα hγ).mp hk_mem))
  omega

/-- Whenever `0 < d` and `0 < N`, `dualLattice d N g \ {0}` is nonempty. -/
theorem exists_dualLattice_ne_zero {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (g : Fin d → ℤ) :
    ∃ k ∈ dualLattice d N g, k ≠ 0 :=
  ⟨Pi.single ⟨0, hd⟩ (N : ℤ), by simp [mem_dualLattice, QMC.intDot_single_left], fun heq ↦ by
    have h0 : (N : ℤ) = 0 := by simpa using congrFun heq ⟨0, hd⟩
    omega⟩

/-- Lower bound `meritRho ≤ rWeight α γ k` for every `k ∈ dualLattice d N g \ {0}`. -/
theorem meritRho_le_rWeight {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) {g k : Fin d → ℤ} (hk_mem : k ∈ dualLattice d N g) (hk_ne : k ≠ 0) :
    meritRho d α γ N g ≤ rWeight α γ k :=
  meritRho_def _ _ _ _ _ ▸
    csInf_le ⟨0, fun _ ⟨k', _, _, ht⟩ ↦ ht ▸ rWeight_nonneg hγ k'⟩ ⟨k, hk_mem, hk_ne, rfl⟩

/-- Attainment of `meritRho d α γ N g` at some `k₀ ∈ dualLattice d N g \ {0}`. -/
theorem exists_dualLattice_eq_meritRho {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hN : 0 < N) (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) :
    ∃ k₀ ∈ dualLattice d N g, k₀ ≠ 0 ∧ rWeight α γ k₀ = meritRho d α γ N g := by
  classical
  obtain ⟨k₁, hk₁_mem, hk₁_ne⟩ := exists_dualLattice_ne_zero hd hN g
  let A₀ := (hypCross d α γ (rWeight α γ k₁ + 1)).filter fun k ↦ k ∈ dualLattice d N g ∧ k ≠ 0
  have hk₁_A₀ : k₁ ∈ A₀ :=
    Finset.mem_filter.mpr ⟨(mem_hypCross hα hγ).mpr (by linarith), hk₁_mem, hk₁_ne⟩
  obtain ⟨k₀, hk₀_A₀, hk₀_min⟩ := A₀.exists_min_image (rWeight α γ) ⟨k₁, hk₁_A₀⟩
  rw [Finset.mem_filter, mem_hypCross hα hγ] at hk₀_A₀
  have hle (k : Fin d → ℤ) (hkm : k ∈ dualLattice d N g) (hkn : k ≠ 0) :
      rWeight α γ k₀ ≤ rWeight α γ k := by
    by_cases hkM : rWeight α γ k < rWeight α γ k₁ + 1
    · exact hk₀_min k (Finset.mem_filter.mpr ⟨(mem_hypCross hα hγ).mpr hkM, hkm, hkn⟩)
    · linarith [hk₀_min k₁ hk₁_A₀, not_lt.mp hkM]
  refine ⟨k₀, hk₀_A₀.2.1, hk₀_A₀.2.2, (le_antisymm (meritRho_le_rWeight hγ hk₀_A₀.2.1 hk₀_A₀.2.2)
    (meritRho_def _ _ _ _ _ ▸ le_csInf ⟨rWeight α γ k₀, k₀, hk₀_A₀.2.1, hk₀_A₀.2.2, rfl⟩
      fun _ ⟨k, hkm, hkn, ht⟩ ↦ ht ▸ hle k hkm hkn)).symm⟩

/-- Positivity of `meritRho d α γ N g` for `0 < d`, `0 < N`, `0 < α`, `γ > 0`. -/
theorem meritRho_pos {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hN : 0 < N) (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) :
    0 < meritRho d α γ N g :=
  let ⟨k₀, _, _, hk₀⟩ := exists_dualLattice_eq_meritRho hd hN hα hγ g
  hk₀ ▸ rWeight_pos hγ k₀

/-- Strict threshold characterization `meritRho < M`. -/
theorem meritRho_lt_iff {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hN : 0 < N) (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) (M : ℝ) :
    meritRho d α γ N g < M ↔ ∃ k ∈ hypCross d α γ M, k ≠ 0 ∧ k ∈ dualLattice d N g := by
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hk_hyp, hk_ne, hk_dual⟩ ↦
    (meritRho_le_rWeight hγ hk_dual hk_ne).trans_lt ((mem_hypCross hα hγ).mp hk_hyp)⟩
  obtain ⟨k₀, hk₀_mem, hk₀_ne, hk₀_eq⟩ := exists_dualLattice_eq_meritRho hd hN hα hγ g
  exact ⟨k₀, (mem_hypCross hα hγ).mpr (hk₀_eq ▸ hlt), hk₀_ne, hk₀_mem⟩

/-- Lemma 2 (`lem_rho`, L725–771): high-probability lower bound on `meritRho` for uniform `g`. -/
theorem measureReal_unifGenVec_le_meritRho {d N : ℕ} {α δ M : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hα : 0 < α) (hγ : ∀ j, 0 < γ j)
    (hNp : Nat.Prime N) (hN2 : 2 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcard : ((hypCross d α γ M).card : ℝ) ≤ ((N : ℝ) - 1) * (1 - δ)) :
    δ ≤ (unifGenVecMeasure d N).real {g : Fin d → ℤ | M ≤ meritRho d α γ N g} := by
  classical
  have hN0 := hNp.pos
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    linarith [show (2 : ℝ) < (N : ℝ) by exact_mod_cast hN2]
  have hcard_lt : (hypCross d α γ M).card < N := by
    exact_mod_cast (by nlinarith : ((hypCross d α γ M).card : ℝ) < (N : ℝ))
  have hprob := isProbabilityMeasure_unifGenVecMeasure (d := d) hNp.two_le
  have hunion :
      (unifGenVecMeasure d N).real {g : Fin d → ℤ | meritRho d α γ N g < M} ≤ 1 - δ := calc
    _ ≤ (unifGenVecMeasure d N).real (⋃ k ∈ (hypCross d α γ M).erase 0,
          {g : Fin d → ℤ | (N : ℤ) ∣ QMC.intDot k g}) :=
        MeasureTheory.measureReal_mono (fun g hg ↦ by
          rw [Set.mem_ofPred_eq, meritRho_lt_iff hd hN0 hα hγ g M] at hg
          rcases hg with ⟨k, hk_hyp, hk_ne, hk_dual⟩
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hk_ne, hk_hyp⟩) (mem_dualLattice.mp hk_dual))
          (measure_ne_top _ _)
    _ ≤ ∑ k ∈ (hypCross d α γ M).erase 0,
          (unifGenVecMeasure d N).real {g : Fin d → ℤ | (N : ℤ) ∣ QMC.intDot k g} :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ (hypCross d α γ M).erase 0, ((N : ℝ) - 1)⁻¹ := Finset.sum_le_sum fun k hk ↦
        measureReal_unifGenVec_dvd_intDot_le hNp k (exists_not_dvd_of_mem_hypCross_ne_zero hα hγ
          hcard_lt (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1)
    _ ≤ (((N : ℝ) - 1) * (1 - δ)) * ((N : ℝ) - 1)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr Finset.card_erase_le).trans hcard)
          (by positivity)
    _ = 1 - δ := by field_simp [hNm1_pos.ne']
  rw [show {g : Fin d → ℤ | M ≤ meritRho d α γ N g} = ({g | meritRho d α γ N g < M})ᶜ by
      ext g; simp [not_lt],
    MeasureTheory.measureReal_compl (Set.Countable.measurableSet (Set.to_countable _)),
    probReal_univ]; linarith

/-! ### 4. Lower Bound `1 / ρ² < P`, Bernoulli Closed Form, and DKP22 Theorem 3.7 -/

/-- Lower bound `1 / ρ(g)^2 < P_{α, γ, N}(g)` `(L783)` for `0 < d`, `0 < N`, `1 / 2 < α`,
`γ > 0`. -/
theorem inv_meritRho_sq_lt_korobovP {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hN : 0 < N) (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) :
    (meritRho d α γ N g)⁻¹ ^ 2 < korobovP d α γ N g := by
  classical
  obtain ⟨k₀, hk₀_mem, hk₀_ne, hk₀_eq⟩ := exists_dualLattice_eq_meritRho hd hN (by linarith) hγ g
  let k₁ : Fin d → ℤ := fun j ↦ 2 * k₀ j
  have hk₁_ne : k₁ ≠ 0 :=
    fun h ↦ hk₀_ne (funext fun j ↦ by have := congrFun h j; simp [k₁] at this; omega)
  have hk₁_mem : k₁ ∈ dualLattice d N g := by
    rw [mem_dualLattice, QMC.intDot_def]
    simpa [k₁, QMC.intDot_def, mul_assoc, ← Finset.mul_sum] using
      dvd_mul_of_dvd_right (mem_dualLattice.mp hk₀_mem) 2
  have hk_ne : k₀ ≠ k₁ :=
    fun h ↦ hk₀_ne (funext fun j ↦ by have := congrFun h j; simp [k₁] at this ⊢; omega)
  let f : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ dualLattice d N g ∧ k ≠ 0 then (korobovSqWeight α γ k)⁻¹ else 0
  have hf_nn (k : Fin d → ℤ) : 0 ≤ f k := by
    dsimp only [f]; split_ifs <;> [exact (inv_pos.mpr (korobovSqWeight_pos hγ k)).le; exact le_rfl]
  have hf_sum : Summable f := (summable_inv_korobovSqWeight hα hγ).of_nonneg_of_le hf_nn fun k ↦ by
    dsimp only [f]; split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (korobovSqWeight_pos hγ k)).le]
  have hle : f k₀ + f k₁ ≤ korobovP d α γ N g := by
    rw [korobovP_def, ← Finset.sum_pair hk_ne]
    exact hf_sum.sum_le_tsum {k₀, k₁} fun k _ ↦ hf_nn k
  have hk₁_pos : 0 < f k₁ := by
    dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk₁_mem, hk₁_ne⟩ h]
    exact inv_pos.mpr (korobovSqWeight_pos hγ k₁)
  have hk₀_val : f k₀ = (meritRho d α γ N g)⁻¹ ^ 2 := by
    dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk₀_mem, hk₀_ne⟩ h,
      korobovSqWeight_eq_sq, hk₀_eq, inv_pow]
  linarith

private theorem inv_korobovSqWeight_eq_prod {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (k : Fin d → ℤ) :
    (korobovSqWeight α γ k)⁻¹ =
      ∏ j : Fin d, if k j = 0 then 1 else (γ j) ^ 2 * (|(k j : ℝ)| ^ (2 * α))⁻¹ := by
  rw [korobovSqWeight_def, QMC.korobovWeight_def, productWeightSq_def, mul_inv, inv_inv,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_subset (Finset.subset_univ (QMC.intVecSupport k)) fun j _ hj ↦ by
      simp [show k j = 0 by simpa [QMC.mem_intVecSupport] using hj]]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [QMC.mem_intVecSupport.mp hj]

private theorem inv_korobovSqWeight_nonneg {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (k : Fin d → ℤ) : 0 ≤ (korobovSqWeight α γ k)⁻¹ :=
  (inv_pos.mpr (korobovSqWeight_pos hγ k)).le

private theorem korobovP_nonneg {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) : 0 ≤ korobovP d α γ N g :=
  korobovP_def d α γ N g ▸ tsum_nonneg fun k ↦ by
    split_ifs <;> [exact inv_korobovSqWeight_nonneg hγ k; exact le_rfl]

/-- Bernoulli polynomial closed form `(L789)` for `korobovP` when `α : ℕ`, `1 ≤ α`, `0 < N`. -/
theorem korobovP_eq_bernoulli {d α N : ℕ} (hα : 1 ≤ α) (hN : 0 < N)
    (γ : Fin d → ℝ) (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) :
    korobovP d (α : ℝ) γ N g =
      -1 + (N : ℝ)⁻¹ * ∑ n : Fin N, ∏ j : Fin d,
        (1 + (γ j) ^ 2 * UnitAddTorus.bernoulliEta α (QMC.rankOneLatticePoint N g n j) 0) := by
  classical
  have hαhalf : (1 : ℝ) / 2 < (α : ℝ) := by linarith [show (1 : ℝ) ≤ α by exact_mod_cast hα]
  let w : (Fin d → ℤ) → ℝ := fun k ↦ (korobovSqWeight (α : ℝ) γ k)⁻¹
  have hw_sum := summable_inv_korobovSqWeight hαhalf hγ
  have hw_nn (k : Fin d → ℤ) : 0 ≤ w k := inv_korobovSqWeight_nonneg hγ k
  let F : (Fin d → ℤ) → ℝ := fun k ↦ if (N : ℤ) ∣ QMC.intDot k g then w k else 0
  have hF_sum : Summable F := hw_sum.of_nonneg_of_le
    (fun k ↦ by dsimp only [F]; split_ifs <;> [exact hw_nn k; exact le_rfl])
    (fun k ↦ by dsimp only [F]; split_ifs <;> [exact le_rfl; exact hw_nn k])
  have hsplit : ∑' k : Fin d → ℤ, F k = 1 + korobovP d (α : ℝ) γ N g := by
    rw [hF_sum.tsum_eq_add_tsum_ite (0 : Fin d → ℤ), korobovP_def]
    refine congrArg₂ (· + ·) (by simp [F, w]) (tsum_congr fun k ↦ ?_)
    dsimp only [F]; simp only [mem_dualLattice, w]
    by_cases hk0 : k = 0 <;> by_cases hkd : (N : ℤ) ∣ QMC.intDot k g <;> simp [hk0, hkd]
  have hw_eq_kern (k : Fin d → ℤ) :
      w k = productWeightSq γ (Finset.univ.filter fun j ↦ k j ≠ 0) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ k j ≠ 0), (|(k j : ℝ)| ^ (2 * α))⁻¹ := by
    simp only [w, korobovSqWeight_def, QMC.korobovWeight_def, QMC.intVecSupport_def, mul_inv,
      inv_inv, ← Finset.prod_inv_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
      rw [← Real.rpow_natCast |(k j : ℝ)| (2 * α), Nat.cast_mul, Nat.cast_ofNat])
  have hsum_k (n : Fin N) : Summable fun k : Fin d → ℤ ↦
      (w k : ℂ) * UnitAddTorus.mFourier k (QMC.rankOneLatticePoint N g n) := Summable.of_norm <| by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn _),
      UnitAddTorus.norm_mFourier_apply] using hw_sum
  have hC_eq : ((1 + korobovP d (α : ℝ) γ N g : ℝ) : ℂ) =
      (((N : ℝ)⁻¹ * ∑ n : Fin N, ∏ j : Fin d, (1 + (γ j) ^ 2 *
        UnitAddTorus.bernoulliEta α (QMC.rankOneLatticePoint N g n j) 0) : ℝ) : ℂ) := by
    rw [← hsplit, Complex.ofReal_tsum, show (∑' k : Fin d → ℤ, (F k : ℂ)) =
        ∑' k : Fin d → ℤ, ∑ n : Fin N, ((N : ℂ)⁻¹) *
          ((w k : ℂ) * UnitAddTorus.mFourier k (QMC.rankOneLatticePoint N g n)) from
        tsum_congr fun k ↦ by
          rw [← Finset.mul_sum Finset.univ _ ((N : ℂ)⁻¹), ← Finset.mul_sum Finset.univ _ (w k : ℂ),
            mul_left_comm ((N : ℂ)⁻¹), QMC.avg_mFourier_rankOneLattice hN k g]
          dsimp only [F]; split_ifs <;> simp,
      Summable.tsum_finsetSum (fun n _ ↦ (hsum_k n).mul_left ((N : ℂ)⁻¹))]
    simp_rw [tsum_mul_left]; rw [← Finset.mul_sum Finset.univ _ ((N : ℂ)⁻¹)]; push_cast; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hbern := UnitAddTorus.tsum_korobov_kernel_eq_bernoulli hα (productWeightSq γ)
      (QMC.rankOneLatticePoint N g n) 0
    simp only [sub_zero, ← hw_eq_kern, Pi.zero_apply] at hbern
    rw [hbern, Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [productWeightSq_def, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl
  linarith [Complex.ofReal_injective hC_eq]

private theorem card_Ico_one_cast {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.Ico (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) - 1 := by
  rw [Int.card_Ico, show ((N : ℤ) - 1).toNat = N - 1 by omega, Nat.cast_sub (by omega),
    Nat.cast_one]

private theorem ennreal_rpow_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (∑' i, f i) ^ p ≤ ∑' i, (f i) ^ p := by
  classical
  rw [_root_.tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp0]
  refine iSup_le fun s ↦ le_trans ?_ (_root_.sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)

private def eWeight {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (k : Fin d → ℤ) : ℝ≥0∞ :=
  ∏ j : Fin d, if k j = 0 then 1 else ENNReal.ofReal ((γ j) ^ 2 * (|(k j : ℝ)| ^ (2 * α))⁻¹)

private def eWeightRpow {d : ℕ} (α lam' : ℝ) (γ : Fin d → ℝ) (k : Fin d → ℤ) : ℝ≥0∞ :=
  ∏ j : Fin d,
    if k j = 0 then 1 else ENNReal.ofReal ((γ j) ^ (2 * lam') * (|(k j : ℝ)| ^ (2 * α * lam'))⁻¹)

private theorem ofReal_weight_rpow {a b α lam' : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam') :
    (ENNReal.ofReal (a ^ 2 * (|b| ^ (2 * α))⁻¹)) ^ lam' =
      ENNReal.ofReal (a ^ (2 * lam') * (|b| ^ (2 * α * lam'))⁻¹) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hlam,
    Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast a 2, ← Real.rpow_mul ha,
    Real.inv_rpow (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
    Nat.cast_ofNat, mul_assoc (2 : ℝ) α lam']

private theorem ofReal_inv_korobovSqWeight {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (k : Fin d → ℤ) :
    ENNReal.ofReal (korobovSqWeight α γ k)⁻¹ = eWeight α γ k := by
  rw [inv_korobovSqWeight_eq_prod, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by
    split_ifs <;> [exact zero_le_one; positivity], eWeight]
  exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp

private theorem eWeight_rpow_eq {d : ℕ} {α lam' : ℝ} {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hlam0 : 0 < lam') (k : Fin d → ℤ) :
    (eWeight α γ k) ^ lam' = eWeightRpow α lam' γ k := by
  rw [eWeight, ← ENNReal.prod_rpow_of_nonneg hlam0.le, eWeightRpow]
  exact Finset.prod_congr rfl fun j _ ↦ by
    by_cases hk : k j = 0 <;> simp [hk, ofReal_weight_rpow (hγ j).le hlam0.le]

private theorem ofReal_korobovP_eq {d N : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (g : Fin d → ℤ) :
    ENNReal.ofReal (korobovP d α γ N g) =
      ∑' k : Fin d → ℤ, if (N : ℤ) ∣ QMC.intDot k g ∧ k ≠ 0 then eWeight α γ k else 0 := by
  classical
  have hsum : Summable fun k : Fin d → ℤ ↦
      if k ∈ dualLattice d N g ∧ k ≠ 0 then (korobovSqWeight α γ k)⁻¹ else 0 :=
    (summable_inv_korobovSqWeight hα hγ).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact inv_korobovSqWeight_nonneg hγ k; exact le_rfl])
      fun k ↦ by split_ifs <;> [exact le_rfl; exact inv_korobovSqWeight_nonneg hγ k]
  rw [korobovP_def, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
    split_ifs <;> [exact inv_korobovSqWeight_nonneg hγ k; exact le_rfl]) hsum]
  exact tsum_congr fun k ↦ by
    simp only [mem_dualLattice]; split_ifs <;> [exact ofReal_inv_korobovSqWeight k; simp]

private def finSuccSnocEquiv (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun k := (Fin.init k, k (Fin.last m))
  left_inv p := by ext i <;> simp [Fin.init_snoc]
  right_inv k := by simp

private theorem intDot_snoc {m : ℕ} (k' g' : Fin m → ℤ) (l z : ℤ) :
    QMC.intDot (Fin.snoc k' l) (Fin.snoc g' z) = QMC.intDot k' g' + l * z := by
  simp [QMC.intDot_def, Fin.sum_univ_castSucc]

private theorem snoc_ne_zero_iff {m : ℕ} (k' : Fin m → ℤ) (l : ℤ) :
    Fin.snoc (α := fun _ ↦ ℤ) k' l ≠ 0 ↔ k' ≠ 0 ∨ l ≠ 0 := by
  refine ⟨fun h ↦ not_and_or.mp fun ⟨hk, hl⟩ ↦ h ?_, fun h heq ↦ ?_⟩
  · ext j; exact Fin.lastCases (by simp [hl]) (fun j' ↦ by simp [hk]) j
  · rcases h with hk | hl
    · exact hk (funext fun j ↦ by simpa using congrFun heq (Fin.castSucc j))
    · exact hl (by simpa using congrFun heq (Fin.last m))

private theorem eWeight_snoc {m : ℕ} {α : ℝ} {γExt : ℕ → ℝ} (k' : Fin m → ℤ) (l : ℤ) :
    eWeight α (fun j : Fin (m + 1) ↦ γExt j.1) (Fin.snoc k' l) =
      eWeight α (fun j : Fin m ↦ γExt j.1) k' *
        (if l = 0 then 1 else ENNReal.ofReal ((γExt m) ^ 2 * (|(l : ℝ)| ^ (2 * α))⁻¹)) := by
  rw [eWeight, Fin.prod_univ_castSucc, eWeight]; simp

private theorem ennreal_tsum_eWeightRpow {m : ℕ} {α lam' : ℝ} {γ : Fin m → ℝ}
    (hγ : ∀ j, 0 < γ j) (hβ : 1 < 2 * α * lam') :
    (∑' k : Fin m → ℤ, eWeightRpow α lam' γ k) =
      ∏ j : Fin m, ENNReal.ofReal (1 + 2 * (γ j) ^ (2 * lam') * QMC.realZeta (2 * α * lam')) := by
  induction m with
  | zero => rw [tsum_fintype]; simp [eWeightRpow]
  | succ m ih =>
    let γ' : Fin m → ℝ := fun j ↦ γ (Fin.castSucc j)
    let γL := γ (Fin.last m); have hγL : 0 < γL := hγ _
    let f1 : ℤ → ℝ≥0∞ := fun l ↦
      if l = 0 then 1 else ENNReal.ofReal (γL ^ (2 * lam') * (|(l : ℝ)| ^ (2 * α * lam'))⁻¹)
    rw [← (finSuccSnocEquiv m).tsum_eq]
    have hsplit : ∀ p : (Fin m → ℤ) × ℤ,
        eWeightRpow α lam' γ (finSuccSnocEquiv m p) = eWeightRpow α lam' γ' p.1 * f1 p.2
      | ⟨k', l⟩ => by
        rw [eWeightRpow, Fin.prod_univ_castSucc, eWeightRpow]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by simp [finSuccSnocEquiv, γ'])
          (by simp [finSuccSnocEquiv, f1, γL])
    simp_rw [hsplit, _root_.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ih (fun j ↦ hγ _), Fin.prod_univ_castSucc]; congr 1
    have hadd (l : ℤ) : f1 l = (if l = 0 then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (γL ^ (2 * lam'))
        * (if l = 0 then 0 else ENNReal.ofReal (|(l : ℝ)| ^ (2 * α * lam'))⁻¹) := by
      by_cases hl : l = 0 <;> simp [f1, hl, ENNReal.ofReal_mul (Real.rpow_nonneg hγL.le _)]
    simp_rw [hadd, CompleteLattice.summable.tsum_add CompleteLattice.summable, tsum_ite_eq,
      ENNReal.tsum_mul_left, QMC.ennreal_tsum_int_nonzero_abs_rpow_neg hβ,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hγL.le _), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.rpow_nonneg hγL.le _)
        (mul_nonneg zero_le_two (QMC.realZeta_pos hβ).le))]
    congr 1; ring

private theorem ennreal_tsum_int_nonzero_dvd {N : ℕ} {s : ℝ} (hN : 0 < N) (hs : 1 < s) :
    (∑' l : ℤ, if l ≠ 0 ∧ (N : ℤ) ∣ l then ENNReal.ofReal (|(l : ℝ)| ^ s)⁻¹ else 0) =
      ENNReal.ofReal (((N : ℝ) ^ s)⁻¹ * (2 * QMC.realZeta s)) := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  let f : ℤ → ℝ≥0∞ := fun l ↦ if l ≠ 0 ∧ (N : ℤ) ∣ l then ENNReal.ofReal (|(l : ℝ)| ^ s)⁻¹ else 0
  have hq : HasSum (fun q : ℤ ↦ ENNReal.ofReal ((N : ℝ) ^ s)⁻¹ *
      if q = 0 then 0 else ENNReal.ofReal (|(q : ℝ)| ^ s)⁻¹)
      (ENNReal.ofReal (((N : ℝ) ^ s)⁻¹ * (2 * QMC.realZeta s))) := by
    rw [ENNReal.ofReal_mul (by positivity), ← QMC.ennreal_tsum_int_nonzero_abs_rpow_neg hs,
      ← ENNReal.tsum_mul_left]
    exact CompleteLattice.summable.hasSum
  have hcomp : HasSum (f ∘ fun q ↦ (N : ℤ) * q)
      (ENNReal.ofReal (((N : ℝ) ^ s)⁻¹ * (2 * QMC.realZeta s))) := hq.congr_fun fun q ↦ by
    by_cases hq0 : q = 0 <;> [simp [f, hq0]; simp only [Function.comp_apply, f]]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨mul_ne_zero hN0 hq0, dvd_mul_right _ _⟩ h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq0, ← ENNReal.ofReal_mul (by positivity), ← mul_inv,
      ← Real.mul_rpow (Nat.cast_nonneg N) (abs_nonneg _)]
    congr 2; simp [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  exact ((Function.Injective.hasSum_iff (fun _ _ h ↦ mul_left_cancel₀ hN0 h) fun l hl ↦
    ite_eq_right_iff.mpr fun ⟨_, q, hq⟩ ↦ absurd ⟨q, hq.symm⟩ hl).mp hcomp).tsum_eq

private theorem not_dvd_of_mem_Ico_one {N : ℕ} {z : ℤ} (hz : z ∈ Finset.Ico (1 : ℤ) (N : ℤ)) :
    ¬ (N : ℤ) ∣ z := by
  rw [Finset.mem_Ico] at hz; rintro ⟨q, rfl⟩; have : q = 0 := by nlinarith
  subst this; omega

private theorem sum_Ico_one_count_dvd_le {m N : ℕ} (hNp : Nat.Prime N)
    (k' g' : Fin m → ℤ) {l : ℤ} :
    (∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
        if (N : ℤ) ∣ QMC.intDot k' g' + l * z then (1 : ℝ) else 0) ≤
      if (N : ℤ) ∣ l then (if (N : ℤ) ∣ QMC.intDot k' g' then (N : ℝ) - 1 else 0)
      else (if (N : ℤ) ∣ QMC.intDot k' g' then 0 else 1) := by
  by_cases hl : (N : ℤ) ∣ l <;> by_cases hdot : (N : ℤ) ∣ QMC.intDot k' g' <;>
    simp only [hl, hdot, ↓reduceIte]
  · rw [Finset.sum_congr rfl fun z _ ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (dvd_add hdot (dvd_mul_of_dvd_left hl z)) h,
      Finset.sum_const, nsmul_one, card_Ico_one_cast hNp.two_le]
  · exact (Finset.sum_eq_zero fun z _ ↦ by simp [show ¬ (N : ℤ) ∣ QMC.intDot k' g' + l * z from
      fun h ↦ hdot (by simpa using dvd_sub h (dvd_mul_of_dvd_left hl z))]).le
  · exact (Finset.sum_eq_zero fun z hz ↦ by simp [show ¬ (N : ℤ) ∣ QMC.intDot k' g' + l * z from
      fun h ↦ not_dvd_of_mem_Ico_one hz
        (dvd_of_prime_dvd_mul_left hNp hl (by simpa using dvd_sub h hdot))]).le
  · let hits := (Finset.Ico (1 : ℤ) (N : ℤ)).filter fun z ↦ (N : ℤ) ∣ QMC.intDot k' g' + l * z
    have hcard : hits.card ≤ 1 := Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ by
      simp only [hits, Finset.mem_filter, Finset.mem_Ico] at hz₁ hz₂
      have hsub := dvd_sub hz₁.2 hz₂.2
      rw [show QMC.intDot k' g' + l * z₁ - (QMC.intDot k' g' + l * z₂) = l * (z₁ - z₂) by ring]
        at hsub
      obtain ⟨q, _⟩ := dvd_of_prime_dvd_mul_left hNp hl hsub
      have : q = 0 := by nlinarith [hz₁.1.1, hz₁.1.2, hz₂.1.1, hz₂.1.2]
      subst this; omega
    simpa [hits] using (Nat.cast_le (α := ℝ).mpr hcard)

private theorem dkp_step_alg {T D E q N : ℝ} (hD : 1 ≤ D) (hE : 0 ≤ E) (hT : D + E = T)
    (hq0 : 0 ≤ q) (hqN : N * q ≤ 1) : (N - 1) * D * q + E * (1 - q) ≤ T := by
  have h2 := mul_le_mul_of_nonpos_right hD (sub_nonpos.mpr hqN); rw [← hT] at *; nlinarith

private theorem ofReal_korobovP_snoc {m N : ℕ} {α : ℝ} {γExt : ℕ → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i) (g' : Fin m → ℤ) (z : ℤ) :
    ENNReal.ofReal (korobovP (m + 1) α (fun j ↦ γExt j.1) N (Fin.snoc g' z)) =
      ENNReal.ofReal (korobovP m α (fun j ↦ γExt j.1) N g') + ∑' p : (Fin m → ℤ) × ℤ,
        if p.2 ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot p.1 g' + p.2 * z then
          eWeight α (fun j : Fin m ↦ γExt j.1) p.1 *
            ENNReal.ofReal ((γExt m) ^ 2 * (|(p.2 : ℝ)| ^ (2 * α))⁻¹) else 0 := by
  let γ' : Fin m → ℝ := fun j ↦ γExt j.1; let γA : Fin (m + 1) → ℝ := fun j ↦ γExt j.1
  have hγ' : ∀ j, 0 < γ' j := fun j ↦ hγ j.1; have hγA : ∀ j, 0 < γA j := fun j ↦ hγ j.1
  rw [ofReal_korobovP_eq hα hγA, ← (finSuccSnocEquiv m).tsum_eq]
  have hterm (p : (Fin m → ℤ) × ℤ) :
      (if (N : ℤ) ∣ QMC.intDot (finSuccSnocEquiv m p) (Fin.snoc g' z) ∧
          finSuccSnocEquiv m p ≠ 0 then eWeight α γA (finSuccSnocEquiv m p) else 0) =
        (if p.2 = 0 ∧ (N : ℤ) ∣ QMC.intDot p.1 g' ∧ p.1 ≠ 0 then eWeight α γ' p.1 else 0) +
        (if p.2 ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot p.1 g' + p.2 * z then
          eWeight α γ' p.1 * ENNReal.ofReal ((γExt m) ^ 2 * (|(p.2 : ℝ)| ^ (2 * α))⁻¹) else 0) := by
    rcases p with ⟨k', l⟩
    change (if (N : ℤ) ∣ QMC.intDot (Fin.snoc (α := fun _ ↦ ℤ) k' l) (Fin.snoc g' z) ∧
        Fin.snoc (α := fun _ ↦ ℤ) k' l ≠ 0 then eWeight α γA (Fin.snoc k' l) else 0) = _
    simp only [intDot_snoc, snoc_ne_zero_iff, γA, eWeight_snoc]
    by_cases hl : l = 0 <;> [subst hl; by_cases hd : (N : ℤ) ∣ QMC.intDot k' g' + l * z] <;>
      simp [*, γ']
  simp_rw [hterm, CompleteLattice.summable.tsum_add CompleteLattice.summable]
  congr 1; rw [_root_.tsum_prod', ofReal_korobovP_eq hα hγ' g']
  exact tsum_congr fun k' ↦ by rw [tsum_eq_single (0 : ℤ) fun l hl ↦ by simp [hl]]; simp [γ']

private theorem korobovP_snoc_rpow_sum_Ico_le {m N : ℕ} {α lam' : ℝ} {γExt : ℕ → ℝ}
    (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i)
    (hlam' : lam' ∈ Set.Ioc (1 / (2 * α)) 1) (g' : Fin m → ℤ)
    (hIH : (korobovP m α (fun j : Fin m ↦ γExt j.1) N g') ^ lam' ≤ ((N : ℝ) - 1)⁻¹ *
      (∏ j : Fin m, (1 + 2 * (γExt j.1) ^ (2 * lam') * QMC.realZeta (2 * α * lam')) - 1)) :
    ((N : ℝ) - 1)⁻¹ * ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
        (korobovP (m + 1) α (fun j : Fin (m + 1) ↦ γExt j.1) N (Fin.snoc g' z)) ^ lam' ≤
      ((N : ℝ) - 1)⁻¹ * (∏ j : Fin (m + 1),
        (1 + 2 * (γExt j.1) ^ (2 * lam') * QMC.realZeta (2 * α * lam')) - 1) := by
  classical
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hNp.pos
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hNp.one_lt)
  have hβ : 1 < 2 * α * lam' := by
    linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * α)).mp hlam'.1]
  have hlam0 : 0 < lam' := lt_trans (by positivity) hlam'.1
  let γ' : Fin m → ℝ := fun j ↦ γExt j.1; let γAll : Fin (m + 1) → ℝ := fun j ↦ γExt j.1
  have hγ' : ∀ j, 0 < γ' j := fun j ↦ hγ j.1; have hγAll : ∀ j, 0 < γAll j := fun j ↦ hγ j.1
  let θ : ℤ → ℝ≥0∞ := fun z ↦ ∑' p : (Fin m → ℤ) × ℤ,
    if p.2 ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot p.1 g' + p.2 * z then
      eWeight α γ' p.1 * ENNReal.ofReal ((γExt m) ^ 2 * (|(p.2 : ℝ)| ^ (2 * α))⁻¹) else 0
  let w1p : ℤ → ℝ≥0∞ := fun l ↦
    if l = 0 then 0 else ENNReal.ofReal ((γExt m) ^ (2 * lam') * (|(l : ℝ)| ^ (2 * α * lam'))⁻¹)
  let term : ℤ → (Fin m → ℤ) × ℤ → ℝ≥0∞ := fun z p ↦
    if p.2 ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot p.1 g' + p.2 * z then
      eWeightRpow α lam' γ' p.1 * w1p p.2 else 0
  have hθ_rpow (z : ℤ) : (θ z) ^ lam' ≤ ∑' p : (Fin m → ℤ) × ℤ, term z p := by
    refine (ennreal_rpow_tsum_le _ hlam0 hlam'.2).trans_eq (tsum_congr fun ⟨k', l⟩ ↦ ?_)
    by_cases hc : l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot k' g' + l * z
    · dsimp only [term]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
        ENNReal.mul_rpow_of_nonneg _ _ hlam0.le, eWeight_rpow_eq hγ' hlam0 k']
      simp [w1p, hc.1, ofReal_weight_rpow (hγ m).le hlam0.le]
    · simp [term, hc, ENNReal.zero_rpow_of_pos hlam0]
  let T : ℝ := ∏ j : Fin m, (1 + 2 * (γExt j.1) ^ (2 * lam') * QMC.realZeta (2 * α * lam'))
  let De : ℝ≥0∞ := ∑' k' : Fin m → ℤ,
    if (N : ℤ) ∣ QMC.intDot k' g' then eWeightRpow α lam' γ' k' else 0
  let Ee : ℝ≥0∞ := ∑' k' : Fin m → ℤ,
    if ¬ (N : ℤ) ∣ QMC.intDot k' g' then eWeightRpow α lam' γ' k' else 0
  have hT_fac (i : ℕ) : 1 ≤ 1 + 2 * (γExt i) ^ (2 * lam') * QMC.realZeta (2 * α * lam') := by
    have := (QMC.realZeta_pos hβ).le; have := (hγ i).le
    exact le_add_of_nonneg_right (by positivity)
  have hDE_eq : De + Ee = ENNReal.ofReal T := by
    rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ zero_le_one.trans (hT_fac j.1),
      ← ennreal_tsum_eWeightRpow hγ' hβ]
    exact tsum_congr fun k' ↦ by by_cases h : (N : ℤ) ∣ QMC.intDot k' g' <;> simp [h]
  have hDe_lt : De ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hDE_eq ▸ le_self_add)
  have hEe_lt : Ee ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hDE_eq ▸ le_add_self)
  have hT_ge1 : 1 ≤ T := Finset.one_le_prod₀ fun j _ ↦ hT_fac j.1
  have hDE_real : De.toReal + Ee.toReal = T := by
    rw [← ENNReal.toReal_add hDe_lt hEe_lt, hDE_eq, ENNReal.toReal_ofReal (by linarith)]
  have hDe_ge1 : 1 ≤ De.toReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp <| by
    rw [ENNReal.ofReal_one, ENNReal.ofReal_toReal hDe_lt]
    exact (by simp [eWeightRpow] : (1 : ℝ≥0∞) ≤ if (N : ℤ) ∣ QMC.intDot (0 : Fin m → ℤ) g' then
      eWeightRpow α lam' γ' 0 else 0).trans (_root_.le_tsum (f := fun k' : Fin m → ℤ ↦
        if (N : ℤ) ∣ QMC.intDot k' g' then eWeightRpow α lam' γ' k' else 0) 0)
  let c := 2 * (γExt m) ^ (2 * lam') * QMC.realZeta (2 * α * lam')
  let q := ((N : ℝ) ^ (2 * α * lam'))⁻¹
  have hc_nonneg : 0 ≤ c := by
    have := Real.rpow_nonneg (hγ m).le (2 * lam'); have := (QMC.realZeta_pos hβ).le; positivity
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr (Real.rpow_nonneg hN_pos.le _)
  have hq1 : q ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hNp.one_lt.le) (by linarith))
  have hNq_le : (N : ℝ) * q ≤ 1 := by
    rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _), one_mul]
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNp.pos) hβ.le
  have hw1p_mul (l : ℤ) : w1p l = ENNReal.ofReal ((γExt m) ^ (2 * lam')) *
      (if l = 0 then 0 else ENNReal.ofReal (|(l : ℝ)| ^ (2 * α * lam'))⁻¹) := by
    by_cases hl : l = 0 <;> simp [w1p, hl, ENNReal.ofReal_mul (Real.rpow_nonneg (hγ m).le _)]
  have hw1p_dvd_val :
      (∑' l : ℤ, if l ≠ 0 ∧ (N : ℤ) ∣ l then w1p l else 0) = ENNReal.ofReal (q * c) := by
    have hmul (l : ℤ) : (if l ≠ 0 ∧ (N : ℤ) ∣ l then w1p l else 0) = ENNReal.ofReal ((γExt m) ^
        (2 * lam')) * (if l ≠ 0 ∧ (N : ℤ) ∣ l then ENNReal.ofReal (|(l : ℝ)| ^
        (2 * α * lam'))⁻¹ else 0) := by
      by_cases h1 : l = 0 <;> by_cases h2 : (N : ℤ) ∣ l <;> simp [hw1p_mul, h1, h2]
    simp_rw [hmul, ENNReal.tsum_mul_left, ennreal_tsum_int_nonzero_dvd hNp.pos hβ,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hγ m).le _)]
    congr 1; dsimp [q, c]; ring
  have hw1p_ndvd_val :
      (∑' l : ℤ, if l ≠ 0 ∧ ¬ (N : ℤ) ∣ l then w1p l else 0) = ENNReal.ofReal ((1 - q) * c) := by
    have hall : (∑' l : ℤ, w1p l) = ENNReal.ofReal c := by
      simp_rw [hw1p_mul, ENNReal.tsum_mul_left, QMC.ennreal_tsum_int_nonzero_abs_rpow_neg hβ,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hγ m).le _)]
      congr 1; dsimp [c]; ring
    refine (ENNReal.add_right_inj (a := ENNReal.ofReal (q * c)) ENNReal.ofReal_ne_top).mp ?_
    calc ENNReal.ofReal (q * c) + (∑' l : ℤ, if l ≠ 0 ∧ ¬ (N : ℤ) ∣ l then w1p l else 0)
        = ∑' l : ℤ, w1p l := by
          rw [← hw1p_dvd_val, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
          exact tsum_congr fun l ↦ by
            by_cases hl : l = 0 <;> [simp [w1p, hl]; by_cases hd : (N : ℤ) ∣ l <;> simp [hl, hd]]
      _ = ENNReal.ofReal (q * c) + ENNReal.ofReal ((1 - q) * c) := by
          rw [hall, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (sub_nonneg.mpr hq1) hc_nonneg)]; congr 1; ring
  let tA : (Fin m → ℤ) × ℤ → ℝ≥0∞ := fun p ↦ (if (N : ℤ) ∣ QMC.intDot p.1 g' then
      ENNReal.ofReal ((N : ℝ) - 1) * eWeightRpow α lam' γ' p.1 else 0) *
    (if p.2 ≠ 0 ∧ (N : ℤ) ∣ p.2 then w1p p.2 else 0)
  let tB : (Fin m → ℤ) × ℤ → ℝ≥0∞ := fun p ↦ (if ¬ (N : ℤ) ∣ QMC.intDot p.1 g' then
      eWeightRpow α lam' γ' p.1 else 0) * (if p.2 ≠ 0 ∧ ¬ (N : ℤ) ∣ p.2 then w1p p.2 else 0)
  have hsum_θ : ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ), (θ z) ^ lam' ≤ ENNReal.ofReal (c * T) := by
    have htA : (∑' p : (Fin m → ℤ) × ℤ, tA p) =
        ENNReal.ofReal ((N : ℝ) - 1) * De * ENNReal.ofReal (q * c) := by
      rw [_root_.tsum_prod', show (fun k' ↦ ∑' l : ℤ, tA (k', l)) = fun k' ↦ (if (N : ℤ) ∣
          QMC.intDot k' g' then ENNReal.ofReal ((N : ℝ) - 1) * eWeightRpow α lam' γ' k' else 0) *
          ENNReal.ofReal (q * c) from funext fun k' ↦ by
        simp only [tA]; exact ENNReal.tsum_mul_left.trans (congrArg _ hw1p_dvd_val),
        ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      exact congrArg (· * _) (tsum_congr fun k' ↦ by
        by_cases hk : (N : ℤ) ∣ QMC.intDot k' g' <;> simp [hk])
    have htB : (∑' p : (Fin m → ℤ) × ℤ, tB p) = Ee * ENNReal.ofReal ((1 - q) * c) := by
      rw [_root_.tsum_prod', show (fun k' ↦ ∑' l : ℤ, tB (k', l)) = fun k' ↦ (if ¬ (N : ℤ) ∣
          QMC.intDot k' g' then eWeightRpow α lam' γ' k' else 0) * ENNReal.ofReal ((1 - q) * c)
        from funext fun k' ↦ by
        simp only [tB]; exact ENNReal.tsum_mul_left.trans (congrArg _ hw1p_ndvd_val),
        ENNReal.tsum_mul_right]
    calc ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ), (θ z) ^ lam'
        ≤ ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ), ∑' p, term z p := Finset.sum_le_sum fun z _ ↦ hθ_rpow z
      _ = ∑' p, ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ), term z p :=
          (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ ≤ ∑' p, (tA p + tB p) := _root_.tsum_le_tsum fun ⟨k', l⟩ ↦ by
          by_cases hl : l = 0
          · simp [term, tA, tB, hl]
          · have hfac : (∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ), term z (k', l)) = ENNReal.ofReal
                (∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
                  if (N : ℤ) ∣ QMC.intDot k' g' + l * z then (1 : ℝ) else 0) *
                (eWeightRpow α lam' γ' k' * w1p l) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num),
                Finset.sum_mul]
              exact Finset.sum_congr rfl fun z _ ↦ by
                by_cases hz : (N : ℤ) ∣ QMC.intDot k' g' + l * z <;> simp [term, hl, hz]
            rw [hfac]; refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (sum_Ico_one_count_dvd_le hNp k' g')) _).trans_eq ?_
            by_cases hld : (N : ℤ) ∣ l <;> by_cases hdot : (N : ℤ) ∣ QMC.intDot k' g' <;>
              simp [tA, tB, hl, hld, hdot, mul_assoc]
      _ = ENNReal.ofReal (c * (((N : ℝ) - 1) * De.toReal * q + Ee.toReal * (1 - q))) := by
          rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, htA, htB]
          conv_lhs => rw [← ENNReal.ofReal_toReal hDe_lt, ← ENNReal.ofReal_toReal hEe_lt]
          rw [← ENNReal.ofReal_mul hNm1_pos.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (by positivity)
              (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hc_nonneg))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (c * T) := ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
            (dkp_step_alg hDe_ge1 ENNReal.toReal_nonneg hDE_real hq_nonneg hNq_le) hc_nonneg
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hNm1_pos.le)
    (sub_nonneg.mpr (Finset.one_le_prod₀ fun j _ ↦ hT_fac j.1)))).mp ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hNm1_pos.le),
    ENNReal.ofReal_sum_of_nonneg fun z _ ↦ Real.rpow_nonneg (korobovP_nonneg hγAll _) _,
    Finset.sum_congr rfl fun z _ ↦
      (ENNReal.ofReal_rpow_of_nonneg (korobovP_nonneg hγAll _) hlam0.le).symm]
  calc ENNReal.ofReal ((N : ℝ) - 1)⁻¹ * ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
        (ENNReal.ofReal (korobovP (m + 1) α γAll N (Fin.snoc g' z))) ^ lam'
      ≤ ENNReal.ofReal ((N : ℝ) - 1)⁻¹ * ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
          ((ENNReal.ofReal (korobovP m α γ' N g')) ^ lam' + (θ z) ^ lam') :=
        mul_le_mul_right (Finset.sum_le_sum fun z _ ↦
          ofReal_korobovP_snoc hα hγ g' z ▸ ENNReal.rpow_add_le_add_rpow _ _ hlam0.le hlam'.2) _
    _ = ENNReal.ofReal ((korobovP m α γ' N g') ^ lam') +
          ENNReal.ofReal ((N : ℝ) - 1)⁻¹ * ∑ z ∈ Finset.Ico (1 : ℤ) (N : ℤ), (θ z) ^ lam' := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          card_Ico_one_cast hNp.two_le, ENNReal.ofReal_rpow_of_nonneg (korobovP_nonneg hγ' _)
            hlam0.le, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNm1_pos.le),
          inv_mul_cancel₀ hNm1_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * (T - 1)) +
          ENNReal.ofReal ((N : ℝ) - 1)⁻¹ * ENNReal.ofReal (c * T) :=
        add_le_add (ENNReal.ofReal_le_ofReal hIH) (mul_le_mul_right hsum_θ _)
    _ = ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * (∏ j : Fin (m + 1),
          (1 + 2 * (γExt j.1) ^ (2 * lam') * QMC.realZeta (2 * α * lam')) - 1)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hNm1_pos.le), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (inv_nonneg.mpr hNm1_pos.le) (by positivity))]
        congr 1; rw [Fin.prod_univ_castSucc]; simp [T, c]; ring

private theorem korobovP_zero_dim {N : ℕ} {α : ℝ} (γ : Fin 0 → ℝ) (g : Fin 0 → ℤ) :
    korobovP 0 α γ N g = 0 := by
  rw [korobovP_def, tsum_fintype]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [Subsingleton.elim k 0]

private theorem korobovP_one_dim_rpow_le {N : ℕ} {α lam' : ℝ} {γExt : ℕ → ℝ}
    (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i)
    (hlam' : lam' ∈ Set.Ioc (1 / (2 * α)) 1) {z : ℤ} (hz : z ∈ Finset.Ico (1 : ℤ) (N : ℤ)) :
    (korobovP 1 α (fun j : Fin 1 ↦ γExt j.1) N (fun _ ↦ z)) ^ lam' ≤ ((N : ℝ) - 1)⁻¹ *
      (∏ j : Fin 1, (1 + 2 * (γExt j.1) ^ (2 * lam') * QMC.realZeta (2 * α * lam')) - 1) := by
  have hlam0 : 0 < lam' := lt_trans (by positivity) hlam'.1
  have havg := korobovP_snoc_rpow_sum_Ico_le hNp hα hγ hlam' (Fin.elim0 : Fin 0 → ℤ)
    (by simp [korobovP_zero_dim, Real.zero_rpow hlam0.ne'])
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hNp.one_lt)
  have hconst (w : ℤ) (hw : w ∈ Finset.Ico (1 : ℤ) (N : ℤ)) :
      korobovP 1 α (fun j : Fin 1 ↦ γExt j.1) N (Fin.snoc (α := fun _ ↦ ℤ) Fin.elim0 w) =
        korobovP 1 α (fun j : Fin 1 ↦ γExt j.1) N (fun _ ↦ z) := by
    rw [korobovP_def, korobovP_def]; refine tsum_congr fun k ↦ ?_
    have hcongr (u : ℤ) (hu : u ∈ Finset.Ico (1 : ℤ) (N : ℤ)) :
        ((N : ℤ) ∣ QMC.intDot k (fun _ ↦ u)) ↔ (N : ℤ) ∣ k 0 := by
      rw [QMC.intDot_def, Fin.sum_univ_one]
      exact ⟨fun h ↦ dvd_of_prime_dvd_mul_left hNp (not_dvd_of_mem_Ico_one hu)
        (mul_comm (k 0) u ▸ h), fun h ↦ dvd_mul_of_dvd_left h u⟩
    simp only [mem_dualLattice, show Fin.snoc (α := fun _ ↦ ℤ) Fin.elim0 w = fun _ ↦ w from
      funext fun j ↦ by fin_cases j; exact Fin.snoc_last _ _, hcongr w hw, hcongr z hz]
  rwa [show ((N : ℝ) - 1)⁻¹ * ∑ w ∈ Finset.Ico (1 : ℤ) (N : ℤ), (korobovP 1 α
        (fun j : Fin 1 ↦ γExt j.1) N (Fin.snoc (α := fun _ ↦ ℤ) Fin.elim0 w)) ^ lam' =
      (korobovP 1 α (fun j : Fin 1 ↦ γExt j.1) N (fun _ ↦ z)) ^ lam' from by
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [hconst w hw], Finset.sum_const, nsmul_eq_mul,
      card_Ico_one_cast hNp.two_le, ← mul_assoc, inv_mul_cancel₀ hNm1_pos.ne', one_mul]] at havg

/-- DKP22 Theorem 3.7 (`sec_g_construction`, L814): coordinate-by-coordinate bound for any
step-minimizing generating-vector family `g : (m : ℕ) → Fin m → ℤ`. -/
theorem korobovP_rpow_le_of_step_min {d N : ℕ} {α lam' : ℝ} {γExt : ℕ → ℝ}
    (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i)
    (hlam' : lam' ∈ Set.Ioc (1 / (2 * α)) 1) (g : (m : ℕ) → Fin m → ℤ)
    (hg1 : 1 ≤ d → g 1 0 ∈ Finset.Ico (1 : ℤ) (N : ℤ))
    (hg_step : ∀ m : ℕ, 1 ≤ m → m < d → ∀ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
      korobovP (m + 1) α (fun j ↦ γExt j.1) N (g (m + 1)) ≤
        korobovP (m + 1) α (fun j ↦ γExt j.1) N (Fin.snoc (g m) z)) :
    (korobovP d α (fun j : Fin d ↦ γExt j.1) N (g d)) ^ lam' ≤
      ((N : ℝ) - 1)⁻¹ * (targetProd d α (fun j : Fin d ↦ γExt j.1) (2 * lam') - 1) := by
  have hlam0 : 0 < lam' := lt_trans (by positivity) hlam'.1
  rw [targetProd_def,
    Finset.prod_congr rfl fun j _ ↦ by rw [show α * (2 * lam') = 2 * α * lam' by ring]]
  have hmain (m : ℕ) (hm : m ≤ d) :
      (korobovP m α (fun j : Fin m ↦ γExt j.1) N (g m)) ^ lam' ≤ ((N : ℝ) - 1)⁻¹ *
        (∏ j : Fin m, (1 + 2 * (γExt j.1) ^ (2 * lam') * QMC.realZeta (2 * α * lam')) - 1) := by
    induction m with
    | zero => simp [korobovP_zero_dim, Real.zero_rpow hlam0.ne']
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; rw [show g 1 = fun _ ↦ g 1 0 from funext fun j ↦ by fin_cases j; rfl]
        exact korobovP_one_dim_rpow_le hNp hα hγ hlam' (hg1 hm)
      · have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hNp.one_lt)
        refine le_trans ((le_inv_mul_iff₀ hNm1_pos).mpr ?_)
          (korobovP_snoc_rpow_sum_Ico_le hNp hα hγ hlam' (g m) (ih (by omega)))
        rw [← card_Ico_one_cast hNp.two_le, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun z hz ↦ Real.rpow_le_rpow
          (korobovP_nonneg (fun j ↦ hγ j.1) _) (hg_step m (by omega) (by omega) z hz) hlam0.le
  exact hmain d le_rfl

/-- DKP22 Theorem 3.7 (`L817`) with `λ = 2 λ' ∈ (1 / α, 2]` and `2 / N` prefactor. -/
theorem korobovP_le_of_step_min {d N : ℕ} {α lam : ℝ} {γExt : ℕ → ℝ}
    (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i)
    (hlam : lam ∈ Set.Ioc (1 / α) 2) (g : (m : ℕ) → Fin m → ℤ)
    (hg1 : 1 ≤ d → g 1 0 ∈ Finset.Ico (1 : ℤ) (N : ℤ))
    (hg_step : ∀ m : ℕ, 1 ≤ m → m < d → ∀ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
      korobovP (m + 1) α (fun j ↦ γExt j.1) N (g (m + 1)) ≤
        korobovP (m + 1) α (fun j ↦ γExt j.1) N (Fin.snoc (g m) z)) :
    korobovP d α (fun j : Fin d ↦ γExt j.1) N (g d) ≤
      ((2 / (N : ℝ)) * targetProd d α (fun j : Fin d ↦ γExt j.1) lam) ^ (2 / lam) := by
  have hα0 : 0 < α := by linarith
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam.1
  have hβ : 1 < α * lam := by linarith [(div_lt_iff₀ hα0).mp hlam.1]
  have hlam' : lam / 2 ∈ Set.Ioc (1 / (2 * α)) 1 :=
    ⟨(div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith), by linarith [hlam.2]⟩
  have hbase := korobovP_rpow_le_of_step_min hNp hα hγ hlam' g hg1 hg_step
  rw [show 2 * (lam / 2) = lam by ring] at hbase
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNp.two_le
  have hinv_le : ((N : ℝ) - 1)⁻¹ ≤ 2 / (N : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hT_ge : 1 ≤ targetProd d α (fun j : Fin d ↦ γExt j.1) lam :=
    targetProd_def d α _ lam ▸ Finset.one_le_prod₀ fun j _ ↦ by
      have := (QMC.realZeta_pos hβ).le; have := (hγ j.1).le
      exact le_add_of_nonneg_right (by positivity)
  have hP_nonneg := korobovP_nonneg (fun j ↦ hγ j.1) (g d) (N := N) (α := α)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hP_nonneg _) (hbase.trans <|
    (mul_le_mul_of_nonneg_right hinv_le (sub_nonneg.mpr hT_ge)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)))
    (by positivity : 0 ≤ 2 / lam)
  rwa [← Real.rpow_mul hP_nonneg, show lam / 2 * (2 / lam) = 1 by field_simp [hlam0.ne'],
    Real.rpow_one] at hpow

/-- CBC figure-of-merit lower bound (`cbc_rho`, L820) for any `λ ∈ (1/α, 2]`. -/
theorem optObjective_lt_meritRho_of_step_min {d N : ℕ} {α lam : ℝ} {γExt : ℕ → ℝ}
    (hd : 0 < d) (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i)
    (hlam : lam ∈ Set.Ioc (1 / α) 2) (g : (m : ℕ) → Fin m → ℤ)
    (hg1 : 1 ≤ d → g 1 0 ∈ Finset.Ico (1 : ℤ) (N : ℤ))
    (hg_step : ∀ m : ℕ, 1 ≤ m → m < d → ∀ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
      korobovP (m + 1) α (fun j ↦ γExt j.1) N (g (m + 1)) ≤
        korobovP (m + 1) α (fun j ↦ γExt j.1) N (Fin.snoc (g m) z)) :
    optObjective d α (fun j : Fin d ↦ γExt j.1) ((N : ℝ) / 2) lam <
      meritRho d α (fun j : Fin d ↦ γExt j.1) N (g d) := by
  have hα0 : 0 < α := (by linarith); have hN0 := hNp.pos
  let γ : Fin d → ℝ := fun j ↦ γExt j.1; have hγd : ∀ j, 0 < γ j := fun j ↦ hγ j.1
  have hβ : 1 < α * lam := by linarith [(div_lt_iff₀ hα0).mp hlam.1]
  have hT_pos : 0 < targetProd d α γ lam := targetProd_def d α γ lam ▸ Finset.prod_pos fun j _ ↦ by
    have := QMC.realZeta_pos hβ; have := Real.rpow_pos_of_pos (hγd j) lam; positivity
  let b := (2 / (N : ℝ)) * targetProd d α γ lam
  have hb_pos : 0 < b := mul_pos (div_pos (by norm_num) (Nat.cast_pos.mpr hN0)) hT_pos
  have hbase_pos : 0 < b ^ (1 / lam) := Real.rpow_pos_of_pos hb_pos _
  have h3 : (meritRho d α γ N (g d))⁻¹ ^ 2 < (b ^ (1 / lam)) ^ 2 :=
    lt_of_lt_of_le (inv_meritRho_sq_lt_korobovP hd hN0 hα hγd (g d))
      ((korobovP_le_of_step_min hNp hα hγ hlam g hg1 hg_step).trans_eq (by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb_pos.le, Nat.cast_ofNat]; congr 1; ring))
  have hopt_eq : optObjective d α γ ((N : ℝ) / 2) lam = (b ^ (1 / lam))⁻¹ := by
    rw [optObjective_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlam.1)),
      ← Real.inv_rpow hb_pos.le]
    congr 1; dsimp [b]; rw [mul_inv, inv_div, div_eq_mul_inv]
  exact hopt_eq ▸ inv_lt_of_inv_lt₀ (meritRho_pos hd hN0 hα0 hγd (g d))
    (lt_of_pow_lt_pow_left₀ 2 hbase_pos.le h3)

/-- Non-strict `chosenRadius ≤ meritRho` bound for any step-minimizing family `g`. -/
theorem chosenRadius_le_meritRho_of_step_min {d N : ℕ} {α : ℝ} {γExt : ℕ → ℝ}
    (hd : 0 < d) (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i)
    (g : (m : ℕ) → Fin m → ℤ)
    (hg1 : 1 ≤ d → g 1 0 ∈ Finset.Ico (1 : ℤ) (N : ℤ))
    (hg_step : ∀ m : ℕ, 1 ≤ m → m < d → ∀ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
      korobovP (m + 1) α (fun j ↦ γExt j.1) N (g (m + 1)) ≤
        korobovP (m + 1) α (fun j ↦ γExt j.1) N (Fin.snoc (g m) z)) :
    chosenRadius d α (fun j : Fin d ↦ γExt j.1) ((N : ℝ) / 2) ≤
      meritRho d α (fun j : Fin d ↦ γExt j.1) N (g d) := by
  refine chosenRadius_def _ _ _ _ ▸ csSup_le
    ⟨_, 2, ⟨by rw [div_lt_iff₀ (by linarith : (0 : ℝ) < α)]; linarith, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨_, hlam, rfl⟩
  exact (optObjective_lt_meritRho_of_step_min hd hNp hα hγ hlam g hg1 hg_step).le

/-! ### 5. Lemma 4 (`lem_g_exist`): Fiber Length Bounds -/

private theorem rWeight_rpow_one_div {d : ℕ} {α : ℝ} (hα : 0 < α) {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (k : Fin d → ℤ) :
    (rWeight α γ k) ^ (1 / α) =
      ∏ j ∈ QMC.intVecSupport k, |(k j : ℝ)| / (γ j) ^ (1 / α) := by
  rw [rWeight_def]
  induction (QMC.intVecSupport k) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hnn (i : Fin d) := div_nonneg (Real.rpow_nonneg (abs_nonneg (k i : ℝ)) α) (hγ i).le
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Real.mul_rpow (hnn j)
        (Finset.prod_nonneg fun i _ ↦ hnn i), ih, Real.div_rpow (Real.rpow_nonneg
        (abs_nonneg _) _) (hγ j).le, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hα.ne',
      Real.rpow_one]

private theorem sum_erase_empty_two_pow (d : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅, 2 ^ u.card = 3 ^ d - 1 := by
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin d)))
    (fun u ↦ 2 ^ u.card) (Finset.mem_univ ∅)
  have hpow : ∑ u : Finset (Fin d), 2 ^ u.card = 3 ^ d := by
    simpa [Finset.powerset_univ, Finset.prod_const] using
      (Finset.prod_one_add (f := fun _ : Fin d ↦ (2 : ℕ)) (s := Finset.univ)).symm
  simp only [Finset.card_empty, pow_zero] at hadd; omega

private theorem abs_sub_eq_abs_sub_abs_of_same_sign {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : decide (0 < a) = decide (0 < b)) : |((a - b : ℤ) : ℝ)| = |(|(a : ℝ)| - |(b : ℝ)|)| := by
  suffices h : |a - b| = abs (|a| - |b|) by simpa using congrArg (Int.cast (R := ℝ)) h
  rcases lt_or_gt_of_ne ha with ha' | ha0
  · have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp (by simpa [ha'.not_gt] using hs)) hb
    rw [abs_of_neg ha', abs_of_neg hb', ← abs_neg (a - b)]; congr 1; ring
  · have hb0 : 0 < b := by simpa [ha0] using hs
    rw [abs_of_pos ha0, abs_of_pos hb0]

private theorem abs_sub_lt_max_of_same_sign {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : decide (0 < a) = decide (0 < b)) : |((a - b : ℤ) : ℝ)| < max |(a : ℝ)| |(b : ℝ)| := by
  rw [abs_sub_eq_abs_sub_abs_of_same_sign ha hb hs, abs_sub_lt_iff]
  have ha0 : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hb0 : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
  exact ⟨by linarith [le_max_left |(a : ℝ)| |(b : ℝ)|],
    by linarith [le_max_right |(a : ℝ)| |(b : ℝ)|]⟩

private theorem dyadic_bin_bounds {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ ⌊Real.logb 2 x⌋₊ ≤ x ∧ x < 2 * (2 : ℝ) ^ ⌊Real.logb 2 x⌋₊ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  refine ⟨Real.rpow_natCast 2 _ ▸ (Real.le_logb_iff_rpow_le one_lt_two hx0).mp
      (Nat.floor_le (Real.logb_nonneg one_lt_two hx)), ?_⟩
  have hhi := (Real.logb_lt_iff_lt_rpow one_lt_two hx0).mp <|
    by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 x)
  rwa [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one, mul_comm] at hhi

/-- Deterministic Lemma 4 (`lem_g_exist`, `(bound_g_exist)`, L830–919):
if `M ≤ ρ(g)` and `M^(1/α) ≤ 2^m`, then `maxFiberLength ≤ 1 + (3^d - 1) * (m + d)^(d - 1)`. -/
theorem maxFiberLength_le_of_le_meritRho {d N m : ℕ} {α M : ℝ} {γ : Fin d → ℝ} {g : Fin d → ℤ}
    (hα : 0 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1) (hM0 : 0 ≤ M)
    (hMm : M ^ (1 / α) ≤ (2 : ℝ) ^ m) (hρ : M ≤ meritRho d α γ N g) :
    maxFiberLength d α γ N g M ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) := by
  classical
  have hγp : ∀ j, 0 < γ j := fun j ↦ (hγ j).1
  rw [maxFiberLength_def]; refine Finset.sup_le fun l _ ↦ ?_; rw [fiberLength_def]
  let F := fiber d α γ N g M l; let F₀ := F.erase 0
  have hF_le : F.card ≤ 1 + F₀.card := by
    dsimp [F₀]; by_cases h0 : (0 : Fin d → ℤ) ∈ F <;>
      [have := Finset.card_erase_add_one h0; rw [Finset.erase_eq_of_notMem h0]] <;> omega
  let U : Finset (Finset (Fin d)) := (Finset.univ : Finset (Finset (Fin d))).erase ∅
  have hpart : F₀.card = ∑ u ∈ U, (F₀.filter fun k ↦ QMC.intVecSupport k = u).card :=
    Finset.card_eq_sum_card_fiberwise fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (funext fun j ↦ by
        simpa [QMC.mem_intVecSupport] using show j ∉ QMC.intVecSupport k by rw [h]; simp),
      Finset.mem_univ _⟩
  let t : (Fin d → ℤ) → Fin d → ℝ := fun k j ↦ |(k j : ℝ)| / (γ j) ^ (1 / α)
  have ht_ge1 {k : Fin d → ℤ} {j : Fin d} (hj : j ∈ QMC.intVecSupport k) : 1 ≤ t k j :=
    (one_le_div (Real.rpow_pos_of_pos (hγ j).1 _)).mpr ((Real.rpow_le_one (hγ j).1.le (hγ j).2
      (by positivity)).trans (by exact_mod_cast Int.one_le_abs (QMC.mem_intVecSupport.mp hj)))
  have hbucket (u : Finset (Fin d)) (hu : u ∈ U) :
      (F₀.filter fun k ↦ QMC.intVecSupport k = u).card ≤ 2 ^ u.card * (m + d) ^ (d - 1) := by
    have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hu).1
    let j₀ : Fin d := u.min' hu_ne; let u' := u.erase j₀
    let Fu := F₀.filter fun k ↦ QMC.intVecSupport k = u
    let φ : (Fin d → ℤ) → (Fin d → Bool) × (Fin d → ℕ) := fun k ↦
      (fun j ↦ if j ∈ u then decide (0 < k j) else false,
        fun j ↦ if j ∈ u' then ⌊Real.logb 2 (t k j)⌋₊ else 0)
    let B := (Fintype.piFinset fun j : Fin d ↦
        if j ∈ u then (Finset.univ : Finset Bool) else {false}) ×ˢ
      (Fintype.piFinset fun j : Fin d ↦ if j ∈ u' then Finset.range m else {0})
    have hsub : Fu.image φ ⊆ B := by
      rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter, Finset.mem_erase, mem_fiber, mem_hypCross hα hγp] at hk
      have hpow_sum : (2 : ℝ) ^ (∑ j ∈ u', ⌊Real.logb 2 (t k j)⌋₊) < (2 : ℝ) ^ m := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine ((Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦
            (dyadic_bin_bounds (ht_ge1 (hk.2 ▸ Finset.erase_subset _ _ hj))).1).trans
          (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
            (fun j _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (hγ j).1.le _))
            fun j hj _ ↦ ht_ge1 (hk.2 ▸ hj))).trans_lt ?_
        rw [← hk.2, ← rWeight_rpow_one_div hα hγp k]
        exact (Real.rpow_lt_rpow (rWeight_nonneg hγp k) hk.1.2.1 (by positivity)).trans_le hMm
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_,
        Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
      · by_cases hj : j ∈ u <;> simp only [φ, hj, ↓reduceIte, Finset.mem_univ, Finset.mem_singleton]
      · by_cases hj : j ∈ u' <;>
          simp only [φ, hj, ↓reduceIte, Finset.mem_range, Finset.mem_singleton]
        exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j ↦ ⌊Real.logb 2 (t k j)⌋₊)
          (fun _ _ ↦ Nat.zero_le _) hj)
          ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by exact_mod_cast hpow_sum))
    have hinj : Set.InjOn φ Fu := by
      suffices hmain : ∀ k ∈ Fu, ∀ k' ∈ Fu, φ k = φ k' → k ≠ k' → t k' j₀ ≤ t k j₀ → False from
        fun k hk k' hk' hφ ↦ by_contra fun hne ↦
          (le_total (t k' j₀) (t k j₀)).elim (hmain k hk k' hk' hφ hne)
            (hmain k' hk' k hk hφ.symm (Ne.symm hne))
      intro k hk k' hk' hφ hne hc
      obtain ⟨hkF, hks⟩ := Finset.mem_filter.mp hk; obtain ⟨hk'F, hk's⟩ := Finset.mem_filter.mp hk'
      have hk_mem := mem_fiber.mp (Finset.mem_erase.mp hkF).2
      have hk'_mem := mem_fiber.mp (Finset.mem_erase.mp hk'F).2
      have hlt_u (j : Fin d) (hj : j ∈ u) : t (k - k') j < t k j := by
        have hkj := QMC.mem_intVecSupport.mp (hks ▸ hj)
        have hk'j := QMC.mem_intVecSupport.mp (hk's ▸ hj)
        have hsg : decide (0 < k j) = decide (0 < k' j) := by
          simpa [φ, hj] using congrFun (congrArg Prod.fst hφ) j
        have hgp : 0 < (γ j) ^ (1 / α) := Real.rpow_pos_of_pos (hγ j).1 _
        by_cases hj0 : j = j₀
        · subst hj0; refine lt_of_lt_of_le ?_ (max_eq_left hc).le
          dsimp only [t, Pi.sub_apply]; rw [max_div_div_right hgp.le]
          exact div_lt_div_of_pos_right (abs_sub_lt_max_of_same_sign hkj hk'j hsg) hgp
        · have hj' : j ∈ u' := Finset.mem_erase.mpr ⟨hj0, hj⟩
          have hbin {x : Fin d → ℤ} (hx : j ∈ QMC.intVecSupport x)
              (hb : ⌊Real.logb 2 (t x j)⌋₊ = ⌊Real.logb 2 (t k j)⌋₊) :=
            hb ▸ dyadic_bin_bounds (ht_ge1 hx)
          obtain ⟨hk_lo, hk_hi⟩ := hbin (hks ▸ hj) rfl
          obtain ⟨hk'_lo, hk'_hi⟩ := hbin (hk's ▸ hj)
            (by simpa [φ, hj'] using (congrFun (congrArg Prod.snd hφ) j).symm)
          rw [show t (k - k') j = |t k j - t k' j| by
            simp only [t, Pi.sub_apply, abs_sub_eq_abs_sub_abs_of_same_sign hkj hk'j hsg,
              abs_div, abs_of_pos hgp, ← sub_div]]
          exact (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).trans_le hk_lo
      let v := QMC.intVecSupport (k - k')
      have hv_ne : v.Nonempty := let ⟨j, hj⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne);
        ⟨j, QMC.mem_intVecSupport.mpr hj⟩
      have hv_sub : v ⊆ u := fun j hj ↦ by_contra fun hju ↦ QMC.mem_intVecSupport.mp hj
        (by simp [not_not.mp fun h0 ↦ hju (hks ▸ QMC.mem_intVecSupport.mpr h0),
          not_not.mp fun h0 ↦ hju (hk's ▸ QMC.mem_intVecSupport.mpr h0)])
      have hrw_lt : (rWeight α γ (k - k')) ^ (1 / α) < M ^ (1 / α) := by
        rw [rWeight_rpow_one_div hα hγp (k - k')]
        refine (Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ zero_lt_one.trans_le (ht_ge1 hj))
          (fun j hj ↦ hlt_u j (hv_sub hj)) hv_ne).trans_le ?_
        refine (Finset.prod_le_prod_of_subset_of_one_le₀ hv_sub
          (fun j _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (hγ j).1.le _))
          fun j hj _ ↦ ht_ge1 (hks ▸ hj)).trans ?_
        rw [← hks, ← rWeight_rpow_one_div hα hγp k]
        exact (Real.rpow_lt_rpow (rWeight_nonneg hγp k)
          ((mem_hypCross hα hγp).mp hk_mem.1) (by positivity)).le
      have hdual : k - k' ∈ dualLattice d N g := by
        rw [mem_dualLattice, show k - k' = (k - l) - (k' - l) by abel, QMC.intDot_sub_left]
        exact dvd_sub hk_mem.2 hk'_mem.2
      exact absurd (Real.rpow_le_rpow hM0 (hρ.trans (meritRho_le_rWeight hγp hdual
        (sub_ne_zero.mpr hne))) (by positivity)) (not_le.mpr hrw_lt)
    have hBcard : B.card ≤ 2 ^ u.card * (m + d) ^ (d - 1) := by
      have hprod_ite (s : Finset (Fin d)) {β : Type} (A B : Finset β) (hB : B.card = 1) :
          (∏ j : Fin d, (if j ∈ s then A else B).card) = A.card ^ s.card := by
        simp_rw [apply_ite Finset.card, hB, Finset.prod_ite, Finset.prod_const, one_pow,
          mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
        hprod_ite u Finset.univ ({false} : Finset Bool) (Finset.card_singleton false),
        hprod_ite u' (Finset.range m) ({0} : Finset ℕ) (Finset.card_singleton 0), Finset.card_univ,
        Fintype.card_bool, Finset.card_range,
        Finset.card_erase_of_mem (Finset.min'_mem u hu_ne : j₀ ∈ u)]
      have : 1 ≤ d :=
        hu_ne.card_pos.trans_le ((Finset.card_le_univ u).trans_eq (Fintype.card_fin d))
      have : u.card ≤ d := (Finset.card_le_univ u).trans_eq (Fintype.card_fin d)
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_add_right m d) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans hBcard)
  calc F.card ≤ 1 + F₀.card := hF_le
    _ ≤ 1 + ∑ u ∈ U, 2 ^ u.card * (m + d) ^ (d - 1) := by
      rw [hpart]; exact Nat.add_le_add_left (Finset.sum_le_sum fun u hu ↦ hbucket u hu) 1
    _ = 1 + (3 ^ d - 1) * (m + d) ^ (d - 1) := by rw [← Finset.sum_mul, sum_erase_empty_two_pow]

/-- Random generating-vector Lemma 4 (`lem_g_exist`, `(bound_g_exist)`, L831–835). -/
theorem measureReal_unifGenVec_fiberLength_le {d N m : ℕ} {α δ M : ℝ} {γ : Fin d → ℝ}
    (hd : 0 < d) (hα : 0 < α) (hγ : ∀ j : Fin d, 0 < γ j ∧ γ j ≤ 1)
    (hNp : Nat.Prime N) (hN2 : 2 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM0 : 0 ≤ M)
    (hMm : M ^ (1 / α) ≤ (2 : ℝ) ^ m)
    (hcard : ((hypCross d α γ M).card : ℝ) ≤ ((N : ℝ) - 1) * (1 - δ)) :
    δ ≤ (unifGenVecMeasure d N).real {g : Fin d → ℤ |
      M ≤ meritRho d α γ N g ∧
        maxFiberLength d α γ N g M ≤ 1 + (3 ^ d - 1) * (m + d) ^ (d - 1)} := by
  have hprob := isProbabilityMeasure_unifGenVecMeasure (d := d) (by omega : 2 ≤ N)
  exact (measureReal_unifGenVec_le_meritRho hd hα (fun j ↦ (hγ j).1) hNp hN2 hδ0 hδ1 hcard).trans
    (MeasureTheory.measureReal_mono (fun g hg ↦
      ⟨hg, maxFiberLength_le_of_le_meritRho hα hγ hM0 hMm hg⟩) (measure_ne_top _ _))

/-- Objective upper bound `(c / targetProd(λ))^(1/λ) ≤ B^α` when `c ≤ B` and `1 ≤ B` `(L932)`. -/
theorem optObjective_le_rpow_of_le {d : ℕ} {α B c lam : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (hc0 : 0 ≤ c) (hcB : c ≤ B) (hB1 : 1 ≤ B)
    (hlam : lam ∈ Set.Ioc (1 / α) 2) : optObjective d α γ c lam ≤ B ^ α := by
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam.1
  have hβ : 1 < α * lam := by linarith [(div_lt_iff₀ hα).mp hlam.1]
  have hT_ge1 : 1 ≤ targetProd d α γ lam := targetProd_def d α γ lam ▸
    Finset.one_le_prod₀ fun j _ ↦ by
      have := (QMC.realZeta_pos hβ).le; have := (hγ j).le
      exact le_add_of_nonneg_right (by positivity)
  rw [optObjective_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam.1)]
  exact (Real.rpow_le_rpow (div_nonneg hc0 (zero_le_one.trans hT_ge1))
    ((div_le_self hc0 hT_ge1).trans hcB) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hB1 ((div_le_iff₀ hlam0).mpr (by linarith [hβ])))

/-- Radius upper bound `chosenRadius d α γ c ≤ B^α` when `0 ≤ c ≤ B` and `1 ≤ B` `(L932)`. -/
theorem chosenRadius_le_rpow_of_le {d : ℕ} {α B c : ℝ} {γ : Fin d → ℝ}
    (hα : 0 < α) (hγ : ∀ j, 0 < γ j) (hc0 : 0 ≤ c) (hcB : c ≤ B) (hB1 : 1 ≤ B) :
    chosenRadius d α γ c ≤ B ^ α := by
  rw [chosenRadius_def]
  by_cases hIoc : (Set.Ioc (1 / α) 2).Nonempty
  · refine csSup_le (hIoc.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact optObjective_le_rpow_of_le hα hγ hc0 hcB hB1 hlam
  · rw [Set.not_nonempty_iff_eq_empty.mp hIoc, Set.image_empty, Real.sSup_empty]
    exact Real.rpow_nonneg (zero_le_one.trans hB1) α

/-- Logarithmic bound `M^(1/α) ≤ N` and `m < 1 + log₂ N` `(L932)`. -/
theorem m_lt_one_add_logb_two {N m : ℕ} {α M : ℝ} (hN : 1 ≤ N) (hα : 0 < α) (hM0 : 0 ≤ M)
    (hMN : M ≤ (N : ℝ) ^ α) (hm_lo : (2 : ℝ) ^ (m - 1 : ℤ) < M ^ (1 / α)) :
    M ^ (1 / α) ≤ (N : ℝ) ∧ (m : ℝ) < 1 + Real.logb 2 (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM1 : M ^ (1 / α) ≤ (N : ℝ) := by
    have hpow := Real.rpow_le_rpow hM0 hMN (by positivity : 0 ≤ 1 / α)
    rwa [← Real.rpow_mul hN0.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
  have h2m : (2 : ℝ) ^ ((m : ℝ) - 1) < (N : ℝ) := by
    simpa [← Real.rpow_intCast (2 : ℝ) (m - 1 : ℤ)] using hm_lo.trans_le hM1
  exact ⟨hM1, by linarith [(Real.lt_logb_iff_rpow_lt one_lt_two hN0).mpr h2m]⟩

/-- Step-minimizing CBC fiber-length bound at `M = chosenRadius d α γ (N / 2)` `(L920–929)`. -/
theorem maxFiberLength_le_of_step_min_chosenRadius {d N m : ℕ} {α : ℝ} {γExt : ℕ → ℝ}
    (hd : 0 < d) (hNp : Nat.Prime N) (hα : 1 / 2 < α) (hγ : ∀ i, 0 < γExt i ∧ γExt i ≤ 1)
    (g : (k : ℕ) → Fin k → ℤ)
    (hg1 : 1 ≤ d → g 1 0 ∈ Finset.Ico (1 : ℤ) (N : ℤ))
    (hg_step : ∀ k : ℕ, 1 ≤ k → k < d → ∀ z ∈ Finset.Ico (1 : ℤ) (N : ℤ),
      korobovP (k + 1) α (fun j ↦ γExt j.1) N (g (k + 1)) ≤
        korobovP (k + 1) α (fun j ↦ γExt j.1) N (Fin.snoc (g k) z))
    (hMm : (chosenRadius d α (fun j : Fin d ↦ γExt j.1) ((N : ℝ) / 2)) ^ (1 / α) ≤ (2 : ℝ) ^ m) :
    maxFiberLength d α (fun j : Fin d ↦ γExt j.1) N (g d)
        (chosenRadius d α (fun j : Fin d ↦ γExt j.1) ((N : ℝ) / 2)) ≤
      1 + (3 ^ d - 1) * (m + d) ^ (d - 1) := by
  have hM0 : 0 ≤ chosenRadius d α (fun j : Fin d ↦ γExt j.1) ((N : ℝ) / 2) :=
    chosenRadius_def _ _ _ _ ▸ Real.sSup_nonneg (by
      rintro _ ⟨lam, hlam, rfl⟩
      have hβ : 1 < α * lam := by linarith [(div_lt_iff₀ (by linarith : 0 < α)).mp hlam.1]
      have hT0 : 0 ≤ targetProd d α (fun j : Fin d ↦ γExt j.1) lam :=
        targetProd_def d α _ lam ▸ Finset.prod_nonneg fun j _ ↦ by
          have := (QMC.realZeta_pos hβ).le; have := (hγ j.1).1.le; positivity
      rw [optObjective_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam.1)]
      exact Real.rpow_nonneg (div_nonneg (by positivity) hT0) _)
  exact maxFiberLength_le_of_le_meritRho (by linarith) (fun j ↦ hγ j.1) hM0 hMm
    (chosenRadius_le_meritRho_of_step_min hd hNp hα (fun i ↦ (hγ i).1) g hg1 hg_step)

end Papers.arxiv_2511_09071
