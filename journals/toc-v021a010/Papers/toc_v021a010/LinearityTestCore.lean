module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.GrassmannSubspaceExample

import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearity Test Core: Claim C.2, Fourier Analysis, Gowers Test (Lemma B.3), and Lemma C.3

This module provides the analytic and counting core for Appendix B and Appendix C.3 of
Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`): Claim C.2, Fourier analysis on
`Fin b → F2Vec n`, Definition B.2 and Lemma B.3 (Gowers test fourth-moment identity), Lemma C.3
(character average over random bases of `𝔽₂^b`), and incidence counting for `(B, L)` pairs.

## Main definitions

* `Papers.«toc-v021a010».f2Sign`, `Papers.«toc-v021a010».tupleFourierCoeff`.
* `Papers.«toc-v021a010».gowersTestProb` (Definition B.2).
* `Papers.«toc-v021a010».subspaceIncidencePairs`, `Papers.«toc-v021a010».subspaceLinearityTestProb`.

## Main results

* `Papers.«toc-v021a010».abs_expect_sub_condExpect_le` (Claim C.2).
* `Papers.«toc-v021a010».gowersTestProb_eq_sum_fourier_pow_four` (Lemma B.3).
* `Papers.«toc-v021a010».abs_basis_char_expect_le` (Lemma C.3).
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

/-! ### Claim C.2: Bounded random variables under conditioning -/

/-- **Claim C.2**: if `|X ω| ≤ 1` for all `ω : Ω` and `B ⊆ Finset.univ` is nonempty, then the
difference between the unconditional uniform expectation of `X` and its conditional expectation on
`B` is at most `2 * Pr[Bᶜ]`. -/
theorem abs_expect_sub_condExpect_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (X : Ω → ℝ) (hX : ∀ ω, |X ω| ≤ 1) {B : Finset Ω} (hB : B.Nonempty) :
    |(∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ) - (∑ ω ∈ B, X ω) / (B.card : ℝ)| ≤
      2 * ((Bᶜ.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  have hΩpos : (0 : ℝ) < Fintype.card Ω := by
    have : 0 < Fintype.card Ω := lt_of_lt_of_le (Finset.card_pos.2 hB) (Finset.card_le_univ B)
    exact_mod_cast this
  have hsplit : ∑ ω : Ω, X ω = (∑ ω ∈ B, X ω) + (∑ ω ∈ Bᶜ, X ω) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hcard : (Fintype.card Ω : ℝ) = (B.card : ℝ) + (Bᶜ.card : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl B).symm
  have hdiff :
      (∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ) - (∑ ω ∈ B, X ω) / (B.card : ℝ) =
        ((Bᶜ.card : ℝ) / (Fintype.card Ω : ℝ)) *
          ((if Bᶜ.card = 0 then 0 else (∑ ω ∈ Bᶜ, X ω) / (Bᶜ.card : ℝ)) -
            (∑ ω ∈ B, X ω) / (B.card : ℝ)) := by
    by_cases hBc : Bᶜ.card = 0
    · have hBe : Bᶜ = ∅ := Finset.card_eq_zero.1 hBc
      rw [hsplit, hBe, Finset.sum_empty, add_zero, Finset.card_empty, Nat.cast_zero,
        zero_div, zero_mul]
      rw [hcard, hBe, Finset.card_empty, Nat.cast_zero, add_zero, sub_self]
    · have hBc_pos : (0 : ℝ) < Bᶜ.card := by exact_mod_cast Nat.pos_of_ne_zero hBc
      rw [ite_eq_right hBc, hsplit]
      field_simp [hΩpos.ne', hBpos.ne', hBc_pos.ne']
      rw [hcard]
      ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hB_abs : |(∑ ω ∈ B, X ω) / (B.card : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
    calc |∑ ω ∈ B, X ω| ≤ ∑ ω ∈ B, |X ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ω ∈ B, (1 : ℝ) := Finset.sum_le_sum fun ω _ => hX ω
      _ = (B.card : ℝ) := by simp
  have hBc_abs : |if Bᶜ.card = 0 then 0 else (∑ ω ∈ Bᶜ, X ω) / (Bᶜ.card : ℝ)| ≤ 1 := by
    by_cases hBc : Bᶜ.card = 0
    · simp [hBc]
    · rw [ite_eq_right hBc]
      have hBc_pos : (0 : ℝ) < Bᶜ.card := by exact_mod_cast Nat.pos_of_ne_zero hBc
      rw [abs_div, abs_of_pos hBc_pos, div_le_one hBc_pos]
      calc |∑ ω ∈ Bᶜ, X ω| ≤ ∑ ω ∈ Bᶜ, |X ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ω ∈ Bᶜ, (1 : ℝ) := Finset.sum_le_sum fun ω _ => hX ω
        _ = (Bᶜ.card : ℝ) := by simp
  have htri :
      |(if Bᶜ.card = 0 then 0 else (∑ ω ∈ Bᶜ, X ω) / (Bᶜ.card : ℝ)) -
        (∑ ω ∈ B, X ω) / (B.card : ℝ)| ≤ 2 := by
    calc _ ≤ |if Bᶜ.card = 0 then 0 else (∑ ω ∈ Bᶜ, X ω) / (Bᶜ.card : ℝ)| +
              |(∑ ω ∈ B, X ω) / (B.card : ℝ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hBc_abs hB_abs
      _ = 2 := by norm_num
  have hnn : 0 ≤ (Bᶜ.card : ℝ) / (Fintype.card Ω : ℝ) := by positivity
  nlinarith

/-! ### `𝔽₂` characters and Fourier analysis on `Fin b → F2Vec n` -/

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The additive sign character `(-1) ^ a : ℝ` on `ZMod 2`. -/
def f2Sign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

@[simp]
theorem f2Sign_zero : f2Sign 0 = 1 := by
  simp [f2Sign]

@[simp]
theorem f2Sign_one : f2Sign 1 = -1 := by
  simp [f2Sign]

theorem f2Sign_add (a b : ZMod 2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [h11]

theorem f2Sign_sq (a : ZMod 2) : f2Sign a ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

theorem f2Sign_mul_self (a : ZMod 2) : f2Sign a * f2Sign a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

theorem abs_f2Sign (a : ZMod 2) : |f2Sign a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Character orthogonality on `F2Vec n`:
`∑ x, f2Sign (f2InnerProd s x) = if s = 0 then 2^n else 0`. -/
theorem sum_f2Sign_innerProd {n : ℕ} (s : F2Vec n) :
    ∑ x : F2Vec n, f2Sign (f2InnerProd s x) = if s = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left rfl]
    have h1 : ∀ x : F2Vec n, f2Sign (f2InnerProd 0 x) = 1 := fun x => by
      simp [f2InnerProd_apply, f2Sign]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : Fintype.card (F2Vec n) = 2 ^ n := card_f2Vec n
    rw [this]; norm_cast
  · rw [ite_eq_right hs]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, s i ≠ 0 := by
      by_contra h; push Not at h; exact hs (funext h)
    have hi1 : s i = 1 := (zmod2_eq_zero_or_one (s i)).resolve_left hi
    let flip : F2Vec n ≃ F2Vec n := Equiv.addRight (Pi.single i (1 : ZMod 2))
    have hflip : ∑ x : F2Vec n, f2Sign (f2InnerProd s x) =
        ∑ x : F2Vec n, f2Sign (f2InnerProd s (flip x)) :=
      (Equiv.sum_comp flip (fun x => f2Sign (f2InnerProd s x))).symm
    have hneg : ∀ x : F2Vec n, f2Sign (f2InnerProd s (flip x)) = -f2Sign (f2InnerProd s x) := by
      intro x
      change f2Sign (f2InnerProd s (x + Pi.single i 1)) = _
      rw [map_add, f2Sign_add]
      have hsing : f2InnerProd s (Pi.single i 1) = 1 := by
        simp [f2InnerProd_apply, Pi.single_apply, hi1]
      rw [hsing, f2Sign_one]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith

/-- Character orthogonality on a finite-dimensional subspace `W ≤ F2Vec n` for
`φ : W →ₗ ZMod 2`. -/
theorem sum_f2Sign_linearMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (φ : V →ₗ[ZMod 2] ZMod 2) :
    ∑ x : V, f2Sign (φ x) = if φ = 0 then (Fintype.card V : ℝ) else 0 := by
  by_cases hφ : φ = 0
  · subst hφ
    rw [ite_eq_left rfl]
    simp [f2Sign]
  · rw [ite_eq_right hφ]
    obtain ⟨u, hu⟩ : ∃ u : V, φ u ≠ 0 := by
      by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    have hu1 : φ u = 1 := (zmod2_eq_zero_or_one (φ u)).resolve_left hu
    let flip : V ≃ V := Equiv.addRight u
    have hflip := (Equiv.sum_comp flip (fun x => f2Sign (φ x))).symm
    have hneg : ∀ x : V, f2Sign (φ (flip x)) = -f2Sign (φ x) := fun x => by
      change f2Sign (φ (x + u)) = _
      rw [map_add, f2Sign_add, hu1, f2Sign_one]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith

/-- Character orthogonality on `Fin b → F2Vec n`. -/
theorem sum_f2Sign_tuple {n b : ℕ} (s : Fin b → F2Vec n) :
    ∑ v : Fin b → F2Vec n, (∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) =
      if s = 0 then (2 : ℝ) ^ (n * b) else 0 := by
  have hprod :
      ∑ v : Fin b → F2Vec n, (∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) =
        ∏ i : Fin b, ∑ x : F2Vec n, f2Sign (f2InnerProd (s i) x) :=
    (Fintype.prod_sum (fun i x => f2Sign (f2InnerProd (s i) x))).symm
  rw [hprod]
  simp_rw [sum_f2Sign_innerProd]
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left rfl]
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]
  · rw [ite_eq_right hs]
    obtain ⟨i, hi⟩ : ∃ i : Fin b, s i ≠ 0 := by
      by_contra h; push Not at h; exact hs (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Fourier coefficient of a real-valued function `f : (Fin b → V) → ℝ` at a tuple of linear
functionals `s : Fin b → (V →ₗ[ZMod 2] ZMod 2)` on a finite `𝔽₂`-vector space `V`. -/
@[expose] noncomputable def vecTupleFourierCoeff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {b : ℕ} (f : (Fin b → V) → ℝ) (s : Fin b → (V →ₗ[ZMod 2] ZMod 2)) : ℝ :=
  (∑ v : Fin b → V, f v * ∏ i : Fin b, f2Sign (s i (v i))) /
    (Fintype.card (Fin b → V) : ℝ)

/-- Sum formula for `vecTupleFourierCoeff`. -/
theorem vecTupleFourierCoeff_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {b : ℕ} (f : (Fin b → V) → ℝ) (s : Fin b → (V →ₗ[ZMod 2] ZMod 2)) :
    vecTupleFourierCoeff f s =
      (∑ v : Fin b → V, f v * ∏ i : Fin b, f2Sign (s i (v i))) /
        (Fintype.card (Fin b → V) : ℝ) := rfl

/-- Fourier coefficient of `f : (Fin b → F2Vec n) → ℝ` at `s : Fin b → F2Vec n`. -/
@[expose] noncomputable def tupleFourierCoeff {n b : ℕ} (f : (Fin b → F2Vec n) → ℝ)
    (s : Fin b → F2Vec n) : ℝ :=
  (∑ v : Fin b → F2Vec n, f v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) /
    ((2 : ℝ) ^ (n * b))

/-- Sum formula for `tupleFourierCoeff`. -/
theorem tupleFourierCoeff_eq {n b : ℕ} (f : (Fin b → F2Vec n) → ℝ)
    (s : Fin b → F2Vec n) :
    tupleFourierCoeff f s =
      (∑ v : Fin b → F2Vec n, f v * ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) /
        ((2 : ℝ) ^ (n * b)) := rfl

/-- Character orthogonality for `(V →ₗ[ZMod 2] ZMod 2)` on `Fin b → V`. -/
private theorem sum_f2Sign_linearTuple {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {b : ℕ} (s : Fin b → (V →ₗ[ZMod 2] ZMod 2)) :
    ∑ v : Fin b → V, (∏ i : Fin b, f2Sign (s i (v i))) =
      if s = 0 then (Fintype.card (Fin b → V) : ℝ) else 0 := by
  rw [← Fintype.prod_sum (fun i x => f2Sign (s i x))]
  simp_rw [sum_f2Sign_linearMap]
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left rfl]
    simp [Fintype.card_fin]
  · rw [ite_eq_right hs]
    obtain ⟨i, hi⟩ : ∃ i : Fin b, s i ≠ 0 := by
      by_contra h; push Not at h; exact hs (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Dual character orthogonality on `Fin b → V`:
`∑ s, ∏ i, f2Sign (s i (u i)) = if u = 0 then |V|^b else 0`. -/
private theorem dual_orthog_vecTuple {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] [Fintype (V →ₗ[ZMod 2] ZMod 2)] {b : ℕ} (u : Fin b → V) :
    ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2), (∏ i : Fin b, f2Sign (s i (u i))) =
      if u = 0 then (Fintype.card (Fin b → V) : ℝ) else 0 := by
  classical
  have hcardV : Fintype.card (V →ₗ[ZMod 2] ZMod 2) = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V →ₗ[ZMod 2] ZMod 2),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := V), Subspace.dual_finrank_eq]
  rw [← Fintype.prod_sum (fun i (φ : V →ₗ[ZMod 2] ZMod 2) => f2Sign (φ (u i)))]
  have hpt (x : V) :
      ∑ φ : V →ₗ[ZMod 2] ZMod 2, f2Sign (φ x) = if x = 0 then (Fintype.card V : ℝ) else 0 := by
    let ev : (V →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun φ => φ x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 := sum_f2Sign_linearMap ev
    rw [hcardV] at h1
    have hev_iff : ev = 0 ↔ x = 0 := by
      constructor
      · intro hev0
        by_contra hx0
        let f0 : ZMod 2 →ₗ[ZMod 2] V := LinearMap.toSpanSingleton (ZMod 2) V x
        have hf0_inj : Function.Injective f0 := fun a b hab => by
          have hsub : (a - b) • x = 0 := by
            simpa [f0, sub_smul] using sub_eq_zero.2 hab
          exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hx0)
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f0)
        let e0 := LinearEquiv.ofInjective f0 hf0_inj
        let φ : V →ₗ[ZMod 2] ZMod 2 := e0.symm.toLinearMap.comp (Submodule.projectionOnto _ _ hC)
        have hmem : f0 1 ∈ LinearMap.range f0 := LinearMap.mem_range_self f0 1
        have hφx : φ x = 1 := by
          have hx1 : x = f0 1 := by simp [f0]
          rw [hx1]
          change e0.symm (Submodule.projectionOnto _ _ hC (f0 1)) = 1
          have hp : Submodule.projectionOnto _ _ hC (f0 1) = e0 1 :=
            (Submodule.projectionOnto_apply_of_mem_left hC hmem).trans
              (Subtype.ext (LinearEquiv.ofInjective_apply (f := f0) (h := hf0_inj) 1).symm)
          rw [hp, e0.symm_apply_apply]
        have h0 : φ x = 0 := congrArg (fun f => f φ) hev0
        rw [hφx] at h0; exact one_ne_zero h0
      · rintro rfl; ext φ; simp [ev]
    change ∑ φ, f2Sign (ev φ) = _
    by_cases hx : x = 0
    · have hev : ev = 0 := hev_iff.2 hx
      simpa [hx, hev] using h1
    · have hev : ev ≠ 0 := mt hev_iff.1 hx
      simpa [hx, hev] using h1
  simp_rw [hpt]
  by_cases hu : u = 0
  · subst hu; rw [ite_eq_left rfl]; simp [Fintype.card_fin]
  · rw [ite_eq_right hu]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Parseval identity for `vecTupleFourierCoeff` on any finite `𝔽₂`-vector space `V`. -/
theorem parseval_vecTuple {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [Fintype (V →ₗ[ZMod 2] ZMod 2)] {b : ℕ} (f : (Fin b → V) → ℝ) :
    ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2), vecTupleFourierCoeff f s ^ 2 =
      (∑ v : Fin b → V, f v ^ 2) / (Fintype.card (Fin b → V) : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin b → V) :=
    Nat.cast_pos.2 (Fintype.card_pos (α := Fin b → V))
  unfold vecTupleFourierCoeff
  simp_rw [div_pow, ← Finset.sum_div, sq]
  have hnum :
      ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2),
        (∑ v : Fin b → V, f v * ∏ i : Fin b, f2Sign (s i (v i))) *
        (∑ w : Fin b → V, f w * ∏ i : Fin b, f2Sign (s i (w i))) =
      (Fintype.card (Fin b → V) : ℝ) * ∑ v : Fin b → V, f v * f v := by
    calc _ = ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2), ∑ v : Fin b → V, ∑ w : Fin b → V,
                f v * f w * ∏ i : Fin b, f2Sign (s i ((v + w) i)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hch : (∏ i : Fin b, f2Sign (s i (v i))) * (∏ i : Fin b, f2Sign (s i (w i))) =
                  ∏ i : Fin b, f2Sign (s i ((v + w) i)) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ => by
                  rw [Pi.add_apply, map_add, f2Sign_add]
              rw [← hch]; ring
      _ = ∑ v : Fin b → V, ∑ w : Fin b → V,
            f v * f w * ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2),
              ∏ i : Fin b, f2Sign (s i ((v + w) i)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
      _ = ∑ v : Fin b → V, ∑ w : Fin b → V,
            f v * f w * (if v + w = 0 then (Fintype.card (Fin b → V) : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
                rw [dual_orthog_vecTuple (v + w)]
      _ = (Fintype.card (Fin b → V) : ℝ) * ∑ v : Fin b → V, f v * f v := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hv_eq (w : Fin b → V) : v + w = 0 ↔ w = v := by
                constructor
                · intro h
                  funext i
                  have h1 : v i + w i = 0 := congrFun h i
                  have h2 : v i + v i = 0 := by
                    rw [← two_smul (ZMod 2) (v i), show (2 : ZMod 2) = 0 by decide, zero_smul]
                  calc w i = (v i + v i) + w i := by rw [h2, zero_add]
                    _ = v i + (v i + w i) := add_assoc _ _ _
                    _ = v i := by rw [h1, add_zero]
                · rintro rfl; funext i; change w i + w i = 0
                  rw [← two_smul (ZMod 2) (w i), show (2 : ZMod 2) = 0 by decide, zero_smul]
              simp_rw [hv_eq]
              rw [Finset.sum_eq_single v (fun w _ hne => by simp [hne])
                (fun h => absurd (Finset.mem_univ v) h)]
              simp [mul_comm]
  rw [hnum]
  field_simp [hcard_pos.ne']

/-- Expansion of a fourth power of a finite sum `∑ v, g v`. -/
private theorem sum_pow_four_eq {α : Type*} [Fintype α] (g : α → ℝ) :
    (∑ v : α, g v) ^ 4 =
      ∑ x : α, ∑ y : α, ∑ z : α, ∑ w : α, g x * g y * g z * g w := by
  have h1 : (∑ v : α, g v) ^ 4 =
      ((∑ x : α, g x) * (∑ y : α, g y)) * ((∑ z : α, g z) * (∑ w : α, g w)) := by ring
  rw [h1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

/-- Fourth-moment numerator identity on `Fin b → V`. -/
private theorem fourth_moment_expand_vecTuple {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Fintype (V →ₗ[ZMod 2] ZMod 2)] {b : ℕ} (f : (Fin b → V) → ℝ) :
    ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2),
      (∑ v : Fin b → V, f v * ∏ i : Fin b, f2Sign (s i (v i))) ^ 4 =
    (Fintype.card (Fin b → V) : ℝ) *
      ∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V, f x * f y * f z * f (x + y + z) := by
  classical
  have hpow4 (s : Fin b → (V →ₗ[ZMod 2] ZMod 2)) :
      (∑ v : Fin b → V, f v * ∏ i : Fin b, f2Sign (s i (v i))) ^ 4 =
      ∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V, ∑ w : Fin b → V,
        f x * f y * f z * f w * ∏ i : Fin b, f2Sign (s i ((x + y + z + w) i)) := by
    rw [sum_pow_four_eq]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    have hch :
        (∏ i, f2Sign (s i (x i))) * (∏ i, f2Sign (s i (y i))) *
        (∏ i, f2Sign (s i (z i))) * (∏ i, f2Sign (s i (w i))) =
        ∏ i, f2Sign (s i ((x + y + z + w) i)) := by
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by
        simp only [Pi.add_apply, map_add, f2Sign_add]
    rw [← hch]; ring
  simp_rw [hpow4]
  calc ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2),
          ∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V, ∑ w : Fin b → V,
          f x * f y * f z * f w * ∏ i, f2Sign (s i ((x + y + z + w) i))
      = ∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V, ∑ w : Fin b → V,
          f x * f y * f z * f w *
            ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2), ∏ i, f2Sign (s i ((x + y + z + w) i)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
    _ = ∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V, ∑ w : Fin b → V,
          f x * f y * f z * f w *
            (if x + y + z + w = 0 then (Fintype.card (Fin b → V) : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by
                rw [dual_orthog_vecTuple]
    _ = (Fintype.card (Fin b → V) : ℝ) *
          ∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V,
          f x * f y * f z * f (x + y + z) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hiff (w : Fin b → V) : x + y + z + w = 0 ↔ w = x + y + z := by
              constructor
              · intro h; funext i
                have h1 : (x + y + z) i + w i = 0 := congrFun h i
                have h2 : (x + y + z) i + (x + y + z) i = 0 := by
                  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
                calc w i = ((x + y + z) i + (x + y + z) i) + w i := by rw [h2, zero_add]
                  _ = (x + y + z) i + ((x + y + z) i + w i) := add_assoc _ _ _
                  _ = (x + y + z) i := by rw [h1, add_zero]
              · rintro rfl; funext i; change (x + y + z) i + (x + y + z) i = 0
                rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
            simp_rw [hiff]
            rw [Finset.sum_eq_single (x + y + z) (fun w _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [mul_comm]

/-- Fourth-moment Fourier identity for ANY real-valued function `f : (Fin b → V) → ℝ`:
`𝔼_{x, y, z}[f x * f y * f z * f (x + y + z)] = ∑ s, vecTupleFourierCoeff f s ^ 4`. -/
theorem fourth_moment_vecTuple {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [Fintype (V →ₗ[ZMod 2] ZMod 2)] {b : ℕ} (f : (Fin b → V) → ℝ) :
    (∑ x : Fin b → V, ∑ y : Fin b → V, ∑ z : Fin b → V,
      f x * f y * f z * f (x + y + z)) / ((Fintype.card (Fin b → V) : ℝ) ^ 3) =
      ∑ s : Fin b → (V →ₗ[ZMod 2] ZMod 2), vecTupleFourierCoeff f s ^ 4 := by
  have hN : (0 : ℝ) < (Fintype.card (Fin b → V) : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos (α := Fin b → V))
  unfold vecTupleFourierCoeff
  simp_rw [div_pow, ← Finset.sum_div]
  rw [fourth_moment_expand_vecTuple f]
  field_simp [hN.ne']

/-! ### Definition B.2 & Lemma B.3: The Gowers Test -/

/-- **Definition B.2**: acceptance probability of the Gowers linearity test for a Boolean-valued
function `h : (Fin b → F2Vec n) → (Fin b → ZMod 2)`:
`Pr_{x, y, z}[∀ i, h x i + h y i + h z i + h (x + y + z) i = 0]`. -/
noncomputable def gowersTestProb {n b : ℕ} (h : (Fin b → F2Vec n) → (Fin b → ZMod 2)) : ℝ :=
  ((Finset.univ.filter fun p : (Fin b → F2Vec n) × (Fin b → F2Vec n) × (Fin b → F2Vec n) =>
      ∀ i : Fin b, h p.1 i + h p.2.1 i + h p.2.2 i + h (p.1 + p.2.1 + p.2.2) i = 0).card : ℝ) /
    ((2 : ℝ) ^ (3 * (n * b)))

/-- **Lemma B.3**: the Gowers test acceptance probability of
`h : (Fin b → F2Vec n) → (Fin b → ZMod 2)`
equals `1 / 2^b + (1 / 2^b) * ∑_{T ≠ ∅} ∑_S ĥ_T(S) ^ 4`, where
`h_T(v) = ∏_{i ∈ T} (-1) ^ (h v i)`. -/
theorem gowersTestProb_eq_sum_fourier_pow_four {n b : ℕ}
    (h : (Fin b → F2Vec n) → (Fin b → ZMod 2)) :
    gowersTestProb h =
      (1 : ℝ) / (2 : ℝ) ^ b +
        ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
            ∑ s : Fin b → F2Vec n,
              tupleFourierCoeff (fun v => ∏ i ∈ T, f2Sign (h v i)) s ^ 4 := by
  classical
  set N : ℝ := (2 : ℝ) ^ (n * b)
  have hN_card : (Fintype.card (Fin b → F2Vec n) : ℝ) = N := by
    simp [N, pow_mul]
  have hN_pos : 0 < N := by positivity
  -- Identify `tupleFourierCoeff` with `vecTupleFourierCoeff` via the bijection `s ↦ (i ↦
  -- f2InnerProd (s i))`.
  let dualEquiv : (Fin b → F2Vec n) ≃ (Fin b → (F2Vec n →ₗ[ZMod 2] ZMod 2)) :=
    Equiv.piCongrRight fun _ =>
      Equiv.ofBijective f2InnerProd
        ⟨fun u v huv => by
          funext i
          have := congrArg (fun φ => φ (Pi.single i 1)) huv
          simpa [f2InnerProd_apply, Pi.single_apply] using this,
         fun g => let ⟨w, hw, _⟩ := exists_unique_f2InnerProd g; ⟨w, hw.symm⟩⟩
  have : Finite (F2Vec n →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Fintype (F2Vec n →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hfour_eq (T : Finset (Fin b)) :
      ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fun v => ∏ i ∈ T, f2Sign (h v i)) s ^ 4 =
        (∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
          (∏ i ∈ T, f2Sign (h x i)) * (∏ i ∈ T, f2Sign (h y i)) *
          (∏ i ∈ T, f2Sign (h z i)) * (∏ i ∈ T, f2Sign (h (x + y + z) i))) / N ^ 3 := by
    have h1 := fourth_moment_vecTuple (V := F2Vec n) (b := b) (fun v => ∏ i ∈ T, f2Sign (h v i))
    rw [hN_card] at h1
    rw [h1]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (Equiv.sum_comp dualEquiv (fun s => vecTupleFourierCoeff (fun v => ∏ i ∈ T,
        f2Sign (h v i)) s ^ 4))
    congr 1
    unfold tupleFourierCoeff vecTupleFourierCoeff
    rw [hN_card]
    rfl
  -- Pointwise indicator expansion:
  -- `1[∀ i, h x i + h y i + h z i + h(x+y+z) i = 0] = (1/2^b) ∑_{T ⊆ Fin b} ∏_{i ∈ T} sgn(...)`.
  have hind (x y z : Fin b → F2Vec n) :
      (if ∀ i : Fin b, h x i + h y i + h z i + h (x + y + z) i = 0 then (1 : ℝ) else 0) =
        ((1 : ℝ) / (2 : ℝ) ^ b) *
          ∑ T : Finset (Fin b),
            (∏ i ∈ T, f2Sign (h x i)) * (∏ i ∈ T, f2Sign (h y i)) *
            (∏ i ∈ T, f2Sign (h z i)) * (∏ i ∈ T, f2Sign (h (x + y + z) i)) := by
    have hprod :
        ∏ i : Fin b, ((1 + f2Sign (h x i + h y i + h z i + h (x + y + z) i)) / 2) =
          if ∀ i : Fin b, h x i + h y i + h z i + h (x + y + z) i = 0 then (1 : ℝ) else 0 := by
      by_cases hall : ∀ i : Fin b, h x i + h y i + h z i + h (x + y + z) i = 0
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun i _ => by rw [hall i, f2Sign_zero]; norm_num
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have h1 : h x i + h y i + h z i + h (x + y + z) i = 1 :=
          (zmod2_eq_zero_or_one _).resolve_left hi
        rw [h1, f2Sign_one]; norm_num
    rw [← hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_eq_mul_inv, mul_comm, one_div]
    congr 1
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by
      simp only [f2Sign_add]
  -- Sum `hind` over all `(x, y, z)`.
  have hcard_eq :
      ((Finset.univ.filter fun p : (Fin b → F2Vec n) × (Fin b → F2Vec n) × (Fin b → F2Vec n) =>
        ∀ i : Fin b, h p.1 i + h p.2.1 i + h p.2.2 i + h (p.1 + p.2.1 + p.2.2) i = 0).card : ℝ) =
      ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
        if ∀ i : Fin b, h x i + h y i + h z i + h (x + y + z) i = 0 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
  unfold gowersTestProb
  rw [hcard_eq]
  have hpow3 : (2 : ℝ) ^ (3 * (n * b)) = N ^ 3 := by
    simp only [N, ← pow_mul, mul_comm]
  rw [hpow3]
  simp_rw [hind, ← Finset.mul_sum]
  -- Swap `∑ T` outside `∑ x, ∑ y, ∑ z`
  have hswap :
      (∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
        ∑ T : Finset (Fin b),
          (∏ i ∈ T, f2Sign (h x i)) * (∏ i ∈ T, f2Sign (h y i)) *
          (∏ i ∈ T, f2Sign (h z i)) * (∏ i ∈ T, f2Sign (h (x + y + z) i))) / N ^ 3 =
      1 + ∑ T ∈ (Finset.univ : Finset (Finset (Fin b))).erase ∅,
        ∑ s : Fin b → F2Vec n, tupleFourierCoeff (fun v => ∏ i ∈ T, f2Sign (h v i)) s ^ 4 := by
    have hcomm :
        ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
          ∑ T : Finset (Fin b),
            (∏ i ∈ T, f2Sign (h x i)) * (∏ i ∈ T, f2Sign (h y i)) *
            (∏ i ∈ T, f2Sign (h z i)) * (∏ i ∈ T, f2Sign (h (x + y + z) i)) =
        ∑ T : Finset (Fin b),
          ∑ x : Fin b → F2Vec n, ∑ y : Fin b → F2Vec n, ∑ z : Fin b → F2Vec n,
            (∏ i ∈ T, f2Sign (h x i)) * (∏ i ∈ T, f2Sign (h y i)) *
            (∏ i ∈ T, f2Sign (h z i)) * (∏ i ∈ T, f2Sign (h (x + y + z) i)) := by
      conv_lhs =>
        arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hcomm, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin b)))]
    congr 1
    · simp only [Finset.prod_empty, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hN_card]
      field_simp [hN_pos.ne']
    · refine Finset.sum_congr rfl fun T _ => (hfour_eq T).symm
  rw [mul_div_assoc, hswap, mul_add, mul_one]

/-! ### Lemma C.3: Character averages over random bases of `𝔽₂^b` -/

/-- **Lemma C.3**: for `s₁, ..., s_b ∈ 𝔽₂^b` not all zero and a uniformly random basis
`(v₁, ..., v_b)` of `𝔽₂^b`, `|𝔼[∏ i, (-1) ^ ⟨s_i, v_i⟩]| ≤ 2 ^ (-b + 2)`. -/
theorem abs_basis_char_expect_le {b : ℕ} (hb : 1 ≤ b) (s : Fin b → F2Vec b) (hs : ∃ i, s i ≠ 0)
    [DecidablePred fun v : Fin b → F2Vec b => LinearIndependent (ZMod 2) v] :
    let 𝒜 := Finset.univ.filter fun v : Fin b → F2Vec b => LinearIndependent (ZMod 2) v
    |(∑ v ∈ 𝒜, ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) / (𝒜.card : ℝ)| ≤
      (2 : ℝ) ^ (-(b : ℤ) + 2) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs
  set 𝒜 := Finset.univ.filter fun v : Fin b → F2Vec b => LinearIndependent (ZMod 2) v
  have h𝒜_card : 𝒜.card = ∏ i ∈ Finset.range b, (2 ^ b - 2 ^ i) := by
    have hc := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec b) b
    rw [ZMod.card, Module.finrank_fin_fun] at hc
    exact hc
  have h𝒜_pos : 0 < 𝒜.card := by
    rw [h𝒜_card]
    exact Finset.prod_pos fun i hi =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hi))
  -- Define `𝒜' = {v ∈ 𝒜 | ∀ j ≠ i₀, ⟨s i₀, v j⟩ = 0}`.
  set 𝒜' := 𝒜.filter fun v => ∀ j : Fin b, j ≠ i₀ → f2InnerProd (s i₀) (v j) = 0
  -- Show the sum over `𝒜 \ 𝒜'` is ZERO via a sign-reversing involution `v i₀ ↦ v i₀ + v j₁`!
  have hsum_sdiff :
      ∑ v ∈ 𝒜 \ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i)) = 0 := by
    -- For each `v ∈ 𝒜 \ 𝒜'`, let `pick v` be the first `j ≠ i₀` with `⟨s i₀, v j⟩ = 1`.
    have hex (v : Fin b → F2Vec b) (hv : v ∈ 𝒜 \ 𝒜') :
        ∃ j : Fin b, j ≠ i₀ ∧ f2InnerProd (s i₀) (v j) ≠ 0 := by
      have hnot : ¬∀ j : Fin b, j ≠ i₀ → f2InnerProd (s i₀) (v j) = 0 := by
        intro hall
        exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, hall⟩)
      push Not at hnot
      exact hnot
    -- Canonical choice depending ONLY on `(v j)_{j ≠ i₀}`!
    let jOf (v : Fin b → F2Vec b) : Fin b :=
      if h : (Finset.univ.filter fun j : Fin b => j ≠ i₀ ∧ f2InnerProd (s i₀) (v j) ≠ 0).Nonempty
      then (Finset.univ.filter fun j : Fin b => j ≠ i₀ ∧ f2InnerProd (s i₀) (v j) ≠ 0).min' h
      else i₀
    let τ (v : Fin b → F2Vec b) : Fin b → F2Vec b :=
      Function.update v i₀ (v i₀ + v (jOf v))
    have hjOf_spec (v : Fin b → F2Vec b) (hv : v ∈ 𝒜 \ 𝒜') :
        jOf v ≠ i₀ ∧ f2InnerProd (s i₀) (v (jOf v)) = 1 := by
      obtain ⟨j, hjne, hj1⟩ := hex v hv
      have hne : (Finset.univ.filter fun k : Fin b => k ≠ i₀ ∧
        f2InnerProd (s i₀) (v k) ≠ 0).Nonempty :=
        ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hjne, hj1⟩⟩
      have hmem := Finset.min'_mem _ hne
      simp only [jOf, dite_eq_left hne]
      have h' := (Finset.mem_filter.1 hmem).2
      exact ⟨h'.1, (zmod2_eq_zero_or_one _).resolve_left h'.2⟩
    have hjOf_inv (v : Fin b → F2Vec b) : jOf (τ v) = jOf v := by
      have hfilt :
          (Finset.univ.filter fun k : Fin b => k ≠ i₀ ∧ f2InnerProd (s i₀) (τ v k) ≠ 0) =
          (Finset.univ.filter fun k : Fin b => k ≠ i₀ ∧ f2InnerProd (s i₀) (v k) ≠ 0) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ]
        by_cases hk : k = i₀
        · simp [hk]
        · simp [hk]
      simp only [jOf, hfilt]
    have hτ_invol (v : Fin b → F2Vec b) (hv : v ∈ 𝒜 \ 𝒜') : τ (τ v) = v := by
      have hjne : jOf v ≠ i₀ := (hjOf_spec v hv).1
      funext k
      by_cases hk : k = i₀
      · subst hk
        simp only [τ, hjOf_inv, Function.update_self, Function.update_of_ne hjne]
        rw [add_assoc, show v (jOf v) + v (jOf v) = 0 from funext fun r =>
          CharTwo.add_self_eq_zero _, add_zero]
      · simp [τ, Function.update_of_ne hk]
    have hτ_mem (v : Fin b → F2Vec b) (hv : v ∈ 𝒜 \ 𝒜') : τ v ∈ 𝒜 \ 𝒜' := by
      have hv𝒜 : v ∈ 𝒜 := (Finset.mem_sdiff.1 hv).1
      have hli : LinearIndependent (ZMod 2) v := (Finset.mem_filter.1 hv𝒜).2
      obtain ⟨hjne, hj1⟩ := hjOf_spec v hv
      have hli' : LinearIndependent (ZMod 2) (τ v) := by
        rw [linearIndependent_iff']
        intro t g hg k hk
        -- `∑ j ∈ t, g j • τ v j = ∑ j ∈ t, g' j • v j` where `g' (jOf v) = g (jOf v) + g i₀` (if
        -- `i₀ ∈ t`).
        let g' : Fin b → ZMod 2 := fun j =>
          (if j ∈ t then g j else 0) + if j = jOf v ∧ i₀ ∈ t then g i₀ else 0
        have hsum_eq : ∑ j : Fin b, g' j • v j = 0 := by
          have h1 : ∑ j ∈ t, g j • τ v j = ∑ j : Fin b, g' j • v j := by
            by_cases hi₀t : i₀ ∈ t
            · rw [← Finset.add_sum_erase _ _ hi₀t]
              simp only [τ, Function.update_self, smul_add]
              have herase :
                  ∑ j ∈ t.erase i₀, g j • Function.update v i₀ (v i₀ + v (jOf v)) j =
                    ∑ j ∈ t.erase i₀, g j • v j :=
                Finset.sum_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
              rw [herase, add_right_comm, Finset.add_sum_erase t (fun j => g j • v j) hi₀t]
              have hrhs : ∑ j : Fin b, g' j • v j =
                  (∑ j : Fin b, (if j ∈ t then g j else 0) • v j) +
                  (∑ j : Fin b, (if j = jOf v ∧ i₀ ∈ t then g i₀ else 0) • v j) := by
                simp_rw [g', add_smul, Finset.sum_add_distrib]
              rw [hrhs]
              congr 1
              · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
              · rw [Finset.sum_eq_single (jOf v)
                  (fun j _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
                simp [hi₀t]
            · have hsame : ∑ j ∈ t, g j • τ v j = ∑ j ∈ t, g j • v j :=
                Finset.sum_congr rfl fun j hj => by
                  have hne : j ≠ i₀ := fun heq => hi₀t (heq ▸ hj)
                  simp [τ, Function.update_of_ne hne]
              rw [hsame]
              have hrhs : ∑ j : Fin b, g' j • v j = ∑ j ∈ t, g j • v j := by
                simp only [g', hi₀t, and_false, ↓reduceIte, add_zero, ite_smul, zero_smul,
                  Finset.sum_ite_mem, Finset.univ_inter]
              exact hrhs.symm
          rw [← h1]; exact hg
        have hall0 := (linearIndependent_iff'.1 hli) Finset.univ g' hsum_eq
        have hgi₀ : ∀ hmem : i₀ ∈ t, g i₀ = 0 := fun hmem => by
          have := hall0 i₀ (Finset.mem_univ i₀)
          simp only [g', hmem, ↓reduceIte, hjne.symm, false_and, add_zero] at this
          exact this
        have hgk := hall0 k (Finset.mem_univ k)
        by_cases hki₀ : k = i₀
        · subst hki₀; exact hgi₀ hk
        · by_cases hkj : k = jOf v
          · subst hkj
            by_cases hi₀t : i₀ ∈ t
            · simp only [g', hk, hi₀t, and_self, ↓reduceIte, hgi₀ hi₀t, add_zero] at hgk
              exact hgk
            · simp only [g', hk, hi₀t, and_false, ↓reduceIte, add_zero] at hgk
              exact hgk
          · simp only [g', hk, hkj, false_and, ↓reduceIte, add_zero] at hgk
            exact hgk
      refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hli'⟩, ?_⟩
      intro hmem'
      have h0 := (Finset.mem_filter.1 hmem').2 (jOf v) hjne
      simp only [τ, Function.update_of_ne hjne] at h0
      rw [hj1] at h0
      exact one_ne_zero h0
    have hτ_neg (v : Fin b → F2Vec b) (hv : v ∈ 𝒜 \ 𝒜') :
        (∏ i : Fin b, f2Sign (f2InnerProd (s i) (τ v i))) =
          -(∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) := by
      obtain ⟨hjne, hj1⟩ := hjOf_spec v hv
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have herase :
          ∏ i ∈ Finset.univ.erase i₀, f2Sign (f2InnerProd (s i) (τ v i)) =
            ∏ i ∈ Finset.univ.erase i₀, f2Sign (f2InnerProd (s i) (v i)) :=
        Finset.prod_congr rfl fun i hi => by
          simp [τ, Function.update_of_ne (Finset.mem_erase.1 hi).1]
      rw [herase]
      simp only [τ, Function.update_self, map_add, f2Sign_add, hj1, f2Sign_one]
      ring
    have hsum_inv :
        ∑ v ∈ 𝒜 \ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i)) =
          ∑ v ∈ 𝒜 \ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (τ v i)) := by
      refine (Finset.sum_bij (fun v _ => τ v) (fun v hv => hτ_mem v hv)
        (fun v₁ hv₁ v₂ hv₂ h => by
          have := congrArg τ h
          rwa [hτ_invol v₁ hv₁, hτ_invol v₂ hv₂] at this)
        (fun v hv => ⟨τ v, hτ_mem v hv, hτ_invol v hv⟩) (fun _ _ => rfl)).symm
    have hsum_neg :
        ∑ v ∈ 𝒜 \ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (τ v i)) =
          -(∑ v ∈ 𝒜 \ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hτ_neg
    linarith
  -- Bound `|𝒜'| / |𝒜| = 1 / (2^b - 1) ≤ 2 ^ (-b + 1)`!
  have h𝒜'_card : (𝒜'.card : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ) + 1) * (𝒜.card : ℝ) := by
    -- In `𝒜'`, the `b - 1` vectors `(v j)_{j ≠ i₀}` form a basis of the `(b - 1)`-dim hyperplane `H
    -- = ker ⟨s i₀, ·⟩`,
    -- and `v i₀` is any of the `2^b - 2^(b-1) = 2^(b-1)` vectors outside `H`!
    set H := LinearMap.ker (f2InnerProd (s i₀))
    have hHrk : Module.finrank (ZMod 2) H = b - 1 := by
      have hne : f2InnerProd (s i₀) ≠ 0 := by
        intro h0; apply hi₀; funext r
        have := congrArg (fun φ => φ (Pi.single r 1)) h0
        simpa [f2InnerProd_apply, Pi.single_apply] using this
      have hrg : LinearMap.range (f2InnerProd (s i₀)) = ⊤ := by
        obtain ⟨x, hx⟩ : ∃ x, f2InnerProd (s i₀) x ≠ 0 := by
          by_contra h; push Not at h; exact hne (LinearMap.ext h)
        have hx1 : f2InnerProd (s i₀) x = 1 := (zmod2_eq_zero_or_one _).resolve_left hx
        rw [eq_top_iff]; intro c _
        exact ⟨c • x, by rw [map_smul, hx1, smul_eq_mul, mul_one]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker (f2InnerProd (s i₀))
      rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
      change 1 + Module.finrank (ZMod 2) H = b at hrn
      omega
    -- Count `(u : {j // j ≠ i₀} → H)` linearly independent times `2^(b - 1)` choices for `v i₀ ∉
    -- H`!
    let eIdx : Fin (b - 1) ≃ {j : Fin b // j ≠ i₀} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin])
    have hcard_eq : 𝒜'.card =
        (∏ i ∈ Finset.range (b - 1), (2 ^ (b - 1) - 2 ^ i)) * 2 ^ (b - 1) := by
      -- Bijection between `𝒜'` and `{u : Fin (b - 1) → H // LI u} × {w : F2Vec b // w ∉ H}`.
      let toProd (v : Fin b → F2Vec b) (hv : v ∈ 𝒜') :
          {u : Fin (b - 1) → H // LinearIndependent (ZMod 2) u} × {w : F2Vec b // w ∉ H} :=
        let hli := (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
        let hH := (Finset.mem_filter.1 hv).2
        (⟨fun k => ⟨v (eIdx k).1, hH (eIdx k).1 (eIdx k).2⟩,
          LinearIndependent.of_comp H.subtype (hli.comp (fun k => (eIdx k).1)
            (Subtype.val_injective.comp eIdx.injective))⟩,
         ⟨v i₀, fun hmem => by
          -- If `v i₀ ∈ H` too, then all `b` linearly independent vectors lie in `H` of dim `b - 1`,
          -- contradiction!
          have hsub : Submodule.span (ZMod 2) (Set.range v) ≤ H := by
            refine Submodule.span_le.2 ?_
            rintro x ⟨j, rfl⟩
            by_cases hj : j = i₀
            · subst hj; exact hmem
            · exact hH j hj
          have hrk := Submodule.finrank_mono hsub
          rw [finrank_span_eq_card hli, Fintype.card_fin, hHrk] at hrk
          omega⟩)
      have hcard_bij :
          𝒜'.card = Fintype.card ({u : Fin (b - 1) → H // LinearIndependent (ZMod 2) u} ×
            {w : F2Vec b // w ∉ H}) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij toProd (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro v₁ hv₁ v₂ hv₂ h
          funext j
          by_cases hj : j = i₀
          · subst hj; exact congrArg (fun p => p.2.1) h
          · have hk := congrFun (congrArg (fun p => p.1.1) h) (eIdx.symm ⟨j, hj⟩)
            have hval := congrArg Subtype.val hk
            simpa [toProd] using hval
        · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ _
          let v : Fin b → F2Vec b := fun j =>
            if h : j = i₀ then w else (u (eIdx.symm ⟨j, h⟩) : F2Vec b)
          have hspanH : Submodule.span (ZMod 2) (Set.range fun k : Fin (b - 1) => (u k : F2Vec b)) =
            H := by
            refine Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.2 fun x ⟨k, hk⟩ => hk ▸ (u k).2) ?_
            have hli' := hu.map' H.subtype (Submodule.ker_subtype H)
            change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (H.subtype ∘ u))) = _
            rw [finrank_span_eq_card hli', Fintype.card_fin, hHrk]
          have hv_li : LinearIndependent (ZMod 2) v := by
            rw [linearIndependent_iff']
            intro t g hg j hj
            have hgi₀ : ∀ hmem : i₀ ∈ t, g i₀ = 0 := fun hmem => by
              by_contra hne
              have hg1 : g i₀ = 1 := (zmod2_eq_zero_or_one (g i₀)).resolve_left hne
              have hsum := Finset.add_sum_erase t (fun k => g k • v k) hmem
              rw [hg, hg1, one_smul] at hsum
              have hw_eq : w = -(∑ k ∈ t.erase i₀, g k • v k) := by
                have hv0 : v i₀ = w := by simp [v]
                rw [hv0] at hsum; exact eq_neg_of_add_eq_zero_left hsum
              apply hw
              rw [hw_eq]
              refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_)
              have hkne : k ≠ i₀ := (Finset.mem_erase.1 hk).1
              simp only [v, dite_eq_right hkne]
              exact (u (eIdx.symm ⟨k, hkne⟩)).2
            by_cases hji₀ : j = i₀
            · subst hji₀; exact hgi₀ hj
            · -- Reduce to linear independence of `u`!
              let g' : Fin (b - 1) → ZMod 2 := fun k =>
                if (eIdx k).1 ∈ t then g (eIdx k).1 else 0
              have hsum_u : ∑ k : Fin (b - 1), g' k • (u k : F2Vec b) = 0 := by
                have h1 : ∑ k : Fin (b - 1), g' k • (u k : F2Vec b) =
                    ∑ k ∈ t.erase i₀, g k • v k := by
                  simp only [g', ite_smul, zero_smul, ← Finset.sum_filter]
                  refine Finset.sum_bij (fun k _ => (eIdx k).1)
                    (fun k hk => Finset.mem_erase.2 ⟨(eIdx k).2, (Finset.mem_filter.1 hk).2⟩)
                    (fun k₁ _ k₂ _ h => eIdx.injective (Subtype.ext h))
                    (fun m hm => ⟨eIdx.symm ⟨m, (Finset.mem_erase.1 hm).1⟩,
                      Finset.mem_filter.2 ⟨Finset.mem_univ _,
                        by simpa using (Finset.mem_erase.1 hm).2⟩,
                      by simp⟩)
                    (fun k hk => by
                      have hmem : (eIdx k).1 ∈ t := (Finset.mem_filter.1 hk).2
                      simp [v, dite_eq_right (eIdx k).2])
                rw [h1]
                by_cases hmem : i₀ ∈ t
                · have hsum := Finset.add_sum_erase t (fun k => g k • v k) hmem
                  rw [hgi₀ hmem, zero_smul, zero_add] at hsum; exact hsum.trans hg
                · rw [Finset.erase_eq_of_notMem hmem]; exact hg
              have hli' := hu.map' H.subtype (Submodule.ker_subtype H)
              have h0 := (linearIndependent_iff'.1 hli') Finset.univ g' hsum_u (eIdx.symm ⟨j, hji₀⟩)
                (Finset.mem_univ _)
              simpa [g', hj] using h0
          have hv_mem : v ∈ 𝒜' :=
            Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_li⟩,
              fun j hj => by simp only [v, dite_eq_right hj]; exact (u (eIdx.symm ⟨j, hj⟩)).2⟩
          refine ⟨v, hv_mem, Prod.ext ?_ ?_⟩
          · apply Subtype.ext; funext k; apply Subtype.ext
            simp [toProd, v, dite_eq_right (eIdx k).2]
          · apply Subtype.ext; simp [toProd, v]
      rw [hcard_bij, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype]
      have h1 := card_linearIndependent_tuple (F := ZMod 2) (V := H) (b - 1)
      rw [ZMod.card, hHrk] at h1
      have h2 : (Finset.univ.filter fun w : F2Vec b => w ∉ H).card = 2 ^ (b - 1) := by
        have hHcard : (Finset.univ.filter fun w : F2Vec b => w ∈ H).card = 2 ^ (b - 1) := by
          rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hHrk]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (F2Vec b))) (p := fun w => w ∈ H)
        have hVcard : Fintype.card (F2Vec b) = 2 ^ b := card_f2Vec b
        rw [Finset.card_univ, hVcard, hHcard] at hcomp
        have hpow : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
          ring
        omega
      rw [h1, h2]
    -- Compare `𝒜'.card` with `𝒜.card`: `𝒜.card = (2^b - 1) * 𝒜'.card`!
    have hfactor : 𝒜.card = (2 ^ b - 1) * 𝒜'.card := by
      rw [h𝒜_card, hcard_eq]
      cases hb' : b with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel, Finset.prod_range_succ', pow_zero, mul_comm (2 ^ (m + 1) - 1)]
        congr 1
        have hprod2 :
            ∏ i ∈ Finset.range m, (2 ^ (m + 1) - 2 ^ (i + 1)) =
              (∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i)) * 2 ^ m := by
          calc _ = ∏ i ∈ Finset.range m, ((2 ^ m - 2 ^ i) * 2) := by
                    refine Finset.prod_congr rfl fun i _ => ?_
                    rw [pow_succ, pow_succ, Nat.mul_sub_right_distrib]
            _ = (∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i)) * ∏ _i ∈ Finset.range m, 2 :=
                    Finset.prod_mul_distrib
            _ = (∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i)) * 2 ^ m := by
                    rw [Finset.prod_const, Finset.card_range]
        exact hprod2
    have hreal : (𝒜.card : ℝ) = ((2 : ℝ) ^ b - 1) * (𝒜'.card : ℝ) := by
      have h1 := congrArg (Nat.cast (R := ℝ)) hfactor
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))] at h1
      simpa using h1
    have h2b : (2 : ℝ) ^ (b - 1) ≤ (2 : ℝ) ^ b - 1 := by
      have h1 : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (b - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hpow_eq : (2 : ℝ) ^ (-(b : ℤ) + 1) = ((2 : ℝ) ^ (b - 1))⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) (b - 1), ← zpow_neg]
      congr 1; omega
    rw [hpow_eq, hreal]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (b - 1) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos1]
    nlinarith [show (0 : ℝ) ≤ 𝒜'.card from Nat.cast_nonneg _]
  -- Combine `hsum_sdiff` and `h𝒜'_card`:
  -- `|∑_{v ∈ 𝒜} ...| = |∑_{v ∈ 𝒜'} ...| ≤ |𝒜'| ≤ 2^(-b + 1) |𝒜| ≤ 2^(-b + 2) |𝒜|`!
  have hsplit :
      ∑ v ∈ 𝒜, ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i)) =
        ∑ v ∈ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i)) := by
    have hu : 𝒜 = 𝒜' ∪ (𝒜 \ 𝒜') := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    conv_lhs => rw [hu, Finset.sum_union Finset.disjoint_sdiff, hsum_sdiff, add_zero]
  dsimp only
  rw [hsplit, abs_div, abs_of_pos (by exact_mod_cast h𝒜_pos : (0 : ℝ) < 𝒜.card),
    div_le_iff₀ (by exact_mod_cast h𝒜_pos : (0 : ℝ) < 𝒜.card)]
  have habs_le : |∑ v ∈ 𝒜', ∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))| ≤ (𝒜'.card : ℝ) := by
    calc _ ≤ ∑ v ∈ 𝒜', |∏ i : Fin b, f2Sign (f2InnerProd (s i) (v i))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _v ∈ 𝒜', (1 : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.abs_prod]
            exact Finset.prod_eq_one fun i _ => abs_f2Sign _
      _ = (𝒜'.card : ℝ) := by simp
  have h2le : (2 : ℝ) ^ (-(b : ℤ) + 1) ≤ (2 : ℝ) ^ (-(b : ℤ) + 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h𝒜_nn : (0 : ℝ) ≤ 𝒜.card := Nat.cast_nonneg _
  nlinarith

/-! ### Theorem B.1: Soundness of the `ℓ`-space vs `b`-space Linearity Test -/

/-- The set of incidence pairs `(B, L)` with `B ≤ L`, `dim B = b`, `dim L = ℓ`. -/
@[expose] noncomputable def subspaceIncidencePairs (n b ℓ : ℕ) :
    Finset (GrassmannVertex (ZMod 2) (F2Vec n) b × GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun p => p.1.1 ≤ p.2.1

/-- Membership characterization for `subspaceIncidencePairs`. -/
theorem mem_subspaceIncidencePairs {n b ℓ : ℕ}
    {p : GrassmannVertex (ZMod 2) (F2Vec n) b × GrassmannVertex (ZMod 2) (F2Vec n) ℓ} :
    p ∈ subspaceIncidencePairs n b ℓ ↔ p.1.1 ≤ p.2.1 := by
  classical
  simp [subspaceIncidencePairs]

/-- Acceptance probability of the `ℓ`-space vs `b`-space linearity test on a partial `ℓ`-space table
`(S, F)` and a `b`-space table `A`:
`Pr_{(B, L) : B ≤ L}[L ∈ S ∧ (F L)|_B = A B]`. -/
@[expose] noncomputable def subspaceLinearityTestProb {n b ℓ : ℕ}
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, L.1 →ₗ[ZMod 2] ZMod 2)
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2) : ℝ :=
  let _ := Classical.propDecidable
  ((subspaceIncidencePairs n b ℓ |>.filter fun p =>
      p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
        F p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩).card : ℝ) /
    ((subspaceIncidencePairs n b ℓ).card : ℝ)

/-- Filter-cardinality formula for `subspaceLinearityTestProb`. -/
theorem subspaceLinearityTestProb_eq_card_div {n b ℓ : ℕ}
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, L.1 →ₗ[ZMod 2] ZMod 2)
    (A : ∀ B : GrassmannVertex (ZMod 2) (F2Vec n) b, B.1 →ₗ[ZMod 2] ZMod 2)
    [DecidablePred fun p : GrassmannVertex (ZMod 2) (F2Vec n) b ×
        GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
        F p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩] :
    subspaceLinearityTestProb S F A =
      ((subspaceIncidencePairs n b ℓ |>.filter fun p =>
          p.2 ∈ S ∧ ∀ (x : F2Vec n) (hxB : x ∈ p.1.1) (hxL : x ∈ p.2.1),
            F p.2 ⟨x, hxL⟩ = A p.1 ⟨x, hxB⟩).card : ℝ) /
        ((subspaceIncidencePairs n b ℓ).card : ℝ) := by
  classical
  unfold subspaceLinearityTestProb
  dsimp only
  congr 1; congr 1; congr 1; ext p; simp

/-- Every `L ∈ G(𝔽₂ⁿ, ℓ)` contains the same number `[ℓ choose b]_2` of `b`-subspaces `B ≤ L`,
and every `B ∈ G(𝔽₂ⁿ, b)` is contained in the same number `[n - b choose ℓ -
  b]_2` of `ℓ`-subspaces. -/
theorem card_subspaces_in_L {n b ℓ : ℕ} (_hbℓ : b ≤ ℓ)
    (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) b)]
    [DecidablePred fun B : GrassmannVertex (ZMod 2) (F2Vec n) b => B.1 ≤ L.1]
    [Fintype (GrassmannVertex (ZMod 2) L.1 b)] :
    (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b => B.1 ≤ L.1).card =
      Fintype.card (GrassmannVertex (ZMod 2) L.1 b) := by
  classical
  refine Finset.card_bij
    (fun B hB => ⟨B.1.comap L.1.subtype, by
      have hle := (Finset.mem_filter.1 hB).2
      have heq : (B.1.comap L.1.subtype).map L.1.subtype = B.1 :=
        Submodule.map_comap_eq_of_le (by simpa using hle)
      rw [← finrank_map_of_injective (Submodule.injective_subtype L.1), heq, B.2]⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun B₁ hB₁ B₂ hB₂ h => by
      have h1 := congrArg (fun x : GrassmannVertex (ZMod 2) L.1 b => x.1.map L.1.subtype) h
      dsimp at h1
      rw [Submodule.map_comap_eq_of_le (by simpa using (Finset.mem_filter.1 hB₁).2),
        Submodule.map_comap_eq_of_le (by simpa using (Finset.mem_filter.1 hB₂).2)] at h1
      exact Subtype.ext h1)
    (fun B _ => ⟨⟨B.1.map L.1.subtype, by
      rw [finrank_map_of_injective (Submodule.injective_subtype L.1), B.2]⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rintro x ⟨y, _, rfl⟩; exact y.2⟩,
      by ext x; simp⟩)

/-- Exact count of `b`-subspaces of any `ℓ`-subspace `L` is independent of `L` and equals
`Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b)`. -/
theorem card_subspaces_in_L_const {n b ℓ : ℕ} (hbℓ : b ≤ ℓ)
    (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) b)]
    [DecidablePred fun B : GrassmannVertex (ZMod 2) (F2Vec n) b => B.1 ≤ L.1]
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec ℓ) b)] :
    (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b => B.1 ≤ L.1).card =
      Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) := by
  classical
  rw [card_subspaces_in_L hbℓ L]
  have h1 := card_grassmannVertex (F := ZMod 2) (V := L.1) (ℓ := b) (by rw [L.2]; exact hbℓ)
  have h2 := card_grassmannVertex (F := ZMod 2) (V := F2Vec ℓ) (ℓ := b)
    (by rw [Module.finrank_fin_fun]; exact hbℓ)
  rw [L.2] at h1
  rw [Module.finrank_fin_fun] at h2
  exact_mod_cast h1.trans h2.symm

/-- Exact count of `ℓ`-subspaces containing any `b`-subspace `B` is independent of `B` and equals
`Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b))`. -/
theorem card_superspaces_of_B_const {n b ℓ : ℕ} (hbℓ : b ≤ ℓ) (hℓn : ℓ ≤ n)
    (B : GrassmannVertex (ZMod 2) (F2Vec n) b)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => B.1 ≤ L.1]
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b))] :
    (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => B.1 ≤ L.1).card =
      Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) := by
  classical
  rw [card_zoomSet B.1 B.2 hbℓ]
  have hq : Module.finrank (ZMod 2) (F2Vec n ⧸ B.1) = n - b := by
    have := Submodule.finrank_quotient_add_finrank B.1
    rw [Module.finrank_fin_fun, B.2] at this; omega
  have h1 := card_grassmannVertex (F := ZMod 2) (V := F2Vec n ⧸ B.1) (ℓ := ℓ - b) (by omega)
  have h2 := card_grassmannVertex (F := ZMod 2) (V := F2Vec (n - b)) (ℓ := ℓ - b)
    (by rw [Module.finrank_fin_fun]; omega)
  rw [hq] at h1
  rw [Module.finrank_fin_fun] at h2
  exact_mod_cast h1.trans h2.symm

/-- Double-counting formula for `subspaceIncidencePairs n b ℓ`. -/
theorem card_subspaceIncidencePairs_eq_L {n b ℓ : ℕ} (hbℓ : b ≤ ℓ)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec ℓ) b)] :
    (subspaceIncidencePairs n b ℓ).card =
      Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) *
        Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := subspaceIncidencePairs n b ℓ)
    (f := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [h]
  have hfib (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
      ((subspaceIncidencePairs n b ℓ).filter fun p => p.2 = L).card =
        Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) := by
    rw [← card_subspaces_in_L_const hbℓ L]
    refine Finset.card_bij (fun p _ => p.1)
      (fun p hp => by
        simp only [subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1)
      (fun p₁ hp₁ p₂ hp₂ h =>
        Prod.ext h ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm))
      (fun B hB => ⟨(B, L), by
        simp only [subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
        exact ⟨hB, trivial⟩, rfl⟩)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_subspaceIncidencePairs_eq_B {n b ℓ : ℕ} (hbℓ : b ≤ ℓ) (hℓn : ℓ ≤ n)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) b)]
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b))] :
    (subspaceIncidencePairs n b ℓ).card =
      Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) b) *
        Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := subspaceIncidencePairs n b ℓ)
    (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [h]
  have hfib (B : GrassmannVertex (ZMod 2) (F2Vec n) b) :
      ((subspaceIncidencePairs n b ℓ).filter fun p => p.1 = B).card =
        Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - b)) (ℓ - b)) := by
    rw [← card_superspaces_of_B_const hbℓ hℓn B]
    refine Finset.card_bij (fun p _ => p.2)
      (fun p hp => by
        simp only [subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1)
      (fun p₁ hp₁ p₂ hp₂ h =>
        Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) h)
      (fun L hL => ⟨(B, L), by
        simp only [subspaceIncidencePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
        exact ⟨hL, trivial⟩, rfl⟩)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Two linear functionals `f₁ ≠ f₂` on an `ℓ`-dimensional `𝔽₂`-space `L` agree on at most a
`2 ^ (-b)` fraction of `b`-subspaces `B ≤ L`. -/
theorem card_subspaces_agree_two_le {n b ℓ : ℕ} (hbℓ : b ≤ ℓ)
    (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ)
    {f₁ f₂ : L.1 →ₗ[ZMod 2] ZMod 2} (hne : f₁ ≠ f₂)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) b)]
    [DecidablePred fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
      B.1 ≤ L.1 ∧ ∀ (x : F2Vec n) (_hxB : x ∈ B.1) (hxL : x ∈ L.1),
        f₁ ⟨x, hxL⟩ = f₂ ⟨x, hxL⟩]
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec ℓ) b)] :
    ((Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
        B.1 ≤ L.1 ∧ ∀ (x : F2Vec n) (_hxB : x ∈ B.1) (hxL : x ∈ L.1),
          f₁ ⟨x, hxL⟩ = f₂ ⟨x, hxL⟩).card : ℝ) ≤
      (2 : ℝ) ^ (-(b : ℤ)) * (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec ℓ) b) : ℝ) := by
  classical
  -- Transport along a linear equivalence `eL : L.1 ≃ₗ F2Vec ℓ` and invoke `card_zoom_agree_two_le`
  -- at `q = 0`!
  let eL : L.1 ≃ₗ[ZMod 2] F2Vec ℓ :=
    LinearEquiv.ofFinrankEq L.1 (F2Vec ℓ)
      (by rw [L.2, Module.finrank_fin_fun])
  let g₁ : F2Vec ℓ →ₗ[ZMod 2] ZMod 2 := f₁.comp eL.symm.toLinearMap
  let g₂ : F2Vec ℓ →ₗ[ZMod 2] ZMod 2 := f₂.comp eL.symm.toLinearMap
  have hgne : g₁ ≠ g₂ := fun h => hne (by
    ext x
    have := congrArg (fun φ => φ (eL x)) h
    simpa [g₁, g₂] using this)
  have hbound := card_zoom_agree_two_le (n := ℓ) (ℓ := b) (q := 0)
    (Q := (⊥ : Submodule (ZMod 2) (F2Vec ℓ))) (finrank_bot _ _) (Nat.zero_le b) hbℓ hgne
  have hbot : (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec ℓ) b =>
      (⊥ : Submodule (ZMod 2) (F2Vec ℓ)) ≤ B.1) = Finset.univ := by ext B; simp
  rw [hbot, Finset.card_univ] at hbound
  have hbij :
      (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec n) b =>
        B.1 ≤ L.1 ∧ ∀ (x : F2Vec n) (hxB : x ∈ B.1) (hxL : x ∈ L.1),
          f₁ ⟨x, hxL⟩ = f₂ ⟨x, hxL⟩).card =
      (Finset.univ.filter fun B : GrassmannVertex (ZMod 2) (F2Vec ℓ) b =>
        (⊥ : Submodule (ZMod 2) (F2Vec ℓ)) ≤ B.1 ∧
          g₁.domRestrict B.1 = g₂.domRestrict B.1).card := by
    refine Finset.card_bij
      (fun B hB => ⟨(B.1.comap L.1.subtype).map eL.toLinearMap, by
        have hle := (Finset.mem_filter.1 hB).2.1
        have heq : (B.1.comap L.1.subtype).map L.1.subtype = B.1 :=
          Submodule.map_comap_eq_of_le (by simpa using hle)
        rw [finrank_map_of_injective eL.injective,
          ← finrank_map_of_injective (Submodule.injective_subtype L.1), heq, B.2]⟩)
      (fun B hB => by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, bot_le, ?_⟩
        ext ⟨y, hy⟩
        obtain ⟨x, hxB, rfl⟩ := hy
        simpa [g₁, g₂] using (Finset.mem_filter.1 hB).2.2 x.1 hxB x.2)
      (fun B₁ hB₁ B₂ hB₂ h => by
        have h1 := congrArg (fun M : GrassmannVertex (ZMod 2) (F2Vec ℓ) b =>
          (M.1.map eL.symm.toLinearMap).map L.1.subtype) h
        dsimp at h1
        have hsimp (B : GrassmannVertex (ZMod 2) (F2Vec n) b) (hle : B.1 ≤ L.1) :
            (((B.1.comap L.1.subtype).map eL.toLinearMap).map eL.symm.toLinearMap).map L.1.subtype =
              B.1 := by
          have : ((B.1.comap L.1.subtype).map eL.toLinearMap).map eL.symm.toLinearMap =
              B.1.comap L.1.subtype := by ext x; simp
          rw [this, Submodule.map_comap_eq_of_le (by simpa using hle)]
        rw [hsimp B₁ (Finset.mem_filter.1 hB₁).2.1, hsimp B₂ (Finset.mem_filter.1 hB₂).2.1] at h1
        exact Subtype.ext h1)
      (fun B hB =>
        ⟨⟨(B.1.map eL.symm.toLinearMap).map L.1.subtype, by
          rw [finrank_map_of_injective (Submodule.injective_subtype L.1),
            finrank_map_of_injective eL.symm.injective, B.2]⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ _,
           by rintro x ⟨y, _, rfl⟩; exact y.2,
           fun x hxB hxL => by
             obtain ⟨y, ⟨z, hzB, rfl⟩, hyx⟩ := hxB
             have hxeq : (⟨x, hxL⟩ : L.1) = eL.symm z := Subtype.ext hyx.symm
             have h1 := congrArg (fun φ => φ ⟨z, hzB⟩) (Finset.mem_filter.1 hB).2.2
             simpa [g₁, g₂, hxeq] using h1⟩,
         by ext y; simp⟩)
  rw [hbij]
  simpa using hbound

end Papers.toc_v021a010
