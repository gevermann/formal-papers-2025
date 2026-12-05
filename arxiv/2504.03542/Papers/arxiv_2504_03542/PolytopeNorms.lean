module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex Polytope Norms and Their Duals

Formalization of Section 2 ("Complex polytope norms and their duals") of Kobos and Lewicki:
complex absolutely convex hulls (`absConvexHull_eq_convexHull_balancedHull_real`), complex and
adjoint complex polytope spaces, finite-dimensional duality, canonical `ℓ₁^n`, `ℓ_∞^n`, and `ℂ`
instances, `lemcomplex`, `lemface`, and `twrnorms`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset
open scoped ComplexOrder

public section

/-! ### Private helpers and complex absolutely convex hull characterizations -/
private lemma complex_eq_ofReal_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z = (z.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm
private lemma convex_complex_iff_real {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] {s : Set X} : Convex ℂ s ↔ Convex ℝ s := by
  refine ⟨fun hs ↦ hs.lift ℝ, fun hs ↦ ?_⟩
  refine convex_of_nonneg_surjective_algebraMap (R := ℝ) ℂ (fun z hz ↦ ?_) hs
  exact ⟨z.re, (Complex.nonneg_iff.mp hz).1, (complex_eq_ofReal_of_nonneg hz).symm⟩
private lemma convexHull_complex_eq_real {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (s : Set X) : convexHull ℂ s = convexHull ℝ s :=
  le_antisymm
    (convexHull_min (subset_convexHull ℝ s) (convex_complex_iff_real.mpr (convex_convexHull ℝ s)))
    (convexHull_min (subset_convexHull ℂ s) (convex_complex_iff_real.mp (convex_convexHull ℂ s)))
private lemma exists_fin_ne {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : ∃ j : Fin N, j ≠ k := by
  by_cases hk : k.1 = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hk] at h⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hk (congrArg Fin.val h).symm⟩
private lemma exists_unit_smul_eq_norm (z : ℂ) : ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ ζ * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
    · rw [div_mul_eq_mul_div, mul_comm (star z) z, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; field_simp [norm_ne_zero_iff.mpr hz]
private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma absConvex_sum_mem {X ι : Type*} [AddCommGroup X] [Module ℂ X] {s : Set X}
    (hs0 : (0 : X) ∈ s) (hs : AbsConvex ℂ s) (t : Finset ι) (a : ι → ℂ) (z : ι → X)
    (ha : ∑ i ∈ t, ‖a i‖ ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    (∑ i ∈ t, a i • z i) ∈ s := by
  classical
  induction t using Finset.induction generalizing a with
  | empty => simpa using hs0
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at ha ⊢
    have hsum_nn := Finset.sum_nonneg fun j (_ : j ∈ t) ↦ norm_nonneg (a j)
    have hrem : 0 ≤ 1 - ‖a i‖ := by linarith
    rcases eq_or_lt_of_le hrem with h0 | hpos
    · have hai1 : ‖a i‖ = 1 := by linarith
      have hsum0 : ∑ j ∈ t, ‖a j‖ = 0 := by linarith
      have haj0 : ∀ j ∈ t, a j = 0 := fun j hj ↦ norm_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp hsum0 j hj
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [haj0 j hj], add_zero]
      exact hs.1 (a i) hai1.le (smul_mem_smul_set (hz i (Finset.mem_insert_self i t)))
    · let r : ℝ := 1 - ‖a i‖
      let w₁ : X := if a i = 0 then 0 else ((‖a i‖ : ℂ)⁻¹ * a i) • z i
      have hw₁ : w₁ ∈ s := by
        dsimp [w₁]; split_ifs with hai0
        · exact hs0
        · refine hs.1 _ ?_ (smul_mem_smul_set (hz i (Finset.mem_insert_self i t)))
          rw [norm_mul, norm_inv, Complex.norm_real, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hai0)]
      let w₂ : X := ∑ j ∈ t, ((r : ℂ)⁻¹ * a j) • z j
      have hw₂ : w₂ ∈ s := by
        refine ih (fun j ↦ (r : ℂ)⁻¹ * a j) ?_ (fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))
        calc ∑ j ∈ t, ‖(r : ℂ)⁻¹ * a j‖ = r⁻¹ * ∑ j ∈ t, ‖a j‖ := by
              dsimp [r]
              simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
                ← Finset.mul_sum]
          _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (by linarith [show r = 1 - ‖a i‖ from rfl])
              (inv_nonneg.mpr hpos.le)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      have hcomb : a i • z i + ∑ j ∈ t, a j • z j =
          Complex.ofReal ‖a i‖ • w₁ + Complex.ofReal r • w₂ := by
        have hsmul (t : ℝ) (w : X) : t • w = (t : ℂ) • w := (algebraMap_smul ℂ t w).symm
        have h1 : Complex.ofReal ‖a i‖ • w₁ = a i • z i := by
          dsimp [w₁]; split_ifs with hai0
          · simp [hai0]
          · rw [hsmul, smul_smul, ← mul_assoc,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hai0)), one_mul]
        have h2 : Complex.ofReal r • w₂ = ∑ j ∈ t, a j • z j := by
          dsimp [w₂]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [hsmul, smul_smul, ← mul_assoc,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
        rw [h1, h2]
      rw [hcomb]
      exact hs.2 hw₁ hw₂ (Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩)
        (Complex.nonneg_iff.mpr ⟨hpos.le, rfl⟩) (by dsimp [r]; push_cast; ring)

/-- The complex absolutely convex hull equals the real convex hull of the balanced hull. -/
theorem absConvexHull_eq_convexHull_balancedHull_real {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (s : Set X) :
    absConvexHull ℂ s = convexHull ℝ (balancedHull ℂ s) := by
  rw [absConvexHull_eq_convexHull_balancedHull, convexHull_complex_eq_real]

/-- Explicit linear-combination characterization of the complex absolutely convex hull of a
nonempty finite indexed family. -/
theorem mem_absConvexHull_range_iff_of_nonempty {X : Type*} [AddCommGroup X] [Module ℂ X]
    {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → X) (x : X) :
    x ∈ absConvexHull ℂ (Set.range u) ↔ ∃ a : ι → ℂ, (∑ j, ‖a j‖ ≤ 1) ∧ x = ∑ j, a j • u j := by
  classical
  let S : Set X := {y : X | ∃ a : ι → ℂ, (∑ j, ‖a j‖ ≤ 1) ∧ y = ∑ j, a j • u j}
  have hS_bal : Balanced ℂ S := by
    rintro c hc _ ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun j ↦ c * a j, ?_, ?_⟩
    · calc ∑ j, ‖c * a j‖ = ‖c‖ * ∑ j, ‖a j‖ := by simp [← Finset.mul_sum]
        _ ≤ 1 * 1 := mul_le_mul hc ha (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · dsimp only; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hS_conv : Convex ℂ S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ p q hp hq hpq
    have hp_nn := (Complex.nonneg_iff.mp hp).1; have hq_nn := (Complex.nonneg_iff.mp hq).1
    have hpq_re : p.re + q.re = 1 := by simpa using congrArg Complex.re hpq
    refine ⟨fun j ↦ p * a j + q * b j, ?_, ?_⟩
    · calc ∑ j, ‖p * a j + q * b j‖
            ≤ ∑ j, (‖p * a j‖ + ‖q * b j‖) := Finset.sum_le_sum fun j _ ↦ norm_add_le _ _
        _ = p.re * ∑ j, ‖a j‖ + q.re * ∑ j, ‖b j‖ := by
          rw [complex_eq_ofReal_of_nonneg hp, complex_eq_ofReal_of_nonneg hq]
          simp [Real.norm_of_nonneg hp_nn, Real.norm_of_nonneg hq_nn, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        _ ≤ p.re * 1 + q.re * 1 := add_le_add (mul_le_mul_of_nonneg_left ha hp_nn)
          (mul_le_mul_of_nonneg_left hb hq_nn)
        _ = 1 := by linarith
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_smul, smul_smul, smul_smul]
  have hsub : Set.range u ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact ⟨fun j ↦ if j = i then 1 else 0, by simp [apply_ite norm, Finset.sum_ite_eq'],
      by simp [ite_smul]⟩
  refine ⟨fun hx ↦ absConvexHull_min hsub ⟨hS_bal, hS_conv⟩ hx, ?_⟩
  rintro ⟨a, ha, rfl⟩
  have : Nonempty (Set.range u) := (Set.range_nonempty u).to_subtype
  exact absConvex_sum_mem zero_mem_absConvexHull absConvex_absConvexHull Finset.univ a u ha
    (fun j _ ↦ subset_absConvexHull (mem_range_self j))

/-- Characterization of `x ∈ absConvexHull ℂ (Set.range u)` for `u : Fin N → X` (`0 < N`). -/
theorem mem_absConvexHull_range_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    {N : ℕ} (hN : 0 < N) (u : Fin N → X) (x : X) :
    x ∈ absConvexHull ℂ (Set.range u) ↔ ∃ a : Fin N → ℂ, (∑ j, ‖a j‖ ≤ 1) ∧ x = ∑ j, a j • u j :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  mem_absConvexHull_range_iff_of_nonempty u x

private lemma isCompact_absConvexHull_range {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} (f : Fin N → X) : IsCompact (absConvexHull ℂ (Set.range f)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Set.range_eq_empty, absConvexHull_empty]; exact isCompact_empty
  · have heq : absConvexHull ℂ (Set.range f) =
        (fun a : Fin N → ℂ ↦ ∑ j, a j • f j) '' {a | ∑ j, ‖a j‖ ≤ 1} := by
      ext x; simp only [mem_absConvexHull_range_iff hN, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx.symm⟩, fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx.symm⟩⟩
    rw [heq]
    refine IsCompact.image (isCompact_iff_isClosed_bounded.mpr ⟨
      isClosed_le (continuous_sum_finset _ _ fun j _ ↦ (continuous_apply j).norm)
        continuous_const,
      isBounded_iff_forall_norm_le.mpr ⟨1, fun a ha ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        fun j ↦ (Finset.single_le_sum (fun i _ ↦ norm_nonneg (a i))
          (Finset.mem_univ j)).trans ha⟩⟩)
      (continuous_sum_finset _ _ fun j _ ↦ (continuous_apply j).smul continuous_const)

private lemma norm_sum_mul_le_sup'_of_sum_norm_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℂ} {z : ι → ℂ} (ha : ∑ i, ‖a i‖ ≤ 1) :
    ‖∑ i, a i * z i‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖z i‖ := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖z i‖
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ‖z i‖
  have hM : 0 ≤ M := (norm_nonneg (z i₀)).trans_eq hi₀.symm
  calc ‖∑ i, a i * z i‖ ≤ ∑ i, ‖a i‖ * ‖z i‖ := (norm_sum_le _ _).trans (by simp)
    _ ≤ (∑ i, ‖a i‖) * M := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ i))
          (norm_nonneg _)
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right ha hM
    _ = M := one_mul M

/-! ### Complex polytope spaces and vertex systems -/
/-- A finite family `u : Fin N → X` is a **vertex system** for `X` if `closedBall 0 1` equals
`absConvexHull ℂ (Set.range u)`. -/
@[expose] def IsVertexSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] {N : ℕ}
    (u : Fin N → X) : Prop :=
  Metric.closedBall (0 : X) 1 = absConvexHull ℂ (Set.range u)
theorem isVertexSystem_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] {N : ℕ}
    (u : Fin N → X) :
    IsVertexSystem u = (Metric.closedBall (0 : X) 1 = absConvexHull ℂ (Set.range u)) := rfl
@[simp] theorem isVertexSystem_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} :
    IsVertexSystem u ↔ Metric.closedBall (0 : X) 1 = absConvexHull ℂ (Set.range u) := Iff.rfl
/-- A vertex system `u` is **essential** if no `u k` lies in `absconv {u j : j ≠ k}`. -/
@[expose] def IsEssentialVertexSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} (u : Fin N → X) : Prop :=
  IsVertexSystem u ∧ ∀ k : Fin N, u k ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ k})
theorem isEssentialVertexSystem_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} (u : Fin N → X) : IsEssentialVertexSystem u =
      (IsVertexSystem u ∧ ∀ k : Fin N, u k ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ k})) := rfl
@[simp] theorem isEssentialVertexSystem_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} : IsEssentialVertexSystem u ↔
      IsVertexSystem u ∧ ∀ k : Fin N, u k ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ k}) := Iff.rfl
theorem IsEssentialVertexSystem.isVertexSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} (hu : IsEssentialVertexSystem u) :
    IsVertexSystem u := hu.1
/-- `X` is a **complex polytope space** if it admits an essential vertex system. -/
@[expose] def IsComplexPolytope (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∃ (N : ℕ) (u : Fin N → X), IsEssentialVertexSystem u
theorem isComplexPolytope_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    IsComplexPolytope X = (∃ (N : ℕ) (u : Fin N → X), IsEssentialVertexSystem u) := rfl
@[simp] theorem isComplexPolytope_iff (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    IsComplexPolytope X ↔ ∃ (N : ℕ) (u : Fin N → X), IsEssentialVertexSystem u := Iff.rfl
/-- Any finite set whose absolutely convex hull is the unit ball contains an essential vertex
system. -/
theorem exists_essentialVertexSystem_subset {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (S : Finset X) (hS : Metric.closedBall (0 : X) 1 = absConvexHull ℂ S) :
    ∃ (N : ℕ) (u : Fin N → X), Set.range u ⊆ (S : Set X) ∧ IsEssentialVertexSystem u := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  by_cases hred : ∃ x ∈ S, x ∈ absConvexHull ℂ ((S.erase x : Finset X) : Set X)
  · obtain ⟨x, hxS, hxabs⟩ := hred
    have heq : absConvexHull ℂ (S : Set X) = absConvexHull ℂ ((S.erase x : Finset X) : Set X) :=
      le_antisymm (absConvexHull_min (fun y hy ↦ by
        rcases eq_or_ne y x with rfl | hyx
        · exact hxabs
        · exact subset_absConvexHull (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩)))
        absConvex_absConvexHull)
        (absConvexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset x S)))
    obtain ⟨N, u, hu_sub, hu_ess⟩ := ih (S.erase x) (Finset.erase_ssubset hxS) (hS.trans heq)
    exact ⟨N, u, hu_sub.trans (Finset.coe_subset.mpr (Finset.erase_subset x S)), hu_ess⟩
  · push Not at hred
    let e : S ≃ Fin S.card := S.equivFin; let u : Fin S.card → X := fun j ↦ (e.symm j).1
    have hrange : Set.range u = (S : Set X) := by
      ext y; simp only [Set.mem_range, Finset.mem_coe, u]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).2,
        fun hy ↦ ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩⟩
    refine ⟨S.card, u, hrange.subset,
      ⟨isVertexSystem_iff.mpr (hS.trans (congrArg _ hrange.symm)), fun k hk ↦ ?_⟩⟩
    have himg : u '' {j : Fin S.card | j ≠ k} = ((S.erase (u k) : Finset X) : Set X) := by
      ext y; simp only [mem_image, mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, u]
      refine ⟨fun ⟨j, hjk, hj⟩ ↦ hj ▸ ⟨fun heq ↦ hjk (e.symm.injective (Subtype.ext heq)),
        (e.symm j).2⟩, fun ⟨hyne, hyS⟩ ↦ ⟨e ⟨y, hyS⟩, fun heq ↦ hyne ?_,
          congrArg Subtype.val (e.symm_apply_apply ⟨y, hyS⟩)⟩⟩
      have := congrArg e.symm heq; rw [e.symm_apply_apply] at this
      exact congrArg Subtype.val this
    exact hred (u k) (e.symm k).2 (himg ▸ hk)
/-- `X` is a complex polytope space iff `closedBall 0 1` is `absConvexHull ℂ S` for some `S`. -/
theorem isComplexPolytope_iff_exists_finset (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] : IsComplexPolytope X ↔
      ∃ S : Finset X, Metric.closedBall (0 : X) 1 = absConvexHull ℂ (S : Set X) := by
  classical
  refine ⟨fun ⟨N, u, hu⟩ ↦ ⟨Finset.univ.image u, by simpa using hu.isVertexSystem⟩, ?_⟩
  rintro ⟨S, hS⟩
  obtain ⟨N, u, _, hu⟩ := exists_essentialVertexSystem_subset S hS; exact ⟨N, u, hu⟩
/-- Any vertex system has positive cardinality `0 < N`. -/
theorem IsVertexSystem.pos {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) : 0 < N := by
  have h0 : (0 : X) ∈ absConvexHull ℂ (Set.range u) :=
    isVertexSystem_iff.mp hu ▸ Metric.mem_closedBall_self zero_le_one
  obtain ⟨_, j, _⟩ := absConvexHull_nonempty.mp ⟨0, h0⟩; exact j.pos
/-- Every vector in a vertex system has norm at most `1`. -/
theorem norm_le_one_of_isVertexSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (j : Fin N) : ‖u j‖ ≤ 1 := by
  have hj : u j ∈ Metric.closedBall (0 : X) 1 :=
    isVertexSystem_iff.mp hu ▸ subset_absConvexHull (mem_range_self j)
  simpa [Metric.mem_closedBall, dist_zero_right] using hj
/-- Triangle inequality bound for combinations of a vertex system. -/
theorem norm_le_sum_of_isVertexSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (a : Fin N → ℂ) :
    ‖∑ j, a j • u j‖ ≤ ∑ j, ‖a j‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_isVertexSystem hu j)
/-- Any vertex system spans the ambient space over `ℂ`. -/
theorem span_range_eq_top_of_isVertexSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) :
    Submodule.span ℂ (Set.range u) = ⊤ := by
  have habs : absConvexHull ℂ (Set.range u) ⊆ (Submodule.span ℂ (Set.range u) : Set X) :=
    absConvexHull_min Submodule.subset_span
      ⟨by rintro c _ _ ⟨x, hx, rfl⟩; exact (Submodule.span ℂ (Set.range u)).smul_mem c hx,
        (Submodule.span ℂ (Set.range u)).convex⟩
  rw [eq_top_iff]; intro x _
  by_cases hx : ‖x‖ = 0
  · exact habs (isVertexSystem_iff.mp hu ▸ by simp [Metric.mem_closedBall, dist_zero_right, hx])
  · have hunit : (‖x‖⁻¹ : ℂ) • x ∈ absConvexHull ℂ (Set.range u) := by
      rw [← isVertexSystem_iff.mp hu]
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx]
    simpa [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx)] using
      (Submodule.span ℂ (Set.range u)).smul_mem (‖x‖ : ℂ) (habs hunit)
private lemma eq_zero_of_norm_eq_zero_of_isVertexSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) {x : X} (hx : ‖x‖ = 0) :
    x = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ x]; intro f
  let C : ℝ := ∑ j : Fin N, ‖f (u j)‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let S : Set X := {y : X | ‖f y‖ ≤ C}
  have hS_bal : Balanced ℂ S := by
    rintro c hc _ ⟨y, hy, rfl⟩; simp only [S, mem_ofPred_eq] at hy ⊢; rw [map_smul, smul_eq_mul,
      norm_mul]; exact (mul_le_mul hc hy (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  have hS_conv : Convex ℂ S := by
    intro y₁ hy₁ y₂ hy₂ p q hp hq hpq; simp only [S, mem_ofPred_eq] at hy₁ hy₂ ⊢
    have hp_nn := (Complex.nonneg_iff.mp hp).1; have hq_nn := (Complex.nonneg_iff.mp hq).1
    have hpq_re : p.re + q.re = 1 := by simpa using congrArg Complex.re hpq
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc ‖p * f y₁ + q * f y₂‖ ≤ p.re * ‖f y₁‖ + q.re * ‖f y₂‖ :=
          (norm_add_le _ _).trans (by
            rw [complex_eq_ofReal_of_nonneg hp, complex_eq_ofReal_of_nonneg hq]
            simp [Real.norm_of_nonneg hp_nn, Real.norm_of_nonneg hq_nn])
      _ ≤ p.re * C + q.re * C := add_le_add (mul_le_mul_of_nonneg_left hy₁ hp_nn)
          (mul_le_mul_of_nonneg_left hy₂ hq_nn)
      _ = C := by linear_combination C * hpq_re
  have hsub : absConvexHull ℂ (Set.range u) ⊆ S := absConvexHull_min
    (by rintro _ ⟨j, rfl⟩
        exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (f (u i))) (Finset.mem_univ j))
    ⟨hS_bal, hS_conv⟩
  by_contra hfx; have hfxp : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
  let r : ℝ := (C + 1) / ‖f x‖; have hr : 0 ≤ r := div_nonneg (by linarith) hfxp.le
  have hle : ‖f ((r : ℂ) • x)‖ ≤ C := hsub <| by
    rw [← isVertexSystem_iff.mp hu]; simp [Metric.mem_closedBall, dist_zero_right, norm_smul, hx]
  rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    div_mul_cancel₀ _ hfxp.ne'] at hle; linarith
/-- Every vector admits an `ℓ₁`-optimal vertex representation attaining its norm. -/
theorem exists_norm_eq_sum_of_isVertexSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (x : X) :
    ∃ a : Fin N → ℂ, x = ∑ j, a j • u j ∧ ‖x‖ = ∑ j, ‖a j‖ := by
  by_cases hx : ‖x‖ = 0
  · exact ⟨0, by simp [eq_zero_of_norm_eq_zero_of_isVertexSystem hu hx], by simp [hx]⟩
  · have hunit : (‖x‖⁻¹ : ℂ) • x ∈ absConvexHull ℂ (Set.range u) := by
      rw [← isVertexSystem_iff.mp hu]
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx]
    obtain ⟨b, hb_sum, hb_eq⟩ := (mem_absConvexHull_range_iff hu.pos u _).mp hunit
    have hrep : x = ∑ j, ((‖x‖ : ℂ) * b j) • u j := calc
      x = ((‖x‖ : ℂ) * (‖x‖ : ℂ)⁻¹) • x := by
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx), one_smul]
      _ = (‖x‖ : ℂ) • ((‖x‖ : ℂ)⁻¹ • x) := (smul_smul _ _ _).symm
      _ = ∑ j, ((‖x‖ : ℂ) * b j) • u j := by
            rw [hb_eq, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    refine ⟨fun j ↦ (‖x‖ : ℂ) * b j, hrep, le_antisymm
      ((congrArg norm hrep).trans_le (norm_le_sum_of_isVertexSystem hu _)) ?_⟩
    calc ∑ j, ‖(‖x‖ : ℂ) * b j‖ = ‖x‖ * ∑ j, ‖b j‖ := by simp [← Finset.mul_sum]
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hb_sum (norm_nonneg x)
      _ = ‖x‖ := mul_one ‖x‖
/-- Infimum formula for the complex polytope norm in terms of vertex-system representations. -/
theorem norm_eq_sInf_of_isVertexSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (x : X) :
    ‖x‖ = sInf {r : ℝ | ∃ a : Fin N → ℂ, x = ∑ j, a j • u j ∧ r = ∑ j, ‖a j‖} := by
  refine (IsLeast.csInf_eq ?_).symm
  exact ⟨exists_norm_eq_sum_of_isVertexSystem hu x,
    fun _ ⟨a, ha, hr⟩ ↦ by rw [hr, ha]; exact norm_le_sum_of_isVertexSystem hu a⟩
/-- Every vertex in an essential vertex system on a nontrivial space has norm `1`. -/
theorem norm_eq_one_of_isEssentialVertexSystem_of_nontrivial {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {N : ℕ} {u : Fin N → X} (hu : IsEssentialVertexSystem u) (k : Fin N) : ‖u k‖ = 1 := by
  refine le_antisymm (norm_le_one_of_isVertexSystem hu.isVertexSystem k) ?_
  by_contra! hlt
  have hne0 : u k ≠ 0 := fun h0 ↦ by
    rcases le_or_gt N 1 with hN1 | hN2
    · have hNpos : 0 < N := hu.isVertexSystem.pos
      obtain ⟨y, hy⟩ := exists_ne (0 : X)
      obtain ⟨a, ha_eq, _⟩ := exists_norm_eq_sum_of_isVertexSystem hu.isVertexSystem y
      exact hy (ha_eq.trans (Finset.sum_eq_zero fun j _ ↦ by
        rw [show j = k from Fin.ext (by omega), h0, smul_zero]))
    · obtain ⟨j, hj⟩ := exists_fin_ne hN2 k
      have : Nonempty (u '' {i : Fin N | i ≠ k}) := ⟨⟨u j, ⟨j, hj, rfl⟩⟩⟩
      exact hu.2 k (h0 ▸ zero_mem_absConvexHull)
  have hnorm_pos : 0 < ‖u k‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦
    hne0 (eq_zero_of_norm_eq_zero_of_isVertexSystem hu.isVertexSystem h0.symm)
  have hunit : (‖u k‖⁻¹ : ℂ) • u k ∈ absConvexHull ℂ (Set.range u) := by
    rw [← isVertexSystem_iff.mp hu.isVertexSystem]
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨a, ha_sum, ha_eq⟩ := (mem_absConvexHull_range_iff hu.isVertexSystem.pos u _).mp hunit
  let b : Fin N → ℂ := fun j ↦ (‖u k‖ : ℂ) * a j
  have hrep : u k = ∑ j, b j • u j := by
    rw [← one_smul ℂ (u k), ← mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'),
      ← smul_smul, ha_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [b, smul_smul]
  have hb_sum : ∑ j, ‖b j‖ ≤ ‖u k‖ := by
    simpa [b, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left ha_sum hnorm_pos.le
  have h1c_ne : (1 : ℂ) - b k ≠ 0 := fun h0 ↦ by
    have hnbk : ‖b k‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ k)]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N = n + 1 :=
    ⟨N - 1, (Nat.succ_pred_eq_of_pos hu.isVertexSystem.pos).symm⟩
  subst hn
  have hsplit := Fin.sum_univ_succAbove (fun j ↦ b j • u j) k
  have hdiff : ((1 : ℂ) - b k) • u k = ∑ i : Fin n, b (k.succAbove i) • u (k.succAbove i) := by
    rw [sub_smul, one_smul]; nth_rw 1 [hrep]; rw [hsplit]; exact add_sub_cancel_left _ _
  have hsplit_norm := Fin.sum_univ_succAbove (fun j ↦ ‖b j‖) k
  have hnum : ∑ i : Fin n, ‖b (k.succAbove i)‖ ≤ ‖(1 : ℂ) - b k‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b k); simp only [norm_one] at this; linarith
  have hn_pos : 0 < n := by
    by_contra! hn0; have he : n = 0 := Nat.eq_zero_of_le_zero hn0; subst he
    have h0 : ((1 : ℂ) - b k) • u k = 0 := hdiff.trans (by simp)
    exact hne0 ((smul_eq_zero.mp h0).resolve_left h1c_ne)
  have himg : Set.range (u ∘ k.succAbove) = u '' {j : Fin (n + 1) | j ≠ k} := by
    rw [Set.range_comp, Fin.range_succAbove]; ext; simp
  apply hu.2 k; rw [← himg, mem_absConvexHull_range_iff hn_pos]
  refine ⟨fun i ↦ b (k.succAbove i) / (1 - b k), ?_, ?_⟩
  · simpa [← Finset.sum_div] using (div_le_one (norm_pos_iff.mpr h1c_ne)).mpr hnum
  · have hmul : (1 - b k)⁻¹ • (((1 - b k) : ℂ) • u k) =
        ∑ i : Fin n, (b (k.succAbove i) / (1 - b k)) • (u ∘ k.succAbove) i := by
      rw [hdiff, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Function.comp_apply, div_eq_inv_mul, smul_smul]
    rwa [smul_smul, inv_mul_cancel₀ h1c_ne, one_smul] at hmul
/-- Every vertex in an essential vertex system with at least two vertices has norm `1`. -/
theorem norm_eq_one_of_isEssentialVertexSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} (hu : IsEssentialVertexSystem u)
    (hN : 2 ≤ N) (k : Fin N) : ‖u k‖ = 1 := by
  have : Nontrivial X := by
    obtain ⟨j, hj⟩ := exists_fin_ne hN k
    have : Nonempty (u '' {i : Fin N | i ≠ k}) := ⟨⟨u j, ⟨j, hj, rfl⟩⟩⟩
    exact ⟨⟨u k, 0, fun h ↦ hu.2 k (h ▸ zero_mem_absConvexHull)⟩⟩
  exact norm_eq_one_of_isEssentialVertexSystem_of_nontrivial hu k
private lemma linearIndependent_pair_of_notMem_absConvexHull {X : Type*} [AddCommGroup X]
    [Module ℂ X] {N : ℕ} {u : Fin N → X}
    (hu : ∀ m : Fin N, u m ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ m}))
    {k l : Fin N} (hkl : k ≠ l) : LinearIndependent ℂ ![u k, u l] := by
  have hne (m : Fin N) : u m ≠ 0 := fun hm ↦ by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ m :=
      if hmk : m = k then ⟨l, hmk ▸ hkl.symm⟩ else ⟨k, fun h ↦ hmk h.symm⟩
    have : Nonempty (u '' {i : Fin N | i ≠ m}) := ⟨⟨u j, ⟨j, hj, rfl⟩⟩⟩
    exact hu m (hm ▸ zero_mem_absConvexHull)
  rw [Fintype.linearIndependent_iff]; intro a hsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have ha0 : a 0 = 0 := by
    by_contra ha0; let c : ℂ := -a 1 / a 0
    have hk_eq : u k = c • u l := by
      have : a 0 • u k = (-a 1) • u l := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
      rw [← one_smul ℂ (u k), ← inv_mul_cancel₀ ha0, ← smul_smul, this, smul_smul]
      simp [c, div_eq_inv_mul]
    rcases le_or_gt ‖c‖ 1 with hc | hc
    · apply hu k; rw [hk_eq, absConvexHull_eq_convexHull_balancedHull]
      exact subset_convexHull ℂ _
        (mem_balancedHull_iff.mpr ⟨c, hc, ⟨u l, ⟨l, hkl.symm, rfl⟩, rfl⟩⟩)
    · have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc; linarith
      have hl_eq : u l = c⁻¹ • u k := by rw [hk_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      apply hu l; rw [hl_eq, absConvexHull_eq_convexHull_balancedHull]
      exact subset_convexHull ℂ _ (mem_balancedHull_iff.mpr
        ⟨c⁻¹, (norm_inv c).symm ▸ inv_le_one_of_one_le₀ hc.le, ⟨u k, ⟨k, hkl, rfl⟩, rfl⟩⟩)
  have ha1 : a 1 = 0 := by
    rw [ha0, zero_smul, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right (hne l)
  intro i; fin_cases i <;> assumption
/-- Any two distinct vertices of an essential vertex system are linearly independent over `ℂ`. -/
theorem linearIndependent_pair_of_isEssentialVertexSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {u : Fin N → X} (hu : IsEssentialVertexSystem u)
    {k l : Fin N} (hkl : k ≠ l) : LinearIndependent ℂ ![u k, u l] :=
  linearIndependent_pair_of_notMem_absConvexHull hu.2 hkl

/-! ### Adjoint complex polytope spaces and finite-dimensional duality -/
/-- A finite family `f : Fin N → StrongDual ℂ X` is a **facet system** for `X` if
`‖x‖ = max_j ‖f j x‖` for all `x : X`. -/
@[expose] def IsFacetSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] {N : ℕ}
    (f : Fin N → StrongDual ℂ X) : Prop :=
  (∀ j x, ‖f j x‖ ≤ ‖x‖) ∧ ∀ x : X, ∃ j : Fin N, ‖x‖ ≤ ‖f j x‖
theorem isFacetSystem_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] {N : ℕ}
    (f : Fin N → StrongDual ℂ X) :
    IsFacetSystem f = ((∀ j x, ‖f j x‖ ≤ ‖x‖) ∧ ∀ x : X, ∃ j : Fin N, ‖x‖ ≤ ‖f j x‖) := rfl
@[simp] theorem isFacetSystem_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} :
    IsFacetSystem f ↔ (∀ j x, ‖f j x‖ ≤ ‖x‖) ∧ ∀ x : X, ∃ j : Fin N, ‖x‖ ≤ ‖f j x‖ := Iff.rfl
theorem IsFacetSystem.norm_le_one {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f) (j : Fin N) : ‖f j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using hf.1 j x
theorem IsFacetSystem.nonempty_fin {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f) : Nonempty (Fin N) :=
  let ⟨j, _⟩ := hf.2 0; ⟨j⟩
theorem IsFacetSystem.pos {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f) : 0 < N :=
  Fin.pos_iff_nonempty.mpr hf.nonempty_fin
theorem IsFacetSystem.exists_norm_eq {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f) (x : X) :
    ∃ j : Fin N, ‖f j x‖ = ‖x‖ :=
  let ⟨j, hj⟩ := hf.2 x; ⟨j, le_antisymm (hf.1 j x) hj⟩
theorem IsFacetSystem.norm_eq_sup' {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f) (x : X) :
    ‖x‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hf.nonempty_fin) fun j ↦ ‖f j x‖ :=
  let ⟨j₀, hj₀⟩ := hf.2 x
  le_antisymm (hj₀.trans (Finset.le_sup' (fun j ↦ ‖f j x‖) (Finset.mem_univ j₀)))
    (Finset.sup'_le _ _ fun j _ ↦ hf.1 j x)
theorem IsFacetSystem.iSup_norm_eq {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f) (x : X) :
    ‖x‖ = ⨆ j : Fin N, ‖f j x‖ := by
  have : Nonempty (Fin N) := hf.nonempty_fin; obtain ⟨j₀, hj₀⟩ := hf.2 x
  exact le_antisymm (hj₀.trans (le_ciSup (Finite.bddAbove_range fun j ↦ ‖f j x‖) j₀))
    (ciSup_le fun j ↦ hf.1 j x)
/-- A facet system `f` is **essential** if no `f k` lies in `absconv {f j : j ≠ k}`. -/
@[expose] def IsEssentialFacetSystem {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} (f : Fin N → StrongDual ℂ X) : Prop :=
  IsFacetSystem f ∧ ∀ k : Fin N, f k ∉ absConvexHull ℂ (f '' {j : Fin N | j ≠ k})
theorem isEssentialFacetSystem_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} (f : Fin N → StrongDual ℂ X) : IsEssentialFacetSystem f =
      (IsFacetSystem f ∧ ∀ k : Fin N, f k ∉ absConvexHull ℂ (f '' {j : Fin N | j ≠ k})) := rfl
@[simp] theorem isEssentialFacetSystem_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {f : Fin N → StrongDual ℂ X} : IsEssentialFacetSystem f ↔
      IsFacetSystem f ∧ ∀ k : Fin N, f k ∉ absConvexHull ℂ (f '' {j : Fin N | j ≠ k}) := Iff.rfl
theorem IsEssentialFacetSystem.isFacetSystem {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsEssentialFacetSystem f) :
    IsFacetSystem f := hf.1
theorem IsEssentialFacetSystem.ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsEssentialFacetSystem f)
    (k : Fin N) : f k ≠ 0 := by
  intro hk0
  rcases le_or_gt N 1 with hN1 | hN2
  · have hNpos : 0 < N := hf.isFacetSystem.pos
    obtain ⟨x, hx⟩ := exists_ne (0 : X); obtain ⟨j, hj⟩ := hf.isFacetSystem.2 x
    rw [show j = k from Fin.ext (by omega), hk0] at hj
    simp only [zero_apply, norm_zero, norm_le_zero_iff] at hj
    exact hx hj
  · obtain ⟨j, hj⟩ := exists_fin_ne hN2 k
    have hne : Nonempty (f '' {i : Fin N | i ≠ k}) := ⟨⟨f j, ⟨j, hj, rfl⟩⟩⟩
    exact hf.2 k (hk0.symm ▸ (zero_mem_absConvexHull (s := f '' {i : Fin N | i ≠ k})))
/-- `X` is an **adjoint complex polytope space** if it admits an essential facet system. -/
@[expose] def IsAdjointComplexPolytope (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] : Prop := ∃ (N : ℕ) (f : Fin N → StrongDual ℂ X), IsEssentialFacetSystem f
theorem isAdjointComplexPolytope_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    IsAdjointComplexPolytope X =
      (∃ (N : ℕ) (f : Fin N → StrongDual ℂ X), IsEssentialFacetSystem f) := rfl
@[simp] theorem isAdjointComplexPolytope_iff (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] : IsAdjointComplexPolytope X ↔
      ∃ (N : ℕ) (f : Fin N → StrongDual ℂ X), IsEssentialFacetSystem f := Iff.rfl

/-- Any facet system contains an essential facet subsystem, so `IsAdjointComplexPolytope` is
equivalent to admitting a finite facet system. -/
theorem isAdjointComplexPolytope_iff_exists_fin_facetSystem (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    IsAdjointComplexPolytope X ↔ ∃ (N : ℕ) (f : Fin N → StrongDual ℂ X), IsFacetSystem f := by
  refine ⟨fun ⟨N, f, hf⟩ ↦ ⟨N, f, hf.isFacetSystem⟩, ?_⟩
  rintro ⟨N, f, hf⟩
  induction N using Nat.strong_induction_on with | _ N ih =>
  by_cases hess : ∀ k : Fin N, f k ∉ absConvexHull ℂ (f '' {j : Fin N | j ≠ k})
  · exact ⟨N, f, hf, hess⟩
  · push Not at hess; obtain ⟨k, hk⟩ := hess
    obtain ⟨n, hn⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos hf.pos).symm⟩
    subst hn
    let f' : Fin n → StrongDual ℂ X := f ∘ k.succAbove
    have himg : Set.range f' = f '' {j : Fin (n + 1) | j ≠ k} := by
      rw [Set.range_comp, Fin.range_succAbove]; ext; simp
    have hf' : IsFacetSystem f' := by
      refine ⟨fun j x ↦ hf.1 _ x, fun x ↦ ?_⟩
      obtain ⟨j₀, hj₀⟩ := hf.2 x
      rcases eq_or_ne j₀ k with rfl | hj₀k
      · have hne : ({j : Fin (n + 1) | j ≠ j₀} : Set (Fin (n + 1))).Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; simp [hem] at hk
        have : Nonempty (Fin n) :=
          let ⟨j, hj⟩ := hne; let ⟨i, _⟩ := Fin.exists_succAbove_eq hj; ⟨i⟩
        obtain ⟨a, ha_sum, ha_eq⟩ :=
          (mem_absConvexHull_range_iff_of_nonempty f' (f j₀)).mp (himg ▸ hk)
        obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖f' i x‖)
        refine ⟨i₀, hj₀.trans ?_⟩
        calc ‖f j₀ x‖ = ‖∑ i : Fin n, a i * f' i x‖ := by simp [ha_eq]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖f' i x‖ :=
            norm_sum_mul_le_sup'_of_sum_norm_le_one ha_sum
          _ = ‖f' i₀ x‖ := hi₀
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj₀k; exact ⟨i, hj₀⟩
    exact ih n (Nat.lt_succ_self n) f' hf'

private noncomputable def strongDualEquivDual (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] : StrongDual ℂ X ≃ₗ[ℂ] Module.Dual ℂ X where
  toFun := ContinuousLinearMap.toLinearMap; invFun := LinearMap.toContinuousLinearMap
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := ContinuousLinearMap.ext fun _ ↦ rfl; right_inv _ := rfl
private lemma finrank_strongDual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] : Module.finrank ℂ (StrongDual ℂ X) = Module.finrank ℂ X := by
  rw [(strongDualEquivDual X).finrank_eq, Subspace.dual_finrank_eq]
private noncomputable def evalDoubleDualEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] : X ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ X) :=
  let inc : X →ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ X) := NormedSpace.inclusionInDoubleDualLi ℂ
  have : FiniteDimensional ℂ (StrongDual ℂ X) := (strongDualEquivDual X).symm.finiteDimensional
  have : FiniteDimensional ℂ (StrongDual ℂ (StrongDual ℂ X)) :=
    (strongDualEquivDual (StrongDual ℂ X)).symm.finiteDimensional
  inc.toLinearIsometryEquiv (by rw [finrank_strongDual, finrank_strongDual])

/-- In finite dimension, `f` is a vertex system in `StrongDual ℂ X` iff `f` is a facet system. -/
theorem isVertexSystem_dual_iff_isFacetSystem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] {N : ℕ} (f : Fin N → StrongDual ℂ X) :
    IsVertexSystem f ↔ IsFacetSystem f := by
  constructor
  · intro hf
    refine ⟨fun j x ↦ (f j).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_le_one_of_isVertexSystem hf j)), fun x ↦ ?_⟩
    by_cases hx : x = 0
    · obtain ⟨j⟩ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hf.pos; exact ⟨j, by simp [hx]⟩
    · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
      have hg_mem : g ∈ absConvexHull ℂ (Set.range f) := by
        rw [← isVertexSystem_iff.mp hf]; simp [Metric.mem_closedBall, dist_zero_right, hg_norm]
      obtain ⟨a, ha_sum, ha_eq⟩ := (mem_absConvexHull_range_iff hf.pos f g).mp hg_mem
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hf.pos
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖f j x‖)
      refine ⟨j₀, ?_⟩
      calc ‖x‖ = ‖g x‖ := by simp [hg_val]
        _ = ‖∑ j, a j * f j x‖ := by simp [ha_eq]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖f j x‖ :=
          norm_sum_mul_le_sup'_of_sum_norm_le_one ha_sum
        _ = ‖f j₀ x‖ := hj₀
  · intro hf
    rw [isVertexSystem_iff]
    let K : Set (StrongDual ℂ X) := absConvexHull ℂ (Set.range f)
    refine Subset.antisymm (fun g hg ↦ ?_) (absConvexHull_min
      (by rintro _ ⟨j, rfl⟩; exact mem_closedBall_zero_iff.mpr (hf.norm_le_one j))
      ⟨balanced_closedBall_zero, convex_complex_iff_real.mpr (convex_closedBall 0 1)⟩)
    by_contra hgK
    obtain ⟨Φr, u, hu_lt, hu_gt⟩ := geometric_hahn_banach_closed_point
      (convex_complex_iff_real.mp convex_absConvexHull)
      (isCompact_absConvexHull_range f).isClosed hgK
    have : FiniteDimensional ℂ (StrongDual ℂ X) := (strongDualEquivDual X).symm.finiteDimensional
    let Φ₀ : StrongDual ℂ X →ₗ[ℂ] ℂ :=
      { toFun := fun a ↦ (Φr a : ℂ) - Complex.I * (Φr (Complex.I • a) : ℂ)
        map_add' := fun a b ↦ by simp [map_add]; ring
        map_smul' := fun c a ↦ by
          have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
          have h1 : c • a = c.re • a + c.im • (Complex.I • a) := by
            conv_lhs => rw [hc]
            rw [add_smul (c.re : ℂ) ((c.im : ℂ) * Complex.I) a, mul_smul]; rfl
          have h2 : Complex.I • (c • a) = (-c.im) • a + c.re • (Complex.I • a) := by
            rw [h1, smul_add, smul_comm Complex.I c.re a,
              smul_comm Complex.I c.im (Complex.I • a), ← mul_smul, Complex.I_mul_I,
              neg_one_smul ℂ a, smul_neg, ← neg_smul, add_comm]
          rw [h2, h1]
          simp only [RingHom.id_apply, smul_eq_mul, map_add, map_smul,
            Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
          conv_rhs => rw [hc]
          linear_combination ((c.im : ℂ) * (Φr (Complex.I • a) : ℂ)) * Complex.I_sq }
    let Φ : StrongDual ℂ (StrongDual ℂ X) := Φ₀.toContinuousLinearMap
    let x : X := (evalDoubleDualEquiv X).symm Φ
    have hΦ (a : StrongDual ℂ X) : Φ a = a x :=
      congrArg (fun Ψ : StrongDual ℂ (StrongDual ℂ X) ↦ Ψ a)
        ((evalDoubleDualEquiv X).apply_symm_apply Φ).symm
    have hΦ_re (a : StrongDual ℂ X) : (a x).re = Φr a := by simp [← hΦ a, Φ, Φ₀]
    have hf_lt (j : Fin N) : ‖f j x‖ < u := by
      obtain ⟨ζ, hζ_norm, hζ_val⟩ := exists_unit_smul_eq_norm (f j x)
      have hζf : ζ • f j ∈ K := balanced_absConvexHull ζ hζ_norm
        (smul_mem_smul_set (subset_absConvexHull (mem_range_self j)))
      calc ‖f j x‖ = ((ζ • f j) x).re := by simp [hζ_val]
        _ = Φr (ζ • f j) := hΦ_re _
        _ < u := hu_lt _ hζf
    have hgx : Φr g ≤ ‖x‖ := by
      rw [← hΦ_re g]; exact (Complex.re_le_norm (g x)).trans ((g.le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp hg)))
    obtain ⟨j, hj⟩ := hf.2 x; linarith [hf_lt j, hu_gt.trans_le hgx]

/-- In finite dimension, `X` is an adjoint complex polytope space iff `StrongDual ℂ X` is a
complex polytope space. -/
theorem isAdjointComplexPolytope_iff_isComplexPolytope_dual (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] :
    IsAdjointComplexPolytope X ↔ IsComplexPolytope (StrongDual ℂ X) := by
  simp only [isAdjointComplexPolytope_iff, isComplexPolytope_iff, isEssentialFacetSystem_iff,
    isEssentialVertexSystem_iff, isVertexSystem_dual_iff_isFacetSystem]

/-! ### Canonical sequence-space and 1-dimensional instances -/
private lemma notMem_absConvexHull_image_finOne_ne {X : Type*} [AddCommGroup X] [Module ℂ X]
    (u : Fin 1 → X) (k : Fin 1) : u k ∉ absConvexHull ℂ (u '' {j : Fin 1 | j ≠ k}) := by
  rw [show {j : Fin 1 | j ≠ k} = ∅ by ext j; simp [Fin.eq_zero j, Fin.eq_zero k],
    Set.image_empty, absConvexHull_empty]; exact id

/-- The canonical unit basis is an essential vertex system for `ℓ₁^n` (`1 ≤ n`). -/
theorem isEssentialVertexSystem_piLp_one {n : ℕ} (hn : 1 ≤ n) :
    IsEssentialVertexSystem (PiLp.basisFun 1 ℂ (Fin n) : Fin n → PiLp 1 (fun _ : Fin n ↦ ℂ)) := by
  let u : Fin n → PiLp 1 (fun _ : Fin n ↦ ℂ) := PiLp.basisFun 1 ℂ (Fin n)
  have hnorm (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) : ‖x‖ = ∑ j : Fin n, ‖x j‖ := by
    rw [PiLp.norm_eq_sum (by norm_num)]; simp
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [isVertexSystem_iff]; ext x
    rw [mem_closedBall_zero_iff, hnorm x, mem_absConvexHull_range_iff hn u x]
    refine ⟨fun hx ↦ ⟨fun j ↦ x j, hx, ((PiLp.basisFun 1 ℂ (Fin n)).sum_repr x).symm⟩, ?_⟩
    rintro ⟨a, ha_sum, rfl⟩
    calc ∑ j, ‖(∑ i : Fin n, a i • u i) j‖ = ∑ j, ‖a j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [WithLp.ofLp_sum, Finset.sum_apply,
            Finset.sum_eq_single j (fun i _ hij ↦ by simp [u, PiLp.basisFun_apply, hij.symm])
              (fun h ↦ absurd (Finset.mem_univ j) h)]
          simp [u, PiLp.basisFun_apply]
      _ ≤ 1 := ha_sum
  · let kerK : Set (PiLp 1 (fun _ : Fin n ↦ ℂ)) := {v | v k = 0}
    have hsub : u '' {j : Fin n | j ≠ k} ⊆ kerK := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [kerK, mem_ofPred_eq, u, PiLp.basisFun_apply, PiLp.single_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h.symm hj
    have hkerK : AbsConvex ℂ kerK :=
      ⟨by rintro c _ _ ⟨v, hv, rfl⟩; simp only [kerK, mem_ofPred_eq] at hv ⊢; simp [hv],
        fun v₁ hv₁ v₂ hv₂ p q _ _ _ ↦ by
          simp only [kerK, mem_ofPred_eq] at hv₁ hv₂ ⊢; simp [hv₁, hv₂]⟩
    have hmem : (u k).ofLp k = 0 := absConvexHull_min hsub hkerK hk
    simp [u, PiLp.basisFun_apply] at hmem

/-- `PiLp 1 (fun _ : Fin n ↦ ℂ)` (`ℓ₁^n`) is a complex polytope space for every `n : ℕ`. -/
theorem isComplexPolytope_piLp_one (n : ℕ) : IsComplexPolytope (PiLp 1 (fun _ : Fin n ↦ ℂ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, fun _ ↦ 0, ?_, notMem_absConvexHull_image_finOne_ne _⟩
    rw [isVertexSystem_iff]; ext x; rw [Subsingleton.elim x 0]
    have : Nonempty (Set.range (fun _ : Fin 1 ↦ (0 : PiLp 1 (fun _ : Fin 0 ↦ ℂ)))) := ⟨0, 0, rfl⟩
    exact ⟨fun _ ↦ zero_mem_absConvexHull, fun _ ↦ mem_closedBall_self zero_le_one⟩
  · exact ⟨n, PiLp.basisFun 1 ℂ (Fin n),
      isEssentialVertexSystem_piLp_one (Nat.pos_of_ne_zero hn0)⟩

/-- Coordinate projections form an essential facet system for `Fin n → ℂ` (`ℓ_∞^n`, `1 ≤ n`). -/
theorem isEssentialFacetSystem_pi {n : ℕ} (hn : 1 ≤ n) :
    IsEssentialFacetSystem (fun j : Fin n ↦ ContinuousLinearMap.proj (R := ℂ) j) := by
  let f : Fin n → StrongDual ℂ (Fin n → ℂ) := fun j ↦ ContinuousLinearMap.proj (R := ℂ) j
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨⟨fun j x ↦ norm_le_pi_norm x j, fun x ↦ ?_⟩, fun k hk ↦ ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖x j‖)
    refine ⟨j, (pi_norm_le_iff_of_nonneg (norm_nonneg (f j x))).mpr fun i ↦ ?_⟩
    exact (Finset.le_sup' (fun k : Fin n ↦ ‖x k‖) (Finset.mem_univ i)).trans hj.le
  · let ek : Fin n → ℂ := Pi.single k 1
    let kerK : Set (StrongDual ℂ (Fin n → ℂ)) := {g | g ek = 0}
    have hsub : f '' {j : Fin n | j ≠ k} ⊆ kerK := by
      rintro _ ⟨j, hj, rfl⟩
      simp [kerK, f, ek, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hj]
    have hkerK : AbsConvex ℂ kerK :=
      ⟨by rintro c _ _ ⟨g, hg, rfl⟩; simp only [kerK, mem_ofPred_eq] at hg ⊢; simp [hg],
        fun g₁ hg₁ g₂ hg₂ p q _ _ _ ↦ by
          simp only [kerK, mem_ofPred_eq] at hg₁ hg₂ ⊢; simp [hg₁, hg₂]⟩
    have hmem : f k ek = 0 := absConvexHull_min hsub hkerK hk
    simp [f, ek, ContinuousLinearMap.proj_apply] at hmem

/-- `Fin n → ℂ` (`ℓ_∞^n`) is an adjoint complex polytope space for every `n : ℕ`. -/
theorem isAdjointComplexPolytope_pi (n : ℕ) : IsAdjointComplexPolytope (Fin n → ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · let f₀ : Fin 1 → StrongDual ℂ (Fin 0 → ℂ) := fun _ ↦ 0
    refine ⟨1, f₀, ⟨fun _ x ↦ ?_, fun x ↦ ⟨0, ?_⟩⟩, notMem_absConvexHull_image_finOne_ne f₀⟩
    · rw [Subsingleton.elim x 0]; simp [f₀]
    · rw [Subsingleton.elim x 0]; simp [f₀]
  · exact ⟨n, fun j ↦ ContinuousLinearMap.proj (R := ℂ) j,
      isEssentialFacetSystem_pi (Nat.pos_of_ne_zero hn0)⟩

/-- `ℂ` is a complex polytope space. -/
theorem isComplexPolytope_complex : IsComplexPolytope ℂ := by
  refine ⟨1, fun _ ↦ (1 : ℂ), ?_, notMem_absConvexHull_image_finOne_ne _⟩
  rw [isVertexSystem_iff]; ext z
  rw [mem_closedBall_zero_iff, mem_absConvexHull_range_iff one_pos]
  exact ⟨fun hz ↦ ⟨fun _ ↦ z, by simpa using hz, by simp [Finset.univ_unique]⟩,
    fun ⟨a, ha, hz⟩ ↦ by rw [hz]; simpa [Finset.univ_unique] using ha⟩

/-- `ℂ` is an adjoint complex polytope space. -/
theorem isAdjointComplexPolytope_complex : IsAdjointComplexPolytope ℂ :=
  ⟨1, fun _ ↦ ContinuousLinearMap.id ℂ ℂ, ⟨fun _ z ↦ by simp, fun z ↦ ⟨0, by simp⟩⟩,
    notMem_absConvexHull_image_finOne_ne _⟩

/-! ### Section 2 lemmas and main theorem -/
private lemma slope_cross_pos {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h1 : a₁ ^ 2 + b₁ ^ 2 = 1) (h2 : a₂ ^ 2 + b₂ ^ 2 = 1) (hb : b₁ < b₂)
    (hnot : a₂ = 0 → b₂ < 0) : 0 < b₂ * a₁ - a₂ * b₁ := by
  have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ (by
    rintro rfl; have := hnot rfl; nlinarith [sq_nonneg a₁])
  have hprod : (b₂ * a₁ - a₂ * b₁) * (b₂ * a₁ + a₂ * b₁) = b₂ ^ 2 - b₁ ^ 2 := by
    have ha1 : a₁ ^ 2 = 1 - b₁ ^ 2 := by linarith
    have ha2 : a₂ ^ 2 = 1 - b₂ ^ 2 := by linarith
    calc (b₂ * a₁ - a₂ * b₁) * (b₂ * a₁ + a₂ * b₁) = b₂ ^ 2 * a₁ ^ 2 - a₂ ^ 2 * b₁ ^ 2 := by ring
      _ = b₂ ^ 2 * (1 - b₁ ^ 2) - (1 - b₂ ^ 2) * b₁ ^ 2 := by rw [ha1, ha2]
      _ = b₂ ^ 2 - b₁ ^ 2 := by ring
  rcases lt_trichotomy b₁ 0 with hb₁_neg | rfl | hb₁_pos
  · rcases le_or_gt 0 b₂ with hb₂_nn | hb₂_neg
    · have := mul_nonneg hb₂_nn ha₁; have := mul_neg_of_pos_of_neg ha₂_pos hb₁_neg; linarith
    · have := mul_nonpos_of_nonpos_of_nonneg hb₂_neg.le ha₁
      have := mul_neg_of_pos_of_neg ha₂_pos hb₁_neg; nlinarith
  · have : 0 < a₁ := by nlinarith
    nlinarith
  · have := mul_nonneg (hb₁_pos.trans hb).le ha₁; have := mul_pos ha₂_pos hb₁_pos; nlinarith

/-- **Lemma 2.1 (`lemcomplex`)**: For any pairwise distinct complex numbers `x₀, ..., x_{m-1}`
(`m ≥ 2`) and `ε > 0`, there exist `t ∈ ℂ` with `0 < ‖t‖ < ε` and indices `k < l` such that
`‖t * x k + 1‖ = ‖t * x l + 1‖ > ‖t * x j + 1‖` for all `j ≠ k, l`. -/
theorem lemcomplex {m : ℕ} (hm : 2 ≤ m) {x : Fin m → ℂ} (hx : Function.Injective x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℂ) (k l : Fin m), k < l ∧ 0 < ‖t‖ ∧ ‖t‖ < ε ∧
      ‖t * x k + 1‖ = ‖t * x l + 1‖ ∧ ∀ j, j ≠ k → j ≠ l → ‖t * x j + 1‖ < ‖t * x k + 1‖ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  let minRe : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ (x j).re
  let S₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ (x j).re = minRe
  have hS₁ : S₁.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin m ↦ (x j).re)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  obtain ⟨k, hkS₁, hkmax⟩ := S₁.exists_max_image (fun j ↦ (x j).im) hS₁
  have hk_re_le (j : Fin m) : (x k).re ≤ (x j).re :=
    (Finset.mem_filter.mp hkS₁).2 ▸ Finset.inf'_le _ (Finset.mem_univ j)
  have hk_im_neg {j : Fin m} (hjk : j ≠ k) (hre : (x j - x k).re = 0) : (x j - x k).im < 0 := by
    have hre' : (x j).re = (x k).re := sub_eq_zero.mp (by simpa using hre)
    have hjS₁ : j ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      hre'.trans (Finset.mem_filter.mp hkS₁).2⟩
    rw [Complex.sub_im]
    exact sub_neg.mpr (lt_of_le_of_ne (hkmax j hjS₁) fun h ↦ hjk (hx (Complex.ext hre' h)))
  let S₂ : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≠ k
  have hS₂ : S₂.Nonempty :=
    let ⟨j, hj⟩ := exists_fin_ne hm k; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let slope : Fin m → ℝ := fun j ↦ (x j - x k).im / ‖x j - x k‖
  let maxSlope : ℝ := S₂.sup' hS₂ slope
  let S₃ : Finset (Fin m) := S₂.filter fun j ↦ slope j = maxSlope
  have hS₃ : S₃.Nonempty := by
    obtain ⟨j, hjS₂, hj⟩ := S₂.exists_mem_eq_sup' hS₂ slope
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS₂, hj.symm⟩⟩
  obtain ⟨l, hlS₃, hlmax⟩ := S₃.exists_max_image (fun j ↦ ‖x j - x k‖) hS₃
  have hlk : l ≠ k := (Finset.mem_filter.mp (Finset.mem_filter.mp hlS₃).1).2
  let d : ℂ := x l - x k
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h ↦ hlk (hx h)
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hl_slope : slope l = maxSlope := (Finset.mem_filter.mp hlS₃).2
  have hunit_sq (w : ℂ) (hw : w ≠ 0) : (w.re / ‖w‖) ^ 2 + (w.im / ‖w‖) ^ 2 = 1 := by
    have hnsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq w
    rw [div_pow, div_pow, ← add_div, hnsq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))]
  let cross : Fin m → ℝ := fun j ↦ d.im * (x j - x k).re - d.re * (x j - x k).im
  let needR : Fin m → ℝ := fun j ↦
    if 0 < cross j then (‖d / 2 - (x j - x k)‖ ^ 2 - ‖d / 2‖ ^ 2 + 1) / (2 * cross j) else 0
  let R : ℝ := max (max (Finset.univ.sup' Finset.univ_nonempty needR)
    ((1 / ε + ‖x k + d / 2‖ + 1) / ‖d‖)) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let z : ℂ := x k + d / 2 - (R : ℂ) * Complex.I * d
  have hnorm_zk : ‖z - x k‖ ^ 2 = (1 / 4 + R ^ 2) * (d.re ^ 2 + d.im ^ 2) := by
    rw [show z - x k = (1 / 2 - (R : ℂ) * Complex.I) * d by dsimp [z]; ring, norm_mul, mul_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; simp; ring
  have hnorm_zl : ‖z - x l‖ ^ 2 = (1 / 4 + R ^ 2) * (d.re ^ 2 + d.im ^ 2) := by
    rw [show z - x l = (-1 / 2 - (R : ℂ) * Complex.I) * d by dsimp [z, d]; ring,
      norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]; simp; ring
  have hz_eq_kl : ‖z - x k‖ = ‖z - x l‖ := by
    nlinarith [hnorm_zk.trans hnorm_zl.symm, norm_nonneg (z - x k), norm_nonneg (z - x l)]
  have hz_lt (j : Fin m) (hjk : j ≠ k) (hjl : j ≠ l) : ‖z - x j‖ < ‖z - x k‖ := by
    have hjS₂ : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
    have hj_ne : x j - x k ≠ 0 := sub_ne_zero.mpr fun h ↦ hjk (hx h)
    have hj_norm : 0 < ‖x j - x k‖ := norm_pos_iff.mpr hj_ne
    let u : ℂ := x j - x k
    have hdiff_sq :
        ‖z - x j‖ ^ 2 - ‖z - x k‖ ^ 2 = ‖d / 2 - u‖ ^ 2 - ‖d / 2‖ ^ 2 - 2 * R * cross j := by
      have hd2 : ‖d / 2‖ ^ 2 = (1 / 4 : ℝ) * (d.re ^ 2 + d.im ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [show z - x j = (d / 2 - u) - (R : ℂ) * Complex.I * d by dsimp [z, u]; ring, hnorm_zk,
        hd2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]; dsimp [cross, u]; simp; ring
    have hquad_neg : ‖d / 2 - u‖ ^ 2 - ‖d / 2‖ ^ 2 - 2 * R * cross j < 0 := by
      have hle_s : slope j ≤ slope l := hl_slope ▸ Finset.le_sup' slope hjS₂
      have hu_re : 0 ≤ u.re := sub_nonneg.mpr (hk_re_le j)
      have hd_re : 0 ≤ d.re := sub_nonneg.mpr (hk_re_le l)
      rcases lt_or_eq_of_le hle_s with hlt_s | heq_s
      · have hcross_div := slope_cross_pos (div_nonneg hu_re hj_norm.le)
          (div_nonneg hd_re hd_norm.le) (hunit_sq u hj_ne) (hunit_sq d hd_ne) hlt_s
          (fun hre0 ↦ div_neg_of_neg_of_pos
            (hk_im_neg hlk ((div_eq_zero_iff.mp hre0).resolve_right hd_norm.ne')) hd_norm)
        have hcross_pos : 0 < cross j := by
          have hmul := mul_pos hcross_div (mul_pos hd_norm hj_norm)
          have hid : (d.im / ‖d‖ * (u.re / ‖u‖) - d.re / ‖d‖ * (u.im / ‖u‖)) * (‖d‖ * ‖u‖) =
              cross j := by dsimp [cross, u]; field_simp [hd_norm.ne', hj_norm.ne']
          linarith
        have hdiv : (‖d / 2 - u‖ ^ 2 - ‖d / 2‖ ^ 2 + 1) / (2 * cross j) ≤ R := by
          have hleR : needR j ≤ R := (Finset.le_sup' needR (Finset.mem_univ j)).trans
            ((le_max_left _ _).trans (le_max_left _ _))
          simpa [needR, hcross_pos] using hleR
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * cross j)).mp hdiv]
      · have hnorm_le := hlmax j (Finset.mem_filter.mpr ⟨hjS₂, heq_s.trans hl_slope⟩)
        have him_eq : u.im / ‖u‖ = d.im / ‖d‖ := heq_s
        have hre_eq : u.re / ‖u‖ = d.re / ‖d‖ := by
          have hu1 := hunit_sq u hj_ne; have hd1 := hunit_sq d hd_ne
          have hsq : (u.re / ‖u‖) ^ 2 = (d.re / ‖d‖) ^ 2 := by rw [him_eq] at hu1; linarith
          have hnn1 : 0 ≤ u.re / ‖u‖ := div_nonneg hu_re hj_norm.le
          have hnn2 : 0 ≤ d.re / ‖d‖ := div_nonneg hd_re hd_norm.le
          nlinarith
        let c : ℝ := ‖u‖ / ‖d‖
        have hdir : u = (c : ℂ) * d := by
          apply Complex.ext
          · have h1 : u.re * ‖d‖ = ‖u‖ * d.re := by
              have := congrArg (· * (‖u‖ * ‖d‖)) hre_eq
              rw [← mul_assoc, div_mul_cancel₀ _ hj_norm.ne', mul_comm ‖u‖ ‖d‖,
                ← mul_assoc, div_mul_cancel₀ _ hd_norm.ne'] at this
              linarith
            dsimp [c]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [div_mul_eq_mul_div, eq_div_iff hd_norm.ne']; exact h1
          · have h1 : u.im * ‖d‖ = ‖u‖ * d.im := by
              have := congrArg (· * (‖u‖ * ‖d‖)) him_eq
              rw [← mul_assoc, div_mul_cancel₀ _ hj_norm.ne', mul_comm ‖u‖ ‖d‖,
                ← mul_assoc, div_mul_cancel₀ _ hd_norm.ne'] at this
              linarith
            dsimp [c]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rw [div_mul_eq_mul_div, eq_div_iff hd_norm.ne']; exact h1
        have hc_pos : 0 < c := div_pos hj_norm hd_norm
        have hc_lt : c < 1 := lt_of_le_of_ne ((div_le_one hd_norm).mpr hnorm_le) fun hc1 ↦
          hjl (hx (by
            have hux : x j - x k = x l - x k := by
              change u = d; rw [hdir, hc1, Complex.ofReal_one, one_mul]
            linear_combination hux))
        have hcross0 : cross j = 0 := by
          change d.im * u.re - d.re * u.im = 0; rw [hdir]; simp; ring
        have hdiff_c : ‖d / 2 - u‖ ^ 2 - ‖d / 2‖ ^ 2 = c * (c - 1) * ‖d‖ ^ 2 := by
          rw [show d / 2 - u = ((1 / 2 - c : ℝ) : ℂ) * d by rw [hdir]; push_cast; ring, norm_mul,
            mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_div]; simp; ring
        rw [hcross0, hdiff_c]
        have hneg : c * (c - 1) * ‖d‖ ^ 2 < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr hc_lt))
            (pow_pos hd_norm 2)
        linarith
    nlinarith [norm_nonneg (z - x j), norm_nonneg (z - x k)]
  have hz_big : 1 / ε < ‖z‖ := by
    have hmul : 1 / ε + ‖x k + d / 2‖ + 1 ≤ R * ‖d‖ :=
      (div_le_iff₀ hd_norm).mp ((le_max_right _ _).trans (le_max_left _ _))
    have hnorm_eq : ‖(x k + d / 2) - z‖ = R * ‖d‖ := by
      rw [show (x k + d / 2) - z = (R : ℂ) * Complex.I * d by dsimp [z]; ring, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_I, mul_one]
    linarith [norm_sub_le (x k + d / 2) z]
  have hz_pos : 0 < ‖z‖ := lt_trans (one_div_pos.mpr hε) hz_big
  let t : ℂ := -z⁻¹
  have ht_pos : 0 < ‖t‖ := by simp [t, inv_pos.mpr hz_pos]
  have ht_lt : ‖t‖ < ε := by
    rw [show ‖t‖ = ‖z‖⁻¹ by simp [t], inv_lt_comm₀ hz_pos hε]; simpa [one_div] using hz_big
  have ht_eq (j : Fin m) : ‖t * x j + 1‖ = ‖t‖ * ‖z - x j‖ := by
    rw [show t * x j + 1 = t * (x j - z) by
      dsimp [t]; field_simp [norm_ne_zero_iff.mp hz_pos.ne']; ring, norm_mul, norm_sub_rev]
  rcases lt_or_gt_of_ne hlk.symm with hkl | hlk'
  · exact ⟨t, k, l, hkl, ht_pos, ht_lt, by rw [ht_eq k, ht_eq l, hz_eq_kl], fun j hjk hjl ↦ by
      rw [ht_eq j, ht_eq k]; exact mul_lt_mul_of_pos_left (hz_lt j hjk hjl) ht_pos⟩
  · exact ⟨t, l, k, hlk', ht_pos, ht_lt, by rw [ht_eq l, ht_eq k, hz_eq_kl], fun j hjl hjk ↦ by
      rw [ht_eq j, ht_eq l, ← hz_eq_kl]; exact mul_lt_mul_of_pos_left (hz_lt j hjk hjl) ht_pos⟩

private lemma exists_strongDual_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {v₁ v₂ : X} (hli : LinearIndependent ℂ ![v₁, v₂]) (c₁ c₂ : ℂ) :
    ∃ f : StrongDual ℂ X, f v₁ = c₁ ∧ f v₂ = c₂ := by
  classical
  let b := Module.Basis.extend hli.linearIndepOn_id
  let i₁ : hli.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨v₁, hli.linearIndepOn_id.subset_extend _ ⟨(0 : Fin 2), rfl⟩⟩
  let i₂ : hli.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨v₂, hli.linearIndepOn_id.subset_extend _ ⟨(1 : Fin 2), rfl⟩⟩
  let f₀ : X →ₗ[ℂ] ℂ := b.constr ℂ fun i ↦ if i.1 = v₁ then c₁ else if i.1 = v₂ then c₂ else 0
  have hv_ne : v₁ ≠ v₂ := fun h ↦ Fin.zero_ne_one (hli.injective h)
  refine ⟨f₀.toContinuousLinearMap, ?_, ?_⟩
  · have hb1 : b i₁ = v₁ := Module.Basis.extend_apply_self hli.linearIndepOn_id i₁
    change f₀ v₁ = c₁
    rw [← hb1]; dsimp [f₀]; rw [Module.Basis.constr_basis]; dsimp [i₁]; simp
  · have hb2 : b i₂ = v₂ := Module.Basis.extend_apply_self hli.linearIndepOn_id i₂
    change f₀ v₂ = c₂
    rw [← hb2]; dsimp [f₀]; rw [Module.Basis.constr_basis]; dsimp [i₂]; simp [hv_ne.symm]

/-- Step 1 of `lemface`: generic functionals separate the moduli `‖g (u i)‖`. -/
private lemma exists_strongDual_inj_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {N : ℕ} {u : Fin N → X}
    (hess : ∀ k : Fin N, u k ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ k})) :
    ∃ g : StrongDual ℂ X, ∀ i j : Fin N, i ≠ j → ‖g (u i)‖ ≠ ‖g (u j)‖ := by
  classical
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let U : Fin N × Fin N → Set (StrongDual ℂ X) := fun p ↦ {φ | ‖φ (u p.1)‖ ≠ ‖φ (u p.2)‖}
  have hU_open (p : Fin N × Fin N) : IsOpen (U p) := isOpen_ne_fun
    ((ContinuousLinearMap.apply ℂ ℂ (u p.1)).continuous.norm)
    ((ContinuousLinearMap.apply ℂ ℂ (u p.2)).continuous.norm)
  have hU_dense (p : Fin N × Fin N) (hp : p ∈ pairs) : Dense (U p) := by
    rw [Metric.dense_iff]; intro φ₀ r hr
    obtain ⟨ψ, hψ1, hψ2⟩ := exists_strongDual_pair
      (linearIndependent_pair_of_notMem_absConvexHull hess (Finset.mem_filter.mp hp).2) 1 0
    have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hψ1
    let δ : ℝ := r / (2 * ‖ψ‖); have hδ_pos : 0 < δ := div_pos hr (by positivity)
    let c : ℂ := if φ₀ (u p.1) = 0 then (δ : ℂ) else (δ : ℂ) * (φ₀ (u p.1) / ‖φ₀ (u p.1)‖)
    have hc_norm : ‖c‖ = δ := by
      dsimp [c]; split_ifs with h0
      · simp [Real.norm_of_nonneg hδ_pos.le]
      · simp [Real.norm_of_nonneg hδ_pos.le, div_self (norm_ne_zero_iff.mpr h0)]
    by_cases heq : ‖φ₀ (u p.1)‖ = ‖φ₀ (u p.2)‖
    · refine ⟨φ₀ + c • ψ, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hc_norm]
        calc δ * ‖ψ‖ = r / 2 := by dsimp [δ]; field_simp [hψ_pos.ne']
          _ < r := half_lt_self hr
      · have hval1 : ‖(φ₀ + c • ψ) (u p.1)‖ = ‖φ₀ (u p.1)‖ + δ := by
          rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hψ1,
            mul_one]
          dsimp [c]; split_ifs with h0
          · simp [h0, Real.norm_of_nonneg hδ_pos.le]
          · have hfac : φ₀ (u p.1) + (δ : ℂ) * (φ₀ (u p.1) / ‖φ₀ (u p.1)‖) =
                ((‖φ₀ (u p.1)‖ + δ : ℝ) : ℂ) * (φ₀ (u p.1) / ‖φ₀ (u p.1)‖) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)]
            rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div,
              Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0), mul_one]
        simp only [U, mem_ofPred_eq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hψ2, mul_zero, add_zero] at *; linarith
    · exact ⟨φ₀, Metric.mem_ball_self hr, heq⟩
  have hdense : ∀ s : Finset (Fin N × Fin N), s ⊆ pairs → Dense (⋂ p ∈ s, U p) := by
    intro s hs; induction s using Finset.induction with
    | empty => simp [dense_univ]
    | insert p s _ ih =>
      simp only [Finset.set_biInter_insert]
      exact (hU_dense p (hs (Finset.mem_insert_self p s))).inter_of_isOpen_left
        (ih ((Finset.subset_insert p s).trans hs)) (hU_open p)
  obtain ⟨g, hg⟩ := (hdense pairs Finset.Subset.rfl).nonempty
  exact ⟨g, fun i j hij ↦
    Set.mem_iInter₂.mp hg (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩

/-- Step 2 of `lemface`: some `h : StrongDual ℂ X` satisfies `‖h (u j)‖ ≤ 1` for all `j` and
equals `1` on at least two vertices. -/
private lemma exists_strongDual_attains_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (hdim : 2 ≤ Module.finrank ℂ X) {N : ℕ} (hN2 : 2 ≤ N)
    {u : Fin N → X} (hspan : Submodule.span ℂ (Set.range u) = ⊤)
    (hess : ∀ k : Fin N, u k ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ k})) :
    ∃ h : StrongDual ℂ X, (∀ j, ‖h (u j)‖ ≤ 1) ∧
      ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ‖h (u j₁)‖ = 1 ∧ ‖h (u j₂)‖ = 1 := by
  classical
  let K : Set X := absConvexHull ℂ (Set.range u)
  have hK_conv : Convex ℝ K := convex_complex_iff_real.mp convex_absConvexHull
  have hK_comp : IsCompact K := isCompact_absConvexHull_range u
  have hK_int : (0 : X) ∈ interior K := by
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℂ (Set.range u)
    have htop : Submodule.span ℂ (Set.range ((↑) : t → X)) = ⊤ :=
      Subtype.range_val ▸ ht_span.trans hspan
    let b : Module.Basis t ℂ X := Module.Basis.mk ht_li htop.ge
    have : Finite t := (Set.finite_range u).subset ht_sub
    let : Fintype t := Fintype.ofFinite t
    have : Nonempty t := by
      by_contra hem; rw [not_nonempty_iff] at hem
      have h0 : Module.finrank ℂ X = 0 := by
        rw [← finrank_top ℂ X, ← htop, Subtype.range_val, Set.eq_empty_of_isEmpty t]; simp
      omega
    let Φ : X → ℝ := fun y ↦ ∑ i : t, ‖((Finsupp.lapply i).comp b.repr.toLinearMap) y‖
    have hΦ_cont : Continuous Φ := continuous_sum_finset _ _ fun i _ ↦
      ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional.norm
    have hsub_K : Φ ⁻¹' Set.Iio 1 ⊆ K := fun y hy ↦ absConvexHull_mono
      (by simpa [Subtype.range_val] using ht_sub)
      ((mem_absConvexHull_range_iff_of_nonempty ((↑) : t → X) y).mpr
        ⟨fun i ↦ b.repr y i, (Set.mem_Iio.mp hy).le,
          by calc y = ∑ i : t, (b.repr y i) • b i := (b.sum_repr y).symm
            _ = ∑ i : t, (b.repr y i) • (i : X) := Finset.sum_congr rfl fun i _ ↦ by simp [b]⟩)
    exact mem_interior.mpr ⟨Φ ⁻¹' Set.Iio 1, hsub_K, isOpen_Iio.preimage hΦ_cont, by simp [Φ]⟩
  let k₀ : Fin N := ⟨0, by omega⟩; let k₁ : Fin N := ⟨1, by omega⟩
  have hli₀₁ := linearIndependent_pair_of_notMem_absConvexHull hess
    (show k₀ ≠ k₁ by simp [k₀, k₁, Fin.ext_iff])
  obtain ⟨r_nat, hr_nat⟩ : ∃ r : Fin (N + 1),
      ∀ m : Fin N, u k₀ + ((r : ℝ) : ℂ) • u k₁ ∉ Submodule.span ℂ {u m} := by
    by_contra! hall; choose m_of hm_of using hall
    obtain ⟨r₁, r₂, hr₁₂, hmeq⟩ := Fintype.exists_ne_map_eq_of_card_lt m_of (by simp)
    have h1 : u k₀ + ((r₁ : ℝ) : ℂ) • u k₁ ∈ Submodule.span ℂ {u (m_of r₂)} := hmeq ▸ hm_of r₁
    have h2 : u k₀ + ((r₂ : ℝ) : ℂ) • u k₁ ∈ Submodule.span ℂ {u (m_of r₂)} := hm_of r₂
    have hne0 : ((r₁ : ℕ) : ℂ) - ((r₂ : ℕ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_injective.ne hr₁₂))
    have hu1 : u k₁ ∈ Submodule.span ℂ {u (m_of r₂)} := by
      have hsub := (Submodule.span ℂ {u (m_of r₂)}).sub_mem h1 h2
      rw [show (u k₀ + ((r₁ : ℝ) : ℂ) • u k₁) - (u k₀ + ((r₂ : ℝ) : ℂ) • u k₁) =
        (((r₁ : ℕ) : ℂ) - ((r₂ : ℕ) : ℂ)) • u k₁ by module] at hsub
      simpa [smul_smul, inv_mul_cancel₀ hne0] using
        (Submodule.span ℂ {u (m_of r₂)}).smul_mem (((r₁ : ℕ) : ℂ) - ((r₂ : ℕ) : ℂ))⁻¹ hsub
    have hu0 : u k₀ ∈ Submodule.span ℂ {u (m_of r₂)} := by
      simpa using (Submodule.span ℂ {u (m_of r₂)}).sub_mem h1
        ((Submodule.span ℂ {u (m_of r₂)}).smul_mem ((r₁ : ℕ) : ℂ) hu1)
    have hle1 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![u k₀, u k₁])) ≤ 1 :=
      (Submodule.finrank_mono (Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)).trans
        ((finrank_span_le_card ({u (m_of r₂)} : Set X)).trans (by simp))
    have heq2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![u k₀, u k₁])) = 2 := by
      rw [finrank_span_eq_card hli₀₁, Fintype.card_fin]
    omega
  let v : X := u k₀ + ((r_nat : ℝ) : ℂ) • u k₁
  have hv_ne : v ≠ 0 := fun h0 ↦ hr_nat k₀ (by change v ∈ _; rw [h0]; exact zero_mem _)
  let Sv : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : ℂ) • v ∈ K}
  have hSv_ne : Sv.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hK_int⟩
  have hSv_bdd : BddAbove Sv := by
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : X)).mp hK_comp.isBounded
    refine ⟨max M 0 / ‖v‖, fun t ⟨ht0, htK⟩ ↦ (le_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr ?_⟩
    have := mem_closedBall_zero_iff.mp (hM htK)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0] at this
    exact this.trans (le_max_left M 0)
  have hSv_closed : IsClosed Sv := isClosed_Ici.inter
    (hK_comp.isClosed.preimage (Complex.continuous_ofReal.smul continuous_const))
  let t₀ : ℝ := sSup Sv
  have ht₀_mem : t₀ ∈ Sv := hSv_closed.csSup_mem hSv_ne hSv_bdd
  have ht₀_pos : 0 < t₀ := by
    have hrn : (0 : ℝ) ≤ (r_nat : ℝ) := Nat.cast_nonneg (r_nat : ℕ)
    have hden : 0 < 1 + (r_nat : ℝ) := by linarith
    have hc_mem : ((1 / (1 + (r_nat : ℝ)) : ℝ) : ℂ) • v ∈ K := by
      have heq : ((1 / (1 + (r_nat : ℝ)) : ℝ) : ℂ) • v =
          ((1 / (1 + (r_nat : ℝ)) : ℝ) : ℂ) • u k₀ +
          (((r_nat : ℝ) / (1 + (r_nat : ℝ)) : ℝ) : ℂ) • u k₁ := by dsimp [v]; module
      exact heq ▸ hK_conv (subset_absConvexHull (mem_range_self k₀))
        (subset_absConvexHull (mem_range_self k₁)) (div_nonneg zero_le_one hden.le)
        (div_nonneg hrn hden.le) (by
          change 1 / (1 + (r_nat : ℝ)) + (r_nat : ℝ) / (1 + (r_nat : ℝ)) = 1
          rw [← add_div, div_self hden.ne'])
    exact lt_of_lt_of_le (div_pos zero_lt_one hden)
      (le_csSup hSv_bdd ⟨div_nonneg zero_le_one hden.le, hc_mem⟩)
  let x₀ : X := (t₀ : ℂ) • v
  have hx₀_not_int : x₀ ∉ interior K := fun hint ↦ by
    have hcont : Continuous fun t : ℝ ↦ (t : ℂ) • v :=
      Complex.continuous_ofReal.smul continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.continuousAt (x := t₀)).tendsto.eventually (mem_interior_iff_mem_nhds.mp hint))
    have hmem : t₀ + δ / 2 ∈ Sv := ⟨by linarith, hδ (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)⟩
    linarith [le_csSup hSv_bdd hmem]
  obtain ⟨φ, hφ_ne, hφ_max⟩ := RCLike.geometric_hahn_banach_of_nonempty_interior_point
    (𝕜 := ℂ) hK_conv hx₀_not_int ⟨0, hK_int⟩
  have hφ_x₀_pos : 0 < (φ x₀).re := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hK_int)
    obtain ⟨y, hy⟩ : ∃ y : X, φ y ≠ 0 := by
      by_contra! h0; exact hφ_ne (ContinuousLinearMap.ext h0)
    obtain ⟨ζ₀, hζ₀_norm, hζ₀_val⟩ := exists_unit_smul_eq_norm (φ y)
    let δ : ℝ := r / (2 * ‖y‖)
    have hy_ne : y ≠ 0 := fun h ↦ hy (by simp [h])
    have hδ_pos : 0 < δ := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hy_ne))
    have hζy_K : ((δ : ℂ) * ζ₀) • y ∈ K := interior_subset <| hr_ball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖ζ₀‖ * ‖y‖ ≤ δ * 1 * ‖y‖ := by gcongr
        _ = r / 2 := by dsimp [δ]; field_simp [norm_pos_iff.mpr hy_ne |>.ne']
        _ < r := half_lt_self hr_pos
    have hre_pos : 0 < (φ (((δ : ℂ) * ζ₀) • y)).re := by
      rw [map_smul, smul_eq_mul, mul_assoc, hζ₀_val, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos hδ_pos (norm_pos_iff.mpr hy)
    exact hre_pos.trans_le (hφ_max _ hζy_K)
  have hφ_im0 : (φ x₀).im = 0 := by
    obtain ⟨ζ, hζ_norm, hζ_val⟩ := exists_unit_smul_eq_norm (φ x₀)
    have hmax := hφ_max _ (balanced_absConvexHull ζ hζ_norm (smul_mem_smul_set ht₀_mem.2))
    have hre : ‖φ x₀‖ ≤ (φ x₀).re := by
      calc ‖φ x₀‖ = (ζ * φ x₀).re := by rw [hζ_val]; simp
        _ = RCLike.re (φ (ζ • x₀)) := by simp [map_smul, smul_eq_mul, x₀]
        _ ≤ RCLike.re (φ x₀) := hmax
    have hsq := Complex.normSq_eq_norm_sq (φ x₀); rw [Complex.normSq_apply, ← sq, ← sq] at hsq
    have hre_sq : ‖φ x₀‖ ^ 2 ≤ (φ x₀).re ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hre 2
    nlinarith [sq_nonneg (φ x₀).im]
  let h : StrongDual ℂ X := (((φ x₀).re)⁻¹ : ℂ) • φ
  have hhx₀ : h x₀ = 1 := by
    simp only [h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show φ x₀ = ((φ x₀).re : ℂ) from Complex.ext rfl hφ_im0]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hφ_x₀_pos.ne')
  have hh_K (y : X) (hy : y ∈ K) : ‖h y‖ ≤ 1 := by
    obtain ⟨ζ, hζ_norm, hζ_val⟩ := exists_unit_smul_eq_norm (h y)
    have hle := hφ_max _ (balanced_absConvexHull ζ hζ_norm (smul_mem_smul_set hy))
    have hmul : (h (ζ • y)).re = ((φ x₀).re)⁻¹ * (φ (ζ • y)).re := by
      simp [h, Complex.mul_re]; ring
    have : ‖h y‖ = (h (ζ • y)).re := by rw [map_smul, smul_eq_mul, hζ_val, Complex.ofReal_re]
    rw [this, hmul]
    exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hφ_x₀_pos).le).trans_eq
      (inv_mul_cancel₀ hφ_x₀_pos.ne')
  have hh_uj (j : Fin N) : ‖h (u j)‖ ≤ 1 := hh_K (u j) (subset_absConvexHull (mem_range_self j))
  obtain ⟨a, ha_sum, ha_eq⟩ := (mem_absConvexHull_range_iff (by omega) u x₀).mp ht₀_mem.2
  have h1_le : (1 : ℝ) ≤ ∑ j, ‖a j‖ * ‖h (u j)‖ := calc
    (1 : ℝ) = ‖h x₀‖ := by simp [hhx₀]
    _ = ‖∑ j, a j * h (u j)‖ := by simp [ha_eq]
    _ ≤ ∑ j, ‖a j‖ * ‖h (u j)‖ := (norm_sum_le _ _).trans (by simp)
  have hle_sum : ∑ j, ‖a j‖ * ‖h (u j)‖ ≤ ∑ j, ‖a j‖ :=
    Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hh_uj j)
  have hsum_eq : ∑ j, ‖a j‖ = 1 := le_antisymm ha_sum (h1_le.trans hle_sum)
  have hterm : ∑ j, ‖a j‖ * (1 - ‖h (u j)‖) = 0 := by
    simpa [mul_sub, Finset.sum_sub_distrib] using
      show ∑ j, ‖a j‖ - ∑ j, ‖a j‖ * ‖h (u j)‖ = 0 by linarith
  have hsat (j : Fin N) (haj : a j ≠ 0) : ‖h (u j)‖ = 1 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hh_uj i))).mp hterm j (Finset.mem_univ j)
    linarith [(mul_eq_zero.mp h0).resolve_left (norm_ne_zero_iff.mpr haj)]
  have hx₀_not_span (m : Fin N) : x₀ ∉ Submodule.span ℂ {u m} := fun hmem ↦ hr_nat m <| by
    have hv_eq : v = ((t₀⁻¹ : ℝ) : ℂ) • x₀ := by
      dsimp [x₀]; rw [smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]
    change v ∈ _; rw [hv_eq]; exact (Submodule.span ℂ {u m}).smul_mem _ hmem
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin N, a j₁ ≠ 0 := by
    by_contra! h0; exact hx₀_not_span k₀ (by simp [ha_eq, h0])
  obtain ⟨j₂, hj₂ne, hj₂⟩ : ∃ j₂ : Fin N, j₂ ≠ j₁ ∧ a j₂ ≠ 0 := by
    by_contra! hall
    have : x₀ = a j₁ • u j₁ := by
      rw [ha_eq]; exact Finset.sum_eq_single j₁ (fun j _ hj ↦ by simp [hall j hj]) (by simp)
    exact hx₀_not_span j₁ (this ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  exact ⟨h, hh_uj, j₁, j₂, hj₂ne.symm, hsat j₁ hj₁, hsat j₂ hj₂⟩

/-- **Lemma 2.2 (`lemface`)**: If `dim X ≥ 2` and `u₁, ..., u_N` span `X` with
`u_k ∉ absconv {u_j : j ≠ k}`, then there exist `k < l` and `f : StrongDual ℂ X` with
`‖f (u k)‖ = 1`, `‖f (u l)‖ = 1`, and `‖f (u j)‖ < 1` for all `j ≠ k, l`. -/
theorem lemface {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (hdim : 2 ≤ Module.finrank ℂ X) {N : ℕ} {u : Fin N → X}
    (hspan : Submodule.span ℂ (Set.range u) = ⊤)
    (hess : ∀ k : Fin N, u k ∉ absConvexHull ℂ (u '' {j : Fin N | j ≠ k})) :
    ∃ (k l : Fin N) (f : StrongDual ℂ X),
      k < l ∧ ‖f (u k)‖ = 1 ∧ ‖f (u l)‖ = 1 ∧ ∀ j, j ≠ k → j ≠ l → ‖f (u j)‖ < 1 := by
  classical
  have hN2 : 2 ≤ N := by
    have hle : Module.finrank ℂ X ≤ N := by
      rw [← finrank_top ℂ X, ← hspan]; exact (finrank_span_le_card (Set.range u)).trans
        (by simpa [Set.toFinset_range] using Finset.card_image_le (s := Finset.univ) (f := u))
    omega
  obtain ⟨g, hg_inj⟩ := exists_strongDual_inj_norm hess
  obtain ⟨h, hh_le, j₁, j₂, hj₁₂, hhj₁, hhj₂⟩ := exists_strongDual_attains_two hdim hN2 hspan hess
  let I₁ : Finset (Fin N) := Finset.univ.filter fun j ↦ ‖h (u j)‖ = 1
  have hI₁_card : 2 ≤ I₁.card := (Finset.card_pair hj₁₂).symm.le.trans <|
    Finset.card_le_card fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · simp [I₁, hhj₁]
      · rw [Finset.mem_singleton.mp hj']; simp [I₁, hhj₂]
  let m : ℕ := I₁.card; let e : I₁ ≃ Fin m := I₁.equivFin
  let α : Fin m → ℂ := fun p ↦ (h (u (e.symm p).1))⁻¹
  have hα_norm (p : Fin m) : ‖α p‖ = 1 := by simp [α, (Finset.mem_filter.mp (e.symm p).2).2]
  have hα_mul (p : Fin m) : α p * h (u (e.symm p).1) = 1 := inv_mul_cancel₀ <|
    norm_ne_zero_iff.mp (by rw [(Finset.mem_filter.mp (e.symm p).2).2]; exact one_ne_zero)
  let x : Fin m → ℂ := fun p ↦ α p * g (u (e.symm p).1)
  have hx_inj : Function.Injective x := fun p q hpq ↦ by
    by_contra hpq_ne
    have hnorm_eq : ‖x p‖ = ‖x q‖ := congrArg norm hpq
    simp only [x, norm_mul, hα_norm p, hα_norm q, one_mul] at hnorm_eq
    exact hg_inj _ _ (fun heq ↦ hpq_ne (e.symm.injective (Subtype.ext heq))) hnorm_eq
  let I₀ : Finset (Fin N) := Finset.univ.filter fun j ↦ ‖h (u j)‖ < 1
  let R₁ : ℝ := if hI₀ : I₀.Nonempty then I₀.sup' hI₀ (fun j ↦ ‖h (u j)‖) else 0
  let R₂ : ℝ := if hI₀ : I₀.Nonempty then I₀.sup' hI₀ (fun j ↦ ‖g (u j)‖) else 0
  let R₃ : ℝ := Finset.univ.sup' ⟨j₁, Finset.mem_univ _⟩ (fun j ↦ ‖g (u j)‖)
  have hR₁_lt : R₁ < 1 := by
    dsimp [R₁]; split_ifs with hI₀
    · obtain ⟨j, hjI₀, hjmax⟩ := I₀.exists_mem_eq_sup' hI₀ (fun j ↦ ‖h (u j)‖)
      exact hjmax ▸ (Finset.mem_filter.mp hjI₀).2
    · exact zero_lt_one
  have hR₁_nn : 0 ≤ R₁ := by
    dsimp [R₁]; split_ifs with hI₀
    · exact (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖h (u i)‖) hI₀.choose_spec)
    · exact le_rfl
  have hR₂_nn : 0 ≤ R₂ := by
    dsimp [R₂]; split_ifs with hI₀
    · exact (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖g (u i)‖) hI₀.choose_spec)
    · exact le_rfl
  have hR₃_nn : 0 ≤ R₃ :=
    (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖g (u j)‖) (Finset.mem_univ j₁))
  obtain ⟨t, p, q, hpq, _, ht_lt, htx_eq, htx_lt⟩ :=
    lemcomplex hI₁_card hx_inj (div_pos (sub_pos.mpr hR₁_lt) (by positivity : 0 < R₂ + R₃ + 1))
  let f₀ : StrongDual ℂ X := t • g + h
  have hf₀_I₁ (r : Fin m) : ‖f₀ (u (e.symm r).1)‖ = ‖t * x r + 1‖ := by
    have hmul : α r * f₀ (u (e.symm r).1) = t * x r + 1 := by
      simp only [f₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, x]
      calc α r * (t * g (u (e.symm r).1) + h (u (e.symm r).1))
          = t * (α r * g (u (e.symm r).1)) + α r * h (u (e.symm r).1) := by ring
        _ = t * (α r * g (u (e.symm r).1)) + 1 := by rw [hα_mul r]
    rw [← one_mul ‖f₀ (u (e.symm r).1)‖, ← hα_norm r, ← norm_mul, hmul]
  have hlower : 1 - ‖t‖ * R₃ ≤ ‖f₀ (u (e.symm p).1)‖ := by
    rw [hf₀_I₁ p]
    have hxp : ‖x p‖ ≤ R₃ := by
      simpa [x, norm_mul, hα_norm p] using
        Finset.le_sup' (fun j ↦ ‖g (u j)‖) (Finset.mem_univ (e.symm p).1)
    have htri : 1 - ‖t * x p‖ ≤ ‖t * x p + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(t * x p))
      rw [norm_one, norm_neg, sub_neg_eq_add, add_comm] at this; exact this
    exact (sub_le_sub_left ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left hxp (norm_nonneg _))) 1).trans htri
  have hgap : ‖t‖ * R₂ + R₁ < 1 - ‖t‖ * R₃ := by
    have hmul : ‖t‖ * (R₂ + R₃ + 1) < 1 - R₁ := (lt_div_iff₀ (by positivity)).mp ht_lt
    nlinarith [norm_nonneg t]
  have hf₀_kp_pos : 0 < ‖f₀ (u (e.symm p).1)‖ := by nlinarith [norm_nonneg t]
  let f : StrongDual ℂ X := ((‖f₀ (u (e.symm p).1)‖⁻¹ : ℝ) : ℂ) • f₀
  have hf_norm (j : Fin N) : ‖f (u j)‖ = ‖f₀ (u j)‖ / ‖f₀ (u (e.symm p).1)‖ := by
    simp [f, inv_mul_eq_div]
  have hf₀_lt (j : Fin N) (hjp : j ≠ (e.symm p).1) (hjq : j ≠ (e.symm q).1) :
      ‖f₀ (u j)‖ < ‖f₀ (u (e.symm p).1)‖ := by
    by_cases hjI₁ : j ∈ I₁
    · let r := e ⟨j, hjI₁⟩
      have hrp : r ≠ p := fun hr ↦ hjp (by simpa [r] using congrArg (fun a ↦ (e.symm a).1) hr)
      have hrq : r ≠ q := fun hr ↦ hjq (by simpa [r] using congrArg (fun a ↦ (e.symm a).1) hr)
      rw [show j = (e.symm r).1 by simp [r], hf₀_I₁ r, hf₀_I₁ p]; exact htx_lt r hrp hrq
    · have hjI₀ : j ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        lt_of_le_of_ne (hh_le j) fun h1 ↦ hjI₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)⟩
      have hjI₀_ne : I₀.Nonempty := ⟨j, hjI₀⟩
      have hhj_le : ‖h (u j)‖ ≤ R₁ := by
        simp only [R₁, hjI₀_ne, ↓reduceDIte]; exact Finset.le_sup' (fun i ↦ ‖h (u i)‖) hjI₀
      have hgj_le : ‖g (u j)‖ ≤ R₂ := by
        simp only [R₂, hjI₀_ne, ↓reduceDIte]; exact Finset.le_sup' (fun i ↦ ‖g (u i)‖) hjI₀
      have hupper : ‖f₀ (u j)‖ ≤ ‖t‖ * R₂ + R₁ := by
        have heval : f₀ (u j) = t * g (u j) + h (u j) := rfl
        rw [heval]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr
      linarith
  let k' := (e.symm p).1; let l' := (e.symm q).1
  have hfk' : ‖f (u k')‖ = 1 := hf_norm k' ▸ div_self hf₀_kp_pos.ne'
  have hfl' : ‖f (u l')‖ = 1 := by
    rw [hf_norm l', hf₀_I₁ q, hf₀_I₁ p, ← htx_eq, ← hf₀_I₁ p, div_self hf₀_kp_pos.ne']
  have hfj' (j : Fin N) (hjk : j ≠ k') (hjl : j ≠ l') : ‖f (u j)‖ < 1 :=
    hf_norm j ▸ (div_lt_one hf₀_kp_pos).mpr (hf₀_lt j hjk hjl)
  rcases lt_or_gt_of_ne (fun heq ↦ hpq.ne (e.symm.injective (Subtype.ext heq))) with hlt | hgt
  · exact ⟨k', l', f, hlt, hfk', hfl', hfj'⟩
  · exact ⟨l', k', f, hgt, hfl', hfk', fun j hjl hjk ↦ hfj' j hjk hjl⟩

private lemma mul_eq_norm_forall_of_sum_mul_eq_one {M : ℕ} {a z : Fin M → ℂ}
    (ha : ∑ i, ‖a i‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hsum : ∑ i, a i * z i = 1) :
    ∀ i : Fin M, a i * z i = (‖a i‖ : ℂ) := by
  have ha_eq : ∑ i, ‖a i‖ = 1 := le_antisymm ha <| calc
    (1 : ℝ) = ‖∑ i, a i * z i‖ := by simp [hsum]
    _ ≤ ∑ i, ‖a i‖ * ‖z i‖ := (norm_sum_le _ _).trans (by simp)
    _ ≤ ∑ i, ‖a i‖ := Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hz i)
  have hre_eq : ∑ i, (‖a i‖ - (a i * z i).re) = 0 := by
    have hre_sum : ∑ i, (a i * z i).re = 1 := by
      simpa [Complex.re_sum] using congrArg Complex.re hsum
    rw [Finset.sum_sub_distrib, ha_eq, hre_sum, sub_self]
  have hterm_nn (i : Fin M) : 0 ≤ ‖a i‖ - (a i * z i).re := by
    have := (Complex.re_le_norm (a i * z i)).trans (by rw [norm_mul])
    have := mul_le_of_le_one_right (norm_nonneg (a i)) (hz i); linarith
  intro i
  have hre_i : (a i * z i).re = ‖a i‖ := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hre_eq i
      (Finset.mem_univ i)
    linarith
  have hnorm_i : ‖a i * z i‖ = ‖a i‖ := le_antisymm
    ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (hz i)))
    (hre_i ▸ Complex.re_le_norm _)
  have him0 : (a i * z i).im = 0 := by
    have := Complex.normSq_eq_norm_sq (a i * z i)
    rw [Complex.normSq_apply, ← sq, ← sq, hre_i, hnorm_i] at this
    nlinarith [sq_nonneg (a i * z i).im]
  exact Complex.ext hre_i him0

/-- **Theorem 2.3 (`twrnorms`)**: In a finite-dimensional complex normed space of dimension at
least `2`, no norm is simultaneously a complex polytope norm and an adjoint complex polytope
norm. -/
theorem twrnorms (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (hdim : 2 ≤ Module.finrank ℂ X) : ¬ (IsComplexPolytope X ∧ IsAdjointComplexPolytope X) := by
  rintro ⟨⟨N, u, hu_ess⟩, ⟨M, g, hg_ess⟩⟩
  obtain ⟨k, l, f, hkl, hfk, hfl, hfj⟩ :=
    lemface hdim (span_range_eq_top_of_isVertexSystem hu_ess.isVertexSystem) hu_ess.2
  have hN2 : 2 ≤ N := (Fintype.one_lt_card_iff.mpr ⟨k, l, hkl.ne⟩).trans_eq (Fintype.card_fin N)
  let ck : ℂ := (f (u k))⁻¹; let cl : ℂ := (f (u l))⁻¹
  have hck_norm : ‖ck‖ = 1 := by simp [ck, hfk]
  have hcl_norm : ‖cl‖ = 1 := by simp [cl, hfl]
  let v₁ : X := ck • u k; let v₂ : X := cl • u l
  have hv₁_norm : ‖v₁‖ = 1 := by
    simp [v₁, norm_smul, hck_norm, norm_eq_one_of_isEssentialVertexSystem hu_ess hN2 k]
  have hv₂_norm : ‖v₂‖ = 1 := by
    simp [v₂, norm_smul, hcl_norm, norm_eq_one_of_isEssentialVertexSystem hu_ess hN2 l]
  have hfv₁ : f v₁ = 1 := by
    simp [v₁, ck, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hfk]; exact one_ne_zero))]
  have hfv₂ : f v₂ = 1 := by
    simp [v₂, cl, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hfl]; exact one_ne_zero))]
  have hli_v : LinearIndependent ℂ ![v₁, v₂] := by
    have hli_u := linearIndependent_pair_of_isEssentialVertexSystem hu_ess hkl.ne
    rw [Fintype.linearIndependent_iff] at hli_u ⊢; intro a ha i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v₁, v₂,
      smul_smul] at ha
    have ha_u := hli_u ![a 0 * ck, a 1 * cl] (by simpa using ha)
    fin_cases i
    · exact (mul_eq_zero.mp (by simpa using ha_u 0)).resolve_right
        (by intro h; simp [h] at hck_norm)
    · exact (mul_eq_zero.mp (by simpa using ha_u 1)).resolve_right
        (by intro h; simp [h] at hcl_norm)
  obtain ⟨ψ, hψv₁, hψv₂⟩ := exists_strongDual_pair hli_v 0 1
  let Sother : Finset (Fin N) := Finset.univ.filter fun j ↦ j ≠ k ∧ j ≠ l
  let R : ℝ := if hS : Sother.Nonempty then Sother.sup' hS (fun j ↦ ‖f (u j)‖) else 0
  let C : ℝ := Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ (fun j ↦ ‖ψ (u j)‖)
  have hR_lt : R < 1 := by
    dsimp [R]; split_ifs with hS
    · obtain ⟨j, hj, hjmax⟩ := Sother.exists_mem_eq_sup' hS (fun j ↦ ‖f (u j)‖)
      exact hjmax ▸ hfj j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
    · exact zero_lt_one
  have hC_nn : 0 ≤ C :=
    (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖ψ (u j)‖) (Finset.mem_univ k))
  let δ : ℝ := (1 - R) / (3 * (C + 1))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hR_lt) (by positivity)
  let cayley : ℝ → ℂ := fun r ↦ (1 + (r : ℂ) * Complex.I) / (1 - (r : ℂ) * Complex.I)
  have hcayley_den (r : ℝ) : (1 : ℂ) - (r : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hcayley_norm (r : ℝ) : ‖cayley r‖ = 1 := by
    dsimp [cayley]; rw [norm_div]
    have heq : ‖1 + (r : ℂ) * Complex.I‖ = ‖1 - (r : ℂ) * Complex.I‖ := by
      have hsq : ‖1 + (r : ℂ) * Complex.I‖ ^ 2 = ‖1 - (r : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]; simp
      nlinarith [norm_nonneg (1 + (r : ℂ) * Complex.I), norm_nonneg (1 - (r : ℂ) * Complex.I)]
    rw [heq, div_self (norm_ne_zero_iff.mpr (hcayley_den r))]
  have hcayley_sub (r : ℝ) : ‖cayley r - 1‖ ≤ 2 * |r| := by
    rw [show cayley r - 1 = (2 * (r : ℂ) * Complex.I) / (1 - (r : ℂ) * Complex.I) by
      dsimp [cayley]; field_simp [hcayley_den r]; ring, norm_div]
    have hden : 1 ≤ ‖1 - (r : ℂ) * Complex.I‖ :=
      (by simp : (1 : ℝ) = |((1 : ℂ) - (r : ℂ) * Complex.I).re|).trans_le
        (Complex.abs_re_le_norm _)
    simpa using div_le_self (by positivity) hden
  have hcayley_inj : Function.Injective cayley := fun r₁ r₂ hr ↦ by
    dsimp [cayley] at hr; rw [div_eq_div_iff (hcayley_den r₁) (hcayley_den r₂)] at hr
    have him : ((r₁ : ℂ) - (r₂ : ℂ)) * (2 * Complex.I) = 0 := by linear_combination hr
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)))
  have hdual_isVertex : IsVertexSystem g :=
    (isVertexSystem_dual_iff_isFacetSystem g).mpr hg_ess.isFacetSystem
  have hratio (t : ℂ) (ht_norm : ‖t‖ = 1) (ht_close : ‖t - 1‖ < (1 - R) / (C + 1)) :
      ∃ i : Fin M, t = g i v₂ / g i v₁ := by
    let ft : StrongDual ℂ X := f + (t - 1) • ψ
    have hft_v₁ : ft v₁ = 1 := by simp [ft, hfv₁, hψv₁]
    have hft_v₂ : ft v₂ = t := by simp [ft, hfv₂, hψv₂]
    have hft_le_one (j : Fin N) : ‖ft (u j)‖ ≤ 1 := by
      rcases eq_or_ne j k with rfl | hjk
      · have hn1 := congrArg norm (show ck * ft (u j) = 1 by
          simpa [v₁, map_smul, smul_eq_mul] using hft_v₁)
        rw [norm_mul, hck_norm, one_mul, norm_one] at hn1; exact hn1.le
      · rcases eq_or_ne j l with rfl | hjl
        · have hn1 := congrArg norm (show cl * ft (u j) = t by
            simpa [v₂, map_smul, smul_eq_mul] using hft_v₂)
          rw [norm_mul, hcl_norm, one_mul, ht_norm] at hn1; exact hn1.le
        · have hjS : j ∈ Sother := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, hjl⟩
          have hf_le : ‖f (u j)‖ ≤ R := by
            simp only [R, show Sother.Nonempty from ⟨j, hjS⟩, ↓reduceDIte]
            exact Finset.le_sup' (fun i ↦ ‖f (u i)‖) hjS
          have hψ_le : ‖ψ (u j)‖ ≤ C := Finset.le_sup' (fun i ↦ ‖ψ (u i)‖) (Finset.mem_univ j)
          calc ‖ft (u j)‖ ≤ ‖f (u j)‖ + ‖t - 1‖ * ‖ψ (u j)‖ := by
                simpa [ft, norm_mul] using norm_add_le (f (u j)) ((t - 1) * ψ (u j))
            _ ≤ R + ‖t - 1‖ * C := by gcongr
            _ ≤ R + ((1 - R) / (C + 1)) * (C + 1) := by nlinarith [ht_close, norm_nonneg (t - 1)]
            _ = 1 := by field_simp [show C + 1 ≠ 0 by linarith]; ring
    have hft_ball : ft ∈ absConvexHull ℂ (Set.range g) := by
      rw [← isVertexSystem_iff.mp hdual_isVertex, mem_closedBall_zero_iff]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      obtain ⟨a, ha_eq, ha_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu_ess.isVertexSystem x
      calc ‖ft x‖ = ‖∑ j, a j * ft (u j)‖ := by simp [ha_eq]
        _ ≤ ∑ j, ‖a j‖ * ‖ft (u j)‖ := (norm_sum_le _ _).trans (by simp)
        _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hft_le_one j) (norm_nonneg _)
        _ = 1 * ‖x‖ := by simp [ha_norm]
    obtain ⟨a, ha_sum, ha_eq⟩ :=
      (mem_absConvexHull_range_iff hg_ess.isFacetSystem.pos g ft).mp hft_ball
    have hg_le1 (i : Fin M) : ‖g i v₁‖ ≤ 1 := ((g i).le_opNorm v₁).trans <| by
      simpa [hv₁_norm] using hg_ess.isFacetSystem.norm_le_one i
    have hg_le2 (i : Fin M) : ‖g i v₂‖ ≤ 1 := ((g i).le_opNorm v₂).trans <| by
      simpa [hv₂_norm] using hg_ess.isFacetSystem.norm_le_one i
    have hall1 :=
      mul_eq_norm_forall_of_sum_mul_eq_one ha_sum hg_le1 (by simpa [ha_eq] using hft_v₁)
    have ht0 : t ≠ 0 := by intro h; simp [h] at ht_norm
    have hsum_t : ∑ i, (t⁻¹ * a i) * g i v₂ = 1 := by
      calc ∑ i, (t⁻¹ * a i) * g i v₂ = t⁻¹ * ∑ i, a i * g i v₂ := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = t⁻¹ * ft v₂ := by simp [ha_eq]
        _ = 1 := by rw [hft_v₂, inv_mul_cancel₀ ht0]
    have hall2 := mul_eq_norm_forall_of_sum_mul_eq_one
      (by simpa [norm_mul, ht_norm] using ha_sum) hg_le2 hsum_t
    obtain ⟨i₀, -, hi₀⟩ : ∃ i₀ ∈ Finset.univ, a i₀ ≠ 0 := by
      by_contra! h0
      have hzero : ft v₁ = 0 := by simp [ha_eq, h0]
      simp [hft_v₁] at hzero
    have heq1 := hall1 i₀
    have heq2 : t⁻¹ * a i₀ * g i₀ v₂ = (‖a i₀‖ : ℂ) := by simpa [norm_mul, ht_norm] using hall2 i₀
    have hg1_ne : g i₀ v₁ ≠ 0 := fun hg0 ↦ by
      simp [hg0] at heq1; exact hi₀ (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp heq1.symm))
    have hcross : a i₀ * g i₀ v₂ = t * (a i₀ * g i₀ v₁) := calc
      a i₀ * g i₀ v₂ = t * (t⁻¹ * a i₀ * g i₀ v₂) := by field_simp [ht0]
      _ = t * (a i₀ * g i₀ v₁) := by rw [heq2, heq1]
    refine ⟨i₀, (eq_div_iff hg1_ne).mpr (mul_left_cancel₀ hi₀ ?_)⟩
    calc a i₀ * (t * g i₀ v₁) = t * (a i₀ * g i₀ v₁) := by ring
      _ = a i₀ * g i₀ v₂ := hcross.symm
  let pts : Fin (M + 1) → ℂ := fun n ↦ cayley (δ / ((n : ℝ) + 1))
  have hpts_inj : Function.Injective pts := fun n₁ n₂ hn ↦ by
    have hdiv := hcayley_inj hn
    have h1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
    field_simp [h1.ne', h2.ne'] at hdiv
    exact Fin.ext (Nat.cast_injective (by linarith : (n₁.1 : ℝ) = (n₂.1 : ℝ)))
  have hpts_mem (n : Fin (M + 1)) : ∃ i : Fin M, pts n = g i v₂ / g i v₁ := by
    refine hratio (pts n) (hcayley_norm _) ?_
    have hr_pos : 0 < δ / ((n : ℝ) + 1) := div_pos hδ_pos (by positivity)
    have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n.1]
    calc ‖pts n - 1‖ ≤ 2 * (δ / ((n : ℝ) + 1)) := by
          simpa [abs_of_pos hr_pos] using hcayley_sub (δ / ((n : ℝ) + 1))
      _ ≤ 2 * (δ / 1) := by gcongr
      _ = 2 * (1 - R) / (3 * (C + 1)) := by dsimp [δ]; ring
      _ < (1 - R) / (C + 1) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sub_pos.mpr hR_lt]
  choose idx hidx using hpts_mem
  obtain ⟨n₁, n₂, hn₁₂, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  exact hn₁₂ (hpts_inj (by rw [hidx n₁, hidx n₂, heq]))

end

end Papers.arxiv_2504_03542
