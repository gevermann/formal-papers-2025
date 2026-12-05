module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.ProjectiveAction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.LinearCombination

/-!
# Scalar, Parabolic, and Split Semisimple Cases of `GL₂(𝔽_p)` on `ℙ¹(𝔽_p)`

This module establishes the identity criterion `proj2Perm_eq_one_iff`, conjugation formula
`proj2Perm_conj`, the affine chart `proj1EquivOption : ℙ¹(ZMod p) ≃ Option (ZMod p)`, and the
complete fixed-point, cycle-type, sign, and trace-ratio quadratic classification in the parabolic
(`Δ = 0`) and split semisimple (`Δ = s² ≠ 0`) spectral cases under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.proj1EquivOption`: explicit bijection
  `Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ Option (ZMod p)`.
* `Papers.arxiv_2504_08709.proj2Perm_eq_one_iff`: `proj2Perm N hdet = 1` if and only if `N` is a
  scalar matrix.
* `Papers.arxiv_2504_08709.proj2Perm_conj`: conjugation of `proj2Perm N` by `proj2Perm P`.
* `Papers.arxiv_2504_08709.proj2Perm_disc_zero`: parabolic case (`Tr(N)² = 4 det(N)`), yielding
  `1` fixed point, `cycleType = {p}`, sign `1`, and `IsSquare N.det`.
* `Papers.arxiv_2504_08709.proj2Perm_disc_sq`: split semisimple case (`Δ = s² ≠ 0`), yielding
  `2` fixed points, uniform cycles of length `l ∣ p - 1`, sign governed by `IsSquare N.det`, and
  primitive `l`-th root characterization of `X² + (2 - Tr(N)² / det(N)) X + 1`.

## Source correspondence

* Section 1 (`MetaCycleStructure_08042025.tex`, lines 153–267): spectral classification for the
  parabolic and split cases supporting Theorem 1 and Theorem 2.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2504_08709

private lemma two_ne_zero_split {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma e0_ne_zero {p : ℕ} [Fact p.Prime] : (![1, 0] : Fin 2 → ZMod p) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun h 0)

private lemma e1_ne_zero {p : ℕ} [Fact p.Prime] : (![0, 1] : Fin 2 → ZMod p) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun h 1)

private lemma e01_ne_zero {p : ℕ} [Fact p.Prime] : (![1, 1] : Fin 2 → ZMod p) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun h 0)

private lemma vec_t1_ne_zero {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    (![t, 1] : Fin 2 → ZMod p) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun h 1)

private lemma proj1_mk_eq_mk_iff {p : ℕ} [Fact p.Prime]
    {u v : Fin 2 → ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk (ZMod p) u hu = Projectivization.mk (ZMod p) v hv ↔
      ∃ a : ZMod p, a ≠ 0 ∧ a • v = u := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, a.ne_zero, ha⟩, fun ⟨a, ha0, ha⟩ ↦ ⟨Units.mk0 a ha0, ha⟩⟩

/-- Explicit affine chart `Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ Option (ZMod p)` sending
`[1 : 0]` to `none` and `[t : 1]` to `some t`. -/
noncomputable def proj1EquivOption (p : ℕ) [Fact p.Prime] :
    Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ Option (ZMod p) where
  toFun := Projectivization.lift
    (fun v : {v : Fin 2 → ZMod p // v ≠ 0} ↦ if v.1 1 = 0 then none else some (v.1 0 / v.1 1))
    (fun a b r hr ↦ by
      have hr0 : r ≠ 0 := fun h0 ↦ a.2 (by simp [hr, h0])
      have h0 := congrFun hr 0
      have h1 := congrFun hr 1
      simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
      by_cases hb1 : b.1 1 = 0
      · have ha1 : a.1 1 = 0 := by rw [h1, hb1, mul_zero]
        simp [ha1, hb1]
      · have ha1 : a.1 1 ≠ 0 := by rw [h1]; exact mul_ne_zero hr0 hb1
        simp only [ha1, hb1, ite_false, Option.some.injEq]
        rw [h0, h1]; field_simp)
  invFun
    | none => Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero
    | some t => Projectivization.mk (ZMod p) ![t, 1] (vec_t1_ne_zero t)
  left_inv c := by
    induction c using Projectivization.ind with
    | h v hv =>
      change (match (if v 1 = 0 then none else some (v 0 / v 1)) with
        | none => Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero
        | some t => Projectivization.mk (ZMod p) ![t, 1] (vec_t1_ne_zero t)) = _
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
        simp only [hv1, ite_true, proj1_mk_eq_mk_iff]
        refine ⟨(v 0)⁻¹, inv_ne_zero hv0, ?_⟩
        ext i; fin_cases i <;> simp [hv1, inv_mul_cancel₀ hv0]
      · simp only [hv1, ite_false, proj1_mk_eq_mk_iff]
        refine ⟨(v 1)⁻¹, inv_ne_zero hv1, ?_⟩
        ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm, inv_mul_cancel₀ hv1]
  right_inv o := by
    cases o with
    | none => simp
    | some t => simp

/-- `proj2Perm N hdet` is the identity permutation on `ℙ¹(ZMod p)` if and only if `N` is a scalar
matrix. -/
theorem proj2Perm_eq_one_iff {p : ℕ} [Fact p.Prime]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (hdet : N.det ≠ 0) :
    proj2Perm N hdet = 1 ↔ ∃ c : ZMod p, N = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  constructor
  · intro h1
    have hfix : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ a : ZMod p, a • v = N *ᵥ v := by
      intro v hv
      have h := DFunLike.congr_fun h1 (Projectivization.mk (ZMod p) v hv)
      rw [proj2Perm_mk, Equiv.Perm.one_apply, proj1_mk_eq_mk_iff] at h
      obtain ⟨a, _, ha⟩ := h
      exact ⟨a, ha⟩
    obtain ⟨c₀, hc₀⟩ := hfix ![1, 0] e0_ne_zero
    obtain ⟨c₁, hc₁⟩ := hfix ![0, 1] e1_ne_zero
    obtain ⟨c, hc⟩ := hfix ![1, 1] e01_ne_zero
    have h00 : N 0 0 = c₀ := by
      have := congrFun hc₀ 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
    have h10 : N 1 0 = 0 := by
      have := congrFun hc₀ 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
    have h01 : N 0 1 = 0 := by
      have := congrFun hc₁ 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
    have h11 : N 1 1 = c₁ := by
      have := congrFun hc₁ 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
    have hc_eq0 : c = c₀ := by
      have := congrFun hc 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01] using this
    have hc_eq1 : c = c₁ := by
      have := congrFun hc 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] using this
    refine ⟨c₀, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h01, h11, ← hc_eq0, hc_eq1]
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hdet
    ext x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [proj2Perm_mk, Equiv.Perm.one_apply, proj1_mk_eq_mk_iff]
      refine ⟨c, hc0, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Conjugating `proj2Perm N` by `proj2Perm P` equals `proj2Perm (P⁻¹ * N * P)`. -/
theorem proj2Perm_conj {p : ℕ} [Fact p.Prime]
    (N P : Matrix (Fin 2) (Fin 2) (ZMod p)) (hN : N.det ≠ 0) (hP : P.det ≠ 0)
    (hconj : (P⁻¹ * N * P).det ≠ 0) :
    (proj2Perm P hP).symm.permCongr (proj2Perm N hN) = proj2Perm (P⁻¹ * N * P) hconj := by
  ext x
  induction x using Projectivization.ind with
  | h v hv =>
    have hPinv : P⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hP
    have hsymm : ∀ w (hw : w ≠ 0),
        (proj2Perm P hP).symm (Projectivization.mk (ZMod p) w hw) =
          Projectivization.mk (ZMod p) (P⁻¹ *ᵥ w)
            (fun h0 ↦ hw (mulVecLin_injective_of_det_ne_zero hPinv (by simpa using h0))) := by
      intro w hw
      rw [Equiv.symm_apply_eq, proj2Perm_mk]
      congr 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mulVec]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, proj2Perm_mk, hsymm]
    congr 1
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma exists_eigenvector {p : ℕ} [Fact p.Prime]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) {μ : ZMod p}
    (hμ : μ ^ 2 - N.trace * μ + N.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ N *ᵥ v = μ • v := by
  set B := N - μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hBdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two] at hμ
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_true, mul_one, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, mul_zero, sub_zero]
    linear_combination hμ
  have hcheck : ∀ v : Fin 2 → ZMod p, B *ᵥ v = 0 → N *ᵥ v = μ • v := fun v hv ↦ by
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  by_cases h0 : B 0 0 ≠ 0 ∨ B 0 1 ≠ 0
  · refine ⟨![B 0 1, -B 0 0], ?_, hcheck _ ?_⟩
    · intro hzero
      have h00 := congrFun hzero 1
      have h01 := congrFun hzero 0
      simp at h00 h01
      rcases h0 with h | h <;> exact h (by assumption)
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hBdet
  · push Not at h0
    by_cases h1 : B 1 0 ≠ 0 ∨ B 1 1 ≠ 0
    · refine ⟨![B 1 1, -B 1 0], ?_, hcheck _ ?_⟩
      · intro hzero
        have h10 := congrFun hzero 1
        have h11 := congrFun hzero 0
        simp at h10 h11
        rcases h1 with h | h <;> exact h (by assumption)
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · push Not at h1
      refine ⟨![1, 0], e0_ne_zero, hcheck _ ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]

private lemma card_fixedPoints_option_map {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Finset.univ.filter fun x : Option α ↦
        (Equiv.optionCongr σ : Equiv.Perm (Option α)) x = x).card =
      1 + (Finset.univ.filter fun a : α ↦ σ a = a).card := by
  have hdisj : Disjoint ({none} : Finset (Option α))
      ((Finset.univ.filter fun a : α ↦ σ a = a).image some) := by
    simp
  have heq : (Finset.univ.filter fun x : Option α ↦
        (Equiv.optionCongr σ : Equiv.Perm (Option α)) x = x) =
      {none} ∪ (Finset.univ.filter fun a : α ↦ σ a = a).image some := by
    ext x
    cases x with
    | none => simp
    | some a => simp [Equiv.optionCongr_apply]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injective _ (Option.some_injective α)]

private lemma cycleType_optionCongr {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.cycleType (Equiv.optionCongr σ : Equiv.Perm (Option α)) = σ.cycleType := by
  let f : α ≃ {x : Option α // x.isSome} :=
    { toFun := fun a ↦ ⟨some a, rfl⟩
      invFun := fun x ↦ Option.get x.1 x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢ }
  have heq : (Equiv.optionCongr σ : Equiv.Perm (Option α)) = σ.extendDomain f := by
    apply Equiv.ext
    intro x
    cases x with
    | none =>
      simp only [Equiv.optionCongr_apply, Option.map_none]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype σ f (b := none) (by simp)
    | some a =>
      have h := Equiv.Perm.extendDomain_apply_image σ f a
      simpa [f] using h.symm
  rw [heq, Equiv.Perm.cycleType_extendDomain]

private lemma sign_optionCongr {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.sign (Equiv.optionCongr σ : Equiv.Perm (Option α)) = Equiv.Perm.sign σ := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sign_of_cycleType, cycleType_optionCongr]

/-- Parabolic/unipotent spectral case (`Tr(N)² = 4 det(N)`): for an odd prime `p` and non-scalar
invertible `2 × 2` matrix `N` over `ZMod p` with zero discriminant, `proj2Perm N hdet` has exactly
`1` fixed point, `cycleType = {p}`, sign `1`, and `IsSquare N.det`. -/
theorem proj2Perm_disc_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [Fintype (Projectivization (ZMod p) (Fin 2 → ZMod p))]
    [DecidableEq (Projectivization (ZMod p) (Fin 2 → ZMod p))]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (hdet : N.det ≠ 0)
    (hns : ¬ ∃ c : ZMod p, N = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hdisc : N.trace ^ 2 - 4 * N.det = 0) :
    (Finset.univ.filter fun x ↦ proj2Perm N hdet x = x).card = 1 ∧
      (proj2Perm N hdet).cycleType = {p} ∧
      Equiv.Perm.sign (proj2Perm N hdet) = 1 ∧
      IsSquare N.det := by
  have hp : p.Prime := Fact.out
  have h2 := two_ne_zero_split hp2
  set μ : ZMod p := N.trace / 2
  have hμ_sq : μ ^ 2 = N.det := by
    simp only [μ]; field_simp; linear_combination hdisc
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hdet (by rw [← hμ_sq, h0]; simp)
  have hμ_root : μ ^ 2 - N.trace * μ + N.det = 0 := by
    simp only [μ]; field_simp; linear_combination -hdisc
  obtain ⟨e₁, he₁_ne, he₁_eig⟩ := exists_eigenvector N hμ_root
  obtain ⟨e₂, hPdet⟩ : ∃ e₂ : Fin 2 → ZMod p, e₁ 0 * e₂ 1 - e₂ 0 * e₁ 1 ≠ 0 := by
    by_cases h0 : e₁ 0 ≠ 0
    · exact ⟨![0, 1], by simpa using h0⟩
    · push Not at h0
      have h1 : e₁ 1 ≠ 0 := fun h1 ↦ he₁_ne (by ext i; fin_cases i <;> assumption)
      exact ⟨![1, 0], by simpa [h0] using neg_ne_zero.mpr h1⟩
  let P : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of fun i j ↦ if j = 0 then e₁ i else e₂ i
  have hP_det : P.det ≠ 0 := by rw [Matrix.det_fin_two]; simpa [P] using hPdet
  set N' := P⁻¹ * N * P
  have hN'_det : N'.det ≠ 0 := by
    simp [N', Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet, hP_det]
  have hN'_col0 : N' *ᵥ ![1, 0] = μ • ![1, 0] := by
    have hP0 : P *ᵥ ![1, 0] = e₁ := by
      ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
    calc N' *ᵥ ![1, 0] = P⁻¹ *ᵥ (N *ᵥ (P *ᵥ ![1, 0])) := by
          simp only [N', Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = P⁻¹ *ᵥ (μ • (P *ᵥ ![1, 0])) := by rw [hP0, he₁_eig]
      _ = μ • ((P⁻¹ * P) *ᵥ ![1, 0]) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • ![1, 0] := by rw [hinv, Matrix.one_mulVec]
  have hN'00 : N' 0 0 = μ := by
    have := congrFun hN'_col0 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hN'10 : N' 1 0 = 0 := by
    have := congrFun hN'_col0 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hN'_trace : N'.trace = N.trace := by
    have hinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
    calc N'.trace = (P * (P⁻¹ * N)).trace := Matrix.trace_mul_comm (P⁻¹ * N) P
      _ = N.trace := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hN'11 : N' 1 1 = μ := by
    rw [Matrix.trace_fin_two, hN'00] at hN'_trace
    have h2μ : 2 * μ = N.trace := by simp [μ]; field_simp
    linear_combination hN'_trace - h2μ
  set c := N' 0 1
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hns
    refine ⟨μ, ?_⟩
    have hN'_eq : N' = μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hN'00, hN'10, hN'11, c, hc0]
    have hinv1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
    calc N = P * N' * P⁻¹ := by
          simp only [N', Matrix.mul_assoc, hinv1, Matrix.mul_one]
          rw [← Matrix.mul_assoc P P⁻¹ N, hinv1, Matrix.one_mul]
      _ = P * (μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * P⁻¹ := by rw [hN'_eq]
      _ = μ • (P * P⁻¹) := by simp
      _ = μ • 1 := by rw [hinv1]
  have hconj : (proj2Perm P hP_det).symm.permCongr (proj2Perm N hdet) = proj2Perm N' hN'_det :=
    proj2Perm_conj N P hdet hP_det hN'_det
  let eOpt := proj1EquivOption p
  have hact : eOpt.permCongr (proj2Perm N' hN'_det) =
      (Equiv.optionCongr (Equiv.addLeft (c / μ)) : Equiv.Perm (Option (ZMod p))) := by
    apply Equiv.ext
    intro x
    cases x with
    | none =>
      have h1 : eOpt.symm none = Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero := rfl
      simp only [Equiv.permCongr_apply, h1, proj2Perm_mk, Equiv.optionCongr_apply, Option.map_none]
      have hmk : Projectivization.mk (ZMod p) (N' *ᵥ ![1, 0])
            (fun h0 ↦ e0_ne_zero
              (mulVecLin_injective_of_det_ne_zero hN'_det (by simpa using h0))) =
          Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero := by
        rw [proj1_mk_eq_mk_iff]; exact ⟨μ, hμ_ne, hN'_col0.symm⟩
      rw [hmk, ← h1, eOpt.apply_symm_apply]
    | some t =>
      have ht_ne : (![t, 1] : Fin 2 → ZMod p) ≠ 0 := vec_t1_ne_zero t
      have h1 : eOpt.symm (some t) = Projectivization.mk (ZMod p) ![t, 1] ht_ne := rfl
      simp only [Equiv.permCongr_apply, h1, proj2Perm_mk, Equiv.optionCongr_apply,
        Option.map_some, Equiv.coe_addLeft]
      have hvec : N' *ᵥ ![t, 1] = μ • ![c / μ + t, 1] := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hN'00, c]
          field_simp; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hN'10, hN'11]
      have hmk : Projectivization.mk (ZMod p) (N' *ᵥ ![t, 1])
            (fun h0 ↦ ht_ne (mulVecLin_injective_of_det_ne_zero hN'_det (by simpa using h0))) =
          Projectivization.mk (ZMod p) ![c / μ + t, 1] (vec_t1_ne_zero (c / μ + t)) := by
        rw [proj1_mk_eq_mk_iff]; exact ⟨μ, hμ_ne, hvec.symm⟩
      rw [hmk]
      exact eOpt.apply_symm_apply (some (c / μ + t))
  let a : Multiplicative (ZMod p) := Multiplicative.ofAdd (c / μ)
  have ha_ne : a ≠ 1 := by
    intro h1
    have h0 : c / μ = 0 := Multiplicative.ofAdd.injective h1
    exact hc_ne ((div_eq_zero_iff.mp h0).resolve_right hμ_ne)
  have hord_a : orderOf a = p := by
    have hdvd : orderOf a ∣ p := by
      rw [orderOf_dvd_iff_pow_eq_one]
      change Multiplicative.ofAdd ((p : ℕ) • (c / μ)) = Multiplicative.ofAdd 0
      simp
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ ha_ne (orderOf_eq_one_iff.mp h1)
  have hct_add : (Equiv.addLeft (c / μ)).cycleType = {p} := by
    have hmul_eq : Multiplicative.ofAdd.permCongr (Equiv.addLeft (c / μ)) =
        Equiv.mulLeft a := by
      ext x; rfl
    have hct := cycleType_mulLeft ha_ne
    rw [← hmul_eq, cycleType_permCongr] at hct
    have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcard, hord_a, Nat.div_self hp.pos] at hct
    simpa using hct
  have hct_N : (proj2Perm N hdet).cycleType = {p} := by
    have h1 := cycleType_permCongr (proj2Perm P hP_det).symm (proj2Perm N hdet)
    have h2' := cycleType_permCongr eOpt (proj2Perm N' hN'_det)
    rw [hconj] at h1
    rw [hact, cycleType_optionCongr, hct_add] at h2'
    exact h1.symm.trans h2'.symm
  have hfix_N : (Finset.univ.filter fun x ↦ proj2Perm N hdet x = x).card = 1 := by
    have h1 := card_fixedPoints_permCongr (proj2Perm P hP_det).symm (proj2Perm N hdet)
    have h2' := card_fixedPoints_permCongr eOpt (proj2Perm N' hN'_det)
    rw [hconj] at h1
    rw [hact, card_fixedPoints_option_map] at h2'
    have h0 : (Finset.univ.filter fun t : ZMod p ↦ Equiv.addLeft (c / μ) t = t).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ hfix
      have h0' : c / μ = 0 := by simpa using hfix
      exact hc_ne ((div_eq_zero_iff.mp h0').resolve_right hμ_ne)
    rw [← h1, ← h2', h0]
  have hsign_N : Equiv.Perm.sign (proj2Perm N hdet) = 1 := by
    rw [Equiv.Perm.sign_of_cycleType, hct_N]
    simp only [Multiset.sum_singleton, Multiset.card_singleton]
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
    simp
  exact ⟨hfix_N, hct_N, hsign_N, ⟨μ, by rw [← sq, hμ_sq]⟩⟩

private noncomputable def proj1EquivOptionOptionUnits (p : ℕ) [Fact p.Prime] :
    Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ Option (Option (ZMod p)ˣ) :=
  (proj1EquivOption p).trans (Equiv.optionCongr
    { toFun := fun t ↦ if ht : t = 0 then none else some (Units.mk0 t ht)
      invFun := fun o ↦ match o with | none => 0 | some u => (u : ZMod p)
      left_inv := fun t ↦ by by_cases ht : t = 0 <;> simp [ht]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u => simp [u.ne_zero] })

/-- Split semisimple spectral case (`Tr(N)² - 4 det(N) = s² ≠ 0`): for an odd prime `p` and
invertible `2 × 2` matrix `N` over `ZMod p`, `proj2Perm N hdet` has `2` fixed points, all
nontrivial cycles of equal length `l ∣ p - 1` (`1 < l`), sign determined by `IsSquare N.det`,
and every root of `X² + (2 - Tr(N)² / det(N)) X + 1` in any field extension of `ZMod p` is a
primitive `l`-th root of unity. -/
theorem proj2Perm_disc_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [Fintype (Projectivization (ZMod p) (Fin 2 → ZMod p))]
    [DecidableEq (Projectivization (ZMod p) (Fin 2 → ZMod p))]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (hdet : N.det ≠ 0)
    {s : ZMod p} (hs0 : s ≠ 0) (hs : s ^ 2 = N.trace ^ 2 - 4 * N.det) :
    (Finset.univ.filter fun x ↦ proj2Perm N hdet x = x).card = 2 ∧
      ∃ l : ℕ, 1 < l ∧ l ∣ p - 1 ∧
        (proj2Perm N hdet).cycleType = Multiset.replicate ((p - 1) / l) l ∧
        ((Equiv.Perm.sign (proj2Perm N hdet) : ℤ) = 1 ↔ IsSquare N.det) ∧
        ∀ (L : Type*) [Field L] [Algebra (ZMod p) L] (μ : L),
          ((X ^ 2 + C (2 - N.trace ^ 2 * N.det⁻¹) * X + 1).map
            (algebraMap (ZMod p) L)).IsRoot μ → IsPrimitiveRoot μ l := by
  have hp : p.Prime := Fact.out
  have h2 := two_ne_zero_split hp2
  set μ₁ : ZMod p := (N.trace + s) / 2
  set μ₂ : ZMod p := (N.trace - s) / 2
  have hsum : μ₁ + μ₂ = N.trace := by simp only [μ₁, μ₂]; field_simp; ring
  have hprod : μ₁ * μ₂ = N.det := by simp only [μ₁, μ₂]; field_simp; linear_combination -hs
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have hdiff : μ₁ - μ₂ = s := by simp only [μ₁, μ₂]; field_simp; ring
    exact hs0 (by rw [← hdiff, h, sub_self])
  have hμ₁_ne : μ₁ ≠ 0 := fun h0 ↦ hdet (by rw [← hprod, h0, zero_mul])
  have hμ₂_ne : μ₂ ≠ 0 := fun h0 ↦ hdet (by rw [← hprod, h0, mul_zero])
  have hμ₁_root : μ₁ ^ 2 - N.trace * μ₁ + N.det = 0 := by rw [← hsum, ← hprod]; ring
  have hμ₂_root : μ₂ ^ 2 - N.trace * μ₂ + N.det = 0 := by rw [← hsum, ← hprod]; ring
  obtain ⟨e₁, he₁_ne, he₁_eig⟩ := exists_eigenvector N hμ₁_root
  obtain ⟨e₂, he₂_ne, he₂_eig⟩ := exists_eigenvector N hμ₂_root
  let P : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of fun i j ↦ if j = 0 then e₁ i else e₂ i
  have hP_det : P.det ≠ 0 := by
    intro h0
    rw [Matrix.det_fin_two] at h0
    simp only [P, Matrix.of_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h0
    have hdep : ∃ c : ZMod p, c ≠ 0 ∧ e₂ = c • e₁ := by
      by_cases h10 : e₁ 0 ≠ 0
      · refine ⟨e₂ 0 / e₁ 0, ?_, ?_⟩
        · intro hc0
          have he20 : e₂ 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right h10
          have he21 : e₂ 1 = 0 := by
            rw [he20, zero_mul, sub_zero, mul_eq_zero] at h0
            exact h0.resolve_left h10
          exact he₂_ne (by ext i; fin_cases i <;> assumption)
        · ext i; fin_cases i
          · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]; field_simp
          · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination h0
      · push Not at h10
        have h11 : e₁ 1 ≠ 0 := fun h11 ↦ he₁_ne (by ext i; fin_cases i <;> assumption)
        have he20 : e₂ 0 = 0 := by
          rw [h10, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
          exact h0.resolve_right h11
        refine ⟨e₂ 1 / e₁ 1, ?_, ?_⟩
        · intro hc0
          have he21 : e₂ 1 = 0 := (div_eq_zero_iff.mp hc0).resolve_right h11
          exact he₂_ne (by ext i; fin_cases i <;> assumption)
        · ext i; fin_cases i
          · simp [h10, he20]
          · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp
    obtain ⟨c, hc0, rfl⟩ := hdep
    have h1 : (μ₂ * c) • e₁ = (μ₁ * c) • e₁ := by
      calc (μ₂ * c) • e₁ = μ₂ • (c • e₁) := by rw [mul_smul]
        _ = N *ᵥ (c • e₁) := he₂_eig.symm
        _ = c • (N *ᵥ e₁) := Matrix.mulVec_smul N c e₁
        _ = c • (μ₁ • e₁) := by rw [he₁_eig]
        _ = (μ₁ * c) • e₁ := by rw [smul_smul, mul_comm]
    have hdiff : (μ₂ * c - μ₁ * c) • e₁ = 0 := by rw [sub_smul, h1, sub_self]
    have hcoeff : μ₂ * c - μ₁ * c = 0 := (smul_eq_zero.mp hdiff).resolve_right he₁_ne
    exact hne (mul_right_cancel₀ hc0 (sub_eq_zero.mp hcoeff).symm)
  set N' := P⁻¹ * N * P
  have hN'_det : N'.det ≠ 0 := by
    simp [N', Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet, hP_det]
  have hN'_eq : N' = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => μ₁ | 1, 1 => μ₂ | _, _ => 0 := by
    have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
    have hcol : ∀ (j : Fin 2) (μ : ZMod p) (ej : Fin 2 → ZMod p),
        P *ᵥ Pi.single j 1 = ej → N *ᵥ ej = μ • ej → N' *ᵥ Pi.single j 1 = μ • Pi.single j 1 := by
      intro j μ ej hPj hej
      calc N' *ᵥ Pi.single j 1 = P⁻¹ *ᵥ (N *ᵥ (P *ᵥ Pi.single j 1)) := by
            simp only [N', Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = P⁻¹ *ᵥ (μ • (P *ᵥ Pi.single j 1)) := by rw [hPj, hej]
        _ = μ • ((P⁻¹ * P) *ᵥ Pi.single j 1) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = μ • Pi.single j 1 := by rw [hinv, Matrix.one_mulVec]
    have hc0 := hcol 0 μ₁ e₁
      (by ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]) he₁_eig
    have hc1 := hcol 1 μ₂ e₂
      (by ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]) he₂_eig
    ext i j
    fin_cases j
    · have hi := congrFun hc0 i
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congrFun hc1 i
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  let r : (ZMod p)ˣ := Units.mk0 (μ₁ / μ₂) (div_ne_zero hμ₁_ne hμ₂_ne)
  have hr_ne1 : r ≠ 1 := by
    intro h1
    have hdiv : μ₁ / μ₂ = 1 := congrArg Units.val h1
    exact hne (by rw [div_eq_one_iff_eq hμ₂_ne] at hdiv; exact hdiv)
  let e2 := proj1EquivOptionOptionUnits p
  have hact : e2.permCongr (proj2Perm N' hN'_det) =
      (Equiv.optionCongr (Equiv.optionCongr (Equiv.mulLeft r) :
        Equiv.Perm (Option (ZMod p)ˣ)) : Equiv.Perm (Option (Option (ZMod p)ˣ))) := by
    apply Equiv.ext
    intro x
    rcases x with _ | (_ | u)
    · have h1 : e2.symm none = Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero := by
        rw [Equiv.symm_apply_eq]; symm
        change Equiv.optionCongr _
          ((proj1EquivOption p) (Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero)) = none
        rw [show Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero = (proj1EquivOption p).symm none
            from rfl,
          (proj1EquivOption p).apply_symm_apply]
        rfl
      simp only [Equiv.permCongr_apply, h1, proj2Perm_mk, Equiv.optionCongr_apply, Option.map_none]
      have hvec : N' *ᵥ ![1, 0] = μ₁ • ![1, 0] := by
        ext i; fin_cases i <;> simp [hN'_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmk : Projectivization.mk (ZMod p) (N' *ᵥ ![1, 0])
            (fun h0 ↦ e0_ne_zero
              (mulVecLin_injective_of_det_ne_zero hN'_det (by simpa using h0))) =
          Projectivization.mk (ZMod p) ![1, 0] e0_ne_zero := by
        rw [proj1_mk_eq_mk_iff]; exact ⟨μ₁, hμ₁_ne, hvec.symm⟩
      rw [hmk, ← h1, e2.apply_symm_apply]
    · have h1 : e2.symm (some none) = Projectivization.mk (ZMod p) ![0, 1] e1_ne_zero := by
        rw [Equiv.symm_apply_eq]; symm
        change Equiv.optionCongr _
          ((proj1EquivOption p) (Projectivization.mk (ZMod p) ![0, 1] e1_ne_zero)) = some none
        rw [show Projectivization.mk (ZMod p) ![0, 1] e1_ne_zero =
              (proj1EquivOption p).symm (some (0 : ZMod p)) from rfl,
          (proj1EquivOption p).apply_symm_apply]
        simp [Equiv.optionCongr_apply]
      simp only [Equiv.permCongr_apply, h1, proj2Perm_mk, Equiv.optionCongr_apply,
        Option.map_some, Option.map_none]
      have hvec : N' *ᵥ ![0, 1] = μ₂ • ![0, 1] := by
        ext i; fin_cases i <;> simp [hN'_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmk : Projectivization.mk (ZMod p) (N' *ᵥ ![0, 1])
            (fun h0 ↦ e1_ne_zero
              (mulVecLin_injective_of_det_ne_zero hN'_det (by simpa using h0))) =
          Projectivization.mk (ZMod p) ![0, 1] e1_ne_zero := by
        rw [proj1_mk_eq_mk_iff]; exact ⟨μ₂, hμ₂_ne, hvec.symm⟩
      rw [hmk, ← h1, e2.apply_symm_apply]
    · have hu_ne : (![(u : ZMod p), 1] : Fin 2 → ZMod p) ≠ 0 := vec_t1_ne_zero (u : ZMod p)
      have he2_u : ∀ v : (ZMod p)ˣ,
          e2.symm (some (some v)) =
            Projectivization.mk (ZMod p) ![(v : ZMod p), 1] (vec_t1_ne_zero (v : ZMod p)) := by
        intro v
        rw [Equiv.symm_apply_eq]; symm
        change Equiv.optionCongr _
          ((proj1EquivOption p)
            (Projectivization.mk (ZMod p) ![(v : ZMod p), 1] (vec_t1_ne_zero (v : ZMod p)))) =
          some (some v)
        rw [show Projectivization.mk (ZMod p) ![(v : ZMod p), 1] (vec_t1_ne_zero (v : ZMod p)) =
              (proj1EquivOption p).symm (some (v : ZMod p)) from rfl,
          (proj1EquivOption p).apply_symm_apply]
        simp [Equiv.optionCongr_apply, v.ne_zero]
      have h1 : e2.symm (some (some u)) = Projectivization.mk (ZMod p) ![(u : ZMod p), 1] hu_ne :=
        he2_u u
      simp only [Equiv.permCongr_apply, h1, proj2Perm_mk, Equiv.optionCongr_apply,
        Option.map_some, Equiv.coe_mulLeft]
      have hvec : N' *ᵥ ![(u : ZMod p), 1] = μ₂ • ![((r * u : (ZMod p)ˣ) : ZMod p), 1] := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, hN'_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Units.val_mul, r, Units.val_mk0,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
          field_simp
        · simp [hN'_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmk : Projectivization.mk (ZMod p) (N' *ᵥ ![(u : ZMod p), 1])
            (fun h0 ↦ hu_ne (mulVecLin_injective_of_det_ne_zero hN'_det (by simpa using h0))) =
          e2.symm (some (some (r * u))) := by
        rw [he2_u (r * u), proj1_mk_eq_mk_iff]; exact ⟨μ₂, hμ₂_ne, hvec.symm⟩
      rw [hmk, e2.apply_symm_apply]
  have hconj : (proj2Perm P hP_det).symm.permCongr (proj2Perm N hdet) = proj2Perm N' hN'_det :=
    proj2Perm_conj N P hdet hP_det hN'_det
  have hfix : (Finset.univ.filter fun x ↦ proj2Perm N hdet x = x).card = 2 := by
    have h1 := card_fixedPoints_permCongr (proj2Perm P hP_det).symm (proj2Perm N hdet)
    have h2' := card_fixedPoints_permCongr e2 (proj2Perm N' hN'_det)
    rw [hconj] at h1
    rw [hact, card_fixedPoints_option_map, card_fixedPoints_option_map] at h2'
    have h0 : (Finset.univ.filter fun u : (ZMod p)ˣ ↦ Equiv.mulLeft r u = u).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hfu
      exact hr_ne1 (mul_right_cancel (b := u) (by simpa using hfu))
    rw [← h1, ← h2', h0]
  refine ⟨hfix, orderOf r, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos := orderOf_pos r
    have hne1 : orderOf r ≠ 1 := fun h1 ↦ hr_ne1 (orderOf_eq_one_iff.mp h1)
    omega
  · rw [← ZMod.card_units p]
    exact orderOf_dvd_card
  · have h1 := cycleType_permCongr (proj2Perm P hP_det).symm (proj2Perm N hdet)
    have h2' := cycleType_permCongr e2 (proj2Perm N' hN'_det)
    rw [hconj] at h1
    rw [hact, cycleType_optionCongr, cycleType_optionCongr, cycleType_mulLeft hr_ne1,
      ZMod.card_units p] at h2'
    exact h1.symm.trans h2'.symm
  · have heven : Even (Fintype.card (ZMod p)ˣ) := by
      rw [ZMod.card_units p]
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
      exact ⟨m, by omega⟩
    have hsign_eq : Equiv.Perm.sign (proj2Perm N hdet) = Equiv.Perm.sign (Equiv.mulLeft r) := by
      have h1 := Equiv.Perm.sign_permCongr (proj2Perm P hP_det).symm (proj2Perm N hdet)
      have h2' := Equiv.Perm.sign_permCongr e2 (proj2Perm N' hN'_det)
      rw [hconj] at h1
      rw [hact, sign_optionCongr, sign_optionCongr] at h2'
      exact h1.symm.trans h2'.symm
    rw [hsign_eq, (sign_mulLeft_of_isCyclic_even heven r).1]
    constructor
    · rintro ⟨u, hu⟩
      have hval : (u : ZMod p) * (u : ZMod p) = μ₁ / μ₂ := by
        simpa [r] using congrArg Units.val hu.symm
      refine ⟨(u : ZMod p) * μ₂, ?_⟩
      calc N.det = μ₁ * μ₂ := hprod.symm
        _ = (μ₁ / μ₂) * μ₂ * μ₂ := by field_simp
        _ = (u : ZMod p) * μ₂ * ((u : ZMod p) * μ₂) := by rw [← hval]; ring
    · rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := fun h0 ↦ hdet (by rw [ha, h0, zero_mul])
      refine ⟨Units.mk0 (a / μ₂) (div_ne_zero ha0 hμ₂_ne), ?_⟩
      apply Units.ext
      simp only [r, Units.val_mul, Units.val_mk0]
      field_simp
      rw [hprod, ha, sq]
  · intro L _ _ μ hμ
    have hpoly : X ^ 2 + C (2 - N.trace ^ 2 * N.det⁻¹) * X + 1 =
        (X - C (r : ZMod p)) * (X - C ((r⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      have hprod_r : (r : ZMod p) * ((r⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := r.mul_inv
      have hsum_r : (r : ZMod p) + ((r⁻¹ : (ZMod p)ˣ) : ZMod p) =
          N.trace ^ 2 * N.det⁻¹ - 2 := by
        have hrval : (r : ZMod p) = μ₁ / μ₂ := rfl
        have hrinv : ((r⁻¹ : (ZMod p)ˣ) : ZMod p) = μ₂ / μ₁ := by
          have h1 : (μ₁ / μ₂) * ((r⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
            rw [← hrval]; exact hprod_r
          field_simp at h1 ⊢
          linear_combination h1
        rw [hrval, hrinv, ← hsum, ← hprod]
        field_simp; ring
      have hcoeff : C (2 - N.trace ^ 2 * N.det⁻¹) =
          -C ((r : ZMod p) + ((r⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
        rw [hsum_r, ← map_neg]; congr 1; ring
      rw [hcoeff, map_add]
      calc X ^ 2 + -(C (r : ZMod p) + C ((r⁻¹ : (ZMod p)ˣ) : ZMod p)) * X + 1
          = X ^ 2 - (C (r : ZMod p) + C ((r⁻¹ : (ZMod p)ˣ) : ZMod p)) * X +
              C ((r : ZMod p) * ((r⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
              rw [hprod_r, map_one]; ring
        _ = (X - C (r : ZMod p)) * (X - C ((r⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
            rw [map_mul]; ring
    rw [hpoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
      IsRoot.def, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at hμ
    have hprim_r : IsPrimitiveRoot (r : ZMod p) (orderOf r) := by
      have h1 : orderOf (r : ZMod p) = orderOf r := orderOf_units
      rw [← h1]
      exact IsPrimitiveRoot.orderOf (r : ZMod p)
    have hprim_rinv : IsPrimitiveRoot ((r⁻¹ : (ZMod p)ˣ) : ZMod p) (orderOf r) := by
      have h1 : orderOf ((r⁻¹ : (ZMod p)ˣ) : ZMod p) = orderOf r := by
        rw [orderOf_units, orderOf_inv]
      rw [← h1]
      exact IsPrimitiveRoot.orderOf ((r⁻¹ : (ZMod p)ˣ) : ZMod p)
    rcases hμ with rfl | rfl
    · exact hprim_r.map_of_injective (algebraMap (ZMod p) L).injective
    · exact hprim_rinv.map_of_injective (algebraMap (ZMod p) L).injective

end Papers.arxiv_2504_08709
