module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.JordanNormalForm.Canonical
public import Papers.arxiv_2506_15336.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Jordan Canonical Form Characterization and Dynamical Classes in `SL(n, ℂ)`

This module formalizes the Jordan normal form, characteristic/minimal polynomial, and dynamical
class characterizations from Section 3 (`\label{sec:SCR}`, `main.tex` lines 285–396) of Krishnendu
Gongopadhyay and Rahul Mondal, *Conjugate Reversibility in Complex Special Linear Groups*
(`arXiv:2506.15336`, `main.tex`). All declarations are isolated
inside `namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Jordan canonical form characterization**:
  - `isCReversible_iff_jordanBlocks_map_eq`
  - `isCReversible_iff_exists_jordanBlocks_partition`
- **Characteristic and minimal polynomial criteria**:
  - `IsCReversible.charpoly_and_minpoly_isCReciprocal`
  - `isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_rootMultiplicity_le_three`
  - `isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_le_four`
  - `cmCounterexample`, `coe_cmCounterexample`, `cmCounterexample_counterexample`
- **Dynamical classes**:
  - `IsElliptic.isCReversible`, `IsParabolic.isCReversible`
  - `isLoxodromic_isCReversible_iff_charpoly_isCReciprocal`
  - `eplLoxodromicCounterexample`, `coe_eplLoxodromicCounterexample`,
    `eplLoxodromicCounterexample_counterexample`

## Formalization Notes

- **Converse of Theorem `\label{CM}` (`main.tex` lines 134–136, 314–319)**: For `n ≤ 4` (or
  whenever every non-unit-modulus eigenvalue has algebraic multiplicity `≤ 3`), `c`-reciprocity
  of both the characteristic and minimal polynomials implies `c`-reversibility. In `SL(8, ℂ)`,
  `cmCounterexample` (direct sum of `J(2, 2), J(2, 2), J(1/2, 2), J(1/2, 1), J(1/2, 1)`) has
  `c`-reciprocal characteristic and minimal polynomials yet is not `c`-reversible.
- **Loxodromic case of Corollary `\label{EPL}` (`main.tex` lines 321–323)**: Elliptic and
  parabolic elements are unconditionally `c`-reversible, whereas a loxodromic element is
  `c`-reversible if and only if its characteristic polynomial is `c`-reciprocal
  (`eplLoxodromicCounterexample := diag(2, 1/4, 2)` in `SL(3, ℂ)` is loxodromic and not
  `c`-reversible).
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Polynomial Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups Polynomial

/-! ### Section 3.1: Jordan canonical form characterization -/

private noncomputable def conjInvBlock (p : ℂ × ℕ) : ℂ × ℕ :=
  ((star p.1)⁻¹, p.2)

private lemma conjInvBlock_involutive : Function.Involutive conjInvBlock := fun ⟨z, m⟩ ↦ by
  simp [conjInvBlock, star_inv₀]

private lemma norm_conjInv {z : ℂ} (_hz : z ≠ 0) : ‖(star z)⁻¹‖ = ‖z‖⁻¹ := by
  rw [norm_inv, ← starRingEnd_apply, Complex.norm_conj]

private lemma conjInv_eq_self_iff' {z : ℂ} (hz : z ≠ 0) : (star z)⁻¹ = z ↔ ‖z‖ = 1 := by
  have hsq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  constructor
  · intro h
    have h1 : z * star z = 1 := by
      nth_rw 1 [← h]
      exact inv_mul_cancel₀ (star_ne_zero.mpr hz)
    rw [hsq] at h1
    have hnorm : (‖z‖ : ℝ) ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg z]
  · intro h
    have h1 : z * star z = 1 := by rw [hsq, h, one_pow, Complex.ofReal_one]
    rw [mul_comm] at h1
    exact inv_eq_of_mul_eq_one_right h1

private lemma multiset_block_trichotomy (s : Multiset (ℂ × ℕ)) :
    s = s.filter (fun p ↦ 1 < ‖p.1‖) + s.filter (fun p ↦ ‖p.1‖ < 1) +
      s.filter (fun p ↦ ‖p.1‖ = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.filter_cons]
    rcases lt_trichotomy ‖a.1‖ 1 with hlt | heq | hgt <;>
    · split_ifs <;> try linarith
      nth_rw 1 [ih]; rw [← Multiset.singleton_add]; abel

private lemma jordanBlocks_toLin'_reindex {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (e : m ≃ k) (M : Matrix m m ℂ) :
    Module.End.jordanBlocks (Matrix.toLin' (M.reindex e e)) =
      Module.End.jordanBlocks (Matrix.toLin' M) := by
  have h : Matrix.toLin' (M.reindex e e) =
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm).conj (Matrix.toLin' M) := by
    rw [Matrix.toLin'_reindex]; ext x i; rfl
  rw [h, Module.End.jordanBlocks_conj]

/-- **Proposition `\label{JB}` (multiset invariance)**: An element `A : SL(n, ℂ)` is
`c`-reversible if and only if its canonical multiset of Jordan blocks is invariant under
`(λ, m) ↦ ((star λ)⁻¹, m)`. -/
theorem isCReversible_iff_jordanBlocks_map_eq {n : ℕ} (A : SL(n, ℂ)) :
    IsCReversible A ↔
      (Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ))).map
          (fun p ↦ ((star p.1)⁻¹, p.2)) =
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) := by
  have hdet : IsUnit (A : Matrix (Fin n) (Fin n) ℂ).det := by rw [A.det_coe]; exact isUnit_one
  have hconj_iff :
      IsCReversible A ↔
        ∃ h : SL(n, ℂ),
          (h : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) *
            ((h⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
            (((A : Matrix (Fin n) (Fin n) ℂ).map star))⁻¹ := by
    have hsl_inv : ∀ g : SL(n, ℂ),
        ((g⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
          (g : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
      intro g
      refine (Matrix.inv_eq_right_inv ?_).symm
      exact congrArg (fun x : SL(n, ℂ) ↦ (x : Matrix (Fin n) (Fin n) ℂ)) (mul_inv_cancel g)
    rw [isCReversible_def]
    refine exists_congr fun h ↦ ?_
    constructor
    · intro h1
      have h2 := congrArg (fun g : SL(n, ℂ) ↦ (g : Matrix (Fin n) (Fin n) ℂ)) h1
      rw [coe_mul, coe_mul, hsl_inv h, hsl_inv (map (starRingEnd ℂ) A),
        coe_map_starRingEnd] at h2
      rw [hsl_inv h]
      exact h2
    · intro h1
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      rw [coe_mul, coe_mul, hsl_inv h, hsl_inv (map (starRingEnd ℂ) A),
        coe_map_starRingEnd]
      rw [hsl_inv h] at h2
      exact h2
  rw [hconj_iff, Matrix.exists_sl_conj_eq_iff_jordanBlocks_eq,
    Matrix.jordanBlocks_toLin'_inv_star_map hdet]
  exact eq_comm

/-- **Proposition `\label{JB}` (pair-and-singleton decomposition)**: An element `A : SL(n, ℂ)` is
`c`-reversible if and only if its Jordan blocks decompose into `c`-reciprocal pairs
`{(λ, m), ((star λ)⁻¹, m)}` with `‖λ‖ ≠ 1` and unit-modulus singletons `{(μ, m)}` with
`‖μ‖ = 1`. -/
theorem isCReversible_iff_exists_jordanBlocks_partition {n : ℕ} (A : SL(n, ℂ)) :
    IsCReversible A ↔
      ∃ (pairs units : Multiset (ℂ × ℕ)),
        (∀ p ∈ pairs, p.1 ≠ 0 ∧ ‖p.1‖ ≠ 1 ∧ 0 < p.2) ∧
        (∀ p ∈ units, ‖p.1‖ = 1 ∧ 0 < p.2) ∧
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) =
          pairs + pairs.map (fun p ↦ ((star p.1)⁻¹, p.2)) + units := by
  have hdet : IsUnit (A : Matrix (Fin n) (Fin n) ℂ).det := by rw [A.det_coe]; exact isUnit_one
  rw [isCReversible_iff_jordanBlocks_map_eq]
  set jb := Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ))
  change jb.map conjInvBlock = jb ↔ _
  constructor
  · intro hmap
    let pairs := jb.filter (fun p ↦ 1 < ‖p.1‖)
    let units := jb.filter (fun p ↦ ‖p.1‖ = 1)
    have hpairs : ∀ p ∈ pairs, p.1 ≠ 0 ∧ ‖p.1‖ ≠ 1 ∧ 0 < p.2 := by
      intro p hp
      obtain ⟨hp_mem, hp_gt⟩ := Multiset.mem_filter.mp hp
      exact ⟨Matrix.ne_zero_of_isUnit_det_of_mem_jordanBlocks hdet hp_mem,
        ne_of_gt hp_gt, Module.End.pos_of_mem_jordanBlocks hp_mem⟩
    have hunits : ∀ p ∈ units, ‖p.1‖ = 1 ∧ 0 < p.2 := by
      intro p hp
      obtain ⟨hp_mem, hp_eq⟩ := Multiset.mem_filter.mp hp
      exact ⟨hp_eq, Module.End.pos_of_mem_jordanBlocks hp_mem⟩
    have hlt_eq : jb.filter (fun p ↦ ‖p.1‖ < 1) = pairs.map conjInvBlock := by
      have h1 : jb.filter (fun p ↦ ‖p.1‖ < 1) =
          (jb.map conjInvBlock).filter (fun p ↦ ‖p.1‖ < 1) := by rw [hmap]
      rw [h1, Multiset.filter_map]
      refine congrArg (Multiset.map conjInvBlock) (Multiset.filter_congr fun p hp ↦ ?_)
      have hp0 : p.1 ≠ 0 := Matrix.ne_zero_of_isUnit_det_of_mem_jordanBlocks hdet hp
      have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
      change ‖(star p.1)⁻¹‖ < 1 ↔ 1 < ‖p.1‖
      rw [norm_conjInv hp0, inv_lt_one_iff₀]
      exact ⟨fun h ↦ h.resolve_left hpos.not_ge, Or.inr⟩
    refine ⟨pairs, units, hpairs, hunits, ?_⟩
    change jb = pairs + pairs.map conjInvBlock + units
    rw [← hlt_eq]
    exact multiset_block_trichotomy jb
  · rintro ⟨pairs, units, -, hunits, hdecomp⟩
    have hunits_map : units.map conjInvBlock = units := by
      conv_rhs => rw [← Multiset.map_id units]
      refine Multiset.map_congr rfl fun p hp ↦ ?_
      have h1 : ‖p.1‖ = 1 := (hunits p hp).1
      have hp0 : p.1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1; norm_num at h1
      ext
      · exact (conjInv_eq_self_iff' hp0).mpr h1
      · rfl
    change jb = pairs + pairs.map conjInvBlock + units at hdecomp
    rw [hdecomp, Multiset.map_add, Multiset.map_add, Multiset.map_map,
      conjInvBlock_involutive.comp_self, Multiset.map_id, hunits_map]
    abel

/-! ### Section 3.2: Characteristic and minimal polynomials -/

private lemma rootMultiplicity_charpoly_eq_sum_jordanPartitionAt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    M.charpoly.rootMultiplicity μ =
      (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).sum := by
  classical
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  have hf_split : ⨆ ν : ℂ, f.maxGenEigenspace ν = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  set S := f.finite_hasEigenvalue.toFinset
  have hchar : M.charpoly = ∏ ν ∈ S, (X - C ν) ^ (f.jordanPartitionAt ν).sum := by
    rw [← Matrix.charpoly_toLin' M, Module.End.charpoly_eq_prod_hasEigenvalue hf_split]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    rw [Module.End.sum_jordanPartitionAt]
  rw [hchar]
  by_cases hμ : μ ∈ S
  · rw [← Finset.mul_prod_erase S _ hμ]
    have hprod_ne : (∏ ν ∈ S.erase μ, (X - C ν) ^ (f.jordanPartitionAt ν).sum) ≠ 0 :=
      (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _).ne_zero
    have hmul_ne :
        (X - C μ) ^ (f.jordanPartitionAt μ).sum *
          (∏ ν ∈ S.erase μ, (X - C ν) ^ (f.jordanPartitionAt ν).sum) ≠ 0 :=
      mul_ne_zero ((monic_X_sub_C μ).pow _).ne_zero hprod_ne
    rw [rootMultiplicity_mul hmul_ne, rootMultiplicity_X_sub_C_pow]
    have hnot_root :
        ¬ Polynomial.IsRoot (∏ ν ∈ S.erase μ, (X - C ν) ^ (f.jordanPartitionAt ν).sum) μ := by
      rw [Polynomial.IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
      rintro ⟨ν, hν_mem, hν_zero⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hν_zero
      exact (Finset.mem_erase.mp hν_mem).1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hν_zero)).symm
    rw [rootMultiplicity_eq_zero hnot_root, add_zero]
  · have hnot_eig : ¬ f.HasEigenvalue μ := fun h ↦
      hμ (f.finite_hasEigenvalue.mem_toFinset.mpr h)
    rw [Module.End.jordanPartitionAt_of_not_hasEigenvalue hnot_eig, Multiset.sum_zero]
    refine rootMultiplicity_eq_zero fun hroot ↦ ?_
    rw [Polynomial.IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨ν, hν_mem, hν_zero⟩ := hroot
    rw [eval_pow, eval_sub, eval_X, eval_C] at hν_zero
    have hν_eq : ν = μ := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hν_zero)).symm
    exact hμ (hν_eq ▸ hν_mem)

private lemma rootMultiplicity_minpoly_matrix_eq_fold_max {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (minpoly ℂ M).rootMultiplicity μ =
      (Module.End.jordanPartitionAt (Matrix.toLin' M) μ).fold max 0 := by
  rw [← Matrix.minpoly_toLin' M]
  exact Module.End.rootMultiplicity_minpoly_eq_fold_max (Matrix.toLin' M) μ

private lemma charpoly_eval_zero_ne_zero_of_sl {n : ℕ} (A : SL(n, ℂ)) :
    (A : Matrix (Fin n) (Fin n) ℂ).charpoly.eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  have hdet := Matrix.det_eq_sign_charpoly_coeff (A : Matrix (Fin n) (Fin n) ℂ)
  rw [A.det_coe] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact one_ne_zero hdet

private lemma minpoly_eval_zero_ne_zero_of_sl {n : ℕ} (A : SL(n, ℂ)) :
    (minpoly ℂ (A : Matrix (Fin n) (Fin n) ℂ)).eval 0 ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly (A : Matrix (Fin n) (Fin n) ℂ)
  have heval := congrArg (Polynomial.eval 0) hq
  rw [eval_mul, h0, zero_mul] at heval
  exact charpoly_eval_zero_ne_zero_of_sl A heval

/-- **Theorem `\label{CM}` (forward direction)**: If `A : SL(n, ℂ)` is `c`-reversible, then
both its characteristic polynomial and its minimal polynomial are `c`-reciprocal. -/
theorem IsCReversible.charpoly_and_minpoly_isCReciprocal {n : ℕ} {A : SL(n, ℂ)}
    (hA : IsCReversible A) :
    IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly ∧
      IsCReciprocal (minpoly ℂ (A : Matrix (Fin n) (Fin n) ℂ)) := by
  classical
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)
  have hmap := (isCReversible_iff_jordanBlocks_map_eq A).mp hA
  have hpart_eq : ∀ μ : ℂ, f.jordanPartitionAt μ = f.jordanPartitionAt (star μ)⁻¹ := by
    intro μ
    refine Multiset.ext.mpr fun m ↦ ?_
    rw [← Module.End.count_jordanBlocks f μ m, ← Module.End.count_jordanBlocks f (star μ)⁻¹ m]
    have hc := congrArg (Multiset.count ((star μ)⁻¹, m)) hmap
    change (f.jordanBlocks.map conjInvBlock).count (conjInvBlock (μ, m)) =
      f.jordanBlocks.count ((star μ)⁻¹, m) at hc
    rwa [Multiset.count_map_eq_count' conjInvBlock f.jordanBlocks
      conjInvBlock_involutive.injective] at hc
  refine ⟨⟨(Matrix.charpoly_monic _).ne_zero, charpoly_eval_zero_ne_zero_of_sl A, fun μ ↦ ?_⟩,
    ⟨(minpoly.monic (Matrix.isIntegral _)).ne_zero, minpoly_eval_zero_ne_zero_of_sl A, fun μ ↦ ?_⟩⟩
  · rw [rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
      rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]
    exact congrArg Multiset.sum (hpart_eq μ)
  · rw [rootMultiplicity_minpoly_matrix_eq_fold_max,
      rootMultiplicity_minpoly_matrix_eq_fold_max]
    exact congrArg (Multiset.fold max 0) (hpart_eq μ)

private lemma multiset_pos_classification {P : Multiset ℕ} (hP : ∀ x ∈ P, 0 < x)
    (hd : P.sum ≤ 3) :
    (P.sum = 0 ∧ P.fold max 0 = 0 ∧ P = 0) ∨
    (P.sum = 1 ∧ P.fold max 0 = 1 ∧ P = {1}) ∨
    (P.sum = 2 ∧ P.fold max 0 = 2 ∧ P = {2}) ∨
    (P.sum = 2 ∧ P.fold max 0 = 1 ∧ P = {1, 1}) ∨
    (P.sum = 3 ∧ P.fold max 0 = 3 ∧ P = {3}) ∨
    (P.sum = 3 ∧ P.fold max 0 = 2 ∧ P = {2, 1}) ∨
    (P.sum = 3 ∧ P.fold max 0 = 1 ∧ P = {1, 1, 1}) := by
  induction P using Multiset.induction_on with
  | empty => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @cons a P ih =>
    have ha : 0 < a := hP a (Multiset.mem_cons_self a P)
    have hP' : ∀ x ∈ P, 0 < x := fun x hx ↦ hP x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons] at hd
    rcases ih hP' (by omega) with
      ⟨hs, hm, rfl⟩ | ⟨hs, hm, rfl⟩ | ⟨hs, hm, rfl⟩ | ⟨hs, hm, rfl⟩ |
      ⟨hs, hm, rfl⟩ | ⟨hs, hm, rfl⟩ | ⟨hs, hm, rfl⟩
    · simp only [Multiset.sum_zero, add_zero] at hd
      interval_cases a
      · exact Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩))))
    · simp only [Multiset.sum_singleton] at hd
      have ha2 : a ≤ 2 := by omega
      interval_cases a
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)))))
    · simp only [Multiset.sum_singleton] at hd
      have ha1 : a ≤ 1 := by omega
      interval_cases a
      have hpair : (1 ::ₘ ({2} : Multiset ℕ)) = {2, 1} := Multiset.cons_swap 1 2 0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, hpair⟩)))))
    · have hsum2 : (({1, 1} : Multiset ℕ)).sum = 2 := by decide
      rw [hsum2] at hd
      have ha1 : a ≤ 1 := by omega
      interval_cases a
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, by decide, rfl⟩)))))
    · simp only [Multiset.sum_singleton] at hd; omega
    · have hsum3 : (({2, 1} : Multiset ℕ)).sum = 3 := by decide
      rw [hsum3] at hd; omega
    · have hsum3 : (({1, 1, 1} : Multiset ℕ)).sum = 3 := by decide
      rw [hsum3] at hd; omega

private lemma multiset_eq_of_pos_of_sum_eq_of_fold_max_eq {P Q : Multiset ℕ}
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
    (hsum : P.sum = Q.sum) (hmax : P.fold max 0 = Q.fold max 0) (hd : P.sum ≤ 3) :
    P = Q := by
  have hQ_le : Q.sum ≤ 3 := hsum ▸ hd
  rcases multiset_pos_classification hP hd with
    ⟨hs1, hm1, rfl⟩ | ⟨hs1, hm1, rfl⟩ | ⟨hs1, hm1, rfl⟩ | ⟨hs1, hm1, rfl⟩ |
    ⟨hs1, hm1, rfl⟩ | ⟨hs1, hm1, rfl⟩ | ⟨hs1, hm1, rfl⟩ <;>
  rcases multiset_pos_classification hQ hQ_le with
    ⟨hs2, hm2, rfl⟩ | ⟨hs2, hm2, rfl⟩ | ⟨hs2, hm2, rfl⟩ | ⟨hs2, hm2, rfl⟩ |
    ⟨hs2, hm2, rfl⟩ | ⟨hs2, hm2, rfl⟩ | ⟨hs2, hm2, rfl⟩ <;>
  first | rfl | omega

/-- **Theorem `\label{CM}` (converse when non-unit root multiplicities are `≤ 3`)**: When every
eigenvalue `λ` with `‖λ‖ ≠ 1` has algebraic multiplicity at most `3`, `A : SL(n, ℂ)` is
`c`-reversible if and only if both its characteristic and minimal polynomials are `c`-reciprocal. -/
theorem isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_rootMultiplicity_le_three
    {n : ℕ} (A : SL(n, ℂ))
    (hmult : ∀ lam : ℂ, ‖lam‖ ≠ 1 →
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.rootMultiplicity lam ≤ 3) :
    IsCReversible A ↔
      IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly ∧
        IsCReciprocal (minpoly ℂ (A : Matrix (Fin n) (Fin n) ℂ)) := by
  classical
  refine ⟨fun hA ↦ hA.charpoly_and_minpoly_isCReciprocal, fun ⟨hchar, hmin⟩ ↦ ?_⟩
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)
  have hdet : IsUnit (A : Matrix (Fin n) (Fin n) ℂ).det := by rw [A.det_coe]; exact isUnit_one
  have hpart_eq : ∀ μ : ℂ, f.jordanPartitionAt μ = f.jordanPartitionAt (star μ)⁻¹ := by
    intro μ
    by_cases hμ0 : μ = 0
    · subst hμ0
      have h0_not : ¬ f.HasEigenvalue 0 := fun h ↦ by
        obtain ⟨p, hp, hp1⟩ := (Module.End.hasEigenvalue_iff_exists_mem_jordanBlocks f 0).mp h
        exact Matrix.ne_zero_of_isUnit_det_of_mem_jordanBlocks hdet hp hp1
      rw [Module.End.jordanPartitionAt_of_not_hasEigenvalue h0_not]
      have hstar0 : (star (0 : ℂ))⁻¹ = 0 := by simp
      rw [hstar0, Module.End.jordanPartitionAt_of_not_hasEigenvalue h0_not]
    · by_cases hnorm : ‖μ‖ = 1
      · rw [(conjInv_eq_self_iff' hμ0).mpr hnorm]
      · refine multiset_eq_of_pos_of_sum_eq_of_fold_max_eq
          (fun _ hx ↦ Module.End.jordanPartitionAt_pos hx)
          (fun _ hx ↦ Module.End.jordanPartitionAt_pos hx) ?_ ?_ ?_
        · rw [← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
            ← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]
          exact hchar.2.2 μ
        · rw [← rootMultiplicity_minpoly_matrix_eq_fold_max,
            ← rootMultiplicity_minpoly_matrix_eq_fold_max]
          exact hmin.2.2 μ
        · rw [← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt]
          exact hmult μ hnorm
  rw [isCReversible_iff_jordanBlocks_map_eq]
  refine Multiset.ext.mpr fun ⟨ν, m⟩ ↦ ?_
  have h1 : (f.jordanBlocks.map conjInvBlock).count (ν, m) =
      f.jordanBlocks.count (conjInvBlock (ν, m)) := by
    nth_rw 1 [← conjInvBlock_involutive (ν, m)]
    exact Multiset.count_map_eq_count' conjInvBlock f.jordanBlocks
      conjInvBlock_involutive.injective _
  change (f.jordanBlocks.map conjInvBlock).count (ν, m) = f.jordanBlocks.count (ν, m)
  rw [h1, conjInvBlock, Module.End.count_jordanBlocks, Module.End.count_jordanBlocks, hpart_eq ν]

private lemma sum_sum_jordanPartitionAt_eq_sum_snd_jordanBlocks {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (∑ ν ∈ (Module.End.finite_hasEigenvalue (Matrix.toLin' M)).toFinset,
      (Module.End.jordanPartitionAt (Matrix.toLin' M) ν).sum) =
      ((Module.End.jordanBlocks (Matrix.toLin' M)).map Prod.snd).sum := by
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  change (∑ ν ∈ f.finite_hasEigenvalue.toFinset, (f.jordanPartitionAt ν).sum) =
    (f.jordanBlocks.map Prod.snd).sum
  rw [Module.End.jordanBlocks_def]
  have hgen : ∀ s : Finset ℂ,
      (∑ ν ∈ s, (f.jordanPartitionAt ν).sum) =
        ((s.val.bind fun ν ↦ (f.jordanPartitionAt ν).map fun m ↦ (ν, m)).map Prod.snd).sum := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.cons_bind,
        Multiset.map_add, Multiset.sum_add, Multiset.map_map]
      simp only [Function.comp_def, Multiset.map_id', ih]
  exact hgen f.finite_hasEigenvalue.toFinset

/-- **Theorem `\label{CM}` (`n ≤ 4`)**: For `n ≤ 4`, an element `A : SL(n, ℂ)` is
`c`-reversible if and only if both its characteristic polynomial and its minimal polynomial are
`c`-reciprocal. -/
theorem isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_le_four
    {n : ℕ} (hn : n ≤ 4) (A : SL(n, ℂ)) :
    IsCReversible A ↔
      IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly ∧
        IsCReciprocal (minpoly ℂ (A : Matrix (Fin n) (Fin n) ℂ)) := by
  refine ⟨fun hA ↦ hA.charpoly_and_minpoly_isCReciprocal, fun ⟨hchar, hmin⟩ ↦ ?_⟩
  refine (isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_rootMultiplicity_le_three A
    fun lam hnorm ↦ ?_).mpr ⟨hchar, hmin⟩
  set M : Matrix (Fin n) (Fin n) ℂ := (A : Matrix (Fin n) (Fin n) ℂ)
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  by_cases hlam0 : lam = 0
  · subst hlam0
    rw [rootMultiplicity_eq_zero (charpoly_eval_zero_ne_zero_of_sl A)]
    omega
  · have hne : (star lam)⁻¹ ≠ lam := mt (conjInv_eq_self_iff' hlam0).mp hnorm
    have hsum_eq : M.charpoly.rootMultiplicity lam = M.charpoly.rootMultiplicity (star lam)⁻¹ :=
      hchar.2.2 lam
    have hle_sum :
        (f.jordanPartitionAt lam).sum + (f.jordanPartitionAt (star lam)⁻¹).sum ≤
          (f.jordanBlocks.map Prod.snd).sum := by
      classical
      set S := f.finite_hasEigenvalue.toFinset
      rw [← sum_sum_jordanPartitionAt_eq_sum_snd_jordanBlocks M]
      change (f.jordanPartitionAt lam).sum + (f.jordanPartitionAt (star lam)⁻¹).sum ≤
        ∑ ν ∈ S, (f.jordanPartitionAt ν).sum
      by_cases h1 : lam ∈ S
      · by_cases h2 : (star lam)⁻¹ ∈ S
        · have hsub : ({lam, (star lam)⁻¹} : Finset ℂ) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hfin_le := Finset.sum_le_sum_of_subset
            (f := fun ν ↦ (f.jordanPartitionAt ν).sum) hsub
          rwa [Finset.sum_pair hne.symm] at hfin_le
        · have hnot2 : ¬ f.HasEigenvalue (star lam)⁻¹ := fun h ↦
            h2 (f.finite_hasEigenvalue.mem_toFinset.mpr h)
          rw [Module.End.jordanPartitionAt_of_not_hasEigenvalue hnot2, Multiset.sum_zero, add_zero]
          exact Finset.single_le_sum (f := fun ν ↦ (f.jordanPartitionAt ν).sum)
            (fun _ _ ↦ Nat.zero_le _) h1
      · have hnot1 : ¬ f.HasEigenvalue lam := fun h ↦
          h1 (f.finite_hasEigenvalue.mem_toFinset.mpr h)
        rw [rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
          rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
          Module.End.jordanPartitionAt_of_not_hasEigenvalue hnot1, Multiset.sum_zero] at hsum_eq
        rw [Module.End.jordanPartitionAt_of_not_hasEigenvalue hnot1, Multiset.sum_zero, ← hsum_eq]
        simp
    rw [← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt,
      ← rootMultiplicity_charpoly_eq_sum_jordanPartitionAt] at hle_sum
    rw [Module.End.sum_snd_jordanBlocks_eq_finrank (Module.End.iSup_maxGenEigenspace_eq_top f),
      Module.finrank_fin_fun] at hle_sum
    omega

private noncomputable def cmBlocks : List (ℂ × ℕ) :=
  [(2, 2), (2, 2), (1 / 2, 2), (1 / 2, 1), (1 / 2, 1)]

/-- Counterexample in `SL(8, ℂ)` to the converse of Theorem `\label{CM}`: the block-diagonal
matrix `J(2, 2) ⊕ J(2, 2) ⊕ J(1/2, 2) ⊕ J(1/2, 1) ⊕ J(1/2, 1)` has `c`-reciprocal characteristic
polynomial `(X - 2)^4 (X - 1/2)^4` and `c`-reciprocal minimal polynomial
`(X - 2)^2 (X - 1/2)^2`, yet is not `c`-reversible. -/
noncomputable def cmCounterexample : SL(8, ℂ) :=
  ⟨(Matrix.jordanBlockDirectSum
      ([(2, 2), (2, 2), (1 / 2, 2), (1 / 2, 1), (1 / 2, 1)] : List (ℂ × ℕ))).reindex
      (finCongr (by decide)) (finCongr (by decide)), by
    rw [Matrix.det_reindex_self, Matrix.det_jordanBlockDirectSum]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num⟩

/-- Underlying `8 × 8` matrix of `cmCounterexample`. -/
theorem coe_cmCounterexample :
    (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ) =
      (Matrix.jordanBlockDirectSum
          ([(2, 2), (2, 2), (1 / 2, 2), (1 / 2, 1), (1 / 2, 1)] : List (ℂ × ℕ))).reindex
        (finCongr (by decide)) (finCongr (by decide)) :=
  rfl

/-- `cmCounterexample` has both `c`-reciprocal characteristic polynomial and `c`-reciprocal
minimal polynomial, while failing to be `c`-reversible. -/
theorem cmCounterexample_counterexample :
    IsCReciprocal (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ).charpoly ∧
      IsCReciprocal (minpoly ℂ (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ)) ∧
      ¬ IsCReversible cmCounterexample := by
  have hchar_eq :
      (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ).charpoly =
        ((X - C 2) * (X - C (star (2 : ℂ))⁻¹)) ^ 4 := by
    rw [coe_cmCounterexample, Matrix.charpoly_reindex (finCongr (by decide)),
      Matrix.charpoly_jordanBlockDirectSum]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hstar2 : (star (2 : ℂ))⁻¹ = 1 / 2 := by norm_num
    rw [hstar2]
    ring
  have hchar_rec : IsCReciprocal (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ).charpoly := by
    rw [hchar_eq]
    have hpair : IsCReciprocal ((X - C 2) * (X - C (star (2 : ℂ))⁻¹)) :=
      isCReciprocal_pair (by norm_num)
    have h2 := hpair.mul hpair
    have h4 := h2.mul h2
    convert h4 using 1
    ring
  have hjb :
      Module.End.jordanBlocks (Matrix.toLin' (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ)) =
        (cmBlocks : Multiset (ℂ × ℕ)) := by
    change Module.End.jordanBlocks
      (Matrix.toLin' ((Matrix.jordanBlockDirectSum cmBlocks).reindex
        (finCongr (by decide)) (finCongr (by decide)))) = _
    rw [jordanBlocks_toLin'_reindex, Matrix.jordanBlocks_toLin'_jordanBlockDirectSum]
    intro p hp
    simp only [cmBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hmin_eq :
      minpoly ℂ (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ) =
        ((X - C 2) * (X - C (star (2 : ℂ))⁻¹)) ^ 2 := by
    classical
    set M : Matrix (Fin 8) (Fin 8) ℂ := (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ)
    set f : Module.End ℂ (Fin 8 → ℂ) := Matrix.toLin' M
    have hf_split : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ :=
      Module.End.iSup_maxGenEigenspace_eq_top f
    have hmin_dvd : minpoly ℂ f ∣ ((X - C 2) * (X - C (star (2 : ℂ))⁻¹)) ^ 2 := by
      rw [Module.End.minpoly_dvd_iff_of_iSup_maxGenEigenspace_eq_top hf_split, hjb]
      have hstar2 : (star (2 : ℂ))⁻¹ = 1 / 2 := by norm_num
      rw [hstar2]
      intro p hp
      simp only [cmBlocks, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(X - C (1 / 2)) ^ 2, by ring⟩
      · exact ⟨(X - C (1 / 2)) ^ 2, by ring⟩
      · exact ⟨(X - C 2) ^ 2, by ring⟩
      · exact ⟨(X - C 2) ^ 2 * (X - C (1 / 2)), by ring⟩
      · exact ⟨(X - C 2) ^ 2 * (X - C (1 / 2)), by ring⟩
    have hdvd_min : ((X - C 2) * (X - C (star (2 : ℂ))⁻¹)) ^ 2 ∣ minpoly ℂ f := by
      have hstar2 : (star (2 : ℂ))⁻¹ = 1 / 2 := by norm_num
      rw [hstar2]
      have hcop : IsCoprime ((X - C (2 : ℂ)) ^ 2) ((X - C (1 / 2 : ℂ)) ^ 2) :=
        ((irreducible_X_sub_C (2 : ℂ)).coprime_iff_not_dvd.mpr fun ⟨w, hw⟩ ↦ by
          have hev := congrArg (Polynomial.eval (2 : ℂ)) hw
          simp at hev
          norm_num at hev).pow_left.pow_right
      have hpow_dvd : ∀ μ : ℂ, (μ, 2) ∈ f.jordanBlocks → (X - C μ) ^ 2 ∣ minpoly ℂ f := by
        intro μ hmem2
        have hle : 2 ≤ (f.jordanPartitionAt μ).fold max 0 := by
          have hmem_p : 2 ∈ f.jordanPartitionAt μ :=
            (Module.End.mem_jordanBlocks_iff (p := (μ, 2))).mp hmem2
          generalize f.jordanPartitionAt μ = P at hmem_p ⊢
          induction P using Multiset.induction_on with
          | empty => exact absurd hmem_p (Multiset.notMem_zero _)
          | cons a s ih =>
            rw [Multiset.fold_cons_left]
            rcases Multiset.mem_cons.mp hmem_p with rfl | hxs
            · exact le_max_left _ _
            · exact (ih hxs).trans (le_max_right _ _)
        rw [← Module.End.rootMultiplicity_minpoly_eq_fold_max] at hle
        exact (pow_dvd_pow (X - C μ) hle).trans (pow_rootMultiplicity_dvd _ μ)
      have hpow2 : (X - C (2 : ℂ)) ^ 2 ∣ minpoly ℂ f :=
        hpow_dvd 2 (by rw [hjb]; simp [cmBlocks])
      have hpow_half : (X - C (1 / 2 : ℂ)) ^ 2 ∣ minpoly ℂ f :=
        hpow_dvd (1 / 2) (by rw [hjb]; simp [cmBlocks])
      have hmul_dvd := hcop.mul_dvd hpow2 hpow_half
      convert hmul_dvd using 1
      ring
    rw [← Matrix.minpoly_toLin' M]
    refine Polynomial.eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral f))
      (((monic_X_sub_C 2).mul (monic_X_sub_C _)).pow 2)
      (associated_of_dvd_dvd hmin_dvd hdvd_min)
  have hmin_rec : IsCReciprocal (minpoly ℂ (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ)) := by
    rw [hmin_eq, sq]
    have hpair : IsCReciprocal ((X - C 2) * (X - C (star (2 : ℂ))⁻¹)) :=
      isCReciprocal_pair (by norm_num)
    exact hpair.mul hpair
  refine ⟨hchar_rec, hmin_rec, fun hrev ↦ ?_⟩
  have hmap := (isCReversible_iff_jordanBlocks_map_eq cmCounterexample).mp hrev
  have hc := congrArg (Multiset.count ((2 : ℂ), 2)) hmap
  have hinv_half : ((star (1 / 2 : ℂ))⁻¹, 2) = ((2 : ℂ), 2) := by
    ext <;> norm_num
  have hc' :
      ((Module.End.jordanBlocks
          (Matrix.toLin' (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ))).map
        conjInvBlock).count (conjInvBlock ((1 / 2 : ℂ), 2)) =
      (Module.End.jordanBlocks
        (Matrix.toLin' (cmCounterexample : Matrix (Fin 8) (Fin 8) ℂ))).count ((2 : ℂ), 2) := by
    nth_rw 1 [← hinv_half] at hc
    exact hc
  rw [Multiset.count_map_eq_count' conjInvBlock _ conjInvBlock_involutive.injective, hjb] at hc'
  simp only [cmBlocks, Multiset.coe_count, List.count_cons, beq_iff_eq, Prod.mk.injEq,
    and_true, List.count_nil] at hc'
  norm_num at hc'

/-! ### Section 3.3: Dynamical classes -/

private lemma isCReversible_of_forall_root_norm_eq_one {n : ℕ} {A : SL(n, ℂ)}
    (hun : ∀ μ ∈ (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots, ‖μ‖ = 1) :
    IsCReversible A := by
  have hdet : IsUnit (A : Matrix (Fin n) (Fin n) ℂ).det := by rw [A.det_coe]; exact isUnit_one
  rw [isCReversible_iff_jordanBlocks_map_eq]
  conv_rhs =>
    rw [← Multiset.map_id
      (Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)))]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  have hp0 : p.1 ≠ 0 := Matrix.ne_zero_of_isUnit_det_of_mem_jordanBlocks hdet hp
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) p.1 :=
    Module.End.hasEigenvalue_of_mem_jordanBlocks hp
  have hroot : p.1 ∈ (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
      ← Matrix.charpoly_toLin']
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp heig
  ext
  · exact (conjInv_eq_self_iff' hp0).mpr (hun p.1 hroot)
  · rfl

/-- **Corollary `\label{EPL}` (elliptic case)**: Every elliptic element of `SL(n, ℂ)` is
`c`-reversible. -/
theorem IsElliptic.isCReversible {n : ℕ} {A : SL(n, ℂ)} (hA : IsElliptic A) :
    IsCReversible A :=
  isCReversible_of_forall_root_norm_eq_one hA.2

/-- **Corollary `\label{EPL}` (parabolic case)**: Every parabolic element of `SL(n, ℂ)` is
`c`-reversible. -/
theorem IsParabolic.isCReversible {n : ℕ} {A : SL(n, ℂ)} (hA : IsParabolic A) :
    IsCReversible A :=
  isCReversible_of_forall_root_norm_eq_one hA.2

/-- **Corollary `\label{EPL}` (loxodromic case)**: A loxodromic element `A : SL(n, ℂ)` is
`c`-reversible if and only if its characteristic polynomial is `c`-reciprocal. -/
theorem isLoxodromic_isCReversible_iff_charpoly_isCReciprocal {n : ℕ} {A : SL(n, ℂ)}
    (hA : IsLoxodromic A) :
    IsCReversible A ↔ IsCReciprocal (A : Matrix (Fin n) (Fin n) ℂ).charpoly := by
  refine ⟨fun hrev ↦ hrev.charpoly_and_minpoly_isCReciprocal.1, fun hrec ↦ ?_⟩
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)
  have hf_split : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  have hones : ∀ p ∈ f.jordanBlocks, p.2 = 1 :=
    (Module.End.isSemisimple_iff_forall_mem_jordanBlocks_eq_one hf_split).mp hA.1
  have hchar_roots :
      (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots = f.jordanBlocks.map Prod.fst := by
    have hprod : (A : Matrix (Fin n) (Fin n) ℂ).charpoly =
        (f.jordanBlocks.map fun p : ℂ × ℕ ↦ (X - C p.1) ^ p.2).prod := by
      rw [← Matrix.charpoly_toLin']
      exact Module.End.charpoly_eq_prod_jordanBlocks hf_split
    have hlin : (f.jordanBlocks.map fun p : ℂ × ℕ ↦ (X - C p.1) ^ p.2) =
        (f.jordanBlocks.map Prod.fst).map fun μ : ℂ ↦ X - C μ := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun p hp ↦ ?_
      dsimp
      rw [hones p hp, pow_one]
    rw [hprod, hlin, Polynomial.roots_multiset_prod_X_sub_C]
  have hjb_eq :
      f.jordanBlocks = (A : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.map fun μ : ℂ ↦ (μ, 1) := by
    rw [hchar_roots, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id f.jordanBlocks]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    ext
    · rfl
    · exact hones p hp
  obtain ⟨-, hroots_map⟩ := (isCReciprocal_iff_roots (Matrix.charpoly_monic _).ne_zero).mp hrec
  rw [isCReversible_iff_jordanBlocks_map_eq]
  change f.jordanBlocks.map conjInvBlock = f.jordanBlocks
  rw [hjb_eq, Multiset.map_map]
  conv_lhs => rw [hroots_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun μ _ ↦ ?_
  ext <;> simp [conjInvBlock, star_inv₀]

/-- Counterexample in `SL(3, ℂ)` to the unguarded loxodromic claim in Corollary `\label{EPL}`:
`diag(2, 1/4, 2)` is semisimple with eigenvalue `2` (`‖2‖ ≠ 1`), hence loxodromic, yet its
characteristic polynomial is not `c`-reciprocal, so it is not `c`-reversible. -/
noncomputable def eplLoxodromicCounterexample : SL(3, ℂ) :=
  ⟨Matrix.diagonal ![2, 1 / 4, 2], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num⟩

/-- Underlying `3 × 3` matrix of `eplLoxodromicCounterexample`. -/
theorem coe_eplLoxodromicCounterexample :
    (eplLoxodromicCounterexample : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![2, 1 / 4, 2] :=
  rfl

/-- `eplLoxodromicCounterexample` is loxodromic and not `c`-reversible. -/
theorem eplLoxodromicCounterexample_counterexample :
    IsLoxodromic eplLoxodromicCounterexample ∧ ¬ IsCReversible eplLoxodromicCounterexample := by
  have hchar : (eplLoxodromicCounterexample : Matrix (Fin 3) (Fin 3) ℂ).charpoly =
      (X - C 2) * ((X - C (1 / 4)) * (X - C 2)) := by
    rw [coe_eplLoxodromicCounterexample, Matrix.charpoly_diagonal]
    simp [Fin.prod_univ_three]
    ring
  have hss :
      Module.End.IsSemisimple
        (Matrix.toLin' (eplLoxodromicCounterexample : Matrix (Fin 3) (Fin 3) ℂ)) := by
    have hdiag : ∀ i : Fin 3,
        Matrix.toLin' (eplLoxodromicCounterexample : Matrix (Fin 3) (Fin 3) ℂ)
          (Pi.single i (1 : ℂ)) =
          (![(2 : ℂ), 1 / 4, 2] i) • Pi.single i (1 : ℂ) := by
      intro i
      ext j
      simp [coe_eplLoxodromicCounterexample, Matrix.mulVec_diagonal, Pi.single_apply]
      grind
    refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.mpr fun v _ ↦ ?_)
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (![(2 : ℂ), 1 / 4, 2] i) ?_
    refine Submodule.smul_mem _ _ ?_
    rw [Module.End.mem_eigenspace_iff]
    exact hdiag i
  have hroot2 :
      (2 : ℂ) ∈ (eplLoxodromicCounterexample : Matrix (Fin 3) (Fin 3) ℂ).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def, hchar]
    simp
  have hlox : IsLoxodromic eplLoxodromicCounterexample :=
    ⟨hss, ⟨2, hroot2, by norm_num⟩⟩
  refine ⟨hlox, fun hrev ↦ ?_⟩
  have hrec := (isLoxodromic_isCReversible_iff_charpoly_isCReciprocal hlox).mp hrev
  have hm := hrec.2.2 2
  rw [hchar] at hm
  have hne0 : ((X - C (2 : ℂ)) * ((X - C (1 / 4 : ℂ)) * (X - C (2 : ℂ)))) ≠ 0 := by
    rw [← hchar]; exact (Matrix.charpoly_monic _).ne_zero
  simp only [rootMultiplicity_mul hne0,
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    rootMultiplicity_X_sub_C] at hm
  have hstar2 : (star (2 : ℂ))⁻¹ = 1 / 2 := by norm_num
  rw [hstar2] at hm
  have hne1 : (1 / 2 : ℂ) ≠ 2 := by norm_num
  have hne2 : (1 / 2 : ℂ) ≠ 1 / 4 := by norm_num
  simp only [↓reduceIte, ite_eq_right hne1, ite_eq_right hne2] at hm
  omega

end Papers.arxiv_2506_15336
