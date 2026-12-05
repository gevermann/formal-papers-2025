module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Properties of Moment Polytopes and Semistability Characterization

This module formalizes Section 2 and Section 3.1 of `arXiv:2503.22633`:
- Unitary invariance and diagonalization of moment marginals;
- Zero-padding invariance (`lemma_padding_with_zeros`, Lemma 2.4);
- Equivalence invariance (`proposition_moment_polytope_embedding`, Proposition 2.5);
- Monotonicity under degeneration (`proposition_degeneration_monotone`, Proposition 2.6);
- Openness of the `SL`-semistable locus (`isOpen_isSLSemistable3`) via the uniform-marginal
  compactness bound and SVD;
- Uniform marginals characterization (`theorem_uniform_marginals`, Theorem 2.3);
- Orbit-border instability (`lemma_orbit_border`, Lemma 3.4);
- Uniform points and semistability (`lemma_tensor_semistability`, Lemma 3.1).
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-! ### Unitary Action and Spectral Diagonalization -/

/-- Any matrix `U` with `Uᴴ * U = 1` satisfies `U * Uᴴ = 1`. -/
theorem mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hU

private theorem transpose_mul_conjTranspose_transpose_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) : Uᵀ * (Uᵀ)ᴴ = 1 := by
  have h1 : (Uᴴ * U)ᵀ = (1 : Matrix (Fin n) (Fin n) ℂ)ᵀ := congrArg Matrix.transpose hU
  rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] at h1
  exact h1

private theorem conjTranspose_transpose_mul_transpose_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) : (Uᵀ)ᴴ * Uᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_mul_conjTranspose_transpose_eq_one hU)

theorem normSq3_map3_left_unitary {a b c : ℕ} {U : Matrix (Fin a) (Fin a) ℂ}
    (hU : Uᴴ * U = 1) (T : Tensor3 a b c) :
    normSq3 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) (1 : Matrix (Fin c) (Fin c) ℂ) T) =
      normSq3 T := by
  have hflat : flattening1 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ)
      (1 : Matrix (Fin c) (Fin c) ℂ) T) = flattening1 T * Uᵀ := by
    ext jk i'
    simp only [flattening1_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    calc
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          U i' i * (if jk.1 = j then 1 else 0) * (if jk.2 = k then 1 else 0) * T i j k
          = ∑ i : Fin a, U i' i * T i jk.1 jk.2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single jk.1]
            · rw [Finset.sum_eq_single jk.2]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro j _ hj; simp [Ne.symm hj]
            · simp
      _ = ∑ i : Fin a, T i jk.1 jk.2 * U i' i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have htr : ((flattening1 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ)
        (1 : Matrix (Fin c) (Fin c) ℂ) T))ᴴ *
        flattening1 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ)
          (1 : Matrix (Fin c) (Fin c) ℂ) T)).trace =
      ((flattening1 T)ᴴ * flattening1 T).trace := by
    rw [hflat, Matrix.conjTranspose_mul]
    have hUU := transpose_mul_conjTranspose_transpose_eq_one hU
    calc
      ((Uᵀ)ᴴ * (flattening1 T)ᴴ * (flattening1 T * Uᵀ)).trace
          = ((Uᵀ)ᴴ * ((flattening1 T)ᴴ * flattening1 T) * Uᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (Uᵀ)ᴴ * ((flattening1 T)ᴴ * flattening1 T)).trace :=
            Matrix.trace_mul_cycle (Uᵀ)ᴴ ((flattening1 T)ᴴ * flattening1 T) Uᵀ
      _ = ((flattening1 T)ᴴ * flattening1 T).trace := by rw [hUU, Matrix.one_mul]
  rw [trace_conjTranspose_mul_flattening1, trace_conjTranspose_mul_flattening1] at htr
  exact Complex.ofReal_injective htr

theorem normSq3_map3_mid_unitary {a b c : ℕ} {V : Matrix (Fin b) (Fin b) ℂ}
    (hV : Vᴴ * V = 1) (T : Tensor3 a b c) :
    normSq3 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V (1 : Matrix (Fin c) (Fin c) ℂ) T) =
      normSq3 T := by
  have hflat : flattening2 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V
      (1 : Matrix (Fin c) (Fin c) ℂ) T) = flattening2 T * Vᵀ := by
    ext ik j'
    simp only [flattening2_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    calc
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (if ik.1 = i then 1 else 0) * V j' j * (if ik.2 = k then 1 else 0) * T i j k
          = ∑ j : Fin b, V j' j * T ik.1 j ik.2 := by
            rw [Finset.sum_eq_single ik.1]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single ik.2]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro i _ hi; simp [Ne.symm hi]
            · simp
      _ = ∑ j : Fin b, T ik.1 j ik.2 * V j' j := by
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have htr : ((flattening2 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V
        (1 : Matrix (Fin c) (Fin c) ℂ) T))ᴴ *
        flattening2 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V
          (1 : Matrix (Fin c) (Fin c) ℂ) T)).trace =
      ((flattening2 T)ᴴ * flattening2 T).trace := by
    rw [hflat, Matrix.conjTranspose_mul]
    have hVV := transpose_mul_conjTranspose_transpose_eq_one hV
    calc
      ((Vᵀ)ᴴ * (flattening2 T)ᴴ * (flattening2 T * Vᵀ)).trace
          = ((Vᵀ)ᴴ * ((flattening2 T)ᴴ * flattening2 T) * Vᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (Vᵀ)ᴴ * ((flattening2 T)ᴴ * flattening2 T)).trace :=
            Matrix.trace_mul_cycle (Vᵀ)ᴴ ((flattening2 T)ᴴ * flattening2 T) Vᵀ
      _ = ((flattening2 T)ᴴ * flattening2 T).trace := by rw [hVV, Matrix.one_mul]
  rw [trace_conjTranspose_mul_flattening2, trace_conjTranspose_mul_flattening2] at htr
  exact Complex.ofReal_injective htr

theorem normSq3_map3_right_unitary {a b c : ℕ} {W : Matrix (Fin c) (Fin c) ℂ}
    (hW : Wᴴ * W = 1) (T : Tensor3 a b c) :
    normSq3 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) W T) =
      normSq3 T := by
  have hflat : flattening3 (map3 (1 : Matrix (Fin a) (Fin a) ℂ)
      (1 : Matrix (Fin b) (Fin b) ℂ) W T) = flattening3 T * Wᵀ := by
    ext ij k'
    simp only [flattening3_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    calc
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (if ij.1 = i then 1 else 0) * (if ij.2 = j then 1 else 0) * W k' k * T i j k
          = ∑ k : Fin c, W k' k * T ij.1 ij.2 k := by
            rw [Finset.sum_eq_single ij.1]
            · rw [Finset.sum_eq_single ij.2]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · simp
            · intro i _ hi; simp [Ne.symm hi]
            · simp
      _ = ∑ k : Fin c, T ij.1 ij.2 k * W k' k := by
            refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have htr : ((flattening3 (map3 (1 : Matrix (Fin a) (Fin a) ℂ)
        (1 : Matrix (Fin b) (Fin b) ℂ) W T))ᴴ *
        flattening3 (map3 (1 : Matrix (Fin a) (Fin a) ℂ)
          (1 : Matrix (Fin b) (Fin b) ℂ) W T)).trace =
      ((flattening3 T)ᴴ * flattening3 T).trace := by
    rw [hflat, Matrix.conjTranspose_mul]
    have hWW := transpose_mul_conjTranspose_transpose_eq_one hW
    calc
      ((Wᵀ)ᴴ * (flattening3 T)ᴴ * (flattening3 T * Wᵀ)).trace
          = ((Wᵀ)ᴴ * ((flattening3 T)ᴴ * flattening3 T) * Wᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Wᵀ * (Wᵀ)ᴴ * ((flattening3 T)ᴴ * flattening3 T)).trace :=
            Matrix.trace_mul_cycle (Wᵀ)ᴴ ((flattening3 T)ᴴ * flattening3 T) Wᵀ
      _ = ((flattening3 T)ᴴ * flattening3 T).trace := by rw [hWW, Matrix.one_mul]
  rw [trace_conjTranspose_mul_flattening3, trace_conjTranspose_mul_flattening3] at htr
  exact Complex.ofReal_injective htr

theorem normSq3_map3_unitary {a b c : ℕ}
    {U : Matrix (Fin a) (Fin a) ℂ} {V : Matrix (Fin b) (Fin b) ℂ} {W : Matrix (Fin c) (Fin c) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (T : Tensor3 a b c) :
    normSq3 (map3 U V W T) = normSq3 T := by
  have hcomp : map3 U V W T =
      map3 U (1 : Matrix (Fin b) (Fin b) ℂ) (1 : Matrix (Fin c) (Fin c) ℂ)
        (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V (1 : Matrix (Fin c) (Fin c) ℂ)
          (map3 (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) W T)) := by
    rw [map3_comp, map3_comp]
    simp
  rw [hcomp, normSq3_map3_left_unitary hU, normSq3_map3_mid_unitary hV,
    normSq3_map3_right_unitary hW]

private theorem sum_six_unitary {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (V : Matrix α α ℂ) (W : Matrix β β ℂ) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (f g : α → β → ℂ) :
    (∑ a' : α, ∑ b' : β,
      star (∑ a : α, ∑ b : β, V a' a * W b' b * f a b) *
        (∑ a : α, ∑ b : β, V a' a * W b' b * g a b)) =
    ∑ a : α, ∑ b : β, star (f a b) * g a b := by
  have hVij : ∀ a a₁ : α, (∑ a' : α, star (V a' a) * V a' a₁) = if a = a₁ then 1 else 0 := by
    intro a a₁
    have := congr_fun (congr_fun hV a) a₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have hWkk : ∀ b b₁ : β, (∑ b' : β, star (W b' b) * W b' b₁) = if b = b₁ then 1 else 0 := by
    intro b b₁
    have := congr_fun (congr_fun hW b) b₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  calc
    (∑ a' : α, ∑ b' : β,
        star (∑ a : α, ∑ b : β, V a' a * W b' b * f a b) *
          (∑ a₁ : α, ∑ b₁ : β, V a' a₁ * W b' b₁ * g a₁ b₁))
        = ∑ x : α × β, ∑ y : α × β, ∑ z : α × β,
            (star (V x.1 y.1) * V x.1 z.1) * (star (W x.2 y.2) * W x.2 z.2) *
              (star (f y.1 y.2) * g z.1 z.2) := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => by ring
    _ = ∑ y : α × β, ∑ z : α × β, ∑ x : α × β,
          (star (V x.1 y.1) * V x.1 z.1) * (star (W x.2 y.2) * W x.2 z.2) *
            (star (f y.1 y.2) * g z.1 z.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ y : α × β, ∑ z : α × β,
          ((∑ a' : α, star (V a' y.1) * V a' z.1) *
            (∑ b' : β, star (W b' y.2) * W b' z.2)) *
            (star (f y.1 y.2) * g z.1 z.2) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : α, ∑ b : β, star (f a b) * g a b := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp_rw [hVij, hWkk]
          simp

theorem flattening1_map3_unitary {a b c : ℕ}
    {V : Matrix (Fin b) (Fin b) ℂ} {W : Matrix (Fin c) (Fin c) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (A : Matrix (Fin a) (Fin a) ℂ) (T : Tensor3 a b c) :
    (flattening1 (map3 A V W T))ᴴ * flattening1 (map3 A V W T) =
      (Aᵀ)ᴴ * ((flattening1 T)ᴴ * flattening1 T) * Aᵀ := by
  have h1 : (flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T))ᴴ *
      flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T) =
      (flattening1 T)ᴴ * flattening1 T := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flattening1_apply, map3_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ (idx : Fin a) j' k',
        (∑ i₁ : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (if idx = i₁ then 1 else 0) * V j' j * W k' k * T i₁ j k) =
        ∑ j : Fin b, ∑ k : Fin c, V j' j * W k' k * T idx j k := by
      intro idx j' k'
      rw [Finset.sum_eq_single idx]
      · simp
      · intro i₁ _ hi₁; simp [Ne.symm hi₁]
      · simp
    simp_rw [hinner]
    exact sum_six_unitary V W hV hW (fun j k => T i j k) (fun j k => T i' j k)
  have hcomp : map3 A V W T =
      map3 A (1 : Matrix (Fin b) (Fin b) ℂ) (1 : Matrix (Fin c) (Fin c) ℂ)
        (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T) := by
    rw [map3_comp]; simp
  have hflat : flattening1 (map3 A (1 : Matrix (Fin b) (Fin b) ℂ)
      (1 : Matrix (Fin c) (Fin c) ℂ) (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T)) =
      flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T) * Aᵀ := by
    ext jk i'
    simp only [flattening1_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    calc
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          A i' i * (if jk.1 = j then 1 else 0) * (if jk.2 = k then 1 else 0) *
            map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T i j k
          = ∑ i : Fin a, A i' i * map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T i jk.1 jk.2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single jk.1]
            · rw [Finset.sum_eq_single jk.2]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro j _ hj; simp [Ne.symm hj]
            · simp
      _ = ∑ i : Fin a, map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T i jk.1 jk.2 * A i' i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc
    (flattening1 (map3 A V W T))ᴴ * flattening1 (map3 A V W T)
        = (flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T) * Aᵀ)ᴴ *
            (flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T) * Aᵀ) := by
          rw [hcomp, hflat]
    _ = (Aᵀ)ᴴ * ((flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T))ᴴ *
            flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) V W T)) * Aᵀ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (Aᵀ)ᴴ * ((flattening1 T)ᴴ * flattening1 T) * Aᵀ := by rw [h1]

theorem flattening2_map3_unitary {a b c : ℕ}
    {U : Matrix (Fin a) (Fin a) ℂ} {W : Matrix (Fin c) (Fin c) ℂ}
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (B : Matrix (Fin b) (Fin b) ℂ) (T : Tensor3 a b c) :
    (flattening2 (map3 U B W T))ᴴ * flattening2 (map3 U B W T) =
      (Bᵀ)ᴴ * ((flattening2 T)ᴴ * flattening2 T) * Bᵀ := by
  have h1 : (flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T))ᴴ *
      flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T) =
      (flattening2 T)ᴴ * flattening2 T := by
    ext j j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flattening2_apply, map3_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ (idx : Fin b) i' k',
        (∑ i : Fin a, ∑ j₁ : Fin b, ∑ k : Fin c,
          U i' i * (if idx = j₁ then 1 else 0) * W k' k * T i j₁ k) =
        ∑ i : Fin a, ∑ k : Fin c, U i' i * W k' k * T i idx k := by
      intro idx i' k'
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single idx]
      · simp [mul_assoc]
      · intro j₁ _ hj₁; simp [Ne.symm hj₁]
      · simp
    simp_rw [hinner]
    exact sum_six_unitary U W hU hW (fun i k => T i j k) (fun i k => T i j' k)
  have hcomp : map3 U B W T =
      map3 (1 : Matrix (Fin a) (Fin a) ℂ) B (1 : Matrix (Fin c) (Fin c) ℂ)
        (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T) := by
    rw [map3_comp]; simp
  have hflat : flattening2 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) B
      (1 : Matrix (Fin c) (Fin c) ℂ) (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T)) =
      flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T) * Bᵀ := by
    ext ik j'
    simp only [flattening2_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    calc
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (if ik.1 = i then 1 else 0) * B j' j * (if ik.2 = k then 1 else 0) *
            map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T i j k
          = ∑ j : Fin b, B j' j * map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T ik.1 j ik.2 := by
            rw [Finset.sum_eq_single ik.1]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single ik.2]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro i _ hi; simp [Ne.symm hi]
            · simp
      _ = ∑ j : Fin b, map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T ik.1 j ik.2 * B j' j := by
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc
    (flattening2 (map3 U B W T))ᴴ * flattening2 (map3 U B W T)
        = (flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T) * Bᵀ)ᴴ *
            (flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T) * Bᵀ) := by
          rw [hcomp, hflat]
    _ = (Bᵀ)ᴴ * ((flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T))ᴴ *
            flattening2 (map3 U (1 : Matrix (Fin b) (Fin b) ℂ) W T)) * Bᵀ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (Bᵀ)ᴴ * ((flattening2 T)ᴴ * flattening2 T) * Bᵀ := by rw [h1]

theorem flattening3_map3_unitary {a b c : ℕ}
    {U : Matrix (Fin a) (Fin a) ℂ} {V : Matrix (Fin b) (Fin b) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (C : Matrix (Fin c) (Fin c) ℂ) (T : Tensor3 a b c) :
    (flattening3 (map3 U V C T))ᴴ * flattening3 (map3 U V C T) =
      (Cᵀ)ᴴ * ((flattening3 T)ᴴ * flattening3 T) * Cᵀ := by
  have h1 : (flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T))ᴴ *
      flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T) =
      (flattening3 T)ᴴ * flattening3 T := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flattening3_apply, map3_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ (idx : Fin c) i' j',
        (∑ i : Fin a, ∑ j : Fin b, ∑ k₁ : Fin c,
          U i' i * V j' j * (if idx = k₁ then 1 else 0) * T i j k₁) =
        ∑ i : Fin a, ∑ j : Fin b, U i' i * V j' j * T i j idx := by
      intro idx i' j'
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single idx]
      · simp [mul_assoc]
      · intro k₁ _ hk₁; simp [Ne.symm hk₁]
      · simp
    simp_rw [hinner]
    exact sum_six_unitary U V hU hV (fun i j => T i j k) (fun i j => T i j k')
  have hcomp : map3 U V C T =
      map3 (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) C
        (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T) := by
    rw [map3_comp]; simp
  have hflat : flattening3 (map3 (1 : Matrix (Fin a) (Fin a) ℂ)
      (1 : Matrix (Fin b) (Fin b) ℂ) C (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T)) =
      flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T) * Cᵀ := by
    ext ij k'
    simp only [flattening3_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    calc
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (if ij.1 = i then 1 else 0) * (if ij.2 = j then 1 else 0) * C k' k *
            map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T i j k
          = ∑ k : Fin c, C k' k * map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T ij.1 ij.2 k := by
            rw [Finset.sum_eq_single ij.1]
            · rw [Finset.sum_eq_single ij.2]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · simp
            · intro i _ hi; simp [Ne.symm hi]
            · simp
      _ = ∑ k : Fin c, map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T ij.1 ij.2 k * C k' k := by
            refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  calc
    (flattening3 (map3 U V C T))ᴴ * flattening3 (map3 U V C T)
        = (flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T) * Cᵀ)ᴴ *
            (flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T) * Cᵀ) := by
          rw [hcomp, hflat]
    _ = (Cᵀ)ᴴ * ((flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T))ᴴ *
            flattening3 (map3 U V (1 : Matrix (Fin c) (Fin c) ℂ) T)) * Cᵀ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (Cᵀ)ᴴ * ((flattening3 T)ᴴ * flattening3 T) * Cᵀ := by rw [h1]

theorem specHerm_conj_unitary {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {U : Matrix (Fin n) (Fin n) ℂ} (_hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hUMU : (Uᴴ * M * U).IsHermitian) :
    specHerm hUMU = specHerm hM := by
  have hchar : (Uᴴ * M * U).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have heig : hUMU.eigenvalues = hM.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hUMU hM).mpr hchar
  ext i
  simp only [specHerm_apply, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, heig]

theorem specMoment3_map3_unitary {a b c : ℕ}
    {U : Matrix (Fin a) (Fin a) ℂ} {V : Matrix (Fin b) (Fin b) ℂ} {W : Matrix (Fin c) (Fin c) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (T : Tensor3 a b c) :
    specMoment3 (map3 U V W T) = specMoment3 T := by
  have hnorm : normSq3 (map3 U V W T) = normSq3 T := normSq3_map3_unitary hU hV hW T
  have hm1 : momentMarginal1 (map3 U V W T) = (Uᵀ)ᴴ * momentMarginal1 T * Uᵀ := by
    simp only [momentMarginal1_eq, hnorm, flattening1_map3_unitary hV hW U T, Matrix.smul_mul,
      Matrix.mul_smul]
  have hm2 : momentMarginal2 (map3 U V W T) = (Vᵀ)ᴴ * momentMarginal2 T * Vᵀ := by
    simp only [momentMarginal2_eq, hnorm, flattening2_map3_unitary hU hW V T, Matrix.smul_mul,
      Matrix.mul_smul]
  have hm3 : momentMarginal3 (map3 U V W T) = (Wᵀ)ᴴ * momentMarginal3 T * Wᵀ := by
    simp only [momentMarginal3_eq, hnorm, flattening3_map3_unitary hU hV W T, Matrix.smul_mul,
      Matrix.mul_smul]
  rw [specMoment3_eq, specMoment3_eq]
  have h1 : ((Uᵀ)ᴴ * momentMarginal1 T * Uᵀ).IsHermitian := by
    rw [← hm1]; exact momentMarginal1_isHermitian _
  have h2 : ((Vᵀ)ᴴ * momentMarginal2 T * Vᵀ).IsHermitian := by
    rw [← hm2]; exact momentMarginal2_isHermitian _
  have h3 : ((Wᵀ)ᴴ * momentMarginal3 T * Wᵀ).IsHermitian := by
    rw [← hm3]; exact momentMarginal3_isHermitian _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (specHerm_congr (momentMarginal1_isHermitian _) h1 hm1).trans
      (specHerm_conj_unitary (momentMarginal1_isHermitian T)
        (conjTranspose_transpose_mul_transpose_eq_one hU)
        (transpose_mul_conjTranspose_transpose_eq_one hU) h1)
  · exact (specHerm_congr (momentMarginal2_isHermitian _) h2 hm2).trans
      (specHerm_conj_unitary (momentMarginal2_isHermitian T)
        (conjTranspose_transpose_mul_transpose_eq_one hV)
        (transpose_mul_conjTranspose_transpose_eq_one hV) h2)
  · exact (specHerm_congr (momentMarginal3_isHermitian _) h3 hm3).trans
      (specHerm_conj_unitary (momentMarginal3_isHermitian T)
        (conjTranspose_transpose_mul_transpose_eq_one hW)
        (transpose_mul_conjTranspose_transpose_eq_one hW) h3)

/-- For a Hermitian matrix `M`, there is a unitary matrix `V` diagonalizing `M` in
non-increasing eigenvalue order: `Vᴴ * M * V = diagonal (specHerm hM)`. -/
theorem exists_unitary_conj_eq_diagonal_specHerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * M * V = Matrix.diagonal (fun i => (specHerm hM i : ℂ)) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Fin n → Fin n := fun j => e (Fin.cast (Fintype.card_fin n).symm j)
  have hσ_inj : Function.Injective σ :=
    e.injective.comp (Fin.cast_injective _)
  let U : Matrix (Fin n) (Fin n) ℂ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = σ j then 1 else 0
  let V : Matrix (Fin n) (Fin n) ℂ := U * P
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hM.eigenvectorUnitary.prop
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU2 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hP1 : Pᴴ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte, star_one, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : σ i ≠ σ j := fun h => hij (hσ_inj h)
        simp [hij, hne]
    · intro k _ hk
      simp [hk]
    · simp
  have hP2 : P * Pᴴ = 1 := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hP1
  refine ⟨V, ?_, ?_, ?_⟩
  · calc
      Vᴴ * V = Pᴴ * (Uᴴ * U) * P := by simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hP1]
  · calc
      V * Vᴴ = U * (P * Pᴴ) * Uᴴ := by simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hP2, Matrix.mul_one, hU2]
  · have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
      have h := hM.conjStarAlgAut_star_eigenvectorUnitary
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc, Function.comp_def] using h
    calc
      Vᴴ * M * V = Pᴴ * (Uᴴ * M * U) * P := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * P) := by
          rw [hdiag, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (specHerm hM i : ℂ)) := by
          ext i j
          simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
            Matrix.diagonal_apply]
          rw [Finset.sum_eq_single (σ i)]
          · simp only [↓reduceIte, star_one, one_mul]
            rw [Finset.sum_eq_single (σ i)]
            · simp only [↓reduceIte]
              by_cases hij : i = j
              · subst hij
                simp only [↓reduceIte, mul_one]
                congr 1
                simp [specHerm, Matrix.IsHermitian.eigenvalues, σ, e]
              · have hne : σ i ≠ σ j := fun h => hij (hσ_inj h)
                simp [hij, hne]
            · intro x _ hx; simp [Ne.symm hx]
            · simp
          · intro k _ hk
            simp [hk]
          · simp

/-- Any tensor `T` can be transformed by unitary matrices into one whose three moment marginals
are diagonal with non-increasingly ordered spectra. -/
theorem exists_unitary_momentMarginal_eq_diagonal {a b c : ℕ} (T : Tensor3 a b c) :
    ∃ (U₁ : Matrix (Fin a) (Fin a) ℂ) (U₂ : Matrix (Fin b) (Fin b) ℂ)
      (U₃ : Matrix (Fin c) (Fin c) ℂ),
      U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ U₃ᴴ * U₃ = 1 ∧
      let S := map3 U₁ U₂ U₃ T
      momentMarginal1 S =
        Matrix.diagonal (fun i => (specHerm (momentMarginal1_isHermitian T) i : ℂ)) ∧
      momentMarginal2 S =
        Matrix.diagonal (fun j => (specHerm (momentMarginal2_isHermitian T) j : ℂ)) ∧
      momentMarginal3 S =
        Matrix.diagonal (fun k => (specHerm (momentMarginal3_isHermitian T) k : ℂ)) := by
  rcases exists_unitary_conj_eq_diagonal_specHerm (momentMarginal1_isHermitian T) with
    ⟨V₁, hV₁, _, hd₁⟩
  rcases exists_unitary_conj_eq_diagonal_specHerm (momentMarginal2_isHermitian T) with
    ⟨V₂, hV₂, _, hd₂⟩
  rcases exists_unitary_conj_eq_diagonal_specHerm (momentMarginal3_isHermitian T) with
    ⟨V₃, hV₃, _, hd₃⟩
  have hU₁ : (V₁ᵀ)ᴴ * V₁ᵀ = 1 := conjTranspose_transpose_mul_transpose_eq_one hV₁
  have hU₂ : (V₂ᵀ)ᴴ * V₂ᵀ = 1 := conjTranspose_transpose_mul_transpose_eq_one hV₂
  have hU₃ : (V₃ᵀ)ᴴ * V₃ᵀ = 1 := conjTranspose_transpose_mul_transpose_eq_one hV₃
  refine ⟨V₁ᵀ, V₂ᵀ, V₃ᵀ, hU₁, hU₂, hU₃, ?_⟩
  have hnorm : normSq3 (map3 V₁ᵀ V₂ᵀ V₃ᵀ T) = normSq3 T :=
    normSq3_map3_unitary hU₁ hU₂ hU₃ T
  refine ⟨?_, ?_, ?_⟩
  · simpa [momentMarginal1_eq, hnorm, flattening1_map3_unitary hU₂ hU₃ V₁ᵀ T,
      Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul] using hd₁
  · simpa [momentMarginal2_eq, hnorm, flattening2_map3_unitary hU₁ hU₃ V₂ᵀ T,
      Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul] using hd₂
  · simpa [momentMarginal3_eq, hnorm, flattening3_map3_unitary hU₁ hU₂ V₃ᵀ T,
      Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul] using hd₃

/-! ### Density of GL in Matrix Space -/

/-- `GL_n(ℂ)` is dense in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem dense_generalLinearGroup (n : ℕ) :
    Dense {M : Matrix (Fin n) (Fin n) ℂ | IsUnit M.det} := by
  intro M
  rw [mem_closure_iff_nhds]
  intro U hU
  let p : Polynomial ℂ := Matrix.charpoly (-M)
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
  have htend : Tendsto (fun k : ℕ => M + (((k : ℂ) + 1)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ))
      atTop (𝓝 M) := by
    have h0 : Tendsto (fun k : ℕ => (((k : ℂ) + 1)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one] using hcomp
    have htend1 : Tendsto (fun k : ℕ =>
        M + (((k : ℂ) + 1)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ)) atTop
        (𝓝 (M + (0 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) :=
      tendsto_const_nhds.add (h0.smul tendsto_const_nhds)
    simpa using htend1
  have hmemU : ∀ᶠ k : ℕ in atTop,
      M + (((k : ℂ) + 1)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ U :=
    htend hU
  have hne_root : ∀ᶠ k : ℕ in atTop, p.eval (((k : ℂ) + 1)⁻¹) ≠ 0 := by
    have hinj : Function.Injective (fun k : ℕ => ((k : ℂ) + 1)⁻¹) := by
      intro k₁ k₂ hk
      have heq : (k₁ : ℂ) + 1 = (k₂ : ℂ) + 1 := inv_injective hk
      exact_mod_cast add_right_cancel heq
    have hfin : ((fun k : ℕ => ((k : ℂ) + 1)⁻¹) ⁻¹' (p.roots.toFinset : Set ℂ)).Finite :=
      (p.roots.toFinset.finite_toSet).preimage hinj.injOn
    rw [eventually_atTop]
    rcases hfin.bddAbove with ⟨N, hN⟩
    refine ⟨N + 1, fun k hk hzero => ?_⟩
    have hmem : k ∈ (fun k : ℕ => ((k : ℂ) + 1)⁻¹) ⁻¹' (p.roots.toFinset : Set ℂ) := by
      change ((k : ℂ) + 1)⁻¹ ∈ (p.roots.toFinset : Set ℂ)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact hzero
    have hle : k ≤ N := hN hmem
    omega
  rcases (hmemU.and hne_root).exists with ⟨k, hkU, hk_ne⟩
  refine ⟨M + (((k : ℂ) + 1)⁻¹) • 1, hkU, ?_⟩
  rw [Set.mem_ofPred_eq, isUnit_iff_ne_zero]
  have hdet : (M + (((k : ℂ) + 1)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      p.eval (((k : ℂ) + 1)⁻¹) := by
    have h1 : M + (((k : ℂ) + 1)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.scalar (Fin n) (((k : ℂ) + 1)⁻¹) - (-M) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, sub_neg_eq_add, add_comm]
    rw [h1, ← Matrix.eval_charpoly]
  rw [hdet]
  exact hk_ne

/-- Every restriction `S ≤ T` in `Tensor3 a b c` lies in `closure (glOrbit3 T)`. -/
theorem restrictsTo3_subset_closure_glOrbit3 {a b c : ℕ} {T S : Tensor3 a b c}
    (h : RestrictsTo3 T S) : S ∈ closure (glOrbit3 T) := by
  rcases h with ⟨A, B, C, rfl⟩
  have hmemA : A ∈ closure {M : Matrix (Fin a) (Fin a) ℂ | IsUnit M.det} :=
    dense_generalLinearGroup a A
  have hmemB : B ∈ closure {M : Matrix (Fin b) (Fin b) ℂ | IsUnit M.det} :=
    dense_generalLinearGroup b B
  have hmemC : C ∈ closure {M : Matrix (Fin c) (Fin c) ℂ | IsUnit M.det} :=
    dense_generalLinearGroup c C
  let f : (Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ ×
      Matrix (Fin c) (Fin c) ℂ) → Tensor3 a b c :=
    fun X => map3 X.1 X.2.1 X.2.2 T
  have hf : Continuous f := continuous_map3_left T
  have hprod : (A, B, C) ∈ closure
      ({M : Matrix (Fin a) (Fin a) ℂ | IsUnit M.det} ×ˢ
       ({M : Matrix (Fin b) (Fin b) ℂ | IsUnit M.det} ×ˢ
        {M : Matrix (Fin c) (Fin c) ℂ | IsUnit M.det})) := by
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨hmemA, hmemB, hmemC⟩
  have himg := image_closure_subset_closure_image hf ⟨(A, B, C), hprod, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨⟨X₁, X₂, X₃⟩, ⟨h1, h2, h3⟩, rfl⟩
  exact ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero X₁ (isUnit_iff_ne_zero.mp h1),
    Matrix.GeneralLinearGroup.mkOfDetNeZero X₂ (isUnit_iff_ne_zero.mp h2),
    Matrix.GeneralLinearGroup.mkOfDetNeZero X₃ (isUnit_iff_ne_zero.mp h3)), rfl⟩

/-! ### Section 2.2: Zero-Padding, Embedding, and Degeneration Monotonicity -/

private theorem list_ofFn_specHerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    List.ofFn (specHerm hM) = List.ofFn hM.eigenvalues₀ := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp [specHerm_apply]

private theorem multiset_map_re_charpoly_roots {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    M.charpoly.roots.map RCLike.re = (List.ofFn hM.eigenvalues₀ : Multiset ℝ) := by
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  have hcoe := congrArg (fun l : List ℝ => (l : Multiset ℝ)) hsort
  simpa [Multiset.sort_eq] using hcoe

theorem specHerm_blockDiag_zero {m x : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hM_psd : M.PosSemidef)
    (B : Matrix (Fin (m + x)) (Fin (m + x)) ℂ)
    (hB_def : B = (Matrix.fromBlocks M (0 : Matrix (Fin m) (Fin x) ℂ) 0 0).reindex
      finSumFinEquiv finSumFinEquiv)
    (hB : B.IsHermitian) :
    specHerm hB = padVec (m + x) (specHerm hM) := by
  have hchar : B.charpoly = M.charpoly * Polynomial.X ^ x := by
    rw [hB_def, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
    congr 1
    simp [Matrix.charpoly, Matrix.det_diagonal]
  have hM_ne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hX_ne : (Polynomial.X : Polynomial ℂ) ^ x ≠ 0 := pow_ne_zero x Polynomial.X_ne_zero
  have hroots : B.charpoly.roots = M.charpoly.roots + Multiset.replicate x (0 : ℂ) := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hM_ne hX_ne), Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton]
  have hB_re : B.charpoly.roots.map RCLike.re =
      (List.ofFn hM.eigenvalues₀ ++ List.replicate x (0 : ℝ) : Multiset ℝ) := by
    rw [hroots, Multiset.map_add, multiset_map_re_charpoly_roots hM, Multiset.map_replicate,
      map_zero, ← Multiset.coe_replicate, ← Multiset.coe_add]
  have hpair_ge : (List.ofFn hM.eigenvalues₀ ++ List.replicate x (0 : ℝ)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [← List.sortedGE_iff_pairwise]
      exact hM.eigenvalues₀_antitone.sortedGE_ofFn
    · rw [List.pairwise_replicate]
      exact Or.inr le_rfl
    · intro a ha b hb
      rw [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      rw [List.mem_replicate] at hb
      rw [hb.2]
      exact hM_psd.eigenvalues₀_nonneg i
  have hpair_dec : (List.ofFn hM.eigenvalues₀ ++ List.replicate x (0 : ℝ)).Pairwise
      (fun a b => decide (a ≥ b) = true) := by
    simpa [decide_eq_true_eq] using hpair_ge
  have hlist : List.ofFn (specHerm hB) = List.ofFn hM.eigenvalues₀ ++ List.replicate x (0 : ℝ) := by
    rw [list_ofFn_specHerm hB, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hB_re,
      Multiset.coe_sort]
    exact List.mergeSort_of_pairwise hpair_dec
  ext i
  have hget := congrArg (fun l : List ℝ => l[i.1]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at hget
  by_cases him : (i : ℕ) < m
  · have hget' : some (specHerm hB i) =
        (List.ofFn hM.eigenvalues₀)[i.1]? := by
      rw [hget, List.getElem?_append_left (by simp [him])]
    have him' : (i : ℕ) < (List.ofFn hM.eigenvalues₀).length := by simp [him]
    rw [List.getElem?_eq_getElem him', List.getElem_ofFn] at hget'
    have hval := Option.some.inj hget'
    simpa [padVec_apply, him, specHerm_apply] using hval
  · rw [List.getElem?_append_right (by simp; omega)] at hget
    simp only [List.length_ofFn, Fintype.card_fin] at hget
    rw [List.getElem?_replicate] at hget
    split_ifs at hget
    · simp only [Option.some.injEq] at hget
      simpa [padVec_apply, him] using hget

private theorem exists_cols_linearIndependent_of_le_rank {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) {s : ℕ} (hs : s ≤ M.rank) :
    ∃ κ : Fin s → n, LinearIndependent ℂ (fun j => M.col (κ j)) := by
  classical
  obtain ⟨ι, κ₀, hκ₀, hspan, hli⟩ := exists_linearIndependent' ℂ M.col
  have : Finite ι := Finite.of_injective κ₀ hκ₀
  let _ : Fintype ι := Fintype.ofFinite ι
  have hle_card : M.rank ≤ Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan]
    exact (finrank_span_le_card _).trans (by
      convert Fintype.card_range_le (M.col ∘ κ₀)
      rw [Set.toFinset_card])
  have hs_le : s ≤ Fintype.card ι := hs.trans hle_card
  let e : Fin s → ι := fun j => (Fintype.equivFin ι).symm (Fin.castLE hs_le j)
  have he : Function.Injective e :=
    (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hs_le)
  exact ⟨κ₀ ∘ e, hli.comp e he⟩

/-- Rank characterization via vanishing of `(r + 1) × (r + 1)` minors. -/
theorem rank_le_iff_all_submatrix_det_eq_zero {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℂ) (r : ℕ) :
    M.rank ≤ r ↔
      ∀ (ρ : Fin (r + 1) → m) (κ : Fin (r + 1) → n), (M.submatrix ρ κ).det = 0 := by
  classical
  have _ : Fintype m := Fintype.ofFinite m
  constructor
  · intro hr ρ κ
    by_contra hdet
    have hunit : IsUnit (M.submatrix ρ κ).det := isUnit_iff_ne_zero.mpr hdet
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (M.submatrix ρ κ)⁻¹
    have hmul : (M.submatrix ρ κ) * B = 1 := Matrix.mul_nonsing_inv _ hunit
    have hsurj : (M.submatrix ρ κ).mulVec.Surjective := fun v =>
      ⟨B *ᵥ v, by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]⟩
    have hcard : (M.submatrix ρ κ).rank = Fintype.card (Fin (r + 1)) :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
    have hle : (M.submatrix ρ κ).rank ≤ M.rank := Matrix.rank_submatrix_le M ρ κ
    rw [hcard, Fintype.card_fin] at hle
    omega
  · intro hzero
    by_contra hgt
    have hr1 : r + 1 ≤ M.rank := Nat.lt_of_not_ge hgt
    obtain ⟨κ, hκ⟩ := exists_cols_linearIndependent_of_le_rank M hr1
    have hT_rank : (M.submatrix id κ)ᵀ.rank = r + 1 := by
      have hli_row : LinearIndependent ℂ (M.submatrix id κ)ᵀ.row := hκ
      simpa using hli_row.rank_matrix
    obtain ⟨ρ, hρ⟩ := exists_cols_linearIndependent_of_le_rank (M.submatrix id κ)ᵀ hT_rank.ge
    have hsub_rank : (M.submatrix ρ κ).rank = Fintype.card (Fin (r + 1)) := by
      have hli_row : LinearIndependent ℂ (M.submatrix ρ κ).row := hρ
      exact hli_row.rank_matrix
    have hsurj : (M.submatrix ρ κ).mulVec.Surjective :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr hsub_rank
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      Matrix.of fun i j => Classical.choose (hsurj (Pi.single j 1)) i
    have hmul : (M.submatrix ρ κ) * B = 1 := by
      ext i j
      have hc := Classical.choose_spec (hsurj (Pi.single j 1))
      have hci := congr_fun hc i
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, B, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hci
    have hdet_mul := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, hzero ρ κ, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul

/-- The set of `m × n` complex matrices of rank `≤ r` is closed in the Euclidean topology. -/
theorem isClosed_rank_le (m n : Type*) [Finite m] [Fintype n] (r : ℕ) :
    IsClosed {M : Matrix m n ℂ | M.rank ≤ r} := by
  have heq : {M : Matrix m n ℂ | M.rank ≤ r} =
      ⋂ (ρ : Fin (r + 1) → m) (κ : Fin (r + 1) → n),
        {M : Matrix m n ℂ | (M.submatrix ρ κ).det = 0} := by
    ext M
    simp [rank_le_iff_all_submatrix_det_eq_zero]
  rw [heq]
  refine isClosed_iInter fun ρ => isClosed_iInter fun κ => ?_
  have hcont : Continuous (fun M : Matrix m n ℂ => (M.submatrix ρ κ).det) := by
    simp only [Matrix.det_apply]
    fun_prop
  exact isClosed_eq hcont continuous_const

/-- Matrix embedding `ℂ^n` into the first `n` coordinates of `ℂ^n'`. -/
@[expose] def embedMat (n n' : ℕ) : Matrix (Fin n') (Fin n) ℂ :=
  fun i' i => if (i' : ℕ) = (i : ℕ) then 1 else 0

/-- Matrix projecting `ℂ^n'` onto its first `n` coordinates in `ℂ^n`. -/
@[expose] def projMat (n n' : ℕ) : Matrix (Fin n) (Fin n') ℂ :=
  fun i i' => if (i : ℕ) = (i' : ℕ) then 1 else 0

/-- Coordinate projection of a `Tensor3 a' b' c'` onto its top-left `a × b × c` block. -/
@[expose] def projTensor3 (a b c : ℕ) {a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (R : Tensor3 a' b' c') : Tensor3 a b c :=
  fun i j k => R (Fin.castLE ha i) (Fin.castLE hb j) (Fin.castLE hc k)

theorem projTensor3_apply (a b c : ℕ) {a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (R : Tensor3 a' b' c')
    (i : Fin a) (j : Fin b) (k : Fin c) :
    projTensor3 a b c ha hb hc R i j k = R (Fin.castLE ha i) (Fin.castLE hb j) (Fin.castLE hc k) :=
  rfl

theorem projTensor3_eq (a b c : ℕ) {a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (R : Tensor3 a' b' c') :
    projTensor3 a b c ha hb hc R =
      fun i j k => R (Fin.castLE ha i) (Fin.castLE hb j) (Fin.castLE hc k) := rfl

theorem padTensor3_eq_map3 {a b c a' b' c' : ℕ} (T : Tensor3 a b c) :
    padTensor3 a' b' c' T = map3 (embedMat a a') (embedMat b b') (embedMat c c') T := by
  ext i' j' k'
  simp only [padTensor3_apply, map3_apply, embedMat]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i'.1, h.1⟩]
    · rw [Finset.sum_eq_single ⟨j'.1, h.2.1⟩]
      · rw [Finset.sum_eq_single ⟨k'.1, h.2.2⟩]
        · simp
        · intro k _ hk
          have hne : (k'.1 : ℕ) ≠ k.1 := fun heq => hk (Fin.ext heq.symm)
          simp [hne]
        · simp
      · intro j _ hj
        have hne : (j'.1 : ℕ) ≠ j.1 := fun heq => hj (Fin.ext heq.symm)
        simp [hne]
      · simp
    · intro i _ hi
      have hne : (i'.1 : ℕ) ≠ i.1 := fun heq => hi (Fin.ext heq.symm)
      simp [hne]
    · simp
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i'.1 = i.1
    · by_cases hj : j'.1 = j.1
      · by_cases hk : k'.1 = k.1
        · exfalso; exact h ⟨hi ▸ i.isLt, hj ▸ j.isLt, hk ▸ k.isLt⟩
        · simp [hk]
      · simp [hj]
    · simp [hi]

theorem projTensor3_eq_map3 {a b c a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (R : Tensor3 a' b' c') :
    projTensor3 a b c ha hb hc R = map3 (projMat a a') (projMat b b') (projMat c c') R := by
  ext i j k
  simp only [projTensor3, map3_apply, projMat]
  rw [Finset.sum_eq_single (Fin.castLE ha i)]
  · rw [Finset.sum_eq_single (Fin.castLE hb j)]
    · rw [Finset.sum_eq_single (Fin.castLE hc k)]
      · simp
      · intro k' _ hk'
        have hne : (k.1 : ℕ) ≠ k'.1 := fun heq => hk' (Fin.ext heq.symm)
        simp [hne]
      · simp
    · intro j' _ hj'
      have hne : (j.1 : ℕ) ≠ j'.1 := fun heq => hj' (Fin.ext heq.symm)
      simp [hne]
    · simp
  · intro i' _ hi'
    have hne : (i.1 : ℕ) ≠ i'.1 := fun heq => hi' (Fin.ext heq.symm)
    simp [hne]
  · simp

private theorem sum_dite_lt {R : Type*} [AddCommMonoid R] {n n' : ℕ} (hn : n ≤ n')
    (f : Fin n → R) :
    (∑ i' : Fin n', if h : (i' : ℕ) < n then f ⟨i', h⟩ else 0) = ∑ i : Fin n, f i := by
  have hsub : (∑ i' : Fin n', if h : (i' : ℕ) < n then f ⟨i', h⟩ else 0) =
      ∑ i' ∈ Finset.univ.filter (fun i' : Fin n' => (i' : ℕ) < n),
        if h : (i' : ℕ) < n then f ⟨i', h⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i' _ hni'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hni'
    simp [hni']
  rw [hsub]
  symm
  refine Finset.sum_nbij (Fin.castLE hn) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i' hi'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact ⟨⟨i', hi'⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _; simp

theorem normSq3_padTensor3 {a b c a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (T : Tensor3 a b c) :
    normSq3 (padTensor3 a' b' c' T) = normSq3 T := by
  rw [normSq3_eq, normSq3_eq]
  simp_rw [padTensor3_apply]
  have h1 : ∀ i' : Fin a',
      (∑ j' : Fin b', ∑ k' : Fin c',
        ‖if h : (i' : ℕ) < a ∧ (j' : ℕ) < b ∧ (k' : ℕ) < c then
          T ⟨i', h.1⟩ ⟨j', h.2.1⟩ ⟨k', h.2.2⟩ else 0‖ ^ 2) =
      if hi : (i' : ℕ) < a then ∑ j : Fin b, ∑ k : Fin c, ‖T ⟨i', hi⟩ j k‖ ^ 2 else 0 := by
    intro i'
    split_ifs with hi
    · have h2 : ∀ j' : Fin b',
          (∑ k' : Fin c',
            ‖if h : (i' : ℕ) < a ∧ (j' : ℕ) < b ∧ (k' : ℕ) < c then
              T ⟨i', h.1⟩ ⟨j', h.2.1⟩ ⟨k', h.2.2⟩ else 0‖ ^ 2) =
          if hj : (j' : ℕ) < b then ∑ k : Fin c, ‖T ⟨i', hi⟩ ⟨j', hj⟩ k‖ ^ 2 else 0 := by
        intro j'
        split_ifs with hj
        · have h3 : (∑ k' : Fin c',
              ‖if h : (i' : ℕ) < a ∧ (j' : ℕ) < b ∧ (k' : ℕ) < c then
                T ⟨i', h.1⟩ ⟨j', h.2.1⟩ ⟨k', h.2.2⟩ else 0‖ ^ 2) =
              ∑ k' : Fin c', if hk : (k' : ℕ) < c then
                ‖T ⟨i', hi⟩ ⟨j', hj⟩ ⟨k', hk⟩‖ ^ 2 else 0 :=
            Finset.sum_congr rfl fun k' _ => by
              by_cases hk : (k' : ℕ) < c <;> simp [hi, hj, hk]
          rw [h3]; exact sum_dite_lt hc (fun k => ‖T ⟨i', hi⟩ ⟨j', hj⟩ k‖ ^ 2)
        · exact Finset.sum_eq_zero fun k' _ => by simp [hj]
      simp_rw [h2]; exact sum_dite_lt hb (fun j => ∑ k : Fin c, ‖T ⟨i', hi⟩ j k‖ ^ 2)
    · exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => by simp [hi]
  simp_rw [h1]
  exact sum_dite_lt ha (fun i => ∑ j : Fin b, ∑ k : Fin c, ‖T i j k‖ ^ 2)

private theorem specHerm_reindex_eq {m n : ℕ} (hmn : m = n) {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hN : (M.reindex (finCongr hmn) (finCongr hmn)).IsHermitian) :
    specHerm hN = fun i => specHerm hM (Fin.cast hmn.symm i) := by
  subst hmn; rfl

private theorem specHerm_pad {m m' : ℕ} (hm : m ≤ m') {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hM_psd : M.PosSemidef)
    (N : Matrix (Fin m') (Fin m') ℂ) (hN : N.IsHermitian)
    (hN_eq : ∀ i' j' : Fin m', N i' j' =
      if h : (i' : ℕ) < m ∧ (j' : ℕ) < m then M ⟨i', h.1⟩ ⟨j', h.2⟩ else 0) :
    specHerm hN = padVec m' (specHerm hM) := by
  have hsum : m + (m' - m) = m' := Nat.add_sub_of_le hm
  let e : Fin (m + (m' - m)) ≃ Fin m' := finCongr hsum
  let B : Matrix (Fin (m + (m' - m))) (Fin (m + (m' - m))) ℂ :=
    (Matrix.fromBlocks M (0 : Matrix (Fin m) (Fin (m' - m)) ℂ) 0 0).reindex
      finSumFinEquiv finSumFinEquiv
  have hBN : N = B.reindex e e := by
    ext i' j'
    rw [hN_eq i' j']
    simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm (e.symm i') with
    | inl xi =>
      have hi_val : (xi : ℕ) = (i' : ℕ) := by
        have h := congrArg (fun z => (e (finSumFinEquiv z) : ℕ)) hi
        simpa [e] using h.symm
      have hi_lt : (i' : ℕ) < m := hi_val ▸ xi.isLt
      cases hj : finSumFinEquiv.symm (e.symm j') with
      | inl xj =>
        have hj_val : (xj : ℕ) = (j' : ℕ) := by
          have h := congrArg (fun z => (e (finSumFinEquiv z) : ℕ)) hj
          simpa [e] using h.symm
        have hj_lt : (j' : ℕ) < m := hj_val ▸ xj.isLt
        have hxi : xi = ⟨i'.1, hi_lt⟩ := Fin.ext hi_val
        have hxj : xj = ⟨j'.1, hj_lt⟩ := Fin.ext hj_val
        simp [hi_lt, hj_lt, hxi, hxj]
      | inr yj =>
        have hj_ge : ¬ (j' : ℕ) < m := by
          have h := congrArg (fun z => (e (finSumFinEquiv z) : ℕ)) hj
          simp only [e, finSumFinEquiv_apply_right, Equiv.apply_symm_apply, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd] at h
          omega
        simp [hj_ge]
    | inr yi =>
      have hi_ge : ¬ (i' : ℕ) < m := by
        have h := congrArg (fun z => (e (finSumFinEquiv z) : ℕ)) hi
        simp only [e, finSumFinEquiv_apply_right, Equiv.apply_symm_apply, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd] at h
        omega
      simp only [hi_ge, false_and, ↓reduceDIte]
      cases finSumFinEquiv.symm (e.symm j') <;> simp
  have hB : B.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    have h1 := congr_fun (congr_fun hBN (e i)) (e j)
    have h2 := congr_fun (congr_fun hBN (e j)) (e i)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h1 h2
    rw [← h1, ← h2]
    exact congr_fun (congr_fun hN (e i)) (e j)
  have hB_spec : specHerm hB = padVec (m + (m' - m)) (specHerm hM) :=
    specHerm_blockDiag_zero hM hM_psd B rfl hB
  have hN_spec : specHerm hN = fun i' => specHerm hB (Fin.cast hsum.symm i') := by
    have hN_herm' : (B.reindex (finCongr hsum) (finCongr hsum)).IsHermitian := hBN ▸ hN
    exact (specHerm_congr hN hN_herm' hBN).trans (specHerm_reindex_eq hsum hB hN_herm')
  ext i'; rw [hN_spec, hB_spec]; simp [padVec_apply]

theorem specMoment3_padTensor3 {a b c a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (T : Tensor3 a b c) :
    specMoment3 (padTensor3 a' b' c' T) = padPoint3 a' b' c' (specMoment3 T) := by
  have hnorm : normSq3 (padTensor3 a' b' c' T) = normSq3 T := normSq3_padTensor3 ha hb hc T
  have hm1 : ∀ i₁ i₂ : Fin a', momentMarginal1 (padTensor3 a' b' c' T) i₁ i₂ =
      if h : (i₁ : ℕ) < a ∧ (i₂ : ℕ) < a then
        momentMarginal1 T ⟨i₁, h.1⟩ ⟨i₂, h.2⟩ else 0 := by
    intro i₁ i₂
    simp only [momentMarginal1_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening1_apply, padTensor3_apply, Fintype.sum_prod_type]
    split_ifs with h
    · congr 1
      have hsub : ∀ j' : Fin b',
          (∑ k' : Fin c',
            star (if h1 : i₁.1 < a ∧ j'.1 < b ∧ k'.1 < c then
              T ⟨i₁.1, h1.1⟩ ⟨j'.1, h1.2.1⟩ ⟨k'.1, h1.2.2⟩ else 0) *
            (if h2 : i₂.1 < a ∧ j'.1 < b ∧ k'.1 < c then
              T ⟨i₂.1, h2.1⟩ ⟨j'.1, h2.2.1⟩ ⟨k'.1, h2.2.2⟩ else 0)) =
          if hj : (j' : ℕ) < b then
            ∑ k : Fin c, star (T ⟨i₁.1, h.1⟩ ⟨j', hj⟩ k) * T ⟨i₂.1, h.2⟩ ⟨j', hj⟩ k else 0 := by
        intro j'
        split_ifs with hj
        · have hk : (∑ k' : Fin c',
              star (if h1 : i₁.1 < a ∧ j'.1 < b ∧ k'.1 < c then
                T ⟨i₁.1, h1.1⟩ ⟨j'.1, h1.2.1⟩ ⟨k'.1, h1.2.2⟩ else 0) *
              (if h2 : i₂.1 < a ∧ j'.1 < b ∧ k'.1 < c then
                T ⟨i₂.1, h2.1⟩ ⟨j'.1, h2.2.1⟩ ⟨k'.1, h2.2.2⟩ else 0)) =
              ∑ k' : Fin c', if hk : (k' : ℕ) < c then
                star (T ⟨i₁.1, h.1⟩ ⟨j', hj⟩ ⟨k', hk⟩) *
                  T ⟨i₂.1, h.2⟩ ⟨j', hj⟩ ⟨k', hk⟩ else 0 :=
            Finset.sum_congr rfl fun k' _ => by
              by_cases hk' : (k' : ℕ) < c <;> simp [h.1, h.2, hj, hk']
          rw [hk]
          exact sum_dite_lt hc
            (fun k => star (T ⟨i₁.1, h.1⟩ ⟨j', hj⟩ k) * T ⟨i₂.1, h.2⟩ ⟨j', hj⟩ k)
        · exact Finset.sum_eq_zero fun k' _ => by simp [hj]
      simp_rw [hsub]
      exact sum_dite_lt hb (fun j => ∑ k : Fin c, star (T ⟨i₁.1, h.1⟩ j k) * T ⟨i₂.1, h.2⟩ j k)
    · convert smul_zero ((normSq3 T)⁻¹ : ℝ)
      exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => by
        by_cases hi1 : (i₁ : ℕ) < a
        · have hi2 : ¬ (i₂ : ℕ) < a := fun hi2 => h ⟨hi1, hi2⟩; simp [hi2]
        · simp [hi1]
  have hm2 : ∀ j₁ j₂ : Fin b', momentMarginal2 (padTensor3 a' b' c' T) j₁ j₂ =
      if h : (j₁ : ℕ) < b ∧ (j₂ : ℕ) < b then
        momentMarginal2 T ⟨j₁, h.1⟩ ⟨j₂, h.2⟩ else 0 := by
    intro j₁ j₂
    simp only [momentMarginal2_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening2_apply, padTensor3_apply, Fintype.sum_prod_type]
    split_ifs with h
    · congr 1
      have hsub : ∀ i' : Fin a',
          (∑ k' : Fin c',
            star (if h1 : i'.1 < a ∧ j₁.1 < b ∧ k'.1 < c then
              T ⟨i'.1, h1.1⟩ ⟨j₁.1, h1.2.1⟩ ⟨k'.1, h1.2.2⟩ else 0) *
            (if h2 : i'.1 < a ∧ j₂.1 < b ∧ k'.1 < c then
              T ⟨i'.1, h2.1⟩ ⟨j₂.1, h2.2.1⟩ ⟨k'.1, h2.2.2⟩ else 0)) =
          if hi : (i' : ℕ) < a then
            ∑ k : Fin c, star (T ⟨i', hi⟩ ⟨j₁.1, h.1⟩ k) * T ⟨i', hi⟩ ⟨j₂.1, h.2⟩ k else 0 := by
        intro i'
        split_ifs with hi
        · have hk : (∑ k' : Fin c',
              star (if h1 : i'.1 < a ∧ j₁.1 < b ∧ k'.1 < c then
                T ⟨i'.1, h1.1⟩ ⟨j₁.1, h1.2.1⟩ ⟨k'.1, h1.2.2⟩ else 0) *
              (if h2 : i'.1 < a ∧ j₂.1 < b ∧ k'.1 < c then
                T ⟨i'.1, h2.1⟩ ⟨j₂.1, h2.2.1⟩ ⟨k'.1, h2.2.2⟩ else 0)) =
              ∑ k' : Fin c', if hk : (k' : ℕ) < c then
                star (T ⟨i', hi⟩ ⟨j₁.1, h.1⟩ ⟨k', hk⟩) *
                  T ⟨i', hi⟩ ⟨j₂.1, h.2⟩ ⟨k', hk⟩ else 0 :=
            Finset.sum_congr rfl fun k' _ => by
              by_cases hk' : (k' : ℕ) < c <;> simp [h.1, h.2, hi, hk']
          rw [hk]
          exact sum_dite_lt hc
            (fun k => star (T ⟨i', hi⟩ ⟨j₁.1, h.1⟩ k) * T ⟨i', hi⟩ ⟨j₂.1, h.2⟩ k)
        · exact Finset.sum_eq_zero fun k' _ => by simp [hi]
      simp_rw [hsub]
      exact sum_dite_lt ha (fun i => ∑ k : Fin c, star (T i ⟨j₁.1, h.1⟩ k) * T i ⟨j₂.1, h.2⟩ k)
    · convert smul_zero ((normSq3 T)⁻¹ : ℝ)
      exact Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun k' _ => by
        by_cases hj1 : (j₁ : ℕ) < b
        · have hj2 : ¬ (j₂ : ℕ) < b := fun hj2 => h ⟨hj1, hj2⟩; simp [hj2]
        · simp [hj1]
  have hm3 : ∀ k₁ k₂ : Fin c', momentMarginal3 (padTensor3 a' b' c' T) k₁ k₂ =
      if h : (k₁ : ℕ) < c ∧ (k₂ : ℕ) < c then
        momentMarginal3 T ⟨k₁, h.1⟩ ⟨k₂, h.2⟩ else 0 := by
    intro k₁ k₂
    simp only [momentMarginal3_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening3_apply, padTensor3_apply, Fintype.sum_prod_type]
    split_ifs with h
    · congr 1
      have hsub : ∀ i' : Fin a',
          (∑ j' : Fin b',
            star (if h1 : i'.1 < a ∧ j'.1 < b ∧ k₁.1 < c then
              T ⟨i'.1, h1.1⟩ ⟨j'.1, h1.2.1⟩ ⟨k₁.1, h1.2.2⟩ else 0) *
            (if h2 : i'.1 < a ∧ j'.1 < b ∧ k₂.1 < c then
              T ⟨i'.1, h2.1⟩ ⟨j'.1, h2.2.1⟩ ⟨k₂.1, h2.2.2⟩ else 0)) =
          if hi : (i' : ℕ) < a then
            ∑ j : Fin b, star (T ⟨i', hi⟩ j ⟨k₁.1, h.1⟩) * T ⟨i', hi⟩ j ⟨k₂.1, h.2⟩ else 0 := by
        intro i'
        split_ifs with hi
        · have hj : (∑ j' : Fin b',
              star (if h1 : i'.1 < a ∧ j'.1 < b ∧ k₁.1 < c then
                T ⟨i'.1, h1.1⟩ ⟨j'.1, h1.2.1⟩ ⟨k₁.1, h1.2.2⟩ else 0) *
              (if h2 : i'.1 < a ∧ j'.1 < b ∧ k₂.1 < c then
                T ⟨i'.1, h2.1⟩ ⟨j'.1, h2.2.1⟩ ⟨k₂.1, h2.2.2⟩ else 0)) =
              ∑ j' : Fin b', if hj : (j' : ℕ) < b then
                star (T ⟨i', hi⟩ ⟨j', hj⟩ ⟨k₁.1, h.1⟩) *
                  T ⟨i', hi⟩ ⟨j', hj⟩ ⟨k₂.1, h.2⟩ else 0 :=
            Finset.sum_congr rfl fun j' _ => by
              by_cases hj' : (j' : ℕ) < b <;> simp [h.1, h.2, hi, hj']
          rw [hj]
          exact sum_dite_lt hb
            (fun j => star (T ⟨i', hi⟩ j ⟨k₁.1, h.1⟩) * T ⟨i', hi⟩ j ⟨k₂.1, h.2⟩)
        · exact Finset.sum_eq_zero fun j' _ => by simp [hi]
      simp_rw [hsub]
      exact sum_dite_lt ha (fun i => ∑ j : Fin b, star (T i j ⟨k₁.1, h.1⟩) * T i j ⟨k₂.1, h.2⟩)
    · convert smul_zero ((normSq3 T)⁻¹ : ℝ)
      exact Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => by
        by_cases hk1 : (k₁ : ℕ) < c
        · have hk2 : ¬ (k₂ : ℕ) < c := fun hk2 => h ⟨hk1, hk2⟩; simp [hk2]
        · simp [hk1]
  rw [specMoment3_eq, specMoment3_eq, padPoint3_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact specHerm_pad ha (momentMarginal1_isHermitian T) (momentMarginal1_posSemidef T)
      (momentMarginal1 _) (momentMarginal1_isHermitian _) hm1
  · exact specHerm_pad hb (momentMarginal2_isHermitian T) (momentMarginal2_posSemidef T)
      (momentMarginal2 _) (momentMarginal2_isHermitian _) hm2
  · exact specHerm_pad hc (momentMarginal3_isHermitian T) (momentMarginal3_posSemidef T)
      (momentMarginal3 _) (momentMarginal3_isHermitian _) hm3

private theorem rank_flattening1_map3_le {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) :
    (flattening1 (map3 A B C T)).rank ≤ a := by
  have hflat : flattening1 (map3 A B C T) =
      flattening1 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) B C T) * Aᵀ := by
    ext jk i'
    simp only [flattening1_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · intro i₀ _ hi₀; simp [Ne.symm hi₀]
    · simp
  rw [hflat]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height Aᵀ)

private theorem rank_flattening2_map3_le {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) :
    (flattening2 (map3 A B C T)).rank ≤ b := by
  have hflat : flattening2 (map3 A B C T) =
      flattening2 (map3 A (1 : Matrix (Fin b) (Fin b) ℂ) C T) * Bᵀ := by
    ext ik j'
    simp only [flattening2_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : ∀ i : Fin a,
        (∑ j₀ : Fin b, ∑ k : Fin c,
          A ik.1 i * (if j = j₀ then 1 else 0) * C ik.2 k * T i j₀ k) =
        ∑ k : Fin c, A ik.1 i * C ik.2 k * T i j k := fun i => by
      rw [Finset.sum_eq_single j]
      · simp [mul_assoc]
      · intro j₀ _ hj₀; simp [Ne.symm hj₀]
      · simp
    simp_rw [hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hflat]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height Bᵀ)

private theorem rank_flattening3_map3_le {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) :
    (flattening3 (map3 A B C T)).rank ≤ c := by
  have hflat : flattening3 (map3 A B C T) =
      flattening3 (map3 A B (1 : Matrix (Fin c) (Fin c) ℂ) T) * Cᵀ := by
    ext ij k'
    simp only [flattening3_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    have hswap1 :
        (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, A ij.1 i * B ij.2 j * C k' k * T i j k) =
        ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, A ij.1 i * B ij.2 j * C k' k * T i j k := by
      have hinner :
          (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, A ij.1 i * B ij.2 j * C k' k * T i j k) =
          ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b, A ij.1 i * B ij.2 j * C k' k * T i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hinner, Finset.sum_comm]
    rw [hswap1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : ∀ i j,
        (∑ k₀ : Fin c, A ij.1 i * B ij.2 j * (if k = k₀ then 1 else 0) * T i j k₀) =
        A ij.1 i * B ij.2 j * T i j k := by
      intro i j
      rw [Finset.sum_eq_single k]
      · simp
      · intro k₀ _ hk₀; simp [Ne.symm hk₀]
      · simp
    simp_rw [hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hflat]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height Cᵀ)

private theorem rank_real_smul_le {m n : Type*} [Fintype n] (c : ℝ) (M : Matrix m n ℂ) :
    (c • M).rank ≤ M.rank := by
  have _ : Module.Finite ℂ (Submodule.span ℂ (Set.range M.col)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  have hcol : (c • M).col j = (c : ℂ) • M.col j := by ext i; simp [Complex.real_smul]
  rw [hcol]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem rank_momentMarginal1_le {a b c : ℕ} (S : Tensor3 a b c) :
    (momentMarginal1 S).rank ≤ (flattening1 S).rank := by
  rw [momentMarginal1_eq]
  exact (rank_real_smul_le _ _).trans (by rw [Matrix.rank_conjTranspose_mul_self])

private theorem rank_momentMarginal2_le {a b c : ℕ} (S : Tensor3 a b c) :
    (momentMarginal2 S).rank ≤ (flattening2 S).rank := by
  rw [momentMarginal2_eq]
  exact (rank_real_smul_le _ _).trans (by rw [Matrix.rank_conjTranspose_mul_self])

private theorem rank_momentMarginal3_le {a b c : ℕ} (S : Tensor3 a b c) :
    (momentMarginal3 S).rank ≤ (flattening3 S).rank := by
  rw [momentMarginal3_eq]
  exact (rank_real_smul_le _ _).trans (by rw [Matrix.rank_conjTranspose_mul_self])

private theorem det_ne_zero_of_conjTranspose_mul_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) : U.det ≠ 0 := by
  intro hdet
  have h := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet, star_zero, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

/-- Zero-padding invariance of the moment polytope (Lemma 2.4). -/
theorem lemma_padding_with_zeros {a b c a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (T : Tensor3 a b c) :
    momentPolytope3 (padTensor3 a' b' c' T) = padPoint3 a' b' c' '' momentPolytope3 T := by
  let S : Tensor3 a' b' c' := padTensor3 a' b' c' T
  have hcont1 : Continuous (flattening1 (a := a') (b := b') (c := c')) :=
    continuous_pi fun _ => continuous_pi fun _ => by simp_rw [flattening1_apply]; fun_prop
  have hcont2 : Continuous (flattening2 (a := a') (b := b') (c := c')) :=
    continuous_pi fun _ => continuous_pi fun _ => by simp_rw [flattening2_apply]; fun_prop
  have hcont3 : Continuous (flattening3 (a := a') (b := b') (c := c')) :=
    continuous_pi fun _ => continuous_pi fun _ => by simp_rw [flattening3_apply]; fun_prop
  have h_gl_rank1 : ∀ g : GL3 a' b' c', (flattening1 (glAction3 g S)).rank ≤ a := fun g => by
    rw [glAction3_apply, show S = padTensor3 a' b' c' T from rfl,
      padTensor3_eq_map3, map3_comp]
    exact rank_flattening1_map3_le _ _ _ T
  have h_gl_rank2 : ∀ g : GL3 a' b' c', (flattening2 (glAction3 g S)).rank ≤ b := fun g => by
    rw [glAction3_apply, show S = padTensor3 a' b' c' T from rfl,
      padTensor3_eq_map3, map3_comp]
    exact rank_flattening2_map3_le _ _ _ T
  have h_gl_rank3 : ∀ g : GL3 a' b' c', (flattening3 (glAction3 g S)).rank ≤ c := fun g => by
    rw [glAction3_apply, show S = padTensor3 a' b' c' T from rfl,
      padTensor3_eq_map3, map3_comp]
    exact rank_flattening3_map3_le _ _ _ T
  have h_cl_rank1 : ∀ R ∈ closure (glOrbit3 S), (flattening1 R).rank ≤ a :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact h_gl_rank1 g)
      ((isClosed_rank_le (Fin b' × Fin c') (Fin a') a).preimage hcont1)
  have h_cl_rank2 : ∀ R ∈ closure (glOrbit3 S), (flattening2 R).rank ≤ b :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact h_gl_rank2 g)
      ((isClosed_rank_le (Fin a' × Fin c') (Fin b') b).preimage hcont2)
  have h_cl_rank3 : ∀ R ∈ closure (glOrbit3 S), (flattening3 R).rank ≤ c :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact h_gl_rank3 g)
      ((isClosed_rank_le (Fin a' × Fin b') (Fin c') c).preimage hcont3)
  ext q
  constructor
  · rintro ⟨S', hS'_mem, hS'_ne, rfl⟩
    rcases exists_unitary_momentMarginal_eq_diagonal S' with
      ⟨U₁, U₂, U₃, hU₁, hU₂, hU₃, hdiag1, hdiag2, hdiag3⟩
    let S'' : Tensor3 a' b' c' := map3 U₁ U₂ U₃ S'
    have hS''_ne : S'' ≠ 0 := by
      intro h0
      have hnorm : normSq3 S'' = normSq3 S' := normSq3_map3_unitary hU₁ hU₂ hU₃ S'
      rw [h0, normSq3_eq_zero_iff.mpr rfl] at hnorm
      exact hS'_ne (normSq3_eq_zero_iff.mp hnorm.symm)
    have hS''_mem : S'' ∈ closure (glOrbit3 S) := by
      have himg := image_closure_subset_closure_image
        (continuous_map3_tensor U₁ U₂ U₃) ⟨S', hS'_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      let gU : GL3 a' b' c' :=
        (Matrix.GeneralLinearGroup.mkOfDetNeZero U₁ (det_ne_zero_of_conjTranspose_mul_eq_one hU₁),
         Matrix.GeneralLinearGroup.mkOfDetNeZero U₂ (det_ne_zero_of_conjTranspose_mul_eq_one hU₂),
         Matrix.GeneralLinearGroup.mkOfDetNeZero U₃ (det_ne_zero_of_conjTranspose_mul_eq_one hU₃))
      exact ⟨gU * g, by
        dsimp only [S, gU]; rw [glAction3_apply, glAction3_apply, map3_comp]; rfl⟩
    have hnorm_c : ((normSq3 S'' : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq3_pos_iff.mpr hS''_ne)))
    have hr1 : (momentMarginal1 S').rank ≤ a :=
      (rank_momentMarginal1_le S').trans (h_cl_rank1 S' hS'_mem)
    have hr2 : (momentMarginal2 S').rank ≤ b :=
      (rank_momentMarginal2_le S').trans (h_cl_rank2 S' hS'_mem)
    have hr3 : (momentMarginal3 S').rank ≤ c :=
      (rank_momentMarginal3_le S').trans (h_cl_rank3 S' hS'_mem)
    have hzero1 : ∀ i' : Fin a', a ≤ (i' : ℕ) → S'' i' = 0 := by
      intro i' hi'
      have heig : specHerm (momentMarginal1_isHermitian S') i' = 0 :=
        (momentMarginal1_posSemidef S').eigenvalues₀_eq_zero_of_rank_le hr1 _ (by simpa using hi')
      have hdiag_ii := congr_fun (congr_fun hdiag1 i') i'
      simp only [Matrix.diagonal_apply_eq, heig, Complex.ofReal_zero] at hdiag_ii
      have hsum : ((normSq3 S'' : ℂ)⁻¹) * ∑ j' : Fin b', ∑ k' : Fin c',
          ((‖S'' i' j' k'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginal1_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          flattening1_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_inv] using hdiag_ii
      have hsum0 : (∑ j' : Fin b', ∑ k' : Fin c', ‖S'' i' j' k'‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      ext j' k'
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 j' (Finset.mem_univ j')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 k' (Finset.mem_univ k')))
    have hzero2 : ∀ (i' : Fin a') (j' : Fin b'), b ≤ (j' : ℕ) → S'' i' j' = 0 := by
      intro i' j' hj'
      have heig : specHerm (momentMarginal2_isHermitian S') j' = 0 :=
        (momentMarginal2_posSemidef S').eigenvalues₀_eq_zero_of_rank_le hr2 _ (by simpa using hj')
      have hdiag_jj := congr_fun (congr_fun hdiag2 j') j'
      simp only [Matrix.diagonal_apply_eq, heig, Complex.ofReal_zero] at hdiag_jj
      have hsum : ((normSq3 S'' : ℂ)⁻¹) * ∑ x : Fin a', ∑ k' : Fin c',
          ((‖S'' x j' k'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginal2_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          flattening2_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_inv] using hdiag_jj
      have hsum0 : (∑ x : Fin a', ∑ k' : Fin c', ‖S'' x j' k'‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      ext k'
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 i' (Finset.mem_univ i')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 k' (Finset.mem_univ k')))
    have hzero3 : ∀ (i' : Fin a') (j' : Fin b') (k' : Fin c'), c ≤ (k' : ℕ) → S'' i' j' k' = 0 := by
      intro i' j' k' hk'
      have heig : specHerm (momentMarginal3_isHermitian S') k' = 0 :=
        (momentMarginal3_posSemidef S').eigenvalues₀_eq_zero_of_rank_le hr3 _ (by simpa using hk')
      have hdiag_kk := congr_fun (congr_fun hdiag3 k') k'
      simp only [Matrix.diagonal_apply_eq, heig, Complex.ofReal_zero] at hdiag_kk
      have hsum : ((normSq3 S'' : ℂ)⁻¹) * ∑ x : Fin a', ∑ y : Fin b',
          ((‖S'' x y k'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginal3_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          flattening3_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_inv] using hdiag_kk
      have hsum0 : (∑ x : Fin a', ∑ y : Fin b', ‖S'' x y k'‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 i' (Finset.mem_univ i')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 j' (Finset.mem_univ j')))
    let T' : Tensor3 a b c := projTensor3 a b c ha hb hc S''
    have hS''_pad : S'' = padTensor3 a' b' c' T' := by
      ext i' j' k'
      simp only [padTensor3_apply, T', projTensor3]
      split_ifs with h
      · rfl
      · rcases not_and_or.mp h with hi | hjk
        · exact congr_fun (congr_fun (hzero1 i' (Nat.le_of_not_lt hi)) j') k'
        · rcases not_and_or.mp hjk with hj | hk
          · exact congr_fun (hzero2 i' j' (Nat.le_of_not_lt hj)) k'
          · exact hzero3 i' j' k' (Nat.le_of_not_lt hk)
    have hT'_ne : T' ≠ 0 := by
      intro h0
      rw [h0] at hS''_pad
      apply hS''_ne
      rw [hS''_pad]
      ext i' j' k'; simp [padTensor3_apply]
    have hT'_mem : T' ∈ closure (glOrbit3 T) := by
      have hfn : projTensor3 a b c ha hb hc =
          map3 (projMat a a') (projMat b b') (projMat c c') :=
        funext fun R => projTensor3_eq_map3 ha hb hc R
      have hcont : Continuous (projTensor3 a b c ha hb hc) := by
        rw [hfn]; exact continuous_map3_tensor _ _ _
      have himg := image_closure_subset_closure_image hcont ⟨S'', hS''_mem, rfl⟩
      refine closure_minimal (fun R hR => ?_) isClosed_closure himg
      rcases hR with ⟨_, ⟨g, rfl⟩, rfl⟩
      apply restrictsTo3_subset_closure_glOrbit3
      dsimp only
      rw [projTensor3_eq_map3 ha hb hc, glAction3_apply,
        show S = padTensor3 a' b' c' T from rfl, padTensor3_eq_map3, map3_comp, map3_comp]
      exact ⟨_, _, _, rfl⟩
    refine ⟨specMoment3 T', ⟨T', hT'_mem, hT'_ne, rfl⟩, ?_⟩
    calc
      padPoint3 a' b' c' (specMoment3 T') = specMoment3 (padTensor3 a' b' c' T') :=
        (specMoment3_padTensor3 ha hb hc T').symm
      _ = specMoment3 S'' := by rw [← hS''_pad]
      _ = specMoment3 S' := specMoment3_map3_unitary hU₁ hU₂ hU₃ S'
  · rintro ⟨p, ⟨T', hT'_mem, hT'_ne, rfl⟩, rfl⟩
    have hfn : (padTensor3 a' b' c' : Tensor3 a b c → Tensor3 a' b' c') =
        map3 (embedMat a a') (embedMat b b') (embedMat c c') :=
      funext fun R => padTensor3_eq_map3 R
    have hcont : Continuous (padTensor3 a' b' c' : Tensor3 a b c → Tensor3 a' b' c') := by
      rw [hfn]; exact continuous_map3_tensor _ _ _
    have hmem : padTensor3 a' b' c' T' ∈ closure (glOrbit3 S) := by
      have himg := image_closure_subset_closure_image hcont ⟨T', hT'_mem, rfl⟩
      refine closure_minimal (fun R hR => ?_) isClosed_closure himg
      rcases hR with ⟨_, ⟨g, rfl⟩, rfl⟩
      apply restrictsTo3_subset_closure_glOrbit3
      dsimp only
      have hpe : ∀ {n n' : ℕ}, n ≤ n' → projMat n n' * embedMat n n' = 1 := by
        intro n n' hn; ext i j
        simp only [Matrix.mul_apply, projMat, embedMat, Matrix.one_apply]
        rw [Finset.sum_eq_single (Fin.castLE hn i)]
        · simp only [Fin.val_castLE, ↓reduceIte, one_mul]
          by_cases h1 : (i : ℕ) = (j : ℕ)
          · simp [Fin.ext h1]
          · simp [h1, show i ≠ j from fun heq => h1 (congrArg Fin.val heq)]
        · intro x _ hx; simp [show (i : ℕ) ≠ x.1 from fun heq => hx (Fin.ext heq.symm)]
        · simp
      have hmul : ∀ {n n' : ℕ} (hn : n ≤ n') (X : Matrix (Fin n) (Fin n) ℂ),
          (embedMat n n' * X * projMat n n') * embedMat n n' = embedMat n n' * X :=
        fun {n n'} hn X => by
          rw [Matrix.mul_assoc (embedMat n n' * X), hpe hn, Matrix.mul_one]
      refine ⟨embedMat a a' * g.1.1 * projMat a a',
        embedMat b b' * g.2.1.1 * projMat b b',
        embedMat c c' * g.2.2.1 * projMat c c', ?_⟩
      rw [show S = padTensor3 a' b' c' T from rfl, padTensor3_eq_map3 T,
        padTensor3_eq_map3 _, glAction3_apply, map3_comp,
        hmul ha, hmul hb, hmul hc,
        map3_comp (embedMat a a') (embedMat b b') (embedMat c c')]
    refine ⟨padTensor3 a' b' c' T', hmem, ?_, specMoment3_padTensor3 ha hb hc T'⟩
    intro h0
    have hnorm := normSq3_padTensor3 ha hb hc T'
    rw [h0, normSq3_eq_zero_iff.mpr rfl] at hnorm
    exact hT'_ne (normSq3_eq_zero_iff.mp hnorm.symm)

theorem closure_glOrbit3_mono_of_mem {a b c : ℕ} {T S : Tensor3 a b c}
    (hS : S ∈ closure (glOrbit3 T)) : closure (glOrbit3 S) ⊆ closure (glOrbit3 T) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨g, rfl⟩
  have hcont : Continuous (fun R : Tensor3 a b c => glAction3 g R) := by
    simp only [glAction3_apply]; exact continuous_map3_tensor _ _ _
  have himg := image_closure_subset_closure_image hcont ⟨S, hS, rfl⟩
  refine closure_minimal (fun R hR => ?_) isClosed_closure himg
  rcases hR with ⟨_, ⟨h, rfl⟩, rfl⟩
  exact subset_closure ⟨g * h, glAction3_mul g h T⟩

/-- Monotonicity of moment polytopes under degeneration (Proposition 2.6), in a larger space. -/
theorem proposition_degeneration_monotone {a b c a' b' c' : ℕ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) {T : Tensor3 a b c} {S : Tensor3 a' b' c'}
    (h : DegeneratesTo3 T S) :
    padPoint3 a b c '' momentPolytope3 S ⊆ momentPolytope3 T := by
  rw [← lemma_padding_with_zeros ha hb hc S]
  have hfn : (padTensor3 a b c : Tensor3 a' b' c' → Tensor3 a b c) =
      map3 (embedMat a' a) (embedMat b' b) (embedMat c' c) :=
    funext fun R => padTensor3_eq_map3 R
  have hcont : Continuous (padTensor3 a b c : Tensor3 a' b' c' → Tensor3 a b c) := by
    rw [hfn]; exact continuous_map3_tensor _ _ _
  have himg := image_closure_subset_closure_image hcont ⟨S, h, rfl⟩
  have hmem : padTensor3 a b c S ∈ closure (glOrbit3 T) := by
    refine closure_minimal (fun R hR => ?_) isClosed_closure himg
    rcases hR with ⟨R₀, ⟨A, B, C, rfl⟩, rfl⟩
    apply restrictsTo3_subset_closure_glOrbit3
    rw [padTensor3_eq_map3, map3_comp]
    exact ⟨_, _, _, rfl⟩
  have hcl := closure_glOrbit3_mono_of_mem hmem
  exact fun p ⟨R, hR, hRne, hp⟩ => ⟨R, hcl hR, hRne, hp⟩

/-- Monotonicity of moment polytopes under degeneration (Proposition 2.6, general dimensions). -/
theorem proposition_degeneration_monotone_max {a b c a' b' c' : ℕ}
    {T : Tensor3 a b c} {S : Tensor3 a' b' c'} (h : DegeneratesTo3 T S) :
    padPoint3 (max a a') (max b b') (max c c') '' momentPolytope3 S ⊆
      padPoint3 (max a a') (max b b') (max c c') '' momentPolytope3 T := by
  let A := max a a'; let B := max b b'; let C := max c c'
  rw [← lemma_padding_with_zeros (le_max_left a a') (le_max_left b b') (le_max_left c c') T]
  have hdeg : DegeneratesTo3 (padTensor3 A B C T) S := by
    have hsub : {R : Tensor3 a' b' c' | RestrictsTo3 T R} ⊆
        {R : Tensor3 a' b' c' | RestrictsTo3 (padTensor3 A B C T) R} := by
      rintro R ⟨X, Y, Z, rfl⟩
      refine ⟨X * projMat a A, Y * projMat b B, Z * projMat c C, ?_⟩
      rw [← map3_comp, ← projTensor3_eq_map3 (le_max_left a a') (le_max_left b b')
        (le_max_left c c')]
      congr 1; ext i j k; simp [projTensor3, padTensor3_apply, i.isLt, j.isLt, k.isLt]
    exact closure_mono hsub h
  exact proposition_degeneration_monotone (le_max_right a a') (le_max_right b b')
    (le_max_right c c') hdeg

/-- Equivalence invariance of moment polytopes (Proposition 2.5). -/
theorem proposition_moment_polytope_embedding {a b c a' b' c' : ℕ}
    {T : Tensor3 a b c} {S : Tensor3 a' b' c'} (h : Equiv3 T S) :
    padPoint3 (max a a') (max b b') (max c c') '' momentPolytope3 T =
      padPoint3 (max a a') (max b b') (max c c') '' momentPolytope3 S := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [max_comm a a', max_comm b b', max_comm c c']
    have h1 := proposition_degeneration_monotone_max (.of_restrictsTo3 h.2)
    simpa [max_comm] using h1
  · exact proposition_degeneration_monotone_max (.of_restrictsTo3 h.1)

end Papers.arxiv_2503_22633
