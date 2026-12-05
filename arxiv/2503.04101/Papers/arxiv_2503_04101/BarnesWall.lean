module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.StabilizerNormalForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barnes–Wall Lattices: Self-Duality, Discreteness, Clifford Automorphisms, and Minimal Norm

This module establishes the foundational lattice properties of the `n`-qubit Barnes–Wall lattice
`BW_n` (`Papers.arxiv_2503_04101.barnesWallLattice`):
- Self-duality (`main.tex:383-385`) via the explicit `ℤ[i]`-invertible Gram matrix of `{|x̃⟩}`.
- Finiteness of norm-bounded balls in `BW_n`.
- Automorphism invariance under the Barnes–Wall Clifford group (`main.tex:388-408`), tensor-product
  closure, and inclusion of computational basis and stabilizer states up to phase.
- 1-qubit splitting (`sliceFirst`) and the minimal-norm lower bound `‖v‖ ≥ 1` for nonzero
  `v ∈ BW_n` (`main.tex:409-411`).
- Gaussian-factor norm helpers (`norm_one_add_I_sq`, `norm_one_add_I`, `norm_one_sub_I_sq`,
  `norm_one_sub_I`) reused across Barnes–Wall norm computations.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

/-! ### Helper Identities -/

private theorem sum_fin1_bool_bw {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← e.sum_comp, Fintype.sum_bool, add_comm]
  rfl

theorem inner_ket_left {n : ℕ} (x : Fin n → Bool) (v : Qubits n) :
    inner ℂ (ket x) v = v.ofLp x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hy; simp [ket_apply, hy]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem inner_ket_right {n : ℕ} (v : Qubits n) (x : Fin n → Bool) :
    inner ℂ v (ket x) = star (v.ofLp x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hy; simp [ket_apply, hy]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem one_sub_I_ne_zero : (1 - Complex.I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem norm_one_add_I_sq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; norm_num

theorem norm_one_add_I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_one_add_I_sq]

theorem norm_one_sub_I_sq : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; norm_num

theorem norm_one_sub_I : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_one_sub_I_sq]

private theorem norm_ketTildeBit (b : Bool) : ‖ketTildeBit b‖ = 1 := by
  have hsq : ‖ketTildeBit b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool_bw]
    cases b
    · simp
    · simp only [ketTildeBit_true_apply, norm_inv, inv_pow, norm_one_add_I_sq]
      norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

theorem norm_ketTilde (n : ℕ) (x : Fin n → Bool) : ‖ketTilde n x‖ = 1 := by
  have hsq : ‖ketTilde n x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [ketTilde_apply, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦ ‖(ketTildeBit (x i)).ofLp (fun _ ↦ b)‖ ^ 2]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi : ‖ketTildeBit (x i)‖ ^ 2 = 1 := by rw [norm_ketTildeBit, one_pow]
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool_bw] at hi
    rw [Fintype.sum_bool, add_comm]
    exact hi
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-! ### The `ℤ[i]`-Invertible Gram Matrix and Self-Duality (`main.tex:383-385`) -/

private def bwGram1 (a b : Bool) : GaussianInt :=
  match a, b with
  | false, false => ⟨1, -1⟩
  | false, true => ⟨0, -1⟩
  | true, false => ⟨1, 0⟩
  | true, true => ⟨1, -1⟩

private def bwGram1Inv (a b : Bool) : GaussianInt :=
  match a, b with
  | false, false => ⟨1, 1⟩
  | false, true => ⟨-1, 0⟩
  | true, false => ⟨0, -1⟩
  | true, true => ⟨1, 1⟩

private theorem bwGram1Inv_mul_bwGram1 (a b : Bool) :
    ∑ c : Bool, bwGram1Inv a c * bwGram1 c b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem bwGram1_mul_bwGram1Inv (a b : Bool) :
    ∑ c : Bool, bwGram1 a c * bwGram1Inv c b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem one_sub_I_mul_inner_ketTildeBit (a b : Bool) :
    (1 - Complex.I) * inner ℂ (ketTildeBit a) (ketTildeBit b) = (bwGram1 a b : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin1_bool_bw]
  have h1 : (1 - Complex.I) * (1 + Complex.I)⁻¹ = -Complex.I := by
    field_simp [one_add_I_ne_zero]
    apply Complex.ext <;> simp
  have h2 : (1 - Complex.I) * (1 - Complex.I)⁻¹ = 1 := mul_inv_cancel₀ one_sub_I_ne_zero
  have hstar : star (1 + Complex.I : ℂ)⁻¹ = (1 - Complex.I)⁻¹ := by
    rw [star_inv₀, Complex.star_def, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
  cases a <;> cases b
  · simp [bwGram1, GaussianInt.toComplex_def', sub_eq_add_neg]
  · simp only [ketTildeBit_false_apply, ketTildeBit_true_apply, Bool.false_eq_true, ↓reduceIte,
      Pi.star_apply, star_zero, mul_zero, star_one, mul_one, add_zero, bwGram1,
      GaussianInt.toComplex_def', Int.cast_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      zero_add]
    exact h1
  · simp only [ketTildeBit_true_apply, ketTildeBit_false_apply, Bool.false_eq_true, ↓reduceIte,
      Pi.star_apply, zero_mul, one_mul, add_zero, hstar, bwGram1, GaussianInt.toComplex_def',
      Int.cast_one, Int.cast_zero, zero_mul]
    exact h2
  · simp only [ketTildeBit_true_apply, Pi.star_apply, hstar, bwGram1, GaussianInt.toComplex_def',
      Int.cast_one, Int.cast_neg, neg_mul, one_mul]
    have h3 : (1 - Complex.I) * ((1 + Complex.I)⁻¹ * (1 - Complex.I)⁻¹) = (1 + Complex.I)⁻¹ := by
      rw [mul_comm (1 + Complex.I)⁻¹, ← mul_assoc, h2, one_mul]
    rw [mul_add, h3]
    field_simp [one_add_I_ne_zero]
    apply Complex.ext <;> simp

private def bwGram (n : ℕ) (x y : Fin n → Bool) : GaussianInt :=
  ∏ i : Fin n, bwGram1 (x i) (y i)

private def bwGramInv (n : ℕ) (x y : Fin n → Bool) : GaussianInt :=
  ∏ i : Fin n, bwGram1Inv (x i) (y i)

private theorem bwGramInv_mul_bwGram (n : ℕ) (x y : Fin n → Bool) :
    ∑ z : Fin n → Bool, bwGramInv n x z * bwGram n z y = if x = y then 1 else 0 := by
  simp only [bwGramInv, bwGram, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦ bwGram1Inv (x i) b * bwGram1 b (y i)]
  simp_rw [bwGram1Inv_mul_bwGram1]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem bwGram_mul_bwGramInv (n : ℕ) (x y : Fin n → Bool) :
    ∑ z : Fin n → Bool, bwGram n x z * bwGramInv n z y = if x = y then 1 else 0 := by
  simp only [bwGramInv, bwGram, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦ bwGram1 (x i) b * bwGram1Inv b (y i)]
  simp_rw [bwGram1_mul_bwGram1Inv]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem inner_ketTilde (n : ℕ) (x y : Fin n → Bool) :
    inner ℂ (ketTilde n x) (ketTilde n y) =
      ∏ i : Fin n, inner ℂ (ketTildeBit (x i)) (ketTildeBit (y i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm (z : Fin n → Bool) :
      (ketTilde n y).ofLp z * star ((ketTilde n x).ofLp z) =
      ∏ i : Fin n, (ketTildeBit (y i)).ofLp (fun _ ↦ z i) *
        star ((ketTildeBit (x i)).ofLp (fun _ ↦ z i)) := by
    rw [ketTilde_apply, ketTilde_apply, star_prod, Finset.prod_mul_distrib]
  simp_rw [Pi.star_apply, hterm]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
    (ketTildeBit (y i)).ofLp (fun _ ↦ b) * star ((ketTildeBit (x i)).ofLp (fun _ ↦ b))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin1_bool_bw, Fintype.sum_bool,
    add_comm]
  rfl

private theorem one_sub_I_pow_mul_inner_ketTilde (n : ℕ) (x y : Fin n → Bool) :
    (1 - Complex.I) ^ n * inner ℂ (ketTilde n x) (ketTilde n y) = (bwGram n x y : ℂ) := by
  rw [inner_ketTilde, bwGram, map_prod]
  have hpow : (1 - Complex.I) ^ n = ∏ _ : Fin n, (1 - Complex.I) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ one_sub_I_mul_inner_ketTildeBit (x i) (y i)

private theorem ketTilde_coord_eq {n : ℕ} (a : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    a x = ∑ z : Fin n → Bool,
      (bwGramInv n x z : ℂ) *
        ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (∑ y, a y • ketTilde n y)) := by
  have hinner (z : Fin n → Bool) :
      (1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (∑ y, a y • ketTilde n y) =
      ∑ y : Fin n → Bool, (bwGram n z y : ℂ) * a y := by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_right, ← mul_assoc, mul_comm ((1 - Complex.I) ^ n) (a y), mul_assoc,
      one_sub_I_pow_mul_inner_ketTilde, mul_comm]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol (y : Fin n → Bool) :
      (∑ z : Fin n → Bool, (bwGramInv n x z : ℂ) * ((bwGram n z y : ℂ) * a y)) =
      (if x = y then 1 else 0) * a y := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    have hZ := congrArg GaussianInt.toComplex (bwGramInv_mul_bwGram n x y)
    simp only [map_sum, map_mul] at hZ
    rw [hZ]
    split_ifs <;> simp
  simp_rw [hcol]
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
  simp

theorem ketTilde_linearIndependent (n : ℕ) : LinearIndependent ℂ (ketTilde n) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha x
  have h := ketTilde_coord_eq a x
  rw [ha] at h
  simpa using h

private theorem ketTilde_eq_sum_coords {n : ℕ} (v : Qubits n) :
    v = ∑ x : Fin n → Bool,
      (∑ z : Fin n → Bool,
        (bwGramInv n x z : ℂ) * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) v)) •
      ketTilde n x := by
  let c : (Fin n → Bool) → ℂ := fun x ↦
    ∑ z : Fin n → Bool, (bwGramInv n x z : ℂ) * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) v)
  let w : Qubits n := v - ∑ x, c x • ketTilde n x
  have horth : ∀ z : Fin n → Bool, inner ℂ (ketTilde n z) w = 0 := by
    intro z
    have hne : (1 - Complex.I) ^ n ≠ 0 := pow_ne_zero n one_sub_I_ne_zero
    apply (mul_eq_zero.mp _).resolve_left hne
    rw [inner_sub_right, mul_sub, sub_eq_zero, inner_sum, Finset.mul_sum]
    have hterm (x : Fin n → Bool) :
        (1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (c x • ketTilde n x) =
        (bwGram n z x : ℂ) * c x := by
      rw [inner_smul_right, ← mul_assoc, mul_comm ((1 - Complex.I) ^ n) (c x), mul_assoc,
        one_sub_I_pow_mul_inner_ketTilde, mul_comm]
    simp_rw [hterm, c, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (u : Fin n → Bool) :
        (∑ x : Fin n → Bool, (bwGram n z x : ℂ) *
          ((bwGramInv n x u : ℂ) * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n u) v))) =
        (if z = u then 1 else 0) * ((1 - Complex.I) ^ n * inner ℂ (ketTilde n u) v) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hZ := congrArg GaussianInt.toComplex (bwGram_mul_bwGramInv n z u)
      simp only [map_sum, map_mul] at hZ
      rw [hZ]
      split_ifs <;> simp
    simp_rw [hrow]
    rw [Finset.sum_eq_single z (fun u _ hu ↦ by simp [hu.symm]) (by simp)]
    simp
  have hket : ∀ y : Fin n → Bool, ket y ∈ Submodule.span ℂ (Set.range (ketTilde n)) := by
    intro y
    have hy : ket y = ∑ b : Fin n → Bool,
        (∏ i : Fin n, if y i then (if b i then (1 + Complex.I) else -1)
          else (if b i then 0 else 1)) • ketTilde n b := by
      ext z
      simp only [ket_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ketTilde_apply, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
        (if y i then (if b then (1 + Complex.I) else -1) else (if b then 0 else 1)) *
        (ketTildeBit b).ofLp (fun _ ↦ z i)]
      have hfac (i : Fin n) :
          (∑ b : Bool, (if y i then (if b then (1 + Complex.I) else -1) else (if b then 0 else 1)) *
            (ketTildeBit b).ofLp (fun _ ↦ z i)) = if z i = y i then 1 else 0 := by
        rw [Fintype.sum_bool]
        cases y i <;> cases z i <;>
          simp [ketTildeBit_false_apply, ketTildeBit_true_apply, mul_inv_cancel₀ one_add_I_ne_zero]
      simp_rw [hfac]
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [ite_eq_right hzy]
        have hex : ∃ i, z i ≠ y i := by
          by_contra h; push Not at h; exact hzy (funext h)
        rcases hex with ⟨i, hi⟩
        exact (Finset.prod_eq_zero (f := fun j ↦ if z j = y j then (1 : ℂ) else 0)
          (Finset.mem_univ i) (ite_eq_right hi)).symm
    rw [hy]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have horth_span : ∀ u ∈ Submodule.span ℂ (Set.range (ketTilde n)), inner ℂ u w = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => rcases hu with ⟨z, rfl⟩; exact horth z
    | zero => simp
    | add u₁ u₂ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]
  have hw0 : w = 0 := by
    ext y
    have hy_orth := horth_span (ket y) (hket y)
    rwa [inner_ket_left] at hy_orth
  exact sub_eq_zero.mp hw0

/-- Membership criterion for `BW_n` via inner products with `{|x̃⟩}`. -/
theorem mem_barnesWallLattice_iff_ketTilde_inner {n : ℕ} (v : Qubits n) :
    v ∈ barnesWallLattice n ↔
      ∀ z : Fin n → Bool, ∃ c : GaussianInt,
        (1 - Complex.I) ^ n * inner ℂ (ketTilde n z) v = (c : ℂ) := by
  constructor
  · intro hv z
    rcases (mem_barnesWallLattice_iff v).mp hv with ⟨a, rfl⟩
    refine ⟨∑ y : Fin n → Bool, bwGram n z y * a y, ?_⟩
    rw [inner_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_right, ← mul_assoc, mul_comm ((1 - Complex.I) ^ n) (a y : ℂ), mul_assoc,
      one_sub_I_pow_mul_inner_ketTilde, map_mul, mul_comm]
  · intro hall
    choose g hg using hall
    rw [mem_barnesWallLattice_iff]
    refine ⟨fun x ↦ ∑ z : Fin n → Bool, bwGramInv n x z * g z, ?_⟩
    conv_lhs => rw [ketTilde_eq_sum_coords v]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    simp only [map_sum, map_mul, hg]

/-- **Self-Duality of `BW_n` (Fact, `main.tex:383-385`)**: a vector `v ∈ ℂ^{2^n}` lies in `BW_n`
if and only if its inner product with every element of `BW_n* = (1 + i)^n BW_n` is a Gaussian
integer. -/
theorem mem_barnesWallLattice_iff_dual {n : ℕ} (v : Qubits n) :
    v ∈ barnesWallLattice n ↔
      ∀ w ∈ barnesWallDual n, ∃ c : GaussianInt, inner ℂ w v = (c : ℂ) := by
  have hstar : (starRingEnd ℂ) ((1 + Complex.I) ^ n) = (1 - Complex.I) ^ n := by
    rw [map_pow, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
  constructor
  · intro hv w hw
    rcases (mem_barnesWallDual_iff w).mp hw with ⟨u, hu, rfl⟩
    rcases (mem_barnesWallLattice_iff u).mp hu with ⟨a, rfl⟩
    have hinner := (mem_barnesWallLattice_iff_ketTilde_inner v).mp hv
    choose g hg using hinner
    refine ⟨∑ z : Fin n → Bool, star (a z) * g z, ?_⟩
    rw [inner_smul_left, hstar, sum_inner, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [inner_smul_left, ← mul_assoc, mul_comm ((1 - Complex.I) ^ n), mul_assoc, hg z, map_mul]
    congr 1
    rw [GaussianInt.toComplex_def', GaussianInt.toComplex_def']
    simp
  · intro hdual
    rw [mem_barnesWallLattice_iff_ketTilde_inner]
    intro z
    rcases hdual ((1 + Complex.I) ^ n • ketTilde n z) (ketTilde_dual_mem_barnesWallDual n z) with
      ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [inner_smul_left, hstar] at hc
    exact hc

/-- For any `u, v ∈ BW_n`, `(1 - i)^n ⟨u | v⟩ ∈ ℤ[i]`. -/
theorem one_sub_I_pow_mul_inner_mem_gaussianInt {n : ℕ} {u v : Qubits n}
    (hu : u ∈ barnesWallLattice n) (hv : v ∈ barnesWallLattice n) :
    ∃ c : GaussianInt, (1 - Complex.I) ^ n * inner ℂ u v = (c : ℂ) := by
  have hdual : (1 + Complex.I) ^ n • u ∈ barnesWallDual n :=
    (mem_barnesWallDual_iff _).mpr ⟨u, hu, rfl⟩
  rcases (mem_barnesWallLattice_iff_dual v).mp hv _ hdual with ⟨c, hc⟩
  have hstar : (starRingEnd ℂ) ((1 + Complex.I) ^ n) = (1 - Complex.I) ^ n := by
    rw [map_pow, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
  rw [inner_smul_left, hstar] at hc
  exact ⟨c, hc⟩

/-- For any `v ∈ BW_n`, `‖v‖² (1 + i)^n ∈ ℤ[i]` (`main.tex:596`). -/
theorem norm_sq_mul_one_add_I_pow_mem_gaussianInt {n : ℕ} {v : Qubits n}
    (hv : v ∈ barnesWallLattice n) :
    ∃ c : GaussianInt, ((‖v‖ ^ 2 : ℝ) : ℂ) * (1 + Complex.I) ^ n = (c : ℂ) := by
  rcases one_sub_I_pow_mul_inner_mem_gaussianInt hv hv with ⟨c, hc⟩
  refine ⟨star c, ?_⟩
  have hconj := congrArg (starRingEnd ℂ) hc
  rw [map_mul, map_pow, map_sub, map_one, Complex.conj_I, sub_neg_eq_add,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hconj
  have hreal : (starRingEnd ℂ) ((‖v‖ : ℂ) ^ 2) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Complex.conj_ofReal]
  rw [hreal, mul_comm] at hconj
  rw [hconj, GaussianInt.toComplex_def', GaussianInt.toComplex_def']
  simp

/-! ### Finiteness of Norm-Bounded Balls in `BW_n` -/

private theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

private theorem norm_bwGram1Inv_le (a b : Bool) : ‖(bwGram1Inv a b : ℂ)‖ ≤ 2 := by
  cases a <;> cases b <;>
    simp only [bwGram1Inv, GaussianInt.toComplex_def', Int.cast_one, Int.cast_neg, Int.cast_zero,
      one_mul, neg_mul, zero_mul, add_zero, zero_add]
  · rw [norm_one_add_I]; exact sqrt_two_le_two
  · norm_num
  · simp
  · rw [norm_one_add_I]; exact sqrt_two_le_two

private theorem norm_bwGramInv_le (n : ℕ) (x z : Fin n → Bool) :
    ‖(bwGramInv n x z : ℂ)‖ ≤ (2 : ℝ) ^ n := by
  rw [bwGramInv, map_prod, norm_prod]
  calc ∏ i : Fin n, ‖(bwGram1Inv (x i) (z i) : ℂ)‖
      ≤ ∏ _ : Fin n, (2 : ℝ) := by
        gcongr with i
        exact norm_bwGram1Inv_le (x i) (z i)
    _ = (2 : ℝ) ^ n := by simp

/-- Every norm-bounded ball in `BW_n` is finite. -/
theorem finite_barnesWallLattice_norm_le (n : ℕ) (R : ℝ) :
    {v : Qubits n | v ∈ barnesWallLattice n ∧ ‖v‖ ≤ R}.Finite := by
  let B : ℤ := ⌈(8 : ℝ) ^ n * max R 0⌉
  let box : Finset GaussianInt :=
    (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image fun p ↦ ⟨p.1, p.2⟩
  let S : Set (Qubits n) :=
    (Set.pi Set.univ fun _ : Fin n → Bool ↦ (box : Set GaussianInt)).image
      (fun a : (Fin n → Bool) → GaussianInt ↦ ∑ x, (a x : ℂ) • ketTilde n x)
  have hSfin : S.Finite := (Set.Finite.pi fun _ ↦ box.finite_toSet).image _
  refine hSfin.subset ?_
  rintro v ⟨hv, hnorm⟩
  rcases (mem_barnesWallLattice_iff v).mp hv with ⟨a, rfl⟩
  refine ⟨a, fun x _ ↦ ?_, rfl⟩
  have ha_eq : (a x : ℂ) = ∑ z : Fin n → Bool,
      (bwGramInv n x z : ℂ) *
        ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (∑ y, (a y : ℂ) • ketTilde n y)) :=
    ketTilde_coord_eq (fun y ↦ (a y : ℂ)) x
  have hnorm_a : ‖(a x : ℂ)‖ ≤ (8 : ℝ) ^ n * max R 0 := by
    rw [ha_eq]
    have hR : ‖∑ y, (a y : ℂ) • ketTilde n y‖ ≤ max R 0 := hnorm.trans (le_max_left R 0)
    have hsum := norm_sum_le (Finset.univ : Finset (Fin n → Bool)) fun z ↦
      (bwGramInv n x z : ℂ) *
        ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (∑ y, (a y : ℂ) • ketTilde n y))
    refine hsum.trans ?_
    have hterm (z : Fin n → Bool) :
        ‖(bwGramInv n x z : ℂ) *
          ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (∑ y, (a y : ℂ) • ketTilde n y))‖ ≤
        (4 : ℝ) ^ n * max R 0 := by
      rw [norm_mul, norm_mul, norm_pow, norm_one_sub_I]
      have hcs : ‖inner ℂ (ketTilde n z) (∑ y, (a y : ℂ) • ketTilde n y)‖ ≤ max R 0 := by
        calc ‖inner ℂ (ketTilde n z) (∑ y, (a y : ℂ) • ketTilde n y)‖
            ≤ ‖ketTilde n z‖ * ‖∑ y, (a y : ℂ) • ketTilde n y‖ := norm_inner_le_norm _ _
          _ = ‖∑ y, (a y : ℂ) • ketTilde n y‖ := by rw [norm_ketTilde, one_mul]
          _ ≤ max R 0 := hR
      have hsq2 : Real.sqrt 2 ^ n ≤ (2 : ℝ) ^ n :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrt_two_le_two n
      have h1 : ‖(bwGramInv n x z : ℂ)‖ * Real.sqrt 2 ^ n ≤ (4 : ℝ) ^ n := by
        calc ‖(bwGramInv n x z : ℂ)‖ * Real.sqrt 2 ^ n
            ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
              mul_le_mul (norm_bwGramInv_le n x z) hsq2 (by positivity) (by positivity)
          _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have h2 := mul_le_mul h1 hcs (norm_nonneg _) (by positivity)
      linarith
    calc ∑ z : Fin n → Bool, ‖(bwGramInv n x z : ℂ) *
            ((1 - Complex.I) ^ n * inner ℂ (ketTilde n z) (∑ y, (a y : ℂ) • ketTilde n y))‖
        ≤ ∑ _ : Fin n → Bool, (4 : ℝ) ^ n * max R 0 :=
          Finset.sum_le_sum fun z _ ↦ hterm z
      _ = (2 : ℝ) ^ n * ((4 : ℝ) ^ n * max R 0) := by simp
      _ = (8 : ℝ) ^ n * max R 0 := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hre : |(a x).re| ≤ B := by
    have h1 : ((|(a x).re| : ℤ) : ℝ) ≤ ‖(a x : ℂ)‖ := by
      have h2 : ((a x).re : ℝ) = (a x : ℂ).re := by simp
      rw [Int.cast_abs, h2]
      exact Complex.abs_re_le_norm _
    exact Int.cast_le.mp (h1.trans (hnorm_a.trans (Int.le_ceil _)))
  have him : |(a x).im| ≤ B := by
    have h1 : ((|(a x).im| : ℤ) : ℝ) ≤ ‖(a x : ℂ)‖ := by
      have h2 : ((a x).im : ℝ) = (a x : ℂ).im := by simp
      rw [Int.cast_abs, h2]
      exact Complex.abs_im_le_norm _
    exact Int.cast_le.mp (h1.trans (hnorm_a.trans (Int.le_ceil _)))
  simp only [Finset.mem_coe, box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  exact ⟨((a x).re, (a x).im), ⟨abs_le.mp hre, abs_le.mp him⟩, rfl⟩

/-! ### Clifford Automorphism Invariance (`main.tex:388-408`) and Tensor Closure -/

private theorem gateS_ketTilde_mem {n : ℕ} (A : Fin 1 ↪ Fin n) (x : Fin n → Bool) :
    unitaryEquiv (place A gateS) (ketTilde n x) ∈ barnesWallLattice n := by
  let j := A 0
  cases hxj : x j
  · have heq : unitaryEquiv (place A gateS) (ketTilde n x) = ketTilde n x := by
      ext y
      rw [unitaryEquiv_place_gateS, ketTilde_apply]
      cases hyj : y j
      · simp
      · have h0 : (ketTildeBit (x j)).ofLp (fun _ ↦ y j) = 0 := by simp [hxj, hyj]
        have hprod : ∏ i : Fin n, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0
        simp [hprod]
    rw [heq]
    exact ketTilde_mem_barnesWallLattice n x
  · have heq : unitaryEquiv (place A gateS) (ketTilde n x) =
        (-Complex.I) • ketTilde n (Function.update x j false) + Complex.I • ketTilde n x := by
      ext y
      rw [unitaryEquiv_place_gateS, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, ketTilde_apply, ketTilde_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest :
          (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (Function.update x j false i)).ofLp (fun _ ↦ y i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest, Function.update_self, hxj]
      have h1 : (if y j then Complex.I else 1) * (ketTildeBit true).ofLp (fun _ ↦ y j) =
          (-Complex.I) * (ketTildeBit false).ofLp (fun _ ↦ y j) +
            Complex.I * (ketTildeBit true).ofLp (fun _ ↦ y j) := by
        cases hyj : y j
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ketTildeBit_true_apply,
            ketTildeBit_false_apply, mul_one]
          field_simp [one_add_I_ne_zero]
          linear_combination Complex.I_sq
        · simp
      change ((if y j then Complex.I else 1) * ((ketTildeBit true).ofLp (fun _ ↦ y j) * _)) = _
      linear_combination (∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i)) * h1
    rw [heq, neg_smul]
    exact (barnesWallLattice n).add_mem
      ((barnesWallLattice n).neg_mem (I_smul_ketTilde_mem_barnesWallLattice n _))
      (I_smul_ketTilde_mem_barnesWallLattice n x)

private theorem gateHTilde_ketTilde_mem {n : ℕ} (A : Fin 1 ↪ Fin n) (x : Fin n → Bool) :
    unitaryEquiv (place A gateHTilde) (ketTilde n x) ∈ barnesWallLattice n := by
  let j := A 0
  cases hxj : x j
  · have heq : unitaryEquiv (place A gateHTilde) (ketTilde n x) =
        ketTilde n (Function.update x j true) := by
      ext y
      rw [unitaryEquiv_place_gateHTilde, ketTilde_apply, ketTilde_apply, ketTilde_apply]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [show A 0 = j from rfl,
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j false i))
          (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j true i))
          (Finset.mem_univ j)]
      have hrf : (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j false i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hrt : (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j true i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hrw : (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (Function.update x j true i)).ofLp (fun _ ↦ y i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      change (1 + Complex.I)⁻¹ *
        ((ketTildeBit (x j)).ofLp (fun _ ↦ Function.update y j false j) * _ +
          (if y j then -1 else 1) *
            ((ketTildeBit (x j)).ofLp (fun _ ↦ Function.update y j true j) * _)) = _
      rw [hrf, hrt, hrw, Function.update_self, Function.update_self, Function.update_self, hxj]
      simp [ketTildeBit_false_apply, ketTildeBit_true_apply]
    rw [heq]
    exact ketTilde_mem_barnesWallLattice n _
  · have heq : unitaryEquiv (place A gateHTilde) (ketTilde n x) =
        (-Complex.I) • ketTilde n (Function.update x j false) := by
      ext y
      rw [unitaryEquiv_place_gateHTilde, PiLp.smul_apply, smul_eq_mul, ketTilde_apply,
        ketTilde_apply, ketTilde_apply]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [show A 0 = j from rfl,
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j false i))
          (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j true i))
          (Finset.mem_univ j)]
      have hrf : (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j false i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hrt : (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y j true i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hrw : (∏ i ∈ Finset.univ.erase j,
            (ketTildeBit (Function.update x j false i)).ofLp (fun _ ↦ y i)) =
          ∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      change (1 + Complex.I)⁻¹ *
        ((ketTildeBit (x j)).ofLp (fun _ ↦ Function.update y j false j) * _ +
          (if y j then -1 else 1) *
            ((ketTildeBit (x j)).ofLp (fun _ ↦ Function.update y j true j) * _)) = _
      rw [hrf, hrt, hrw, Function.update_self, Function.update_self, Function.update_self, hxj]
      have h1 : (1 + Complex.I)⁻¹ *
          ((ketTildeBit true).ofLp (fun _ ↦ false) +
            (if y j then -1 else 1) * (ketTildeBit true).ofLp (fun _ ↦ true)) =
          (-Complex.I) * (ketTildeBit false).ofLp (fun _ ↦ y j) := by
        cases hyj : y j
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ketTildeBit_true_apply,
            ketTildeBit_false_apply, mul_one]
          field_simp [one_add_I_ne_zero]
          apply Complex.ext <;> simp [sq]
        · simp
      linear_combination (∏ i ∈ Finset.univ.erase j, (ketTildeBit (x i)).ofLp (fun _ ↦ y i)) * h1
    rw [heq, neg_smul]
    exact (barnesWallLattice n).neg_mem (I_smul_ketTilde_mem_barnesWallLattice n _)

private theorem gateCX_ketTilde_mem {n : ℕ} (A : Fin 2 ↪ Fin n) (x : Fin n → Bool) :
    unitaryEquiv (place A gateCX) (ketTilde n x) ∈ barnesWallLattice n := by
  let j := A 0
  let k := A 1
  have hjk : j ≠ k := fun h ↦ by have := A.injective h; simp at this
  have hkj : k ≠ j := hjk.symm
  cases hxj : x j
  · have heq : unitaryEquiv (place A gateCX) (ketTilde n x) = ketTilde n x := by
      ext y
      rw [unitaryEquiv_place_gateCX, ketTilde_apply, ketTilde_apply]
      change ∏ i, (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y k (xor (y k) (y j)) i) = _
      cases hyj : y j
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik]
      · have h0 : (ketTildeBit (x j)).ofLp (fun _ ↦ y j) = 0 := by simp [hxj, hyj]
        have h0' : (ketTildeBit (x j)).ofLp
            (fun _ ↦ Function.update y k (xor (y k) true) j) = 0 := by
          rw [Function.update_of_ne hjk]; exact h0
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0',
          Finset.prod_eq_zero (Finset.mem_univ j) h0]
    rw [heq]
    exact ketTilde_mem_barnesWallLattice n x
  · cases hxk : x k
    · let x11 : Fin n → Bool := Function.update (Function.update x j true) k true
      let x01 : Fin n → Bool := Function.update (Function.update x j false) k true
      let x10 : Fin n → Bool := Function.update (Function.update x j true) k false
      let x00 : Fin n → Bool := Function.update (Function.update x j false) k false
      have heq : unitaryEquiv (place A gateCX) (ketTilde n x) =
          ((⟨1, 1⟩ : GaussianInt) : ℂ) • ketTilde n x11 +
          ((⟨-1, 0⟩ : GaussianInt) : ℂ) • ketTilde n x01 +
          ((⟨-1, 0⟩ : GaussianInt) : ℂ) • ketTilde n x10 +
          ((⟨1, -1⟩ : GaussianInt) : ℂ) • ketTilde n x00 := by
        ext y
        rw [unitaryEquiv_place_gateCX]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ketTilde_apply,
          GaussianInt.toComplex_def', Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul,
          neg_mul, zero_mul, add_zero]
        let S : Finset (Fin n) := (Finset.univ.erase j).erase k
        have hsplit (u v : Fin n → Bool) :
            (∏ i : Fin n, (ketTildeBit (u i)).ofLp (fun _ ↦ v i)) =
            (ketTildeBit (u j)).ofLp (fun _ ↦ v j) *
              ((ketTildeBit (u k)).ofLp (fun _ ↦ v k) *
                ∏ i ∈ S, (ketTildeBit (u i)).ofLp (fun _ ↦ v i)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _
              (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)]
        let R : ℂ := ∏ i ∈ S, (ketTildeBit (x i)).ofLp (fun _ ↦ y i)
        have hR_lhs : (∏ i ∈ S, (ketTildeBit (x i)).ofLp
            (fun _ ↦ Function.update y k (xor (y k) (y j)) i)) = R :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hR_upd (bj bk : Bool) :
            (∏ i ∈ S, (ketTildeBit (Function.update (Function.update x j bj) k bk i)).ofLp
              (fun _ ↦ y i)) = R :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hik : i ≠ k := (Finset.mem_erase.mp hi).1
            have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            rw [Function.update_of_ne hik, Function.update_of_ne hij]
        change (∏ i, (ketTildeBit (x i)).ofLp (fun _ ↦ Function.update y k (xor (y k) (y j)) i)) = _
        rw [hsplit x _, hsplit x11 y, hsplit x01 y, hsplit x10 y, hsplit x00 y,
          hR_lhs, hR_upd true true, hR_upd false true, hR_upd true false, hR_upd false false]
        have hx11j : x11 j = true := by simp [x11, Function.update_of_ne hjk]
        have hx11k : x11 k = true := by simp [x11]
        have hx01j : x01 j = false := by simp [x01, Function.update_of_ne hjk]
        have hx01k : x01 k = true := by simp [x01]
        have hx10j : x10 j = true := by simp [x10, Function.update_of_ne hjk]
        have hx10k : x10 k = false := by simp [x10]
        have hx00j : x00 j = false := by simp [x00, Function.update_of_ne hjk]
        have hx00k : x00 k = false := by simp [x00]
        rw [hxj, hxk, hx11j, hx11k, hx01j, hx01k, hx10j, hx10k, hx00j, hx00k,
          Function.update_of_ne hjk, Function.update_self]
        have h2 : (ketTildeBit true).ofLp (fun _ ↦ y j) *
            (ketTildeBit false).ofLp (fun _ ↦ xor (y k) (y j)) =
            (1 + Complex.I) * ((ketTildeBit true).ofLp (fun _ ↦ y j) *
              (ketTildeBit true).ofLp (fun _ ↦ y k)) +
            (-1 : ℂ) * ((ketTildeBit false).ofLp (fun _ ↦ y j) *
              (ketTildeBit true).ofLp (fun _ ↦ y k)) +
            (-1 : ℂ) * ((ketTildeBit true).ofLp (fun _ ↦ y j) *
              (ketTildeBit false).ofLp (fun _ ↦ y k)) +
            (1 + -Complex.I) * ((ketTildeBit false).ofLp (fun _ ↦ y j) *
              (ketTildeBit false).ofLp (fun _ ↦ y k)) := by
          cases y j <;> cases y k <;>
            simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
              ketTildeBit_true_apply, ketTildeBit_false_apply, Bool.false_eq_true, ↓reduceIte,
              mul_one, mul_zero, one_mul, zero_mul, add_zero] <;>
            field_simp [one_add_I_ne_zero] <;>
            (apply Complex.ext <;> simp)
        linear_combination R * h2
      rw [heq]
      refine (barnesWallLattice n).add_mem ((barnesWallLattice n).add_mem
        ((barnesWallLattice n).add_mem ?_ ?_) ?_) ?_
      · exact gaussianInt_smul_mem_barnesWallLattice ⟨1, 1⟩ (ketTilde_mem_barnesWallLattice n x11)
      · exact gaussianInt_smul_mem_barnesWallLattice ⟨-1, 0⟩ (ketTilde_mem_barnesWallLattice n x01)
      · exact gaussianInt_smul_mem_barnesWallLattice ⟨-1, 0⟩ (ketTilde_mem_barnesWallLattice n x10)
      · exact gaussianInt_smul_mem_barnesWallLattice ⟨1, -1⟩ (ketTilde_mem_barnesWallLattice n x00)
    · have heq : unitaryEquiv (place A gateCX) (ketTilde n x) = ketTilde n x := by
        ext y
        rw [unitaryEquiv_place_gateCX, ketTilde_apply, ketTilde_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [hxk]
        · rw [Function.update_of_ne hik]
      rw [heq]
      exact ketTilde_mem_barnesWallLattice n x

/-- **Clifford Automorphisms of `BW_n` (Fact, `main.tex:388-405`)**: every unitary in the
Barnes–Wall Clifford group `⟨S, e^{-iπ/4} H, CX⟩` maps `BW_n` into `BW_n`. -/
theorem bwCliffordGroup_mapsTo_barnesWallLattice {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ bwCliffordGroup n)
    {v : Qubits n} (hv : v ∈ barnesWallLattice n) :
    unitaryEquiv C v ∈ barnesWallLattice n := by
  have hgen (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
      (hU : ∀ x : Fin n → Bool, unitaryEquiv U (ketTilde n x) ∈ barnesWallLattice n)
      {w : Qubits n} (hw : w ∈ barnesWallLattice n) :
      unitaryEquiv U w ∈ barnesWallLattice n := by
    rcases (mem_barnesWallLattice_iff w).mp hw with ⟨a, rfl⟩
    rw [map_sum]
    refine (barnesWallLattice n).sum_mem fun x _ ↦ ?_
    rw [map_smul]
    exact gaussianInt_smul_mem_barnesWallLattice (a x) (hU x)
  exact bwCliffordGroup_induction
    (fun A _ hw ↦ hgen _ (gateS_ketTilde_mem A) hw)
    (fun A _ hw ↦ hgen _ (gateHTilde_ketTilde_mem A) hw)
    (fun A _ hw ↦ hgen _ (gateCX_ketTilde_mem A) hw)
    hC v hv

/-- **Corollary (`main.tex:406-408`)**: every stabilizer state belongs to `BW_n` up to a unit-norm
global phase. -/
theorem isStabilizerState_mem_barnesWallLattice_upToPhase {n : ℕ} {s : Qubits n}
    (hs : IsStabilizerState s) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • s ∈ barnesWallLattice n := by
  rcases (isStabilizerState_iff s).mp hs with ⟨C, hC, rfl⟩
  rcases (cliffordGroup_eq_bwCliffordGroup_upToPhase n).1 C hC with ⟨U, ω, hU, hω, hCU⟩
  refine ⟨ω⁻¹, by rw [norm_inv, hω, inv_one], ?_⟩
  have heq : ω⁻¹ • unitaryEquiv C (ketZero n) = unitaryEquiv U (ketZero n) := by
    ext y
    rw [PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply, unitaryEquiv_apply, hCU]
    simp [Matrix.smul_mulVec, smul_eq_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by
      rw [hω]; norm_num))]
  rw [heq]
  have h0 : ketZero n = ketTilde n (fun _ ↦ false) := by
    ext y
    rw [ketZero_eq_ket, ket_apply, ketTilde_apply]
    by_cases hy : y = fun _ ↦ false
    · subst hy; simp
    · rw [ite_eq_right hy]
      have hex : ∃ i, y i = true := by
        by_contra h; push Not at h
        exact hy (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
      rcases hex with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [h0]
  exact bwCliffordGroup_mapsTo_barnesWallLattice hU (ketTilde_mem_barnesWallLattice n _)

theorem isStabilizerStateUpToPhase_mem_barnesWallLattice {n : ℕ} {s : Qubits n}
    (hs : IsStabilizerStateUpToPhase s) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • s ∈ barnesWallLattice n := by
  rcases (isStabilizerStateUpToPhase_iff s).mp hs with ⟨η, hη, hst⟩
  rcases isStabilizerState_mem_barnesWallLattice_upToPhase hst with ⟨ω, hω, hmem⟩
  refine ⟨ω * η, by rw [norm_mul, hω, hη, one_mul], ?_⟩
  rwa [mul_smul]

/-- Every computational basis vector `|x⟩` lies in `BW_n`. -/
theorem ket_mem_barnesWallLattice {n : ℕ} (x : Fin n → Bool) :
    ket x ∈ barnesWallLattice n := by
  rw [mem_barnesWallLattice_iff_ketTilde_inner]
  intro z
  have h1 (a b : Bool) : ∃ c : GaussianInt,
      (1 - Complex.I) * star ((ketTildeBit a).ofLp (fun _ ↦ b)) = (c : ℂ) := by
    cases a <;> cases b
    · exact ⟨⟨1, -1⟩, by simp [GaussianInt.toComplex_def', sub_eq_add_neg]⟩
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      simp only [ketTildeBit_true_apply, star_inv₀, Complex.star_def, map_add, map_one,
        Complex.conj_I, ← sub_eq_add_neg, mul_inv_cancel₀ one_sub_I_ne_zero, map_one]
    · refine ⟨1, ?_⟩
      simp only [ketTildeBit_true_apply, star_inv₀, Complex.star_def, map_add, map_one,
        Complex.conj_I, ← sub_eq_add_neg, mul_inv_cancel₀ one_sub_I_ne_zero, map_one]
  choose c hc using fun i : Fin n ↦ h1 (z i) (x i)
  refine ⟨∏ i : Fin n, c i, ?_⟩
  rw [inner_ket_right, ketTilde_apply, star_prod, map_prod]
  have hpow : (1 - Complex.I) ^ n = ∏ _ : Fin n, (1 - Complex.I) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ hc i

/-- Tensor product of two Barnes–Wall lattice vectors lies in `BW_{n+m}`. -/
theorem tensorState_mem_barnesWallLattice {n m : ℕ} {u : Qubits n} {v : Qubits m}
    (hu : u ∈ barnesWallLattice n) (hv : v ∈ barnesWallLattice m) :
    tensorState u v ∈ barnesWallLattice (n + m) := by
  rcases (mem_barnesWallLattice_iff u).mp hu with ⟨a, rfl⟩
  rcases (mem_barnesWallLattice_iff v).mp hv with ⟨b, rfl⟩
  rw [mem_barnesWallLattice_iff]
  refine ⟨fun x ↦ a (fun i ↦ x (Fin.castAdd m i)) * b (fun j ↦ x (Fin.natAdd n j)), ?_⟩
  ext y
  rw [tensorState_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  rw [← (splitFinEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hca : (fun i : Fin n ↦ (splitFinEquiv n m).symm (p, q) (Fin.castAdd m i)) = p := by
    funext i; simp [splitFinEquiv_symm_apply, Fin.append_left]
  have hna : (fun j : Fin m ↦ (splitFinEquiv n m).symm (p, q) (Fin.natAdd n j)) = q := by
    funext j; simp [splitFinEquiv_symm_apply, Fin.append_right]
  rw [hca, hna, GaussianInt.toComplex_mul, ketTilde_apply, ketTilde_apply, ketTilde_apply,
    Fin.prod_univ_add]
  have hkt1 : (∏ i : Fin n, (ketTildeBit ((splitFinEquiv n m).symm (p, q) (Fin.castAdd m i))).ofLp
      (fun _ ↦ y (Fin.castAdd m i))) =
      ∏ i : Fin n, (ketTildeBit (p i)).ofLp (fun _ ↦ y (Fin.castAdd m i)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [congrFun hca i]
  have hkt2 : (∏ j : Fin m, (ketTildeBit ((splitFinEquiv n m).symm (p, q) (Fin.natAdd n j))).ofLp
      (fun _ ↦ y (Fin.natAdd n j))) =
      ∏ j : Fin m, (ketTildeBit (q j)).ofLp (fun _ ↦ y (Fin.natAdd n j)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [congrFun hna j]
  rw [hkt1, hkt2]
  ring

/-! ### 1-Qubit Splitting and Minimal Norm Lower Bound (`main.tex:409-411`) -/

/-- The `b`-slice of an `(n+1)`-qubit state along qubit `0`. -/
noncomputable def sliceFirst {n : ℕ} (b : Bool) (v : Qubits (n + 1)) : Qubits n :=
  WithLp.toLp 2 fun x ↦ v.ofLp (Fin.cons b x)

@[simp]
theorem sliceFirst_apply {n : ℕ} (b : Bool) (v : Qubits (n + 1)) (x : Fin n → Bool) :
    (sliceFirst b v).ofLp x = v.ofLp (Fin.cons b x) := by
  rfl

theorem sliceFirst_eq_zero_iff {n : ℕ} (v : Qubits (n + 1)) :
    v = 0 ↔ sliceFirst false v = 0 ∧ sliceFirst true v = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> rfl
  · rintro ⟨h0, h1⟩
    ext y
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hy]
    cases hy0 : y 0
    · exact congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail y)) h0
    · exact congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail y)) h1

theorem inner_eq_sliceFirst {n : ℕ} (u v : Qubits (n + 1)) :
    inner ℂ u v = inner ℂ (sliceFirst false u) (sliceFirst false v) +
      inner ℂ (sliceFirst true u) (sliceFirst true v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct]
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun y ↦ (y 0, Fin.tail y)
      left_inv := fun ⟨b, x⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun y ↦ Fin.cons_self_tail y }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem norm_sq_eq_sliceFirst {n : ℕ} (v : Qubits (n + 1)) :
    ‖v‖ ^ 2 = ‖sliceFirst false v‖ ^ 2 + ‖sliceFirst true v‖ ^ 2 := by
  have h := congrArg Complex.re (inner_eq_sliceFirst v v)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.add_re,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact h

/-- Structural splitting of `v ∈ BW_{n+1}` along qubit `0`: `(1 + i) u ∈ BW_n`,
`(1 + i) w ∈ BW_n`, and `u - w ∈ BW_n`. -/
theorem barnesWall_sliceFirst_props {n : ℕ} {v : Qubits (n + 1)}
    (hv : v ∈ barnesWallLattice (n + 1)) :
    (1 + Complex.I) • sliceFirst false v ∈ barnesWallLattice n ∧
    (1 + Complex.I) • sliceFirst true v ∈ barnesWallLattice n ∧
    sliceFirst false v - sliceFirst true v ∈ barnesWallLattice n := by
  rcases (mem_barnesWallLattice_iff v).mp hv with ⟨a, rfl⟩
  let v₀ : Qubits n := ∑ x : Fin n → Bool, (a (Fin.cons false x) : ℂ) • ketTilde n x
  let v₁ : Qubits n := ∑ x : Fin n → Bool, (a (Fin.cons true x) : ℂ) • ketTilde n x
  have hv₀ : v₀ ∈ barnesWallLattice n := (mem_barnesWallLattice_iff v₀).mpr ⟨_, rfl⟩
  have hv₁ : v₁ ∈ barnesWallLattice n := (mem_barnesWallLattice_iff v₁).mpr ⟨_, rfl⟩
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun y ↦ (y 0, Fin.tail y)
      left_inv := fun ⟨b, x⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun y ↦ Fin.cons_self_tail y }
  have hsf (b : Bool) : sliceFirst b (∑ y, (a y : ℂ) • ketTilde (n + 1) y) =
      (if b then 0 else v₀) + (1 + Complex.I)⁻¹ • v₁ := by
    ext z
    rw [sliceFirst_apply, WithLp.ofLp_sum, Finset.sum_apply, ← e.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
    simp only [e, Equiv.coe_fn_mk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ketTilde_apply,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ketTildeBit_false_apply,
      ketTildeBit_true_apply]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, v₀, v₁, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, ketTilde_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    · simp only [↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
        PiLp.smul_apply, smul_eq_mul, v₁, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum,
        ketTilde_apply]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
  have h0 : sliceFirst false (∑ y, (a y : ℂ) • ketTilde (n + 1) y) =
      v₀ + (1 + Complex.I)⁻¹ • v₁ := by simpa using hsf false
  have h1 : sliceFirst true (∑ y, (a y : ℂ) • ketTilde (n + 1) y) =
      (1 + Complex.I)⁻¹ • v₁ := by simpa using hsf true
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, smul_add, smul_smul, mul_inv_cancel₀ one_add_I_ne_zero, one_smul]
    have h1I : (1 + Complex.I : ℂ) = ((⟨1, 1⟩ : GaussianInt) : ℂ) := by
      simp [GaussianInt.toComplex_def']
    rw [h1I]
    exact (barnesWallLattice n).add_mem
      (gaussianInt_smul_mem_barnesWallLattice ⟨1, 1⟩ hv₀) hv₁
  · rw [h1, smul_smul, mul_inv_cancel₀ one_add_I_ne_zero, one_smul]
    exact hv₁
  · rw [h0, h1, add_sub_cancel_right]
    exact hv₀

/-- **Minimal norm of `BW_n` (Fact, `main.tex:409-411`, lower bound)**: every nonzero vector in
`BW_n` has Euclidean norm at least `1`. -/
theorem norm_ge_one_of_mem_barnesWallLattice {n : ℕ} :
    ∀ {v : Qubits n}, v ∈ barnesWallLattice n → v ≠ 0 → 1 ≤ ‖v‖ := by
  induction n with
  | zero =>
    intro v hv hne
    rcases (mem_barnesWallLattice_iff v).mp hv with ⟨a, rfl⟩
    let e0 : Fin 0 → Bool := Fin.elim0
    have hv_eq : ∑ x : Fin 0 → Bool, (a x : ℂ) • ketTilde 0 x =
        (a e0 : ℂ) • ketTilde 0 e0 :=
      Finset.sum_eq_single e0 (fun x _ hx ↦ absurd (Subsingleton.elim x e0) hx)
        (fun h ↦ absurd (Finset.mem_univ e0) h)
    have ha0 : a e0 ≠ 0 := by
      intro h0
      apply hne
      rw [hv_eq, h0, map_zero, zero_smul]
    have hnorm_ge : (1 : ℝ) ≤ ‖(a e0 : ℂ)‖ ^ 2 := by
      have hpos : (1 : ℤ) ≤ (a e0).norm := by
        have := GaussianInt.norm_pos.mpr ha0
        omega
      have hsq : ‖(a e0 : ℂ)‖ ^ 2 = ((a e0).norm : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, GaussianInt.toComplex_def', Zsqrtd.norm]
        simp
      rw [hsq]
      exact_mod_cast hpos
    rw [hv_eq, norm_smul, norm_ketTilde, mul_one]
    nlinarith [norm_nonneg (a e0 : ℂ)]
  | succ n ih =>
    intro v hv hne
    obtain ⟨hu_sc, hw_sc, hdiff⟩ := barnesWall_sliceFirst_props hv
    have hsq := norm_sq_eq_sliceFirst v
    by_cases hw0 : sliceFirst true v = 0
    · have hu_mem : sliceFirst false v ∈ barnesWallLattice n := by simpa [hw0] using hdiff
      have hu_ne : sliceFirst false v ≠ 0 :=
        fun hu0 ↦ hne ((sliceFirst_eq_zero_iff v).mpr ⟨hu0, hw0⟩)
      have hih := ih hu_mem hu_ne
      rw [hw0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      nlinarith [norm_nonneg v, norm_nonneg (sliceFirst false v)]
    · by_cases hu0 : sliceFirst false v = 0
      · have hw_mem : sliceFirst true v ∈ barnesWallLattice n := by
          have : -sliceFirst true v ∈ barnesWallLattice n := by simpa [hu0] using hdiff
          simpa using (barnesWallLattice n).neg_mem this
        have hih := ih hw_mem hw0
        rw [hu0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [norm_nonneg v, norm_nonneg (sliceFirst true v)]
      · have hu_ne : (1 + Complex.I) • sliceFirst false v ≠ 0 :=
          smul_ne_zero one_add_I_ne_zero hu0
        have hw_ne : (1 + Complex.I) • sliceFirst true v ≠ 0 :=
          smul_ne_zero one_add_I_ne_zero hw0
        have h1 := ih hu_sc hu_ne
        have h2 := ih hw_sc hw_ne
        rw [norm_smul, norm_one_add_I] at h1 h2
        have h1sq : 1 ≤ 2 * ‖sliceFirst false v‖ ^ 2 := by
          have := mul_self_le_mul_self zero_le_one h1
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          nlinarith
        have h2sq : 1 ≤ 2 * ‖sliceFirst true v‖ ^ 2 := by
          have := mul_self_le_mul_self zero_le_one h2
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          nlinarith
        nlinarith [norm_nonneg v]

end Papers.arxiv_2503_04101
