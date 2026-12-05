module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "One generator
   algebras", arXiv:2512.20187 (v1), https://arxiv.org/abs/2512.20187. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2512_20187.WreathAutomorphisms
public import Papers.arxiv_2512_20187.IsomorphismClassification
public import Papers.arxiv_2512_20187.TruncatedMatrixGroup

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semidirect-Product and Wreath-Product Automorphisms of One-Generator Algebras

Formalization of the opening theorem of Section 3.2 and all of Subsubsection 3.2.2 of Mohamad
Maassarani, *One generator algebras over perfect fields* (`arXiv:2512.20187v1`) under standard
Lean axioms, together with the combined wreath-semidirect decomposition of the `K`-algebra
automorphism group of a general model algebra `OneGenModel L n`.

## Main declarations

- `oneGenModelAutMulEquivWreath`: natural group isomorphism between
  `OneGenModel L n ≃ₐ[K] OneGenModel L n` and the product of wreath products
  `∀ i j, (TruncPoly (L i) (j + 1) ≃ₐ[K] TruncPoly (L i) (j + 1)) ≀ S_{n i j}`.
- `exists_algEquiv_of_autTruncPoly`, `existsUnique_algEquiv_of_autTruncPoly`,
  `baseAutOfTruncAut`: stabilization of `L ⊂ L[X]/(X^n)` under `K`-algebra automorphisms over a
  perfect field `K` and the induced group homomorphism `Aut_K(L[X]/(X^n)) →* Aut_K(L)`.
- `liftFieldAut`, `existsUnique_autTruncPoly_algebraMap_and_root`, `liftFieldAutHom`,
  `liftFieldAutHom_injective`: canonical lift `σ^X` fixing `X` and the injective group
  homomorphism `Φ : Aut_K(L) →* Aut_K(L[X]/(X^n))`.
- `relAutConjAction`, `autTruncPolyMulEquivSemidirect`, `relAutConjAction_apply_root`,
  `autEquivProd_relAutConjAction`: conjugation action `θ` of `Aut_K(L)` on
  `Aut_L(L[X]/(X^n))`, semidirect decomposition
  `Aut_K(L[X]/(X^n)) ≃* Aut_L(L[X]/(X^n)) ⋊_θ Aut_K(L)`, and coefficient action formula on `X`.
- `gnConjAction`, `coe_gnConjAction`, `coe_gnConjAction_of_matrixA`,
  `gnMulEquivAut_gnConjAction`, `autTruncPolyMulEquivGnSemidirect`,
  `oneGenModelAutMulEquivWreathGnSemidirect`: entrywise Galois action `β` on `G_n(L)`,
  semidirect isomorphism `Aut_K(L[X]/(X^n)) ≃* G_n(L) ⋊_β Aut_K(L)`, and full wreath-semidirect
  decomposition of `Aut_K(OneGenModel L n)`.
- `sanityCheck_gaussianRat_cube`: non-vacuity check on `ℚ(i)[X]/(X^3)` over `ℚ` witnessing a
  nontrivial semidirect action `β` and non-commuting `ℚ`-algebra automorphisms.

## Source correspondence

- `one_generator_algebras.tex`:
  - Section 3.2, Theorem (lines 281–284): `oneGenModelAutMulEquivWreath`,
    `oneGenModelAutMulEquivWreath_symm_apply_apply`.
  - Subsubsection 3.2.2, Proposition (`\label{sigma}`, lines 355–362):
    `exists_algEquiv_of_autTruncPoly`, `existsUnique_algEquiv_of_autTruncPoly`,
    `baseAutOfTruncAut`, `autTruncPoly_algebraMap`, `autTruncPoly_of`.
  - Subsubsection 3.2.2, Proposition on `σ^X` and `Φ` (lines 363–371):
    `liftFieldAut`, `existsUnique_autTruncPoly_algebraMap_and_root`, `liftFieldAutHom`,
    `liftFieldAutHom_injective`.
  - Subsubsection 3.2.2, Proposition on `Aut_L(L[X]/(X^n)) ⋊_θ Aut_K(L)` (lines 372–377):
    `relAutConjAction`, `restrictScalars_relAutConjAction`, `autTruncPolyMulEquivSemidirect`.
  - Subsubsection 3.2.2, Proposition on `θ(σ)(f)(X)` (lines 380–388):
    `relAutConjAction_apply_root`, `autEquivProd_relAutConjAction`.
  - Subsubsection 3.2.2, Theorem on `G_n(L) ⋊_β Aut_K(L)` (lines 391–398) and Abstract / Main
    Results full decomposition (lines 72, 77): `gnConjAction`, `coe_gnConjAction`,
    `coe_gnConjAction_of_matrixA`, `gnMulEquivAut_gnConjAction`,
    `autTruncPolyMulEquivGnSemidirect`, `oneGenModelAutMulEquivWreathGnSemidirect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_20187

open Polynomial

section ModelWreathDecomposition

/-- Uncurrying `OneGenModel L n` into a single product indexed by `Σ i : Fin k, Fin (m i)`. -/
private noncomputable def oneGenModelUncurryAlgEquiv {K : Type*} [Field K] {k : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ) :
    OneGenModel L n ≃ₐ[K]
      (∀ p : Σ i : Fin k, Fin (m i),
        Fin (n p.1 p.2) → TruncPoly (L p.1) ((p.2 : ℕ) + 1)) where
  toFun x p r := x p.1 p.2 r
  invFun y i j r := y ⟨i, j⟩ r
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem truncFactor_pairwise {K : Type*} [Field K] {k : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂)) (m : Fin k → ℕ) :
    Pairwise fun p₁ p₂ : Σ i : Fin k, Fin (m i) ↦
      IsEmpty (TruncPoly (L p₁.1) ((p₁.2 : ℕ) + 1) ≃ₐ[K]
        TruncPoly (L p₂.1) ((p₂.2 : ℕ) + 1)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  refine ⟨fun e ↦ hne ?_⟩
  obtain ⟨⟨eL⟩, hdeg⟩ :=
    (nonempty_algEquiv_adjoinRoot_X_pow_iff (K := K) (L := L i₁) (L' := L i₂)
      (Nat.succ_pos _) (Nat.succ_pos _)).mp ⟨e⟩
  dsimp only at eL hdeg
  have hi : i₁ = i₂ := by
    by_contra hne_i
    exact (hLpair hne_i).false eL
  subst hi
  obtain rfl : j₁ = j₂ := Fin.ext (by omega)
  rfl

private def sigmaPiCurryMulEquiv {k : ℕ} {m : Fin k → ℕ}
    (G : (i : Fin k) → Fin (m i) → Type*) [∀ i j, Mul (G i j)] :
    (∀ p : Σ i : Fin k, Fin (m i), G p.1 p.2) ≃* ∀ (i : Fin k) (j : Fin (m i)), G i j where
  toFun w i j := w ⟨i, j⟩
  invFun w p := w p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Natural group isomorphism decomposing the `K`-algebra automorphism group of
`OneGenModel L n` into the product of wreath products
`∀ i j, Aut_K(L_i[X]/(X^{j+1})) ≀ S_{n_{i,j}}`. -/
noncomputable def oneGenModelAutMulEquivWreath {K : Type*} [Field K] {k : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ) :
    (OneGenModel L n ≃ₐ[K] OneGenModel L n) ≃*
      ∀ (i : Fin k) (j : Fin (m i)),
        TauCeti.WreathProduct
          (TruncPoly (L i) ((j : ℕ) + 1) ≃ₐ[K] TruncPoly (L i) ((j : ℕ) + 1))
          (Fin (n i j)) :=
  (AlgEquiv.autCongr (oneGenModelUncurryAlgEquiv (K := K) L n)).trans
    ((piAlgAutMulEquivWreath
      (fun p : Σ i : Fin k, Fin (m i) ↦ TruncPoly (L p.1) ((p.2 : ℕ) + 1))
      (fun _ ↦ isTwoIdempotentRing_adjoinRoot_X_pow (Nat.succ_pos _))
      (truncFactor_pairwise L hLpair m)
      (fun p ↦ n p.1 p.2)).trans
      (sigmaPiCurryMulEquiv fun i j ↦
        TauCeti.WreathProduct
          (TruncPoly (L i) ((j : ℕ) + 1) ≃ₐ[K] TruncPoly (L i) ((j : ℕ) + 1))
          (Fin (n i j))))

@[simp]
theorem oneGenModelAutMulEquivWreath_symm_apply_apply {K : Type*} [Field K] {k : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ)
    (w : ∀ (i : Fin k) (j : Fin (m i)),
      TauCeti.WreathProduct
        (TruncPoly (L i) ((j : ℕ) + 1) ≃ₐ[K] TruncPoly (L i) ((j : ℕ) + 1))
        (Fin (n i j)))
    (x : OneGenModel L n) (i : Fin k) (j : Fin (m i)) (r : Fin (n i j)) :
    (oneGenModelAutMulEquivWreath L hLpair n).symm w x i j r =
      (w i j).left r (x i j ((w i j).right⁻¹ r)) := by
  dsimp only [oneGenModelAutMulEquivWreath, MulEquiv.symm_trans_apply, AlgEquiv.autCongr_symm,
    AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, sigmaPiCurryMulEquiv,
    oneGenModelUncurryAlgEquiv]
  exact piAlgAutMulEquivWreath_symm_apply_apply
    (fun p : Σ i : Fin k, Fin (m i) ↦ TruncPoly (L p.1) ((p.2 : ℕ) + 1))
    (fun _ ↦ isTwoIdempotentRing_adjoinRoot_X_pow (Nat.succ_pos _))
    (truncFactor_pairwise L hLpair m) (fun p ↦ n p.1 p.2)
    (fun p ↦ w p.1 p.2) (fun p r' ↦ x p.1 p.2 r') ⟨i, j⟩ r

end ModelWreathDecomposition

section BaseFieldStabilization

/-- A multiple of `X ^ m` in `TruncPoly L n` has vanishing `j`-th coefficient for all `j < m`. -/
private theorem truncCoeff_root_pow_mul_of_lt {L : Type*} [Field L] {n j m : ℕ}
    (hjm : j < m) (z : TruncPoly L n) :
    truncCoeff L n j ((AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ m * z) = 0 := by
  conv_lhs => rw [eq_sum_truncCoeff n z]
  rw [Finset.mul_sum, truncCoeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_left_comm, ← pow_add, truncCoeff_algebraMap_mul_root_pow]
  split_ifs with h
  · omega
  · rfl

/-- Decomposition `y = b + c X ^ k + X ^ (k + 1) * w` at the minimal positive index `k` where
`truncCoeff L n k y ≠ 0`. -/
private theorem decomp_at_min_pos_truncCoeff {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (y : TruncPoly L n)
    (hlow : ∀ j : ℕ, 1 ≤ j → j < k → truncCoeff L n j y = 0) :
    ∃ w : TruncPoly L n,
      y = algebraMap L (TruncPoly L n) (truncCoeff L n 0 y) +
        algebraMap L (TruncPoly L n) (truncCoeff L n k y) *
          (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ k +
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ (k + 1) * w := by
  let r := AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)
  let hiSet : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ k < (m : ℕ)
  refine ⟨∑ m ∈ hiSet,
    algebraMap L (TruncPoly L n) (truncCoeff L n m y) * r ^ ((m : ℕ) - (k + 1)), ?_⟩
  conv_lhs => rw [eq_sum_truncCoeff n y]
  have h0_ne_k : (⟨0, by omega⟩ : Fin n) ≠ ⟨k, hkn⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  have hk_mem : (⟨k, hkn⟩ : Fin n) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n) :=
    Finset.mem_erase.mpr ⟨h0_ne_k.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hk_mem, ← add_assoc]
  simp only [pow_zero, mul_one]
  congr 1
  have hpart : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨k, hkn⟩ =
      (Finset.univ.filter fun m : Fin n ↦ 1 ≤ (m : ℕ) ∧ (m : ℕ) < k) ∪ hiSet := by
    ext ⟨m, hm⟩
    simp [hiSet, Fin.ext_iff]
    omega
  rw [hpart, Finset.sum_union]
  · have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ 1 ≤ (m : ℕ) ∧ (m : ℕ) < k),
        algebraMap L (TruncPoly L n) (truncCoeff L n m y) * r ^ (m : ℕ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        rw [hlow m hm.2.1 hm.2.2, map_zero, zero_mul]
    rw [hzero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hm.2]
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiSet] at hm1 hm2
    omega

section PerfectBase

variable {K L : Type*} [Field K] [PerfectField K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Over a perfect field `K`, any `K`-algebra endomorphism of `TruncPoly L n` (`1 ≤ n`) sends
every scalar in `L` to an element with vanishing positive-degree `truncCoeff`s, proved via
Taylor expansion of `minpoly K a` and separability. -/
private theorem algHom_algebraMap_truncCoeff_pos_eq_zero {n : ℕ}
    (f : TruncPoly L n →ₐ[K] TruncPoly L n) (a : L) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    truncCoeff L n k (f (algebraMap L (TruncPoly L n) a)) = 0 := by
  classical
  let y : TruncPoly L n := f (algebraMap L (TruncPoly L n) a)
  by_contra hne
  have hex : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ truncCoeff L n m y ≠ 0 := ⟨k, hk1, hkn, hne⟩
  let m := Nat.find hex
  have hm1 : 1 ≤ m := (Nat.find_spec hex).1
  have hmn : m < n := (Nat.find_spec hex).2.1
  have hmc : truncCoeff L n m y ≠ 0 := (Nat.find_spec hex).2.2
  have hlow : ∀ j : ℕ, 1 ≤ j → j < m → truncCoeff L n j y = 0 := fun j hj1 hjm ↦ by
    by_contra hjc
    exact Nat.find_min hex hjm ⟨hj1, lt_trans hjm hmn, hjc⟩
  obtain ⟨w, hy_eq⟩ := decomp_at_min_pos_truncCoeff hm1 hmn y hlow
  let b : L := truncCoeff L n 0 y
  let c : L := truncCoeff L n m y
  let r : TruncPoly L n := AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)
  let P : K[X] := minpoly K a
  let ι : L →ₐ[K] TruncPoly L n := Algebra.algHom K L (TruncPoly L n)
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hPsep : P.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have haeval_y : aeval y P = 0 := by
    change aeval ((f.comp ι) a) P = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval K a, map_zero]
  let PT : (TruncPoly L n)[X] := P.map (algebraMap K (TruncPoly L n))
  let x₀ : TruncPoly L n := algebraMap L (TruncPoly L n) b
  let δ : TruncPoly L n := algebraMap L (TruncPoly L n) c * r ^ m + r ^ (m + 1) * w
  have hy_split : y = x₀ + δ := by
    dsimp only [x₀, δ, b, c, r]
    rw [← add_assoc]
    exact hy_eq
  obtain ⟨q, hq_taylor⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add PT x₀ δ
  rw [← hy_split, eval_map_algebraMap P y, haeval_y] at hq_taylor
  have hPT_x₀ : PT.eval x₀ = algebraMap L (TruncPoly L n) (aeval b P) := by
    rw [eval_map_algebraMap]
    exact Polynomial.aeval_algHom_apply ι b P
  have hPT_deriv_x₀ : PT.derivative.eval x₀ =
      algebraMap L (TruncPoly L n) (aeval b P.derivative) := by
    rw [derivative_map, eval_map_algebraMap]
    exact Polynomial.aeval_algHom_apply ι b P.derivative
  have hδ_sq : ∃ z : TruncPoly L n, q * δ ^ 2 = r ^ (m + 1) * z := by
    refine ⟨q * (r ^ (m - 1) * (algebraMap L (TruncPoly L n) c + r * w) ^ 2), ?_⟩
    have hδ_fac : δ = r ^ m * (algebraMap L (TruncPoly L n) c + r * w) := by
      dsimp only [δ]; rw [pow_succ]; ring
    have hm2 : m * 2 = (m + 1) + (m - 1) := by omega
    rw [hδ_fac, mul_pow, ← pow_mul, hm2, pow_add]
    ring
  obtain ⟨z, hz⟩ := hδ_sq
  let rem : TruncPoly L n := z + algebraMap L (TruncPoly L n) (aeval b P.derivative) * w
  have hexp : algebraMap L (TruncPoly L n) (aeval b P) +
      algebraMap L (TruncPoly L n) (aeval b P.derivative * c) * r ^ m +
      r ^ (m + 1) * rem = 0 := by
    have hlin : PT.derivative.eval x₀ * δ =
        algebraMap L (TruncPoly L n) (aeval b P.derivative * c) * r ^ m +
        r ^ (m + 1) * (algebraMap L (TruncPoly L n) (aeval b P.derivative) * w) := by
      rw [hPT_deriv_x₀]; dsimp only [δ]; rw [map_mul]; ring
    calc algebraMap L (TruncPoly L n) (aeval b P) +
          algebraMap L (TruncPoly L n) (aeval b P.derivative * c) * r ^ m +
          r ^ (m + 1) * rem
        = q * δ ^ 2 + PT.derivative.eval x₀ * δ + PT.eval x₀ := by
          dsimp only [rem]; rw [hz, hlin, hPT_x₀]; ring
      _ = 0 := hq_taylor
  have haeval_b : aeval b P = 0 := by
    have h0 := congrArg (truncCoeff L n 0) hexp
    rw [truncCoeff_add, truncCoeff_add, truncCoeff_zero,
      truncCoeff_algebraMap, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, by omega⟩)),
      truncCoeff_algebraMap_mul_root_pow,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      truncCoeff_root_pow_mul_of_lt (Nat.succ_pos m), add_zero, add_zero] at h0
    exact h0
  have haeval_db : aeval b P.derivative = 0 := by
    have hm0 := congrArg (truncCoeff L n m) hexp
    rw [truncCoeff_add, truncCoeff_add, truncCoeff_zero,
      truncCoeff_algebraMap, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      truncCoeff_algebraMap_mul_root_pow,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, hmn⟩)),
      truncCoeff_root_pow_mul_of_lt (Nat.lt_succ_self m), zero_add, add_zero] at hm0
    exact (mul_eq_zero.mp hm0).resolve_right hmc
  obtain ⟨U, V, hUV⟩ : IsCoprime P P.derivative := hPsep
  have hcop_b := congrArg (aeval b) hUV
  rw [map_add, map_mul, map_mul, map_one, haeval_b, haeval_db,
    mul_zero, mul_zero, add_zero] at hcop_b
  exact zero_ne_one hcop_b

private theorem algEquiv_algebraMap_eq_truncCoeff_zero {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) (a : L) :
    f (algebraMap L (TruncPoly L n) a) =
      algebraMap L (TruncPoly L n) (truncCoeff L n 0 (f (algebraMap L (TruncPoly L n) a))) := by
  obtain ⟨b, hb⟩ := (eq_algebraMap_iff (f (algebraMap L (TruncPoly L n) a))).mpr
    (fun k hk1 hkn ↦ algHom_algebraMap_truncCoeff_pos_eq_zero f.toAlgHom a hk1 hkn)
  have hb0 : truncCoeff L n 0 (f (algebraMap L (TruncPoly L n) a)) = b := by
    rw [hb, truncCoeff_algebraMap, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, hn⟩))]
  rw [hb0, hb]

private noncomputable def baseAutEquivAux {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) : L ≃ₐ[K] L where
  toFun a := truncCoeff L n 0 (f (algebraMap L (TruncPoly L n) a))
  invFun a := truncCoeff L n 0 (f.symm (algebraMap L (TruncPoly L n) a))
  left_inv a := algebraMap_injective hn <| by
    dsimp only
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn f.symm,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f, f.symm_apply_apply]
  right_inv a := algebraMap_injective hn <| by
    dsimp only
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn f,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f.symm, f.apply_symm_apply]
  map_mul' a₁ a₂ := algebraMap_injective hn <| by
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn f (a₁ * a₂), map_mul, map_mul, map_mul,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f a₁,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f a₂]
  map_add' a₁ a₂ := algebraMap_injective hn <| by
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn f (a₁ + a₂), map_add, map_add, map_add,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f a₁,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f a₂]
  commutes' c := algebraMap_injective hn <| by
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn f,
      ← IsScalarTower.algebraMap_apply K L (TruncPoly L n), f.commutes]

/-- Over a perfect field `K`, for every `n : ℕ` and every `f ∈ Aut_K(L[X]/(X^n))`, there exists
`σ ∈ Aut_K(L)` such that `f(a) = σ(a)` for all `a ∈ L`. -/
theorem exists_algEquiv_of_autTruncPoly (n : ℕ) (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    ∃ σ : L ≃ₐ[K] L, ∀ a : L,
      f (algebraMap L (TruncPoly L n) a) = algebraMap L (TruncPoly L n) (σ a) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : ∀ x : TruncPoly L 0, x = 0 := fun x ↦ by
      rw [eq_sum_truncCoeff 0 x]; simp
    exact ⟨AlgEquiv.refl, fun a ↦
      (hzero (f (algebraMap L _ a))).trans (hzero (algebraMap L _ a)).symm⟩
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    exact ⟨baseAutEquivAux hn f, algEquiv_algebraMap_eq_truncCoeff_zero hn f⟩

/-- For `1 ≤ n`, the base-field automorphism `σ ∈ Aut_K(L)` induced by `f ∈ Aut_K(L[X]/(X^n))`
is unique. -/
theorem existsUnique_algEquiv_of_autTruncPoly {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    ∃! σ : L ≃ₐ[K] L, ∀ a : L,
      f (algebraMap L (TruncPoly L n) a) = algebraMap L (TruncPoly L n) (σ a) := by
  refine ⟨baseAutEquivAux hn f, algEquiv_algebraMap_eq_truncCoeff_zero hn f, fun τ hτ ↦ ?_⟩
  ext a
  exact algebraMap_injective hn ((hτ a).symm.trans (algEquiv_algebraMap_eq_truncCoeff_zero hn f a))

/-- Group homomorphism `f ↦ σ_f` restricting a `K`-algebra automorphism of `TruncPoly L n`
(`1 ≤ n`) to its stabilized base-field automorphism in `L ≃ₐ[K] L`. -/
noncomputable def baseAutOfTruncAut {n : ℕ} (hn : 1 ≤ n) :
    (TruncPoly L n ≃ₐ[K] TruncPoly L n) →* (L ≃ₐ[K] L) where
  toFun := baseAutEquivAux hn
  map_one' := AlgEquiv.ext fun a ↦ algebraMap_injective hn <| by
    change algebraMap L (TruncPoly L n)
      (truncCoeff L n 0 ((1 : TruncPoly L n ≃ₐ[K] TruncPoly L n) (algebraMap L _ a))) =
      algebraMap L _ a
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn 1 a]
    rfl
  map_mul' f g := AlgEquiv.ext fun a ↦ algebraMap_injective hn <| by
    change algebraMap L (TruncPoly L n)
      (truncCoeff L n 0 ((f * g) (algebraMap L _ a))) =
      algebraMap L (TruncPoly L n)
        (truncCoeff L n 0 (f (algebraMap L _ (truncCoeff L n 0 (g (algebraMap L _ a))))))
    rw [← algEquiv_algebraMap_eq_truncCoeff_zero hn (f * g) a, AlgEquiv.mul_apply,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn f,
      ← algEquiv_algebraMap_eq_truncCoeff_zero hn g a]

/-- Evaluation of `f ∈ Aut_K(L[X]/(X^n))` (`1 ≤ n`) on `algebraMap L _ a` via
`baseAutOfTruncAut`. -/
theorem autTruncPoly_algebraMap {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) (a : L) :
    f (algebraMap L (TruncPoly L n) a) =
      algebraMap L (TruncPoly L n) (baseAutOfTruncAut hn f a) :=
  algEquiv_algebraMap_eq_truncCoeff_zero hn f a

/-- Evaluation of `f ∈ Aut_K(L[X]/(X^n))` (`1 ≤ n`) on `AdjoinRoot.of _ a` via
`baseAutOfTruncAut`. -/
theorem autTruncPoly_of {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) (a : L) :
    f (AdjoinRoot.of ((Polynomial.X : L[X]) ^ n) a) =
      AdjoinRoot.of ((Polynomial.X : L[X]) ^ n) (baseAutOfTruncAut hn f a) :=
  autTruncPoly_algebraMap hn f a

@[simp]
theorem baseAutOfTruncAut_apply {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) (a : L) :
    baseAutOfTruncAut hn f a = truncCoeff L n 0 (f (algebraMap L (TruncPoly L n) a)) := by
  rfl

end PerfectBase

end BaseFieldStabilization

section LiftFieldAut

section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Canonical lift `σ^X` of a field automorphism `σ : L ≃ₐ[K] L` to a `K`-algebra automorphism
of `TruncPoly L n` acting as `σ` on `L` and fixing `X`. -/
noncomputable def liftFieldAut (n : ℕ) (σ : L ≃ₐ[K] L) : TruncPoly L n ≃ₐ[K] TruncPoly L n :=
  AdjoinRoot.mapAlgEquiv σ ((Polynomial.X : L[X]) ^ n) ((Polynomial.X : L[X]) ^ n) (by simp)

/-- Unfolding lemma for `liftFieldAut`. -/
theorem liftFieldAut_def (n : ℕ) (σ : L ≃ₐ[K] L) :
    liftFieldAut n σ =
      AdjoinRoot.mapAlgEquiv σ ((Polynomial.X : L[X]) ^ n) ((Polynomial.X : L[X]) ^ n)
        (by simp) := by rfl

@[simp]
theorem liftFieldAut_of (n : ℕ) (σ : L ≃ₐ[K] L) (a : L) :
    liftFieldAut n σ (AdjoinRoot.of ((Polynomial.X : L[X]) ^ n) a) =
      AdjoinRoot.of ((Polynomial.X : L[X]) ^ n) (σ a) := by simp [liftFieldAut]

/-- `liftFieldAut n σ` acts as `σ` on scalars from `L`. -/
theorem liftFieldAut_algebraMap (n : ℕ) (σ : L ≃ₐ[K] L) (a : L) :
    liftFieldAut n σ (algebraMap L (TruncPoly L n) a) =
      algebraMap L (TruncPoly L n) (σ a) := by simp [AdjoinRoot.algebraMap_eq]

@[simp]
theorem liftFieldAut_root (n : ℕ) (σ : L ≃ₐ[K] L) :
    liftFieldAut n σ (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) := by simp [liftFieldAut]

/-- Symmetry of `liftFieldAut`: `(σ^X)⁻¹ = (σ⁻¹)^X`. -/
theorem liftFieldAut_symm (n : ℕ) (σ : L ≃ₐ[K] L) :
    (liftFieldAut n σ).symm = liftFieldAut n σ.symm := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine AdjoinRoot.algHom_ext' (AlgHom.ext fun a ↦ (liftFieldAut n σ).injective ?_)
    ((liftFieldAut n σ).injective ?_)
  · change liftFieldAut n σ ((liftFieldAut n σ).symm (algebraMap L _ a)) =
      liftFieldAut n σ (liftFieldAut n σ.symm (algebraMap L _ a))
    rw [(liftFieldAut n σ).apply_symm_apply, liftFieldAut_algebraMap,
      liftFieldAut_algebraMap, σ.apply_symm_apply]
  · change liftFieldAut n σ ((liftFieldAut n σ).symm (AdjoinRoot.root _)) =
      liftFieldAut n σ (liftFieldAut n σ.symm (AdjoinRoot.root _))
    rw [(liftFieldAut n σ).apply_symm_apply, liftFieldAut_root, liftFieldAut_root]

@[simp]
theorem liftFieldAut_one (n : ℕ) : liftFieldAut n (1 : L ≃ₐ[K] L) = 1 :=
  AlgEquiv.coe_toAlgHom_injective <| AdjoinRoot.algHom_ext' (AlgHom.ext fun _ ↦ by simp) (by simp)

@[simp]
theorem liftFieldAut_mul (n : ℕ) (σ τ : L ≃ₐ[K] L) :
    liftFieldAut n (σ * τ) = liftFieldAut n σ * liftFieldAut n τ :=
  AlgEquiv.coe_toAlgHom_injective <| AdjoinRoot.algHom_ext' (AlgHom.ext fun _ ↦ by simp) (by simp)

/-- Existence and uniqueness of the `K`-algebra automorphism `σ^X` of `TruncPoly L n` extending
`σ : L ≃ₐ[K] L` and fixing `X`. -/
theorem existsUnique_autTruncPoly_algebraMap_and_root (n : ℕ) (σ : L ≃ₐ[K] L) :
    ∃! g : TruncPoly L n ≃ₐ[K] TruncPoly L n,
      (∀ a : L, g (algebraMap L (TruncPoly L n) a) = algebraMap L (TruncPoly L n) (σ a)) ∧
        g (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
          AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) := by
  refine ⟨liftFieldAut n σ, ⟨liftFieldAut_algebraMap n σ, liftFieldAut_root n σ⟩,
    fun g ⟨hga, hgr⟩ ↦ AlgEquiv.coe_toAlgHom_injective <| AdjoinRoot.algHom_ext'
      (AlgHom.ext fun a ↦ ?_) ?_⟩
  · change g (algebraMap L (TruncPoly L n) a) = liftFieldAut n σ (algebraMap L _ a)
    rw [hga a, liftFieldAut_algebraMap]
  · change g (AdjoinRoot.root _) = liftFieldAut n σ (AdjoinRoot.root _)
    rw [hgr, liftFieldAut_root]

end

/-- Group homomorphism `Φ : Aut_K(L) →* Aut_K(L[X]/(X^n))` sending `σ` to `σ^X`. -/
noncomputable def liftFieldAutHom (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    (L ≃ₐ[K] L) →* (TruncPoly L n ≃ₐ[K] TruncPoly L n) where
  toFun := liftFieldAut n
  map_one' := liftFieldAut_one n
  map_mul' := liftFieldAut_mul n

@[simp]
theorem liftFieldAutHom_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (σ : L ≃ₐ[K] L) :
    liftFieldAutHom K L n σ = liftFieldAut n σ := by rfl

/-- For `1 ≤ n`, the homomorphism `Φ : Aut_K(L) →* Aut_K(L[X]/(X^n))` is injective. -/
theorem liftFieldAutHom_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (liftFieldAutHom K L n) := by
  intro σ τ h
  ext a
  apply algebraMap_injective hn
  simpa only [liftFieldAutHom_apply, liftFieldAut_algebraMap] using
    congrArg (fun g : TruncPoly L n ≃ₐ[K] TruncPoly L n ↦ g (algebraMap L _ a)) h

@[simp]
theorem baseAutOfTruncAut_liftFieldAut {K L : Type*} [Field K] [PerfectField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] {n : ℕ} (hn : 1 ≤ n) (σ : L ≃ₐ[K] L) :
    baseAutOfTruncAut hn (liftFieldAut n σ) = σ := by
  ext a
  apply algebraMap_injective hn
  rw [← autTruncPoly_algebraMap hn (liftFieldAut n σ) a, liftFieldAut_algebraMap]

@[simp]
theorem baseAutOfTruncAut_restrictScalars {K L : Type*} [Field K] [PerfectField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    baseAutOfTruncAut hn (f.restrictScalars K) = 1 := by
  ext a
  apply algebraMap_injective hn
  rw [← autTruncPoly_algebraMap hn (f.restrictScalars K) a, AlgEquiv.restrictScalars_apply,
    f.commutes, AlgEquiv.one_apply]

end LiftFieldAut

section RelAutSemidirect

private noncomputable def conjRelAut {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (σ : L ≃ₐ[K] L) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    TruncPoly L n ≃ₐ[L] TruncPoly L n where
  toFun x := liftFieldAut n σ (f ((liftFieldAut n σ).symm x))
  invFun x := liftFieldAut n σ (f.symm ((liftFieldAut n σ).symm x))
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp
  map_add' x y := by simp
  commutes' a := by
    rw [liftFieldAut_symm, liftFieldAut_algebraMap, f.commutes, liftFieldAut_algebraMap,
      σ.apply_symm_apply]

private theorem conjRelAut_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (σ : L ≃ₐ[K] L) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (x : TruncPoly L n) :
    conjRelAut n σ f x = liftFieldAut n σ (f ((liftFieldAut n σ).symm x)) :=
  rfl

/-- Conjugation action `θ : Aut_K(L) →* MulAut(Aut_L(L[X]/(X^n)))` defined by
`θ(σ)(f) = σ^X ∘ f ∘ (σ^X)⁻¹`. -/
noncomputable def relAutConjAction (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    (L ≃ₐ[K] L) →* MulAut (TruncPoly L n ≃ₐ[L] TruncPoly L n) where
  toFun σ :=
    { toFun := conjRelAut n σ
      invFun := conjRelAut n σ.symm
      left_inv := fun f ↦ AlgEquiv.ext fun x ↦ by
        rw [conjRelAut_apply, conjRelAut_apply, ← liftFieldAut_symm n σ,
          (liftFieldAut n σ).symm_apply_apply, AlgEquiv.symm_symm,
          (liftFieldAut n σ).symm_apply_apply]
      right_inv := fun f ↦ AlgEquiv.ext fun x ↦ by
        rw [conjRelAut_apply, conjRelAut_apply, ← liftFieldAut_symm n σ,
          AlgEquiv.symm_symm, (liftFieldAut n σ).apply_symm_apply,
          (liftFieldAut n σ).apply_symm_apply]
      map_mul' := fun f₁ f₂ ↦ AlgEquiv.ext fun x ↦ by
        rw [conjRelAut_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
          conjRelAut_apply, conjRelAut_apply, (liftFieldAut n σ).symm_apply_apply] }
  map_one' := MulEquiv.ext fun f ↦ AlgEquiv.ext fun x ↦ by
    change liftFieldAut n (1 : L ≃ₐ[K] L) (f ((liftFieldAut n (1 : L ≃ₐ[K] L)).symm x)) = f x
    rw [liftFieldAut_one, AlgEquiv.one_apply, ← AlgEquiv.aut_inv, inv_one, AlgEquiv.one_apply]
  map_mul' σ₁ σ₂ := MulEquiv.ext fun f ↦ AlgEquiv.ext fun x ↦ by
    change liftFieldAut n (σ₁ * σ₂) (f ((liftFieldAut n (σ₁ * σ₂)).symm x)) =
      liftFieldAut n σ₁ (liftFieldAut n σ₂ (f ((liftFieldAut n σ₂).symm
        ((liftFieldAut n σ₁).symm x))))
    rw [liftFieldAut_mul, AlgEquiv.mul_apply, ← AlgEquiv.aut_inv, mul_inv_rev,
      AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.aut_inv]

@[simp]
theorem relAutConjAction_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (σ : L ≃ₐ[K] L) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (x : TruncPoly L n) :
    relAutConjAction K L n σ f x = liftFieldAut n σ (f ((liftFieldAut n σ).symm x)) := by rfl

/-- Restricting scalars to `K` identifies `relAutConjAction K L n σ f` with group conjugation
`σ^X * f * (σ^X)⁻¹` in `Aut_K(L[X]/(X^n))`. -/
theorem restrictScalars_relAutConjAction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (σ : L ≃ₐ[K] L) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    (relAutConjAction K L n σ f).restrictScalars K =
      liftFieldAut n σ * f.restrictScalars K * (liftFieldAut n σ)⁻¹ := by ext; rfl

private noncomputable def semidirectToAutTruncPolyHom {K L : Type*} [Field K] [Field L]
    [Algebra K L] (n : ℕ) :
    (TruncPoly L n ≃ₐ[L] TruncPoly L n) ⋊[relAutConjAction K L n] (L ≃ₐ[K] L) →*
      (TruncPoly L n ≃ₐ[K] TruncPoly L n) :=
  SemidirectProduct.lift (AlgEquiv.restrictScalarsHom K) (liftFieldAutHom K L n) fun σ ↦ by
    ext f x; exact AlgEquiv.congr_fun (restrictScalars_relAutConjAction n σ f) x

section SemidirectIso

variable {K L : Type*} [Field K] [PerfectField K] [Field L] [Algebra K L] [FiniteDimensional K L]

private noncomputable def relPartOfTruncAut {n : ℕ} (hn : 1 ≤ n)
    (g : TruncPoly L n ≃ₐ[K] TruncPoly L n) : TruncPoly L n ≃ₐ[L] TruncPoly L n :=
  AlgEquiv.ofRingEquiv
    (f := (g * (liftFieldAut n (baseAutOfTruncAut hn g))⁻¹).toRingEquiv) fun a ↦ by
      change g ((liftFieldAut n (baseAutOfTruncAut hn g)).symm
        (algebraMap L (TruncPoly L n) a)) = algebraMap L (TruncPoly L n) a
      rw [liftFieldAut_symm, liftFieldAut_algebraMap, autTruncPoly_algebraMap hn g,
        (baseAutOfTruncAut hn g).apply_symm_apply]

private theorem restrictScalars_relPartOfTruncAut {n : ℕ} (hn : 1 ≤ n)
    (g : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    (relPartOfTruncAut hn g).restrictScalars K =
      g * (liftFieldAut n (baseAutOfTruncAut hn g))⁻¹ := by ext; rfl

/-- Natural group isomorphism between `Aut_K(L[X]/(X^n))` (`1 ≤ n`, `K` perfect) and the
semidirect product `Aut_L(L[X]/(X^n)) ⋊_θ Aut_K(L)`. -/
noncomputable def autTruncPolyMulEquivSemidirect {n : ℕ} (hn : 1 ≤ n) :
    (TruncPoly L n ≃ₐ[K] TruncPoly L n) ≃*
      (TruncPoly L n ≃ₐ[L] TruncPoly L n) ⋊[relAutConjAction K L n] (L ≃ₐ[K] L) :=
  let toSemi : (TruncPoly L n ≃ₐ[K] TruncPoly L n) →
      (TruncPoly L n ≃ₐ[L] TruncPoly L n) ⋊[relAutConjAction K L n] (L ≃ₐ[K] L) :=
    fun g ↦ ⟨relPartOfTruncAut hn g, baseAutOfTruncAut hn g⟩
  have hleft : Function.LeftInverse toSemi (semidirectToAutTruncPolyHom (K := K) (L := L) n) :=
    fun p ↦ by
      have hbase : baseAutOfTruncAut hn (p.left.restrictScalars K * liftFieldAut n p.right) =
          p.right := by
        rw [map_mul, baseAutOfTruncAut_restrictScalars, baseAutOfTruncAut_liftFieldAut, one_mul]
      have hrel : relPartOfTruncAut hn (p.left.restrictScalars K * liftFieldAut n p.right) =
          p.left := AlgEquiv.restrictScalars_injective K <| by
        rw [restrictScalars_relPartOfTruncAut, hbase, mul_inv_cancel_right]
      exact SemidirectProduct.ext hrel hbase
  have hright : Function.RightInverse toSemi (semidirectToAutTruncPolyHom (K := K) (L := L) n) :=
    fun g ↦ by
      change (relPartOfTruncAut hn g).restrictScalars K *
        liftFieldAut n (baseAutOfTruncAut hn g) = g
      rw [restrictScalars_relPartOfTruncAut, inv_mul_cancel_right]
  (MulEquiv.mk (Equiv.mk (semidirectToAutTruncPolyHom n) toSemi hleft hright)
    (semidirectToAutTruncPolyHom n).map_mul').symm

@[simp]
theorem autTruncPolyMulEquivSemidirect_right {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    (autTruncPolyMulEquivSemidirect hn f).right = baseAutOfTruncAut hn f := by rfl

@[simp]
theorem autTruncPolyMulEquivSemidirect_left_restrictScalars {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    (autTruncPolyMulEquivSemidirect hn f).left.restrictScalars K =
      f * (liftFieldAut n (baseAutOfTruncAut hn f))⁻¹ :=
  restrictScalars_relPartOfTruncAut hn f

@[simp]
theorem autTruncPolyMulEquivSemidirect_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : (TruncPoly L n ≃ₐ[L] TruncPoly L n) ⋊[relAutConjAction K L n] (L ≃ₐ[K] L)) :
    (autTruncPolyMulEquivSemidirect hn).symm p =
      p.left.restrictScalars K * liftFieldAut n p.right := by rfl

/-- Explicit inverse formula of `autTruncPolyMulEquivSemidirect` on a constructor pair
`⟨f, σ⟩`. -/
theorem autTruncPolyMulEquivSemidirect_symm_mk {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (σ : L ≃ₐ[K] L) :
    (autTruncPolyMulEquivSemidirect hn).symm ⟨f, σ⟩ =
      f.restrictScalars K * liftFieldAut n σ := by rfl

end SemidirectIso

end RelAutSemidirect

section ActionOnGenerator

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Action of `θ(σ)(f)` on the generator `X` of `TruncPoly L n`: if
`f(X) = ∑_{k=1}^{n-1} λ_k X^k`, then `θ(σ)(f)(X) = ∑_{k=1}^{n-1} σ(λ_k) X^k`. -/
theorem relAutConjAction_apply_root {n : ℕ} (σ : L ≃ₐ[K] L)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (lam : Fin (n - 1) → L)
    (hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1)) :
    relAutConjAction K L n σ f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (σ (lam k)) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
  rw [relAutConjAction_apply, liftFieldAut_symm, liftFieldAut_root, hfr, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, liftFieldAut_algebraMap, map_pow, liftFieldAut_root]

/-- Coordinate form of `relAutConjAction` under `autEquivProd` (`2 ≤ n`): `σ` acts via
`Units.map σ` on `Lˣ` and composition `σ ∘ ·` on `Fin (n - 2) → L`. -/
theorem autEquivProd_relAutConjAction {n : ℕ} (hn : 2 ≤ n) (σ : L ≃ₐ[K] L)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    autEquivProd hn (relAutConjAction K L n σ f) =
      (Units.map (σ : L →* L) (autEquivProd hn f).1, σ ∘ (autEquivProd hn f).2) := by
  let p := autEquivProd hn f
  have hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (vecOfPair p.1 p.2 k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
    conv_lhs => rw [← (autEquivProd hn).symm_apply_apply f]
    exact autEquivProd_symm_apply_root hn p
  have hθr := relAutConjAction_apply_root σ f (vecOfPair p.1 p.2) hfr
  ext
  · change ((autEquivProd hn (relAutConjAction K L n σ f)).1 : L) = σ (p.1 : L)
    rw [autEquivProd_apply_fst_val, hθr]
    simpa only [vecOfPair_zero hn] using
      truncCoeff_sum_pos n (fun k ↦ σ (vecOfPair p.1 p.2 k)) ⟨0, by omega⟩
  · next j =>
    change (autEquivProd hn (relAutConjAction K L n σ f)).2 j = σ (p.2 j)
    rw [autEquivProd_apply_snd, hθr]
    simpa only [Nat.add_assoc, vecOfPair_succ hn] using
      truncCoeff_sum_pos n (fun k ↦ σ (vecOfPair p.1 p.2 k)) ⟨(j : ℕ) + 1, by omega⟩

end ActionOnGenerator

section MatrixSemidirect

private theorem map_gl_mem_gnSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (σ : L ≃ₐ[K] L) {M : GL (Fin (n - 1)) L} (hM : M ∈ GnSubgroup L n) :
    Matrix.GeneralLinearGroup.map (σ : L →+* L) M ∈ GnSubgroup L n := by
  rcases mem_gnSubgroup_iff_exists M |>.mp hM with ⟨lam, hM_eq⟩
  rw [mem_gnSubgroup_iff_exists]
  refine ⟨σ ∘ lam, ?_⟩
  have hcoe : (Matrix.GeneralLinearGroup.map (σ : L →+* L) M :
      Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
      (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L).map (σ : L →+* L) := by
    ext i j; rfl
  rw [hcoe, hM_eq, matrixA_map]
  rfl

/-- Entrywise Galois action `β : Aut_K(L) →* MulAut(G_n(L))` applying `σ ∈ Aut_K(L)` to the
coefficients of each matrix `M ∈ G_n(L)`. -/
noncomputable def gnConjAction (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    (L ≃ₐ[K] L) →* MulAut (GnSubgroup L n) where
  toFun σ :=
    { toFun := fun M ↦
        ⟨Matrix.GeneralLinearGroup.map (σ : L →+* L) M.1, map_gl_mem_gnSubgroup n σ M.2⟩
      invFun := fun M ↦
        ⟨Matrix.GeneralLinearGroup.map (σ.symm : L →+* L) M.1,
          map_gl_mem_gnSubgroup n σ.symm M.2⟩
      left_inv := fun _ ↦ Subtype.ext <| Matrix.GeneralLinearGroup.ext fun _ _ ↦
        σ.symm_apply_apply _
      right_inv := fun _ ↦ Subtype.ext <| Matrix.GeneralLinearGroup.ext fun _ _ ↦
        σ.apply_symm_apply _
      map_mul' := fun M₁ M₂ ↦ Subtype.ext <| map_mul
        (Matrix.GeneralLinearGroup.map (σ : L →+* L)) M₁.1 M₂.1 }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext <| Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext <| Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl

section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The underlying matrix of `gnConjAction K L n σ M` is obtained from `M` by applying `σ`
entrywise. -/
@[simp]
theorem coe_gnConjAction (n : ℕ) (σ : L ≃ₐ[K] L) (M : GnSubgroup L n) :
    (((gnConjAction K L n σ M : GnSubgroup L n) : GL (Fin (n - 1)) L) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
      ((M : GL (Fin (n - 1)) L) : Matrix (Fin (n - 1)) (Fin (n - 1)) L).map σ := by
  ext i j
  rfl

/-- Parameterized matrix formula for `gnConjAction`: if `M` has underlying matrix `A(λ)`, then
`gnConjAction K L n σ M` has underlying matrix `A(σ ∘ λ)`. -/
theorem coe_gnConjAction_of_matrixA (n : ℕ) (σ : L ≃ₐ[K] L) (M : GnSubgroup L n)
    (lam : Fin (n - 1) → L)
    (hM : ((M : GL (Fin (n - 1)) L) : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam) :
    (((gnConjAction K L n σ M : GnSubgroup L n) : GL (Fin (n - 1)) L) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n (σ ∘ lam) := by
  rw [coe_gnConjAction, hM]
  exact matrixA_map (σ : L →+* L) n lam

/-- The isomorphism `gnMulEquivAut : G_n(L) ≃* Aut_L(L[X]/(X^n))` (`1 ≤ n`) intertwines the
entrywise matrix action `gnConjAction` (`β`) with the conjugation action `relAutConjAction`
(`θ`). -/
theorem gnMulEquivAut_gnConjAction {n : ℕ} (hn : 1 ≤ n) (σ : L ≃ₐ[K] L) (M : GnSubgroup L n) :
    gnMulEquivAut L n hn (gnConjAction K L n σ M) =
      relAutConjAction K L n σ (gnMulEquivAut L n hn M) := by
  by_cases hn1 : n = 1
  · subst hn1; exact Subsingleton.elim _ _
  · have hn2 : 2 ≤ n := by omega
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    dsimp only [AlgEquiv.coe_toAlgHom]
    rw [gnMulEquivAut_apply_root hn2 (gnConjAction K L n σ M),
      relAutConjAction_apply_root σ (gnMulEquivAut L n hn M)
        (fun k ↦ (M.1 : Matrix (Fin (n - 1)) (Fin (n - 1)) L) k ⟨0, by omega⟩)
        (gnMulEquivAut_apply_root hn2 M)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_gnConjAction, Matrix.map_apply]

end

section GnSemidirectIso

variable {K L : Type*} [Field K] [PerfectField K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Group isomorphism between `Aut_K(L[X]/(X^n))` (`1 ≤ n`, `K` perfect) and the matrix
semidirect product `G_n(L) ⋊_β Aut_K(L)`. -/
noncomputable def autTruncPolyMulEquivGnSemidirect {n : ℕ} (hn : 1 ≤ n) :
    (TruncPoly L n ≃ₐ[K] TruncPoly L n) ≃*
      GnSubgroup L n ⋊[gnConjAction K L n] (L ≃ₐ[K] L) :=
  (autTruncPolyMulEquivSemidirect hn).trans
    (SemidirectProduct.congr (φ₁ := gnConjAction K L n) (φ₂ := relAutConjAction K L n)
      (gnMulEquivAut L n hn) (MulEquiv.refl (L ≃ₐ[K] L))
      (fun σ ↦ MulEquiv.ext fun M ↦ gnMulEquivAut_gnConjAction hn σ M)).symm

@[simp]
theorem autTruncPolyMulEquivGnSemidirect_left {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    (autTruncPolyMulEquivGnSemidirect hn f).left =
      (gnMulEquivAut L n hn).symm (autTruncPolyMulEquivSemidirect hn f).left := by rfl

@[simp]
theorem autTruncPolyMulEquivGnSemidirect_right {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[K] TruncPoly L n) :
    (autTruncPolyMulEquivGnSemidirect hn f).right = baseAutOfTruncAut hn f := by rfl

@[simp]
theorem autTruncPolyMulEquivGnSemidirect_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : GnSubgroup L n ⋊[gnConjAction K L n] (L ≃ₐ[K] L)) :
    (autTruncPolyMulEquivGnSemidirect hn).symm p =
      (gnMulEquivAut L n hn p.left).restrictScalars K * liftFieldAut n p.right := by rfl

end GnSemidirectIso

private def wreathBaseMulEquiv {D D' ι : Type*} [Group D] [Group D'] (e : D ≃* D') :
    TauCeti.WreathProduct D ι ≃* TauCeti.WreathProduct D' ι :=
  SemidirectProduct.congr (MulEquiv.piCongrRight fun _ : ι ↦ e)
    (MulEquiv.refl (Equiv.Perm ι)) fun _ ↦ by ext; rfl

/-- Combined group isomorphism decomposing `Aut_K(OneGenModel L n)` over a perfect field `K`
into the product of wreath products of matrix semidirect products
`∀ i j, (G_{j+1}(L_i) ⋊_β Aut_K(L_i)) ≀ S_{n_{i,j}}`. -/
noncomputable def oneGenModelAutMulEquivWreathGnSemidirect {K : Type*} [Field K]
    [PerfectField K] {k : ℕ} (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ) :
    (OneGenModel L n ≃ₐ[K] OneGenModel L n) ≃*
      ∀ (i : Fin k) (j : Fin (m i)),
        TauCeti.WreathProduct
          (GnSubgroup (L i) ((j : ℕ) + 1) ⋊[gnConjAction K (L i) ((j : ℕ) + 1)]
            (L i ≃ₐ[K] L i))
          (Fin (n i j)) :=
  (oneGenModelAutMulEquivWreath L hLpair n).trans
    (MulEquiv.piCongrRight fun i ↦ MulEquiv.piCongrRight fun j ↦
      wreathBaseMulEquiv (autTruncPolyMulEquivGnSemidirect (K := K) (L := L i)
        (Nat.succ_le_succ (Nat.zero_le (j : ℕ)))))

@[simp]
theorem oneGenModelAutMulEquivWreathGnSemidirect_symm_apply_apply {K : Type*} [Field K]
    [PerfectField K] {k : ℕ} (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ)
    (w : ∀ (i : Fin k) (j : Fin (m i)),
      TauCeti.WreathProduct
        (GnSubgroup (L i) ((j : ℕ) + 1) ⋊[gnConjAction K (L i) ((j : ℕ) + 1)]
          (L i ≃ₐ[K] L i))
        (Fin (n i j)))
    (x : OneGenModel L n) (i : Fin k) (j : Fin (m i)) (r : Fin (n i j)) :
    (oneGenModelAutMulEquivWreathGnSemidirect L hLpair n).symm w x i j r =
      ((gnMulEquivAut (L i) ((j : ℕ) + 1) (Nat.succ_le_succ (Nat.zero_le (j : ℕ)))
          ((w i j).left r).left).restrictScalars K *
        liftFieldAut ((j : ℕ) + 1) ((w i j).left r).right)
        (x i j ((w i j).right⁻¹ r)) := by
  dsimp only [oneGenModelAutMulEquivWreathGnSemidirect, MulEquiv.symm_trans_apply]
  rw [oneGenModelAutMulEquivWreath_symm_apply_apply]; rfl

end MatrixSemidirect

section SanityCheck

local instance instFiniteDimensionalSanityRatAdjI : FiniteDimensional ℚ sanityRatAdjI :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 2 + 1 : ℚ[X])).ne_zero).finite

private theorem sanityRatAdjI_root_sq :
    (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) ^ 2 = -1 := by
  have h0 : aeval (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) (X ^ 2 + 1 : ℚ[X]) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [map_add, map_pow, aeval_X, map_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The adjoined root `i` in `sanityRatAdjI = ℚ[X]/(X^2 + 1)` is nonzero. -/
theorem sanityRatAdjI_root_ne_zero :
    (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) ≠ 0 := by
  intro h0
  have hsq := sanityRatAdjI_root_sq
  rw [h0, zero_pow (by decide)] at hsq
  exact zero_ne_one (neg_eq_zero.mp hsq.symm).symm

private theorem sanityRatAdjI_neg_root_ne_root :
    -(AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) ≠ AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) := by
  intro h
  have h2 : (2 : sanityRatAdjI) * AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) = 0 := by
    calc (2 : sanityRatAdjI) * AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])
        = AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) + AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) := two_mul _
      _ = -(AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) + AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) := by
        conv_lhs => enter [1]; rw [← h]
      _ = 0 := neg_add_cancel _
  have h2_ne : (2 : sanityRatAdjI) ≠ 0 := by
    intro h20
    have hq : algebraMap ℚ sanityRatAdjI 2 = algebraMap ℚ sanityRatAdjI 0 := by simpa using h20
    exact absurd ((algebraMap ℚ sanityRatAdjI).injective hq) (by norm_num)
  exact sanityRatAdjI_root_ne_zero ((mul_eq_zero.mp h2).resolve_left h2_ne)

/-- Galois conjugation `i ↦ -i` on `sanityRatAdjI = ℚ[X]/(X^2 + 1)`. -/
noncomputable def sanityGaussianConj : sanityRatAdjI ≃ₐ[ℚ] sanityRatAdjI :=
  let φ : sanityRatAdjI →ₐ[ℚ] sanityRatAdjI :=
    AdjoinRoot.liftAlgHom (X ^ 2 + 1 : ℚ[X]) (Algebra.ofId ℚ sanityRatAdjI)
      (-AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) (by
        rw [Algebra.toRingHom_ofId, ← aeval_def]
        simp only [map_add, map_pow, aeval_X, map_one, neg_sq,
          sanityRatAdjI_root_sq, neg_add_cancel])
  have hinv : φ.comp φ = AlgHom.id ℚ sanityRatAdjI :=
    AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_neg, neg_neg,
        AlgHom.id_apply, φ])
  AlgEquiv.ofAlgHom φ φ hinv hinv

@[simp]
theorem sanityGaussianConj_root :
    sanityGaussianConj (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) =
      -AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) := by
  simp [sanityGaussianConj]

/-- Non-vacuity benchmark on `ℚ(i)[X]/(X^3)` over `ℚ`: Galois conjugation `conj` (`i ↦ -i`) is
nontrivial, acts nontrivially via `gnConjAction` (`β`) on the lower-triangular matrix
`M = A(i, 1) ∈ G_3(ℚ(i))`, and induces non-commuting `ℚ`-algebra automorphisms of
`TruncPoly sanityRatAdjI 3` under `autTruncPolyMulEquivGnSemidirect`. -/
theorem sanityCheck_gaussianRat_cube :
    let hn1 : 1 ≤ 3 := by decide
    let hn2 : 2 ≤ 3 := by decide
    let i_val : sanityRatAdjI := AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])
    let u : sanityRatAdjIˣ := Units.mk0 i_val sanityRatAdjI_root_ne_zero
    let M : GnSubgroup sanityRatAdjI 3 :=
      ⟨glMatrixAOfProd sanityRatAdjI hn2 u (fun _ ↦ 1),
        (mem_gnSubgroup_iff_prod hn2 _).mpr ⟨(u, fun _ ↦ 1), rfl⟩⟩
    let e := autTruncPolyMulEquivGnSemidirect (K := ℚ) (L := sanityRatAdjI) hn1
    let g₁ := e.symm (SemidirectProduct.inl M)
    let g₂ := e.symm (SemidirectProduct.inr sanityGaussianConj)
    sanityGaussianConj ≠ 1 ∧
      gnConjAction ℚ sanityRatAdjI 3 sanityGaussianConj M ≠ M ∧
      g₂ * g₁ ≠ g₁ * g₂ := by
  intro hn1 hn2 i_val u M e g₁ g₂
  have hconj_ne : sanityGaussianConj ≠ 1 := fun h ↦
    sanityRatAdjI_neg_root_ne_root <| by
      simpa only [i_val, sanityGaussianConj_root, AlgEquiv.one_apply] using
        congrArg (fun σ : sanityRatAdjI ≃ₐ[ℚ] sanityRatAdjI ↦ σ i_val) h
  have hM00 : ((M : GL (Fin 2) sanityRatAdjI) : Matrix (Fin 2) (Fin 2) sanityRatAdjI) 0 0 =
      i_val := by
    change (glMatrixAOfProd sanityRatAdjI hn2 u (fun _ ↦ 1) :
      Matrix (Fin 2) (Fin 2) sanityRatAdjI) 0 0 = i_val
    rw [coe_glMatrixAOfProd, matrixA_apply]
    exact (alpha_col_zero hn2 0 (vecOfPair u (fun _ ↦ 1))).trans
      (vecOfPair_zero hn2 u (fun _ ↦ 1))
  have hβ_ne : gnConjAction ℚ sanityRatAdjI 3 sanityGaussianConj M ≠ M := by
    intro h
    have hmat := congrArg (fun N : GnSubgroup sanityRatAdjI 3 ↦
      ((N : GL (Fin 2) sanityRatAdjI) : Matrix (Fin 2) (Fin 2) sanityRatAdjI) 0 0) h
    rw [coe_gnConjAction, Matrix.map_apply, hM00] at hmat
    change sanityGaussianConj i_val = i_val at hmat
    rw [sanityGaussianConj_root] at hmat
    exact sanityRatAdjI_neg_root_ne_root hmat
  have hg_ne : g₂ * g₁ ≠ g₁ * g₂ := by
    intro h
    have hsemi : SemidirectProduct.inr sanityGaussianConj * SemidirectProduct.inl M =
        (SemidirectProduct.inl M :
          GnSubgroup sanityRatAdjI 3 ⋊[gnConjAction ℚ sanityRatAdjI 3]
            (sanityRatAdjI ≃ₐ[ℚ] sanityRatAdjI)) *
        SemidirectProduct.inr sanityGaussianConj :=
      e.symm.injective (by simpa only [map_mul] using h)
    exact hβ_ne (by simpa using congrArg SemidirectProduct.left hsemi)
  exact ⟨hconj_ne, hβ_ne, hg_ne⟩

end SanityCheck

end Papers.arxiv_2512_20187

end
