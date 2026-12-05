/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Ke Ye, "Euclidean
   Distance Degree in Manifold Optimization", arXiv:2502.10336,
   https://arxiv.org/abs/2502.10336v1, DOI: https://doi.org/10.1137/25m1735032. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Papers.arxiv_2502_10336.FlagManifold

/-!
# Algebraic Normal Space of the Flag Manifold (Section 3)

This module formalizes the algebraic normal space and stationarity condition on the isospectral
flag manifold `Flag_{b_1,…,b_{p+1}}(k_1,…,k_p, n)` from Section 3 of Lai, Lim, and Ye,
*Euclidean distance degree in manifold optimization* (`arXiv:2502.10336`):
* `matPderiv`, `prodLinearDiff`: entrywise matrix partial derivatives and directional derivatives
  of ordered matrix products;
* `flagNormalSpace_iff`: exact block-diagonal characterization of `normalSpace (flagVariety k b) X`
  at `X = V * D * Vᵀ` (`V ∈ O_n(K)`), matching equation `(3)` of `arXiv:2502.10336`;
* `flag_isStationaryPoint_iff`: `X = V * D * Vᵀ` is stationary for `δ_A` iff `Vᵀ * A * V` is
  block-diagonal.

## Main declarations

* `matPderiv`, `prodLinearDiff`.
* `flagNormalSpace_iff`, `flag_isStationaryPoint_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:Fl}`, proof of Proposition `\label{prop:real stationary points}`
  (`flagNormalSpace_iff`, `flag_isStationaryPoint_iff`).

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_10336

/-! ### 1. Matrix partial derivatives and normal space of `flagVariety` -/

section FlagNormalSpace

/-- Entrywise partial derivative `∂M/∂x_{ac}` of a matrix of multivariate polynomials. -/
noncomputable def matPderiv {n : ℕ} (a c : Fin n)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
  M.map (MvPolynomial.pderiv (a, c))

private theorem matPderiv_add {n : ℕ} (a c : Fin n)
    (M₁ M₂ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) :
    matPderiv a c (M₁ + M₂) = matPderiv a c M₁ + matPderiv a c M₂ := by
  ext i j
  simp [matPderiv, map_add]

private theorem matPderiv_mul {n : ℕ} (a c : Fin n)
    (M₁ M₂ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) :
    matPderiv a c (M₁ * M₂) = matPderiv a c M₁ * M₂ + M₁ * matPderiv a c M₂ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [matPderiv, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    map_sum, Derivation.leibniz, Finset.sum_add_distrib, smul_eq_mul]
  rw [add_comm]
  refine congrArg₂ (fun x y : MvPolynomial (Fin n × Fin n) ℝ ↦ x + y) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem matPderiv_var_sub_scalar {n : ℕ} (a c : Fin n) (r : ℝ) :
    matPderiv a c
      ((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
        (MvPolynomial.C r : MvPolynomial (Fin n × Fin n) ℝ) •
          (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) =
      Matrix.single a c 1 := by
  ext i j
  have hc : (MvPolynomial.pderiv (a, c))
      ((MvPolynomial.C r : MvPolynomial (Fin n × Fin n) ℝ) * (if i = j then 1 else 0)) = 0 := by
    split_ifs
    · simp
    · simp
  simp only [matPderiv, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, map_sub, MvPolynomial.pderiv_X, Pi.single_apply,
    Matrix.single_apply, hc, sub_zero]
  by_cases h1 : (i, j) = (a, c)
  · have h2 : a = i ∧ c = j := ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩
    simp [h1, h2]
  · have h2 : ¬(a = i ∧ c = j) := fun h ↦ h1 (Prod.ext h.1.symm h.2.symm)
    simp [h1, h2]

/-- Directional derivative of `∏_{l=0}^{K-1} (X - g(l) I)` along `H`. -/
noncomputable def prodLinearDiff {n K : ℕ} {R : Type*} [CommRing R]
    (X H : Matrix (Fin n) (Fin n) R) (g : Fin K → R) : Matrix (Fin n) (Fin n) R :=
  ∑ l : Fin K,
    finOrderedProd (fun r : Fin l.1 ↦ X - g ⟨r.1, by omega⟩ • (1 : Matrix (Fin n) (Fin n) R)) *
    H *
    finOrderedProd (fun r : Fin (K - 1 - l.1) ↦
      X - g ⟨l.1 + 1 + r.1, by omega⟩ • (1 : Matrix (Fin n) (Fin n) R))

private theorem finOrderedProd_heq {m₁ m₂ : ℕ} {α : Type*} [Monoid α]
    (hm : m₁ = m₂) (f₁ : Fin m₁ → α) (f₂ : Fin m₂ → α)
    (hf : ∀ i : Fin m₁, f₁ i = f₂ ⟨i.1, hm ▸ i.2⟩) :
    finOrderedProd f₁ = finOrderedProd f₂ := by
  subst hm
  congr 1
  ext i
  exact hf i

private theorem matPderiv_finOrderedProd_var {n K : ℕ} (a c : Fin n) (g : Fin K → ℝ) :
    matPderiv a c (finOrderedProd fun l : Fin K ↦
      (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
        (MvPolynomial.C (g l) : MvPolynomial (Fin n × Fin n) ℝ) •
          (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) =
      prodLinearDiff
        (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)))
        (Matrix.single a c 1)
        (fun l ↦ MvPolynomial.C (g l)) := by
  induction K with
  | zero =>
    ext i j
    simp [matPderiv, finOrderedProd, prodLinearDiff, Matrix.one_apply, apply_ite]
  | succ K ih =>
    rw [finOrderedProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def]
    change matPderiv a c (
      ((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) -
        MvPolynomial.C (g 0) • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) *
      finOrderedProd fun l : Fin K ↦
        (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) -
          MvPolynomial.C (g l.succ) •
            (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) = _
    rw [matPderiv_mul, matPderiv_var_sub_scalar, ih (fun l : Fin K ↦ g l.succ)]
    unfold prodLinearDiff
    rw [Fin.sum_univ_succ, Matrix.mul_sum]
    congr 1
    · have h0 : finOrderedProd (fun r : Fin (0 : Fin (K + 1)).1 ↦
          (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
              Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
            (MvPolynomial.C (g ⟨r.1, by omega⟩) : MvPolynomial (Fin n × Fin n) ℝ) •
              (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))) = 1 := by
        simp [finOrderedProd]
      rw [h0, Matrix.one_mul]
      congr 1
      refine finOrderedProd_heq (show K = K + 1 - 1 - (0 : Fin (K + 1)).1 by simp) _ _ fun r ↦ ?_
      have hidx : r.succ = ⟨(0 : Fin (K + 1)).1 + 1 + r.1, by simp only [Fin.val_zero]; omega⟩ := by
        ext; simp [Nat.add_comm]
      rw [hidx]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Fin.val_succ]
      conv_rhs =>
        rw [finOrderedProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
          Function.comp_def]
      simp only [Matrix.mul_assoc]
      congr 3
      refine finOrderedProd_heq (show K - 1 - l.1 = K + 1 - 1 - (l.1 + 1) by omega) _ _ fun r ↦ ?_
      have hidx : (⟨l.1 + 1 + r.1, by omega⟩ : Fin K).succ =
          ⟨l.1 + 1 + 1 + r.1, by omega⟩ := by
        ext; simp only [Fin.val_succ]; omega
      rw [hidx]

private theorem polyGradient_flagAnnihilatingMatrix {p n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (b : Fin (p + 1) → ℝ) (X : Matrix (Fin n) (Fin n) K) (i j a c : Fin n) :
    polyGradient (flagAnnihilatingMatrix b i j) X a c =
      prodLinearDiff X (Matrix.single a c (1 : K)) (fun l ↦ algebraMap ℝ K (b l)) i j := by
  let φ : MvPolynomial (Fin n × Fin n) ℝ →+* K :=
    (MvPolynomial.eval (fun q : Fin n × Fin n ↦ X q.1 q.2)).comp
      (MvPolynomial.map (algebraMap ℝ K))
  change φ (MvPolynomial.pderiv (a, c) (flagAnnihilatingMatrix b i j)) = _
  have hp : MvPolynomial.pderiv (a, c) (flagAnnihilatingMatrix b i j) =
      (matPderiv a c (flagAnnihilatingMatrix b)) i j := rfl
  rw [hp, flagAnnihilatingMatrix_def, matPderiv_finOrderedProd_var]
  have hmap : ∀ M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ),
      φ (M i j) = (M.map φ) i j := fun _ ↦ rfl
  unfold prodLinearDiff
  simp only [Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hmap]
  have hfin_map : ∀ {m : ℕ} (f : Fin m → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)),
      (finOrderedProd f).map φ = finOrderedProd (fun r ↦ (f r).map φ) := by
    intro m
    induction m with
    | zero =>
      intro f
      ext u v
      simp [finOrderedProd_def, Matrix.one_apply, apply_ite]
    | succ m ihm =>
      intro f
      have hih := ihm (fun r : Fin m ↦ f r.succ)
      rw [finOrderedProd_def, finOrderedProd_def] at hih
      rw [finOrderedProd_def, finOrderedProd_def, List.finRange_succ, List.map_cons,
        List.prod_cons, List.map_map, Function.comp_def, List.map_cons, List.prod_cons,
        List.map_map, Function.comp_def, Matrix.map_mul, hih]
  rw [Matrix.map_mul, Matrix.map_mul, hfin_map, hfin_map]
  have hX : ∀ idx : Fin (p + 1),
      ((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) -
        (MvPolynomial.C (b idx) : MvPolynomial (Fin n × Fin n) ℝ) •
          (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ))).map φ =
      X - algebraMap ℝ K (b idx) • (1 : Matrix (Fin n) (Fin n) K) := by
    intro idx
    ext u v
    simp only [φ, RingHom.comp_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, MvPolynomial.eval_map,
      MvPolynomial.eval₂_X]
    split_ifs <;> simp
  have hS : (Matrix.single a c (1 : MvPolynomial (Fin n × Fin n) ℝ)).map φ =
      Matrix.single a c (1 : K) := by
    ext u v
    simp only [Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  simp_rw [hX]
  rw [hS]

private theorem polyGradient_flagTracePoly {p n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (k : Fin (p + 2) → ℕ) (b : Fin (p + 1) → ℝ) (r : ℕ) (X : Matrix (Fin n) (Fin n) K) :
    polyGradient (flagTracePoly k b r) X = (r : K) • (X ^ (r - 1))ᵀ := by
  let φ : MvPolynomial (Fin n × Fin n) ℝ →+* K :=
    (MvPolynomial.eval (fun q : Fin n × Fin n ↦ X q.1 q.2)).comp
      (MvPolynomial.map (algebraMap ℝ K))
  ext a c
  change φ (MvPolynomial.pderiv (a, c) (flagTracePoly k b r)) = _
  rw [flagTracePoly_def, map_sub, MvPolynomial.pderiv_C, sub_zero]
  have hpow_deriv : ∀ s : ℕ,
      matPderiv a c ((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^ s) =
        ∑ t : Fin s,
          (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) ^ t.1 *
          Matrix.single a c 1 *
          (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) ^ (s - 1 - t.1) := by
    intro s
    induction s with
    | zero =>
      ext u v
      simp [matPderiv, Matrix.one_apply, apply_ite]
    | succ s ihs =>
      rw [pow_succ, matPderiv_mul, ihs, Fin.sum_univ_castSucc, Matrix.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        have ht : t.1 < s := t.2
        have hexp : s + 1 - 1 - t.castSucc.1 = (s - 1 - t.1) + 1 := by
          simp only [Fin.val_castSucc]
          omega
        rw [hexp, pow_succ]
        simp only [Fin.val_castSucc, Matrix.mul_assoc]
      · have h1 : matPderiv a c (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) =
            Matrix.single a c 1 := by
          ext u v
          simp only [matPderiv, Matrix.map_apply, Matrix.of_apply, MvPolynomial.pderiv_X,
            Pi.single_apply, Matrix.single_apply, Prod.mk.injEq]
          by_cases h1 : u = a ∧ v = c
          · rcases h1 with ⟨rfl, rfl⟩
            simp
          · have h2 : ¬(a = u ∧ c = v) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
            simp only [h1, h2, ↓reduceIte]
        rw [h1]
        simp
  have htr_deriv : MvPolynomial.pderiv (a, c)
      (((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) ^ r).trace) =
      (matPderiv a c ((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v))) ^ r)).trace := by
    simp [Matrix.trace, matPderiv, map_sum]
  rw [htr_deriv, hpow_deriv r]
  have hmap_tr : ∀ M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ),
      φ M.trace = (M.map φ).trace := by
    intro M
    simp [Matrix.trace, map_sum]
  rw [hmap_tr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Matrix.sum_apply, map_sum]
  rw [Finset.sum_comm]
  have hX : (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)).map φ = X := by
    ext u v
    simp [φ]
  have hS : (Matrix.single a c (1 : MvPolynomial (Fin n × Fin n) ℝ)).map φ =
      Matrix.single a c (1 : K) := by
    ext u v
    simp only [Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  have hpow_map : ∀ (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) (m : ℕ),
      (M ^ m).map φ = (M.map φ) ^ m := by
    intro M m
    induction m with
    | zero => ext u v; simp [Matrix.one_apply, apply_ite]
    | succ m ihm => rw [pow_succ, pow_succ, Matrix.map_mul, ihm]
  have hterm : ∀ t : Fin r,
      ∑ i : Fin n, φ (((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^ t.1 *
          Matrix.single a c (1 : MvPolynomial (Fin n × Fin n) ℝ) *
          (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^ (r - 1 - t.1)) i i) =
        (X ^ (r - 1)) c a := by
    intro t
    have htr_eq : ∑ i : Fin n, φ (((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^ t.1 *
          Matrix.single a c (1 : MvPolynomial (Fin n × Fin n) ℝ) *
          (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^ (r - 1 - t.1)) i i) =
        (((Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^ t.1 *
          Matrix.single a c (1 : MvPolynomial (Fin n × Fin n) ℝ) *
          (Matrix.of (fun u v : Fin n ↦ MvPolynomial.X (u, v)) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ)) ^
            (r - 1 - t.1)).map φ).trace :=
      rfl
    rw [htr_eq, Matrix.map_mul, Matrix.map_mul, hpow_map, hpow_map, hX, hS,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add]
    have hsum_exp : r - 1 - t.1 + t.1 = r - 1 := by
      have ht : t.1 < r := t.2
      omega
    rw [hsum_exp]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [hxa.symm]
      · intro hmem
        exact absurd (Finset.mem_univ a) hmem
    · intro i _ hic
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hic.symm]
    · intro hmem
      exact absurd (Finset.mem_univ c) hmem
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  simp [Finset.sum_const, nsmul_eq_mul, -Matrix.transpose_pow]

private theorem polyGradient_skew_var {n : ℕ} {K : Type*} [CommRing K] [Algebra ℝ K]
    (i j : Fin n) (X : Matrix (Fin n) (Fin n) K) :
    polyGradient (MvPolynomial.X (i, j) - MvPolynomial.X (j, i)) X =
      Matrix.single i j 1 - Matrix.single j i 1 := by
  ext a c
  simp only [polyGradient_apply, map_sub, MvPolynomial.pderiv_X,
    Pi.single_apply, apply_ite, map_one, map_zero, Matrix.sub_apply, Matrix.single_apply,
    Prod.mk.injEq]
  by_cases h1 : a = i ∧ c = j
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hij : a = c
    · subst hij; simp
    · have hne1 : ¬(c = a ∧ a = c) := fun h ↦ hij h.2
      simp only [hne1, ↓reduceIte, and_self]
  · by_cases h2 : a = j ∧ c = i
    · rcases h2 with ⟨rfl, rfl⟩
      have hne1 : ¬(c = a ∧ a = c) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp only [hne1, ↓reduceIte, and_self, zero_sub]
    · have h1' : ¬(i = a ∧ j = c) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬(j = a ∧ i = c) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
      simp only [h1', h2', ↓reduceIte, sub_self]

private theorem prodLinearDiff_conj_orthogonal {n K : ℕ} {R : Type*} [CommRing R]
    {V : Matrix (Fin n) (Fin n) R} (hV : V ∈ Matrix.orthogonalGroup (Fin n) R)
    (D H : Matrix (Fin n) (Fin n) R) (g : Fin K → R) :
    prodLinearDiff (V * D * Vᵀ) H g =
      V * prodLinearDiff D (Vᵀ * H * V) g * Vᵀ := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) R).mp hV
  have hfin_conj : ∀ {m : ℕ} (f : Fin m → R),
      finOrderedProd (fun r : Fin m ↦ V * D * Vᵀ - f r • (1 : Matrix (Fin n) (Fin n) R)) =
        V * finOrderedProd (fun r : Fin m ↦ D - f r • (1 : Matrix (Fin n) (Fin n) R)) * Vᵀ := by
    intro m f
    induction m with
    | zero => simp [finOrderedProd_def, hVVt]
    | succ m ihm =>
      have hih := ihm (fun r : Fin m ↦ f r.succ)
      rw [finOrderedProd_def, finOrderedProd_def] at hih
      rw [finOrderedProd_def, finOrderedProd_def, List.finRange_succ, List.map_cons,
        List.prod_cons, List.map_map, Function.comp_def, List.map_cons, List.prod_cons,
        List.map_map, Function.comp_def, hih]
      have h0 : V * D * Vᵀ - f 0 • (1 : Matrix (Fin n) (Fin n) R) =
          V * (D - f 0 • (1 : Matrix (Fin n) (Fin n) R)) * Vᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
      rw [h0]
      calc (V * (D - f 0 • 1) * Vᵀ) *
            (V * (List.map (fun r ↦ D - f r.succ • 1) (List.finRange m)).prod * Vᵀ)
          = V * (D - f 0 • 1) * (Vᵀ * V) *
              (List.map (fun r ↦ D - f r.succ • 1) (List.finRange m)).prod * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V * ((D - f 0 • 1) *
              (List.map (fun r ↦ D - f r.succ • 1) (List.finRange m)).prod) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  unfold prodLinearDiff
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hfin_conj, hfin_conj]
  calc (V * finOrderedProd (fun r : Fin l.1 ↦ D - g ⟨r.1, by omega⟩ • 1) * Vᵀ) * H *
        (V * finOrderedProd (fun r : Fin (K - 1 - l.1) ↦
          D - g ⟨l.1 + 1 + r.1, by omega⟩ • 1) * Vᵀ)
      = V * (finOrderedProd (fun r : Fin l.1 ↦ D - g ⟨r.1, by omega⟩ • 1) *
          (Vᵀ * H * V) *
          finOrderedProd (fun r : Fin (K - 1 - l.1) ↦
            D - g ⟨l.1 + 1 + r.1, by omega⟩ • 1)) * Vᵀ := by
        simp only [Matrix.mul_assoc]

/-- Exact characterization of `normalSpace (flagVariety k b) X` at `X = V * D * Vᵀ`
(`V ∈ O_n(K)`): `Z ∈ normalSpace (flagVariety k b) X` iff `Vᵀ * Z * V = S + C` with `S`
skew-symmetric and `C` symmetric block-diagonal (matching equation `(3)` of `arXiv:2502.10336`). -/
theorem flagNormalSpace_iff {p n : ℕ} {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {V : Matrix (Fin n) (Fin n) K} (hV : V ∈ Matrix.orthogonalGroup (Fin n) K)
    (Z : Matrix (Fin n) (Fin n) K) :
    Z ∈ normalSpace (flagVariety k b)
        (V * (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K) * Vᵀ) ↔
      ∃ (S C : Matrix (Fin n) (Fin n) K),
        Sᵀ = -S ∧ Cᵀ = C ∧
        (∀ u v : Fin n, flagBlockIndex hk0 hkn hk_mono u ≠ flagBlockIndex hk0 hkn hk_mono v →
          C u v = 0) ∧
        Vᵀ * Z * V = S + C := by
  set D : Matrix (Fin n) (Fin n) K := (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K)
  set X : Matrix (Fin n) (Fin n) K := V * D * Vᵀ
  let idx : Fin n → Fin (p + 1) := flagBlockIndex hk0 hkn hk_mono
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) K).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hV
  have hbK : Function.Injective (fun j ↦ algebraMap ℝ K (b j)) :=
    (algebraMap ℝ K).injective.comp hb
  have hD_diag : ∀ u v : Fin n, D u v = if u = v then algebraMap ℝ K (b (idx u)) else 0 := by
    intro u v
    simp only [D, flagDiagMatrix_def, flagDiagVec_apply, Matrix.map_apply,
      Matrix.diagonal_apply, idx]
    split_ifs <;> simp
  have hdiff_D : ∀ (H : Matrix (Fin n) (Fin n) K) (u v : Fin n),
      prodLinearDiff D H (fun l ↦ algebraMap ℝ K (b l)) u v =
        if idx u = idx v then
          (∏ r ∈ Finset.univ.erase (idx u),
            (algebraMap ℝ K (b (idx u)) - algebraMap ℝ K (b r))) * H u v
        else 0 := by
    intro H u v
    unfold prodLinearDiff
    have hdiag_prod : ∀ {m : ℕ} (g : Fin m → Fin (p + 1)) (a c : Fin n),
        (finOrderedProd fun r : Fin m ↦
          D - algebraMap ℝ K (b (g r)) • (1 : Matrix (Fin n) (Fin n) K)) a c =
          if a = c then ∏ r : Fin m, (algebraMap ℝ K (b (idx a)) - algebraMap ℝ K (b (g r)))
          else 0 := by
      intro m g a c
      have hterm : ∀ r : Fin m,
          D - algebraMap ℝ K (b (g r)) • (1 : Matrix (Fin n) (Fin n) K) =
            Matrix.diagonal (fun w ↦ algebraMap ℝ K (b (idx w)) - algebraMap ℝ K (b (g r))) := by
        intro r
        ext w₁ w₂
        simp only [Matrix.sub_apply, hD_diag, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.diagonal_apply]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [finOrderedProd_diagonal]
      simp [Matrix.diagonal_apply]
    have hsummand : ∀ l : Fin (p + 1),
        (finOrderedProd (fun r : Fin l.1 ↦
            D - algebraMap ℝ K (b ⟨r.1, by omega⟩) • (1 : Matrix (Fin n) (Fin n) K)) * H *
          finOrderedProd (fun r : Fin (p + 1 - 1 - l.1) ↦
            D - algebraMap ℝ K (b ⟨l.1 + 1 + r.1, by omega⟩) •
              (1 : Matrix (Fin n) (Fin n) K))) u v =
          ((∏ r : Fin l.1, (algebraMap ℝ K (b (idx u)) - algebraMap ℝ K (b ⟨r.1, by omega⟩))) *
            (∏ r : Fin (p + 1 - 1 - l.1),
              (algebraMap ℝ K (b (idx v)) - algebraMap ℝ K (b ⟨l.1 + 1 + r.1, by omega⟩)))) *
            H u v := by
      intro l
      rw [Matrix.mul_apply, Finset.sum_eq_single v]
      · rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · simp only [hdiag_prod, ↓reduceIte]
          ring
        · intro w _ hwu
          simp only [hdiag_prod, hwu.symm, ↓reduceIte, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ u) hmem
      · intro w _ hwv
        simp only [hdiag_prod, hwv, ↓reduceIte, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ v) hmem
    rw [Matrix.sum_apply]
    simp_rw [hsummand, ← Finset.sum_mul]
    by_cases huv : idx u = idx v
    · simp only [huv, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single (idx v)]
      · have herase : Finset.univ.erase (idx v) =
            (Finset.univ.image
              (fun r : Fin (idx v).1 ↦ (⟨r.1, by omega⟩ : Fin (p + 1)))) ∪
            (Finset.univ.image
              (fun r : Fin (p + 1 - 1 - (idx v).1) ↦
                (⟨(idx v).1 + 1 + r.1, by omega⟩ : Fin (p + 1)))) := by
          ext x
          have hx := x.2
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hne
            by_cases hlt : x.1 < (idx v).1
            · left; exact ⟨⟨x.1, hlt⟩, trivial, rfl⟩
            · right
              refine ⟨⟨x.1 - ((idx v).1 + 1), by omega⟩, trivial, ?_⟩
              dsimp only; omega
          · rintro (⟨r, _, hr⟩ | ⟨r, _, hr⟩) <;> omega
        have hp1 : ∏ x ∈ Finset.univ.image
              (fun r : Fin (idx v).1 ↦ (⟨r.1, by omega⟩ : Fin (p + 1))),
            (algebraMap ℝ K (b (idx v)) - algebraMap ℝ K (b x)) =
            ∏ r : Fin (idx v).1,
              (algebraMap ℝ K (b (idx v)) - algebraMap ℝ K (b ⟨r.1, by omega⟩)) :=
          Finset.prod_image fun r₁ _ r₂ _ h ↦
            Fin.ext (congrArg (Fin.val : Fin (p + 1) → ℕ) h)
        have hp2 : ∏ x ∈ Finset.univ.image
              (fun r : Fin (p + 1 - 1 - (idx v).1) ↦
                (⟨(idx v).1 + 1 + r.1, by omega⟩ : Fin (p + 1))),
            (algebraMap ℝ K (b (idx v)) - algebraMap ℝ K (b x)) =
            ∏ r : Fin (p + 1 - 1 - (idx v).1),
              (algebraMap ℝ K (b (idx v)) -
                algebraMap ℝ K (b ⟨(idx v).1 + 1 + r.1, by omega⟩)) :=
          Finset.prod_image fun r₁ _ r₂ _ h ↦ by
            have hv : (idx v).1 + 1 + r₁.1 = (idx v).1 + 1 + r₂.1 :=
              congrArg (Fin.val : Fin (p + 1) → ℕ) h
            exact Fin.ext (by omega)
        rw [herase, Finset.prod_union, hp1, hp2]
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hx1
        obtain ⟨r₂, _, h2⟩ := Finset.mem_image.1 hx2
        simp only [Fin.mk.injEq] at h2
        omega
      · intro l _ hlne
        have hne : (idx v).1 ≠ l.1 := fun he ↦ hlne (Fin.ext he.symm)
        have hv := (idx v).2
        have hl := l.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hzero : ∏ r : Fin l.1,
              (algebraMap ℝ K (b (idx v)) - algebraMap ℝ K (b ⟨r.1, by omega⟩)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨(idx v).1, hlt⟩) ?_
            have heq : (⟨(idx v).1, by omega⟩ : Fin (p + 1)) = idx v := by ext; rfl
            rw [heq, sub_self]
          rw [hzero, zero_mul]
        · have hzero : ∏ r : Fin (p + 1 - 1 - l.1),
              (algebraMap ℝ K (b (idx v)) -
                algebraMap ℝ K (b ⟨l.1 + 1 + r.1, by omega⟩)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨(idx v).1 - (l.1 + 1), by omega⟩) ?_
            have heq : (⟨l.1 + 1 + ((idx v).1 - (l.1 + 1)), by omega⟩ : Fin (p + 1)) =
                idx v := by
              ext; dsimp only; omega
            rw [heq, sub_self]
          rw [hzero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (idx v)) hmem
    · simp only [huv, ↓reduceIte, mul_eq_zero]
      left
      set x : K := algebraMap ℝ K (b (idx u))
      set y : K := algebraMap ℝ K (b (idx v))
      let c : Fin (p + 1) → K := fun r ↦ algebraMap ℝ K (b r)
      have hxy : x - y ≠ 0 := sub_ne_zero.2 (hbK.ne huv)
      have hprod_heq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin m₁ → K) (f₂ : Fin m₂ → K),
          (∀ r : Fin m₁, f₁ r = f₂ ⟨r.1, hm ▸ r.2⟩) →
          ∏ r : Fin m₁, f₁ r = ∏ r : Fin m₂, f₂ r := by
        intro m₁ m₂ hm f₁ f₂ hf
        subst hm
        exact Finset.prod_congr rfl fun r _ ↦ hf r
      let F : ℕ → K := fun m ↦
        if hm : m ≤ p + 1 then
          (∏ r : Fin m, (x - c ⟨r.1, by omega⟩)) *
          (∏ r : Fin (p + 1 - m), (y - c ⟨m + r.1, by omega⟩))
        else 0
      have hstep : ∀ l : Fin (p + 1),
          (x - y) * ((∏ r : Fin l.1, (x - c ⟨r.1, by omega⟩)) *
            (∏ r : Fin (p + 1 - 1 - l.1), (y - c ⟨l.1 + 1 + r.1, by omega⟩))) =
          F (l.1 + 1) - F l.1 := by
        intro l
        have hl := l.2
        have hF1 : F (l.1 + 1) =
            ((∏ r : Fin l.1, (x - c ⟨r.1, by omega⟩)) * (x - c l)) *
            (∏ r : Fin (p + 1 - 1 - l.1), (y - c ⟨l.1 + 1 + r.1, by omega⟩)) := by
          simp only [F, show l.1 + 1 ≤ p + 1 by omega, ↓reduceDIte]
          congr 1
          · rw [Fin.prod_univ_castSucc]
            rfl
          · refine hprod_heq (by omega) _ _ fun r ↦ ?_
            congr 2
        have hF0 : F l.1 =
            (∏ r : Fin l.1, (x - c ⟨r.1, by omega⟩)) *
            ((y - c l) * (∏ r : Fin (p + 1 - 1 - l.1), (y - c ⟨l.1 + 1 + r.1, by omega⟩))) := by
          simp only [F, show l.1 ≤ p + 1 by omega, ↓reduceDIte]
          congr 1
          refine (hprod_heq (show p + 1 - l.1 = (p + 1 - 1 - l.1) + 1 by omega) _
            (fun r : Fin ((p + 1 - 1 - l.1) + 1) ↦ y - c ⟨l.1 + r.1, by omega⟩)
            fun r ↦ ?_).trans ?_
          · congr 2
          · rw [Fin.prod_univ_succ]
            congr 1
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            refine congrArg (fun j ↦ y - c j) (Fin.ext ?_)
            dsimp only
            simp only [Fin.val_succ]
            omega
        rw [hF1, hF0]
        ring
      have hsum_tel : ∀ m : ℕ, ∑ l : Fin m, (F (l.1 + 1) - F l.1) = F m - F 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm]
          ring
      have htel : (x - y) * ∑ l : Fin (p + 1),
          (∏ r : Fin l.1, (x - c ⟨r.1, by omega⟩)) *
          (∏ r : Fin (p + 1 - 1 - l.1), (y - c ⟨l.1 + 1 + r.1, by omega⟩)) =
          F (p + 1) - F 0 := by
        rw [Finset.mul_sum]
        simp_rw [hstep]
        exact hsum_tel (p + 1)
      have hFp : F (p + 1) = 0 := by
        simp only [F, le_refl, ↓reduceDIte]
        have hz : ∏ r : Fin (p + 1), (x - c ⟨r.1, by omega⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (idx u)) (sub_self _)
        rw [hz, zero_mul]
      have hF0 : F 0 = 0 := by
        simp only [F, Nat.zero_le, ↓reduceDIte]
        have hz : ∏ r : Fin (p + 1 - 0), (y - c ⟨0 + r.1, by omega⟩) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨(idx v).1, by omega⟩) ?_
          have heq : (⟨0 + (idx v).1, by omega⟩ : Fin (p + 1)) = idx v := by
            ext; dsimp only; omega
          rw [heq, sub_self]
        rw [hz, mul_zero]
      rw [hFp, hF0, sub_zero] at htel
      exact (mul_eq_zero.mp htel).resolve_left hxy
  have hgrad_ann : ∀ (i j : Fin n),
      Vᵀ * polyGradient (flagAnnihilatingMatrix b i j) X * V =
        Matrix.of fun a c : Fin n ↦
          if idx a = idx c then
            (∏ r ∈ Finset.univ.erase (idx a),
              (algebraMap ℝ K (b (idx a)) - algebraMap ℝ K (b r))) * (Vᵀ a i * V j c)
          else 0 := by
    intro i j
    ext a c
    have h1 : (Vᵀ * polyGradient (flagAnnihilatingMatrix b i j) X * V) a c =
        ∑ u : Fin n, ∑ v : Fin n,
          Vᵀ a u * polyGradient (flagAnnihilatingMatrix b i j) X u v * V v c := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∑ u : Fin n, ∑ v : Fin n,
          Vᵀ a u * polyGradient (flagAnnihilatingMatrix b i j) X u v * V v c =
        prodLinearDiff X (V * Matrix.single a c 1 * Vᵀ) (fun l ↦ algebraMap ℝ K (b l)) i j := by
      have hterm_uv : ∀ u v : Fin n,
          Vᵀ a u * prodLinearDiff X (Matrix.single u v 1) (fun l ↦ algebraMap ℝ K (b l)) i j *
            V v c =
            (Vᵀ a u * V v c) *
              prodLinearDiff X (Matrix.single u v 1) (fun l ↦ algebraMap ℝ K (b l)) i j := by
        intro u v; ring
      simp_rw [polyGradient_flagAnnihilatingMatrix, hterm_uv]
      unfold prodLinearDiff
      simp_rw [Matrix.sum_apply, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hmat : V * Matrix.single a c (1 : K) * Vᵀ =
          ∑ u : Fin n, ∑ v : Fin n, (Vᵀ a u * V v c) • Matrix.single u v (1 : K) := by
        ext u' v'
        have hlhs : (V * Matrix.single a c (1 : K) * Vᵀ) u' v' = V u' a * Vᵀ c v' := by
          rw [Matrix.mul_apply, Finset.sum_eq_single c]
          · rw [Matrix.mul_apply, Finset.sum_eq_single a]
            · simp
            · intro w _ hw
              simp [hw.symm]
            · intro hm; exact absurd (Finset.mem_univ a) hm
          · intro w _ hw
            have hzero : (V * Matrix.single a c (1 : K)) u' w = 0 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              simp [hw.symm]
            rw [hzero, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ c) hm
        have hrhs : (∑ u : Fin n, ∑ v : Fin n, (Vᵀ a u * V v c) • Matrix.single u v (1 : K)) u' v' =
            Vᵀ a u' * V v' c := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single u']
          · rw [Finset.sum_eq_single v']
            · simp
            · intro w _ hw
              simp [hw]
            · intro hm; exact absurd (Finset.mem_univ v') hm
          · intro w _ hw
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            simp [hw]
          · intro hm; exact absurd (Finset.mem_univ u') hm
        rw [hlhs, hrhs]
        simp only [Matrix.transpose_apply]
      rw [hmat]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2, prodLinearDiff_conj_orthogonal hV]
    have hconj_single : Vᵀ * (V * Matrix.single a c (1 : K) * Vᵀ) * V = Matrix.single a c 1 := by
      calc Vᵀ * (V * Matrix.single a c 1 * Vᵀ) * V
          = (Vᵀ * V) * Matrix.single a c 1 * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.single a c 1 := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
    rw [hconj_single]
    have hV_prod : (V * (prodLinearDiff D (Matrix.single a c 1)
          (fun l ↦ algebraMap ℝ K (b l))) * Vᵀ) i j =
        ∑ u : Fin n, ∑ v : Fin n,
          V i u * prodLinearDiff D (Matrix.single a c 1)
            (fun l ↦ algebraMap ℝ K (b l)) u v * Vᵀ v j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hV_prod]
    simp_rw [hdiff_D]
    simp only [Matrix.single_apply, Matrix.of_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte, and_self, mul_one]
        split_ifs with hac
        · ring
        · simp
      · intro w _ hw
        simp [hw.symm]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    · intro w _ hw
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [hw.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  constructor
  · intro hZ
    have hconj_mem : Vᵀ * Z * V ∈
        (normalSpace (flagVariety k b) X).map
          { toFun := fun M ↦ Vᵀ * M * V
            map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun r M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :=
      ⟨Z, hZ, rfl⟩
    rw [normalSpace_def, Submodule.map_span] at hconj_mem
    refine Submodule.span_induction
      (p := fun W _ ↦ ∃ (S C : Matrix (Fin n) (Fin n) K),
        Sᵀ = -S ∧ Cᵀ = C ∧ (∀ u v, idx u ≠ idx v → C u v = 0) ∧ W = S + C)
      ?_ ?_ ?_ ?_ hconj_mem
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rcases Finset.mem_union.1 hf with hf_symm | hf_rest
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.1 hf_symm
        rw [polyGradient_skew_var]
        refine ⟨Vᵀ * (Matrix.single i j 1 - Matrix.single j i 1) * V, 0, ?_, by simp, by simp,
          by simp⟩
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single,
          ← neg_sub (Matrix.single i j (1 : K)) (Matrix.single j i 1),
          Matrix.neg_mul, Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
      · rcases Finset.mem_union.1 hf_rest with hf_ann | hf_tr
        · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.1 hf_ann
          rw [hgrad_ann]
          let M := Matrix.of fun a c : Fin n ↦
            if idx a = idx c then
              (∏ r ∈ Finset.univ.erase (idx a),
                (algebraMap ℝ K (b (idx a)) - algebraMap ℝ K (b r))) * (Vᵀ a i * V j c)
            else 0
          have h2 : (2 : K) ≠ 0 := two_ne_zero
          refine ⟨(2 : K)⁻¹ • (M - Mᵀ), (2 : K)⁻¹ • (M + Mᵀ), ?_, ?_, ?_, ?_⟩
          · ext u v
            simp [Matrix.transpose_apply, Matrix.smul_apply, sub_eq_add_neg]
          · ext u v
            simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
              add_comm]
          · intro u v huv
            simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
              Matrix.of_apply, huv, huv.symm, ↓reduceIte, add_zero, smul_zero]
          · ext u v
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            rw [← mul_add, sub_add_add_cancel, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2,
              one_mul]
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hf_tr
          rw [polyGradient_flagTracePoly]
          have hX_pow : X ^ (r - 1) = V * (D ^ (r - 1)) * Vᵀ := by
            induction (r - 1) with
            | zero => simp [hVVt]
            | succ m ihm =>
              rw [pow_succ, pow_succ, ihm]
              calc (V * D ^ m * Vᵀ) * (V * D * Vᵀ)
                  = V * D ^ m * (Vᵀ * V) * D * Vᵀ := by simp only [Matrix.mul_assoc]
                _ = V * (D ^ m * D) * Vᵀ := by
                  rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          have hD_symm : D.IsSymm := by
            ext u v; simp only [hD_diag, Matrix.transpose_apply]; split_ifs with h1 h2 <;> simp_all
          have hD_pow_symm : (D ^ (r - 1)).IsSymm := by
            induction (r - 1) with
            | zero => simp [Matrix.IsSymm]
            | succ m ihm =>
              rw [pow_succ, Matrix.IsSymm, Matrix.transpose_mul, ihm.eq, hD_symm.eq,
                (Commute.self_pow D m).eq]
          have hconj_tr : Vᵀ * ((r : K) • (X ^ (r - 1))ᵀ) * V = (r : K) • (D ^ (r - 1)) := by
            rw [hX_pow, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              hD_pow_symm.eq]
            calc Vᵀ * ((r : K) • (V * (D ^ (r - 1) * Vᵀ))) * V
                = (r : K) • ((Vᵀ * V) * D ^ (r - 1) * (Vᵀ * V)) := by
                  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
              _ = (r : K) • (D ^ (r - 1)) := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
          rw [hconj_tr]
          refine ⟨0, (r : K) • (D ^ (r - 1)), by simp, ?_, ?_, by simp⟩
          · ext u v
            simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
            exact congrArg ((r : K) * ·) (congrFun (congrFun hD_pow_symm.eq u) v)
          · intro u v huv
            have hdiag_pow : ∀ m : ℕ, (D ^ m) u v = 0 := by
              intro m
              induction m with
              | zero =>
                have hne : u ≠ v := fun h ↦ huv (congrArg idx h)
                simp [hne]
              | succ m ihm =>
                rw [pow_succ, Matrix.mul_apply]
                refine Finset.sum_eq_zero fun w _ ↦ ?_
                rw [hD_diag]
                split_ifs with hwu
                · subst hwu; rw [ihm, zero_mul]
                · rw [mul_zero]
            simp [Matrix.smul_apply, hdiag_pow]
    · exact ⟨0, 0, by simp, by simp, by simp, by simp⟩
    · rintro W₁ W₂ _ _ ⟨S₁, C₁, hS₁, hC₁, hB₁, rfl⟩ ⟨S₂, C₂, hS₂, hC₂, hB₂, rfl⟩
      refine ⟨S₁ + S₂, C₁ + C₂, ?_, ?_, ?_, by abel⟩
      · rw [Matrix.transpose_add, hS₁, hS₂, neg_add]
      · rw [Matrix.transpose_add, hC₁, hC₂]
      · intro u v huv; simp [hB₁ u v huv, hB₂ u v huv]
    · rintro c W _ ⟨S, C, hS, hC, hB, rfl⟩
      refine ⟨c • S, c • C, ?_, ?_, ?_, by rw [smul_add]⟩
      · rw [Matrix.transpose_smul, hS, smul_neg]
      · rw [Matrix.transpose_smul, hC]
      · intro u v huv; simp [hB u v huv]
  · rintro ⟨S, C, hS, hC, hB, hZ⟩
    have hZ_eq : Z = V * S * Vᵀ + V * C * Vᵀ := by
      calc Z = (V * Vᵀ) * Z * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
        _ = V * (Vᵀ * Z * V) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (S + C) * Vᵀ := by rw [hZ]
        _ = V * S * Vᵀ + V * C * Vᵀ := by rw [Matrix.mul_add, Matrix.add_mul]
    rw [hZ_eq]
    refine Submodule.add_mem _ ?_ ?_
    · have hVSV_skew : (V * S * Vᵀ)ᵀ = -(V * S * Vᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
          Matrix.neg_mul, Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have hskew_expand : V * S * Vᵀ =
          ∑ i : Fin n, ∑ j : Fin n,
            ((2 : K)⁻¹ * (V * S * Vᵀ) i j) •
              polyGradient (MvPolynomial.X (i, j) - MvPolynomial.X (j, i)) X := by
        ext a c
        simp_rw [polyGradient_skew_var]
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        have hs1 : ∑ i : Fin n, ∑ j : Fin n,
            ((2 : K)⁻¹ * (V * S * Vᵀ) i j) * (if i = a ∧ j = c then (1 : K) else 0) =
            (2 : K)⁻¹ * (V * S * Vᵀ) a c := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro w _ hw
              simp [hw]
            · intro hm; exact absurd (Finset.mem_univ c) hm
          · intro w _ hw
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            simp [hw]
          · intro hm; exact absurd (Finset.mem_univ a) hm
        have hs2 : ∑ i : Fin n, ∑ j : Fin n,
            ((2 : K)⁻¹ * (V * S * Vᵀ) i j) * (if j = a ∧ i = c then (1 : K) else 0) =
            (2 : K)⁻¹ * (V * S * Vᵀ) c a := by
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro w _ hw
              simp [hw]
            · intro hm; exact absurd (Finset.mem_univ a) hm
          · intro w _ hw
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            simp [hw]
          · intro hm; exact absurd (Finset.mem_univ c) hm
        have hsym : (V * S * Vᵀ) c a = -(V * S * Vᵀ) a c :=
          congrFun (congrFun hVSV_skew a) c
        rw [hs1, hs2, hsym]
        calc (V * S * Vᵀ) a c
            = ((2 : K)⁻¹ * (2 : K)) * (V * S * Vᵀ) a c := by rw [inv_mul_cancel₀ h2, one_mul]
          _ = (2 : K)⁻¹ * (V * S * Vᵀ) a c - (2 : K)⁻¹ * -(V * S * Vᵀ) a c := by ring
      rw [hskew_expand]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
    · let c_block : Fin (p + 1) → K := fun l ↦
        ∏ r ∈ Finset.univ.erase l, (algebraMap ℝ K (b l) - algebraMap ℝ K (b r))
      have hc_ne : ∀ l : Fin (p + 1), c_block l ≠ 0 := by
        intro l
        refine Finset.prod_ne_zero_iff.2 fun r hr ↦ ?_
        exact sub_ne_zero.2 (hbK.ne (Finset.ne_of_mem_erase hr).symm)
      let W_diag : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun a c ↦ (c_block (idx a))⁻¹ * C a c
      set W : Matrix (Fin n) (Fin n) K := V * W_diag * Vᵀ
      have hWC : V * C * Vᵀ =
          ∑ i : Fin n, ∑ j : Fin n, W i j • polyGradient (flagAnnihilatingMatrix b i j) X := by
        have hconj_eq : Vᵀ * (∑ i : Fin n, ∑ j : Fin n,
              W i j • polyGradient (flagAnnihilatingMatrix b i j) X) * V = C := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
          simp_rw [hgrad_ann]
          ext a c
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite,
            mul_zero]
          by_cases hac : idx a = idx c
          · simp only [hac, ↓reduceIte]
            have hVtWV : (Vᵀ * W * V) a c =
                ∑ i : Fin n, ∑ j : Fin n, W i j * (Vᵀ a i * V j c) := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            have hVtWV_eq : Vᵀ * W * V = W_diag := by
              calc Vᵀ * (V * W_diag * Vᵀ) * V
                  = (Vᵀ * V) * W_diag * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
                _ = W_diag := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
            calc (∑ x : Fin n, ∑ x_1 : Fin n,
                    W x x_1 * ((∏ r ∈ Finset.univ.erase (idx c),
                      (algebraMap ℝ K (b (idx c)) - algebraMap ℝ K (b r))) *
                      (Vᵀ a x * V x_1 c)))
                = c_block (idx c) * (∑ i : Fin n, ∑ j : Fin n, W i j * (Vᵀ a i * V j c)) := by
                  simp only [c_block, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  ring
              _ = c_block (idx c) * (Vᵀ * W * V) a c := by rw [hVtWV]
              _ = C a c := by
                  rw [hVtWV_eq]
                  simp only [W_diag, Matrix.of_apply, hac]
                  rw [← mul_assoc, mul_inv_cancel₀ (hc_ne (idx c)), one_mul]
          · simp [hac, hB a c hac]
        calc V * C * Vᵀ
            = V * (Vᵀ * (∑ i : Fin n, ∑ j : Fin n,
                W i j • polyGradient (flagAnnihilatingMatrix b i j) X) * V) * Vᵀ := by
              rw [hconj_eq]
          _ = (V * Vᵀ) * (∑ i : Fin n, ∑ j : Fin n,
                W i j • polyGradient (flagAnnihilatingMatrix b i j) X) * (V * Vᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = ∑ i : Fin n, ∑ j : Fin n,
                W i j • polyGradient (flagAnnihilatingMatrix b i j) X := by
              rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      rw [hWC]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))

/-- Stationarity criterion at `X = V * D * Vᵀ`: for `A ∈ Sym^2(K^n)` (`char(K) = 0`),
`IsStationaryPoint (flagVariety k b) A X` holds iff `Vᵀ * A * V` is block-diagonal. -/
theorem flag_isStationaryPoint_iff {p n : ℕ} {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    {k : Fin (p + 2) → ℕ} (hk0 : k 0 = 0) (hkn : k (Fin.last (p + 1)) = n) (hk_mono : Monotone k)
    {b : Fin (p + 1) → ℝ} (hb : Function.Injective b)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {V : Matrix (Fin n) (Fin n) K} (hV : V ∈ Matrix.orthogonalGroup (Fin n) K) :
    IsStationaryPoint (flagVariety k b) A
        (V * (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K) * Vᵀ) ↔
      ∀ u v : Fin n, flagBlockIndex hk0 hkn hk_mono u ≠ flagBlockIndex hk0 hkn hk_mono v →
        (Vᵀ * A * V) u v = 0 := by
  set D : Matrix (Fin n) (Fin n) K := (flagDiagMatrix hk0 hkn hk_mono b).map (algebraMap ℝ K)
  set X : Matrix (Fin n) (Fin n) K := V * D * Vᵀ
  let idx : Fin n → Fin (p + 1) := flagBlockIndex hk0 hkn hk_mono
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) K).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hV
  have hD_symm : D.IsSymm := by
    ext u v
    simp only [D, flagDiagMatrix_def, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  have hXA_symm : (X - A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, hA.eq]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD_symm.eq]
    simp only [X, Matrix.mul_assoc]
  have hVXA_symm : (Vᵀ * (X - A) * V).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hXA_symm.eq, Matrix.mul_assoc]
  have hVXA_eq : Vᵀ * (X - A) * V = D - Vᵀ * A * V := by
    calc Vᵀ * (V * D * Vᵀ - A) * V
        = (Vᵀ * V) * D * (Vᵀ * V) - Vᵀ * A * V := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = D - Vᵀ * A * V := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
  rw [IsStationaryPoint_def, flagNormalSpace_iff hk0 hkn hk_mono hb hV]
  constructor
  · rintro ⟨S, C, hS, hC, hB, hsum⟩ u v huv
    have hS_zero : S = 0 := by
      have hsym : (S + C)ᵀ = S + C := hsum ▸ hVXA_symm.eq
      rw [Matrix.transpose_add, hS, hC] at hsym
      have h2S : S + S = 0 := by
        have h1 : -S = S := add_right_cancel hsym
        calc S + S = S + -S := by conv_lhs => rhs; rw [← h1]
          _ = 0 := add_neg_cancel S
      ext a c
      have hmul : (2 : K) * S a c = 0 := by
        rw [two_mul]
        exact congrFun (congrFun h2S a) c
      exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
    rw [hS_zero, zero_add] at hsum
    have hC_uv : (D - Vᵀ * A * V) u v = 0 := by
      rw [← hVXA_eq, hsum, hB u v huv]
    have hD_uv : D u v = 0 := by
      have hne : u ≠ v := fun h ↦ huv (congrArg idx h)
      simp [D, flagDiagMatrix_def, hne]
    simp only [Matrix.sub_apply, hD_uv, zero_sub, neg_eq_zero] at hC_uv
    exact hC_uv
  · intro hblock
    refine ⟨0, D - Vᵀ * A * V, by simp, ?_, ?_, by rw [zero_add, hVXA_eq]⟩
    · rw [← hVXA_eq]
      exact hVXA_symm.eq
    · intro u v huv
      have hne : u ≠ v := fun h ↦ huv (congrArg idx h)
      have hD_uv : D u v = 0 := by
        simp [D, flagDiagMatrix_def, hne]
      simp [Matrix.sub_apply, hD_uv, hblock u v huv]

end FlagNormalSpace

end Papers.arxiv_2502_10336
