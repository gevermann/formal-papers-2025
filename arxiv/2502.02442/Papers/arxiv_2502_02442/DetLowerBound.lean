module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02442.Defs
public import CslibFrontier.Foundations.Data.MvPolynomial.Hessian
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HessianDeterminant
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Determinantal Lower Bounds for Two-Variable Boolean Sums

Formalization of Section 3.1 (`boolean_sum.tex:414-419`, `boolean_sum.tex:430-589`) and the
exact determinantal half of Theorem 3 (`thm:alpha_two`, `boolean_sum.tex:319`) of
Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, and Amir Yehudayoff,
*The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`).

## Main results

* `Papers.arxiv_2502_02442.rank_hessian_le_two_mul_scaledDetComplexity`: Mignon–Ressayre
  Hessian-rank lower bound for determinantal complexity under scaled projections
  (`boolean_sum.tex:439-443`).
* `Papers.arxiv_2502_02442.eval_boolSumDiagDet_detZeroPoint`: Claim `clm:0`, `f(A) = 0`
  (`boolean_sum.tex:458-487`).
* `Papers.arxiv_2502_02442.rank_hessian_boolSumDiagDet_ge`: Claim `clm:1`,
  `rank(H_f|_{X=A}) ≥ 4(n - 2)` (`boolean_sum.tex:490-588`).
* `Papers.arxiv_2502_02442.scaledDetComplexity_boolSumDiagDet_ge`: Claim `clm:det`,
  `dc(Σ_{x_{1,1}, x_{2,2}} det_n) ≥ 2(n - 2)` (`boolean_sum.tex:414-419`).
* `Papers.arxiv_2502_02442.boolSumCost_det_two_eq_top`: `α_det(2) = ∞`
  (`thm:alpha_two`, `boolean_sum.tex:319`).
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib.Circuits.Arithmetic MvPolynomial Matrix Finset

/-! ### Mignon–Ressayre Hessian bound for scaled determinantal projections -/

section MignonRessayre

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

/-- **Lemma 6 (Mignon–Ressayre, `boolean_sum.tex:439-443`)**, projection form: if `f` is a scaled
projection of `det_k` and `f(a) = 0`, then `rank(H_f(a)) ≤ 2 * k`. -/
theorem rank_hessian_le_two_mul_of_isScaledProjection_det {f : MvPolynomial σ K} {k : ℕ}
    (hproj : IsScaledProjection f (genericMatrix K k).det) {a : σ → K} (ha : eval a f = 0) :
    (hessian a f).rank ≤ 2 * k := by
  obtain ⟨c, ρ, hc, rfl⟩ := hproj
  let M : Matrix (Fin k) (Fin k) (MvPolynomial σ K) := (genericMatrix K k).map (projection ρ)
  have hdet : projection ρ (genericMatrix K k).det = M.det := by
    rw [AlgHom.map_det]
    rfl
  have hM : ∀ i j, (M i j).totalDegree ≤ 1 := by
    intro i j
    simp only [M, Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X]
    rcases ρ (finProdFinEquiv (i, j)) with x | b
    · exact (totalDegree_monomial_le _ _).trans (by simp)
    · simp
  have hM0 : eval a M.det = 0 := by
    rw [hdet, map_mul, eval_C] at ha
    exact (mul_eq_zero.1 ha).resolve_left hc
  have hhess : (hessian a (C c * M.det)).rank = (hessian a M.det).rank := by
    rw [mul_comm, hessian_mul_C]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)
  rw [hdet, hhess]
  simpa using Matrix.rank_hessian_det_le M hM hM0

/-- **Lemma 6 (Mignon–Ressayre, `boolean_sum.tex:439-443`)**: if `f(a) = 0`, then
`rank(H_f(a)) ≤ 2 * dc(f)`. -/
theorem rank_hessian_le_two_mul_scaledDetComplexity {f : MvPolynomial σ K} {a : σ → K}
    (ha : eval a f = 0) :
    ((hessian a f).rank : ℕ∞) ≤ 2 * scaledDetComplexity f := by
  have hhalf : ((((hessian a f).rank + 1) / 2 : ℕ) : ℕ∞) ≤ scaledDetComplexity f := by
    rw [le_scaledDetComplexity_iff]
    intro k hk
    have hle := rank_hessian_le_two_mul_of_isScaledProjection_det hk ha
    exact_mod_cast (show ((hessian a f).rank + 1) / 2 ≤ k by omega)
  calc ((hessian a f).rank : ℕ∞)
      ≤ ((2 * (((hessian a f).rank + 1) / 2) : ℕ) : ℕ∞) := by exact_mod_cast (by omega)
    _ = 2 * ((((hessian a f).rank + 1) / 2 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ 2 * scaledDetComplexity f := by gcongr

end MignonRessayre

/-! ### Partial-derivative commutation helpers -/

section PDerivHelpers

variable {R : Type*} [CommRing R]

private theorem pderiv_projection_substSetConst {σ : Type*} (S : Finset σ) (b : R) {i : σ}
    (hi : i ∉ S) (P : MvPolynomial σ R) :
    pderiv i (projection (substSetConst S b) P) =
      projection (substSetConst S b) (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, Derivation.leibniz, pderiv_X, hp, projection_X, smul_eq_mul]
    by_cases hq : q ∈ S
    · have hne : q ≠ i := fun h => hi (h ▸ hq)
      simp [substSetConst_apply_mem hq, Pi.single_eq_of_ne hne]
    · by_cases hqi : q = i
      · subst hqi
        simp [substSetConst_apply_notMem hi]
      · simp [substSetConst_apply_notMem hq, Pi.single_eq_of_ne hqi]

private theorem eval_projection_substSetConst {σ : Type*} [DecidableEq σ] (S : Finset σ) (b : R)
    (a : σ → R) (P : MvPolynomial σ R) :
    eval a (projection (substSetConst S b) P) =
      eval (fun k => if k ∈ S then b else a k) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, projection_X, eval_X, hp]
    by_cases hq : q ∈ S
    · simp [substSetConst_apply_mem hq, hq]
    · simp [substSetConst_apply_notMem hq, hq]

private theorem pderiv_rename_equiv {σ τ : Type*} (e : σ ≃ τ) (x : σ) (P : MvPolynomial σ R) :
    pderiv (e x) (rename e P) = rename e (pderiv x P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul]
    by_cases hq : q = x
    · subst hq; simp
    · have hne : e q ≠ e x := fun h => hq (e.injective h)
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hq]

private theorem hessian_symm {σ : Type*} (a : σ → R) (P : MvPolynomial σ R) (i j : σ) :
    hessian a P i j = hessian a P j i := by
  simp only [hessian, pderiv_comm]

end PDerivHelpers

/-! ### The target polynomial `Σ_{x_{1,1}, x_{2,2}} det_n`, zero point `A`, and Hessian rank -/

section DetBooleanSum

variable (K : Type*) [Field K]

/-- The two-element index set `{x_{1,1}, x_{2,2}}` (0-indexed `(0, 0)` and `(1, 1)`) inside
`Fin (n * n)` for `n ≥ 2`, and `∅` for `n < 2`. -/
def diagPairSet (n : ℕ) : Finset (Fin (n * n)) :=
  if h : 2 ≤ n then
    {finProdFinEquiv ((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)),
     finProdFinEquiv ((⟨1, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
  else ∅

theorem card_diagPairSet_le_two (n : ℕ) : (diagPairSet n).card ≤ 2 := by
  unfold diagPairSet
  split_ifs
  · exact Finset.card_le_two
  · simp

theorem mem_diagPairSet_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    finProdFinEquiv (i, j) ∈ diagPairSet n ↔ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) := by
  simp only [diagPairSet, hn, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.ext_iff]

/-- The polynomial `f = Σ_{x_{1,1}, x_{2,2}} det_n` from `boolean_sum.tex:446`. -/
noncomputable def boolSumDiagDet (n : ℕ) : MvPolynomial (Fin (n * n)) K :=
  boolSumOn (diagPairSet n) (genericMatrix K n).det

theorem boolSumDiagDet_eq (n : ℕ) :
    boolSumDiagDet K n = boolSumOn (diagPairSet n) ((detFamily K).poly n) := by
  rfl

/-- Entry function for the `n × n` matrix `A` from `boolean_sum.tex:448-455`:
`A_{0,1} = 1/2`, `A_{1,0} = 1`, `A_{i,i} = 1` for `i ≥ 2`, and `0` elsewhere. -/
private def detZeroEntry (n : ℕ) (i j : Fin n) : K :=
  if i.1 = 0 ∧ j.1 = 1 then (2 : K)⁻¹
  else if i.1 = 1 ∧ j.1 = 0 then 1
  else if 2 ≤ i.1 ∧ i = j then 1
  else 0

/-- The `n × n` matrix `A` from `boolean_sum.tex:448-455`. -/
def detZeroMatrix (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (detZeroEntry K n)

/-- The matrix `A` flattened as a variable assignment `Fin (n * n) → K`. -/
def detZeroPoint (n : ℕ) : Fin (n * n) → K :=
  fun k => detZeroEntry K n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Entry function for `A[b]`, obtained by setting `(0, 0)` and `(1, 1)` of `A` to `b`. -/
private def detZeroSubstEntry (n : ℕ) (b : K) (i j : Fin n) : K :=
  if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then b
  else detZeroEntry K n i j

private theorem det_genericMatrix_eq_rename (n : ℕ) :
    (genericMatrix K n).det =
      rename finProdFinEquiv (mvPolynomialX (Fin n) (Fin n) K).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [genericMatrix, Matrix.mvPolynomialX]

private theorem eval_det_subst_eq {n : ℕ} (hn : 2 ≤ n) (b : K) :
    eval (fun k => if k ∈ diagPairSet n then b else detZeroPoint K n k)
      (genericMatrix K n).det = (Matrix.of (detZeroSubstEntry K n b)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply, eval_X,
    mem_diagPairSet_iff hn, detZeroSubstEntry, detZeroPoint, Equiv.symm_apply_apply]

private theorem det_detZeroSubstEntry {n : ℕ} (hn : 2 ≤ n) (b : K) :
    (Matrix.of (detZeroSubstEntry K n b)).det = b * b - (2 : K)⁻¹ := by
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  have he_inl (i : Fin 2) : (e (Sum.inl i)).1 = i.1 := by simp [e]
  have he_inr (i : Fin (n - 2)) : (e (Sum.inr i)).1 = 2 + i.1 := by simp [e]
  let B : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then b
      else if i = 0 ∧ j = 1 then (2 : K)⁻¹
      else if i = 1 ∧ j = 0 then 1
      else b
  have hblk : (Matrix.of (detZeroSubstEntry K n b)).submatrix e e =
      Matrix.fromBlocks B 0 0 (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) K) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [B, detZeroSubstEntry, detZeroEntry, he_inl, Matrix.submatrix_apply]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, detZeroSubstEntry, detZeroEntry,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, he_inl, he_inr]
      have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h => by
        have := congrArg Fin.val h; rw [he_inl, he_inr] at this; omega
      have hi2 : i.1 < 2 := i.2
      simp [show 2 + j.1 ≠ 1 by omega, show ¬(2 ≤ i.1) by omega, hne]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, detZeroSubstEntry, detZeroEntry,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, he_inl, he_inr]
      have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun h => by
        have := congrArg Fin.val h; rw [he_inl, he_inr] at this; omega
      simp [show 2 + i.1 ≠ 1 by omega, hne]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, detZeroSubstEntry, detZeroEntry,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, he_inr]
      have hne1 : 2 + i.1 ≠ 1 := by omega
      have hge2 : 2 ≤ 2 + i.1 := by omega
      by_cases hij : i = j
      · subst hij; simp [hne1, hge2]
      · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := fun h => hij (Sum.inr.inj (e.injective h))
        simp [hne1, hge2, hij, hne]
  rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, Matrix.det_fin_two]
  simp only [B, Matrix.of_apply]
  norm_num

/-- **Claim 5 (`clm:0`, `boolean_sum.tex:458-487`)**: `f(A) = 0` for
`f = Σ_{x_{1,1}, x_{2,2}} det_n` (`n ≥ 2`) over any field with `2 ≠ 0`. -/
theorem eval_boolSumDiagDet_detZeroPoint (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    eval (detZeroPoint K n) (boolSumDiagDet K n) = 0 := by
  rw [boolSumDiagDet, boolSumOn_eq, map_add, eval_projection_substSetConst,
    eval_projection_substSetConst, eval_det_subst_eq K hn 0, eval_det_subst_eq K hn 1,
    det_detZeroSubstEntry K hn 0, det_detZeroSubstEntry K hn 1]
  field_simp [h2]
  ring

/-- The first partial derivative of `f = Σ_{x_{1,1}, x_{2,2}} det_n` with respect to `x_{1,2}`
at `A` equals `-2 ≠ 0`, showing `A` is a smooth zero of `f`. -/
theorem pderiv_01_boolSumDiagDet_detZeroPoint {n : ℕ} (hn : 2 ≤ n) :
    eval (detZeroPoint K n)
      (pderiv (finProdFinEquiv ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)))
        (boolSumDiagDet K n)) = -2 := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let p01 : Fin (n * n) := finProdFinEquiv (i0, i1)
  have hnotMem : p01 ∉ diagPairSet n := by
    simp [p01, mem_diagPairSet_iff hn, i0, i1]
  have hpderiv_sub (b : K) :
      eval (detZeroPoint K n)
        (pderiv p01 (projection (substSetConst (diagPairSet n) b) (genericMatrix K n).det)) =
      -1 := by
    rw [pderiv_projection_substSetConst _ _ hnotMem, eval_projection_substSetConst,
      det_genericMatrix_eq_rename, pderiv_rename_equiv finProdFinEquiv (i0, i1),
      eval_rename, Matrix.det_mvPolynomialX_eq_sum]
    have hcomp : (fun k => if k ∈ diagPairSet n then b else detZeroPoint K n k) ∘
        finProdFinEquiv = fun p : Fin n × Fin n => detZeroSubstEntry K n b p.1 p.2 := by
      funext ⟨r, c⟩
      simp only [Function.comp_apply, mem_diagPairSet_iff hn, detZeroSubstEntry, detZeroPoint,
        Equiv.symm_apply_apply]
    rw [hcomp, map_sum, map_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        eval (fun p => detZeroSubstEntry K n b p.1 p.2)
          (pderiv (i0, i1) (((Equiv.Perm.sign σ : ℤ) : K) • ∏ k : Fin n, X (σ k, k))) =
        if σ = Equiv.swap i0 i1 then (-1 : K) else 0 := by
      intro σ
      rw [Derivation.map_smul, Matrix.pderiv_prod_X, smul_eval]
      by_cases hσ : σ = Equiv.swap i0 i1
      · subst hσ
        have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
        have h1 : (Equiv.swap i0 i1) i1 = i0 := Equiv.swap_apply_right i0 i1
        simp only [mem_univ, h1, and_self, ↓reduceIte, Equiv.Perm.sign_swap h01,
          Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        have hprod : eval (fun p => detZeroSubstEntry K n b p.1 p.2)
            (∏ k ∈ univ.erase i1, X ((Equiv.swap i0 i1) k, k)) = 1 := by
          rw [map_prod]
          refine Finset.prod_eq_one fun k hk => ?_
          rw [eval_X]
          have hk1 : k ≠ i1 := Finset.ne_of_mem_erase hk
          by_cases hk0 : k = i0
          · subst hk0
            rw [Equiv.swap_apply_left]
            simp [detZeroSubstEntry, detZeroEntry, i0, i1]
          · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
            have hk2 : 2 ≤ k.1 := by
              have h0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
              have h1' : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
              omega
            simp [detZeroSubstEntry, detZeroEntry, hk2, show k.1 ≠ 0 by omega,
              show k.1 ≠ 1 by omega]
        rw [hprod, mul_one]
      · rw [ite_eq_right_iff.2 fun h => absurd h hσ]
        by_cases h1 : σ i1 = i0
        · simp only [mem_univ, h1, and_self, ↓reduceIte, map_prod, eval_X]
          suffices ∏ k ∈ univ.erase i1, detZeroSubstEntry K n b (σ k) k = 0 by
            rw [this, mul_zero]
          by_cases hfix : ∀ k : Fin n, 2 ≤ k.1 → σ k = k
          · have h0 : σ i0 = i1 := by
              have hne0 : σ i0 ≠ i0 := fun h => by
                have := σ.injective (h.trans h1.symm)
                exact (by simp [Fin.ext_iff, i0, i1] : i0 ≠ i1) this
              have hlt : (σ i0).1 < 2 := by
                by_contra hge
                push Not at hge
                have hfix' := hfix (σ i0) hge
                have := σ.injective hfix'.symm
                have h0_ge : 2 ≤ i0.1 := this ▸ hge
                simp [i0] at h0_ge
              have hne0' : (σ i0).1 ≠ 0 := fun h => hne0 (Fin.ext h)
              exact Fin.ext (by dsimp [i1]; omega)
            exfalso
            apply hσ
            ext k
            by_cases hk0 : k = i0
            · subst hk0; simp [h0]
            · by_cases hk1 : k = i1
              · subst hk1; simp [h1]
              · have hk2 : 2 ≤ k.1 := by
                  have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
                  have : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
                  omega
                rw [hfix k hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
          · push Not at hfix
            obtain ⟨k, hk2, hsk⟩ := hfix
            have hk_mem : k ∈ univ.erase i1 := by
              rw [mem_erase]
              exact ⟨fun h => by rw [h] at hk2; simp [i1] at hk2, mem_univ k⟩
            refine Finset.prod_eq_zero hk_mem ?_
            simp [detZeroSubstEntry, detZeroEntry, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega,
              hsk]
        · simp [h1]
    simp_rw [hterm]
    simp
  rw [boolSumDiagDet, boolSumOn_eq, map_add, map_add, hpderiv_sub 0, hpderiv_sub 1]
  ring

/-! ### Explicit `4 × 4` block structure and Claim 6 (`clm:1`) -/

/-- The `4 × 4` diagonal block `G_i` of the Hessian from `boolean_sum.tex:539-576`. -/
private def hessBlock4 : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 2 => -1
    | 0, 3 => 2
    | 1, 2 => 1
    | 1, 3 => -1
    | 2, 0 => -1
    | 2, 1 => 1
    | 3, 0 => 2
    | 3, 1 => -1
    | _, _ => 0

/-- Explicit inverse of `hessBlock4` over any field (in fact over `ℤ`). -/
private def hessBlock4Inv : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 2 => 1
    | 0, 3 => 1
    | 1, 2 => 2
    | 1, 3 => 1
    | 2, 0 => 1
    | 2, 1 => 2
    | 3, 0 => 1
    | 3, 1 => 1
    | _, _ => 0

private theorem hessBlock4_mul_inv : hessBlock4 K * hessBlock4Inv K = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases c <;> simp [hessBlock4, hessBlock4Inv] <;> ring

/-- The `4(n - 2)` selected variable indices `𝒱_i = {x_{1,i}, x_{2,i}, x_{i,1}, x_{i,2}}` for
`i > 2` (`boolean_sum.tex:496`). -/
def hessSubIndex {n : ℕ} (hn : 2 ≤ n) : Fin (n - 2) × Fin 4 → Fin n × Fin n
  | (k, 0) => (⟨0, by omega⟩, ⟨k.1 + 2, by omega⟩)
  | (k, 1) => (⟨1, by omega⟩, ⟨k.1 + 2, by omega⟩)
  | (k, 2) => (⟨k.1 + 2, by omega⟩, ⟨0, by omega⟩)
  | (k, 3) => (⟨k.1 + 2, by omega⟩, ⟨1, by omega⟩)

private theorem hessSubIndex_notMem_diagPairSet {n : ℕ} (hn : 2 ≤ n)
    (p : Fin (n - 2) × Fin 4) :
    finProdFinEquiv (hessSubIndex hn p) ∉ diagPairSet n := by
  rcases p with ⟨k, t⟩
  rw [mem_diagPairSet_iff hn]
  fin_cases t <;> simp [hessSubIndex]

/-- Reduce any off-`diagPairSet` Hessian entry of `boolSumDiagDet` to the sum over `val ∈ {0, 1}`
of the permutation formula for `detZeroSubstEntry K n val`. -/
private theorem hessian_boolSumDiagDet_entry {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin n × Fin n) (ha : finProdFinEquiv a ∉ diagPairSet n)
    (hb : finProdFinEquiv b ∉ diagPairSet n) :
    hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv a) (finProdFinEquiv b) =
    (∑ σ : Equiv.Perm (Fin n),
      if a.2 ≠ b.2 ∧ σ a.2 = a.1 ∧ σ b.2 = b.1 then
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ j ∈ (univ.erase b.2).erase a.2, detZeroSubstEntry K n 0 (σ j) j
      else 0) +
    (∑ σ : Equiv.Perm (Fin n),
      if a.2 ≠ b.2 ∧ σ a.2 = a.1 ∧ σ b.2 = b.1 then
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ j ∈ (univ.erase b.2).erase a.2, detZeroSubstEntry K n 1 (σ j) j
      else 0) := by
  classical
  have hstep (val : K) :
      hessian (detZeroPoint K n)
        (projection (substSetConst (diagPairSet n) val) (genericMatrix K n).det)
        (finProdFinEquiv a) (finProdFinEquiv b) =
      hessian (fun x : Fin n × Fin n => detZeroSubstEntry K n val x.1 x.2)
        (mvPolynomialX (Fin n) (Fin n) K).det a b := by
    simp only [hessian]
    rw [pderiv_projection_substSetConst _ _ hb, pderiv_projection_substSetConst _ _ ha,
      eval_projection_substSetConst, det_genericMatrix_eq_rename,
      pderiv_rename_equiv finProdFinEquiv b, pderiv_rename_equiv finProdFinEquiv a, eval_rename]
    congr 2
    funext ⟨r, c⟩
    simp only [Function.comp_apply, mem_diagPairSet_iff hn, detZeroSubstEntry, detZeroPoint,
      Equiv.symm_apply_apply]
  rw [boolSumDiagDet, boolSumOn_eq, hessian_add, Matrix.add_apply, hstep 0, hstep 1]
  simp only [Matrix.det_mvPolynomialX_eq_sum, Matrix.hessian_sum_smul_prod_X]

private theorem hessian_boolSumDiagDet_offDiag {n : ℕ} (hn : 2 ≤ n)
    {k₁ k₂ : Fin (n - 2)} (hne : k₁ ≠ k₂) (t₁ t₂ : Fin 4) :
    hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (hessSubIndex hn (k₁, t₁)))
      (finProdFinEquiv (hessSubIndex hn (k₂, t₂))) = 0 := by
  classical
  let a := hessSubIndex hn (k₁, t₁)
  let b := hessSubIndex hn (k₂, t₂)
  rw [hessian_boolSumDiagDet_entry K hn a b (hessSubIndex_notMem_diagPairSet hn _)
    (hessSubIndex_notMem_diagPairSet hn _)]
  let j₁ : Fin n := ⟨k₁.1 + 2, by omega⟩
  let j₂ : Fin n := ⟨k₂.1 + 2, by omega⟩
  have hj12 : j₁ ≠ j₂ := fun h =>
    hne (Fin.ext (by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega))
  have hprod0 (val : K) (σ : Equiv.Perm (Fin n)) (hcol : a.2 ≠ b.2)
      (hσa : σ a.2 = a.1) (hσb : σ b.2 = b.1) :
      ∏ j ∈ (univ.erase b.2).erase a.2, detZeroSubstEntry K n val (σ j) j = 0 := by
    have hkill_row : ∀ r : Fin n, 2 ≤ r.1 → r ≠ a.1 → r ≠ b.1 → (r = a.2 ∨ r = b.2) →
        ∏ j ∈ (univ.erase b.2).erase a.2, detZeroSubstEntry K n val (σ j) j = 0 := by
      intro r hr2 hra hrb hrc
      have hj_ne_a : σ.symm r ≠ a.2 := fun h => hra (by rw [← hσa, ← h]; simp)
      have hj_ne_b : σ.symm r ≠ b.2 := fun h => hrb (by rw [← hσb, ← h]; simp)
      refine Finset.prod_eq_zero (i := σ.symm r) (by simp [hj_ne_a, hj_ne_b]) ?_
      have hj_ne_r : σ.symm r ≠ r := by
        intro hjr
        rcases hrc with rfl | rfl
        · exact hj_ne_a hjr
        · exact hj_ne_b hjr
      rw [σ.apply_symm_apply]
      simp [detZeroSubstEntry, detZeroEntry, show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega,
        hj_ne_r.symm]
    have hkill_col : ∀ c : Fin n, 2 ≤ c.1 → c ≠ a.2 → c ≠ b.2 → (c = a.1 ∨ c = b.1) →
        ∏ j ∈ (univ.erase b.2).erase a.2, detZeroSubstEntry K n val (σ j) j = 0 := by
      intro c hc2 hca hcb hc
      refine Finset.prod_eq_zero (i := c) (by simp [hca, hcb]) ?_
      have hσc_ne : σ c ≠ c := by
        rcases hc with hca' | hcb'
        · exact fun h => hca (σ.injective (h.trans (hca'.trans hσa.symm)))
        · exact fun h => hcb (σ.injective (h.trans (hcb'.trans hσb.symm)))
      simp [detZeroSubstEntry, detZeroEntry, show c.1 ≠ 0 by omega, show c.1 ≠ 1 by omega, hσc_ne]
    dsimp only [a, b] at hcol hσa hσb hkill_row hkill_col ⊢
    fin_cases t₁ <;> fin_cases t₂ <;>
      simp only [hessSubIndex] at hcol hσa hσb hkill_row hkill_col ⊢
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_row j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁]) hj12 (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
    · exact hkill_col j₁ (by dsimp [j₁]; omega) (by simp [Fin.ext_iff, j₁])
        (by simp [Fin.ext_iff, j₁]) (Or.inl rfl)
  have hz (val : K) :
      (∑ σ : Equiv.Perm (Fin n),
        if a.2 ≠ b.2 ∧ σ a.2 = a.1 ∧ σ b.2 = b.1 then
          ((Equiv.Perm.sign σ : ℤ) : K) *
            ∏ j ∈ (univ.erase b.2).erase a.2, detZeroSubstEntry K n val (σ j) j
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hc
    · rw [hprod0 val σ hc.1 hc.2.1 hc.2.2, mul_zero]
    · rfl
  rw [hz 0, hz 1, add_zero]

/-- Collapse a permutation sum supported on `{i0, i1, ik}` to the unique matching
permutation `τ`. -/
private theorem sum_perm_three_support {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 2))
    (r₁ c₁ r₂ c₂ c₃ : Fin n) (τ : Equiv.Perm (Fin n)) (val : K)
    (hc12 : c₁ ≠ c₂) (hr12 : r₁ ≠ r₂)
    (h31 : c₃ ≠ c₁) (h32 : c₃ ≠ c₂)
    (hr1 : r₁ ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k.1 + 2, by omega⟩} : Finset (Fin n)))
    (hc1 : c₁ ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k.1 + 2, by omega⟩} : Finset (Fin n)))
    (hr2 : r₂ ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k.1 + 2, by omega⟩} : Finset (Fin n)))
    (hc2 : c₂ ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k.1 + 2, by omega⟩} : Finset (Fin n)))
    (hset : ({c₁, c₂, c₃} : Finset (Fin n)) = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k.1 + 2, by omega⟩})
    (hτ1 : τ c₁ = r₁) (hτ2 : τ c₂ = r₂)
    (hτfix : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → j ≠ ⟨k.1 + 2, by omega⟩ →
      τ j = j) :
    (∑ σ : Equiv.Perm (Fin n),
      if c₁ ≠ c₂ ∧ σ c₁ = r₁ ∧ σ c₂ = r₂ then
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ j ∈ (univ.erase c₂).erase c₁, detZeroSubstEntry K n val (σ j) j
      else 0) =
    ((Equiv.Perm.sign τ : ℤ) : K) * detZeroSubstEntry K n val (τ c₃) c₃ := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ik : Fin n := ⟨k.1 + 2, by omega⟩
  rw [Finset.sum_eq_single τ]
  · rw [ite_eq_left_iff.2 fun h => absurd ⟨hc12, hτ1, hτ2⟩ h]
    congr 1
    rw [Finset.prod_eq_single c₃]
    · intro j hj hne3
      have hj1 : j ≠ c₁ := (mem_erase.1 hj).1
      have hj2 : j ≠ c₂ := (mem_erase.1 (mem_erase.1 hj).2).1
      have hj_not : j ∉ ({i0, i1, ik} : Finset (Fin n)) := by
        rw [← hset]; simp [hj1, hj2, hne3]
      simp only [mem_insert, mem_singleton, not_or] at hj_not
      rw [hτfix j hj_not.1 hj_not.2.1 hj_not.2.2]
      have hjge : 2 ≤ j.1 := by
        have : j.1 ≠ 0 := fun h => hj_not.1 (Fin.ext h)
        have : j.1 ≠ 1 := fun h => hj_not.2.1 (Fin.ext h)
        omega
      simp [detZeroSubstEntry, detZeroEntry, hjge, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
    · intro h; exact absurd (by simp [h31, h32]) h
  · intro σ _ hστ
    split_ifs with hcond
    · obtain ⟨-, hσ1, hσ2⟩ := hcond
      suffices ∏ j ∈ (univ.erase c₂).erase c₁, detZeroSubstEntry K n val (σ j) j = 0 by
        rw [this, mul_zero]
      by_cases hfix : ∀ j : Fin n, j ≠ i0 → j ≠ i1 → j ≠ ik → σ j = j
      · exfalso
        apply hστ
        ext j
        by_cases hj1 : j = c₁
        · rw [hj1, hσ1, hτ1]
        · by_cases hj2 : j = c₂
          · rw [hj2, hσ2, hτ2]
          · by_cases hj3 : j ≠ i0 ∧ j ≠ i1 ∧ j ≠ ik
            · rw [hfix j hj3.1 hj3.2.1 hj3.2.2, hτfix j hj3.1 hj3.2.1 hj3.2.2]
            · have hσ_mem : σ j ∈ ({i0, i1, ik} : Finset (Fin n)) := by
                by_contra hnot
                simp only [mem_insert, mem_singleton, not_or] at hnot
                have := hfix (σ j) hnot.1 hnot.2.1 hnot.2.2
                have heq := σ.injective this.symm
                exact hj3 ⟨heq ▸ hnot.1, heq ▸ hnot.2.1, heq ▸ hnot.2.2⟩
              have hτ_mem : τ j ∈ ({i0, i1, ik} : Finset (Fin n)) := by
                by_contra hnot
                simp only [mem_insert, mem_singleton, not_or] at hnot
                have := hτfix (τ j) hnot.1 hnot.2.1 hnot.2.2
                have heq := τ.injective this.symm
                exact hj3 ⟨heq ▸ hnot.1, heq ▸ hnot.2.1, heq ▸ hnot.2.2⟩
              have hσ_ne1 : σ j ≠ r₁ := fun h => hj1 (σ.injective (h.trans hσ1.symm))
              have hσ_ne2 : σ j ≠ r₂ := fun h => hj2 (σ.injective (h.trans hσ2.symm))
              have hτ_ne1 : τ j ≠ r₁ := fun h => hj1 (τ.injective (h.trans hτ1.symm))
              have hτ_ne2 : τ j ≠ r₂ := fun h => hj2 (τ.injective (h.trans hτ2.symm))
              have hsub_card : (({i0, i1, ik} : Finset (Fin n)) \ {r₁, r₂}).card ≤ 1 := by
                have hpair : ({r₁, r₂} : Finset (Fin n)) ⊆ {i0, i1, ik} := by
                  intro x hx
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hr1
                  · exact hr2
                rw [Finset.card_sdiff, Finset.inter_eq_left.2 hpair, Finset.card_pair hr12]
                have h3 : ({i0, i1, ik} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
                omega
              have hσ_in : σ j ∈ ({i0, i1, ik} : Finset (Fin n)) \ {r₁, r₂} :=
                Finset.mem_sdiff.2 ⟨hσ_mem, by simp [hσ_ne1, hσ_ne2]⟩
              have hτ_in : τ j ∈ ({i0, i1, ik} : Finset (Fin n)) \ {r₁, r₂} :=
                Finset.mem_sdiff.2 ⟨hτ_mem, by simp [hτ_ne1, hτ_ne2]⟩
              exact congrArg Fin.val (Finset.card_le_one.1 hsub_card _ hσ_in _ hτ_in)
      · push Not at hfix
        obtain ⟨j, hj0, hj1, hjk, hσj⟩ := hfix
        have hj_not_c1 : j ≠ c₁ := by
          rintro rfl
          simp only [mem_insert, mem_singleton] at hc1
          rcases hc1 with h | h | h
          · exact hj0 h
          · exact hj1 h
          · exact hjk h
        have hj_not_c2 : j ≠ c₂ := by
          rintro rfl
          simp only [mem_insert, mem_singleton] at hc2
          rcases hc2 with h | h | h
          · exact hj0 h
          · exact hj1 h
          · exact hjk h
        refine Finset.prod_eq_zero (i := j) (by simp [hj_not_c1, hj_not_c2]) ?_
        have hj2 : 2 ≤ j.1 := by
          have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
          have : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
          omega
        simp [detZeroSubstEntry, detZeroEntry, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, hσj]
    · rfl
  · intro h; exact absurd (mem_univ τ) h

private theorem hessian_boolSumDiagDet_diag_upper (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 2)) (t₁ t₂ : Fin 4) (hle : t₁ ≤ t₂) :
    hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (hessSubIndex hn (k, t₁)))
      (finProdFinEquiv (hessSubIndex hn (k, t₂))) = hessBlock4 K t₁ t₂ := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ik : Fin n := ⟨k.1 + 2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h0k : i0 ≠ ik := by simp [Fin.ext_iff, i0, ik]
  have h1k : i1 ≠ ik := by simp [Fin.ext_iff, i1, ik]
  let τ0k : Equiv.Perm (Fin n) := Equiv.swap i0 ik
  let τ1k : Equiv.Perm (Fin n) := Equiv.swap i1 ik
  let τ01k : Equiv.Perm (Fin n) := Equiv.swap i0 ik * Equiv.swap i0 i1
  let τ0k1 : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i0 ik
  have hτ0k_fix : ∀ j, j ≠ i0 → j ≠ i1 → j ≠ ik → τ0k j = j := fun j h0 _ hk =>
    Equiv.swap_apply_of_ne_of_ne h0 hk
  have hτ1k_fix : ∀ j, j ≠ i0 → j ≠ i1 → j ≠ ik → τ1k j = j := fun j _ h1 hk =>
    Equiv.swap_apply_of_ne_of_ne h1 hk
  have hτ01k_fix : ∀ j, j ≠ i0 → j ≠ i1 → j ≠ ik → τ01k j = j := fun j h0 h1 hk => by
    simp [τ01k, Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h0 hk]
  have hτ0k1_fix : ∀ j, j ≠ i0 → j ≠ i1 → j ≠ ik → τ0k1 j = j := fun j h0 h1 hk => by
    simp [τ0k1, Equiv.swap_apply_of_ne_of_ne h0 hk, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hset1 : ({ik, i0, i1} : Finset (Fin n)) = {i0, i1, ik} := by ext x; simp; tauto
  have hset2 : ({ik, i1, i0} : Finset (Fin n)) = {i0, i1, ik} := by ext x; simp; tauto
  have hi0_mem : i0 ∈ ({i0, i1, ik} : Finset (Fin n)) := by simp
  have hi1_mem : i1 ∈ ({i0, i1, ik} : Finset (Fin n)) := by simp
  have hik_mem : ik ∈ ({i0, i1, ik} : Finset (Fin n)) := by simp
  have h0k_notMem : finProdFinEquiv (i0, ik) ∉ diagPairSet n :=
    hessSubIndex_notMem_diagPairSet hn (k, 0)
  have h1k_notMem : finProdFinEquiv (i1, ik) ∉ diagPairSet n :=
    hessSubIndex_notMem_diagPairSet hn (k, 1)
  have hk0_notMem : finProdFinEquiv (ik, i0) ∉ diagPairSet n :=
    hessSubIndex_notMem_diagPairSet hn (k, 2)
  have hk1_notMem : finProdFinEquiv (ik, i1) ∉ diagPairSet n :=
    hessSubIndex_notMem_diagPairSet hn (k, 3)
  fin_cases t₁ <;> fin_cases t₂
  all_goals try (exfalso; revert hle; decide)
  · change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i0, ik)) (finProdFinEquiv (i0, ik)) = 0
    rw [hessian_boolSumDiagDet_entry K hn _ _ h0k_notMem h0k_notMem]; simp
  · change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i0, ik)) (finProdFinEquiv (i1, ik)) = 0
    rw [hessian_boolSumDiagDet_entry K hn _ _ h0k_notMem h1k_notMem]; simp
  · -- (0, 2): a = (i0, ik), b = (ik, i0), perm = τ0k
    change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i0, ik)) (finProdFinEquiv (ik, i0)) = -1
    rw [hessian_boolSumDiagDet_entry K hn _ _ h0k_notMem hk0_notMem,
      sum_perm_three_support K hn k i0 ik ik i0 i1 τ0k 0 h0k.symm h0k h1k h01.symm
        hi0_mem hik_mem hik_mem hi0_mem hset1
        (Equiv.swap_apply_right i0 ik) (Equiv.swap_apply_left i0 ik) hτ0k_fix,
      sum_perm_three_support K hn k i0 ik ik i0 i1 τ0k 1 h0k.symm h0k h1k h01.symm
        hi0_mem hik_mem hik_mem hi0_mem hset1
        (Equiv.swap_apply_right i0 ik) (Equiv.swap_apply_left i0 ik) hτ0k_fix]
    have hτ : τ0k i1 = i1 := Equiv.swap_apply_of_ne_of_ne h01.symm h1k
    simp [τ0k, Equiv.Perm.sign_swap h0k, hτ, detZeroSubstEntry, i1]
  · -- (0, 3): a = (i0, ik), b = (ik, i1), perm = τ01k
    change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i0, ik)) (finProdFinEquiv (ik, i1)) = 2
    have h1 : τ01k ik = i0 := by simp [τ01k, Equiv.swap_apply_of_ne_of_ne h0k.symm h1k.symm]
    have h2' : τ01k i1 = ik := by simp [τ01k]
    have h3 : τ01k i0 = i1 := by simp [τ01k, Equiv.swap_apply_of_ne_of_ne h01.symm h1k]
    rw [hessian_boolSumDiagDet_entry K hn _ _ h0k_notMem hk1_notMem,
      sum_perm_three_support K hn k i0 ik ik i1 i0 τ01k 0 h1k.symm h0k h0k h01
        hi0_mem hik_mem hik_mem hi1_mem hset2 h1 h2' hτ01k_fix,
      sum_perm_three_support K hn k i0 ik ik i1 i0 τ01k 1 h1k.symm h0k h0k h01
        hi0_mem hik_mem hik_mem hi1_mem hset2 h1 h2' hτ01k_fix]
    simp [τ01k, map_mul, Equiv.Perm.sign_swap h0k, Equiv.Perm.sign_swap h01, h3,
      detZeroSubstEntry, detZeroEntry, i0, i1]
    ring
  · change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i1, ik)) (finProdFinEquiv (i1, ik)) = 0
    rw [hessian_boolSumDiagDet_entry K hn _ _ h1k_notMem h1k_notMem]; simp
  · -- (1, 2): a = (i1, ik), b = (ik, i0), perm = τ0k1
    change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i1, ik)) (finProdFinEquiv (ik, i0)) = 1
    have h1 : τ0k1 ik = i1 := by simp [τ0k1]
    have h2' : τ0k1 i0 = ik := by simp [τ0k1, Equiv.swap_apply_of_ne_of_ne h0k.symm h1k.symm]
    have h3 : τ0k1 i1 = i0 := by simp [τ0k1, Equiv.swap_apply_of_ne_of_ne h01.symm h1k]
    rw [hessian_boolSumDiagDet_entry K hn _ _ h1k_notMem hk0_notMem,
      sum_perm_three_support K hn k i1 ik ik i0 i1 τ0k1 0 h0k.symm h1k h1k h01.symm
        hi1_mem hik_mem hik_mem hi0_mem hset1 h1 h2' hτ0k1_fix,
      sum_perm_three_support K hn k i1 ik ik i0 i1 τ0k1 1 h0k.symm h1k h1k h01.symm
        hi1_mem hik_mem hik_mem hi0_mem hset1 h1 h2' hτ0k1_fix]
    simp only [τ0k1, map_mul, Equiv.Perm.sign_swap h0k, Equiv.Perm.sign_swap h01, h3,
      detZeroSubstEntry, detZeroEntry, i0, i1, Units.val_one, mul_neg, neg_neg, mul_one,
      Int.cast_one, one_mul, one_ne_zero, zero_ne_one, and_self, and_false, false_and, or_self,
      ↓reduceIte]
    field_simp [h2]
    ring
  · -- (1, 3): a = (i1, ik), b = (ik, i1), perm = τ1k
    change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (i1, ik)) (finProdFinEquiv (ik, i1)) = -1
    rw [hessian_boolSumDiagDet_entry K hn _ _ h1k_notMem hk1_notMem,
      sum_perm_three_support K hn k i1 ik ik i1 i0 τ1k 0 h1k.symm h1k h0k h01
        hi1_mem hik_mem hik_mem hi1_mem hset2
        (Equiv.swap_apply_right i1 ik) (Equiv.swap_apply_left i1 ik) hτ1k_fix,
      sum_perm_three_support K hn k i1 ik ik i1 i0 τ1k 1 h1k.symm h1k h0k h01
        hi1_mem hik_mem hik_mem hi1_mem hset2
        (Equiv.swap_apply_right i1 ik) (Equiv.swap_apply_left i1 ik) hτ1k_fix]
    have hτ : τ1k i0 = i0 := Equiv.swap_apply_of_ne_of_ne h01 h0k
    simp [τ1k, Equiv.Perm.sign_swap h1k, hτ, detZeroSubstEntry, i0]
  · change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (ik, i0)) (finProdFinEquiv (ik, i0)) = 0
    rw [hessian_boolSumDiagDet_entry K hn _ _ hk0_notMem hk0_notMem]; simp
  · -- (2, 3): same row `ik`, distinct columns `i0 ≠ i1`, impossible for a permutation
    change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (ik, i0)) (finProdFinEquiv (ik, i1)) = 0
    rw [hessian_boolSumDiagDet_entry K hn _ _ hk0_notMem hk1_notMem]
    have hz (val : K) :
        (∑ σ : Equiv.Perm (Fin n),
          if i0 ≠ i1 ∧ σ i0 = ik ∧ σ i1 = ik then
            ((Equiv.Perm.sign σ : ℤ) : K) *
              ∏ j ∈ (univ.erase i1).erase i0, detZeroSubstEntry K n val (σ j) j
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h
      · exact absurd (σ.injective (h.2.1.trans h.2.2.symm)) h.1
      · rfl
    rw [hz 0, hz 1, add_zero]
  · change hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (ik, i1)) (finProdFinEquiv (ik, i1)) = 0
    rw [hessian_boolSumDiagDet_entry K hn _ _ hk1_notMem hk1_notMem]; simp

private theorem hessian_boolSumDiagDet_submatrix_eq (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (p q : Fin (n - 2) × Fin 4) :
    hessian (detZeroPoint K n) (boolSumDiagDet K n)
      (finProdFinEquiv (hessSubIndex hn p)) (finProdFinEquiv (hessSubIndex hn q)) =
      if p.1 = q.1 then hessBlock4 K p.2 q.2 else 0 := by
  rcases p with ⟨k₁, t₁⟩
  rcases q with ⟨k₂, t₂⟩
  by_cases hkk : k₁ = k₂
  · subst hkk
    simp only [↓reduceIte]
    rcases le_total t₁ t₂ with hle | hle
    · exact hessian_boolSumDiagDet_diag_upper K h2 hn k₁ t₁ t₂ hle
    · rw [hessian_symm, hessian_boolSumDiagDet_diag_upper K h2 hn k₁ t₂ t₁ hle]
      fin_cases t₁ <;> fin_cases t₂ <;> simp [hessBlock4]
  · simp only [hkk, ↓reduceIte]
    exact hessian_boolSumDiagDet_offDiag K hn hkk t₁ t₂

/-- The `4(n - 2) × 4(n - 2)` submatrix `G` of `H_f(A)` has an explicit inverse, hence
nonzero determinant and full rank `4(n - 2)`. -/
theorem isUnit_submatrix_hessian_boolSumDiagDet (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    IsUnit (((hessian (detZeroPoint K n) (boolSumDiagDet K n)).submatrix
      (fun p => finProdFinEquiv (hessSubIndex hn p))
      (fun p => finProdFinEquiv (hessSubIndex hn p))).det) := by
  let G := (hessian (detZeroPoint K n) (boolSumDiagDet K n)).submatrix
    (fun p => finProdFinEquiv (hessSubIndex hn p))
    (fun p => finProdFinEquiv (hessSubIndex hn p))
  let GInv : Matrix (Fin (n - 2) × Fin 4) (Fin (n - 2) × Fin 4) K :=
    Matrix.of fun p q => if p.1 = q.1 then hessBlock4Inv K p.2 q.2 else 0
  have hmul : G * GInv = 1 := by
    ext ⟨k₁, t₁⟩ ⟨k₂, t₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hG (p q : Fin (n - 2) × Fin 4) :
        G p q = if p.1 = q.1 then hessBlock4 K p.2 q.2 else 0 :=
      hessian_boolSumDiagDet_submatrix_eq K h2 hn p q
    simp only [hG, GInv, Matrix.of_apply]
    by_cases hkk : k₁ = k₂
    · subst hkk
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte]
        have h := congrFun (congrFun (hessBlock4_mul_inv K) t₁) t₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h; exact absurd (mem_univ k₁) h
    · rw [Matrix.one_apply_ne (fun h => hkk (congrArg Prod.fst h))]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : k₁ = k
      · subst h1; simp [hkk]
      · simp [h1]
  have hdet : G.det * GInv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.2 ⟨GInv.det, hdet⟩

/-- **Claim 6 (`clm:1`, `boolean_sum.tex:490-588`)**:
`rank(H_f|_{X=A}) ≥ 4(n - 2)` for `f = Σ_{x_{1,1}, x_{2,2}} det_n` over any field with `2 ≠ 0`. -/
theorem rank_hessian_boolSumDiagDet_ge (h2 : (2 : K) ≠ 0) (n : ℕ) :
    4 * (n - 2) ≤ (hessian (detZeroPoint K n) (boolSumDiagDet K n)).rank := by
  by_cases hn : 2 ≤ n
  · let fIdx : Fin (n - 2) × Fin 4 → Fin (n * n) := fun p => finProdFinEquiv (hessSubIndex hn p)
    let P : Matrix (Fin (n - 2) × Fin 4) (Fin (n * n)) K :=
      Matrix.of fun p j => if fIdx p = j then 1 else 0
    let H := hessian (detZeroPoint K n) (boolSumDiagDet K n)
    have hsub : H.submatrix fIdx fIdx = P * H * Pᵀ := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P,
        Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hunit : IsUnit (H.submatrix fIdx fIdx).det :=
      isUnit_submatrix_hessian_boolSumDiagDet K h2 hn
    have hrank_sub : (H.submatrix fIdx fIdx).rank = 4 * (n - 2) := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hunit),
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    calc 4 * (n - 2)
        = (H.submatrix fIdx fIdx).rank := hrank_sub.symm
      _ = (P * H * Pᵀ).rank := by rw [hsub]
      _ ≤ (P * H).rank := Matrix.rank_mul_le_left _ _
      _ ≤ H.rank := Matrix.rank_mul_le_right _ _
  · have : n - 2 = 0 := by omega
    simp [this]

/-- **Claim 3 (`clm:det`, `boolean_sum.tex:414-419`)**:
for every `n : ℕ`, `dc(Σ_{x_{1,1}, x_{2,2}} det_n) ≥ 2(n - 2)`. -/
theorem scaledDetComplexity_boolSumDiagDet_ge (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ((2 * (n - 2) : ℕ) : ℕ∞) ≤ scaledDetComplexity (boolSumDiagDet K n) := by
  by_cases hn : 2 ≤ n
  · rw [le_scaledDetComplexity_iff]
    intro k hk
    have h1 := rank_hessian_boolSumDiagDet_ge K h2 n
    have h2' := rank_hessian_le_two_mul_of_isScaledProjection_det hk
      (eval_boolSumDiagDet_detZeroPoint K h2 hn)
    exact_mod_cast (show 2 * (n - 2) ≤ k by omega)
  · have : n - 2 = 0 := by omega
    simp [this]

/-- `Cslib` unscaled `determinantalComplexity` version of Claim 3 (`clm:det`). -/
theorem determinantalComplexity_boolSumDiagDet_ge (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ((2 * (n - 2) : ℕ) : ℕ∞) ≤ determinantalComplexity (boolSumDiagDet K n) := by
  by_cases hn : 2 ≤ n
  · rw [le_determinantalComplexity_iff]
    intro k hk
    obtain ⟨A, hA, hdet⟩ := hk
    have h1 := rank_hessian_boolSumDiagDet_ge K h2 n
    have h2' := Matrix.rank_hessian_det_le A hA
      (hdet.symm ▸ eval_boolSumDiagDet_detZeroPoint K h2 hn)
    rw [hdet, Fintype.card_fin] at h2'
    exact_mod_cast (show 2 * (n - 2) ≤ k by omega)
  · have : n - 2 = 0 := by omega
    simp [this]

/-- **Theorem 3 (determinant part, `thm:alpha_two`, `boolean_sum.tex:319`)**:
`α_det(2) = ∞` over every field of characteristic not two. -/
theorem boolSumCost_det_two_eq_top (h2 : (2 : K) ≠ 0) :
    boolSumCost (detFamily K) 2 = ⊤ := by
  rw [boolSumCost_eq_top_iff]
  intro k hk
  have hproj := (hk (k + 5) (diagPairSet (k + 5)) (card_diagPairSet_le_two _)).isScaledProjection
  have hle : scaledDetComplexity (boolSumDiagDet K (k + 5)) ≤ ((k + 5 + k : ℕ) : ℕ∞) :=
    scaledDetComplexity_le hproj
  have hge := scaledDetComplexity_boolSumDiagDet_ge K h2 (k + 5)
  have hlt : ((2 * (k + 5 - 2) : ℕ) : ℕ∞) ≤ ((k + 5 + k : ℕ) : ℕ∞) := hge.trans hle
  have hnat : 2 * (k + 5 - 2) ≤ k + 5 + k := by exact_mod_cast hlt
  omega

end DetBooleanSum

end Papers.arxiv_2502_02442
