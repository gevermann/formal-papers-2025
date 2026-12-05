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

public import Papers.arxiv_2503_22633.TensorK

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.PolytopeProps

/-!
# Rank-1 Restriction and Polytope Reduction for Iterated Matrix Multiplication

This module formalizes Section 4.1 of `arXiv:2503.22633`:
- `lemma_rank_1_restriction_of_MM_restriction` (Lemma 4.1): any restriction of `M_n^{k+1}` whose
  last-mode matrix has rank `1` factors as `S ⊗ w` with `M_n^k ≥ S`;
- `lemma_IMM_polytope_reduction` (Lemma 4.2): for `k ≥ 2` and `n ≥ 1`,
  `{q ∈ Δ(M_n^{k+1}) | q_k = e₁} = Δ(M_n^k) × {e₁}`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-! ### Rank-1 Last-Mode Restriction of Iterated Matrix Multiplication (Lemma 4.1) -/

private def snocConst {k d : ℕ} (y : Fin k → Fin d) (a : Fin d) : Fin (k + 1) → Fin d :=
  @Fin.snoc k (fun _ => Fin d) y a

private theorem rank_le_one_iff_exists_outer {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    M.rank ≤ 1 ↔ ∃ (w : Fin m → ℂ) (u : Fin n → ℂ), M = Matrix.of fun i j => w i * u j := by
  constructor
  · intro hr
    let C : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range M.col)
    have hC_fin : Module.finrank ℂ C ≤ 1 := by rwa [← Matrix.rank_eq_finrank_span_cols]
    by_cases hC0 : Module.finrank ℂ C = 0
    · have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hC0
      refine ⟨0, 0, ?_⟩
      ext i j
      have hmem : M.col j ∈ C := Submodule.subset_span ⟨j, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      simpa using congr_fun hmem i
    · have hC1 : Module.finrank ℂ C = 1 := by omega
      let bC := Module.finBasisOfFinrankEq ℂ C hC1
      let w : Fin m → ℂ := (bC 0 : Fin m → ℂ)
      let u : Fin n → ℂ := fun j => bC.repr ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩ 0
      refine ⟨w, u, ?_⟩
      ext i j
      have hrepr := congrArg (fun v : C => (v : Fin m → ℂ) i)
        (bC.sum_repr ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩).symm
      simpa [w, u, Matrix.col_apply, mul_comm] using hrepr
  · rintro ⟨w, u, rfl⟩
    let C : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ {w}
    have hsub : Submodule.span ℂ (Set.range (Matrix.of fun i j => w i * u j).col) ≤ C := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [show (Matrix.of fun i j => w i * u j).col j = u j • w by
        ext i; simp [mul_comm]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have _ : Module.Finite ℂ C := Module.Finite.span_of_finite ℂ (Set.finite_singleton w)
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (R := ℂ) ({w} : Set _)).trans
      (by simp))

/-- Factoring out a rank-1 last-mode restriction `As (Fin.last k) = w u^*` from `M_n^{k+1}`. -/
private theorem outer_restriction_of_MM_restriction {k n : ℕ} (hk : 2 ≤ k)
    {dims : Fin (k + 1) → ℕ}
    (As : ∀ m : Fin (k + 1), Matrix (Fin (dims m)) (Fin (n * n)) ℂ)
    (w : Fin (dims (Fin.last k)) → ℂ) (u : Fin (n * n) → ℂ)
    (hlast : As (Fin.last k) = Matrix.of fun i j => w i * u j) :
    ∃ (S : TensorK (fun ℓ : Fin k => dims ℓ.castSucc)),
      RestrictsToK (iterMatmulTensorK k n) S ∧
      mapK As (iterMatmulTensorK (k + 1) n) = tensorWithVecK S w := by
  let U : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := Matrix.of fun p q =>
    if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then
      u (finProdFinEquiv ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm q).2))
    else 0
  let lastK : Fin k := ⟨k - 1, by omega⟩
  let Bs : ∀ ℓ : Fin k, Matrix (Fin (dims ℓ.castSucc)) (Fin (n * n)) ℂ := fun ℓ =>
    if ℓ = lastK then As ℓ.castSucc * U else As ℓ.castSucc
  refine ⟨mapK Bs (iterMatmulTensorK k n), ⟨Bs, rfl⟩, ?_⟩
  ext x'
  simp only [mapK_apply, tensorWithVecK_apply, iterMatmulTensorK_apply]
  let splitX : (Fin (k + 1) → Fin (n * n)) ≃
      ((Fin k → Fin (n * n)) × Fin (n * n)) :=
    { toFun := fun x => (fun ℓ => x ℓ.castSucc, x (Fin.last k))
      invFun := fun p => snocConst p.1 p.2
      left_inv := fun x => funext fun ℓ => Fin.lastCases (by simp [snocConst])
        (fun j => by simp [snocConst]) ℓ
      right_inv := fun p => Prod.ext (funext fun ℓ => by simp [snocConst])
        (by simp [snocConst]) }
  have hsplit_sum :
      (∑ x : (Fin (k + 1) → Fin (n * n)),
        (∏ m : Fin (k + 1), As m (x' m) (x m)) *
          (if ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
           then (1 : ℂ) else 0)) =
      ∑ x : (Fin k → Fin (n * n)), ∑ xL : Fin (n * n),
        (∏ m : Fin (k + 1), As m (x' m) (splitX.symm (x, xL) m)) *
          (if ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (splitX.symm (x, xL) ℓ)).2 =
              (finProdFinEquiv.symm (splitX.symm (x, xL) hnext)).1
           then (1 : ℂ) else 0) := by
    trans ∑ p : (Fin k → Fin (n * n)) × Fin (n * n),
        (∏ m : Fin (k + 1), As m (x' m) (splitX.symm p m)) *
          (if ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (splitX.symm p ℓ)).2 =
              (finProdFinEquiv.symm (splitX.symm p hnext)).1
           then (1 : ℂ) else 0)
    · refine Fintype.sum_equiv splitX _ _ fun x => ?_
      exact congrArg (fun z : Fin (k + 1) → Fin (n * n) =>
        (∏ m : Fin (k + 1), As m (x' m) (z m)) *
          (if ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (z ℓ)).2 = (finProdFinEquiv.symm (z hnext)).1
           then (1 : ℂ) else 0)) (splitX.left_inv x).symm
    · exact Fintype.sum_prod_type _
  change (∑ x : (Fin (k + 1) → Fin (n * n)),
    (∏ m : Fin (k + 1), As m (x' m) (x m)) *
      (if ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
        (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
       then (1 : ℂ) else 0)) = _
  rw [hsplit_sum]
  have hLHS :
      (∑ x : (Fin k → Fin (n * n)), ∑ xL : Fin (n * n),
        (∏ m : Fin (k + 1), As m (x' m) (splitX.symm (x, xL) m)) *
          (if ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (splitX.symm (x, xL) ℓ)).2 =
              (finProdFinEquiv.symm (splitX.symm (x, xL) hnext)).1
           then (1 : ℂ) else 0)) =
      ∑ x : (Fin k → Fin (n * n)),
        (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (x ℓ)) *
          u (finProdFinEquiv ((finProdFinEquiv.symm (x lastK)).2,
            (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1)) *
          w (x' (Fin.last k)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            ℓ ≠ lastK →
            (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
           then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    let xL₀ := finProdFinEquiv ((finProdFinEquiv.symm (x lastK)).2,
      (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1)
    by_cases hc : ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
        (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
    · rw [Finset.sum_eq_single xL₀]
      · have hs_cast : ∀ (y : Fin (n * n)) (ℓ : Fin k),
            splitX.symm (x, y) ℓ.castSucc = x ℓ := fun y ℓ => by simp [splitX, snocConst]
        have hs_last : ∀ y : Fin (n * n),
            splitX.symm (x, y) (Fin.last k) = y := fun y => by simp [splitX, snocConst]
        have hcond : ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (splitX.symm (x, xL₀) ℓ)).2 =
              (finProdFinEquiv.symm (splitX.symm (x, xL₀) hnext)).1 := by
          intro ℓ hnext hn
          by_cases hℓ_last : ℓ = Fin.last k
          · subst hℓ_last
            have hn0 : hnext = (⟨0, by omega⟩ : Fin k).castSucc := Fin.ext (by
              rw [hn, Fin.val_last, Nat.mod_self]; rfl)
            rw [hn0, hs_last, hs_cast]
            exact congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
              ((finProdFinEquiv.symm (x lastK)).2, (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1))
          · obtain ⟨ℓ', rfl⟩ := Fin.exists_castSucc_eq.mpr hℓ_last
            by_cases hℓ' : ℓ' = lastK
            · subst hℓ'
              have hnext_last : hnext = Fin.last k := Fin.ext (by
                have hlt : k - 1 + 1 < k + 1 := by omega
                rw [hn, Fin.val_last, Fin.val_castSucc, show lastK.1 = k - 1 from rfl,
                  Nat.mod_eq_of_lt hlt]
                omega)
              rw [hnext_last, hs_cast, hs_last]
              exact (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
                ((finProdFinEquiv.symm (x lastK)).2,
                  (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1))).symm
            · have hn_lt : ℓ'.1 + 1 < k := by
                have h1 : ℓ'.1 < k := ℓ'.isLt
                have h2 : ℓ'.1 ≠ k - 1 := fun h => hℓ' (Fin.ext h)
                omega
              have hnext_not : hnext ≠ Fin.last k := fun h => by
                have := hn
                rw [h, Fin.val_last, Fin.val_castSucc, Nat.mod_eq_of_lt (by omega)] at this
                omega
              obtain ⟨hn', rfl⟩ := Fin.exists_castSucc_eq.mpr hnext_not
              have hn'_eq : hn'.1 = (ℓ'.1 + 1) % k := by
                rw [Nat.mod_eq_of_lt hn_lt]
                have := hn
                rw [Fin.val_castSucc, Fin.val_castSucc,
                  Nat.mod_eq_of_lt (by omega : ℓ'.1 + 1 < k + 1)] at this
                exact this
              rw [hs_cast, hs_cast]
              exact hc ℓ' hn' hn'_eq hℓ'
        simp only [hs_cast, hs_last, hlast, Matrix.of_apply, Fin.prod_univ_castSucc]
        split_ifs
        simp only [mul_one]
        ring
      · intro xL _ hxL
        have hs_cast : ∀ ℓ : Fin k, splitX.symm (x, xL) ℓ.castSucc = x ℓ := fun ℓ => by
          simp [splitX, snocConst]
        have hs_last : splitX.symm (x, xL) (Fin.last k) = xL := by simp [splitX, snocConst]
        have hneg : ¬ ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
            (finProdFinEquiv.symm (splitX.symm (x, xL) ℓ)).2 =
              (finProdFinEquiv.symm (splitX.symm (x, xL) hnext)).1 := by
          intro h
          have h1 := h lastK.castSucc (Fin.last k) (by
            have hlt : k - 1 + 1 < k + 1 := by omega
            rw [Fin.val_last, Fin.val_castSucc, show lastK.1 = k - 1 from rfl,
              Nat.mod_eq_of_lt hlt]; omega)
          have h2 := h (Fin.last k) (⟨0, by omega⟩ : Fin k).castSucc (by
            rw [Fin.val_last, Fin.val_castSucc, Fin.val_mk, Nat.mod_self])
          rw [hs_cast, hs_last] at h1
          rw [hs_last, hs_cast] at h2
          have hxL0 : finProdFinEquiv.symm xL₀ =
              ((finProdFinEquiv.symm (x lastK)).2, (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1) :=
            Equiv.symm_apply_apply _ _
          exact hxL (finProdFinEquiv.symm.injective
            (hxL0 ▸ Prod.ext h1.symm h2))
        simp only [hneg, ↓reduceIte, mul_zero]
      · simp
    · simp only [hc, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun xL _ => ?_
      have hs_cast : ∀ ℓ : Fin k, splitX.symm (x, xL) ℓ.castSucc = x ℓ := fun ℓ => by
        simp [splitX, snocConst]
      have hneg : ¬ ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
          (finProdFinEquiv.symm (splitX.symm (x, xL) ℓ)).2 =
            (finProdFinEquiv.symm (splitX.symm (x, xL) hnext)).1 := by
        intro h
        apply hc
        intro ℓ hn hn_eq hne
        have hn_lt : ℓ.1 + 1 < k := by
          have h1 : ℓ.1 < k := ℓ.isLt
          have h2 : ℓ.1 ≠ k - 1 := fun h' => hne (Fin.ext h')
          omega
        have h' := h ℓ.castSucc hn.castSucc (by
          rw [Fin.val_castSucc, Fin.val_castSucc, Nat.mod_eq_of_lt (by omega : ℓ.1 + 1 < k + 1)]
          rw [Nat.mod_eq_of_lt hn_lt] at hn_eq
          exact hn_eq)
        rw [hs_cast, hs_cast] at h'
        exact h'
      simp only [hneg, ↓reduceIte, mul_zero]
  rw [hLHS]
  let splitLast : (Fin k → Fin (n * n)) ≃
      ((∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)) × Fin (n * n)) :=
    { toFun := fun x => (fun ℓ => x ℓ.1, x lastK)
      invFun := fun p ℓ => if h : ℓ = lastK then p.2 else p.1 ⟨ℓ, h⟩
      left_inv := fun x => funext fun ℓ => by by_cases h : ℓ = lastK <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun ℓ => by simp [ℓ.2]) (by simp) }
  have hsp_last : ∀ (rest : ∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)) (y : Fin (n * n)),
      splitLast.symm (rest, y) lastK = y := fun rest y => by dsimp [splitLast]; simp
  have hsp_ne : ∀ (rest : ∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)) (y : Fin (n * n))
      {ℓ : Fin k} (h : ℓ ≠ lastK), splitLast.symm (rest, y) ℓ = rest ⟨ℓ, h⟩ :=
    fun rest y {ℓ} h => by dsimp [splitLast]; simp [h]
  have hsplitL :
      (∑ x : (Fin k → Fin (n * n)),
        (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (x ℓ)) *
          u (finProdFinEquiv ((finProdFinEquiv.symm (x lastK)).2,
            (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1)) *
          w (x' (Fin.last k)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
            (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
           then (1 : ℂ) else 0)) =
      ∑ rest : (∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)), ∑ xL : Fin (n * n),
        (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, xL) ℓ)) *
          u (finProdFinEquiv ((finProdFinEquiv.symm (splitLast.symm (rest, xL) lastK)).2,
            (finProdFinEquiv.symm (splitLast.symm (rest, xL) ⟨0, by omega⟩)).1)) *
          w (x' (Fin.last k)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
            (finProdFinEquiv.symm (splitLast.symm (rest, xL) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, xL) hnext)).1
           then (1 : ℂ) else 0) := by
    trans ∑ p : (∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)) × Fin (n * n),
        (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm p ℓ)) *
          u (finProdFinEquiv ((finProdFinEquiv.symm (splitLast.symm p lastK)).2,
            (finProdFinEquiv.symm (splitLast.symm p ⟨0, by omega⟩)).1)) *
          w (x' (Fin.last k)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
            (finProdFinEquiv.symm (splitLast.symm p ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm p hnext)).1
           then (1 : ℂ) else 0)
    · refine Fintype.sum_equiv splitLast _ _ fun x => ?_
      exact congrArg (fun z : Fin k → Fin (n * n) =>
        (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (z ℓ)) *
          u (finProdFinEquiv ((finProdFinEquiv.symm (z lastK)).2,
            (finProdFinEquiv.symm (z ⟨0, by omega⟩)).1)) *
          w (x' (Fin.last k)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
            (finProdFinEquiv.symm (z ℓ)).2 = (finProdFinEquiv.symm (z hnext)).1
           then (1 : ℂ) else 0)) (splitLast.left_inv x).symm
    · exact Fintype.sum_prod_type _
  have hsplitR :
      (∑ x : (Fin k → Fin (n * n)),
        (∏ ℓ : Fin k, Bs ℓ (x' ℓ.castSucc) (x ℓ)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
           then (1 : ℂ) else 0)) * w (x' (Fin.last k)) =
      ∑ rest : (∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)), ∑ yL : Fin (n * n),
        (∏ ℓ : Fin k, Bs ℓ (x' ℓ.castSucc) (splitLast.symm (rest, yL) ℓ)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (splitLast.symm (rest, yL) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, yL) hnext)).1
           then (1 : ℂ) else 0) *
          w (x' (Fin.last k)) := by
    rw [Finset.sum_mul]
    trans ∑ p : (∀ ℓ : {ℓ : Fin k // ℓ ≠ lastK}, Fin (n * n)) × Fin (n * n),
        (∏ ℓ : Fin k, Bs ℓ (x' ℓ.castSucc) (splitLast.symm p ℓ)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (splitLast.symm p ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm p hnext)).1
           then (1 : ℂ) else 0) *
          w (x' (Fin.last k))
    · refine Fintype.sum_equiv splitLast _ _ fun x => ?_
      exact congrArg (fun z : Fin k → Fin (n * n) =>
        (∏ ℓ : Fin k, Bs ℓ (x' ℓ.castSucc) (z ℓ)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (z ℓ)).2 = (finProdFinEquiv.symm (z hnext)).1
           then (1 : ℂ) else 0) *
          w (x' (Fin.last k))) (splitLast.left_inv x).symm
    · exact Fintype.sum_prod_type _
  change (∑ x : (Fin k → Fin (n * n)), _) =
    (∑ x : (∀ m : Fin k, Fin ((fun _ : Fin k => n * n) m)), _) * w (x' (Fin.last k))
  rw [hsplitL, hsplitR]
  refine Finset.sum_congr rfl fun rest _ => ?_
  have h0_ne : (⟨0, by omega⟩ : Fin k) ≠ lastK := fun h => by
    have := congrArg Fin.val h; dsimp [lastK] at this; omega
  let predLast : Fin k := ⟨k - 2, by omega⟩
  have hp_ne : predLast ≠ lastK := fun h => by
    have := congrArg Fin.val h; dsimp [predLast, lastK] at this; omega
  let dummyL : Fin (n * n) := rest ⟨predLast, hp_ne⟩
  let iPrev := (finProdFinEquiv.symm (rest ⟨predLast, hp_ne⟩)).2
  let jNext := (finProdFinEquiv.symm (rest ⟨⟨0, by omega⟩, h0_ne⟩)).1
  let P_rest : Prop :=
    ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK → ℓ ≠ predLast →
      (finProdFinEquiv.symm (splitLast.symm (rest, dummyL) ℓ)).2 =
        (finProdFinEquiv.symm (splitLast.symm (rest, dummyL) hnext)).1
  have hL_term :
      (∑ xL : Fin (n * n),
        (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, xL) ℓ)) *
          u (finProdFinEquiv ((finProdFinEquiv.symm (splitLast.symm (rest, xL) lastK)).2,
            (finProdFinEquiv.symm (splitLast.symm (rest, xL) ⟨0, by omega⟩)).1)) *
          w (x' (Fin.last k)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
            (finProdFinEquiv.symm (splitLast.symm (rest, xL) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, xL) hnext)).1
           then (1 : ℂ) else 0)) =
      (∏ ℓ ∈ Finset.univ.erase lastK,
          As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, dummyL) ℓ)) *
        (∑ j_m : Fin n,
          As lastK.castSucc (x' lastK.castSucc) (finProdFinEquiv (iPrev, j_m)) *
            u (finProdFinEquiv (j_m, jNext))) *
        w (x' (Fin.last k)) * (if P_rest then (1 : ℂ) else 0) := by
    by_cases hPr : P_rest
    · simp only [hPr, ↓reduceIte, mul_one]
      have hsplit_pair : ∀ xL : Fin (n * n),
          (∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
            (finProdFinEquiv.symm (splitLast.symm (rest, xL) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, xL) hnext)).1) ↔
          (finProdFinEquiv.symm xL).1 = iPrev := by
        intro xL
        constructor
        · intro h
          have hpl := h predLast lastK (by
            simp [predLast, lastK, Nat.mod_eq_of_lt (by omega : k - 2 + 1 < k)]; omega) hp_ne
          rw [hsp_ne _ _ hp_ne, hsp_last] at hpl
          exact hpl.symm
        · intro hi ℓ hnext hn hne_last
          by_cases hℓ_pred : ℓ = predLast
          · subst hℓ_pred
            have hnext_last : hnext = lastK := Fin.ext (by
              rw [hn, show predLast.1 = k - 2 from rfl,
                Nat.mod_eq_of_lt (by omega : k - 2 + 1 < k)]
              simp [lastK]; omega)
            rw [hnext_last, hsp_ne _ _ hp_ne, hsp_last]
            exact hi.symm
          · have hnext_ne : hnext ≠ lastK := fun h => hℓ_pred (Fin.ext (by
              have hlt : ℓ.1 + 1 < k := by
                have h1 : ℓ.1 < k := ℓ.isLt
                have h2 : ℓ.1 ≠ k - 1 := fun hd => hne_last (Fin.ext hd)
                omega
              rw [h, Fin.val_mk, Nat.mod_eq_of_lt hlt] at hn
              exact show ℓ.1 = k - 2 by omega))
            rw [hsp_ne _ _ hne_last, hsp_ne _ _ hnext_ne, ← hsp_ne rest dummyL hne_last,
              ← hsp_ne rest dummyL hnext_ne]
            exact hPr ℓ hnext hn hne_last hℓ_pred
      have hsum_pair :
          (∑ xL : Fin (n * n),
            (∏ ℓ : Fin k, As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, xL) ℓ)) *
              u (finProdFinEquiv ((finProdFinEquiv.symm (splitLast.symm (rest, xL) lastK)).2,
                (finProdFinEquiv.symm (splitLast.symm (rest, xL) ⟨0, by omega⟩)).1)) *
              w (x' (Fin.last k)) *
              (if (finProdFinEquiv.symm xL).1 = iPrev then (1 : ℂ) else 0)) =
          (∏ ℓ ∈ Finset.univ.erase lastK,
              As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, dummyL) ℓ)) *
            (∑ j_m : Fin n,
              As lastK.castSucc (x' lastK.castSucc) (finProdFinEquiv (iPrev, j_m)) *
                u (finProdFinEquiv (j_m, jNext))) *
            w (x' (Fin.last k)) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single iPrev]
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j_m _ => ?_
          simp only [↓reduceIte, mul_one]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun ℓ => As ℓ.castSucc (x' ℓ.castSucc)
              (splitLast.symm (rest, finProdFinEquiv (iPrev, j_m)) ℓ))
            (Finset.mem_univ lastK)]
          have hprod_rest :
              (∏ ℓ ∈ Finset.univ.erase lastK,
                As ℓ.castSucc (x' ℓ.castSucc)
                  (splitLast.symm (rest, finProdFinEquiv (iPrev, j_m)) ℓ)) =
              ∏ ℓ ∈ Finset.univ.erase lastK,
                As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, dummyL) ℓ) := by
            refine Finset.prod_congr rfl fun ℓ hℓ => ?_
            have hne : ℓ ≠ lastK := Finset.ne_of_mem_erase hℓ
            rw [hsp_ne _ _ hne, hsp_ne _ _ hne]
          rw [hprod_rest, hsp_last, hsp_ne _ _ h0_ne, Equiv.symm_apply_apply]
          dsimp only [jNext]
          ring
        · intro i _ hi
          exact Finset.sum_eq_zero fun j_m _ => by simp [hi]
        · simp
      rw [← hsum_pair]
      refine Finset.sum_congr rfl fun xL _ => ?_
      simp only [hsplit_pair xL]
    · simp only [hPr, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun xL _ => ?_
      have hneg : ¬ ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k → ℓ ≠ lastK →
          (finProdFinEquiv.symm (splitLast.symm (rest, xL) ℓ)).2 =
            (finProdFinEquiv.symm (splitLast.symm (rest, xL) hnext)).1 := by
        intro h
        apply hPr
        intro ℓ hnext hn hne_last hne_pred
        have hnext_ne : hnext ≠ lastK := fun h' => hne_pred (Fin.ext (by
          have hlt : ℓ.1 + 1 < k := by
            have h1 : ℓ.1 < k := ℓ.isLt
            have h2 : ℓ.1 ≠ k - 1 := fun hd => hne_last (Fin.ext hd)
            omega
          rw [h', Fin.val_mk, Nat.mod_eq_of_lt hlt] at hn
          exact show ℓ.1 = k - 2 by omega))
        rw [hsp_ne _ _ hne_last, hsp_ne _ _ hnext_ne, ← hsp_ne rest xL hne_last,
          ← hsp_ne rest xL hnext_ne]
        exact h ℓ hnext hn hne_last
      simp only [hneg, ↓reduceIte, mul_zero]
  have hR_term :
      (∑ yL : Fin (n * n),
        (∏ ℓ : Fin k, Bs ℓ (x' ℓ.castSucc) (splitLast.symm (rest, yL) ℓ)) *
          (if ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (splitLast.symm (rest, yL) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, yL) hnext)).1
           then (1 : ℂ) else 0) *
          w (x' (Fin.last k))) =
      (∏ ℓ ∈ Finset.univ.erase lastK,
          As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, dummyL) ℓ)) *
        (∑ j_m : Fin n,
          As lastK.castSucc (x' lastK.castSucc) (finProdFinEquiv (iPrev, j_m)) *
            u (finProdFinEquiv (j_m, jNext))) *
        w (x' (Fin.last k)) * (if P_rest then (1 : ℂ) else 0) := by
    let yL₀ := finProdFinEquiv (iPrev, jNext)
    have hy0 : finProdFinEquiv.symm yL₀ = (iPrev, jNext) := Equiv.symm_apply_apply _ _
    by_cases hPr : P_rest
    · simp only [hPr, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single yL₀]
      · have hcond : ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (splitLast.symm (rest, yL₀) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, yL₀) hnext)).1 := by
          intro ℓ hnext hn
          by_cases hℓ_last : ℓ = lastK
          · subst hℓ_last
            have hn0 : hnext = ⟨0, by omega⟩ := Fin.ext (by
              rw [hn, show lastK.1 = k - 1 from rfl,
                show k - 1 + 1 = k by omega, Nat.mod_self])
            rw [hn0, hsp_last, hsp_ne _ _ h0_ne, hy0]
          · by_cases hℓ_pred : ℓ = predLast
            · subst hℓ_pred
              have hnext_last : hnext = lastK := Fin.ext (by
                rw [hn, show predLast.1 = k - 2 from rfl,
                  Nat.mod_eq_of_lt (by omega : k - 2 + 1 < k)]
                simp [lastK]; omega)
              rw [hnext_last, hsp_ne _ _ hp_ne, hsp_last, hy0]
            · have hnext_ne : hnext ≠ lastK := fun h' => hℓ_pred (Fin.ext (by
                have hlt : ℓ.1 + 1 < k := by
                  have h1 : ℓ.1 < k := ℓ.isLt
                  have h2 : ℓ.1 ≠ k - 1 := fun hd => hℓ_last (Fin.ext hd)
                  omega
                rw [h', Fin.val_mk, Nat.mod_eq_of_lt hlt] at hn
                exact show ℓ.1 = k - 2 by omega))
              rw [hsp_ne _ _ hℓ_last, hsp_ne _ _ hnext_ne, ← hsp_ne rest dummyL hℓ_last,
                ← hsp_ne rest dummyL hnext_ne]
              exact hPr ℓ hnext hn hℓ_last hℓ_pred
        split_ifs
        rw [mul_one]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun ℓ => Bs ℓ (x' ℓ.castSucc) (splitLast.symm (rest, yL₀) ℓ))
          (Finset.mem_univ lastK)]
        have hprod_rest :
            (∏ ℓ ∈ Finset.univ.erase lastK,
              Bs ℓ (x' ℓ.castSucc) (splitLast.symm (rest, yL₀) ℓ)) =
            ∏ ℓ ∈ Finset.univ.erase lastK,
              As ℓ.castSucc (x' ℓ.castSucc) (splitLast.symm (rest, dummyL) ℓ) := by
          refine Finset.prod_congr rfl fun ℓ hℓ => ?_
          have hne : ℓ ≠ lastK := Finset.ne_of_mem_erase hℓ
          dsimp only [Bs]
          simp only [hne, ↓reduceIte, hsp_ne _ _ hne]
        have hBs_last : Bs lastK (x' lastK.castSucc) (splitLast.symm (rest, yL₀) lastK) =
            ∑ j_m : Fin n,
              As lastK.castSucc (x' lastK.castSucc) (finProdFinEquiv (iPrev, j_m)) *
                u (finProdFinEquiv (j_m, jNext)) := by
          rw [hsp_last]
          simp only [Bs, ↓reduceIte, Matrix.mul_apply, U, Matrix.of_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single iPrev]
          · refine Finset.sum_congr rfl fun j_m _ => ?_
            simp [yL₀]
          · intro i _ hi
            exact Finset.sum_eq_zero fun j_m _ => by simp [yL₀, hi]
          · simp
        rw [hprod_rest, hBs_last]
        ring
      · intro yL _ hyL
        have hneg : ¬ ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
            (finProdFinEquiv.symm (splitLast.symm (rest, yL) ℓ)).2 =
              (finProdFinEquiv.symm (splitLast.symm (rest, yL) hnext)).1 := by
          intro h
          have h1 := h predLast lastK (by
            simp [predLast, lastK, Nat.mod_eq_of_lt (by omega : k - 2 + 1 < k)]; omega)
          have h2 := h lastK ⟨0, by omega⟩ (by
            simp [lastK, show k - 1 + 1 = k by omega, Nat.mod_self])
          rw [hsp_ne _ _ hp_ne, hsp_last] at h1
          rw [hsp_last, hsp_ne _ _ h0_ne] at h2
          exact hyL (finProdFinEquiv.symm.injective
            (hy0 ▸ Prod.ext h1.symm h2))
        simp only [hneg, ↓reduceIte, mul_zero, zero_mul]
      · simp
    · simp only [hPr, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun yL _ => ?_
      have hneg : ¬ ∀ (ℓ hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
          (finProdFinEquiv.symm (splitLast.symm (rest, yL) ℓ)).2 =
            (finProdFinEquiv.symm (splitLast.symm (rest, yL) hnext)).1 := by
        intro h
        apply hPr
        intro ℓ hnext hn hne_last hne_pred
        have hnext_ne : hnext ≠ lastK := fun h' => hne_pred (Fin.ext (by
          have hlt : ℓ.1 + 1 < k := by
            have h1 : ℓ.1 < k := ℓ.isLt
            have h2 : ℓ.1 ≠ k - 1 := fun hd => hne_last (Fin.ext hd)
            omega
          rw [h', Fin.val_mk, Nat.mod_eq_of_lt hlt] at hn
          exact show ℓ.1 = k - 2 by omega))
        rw [hsp_ne _ _ hne_last, hsp_ne _ _ hnext_ne, ← hsp_ne rest yL hne_last,
          ← hsp_ne rest yL hnext_ne]
        exact h ℓ hnext hn
      simp only [hneg, ↓reduceIte, mul_zero, zero_mul]
  rw [hR_term, hL_term]

/-- Rank-1 last-mode restriction of `M_n^{k+1}` splits as `S ⊗ w` with `M_n^k ≥ S`
(Lemma 4.1 of `arXiv:2503.22633`). -/
theorem lemma_rank_1_restriction_of_MM_restriction {k n : ℕ} (hk : 2 ≤ k)
    {dims : Fin (k + 1) → ℕ}
    (As : ∀ m : Fin (k + 1), Matrix (Fin (dims m)) (Fin (n * n)) ℂ)
    (hrank : (As (Fin.last k)).rank = 1) :
    ∃ (S : TensorK (fun ℓ : Fin k => dims ℓ.castSucc))
      (w : Fin (dims (Fin.last k)) → ℂ),
      RestrictsToK (iterMatmulTensorK k n) S ∧
      mapK As (iterMatmulTensorK (k + 1) n) = tensorWithVecK S w := by
  obtain ⟨w, u, hu⟩ := (rank_le_one_iff_exists_outer (As (Fin.last k))).mp (le_of_eq hrank)
  obtain ⟨S, hres, heq⟩ := outer_restriction_of_MM_restriction hk As w u hu
  exact ⟨S, w, hres, heq⟩

/-! ### Moment Polytope Reduction (Lemma 4.2) -/

theorem momentMarginalK_tensorWithVecK_castSucc {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (S : TensorK (fun ℓ : Fin k => dims ℓ.castSucc))
    {w : Fin (dims (Fin.last k)) → ℂ} (hw : ∑ a : Fin (dims (Fin.last k)), ‖w a‖ ^ 2 = 1)
    (m : Fin k) :
    momentMarginalK (tensorWithVecK S w) m.castSucc = momentMarginalK S m := by
  have hnorm : normSqK (tensorWithVecK S w) = normSqK S := by
    let splitX : (∀ ℓ : Fin (k + 1), Fin (dims ℓ)) ≃
        ((∀ ℓ : Fin k, Fin (dims ℓ.castSucc)) × Fin (dims (Fin.last k))) :=
      { toFun := fun x => (fun ℓ => x ℓ.castSucc, x (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => funext fun ℓ => Fin.lastCases (by simp) (fun j => by simp) ℓ
        right_inv := fun p => Prod.ext (funext fun ℓ => by simp) (by simp) }
    rw [normSqK_eq, normSqK_eq]
    simp_rw [tensorWithVecK_apply]
    have hsplit : (∑ x : (∀ ℓ : Fin (k + 1), Fin (dims ℓ)),
        ‖S (fun ℓ => x ℓ.castSucc) * w (x (Fin.last k))‖ ^ 2) =
        ∑ p : (∀ ℓ : Fin k, Fin (dims ℓ.castSucc)) × Fin (dims (Fin.last k)),
          ‖S (fun ℓ => (splitX.symm p) ℓ.castSucc) *
            w ((splitX.symm p) (Fin.last k))‖ ^ 2 := by
      refine Fintype.sum_equiv splitX _ _ fun x => ?_
      exact congrArg (fun z : ∀ ℓ : Fin (k + 1), Fin (dims ℓ) =>
        ‖S (fun ℓ => z ℓ.castSucc) * w (z (Fin.last k))‖ ^ 2) (splitX.left_inv x).symm
    rw [hsplit, Fintype.sum_prod_type]
    have hterm : (∑ x : (∀ ℓ : Fin k, Fin (dims ℓ.castSucc)),
        ∑ a : Fin (dims (Fin.last k)),
          ‖S (fun ℓ => (splitX.symm (x, a)) ℓ.castSucc) *
            w ((splitX.symm (x, a)) (Fin.last k))‖ ^ 2) =
        ∑ x : (∀ ℓ : Fin k, Fin (dims ℓ.castSucc)),
          ‖S x‖ ^ 2 * ∑ a : Fin (dims (Fin.last k)), ‖w a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [splitX, mul_pow]
    rw [hterm, hw]
    simp
  ext i i'
  simp only [momentMarginalK_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, flatteningK_apply]
  congr 1
  let castSub : {ℓ : Fin k // ℓ ≠ m} → {ℓ : Fin (k + 1) // ℓ ≠ m.castSucc} :=
    fun ℓ => ⟨ℓ.1.castSucc, fun h => ℓ.2 (Fin.castSucc_inj.mp h)⟩
  let predSub (ℓ : {ℓ : Fin (k + 1) // ℓ ≠ m.castSucc}) (hl : ℓ.1 ≠ Fin.last k) :
      {ℓ' : Fin k // ℓ' ≠ m} :=
    ⟨⟨ℓ.1.1, Fin.val_lt_last hl⟩, fun h => ℓ.2 (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let eRest : (∀ ℓ : {ℓ : Fin (k + 1) // ℓ ≠ m.castSucc}, Fin (dims ℓ.1)) ≃
      ((∀ ℓ : {ℓ : Fin k // ℓ ≠ m}, Fin (dims ℓ.1.castSucc)) × Fin (dims (Fin.last k))) :=
    { toFun := fun rest =>
        (fun ℓ => rest (castSub ℓ), rest ⟨Fin.last k, Fin.castSucc_lt_last m |>.ne'⟩)
      invFun := fun p ℓ =>
        if hl : ℓ.1 = Fin.last k then hl ▸ p.2
        else (show (predSub ℓ hl).1.castSucc = ℓ.1 from Fin.ext rfl) ▸ p.1 (predSub ℓ hl)
      left_inv := fun rest => funext fun ⟨ℓ, hne⟩ => by
        by_cases hl : ℓ = Fin.last k
        · subst hl; simp
        · obtain ⟨ℓ₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
          rcases ℓ₀ with ⟨v, hv⟩
          simp only [hl, ↓reduceDIte, castSub, predSub]
          rfl
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
        (funext fun ⟨ℓ', hne⟩ => by
          have hl : ℓ'.castSucc ≠ Fin.last k := Fin.castSucc_lt_last ℓ' |>.ne
          simp only [hl, ↓reduceDIte, castSub, predSub]
          have h1 : (⟨ℓ'.castSucc.1, Fin.val_lt_last hl⟩ : Fin k) = ℓ' := Fin.ext rfl
          cases h1; rfl)
        (by simp) }
  have hsplitR :
      (∑ rest : (∀ ℓ : {ℓ : Fin (k + 1) // ℓ ≠ m.castSucc}, Fin (dims ℓ.1)),
        star (tensorWithVecK S w fun ℓ => if h : ℓ = m.castSucc then h ▸ i else rest ⟨ℓ, h⟩) *
          tensorWithVecK S w fun ℓ => if h : ℓ = m.castSucc then h ▸ i' else rest ⟨ℓ, h⟩) =
      ∑ p : (∀ ℓ : {ℓ : Fin k // ℓ ≠ m}, Fin (dims ℓ.1.castSucc)) × Fin (dims (Fin.last k)),
        star (tensorWithVecK S w fun ℓ =>
          if h : ℓ = m.castSucc then h ▸ i else (eRest.symm p) ⟨ℓ, h⟩) *
        tensorWithVecK S w fun ℓ =>
          if h : ℓ = m.castSucc then h ▸ i' else (eRest.symm p) ⟨ℓ, h⟩ := by
    refine Fintype.sum_equiv eRest _ _ fun rest => ?_
    exact congrArg (fun r : ∀ ℓ : {ℓ : Fin (k + 1) // ℓ ≠ m.castSucc}, Fin (dims ℓ.1) =>
      star (tensorWithVecK S w fun ℓ => if h : ℓ = m.castSucc then h ▸ i else r ⟨ℓ, h⟩) *
        tensorWithVecK S w fun ℓ => if h : ℓ = m.castSucc then h ▸ i' else r ⟨ℓ, h⟩)
      (eRest.left_inv rest).symm
  rw [hsplitR, Fintype.sum_prod_type]
  have hterm : ∀ r₁ : (∀ ℓ : {ℓ : Fin k // ℓ ≠ m}, Fin (dims ℓ.1.castSucc)),
      ∀ a : Fin (dims (Fin.last k)),
        star (tensorWithVecK S w (fun ℓ =>
          if h : ℓ = m.castSucc then h ▸ i else (eRest.symm (r₁, a)) ⟨ℓ, h⟩)) *
        tensorWithVecK S w (fun ℓ =>
          if h : ℓ = m.castSucc then h ▸ i' else (eRest.symm (r₁, a)) ⟨ℓ, h⟩) =
        (star (S fun ℓ => if h : ℓ = m then h ▸ i else r₁ ⟨ℓ, h⟩) *
          S fun ℓ => if h : ℓ = m then h ▸ i' else r₁ ⟨ℓ, h⟩) *
        (star (w a) * w a) := by
    intro r₁ a
    have hL : ∀ j : Fin (dims m.castSucc),
        (fun ℓ : Fin k => (fun x : Fin (k + 1) =>
          if h : x = m.castSucc then h ▸ j else (eRest.symm (r₁, a)) ⟨x, h⟩) ℓ.castSucc) =
        fun ℓ => if h : ℓ = m then h ▸ j else r₁ ⟨ℓ, h⟩ := fun j => funext fun ℓ => by
      by_cases hℓ : ℓ = m
      · subst hℓ; simp
      · have hne : ℓ.castSucc ≠ m.castSucc := fun h => hℓ (Fin.castSucc_inj.mp h)
        have hl : ℓ.castSucc ≠ Fin.last k := Fin.castSucc_lt_last ℓ |>.ne
        rcases ℓ with ⟨v, hv⟩
        have hl'' : (⟨(⟨v, hv⟩ : Fin k).castSucc, hne⟩ :
            {ℓ : Fin (k + 1) // ℓ ≠ m.castSucc}).1 ≠ Fin.last k := hl
        simp only [eRest, Equiv.coe_fn_symm_mk, hne, hℓ, hl'', ↓reduceDIte, predSub]
        rfl
    have ha_val : ∀ j : Fin (dims m.castSucc),
        (if h : Fin.last k = m.castSucc then h ▸ j
         else (eRest.symm (r₁, a)) ⟨Fin.last k, h⟩) = a := fun j => by
      have hne : Fin.last k ≠ m.castSucc := Fin.castSucc_lt_last m |>.ne'
      simp [eRest, hne]
    simp only [tensorWithVecK_apply, hL, ha_val, star_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hstar : (∑ a : Fin (dims (Fin.last k)), star (w a) * w a) = 1 := by
    trans ((∑ a : Fin (dims (Fin.last k)), ‖w a‖ ^ 2 : ℝ) : ℂ)
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · rw [hw, Complex.ofReal_one]
  rw [hstar]
  simp

theorem specHerm_proj0 {d : ℕ} (hd : 1 ≤ d) :
    let M : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i.1 = 0 then (1 : ℂ) else 0
    ∀ (hM : M.IsHermitian), specHerm hM = padVec d (uniformVec 1) := by
  intro M hM
  have hchar : M.charpoly = (Polynomial.X - 1) * Polynomial.X ^ (d - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_succ]
    simp
  have hX_ne : (Polynomial.X : Polynomial ℂ) ^ (d - 1) ≠ 0 :=
    pow_ne_zero (d - 1) Polynomial.X_ne_zero
  have hX1_ne : (Polynomial.X : Polynomial ℂ) - 1 ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hroots : M.charpoly.roots = {(1 : ℂ)} + Multiset.replicate (d - 1) (0 : ℂ) := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hX1_ne hX_ne), ← Polynomial.C_1 (R := ℂ),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton]
  have hre : M.charpoly.roots.map RCLike.re =
      (1 :: List.replicate (d - 1) (0 : ℝ) : Multiset ℝ) := by
    rw [hroots, Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate]
    simp only [RCLike.re_to_complex, map_zero, ← Multiset.coe_replicate,
      Multiset.singleton_add]
    rfl
  have hpair : (1 :: List.replicate (d - 1) (0 : ℝ)).Pairwise
      (fun a b => decide (a ≥ b) = true) := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.mem_replicate] at hx
      rw [hx.2]
      norm_num
    · rw [List.pairwise_replicate]
      exact Or.inr (by norm_num)
  have hlist : List.ofFn (specHerm hM) = 1 :: List.replicate (d - 1) (0 : ℝ) := by
    have hofFn : List.ofFn (specHerm hM) = List.ofFn hM.eigenvalues₀ :=
      List.ext_getElem (by simp) fun i _ _ => by simp [specHerm_apply]
    rw [hofFn, ← hM.sort_roots_charpoly_eq_eigenvalues₀, hre, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise hpair
  ext i
  have hget := congrArg (fun l : List ℝ => l[i.1]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta] at hget
  by_cases hi0 : (i : ℕ) = 0
  · rw [hi0] at hget
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    simpa [padVec_apply, uniformVec_apply, hi0, hd] using hget
  · have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi_pos
    rw [hj] at hget
    simp only [List.getElem?_cons_succ, List.getElem?_replicate] at hget
    have hjlt : j < d - 1 := by omega
    simp only [hjlt, ↓reduceIte, Option.some.injEq] at hget
    simp [padVec_apply, Nat.not_lt.mpr hi_pos, hget]

private theorem momentMarginalK_proj_unitary_last {k n : ℕ}
    (T : TensorK (fun _ : Fin (k + 1) => n * n))
    (U : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) (hU : Uᴴ * U = 1) :
    let T' := mapK (fun m => if m = Fin.last k then U else 1) T
    normSqK T' = normSqK T ∧
    momentMarginalK T' (Fin.last k) = (Uᵀ)ᴴ * momentMarginalK T (Fin.last k) * Uᵀ := by
  intro T'
  have hUt1 : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hU
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] at h
    exact h
  have hflat : flatteningK T' (Fin.last k) = flatteningK T (Fin.last k) * Uᵀ := by
    ext rest j'
    simp only [flatteningK_apply, T', mapK_if_last_const, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    let r : Fin k → Fin (n * n) := fun ℓ => rest ⟨ℓ.castSucc, Fin.castSucc_lt_last ℓ |>.ne⟩
    have hno : ∀ ℓ : Fin k, ℓ.castSucc ≠ Fin.last k := fun ℓ => Fin.castSucc_lt_last ℓ |>.ne
    simp only [hno, ↓reduceDIte]
    rw [mul_comm (U j' j)]
    congr 2
    ext ℓ
    refine Fin.lastCases ?_ (fun ℓ' => ?_) ℓ
    · simp [Fin.snoc_last]
    · simp [hno ℓ']
  have hgram : (flatteningK T' (Fin.last k))ᴴ * flatteningK T' (Fin.last k) =
      (Uᵀ)ᴴ * ((flatteningK T (Fin.last k))ᴴ * flatteningK T (Fin.last k)) * Uᵀ := by
    rw [hflat, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have htr : ∀ S : TensorK (fun _ : Fin (k + 1) => n * n),
      ((flatteningK S (Fin.last k))ᴴ * flatteningK S (Fin.last k)).trace =
        (normSqK S : ℂ) := fun S => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flatteningK_apply, normSqK_eq, Complex.ofReal_sum]
    let e : (Fin (k + 1) → Fin (n * n)) ≃
        (({ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin (n * n)) × Fin (n * n)) :=
      { toFun := fun x => (fun ℓ => x ℓ.1, x (Fin.last k))
        invFun := fun p ℓ => if h : ℓ = Fin.last k then p.2 else p.1 ⟨ℓ, h⟩
        left_inv := fun x => funext fun ℓ => by
          by_cases h : ℓ = Fin.last k
          · subst h; simp
          · simp [h]
        right_inv := fun p => Prod.ext (funext fun ℓ => by simp [ℓ.2]) (by simp) }
    symm
    trans ∑ p : ({ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin (n * n)) × Fin (n * n),
        ((‖S (e.symm p)‖ ^ 2 : ℝ) : ℂ)
    · refine Fintype.sum_equiv e _ _ fun x => ?_
      exact congrArg (fun z : Fin (k + 1) → Fin (n * n) => ((‖S z‖ ^ 2 : ℝ) : ℂ))
        (e.left_inv x).symm
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun rest _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      refine congrArg (fun z : Fin (k + 1) → Fin (n * n) => ((‖S z‖ ^ 2 : ℝ) : ℂ))
        (funext fun ℓ => ?_)
      by_cases h : ℓ = Fin.last k
      · subst h; simp [e]
      · simp [e, h]
  have hnorm : normSqK T' = normSqK T := by
    apply Complex.ofReal_injective
    rw [← htr T', ← htr T, hgram]
    calc
      ((Uᵀ)ᴴ * ((flatteningK T (Fin.last k))ᴴ * flatteningK T (Fin.last k)) * Uᵀ).trace
          = (Uᵀ * (Uᵀ)ᴴ * ((flatteningK T (Fin.last k))ᴴ * flatteningK T (Fin.last k))).trace :=
            Matrix.trace_mul_cycle _ _ _
      _ = ((flatteningK T (Fin.last k))ᴴ * flatteningK T (Fin.last k)).trace := by
            rw [hUt1, Matrix.one_mul]
  refine ⟨hnorm, ?_⟩
  simp only [momentMarginalK_eq, hnorm, hgram, Matrix.smul_mul, Matrix.mul_smul]

/-- Reduction of the slice `{q ∈ Δ(M_n^{k+1}) | q_k = (1, 0, ..., 0)}` to `Δ(M_n^k)`
(Lemma 4.2 of `arXiv:2503.22633`, with order `k + 1 ≥ 3`, i.e., `k ≥ 2`). -/
theorem lemma_IMM_polytope_reduction {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (q : ∀ _ : Fin (k + 1), Fin (n * n) → ℝ) :
    (q ∈ momentPolytopeK (iterMatmulTensorK (k + 1) n) ∧
      q (Fin.last k) = padVec (n * n) (uniformVec 1)) ↔
    ((fun ℓ : Fin k => q ℓ.castSucc) ∈ momentPolytopeK (iterMatmulTensorK k n) ∧
      q (Fin.last k) = padVec (n * n) (uniformVec 1)) := by
  have hn_sq : 1 ≤ n * n := Nat.mul_pos hn hn
  let e0Idx : Fin (n * n) := ⟨0, hn_sq⟩
  let eVec0 : Fin (n * n) → ℂ := Pi.single e0Idx 1
  constructor
  · rintro ⟨⟨T, hT_mem, hT_ne, rfl⟩, hq_last⟩
    refine ⟨?_, hq_last⟩
    rcases exists_unitary_conj_eq_diagonal_specHerm (momentMarginalK_isHermitian T (Fin.last k))
      with ⟨V, hV1, _, hVdiag⟩
    let U : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := Vᵀ
    have hU1 : Uᴴ * U = 1 := by
      have h := congrArg Matrix.transpose hV1
      rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] at h
      exact mul_eq_one_comm.mp h
    let T' : TensorK (fun _ : Fin (k + 1) => n * n) :=
      mapK (fun m => if m = Fin.last k then U else 1) T
    have hproj := momentMarginalK_proj_unitary_last T U hU1
    have hnorm' : normSqK T' = normSqK T := hproj.1
    have hT'_ne : T' ≠ 0 := fun h0 => hT_ne (normSqK_eq_zero_iff.mp (by
      rw [← hnorm', h0, normSqK_eq_zero_iff.mpr rfl]))
    have hdiag' : momentMarginalK T' (Fin.last k) =
        Matrix.diagonal fun i => (padVec (n * n) (uniformVec 1) i : ℂ) := by
      have hUdiag := hproj.2
      change momentMarginalK T' (Fin.last k) =
        Vᴴ * momentMarginalK T (Fin.last k) * V at hUdiag
      rw [hUdiag, hVdiag]
      ext i j
      have hsp := congr_fun hq_last i
      change specHerm (momentMarginalK_isHermitian T (Fin.last k)) i =
        padVec (n * n) (uniformVec 1) i at hsp
      simp [Matrix.diagonal_apply, hsp]
    have hnorm_c : ((normSqK T' : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (normSqK_pos_iff.mpr hT'_ne)))
    have hzero' : ∀ x : (Fin (k + 1) → Fin (n * n)),
        (x (Fin.last k)).1 ≠ 0 → T' x = 0 := by
      intro x hx
      have hpad0 : padVec (n * n) (uniformVec 1) (x (Fin.last k)) = 0 := by
        simp [padVec_apply, hx]
      have hdiag_ii := congr_fun (congr_fun hdiag' (x (Fin.last k))) (x (Fin.last k))
      simp only [Matrix.diagonal_apply_eq, hpad0, Complex.ofReal_zero] at hdiag_ii
      have hsum : ((normSqK T' : ℂ)⁻¹) *
          ∑ rest : {ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin (n * n),
            ((‖flatteningK T' (Fin.last k) rest (x (Fin.last k))‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginalK_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.real_smul, Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_inv] using
          hdiag_ii
      have hsum0 : (∑ rest : {ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin (n * n),
          ‖flatteningK T' (Fin.last k) rest (x (Fin.last k))‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      have hrest0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0
        (fun ℓ => x ℓ.1) (Finset.mem_univ _)
      have hfl0 : flatteningK T' (Fin.last k) (fun ℓ => x ℓ.1) (x (Fin.last k)) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hrest0)
      have heq : (fun ℓ : Fin (k + 1) =>
          if ℓ = Fin.last k then x (Fin.last k) else x ℓ) = x :=
        funext fun ℓ => by split_ifs with h <;> simp [h]
      simpa [flatteningK_apply, heq] using hfl0
    let S : TensorK (fun _ : Fin k => n * n) := fun y => T' (snocConst y e0Idx)
    let w : Fin (n * n) → ℂ := fun i => Uᴴ i e0Idx
    have hw_norm : ∑ a : Fin (n * n), ‖w a‖ ^ 2 = 1 := by
      have hU2 : U * Uᴴ = 1 := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hU1
      have h00 := congr_fun (congr_fun hU2 e0Idx) e0Idx
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply] at h00
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_one, ← h00]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [w]
      rw [Matrix.conjTranspose_apply, norm_star, Complex.ofReal_pow, ← Complex.conj_mul',
        ← Complex.star_def, mul_comm]
    have hT_eq : T = tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S w := by
      have hback : mapK (fun m => if m = Fin.last k then Uᴴ else 1) T' = T := by
        rw [show T' = mapK (fun m => if m = Fin.last k then U else 1) T from rfl, mapK_comp]
        have hcomp_id : (fun m : Fin (k + 1) =>
            (if m = Fin.last k then Uᴴ else 1) * (if m = Fin.last k then U else 1)) =
            fun _ => (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) := by
          ext m i j
          by_cases hm : m = Fin.last k
          · subst hm; simp [hU1]
          · simp [hm]
        rw [hcomp_id, mapK_one]
      rw [← hback]
      ext x
      rw [mapK_if_last_const Uᴴ T' x]
      rw [Finset.sum_eq_single e0Idx]
      · rw [tensorWithVecK_apply]; dsimp only [S, w, snocConst]
        ring
      · intro a _ ha
        have hzero_snoc : T' (@Fin.snoc k (fun _ => Fin (n * n)) (fun ℓ => x ℓ.castSucc) a) =
            0 := hzero' _ (by simpa [Fin.snoc_last] using fun h0 => ha (Fin.ext h0))
        rw [hzero_snoc, mul_zero]
      · simp
    let P : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := Matrix.of fun i j => w i * star (w j)
    have hPw : ∀ x : Fin (k + 1) → Fin (n * n),
        mapK (fun m => if m = Fin.last k then P else 1)
          (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S w) x =
          tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S w x := by
      intro x
      rw [mapK_if_last_const P _ x]
      have hsum_a : (∑ a : Fin (n * n),
            P (x (Fin.last k)) a *
              tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S w
                (@Fin.snoc k (fun _ => Fin (n * n)) (fun ℓ => x ℓ.castSucc) a)) =
          S (fun ℓ => x ℓ.castSucc) * w (x (Fin.last k)) *
            ∑ a : Fin (n * n), star (w a) * w a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [P, Matrix.of_apply, tensorWithVecK_apply, Fin.snoc_last, Fin.snoc_castSucc]
        ring
      have hstar : (∑ a : Fin (n * n), star (w a) * w a) = 1 := by
        have hsr : (∑ a : Fin (n * n), star (w a) * w a) =
            ((∑ a : Fin (n * n), ‖w a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hsr, hw_norm, Complex.ofReal_one]
      change (∑ a : Fin (n * n),
          P (x (Fin.last k)) a *
            tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S w
              (@Fin.snoc k (fun _ => Fin (n * n)) (fun ℓ => x ℓ.castSucc) a)) = _
      rw [hsum_a, hstar, mul_one]
      rfl
    rcases mem_closure_iff_seq_limit.mp hT_mem with ⟨Tseq, hTseq_mem, hTseq_lim⟩
    choose gseq hgseq using hTseq_mem
    have hfac : ∀ i : ℕ, ∃ Si : TensorK (fun _ : Fin k => n * n),
        RestrictsToK (iterMatmulTensorK k n) Si ∧
        mapK (fun m => if m = Fin.last k then P else 1) (Tseq i) =
          tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) Si w := by
      intro i
      rw [← hgseq i]
      dsimp only
      rw [glActionK_eq, mapK_comp]
      let As := fun m : Fin (k + 1) =>
        (if m = Fin.last k then P else 1) * (gseq i m).1
      let u : Fin (n * n) → ℂ :=
        fun j => ∑ r : Fin (n * n), star (w r) * (gseq i (Fin.last k)).1 r j
      have hlast : As (Fin.last k) = Matrix.of fun a b => w a * u b := by
        ext a b
        simp only [As, ↓reduceIte, Matrix.mul_apply, P, Matrix.of_apply, u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      exact outer_restriction_of_MM_restriction hk As w u hlast
    choose Sseq hSseq_res hSseq_eq using hfac
    have hwa_ex : ∃ a₀ : Fin (n * n), w a₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hs0 : ∑ a : Fin (n * n), ‖w a‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [h0 a]
      rw [hw_norm] at hs0
      exact one_ne_zero hs0
    rcases hwa_ex with ⟨a₀, ha₀⟩
    have hTseq'_lim : Tendsto
        (fun i => mapK (fun m => if m = Fin.last k then P else 1) (Tseq i)) atTop (𝓝 T) := by
      have hlim := ((continuous_mapK_tensor
        (fun m => if m = Fin.last k then P else 1)).continuousAt.tendsto).comp hTseq_lim
      simpa only [Function.comp_def, hT_eq, funext hPw] using hlim
    have hSseq_lim : Tendsto Sseq atTop (𝓝 S) := by
      rw [tendsto_pi_nhds]
      intro y
      have hcoord : Tendsto (fun i =>
          (mapK (fun m => if m = Fin.last k then P else 1) (Tseq i)) (snocConst y a₀))
          atTop (𝓝 (T (snocConst y a₀))) :=
        ((continuous_apply (snocConst y a₀)).continuousAt.tendsto).comp hTseq'_lim
      rw [hT_eq] at hcoord
      have hSw : tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S w (snocConst y a₀) =
          S y * w a₀ := by
        simp [tensorWithVecK_apply, snocConst]
      rw [hSw] at hcoord
      have hcoord' : Tendsto (fun i => Sseq i y * w a₀) atTop (𝓝 (S y * w a₀)) := by
        refine hcoord.congr' (Eventually.of_forall fun i => ?_)
        rw [hSseq_eq i]
        simp [tensorWithVecK_apply, snocConst]
      simpa [ha₀] using hcoord'.div_const (w a₀)
    have hS_mem : S ∈ closure (glOrbitK (iterMatmulTensorK k n)) :=
      isClosed_closure.mem_of_tendsto hSseq_lim (Eventually.of_forall fun i =>
        restrictsToK_subset_closure_glOrbitK (hSseq_res i))
    have hS_ne : S ≠ 0 := fun h0 => hT_ne (by
      rw [hT_eq, h0]
      ext x; simp [tensorWithVecK_apply])
    refine ⟨S, hS_mem, hS_ne, ?_⟩
    ext ℓ t
    have hm := momentMarginalK_tensorWithVecK_castSucc
      (dims := fun _ : Fin (k + 1) => n * n) S hw_norm ℓ
    rw [← hT_eq] at hm
    exact congr_fun (specHerm_congr (momentMarginalK_isHermitian S ℓ)
      (momentMarginalK_isHermitian T ℓ.castSucc) hm.symm) t
  · rintro ⟨⟨S, hS_mem, hS_ne, hS_spec⟩, hq_last⟩
    let E : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := Matrix.of fun i j =>
      if i = e0Idx ∧ (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2 then 1 else 0
    have hres : RestrictsToK (iterMatmulTensorK (k + 1) n)
        (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) (iterMatmulTensorK k n) eVec0) := by
      refine ⟨fun m => if m = Fin.last k then E else 1, ?_⟩
      ext x
      rw [mapK_if_last_const E (iterMatmulTensorK (k + 1) n) x]
      simp only [tensorWithVecK_apply, iterMatmulTensorK_apply]
      by_cases hxL : x (Fin.last k) = e0Idx
      · simp only [hxL, eVec0, Pi.single_eq_same, mul_one]
        let j₀ : Fin n := (finProdFinEquiv.symm (x ⟨0, by omega⟩)).1
        let yL₀ : Fin (n * n) := finProdFinEquiv (j₀, j₀)
        rw [Finset.sum_eq_single yL₀]
        · have hE : E e0Idx yL₀ = 1 := by
            simp only [E, Matrix.of_apply, Equiv.symm_apply_apply, yL₀, true_and, ↓reduceIte]
          rw [hE, one_mul]
          congr 1
          let lastK : Fin k := ⟨k - 1, by omega⟩
          have hyL0_pair : finProdFinEquiv.symm yL₀ = (j₀, j₀) := Equiv.symm_apply_apply _ _
          exact propext
            ⟨fun h ℓ hnext hn => by
              by_cases hℓ' : ℓ = lastK
              · subst hℓ'
                have hn0 : hnext = ⟨0, by omega⟩ := Fin.ext (by
                  rw [hn, show lastK.1 = k - 1 from rfl, show k - 1 + 1 = k by omega,
                    Nat.mod_self])
                rw [hn0]
                have h1 := h lastK.castSucc (Fin.last k) (by
                  have hlt : k - 1 + 1 < k + 1 := by omega
                  rw [Fin.val_last, Fin.val_castSucc, show lastK.1 = k - 1 from rfl,
                    Nat.mod_eq_of_lt hlt]
                  omega)
                have h2 := h (Fin.last k) (⟨0, by omega⟩ : Fin k).castSucc (by
                  rw [Fin.val_last, Fin.val_castSucc, Fin.val_mk, Nat.mod_self])
                rw [Fin.snoc_castSucc, Fin.snoc_last, hyL0_pair] at h1
                rw [Fin.snoc_last, Fin.snoc_castSucc, hyL0_pair] at h2
                exact h1.trans h2
              · have hlt : ℓ.1 + 1 < k := by
                  have h1 : ℓ.1 < k := ℓ.isLt
                  have h2 : ℓ.1 ≠ k - 1 := fun hf => hℓ' (Fin.ext hf)
                  omega
                have h1 := h ℓ.castSucc hnext.castSucc (by
                  rw [Fin.val_castSucc, Fin.val_castSucc,
                    Nat.mod_eq_of_lt (by omega : ℓ.1 + 1 < k + 1)]
                  rw [Nat.mod_eq_of_lt hlt] at hn
                  exact hn)
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
                exact h1,
             fun h ℓ hnext hn => by
              by_cases hℓ_last : ℓ = Fin.last k
              · subst hℓ_last
                have hn0 : hnext = (⟨0, by omega⟩ : Fin k).castSucc := Fin.ext (by
                  rw [hn, Fin.val_last, Nat.mod_self]; rfl)
                rw [hn0, Fin.snoc_last, Fin.snoc_castSucc, hyL0_pair]
                rfl
              · obtain ⟨ℓ', rfl⟩ := Fin.exists_castSucc_eq.mpr hℓ_last
                by_cases hℓ' : ℓ' = lastK
                · subst hℓ'
                  have hnext_last : hnext = Fin.last k := Fin.ext (by
                    have hlt : k - 1 + 1 < k + 1 := by omega
                    rw [hn, Fin.val_last, Fin.val_castSucc, show lastK.1 = k - 1 from rfl,
                      Nat.mod_eq_of_lt hlt]
                    omega)
                  rw [hnext_last, Fin.snoc_castSucc, Fin.snoc_last, hyL0_pair]
                  have h0k := h lastK ⟨0, by omega⟩ (by
                    simp [lastK, show k - 1 + 1 = k by omega, Nat.mod_self])
                  exact h0k
                · have hnext_ne : hnext ≠ Fin.last k := fun hd => hℓ' (Fin.ext (by
                    have hlt : ℓ'.1 + 1 < k := by
                      have h1 : ℓ'.1 < k := ℓ'.isLt
                      have h2 : ℓ'.1 ≠ k - 1 := fun hf => hℓ' (Fin.ext hf)
                      omega
                    rw [hd, Fin.val_last, Fin.val_castSucc,
                      Nat.mod_eq_of_lt (by omega : ℓ'.1 + 1 < k + 1)] at hn
                    exact show ℓ'.1 = k - 1 by omega))
                  obtain ⟨hn', rfl⟩ := Fin.exists_castSucc_eq.mpr hnext_ne
                  have hn'_eq : hn'.1 = (ℓ'.1 + 1) % k := by
                    have hlt : ℓ'.1 + 1 < k := by
                      have h1 : ℓ'.1 < k := ℓ'.isLt
                      have h2 : ℓ'.1 ≠ k - 1 := fun hf => hℓ' (Fin.ext hf)
                      omega
                    rw [Nat.mod_eq_of_lt hlt]
                    rw [Fin.val_castSucc, Fin.val_castSucc,
                      Nat.mod_eq_of_lt (by omega : ℓ'.1 + 1 < k + 1)] at hn
                    exact hn
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                  exact h ℓ' hn' hn'_eq⟩
        · intro yL _ hyL
          by_cases hEq : (finProdFinEquiv.symm yL).1 = (finProdFinEquiv.symm yL).2
          · have hneg : ¬ ∀ (ℓ hnext : Fin (k + 1)), hnext.1 = (ℓ.1 + 1) % (k + 1) →
                (finProdFinEquiv.symm (@Fin.snoc k (fun _ => Fin (n * n))
                  (fun ℓ => x ℓ.castSucc) yL ℓ)).2 =
                  (finProdFinEquiv.symm (@Fin.snoc k (fun _ => Fin (n * n))
                    (fun ℓ => x ℓ.castSucc) yL hnext)).1 := by
              intro h
              have h2 := h (Fin.last k) (⟨0, by omega⟩ : Fin k).castSucc (by
                rw [Fin.val_last, Fin.val_castSucc, Fin.val_mk, Nat.mod_self])
              rw [Fin.snoc_last, Fin.snoc_castSucc] at h2
              have hyL0 : finProdFinEquiv.symm yL₀ = (j₀, j₀) := Equiv.symm_apply_apply _ _
              exact hyL (finProdFinEquiv.symm.injective (hyL0 ▸ Prod.ext (hEq.trans h2) h2))
            simp only [hneg, ↓reduceIte, mul_zero]
          · have hE0 : E e0Idx yL = 0 := by
              dsimp only [E]
              simp only [Matrix.of_apply, hEq, and_false, ↓reduceIte]
            rw [hE0, zero_mul]
        · simp
      · simp only [eVec0, Pi.single_eq_of_ne hxL, mul_zero]
        exact Finset.sum_eq_zero fun yL _ => by simp [E, hxL]
    have hcont_tens : Continuous
        (fun R : TensorK (fun _ : Fin k => n * n) =>
          tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) R eVec0) := by
      simp_rw [tensorWithVecK_eq]; fun_prop
    have heVec0_norm : ∑ a : Fin (n * n), ‖eVec0 a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single e0Idx]
      · simp [eVec0]
      · intro a _ ha; simp [eVec0, ha]
      · simp
    have hS_tens_mem :
        tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0 ∈
          closure (glOrbitK (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n)
            (iterMatmulTensorK k n) eVec0)) := by
      have himg := image_closure_subset_closure_image hcont_tens ⟨S, hS_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      let g' : GLK (fun _ : Fin (k + 1) => n * n) :=
        @Fin.snoc k (fun _ => Matrix.GeneralLinearGroup (Fin (n * n)) ℂ) g 1
      refine ⟨g', ?_⟩
      ext x
      simp only [glActionK_eq, mapK_apply, tensorWithVecK_apply]
      let splitX : (Fin (k + 1) → Fin (n * n)) ≃
          ((Fin k → Fin (n * n)) × Fin (n * n)) :=
        { toFun := fun z => (fun ℓ => z ℓ.castSucc, z (Fin.last k))
          invFun := fun p => snocConst p.1 p.2
          left_inv := fun z => funext fun ℓ => Fin.lastCases (by simp [snocConst])
            (fun j => by simp [snocConst]) ℓ
          right_inv := fun p => Prod.ext (funext fun ℓ => by simp [snocConst])
            (by simp [snocConst]) }
      have hsplit_g :
          (∑ z : (Fin (k + 1) → Fin (n * n)),
            (∏ m : Fin (k + 1), (g' m).1 (x m) (z m)) *
              (iterMatmulTensorK k n (fun ℓ => z ℓ.castSucc) * eVec0 (z (Fin.last k)))) =
          ∑ y : (Fin k → Fin (n * n)), ∑ a : Fin (n * n),
            (∏ m : Fin (k + 1), (g' m).1 (x m) (splitX.symm (y, a) m)) *
              (iterMatmulTensorK k n (fun ℓ => (splitX.symm (y, a)) ℓ.castSucc) *
                eVec0 ((splitX.symm (y, a)) (Fin.last k))) := by
        trans ∑ p : (Fin k → Fin (n * n)) × Fin (n * n),
            (∏ m : Fin (k + 1), (g' m).1 (x m) (splitX.symm p m)) *
              (iterMatmulTensorK k n (fun ℓ => (splitX.symm p) ℓ.castSucc) *
                eVec0 ((splitX.symm p) (Fin.last k)))
        · refine Fintype.sum_equiv splitX _ _ fun z => ?_
          exact congrArg (fun u : Fin (k + 1) → Fin (n * n) =>
            (∏ m : Fin (k + 1), (g' m).1 (x m) (u m)) *
              (iterMatmulTensorK k n (fun ℓ => u ℓ.castSucc) * eVec0 (u (Fin.last k))))
            (splitX.left_inv z).symm
        · exact Fintype.sum_prod_type _
      change (∑ z : (Fin (k + 1) → Fin (n * n)), _) = _
      rw [hsplit_g]
      dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (x (Fin.last k))]
      · rw [Fin.prod_univ_castSucc]
        have hlast_g : (g' (Fin.last k)).1 (x (Fin.last k))
            (splitX.symm (y, x (Fin.last k)) (Fin.last k)) = 1 := by
          simp [g', splitX, snocConst]
        have hprod_g :
            (∏ m : Fin k, (g' m.castSucc).1 (x m.castSucc)
              (splitX.symm (y, x (Fin.last k)) m.castSucc)) =
            ∏ m : Fin k, (g m).1 (x m.castSucc) (y m) := by
          refine Finset.prod_congr rfl fun m _ => ?_
          simp [g', splitX, snocConst]
        rw [hlast_g, hprod_g, mul_one]
        have h1 : (fun ℓ : Fin k => splitX.symm (y, x (Fin.last k)) ℓ.castSucc) = y :=
          funext fun ℓ => by simp [splitX, snocConst]
        have h2 : splitX.symm (y, x (Fin.last k)) (Fin.last k) = x (Fin.last k) := by
          simp [splitX, snocConst]
        rw [h1, h2, mul_assoc]
      · intro a _ ha
        have hlast0 : (g' (Fin.last k)).1 (x (Fin.last k)) (splitX.symm (y, a) (Fin.last k)) =
            0 := by
          simp [g', splitX, snocConst, Ne.symm ha]
        have hprod0 : (∏ ℓ : Fin (k + 1),
            (g' ℓ).1 (x ℓ) (splitX.symm (y, a) ℓ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (Fin.last k)) hlast0
        rw [hprod0, zero_mul]
      · simp
    have hcl_sub := closure_glOrbitK_mono_of_mem (restrictsToK_subset_closure_glOrbitK hres)
    have hmem_imm : tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0 ∈
        closure (glOrbitK (iterMatmulTensorK (k + 1) n)) :=
      hcl_sub hS_tens_mem
    have hne_tens : tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0 ≠ 0 :=
        fun h0 => hS_ne (by
      ext y
      have hy := congr_fun h0 (snocConst y e0Idx)
      simpa [tensorWithVecK_apply, snocConst, eVec0] using hy)
    refine ⟨⟨tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0,
      hmem_imm, hne_tens, ?_⟩, hq_last⟩
    ext m i
    refine Fin.lastCases ?_ (fun m' => ?_) m
    · rw [hq_last]
      have hm_last :
          momentMarginalK (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0)
            (Fin.last k) =
          Matrix.diagonal fun a : Fin (n * n) => if a.1 = 0 then (1 : ℂ) else 0 := by
        have hnorm :
            normSqK (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0) =
              normSqK S := by
          let splitX : (Fin (k + 1) → Fin (n * n)) ≃
              ((Fin k → Fin (n * n)) × Fin (n * n)) :=
            { toFun := fun z => (fun ℓ => z ℓ.castSucc, z (Fin.last k))
              invFun := fun p => snocConst p.1 p.2
              left_inv := fun z => funext fun ℓ => Fin.lastCases (by simp [snocConst])
                (fun j => by simp [snocConst]) ℓ
              right_inv := fun p => Prod.ext (funext fun ℓ => by simp [snocConst])
                (by simp [snocConst]) }
          rw [normSqK_eq, normSqK_eq]
          simp_rw [tensorWithVecK_apply]
          have hsplit :
              (∑ x : (Fin (k + 1) → Fin (n * n)),
                ‖S (fun ℓ => x ℓ.castSucc) * eVec0 (x (Fin.last k))‖ ^ 2) =
              ∑ p : (Fin k → Fin (n * n)) × Fin (n * n),
                ‖S (fun ℓ => (splitX.symm p) ℓ.castSucc) *
                  eVec0 ((splitX.symm p) (Fin.last k))‖ ^ 2 := by
            refine Fintype.sum_equiv splitX _ _ fun z => ?_
            exact congrArg (fun u : Fin (k + 1) → Fin (n * n) =>
              ‖S (fun ℓ => u ℓ.castSucc) * eVec0 (u (Fin.last k))‖ ^ 2) (splitX.left_inv z).symm
          change (∑ x : (Fin (k + 1) → Fin (n * n)), _) = _
          rw [hsplit, Fintype.sum_prod_type]
          have hterm : (∑ y : (Fin k → Fin (n * n)), ∑ a : Fin (n * n),
              ‖S (fun ℓ => (splitX.symm (y, a)) ℓ.castSucc) *
                eVec0 ((splitX.symm (y, a)) (Fin.last k))‖ ^ 2) =
              ∑ y : (Fin k → Fin (n * n)),
                ‖S y‖ ^ 2 * ∑ a : Fin (n * n), ‖eVec0 a‖ ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [splitX, snocConst, mul_pow]
          rw [hterm, heVec0_norm]
          simp
        have hnorm_pos : normSqK S ≠ 0 := ne_of_gt (normSqK_pos_iff.mpr hS_ne)
        let eInit : ({ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin (n * n)) ≃
            (Fin k → Fin (n * n)) :=
          { toFun := fun rest ℓ => rest ⟨ℓ.castSucc, Fin.castSucc_lt_last ℓ |>.ne⟩
            invFun := fun y ⟨ℓ, hne⟩ => y ⟨ℓ.1, Fin.val_lt_last hne⟩
            left_inv := fun rest => funext fun ⟨ℓ, hne⟩ => rfl
            right_inv := fun y => funext fun ℓ => rfl }
        ext a b
        simp only [momentMarginalK_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, flatteningK_apply, tensorWithVecK_apply,
          Matrix.diagonal_apply]
        have hsum_val :
            (∑ y : Fin k → Fin (n * n),
              star (S y * eVec0 a) * (S y * eVec0 b)) =
            (normSqK S : ℂ) * (star (eVec0 a) * eVec0 b) := by
          rw [normSqK_eq, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul, Complex.star_def,
            show (starRingEnd ℂ (eVec0 a) * starRingEnd ℂ (S y)) * (S y * eVec0 b) =
              (starRingEnd ℂ (S y) * S y) * (starRingEnd ℂ (eVec0 a) * eVec0 b) by ring,
            Complex.conj_mul', Complex.ofReal_pow, ← Complex.star_def]
        have hno : ∀ ℓ : Fin k, ℓ.castSucc ≠ Fin.last k := fun ℓ => Fin.castSucc_lt_last ℓ |>.ne
        simp only [hno, ↓reduceDIte]
        have hflat_eq :
            (∑ rest : {ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin (n * n),
              star (S (fun ℓ : Fin k => rest ⟨ℓ.castSucc, hno ℓ⟩) * eVec0 a) *
                (S (fun ℓ : Fin k => rest ⟨ℓ.castSucc, hno ℓ⟩) * eVec0 b)) =
            ∑ y : Fin k → Fin (n * n), star (S y * eVec0 a) * (S y * eVec0 b) :=
          Fintype.sum_equiv eInit _ _ fun _ => rfl
        rw [hflat_eq, hsum_val, Complex.real_smul]
        simp only [← mul_assoc]
        have hns : (normSqK S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos
        rw [Complex.ofReal_inv, inv_mul_cancel₀ hns, one_mul]
        by_cases hab : a = b
        · subst hab
          by_cases ha0 : (a : ℕ) = 0
          · have hae : a = e0Idx := Fin.ext ha0
            subst hae; simp [eVec0, e0Idx]
          · have hae : a ≠ e0Idx := fun h => ha0 (congrArg Fin.val h)
            simp [eVec0, hae, ha0]
        · by_cases hae : a = e0Idx
          · subst hae; simp [eVec0, Ne.symm hab, hab, e0Idx]
          · simp [eVec0, hae, hab]
      have hdiag_herm : (Matrix.diagonal fun a : Fin (n * n) =>
          if a.1 = 0 then (1 : ℂ) else 0).IsHermitian := by
        rw [← hm_last]
        exact momentMarginalK_isHermitian
          (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0) (Fin.last k)
      have h1 := specHerm_congr (momentMarginalK_isHermitian
        (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0) (Fin.last k))
        hdiag_herm hm_last
      have h2 := specHerm_proj0 hn_sq hdiag_herm
      exact congr_fun (h1.trans h2) i
    · have hm := momentMarginalK_tensorWithVecK_castSucc
        (dims := fun _ : Fin (k + 1) => n * n) S heVec0_norm m'
      have hsp := congrArg (fun f => f m') hS_spec
      exact congr_fun ((specHerm_congr (momentMarginalK_isHermitian
        (tensorWithVecK (dims := fun _ : Fin (k + 1) => n * n) S eVec0) m'.castSucc)
        (momentMarginalK_isHermitian S m') hm).trans hsp) i

end Papers.arxiv_2503_22633
