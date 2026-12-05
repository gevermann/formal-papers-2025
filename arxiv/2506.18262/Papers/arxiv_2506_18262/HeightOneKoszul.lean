module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.HeightOneGrading
public import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# Exterior Differential, Koszul Contracting Homotopy, and `L_n(P_0, r)` / `\tilde{L}_n(P_0, r)`

This module formalizes the exterior-form complex on `F(P_0, ⋀^r K^n)` and the subspaces
`L_n(P_0, r)` and `\tilde{L}_n(P_0, r)` from Section 5 (L667–671) of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms:

* `wittExteriorDiff`: the `W_n^+`-equivariant exterior differential
  `d_r : F(P_0, ⋀^r) → F(P_0, ⋀^{r+1})` with `d_{r+1} ∘ d_r = 0`.
* `wittKoszulContraction`: the Koszul contracting homotopy `κ_r : F(P_0, ⋀^{r+1}) → F(P_0, ⋀^r)`
  satisfying `(d_d ∘ κ_d + κ_{d+1} ∘ d_{d+1})(\overline{D^β} ⊗ ω) = (|β| + n - d - 1) • ...`.
* `mem_range_wittExteriorDiff_of_mem_ker`: exactness of the complex in positive `P_0`-degrees.
* `wittLnExterior`, `wittTildeLnExterior`, `wittLnSubmodule`, `wittTildeLnSubmodule`: exact
  definitions matching L667–671 and transport along `\eqref{Impo-Isomorphism}`.

## Main declarations

* `Papers.arxiv_2506_18262.wittExteriorDiff`
* `Papers.arxiv_2506_18262.wittExteriorDiff_comp_wittExteriorDiff`
* `Papers.arxiv_2506_18262.wittKoszulContraction`
* `Papers.arxiv_2506_18262.wittExteriorDiff_koszul_homotopy`
* `Papers.arxiv_2506_18262.mem_range_wittExteriorDiff_of_mem_ker`
* `Papers.arxiv_2506_18262.wittLnExterior`, `Papers.arxiv_2506_18262.wittTildeLnExterior`
* `Papers.arxiv_2506_18262.wittLnSubmodule`, `Papers.arxiv_2506_18262.wittTildeLnSubmodule`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial Matrix
open scoped exteriorPower

/-! ## Part 4: Exterior differential `d_r`, Koszul homotopy `κ_r`, and `L_n` / `\tilde{L}_n` -/

section ExteriorDiffAndKoszul

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard `k`-th basis vector `e_k = Pi.single k 1` of `Fin n → K`. -/
abbrev stdBasisVec (K : Type*) [Semiring K] {n : ℕ} (k : Fin n) : Fin n → K :=
  Pi.single k 1

/-- Left multiplication by an element of `WeylAlgebra K σ` as a `K`-linear map on
`WeylAlgebra.CoPolyModule K σ`. -/
private def weylSmulLinearMap (K σ : Type*) [CommRing K] (a : WeylAlgebra K σ) :
    WeylAlgebra.CoPolyModule K σ →ₗ[K] WeylAlgebra.CoPolyModule K σ where
  toFun p := a • p
  map_add' := smul_add a
  map_smul' r p := smul_comm a r p

/-- Commutator identity `[glLieMap A, wedgeLeft u] = wedgeLeft (A *ᵥ u)` on exterior powers. -/
private lemma glLieMap_wedgeLeft {K : Type*} [CommRing K] {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) (ω : ⋀[K]^d (Fin n → K)) :
    ⁅A, TauCeti.ExteriorAlgebra.wedgeLeft u d ω⁆ =
      TauCeti.ExteriorAlgebra.wedgeLeft (A *ᵥ u) d ω +
        TauCeti.ExteriorAlgebra.wedgeLeft u d ⁅A, ω⁆ := by
  have hlin : (exteriorPower.glLieMap (d + 1) A).comp (TauCeti.ExteriorAlgebra.wedgeLeft u d) =
      TauCeti.ExteriorAlgebra.wedgeLeft (A *ᵥ u) d +
        (TauCeti.ExteriorAlgebra.wedgeLeft u d).comp (exteriorPower.glLieMap d A) := by
    apply exteriorPower.linearMap_ext
    ext v
    have h0 : Function.update (Fin.cons u v) 0 (A *ᵥ u) =
        Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin n → K) (A *ᵥ u) v := by
      funext j; refine Fin.cases ?_ ?_ j <;> simp
    have hs : ∀ i : Fin d,
        Function.update (Fin.cons u v) i.succ (A *ᵥ v i) =
          Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin n → K) u (Function.update v i (A *ᵥ v i)) :=
      fun i ↦ by
        funext j
        refine Fin.cases ?_ ?_ j
        · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
        · intro k; simp [Function.update_apply]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
      TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, exteriorPower.glLieMap_apply_ιMulti,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, hs, map_sum]
  have h := LinearMap.congr_fun hlin ω
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, exteriorPower.gl_lie_def] using h

/-- The de Rham / exterior differential `d_r : F(P_0, ⋀^d K^n) →ₗ⁅K, W_n^+⁆ F(P_0, ⋀^{d+1} K^n)`
given by `p ⊗ ω ↦ ∑ k, (D_k • p) ⊗ (e_k ∧ ω)`. -/
def wittExteriorDiff (K : Type*) [CommRing K] (n d : ℕ) :
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^d (Fin n → K)) →ₗ⁅K,
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)⁆
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^(d + 1) (Fin n → K)) :=
  let P₀ := WeylAlgebra.CoPolyModule K (Fin n)
  let L_map : WittTensorModule K (Fin n) P₀ (⋀[K]^d (Fin n → K)) →ₗ[K]
      WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K)) :=
    ∑ k : Fin n,
      (WittTensorModule.linearEquiv K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))).symm.toLinearMap.comp
        ((TensorProduct.map
          (weylSmulLinearMap K (Fin n) (WeylAlgebra.D K k))
          (TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single k (1 : K)) d)).comp
          (WittTensorModule.linearEquiv K (Fin n) P₀ (⋀[K]^d (Fin n → K))).toLinearMap)
  { toLinearMap := L_map
    map_lie' := fun {D w} ↦ by
      change L_map ⁅D, w⁆ = ⁅D, L_map w⁆
      have hL_tmul : ∀ (p : P₀) (ω : ⋀[K]^d (Fin n → K)),
          L_map (WittTensorModule.tmul p ω) =
            ∑ k : Fin n, WittTensorModule.tmul (WeylAlgebra.D K k • p)
              (TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single k (1 : K)) d ω) := fun p ω ↦ by
        simp only [L_map, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          WittTensorModule.coe_linearEquiv, WittTensorModule.coe_linearEquiv_symm,
          TensorProduct.map_tmul, weylSmulLinearMap,
          LinearMap.coe_mk, AddHom.coe_mk, WittTensorModule.tmul_def]
      induction w using WittTensorModule.induction_on with
      | add x y hx hy => rw [lie_add, map_add, map_add, lie_add, hx, hy]
      | tmul p ω =>
        conv_lhs => rw [← (derivationBasis K (Fin n)).linearCombination_repr D]
        conv_rhs => rw [← (derivationBasis K (Fin n)).linearCombination_repr D]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_lie, sum_lie, map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rcases idx with ⟨α, j⟩
        rw [derivationBasis_apply, smul_lie, smul_lie, map_smul]
        congr 1
        let f : MvPolynomial (Fin n) K := monomial α 1
        have hderiv : derivationMonomial K α j = f • pderiv j := rfl
        rw [hderiv, hL_tmul, lie_sum, WittTensorModule.lie_smul_pderiv_tmul, map_add, map_sum,
          hL_tmul]
        simp_rw [WittTensorModule.lie_smul_pderiv_tmul, hL_tmul, Finset.sum_add_distrib]
        -- Compare `L(⁅f ∂_j, p ⊗ ω⁆)` and `⁅f ∂_j, L(p ⊗ ω)⁆` using `[D_k, f] = ∂_k f`.
        have hterm1 : ∀ k : Fin n,
            (WittTensorModule.tmul
              (WeylAlgebra.D K k • ((WeylAlgebra.ofMvPolynomialX K (Fin n) f * WeylAlgebra.D K j) •
                p)) (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) :
              WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))) =
            WittTensorModule.tmul
              ((WeylAlgebra.ofMvPolynomialX K (Fin n) f * WeylAlgebra.D K j) •
                (WeylAlgebra.D K k • p))
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) +
            WittTensorModule.tmul
              ((WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv k f) * WeylAlgebra.D K j) • p)
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) := fun k ↦ by
          rw [← mul_smul, ← mul_smul, ← mul_assoc, WeylAlgebra.D_mul_ofMvPolynomialX, add_mul,
            mul_assoc, WeylAlgebra.D_mul_D k j, ← mul_assoc, add_smul,
            WittTensorModule.tmul_add_left]
        have hterm2 : ∀ k i : Fin n,
            (WittTensorModule.tmul
              (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • (WeylAlgebra.D K k • p))
              ⁅Matrix.single i j (1 : K),
                TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω⁆ :
              WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))) =
            (if k = j then
              WittTensorModule.tmul
                (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • (WeylAlgebra.D K j • p))
                (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K i) d ω)
            else 0) +
            WittTensorModule.tmul
              (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • (WeylAlgebra.D K k • p))
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
                ⁅Matrix.single i j (1 : K), ω⁆) :=
          fun k i ↦ by
            rw [glLieMap_wedgeLeft, WittTensorModule.tmul_add_right]
            congr 1
            have hmul : Matrix.single i j (1 : K) *ᵥ stdBasisVec K k =
                if k = j then stdBasisVec K i else 0 := by
              rw [Matrix.single_mulVec_eq, stdBasisVec, Pi.single_apply, one_mul]
              by_cases hkj : k = j
              · subst hkj; simp
              · rw [ite_eq_right (Ne.symm hkj), ite_eq_right hkj, zero_smul]
            rw [hmul]
            by_cases hkj : k = j
            · subst hkj; simp
            · rw [ite_eq_right hkj, ite_eq_right hkj]
              have hw0 : TauCeti.ExteriorAlgebra.wedgeLeft (0 : Fin n → K) d ω = 0 := by
                apply Subtype.ext
                simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
              rw [hw0, WittTensorModule.tmul_zero_right]
        have hterm3 : ∀ i k : Fin n,
            (WittTensorModule.tmul
              (WeylAlgebra.D K k • (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • p))
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
                ⁅Matrix.single i j (1 : K), ω⁆) :
              WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))) =
            WittTensorModule.tmul
              (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • (WeylAlgebra.D K k • p))
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
                ⁅Matrix.single i j (1 : K), ω⁆) +
            WittTensorModule.tmul
              (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv k (pderiv i f)) • p)
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
                ⁅Matrix.single i j (1 : K), ω⁆) :=
          fun i k ↦ by
            rw [← mul_smul, ← mul_smul, WeylAlgebra.D_mul_ofMvPolynomialX, add_smul,
              WittTensorModule.tmul_add_left]
        -- The second-derivative term vanishes by symmetry of `∂_k ∂_i f` and antisymmetry of
        -- `e_k ∧ E_{ij} ω` in `(k, i)`.
        have hsymm_zero :
            (∑ i : Fin n, ∑ k : Fin n,
              (WittTensorModule.tmul
                (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv k (pderiv i f)) • p)
                (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
                  ⁅Matrix.single i j (1 : K), ω⁆) :
                WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K)))) = 0 := by
          have hanti : ∀ i k : Fin n,
              TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ⁅Matrix.single i j (1 : K), ω⁆ +
              TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K i) d ⁅Matrix.single k j (1 : K), ω⁆ =
                0 := fun i k ↦ by
            have hlin :
                (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d).comp
                    (exteriorPower.glLieMap d (Matrix.single i j (1 : K))) +
                  (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K i) d).comp
                    (exteriorPower.glLieMap d (Matrix.single k j (1 : K))) = 0 := by
              apply exteriorPower.linearMap_ext
              ext v
              simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply,
                LinearMap.comp_apply, LinearMap.zero_apply,
                exteriorPower.glLieMap_apply_ιMulti, map_sum,
                TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, ← Finset.sum_add_distrib]
              refine congrArg Subtype.val (Finset.sum_eq_zero fun r _ ↦ ?_)
              simp only [Matrix.single_mulVec_eq, one_mul]
              have hupd : ∀ (u w : Fin n → K),
                  Function.update (Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin n → K) u v) r.succ w =
                    Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin n → K) u (Function.update v r w) :=
                fun u w ↦ by
                  funext j
                  refine Fin.cases ?_ (fun m ↦ ?_) j
                  · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
                  · simp [Function.update_apply]
              have h1 : exteriorPower.ιMulti K (d + 1)
                  (Fin.cons (stdBasisVec K k) (Function.update v r (v r j • stdBasisVec K i))) =
                  v r j • exteriorPower.ιMulti K (d + 1)
                    (Fin.cons (stdBasisVec K k) (Function.update v r (stdBasisVec K i))) := by
                have := (exteriorPower.ιMulti K (d + 1)).map_update_smul
                  (Fin.cons (stdBasisVec K k) v) r.succ (v r j) (stdBasisVec K i)
                simpa only [hupd] using this
              have h2 : exteriorPower.ιMulti K (d + 1)
                  (Fin.cons (stdBasisVec K i) (Function.update v r (v r j • stdBasisVec K k))) =
                  v r j • exteriorPower.ιMulti K (d + 1)
                    (Fin.cons (stdBasisVec K i) (Function.update v r (stdBasisVec K k))) := by
                have := (exteriorPower.ιMulti K (d + 1)).map_update_smul
                  (Fin.cons (stdBasisVec K i) v) r.succ (v r j) (stdBasisVec K k)
                simpa only [hupd] using this
              rw [h1, h2, ← smul_add]
              suffices hswap : exteriorPower.ιMulti K (d + 1)
                  (Fin.cons (stdBasisVec K k) (Function.update v r (stdBasisVec K i))) +
                exteriorPower.ιMulti K (d + 1)
                  (Fin.cons (stdBasisVec K i) (Function.update v r (stdBasisVec K k))) = 0 by
                rw [hswap, smul_zero]
              let w0 : Fin (d + 1) → (Fin n → K) :=
                Fin.cons (stdBasisVec K k) (Function.update v r (stdBasisVec K i))
              have hswap_eq : Fin.cons (stdBasisVec K i) (Function.update v r (stdBasisVec K k)) =
                  w0 ∘ Equiv.swap 0 r.succ := by
                funext t
                refine Fin.cases ?_ (fun m ↦ ?_) t
                · simp [w0, Equiv.swap_apply_left]
                · by_cases hmr : m = r
                  · subst hmr; simp [w0, Equiv.swap_apply_right,
                      Function.update_of_ne (Fin.succ_ne_zero m).symm]
                  · have hne1 : m.succ ≠ 0 := Fin.succ_ne_zero m
                    have hne2 : m.succ ≠ r.succ := fun h ↦ hmr (Fin.succ_injective _ h)
                    simp [w0, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hmr]
              change exteriorPower.ιMulti K (d + 1) w0 + _ = 0
              rw [hswap_eq, (exteriorPower.ιMulti K (d + 1)).map_swap w0 (Fin.succ_ne_zero r).symm,
                add_neg_cancel]
            have h := LinearMap.congr_fun hlin ω
            simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
              exteriorPower.gl_lie_def] using h
          have hself : ∀ i : Fin n,
              TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K i) d ⁅Matrix.single i j (1 : K), ω⁆ =
                0 := fun i ↦ by
            have hlin :
                (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K i) d).comp
                  (exteriorPower.glLieMap d (Matrix.single i j (1 : K))) = 0 := by
              apply exteriorPower.linearMap_ext
              ext v
              simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
                LinearMap.zero_apply, exteriorPower.glLieMap_apply_ιMulti, map_sum,
                TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
              refine congrArg Subtype.val (Finset.sum_eq_zero fun r _ ↦ ?_)
              have hupd : ∀ w : Fin n → K,
                  Function.update (Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin n → K)
                    (stdBasisVec K i) v) r.succ w =
                    Fin.cons (α := fun _ : Fin (d + 1) ↦ Fin n → K)
                      (stdBasisVec K i) (Function.update v r w) := fun w ↦ by
                funext j
                refine Fin.cases ?_ (fun m ↦ ?_) j
                · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
                · simp [Function.update_apply]
              have h1 : exteriorPower.ιMulti K (d + 1)
                  (Fin.cons (stdBasisVec K i) (Function.update v r (v r j • stdBasisVec K i))) =
                  v r j • exteriorPower.ιMulti K (d + 1)
                    (Fin.cons (stdBasisVec K i) (Function.update v r (stdBasisVec K i))) := by
                have := (exteriorPower.ιMulti K (d + 1)).map_update_smul
                  (Fin.cons (stdBasisVec K i) v) r.succ (v r j) (stdBasisVec K i)
                simpa only [hupd] using this
              simp only [Matrix.single_mulVec_eq, one_mul]
              rw [h1, (exteriorPower.ιMulti K (d + 1)).map_eq_zero_of_eq _ (i := 0) (j := r.succ)
                (by simp) (Fin.succ_ne_zero r).symm, smul_zero]
            have h := LinearMap.congr_fun hlin ω
            simpa only [LinearMap.comp_apply, LinearMap.zero_apply,
              exteriorPower.gl_lie_def] using h
          let F : Fin n → Fin n → WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K)) :=
            fun i k ↦ WittTensorModule.tmul
              (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv k (pderiv i f)) • p)
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ⁅Matrix.single i j (1 : K), ω⁆)
          change ∑ i : Fin n, ∑ k : Fin n, F i k = 0
          have hF_diag : ∀ i : Fin n, F i i = 0 := fun i ↦ by
            simp [F, hself i]
          have hF_anti : ∀ i k : Fin n, F i k + F k i = 0 := fun i k ↦ by
            dsimp only [F]
            rw [pderiv_comm k i f, ← WittTensorModule.tmul_add_right, hanti i k,
              WittTensorModule.tmul_zero_right]
          -- Split `∑_{i, k} F i k` into `i < k`, `i = k`, and `k < i`!
          rw [← Finset.sum_product', Finset.univ_product_univ]
          have hsplit : (Finset.univ : Finset (Fin n × Fin n)) =
              (Finset.univ.filter fun x : Fin n × Fin n ↦ x.1 < x.2) ∪
              ((Finset.univ.filter fun x : Fin n × Fin n ↦ x.1 = x.2) ∪
               (Finset.univ.filter fun x : Fin n × Fin n ↦ x.2 < x.1)) := by
            ext ⟨i, k⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              true_and, true_iff]
            rcases lt_trichotomy i k with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
            simp only [Finset.mem_filter, Finset.mem_union] at hx hy
            rcases hy with h | h <;> omega),
            Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
            simp only [Finset.mem_filter] at hx hy; omega)]
          have hdiag_sum : (∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 = x.2),
              F x.1 x.2) = 0 :=
            Finset.sum_eq_zero fun ⟨i, k⟩ hx ↦ by
              have heq : i = k := (Finset.mem_filter.mp hx).2
              subst heq; exact hF_diag i
          rw [hdiag_sum, zero_add]
          have hgt_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.2 < x.1), F x.1 x.2) =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 < x.2), F x.2 x.1 := by
            refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
            · intro ⟨i, k⟩ hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hx
            · intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h; simp only [Prod.mk.injEq] at h
              exact Prod.ext h.2 h.1
            · intro ⟨i, k⟩ hx; refine ⟨(k, i), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
            · intro ⟨i, k⟩ _; rfl
          rw [hgt_eq, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun ⟨i, k⟩ _ ↦ hF_anti i k
        -- Now assemble the LHS and RHS sums cleanly!
        rw [Finset.sum_congr rfl fun k _ ↦ hterm1 k, Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm3 i k]
        simp_rw [Finset.sum_add_distrib]
        rw [hsymm_zero, add_zero]
        rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hterm2 k i]
        simp_rw [Finset.sum_add_distrib]
        have hswap_mid :
            (∑ k : Fin n, ∑ i : Fin n,
              (if k = j then
                WittTensorModule.tmul
                  (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • (WeylAlgebra.D K j • p))
                  (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K i) d ω)
              else 0 : WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K)))) =
            ∑ k : Fin n,
              (WittTensorModule.tmul
                ((WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv k f) * WeylAlgebra.D K j) • p)
                (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) :
                WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), mul_smul]
        rw [hswap_mid, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k i ↦
          (WittTensorModule.tmul
            (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i f) • (WeylAlgebra.D K k • p))
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
              ⁅Matrix.single i j (1 : K), ω⁆) :
            WittTensorModule K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))))]
        abel }

@[simp, grind =]
theorem wittExteriorDiff_tmul {K : Type*} [CommRing K] {n d : ℕ}
    (p : WeylAlgebra.CoPolyModule K (Fin n)) (ω : ⋀[K]^d (Fin n → K)) :
    wittExteriorDiff K n d (WittTensorModule.tmul p ω) =
      ∑ k : Fin n, WittTensorModule.tmul (WeylAlgebra.D K k • p)
        (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) := by
  simp only [wittExteriorDiff, LieModuleHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, WittTensorModule.coe_linearEquiv, WittTensorModule.coe_linearEquiv_symm,
    TensorProduct.map_tmul, weylSmulLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    WittTensorModule.tmul_def]

/-- `d_{d+1} ∘ d_d = 0`. -/
theorem wittExteriorDiff_comp_wittExteriorDiff (K : Type*) [CommRing K] (n d : ℕ) :
    (wittExteriorDiff K n (d + 1)).comp (wittExteriorDiff K n d) = 0 := by
  apply LieModuleHom.ext
  intro w
  induction w using WittTensorModule.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul p ω =>
    simp only [LieModuleHom.comp_apply, zero_apply, wittExteriorDiff_tmul, map_sum]
    have hanti : ∀ k l : Fin n,
        TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K l) (d + 1)
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) +
        TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1)
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K l) d ω) = 0 := fun k l ↦ by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_zero,
        TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ← mul_assoc, ← add_mul,
        ExteriorAlgebra.ι_add_mul_swap, zero_mul]
    have hdiag : ∀ k : Fin n,
        TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1)
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω) = 0 := fun k ↦ by
      apply Subtype.ext
      simp only [Submodule.coe_zero, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ← mul_assoc,
        ExteriorAlgebra.ι_sq_zero, zero_mul]
    let F : Fin n → Fin n →
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (⋀[K]^(d + 2) (Fin n → K)) :=
      fun k l ↦ WittTensorModule.tmul (WeylAlgebra.D K l • (WeylAlgebra.D K k • p))
        (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K l) (d + 1)
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d ω))
    change ∑ k : Fin n, ∑ l : Fin n, F k l = 0
    have hF_diag : ∀ k, F k k = 0 := fun k ↦ by simp [F, hdiag k]
    have hF_anti : ∀ k l, F k l + F l k = 0 := fun k l ↦ by
      dsimp only [F]
      rw [← mul_smul, ← mul_smul, WeylAlgebra.D_mul_D l k, ← WittTensorModule.tmul_add_right,
        hanti k l, WittTensorModule.tmul_zero_right]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter fun x : Fin n × Fin n ↦ x.1 < x.2) ∪
        ((Finset.univ.filter fun x : Fin n × Fin n ↦ x.1 = x.2) ∪
         (Finset.univ.filter fun x : Fin n × Fin n ↦ x.2 < x.1)) := by
      ext ⟨i, k⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy i k with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_union] at hx hy
      rcases hy with h | h <;> omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_filter] at hx hy; omega)]
    have hdiag_sum : (∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 = x.2),
        F x.1 x.2) = 0 :=
      Finset.sum_eq_zero fun ⟨i, k⟩ hx ↦ by
        have heq : i = k := (Finset.mem_filter.mp hx).2
        subst heq; exact hF_diag i
    rw [hdiag_sum, zero_add]
    have hgt_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.2 < x.1), F x.1 x.2) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 < x.2), F x.2 x.1 := by
      refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, k⟩ hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨i, k⟩ hx; refine ⟨(k, i), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro ⟨i, k⟩ _; rfl
    rw [hgt_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun ⟨i, k⟩ _ ↦ hF_anti i k

/-- The Koszul contracting homotopy `κ_{d+1} : F(P_0, ⋀^{d+1} K^n) →ₗ[K] F(P_0, ⋀^d K^n)` given by
`p ⊗ ω ↦ - ∑ j, (X_j • p) ⊗ (ι_{e_j^*} ω)` (using TauCeti's `koszulDifferential`). -/
def wittKoszulContraction (K : Type*) [CommRing K] (n d : ℕ) :
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^(d + 1) (Fin n → K)) →ₗ[K]
    WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^d (Fin n → K)) :=
  let P₀ := WeylAlgebra.CoPolyModule K (Fin n)
  let b := Pi.basisFun K (Fin n)
  ∑ j : Fin n,
    (WittTensorModule.linearEquiv K (Fin n) P₀ (⋀[K]^d (Fin n → K))).symm.toLinearMap.comp
      ((TensorProduct.map
        (-(weylSmulLinearMap K (Fin n) (WeylAlgebra.X K j)))
        (TauCeti.koszulDifferential (b.coord j) d)).comp
        (WittTensorModule.linearEquiv K (Fin n) P₀ (⋀[K]^(d + 1) (Fin n → K))).toLinearMap)

@[simp]
theorem wittKoszulContraction_tmul {K : Type*} [CommRing K] {n d : ℕ}
    (p : WeylAlgebra.CoPolyModule K (Fin n)) (ω : ⋀[K]^(d + 1) (Fin n → K)) :
    wittKoszulContraction K n d (WittTensorModule.tmul p ω) =
      ∑ j : Fin n, WittTensorModule.tmul (-(WeylAlgebra.X K j • p))
        (TauCeti.koszulDifferential ((Pi.basisFun K (Fin n)).coord j) d ω) := by
  simp only [wittKoszulContraction, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    WittTensorModule.coe_linearEquiv, WittTensorModule.coe_linearEquiv_symm,
    TensorProduct.map_tmul, LinearMap.neg_apply, weylSmulLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, WittTensorModule.tmul_def]

/-- **Koszul homotopy identity (degree `d + 1`)**:
`(d_d ∘ κ_d + κ_{d+1} ∘ d_{d+1})(\overline{D^β} ⊗ ω) = (β.degree + n - (d + 1)) • ...`
for `d + 1 ≤ n`. -/
theorem wittExteriorDiff_koszul_homotopy {K : Type*} [CommRing K] {n d : ℕ} (hd : d + 1 ≤ n)
    (β : Fin n →₀ ℕ) (ω : ⋀[K]^(d + 1) (Fin n → K)) :
    wittExteriorDiff K n d (wittKoszulContraction K n d
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) ω)) +
    wittKoszulContraction K n (d + 1) (wittExteriorDiff K n (d + 1)
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) ω)) =
      ((β.degree + (n - (d + 1)) : ℕ) : K) •
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) ω := by
  let b := Pi.basisFun K (Fin n)
  let p := WeylAlgebra.CoPolyModule.dMonomial K β
  rw [wittKoszulContraction_tmul, wittExteriorDiff_tmul, map_sum, map_sum]
  simp_rw [wittExteriorDiff_tmul, wittKoszulContraction_tmul]
  -- Swap sums in the first term so both sums are `∑ k, ∑ j`.
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦
    WittTensorModule.tmul (WeylAlgebra.D K k • -(WeylAlgebra.X K j • p))
      (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
        (TauCeti.koszulDifferential (b.coord j) d ω)))]
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ k : Fin n,
      (∑ j : Fin n,
        (WittTensorModule.tmul (WeylAlgebra.D K k • -(WeylAlgebra.X K j • p))
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
            (TauCeti.koszulDifferential (b.coord j) d ω)) +
         WittTensorModule.tmul (-(WeylAlgebra.X K j • (WeylAlgebra.D K k • p)))
          (TauCeti.koszulDifferential (b.coord j) (d + 1)
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1) ω)) :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (⋀[K]^(d + 1) (Fin n → K)))) =
      ((β k : K) • WittTensorModule.tmul p ω +
        WittTensorModule.tmul p ω) -
      WittTensorModule.tmul p
        (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
          (TauCeti.koszulDifferential (b.coord k) d ω)) := by
    intro k
    have hsplit : ∀ j : Fin n,
        (WittTensorModule.tmul (WeylAlgebra.D K k • -(WeylAlgebra.X K j • p))
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
            (TauCeti.koszulDifferential (b.coord j) d ω)) +
         WittTensorModule.tmul (-(WeylAlgebra.X K j • (WeylAlgebra.D K k • p)))
          (TauCeti.koszulDifferential (b.coord j) (d + 1)
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1) ω)) :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (⋀[K]^(d + 1) (Fin n → K))) =
        WittTensorModule.tmul (-(WeylAlgebra.X K j • (WeylAlgebra.D K k • p)))
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
              (TauCeti.koszulDifferential (b.coord j) d ω) +
            TauCeti.koszulDifferential (b.coord j) (d + 1)
              (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1) ω)) -
        if j = k then
          WittTensorModule.tmul p
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
              (TauCeti.koszulDifferential (b.coord k) d ω))
        else 0 := fun j ↦ by
      have hcomm : WeylAlgebra.D K k • -(WeylAlgebra.X K j • p) =
          -(WeylAlgebra.X K j • (WeylAlgebra.D K k • p)) - if j = k then p else 0 := by
        rw [smul_neg, ← mul_smul, ← mul_smul]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, WeylAlgebra.D_mul_X_self, add_smul, one_smul, neg_add,
            sub_eq_add_neg]
        · rw [ite_eq_right hjk, WeylAlgebra.D_mul_X_of_ne (Ne.symm hjk), sub_zero]
      rw [hcomm, WittTensorModule.tmul_sub_left, WittTensorModule.tmul_add_right]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]; abel
      · rw [ite_eq_right hjk, ite_eq_right hjk, WittTensorModule.tmul_zero_left, sub_zero, sub_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ k)]
    congr 1
    have hCAR : ∀ j : Fin n,
        TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
            (TauCeti.koszulDifferential (b.coord j) d ω) +
          TauCeti.koszulDifferential (b.coord j) (d + 1)
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1) ω) =
        (if j = k then (1 : K) else 0) • ω := fun j ↦ by
      have h := LinearMap.congr_fun
        (TauCeti.wedgeLeft_comp_koszulDifferential_add (φ := b.coord j) (stdBasisVec K k) d) ω
      have hcoord : b.coord j (stdBasisVec K k) = if j = k then 1 else 0 := by
        simp [b, stdBasisVec, Pi.single_apply, eq_comm]
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hcoord] using h
    simp_rw [hCAR]
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, one_smul]
      have hXD : -(WeylAlgebra.X K k • (WeylAlgebra.D K k • p)) = ((β k + 1 : ℕ) : K) • p := by
        dsimp only [p]
        rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial, WeylAlgebra.CoPolyModule.X_smul_dMonomial]
        simp
      rw [hXD, WittTensorModule.tmul_smul_left, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    · intro j _ hjk; rw [ite_eq_right hjk, zero_smul, WittTensorModule.tmul_zero_right]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hcombine : ∀ k : Fin n,
      (∑ j : Fin n,
        WittTensorModule.tmul (WeylAlgebra.D K k • -(WeylAlgebra.X K j • p))
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
            (TauCeti.koszulDifferential (b.coord j) d ω))) +
      (∑ j : Fin n,
        WittTensorModule.tmul (-(WeylAlgebra.X K j • (WeylAlgebra.D K k • p)))
          (TauCeti.koszulDifferential (b.coord j) (d + 1)
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) (d + 1) ω))) =
      ((β k : K) • WittTensorModule.tmul p ω + WittTensorModule.tmul p ω) -
      WittTensorModule.tmul p
        (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
          (TauCeti.koszulDifferential (b.coord k) d ω)) := fun k ↦ by
    rw [← Finset.sum_add_distrib]
    exact hinner k
  rw [Finset.sum_congr rfl fun k _ ↦ hcombine k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hnum : (∑ k : Fin n,
      (WittTensorModule.tmul p
        (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) d
          (TauCeti.koszulDifferential (b.coord k) d ω)) :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
          (⋀[K]^(d + 1) (Fin n → K)))) =
      ((d + 1 : ℕ) : K) • WittTensorModule.tmul p ω := by
    have hsum_tmul : ∀ (s : Finset (Fin n)) (f : Fin n → ⋀[K]^(d + 1) (Fin n → K)),
        (∑ k ∈ s, (WittTensorModule.tmul p (f k) :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (⋀[K]^(d + 1) (Fin n → K)))) =
        WittTensorModule.tmul p (∑ k ∈ s, f k) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, WittTensorModule.tmul_add_right, ih]
    rw [hsum_tmul]
    have hN := LinearMap.congr_fun (b.sum_wedgeLeft_comp_koszulDifferential_coord d) ω
    have hb_eq : ∀ k : Fin n, b k = stdBasisVec K k := fun k ↦ by
      simp [b, stdBasisVec, Pi.basisFun_apply]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hb_eq] at hN
    rw [hN, ← Nat.cast_smul_eq_nsmul K, WittTensorModule.tmul_smul_right]
  rw [hnum, ← Nat.cast_smul_eq_nsmul K n]
  have hdeg : (∑ k : Fin n, (β k : K)) = (β.degree : K) := by
    rw [← Nat.cast_sum, Finsupp.degree]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi).symm
  rw [hdeg, ← add_smul, ← sub_smul]
  congr 1
  symm
  rw [Nat.cast_add, Nat.cast_sub hd]
  push_cast
  ring

/-- **Degree-zero Koszul homotopy**:
`(κ_0 ∘ d_0)(\overline{D^β} ⊗ ω) = (β.degree + n) • (\overline{D^β} ⊗ ω)`. -/
theorem wittExteriorDiff_koszul_homotopy_zero {K : Type*} [CommRing K] {n : ℕ}
    (β : Fin n →₀ ℕ) (ω : ⋀[K]^0 (Fin n → K)) :
    wittKoszulContraction K n 0 (wittExteriorDiff K n 0
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) ω)) =
      ((β.degree + n : ℕ) : K) •
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) ω := by
  let b := Pi.basisFun K (Fin n)
  let p := WeylAlgebra.CoPolyModule.dMonomial K β
  rw [wittExteriorDiff_tmul, map_sum]
  simp_rw [wittKoszulContraction_tmul]
  have hinner : ∀ k : Fin n,
      (∑ j : Fin n,
        (WittTensorModule.tmul (-(WeylAlgebra.X K j • (WeylAlgebra.D K k • p)))
          (TauCeti.koszulDifferential (b.coord j) 0
            (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) 0 ω)) :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
            (⋀[K]^0 (Fin n → K)))) =
      ((β k + 1 : ℕ) : K) • WittTensorModule.tmul p ω := fun k ↦ by
    have hCAR : ∀ j : Fin n,
        TauCeti.koszulDifferential (b.coord j) 0
          (TauCeti.ExteriorAlgebra.wedgeLeft (stdBasisVec K k) 0 ω) =
        (if j = k then (1 : K) else 0) • ω := fun j ↦ by
      have h := LinearMap.congr_fun
        (TauCeti.koszulDifferential_comp_wedgeLeft_zero (φ := b.coord j) (stdBasisVec K k)) ω
      have hcoord : b.coord j (stdBasisVec K k) = if j = k then 1 else 0 := by
        simp [b, stdBasisVec, Pi.single_apply, eq_comm]
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hcoord] using h
    simp_rw [hCAR]
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, one_smul]
      have hXD : -(WeylAlgebra.X K k • (WeylAlgebra.D K k • p)) = ((β k + 1 : ℕ) : K) • p := by
        dsimp only [p]
        rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial, WeylAlgebra.CoPolyModule.X_smul_dMonomial]
        simp
      rw [hXD, WittTensorModule.tmul_smul_left]
    · intro j _ hjk; rw [ite_eq_right hjk, zero_smul, WittTensorModule.tmul_zero_right]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.sum_smul]
  congr 1
  have hdeg : (∑ k : Fin n, β k) = β.degree := by
    rw [Finsupp.degree]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi).symm
  rw [← Nat.cast_sum, Finset.sum_add_distrib, hdeg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- Exactness of `d_d` and `d_{d+1}` in positive `P_0`-degrees: for `d + 1 ≤ n`, every element of
`ker (wittExteriorDiff K n (d + 1))` lying in `⨆_{m ≥ 1} F_m` (i.e. `coPolyCoeff 0 w = 0`) lies in
`(wittExteriorDiff K n d).range`. -/
theorem mem_range_wittExteriorDiff_of_mem_ker {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    (hd : d + 1 ≤ n)
    {w : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
      (⋀[K]^(d + 1) (Fin n → K))}
    (hker : wittExteriorDiff K n (d + 1) w = 0)
    (hdeg : coPolyCoeff K (Fin n) (⋀[K]^(d + 1) (Fin n → K)) 0 w = 0) :
    w ∈ (wittExteriorDiff K n d).range := by
  -- Decompose `w` into homogeneous degree pieces `w = ∑_{m < N} w_m` with `w_0 = 0`.
  obtain ⟨N, hN⟩ := eq_sum_coPolyGradeProj w
  have hw_eq : w = ∑ m ∈ Finset.range N, coPolyGradeProj K (Fin n) (⋀[K]^(d + 1) (Fin n → K)) m w :=
    hN
  -- On `coPolyGrade m` (`m ≥ 1`), `d_d ∘ κ_d + κ_{d+1} ∘ d_{d+1} = (m + (n - (d+1))) • id`.
  have hhom_grade : ∀ (m : ℕ)
      (z : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (⋀[K]^(d + 1) (Fin n → K))),
      z ∈ coPolyGrade K (Fin n) (⋀[K]^(d + 1) (Fin n → K)) m →
      wittExteriorDiff K n d (wittKoszulContraction K n d z) +
        wittKoszulContraction K n (d + 1) (wittExteriorDiff K n (d + 1) z) =
        ((m + (n - (d + 1)) : ℕ) : K) • z := by
    intro m z hz
    let g := (coPolyFinsuppEquiv K (Fin n) (⋀[K]^(d + 1) (Fin n → K))).symm z
    have hz_eq : z = ∑ β ∈ g.support,
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
      have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
      conv_lhs => rw [← (coPolyFinsuppEquiv K (Fin n) _).apply_symm_apply z]
      change coPolyFinsuppEquiv K (Fin n) _ g = _
      conv_lhs => rw [hg]
      rw [map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K (Fin n) _ β (g β)
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hz_eq]
    rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβm : β.degree = m := by
      by_contra hne
      have h0 : g β = 0 := by
        rw [← coPolyCoeff_eq_finsuppEquiv_symm]
        exact (mem_coPolyGrade_iff.mp hz) β hne
      exact Finsupp.mem_support_iff.mp hβ h0
    rw [wittExteriorDiff_koszul_homotopy hd β (g β), hβm]
  -- `d_{d+1}` maps `coPolyGrade m` into `coPolyGrade (m + 1)`.
  have hdiff_grade : ∀ (m : ℕ)
      (z : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (⋀[K]^(d + 1) (Fin n → K))),
      z ∈ coPolyGrade K (Fin n) (⋀[K]^(d + 1) (Fin n → K)) m →
      wittExteriorDiff K n (d + 1) z ∈
        coPolyGrade K (Fin n) (⋀[K]^(d + 2) (Fin n → K)) (m + 1) := by
    intro m z hz
    let g := (coPolyFinsuppEquiv K (Fin n) (⋀[K]^(d + 1) (Fin n → K))).symm z
    have hz_eq : z = ∑ β ∈ g.support,
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
      have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
      conv_lhs => rw [← (coPolyFinsuppEquiv K (Fin n) _).apply_symm_apply z]
      change coPolyFinsuppEquiv K (Fin n) _ g = _
      conv_lhs => rw [hg]
      rw [map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K (Fin n) _ β (g β)
    rw [hz_eq, map_sum]
    refine Submodule.sum_mem _ fun β hβ ↦ ?_
    have hβm : β.degree = m := by
      by_contra hne
      have h0 : g β = 0 := by
        rw [← coPolyCoeff_eq_finsuppEquiv_symm]
        exact (mem_coPolyGrade_iff.mp hz) β hne
      exact Finsupp.mem_support_iff.mp hβ h0
    rw [wittExteriorDiff_tmul]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [WeylAlgebra.CoPolyModule.D_smul_dMonomial]
    have hdeg_add : (β + Finsupp.single k 1).degree = m + 1 := by
      have hsum : ∀ γ : Fin n →₀ ℕ, γ.degree = ∑ x : Fin n, γ x := fun γ ↦ by
        simp only [Finsupp.degree]
        exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
          Finsupp.notMem_support_iff.mp hx
      have h1 : (β + Finsupp.single k 1).degree =
          β.degree + (Finsupp.single k 1 : Fin n →₀ ℕ).degree := by
        rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]; rfl
      rw [h1, Finsupp.degree_single, hβm]
    exact tmul_dMonomial_mem_coPolyGrade hdeg_add _
  -- Since `d_{d+1} w = 0`, each homogeneous piece `w_m` satisfies `d_{d+1} w_m = 0`.
  have hker_m : ∀ m ∈ Finset.range N,
      wittExteriorDiff K n (d + 1)
        (coPolyGradeProj K (Fin n) (⋀[K]^(d + 1) (Fin n → K)) m w) = 0 := by
    intro m hm
    have hproj := congrArg
      (coPolyGradeProj K (Fin n) (⋀[K]^(d + 2) (Fin n → K)) (m + 1)) hker
    rw [map_zero, hw_eq, map_sum, map_sum] at hproj
    rw [Finset.sum_eq_single m] at hproj
    · rwa [coPolyGradeProj_eq_self
        (hdiff_grade m _ (coPolyGradeProj_mem K (Fin n) _ m w))] at hproj
    · intro k _ hkm
      have hk_mem := hdiff_grade k _ (coPolyGradeProj_mem K (Fin n) _ k w)
      apply (coPolyFinsuppEquiv K (Fin n) (⋀[K]^(d + 2) (Fin n → K))).symm.injective
      ext α
      rw [map_zero, Finsupp.zero_apply, ← coPolyCoeff_eq_finsuppEquiv_symm,
        coPolyCoeff_coPolyGradeProj]
      by_cases hα : α.degree = m + 1
      · rw [ite_eq_left hα, (mem_coPolyGrade_iff.mp hk_mem) α (by omega)]
      · rw [ite_eq_right hα]
    · intro hnot; exact absurd hm hnot
  -- Show each `w_m` lies in `d_d.range` (`m = 0` vanishes, `m ≥ 1` uses Koszul homotopy).
  rw [hw_eq]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hw0 : coPolyGradeProj K (Fin n) (⋀[K]^(d + 1) (Fin n → K)) 0 w = 0 := by
      apply (coPolyFinsuppEquiv K (Fin n) (⋀[K]^(d + 1) (Fin n → K))).symm.injective
      ext α
      rw [map_zero, Finsupp.zero_apply, ← coPolyCoeff_eq_finsuppEquiv_symm,
        coPolyCoeff_coPolyGradeProj]
      by_cases hα : α.degree = 0
      · rw [ite_eq_left hα, (Finsupp.degree_eq_zero_iff α).mp hα, hdeg]
      · rw [ite_eq_right hα]
    rw [hw0]; exact Submodule.zero_mem _
  · have hpos : 0 < m + (n - (d + 1)) := by omega
    have hne : ((m + (n - (d + 1)) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhom := hhom_grade m _ (coPolyGradeProj_mem K (Fin n) _ m w)
    rw [hker_m m hm, map_zero, add_zero] at hhom
    refine ⟨((m + (n - (d + 1)) : ℕ) : K)⁻¹ •
        wittKoszulContraction K n d (coPolyGradeProj K (Fin n) _ m w), ?_⟩
    rw [map_smul, hhom, inv_smul_smul₀ hne]

/-- The subspace `L_n(P_0, r)` of `F(P_0, ⋀^r K^n)` defined in L667–669: `0` for `r = 0`, and
`span { ∑_k (D_k • p) ⊗ (e_k ∧ e_{i_2} ∧ ⋯ ∧ e_{i_r}) }` for `r ≥ 1`. -/
def wittLnExterior (K : Type*) [CommRing K] (n : ℕ) :
    (r : ℕ) → Submodule K
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^r (Fin n → K)))
  | 0 => ⊥
  | d + 1 => Submodule.span K
      { w | ∃ (p : WeylAlgebra.CoPolyModule K (Fin n)) (idx : Fin d → Fin n),
          w = ∑ k : Fin n, WittTensorModule.tmul (WeylAlgebra.D K k • p)
            (exteriorPower.ιMulti K (d + 1)
              (Fin.cons (stdBasisVec K k) fun a ↦ stdBasisVec K (idx a))) }

private lemma tmul_sum_right_aux {K σ P M ι : Type*} [CommRing K] [AddCommGroup P] [Module K P]
    [AddCommGroup M] [Module K M] (p : P) (s : Finset ι) (f : ι → M) :
    (WittTensorModule.tmul p (∑ i ∈ s, f i) : WittTensorModule K σ P M) =
      ∑ i ∈ s, WittTensorModule.tmul p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WittTensorModule.tmul_add_right, ih]

/-- For `r = d + 1`, `wittLnExterior K n (d + 1)` coincides identically with the range of the
`W_n^+`-Lie module homomorphism `wittExteriorDiff K n d`. -/
theorem wittLnExterior_succ_eq_range (K : Type*) [CommRing K] (n d : ℕ) :
    wittLnExterior K n (d + 1) = (wittExteriorDiff K n d).range.toSubmodule := by
  apply le_antisymm
  · rw [wittLnExterior, Submodule.span_le]
    rintro w ⟨p, idx, rfl⟩
    refine ⟨WittTensorModule.tmul p
      (exteriorPower.ιMulti K d fun a ↦ stdBasisVec K (idx a)), ?_⟩
    rw [wittExteriorDiff_tmul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
  · rintro _ ⟨z, rfl⟩
    induction z using WittTensorModule.induction_on with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul p ω =>
      let b := (Pi.basisFun K (Fin n)).exteriorPower d
      have hb_eq : ∀ s : Set.powersetCard (Fin n) d,
          b s = exteriorPower.basisWedge K s.1 s.2 := fun s ↦ by
        change ((Pi.basisFun K (Fin n)).exteriorPower d) s = _
        rw [exteriorPower.basis_apply]
        exact (exteriorPower.basisWedge_eq_ιMulti_family s.1 s.2).symm
      have hω : ω = ∑ s ∈ (b.repr ω).support,
          b.repr ω s • exteriorPower.basisWedge K s.1 s.2 := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum, hb_eq] using
          (b.linearCombination_repr ω).symm
      rw [hω, tmul_sum_right_aux, map_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [WittTensorModule.tmul_smul_right, map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hcard : s.1.card = d := s.2
      rw [wittExteriorDiff_tmul, exteriorPower.basisWedge_eq_ιMulti s.1 hcard]
      apply Submodule.subset_span
      refine ⟨p, fun a ↦ s.1.orderEmbOfFin hcard a, ?_⟩
      exact Finset.sum_congr rfl fun k _ ↦ by rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]

/-- The `W_n^+`-Lie submodule `L_n(P_0, r)` inside `F(P_0, ⋀^r K^n)`: `⊥` for `r = 0`, and
`(wittExteriorDiff K n d).range` for `r = d + 1`. -/
def wittLnExteriorLieSubmodule (K : Type*) [CommRing K] (n : ℕ) :
    (r : ℕ) → LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^r (Fin n → K)))
  | 0 => ⊥
  | d + 1 => (wittExteriorDiff K n d).range

theorem wittLnExteriorLieSubmodule_succ (K : Type*) [CommRing K] (n d : ℕ) :
    wittLnExteriorLieSubmodule K n (d + 1) = (wittExteriorDiff K n d).range := by
  rfl

theorem wittLnExteriorLieSubmodule_toSubmodule (K : Type*) [CommRing K] (n r : ℕ) :
    (wittLnExteriorLieSubmodule K n r).toSubmodule = wittLnExterior K n r := by
  cases r with
  | zero => rfl
  | succ d => exact (wittLnExterior_succ_eq_range K n d).symm

/-- The subspace `\tilde{L}_n(P_0, r) = { v ∈ F(P_0, ⋀^r K^n) | W_n^+ · v ⊆ L_n(P_0, r) }`
defined in L670–671. -/
def wittTildeLnExterior (K : Type*) [CommRing K] (n r : ℕ) :
    LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^r (Fin n → K))) where
  carrier := { v | ∀ D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
    ⁅D, v⁆ ∈ wittLnExteriorLieSubmodule K n r }
  add_mem' ha hb D := by
    rw [lie_add]; exact (wittLnExteriorLieSubmodule K n r).add_mem (ha D) (hb D)
  zero_mem' D := by rw [lie_zero]; exact (wittLnExteriorLieSubmodule K n r).zero_mem
  smul_mem' c _ hv D := by
    rw [lie_smul]; exact (wittLnExteriorLieSubmodule K n r).smul_mem c (hv D)
  lie_mem {D₁ v} hv D₂ := by
    rw [leibniz_lie]
    exact (wittLnExteriorLieSubmodule K n r).add_mem (hv ⁅D₂, D₁⁆)
      ((wittLnExteriorLieSubmodule K n r).lie_mem (hv D₂))

@[simp, grind =]
theorem mem_wittTildeLnExterior_iff {K : Type*} [CommRing K] {n r : ℕ}
    {v : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) (⋀[K]^r (Fin n → K))} :
    v ∈ wittTildeLnExterior K n r ↔
      ∀ D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
        ⁅D, v⁆ ∈ wittLnExterior K n r := by
  simp only [← wittLnExteriorLieSubmodule_toSubmodule]
  rfl

/-- Transport `wittLnExteriorLieSubmodule` along `\eqref{Impo-Isomorphism}` to `F(P_0, V(δ_r, r))`.
-/
def wittLnSubmodule (K : Type*) [Field K] [CharZero K] (n r : ℕ) (hr : r ≤ n) :
    LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) :=
  (wittLnExteriorLieSubmodule K n r).map
    (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
      (exteriorPowerEquivGlIrreducible K n r hr)).toLieModuleHom

theorem wittLnSubmodule_def (K : Type*) [Field K] [CharZero K] (n r : ℕ) (hr : r ≤ n) :
    wittLnSubmodule K n r hr =
      (wittLnExteriorLieSubmodule K n r).map
        (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
          (exteriorPowerEquivGlIrreducible K n r hr)).toLieModuleHom := by
  rfl

/-- Transport `wittTildeLnExterior` along `\eqref{Impo-Isomorphism}` to `F(P_0, V(δ_r, r))`:
`\tilde{L}_n(P_0, r) = { v ∈ F(P_0, V(δ_r, r)) | W_n^+ · v ⊆ L_n(P_0, r) }`. -/
def wittTildeLnSubmodule (K : Type*) [Field K] [CharZero K] (n r : ℕ) (hr : r ≤ n) :
    LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
        (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))) where
  carrier := { v | ∀ D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
    ⁅D, v⁆ ∈ wittLnSubmodule K n r hr }
  add_mem' ha hb D := by rw [lie_add]; exact (wittLnSubmodule K n r hr).add_mem (ha D) (hb D)
  zero_mem' D := by rw [lie_zero]; exact (wittLnSubmodule K n r hr).zero_mem
  smul_mem' c _ hv D := by rw [lie_smul]; exact (wittLnSubmodule K n r hr).smul_mem c (hv D)
  lie_mem {D₁ v} hv D₂ := by
    rw [leibniz_lie]
    exact (wittLnSubmodule K n r hr).add_mem (hv ⁅D₂, D₁⁆)
      ((wittLnSubmodule K n r hr).lie_mem (hv D₂))

@[simp, grind =]
theorem mem_wittTildeLnSubmodule_iff {K : Type*} [Field K] [CharZero K] {n r : ℕ} (hr : r ≤ n)
    {v : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n))
      (TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n))} :
    v ∈ wittTildeLnSubmodule K n r hr ↔
      ∀ D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
        ⁅D, v⁆ ∈ wittLnSubmodule K n r hr := by
  rfl

theorem wittTildeLnSubmodule_eq_map_wittTildeLnExterior (K : Type*) [Field K] [CharZero K]
    (n r : ℕ) (hr : r ≤ n) :
    wittTildeLnSubmodule K n r hr =
      (wittTildeLnExterior K n r).map
        (WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
          (exteriorPowerEquivGlIrreducible K n r hr)).toLieModuleHom := by
  let e := WittTensorModule.congrRight (WeylAlgebra.CoPolyModule K (Fin n))
    (exteriorPowerEquivGlIrreducible K n r hr)
  ext v
  simp only [mem_wittTildeLnSubmodule_iff, LieSubmodule.mem_map, wittLnSubmodule]
  constructor
  · intro hv
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    intro D
    obtain ⟨y, hy, hy_eq⟩ := hv D
    have hmap : e ⁅D, e.symm v⁆ = ⁅D, e (e.symm v)⁆ := e.toLieModuleHom.map_lie D (e.symm v)
    have heq : ⁅D, e.symm v⁆ = y := e.injective <| by
      rw [hmap, e.apply_symm_apply]
      exact hy_eq.symm
    exact heq ▸ hy
  · rintro ⟨u, hu, rfl⟩ D
    exact ⟨⁅D, u⁆, hu D, e.toLieModuleHom.map_lie D u⟩

end ExteriorDiffAndKoszul

end Papers.arxiv_2506_18262
