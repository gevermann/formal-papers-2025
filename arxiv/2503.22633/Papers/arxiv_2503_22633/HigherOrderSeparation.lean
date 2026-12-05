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

public import Papers.arxiv_2503_22633.HigherOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.Minrank
import Papers.arxiv_2503_22633.PolytopeProps

/-!
# Moment Polytope Separation and Non-Maximality for Iterated Matrix Multiplication

This module formalizes Theorem 1.6 (`cor:it-mat`), the MPS quantum marginal separation
corollary (Corollary 1.7), and non-maximality of `Δ(M_n^k)` in `Δ((ℂ^{n²})^{⊗ k})` from
Sections 1 and 4.1 of `arXiv:2503.22633`:
- `restrictsToK_unitTensorK_succ`: `U_c^{k+1} ≥ U_c^k ⊗ e₁` for `k ≥ 1, c ≥ 1`;
- `mem_momentPolytopeK_tensorWithVecK`: lifting `Δ(T)` into `Δ(T')` via `T' ≥ T ⊗ e₁`;
- `theorem_iter_matmul_separation`: `(u₂, u_{c-1}, u_c, u₁, ..., u₁) ∈ Δ(U_c^k) \ Δ(M_n^k)` for
  `k ≥ 3`, `n ≥ 1`, `n² - n + 1 < c ≤ n²`;
- `corollary_mps_marginal_separation`: quantum marginal / MPS expressivity separation;
- `corollary_IMM_polytope_not_maximal`: `Δ(M_n^k) ⊊ Δ((ℂ^{n²})^{⊗ k})` for `k ≥ 3`, `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-- Zero-padding (or truncation) of an order-`k` point tuple across modes. -/
@[expose] def padPointK {k : ℕ} {dims dims' : Fin k → ℕ}
    (p : ∀ m : Fin k, Fin (dims m) → ℝ) : ∀ m : Fin k, Fin (dims' m) → ℝ :=
  fun m => padVec (dims' m) (p m)

/-- Separating marginal point `(u₂, u_{c-1}, u_c, u₁, ..., u₁)` padded to length `d` in each
of `k` subsystems. -/
@[expose] noncomputable def iterMatmulSepPoint (k c d : ℕ) : ∀ _ : Fin k, Fin d → ℝ :=
  fun m =>
    if m.1 = 0 then padVec d (uniformVec 2)
    else if m.1 = 1 then padVec d (uniformVec (c - 1))
    else if m.1 = 2 then padVec d (uniformVec c)
    else padVec d (uniformVec 1)

private def snocSep {k : ℕ} {d : ℕ} (y : Fin k → Fin d) (a : Fin d) : Fin (k + 1) → Fin d :=
  @Fin.snoc k (fun _ => Fin d) y a

theorem restrictsToK_unitTensorK_succ {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    let e0 : Fin c := ⟨0, hc⟩
    RestrictsToK (unitTensorK (k + 1) c)
      (tensorWithVecK (dims := fun _ : Fin (k + 1) => c) (unitTensorK k c) (Pi.single e0 1)) := by
  intro e0
  let eVec0 : Fin c → ℂ := Pi.single e0 1
  let E : Matrix (Fin c) (Fin c) ℂ := Matrix.of fun i _ => if i = e0 then 1 else 0
  refine ⟨fun m => if m = Fin.last k then E else 1, ?_⟩
  ext x
  rw [mapK_if_last_const E (unitTensorK (k + 1) c) x]
  simp only [tensorWithVecK_apply, unitTensorK_apply]
  by_cases hxL : x (Fin.last k) = e0
  · simp only [hxL, Pi.single_eq_same, mul_one]
    let y0 : Fin c := x (⟨0, hk⟩ : Fin k).castSucc
    rw [Finset.sum_eq_single y0]
    · have hE : E e0 y0 = 1 := by simp [E]
      rw [hE, one_mul]
      congr 1
      exact propext
        ⟨fun h m₁ m₂ => by
          simpa [Fin.snoc_castSucc] using h m₁.castSucc m₂.castSucc,
         fun h m₁ m₂ => by
          refine Fin.lastCases ?_ (fun m₁' => ?_) m₁ <;>
            refine Fin.lastCases ?_ (fun m₂' => ?_) m₂
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (h m₂' ⟨0, hk⟩).symm
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact h m₁' ⟨0, hk⟩
          · simp only [Fin.snoc_castSucc]
            exact h m₁' m₂'⟩
    · intro yL _ hyL
      have hneg : ¬ ∀ m₁ m₂ : Fin (k + 1),
          @Fin.snoc k (fun _ => Fin c) (fun ℓ => x ℓ.castSucc) yL m₁ =
            @Fin.snoc k (fun _ => Fin c) (fun ℓ => x ℓ.castSucc) yL m₂ := by
        intro h
        have hEq := h (⟨0, hk⟩ : Fin k).castSucc (Fin.last k)
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hEq
        exact hyL hEq.symm
      simp [hneg]
    · simp
  · simp only [Pi.single_eq_of_ne hxL, mul_zero]
    exact Finset.sum_eq_zero fun yL _ => by simp [E, hxL]

theorem mem_momentPolytopeK_tensorWithVecK {k d : ℕ} (hd : 1 ≤ d)
    (T : TensorK (fun _ : Fin k => d))
    (T' : TensorK (fun _ : Fin (k + 1) => d))
    (e0 : Fin d)
    (hres : RestrictsToK T'
      (tensorWithVecK (dims := fun _ : Fin (k + 1) => d) T (Pi.single e0 1)))
    {q : Fin k → Fin d → ℝ} (hq : q ∈ momentPolytopeK T) :
    (@Fin.snoc k (fun _ => Fin d → ℝ) q (padVec d (uniformVec 1))) ∈
      momentPolytopeK T' := by
  let eVec0 : Fin d → ℂ := Pi.single e0 1
  rcases hq with ⟨S, hS_mem, hS_ne, hS_spec⟩
  have hcont_tens : Continuous
      (fun R : TensorK (fun _ : Fin k => d) =>
        tensorWithVecK (dims := fun _ : Fin (k + 1) => d) R eVec0) := by
    simp_rw [tensorWithVecK_eq]; fun_prop
  have heVec0_norm : ∑ a : Fin d, ‖eVec0 a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single e0]
    · simp [eVec0]
    · intro a _ ha; simp [eVec0, ha]
    · simp
  have hS_tens_mem : tensorWithVecK (dims := fun _ : Fin (k + 1) => d) S eVec0 ∈
      closure (glOrbitK (tensorWithVecK (dims := fun _ : Fin (k + 1) => d) T eVec0)) := by
    have himg := image_closure_subset_closure_image hcont_tens ⟨S, hS_mem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    let g' : GLK (fun _ : Fin (k + 1) => d) :=
      @Fin.snoc k (fun _ => Matrix.GeneralLinearGroup (Fin d) ℂ) g 1
    refine ⟨g', ?_⟩
    ext x
    dsimp only
    simp only [glActionK_eq, mapK_apply, tensorWithVecK_apply]
    let splitX : (Fin (k + 1) → Fin d) ≃ ((Fin k → Fin d) × Fin d) :=
      { toFun := fun z => (fun ℓ => z ℓ.castSucc, z (Fin.last k))
        invFun := fun p => snocSep p.1 p.2
        left_inv := fun z => funext fun ℓ => Fin.lastCases (by simp [snocSep])
          (fun j => by simp [snocSep]) ℓ
        right_inv := fun p => Prod.ext (funext fun ℓ => by simp [snocSep])
          (by simp [snocSep]) }
    have hsplit_g :
        (∑ z : (Fin (k + 1) → Fin d),
          (∏ m : Fin (k + 1), (g' m).1 (x m) (z m)) *
            (T (fun ℓ => z ℓ.castSucc) * eVec0 (z (Fin.last k)))) =
        ∑ y : (Fin k → Fin d), ∑ a : Fin d,
          (∏ m : Fin (k + 1), (g' m).1 (x m) (splitX.symm (y, a) m)) *
            (T (fun ℓ => (splitX.symm (y, a)) ℓ.castSucc) *
              eVec0 ((splitX.symm (y, a)) (Fin.last k))) := by
      trans ∑ p : (Fin k → Fin d) × Fin d,
          (∏ m : Fin (k + 1), (g' m).1 (x m) (splitX.symm p m)) *
            (T (fun ℓ => (splitX.symm p) ℓ.castSucc) *
              eVec0 ((splitX.symm p) (Fin.last k)))
      · refine Fintype.sum_equiv splitX _ _ fun z => ?_
        exact congrArg (fun u : Fin (k + 1) → Fin d =>
          (∏ m : Fin (k + 1), (g' m).1 (x m) (u m)) *
            (T (fun ℓ => u ℓ.castSucc) * eVec0 (u (Fin.last k))))
          (splitX.left_inv z).symm
      · exact Fintype.sum_prod_type _
    change (∑ z : (Fin (k + 1) → Fin d), _) = _
    rw [hsplit_g]
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (x (Fin.last k))]
    · rw [Fin.prod_univ_castSucc]
      have hlast_g : (g' (Fin.last k)).1 (x (Fin.last k))
          (splitX.symm (y, x (Fin.last k)) (Fin.last k)) = 1 := by
        simp [g', splitX, snocSep]
      have hprod_g :
          (∏ m : Fin k, (g' m.castSucc).1 (x m.castSucc)
            (splitX.symm (y, x (Fin.last k)) m.castSucc)) =
          ∏ m : Fin k, (g m).1 (x m.castSucc) (y m) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        simp [g', splitX, snocSep]
      rw [hlast_g, hprod_g, mul_one]
      have h1 : (fun ℓ : Fin k => splitX.symm (y, x (Fin.last k)) ℓ.castSucc) = y :=
        funext fun ℓ => by simp [splitX, snocSep]
      have h2 : splitX.symm (y, x (Fin.last k)) (Fin.last k) = x (Fin.last k) := by
        simp [splitX, snocSep]
      rw [h1, h2, mul_assoc]
    · intro a _ ha
      have hlast0 : (g' (Fin.last k)).1 (x (Fin.last k)) (splitX.symm (y, a) (Fin.last k)) = 0 := by
        simp [g', splitX, snocSep, Ne.symm ha]
      have hprod0 : (∏ ℓ : Fin (k + 1), (g' ℓ).1 (x ℓ) (splitX.symm (y, a) ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Fin.last k)) hlast0
      rw [hprod0, zero_mul]
    · simp
  have hcl_sub := closure_glOrbitK_mono_of_mem (restrictsToK_subset_closure_glOrbitK hres)
  have hmem_T' : tensorWithVecK (dims := fun _ : Fin (k + 1) => d) S eVec0 ∈
      closure (glOrbitK T') :=
    hcl_sub hS_tens_mem
  have hne_tens : tensorWithVecK (dims := fun _ : Fin (k + 1) => d) S eVec0 ≠ 0 :=
    fun h0 => hS_ne (by
      ext y
      have hy := congr_fun h0 (snocSep y e0)
      simpa [tensorWithVecK_apply, snocSep, eVec0] using hy)
  refine ⟨tensorWithVecK (dims := fun _ : Fin (k + 1) => d) S eVec0, hmem_T', hne_tens, ?_⟩
  ext m i
  refine Fin.lastCases ?_ (fun m' => ?_) m
  · have hnorm :
        normSqK (tensorWithVecK (dims := fun _ : Fin (k + 1) => d) S eVec0) = normSqK S := by
      let splitX : (Fin (k + 1) → Fin d) ≃ ((Fin k → Fin d) × Fin d) :=
        { toFun := fun z => (fun ℓ => z ℓ.castSucc, z (Fin.last k))
          invFun := fun p => snocSep p.1 p.2
          left_inv := fun z => funext fun ℓ => Fin.lastCases (by simp [snocSep])
            (fun j => by simp [snocSep]) ℓ
          right_inv := fun p => Prod.ext (funext fun ℓ => by simp [snocSep])
            (by simp [snocSep]) }
      rw [normSqK_eq, normSqK_eq]; simp_rw [tensorWithVecK_apply]
      have hsplit :
          (∑ x : (Fin (k + 1) → Fin d),
            ‖S (fun ℓ => x ℓ.castSucc) * eVec0 (x (Fin.last k))‖ ^ 2) =
          ∑ p : (Fin k → Fin d) × Fin d,
            ‖S (fun ℓ => (splitX.symm p) ℓ.castSucc) *
              eVec0 ((splitX.symm p) (Fin.last k))‖ ^ 2 := by
        refine Fintype.sum_equiv splitX _ _ fun z => ?_
        exact congrArg (fun u : Fin (k + 1) → Fin d =>
          ‖S (fun ℓ => u ℓ.castSucc) * eVec0 (u (Fin.last k))‖ ^ 2) (splitX.left_inv z).symm
      change (∑ x : (Fin (k + 1) → Fin d), _) = _
      rw [hsplit, Fintype.sum_prod_type]
      have hterm : (∑ y : (Fin k → Fin d), ∑ a : Fin d,
          ‖S (fun ℓ => (splitX.symm (y, a)) ℓ.castSucc) *
            eVec0 ((splitX.symm (y, a)) (Fin.last k))‖ ^ 2) =
          ∑ y : (Fin k → Fin d), ‖S y‖ ^ 2 * ∑ a : Fin d, ‖eVec0 a‖ ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [splitX, snocSep, mul_pow]
      rw [hterm, heVec0_norm]
      simp
    have hnorm_pos : normSqK S ≠ 0 := ne_of_gt (normSqK_pos_iff.mpr hS_ne)
    let eInit : ({ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin d) ≃ (Fin k → Fin d) :=
      { toFun := fun rest ℓ => rest ⟨ℓ.castSucc, Fin.castSucc_lt_last ℓ |>.ne⟩
        invFun := fun y ⟨ℓ, hne⟩ => y ⟨ℓ.1, Fin.val_lt_last hne⟩
        left_inv := fun rest => funext fun ⟨ℓ, hne⟩ => rfl
        right_inv := fun y => funext fun ℓ => rfl }
    let P_last : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun a : Fin d => if a = e0 then 1 else 0
    have hm_last :
        momentMarginalK (tensorWithVecK (dims := fun _ : Fin (k + 1) => d) S eVec0) (Fin.last k) =
          P_last := by
      ext a b
      simp only [momentMarginalK_eq, hnorm, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, flatteningK_apply, tensorWithVecK_apply, P_last,
        Matrix.diagonal_apply]
      have hsum_val :
          (∑ y : Fin k → Fin d, star (S y * eVec0 a) * (S y * eVec0 b)) =
          (normSqK S : ℂ) * (star (eVec0 a) * eVec0 b) := by
        rw [normSqK_eq]
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul, Complex.star_def,
          show (starRingEnd ℂ (eVec0 a) * starRingEnd ℂ (S y)) * (S y * eVec0 b) =
            (starRingEnd ℂ (S y) * S y) * (starRingEnd ℂ (eVec0 a) * eVec0 b) by ring,
          Complex.conj_mul', Complex.ofReal_pow, ← Complex.star_def]
      have hno : ∀ ℓ : Fin k, ℓ.castSucc ≠ Fin.last k := fun ℓ => Fin.castSucc_lt_last ℓ |>.ne
      simp only [hno, ↓reduceDIte]
      have hflat_eq :
          (∑ rest : {ℓ : Fin (k + 1) // ℓ ≠ Fin.last k} → Fin d,
            star (S (fun ℓ : Fin k => rest ⟨ℓ.castSucc, hno ℓ⟩) * eVec0 a) *
              (S (fun ℓ : Fin k => rest ⟨ℓ.castSucc, hno ℓ⟩) * eVec0 b)) =
          ∑ y : Fin k → Fin d, star (S y * eVec0 a) * (S y * eVec0 b) :=
        Fintype.sum_equiv eInit _ _ fun _ => rfl
      rw [hflat_eq, hsum_val, Complex.real_smul]
      simp only [← mul_assoc]
      have hns : (normSqK S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hns, one_mul]
      by_cases hab : a = b
      · subst hab
        by_cases hae : a = e0
        · subst hae; simp [eVec0]
        · simp [eVec0, hae]
      · by_cases hae : a = e0
        · subst hae; simp [eVec0, Ne.symm hab, hab]
        · simp [eVec0, hae, hab]
    let eSwap : Equiv.Perm (Fin d) := Equiv.swap ⟨0, hd⟩ e0
    let M0 : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun a : Fin d => if a.1 = 0 then 1 else 0
    let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b => if a = eSwap b then 1 else 0
    have hU : Uᴴ * U = 1 := by
      ext a b
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eSwap a)]
      · simp [eSwap.injective.eq_iff]
      · intro t _ ht; simp [ht]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hU2 : U * Uᴴ = 1 := by
      ext a b
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eSwap.symm a)]
      · simp [eq_comm]
      · intro t _ ht
        have hne : a ≠ eSwap t := fun h => ht (eSwap.symm_apply_eq.mpr h).symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hconj : Uᴴ * P_last * U = M0 := by
      ext a b
      simp only [M0, P_last, U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (eSwap b)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (eSwap a)]
        · simp only [↓reduceIte, star_one, one_mul]
          by_cases hab : a = b
          · subst hab
            have heq : eSwap a = e0 ↔ a.1 = 0 :=
              calc
                eSwap a = e0 ↔ a = eSwap.symm e0 := eSwap.eq_symm_apply.symm
                _ ↔ a = ⟨0, hd⟩ := by simp [eSwap]
                _ ↔ a.1 = 0 := Fin.ext_iff
            by_cases ha : a.1 = 0
            · simp [ha, heq.mpr ha]
            · simp [ha, heq]
          · have hne : eSwap a ≠ eSwap b := fun h => hab (eSwap.injective h)
            simp [hab, hne]
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hM0_herm : M0.IsHermitian := by
      unfold Matrix.IsHermitian
      ext a b
      by_cases hab : a = b <;> simp [M0, hab, Ne.symm, Matrix.conjTranspose_apply]
    have hPlast_herm : P_last.IsHermitian := by
      rw [← hm_last]
      exact momentMarginalK_isHermitian _ (Fin.last k)
    have hUMU_herm : (Uᴴ * P_last * U).IsHermitian := by
      rw [hconj]; exact hM0_herm
    have hspec_eq : specHerm hPlast_herm = padVec d (uniformVec 1) :=
      ((specHerm_conj_unitary hPlast_herm hU hU2 hUMU_herm).symm.trans
        (specHerm_congr hUMU_herm hM0_herm hconj)).trans (specHerm_proj0 hd hM0_herm)
    have hlast_snoc : (@Fin.snoc k (fun _ => Fin d → ℝ) q (padVec d (uniformVec 1))) (Fin.last k) =
        padVec d (uniformVec 1) := by simp
    rw [hlast_snoc]
    simpa [specMomentK_apply] using
      congr_fun ((specHerm_congr (momentMarginalK_isHermitian _ (Fin.last k))
        hPlast_herm hm_last).trans hspec_eq) i
  · have hm := momentMarginalK_tensorWithVecK_castSucc (dims := fun _ : Fin (k + 1) => d)
      S heVec0_norm m'
    have hsp := congrArg (fun f => f m') hS_spec
    have hcast_snoc : (@Fin.snoc k (fun _ => Fin d → ℝ) q (padVec d (uniformVec 1))) m'.castSucc =
        q m' := by simp
    rw [hcast_snoc]
    exact congr_fun ((specHerm_congr (momentMarginalK_isHermitian _ m'.castSucc)
      (momentMarginalK_isHermitian S m') hm).trans hsp) i

/-- Separating point `iterMatmulSepPoint k c c` lies in `Δ(U_c^k)` for `k ≥ 3`. -/
theorem mem_momentPolytopeK_unitTensorK_sep {k n c : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hc_lo : n * n - n + 1 < c) (hc_hi : c ≤ n * n) :
    iterMatmulSepPoint k c c ∈ momentPolytopeK (unitTensorK k c) := by
  have hc1 : 1 ≤ c := by omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hk
  subst ht
  induction t with
  | zero =>
    have h3 : iterMatmulSepPoint 3 c c =
        toPointK3 (padPoint3 c c c (uniformVec 2, uniformVec (c - 1), uniformVec c)) := by
      ext m i
      fin_cases m <;> rfl
    rw [h3, ← toTensorK3_unitTensor3 c, toPointK3_mem_momentPolytopeK_iff]
    exact (theorem_matrix_multiplication hn hc_lo hc_hi).1
  | succ t ih =>
    have hstep : iterMatmulSepPoint (t + 1 + 3) c c =
        @Fin.snoc (t + 3) (fun _ => Fin c → ℝ) (iterMatmulSepPoint (t + 3) c c)
          (padVec c (uniformVec 1)) := by
      ext m i
      refine Fin.lastCases ?_ (fun m' => ?_) m
      · rw [Fin.snoc_last]
        simp [iterMatmulSepPoint]
      · rw [Fin.snoc_castSucc]
        simp [iterMatmulSepPoint]
    rw [show t + 1 + 3 = (t + 3) + 1 by omega, hstep]
    exact mem_momentPolytopeK_tensorWithVecK hc1 (unitTensorK (t + 3) c)
      (unitTensorK ((t + 3) + 1) c) ⟨0, hc1⟩ (restrictsToK_unitTensorK_succ (by omega) hc1)
      (ih (by omega))

/-- Separating point `iterMatmulSepPoint k c (n²)` does not lie in `Δ(M_n^k)` for `k ≥ 3`. -/
theorem not_mem_momentPolytopeK_iterMatmul_sep {k n c : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hc_lo : n * n - n + 1 < c) (hc_hi : c ≤ n * n) :
    iterMatmulSepPoint k c (n * n) ∉ momentPolytopeK (iterMatmulTensorK k n) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hk
  subst ht
  induction t with
  | zero =>
    have h3 : iterMatmulSepPoint 3 c (n * n) =
        toPointK3 (padPoint3 (n * n) (n * n) (n * n)
          (uniformVec 2, uniformVec (c - 1), uniformVec c)) := by
      ext m i
      fin_cases m <;> rfl
    rw [h3, ← toTensorK3_matmulTensorSq n, toPointK3_mem_momentPolytopeK_iff]
    exact (theorem_matrix_multiplication hn hc_lo hc_hi).2.1
  | succ t ih =>
    intro hmem
    apply ih (by omega)
    have hred := lemma_IMM_polytope_reduction (k := t + 3) (n := n) (by omega) hn
      (iterMatmulSepPoint (t + 1 + 3) c (n * n))
    have hlast : iterMatmulSepPoint (t + 1 + 3) c (n * n) (Fin.last (t + 3)) =
        padVec (n * n) (uniformVec 1) := by
      simp [iterMatmulSepPoint]
    have hin : (fun ℓ : Fin (t + 3) => iterMatmulSepPoint (t + 1 + 3) c (n * n) ℓ.castSucc) ∈
        momentPolytopeK (iterMatmulTensorK (t + 3) n) :=
      ((hred.mp ⟨hmem, hlast⟩).1)
    have heq : (fun ℓ : Fin (t + 3) => iterMatmulSepPoint (t + 1 + 3) c (n * n) ℓ.castSucc) =
        iterMatmulSepPoint (t + 3) c (n * n) := by
      ext ℓ i
      simp [iterMatmulSepPoint]
    rwa [← heq]

/-- Moment polytope separation for iterated matrix multiplication and higher-order unit tensors
(Theorem 1.6 / `cor:it-mat` of `arXiv:2503.22633`). -/
theorem theorem_iter_matmul_separation {k n c : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hc_lo : n * n - n + 1 < c) (hc_hi : c ≤ n * n) :
    iterMatmulSepPoint k c c ∈ momentPolytopeK (unitTensorK k c) ∧
    iterMatmulSepPoint k c (n * n) ∉ momentPolytopeK (iterMatmulTensorK k n) ∧
    ¬ (padPointK (dims' := fun _ : Fin k => n * n) '' momentPolytopeK (unitTensorK k c) ⊆
      momentPolytopeK (iterMatmulTensorK k n)) := by
  have hpU := mem_momentPolytopeK_unitTensorK_sep hk hn hc_lo hc_hi
  have hpM := not_mem_momentPolytopeK_iterMatmul_sep hk hn hc_lo hc_hi
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1; omega
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
  have hc4 : 4 ≤ c := by omega
  have hpad : padPointK (dims' := fun _ : Fin k => n * n) (iterMatmulSepPoint k c c) =
      iterMatmulSepPoint k c (n * n) := by
    have hpv : ∀ {m : ℕ} (hm : m ≤ c) (v : Fin m → ℝ),
        padVec (n * n) (padVec c v) = padVec (n * n) v := fun {m} hm v => by
      ext i
      by_cases h1 : i.1 < m <;> by_cases h2 : i.1 < c
      · simp [padVec_apply, h1, h2]
      · exact absurd (Nat.lt_of_lt_of_le h1 hm) h2
      · simp [padVec_apply, h1, h2]
      · simp [padVec_apply, h1, h2]
    ext m i
    dsimp only [padPointK, iterMatmulSepPoint]
    split_ifs
    · exact congr_fun (hpv (by omega) (uniformVec 2)) i
    · exact congr_fun (hpv (by omega) (uniformVec (c - 1))) i
    · exact congr_fun (hpv le_rfl (uniformVec c)) i
    · exact congr_fun (hpv (by omega) (uniformVec 1)) i
  refine ⟨hpU, hpM, fun hsub => hpM ?_⟩
  rw [← hpad]
  exact hsub ⟨_, hpU, rfl⟩

/-- Unpadded `c = n²` separation for order-`k` iterated matrix multiplication (`k ≥ 3`, `n ≥ 2`). -/
theorem theorem_iter_matmul_separation_sq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ¬ (momentPolytopeK (unitTensorK k (n * n)) ⊆ momentPolytopeK (iterMatmulTensorK k n)) := by
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hc_lo : n * n - n + 1 < n * n := by omega
  have h := (theorem_iter_matmul_separation hk (by omega : 1 ≤ n) hc_lo le_rfl).2.2
  intro hsub
  apply h
  rintro _ ⟨q, hq, rfl⟩
  have hpad : padPointK (dims' := fun _ : Fin k => n * n) q = q := by
    ext m i; simp [padPointK, padVec_apply, i.isLt]
  rw [hpad]
  exact hsub hq

/-- Quantum information / MPS marginal expressivity separation (Corollary 1.7, following Theorem
1.6, of
`arXiv:2503.22633`): there exist joint marginals realizable from a `c`-level `k`-party GHZ state
(`U_c^k`) that are not realizable by any MPS with periodic boundary conditions and bond dimension
`n` (`M_n^k`). -/
theorem corollary_mps_marginal_separation {k n c : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hc_lo : n * n - n + 1 < c) (hc_hi : c ≤ n * n) :
    ∃ (pU : ∀ _ : Fin k, Fin c → ℝ),
      pU ∈ momentPolytopeK (unitTensorK k c) ∧
      padPointK (dims' := fun _ : Fin k => n * n) pU ∉
        momentPolytopeK (iterMatmulTensorK k n) := by
  have h := theorem_iter_matmul_separation hk hn hc_lo hc_hi
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1; omega
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
  have hc4 : 4 ≤ c := by omega
  have hpad : padPointK (dims' := fun _ : Fin k => n * n) (iterMatmulSepPoint k c c) =
      iterMatmulSepPoint k c (n * n) := by
    have hpv : ∀ {m : ℕ} (hm : m ≤ c) (v : Fin m → ℝ),
        padVec (n * n) (padVec c v) = padVec (n * n) v := fun {m} hm v => by
      ext i
      by_cases h1 : i.1 < m <;> by_cases h2 : i.1 < c
      · simp [padVec_apply, h1, h2]
      · exact absurd (Nat.lt_of_lt_of_le h1 hm) h2
      · simp [padVec_apply, h1, h2]
      · simp [padVec_apply, h1, h2]
    ext m i
    dsimp only [padPointK, iterMatmulSepPoint]
    split_ifs
    · exact congr_fun (hpv (by omega) (uniformVec 2)) i
    · exact congr_fun (hpv (by omega) (uniformVec (c - 1))) i
    · exact congr_fun (hpv le_rfl (uniformVec c)) i
    · exact congr_fun (hpv (by omega) (uniformVec 1)) i
  exact ⟨iterMatmulSepPoint k c c, h.1, hpad ▸ h.2.1⟩

/-- Non-maximality of the iterated matrix multiplication moment polytope for `k ≥ 3`, `n ≥ 2`:
`Δ(M_n^k) ⊊ Δ((ℂ^{n²})^{⊗ k})`. -/
theorem corollary_IMM_polytope_not_maximal {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    momentPolytopeK (iterMatmulTensorK k n) ⊂ kroneckerPolytopeK (fun _ : Fin k => n * n) ∧
    momentPolytopeK (iterMatmulTensorK k n) ≠ kroneckerPolytopeK (fun _ : Fin k => n * n) := by
  have hsub := momentPolytopeK_subset_kroneckerPolytopeK (iterMatmulTensorK k n)
  have hne : momentPolytopeK (iterMatmulTensorK k n) ≠
      kroneckerPolytopeK (fun _ : Fin k => n * n) := by
    intro heq
    apply theorem_iter_matmul_separation_sq hk hn
    rw [heq]
    exact momentPolytopeK_subset_kroneckerPolytopeK (unitTensorK k (n * n))
  exact ⟨ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩, hne⟩

end Papers.arxiv_2503_22633
