module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.InjectivityPartial
public import Papers.arxiv_2510_18450.InjectivityFull

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Trace-Minus-Radial Identity (`Lemma \ref{preresult_1}`)

Proves `Lemma \ref{preresult_1}` of `arXiv:2510.18450` (`preresult_1_of_top_moment`, `preresult_1`)
for all `n`, `c > 0`, `k ≤ 1`, plus `preresult_1_of_symProdSub_minkowski`. For `k = 0`,
`preresult_1_zero` applies; for `k = 1`, `n = 0` is vacuous, `n = 1` uses `(ω 0)^2 = 1`, `3 ≤ n`
uses `mlrtSphere_partial_ker`, and `n = 2` clears the `k + 1 = 2` gap at `main_mlrt_final.tex:660`
via analytic continuation and `analyticOrderAt` for `mlrtSphere_ker`. Standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section MinkowskiIdentity

private lemma sum_sq_of_norm_one_p1 {n : ℕ} {ω : SpaceVec n} (hω : ‖ω‖ = 1) :
    ∑ i : Fin n, (ω i : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq ω
  rw [hω, one_pow] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact_mod_cast h.symm

private lemma symProdSub_minkowski_apply {n : ℕ} (c : ℝ)
    (u : (Spacetime n) [×0]→L[ℝ] ℂ) (v : Fin 2 → Spacetime n) :
    symProdSub le_rfl (minkowskiTensor n c) u v = minkowskiTensor n c v * u ![] := by
  rw [symProdSub_apply, show v ∘ finCongr (by omega : 2 - 2 + 2 = 2) = v from by ext j; simp,
    symProd_apply]
  have hterm : ∀ π : Equiv.Perm (Fin 2),
      u (fun j ↦ v (π (Fin.castAdd 2 j))) *
          minkowskiTensor n c (fun j ↦ v (π (Fin.natAdd (2 - 2) j))) =
        minkowskiTensor n c v * u ![] := fun π ↦ by
    have hu : (fun j : Fin (2 - 2) ↦ v (π (Fin.castAdd 2 j))) = ![] :=
      funext fun j ↦ absurd j.2 (by simp)
    have hfn : (fun j : Fin 2 ↦ v (π (Fin.natAdd (2 - 2) j))) = fun j ↦ v (π j) :=
      funext fun j ↦ congrArg (v ∘ π) (Fin.ext (by dsimp; omega))
    have hmink : minkowskiTensor n c (fun j ↦ v (π j)) = minkowskiTensor n c v := by
      rw [minkowskiTensor_apply, minkowskiTensor_apply]
      have hne : (π 0).1 ≠ (π 1).1 := fun h ↦ absurd (π.injective (Fin.ext h)) (by decide)
      have h01 : ((π 0).1 = 0 ∧ (π 1).1 = 1) ∨ ((π 0).1 = 1 ∧ (π 1).1 = 0) := by omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [show π 0 = 0 from Fin.ext h0, show π 1 = 1 from Fin.ext h1]
      · rw [show π 0 = 1 from Fin.ext h0, show π 1 = 0 from Fin.ext h1]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hu, hfn, hmink, mul_comm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]; ring

private lemma tensorSlice_symProdSub_minkowski_basis {n : ℕ} (c : ℝ)
    (u : (Spacetime n) [×0]→L[ℝ] ℂ) (i j : Fin n) (w : Fin 0 → Spacetime n) :
    tensorSlice (tensorSlice (symProdSub le_rfl (minkowskiTensor n c) u)
        (Fin.succ i)) (Fin.succ j) w =
      if i = j then u ![] else 0 := by
  rw [tensorSlice_apply, tensorSlice_apply, symProdSub_minkowski_apply]
  let v : Fin 2 → Spacetime n :=
    Fin.snoc (Fin.snoc w (EuclideanSpace.single (Fin.succ j) (1 : ℝ)))
      (EuclideanSpace.single (Fin.succ i) (1 : ℝ))
  have hv0 : v 0 = EuclideanSpace.single (Fin.succ j) (1 : ℝ) := rfl
  have hv1 : v 1 = EuclideanSpace.single (Fin.succ i) (1 : ℝ) := rfl
  have h0 : ∀ p : Fin n, ((EuclideanSpace.single (Fin.succ p) (1 : ℝ)).ofLp 0 : ℂ) = 0 :=
    fun _ ↦ by simp
  have hs : ∀ p k : Fin n,
      ((EuclideanSpace.single (Fin.succ p) (1 : ℝ)).ofLp (Fin.succ k) : ℂ) =
        if k = p then 1 else 0 := fun p k ↦ by simp [Fin.succ_inj]; split_ifs <;> simp
  have hmink : minkowskiTensor n c v = if i = j then (1 : ℂ) else 0 := by
    rw [minkowskiTensor_apply, hv0, hv1]; simp only [h0, hs, mul_zero, zero_add]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single i]
      exacts [by simp, fun k _ hki ↦ by simp [hki], fun hi ↦ absurd (Finset.mem_univ i) hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact Finset.sum_eq_zero fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj, Ne.symm hij]
  change minkowskiTensor n c v * u ![] = _; rw [hmink]; split_ifs <;> simp

/-- Direct trace-minus-radial identity for symmetric `2`-tensor fields of the form
`f = symProdSub le_rfl (minkowskiTensor n (1 / c)) u`. -/
theorem preresult_1_of_symProdSub_minkowski {n k : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ}
    {u : Spacetime n → (Spacetime n) [×0]→L[ℝ] ℂ}
    (hfu : ∀ tx : Spacetime n, f tx = symProdSub le_rfl (minkowskiTensor n (1 / c)) (u tx))
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) (tx : Spacetime n) :
    ∑ i : Fin n, mlrt c 0 k
        (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω -
      ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) * mlrt c 0 k
        (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω =
      ((c : ℂ) * (1 - (n : ℂ))) * mlrt c 1 k (fun y ↦ tensorSlice (f y) 0) tx ω := by
  let I : ℂ := mlrt c 0 k u tx ω
  have hmlrt_ij : ∀ i j : Fin n,
      mlrt c 0 k (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω =
        if i = j then I else 0 := fun i j ↦ by
    simp_rw [mlrt_apply, hfu, tensorSlice_symProdSub_minkowski_basis]
    split_ifs
    · simp only [I, mlrt_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Subsingleton.elim ![] (fun _ : Fin 0 ↦ lightDir c ω)]
    · simp
  have hmlrt_0 : mlrt c 1 k (fun y ↦ tensorSlice (f y) 0) tx ω = -(c : ℂ)⁻¹ * I := by
    rw [mlrt_apply]
    have hpt : (fun s : ℝ ↦ (s : ℂ) ^ k *
          tensorSlice (f (tx + s • lightDir c ω)) 0 (fun _ ↦ lightDir c ω)) =
        fun s : ℝ ↦ -(c : ℂ)⁻¹ * ((s : ℂ) ^ k * u (tx + s • lightDir c ω) ![]) := by
      ext s; rw [hfu, tensorSlice_apply, symProdSub_minkowski_apply]
      let v : Fin 2 → Spacetime n :=
        Fin.snoc (fun _ : Fin 1 ↦ lightDir c ω) (EuclideanSpace.single 0 (1 : ℝ))
      have hmink : minkowskiTensor n (1 / c) v = -(c : ℂ)⁻¹ := by
        have hv0 : v 0 = lightDir c ω := rfl
        have hv1 : v 1 = EuclideanSpace.single 0 (1 : ℝ) := rfl
        have h0 : ((EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 : ℂ) = 1 := by simp
        have hs : ∀ i : Fin n,
            ((EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp (Fin.succ i) : ℂ) = 0 :=
          fun _ ↦ by simp
        rw [minkowskiTensor_apply, hv0, hv1]
        simp only [lightDir_apply_zero, h0, hs, mul_zero, Finset.sum_const_zero, add_zero,
          mul_one, one_div]
        have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc; push_cast; field_simp [hcC]
      change (s : ℂ) ^ k * (minkowskiTensor n (1 / c) v * u (tx + s • lightDir c ω) ![]) = _
      rw [hmink]; ring
    rw [hpt, integral_const_mul]; simp only [I, mlrt_apply]
    congr 2; ext s; rw [Subsingleton.elim (fun _ : Fin 0 ↦ lightDir c ω) ![]]
  have h1 : (∑ i : Fin n, mlrt c 0 k
      (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω) = (n : ℂ) * I := by
    simp_rw [hmlrt_ij]; simp
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) *
      mlrt c 0 k (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω) =
      I := by
    simp_rw [hmlrt_ij]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) * (if i = j then I else 0)) =
          (ω i : ℂ) ^ 2 * I := fun i ↦ by
      rw [Finset.sum_eq_single i]
      exacts [by simp [pow_two], fun j _ hji ↦ by simp [hji.symm],
        fun hi ↦ absurd (Finset.mem_univ i) hi]
    simp_rw [hrow, ← Finset.sum_mul, sum_sq_of_norm_one_p1 hω, one_mul]
  rw [h1, h2, hmlrt_0]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  field_simp [hcC]; ring

end MinkowskiIdentity

section PlanarAnalyticContinuation

private def fourierMomentTerm (k' : ℕ)
    (f : Spacetime 2 → (Spacetime 2) [×2]→L[ℝ] ℂ)
    (α : Fin (k' + 2) → Fin 3) (x : Spacetime 2) : ℂ :=
  (-Complex.I) ^ k' * (∏ j : Fin k', (x (α (Fin.castAdd 2 j)) : ℂ)) *
    tensorComp (f x) (fun j : Fin 2 ↦ α (Fin.natAdd k' j))

private lemma hasCompactSupport_fourierMomentTerm (k' : ℕ)
    {f : Spacetime 2 → (Spacetime 2) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor 2 2 f) (α : Fin (k' + 2) → Fin 3) :
    HasCompactSupport (fourierMomentTerm k' f α) :=
  HasCompactSupport.of_support_subset_isCompact hf.hasCompactSupport.isCompact fun _ hx ↦
    subset_tsupport f (Function.mem_support.mpr fun hf0 ↦
      (Function.mem_support.mp hx) (by simp [fourierMomentTerm, hf0]))

private lemma integrable_fourierMomentTerm (k' : ℕ)
    {f : Spacetime 2 → (Spacetime 2) [×2]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor 2 2 f) (α : Fin (k' + 2) → Fin 3) :
    Integrable (fourierMomentTerm k' f α) volume := by
  let L : ((Spacetime 2) [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Spacetime 2) ℂ
      (fun j ↦ EuclideanSpace.single (α (Fin.natAdd k' j)) (1 : ℝ))
  have hcont : Continuous (fourierMomentTerm k' f α) := by
    rw [show fourierMomentTerm k' f α = fun x ↦
        (-Complex.I) ^ k' * (∏ j : Fin k', (x (α (Fin.castAdd 2 j)) : ℂ)) * L (f x) from
      funext fun x ↦ by simp [fourierMomentTerm, L]]
    have hfc : Continuous f := hf.contDiff.continuous; fun_prop
  exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_fourierMomentTerm k' hf α)

private lemma iteratedFDeriv_unnormFourier_n2 {k' : ℕ}
    {f : Spacetime 2 → (Spacetime 2) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor 2 2 f)
    (ζ v : Spacetime 2) :
    iteratedFDeriv ℝ k' (fun η ↦ unnormFourier f η (fun _ ↦ v)) ζ (fun _ ↦ v) =
      ∑ α : Fin (k' + 2) → Fin 3,
        (∏ j : Fin (k' + 2), (v (α j) : ℂ)) *
          unnormFourier (fourierMomentTerm k' f α) ζ := by
  let L : ((Spacetime 2) [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Spacetime 2) ℂ (fun _ ↦ v)
  let g : Spacetime 2 → ℂ := fun x ↦ f x (fun _ ↦ v)
  have hf_int : Integrable f volume :=
    hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
  have hg_cpt : HasCompactSupport g := hf.hasCompactSupport.comp_left L.map_zero
  have hg_int : Integrable g volume :=
    (L.continuous.comp hf.contDiff.continuous).integrable_of_hasCompactSupport hg_cpt
  rw [show (fun η ↦ unnormFourier f η (fun _ ↦ v)) = unnormFourier g from
      funext fun η ↦ unnormFourier_eval_const hf_int η v,
    iteratedFDeriv_unnormFourier hg_int hg_cpt k' ζ (fun _ ↦ v)]
  let e : (Fin k' → Fin 3) × (Fin 2 → Fin 3) ≃ (Fin (k' + 2) → Fin 3) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun α ↦ (fun j ↦ α (Fin.castAdd 2 j), fun j ↦ α (Fin.natAdd k' j))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) }
  have hpt : ∀ x : Spacetime 2,
      ((-Complex.I) ^ k' * ∏ _ : Fin k', (⟪x, v⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • g x =
        ∑ α : Fin (k' + 2) → Fin 3, (∏ j : Fin (k' + 2), (v (α j) : ℂ)) *
          (Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • fourierMomentTerm k' f α x) := by
    intro x
    have hinner : (⟪x, v⟫_ℝ : ℂ) = ∑ i : Fin 3, (v i : ℂ) * (x i : ℂ) := by
      rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum]
    have hpow : (∏ _ : Fin k', (⟪x, v⟫_ℝ : ℂ)) =
        ∑ β : Fin k' → Fin 3, (∏ j : Fin k', (v (β j) : ℂ)) * (∏ j : Fin k', (x (β j) : ℂ)) := by
      simp_rw [hinner, Fintype.prod_sum, Finset.prod_mul_distrib]
    have hgx : g x = ∑ γ : Fin 2 → Fin 3, (∏ j : Fin 2, (v (γ j) : ℂ)) * tensorComp (f x) γ := by
      simpa [g] using tensor_apply_eq_sum_tensorComp (f x) (fun _ ↦ v)
    rw [smul_eq_mul, smul_eq_mul, hpow, hgx, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨β, γ⟩ ↦ ?_
    have hprod_v : (∏ j : Fin (k' + 2), (v (e (β, γ) j) : ℂ)) =
        (∏ j : Fin k', (v (β j) : ℂ)) * (∏ j : Fin 2, (v (γ j) : ℂ)) := by
      rw [Fin.prod_univ_add]
      congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> simp [e]
    have hcast : ∀ j : Fin k', e (β, γ) (Fin.castAdd 2 j) = β j := fun j ↦ by simp [e]
    have hnat : (fun j : Fin 2 ↦ e (β, γ) (Fin.natAdd k' j)) = γ := funext fun j ↦ by simp [e]
    simp only [smul_eq_mul, fourierMomentTerm, hprod_v, hcast, hnat]; ring
  simp_rw [hpt]
  have hint_term : ∀ α : Fin (k' + 2) → Fin 3, Integrable (fun x : Spacetime 2 ↦
      (∏ j : Fin (k' + 2), (v (α j) : ℂ)) *
        (Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • fourierMomentTerm k' f α x)) volume :=
    fun α ↦ ((integrable_fourierMomentTerm k' hf α).norm.mono'
      (((by fun_prop : Continuous fun x : Spacetime 2 ↦
          Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ))).aestronglyMeasurable).smul
        (integrable_fourierMomentTerm k' hf α).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        have hnorm : ‖Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (⟪x, ζ⟫_ℝ : ℂ) = (-⟪x, ζ⟫_ℝ : ℝ) * Complex.I from
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        change ‖Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • fourierMomentTerm k' f α x‖ ≤ _
        rw [norm_smul, hnorm, one_mul])).const_mul _
  rw [integral_finsetSum _ fun α _ ↦ hint_term α]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, unnormFourier_apply]

private def n2N (ζ : Spacetime 2) : ℝ := ζ 1 ^ 2 + ζ 2 ^ 2
private def n2Q (c : ℝ) (ζ : Spacetime 2) : ℝ := n2N ζ - c ^ 2 * ζ 0 ^ 2
private def n2U (c : ℝ) (ζ : Spacetime 2) : Spacetime 2 :=
  lightDir (c * n2N ζ) (WithLp.toLp 2 ![-c * ζ 0 * ζ 1, -c * ζ 0 * ζ 2])
private def n2W (ζ : Spacetime 2) : Spacetime 2 := lightDir 0 (WithLp.toLp 2 ![-ζ 2, ζ 1])

private lemma n2U_zero (c : ℝ) (ζ : Spacetime 2) : n2U c ζ 0 = c * n2N ζ := lightDir_apply_zero _ _
private lemma n2U_one (c : ℝ) (ζ : Spacetime 2) : n2U c ζ 1 = -c * ζ 0 * ζ 1 :=
  (lightDir_apply_succ _ _ 0).trans rfl
private lemma n2U_two (c : ℝ) (ζ : Spacetime 2) : n2U c ζ 2 = -c * ζ 0 * ζ 2 :=
  (lightDir_apply_succ _ _ 1).trans rfl
private lemma n2W_zero (ζ : Spacetime 2) : n2W ζ 0 = 0 := lightDir_apply_zero _ _
private lemma n2W_one (ζ : Spacetime 2) : n2W ζ 1 = -ζ 2 := (lightDir_apply_succ _ _ 0).trans rfl
private lemma n2W_two (ζ : Spacetime 2) : n2W ζ 2 = ζ 1 := (lightDir_apply_succ _ _ 1).trans rfl

private lemma n2_decomp_lightDir {c : ℝ} {ζ : Spacetime 2} {ω' : SpaceVec 2}
    (hω' : ‖ω'‖ = 1) (horth : ⟪ζ, lightDir c ω'⟫_ℝ = 0) :
    let s : ℝ := -ω' 0 * ζ 2 + ω' 1 * ζ 1
    n2N ζ • lightDir c ω' = n2U c ζ + s • n2W ζ ∧ s ^ 2 = n2Q c ζ := by
  have hω_sq : ω' 0 ^ 2 + ω' 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ω'
    rw [hω', one_pow, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hdot : ω' 0 * ζ 1 + ω' 1 * ζ 2 = -c * ζ 0 := by
    rw [real_inner_comm, inner_lightDir, Fin.sum_univ_two] at horth
    change c * ζ 0 + (ω' 0 * ζ 1 + ω' 1 * ζ 2) = 0 at horth; linarith
  refine ⟨?_, ?_⟩
  · ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [n2U_zero, n2W_zero]; ring
    · have hL : (n2N ζ • lightDir c ω') 1 = n2N ζ * ω' 0 := by
        rw [PiLp.smul_apply, smul_eq_mul, show (1 : Fin 3) = Fin.succ 0 from rfl,
          lightDir_apply_succ]
      rw [hL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n2U_one, n2W_one]
      dsimp only [n2N]; linear_combination ζ 1 * hdot
    · have hL : (n2N ζ • lightDir c ω') 2 = n2N ζ * ω' 1 := by
        rw [PiLp.smul_apply, smul_eq_mul, show (2 : Fin 3) = Fin.succ 1 from rfl,
          lightDir_apply_succ]
      rw [hL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n2U_two, n2W_two]
      dsimp only [n2N]; linear_combination ζ 2 * hdot
  · dsimp only [n2Q, n2N]
    linear_combination (ζ 1 ^ 2 + ζ 2 ^ 2) * hω_sq -
      (ω' 0 * ζ 1 + ω' 1 * ζ 2 - c * ζ 0) * hdot

private lemma analyticOnNhd_n2Coord (i : Fin 3) :
    AnalyticOnNhd ℝ (fun ζ : Spacetime 2 ↦ (ζ i : ℂ)) Set.univ :=
  ((Complex.ofRealCLM).comp (EuclideanSpace.proj i)).analyticOnNhd Set.univ

private lemma analyticOnNhd_n2U (c : ℝ) (i : Fin 3) :
    AnalyticOnNhd ℝ (fun ζ : Spacetime 2 ↦ (n2U c ζ i : ℂ)) Set.univ := by
  have h0 := analyticOnNhd_n2Coord 0; have h1 := analyticOnNhd_n2Coord 1
  have h2 := analyticOnNhd_n2Coord 2
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [show (fun ζ : Spacetime 2 ↦ (n2U c ζ 0 : ℂ)) = fun ζ ↦
        (c : ℂ) * ((ζ 1 : ℂ) ^ 2 + (ζ 2 : ℂ) ^ 2) from funext fun ζ ↦ by simp [n2U_zero, n2N]]
    exact analyticOnNhd_const.mul ((h1.pow 2).fun_add (h2.pow 2))
  · rw [show (fun ζ : Spacetime 2 ↦ (n2U c ζ 1 : ℂ)) =
        fun ζ ↦ -(c : ℂ) * (ζ 0 : ℂ) * (ζ 1 : ℂ) from funext fun ζ ↦ by simp [n2U_one]]
    exact (analyticOnNhd_const.mul h0).mul h1
  · rw [show (fun ζ : Spacetime 2 ↦ (n2U c ζ 2 : ℂ)) =
        fun ζ ↦ -(c : ℂ) * (ζ 0 : ℂ) * (ζ 2 : ℂ) from funext fun ζ ↦ by simp [n2U_two]]
    exact (analyticOnNhd_const.mul h0).mul h2

private lemma analyticOnNhd_n2W (i : Fin 3) :
    AnalyticOnNhd ℝ (fun ζ : Spacetime 2 ↦ (n2W ζ i : ℂ)) Set.univ := by
  have h1 := analyticOnNhd_n2Coord 1; have h2 := analyticOnNhd_n2Coord 2
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [show (fun ζ : Spacetime 2 ↦ (n2W ζ 0 : ℂ)) = fun _ ↦ 0 from
      funext fun ζ ↦ by simp [n2W_zero]]; exact analyticOnNhd_const
  · rw [show (fun ζ : Spacetime 2 ↦ (n2W ζ 1 : ℂ)) = fun ζ ↦ -(ζ 2 : ℂ) from
      funext fun ζ ↦ by simp [n2W_one]]; exact h2.neg
  · rw [show (fun ζ : Spacetime 2 ↦ (n2W ζ 2 : ℂ)) = fun ζ ↦ (ζ 1 : ℂ) from
      funext fun ζ ↦ by simp [n2W_two]]; exact h1

private lemma analyticOnNhd_n2Q (c : ℝ) :
    AnalyticOnNhd ℝ (fun ζ : Spacetime 2 ↦ (n2Q c ζ : ℂ)) Set.univ := by
  have h0 := analyticOnNhd_n2Coord 0; have h1 := analyticOnNhd_n2Coord 1
  have h2 := analyticOnNhd_n2Coord 2
  rw [show (fun ζ : Spacetime 2 ↦ (n2Q c ζ : ℂ)) = fun ζ ↦
      (ζ 1 : ℂ) ^ 2 + (ζ 2 : ℂ) ^ 2 - (c : ℂ) ^ 2 * (ζ 0 : ℂ) ^ 2 from
    funext fun ζ ↦ by simp [n2Q, n2N]]
  exact ((h1.pow 2).fun_add (h2.pow 2)).fun_sub (analyticOnNhd_const.mul (h0.pow 2))

private lemma analyticOrderAt_mul_cplx {f g : ℝ → ℂ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) (hg : AnalyticAt ℝ g t₀) :
    analyticOrderAt (fun t ↦ f t * g t) t₀ = analyticOrderAt f t₀ + analyticOrderAt g t₀ := by
  by_cases hft : analyticOrderAt f t₀ = ⊤
  · rw [hft, top_add, analyticOrderAt_eq_top]
    filter_upwards [analyticOrderAt_eq_top.mp hft] with t ht; simp [ht]
  by_cases hgt : analyticOrderAt g t₀ = ⊤
  · rw [hgt, add_top, analyticOrderAt_eq_top]
    filter_upwards [analyticOrderAt_eq_top.mp hgt] with t ht; simp [ht]
  obtain ⟨F, hFa, hF0, hFeq⟩ := hf.analyticOrderAt_ne_top.mp hft
  obtain ⟨G, hGa, hG0, hGeq⟩ := hg.analyticOrderAt_ne_top.mp hgt
  have hmul : (fun t ↦ f t * g t) = f * g := rfl
  rw [← Nat.cast_analyticOrderNatAt hft, ← Nat.cast_analyticOrderNatAt hgt, ← ENat.natCast_add,
    hmul, (hf.mul hg).analyticOrderAt_eq_natCast]
  refine ⟨fun t ↦ F t * G t, hFa.mul hGa, mul_ne_zero hF0 hG0, ?_⟩
  filter_upwards [hFeq, hGeq] with t hft' hgt'
  simp only [Pi.mul_apply, hft', hgt', Complex.real_smul, pow_add]; push_cast; ring

private lemma vanishing_of_sq_eq_q_mul_sq {A B : Spacetime 2 → ℂ} {c : ℝ} (hc : 0 < c)
    (hA : AnalyticOnNhd ℝ A Set.univ) (hB : AnalyticOnNhd ℝ B Set.univ)
    (hsq : ∀ ζ : Spacetime 2, A ζ ^ 2 = (n2Q c ζ : ℂ) * B ζ ^ 2) :
    ∀ ζ : Spacetime 2, A ζ = 0 ∧ B ζ = 0 := by
  let V : Set (Spacetime 2) := { ζ | |ζ 2| < c * |ζ 0| }
  have hV_open : IsOpen V := by
    rw [show V = (fun ζ : Spacetime 2 ↦ c * |ζ 0| - |ζ 2|) ⁻¹' Ioi 0 from
      by ext ζ; simp [V, sub_pos]]
    exact isOpen_Ioi.preimage ((continuous_const.mul (PiLp.continuous_apply 2 _ 0).abs).sub
      (PiLp.continuous_apply 2 _ 2).abs)
  have hV_ne : (lightDir 1 (0 : SpaceVec 2)) ∈ V := by
    have h2 : (lightDir 1 (0 : SpaceVec 2)) 2 = 0 := (lightDir_apply_succ _ _ 1).trans rfl
    change |(lightDir 1 (0 : SpaceVec 2)) 2| < c * |(lightDir 1 (0 : SpaceVec 2)) 0|
    simpa [h2, lightDir_apply_zero] using hc
  have hV_zero : ∀ ζ ∈ V, A ζ = 0 ∧ B ζ = 0 := by
    intro ζ hζ
    let t₀ : ℝ := Real.sqrt (c ^ 2 * ζ 0 ^ 2 - ζ 2 ^ 2)
    have hrad_pos : 0 < c ^ 2 * ζ 0 ^ 2 - ζ 2 ^ 2 := by
      have hsq_lt : ζ 2 ^ 2 < (c * ζ 0) ^ 2 := by
        rw [← sq_abs (ζ 2), ← sq_abs (c * ζ 0)]
        have hlt : |ζ 2| < |c * ζ 0| := by rwa [abs_mul, abs_of_pos hc]
        exact sq_lt_sq' (by linarith [abs_nonneg (ζ 2), abs_nonneg (c * ζ 0)]) hlt
      linarith [show (c * ζ 0) ^ 2 = c ^ 2 * ζ 0 ^ 2 by ring]
    have ht₀_sq : t₀ ^ 2 = c ^ 2 * ζ 0 ^ 2 - ζ 2 ^ 2 := Real.sq_sqrt hrad_pos.le
    let p₀ : Spacetime 2 := lightDir (ζ 0) (WithLp.toLp 2 ![0, ζ 2])
    let e₁ : Spacetime 2 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let γ : ℝ → Spacetime 2 := fun t ↦ p₀ + t • e₁
    have hγ_an : AnalyticOnNhd ℝ γ Set.univ :=
      analyticOnNhd_const.fun_add (analyticOnNhd_id.smul analyticOnNhd_const)
    have hγc : ∀ t : ℝ, γ t 0 = ζ 0 ∧ γ t 1 = t ∧ γ t 2 = ζ 2 := fun t ↦ by
      have hp1 : p₀ 1 = 0 := (lightDir_apply_succ _ _ 0).trans rfl
      have hp2 : p₀ 2 = ζ 2 := (lightDir_apply_succ _ _ 1).trans rfl
      exact ⟨by simp [γ, p₀, e₁], by simp [γ, hp1, e₁], by simp [γ, hp2, e₁]⟩
    have hγ_eval : γ (ζ 1) = ζ := by
      ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      exacts [(hγc _).1, (hγc _).2.1, (hγc _).2.2]
    let a : ℝ → ℂ := A ∘ γ; let b : ℝ → ℂ := B ∘ γ; let q : ℝ → ℝ := fun t ↦ t ^ 2 - t₀ ^ 2
    have ha_an : AnalyticOnNhd ℝ a Set.univ := hA.comp hγ_an (mapsTo_univ _ _)
    have hb_an : AnalyticOnNhd ℝ b Set.univ := hB.comp hγ_an (mapsTo_univ _ _)
    have hq_an : AnalyticAt ℝ q t₀ := (analyticAt_id.pow 2).sub analyticAt_const
    have hrel : ∀ t : ℝ, a t * a t = q t • (b t * b t) := fun t ↦ by
      have hq_eq : n2Q c (γ t) = q t := by
        simp only [n2Q, n2N, q, (hγc t).1, (hγc t).2.1, (hγc t).2.2]; linarith [ht₀_sq]
      have h := hsq (γ t); rw [hq_eq, pow_two, pow_two] at h
      simpa [a, b, Complex.real_smul] using h
    have hq_ord : analyticOrderAt q t₀ = 1 := by
      have hderiv : HasDerivAt q (2 * t₀) t₀ := by
        simpa [q] using (hasDerivAt_pow 2 t₀).sub_const (t₀ ^ 2)
      exact hq_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [q])
        (by rw [hderiv.deriv]; exact (mul_pos two_pos (Real.sqrt_pos.mpr hrad_pos)).ne')
    have hord_eq : analyticOrderAt a t₀ + analyticOrderAt a t₀ =
        1 + (analyticOrderAt b t₀ + analyticOrderAt b t₀) := by
      have hl := analyticOrderAt_mul_cplx (ha_an t₀ trivial) (ha_an t₀ trivial)
      have hr : analyticOrderAt (fun t ↦ q t • (b t * b t)) t₀ =
          1 + (analyticOrderAt b t₀ + analyticOrderAt b t₀) := by
        have hqm : (fun t ↦ q t • (b t * b t)) = q • (b * b) := rfl
        have hbb : (b * b) = fun t ↦ b t * b t := rfl
        rw [hqm, analyticOrderAt_smul hq_an ((hb_an t₀ trivial).mul (hb_an t₀ trivial)), hq_ord,
          hbb, analyticOrderAt_mul_cplx (hb_an t₀ trivial) (hb_an t₀ trivial)]
      rw [← hl, ← hr]; exact analyticOrderAt_congr (Filter.Eventually.of_forall hrel)
    have htop : analyticOrderAt a t₀ = ⊤ ∧ analyticOrderAt b t₀ = ⊤ := by
      by_cases ha : analyticOrderAt a t₀ = ⊤ <;> by_cases hb : analyticOrderAt b t₀ = ⊤
      · exact ⟨ha, hb⟩
      · obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp hb
        rw [ha, ← hnb, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add] at hord_eq
        exact absurd hord_eq.symm (ENat.natCast_ne_top _)
      · obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp ha
        rw [← hna, hb] at hord_eq; simp at hord_eq
      · obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp ha
        obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp hb
        rw [← hna, ← hnb, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,
          Nat.cast_inj] at hord_eq; omega
    have ha0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero t₀ fun t ↦ ha_an t trivial).mp
    have hb0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero t₀ fun t ↦ hb_an t trivial).mp
    exact ⟨by simpa [a, hγ_eval] using congrFun (ha0 htop.1) (ζ 1),
      by simpa [b, hγ_eval] using congrFun (hb0 htop.2) (ζ 1)⟩
  have hV_mem := hV_open.mem_nhds hV_ne
  exact fun ζ ↦
    ⟨hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
      (Filter.eventually_of_mem hV_mem fun z hz ↦ (hV_zero z hz).1) (mem_univ ζ),
     hB.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
      (Filter.eventually_of_mem hV_mem fun z hz ↦ (hV_zero z hz).2) (mem_univ ζ)⟩

private lemma mlrt_hyperplane_eq_zero_n2 {c δ' : ℝ} (hc : 0 < c) (hδ' : 0 < δ')
    {ω : SpaceVec 2} (hω : ‖ω‖ = 1)
    {f : Spacetime 2 → (Spacetime 2) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor 2 2 f)
    (k' : ℕ) (hzero : ∀ ω' ∈ sphereBall ω δ', ∀ y : Spacetime 2, mlrt c 2 k' f y ω' = 0)
    (ω' : SpaceVec 2) (hω' : ‖ω'‖ = 1)
    (l : ↥(orthogonalHyperplane (lightDir c ω'))) :
    mlrt c 2 k' f l.1 ω' = 0 := by
  let S_par (p : ℕ) :=
    Finset.univ.powerset.filter fun S : Finset (Fin (k' + 2)) ↦ S.card % 2 = p
  let T (ζ : Spacetime 2) (α : Fin (k' + 2) → Fin 3) (S : Finset (Fin (k' + 2))) : ℂ :=
    (n2Q c ζ : ℂ) ^ (S.card / 2) *
      ((∏ j ∈ S, (n2W ζ (α j) : ℂ)) * (∏ j ∈ Finset.univ \ S, (n2U c ζ (α j) : ℂ)))
  let coeff p ζ α : ℂ := ∑ S ∈ S_par p, T ζ α S
  let AB p ζ : ℂ := ∑ α, coeff p ζ α * unnormFourier (fourierMomentTerm k' f α) ζ
  have hcoeff_an : ∀ p α, AnalyticOnNhd ℝ (fun ζ ↦ coeff p ζ α) Set.univ := fun p α ↦
    Finset.analyticOnNhd_fun_sum _ fun S _ ↦
      ((analyticOnNhd_n2Q c).pow (S.card / 2)).mul
        ((Finset.analyticOnNhd_fun_prod S fun j _ ↦ analyticOnNhd_n2W (α j)).mul
          (Finset.analyticOnNhd_fun_prod (Finset.univ \ S) fun j _ ↦
            analyticOnNhd_n2U c (α j)))
  have hAB_an : ∀ p, AnalyticOnNhd ℝ (AB p) Set.univ := fun p ↦
    Finset.analyticOnNhd_fun_sum _ fun α _ ↦ (hcoeff_an p α).mul
      (analyticOnNhd_unnormFourier (integrable_fourierMomentTerm k' hf α)
        (hasCompactSupport_fourierMomentTerm k' hf α))
  have hsplit : ∀ (ζ : Spacetime 2) {ω₁ : SpaceVec 2}, ‖ω₁‖ = 1 →
      ⟪ζ, lightDir c ω₁⟫_ℝ = 0 →
      (n2N ζ : ℂ) ^ (k' + 2) *
          iteratedFDeriv ℝ k' (fun η ↦ unnormFourier f η (fun _ ↦ lightDir c ω₁)) ζ
            (fun _ ↦ lightDir c ω₁) =
        AB 0 ζ + ((-ω₁ 0 * ζ 2 + ω₁ 1 * ζ 1 : ℝ) : ℂ) * AB 1 ζ := by
    intro ζ ω₁ hω₁ hζω₁
    obtain ⟨hvec, hs_sq⟩ := n2_decomp_lightDir hω₁ hζω₁
    set s : ℝ := -ω₁ 0 * ζ 2 + ω₁ 1 * ζ 1
    rw [iteratedFDeriv_unnormFourier_n2 hf ζ (lightDir c ω₁), Finset.mul_sum]
    have hprod_id : ∀ α : Fin (k' + 2) → Fin 3,
        (n2N ζ : ℂ) ^ (k' + 2) * ∏ j : Fin (k' + 2), (lightDir c ω₁ (α j) : ℂ) =
          coeff 0 ζ α + (s : ℂ) * coeff 1 ζ α := fun α ↦ by
      have h1 : (n2N ζ : ℂ) ^ (k' + 2) * ∏ j : Fin (k' + 2), (lightDir c ω₁ (α j) : ℂ) =
          ∏ j : Fin (k' + 2), ((s : ℂ) * (n2W ζ (α j) : ℂ) + (n2U c ζ (α j) : ℂ)) := by
        rw [show (n2N ζ : ℂ) ^ (k' + 2) = ∏ _ : Fin (k' + 2), (n2N ζ : ℂ) from by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hcomp := congrArg (fun v : Spacetime 2 ↦ (v (α j) : ℂ)) hvec
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, Complex.ofReal_mul,
          Complex.ofReal_add] at hcomp; rw [hcomp]; ring
      rw [h1, Finset.prod_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ.powerset
        (fun S : Finset (Fin (k' + 2)) ↦ S.card % 2 = 0)]
      have hsC : (s : ℂ) ^ 2 = (n2Q c ζ : ℂ) := by exact_mod_cast hs_sq
      have hE : (∑ S ∈ S_par 0, (∏ j ∈ S, (s : ℂ) * (n2W ζ (α j) : ℂ)) *
          ∏ j ∈ Finset.univ \ S, (n2U c ζ (α j) : ℂ)) = coeff 0 ζ α :=
        Finset.sum_congr rfl fun S hS ↦ by
          have hdiv : S.card = 2 * (S.card / 2) := by have := (Finset.mem_filter.mp hS).2; omega
          rw [Finset.prod_mul_distrib, Finset.prod_const]
          conv_lhs => rw [hdiv, pow_mul, hsC]
          dsimp only [T]; ring
      have hO : (∑ S ∈ Finset.univ.powerset.filter (fun S ↦ ¬S.card % 2 = 0),
          (∏ j ∈ S, (s : ℂ) * (n2W ζ (α j) : ℂ)) *
            ∏ j ∈ Finset.univ \ S, (n2U c ζ (α j) : ℂ)) = (s : ℂ) * coeff 1 ζ α := by
        rw [show (Finset.univ.powerset.filter fun S : Finset (Fin (k' + 2)) ↦
            ¬S.card % 2 = 0) = S_par 1 from by ext S; simp [S_par], Finset.mul_sum]
        exact Finset.sum_congr rfl fun S hS ↦ by
          have hdiv : S.card = 2 * (S.card / 2) + 1 := by
            have := (Finset.mem_filter.mp hS).2; omega
          rw [Finset.prod_mul_distrib, Finset.prod_const]
          conv_lhs => rw [hdiv, pow_add, pow_mul, hsC, pow_one]
          dsimp only [T]; ring
      rw [hE, hO]
    have hterm : ∀ α : Fin (k' + 2) → Fin 3,
        (n2N ζ : ℂ) ^ (k' + 2) * ((∏ j : Fin (k' + 2), (lightDir c ω₁ (α j) : ℂ)) *
            unnormFourier (fourierMomentTerm k' f α) ζ) =
          coeff 0 ζ α * unnormFourier (fourierMomentTerm k' f α) ζ +
            (s : ℂ) * (coeff 1 ζ α * unnormFourier (fourierMomentTerm k' f α) ζ) := fun α ↦ by
      rw [← mul_assoc, hprod_id α]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsq_cone : ∀ ζ ∈ spacelikeSliceConeC c ω δ',
      AB 0 ζ ^ 2 = (n2Q c ζ : ℂ) * AB 1 ζ ^ 2 := by
    intro ζ hζ
    obtain ⟨_, ω₁, hω₁_mem, hζω₁⟩ := (mem_spacelikeSliceConeC_iff c ω δ' ζ).mp hζ
    have hω₁_norm : ‖ω₁‖ = 1 := ((mem_sphereBall_iff ω δ' ω₁).mp hω₁_mem).1
    have hfs := fourier_slice_tensor_moment hc hf hω₁_norm hζω₁ k'
    have hhy0 : hyperplaneFourier c ω₁ (fun tx ↦ mlrt c 2 k' f tx ω₁) ζ = 0 := by
      rw [hyperplaneFourier_apply]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun m ↦ by
        dsimp only; rw [hzero ω₁ hω₁_mem m.1, zero_mul]; rfl)
    rw [hhy0] at hfs
    have hpre_ne : ((Real.sqrt (c ^ 2 + 1) : ℂ)⁻¹ *
        (Complex.I / ((c ^ 2 + 1 : ℝ) : ℂ)) ^ k') ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (by positivity)))) (pow_ne_zero _ (div_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.mpr (by positivity))))
    have hiter0 : iteratedFDeriv ℝ k' (fun η ↦ unnormFourier f η (fun _ ↦ lightDir c ω₁)) ζ
        (fun _ ↦ lightDir c ω₁) = 0 := (mul_eq_zero.mp hfs.symm).resolve_left hpre_ne
    have hlin := hsplit ζ hω₁_norm hζω₁; rw [hiter0, mul_zero] at hlin
    have hA_eq : AB 0 ζ = -(((-ω₁ 0 * ζ 2 + ω₁ 1 * ζ 1 : ℝ) : ℂ) * AB 1 ζ) :=
      eq_neg_of_add_eq_zero_left hlin.symm
    have hsC : ((-ω₁ 0 * ζ 2 + ω₁ 1 * ζ 1 : ℝ) : ℂ) ^ 2 = (n2Q c ζ : ℂ) := by
      exact_mod_cast (n2_decomp_lightDir hω₁_norm hζω₁).2
    rw [hA_eq, neg_sq, mul_pow, hsC]
  have hsq_all : ∀ ζ : Spacetime 2, AB 0 ζ ^ 2 = (n2Q c ζ : ℂ) * AB 1 ζ ^ 2 := by
    obtain ⟨ζ₀, hζ₀⟩ := nonempty_spacelikeSliceCone_c (by omega : 2 ≤ 2) hδ' hω
    have hev : (fun ζ ↦ AB 0 ζ ^ 2) =ᶠ[𝓝 ζ₀] (fun ζ ↦ (n2Q c ζ : ℂ) * AB 1 ζ ^ 2) :=
      Filter.eventually_of_mem ((isOpen_spacelikeSliceCone_c hc ω δ').mem_nhds hζ₀) hsq_cone
    exact fun ζ ↦ ((hAB_an 0).pow 2).eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_n2Q c).mul ((hAB_an 1).pow 2)) isPreconnected_univ (mem_univ ζ₀) hev
      (mem_univ ζ)
  have hAB0 := vanishing_of_sq_eq_q_mul_sq hc (hAB_an 0) (hAB_an 1) hsq_all
  let g : ↥(orthogonalHyperplane (lightDir c ω')) → ℂ := fun x ↦ mlrt c 2 k' f x.1 ω'
  let ζ₀_vec : Spacetime 2 := lightDir 0 (WithLp.toLp 2 ![-ω' 1, ω' 0])
  have hζ₀_orth : ζ₀_vec ∈ orthogonalHyperplane (lightDir c ω') := by
    rw [mem_orthogonalHyperplane_iff, real_inner_comm, inner_lightDir, Fin.sum_univ_two,
      lightDir_apply_zero, (lightDir_apply_succ _ _ 0).trans rfl,
      (lightDir_apply_succ _ _ 1).trans rfl]
    simp; ring
  have hζ₀_ne : (⟨ζ₀_vec, hζ₀_orth⟩ : ↥(orthogonalHyperplane (lightDir c ω'))) ≠ 0 := by
    intro h0
    have hval : ζ₀_vec = 0 := congrArg Subtype.val h0
    have hω_sq := EuclideanSpace.norm_sq_eq ω'; rw [hω', one_pow, Fin.sum_univ_two] at hω_sq
    have h1 : (0 : ℝ) = -ω' 1 :=
      (congrArg (fun v : Spacetime 2 ↦ v 1) hval).symm.trans ((lightDir_apply_succ _ _ 0).trans rfl)
    have h2 : (0 : ℝ) = ω' 0 :=
      (congrArg (fun v : Spacetime 2 ↦ v 2) hval).symm.trans ((lightDir_apply_succ _ _ 1).trans rfl)
    simp only [Real.norm_eq_abs, sq_abs] at hω_sq; nlinarith
  have hU_zero : ∀ ζ ∈ ({ ζ : ↥(orthogonalHyperplane (lightDir c ω')) | ζ ≠ 0 }),
      unnormFourier g ζ = 0 := fun ζ hζ ↦ by
    have hN_pos : 0 < n2N ζ.1 := by
      refine lt_of_le_of_ne (by dsimp only [n2N]; positivity) fun hN0 ↦ hζ (Subtype.ext ?_)
      dsimp only [n2N] at hN0
      have h1 : ζ.1 1 = 0 := by nlinarith [sq_nonneg (ζ.1 1), sq_nonneg (ζ.1 2)]
      have h2 : ζ.1 2 = 0 := by nlinarith [sq_nonneg (ζ.1 1), sq_nonneg (ζ.1 2)]
      have horth := (mem_orthogonalHyperplane_iff (lightDir c ω') ζ.1).mp ζ.2
      rw [real_inner_comm, inner_lightDir, Fin.sum_univ_two] at horth
      have h0 : ζ.1 0 = 0 := (mul_eq_zero.mp (by
        change c * ζ.1 0 + (ω' 0 * ζ.1 1 + ω' 1 * ζ.1 2) = 0 at horth
        simpa [h1, h2] using horth)).resolve_left hc.ne'
      ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        assumption
    have hζ_orth := (mem_orthogonalHyperplane_iff (lightDir c ω') ζ.1).mp ζ.2
    have hsp := hsplit ζ.1 hω' hζ_orth
    rw [(hAB0 ζ.1).1, (hAB0 ζ.1).2, mul_zero, add_zero] at hsp
    have hiter0 := (mul_eq_zero.mp hsp).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hN_pos.ne'))
    have hfs := fourier_slice_tensor_moment hc hf hω' hζ_orth k'
    rw [hiter0, mul_zero] at hfs
    have hsub : unnormFourier g ζ =
        hyperplaneFourier c ω' (fun tx ↦ mlrt c 2 k' f tx ω') ζ.1 := by
      rw [unnormFourier_apply, hyperplaneFourier_apply]
      congr 1 with x; rw [smul_eq_mul, mul_comm]; rfl
    exact hsub.trans hfs
  exact eq_zero_of_continuous_of_unnormFourier_eqOn_open
    (continuous_mlrt_hyperplane hc k' hf ω') (hasCompactSupport_mlrt_hyperplane c k' hf ω')
    isOpen_ne ⟨⟨ζ₀_vec, hζ₀_orth⟩, hζ₀_ne⟩ hU_zero l

end PlanarAnalyticContinuation

section Preresult1

/-- Top-moment trace-minus-radial identity (`Lemma \ref{preresult_1}` of `arXiv:2510.18450`,
for `k ≤ 1` when `mlrt c 2 2 f · ω' = 0` on `sphereBall ω₀ δ`). -/
theorem preresult_1_of_top_moment {n : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 2 f)
    {ω₀ : SpaceVec n} {δ : ℝ}
    (hvanish : ∀ ω' ∈ sphereBall ω₀ δ, ∀ y : Spacetime n, mlrt c 2 2 f y ω' = 0)
    {k : ℕ} (hk : k ≤ 1) {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ) (tx : Spacetime n) :
    ∑ i : Fin n, mlrt c 0 k
        (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω -
      ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) * mlrt c 0 k
        (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω =
      ((c : ℂ) * (1 - (n : ℂ))) * mlrt c 1 k (fun y ↦ tensorSlice (f y) 0) tx ω := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact preresult_1_zero hc hf hvanish hω tx
  · obtain ⟨hω1, hω_dist⟩ := (mem_sphereBall_iff ω₀ δ ω).mp hω
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : ω = 0 := Subsingleton.elim ω 0; simp [h0] at hω1
    rcases eq_or_ne n 1 with rfl | hn1
    · have hsq : (ω 0 : ℂ) ^ 2 = 1 := by
        simpa [Fin.sum_univ_one] using sum_sq_of_norm_one_p1 hω1
      simp only [Fin.sum_univ_one, Nat.cast_one, sub_self, mul_zero, zero_mul]
      have h1 : (ω 0 : ℂ) * (ω 0 : ℂ) = 1 := by simpa [pow_two] using hsq
      rw [h1, one_mul, sub_self]
    let δ' : ℝ := δ - ‖ω - ω₀‖
    have hδ' : 0 < δ' := sub_pos.mpr hω_dist
    have hsub : sphereBall ω δ' ⊆ sphereBall ω₀ δ := fun ω' hω' ↦ by
      rw [mem_sphereBall_iff] at hω' ⊢; refine ⟨hω'.1, ?_⟩
      have htri : ‖ω' - ω₀‖ ≤ ‖ω' - ω‖ + ‖ω - ω₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ω' - ω) (ω - ω₀)
      linarith [hω'.2]
    rcases eq_or_ne n 2 with rfl | hn2
    · have hlower : ∀ j ≤ 2, ∀ ω' ∈ sphereBall ω δ', ∀ y : Spacetime 2,
          mlrt c 2 j f y ω' = 0 := fun j hj ω' hω' y ↦
        mlrt_eq_zero_of_top_moment_eq_zero hc 2 hf ω' (hvanish ω' (hsub hω')) j hj y
      have hsph2 : ∀ (y : Spacetime 2) (ω' : Metric.sphere (0 : SpaceVec 2) 1),
          mlrtSphere c 2 2 f y ω' = 0 := by
        intro y ⟨ω', hω'_mem⟩
        have hω'_norm : ‖ω'‖ = 1 := by simpa using hω'_mem
        let κ := Real.sqrt (c ^ 2 + 1)
        have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
        let u : Spacetime 2 := κ⁻¹ • lightDir c ω'
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ_pos),
            norm_lightDir_of_mem_sphere c hω'_mem, inv_mul_cancel₀ hκ_pos.ne']
        have hvu : lightDir c ω' = κ • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hκ_pos.ne', one_smul]
        let l₁ : Spacetime 2 := y - ⟪y, u⟫_ℝ • u
        have hl₁_v : l₁ ∈ orthogonalHyperplane (lightDir c ω') := by
          rw [mem_orthogonalHyperplane_iff, hvu, inner_smul_right,
            (mem_orthogonalHyperplane_iff u l₁).mp
              (sub_inner_smul_mem_orthogonalHyperplane u hu_norm y), mul_zero]
        let l : ↥(orthogonalHyperplane (lightDir c ω')) := ⟨l₁, hl₁_v⟩
        let r₀ : ℝ := ⟪y, u⟫_ℝ / κ
        have hy_eq : y = l.1 + r₀ • lightDir c ω' := by
          have hr₀v : r₀ • lightDir c ω' = ⟪y, u⟫_ℝ • u := by
            dsimp only [r₀]; rw [hvu, smul_smul, div_mul_cancel₀ _ hκ_pos.ne']
          rw [hr₀v]; dsimp only [l, l₁]; abel
        have hhyp : ∀ j ≤ 2, mlrt c 2 j f l.1 ω' = 0 := fun j hj ↦
          mlrt_hyperplane_eq_zero_n2 hc hδ' hω1 hf j (hlower j hj) ω' hω'_norm l
        let F : ℝ → ℂ := fun s ↦ f (l.1 + s • lightDir c ω') (fun _ ↦ lightDir c ω')
        have hshift : mlrt c 2 2 f y ω' = ∫ s : ℝ, ((s - r₀ : ℝ) : ℂ) ^ 2 * F s := by
          rw [hy_eq, mlrt_apply]
          have hadd := integral_add_right_eq_self (μ := volume)
            (fun s : ℝ ↦ ((s - r₀ : ℝ) : ℂ) ^ 2 * F s) r₀
          simp only [add_sub_cancel_right] at hadd; rw [← hadd]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only [F]; rw [add_assoc, ← add_smul, add_comm r₀ s]
        have hexp : (fun s : ℝ ↦ ((s - r₀ : ℝ) : ℂ) ^ 2 * F s) = fun s : ℝ ↦ ((s : ℂ) ^ 2 * F s) +
            ((-2 * (r₀ : ℂ)) * ((s : ℂ) ^ 1 * F s) + (r₀ : ℂ) ^ 2 * ((s : ℂ) ^ 0 * F s)) := by
          ext s; rw [Complex.ofReal_sub]; ring
        have hint2 : Integrable (fun s : ℝ ↦ (s : ℂ) ^ 2 * F s) volume :=
          integrable_mlrt_integrand hc 2 hf l.1 ω'
        have hint1 : Integrable (fun s : ℝ ↦ (-2 * (r₀ : ℂ)) * ((s : ℂ) ^ 1 * F s)) volume :=
          (integrable_mlrt_integrand hc 1 hf l.1 ω').const_mul (-2 * (r₀ : ℂ))
        have hint0 : Integrable (fun s : ℝ ↦ (r₀ : ℂ) ^ 2 * ((s : ℂ) ^ 0 * F s)) volume :=
          (integrable_mlrt_integrand hc 0 hf l.1 ω').const_mul ((r₀ : ℂ) ^ 2)
        have hint10 : Integrable (fun s : ℝ ↦ (-2 * (r₀ : ℂ)) * ((s : ℂ) ^ 1 * F s) +
            (r₀ : ℂ) ^ 2 * ((s : ℂ) ^ 0 * F s)) volume := hint1.add hint0
        rw [mlrtSphere_apply, hshift, hexp, integral_add hint2 hint10, integral_add hint1 hint0,
          integral_const_mul, integral_const_mul]
        simp only [F, ← mlrt_apply, hhyp 2 le_rfl, hhyp 1 (by omega), hhyp 0 (by omega),
          mul_zero, add_zero]
      obtain ⟨u, _, hfu⟩ := ((mlrtSphere_ker (by omega : 2 ≤ 2) hc hf).mp hsph2).2 le_rfl
      exact preresult_1_of_symProdSub_minkowski hc.ne' hfu hω1 tx
    · obtain ⟨u, _, hfu⟩ :=
        ((mlrtSphere_partial_ker (by omega : 3 ≤ n) hc hδ' hω1 hf).mp
          (fun y ω' hω' ↦ hvanish ω' (hsub hω') y)).2 le_rfl
      exact preresult_1_of_symProdSub_minkowski hc.ne' hfu hω1 tx

/-- Trace-minus-radial identity (`Lemma \ref{preresult_1}` of `arXiv:2510.18450`). -/
theorem preresult_1 {n : ℕ} {c : ℝ} (hc : 0 < c)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 2 f)
    {ω₀ : SpaceVec n} {δ : ℝ}
    (hvanish : ∀ k' ≤ 2, ∀ ω' ∈ sphereBall ω₀ δ, ∀ y : Spacetime n, mlrt c 2 k' f y ω' = 0)
    {k : ℕ} (hk : k ≤ 1) {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ) (tx : Spacetime n) :
    ∑ i : Fin n, mlrt c 0 k
        (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ i)) tx ω -
      ∑ i : Fin n, ∑ j : Fin n, (ω i : ℂ) * (ω j : ℂ) * mlrt c 0 k
        (fun y ↦ tensorSlice (tensorSlice (f y) (Fin.succ i)) (Fin.succ j)) tx ω =
      ((c : ℂ) * (1 - (n : ℂ))) * mlrt c 1 k (fun y ↦ tensorSlice (f y) 0) tx ω :=
  preresult_1_of_top_moment hc hf (hvanish 2 le_rfl) hk hω tx

end Preresult1

end Papers.arxiv_2510_18450
