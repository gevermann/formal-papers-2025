module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.OscillationAndZeros
public import Papers.arxiv_2508_12369.VariationalSpectrum

/-!
# Variational Eigenvalue Bounds for the Sturm--Liouville-Type Problem

This module proves in Lean with standard axioms the exact eigenvalue formula for the comparison
problem `-(g y')' = μ (1 / g) y` (`(3.7)`–`(3.8)`), the variational lower and upper bounds
(Theorems 3.4 and 3.5) for the `n`-th Dirichlet eigenvalue `λ_n` of the non-self-adjoint
Sturm--Liouville-type problem `(3.2)` from `arXiv:2508.12369v2`, together with a
concrete non-self-adjoint spectral benchmark.

## Main declarations

- `Papers.arxiv_2508_12369.nthDirichletEigenvalue_inv_weight_eq`: exact `n`-th Dirichlet
  eigenvalue `((n * π) / ∫_a^b (g(t))⁻¹ dt) ^ 2` for `-(g y')' = μ (1 / g) y`.
- `Papers.arxiv_2508_12369.nthDirichletEigenvalue_ge_lower_bound`: Theorem 3.4 (lower bound on
  `λ_n`).
- `Papers.arxiv_2508_12369.nthDirichletEigenvalue_le_upper_bound`: Theorem 3.5 (upper bound on
  `λ_n`).
- `Papers.arxiv_2508_12369.nonSelfAdjoint_eigenvalue_bounds_benchmark`: concrete benchmark on
  `[0, 1]` instantiating Theorems 3.4 and 3.5 jointly on a genuine non-self-adjoint problem.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3.2, equations `(3.3)`–`(3.8)`, Theorem 3.4 (`th:lower-bound`), and Theorem 3.5
  (`th:upper-bound`).

## Formalization notes

- None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Exact Spectrum of the Comparison Problem `-(g y')' = μ (1 / g) y` -/

private lemma ebHasDerivWithinAt_primitive_Icc {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ t in a..r, w t) (w x) (Icc a b) x := by
  let g : ℝ → ℝ := fun s ↦ w (projIcc a b hab s)
  have hg_cont : Continuous g :=
    hw.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  have hprim : HasDerivAt (fun r ↦ ∫ s in a..r, g s) (w x) x := by
    simpa only [g, projIcc_of_mem hab hx] using (hg_cont.integral_hasStrictDerivAt a x).hasDerivAt
  have hEq : ∀ r ∈ Icc a b, (∫ s in a..r, w s) = ∫ s in a..r, g s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr hs)]
  exact hprim.hasDerivWithinAt.congr hEq (hEq x hx)

/-- Exact `n`-th Dirichlet eigenvalue `((n * π) / ∫_a^b (g(t))⁻¹ dt) ^ 2` (`n ≥ 1`) of the
weighted Sturm--Liouville problem `-(g y')' = μ (1 / g) y`, `y(a) = y(b) = 0`. -/
theorem nthDirichletEigenvalue_inv_weight_eq {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hg_pos : ∀ x ∈ Icc a b, 0 < g x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue g 0 0 (fun x ↦ (g x)⁻¹) a b hab
      hg hg_pos continuousOn_const continuousOn_const (hg.inv₀ fun x hx ↦ (hg_pos x hx).ne')
      (fun x hx ↦ inv_pos.mpr (hg_pos x hx)) n =
      ((n : ℝ) * Real.pi / ∫ t in a..b, (g t)⁻¹) ^ 2 := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  let invg : ℝ → ℝ := fun x ↦ (g x)⁻¹
  have hinvg : ContinuousOn invg (Icc a b) := hg.inv₀ fun x hx ↦ (hg_pos x hx).ne'
  have hinvg_pos : ∀ x ∈ Icc a b, 0 < invg x := fun x hx ↦ inv_pos.mpr (hg_pos x hx)
  let τ : ℝ → ℝ := fun x ↦ ∫ t in a..x, invg t
  let L : ℝ := ∫ t in a..b, invg t
  have hL_pos : 0 < L :=
    intervalIntegral.integral_pos hab hinvg
      (fun x hx ↦ (hinvg_pos x (Ioc_subset_Icc_self hx)).le) ⟨a, ha_mem, hinvg_pos a ha_mem⟩
  have hτ_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt τ (invg x) (Icc a b) x :=
    fun x hx ↦ ebHasDerivWithinAt_primitive_Icc hab.le hinvg hx
  have hτ_cont : ContinuousOn τ (Icc a b) := fun x hx ↦ (hτ_deriv x hx).continuousWithinAt
  have hτ_strictMono : StrictMonoOn τ (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hτ_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_icc := Ioo_subset_Icc_self hx
    rw [((hτ_deriv x hx_icc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    exact hinvg_pos x hx_icc
  let ω₀ : ℝ := (n : ℝ) * Real.pi / L
  have hω₀_pos : 0 < ω₀ := by positivity
  let μ₀ : ℝ := ω₀ ^ 2
  let y : ℝ → ℝ := fun x ↦ Real.sin (ω₀ * τ x)
  have hy_deriv : ∀ x ∈ Icc a b,
      HasDerivWithinAt y (Real.cos (ω₀ * τ x) * (ω₀ * invg x)) (Icc a b) x := fun x hx ↦
    ((hτ_deriv x hx).const_mul ω₀).sin
  have hg_qd : ∀ x ∈ Icc a b,
      g x * quasiDerivWithin 0 y (Icc a b) x = ω₀ * Real.cos (ω₀ * τ x) := fun x hx ↦ by
    rw [quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero,
      (hy_deriv x hx).derivWithin (uniqueDiffOn_Icc hab x hx)]
    have hgi : g x * invg x = 1 := mul_inv_cancel₀ (hg_pos x hx).ne'
    calc g x * (Real.cos (ω₀ * τ x) * (ω₀ * invg x))
        = (g x * invg x) * (ω₀ * Real.cos (ω₀ * τ x)) := by ring
      _ = ω₀ * Real.cos (ω₀ * τ x) := by rw [hgi, one_mul]
  have hsol : IsQuasiSLEigenSolOn g 0 0 invg μ₀ y (Icc a b) := by
    rw [isQuasiSLEigenSolOn_iff, isLinearQuasiSLSolOn_iff]
    refine ⟨fun x hx ↦ (hy_deriv x hx).differentiableWithinAt, fun x hx ↦ ?_⟩
    have hcos_d : HasDerivWithinAt (fun t ↦ ω₀ * Real.cos (ω₀ * τ t))
        (ω₀ * (-Real.sin (ω₀ * τ x) * (ω₀ * invg x))) (Icc a b) x :=
      ((hτ_deriv x hx).const_mul ω₀).cos.const_mul ω₀
    refine (hcos_d.congr_of_eventuallyEq_of_mem
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ hg_qd t ht) hx).congr_deriv ?_
    simp only [Pi.zero_apply, zero_mul, zero_add, μ₀, y]; ring
  have hya : y a = 0 := by simp [y, τ]
  have hdy_pos : 0 < derivWithin y (Icc a b) a := by
    rw [(hy_deriv a ha_mem).derivWithin (uniqueDiffOn_Icc hab a ha_mem)]
    simp only [τ, intervalIntegral.integral_same, mul_zero, Real.cos_zero, one_mul]
    exact mul_pos hω₀_pos (hinvg_pos a ha_mem)
  have hω₀_τb : ω₀ * τ b = (n : ℝ) * Real.pi := by
    dsimp only [ω₀, τ, L]
    rw [div_mul_cancel₀ _ hL_pos.ne']
  have hex_root : ∀ j ∈ Finset.Icc 1 n, ∃ x ∈ Ioc a b, ω₀ * τ x = (j : ℝ) * Real.pi := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.2
    have htarget_mem : (j : ℝ) / (n : ℝ) * L ∈ Icc (τ a) (τ b) := by
      rw [show τ a = 0 by simp [τ], show τ b = L by rfl]
      refine ⟨by positivity, ?_⟩
      have hdiv_le : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hjn
      nlinarith
    obtain ⟨x, hx_icc, hτx⟩ := intermediate_value_Icc hab.le hτ_cont htarget_mem
    have hτx_pos : τ a < τ x := by
      rw [show τ a = 0 by simp [τ], hτx]; positivity
    have hx_gt : a < x := by
      rcases eq_or_lt_of_le hx_icc.1 with rfl | hlt
      · linarith
      · exact hlt
    refine ⟨x, ⟨hx_gt, hx_icc.2⟩, ?_⟩
    dsimp only [ω₀]
    rw [hτx]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hL_pos.ne', hn_ne]
  choose xRoot hxRoot_ioc hxRoot_eq using hex_root
  let S : Finset ℝ := (Finset.Icc 1 n).attach.image fun j ↦ xRoot j.1 j.2
  have hkth : IsKthEigenZero g 0 0 invg a b μ₀ n b := by
    rw [isKthEigenZero_iff]
    refine ⟨hn, ⟨hab, le_rfl⟩, y, hsol, hya, hdy_pos, ?_, S,
      fun t ↦ ⟨fun ht ↦ ?_, fun ⟨ht_ioc, hyt⟩ ↦ ?_⟩, ?_⟩
    · simp only [y, hω₀_τb, show (n : ℝ) * Real.pi = ((n : ℤ) : ℝ) * Real.pi by norm_cast,
        Real.sin_int_mul_pi]
    · obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨hxRoot_ioc j hj, ?_⟩
      simp only [y, hxRoot_eq j hj, show (j : ℝ) * Real.pi = ((j : ℤ) : ℝ) * Real.pi by norm_cast,
        Real.sin_int_mul_pi]
    · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hyt
      have ht_icc : t ∈ Icc a b := ⟨ht_ioc.1.le, ht_ioc.2⟩
      have hτ_gt : 0 < τ t := by
        have h1 := hτ_strictMono ha_mem ht_icc ht_ioc.1
        simpa [τ] using h1
      have hτ_le : τ t ≤ L := by
        rcases eq_or_lt_of_le ht_ioc.2 with rfl | hlt
        · exact le_rfl
        · exact (hτ_strictMono ht_icc hb_mem hlt).le
      have hm_pos : (0 : ℝ) < m := by
        have h1 : 0 < (m : ℝ) * Real.pi := hm ▸ mul_pos hω₀_pos hτ_gt
        exact pos_of_mul_pos_left h1 Real.pi_pos.le
      have hm_le : (m : ℝ) ≤ n := by
        have h1 : (m : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi := by
          rw [hm, ← hω₀_τb]; exact mul_le_mul_of_nonneg_left hτ_le hω₀_pos.le
        exact le_of_mul_le_mul_right h1 Real.pi_pos
      have hm_int_pos : 0 < m := Int.cast_pos.mp hm_pos
      have hm_int_le : m ≤ n := Int.cast_le.mp hm_le
      let j : ℕ := m.toNat
      have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hj_cast : (j : ℝ) = m := by
        exact_mod_cast Int.toNat_of_nonneg hm_int_pos.le
      have hτ_eq : τ t = τ (xRoot j hj_mem) := by
        apply mul_left_cancel₀ hω₀_pos.ne'
        rw [← hm, hxRoot_eq j hj_mem, hj_cast]
      have hxRoot_icc : xRoot j hj_mem ∈ Icc a b :=
        ⟨(hxRoot_ioc j hj_mem).1.le, (hxRoot_ioc j hj_mem).2⟩
      have ht_eq : t = xRoot j hj_mem := hτ_strictMono.injOn ht_icc hxRoot_icc hτ_eq
      exact Finset.mem_image.mpr ⟨⟨j, hj_mem⟩, Finset.mem_attach _ _, ht_eq.symm⟩
    · have hinj : Function.Injective (fun j : {j // j ∈ Finset.Icc 1 n} ↦ xRoot j.1 j.2) := by
        intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
        have heq' : xRoot j₁ hj₁ = xRoot j₂ hj₂ := heq
        have h1 : (j₁ : ℝ) * Real.pi = (j₂ : ℝ) * Real.pi := by
          rw [← hxRoot_eq j₁ hj₁, heq', hxRoot_eq j₂ hj₂]
        have h2 : (j₁ : ℝ) = (j₂ : ℝ) := mul_right_cancel₀ Real.pi_ne_zero h1
        ext; exact Nat.cast_injective h2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Icc]
      omega
  have h0c : ContinuousOn (0 : ℝ → ℝ) (Icc a b) := continuousOn_const
  have heig_phase : eigenPhaseFun g 0 0 invg μ₀ a b b = (1 - (n : ℝ)) * Real.pi :=
    ((isKthEigenZero_iff_eigenPhaseFun hab hg hg_pos h0c h0c hinvg hn b).mp hkth).2
  let θ₀ : ℝ → ℝ := fun x ↦ eigenPhaseFun g 0 0 invg μ₀ a b x - Real.pi
  have hθ₀_a : θ₀ a = 0 := by
    change eigenPhaseFun g 0 0 invg μ₀ a b a - Real.pi = 0
    rw [eigenPhaseFun_init hab.le hg hg_pos h0c h0c hinvg, sub_self]
  have hθ₀_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt θ₀
        (linearPruferPhaseRHS g 0 (fun t ↦ 0 - μ₀ * invg t) x (θ₀ x)) (Icc a b) x := fun x hx ↦ by
    refine ((eigenPhaseFun_hasDerivWithinAt hab.le hg hg_pos h0c h0c hinvg (lam := μ₀)
      x hx).sub_const Real.pi).congr_deriv ?_
    simp only [linearPruferPhaseRHS_apply, Pi.zero_apply, Real.sin_sub_pi, Real.cos_sub_pi, θ₀]
    ring
  have hdir_b : dirichletPhaseFromZero g 0 0 invg μ₀ a b b = -(n : ℝ) * Real.pi := by
    have heq := eqOn_dirichletPhaseFromZero hab.le hg hg_pos h0c h0c hinvg μ₀ hθ₀_a hθ₀_d hb_mem
    change θ₀ b = dirichletPhaseFromZero g 0 0 invg μ₀ a b b at heq
    rw [← heq]
    dsimp only [θ₀]
    rw [heig_phase]
    ring
  have hanti : StrictAnti fun μ ↦ dirichletPhaseFromZero g 0 0 invg μ a b b :=
    fun _ _ h ↦ dirichletPhaseFromZero_strictAnti_lam hab hg hg_pos h0c h0c hinvg hinvg_pos h
  exact hanti.injective
    ((dirichletPhaseFromZero_nthDirichletEigenvalue hab hg hg_pos h0c h0c hinvg
      hinvg_pos hn).trans hdir_b.symm)

/-! ### 2. Rayleigh Quotient Comparison and Subspace Helpers -/

private lemma ebContinuous_finset_sum_fun {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : X ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ebSymBilin_sum_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_add : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hB_smul : ∀ (c : ℝ) u v, B (c • u) v = c * B u v)
    (hB_zero : ∀ v, B 0 v = 0) {m : ℕ} (c : Fin m → ℝ) (v : Fin m → E) (w : E) :
    B (∑ i : Fin m, c i • v i) w = ∑ i : Fin m, c i * B (v i) w := by
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hB_zero w
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, hB_add, hB_smul, ih, Finset.sum_insert hi]

private lemma ebSymBilin_expand_coord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_comm : ∀ u v, B u v = B v u)
    (hB_add : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hB_smul : ∀ (c : ℝ) u v, B (c • u) v = c * B u v)
    (hB_zero : ∀ v, B 0 v = 0) {m : ℕ} (v : Fin m → E) (x : Fin m → ℝ) :
    B (∑ i : Fin m, x i • v i) (∑ j : Fin m, x j • v j) =
      ∑ i : Fin m, ∑ j : Fin m, x i * (x j * B (v i) (v j)) := by
  rw [ebSymBilin_sum_left B hB_add hB_smul hB_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB_comm, ebSymBilin_sum_left B hB_add hB_smul hB_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB_comm]

private lemma ebBddAbove_rayleigh_of_bilin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I : E → E → ℝ) (R : E → ℝ)
    (hR : ∀ u, R u = B u u / I u u)
    (hB_comm : ∀ u v, B u v = B v u)
    (hB_add : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hB_smul : ∀ (c : ℝ) u v, B (c • u) v = c * B u v)
    (hB_zero : ∀ v, B 0 v = 0)
    (hI_comm : ∀ u v, I u v = I v u)
    (hI_add : ∀ u₁ u₂ v, I (u₁ + u₂) v = I u₁ v + I u₂ v)
    (hI_smul : ∀ (c : ℝ) u v, I (c • u) v = c * I u v)
    (hI_zero : ∀ v, I 0 v = 0)
    (hI_pos : ∀ u, u ≠ 0 → 0 < I u u)
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] :
    BddAbove {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ R u = r} := by
  let bS := Module.finBasis ℝ S
  let m := Module.finrank ℝ S
  let φ : (Fin m → ℝ) → E := fun x ↦ ∑ i : Fin m, x i • (bS i).1
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hli : LinearIndependent ℝ (fun i : Fin m ↦ (bS i).1) :=
      bS.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    exact funext fun i ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (x - y)
      (by simp only [φ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hxy, sub_self]) i)
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hnum_cont : Continuous fun x : Fin m → ℝ ↦ B (φ x) (φ x) := by
    have heq : (fun x : Fin m → ℝ ↦ B (φ x) (φ x)) = fun x : Fin m → ℝ ↦
        ∑ i : Fin m, ∑ j : Fin m, x i * (x j * B (bS i).1 (bS j).1) :=
      funext fun x ↦ ebSymBilin_expand_coord B hB_comm hB_add hB_smul hB_zero _ x
    rw [heq]
    exact ebContinuous_finset_sum_fun _ _ fun i _ ↦ ebContinuous_finset_sum_fun _ _ fun j _ ↦
      (continuous_apply i).mul ((continuous_apply j).mul continuous_const)
  have hden_cont : Continuous fun x : Fin m → ℝ ↦ I (φ x) (φ x) := by
    have heq : (fun x : Fin m → ℝ ↦ I (φ x) (φ x)) = fun x : Fin m → ℝ ↦
        ∑ i : Fin m, ∑ j : Fin m, x i * (x j * I (bS i).1 (bS j).1) :=
      funext fun x ↦ ebSymBilin_expand_coord I hI_comm hI_add hI_smul hI_zero _ x
    rw [heq]
    exact ebContinuous_finset_sum_fun _ _ fun i _ ↦ ebContinuous_finset_sum_fun _ _ fun j _ ↦
      (continuous_apply i).mul ((continuous_apply j).mul continuous_const)
  have hray_cont : ContinuousOn (fun x : Fin m → ℝ ↦ R (φ x))
      (Metric.sphere (0 : Fin m → ℝ) 1) := by
    have hdiv : (fun x : Fin m → ℝ ↦ R (φ x)) =
        (fun x ↦ B (φ x) (φ x)) / (fun x ↦ I (φ x) (φ x)) := funext fun x ↦ hR (φ x)
    rw [hdiv]
    refine hnum_cont.continuousOn.div hden_cont.continuousOn fun x hx ↦
      (hI_pos (φ x) fun h0 ↦ ?_).ne'
    have hx0 : x = 0 := hφ_inj (h0.trans hφ_zero.symm)
    have hn1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hx0, norm_zero] at hn1; exact zero_ne_one hn1
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).bddAbove_image hray_cont
  refine ⟨M, ?_⟩
  rintro r ⟨u, huS, hu_ne, rfl⟩
  let x : Fin m → ℝ := bS.repr ⟨u, huS⟩
  have hφx : φ x = u := by
    have h1 : ((∑ i : Fin m, x i • bS i : S) : E) = u := congrArg Subtype.val (bS.sum_repr ⟨u, huS⟩)
    simpa only [φ, x, Submodule.coe_sum, Submodule.coe_smul] using h1
  have hx_ne : x ≠ 0 := fun h0 ↦ hu_ne (hφx ▸ h0 ▸ hφ_zero)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let y : Fin m → ℝ := ‖x‖⁻¹ • x
  have hy_mem : y ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
      inv_mul_cancel₀ hnx.ne']
  have hφy : φ y = ‖x‖⁻¹ • u := by
    calc φ y = ∑ i : Fin m, (‖x‖⁻¹ * x i) • (bS i).1 := rfl
      _ = ∑ i : Fin m, ‖x‖⁻¹ • (x i • (bS i).1) :=
            Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = ‖x‖⁻¹ • φ x := (Finset.smul_sum).symm
      _ = ‖x‖⁻¹ • u := by rw [hφx]
  have hR_smul : R (‖x‖⁻¹ • u) = R u := by
    have hc : ‖x‖⁻¹ ≠ 0 := inv_ne_zero hnx.ne'
    have hB2 : B (‖x‖⁻¹ • u) (‖x‖⁻¹ • u) = ‖x‖⁻¹ ^ 2 * B u u := by
      rw [hB_smul, hB_comm, hB_smul]; ring
    have hI2 : I (‖x‖⁻¹ • u) (‖x‖⁻¹ • u) = ‖x‖⁻¹ ^ 2 * I u u := by
      rw [hI_smul, hI_comm, hI_smul]; ring
    rw [hR, hR, hB2, hI2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  rw [← hR_smul, ← hφy]
  exact hM ⟨y, hy_mem, rfl⟩

private lemma ebBddAbove_rayleighQuotient_submodule {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2)) [FiniteDimensional ℝ S] :
    BddAbove {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ quasiSLRayleighQuotient p Q ω a b u = r} :=
  ebBddAbove_rayleigh_of_bilin
    (quasiSLBilin p Q a b) (quasiSLInner ω a b) (quasiSLRayleighQuotient p Q ω a b)
    (fun u ↦ by rw [quasiSLRayleighQuotient_apply, quasiSLBilin_self, quasiSLInner_self])
    (quasiSLBilin_comm p Q a b) (quasiSLBilin_add_left hab hp hQ)
    (quasiSLBilin_smul_left) (quasiSLBilin_zero_left)
    (quasiSLInner_comm ω a b) (quasiSLInner_add_left hab hω)
    (quasiSLInner_smul_left) (quasiSLInner_zero_left)
    (fun u hu ↦ by rw [quasiSLInner_self]; exact quasiSLDenominator_pos hab hω hω_pos hu) S

private lemma ebExists_ne_zero_of_finrank_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Submodule ℝ E} (hpos : 0 < Module.finrank ℝ S) :
    ∃ u ∈ S, u ≠ 0 := by
  have hbot : S ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  exact (Submodule.ne_bot_iff S).mp hbot

private lemma ebRayleighQuotient_nonneg_of_zero_pot {g ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_pos : ∀ x ∈ Icc a b, 0 < g x)
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    {u : W1p0 volume (intervalDomain a b) 2} (hu : u ≠ 0) :
    0 ≤ quasiSLRayleighQuotient g 0 ω a b u := by
  rw [quasiSLRayleighQuotient_apply]
  refine div_nonneg ?_ (quasiSLDenominator_pos hab hω hω_pos hu).le
  rw [quasiSLNumerator_apply]
  refine setIntegral_nonneg (intervalDomain a b).isOpen.measurableSet fun x hx ↦ ?_
  have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact mul_nonneg (hg_pos (x 0) hxI).le (sq_nonneg _)

private lemma ebIntegral_cos_int_mul_pi {a b : ℝ} (hab : a < b) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in a..b, Real.cos ((m : ℝ) * Real.pi * (t - a) / (b - a)) = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hm_ne : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ ((b - a) / ((m : ℝ) * Real.pi)) *
    Real.sin ((m : ℝ) * Real.pi * (t - a) / (b - a))
  have hF : ∀ t ∈ uIcc a b, HasDerivAt F (Real.cos ((m : ℝ) * Real.pi * (t - a) / (b - a))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * Real.pi * (s - a) / (b - a))
        ((m : ℝ) * Real.pi / (b - a)) t :=
      ((((hasDerivAt_id t).sub_const a).const_mul ((m : ℝ) * Real.pi)).congr_deriv
        (by ring)).div_const (b - a)
    refine (((Real.hasDerivAt_sin _).comp t hlin).const_mul
      ((b - a) / ((m : ℝ) * Real.pi))).congr_deriv ?_
    field_simp [hba, hm_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hFb : F b = 0 := by
    have harg : (m : ℝ) * Real.pi * (b - a) / (b - a) = (m : ℝ) * Real.pi := by field_simp [hba]
    simp [F, harg, Real.sin_int_mul_pi]
  have hFa : F a = 0 := by simp [F]
  rw [hFb, hFa, sub_zero]

private lemma ebIntegral_sin_basis_orth {a b : ℝ} (hab : a < b) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ∫ t in a..b,
      Real.sin ((k₁ : ℝ) * Real.pi * (t - a) / (b - a)) *
        Real.sin ((k₂ : ℝ) * Real.pi * (t - a) / (b - a)) =
      if k₁ = k₂ then (b - a) / 2 else 0 := by
  have heq : (fun t : ℝ ↦
      Real.sin ((k₁ : ℝ) * Real.pi * (t - a) / (b - a)) *
        Real.sin ((k₂ : ℝ) * Real.pi * (t - a) / (b - a))) =
      fun t : ℝ ↦
        (Real.cos ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * Real.pi * (t - a) / (b - a)) -
          Real.cos ((((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * Real.pi * (t - a) / (b - a))) / 2 := by
    ext t
    have hsub := Real.cos_sub ((k₁ : ℝ) * Real.pi * (t - a) / (b - a))
      ((k₂ : ℝ) * Real.pi * (t - a) / (b - a))
    have hadd := Real.cos_add ((k₁ : ℝ) * Real.pi * (t - a) / (b - a))
      ((k₂ : ℝ) * Real.pi * (t - a) / (b - a))
    have harg1 : (k₁ : ℝ) * Real.pi * (t - a) / (b - a) -
        (k₂ : ℝ) * Real.pi * (t - a) / (b - a) =
        (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * Real.pi * (t - a) / (b - a) := by
      push_cast; ring
    have harg2 : (k₁ : ℝ) * Real.pi * (t - a) / (b - a) +
        (k₂ : ℝ) * Real.pi * (t - a) / (b - a) =
        (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * Real.pi * (t - a) / (b - a) := by
      push_cast; ring
    rw [harg1] at hsub; rw [harg2] at hadd
    linarith
  rw [heq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hplus : (k₁ : ℤ) + (k₂ : ℤ) ≠ 0 := by omega
  rw [ebIntegral_cos_int_mul_pi hab hplus, sub_zero]
  by_cases h12 : k₁ = k₂
  · subst h12
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · have hminus : (k₁ : ℤ) - (k₂ : ℤ) ≠ 0 := by omega
    simp only [h12, ↓reduceIte, ebIntegral_cos_int_mul_pi hab hminus, zero_div]

private lemma ebIntervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
        have h : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by ext t; simp
        rw [h]
        exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      calc (∫ t in a..b, f i t + ∑ j ∈ s, f j t)
          = (∫ t in a..b, f i t) + ∫ t in a..b, ∑ j ∈ s, f j t :=
              intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs
        _ = (∫ t in a..b, f i t) + ∑ j ∈ s, ∫ t in a..b, f j t := by
              rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma ebExists_sine_mode {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∃ u : W1p0 volume (intervalDomain a b) 2,
      W1p.value (u : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin ((k : ℝ) * Real.pi * (x 0 - a) / (b - a)) := by
  let g : ℝ → ℝ := fun t ↦ Real.sin ((k : ℝ) * Real.pi * (t - a) / (b - a))
  have hg_cd : ContDiffOn ℝ 1 g (Icc a b) :=
    (Real.contDiff_sin.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const
      (b - a))).contDiffOn
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 0 := by
    have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have harg : (k : ℝ) * Real.pi * (b - a) / (b - a) = ((k : ℤ) : ℝ) * Real.pi := by
      field_simp [hsub]; norm_cast
    simp [g, harg]
  obtain ⟨u, hu_val, _⟩ := exists_w1p0_of_contDiffOn_Icc hab hg_cd hga hgb
  exact ⟨u, hu_val⟩

private lemma ebW1p0_value_sum_ae {a b : ℝ} {n : ℕ} (c : Fin n → ℝ)
    (ψ : Fin n → W1p0 volume (intervalDomain a b) 2) :
    W1p.value ((∑ j : Fin n, c j • ψ j : W1p0 volume (intervalDomain a b) 2) :
        W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ ∑ j : Fin n, c j * W1p.value (ψ j : W1p volume (intervalDomain a b) 2) x := by
  have hsum_val : W1p.value ((∑ j : Fin n, c j • ψ j : W1p0 volume (intervalDomain a b) 2) :
      W1p volume (intervalDomain a b) 2) =
      ∑ j : Fin n, c j • W1p.value (ψ j : W1p volume (intervalDomain a b) 2) := by
    rw [← W1p0.valueL_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, W1p0.valueL_apply]
  rw [hsum_val]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
      rw [Finset.sum_empty]
      exact hx
  | insert j s hj ih =>
      filter_upwards [Lp.coeFn_add
          (c j • W1p.value (ψ j : W1p volume (intervalDomain a b) 2))
          (∑ i ∈ s, c i • W1p.value (ψ i : W1p volume (intervalDomain a b) 2)),
        Lp.coeFn_smul (c j) (W1p.value (ψ j : W1p volume (intervalDomain a b) 2)), ih]
        with x hadd hsmul hrest
      simp only [Finset.sum_insert hj, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        hrest]

private lemma ebLinearIndependent_sineModes {a b : ℝ} (hab : a < b) {n : ℕ}
    {ψ : Fin n → W1p0 volume (intervalDomain a b) 2}
    (hψ_val : ∀ j : Fin n,
      W1p.value (ψ j : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (x 0 - a) / (b - a))) :
    LinearIndependent ℝ ψ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  have hval0 : W1p.value ((∑ j : Fin n, c j • ψ j : W1p0 volume (intervalDomain a b) 2) :
      W1p volume (intervalDomain a b) 2) = 0 := by
    rw [← W1p0.valueL_apply, hc, map_zero]
  have hae_fin : ∀ s : Finset (Fin n),
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ∑ j ∈ s, c j * W1p.value (ψ j : W1p volume (intervalDomain a b) 2) x)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ ∑ j ∈ s, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (x 0 - a) / (b - a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        filter_upwards [hψ_val j, ih] with x h1 h2
        simp only [Finset.sum_insert hj, h1, h2]
  have hae0 : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (x 0 - a) / (b - a)))
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
    filter_upwards [ebW1p0_value_sum_ae c ψ, hae_fin Finset.univ,
      Lp.coeFn_zero ℝ 2
        (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))] with x h1 h2 h3
    rw [← h2, ← h1, hval0, h3]
  have hcont_sum : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (x 0 - a) / (b - a)))
      (intervalDomain a b) :=
    (ebContinuous_finset_sum_fun _ _ fun j _ ↦ by fun_prop).continuousOn
  have heq0 := Measure.eqOn_open_of_ae_eq (μ := volume) hae0 (intervalDomain a b).isOpen
    hcont_sum continuousOn_const
  have hreal_ioo : ∀ t ∈ Ioo a b,
      ∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a)) = 0 := by
    intro t ht
    let xt : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t
    have hxt0 : xt 0 = t := rfl
    have hxt_mem : xt ∈ intervalDomain a b := by rw [mem_intervalDomain, hxt0]; exact ht
    simpa only [hxt0, Pi.zero_apply] using heq0 hxt_mem
  have hreal_icc : ∀ t ∈ Icc a b,
      ∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a)) = 0 := by
    have hcont_r : Continuous fun t : ℝ ↦
        ∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a)) :=
      ebContinuous_finset_sum_fun _ _ fun j _ ↦ by fun_prop
    have hsub : Icc a b ⊆ closure (Ioo a b) := (closure_Ioo hab.ne).superset
    have hcl : ∀ s ∈ closure (Ioo a b),
        (∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (s - a) / (b - a))) ∈
          ({0} : Set ℝ) :=
      (isClosed_singleton.preimage hcont_r).closure_subset_iff.mpr fun s hs ↦ hreal_ioo s hs
    exact fun t ht ↦ hcl t (hsub ht)
  have hint0 : ∫ t in a..b,
      (∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a))) *
        Real.sin (((j₀.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    rw [hreal_icc t ht, zero_mul]
  have heq_fn : (fun t : ℝ ↦
      (∑ j : Fin n, c j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a))) *
        Real.sin (((j₀.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a))) =
      fun t : ℝ ↦ ∑ j ∈ Finset.univ,
        c j * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a)) *
          Real.sin (((j₀.1 + 1 : ℕ) : ℝ) * Real.pi * (t - a) / (b - a))) := by
    ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq_fn, ebIntervalIntegral_finset_sum _ _ a b
    (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) a b)] at hint0
  rw [Finset.sum_eq_single j₀] at hint0
  · rw [intervalIntegral.integral_const_mul,
      ebIntegral_sin_basis_orth hab (by omega) (by omega)] at hint0
    simp only [↓reduceIte] at hint0
    have hba_pos : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
    exact (mul_eq_zero.mp hint0).resolve_right hba_pos.ne'
  · intro j _ hne
    have hj_ne : j.1 + 1 ≠ j₀.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
    rw [intervalIntegral.integral_const_mul,
      ebIntegral_sin_basis_orth hab (by omega) (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

private lemma ebExists_finrank_eq_submodule {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n := by
  choose ψ hψ_val using fun j : Fin n ↦ ebExists_sine_mode hab (j.1 + 1)
  let S := Submodule.span ℝ (Set.range ψ)
  have hS_fin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hli : LinearIndependent ℝ ψ := ebLinearIndependent_sineModes hab hψ_val
  exact ⟨S, hS_fin, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

/-! ### 3. Pointwise Rayleigh Quotient Comparison and Theorems 3.4 & 3.5 -/

private lemma ebIntegrable_zero_pot_num {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (u : W1p0 volume (intervalDomain a b) 2) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        g (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have h0c : ContinuousOn (0 : ℝ → ℝ) (Icc a b) := continuousOn_const
  have h := quasiSLBilin_integrable hab hg h0c u u
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        g (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
          W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 +
        (0 : ℝ → ℝ) (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
          W1p.value (u : W1p volume (intervalDomain a b) 2) x) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        g (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 := by
    ext x; simp only [Pi.zero_apply, zero_mul, add_zero, sq]; ring
  exact heq ▸ h

private lemma ebIntegrable_num {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u : W1p0 volume (intervalDomain a b) 2) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        p (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 +
          Q (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have h := quasiSLBilin_integrable hab hp hQ u u
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
          W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 +
        Q (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
          W1p.value (u : W1p volume (intervalDomain a b) 2) x) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        p (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 +
          Q (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 := by
    ext x; simp only [sq]; ring
  exact heq ▸ h

private lemma ebIntegrable_den {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b)) (u : W1p0 volume (intervalDomain a b) 2) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ω (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have h := quasiSLInner_integrable hab hω u u
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ω (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
          W1p.value (u : W1p volume (intervalDomain a b) 2) x) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        ω (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 := by
    ext x; simp only [sq]; ring
  exact heq ▸ h

private lemma ebNumerator_lower_comparison {p Q ω f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hf : ContinuousOn f (Icc a b)) (hfp : ∀ x ∈ Icc a b, f x ≤ p x)
    (hm_le : ∀ x ∈ Icc a b, m ≤ Q x / ω x) (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLNumerator f 0 a b u + m * quasiSLDenominator ω a b u ≤ quasiSLNumerator p Q a b u := by
  rw [quasiSLNumerator_apply, quasiSLNumerator_apply, quasiSLDenominator_apply]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [← MeasureTheory.integral_const_mul,
    ← integral_add (ebIntegrable_zero_pot_num hab hf u)
      ((ebIntegrable_den hab hω u).const_mul m)]
  refine integral_mono_ae
    ((ebIntegrable_zero_pot_num hab hf u).add ((ebIntegrable_den hab hω u).const_mul m))
    (ebIntegrable_num hab hp hQ u) ?_
  filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
  have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hQm : m * ω (x 0) ≤ Q (x 0) := (le_div_iff₀ (hω_pos (x 0) hxI)).mp (hm_le (x 0) hxI)
  have h1 := mul_le_mul_of_nonneg_right (hfp (x 0) hxI)
    (sq_nonneg (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0))
  have h2 := mul_le_mul_of_nonneg_right hQm
    (sq_nonneg (W1p.value (u : W1p volume (intervalDomain a b) 2) x))
  linarith

private lemma ebDenominator_lower_comparison {ω f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hωf_le : ∀ x ∈ Icc a b, ω x * f x ≤ c)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLDenominator ω a b u ≤ c * quasiSLDenominator (fun x ↦ (f x)⁻¹) a b u := by
  have hinvf : ContinuousOn (fun x ↦ (f x)⁻¹) (Icc a b) := hf.inv₀ fun x hx ↦ (hf_pos x hx).ne'
  rw [quasiSLDenominator_apply, quasiSLDenominator_apply, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae (ebIntegrable_den hab hω u)
    ((ebIntegrable_den hab hinvf u).const_mul c) ?_
  filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
  have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hω_le_c : ω (x 0) ≤ c * (f (x 0))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (hf_pos (x 0) hxI)]
    exact hωf_le (x 0) hxI
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hω_le_c
    (sq_nonneg (W1p.value (u : W1p volume (intervalDomain a b) 2) x))

private lemma ebRayleighQuotient_lower_comparison {p Q ω f : ℝ → ℝ} {a b c m : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hf : ContinuousOn f (Icc a b)) (hf_pos : ∀ x ∈ Icc a b, 0 < f x)
    (hfp : ∀ x ∈ Icc a b, f x ≤ p x)
    (hωf_le : ∀ x ∈ Icc a b, ω x * f x ≤ c)
    (hm_le : ∀ x ∈ Icc a b, m ≤ Q x / ω x)
    {u : W1p0 volume (intervalDomain a b) 2} (hu : u ≠ 0) :
    quasiSLRayleighQuotient f 0 (fun x ↦ (f x)⁻¹) a b u / c + m ≤
      quasiSLRayleighQuotient p Q ω a b u := by
  have hinvf : ContinuousOn (fun x ↦ (f x)⁻¹) (Icc a b) := hf.inv₀ fun x hx ↦ (hf_pos x hx).ne'
  have hinvf_pos : ∀ x ∈ Icc a b, 0 < (f x)⁻¹ := fun x hx ↦ inv_pos.mpr (hf_pos x hx)
  have hden_ω : 0 < quasiSLDenominator ω a b u := quasiSLDenominator_pos hab hω hω_pos hu
  have hden_f : 0 < quasiSLDenominator (fun x ↦ (f x)⁻¹) a b u :=
    quasiSLDenominator_pos hab hinvf hinvf_pos hu
  have hnum_f_nonneg : 0 ≤ quasiSLNumerator f 0 a b u := by
    rw [quasiSLNumerator_apply]
    refine setIntegral_nonneg (intervalDomain a b).isOpen.measurableSet fun x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
    simp only [Pi.zero_apply, zero_mul, add_zero]
    exact mul_nonneg (hf_pos (x 0) hxI).le (sq_nonneg _)
  have hnum_ge := ebNumerator_lower_comparison hab hp hQ hω hω_pos hf hfp hm_le u
  have hden_le := ebDenominator_lower_comparison hab hω hf hf_pos hωf_le u
  have hstep1 : quasiSLNumerator f 0 a b u / quasiSLDenominator ω a b u + m ≤
      quasiSLRayleighQuotient p Q ω a b u := by
    rw [quasiSLRayleighQuotient_apply, le_div_iff₀ hden_ω, add_mul, div_mul_cancel₀ _ hden_ω.ne']
    exact hnum_ge
  have hstep2 : quasiSLNumerator f 0 a b u / (c * quasiSLDenominator (fun x ↦ (f x)⁻¹) a b u) ≤
      quasiSLNumerator f 0 a b u / quasiSLDenominator ω a b u :=
    div_le_div_of_nonneg_left hnum_f_nonneg hden_ω hden_le
  have hstep3 : quasiSLRayleighQuotient f 0 (fun x ↦ (f x)⁻¹) a b u / c =
      quasiSLNumerator f 0 a b u / (c * quasiSLDenominator (fun x ↦ (f x)⁻¹) a b u) := by
    rw [quasiSLRayleighQuotient_apply, div_div, mul_comm _ c]
  linarith

private lemma ebNumerator_upper_comparison {p Q ω h : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hh : ContinuousOn h (Icc a b)) (hph : ∀ x ∈ Icc a b, p x ≤ h x)
    (hM_ge : ∀ x ∈ Icc a b, Q x / ω x ≤ M) (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLNumerator p Q a b u ≤ quasiSLNumerator h 0 a b u + M * quasiSLDenominator ω a b u := by
  rw [quasiSLNumerator_apply, quasiSLNumerator_apply, quasiSLDenominator_apply]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [← MeasureTheory.integral_const_mul,
    ← integral_add (ebIntegrable_zero_pot_num hab hh u)
      ((ebIntegrable_den hab hω u).const_mul M)]
  refine integral_mono_ae (ebIntegrable_num hab hp hQ u)
    ((ebIntegrable_zero_pot_num hab hh u).add ((ebIntegrable_den hab hω u).const_mul M)) ?_
  filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
  have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hQM : Q (x 0) ≤ M * ω (x 0) := (div_le_iff₀ (hω_pos (x 0) hxI)).mp (hM_ge (x 0) hxI)
  have h1 := mul_le_mul_of_nonneg_right (hph (x 0) hxI)
    (sq_nonneg (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0))
  have h2 := mul_le_mul_of_nonneg_right hQM
    (sq_nonneg (W1p.value (u : W1p volume (intervalDomain a b) 2) x))
  linarith

private lemma ebDenominator_upper_comparison {ω h : ℝ → ℝ} {a b D : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hh_pos : ∀ x ∈ Icc a b, 0 < h x) (hD_le : ∀ x ∈ Icc a b, D ≤ ω x * h x)
    (u : W1p0 volume (intervalDomain a b) 2) :
    D * quasiSLDenominator (fun x ↦ (h x)⁻¹) a b u ≤ quasiSLDenominator ω a b u := by
  have hinvh : ContinuousOn (fun x ↦ (h x)⁻¹) (Icc a b) := hh.inv₀ fun x hx ↦ (hh_pos x hx).ne'
  rw [quasiSLDenominator_apply, quasiSLDenominator_apply, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae ((ebIntegrable_den hab hinvh u).const_mul D)
    (ebIntegrable_den hab hω u) ?_
  filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
  have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hD_le_ω : D * (h (x 0))⁻¹ ≤ ω (x 0) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (hh_pos (x 0) hxI)]
    exact hD_le (x 0) hxI
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD_le_ω
    (sq_nonneg (W1p.value (u : W1p volume (intervalDomain a b) 2) x))

private lemma ebRayleighQuotient_upper_comparison {p Q ω h : ℝ → ℝ} {a b D M : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hh : ContinuousOn h (Icc a b)) (hh_pos : ∀ x ∈ Icc a b, 0 < h x)
    (hph : ∀ x ∈ Icc a b, p x ≤ h x)
    (hD_pos : 0 < D) (hD_le : ∀ x ∈ Icc a b, D ≤ ω x * h x)
    (hM_ge : ∀ x ∈ Icc a b, Q x / ω x ≤ M)
    {u : W1p0 volume (intervalDomain a b) 2} (hu : u ≠ 0) :
    quasiSLRayleighQuotient p Q ω a b u ≤
      quasiSLRayleighQuotient h 0 (fun x ↦ (h x)⁻¹) a b u / D + M := by
  have hinvh : ContinuousOn (fun x ↦ (h x)⁻¹) (Icc a b) := hh.inv₀ fun x hx ↦ (hh_pos x hx).ne'
  have hinvh_pos : ∀ x ∈ Icc a b, 0 < (h x)⁻¹ := fun x hx ↦ inv_pos.mpr (hh_pos x hx)
  have hden_ω : 0 < quasiSLDenominator ω a b u := quasiSLDenominator_pos hab hω hω_pos hu
  have hden_h : 0 < quasiSLDenominator (fun x ↦ (h x)⁻¹) a b u :=
    quasiSLDenominator_pos hab hinvh hinvh_pos hu
  have hnum_h_nonneg : 0 ≤ quasiSLNumerator h 0 a b u := by
    rw [quasiSLNumerator_apply]
    refine setIntegral_nonneg (intervalDomain a b).isOpen.measurableSet fun x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
    simp only [Pi.zero_apply, zero_mul, add_zero]
    exact mul_nonneg (hh_pos (x 0) hxI).le (sq_nonneg _)
  have hnum_le := ebNumerator_upper_comparison hab hp hQ hω hω_pos hh hph hM_ge u
  have hden_ge := ebDenominator_upper_comparison hab hω hh hh_pos hD_le u
  have hstep1 : quasiSLRayleighQuotient p Q ω a b u ≤
      quasiSLNumerator h 0 a b u / quasiSLDenominator ω a b u + M := by
    rw [quasiSLRayleighQuotient_apply, div_le_iff₀ hden_ω, add_mul, div_mul_cancel₀ _ hden_ω.ne']
    exact hnum_le
  have hstep2 : quasiSLNumerator h 0 a b u / quasiSLDenominator ω a b u ≤
      quasiSLNumerator h 0 a b u / (D * quasiSLDenominator (fun x ↦ (h x)⁻¹) a b u) :=
    div_le_div_of_nonneg_left hnum_h_nonneg (mul_pos hD_pos hden_h) hden_ge
  have hstep3 : quasiSLRayleighQuotient h 0 (fun x ↦ (h x)⁻¹) a b u / D =
      quasiSLNumerator h 0 a b u / (D * quasiSLDenominator (fun x ↦ (h x)⁻¹) a b u) := by
    rw [quasiSLRayleighQuotient_apply, div_div, mul_comm _ D]
  linarith

private noncomputable def ebSubmoduleRayleighSet (p Q ω : ℝ → ℝ) (a b : ℝ)
    (S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2)) : Set ℝ :=
  {q : ℝ | ∃ u ∈ S, u ≠ 0 ∧ quasiSLRayleighQuotient p Q ω a b u = q}

private noncomputable def ebOuterMinimaxSet (p Q ω : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Set ℝ :=
  {m : ℝ | ∃ S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
    FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n ∧
      sSup (ebSubmoduleRayleighSet p Q ω a b S) = m}

private lemma ebSubmoduleRayleighSet_nonempty {p Q ω : ℝ → ℝ} {a b : ℝ}
    (S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2))
    (hS_pos : 0 < Module.finrank ℝ S) :
    (ebSubmoduleRayleighSet p Q ω a b S).Nonempty := by
  obtain ⟨u, huS, hu_ne⟩ := ebExists_ne_zero_of_finrank_pos hS_pos
  exact ⟨quasiSLRayleighQuotient p Q ω a b u, u, huS, hu_ne, rfl⟩

private lemma ebBddAbove_submoduleRayleighSet {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2)) [FiniteDimensional ℝ S] :
    BddAbove (ebSubmoduleRayleighSet p Q ω a b S) :=
  ebBddAbove_rayleighQuotient_submodule hab hp hQ hω hω_pos S

private lemma ebOuterMinimaxSet_nonempty (p Q ω : ℝ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (ebOuterMinimaxSet p Q ω a b n).Nonempty := by
  obtain ⟨S₀, hS₀_fin, hS₀_dim⟩ := ebExists_finrank_eq_submodule hab n
  exact ⟨_, S₀, hS₀_fin, hS₀_dim, rfl⟩

private lemma ebOuterMinimaxSet_eq_quasiSLMinimaxValue (p Q ω : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    quasiSLMinimaxValue p Q ω a b n = sInf (ebOuterMinimaxSet p Q ω a b n) := by
  rw [quasiSLMinimaxValue_def]; rfl

private lemma ebMinimax_le_sup_of_zero_pot {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf_pos : ∀ x ∈ Icc a b, 0 < f x) {n : ℕ}
    (hn : 1 ≤ n) (S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2)) [FiniteDimensional ℝ S]
    (hS_dim : Module.finrank ℝ S = n) :
    quasiSLMinimaxValue f 0 (fun x ↦ (f x)⁻¹) a b n ≤
      sSup (ebSubmoduleRayleighSet f 0 (fun x ↦ (f x)⁻¹) a b S) := by
  let invf : ℝ → ℝ := fun x ↦ (f x)⁻¹
  have hinvf : ContinuousOn invf (Icc a b) := hf.inv₀ fun x hx ↦ (hf_pos x hx).ne'
  have hinvf_pos : ∀ x ∈ Icc a b, 0 < invf x := fun x hx ↦ inv_pos.mpr (hf_pos x hx)
  rw [ebOuterMinimaxSet_eq_quasiSLMinimaxValue]
  have hbdd : BddBelow (ebOuterMinimaxSet f 0 invf a b n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, hT_fin, hT_dim, rfl⟩
    obtain ⟨u, huT, hu_ne⟩ := ebExists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ T)
    exact (ebRayleighQuotient_nonneg_of_zero_pot hab hf_pos hinvf hinvf_pos hu_ne).trans
      (le_csSup (ebBddAbove_submoduleRayleighSet hab hf continuousOn_const hinvf hinvf_pos T)
        ⟨u, huT, hu_ne, rfl⟩)
  exact csInf_le hbdd ⟨S, ‹FiniteDimensional ℝ S›, hS_dim, rfl⟩

private lemma ebInf_potential_ratio_le_rayleigh {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {u : W1p0 volume (intervalDomain a b) 2} (hu : u ≠ 0) :
    sInf ((fun x ↦ Q x / ω x) '' Icc a b) ≤ quasiSLRayleighQuotient p Q ω a b u := by
  let m := sInf ((fun x ↦ Q x / ω x) '' Icc a b)
  have hm_bdd : BddBelow ((fun x ↦ Q x / ω x) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn
      (hQ.div hω fun x hx ↦ (hω_pos x hx).ne')).bddBelow
  have hm_le : ∀ x ∈ Icc a b, m ≤ Q x / ω x := fun x hx ↦ csInf_le hm_bdd ⟨x, hx, rfl⟩
  have hden_ω : 0 < quasiSLDenominator ω a b u := quasiSLDenominator_pos hab hω hω_pos hu
  rw [quasiSLRayleighQuotient_apply, le_div_iff₀ hden_ω, quasiSLDenominator_apply,
    quasiSLNumerator_apply, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae ((ebIntegrable_den hab hω u).const_mul m)
    (ebIntegrable_num hab hp hQ u) ?_
  filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
  have hxI := Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hQm : m * ω (x 0) ≤ Q (x 0) := (le_div_iff₀ (hω_pos (x 0) hxI)).mp (hm_le (x 0) hxI)
  have hp_term : 0 ≤ p (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 :=
    mul_nonneg (hp_pos (x 0) hxI).le (sq_nonneg _)
  have hQ_term : m * (ω (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2) ≤
      Q (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hQm
      (sq_nonneg (W1p.value (u : W1p volume (intervalDomain a b) 2) x))
    linarith
  linarith

private lemma ebLower_bound_subspace {p Q ω f : ℝ → ℝ} {a b c m μ_n : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hf : ContinuousOn f (Icc a b)) (hf_pos : ∀ x ∈ Icc a b, 0 < f x)
    (hfp : ∀ x ∈ Icc a b, f x ≤ p x) (hc_pos : 0 < c)
    (hωf_lt : ∀ x ∈ Icc a b, ω x * f x < c) (hm_le : ∀ x ∈ Icc a b, m ≤ Q x / ω x)
    {n : ℕ} (hn : 1 ≤ n)
    (hμ_eq : quasiSLMinimaxValue f 0 (fun x ↦ (f x)⁻¹) a b n = μ_n)
    (S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2)) [FiniteDimensional ℝ S]
    (hS_dim : Module.finrank ℝ S = n) :
    μ_n / c + m ≤ sSup (ebSubmoduleRayleighSet p Q ω a b S) := by
  let invf : ℝ → ℝ := fun x ↦ (f x)⁻¹
  have hinvf : ContinuousOn invf (Icc a b) := hf.inv₀ fun x hx ↦ (hf_pos x hx).ne'
  have hinvf_pos : ∀ x ∈ Icc a b, 0 < invf x := fun x hx ↦ inv_pos.mpr (hf_pos x hx)
  have hμ_le_S : μ_n ≤ sSup (ebSubmoduleRayleighSet f 0 invf a b S) :=
    hμ_eq ▸ ebMinimax_le_sup_of_zero_pot hab hf hf_pos hn S hS_dim
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hεc : 0 < ε * c := mul_pos hε hc_pos
  have hlt : μ_n - ε * c < sSup (ebSubmoduleRayleighSet f 0 invf a b S) := by linarith
  have hne := ebSubmoduleRayleighSet_nonempty (p := f) (Q := 0) (ω := invf) S (by omega)
  obtain ⟨r, ⟨u, huS, hu_ne, rfl⟩, hr_lt⟩ := exists_lt_of_lt_csSup hne hlt
  have hcomp := ebRayleighQuotient_lower_comparison hab hp hQ hω hω_pos
    hf hf_pos hfp (fun x hx ↦ (hωf_lt x hx).le) hm_le hu_ne
  have hdiv_ge : (μ_n - ε * c) / c ≤ quasiSLRayleighQuotient f 0 invf a b u / c :=
    div_le_div_of_nonneg_right hr_lt.le hc_pos.le
  have hsup_ge := le_csSup (ebBddAbove_submoduleRayleighSet hab hp hQ hω hω_pos S)
    ⟨u, huS, hu_ne, rfl⟩
  have h1 : (μ_n - ε * c) / c = μ_n / c - ε := by field_simp [hc_pos.ne']
  linarith [hcomp, hdiv_ge, hsup_ge, h1]

private lemma ebLower_bound_minimax {p Q ω f : ℝ → ℝ} {a b c m μ_n : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hf : ContinuousOn f (Icc a b)) (hf_pos : ∀ x ∈ Icc a b, 0 < f x)
    (hfp : ∀ x ∈ Icc a b, f x ≤ p x) (hc_pos : 0 < c)
    (hωf_lt : ∀ x ∈ Icc a b, ω x * f x < c) (hm_le : ∀ x ∈ Icc a b, m ≤ Q x / ω x)
    {n : ℕ} (hn : 1 ≤ n)
    (hμ_eq : quasiSLMinimaxValue f 0 (fun x ↦ (f x)⁻¹) a b n = μ_n) :
    μ_n / c + m ≤ quasiSLMinimaxValue p Q ω a b n := by
  rw [ebOuterMinimaxSet_eq_quasiSLMinimaxValue]
  refine le_csInf (ebOuterMinimaxSet_nonempty p Q ω hab n) ?_
  rintro r ⟨S, hS_fin, hS_dim, rfl⟩
  exact ebLower_bound_subspace hab hp hQ hω hω_pos hf hf_pos hfp hc_pos hωf_lt hm_le hn hμ_eq S
    hS_dim

/-- Variational lower bound on the `n`-th Dirichlet eigenvalue `λ_n` (`n ≥ 1`) of the linear
quasi-derivative Sturm--Liouville problem in terms of a continuous comparison function `0 < f ≤ p̃`
with `ω̃ f < c` on `[a, b]` and `m = inf_{x ∈ [a, b]} q(x) / ω(x)`. -/
theorem nthDirichletEigenvalue_ge_lower_bound {p s q ω f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hf : ContinuousOn f (Icc a b)) (hf_pos : ∀ x ∈ Icc a b, 0 < f x)
    (hfp : ∀ x ∈ Icc a b, f x ≤ tildeCoeff s p a x)
    (hc_pos : 0 < c) (hωf_lt : ∀ x ∈ Icc a b, tildeCoeff s ω a x * f x < c)
    {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * Real.pi) ^ 2 / (c * (∫ x in a..b, (f x)⁻¹) ^ 2) +
        sInf ((fun x ↦ q x / ω x) '' Icc a b) ≤
      nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n := by
  let ptilde := tildeCoeff s p a
  let Q := tildeCoeff s q a
  let ωtilde := tildeCoeff s ω a
  have hptilde : ContinuousOn ptilde (Icc a b) := continuousOn_tildeCoeff hab.le hs hp
  have hQ : ContinuousOn Q (Icc a b) := continuousOn_tildeCoeff hab.le hs hq
  have hωtilde : ContinuousOn ωtilde (Icc a b) := continuousOn_tildeCoeff hab.le hs hω
  have hωtilde_pos : ∀ x ∈ Icc a b, 0 < ωtilde x := fun x hx ↦ tildeCoeff_pos (hω_pos x hx)
  let m := sInf ((fun x ↦ q x / ω x) '' Icc a b)
  have hm_bdd : BddBelow ((fun x ↦ q x / ω x) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hq.div hω fun x hx ↦ (hω_pos x hx).ne')).bddBelow
  have hm_le : ∀ x ∈ Icc a b, m ≤ Q x / ωtilde x := fun x hx ↦ by
    rw [tildeCoeff_div_eq]
    exact csInf_le hm_bdd ⟨x, hx, rfl⟩
  let invf : ℝ → ℝ := fun x ↦ (f x)⁻¹
  have hinvf : ContinuousOn invf (Icc a b) := hf.inv₀ fun x hx ↦ (hf_pos x hx).ne'
  have hinvf_pos : ∀ x ∈ Icc a b, 0 < invf x := fun x hx ↦ inv_pos.mpr (hf_pos x hx)
  let μ_n := ((n : ℝ) * Real.pi / ∫ x in a..b, invf x) ^ 2
  have hμ_eq : quasiSLMinimaxValue f 0 invf a b n = μ_n :=
    (nthDirichletEigenvalue_zero_s_eq_minimax hab hf hf_pos continuousOn_const
      hinvf hinvf_pos hn).symm.trans
      (nthDirichletEigenvalue_inv_weight_eq hab hf hf_pos hn)
  have hμ_div : μ_n / c + m =
      ((n : ℝ) * Real.pi) ^ 2 / (c * (∫ x in a..b, (f x)⁻¹) ^ 2) + m := by
    dsimp only [μ_n, invf]; rw [div_pow, div_div, mul_comm _ c]
  have hbound := ebLower_bound_minimax hab hptilde hQ hωtilde hωtilde_pos hf hf_pos hfp hc_pos
    hωf_lt hm_le hn hμ_eq
  rw [nthDirichletEigenvalue_eq_minimax hab hp hp_pos hs hq hω hω_pos hn, ← hμ_div]
  exact hbound

private lemma ebExists_submodule_sup_lt_zero_pot {h : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    {n : ℕ} (hlt : quasiSLMinimaxValue h 0 (fun x ↦ (h x)⁻¹) a b n < t) :
    ∃ V : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
        sSup (ebSubmoduleRayleighSet h 0 (fun x ↦ (h x)⁻¹) a b V) < t := by
  rw [ebOuterMinimaxSet_eq_quasiSLMinimaxValue] at hlt
  by_contra hno; push Not at hno
  exact hlt.not_ge (le_csInf (ebOuterMinimaxSet_nonempty h 0 (fun x ↦ (h x)⁻¹) hab n)
    (by rintro _ ⟨V, hV_fin, hV_dim, rfl⟩; exact hno V hV_fin hV_dim))

private lemma ebUpper_bound_subspace_sup {p Q ω h : ℝ → ℝ} {a b D M : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hh : ContinuousOn h (Icc a b)) (hh_pos : ∀ x ∈ Icc a b, 0 < h x)
    (hph : ∀ x ∈ Icc a b, p x ≤ h x) (hD_pos : 0 < D)
    (hD_le : ∀ x ∈ Icc a b, D ≤ ω x * h x) (hM_ge : ∀ x ∈ Icc a b, Q x / ω x ≤ M)
    (V : Submodule ℝ (W1p0 volume (intervalDomain a b) 2)) [FiniteDimensional ℝ V]
    (hV_pos : 0 < Module.finrank ℝ V) {t : ℝ}
    (ht : sSup (ebSubmoduleRayleighSet h 0 (fun x ↦ (h x)⁻¹) a b V) < t) :
    sSup (ebSubmoduleRayleighSet p Q ω a b V) ≤ t / D + M := by
  let invh : ℝ → ℝ := fun x ↦ (h x)⁻¹
  have hinvh : ContinuousOn invh (Icc a b) := hh.inv₀ fun x hx ↦ (hh_pos x hx).ne'
  have hinvh_pos : ∀ x ∈ Icc a b, 0 < invh x := fun x hx ↦ inv_pos.mpr (hh_pos x hx)
  refine csSup_le (ebSubmoduleRayleighSet_nonempty V hV_pos) ?_
  rintro q ⟨u, huV, hu_ne, rfl⟩
  have hcomp := ebRayleighQuotient_upper_comparison hab hp hQ hω hω_pos
    hh hh_pos hph hD_pos hD_le hM_ge hu_ne
  have hRu_le : quasiSLRayleighQuotient h 0 invh a b u ≤ t :=
    (le_csSup (ebBddAbove_submoduleRayleighSet hab hh continuousOn_const hinvh hinvh_pos V)
      ⟨u, huV, hu_ne, rfl⟩).trans ht.le
  have hdiv_le : quasiSLRayleighQuotient h 0 invh a b u / D ≤ t / D :=
    div_le_div_of_nonneg_right hRu_le hD_pos.le
  linarith

private lemma ebUpper_bound_eps {p Q ω h : ℝ → ℝ} {a b D M μ_n : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) (hh : ContinuousOn h (Icc a b))
    (hh_pos : ∀ x ∈ Icc a b, 0 < h x) (hph : ∀ x ∈ Icc a b, p x ≤ h x)
    (hD_pos : 0 < D) (hD_le : ∀ x ∈ Icc a b, D ≤ ω x * h x)
    (hM_ge : ∀ x ∈ Icc a b, Q x / ω x ≤ M) {n : ℕ} (hn : 1 ≤ n)
    (hμ_eq : quasiSLMinimaxValue h 0 (fun x ↦ (h x)⁻¹) a b n = μ_n)
    {ε : ℝ} (hε : 0 < ε) :
    quasiSLMinimaxValue p Q ω a b n ≤ μ_n / D + M + ε := by
  have hεD : 0 < ε * D := mul_pos hε hD_pos
  obtain ⟨V, hV_fin, hV_dim, hr_lt⟩ :=
    ebExists_submodule_sup_lt_zero_pot hab (by linarith :
      quasiSLMinimaxValue h 0 (fun x ↦ (h x)⁻¹) a b n < μ_n + ε * D)
  have hV_sup_le := ebUpper_bound_subspace_sup hab hp hQ hω hω_pos hh hh_pos hph hD_pos hD_le
    hM_ge V (by omega) hr_lt
  let m := sInf ((fun x ↦ Q x / ω x) '' Icc a b)
  rw [ebOuterMinimaxSet_eq_quasiSLMinimaxValue]
  have hbdd : BddBelow (ebOuterMinimaxSet p Q ω a b n) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨S, hS_fin, hS_dim, rfl⟩
    obtain ⟨u, huS, hu_ne⟩ := ebExists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ S)
    exact (ebInf_potential_ratio_le_rayleigh hab hp hp_pos hQ hω hω_pos hu_ne).trans
      (le_csSup (ebBddAbove_submoduleRayleighSet hab hp hQ hω hω_pos S)
        ⟨u, huS, hu_ne, rfl⟩)
  have houter_le : sInf (ebOuterMinimaxSet p Q ω a b n) ≤ (μ_n + ε * D) / D + M :=
    (csInf_le hbdd ⟨V, hV_fin, hV_dim, rfl⟩).trans hV_sup_le
  have h1 : (μ_n + ε * D) / D + M = μ_n / D + M + ε := by field_simp [hD_pos.ne']; ring
  linarith [houter_le, h1]

/-- Variational upper bound on the `n`-th Dirichlet eigenvalue `λ_n` (`n ≥ 1`) of the linear
quasi-derivative Sturm--Liouville problem in terms of a continuous comparison function `h ≥ p̃` on
`[a, b]` with `D = inf_{x ∈ [a, b]} ω̃(x) h(x) > 0` and `M = sup_{x ∈ [a, b]} q(x) / ω(x)`. -/
theorem nthDirichletEigenvalue_le_upper_bound {p s q ω h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hh : ContinuousOn h (Icc a b)) (hph : ∀ x ∈ Icc a b, tildeCoeff s p a x ≤ h x)
    {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n ≤
      ((n : ℝ) * Real.pi) ^ 2 /
        (sInf ((fun x ↦ tildeCoeff s ω a x * h x) '' Icc a b) * (∫ x in a..b, (h x)⁻¹) ^ 2) +
      sSup ((fun x ↦ q x / ω x) '' Icc a b) := by
  let ptilde := tildeCoeff s p a
  let Q := tildeCoeff s q a
  let ωtilde := tildeCoeff s ω a
  have hptilde : ContinuousOn ptilde (Icc a b) := continuousOn_tildeCoeff hab.le hs hp
  have hptilde_pos : ∀ x ∈ Icc a b, 0 < ptilde x := fun x hx ↦ tildeCoeff_pos (hp_pos x hx)
  have hQ : ContinuousOn Q (Icc a b) := continuousOn_tildeCoeff hab.le hs hq
  have hωtilde : ContinuousOn ωtilde (Icc a b) := continuousOn_tildeCoeff hab.le hs hω
  have hωtilde_pos : ∀ x ∈ Icc a b, 0 < ωtilde x := fun x hx ↦ tildeCoeff_pos (hω_pos x hx)
  have hh_pos : ∀ x ∈ Icc a b, 0 < h x := fun x hx ↦ lt_of_lt_of_le (hptilde_pos x hx) (hph x hx)
  let D := sInf ((fun x ↦ ωtilde x * h x) '' Icc a b)
  have hD_pos : 0 < D := by
    have hωtilde_h : ContinuousOn (fun x ↦ ωtilde x * h x) (Icc a b) := hωtilde.mul hh
    obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hωtilde_h
    have hle : ωtilde x * h x ≤ D := le_csInf ⟨ωtilde a * h a, a, left_mem_Icc.mpr hab.le, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hxmin ht)
    exact lt_of_lt_of_le (mul_pos (hωtilde_pos x hx) (hh_pos x hx)) hle
  have hD_bdd : BddBelow ((fun x ↦ ωtilde x * h x) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hωtilde.mul hh)).bddBelow
  have hD_le : ∀ x ∈ Icc a b, D ≤ ωtilde x * h x := fun x hx ↦ csInf_le hD_bdd ⟨x, hx, rfl⟩
  let M := sSup ((fun x ↦ q x / ω x) '' Icc a b)
  have hM_bdd : BddAbove ((fun x ↦ q x / ω x) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hq.div hω fun x hx ↦ (hω_pos x hx).ne')).bddAbove
  have hM_ge : ∀ x ∈ Icc a b, Q x / ωtilde x ≤ M := fun x hx ↦ by
    rw [tildeCoeff_div_eq]
    exact le_csSup hM_bdd ⟨x, hx, rfl⟩
  let invh : ℝ → ℝ := fun x ↦ (h x)⁻¹
  have hinvh : ContinuousOn invh (Icc a b) := hh.inv₀ fun x hx ↦ (hh_pos x hx).ne'
  have hinvh_pos : ∀ x ∈ Icc a b, 0 < invh x := fun x hx ↦ inv_pos.mpr (hh_pos x hx)
  let μ_n := ((n : ℝ) * Real.pi / ∫ x in a..b, invh x) ^ 2
  have hμ_eq : quasiSLMinimaxValue h 0 invh a b n = μ_n :=
    (nthDirichletEigenvalue_zero_s_eq_minimax hab hh hh_pos continuousOn_const
      hinvh hinvh_pos hn).symm.trans
      (nthDirichletEigenvalue_inv_weight_eq hab hh hh_pos hn)
  have hμ_div : μ_n / D + M =
      ((n : ℝ) * Real.pi) ^ 2 / (D * (∫ x in a..b, (h x)⁻¹) ^ 2) + M := by
    dsimp only [μ_n, invh]; rw [div_pow, div_div, mul_comm _ D]
  rw [nthDirichletEigenvalue_eq_minimax hab hp hp_pos hs hq hω hω_pos hn, ← hμ_div]
  exact le_of_forall_pos_le_add fun ε hε ↦
    ebUpper_bound_eps hab hptilde hptilde_pos hQ hωtilde hωtilde_pos hh hh_pos hph hD_pos
      hD_le hM_ge hn hμ_eq hε

/-! ### 4. Non-Self-Adjoint Eigenvalue Bounds Benchmark -/

/-- Joint non-vacuity benchmark for the lower and upper eigenvalue bounds on the non-self-adjoint
Dirichlet problem `-(y' + y)' + (y' + y) = λ y` (`p = 1`, `s = 1`, `q = 0`, `ω = 1`) on `[0, 1]`,
proving `π ^ 2 / exp 4 ≤ λ_1 ≤ exp 2 * π ^ 2`. -/
theorem nonSelfAdjoint_eigenvalue_bounds_benchmark :
    Real.pi ^ 2 / Real.exp 4 ≤
      nthDirichletEigenvalue (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
        0 1 zero_lt_one continuousOn_const (fun _ _ ↦ zero_lt_one)
        continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ zero_lt_one) 1 ∧
    nthDirichletEigenvalue (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      0 1 zero_lt_one continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ zero_lt_one) 1 ≤
      Real.exp 2 * Real.pi ^ 2 := by
  have htilde_one : ∀ x : ℝ, tildeCoeff (fun _ ↦ 1) (fun _ ↦ 1) 0 x = Real.exp (-2 * x) :=
    fun x ↦ by simp [tildeCoeff_apply]
  have hfp : ∀ x ∈ Icc (0 : ℝ) 1,
      Real.exp (-2) ≤ tildeCoeff (fun _ ↦ 1) (fun _ ↦ 1) 0 x := fun x hx ↦ by
    rw [htilde_one]
    exact Real.exp_le_exp.mpr (by linarith [hx.2])
  have hωf_lt : ∀ x ∈ Icc (0 : ℝ) 1,
      tildeCoeff (fun _ ↦ 1) (fun _ ↦ 1) 0 x * Real.exp (-2) < 1 := fun x hx ↦ by
    rw [htilde_one, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith [hx.1])
  have hph : ∀ x ∈ Icc (0 : ℝ) 1,
      tildeCoeff (fun _ ↦ 1) (fun _ ↦ 1) 0 x ≤ (1 : ℝ) := fun x hx ↦ by
    rw [htilde_one]
    exact Real.exp_le_one_iff.mpr (by linarith [hx.1])
  have hqω_img : ((fun x : ℝ ↦ (0 : ℝ) / 1) '' Icc 0 1) = {0} := by
    ext r; simp only [mem_image, mem_singleton_iff, zero_div]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, left_mem_Icc.mpr zero_le_one, h.symm⟩⟩
  have hD_eq : sInf ((fun x ↦ tildeCoeff (fun _ ↦ 1) (fun _ ↦ 1) 0 x * 1) '' Icc 0 1) =
      Real.exp (-2) := by
    refine IsLeast.csInf_eq ⟨⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    simpa only [mul_one] using hfp x hx
  have hlow := nthDirichletEigenvalue_ge_lower_bound (p := fun _ ↦ 1) (s := fun _ ↦ 1)
    (q := fun _ ↦ 0) (ω := fun _ ↦ 1) (f := fun _ ↦ Real.exp (-2)) (a := 0) (b := 1) (c := 1)
    zero_lt_one continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const (fun _ _ ↦ Real.exp_pos _)
    hfp zero_lt_one hωf_lt (le_rfl : 1 ≤ 1)
  have hupp := nthDirichletEigenvalue_le_upper_bound (p := fun _ ↦ 1) (s := fun _ ↦ 1)
    (q := fun _ ↦ 0) (ω := fun _ ↦ 1) (h := fun _ ↦ 1) (a := 0) (b := 1)
    zero_lt_one continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const hph (le_rfl : 1 ≤ 1)
  have hint_f : (∫ x in (0 : ℝ)..1, (Real.exp (-2))⁻¹) ^ 2 = Real.exp 4 := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul, Real.exp_neg, inv_inv,
      ← Real.exp_nat_mul]
    norm_num
  have hint_h : ∫ x in (0 : ℝ)..1, ((1 : ℝ)⁻¹ : ℝ) = 1 := by simp
  have hconst : ((1 : ℕ) : ℝ) * Real.pi = Real.pi := by norm_num
  rw [hqω_img, csInf_singleton, hint_f, hconst, one_mul, add_zero] at hlow
  have hmul : Real.pi ^ 2 / (Real.exp (-2) * 1 ^ 2) + 0 = Real.exp 2 * Real.pi ^ 2 := by
    rw [one_pow, mul_one, add_zero, Real.exp_neg, div_inv_eq_mul, mul_comm]
  rw [hqω_img, csSup_singleton, hD_eq, hint_h, hconst, hmul] at hupp
  exact ⟨hlow, hupp⟩

end Papers.arxiv_2508_12369
