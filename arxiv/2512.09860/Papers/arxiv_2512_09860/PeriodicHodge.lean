module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Welters, "Effective Operators in the
   Theory of Composites: Hilbert Space Framework", arXiv:2512.09860 (v1),
   https://arxiv.org/abs/2512.09860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09860.VariationalPrinciples
public import PaperLib.Analysis.Fourier.TorusMultiplier
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic

import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Periodic Hodge Decomposition

Formalizes Section 3 (`L622–643`, `L668–671`) of Aaron Welters, *Effective Operators in the Theory
of Composites: Hilbert Space Framework* (`arXiv:2512.09860v1`): `[L^2_#(Ω)]^d`, its Hodge
decomposition `H = U ⊕⊥ E ⊕⊥ J`, weak potential characterization `E = ∇u`, and the spatial
averaging orthogonal projection `Γ₀`.

## Source correspondence

Cites `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex`
(`arXiv:2512.09860v1`):
* `L624–643`: `PeriodicVecL2`, `vecAvg`, `integral_periodicBoxMeasure_avg`, `uniformSubspace`,
  `curlFreeSubspace`, `divFreeSubspace`, `mem_curlFreeSubspace_iff_hasWeakPeriodicPotential`,
  `periodicHodgeTriple`, `mem_uniform_sup_curlFree_iff`, `mem_uniform_sup_divFree_iff`.
* `L668–671`: `projU_eq_const_vecAvg`, `projU_idem`, `projU_isSelfAdjoint`.

## Formalization notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_09860

open MeasureTheory ContinuousLinearMap Submodule UnitAddTorus
open scoped ComplexOrder InnerProductSpace ComplexConjugate ENNReal ContDiff

/-! ### 1. Periodic Vector `L²` Space and Basis-Free Parseval over `RCLike 𝕜` -/

section PeriodicVecL2Section

/-- Hilbert space `[L^2_#(Ω)]^d` of `Ω`-periodic square-integrable vector fields over `𝕜`. -/
abbrev PeriodicVecL2 (𝕜 : Type*) (d : ℕ) [RCLike 𝕜] :=
  Lp (EuclideanSpace 𝕜 (Fin d)) 2 (volume : Measure (UnitAddTorus (Fin d)))

variable {𝕜 : Type*} {d : ℕ} [RCLike 𝕜]

private def smulℝCLM (c : 𝕜) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] : E →L[ℝ] E :=
  ⟨⟨⟨(c • ·), smul_add c⟩, fun r v ↦ by simp [smul_comm c r v]⟩, continuous_const_smul c⟩

private theorem torusCosCoeff_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (u : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusCosCoeff (T.compLpL 2 volume u) k = T (torusCosCoeff u k) :=
  (torusCosCoeff_congr_ae (T.coeFn_compLpL u) k).trans
    (torusCosCoeff_comp_clm T ((Lp.memLp u).integrable one_le_two) k)

private theorem torusSinCoeff_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (u : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusSinCoeff (T.compLpL 2 volume u) k = T (torusSinCoeff u k) :=
  (torusSinCoeff_congr_ae (T.coeFn_compLpL u) k).trans
    (torusSinCoeff_comp_clm T ((Lp.memLp u).integrable one_le_two) k)

private theorem torusCosCoeff_add_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusCosCoeff (F + G) k = torusCosCoeff F k + torusCosCoeff G k :=
  (torusCosCoeff_congr_ae (Lp.coeFn_add F G) k).trans (torusCosCoeff_add
    ((Lp.memLp F).integrable one_le_two) ((Lp.memLp G).integrable one_le_two) k)

private theorem torusSinCoeff_add_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusSinCoeff (F + G) k = torusSinCoeff F k + torusSinCoeff G k :=
  (torusSinCoeff_congr_ae (Lp.coeFn_add F G) k).trans (torusSinCoeff_add
    ((Lp.memLp F).integrable one_le_two) ((Lp.memLp G).integrable one_le_two) k)

private theorem torusCosCoeff_smul_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] (c : 𝕜)
    (F : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusCosCoeff (c • F) k = c • torusCosCoeff F k :=
  (torusCosCoeff_congr_ae (Lp.coeFn_smul c F) k).trans
    (torusCosCoeff_comp_clm (smulℝCLM c E) ((Lp.memLp F).integrable one_le_two) k)

private theorem torusSinCoeff_smul_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] (c : 𝕜)
    (F : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusSinCoeff (c • F) k = c • torusSinCoeff F k :=
  (torusSinCoeff_congr_ae (Lp.coeFn_smul c F) k).trans
    (torusSinCoeff_comp_clm (smulℝCLM c E) ((Lp.memLp F).integrable one_le_two) k)

/-- Additivity of cosine Fourier coefficients on `PeriodicVecL2 𝕜 d`. -/
theorem torusCosCoeff_add_vec (F G : PeriodicVecL2 𝕜 d) (k : Fin d → ℤ) :
    torusCosCoeff (F + G) k = torusCosCoeff F k + torusCosCoeff G k := torusCosCoeff_add_lp F G k

/-- Additivity of sine Fourier coefficients on `PeriodicVecL2 𝕜 d`. -/
theorem torusSinCoeff_add_vec (F G : PeriodicVecL2 𝕜 d) (k : Fin d → ℤ) :
    torusSinCoeff (F + G) k = torusSinCoeff F k + torusSinCoeff G k := torusSinCoeff_add_lp F G k

/-- `𝕜`-homogeneity of cosine Fourier coefficients on `PeriodicVecL2 𝕜 d`. -/
theorem torusCosCoeff_smul_vec (c : 𝕜) (F : PeriodicVecL2 𝕜 d) (k : Fin d → ℤ) :
    torusCosCoeff (c • F) k = c • torusCosCoeff F k := torusCosCoeff_smul_lp c F k

/-- `𝕜`-homogeneity of sine Fourier coefficients on `PeriodicVecL2 𝕜 d`. -/
theorem torusSinCoeff_smul_vec (c : 𝕜) (F : PeriodicVecL2 𝕜 d) (k : Fin d → ℤ) :
    torusSinCoeff (c • F) k = c • torusSinCoeff F k := torusSinCoeff_smul_lp c F k

private def coordCLM (c : 𝕜 →L[ℝ] ℝ) (j : Fin d) : EuclideanSpace 𝕜 (Fin d) →L[ℝ] ℝ :=
  c.comp ((EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).restrictScalars ℝ)

private def coordLp (c : 𝕜 →L[ℝ] ℝ) (j : Fin d) :
    PeriodicVecL2 𝕜 d →L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (coordCLM c j).compLpL 2 volume

/-- Fourier uniqueness on `PeriodicVecL2 𝕜 d` over any `[RCLike 𝕜]`. -/
theorem eq_of_periodicVecCoeff_eq {F G : PeriodicVecL2 𝕜 d}
    (hcos : ∀ k : Fin d → ℤ, torusCosCoeff F k = torusCosCoeff G k)
    (hsin : ∀ k : Fin d → ℤ, torusSinCoeff F k = torusSinCoeff G k) : F = G := by
  have hc (c : 𝕜 →L[ℝ] ℝ) (j : Fin d) : ∀ᵐ x : UnitAddTorus (Fin d), c (F x j) = c (G x j) := by
    have hcl : coordLp c j F = coordLp c j G := UnitAddTorus.eq_of_torusCoeff_eq
      (fun k ↦ by simp [coordLp, torusCosCoeff_compLpL, hcos k])
      (fun k ↦ by simp [coordLp, torusSinCoeff_compLpL, hsin k])
    filter_upwards [(coordCLM c j).coeFn_compLpL F, (coordCLM c j).coeFn_compLpL G,
      (by rw [hcl] : (coordLp c j F : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] coordLp c j G)]
      with x h1 h2 h3
    simp only [coordCLM, comp_apply, coe_restrictScalars', EuclideanSpace.coe_proj] at h1 h2
    exact h1.symm.trans (h3.trans h2)
  exact Lp.ext ((ae_all_iff.mpr fun j ↦ (hc RCLike.reCLM j).mp
    ((hc RCLike.imCLM j).mono fun _ him hre ↦ RCLike.ext hre him)).mono fun _ hx ↦ PiLp.ext hx)

private theorem hasSum_of_re_im {ι : Type*} {f : ι → 𝕜} {s : 𝕜}
    (hre : HasSum (fun k ↦ RCLike.re (f k)) (RCLike.re s))
    (him : HasSum (fun k ↦ RCLike.im (f k)) (RCLike.im s)) : HasSum f s := by
  have hfn (z : 𝕜) : toSpanSingleton ℝ (1 : 𝕜) (RCLike.re z) +
      toSpanSingleton ℝ (RCLike.I : 𝕜) (RCLike.im z) = z := by
    apply RCLike.ext <;> simp [RCLike.real_smul_eq_coe_mul]
  simpa only [funext fun k ↦ hfn (f k), hfn s] using
    ((toSpanSingleton ℝ (1 : 𝕜)).hasSum hre).add ((toSpanSingleton ℝ (RCLike.I : 𝕜)).hasSum him)

private theorem ae_coord_mul_eq (F G : PeriodicVecL2 𝕜 d) (a b : 𝕜 →L[ℝ] ℝ) (j : Fin d) :
    (fun x : UnitAddTorus (Fin d) ↦ ⟪coordLp a j F x, coordLp b j G x⟫_ℝ) =ᵐ[volume]
      fun x ↦ a (F x j) * b (G x j) := by
  filter_upwards [(coordCLM a j).coeFn_compLpL F, (coordCLM b j).coeFn_compLpL G] with x h1 h2
  simp only [coordLp, coordCLM, comp_apply, coe_restrictScalars', EuclideanSpace.coe_proj,
    RCLike.inner_apply, conj_trivial] at h1 h2 ⊢; rw [h1, h2, mul_comm]

private theorem hasSum_coord_part (F G : PeriodicVecL2 𝕜 d) (cF cG : 𝕜 →L[ℝ] ℝ) (j : Fin d) :
    HasSum (fun k : Fin d → ℤ ↦ cF (torusCosCoeff F k j) * cG (torusCosCoeff G k j) +
        cF (torusSinCoeff F k j) * cG (torusSinCoeff G k j))
      (∫ x : UnitAddTorus (Fin d), cF (F x j) * cG (G x j)) := by
  have hint : ⟪coordLp cF j F, coordLp cG j G⟫_ℝ =
      ∫ x : UnitAddTorus (Fin d), cF (F x j) * cG (G x j) := by
    rw [L2.inner_def]; exact integral_congr_ae (ae_coord_mul_eq F G cF cG j)
  rw [← hint]
  exact (UnitAddTorus.hasSum_inner_torusCoeff (coordLp cF j F) (coordLp cG j G)).congr_fun
    fun k ↦ by simp [coordLp, coordCLM, torusCosCoeff_compLpL, torusSinCoeff_compLpL, mul_comm]

private theorem hasSum_re_im_part (F G : PeriodicVecL2 𝕜 d) (T c₁ c₂ c₃ c₄ : 𝕜 →L[ℝ] ℝ)
    (sgn : ℝ) (hpt : ∀ x : UnitAddTorus (Fin d), T ⟪F x, G x⟫_𝕜 =
      ∑ j : Fin d, (c₁ (F x j) * c₂ (G x j) + sgn * (c₃ (F x j) * c₄ (G x j))))
    (hk : ∀ k : Fin d → ℤ, T (⟪torusCosCoeff F k, torusCosCoeff G k⟫_𝕜 +
        ⟪torusSinCoeff F k, torusSinCoeff G k⟫_𝕜) =
      ∑ j : Fin d, ((c₁ (torusCosCoeff F k j) * c₂ (torusCosCoeff G k j) +
          c₁ (torusSinCoeff F k j) * c₂ (torusSinCoeff G k j)) +
        sgn * (c₃ (torusCosCoeff F k j) * c₄ (torusCosCoeff G k j) +
          c₃ (torusSinCoeff F k j) * c₄ (torusSinCoeff G k j)))) :
    HasSum (fun k ↦ T (⟪torusCosCoeff F k, torusCosCoeff G k⟫_𝕜 +
        ⟪torusSinCoeff F k, torusSinCoeff G k⟫_𝕜)) (T ⟪F, G⟫_𝕜) := by
  have hpart (a b : 𝕜 →L[ℝ] ℝ) (j : Fin d) :
      Integrable (fun x : UnitAddTorus (Fin d) ↦ a (F x j) * b (G x j)) :=
    (L2.integrable_inner (𝕜 := ℝ) (coordLp a j F) (coordLp b j G)).congr
      (ae_coord_mul_eq F G a b j)
  have hfi (j : Fin d) : Integrable (fun x : UnitAddTorus (Fin d) ↦
      c₁ (F x j) * c₂ (G x j) + sgn * (c₃ (F x j) * c₄ (G x j))) :=
    (hpart c₁ c₂ j).add ((hpart c₃ c₄ j).const_mul sgn)
  have hR : ∑ j : Fin d, ((∫ x : UnitAddTorus (Fin d), c₁ (F x j) * c₂ (G x j)) +
      sgn * ∫ x : UnitAddTorus (Fin d), c₃ (F x j) * c₄ (G x j)) = T ⟪F, G⟫_𝕜 := by
    symm; rw [L2.inner_def, ← T.integral_comp_comm (L2.integrable_inner (𝕜 := 𝕜) F G),
      integral_congr_ae (.of_forall hpt), integral_finsetSum Finset.univ fun j _ ↦ hfi j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_add (hpart c₁ c₂ j) ((hpart c₃ c₄ j).const_mul sgn), integral_const_mul]
  rw [← hR]
  exact (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasSum_coord_part F G c₁ c₂ j).add ((hasSum_coord_part F G c₃ c₄ j).mul_left sgn)).congr_fun hk

/-- **Basis-free Parseval identity** on `PeriodicVecL2 𝕜 d` over any `[RCLike 𝕜]`. -/
theorem hasSum_inner_periodicVecL2 (F G : PeriodicVecL2 𝕜 d) :
    HasSum (fun k : Fin d → ℤ ↦
      ⟪torusCosCoeff F k, torusCosCoeff G k⟫_𝕜 + ⟪torusSinCoeff F k, torusSinCoeff G k⟫_𝕜)
      ⟪F, G⟫_𝕜 :=
  hasSum_of_re_im
    (hasSum_re_im_part F G RCLike.reCLM RCLike.reCLM RCLike.reCLM RCLike.imCLM RCLike.imCLM 1
      (fun _ ↦ by simp only [RCLike.reCLM_apply, PiLp.inner_apply, map_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by
                    simp [RCLike.inner_apply, RCLike.mul_re]; ring)
      (fun _ ↦ by simp only [RCLike.reCLM_apply, map_add, PiLp.inner_apply, map_sum,
                    ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun _ _ ↦ by
                    simp [RCLike.inner_apply, RCLike.mul_re]; ring))
    (hasSum_re_im_part F G RCLike.imCLM RCLike.reCLM RCLike.imCLM RCLike.imCLM RCLike.reCLM (-1)
      (fun _ ↦ by simp only [RCLike.imCLM_apply, PiLp.inner_apply, map_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by
                    simp [RCLike.inner_apply, RCLike.mul_im]; ring)
      (fun _ ↦ by simp only [RCLike.imCLM_apply, map_add, PiLp.inner_apply, map_sum,
                    ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun _ _ ↦ by
                    simp [RCLike.inner_apply, RCLike.mul_im]; ring))

/-- **Plancherel identity** on `PeriodicVecL2 𝕜 d` over any `[RCLike 𝕜]`. -/
theorem hasSum_norm_sq_periodicVecL2 (F : PeriodicVecL2 𝕜 d) :
    HasSum (fun k : Fin d → ℤ ↦ ‖torusCosCoeff F k‖ ^ 2 + ‖torusSinCoeff F k‖ ^ 2)
      (‖F‖ ^ 2) := by
  simpa only [RCLike.reCLM_apply, map_add, inner_self_eq_norm_sq] using
    RCLike.reCLM.hasSum (hasSum_inner_periodicVecL2 F F)

private theorem hasSum_T_integral_ofReal_mul_lp (T : 𝕜 →L[ℝ] ℝ)
    (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun k : Fin d → ℤ ↦ torusCosCoeff (E := ℝ) φ k * T (torusCosCoeff u k) +
        torusSinCoeff (E := ℝ) φ k * T (torusSinCoeff u k))
      (T (∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * u x)) := by
  set φLp := ContinuousMap.toLp 2 volume ℝ ⟨φ, hφ⟩; set uT := T.compLpL 2 volume u
  have hφ_ae : (φLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] φ :=
    ContinuousMap.coeFn_toLp volume ⟨φ, hφ⟩
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hφ.continuousOn
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ ((φ x : ℝ) : 𝕜) * u x) :=
    ((Lp.memLp u).integrable one_le_two).bdd_mul
      (RCLike.continuous_ofReal.comp hφ).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [RCLike.norm_ofReal] using hC x (Set.mem_univ x))
  have hR : ⟪φLp, uT⟫_ℝ = T (∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * u x) := by
    rw [L2.inner_def, ← T.integral_comp_comm hint]; refine integral_congr_ae ?_
    filter_upwards [hφ_ae, T.coeFn_compLpL u] with x h1 h2
    have hsm : T (((φ x : ℝ) : 𝕜) * u x) = φ x * T (u x) := by
      rw [← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul]
    simp only [uT, RCLike.inner_apply, conj_trivial, h1, h2, hsm, mul_comm]
  rw [← hR]; refine (UnitAddTorus.hasSum_inner_torusCoeff φLp uT).congr_fun fun k ↦ ?_
  rw [torusCosCoeff_congr_ae hφ_ae, torusSinCoeff_congr_ae hφ_ae,
    torusCosCoeff_compLpL, torusSinCoeff_compLpL]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private theorem hasSum_integral_ofReal_mul_lp (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun k : Fin d → ℤ ↦ (torusCosCoeff (E := ℝ) φ k : 𝕜) * torusCosCoeff u k +
        (torusSinCoeff (E := ℝ) φ k : 𝕜) * torusSinCoeff u k)
      (∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * u x) :=
  hasSum_of_re_im
    (by simpa [RCLike.re_ofReal_mul] using hasSum_T_integral_ofReal_mul_lp RCLike.reCLM φ hφ u)
    (by simpa [RCLike.im_ofReal_mul] using hasSum_T_integral_ofReal_mul_lp RCLike.imCLM φ hφ u)

end PeriodicVecL2Section

/-! ### 2. Smooth Real Test Functions, Weak Derivatives, and Cosine/Sine Modes -/

section SmoothRealTestFunctions

private theorem norm_mFourier_le_one {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ ≤ 1 := ((mFourier k).norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le

/-- Smooth real-valued function on `UnitAddTorus (Fin d)` (`C^∞` lift to `Fin d → ℝ`). -/
def IsSmoothRealTorus (d : ℕ) (φ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ φ fun i ↦ (x i : UnitAddCircle)

/-- Definitional unfolding of `IsSmoothRealTorus`. -/
theorem isSmoothRealTorus_def (d : ℕ) (φ : UnitAddTorus (Fin d) → ℝ) : IsSmoothRealTorus d φ ↔
    ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ φ fun i ↦ (x i : UnitAddCircle) := by rfl

/-- Characterization of `IsSmoothRealTorus`. -/
@[simp, grind =] theorem isSmoothRealTorus_iff (d : ℕ) (φ : UnitAddTorus (Fin d) → ℝ) :
    IsSmoothRealTorus d φ ↔
      ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ φ fun i ↦ (x i : UnitAddCircle) := by rfl

private theorem ofReal_mem_smoothFunctions {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) :
    (fun y ↦ (φ y : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
  TauCeti.UnitAddTorus.mem_smoothFunctions.mpr
    (Complex.ofRealCLM.contDiff.comp ((isSmoothRealTorus_def d φ).mp hφ))

/-- A smooth real torus function is continuous. -/
theorem IsSmoothRealTorus.continuous {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) : Continuous φ := Complex.continuous_re.comp
  (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (ofReal_mem_smoothFunctions hφ))

/-- A smooth real torus function is integrable with respect to Haar `volume`. -/
theorem IsSmoothRealTorus.integrable {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) : Integrable φ :=
  hφ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Smooth real constant functions on `UnitAddTorus (Fin d)`. -/
theorem isSmoothRealTorus_const (d : ℕ) (c : ℝ) :
    IsSmoothRealTorus d (fun _ : UnitAddTorus (Fin d) ↦ c) :=
  (isSmoothRealTorus_def d _).mpr contDiff_const

/-- `i`-th partial derivative of a real function on `UnitAddTorus (Fin d)`. -/
def torusPartialDeriv {d : ℕ} (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ := deriv (fun t : ℝ ↦
  φ (x + fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle))) 0

/-- Definitional unfolding of `torusPartialDeriv`. -/
theorem torusPartialDeriv_def {d : ℕ} (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ) :
    torusPartialDeriv i φ = fun x ↦ deriv (fun t : ℝ ↦
      φ (x + fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle))) 0 :=
  by rfl

/-- Pointwise evaluation of `torusPartialDeriv`. -/
@[simp, grind =] theorem torusPartialDeriv_apply {d : ℕ} (i : Fin d)
    (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusPartialDeriv i φ x = deriv (fun t : ℝ ↦
      φ (x + fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle))) 0 :=
  by rfl

private theorem ofReal_torusPartialDeriv {d : ℕ} (i : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) (x : UnitAddTorus (Fin d)) : (torusPartialDeriv i φ x : ℂ) =
      UnitAddTorus.lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single i (1 : ℝ)) x := by
  have hd := UnitAddTorus.hasDerivAt_lineDeriv (ofReal_mem_smoothFunctions hφ)
    (Pi.single i (1 : ℝ)) (z := x)
  have hre : HasDerivAt (fun t : ℝ ↦ φ (x + fun j ↦
      ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle)))
      (UnitAddTorus.lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single i (1 : ℝ)) x).re 0 := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (UnitAddTorus.lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single i (1 : ℝ)) x).im 0 := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  exact Complex.ext hre.deriv (him.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))).symm

/-- Partial derivatives of a smooth real torus function are smooth real torus functions. -/
theorem isSmoothRealTorus_torusPartialDeriv {d : ℕ} (i : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) : IsSmoothRealTorus d (torusPartialDeriv i φ) := by
  rw [isSmoothRealTorus_def]
  have hs := TauCeti.UnitAddTorus.mem_smoothFunctions.mp
    (UnitAddTorus.lineDeriv_mem_smoothFunctions (ofReal_mem_smoothFunctions hφ)
      (Pi.single i (1 : ℝ)))
  rw [show (fun x : Fin d → ℝ ↦ torusPartialDeriv i φ fun j ↦ (x j : UnitAddCircle)) =
      fun x ↦ (UnitAddTorus.lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single i (1 : ℝ))
        fun j ↦ (x j : UnitAddCircle)).re from funext fun x ↦ by
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (ofReal_torusPartialDeriv i hφ fun j ↦ (x j : UnitAddCircle))]
  exact Complex.reCLM.contDiff.comp hs

/-- Partial derivatives of a constant function vanish identically. -/
@[simp] theorem torusPartialDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) :
    torusPartialDeriv i (fun _ : UnitAddTorus (Fin d) ↦ c) = 0 := by funext x; simp

/-- Symmetry of mixed partial derivatives (Clairaut's theorem) on `UnitAddTorus (Fin d)`. -/
theorem torusPartialDeriv_comm {d : ℕ} (i j : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) :
    torusPartialDeriv i (torusPartialDeriv j φ) =
      torusPartialDeriv j (torusPartialDeriv i φ) := by
  have hc (a : Fin d) {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : IsSmoothRealTorus d ψ) :
      (fun x ↦ (torusPartialDeriv a ψ x : ℂ)) =
        UnitAddTorus.lineDeriv (fun y ↦ (ψ y : ℂ)) (Pi.single a (1 : ℝ)) :=
    funext fun x ↦ ofReal_torusPartialDeriv a hψ x
  have h1 := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (ofReal_mem_smoothFunctions (isSmoothRealTorus_torusPartialDeriv i
      (isSmoothRealTorus_torusPartialDeriv j hφ)))
    (ofReal_mem_smoothFunctions (isSmoothRealTorus_torusPartialDeriv j
      (isSmoothRealTorus_torusPartialDeriv i hφ))) fun k ↦ by
    rw [hc i (isSmoothRealTorus_torusPartialDeriv j hφ), hc j hφ,
      UnitAddTorus.mFourierCoeff_lineDeriv
        (UnitAddTorus.lineDeriv_mem_smoothFunctions (ofReal_mem_smoothFunctions hφ) _) _,
      UnitAddTorus.mFourierCoeff_lineDeriv (ofReal_mem_smoothFunctions hφ) _,
      hc j (isSmoothRealTorus_torusPartialDeriv i hφ), hc i hφ,
      UnitAddTorus.mFourierCoeff_lineDeriv
        (UnitAddTorus.lineDeriv_mem_smoothFunctions (ofReal_mem_smoothFunctions hφ) _) _,
      UnitAddTorus.mFourierCoeff_lineDeriv (ofReal_mem_smoothFunctions hφ) _]; ring
  funext x; exact Complex.ofReal_inj.mp (congrFun h1 x)

private theorem mFourierCoeff_ofReal {d : ℕ} {ψ : UnitAddTorus (Fin d) → ℝ}
    (hψ : Integrable ψ) (k : Fin d → ℤ) : mFourierCoeff (fun x ↦ (ψ x : ℂ)) k =
      (torusCosCoeff (E := ℝ) ψ k : ℂ) + (torusSinCoeff (E := ℝ) ψ k : ℂ) * Complex.I := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def, torusSinCoeff_def]
  have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).re * ψ x) :=
    hψ.bdd_mul (Complex.continuous_re.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (.of_forall fun x ↦ (Complex.abs_re_le_norm _).trans (norm_mFourier_le_one _ x))
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).im * ψ x) :=
    hψ.bdd_mul (Complex.continuous_im.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (.of_forall fun x ↦ (Complex.abs_im_le_norm _).trans (norm_mFourier_le_one _ x))
  rw [show (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x • (ψ x : ℂ)) = fun x ↦
      Complex.ofRealCLM ((mFourier (-k) x).re * ψ x) +
        Complex.ofRealCLM ((mFourier (-k) x).im * ψ x) * Complex.I from funext fun x ↦ by
      apply Complex.ext <;> simp [smul_eq_mul],
    integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).mul_const Complex.I),
    integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
    Complex.ofRealCLM.integral_comp_comm h2]; simp [smul_eq_mul]

private theorem mFourierCoeff_torusPartialDeriv {d : ℕ} (i : Fin d)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothRealTorus d φ) (k : Fin d → ℤ) :
    ((torusCosCoeff (E := ℝ) (torusPartialDeriv i φ) k : ℂ) +
        (torusSinCoeff (E := ℝ) (torusPartialDeriv i φ) k : ℂ) * Complex.I) =
      (2 * Real.pi * Complex.I * (k i : ℂ)) *
        ((torusCosCoeff (E := ℝ) φ k : ℂ) + (torusSinCoeff (E := ℝ) φ k : ℂ) * Complex.I) := by
  have hm := UnitAddTorus.mFourierCoeff_lineDeriv (ofReal_mem_smoothFunctions hφ)
    (Pi.single i (1 : ℝ)) k
  rw [show UnitAddTorus.lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single i (1 : ℝ)) =
      fun x ↦ (torusPartialDeriv i φ x : ℂ) from
    funext fun x ↦ (ofReal_torusPartialDeriv i hφ x).symm,
    mFourierCoeff_ofReal (isSmoothRealTorus_torusPartialDeriv i hφ).integrable k,
    mFourierCoeff_ofReal hφ.integrable k] at hm
  rwa [show (∑ j : Fin d, (k j : ℂ) * ((Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ)) = (k i : ℂ) by
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true })] at hm

/-- Cosine Fourier coefficient of `torusPartialDeriv i φ`. -/
theorem torusCosCoeff_torusPartialDeriv {d : ℕ} (i : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) (k : Fin d → ℤ) :
    torusCosCoeff (torusPartialDeriv i φ) k = -(2 * Real.pi * (k i : ℝ)) * torusSinCoeff φ k := by
  simpa using congrArg Complex.re (mFourierCoeff_torusPartialDeriv i hφ k)

/-- Sine Fourier coefficient of `torusPartialDeriv i φ`. -/
theorem torusSinCoeff_torusPartialDeriv {d : ℕ} (i : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) (k : Fin d → ℤ) :
    torusSinCoeff (torusPartialDeriv i φ) k = (2 * Real.pi * (k i : ℝ)) * torusCosCoeff φ k := by
  simpa using congrArg Complex.im (mFourierCoeff_torusPartialDeriv i hφ k)

/-- Real cosine test function `x ↦ (mFourier (-k) x).re` on `UnitAddTorus (Fin d)`. -/
def cosTestFn {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ℝ := (mFourier (-k) x).re

/-- Real sine test function `x ↦ (mFourier (-k) x).im` on `UnitAddTorus (Fin d)`. -/
def sinTestFn {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ℝ := (mFourier (-k) x).im

/-- Definitional unfolding of `cosTestFn`. -/
theorem cosTestFn_def {d : ℕ} (k : Fin d → ℤ) : cosTestFn k = fun x ↦ (mFourier (-k) x).re :=
  by rfl

/-- Definitional unfolding of `sinTestFn`. -/
theorem sinTestFn_def {d : ℕ} (k : Fin d → ℤ) : sinTestFn k = fun x ↦ (mFourier (-k) x).im :=
  by rfl

/-- Pointwise evaluation of `cosTestFn`. -/
@[simp, grind =] theorem cosTestFn_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    cosTestFn k x = (mFourier (-k) x).re := by rfl

/-- Pointwise evaluation of `sinTestFn`. -/
@[simp, grind =] theorem sinTestFn_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    sinTestFn k x = (mFourier (-k) x).im := by rfl

/-- `cosTestFn k` is a smooth real torus function. -/
theorem isSmoothRealTorus_cosTestFn {d : ℕ} (k : Fin d → ℤ) :
    IsSmoothRealTorus d (cosTestFn k) := by
  rw [isSmoothRealTorus_def, cosTestFn_def]
  exact Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.mp
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-k)))

/-- `sinTestFn k` is a smooth real torus function. -/
theorem isSmoothRealTorus_sinTestFn {d : ℕ} (k : Fin d → ℤ) :
    IsSmoothRealTorus d (sinTestFn k) := by
  rw [isSmoothRealTorus_def, sinTestFn_def]
  exact Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.mp
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (-k)))

private theorem torusCoeff_eq_zero_of_lin_mFourier {d : ℕ} {ψ : UnitAddTorus (Fin d) → ℝ}
    (hψ : Integrable ψ) (a b : ℂ) (k m : Fin d → ℤ) (h1 : m ≠ k) (h2 : m ≠ -k)
    (hcm : (fun x : UnitAddTorus (Fin d) ↦ (ψ x : ℂ)) =
      fun x ↦ a * mFourier (-k) x + b * mFourier k x) :
    torusCosCoeff (E := ℝ) ψ m = 0 ∧ torusSinCoeff (E := ℝ) ψ m = 0 := by
  have hm := mFourierCoeff_ofReal hψ m
  have hint (z : Fin d → ℤ) : Integrable (mFourier z : UnitAddTorus (Fin d) → ℂ) :=
    (mFourier z).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc0 : mFourierCoeff (fun x ↦ (ψ x : ℂ)) m = 0 := by
    rw [hcm]; change mFourierCoeff ((a • (mFourier (-k) : UnitAddTorus (Fin d) → ℂ)) +
      (b • (mFourier k : UnitAddTorus (Fin d) → ℂ))) m = 0
    rw [mFourierCoeff_add ((hint (-k)).smul a) ((hint k).smul b), mFourierCoeff_smul,
      mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h1,
      smul_zero, smul_zero, add_zero]
  rw [hc0] at hm
  exact ⟨by simpa using (congrArg Complex.re hm).symm,
    by simpa using (congrArg Complex.im hm).symm⟩

private theorem mFourierCoeff_cosTestFn_ne {d : ℕ} (k m : Fin d → ℤ) (h1 : m ≠ k) (h2 : m ≠ -k) :
    torusCosCoeff (E := ℝ) (cosTestFn k) m = 0 ∧ torusSinCoeff (E := ℝ) (cosTestFn k) m = 0 :=
  torusCoeff_eq_zero_of_lin_mFourier (isSmoothRealTorus_cosTestFn k).integrable
    (1 / 2) (1 / 2) k m h1 h2 <| funext fun x ↦ by
      rw [cosTestFn_apply, mFourier_neg, starRingEnd_apply]
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring

private theorem mFourierCoeff_sinTestFn_ne {d : ℕ} (k m : Fin d → ℤ) (h1 : m ≠ k) (h2 : m ≠ -k) :
    torusCosCoeff (E := ℝ) (sinTestFn k) m = 0 ∧ torusSinCoeff (E := ℝ) (sinTestFn k) m = 0 :=
  torusCoeff_eq_zero_of_lin_mFourier (isSmoothRealTorus_sinTestFn k).integrable
    (1 / (2 * Complex.I)) (-(1 / (2 * Complex.I))) k m h1 h2 <| funext fun x ↦ by
      rw [sinTestFn_apply, mFourier_neg, starRingEnd_apply]
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im, div_eq_mul_inv]; ring

private theorem hasDerivAt_mFourier_line {d : ℕ} (i : Fin d) (k : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ mFourier (-k)
        (x + fun j ↦ ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle)))
      (-(2 * Real.pi * Complex.I * (k i : ℂ)) * mFourier (-k) x) 0 := by
  rw [show (fun t : ℝ ↦ mFourier (-k) (x + fun j ↦
        ((t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle))) =
      fun t : ℝ ↦ mFourier (-k) x * (fourier ((-k) i) (t : UnitAddCircle) : ℂ) from
    funext fun t ↦ by
      have hmul (z₁ z₂ : UnitAddTorus (Fin d)) :
          mFourier (-k) (z₁ + z₂) = mFourier (-k) z₁ * mFourier (-k) z₂ := by
        simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
          AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
      rw [hmul]; congr 1; simp only [mFourier, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp]
  simpa [fourier_eval_zero, mul_comm (mFourier (-k) x)] using
    (hasDerivAt_fourier (T := 1) ((-k) i) 0).const_mul (mFourier (-k) x)

/-- Partial derivative of `cosTestFn k`: `∂_i (cosTestFn k) = 2π k_i * sinTestFn k`. -/
theorem torusPartialDeriv_cosTestFn {d : ℕ} (i : Fin d) (k : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) :
    torusPartialDeriv i (cosTestFn k) x = 2 * Real.pi * (k i : ℝ) * sinTestFn k x := by
  refine HasDerivAt.deriv ?_
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_mFourier_line i k x) using 1
  · rfl
  · simp [Complex.reCLM_apply, Complex.mul_re, sinTestFn_apply]

/-- Partial derivative of `sinTestFn k`: `∂_i (sinTestFn k) = -(2π k_i) * cosTestFn k`. -/
theorem torusPartialDeriv_sinTestFn {d : ℕ} (i : Fin d) (k : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) :
    torusPartialDeriv i (sinTestFn k) x = -(2 * Real.pi * (k i : ℝ)) * cosTestFn k x := by
  refine HasDerivAt.deriv ?_
  convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_mFourier_line i k x) using 1
  · rfl
  · simp [Complex.imCLM_apply, Complex.mul_im, cosTestFn_apply]

end SmoothRealTestFunctions

/-! ### 3. Spatial Average and Hodge Subspaces `U`, `E`, `J` -/

section HodgeSubspaces

variable {𝕜 : Type*} {d : ℕ} [RCLike 𝕜]

/-- Unit-cell spatial average `⟨F⟩ = ∫_{𝕋^d} F(x) dx` of `F ∈ PeriodicVecL2 𝕜 d`. -/
def vecAvg (F : PeriodicVecL2 𝕜 d) : EuclideanSpace 𝕜 (Fin d) :=
  ∫ x : UnitAddTorus (Fin d), F x

/-- Definitional unfolding of `vecAvg`. -/
theorem vecAvg_def (F : PeriodicVecL2 𝕜 d) : vecAvg F = ∫ x : UnitAddTorus (Fin d), F x := by rfl

/-- The unit-cell average equals the zero-frequency cosine Fourier coefficient. -/
theorem vecAvg_eq_torusCosCoeff_zero (F : PeriodicVecL2 𝕜 d) :
    vecAvg F = torusCosCoeff F 0 := (torusCosCoeff_zero (F : UnitAddTorus (Fin d) → _)).symm

/-- `‖vecAvg F‖ ≤ ‖F‖` by the Plancherel identity. -/
theorem norm_vecAvg_le (F : PeriodicVecL2 𝕜 d) : ‖vecAvg F‖ ≤ ‖F‖ := by
  have hsum := hasSum_norm_sq_periodicVecL2 F
  have hle : ‖torusCosCoeff F 0‖ ^ 2 + ‖torusSinCoeff F 0‖ ^ 2 ≤ ‖F‖ ^ 2 := by
    rw [← hsum.tsum_eq]; exact hsum.summable.le_tsum 0 fun _ _ ↦ by positivity
  rw [← vecAvg_eq_torusCosCoeff_zero, torusSinCoeff_zero, norm_zero, zero_pow two_ne_zero,
    add_zero] at hle
  nlinarith [norm_nonneg (vecAvg F), norm_nonneg F]

section
variable (𝕜 d)

/-- Unit-cell spatial average as a continuous `𝕜`-linear map `PeriodicVecL2 𝕜 d →L[𝕜] 𝕜^d`. -/
def vecAvgCLM :
    PeriodicVecL2 𝕜 d →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  LinearMap.mkContinuous
    { toFun := vecAvg
      map_add' := fun F G ↦ by
        rw [vecAvg_def, vecAvg_def, vecAvg_def, integral_congr_ae (Lp.coeFn_add F G)]
        exact integral_add ((Lp.memLp F).integrable one_le_two)
          ((Lp.memLp G).integrable one_le_two)
      map_smul' := fun c F ↦ by
        rw [vecAvg_def, vecAvg_def, integral_congr_ae (Lp.coeFn_smul c F), RingHom.id_apply]
        simpa only [Pi.smul_apply] using integral_smul c (F : UnitAddTorus (Fin d) → _) }
    1 fun F ↦ (norm_vecAvg_le F).trans_eq (one_mul _).symm

end

/-- Pointwise evaluation of `vecAvgCLM`. -/
@[simp, grind =] theorem vecAvgCLM_apply (F : PeriodicVecL2 𝕜 d) :
    vecAvgCLM 𝕜 d F = vecAvg F := by rfl

/-- The spatial average of a constant `L²` vector field is that constant. -/
@[simp] theorem vecAvg_const (v : EuclideanSpace 𝕜 (Fin d)) :
    vecAvg (Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) v) = v := by
  rw [vecAvg_def, integral_congr_ae (Lp.coeFn_const 2 volume v)]
  change ∫ _ : UnitAddTorus (Fin d), v = v; rw [integral_const, probReal_univ, one_smul]

/-- Scaling equivalence between `vecAvg` and normalized `periodicBoxMeasure d (2 * π)`. -/
theorem integral_periodicBoxMeasure_avg (F : PeriodicVecL2 𝕜 d) :
    (1 / (periodicBoxMeasure d (2 * Real.pi)).real Set.univ) •
      ∫ x : UnitAddTorus (Fin d), F x ∂(periodicBoxMeasure d (2 * Real.pi)) = vecAvg F := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [integral_periodicBoxMeasure hpi.le, periodicBoxMeasure_real_univ d hpi.le, smul_smul,
    one_div, inv_mul_cancel₀ (pow_pos hpi d).ne', one_smul, vecAvg_def]

/-- Scaling equivalence between `⟪E, F⟫_𝕜` and normalized `periodicBoxMeasure d (2 * π)`. -/
theorem inner_periodicBoxMeasure_eq (E F : PeriodicVecL2 𝕜 d) :
    ((1 / (periodicBoxMeasure d (2 * Real.pi)).real Set.univ : ℝ) : 𝕜) *
      ∫ x : UnitAddTorus (Fin d), ⟪E x, F x⟫_𝕜 ∂(periodicBoxMeasure d (2 * Real.pi)) =
        ⟪E, F⟫_𝕜 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [integral_periodicBoxMeasure hpi.le _, periodicBoxMeasure_real_univ d hpi.le,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
    one_div, inv_mul_cancel₀ (pow_pos hpi d).ne', RCLike.ofReal_one, one_mul, L2.inner_def]

private def realTestVec (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (v : EuclideanSpace 𝕜 (Fin d)) : PeriodicVecL2 𝕜 d :=
  ContinuousMap.toLp 2 volume 𝕜 ⟨fun x ↦ ((φ x : ℝ) : 𝕜) • v, by fun_prop⟩

private theorem realTestVec_ae (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (v : EuclideanSpace 𝕜 (Fin d)) :
    (realTestVec φ hφ v : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) =ᵐ[volume]
      fun x ↦ ((φ x : ℝ) : 𝕜) • v :=
  ContinuousMap.coeFn_toLp (𝕜 := 𝕜) volume ⟨fun x ↦ ((φ x : ℝ) : 𝕜) • v, by fun_prop⟩

private theorem torusCosCoeff_realTestVec (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (v : EuclideanSpace 𝕜 (Fin d)) (k : Fin d → ℤ) :
    torusCosCoeff (realTestVec φ hφ v) k = (torusCosCoeff (E := ℝ) φ k : ℝ) • v := by
  rw [torusCosCoeff_congr_ae (realTestVec_ae φ hφ v), torusCosCoeff_def,
    show (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).re • (((φ x : ℝ) : 𝕜) • v)) =
      fun x ↦ ((mFourier (-k) x).re * φ x : ℝ) • v from funext fun x ↦ by
        rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul],
    integral_smul_const, torusCosCoeff_def]; simp only [smul_eq_mul]

private theorem torusSinCoeff_realTestVec (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (v : EuclideanSpace 𝕜 (Fin d)) (k : Fin d → ℤ) :
    torusSinCoeff (realTestVec φ hφ v) k = (torusSinCoeff (E := ℝ) φ k : ℝ) • v := by
  rw [torusSinCoeff_congr_ae (realTestVec_ae φ hφ v), torusSinCoeff_def,
    show (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).im • (((φ x : ℝ) : 𝕜) • v)) =
      fun x ↦ ((mFourier (-k) x).im * φ x : ℝ) • v from funext fun x ↦ by
        rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul],
    integral_smul_const, torusSinCoeff_def]; simp only [smul_eq_mul]

private theorem inner_realTestVec (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (v : EuclideanSpace 𝕜 (Fin d)) (F : PeriodicVecL2 𝕜 d) :
    ⟪realTestVec φ hφ v, F⟫_𝕜 = ∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * ⟪v, F x⟫_𝕜 := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [realTestVec_ae φ hφ v] with x hx; rw [hx, inner_smul_left, RCLike.conj_ofReal]

private theorem inner_realTestVec_single (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (j : Fin d) (F : PeriodicVecL2 𝕜 d) :
    ⟪realTestVec φ hφ (EuclideanSpace.single j (1 : 𝕜)), F⟫_𝕜 =
      ∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * F x j := by
  rw [inner_realTestVec]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [EuclideanSpace.inner_single_left])

private theorem integrable_ofReal_mul_coord (φ : UnitAddTorus (Fin d) → ℝ) (hφ : Continuous φ)
    (j : Fin d) (F : PeriodicVecL2 𝕜 d) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ ((φ x : ℝ) : 𝕜) * F x j) := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hφ.continuousOn
  exact ((EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).integrable_comp
    ((Lp.memLp F).integrable one_le_two)).bdd_mul
    (RCLike.continuous_ofReal.comp hφ).aestronglyMeasurable
    (.of_forall fun x ↦ by simpa [RCLike.norm_ofReal] using hC x (Set.mem_univ x))

private theorem hasSum_integral_ofReal_mul_coord (φ : UnitAddTorus (Fin d) → ℝ)
    (hφ : Continuous φ) (j : Fin d) (F : PeriodicVecL2 𝕜 d) :
    HasSum (fun k : Fin d → ℤ ↦ (torusCosCoeff (E := ℝ) φ k : 𝕜) * torusCosCoeff F k j +
        (torusSinCoeff (E := ℝ) φ k : 𝕜) * torusSinCoeff F k j)
      (∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * F x j) := by
  rw [← inner_realTestVec_single φ hφ j F]
  refine (hasSum_inner_periodicVecL2
    (realTestVec φ hφ (EuclideanSpace.single j (1 : 𝕜))) F).congr_fun fun k ↦ ?_
  rw [torusCosCoeff_realTestVec, torusSinCoeff_realTestVec,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    inner_smul_left, inner_smul_left, RCLike.conj_ofReal, RCLike.conj_ofReal,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, map_one, one_mul, one_mul]

private theorem hasSum_integral_partialDeriv_mul_coord {i j : Fin d}
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothRealTorus d φ) (F : PeriodicVecL2 𝕜 d) :
    HasSum (fun k : Fin d → ℤ ↦ (2 * Real.pi * (k i : ℝ) : 𝕜) *
        (-(torusSinCoeff (E := ℝ) φ k : 𝕜) * torusCosCoeff F k j +
          (torusCosCoeff (E := ℝ) φ k : 𝕜) * torusSinCoeff F k j))
      (∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x j) := by
  refine (hasSum_integral_ofReal_mul_coord (torusPartialDeriv i φ)
    (isSmoothRealTorus_torusPartialDeriv i hφ).continuous j F).congr_fun fun k ↦ ?_
  rw [torusCosCoeff_torusPartialDeriv i hφ k, torusSinCoeff_torusPartialDeriv i hφ k]
  push_cast; ring

private theorem integral_cosTestFn_coord (k : Fin d → ℤ) (j : Fin d) (F : PeriodicVecL2 𝕜 d) :
    ∫ x : UnitAddTorus (Fin d), ((cosTestFn k x : ℝ) : 𝕜) * F x j = torusCosCoeff F k j := by
  have hint := ((Lp.memLp F).integrable one_le_two).bdd_smul 1
    (Complex.continuous_re.comp (mFourier (-k)).continuous).aestronglyMeasurable
    (.of_forall fun x ↦ (Complex.abs_re_le_norm _).trans (norm_mFourier_le_one _ x))
  simpa [torusCosCoeff_def, cosTestFn_apply, RCLike.real_smul_eq_coe_mul] using
    (EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).integral_comp_comm hint

private theorem integral_sinTestFn_coord (k : Fin d → ℤ) (j : Fin d) (F : PeriodicVecL2 𝕜 d) :
    ∫ x : UnitAddTorus (Fin d), ((sinTestFn k x : ℝ) : 𝕜) * F x j = torusSinCoeff F k j := by
  have hint := ((Lp.memLp F).integrable one_le_two).bdd_smul 1
    (Complex.continuous_im.comp (mFourier (-k)).continuous).aestronglyMeasurable
    (.of_forall fun x ↦ (Complex.abs_im_le_norm _).trans (norm_mFourier_le_one _ x))
  simpa [torusSinCoeff_def, sinTestFn_apply, RCLike.real_smul_eq_coe_mul] using
    (EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).integral_comp_comm hint

private theorem integral_partialDeriv_cosTestFn_coord (i j : Fin d) (k : Fin d → ℤ)
    (F : PeriodicVecL2 𝕜 d) :
    ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i (cosTestFn k) x : ℝ) : 𝕜) * F x j =
      (2 * Real.pi * (k i : ℝ) : 𝕜) * torusSinCoeff F k j := by
  rw [show (fun x ↦ ((torusPartialDeriv i (cosTestFn k) x : ℝ) : 𝕜) * F x j) =
      fun x ↦ (2 * Real.pi * (k i : ℝ) : 𝕜) * (((sinTestFn k x : ℝ) : 𝕜) * F x j) from
    funext fun x ↦ by rw [torusPartialDeriv_cosTestFn]; push_cast; ring,
    integral_const_mul, integral_sinTestFn_coord]

private theorem integral_partialDeriv_sinTestFn_coord (i j : Fin d) (k : Fin d → ℤ)
    (F : PeriodicVecL2 𝕜 d) :
    ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i (sinTestFn k) x : ℝ) : 𝕜) * F x j =
      -(2 * Real.pi * (k i : ℝ) : 𝕜) * torusCosCoeff F k j := by
  rw [show (fun x ↦ ((torusPartialDeriv i (sinTestFn k) x : ℝ) : 𝕜) * F x j) =
      fun x ↦ -(2 * Real.pi * (k i : ℝ) : 𝕜) * (((cosTestFn k x : ℝ) : 𝕜) * F x j) from
    funext fun x ↦ by rw [torusPartialDeriv_sinTestFn]; push_cast; ring,
    integral_const_mul, integral_cosTestFn_coord]

private theorem integral_torusPartialDeriv (i : Fin d) {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsSmoothRealTorus d φ) :
    ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) = 0 := by
  have h0 : ∫ x : UnitAddTorus (Fin d), torusPartialDeriv i φ x = 0 := by
    rw [← torusCosCoeff_zero, torusCosCoeff_torusPartialDeriv i hφ 0]; simp
  rw [← RCLike.ofReal_zero, ← h0]
  simpa [RCLike.real_smul_eq_coe_mul] using (toSpanSingleton ℝ (1 : 𝕜)).integral_comp_comm
    (isSmoothRealTorus_torusPartialDeriv i hφ).integrable

private def curlCLM (i j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothRealTorus d φ) :
    PeriodicVecL2 𝕜 d →L[𝕜] 𝕜 :=
  innerSL 𝕜 (realTestVec (torusPartialDeriv i φ)
      (isSmoothRealTorus_torusPartialDeriv i hφ).continuous (EuclideanSpace.single j (1 : 𝕜))) -
    innerSL 𝕜 (realTestVec (torusPartialDeriv j φ)
      (isSmoothRealTorus_torusPartialDeriv j hφ).continuous (EuclideanSpace.single i (1 : 𝕜)))

private theorem curlCLM_apply (i j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ)
    (hφ : IsSmoothRealTorus d φ) (F : PeriodicVecL2 𝕜 d) : curlCLM (𝕜 := 𝕜) i j φ hφ F =
      ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x j -
        ((torusPartialDeriv j φ x : ℝ) : 𝕜) * F x i := by
  simp only [curlCLM, sub_apply, innerSL_apply_apply, inner_realTestVec_single]
  rw [← integral_sub
    (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hφ).continuous j F)
    (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv j hφ).continuous i F)]

private def divCLM (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothRealTorus d φ) :
    PeriodicVecL2 𝕜 d →L[𝕜] 𝕜 :=
  ∑ i : Fin d, innerSL 𝕜 (realTestVec (torusPartialDeriv i φ)
    (isSmoothRealTorus_torusPartialDeriv i hφ).continuous (EuclideanSpace.single i (1 : 𝕜)))

private theorem divCLM_apply (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothRealTorus d φ)
    (F : PeriodicVecL2 𝕜 d) : divCLM (𝕜 := 𝕜) φ hφ F =
      ∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x i := by
  simp only [divCLM, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    inner_realTestVec_single]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hφ).continuous i F]

section
variable (𝕜 d)

/-- Subspace `U = {U ∈ H | ⟨U⟩ = U}` of uniform vector fields in `PeriodicVecL2 𝕜 d`. -/
def uniformSubspace : Submodule 𝕜 (PeriodicVecL2 𝕜 d) :=
  LinearMap.ker ((ContinuousLinearMap.id 𝕜 (PeriodicVecL2 𝕜 d) -
    (Lp.constL 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜).comp (vecAvgCLM 𝕜 d)).toLinearMap)

end

/-- Membership characterization for `uniformSubspace`. -/
@[simp, grind =] theorem mem_uniformSubspace_iff (F : PeriodicVecL2 𝕜 d) :
    F ∈ uniformSubspace 𝕜 d ↔ F = Lp.const 2 volume (vecAvg F) := by
  change (ContinuousLinearMap.id 𝕜 (PeriodicVecL2 𝕜 d) -
    (Lp.constL 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜).comp (vecAvgCLM 𝕜 d)) F = 0 ↔ _
  simp [sub_eq_zero]

/-- Characterization of `uniformSubspace` as constant `L²` functions. -/
theorem mem_uniformSubspace_iff_exists_const (F : PeriodicVecL2 𝕜 d) :
    F ∈ uniformSubspace 𝕜 d ↔ ∃ v : EuclideanSpace 𝕜 (Fin d), F = Lp.const 2 volume v :=
  ⟨fun h ↦ ⟨vecAvg F, (mem_uniformSubspace_iff F).mp h⟩,
    fun ⟨v, hv⟩ ↦ (mem_uniformSubspace_iff F).mpr (by rw [hv, vecAvg_const])⟩

section
variable (𝕜 d)

/-- `uniformSubspace 𝕜 d` is closed in `PeriodicVecL2 𝕜 d`. -/
theorem isClosed_uniformSubspace : IsClosed
    ((uniformSubspace 𝕜 d : Submodule 𝕜 (PeriodicVecL2 𝕜 d)) : Set (PeriodicVecL2 𝕜 d)) :=
  ContinuousLinearMap.isClosed_ker _

/-- Subspace `E = {E ∈ H | ∇ × E = 0, ⟨E⟩ = 0}` of mean-zero weakly curl-free vector fields. -/
def curlFreeSubspace : Submodule 𝕜 (PeriodicVecL2 𝕜 d) :=
  LinearMap.ker (vecAvgCLM 𝕜 d).toLinearMap ⊓
    ⨅ (i : Fin d) (j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothRealTorus d φ),
      LinearMap.ker (curlCLM (𝕜 := 𝕜) i j φ hφ).toLinearMap

end

/-- Membership characterization for `curlFreeSubspace`. -/
@[simp, grind =] theorem mem_curlFreeSubspace_iff (F : PeriodicVecL2 𝕜 d) :
    F ∈ curlFreeSubspace 𝕜 d ↔ vecAvg F = 0 ∧
      ∀ (i j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
        ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x j -
          ((torusPartialDeriv j φ x : ℝ) : 𝕜) * F x i = 0 := by
  simp only [curlFreeSubspace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, vecAvgCLM_apply, curlCLM_apply]

/-- Fourier characterization of `curlFreeSubspace`. -/
theorem mem_curlFreeSubspace_iff_fourier (F : PeriodicVecL2 𝕜 d) :
    F ∈ curlFreeSubspace 𝕜 d ↔ vecAvg F = 0 ∧
      ∀ (k : Fin d → ℤ) (i j : Fin d),
        (k i : 𝕜) * torusCosCoeff F k j = (k j : 𝕜) * torusCosCoeff F k i ∧
        (k i : 𝕜) * torusSinCoeff F k j = (k j : 𝕜) * torusSinCoeff F k i := by
  rw [mem_curlFreeSubspace_iff]
  refine and_congr_right fun _ ↦ ⟨fun hc k i j ↦ ?_, fun hf i j φ hφ ↦ ?_⟩
  · have h2pi : (2 : 𝕜) * Real.pi ≠ 0 :=
      mul_ne_zero two_ne_zero (RCLike.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hsplit (ψ : UnitAddTorus (Fin d) → ℝ) (hψ : IsSmoothRealTorus d ψ) :
        ∫ x, ((torusPartialDeriv i ψ x : ℝ) : 𝕜) * F x j -
          ((torusPartialDeriv j ψ x : ℝ) : 𝕜) * F x i =
        (∫ x, ((torusPartialDeriv i ψ x : ℝ) : 𝕜) * F x j) -
          ∫ x, ((torusPartialDeriv j ψ x : ℝ) : 𝕜) * F x i :=
      integral_sub
        (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hψ).continuous j F)
        (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv j hψ).continuous i F)
    have h1 := hc i j (cosTestFn k) (isSmoothRealTorus_cosTestFn k)
    have h2 := hc i j (sinTestFn k) (isSmoothRealTorus_sinTestFn k)
    rw [hsplit _ (isSmoothRealTorus_cosTestFn k), integral_partialDeriv_cosTestFn_coord,
      integral_partialDeriv_cosTestFn_coord] at h1
    rw [hsplit _ (isSmoothRealTorus_sinTestFn k), integral_partialDeriv_sinTestFn_coord,
      integral_partialDeriv_sinTestFn_coord] at h2
    have hs : ((2 : 𝕜) * Real.pi) *
        ((k i : 𝕜) * torusSinCoeff F k j - (k j : 𝕜) * torusSinCoeff F k i) = 0 := by
      push_cast at h1; linear_combination h1
    have hc' : ((2 : 𝕜) * Real.pi) *
        ((k i : 𝕜) * torusCosCoeff F k j - (k j : 𝕜) * torusCosCoeff F k i) = 0 := by
      push_cast at h2; linear_combination -h2
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_left h2pi),
      sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left h2pi)⟩
  · rw [integral_sub
      (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hφ).continuous j F)
      (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv j hφ).continuous i F),
      sub_eq_zero]
    refine (hasSum_integral_partialDeriv_mul_coord (i := i) (j := j) hφ F).unique
      ((hasSum_integral_partialDeriv_mul_coord (i := j) (j := i) hφ F).congr_fun fun k ↦ ?_)
    obtain ⟨hc, hs⟩ := hf k i j; push_cast
    linear_combination -(2 * (Real.pi : 𝕜)) * (torusSinCoeff (E := ℝ) φ k : 𝕜) * hc +
      (2 * (Real.pi : 𝕜)) * (torusCosCoeff (E := ℝ) φ k : 𝕜) * hs

section
variable (𝕜 d)

/-- `curlFreeSubspace 𝕜 d` is closed in `PeriodicVecL2 𝕜 d`. -/
theorem isClosed_curlFreeSubspace : IsClosed
    ((curlFreeSubspace 𝕜 d : Submodule 𝕜 (PeriodicVecL2 𝕜 d)) : Set (PeriodicVecL2 𝕜 d)) := by
  simp only [curlFreeSubspace, Submodule.coe_inf, Submodule.coe_iInf]
  exact (ContinuousLinearMap.isClosed_ker _).inter (isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_ker _)

/-- Subspace `J = {J ∈ H | ∇ · J = 0, ⟨J⟩ = 0}` of mean-zero weakly divergence-free fields. -/
def divFreeSubspace : Submodule 𝕜 (PeriodicVecL2 𝕜 d) :=
  LinearMap.ker (vecAvgCLM 𝕜 d).toLinearMap ⊓
    ⨅ (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothRealTorus d φ),
      LinearMap.ker (divCLM (𝕜 := 𝕜) φ hφ).toLinearMap

end

/-- Membership characterization for `divFreeSubspace`. -/
@[simp, grind =] theorem mem_divFreeSubspace_iff (F : PeriodicVecL2 𝕜 d) :
    F ∈ divFreeSubspace 𝕜 d ↔ vecAvg F = 0 ∧
      ∀ (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
        ∫ x : UnitAddTorus (Fin d),
          ∑ i : Fin d, ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x i = 0 := by
  simp only [divFreeSubspace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, vecAvgCLM_apply, divCLM_apply]

/-- Fourier characterization of `divFreeSubspace`. -/
theorem mem_divFreeSubspace_iff_fourier (F : PeriodicVecL2 𝕜 d) :
    F ∈ divFreeSubspace 𝕜 d ↔ vecAvg F = 0 ∧
      ∀ k : Fin d → ℤ,
        (∑ i : Fin d, (k i : 𝕜) * torusCosCoeff F k i = 0) ∧
        (∑ i : Fin d, (k i : 𝕜) * torusSinCoeff F k i = 0) := by
  rw [mem_divFreeSubspace_iff]; refine and_congr_right fun _ ↦ ⟨fun hd k ↦ ?_, fun hf φ hφ ↦ ?_⟩
  · have h2pi : (2 : 𝕜) * Real.pi ≠ 0 :=
      mul_ne_zero two_ne_zero (RCLike.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hsplit (ψ : UnitAddTorus (Fin d) → ℝ) (hψ : IsSmoothRealTorus d ψ) :
        ∫ x, ∑ i : Fin d, ((torusPartialDeriv i ψ x : ℝ) : 𝕜) * F x i =
        ∑ i : Fin d, ∫ x, ((torusPartialDeriv i ψ x : ℝ) : 𝕜) * F x i := integral_finsetSum
      Finset.univ fun i _ ↦ integrable_ofReal_mul_coord _
        (isSmoothRealTorus_torusPartialDeriv i hψ).continuous i F
    have h1 := hd (cosTestFn k) (isSmoothRealTorus_cosTestFn k)
    have h2 := hd (sinTestFn k) (isSmoothRealTorus_sinTestFn k)
    rw [hsplit _ (isSmoothRealTorus_cosTestFn k)] at h1
    rw [hsplit _ (isSmoothRealTorus_sinTestFn k)] at h2
    simp_rw [integral_partialDeriv_cosTestFn_coord] at h1
    simp_rw [integral_partialDeriv_sinTestFn_coord] at h2
    have h1' : ((2 : 𝕜) * Real.pi) * ∑ i : Fin d, (k i : 𝕜) * torusSinCoeff F k i = 0 := by
      rw [Finset.mul_sum]; convert h1 using 2; push_cast; ring
    have h2' : ((2 : 𝕜) * Real.pi) * ∑ i : Fin d, (k i : 𝕜) * torusCosCoeff F k i = 0 := by
      rw [← neg_eq_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [show (∑ i : Fin d, -(((2 : 𝕜) * Real.pi) * ((k i : 𝕜) * torusCosCoeff F k i))) =
        ∑ i : Fin d, -(2 * Real.pi * (k i : ℝ) : 𝕜) * torusCosCoeff F k i from
        Finset.sum_congr rfl fun i _ ↦ by push_cast; ring]
      exact h2
    exact ⟨(mul_eq_zero.mp h2').resolve_left h2pi, (mul_eq_zero.mp h1').resolve_left h2pi⟩
  · rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_ofReal_mul_coord _
      (isSmoothRealTorus_torusPartialDeriv i hφ).continuous i F]
    refine (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
      hasSum_integral_partialDeriv_mul_coord (i := i) (j := i) hφ F).unique ?_
    convert hasSum_zero using 1; ext k; obtain ⟨hc, hs⟩ := hf k
    calc ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) : 𝕜) *
          (-(torusSinCoeff (E := ℝ) φ k : 𝕜) * torusCosCoeff F k i +
            (torusCosCoeff (E := ℝ) φ k : 𝕜) * torusSinCoeff F k i)
      _ = -((2 : 𝕜) * Real.pi) * (torusSinCoeff (E := ℝ) φ k : 𝕜) *
            (∑ i : Fin d, (k i : 𝕜) * torusCosCoeff F k i) +
          ((2 : 𝕜) * Real.pi) * (torusCosCoeff (E := ℝ) φ k : 𝕜) *
            (∑ i : Fin d, (k i : 𝕜) * torusSinCoeff F k i) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      _ = 0 := by rw [hc, hs, mul_zero, mul_zero, add_zero]

section
variable (𝕜 d)

/-- `divFreeSubspace 𝕜 d` is closed in `PeriodicVecL2 𝕜 d`. -/
theorem isClosed_divFreeSubspace : IsClosed
    ((divFreeSubspace 𝕜 d : Submodule 𝕜 (PeriodicVecL2 𝕜 d)) : Set (PeriodicVecL2 𝕜 d)) := by
  simp only [divFreeSubspace, Submodule.coe_inf, Submodule.coe_iInf]
  exact (ContinuousLinearMap.isClosed_ker _).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_ker _)

end

/-- Weak periodic potential predicate: `E = ∇u` for some `u ∈ L²(𝕋^d; 𝕜)`. -/
def HasWeakPeriodicPotential (E : PeriodicVecL2 𝕜 d) : Prop :=
  ∃ u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))),
    ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
      ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * u x =
        -∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * E x i

/-- Definitional unfolding of `HasWeakPeriodicPotential`. -/
theorem hasWeakPeriodicPotential_def (E : PeriodicVecL2 𝕜 d) : HasWeakPeriodicPotential E ↔
    ∃ u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))),
      ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
        ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * u x =
          -∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * E x i := by rfl

/-- Any field with a weak periodic potential has zero spatial average. -/
theorem HasWeakPeriodicPotential.vecAvg_eq_zero {E : PeriodicVecL2 𝕜 d}
    (hE : HasWeakPeriodicPotential E) : vecAvg E = 0 := by
  obtain ⟨u, hu⟩ := (hasWeakPeriodicPotential_def E).mp hE; ext i
  have h1 := hu i (fun _ ↦ (1 : ℝ)) (isSmoothRealTorus_const d 1)
  simp only [torusPartialDeriv_const, Pi.zero_apply, RCLike.ofReal_zero, zero_mul, integral_zero,
    RCLike.ofReal_one, one_mul, zero_eq_neg] at h1
  rw [vecAvg_def]; simpa using ((EuclideanSpace.proj i : EuclideanSpace 𝕜 (Fin d) →L[𝕜]
    𝕜).integral_comp_comm ((Lp.memLp E).integrable one_le_two)).symm.trans h1

private theorem exists_lp_with_torusCoeffs (c s : (Fin d → ℤ) → 𝕜)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2) :
    ∃ u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))),
      ∀ k : Fin d → ℤ, torusCosCoeff u k = c k ∧ torusSinCoeff u k = s k := by
  have hpart (T : 𝕜 →L[ℝ] ℝ) (hbd : ∀ z : 𝕜, |T z| ≤ ‖z‖) :
      Summable fun k : Fin d → ℤ ↦ T (c k) ^ 2 + T (s k) ^ 2 :=
    .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ add_le_add
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd _) 2)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd _) 2)) hsum
  have hre := hpart RCLike.reCLM RCLike.abs_re_le_norm
  have him := hpart RCLike.imCLM RCLike.abs_im_le_norm
  let mkU (f g : (Fin d → ℤ) → ℝ) (hfg : Summable fun k ↦ f k ^ 2 + g k ^ 2) :
      Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))) := (toSpanSingleton ℝ (1 : 𝕜)).compLpL 2
    volume (periodicL2ToVolCLE d one_pos (UnitAddTorus.ofRealFourierCoeffs one_pos f g hfg))
  have hmkU (f g : (Fin d → ℤ) → ℝ) (hf : ∀ m, f (-m) = f m) (hg : ∀ m, g (-m) = -g m)
      (hfg : Summable fun k ↦ f k ^ 2 + g k ^ 2) (k : Fin d → ℤ) :
      torusCosCoeff (mkU f g hfg) k = (f k : 𝕜) ∧ torusSinCoeff (mkU f g hfg) k = (g k : 𝕜) := by
    simp only [mkU, torusCosCoeff_compLpL, torusSinCoeff_compLpL, torusCosCoeff_periodicL2ToVolCLE,
      torusSinCoeff_periodicL2ToVolCLE, toSpanSingleton_apply, RCLike.real_smul_eq_coe_mul, mul_one]
    exact ⟨congrArg ((↑) : ℝ → 𝕜) (torusCosCoeff_ofRealFourierCoeffs one_pos f g hf hg hfg k),
      congrArg ((↑) : ℝ → 𝕜) (torusSinCoeff_ofRealFourierCoeffs one_pos f g hf hg hfg k)⟩
  refine ⟨mkU (fun k ↦ RCLike.reCLM (c k)) (fun k ↦ RCLike.reCLM (s k)) hre + (RCLike.I : 𝕜) •
    mkU (fun k ↦ RCLike.imCLM (c k)) (fun k ↦ RCLike.imCLM (s k)) him, fun k ↦ ?_⟩
  obtain ⟨hc1, hs1⟩ := hmkU _ _ (fun m ↦ by rw [hc m]) (fun m ↦ by rw [hs m, map_neg]) hre k
  obtain ⟨hc2, hs2⟩ := hmkU _ _ (fun m ↦ by rw [hc m]) (fun m ↦ by rw [hs m, map_neg]) him k
  rw [torusCosCoeff_add_lp, torusSinCoeff_add_lp, torusCosCoeff_smul_lp, torusSinCoeff_smul_lp,
    hc1, hs1, hc2, hs2]
  simp only [RCLike.reCLM_apply, RCLike.imCLM_apply, smul_eq_mul, mul_comm RCLike.I _]
  exact ⟨RCLike.re_add_im (c k), RCLike.re_add_im (s k)⟩

private def divFreq (a : (Fin d → ℤ) → EuclideanSpace 𝕜 (Fin d)) (k : Fin d → ℤ) : 𝕜 :=
  if hk : k = 0 then 0 else a k (Function.ne_iff.mp hk).choose /
    (2 * Real.pi * (k (Function.ne_iff.mp hk).choose : ℝ) : 𝕜)

private theorem mul_divFreq (a : (Fin d → ℤ) → EuclideanSpace 𝕜 (Fin d)) (ha0 : a 0 = 0)
    (hcurl : ∀ k i j, (k i : 𝕜) * a k j = (k j : 𝕜) * a k i) (k : Fin d → ℤ) (j : Fin d) :
    (2 * Real.pi * (k j : ℝ) : 𝕜) * divFreq a k = a k j := by
  by_cases hk : k = 0
  · subst hk; simp [divFreq, ha0]
  · simp only [divFreq, hk, ↓reduceDIte]
    have hden : (2 * Real.pi * (k (Function.ne_iff.mp hk).choose : ℝ) : 𝕜) ≠ 0 := by
      push_cast; exact mul_ne_zero (mul_ne_zero two_ne_zero (RCLike.ofReal_ne_zero.mpr
        Real.pi_ne_zero)) (Int.cast_ne_zero.mpr (Function.ne_iff.mp hk).choose_spec)
    rw [mul_div_assoc', div_eq_iff hden]; push_cast
    linear_combination (2 * (Real.pi : 𝕜)) * hcurl k j (Function.ne_iff.mp hk).choose

private theorem divFreq_neg (a : (Fin d → ℤ) → EuclideanSpace 𝕜 (Fin d)) (sgn : 𝕜)
    (ha_mul : ∀ k j, (2 * Real.pi * (k j : ℝ) : 𝕜) * divFreq a k = a k j)
    (ha_neg : ∀ k, a (-k) = sgn • a k) (k : Fin d → ℤ) :
    divFreq a (-k) = -sgn * divFreq a k := by
  by_cases hk : k = 0
  · subst hk; simp [divFreq]
  · let i := (Function.ne_iff.mp hk).choose
    have hki : (2 * Real.pi * ((-k) i : ℝ) : 𝕜) ≠ 0 := by
      rw [Pi.neg_apply, Int.cast_neg]; push_cast; exact mul_ne_zero (mul_ne_zero two_ne_zero
        (RCLike.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (Function.ne_iff.mp hk).choose_spec))
    have hL := ha_mul (-k) i
    rw [ha_neg k, PiLp.smul_apply, smul_eq_mul, ← ha_mul k i] at hL
    exact mul_left_cancel₀ hki
      (hL.trans (by simp only [Pi.neg_apply, Int.cast_neg]; push_cast; ring))

private theorem norm_divFreq_le (a : (Fin d → ℤ) → EuclideanSpace 𝕜 (Fin d)) (k : Fin d → ℤ) :
    ‖divFreq a k‖ ≤ (2 * Real.pi)⁻¹ * ‖a k‖ := by
  by_cases hk : k = 0
  · simp only [divFreq, hk, ↓reduceDIte, norm_zero]; positivity
  · have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : (1 : ℝ) ≤ |(k (Function.ne_iff.mp hk).choose : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Function.ne_iff.mp hk).choose_spec
    have hden : 2 * Real.pi ≤ ‖(2 * Real.pi * (k (Function.ne_iff.mp hk).choose : ℝ) : 𝕜)‖ := by
      rw [show (2 * Real.pi * (k (Function.ne_iff.mp hk).choose : ℝ) : 𝕜) =
          ((2 * Real.pi * (k (Function.ne_iff.mp hk).choose : ℝ) : ℝ) : 𝕜) by push_cast; rfl,
        RCLike.norm_ofReal, abs_mul, abs_of_pos h2pi]; nlinarith
    simp only [divFreq, hk, ↓reduceDIte, norm_div]
    exact (div_le_div₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) h2pi hden).trans_eq (by ring)

/-- Characterization of `curlFreeSubspace`: `E ∈ E` iff `E = ∇u` for `u ∈ L²(𝕋^d; 𝕜)`. -/
theorem mem_curlFreeSubspace_iff_hasWeakPeriodicPotential (E : PeriodicVecL2 𝕜 d) :
    E ∈ curlFreeSubspace 𝕜 d ↔ HasWeakPeriodicPotential E := by
  constructor
  · intro hE; obtain ⟨havg, hf⟩ := (mem_curlFreeSubspace_iff_fourier E).mp hE
    let cu := divFreq (fun k ↦ torusSinCoeff E k); let su := divFreq (fun k ↦ -torusCosCoeff E k)
    have hcu := mul_divFreq (fun k ↦ torusSinCoeff E k) (torusSinCoeff_zero _)
      (fun k i j ↦ (hf k i j).2)
    have hsu := mul_divFreq (fun k ↦ -torusCosCoeff E k) (by rw [← vecAvg_eq_torusCosCoeff_zero,
      havg, neg_zero]) fun k i j ↦ by simp only [PiLp.neg_apply]; linear_combination -(hf k i j).1
    have hsum : Summable fun k : Fin d → ℤ ↦ ‖cu k‖ ^ 2 + ‖su k‖ ^ 2 :=
      .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        have hc2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_divFreq_le (fun m ↦ torusSinCoeff E m) k) 2
        have hs2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_divFreq_le (fun m ↦ -torusCosCoeff E m) k) 2
        rw [mul_pow] at hc2; rw [norm_neg, mul_pow] at hs2; linarith)
        ((hasSum_norm_sq_periodicVecL2 E).summable.mul_left ((2 * Real.pi)⁻¹ ^ 2))
    obtain ⟨u, hu⟩ := exists_lp_with_torusCoeffs cu su
      (fun k ↦ (divFreq_neg (fun k ↦ torusSinCoeff E k) (-1) hcu
        (fun m ↦ by rw [torusSinCoeff_neg, neg_one_smul]) k).trans (by simp [cu]))
      (fun k ↦ (divFreq_neg (fun k ↦ -torusCosCoeff E k) 1 hsu
        (fun m ↦ by rw [torusCosCoeff_neg, one_smul]) k).trans (by simp [su])) hsum
    refine ⟨u, fun i φ hφ ↦ ?_⟩
    have hL := hasSum_integral_ofReal_mul_lp (torusPartialDeriv i φ)
      (isSmoothRealTorus_torusPartialDeriv i hφ).continuous u
    refine hL.unique ((hasSum_integral_ofReal_mul_coord φ hφ.continuous i E).neg.congr_fun
      fun k ↦ ?_)
    rw [(hu k).1, (hu k).2, torusCosCoeff_torusPartialDeriv i hφ k,
      torusSinCoeff_torusPartialDeriv i hφ k]
    have hc := hcu k i; have hs := hsu k i
    simp only [PiLp.neg_apply] at hs; push_cast at hc hs ⊢
    linear_combination -(torusSinCoeff (E := ℝ) φ k : 𝕜) * hc +
      (torusCosCoeff (E := ℝ) φ k : 𝕜) * hs
  · rintro hE; rw [mem_curlFreeSubspace_iff]; refine ⟨hE.vecAvg_eq_zero, fun i j φ hφ ↦ ?_⟩
    obtain ⟨u, hu⟩ := (hasWeakPeriodicPotential_def E).mp hE
    have h1 := hu j _ (isSmoothRealTorus_torusPartialDeriv i hφ)
    have h2 := hu i _ (isSmoothRealTorus_torusPartialDeriv j hφ)
    rw [torusPartialDeriv_comm j i hφ] at h1
    rw [integral_sub
      (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hφ).continuous j E)
      (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv j hφ).continuous i E)]
    exact sub_eq_zero.mpr (neg_inj.mp (h1.symm.trans h2))

/-- Characterization of `curlFreeSubspace` as an explicit existential potential statement. -/
theorem mem_curlFreeSubspace_iff_exists_potential (E : PeriodicVecL2 𝕜 d) :
    E ∈ curlFreeSubspace 𝕜 d ↔
      ∃ u : Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))), vecAvg E = 0 ∧
        ∀ (i : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
          ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * u x =
            -∫ x : UnitAddTorus (Fin d), ((φ x : ℝ) : 𝕜) * E x i := by
  rw [mem_curlFreeSubspace_iff_hasWeakPeriodicPotential, hasWeakPeriodicPotential_def]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, HasWeakPeriodicPotential.vecAvg_eq_zero ⟨u, hu⟩, hu⟩,
    fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩

private theorem inner_const_of_vecAvg_eq_zero (v : EuclideanSpace 𝕜 (Fin d))
    {G : PeriodicVecL2 𝕜 d} (hG : vecAvg G = 0) :
    ⟪Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) v, G⟫_𝕜 = 0 := by
  have hae : (fun x ↦ ⟪(Lp.const 2 volume v) x, G x⟫_𝕜) =ᵐ[volume] fun x ↦ ⟪v, G x⟫_𝕜 := by
    filter_upwards [Lp.coeFn_const 2 volume v] with x hx; rw [hx]; rfl
  rw [L2.inner_def, integral_congr_ae hae,
    integral_inner ((Lp.memLp G).integrable one_le_two), ← vecAvg_def, hG, inner_zero_right]

section
variable (𝕜 d)

/-- Orthogonality `U ⊥ E` in `PeriodicVecL2 𝕜 d`. -/
theorem isOrtho_uniform_curlFree :
    (uniformSubspace 𝕜 d).IsOrtho (curlFreeSubspace 𝕜 d) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro U hU E hE; rw [(mem_uniformSubspace_iff U).mp hU]
  exact inner_const_of_vecAvg_eq_zero _ ((mem_curlFreeSubspace_iff E).mp hE).1

/-- Orthogonality `U ⊥ J` in `PeriodicVecL2 𝕜 d`. -/
theorem isOrtho_uniform_divFree :
    (uniformSubspace 𝕜 d).IsOrtho (divFreeSubspace 𝕜 d) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro U hU J hJ; rw [(mem_uniformSubspace_iff U).mp hU]
  exact inner_const_of_vecAvg_eq_zero _ ((mem_divFreeSubspace_iff J).mp hJ).1

/-- Orthogonality `E ⊥ J` in `PeriodicVecL2 𝕜 d`. -/
theorem isOrtho_curlFree_divFree :
    (curlFreeSubspace 𝕜 d).IsOrtho (divFreeSubspace 𝕜 d) := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro E hE J hJ
  obtain ⟨hE0, hEf⟩ := (mem_curlFreeSubspace_iff_fourier E).mp hE
  obtain ⟨_, hJf⟩ := (mem_divFreeSubspace_iff_fourier J).mp hJ
  refine (hasSum_inner_periodicVecL2 E J).unique (hasSum_zero.congr_fun fun k ↦ ?_)
  by_cases hk : k = 0
  · subst hk; simp [show torusCosCoeff E 0 = 0 by rw [← vecAvg_eq_torusCosCoeff_zero, hE0]]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
    have hki : (k i₀ : 𝕜) ≠ 0 := Int.cast_ne_zero.mpr hi₀
    have hpart (a b : EuclideanSpace 𝕜 (Fin d)) (ha : ∀ i j, (k i : 𝕜) * a j = (k j : 𝕜) * a i)
        (hb : ∑ j : Fin d, (k j : 𝕜) * b j = 0) : ⟪a, b⟫_𝕜 = 0 := by
      have haj (j : Fin d) : a j = (k j : 𝕜) * (a i₀ / k i₀) := by
        rw [mul_div_assoc', eq_div_iff hki, mul_comm]; exact (ha j i₀).symm
      calc ⟪a, b⟫_𝕜 = ∑ j : Fin d, ⟪a j, b j⟫_𝕜 := PiLp.inner_apply a b
        _ = (starRingEnd 𝕜) (a i₀ / k i₀) * ∑ j : Fin d, (k j : 𝕜) * b j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [haj j, RCLike.inner_apply, map_mul, map_intCast]; ring
        _ = 0 := by rw [hb, mul_zero]
    rw [hpart _ _ (fun i j ↦ (hEf k i j).1) (hJf k).1,
      hpart _ _ (fun i j ↦ (hEf k i j).2) (hJf k).2, add_zero]

end

private theorem realTestVec_mem_divFree_of_supported (k : Fin d → ℤ) (hk : k ≠ 0)
    (ψ : UnitAddTorus (Fin d) → ℝ) (hψ : Continuous ψ)
    (hsupp : ∀ m, m ≠ k → m ≠ -k →
      torusCosCoeff (E := ℝ) ψ m = 0 ∧ torusSinCoeff (E := ℝ) ψ m = 0)
    {v : EuclideanSpace 𝕜 (Fin d)} (hv : ∑ i : Fin d, (k i : 𝕜) * v i = 0) :
    realTestVec ψ hψ v ∈ divFreeSubspace 𝕜 d := by
  rw [mem_divFreeSubspace_iff_fourier]
  refine ⟨by rw [vecAvg_eq_torusCosCoeff_zero, torusCosCoeff_realTestVec,
    (hsupp 0 (ne_comm.mp hk) (ne_comm.mp (neg_ne_zero.mpr hk))).1, zero_smul], fun m ↦ ?_⟩
  rw [torusCosCoeff_realTestVec, torusSinCoeff_realTestVec]
  have hsmul (a : ℝ) (hkv : ∑ i : Fin d, (m i : 𝕜) * v i = 0) :
      ∑ i : Fin d, (m i : 𝕜) * ((a • v) i) = 0 := by
    simp_rw [PiLp.smul_apply, RCLike.real_smul_eq_coe_mul]
    rw [show ∑ i : Fin d, (m i : 𝕜) * ((a : 𝕜) * v i) =
      (a : 𝕜) * ∑ i : Fin d, (m i : 𝕜) * v i from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hkv, mul_zero]
  by_cases hmk : m = k
  · subst hmk; exact ⟨hsmul _ hv, hsmul _ hv⟩
  · by_cases hmnk : m = -k
    · subst hmnk
      have hv' : ∑ i : Fin d, ((-k) i : 𝕜) * v i = 0 := by
        simpa only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
          using hv
      exact ⟨hsmul _ hv', hsmul _ hv'⟩
    · obtain ⟨hc, hs⟩ := hsupp m hmk hmnk; simp [hc, hs]

private theorem realTestVec_k_mem_curlFree (k : Fin d → ℤ)
    (ψ : UnitAddTorus (Fin d) → ℝ) (hψ : Continuous ψ)
    (hsupp : ∀ m, m ≠ k → m ≠ -k →
      torusCosCoeff (E := ℝ) ψ m = 0 ∧ torusSinCoeff (E := ℝ) ψ m = 0) :
    realTestVec ψ hψ (WithLp.toLp 2 fun i : Fin d ↦ (k i : 𝕜)) ∈ curlFreeSubspace 𝕜 d := by
  rw [mem_curlFreeSubspace_iff_fourier]; refine ⟨?_, fun m i j ↦ ?_⟩
  · rw [vecAvg_eq_torusCosCoeff_zero, torusCosCoeff_realTestVec]
    by_cases hk : k = 0
    · subst hk; ext i; simp
    · rw [(hsupp 0 (ne_comm.mp hk) (ne_comm.mp (neg_ne_zero.mpr hk))).1, zero_smul]
  · rw [torusCosCoeff_realTestVec, torusSinCoeff_realTestVec]
    by_cases hmk : m = k
    · subst hmk; simp only [PiLp.smul_apply, RCLike.real_smul_eq_coe_mul]; exact ⟨by ring, by ring⟩
    · by_cases hmnk : m = -k
      · subst hmnk; simp only [PiLp.smul_apply, RCLike.real_smul_eq_coe_mul, Pi.neg_apply,
          Int.cast_neg]; exact ⟨by ring, by ring⟩
      · obtain ⟨hc, hs⟩ := hsupp m hmk hmnk; simp [hc, hs]

private theorem coeff_eq_zero_of_inner_realTestVec {ψ : UnitAddTorus (Fin d) → ℝ}
    (hψ : Continuous ψ) (hbd : ∀ x, |ψ x| ≤ 1) {F : PeriodicVecL2 𝕜 d}
    {v : EuclideanSpace 𝕜 (Fin d)} (hv : v = ∫ x : UnitAddTorus (Fin d), ψ x • F x)
    (hperp : ⟪realTestVec ψ hψ v, F⟫_𝕜 = 0) : v = 0 := by
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ ψ x • F x) :=
    ((Lp.memLp F).integrable one_le_two).bdd_smul 1 hψ.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)
  refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
  calc ⟪v, v⟫_𝕜 = (innerSL 𝕜 v) (∫ x, ψ x • F x) := by rw [hv]; rfl
    _ = ∫ x, (innerSL 𝕜 v) (ψ x • F x) := ((innerSL 𝕜 v).integral_comp_comm hint).symm
    _ = ∫ x, ((ψ x : ℝ) : 𝕜) * ⟪v, F x⟫_𝕜 := integral_congr_ae (.of_forall fun x ↦ by
          simp only [innerSL_apply_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right])
    _ = 0 := by rwa [inner_realTestVec] at hperp

section
variable (𝕜 d)

/-- Completeness of the Hodge decomposition: `(U ⊔ E ⊔ J)ᗮ = ⊥`. -/
theorem orthogonal_sup_three_hodge_eq_bot :
    (uniformSubspace 𝕜 d ⊔ curlFreeSubspace 𝕜 d ⊔ divFreeSubspace 𝕜 d)ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro F hF; rw [Submodule.mem_orthogonal] at hF
  have havg0 : vecAvg F = 0 := by
    have hconst := hF _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      ((mem_uniformSubspace_iff_exists_const _).mpr ⟨vecAvg F, rfl⟩)))
    have hae : (fun x ↦ ⟪(Lp.const 2 volume (vecAvg F)) x, F x⟫_𝕜) =ᵐ[volume]
        fun x ↦ ⟪vecAvg F, F x⟫_𝕜 := by
      filter_upwards [Lp.coeFn_const 2 volume (vecAvg F)] with x hx; rw [hx]; rfl
    rwa [L2.inner_def, integral_congr_ae hae,
      integral_inner ((Lp.memLp F).integrable one_le_two), ← vecAvg_def, inner_self_eq_zero]
      at hconst
  have hdiv (k : Fin d → ℤ) : (∑ i : Fin d, (k i : 𝕜) * torusCosCoeff F k i = 0) ∧
      (∑ i : Fin d, (k i : 𝕜) * torusSinCoeff F k i = 0) := by
    let kv : EuclideanSpace 𝕜 (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ (k i : 𝕜)
    have hid (ψ : UnitAddTorus (Fin d) → ℝ) :
        (fun x : UnitAddTorus (Fin d) ↦ ((ψ x : ℝ) : 𝕜) * ⟪kv, F x⟫_𝕜) =
          fun x ↦ ∑ i : Fin d, (k i : 𝕜) * (((ψ x : ℝ) : 𝕜) * F x i) := funext fun x ↦ by
      simp only [PiLp.inner_apply, kv, RCLike.inner_apply, map_intCast]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hc := hF _ (Submodule.mem_sup_left (Submodule.mem_sup_right (realTestVec_k_mem_curlFree k
      (cosTestFn k) (isSmoothRealTorus_cosTestFn k).continuous (mFourierCoeff_cosTestFn_ne k))))
    have hs := hF _ (Submodule.mem_sup_left (Submodule.mem_sup_right (realTestVec_k_mem_curlFree k
      (sinTestFn k) (isSmoothRealTorus_sinTestFn k).continuous (mFourierCoeff_sinTestFn_ne k))))
    rw [inner_realTestVec, hid, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_ofReal_mul_coord _ (isSmoothRealTorus_cosTestFn k).continuous i F).const_mul _]
      at hc
    rw [inner_realTestVec, hid, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_ofReal_mul_coord _ (isSmoothRealTorus_sinTestFn k).continuous i F).const_mul _]
      at hs
    simp_rw [integral_const_mul, integral_cosTestFn_coord] at hc
    simp_rw [integral_const_mul, integral_sinTestFn_coord] at hs
    exact ⟨hc, hs⟩
  have hcos0 (k : Fin d → ℤ) : torusCosCoeff F k = 0 := by
    by_cases hk : k = 0
    · subst hk; rw [← vecAvg_eq_torusCosCoeff_zero, havg0]
    · exact coeff_eq_zero_of_inner_realTestVec (isSmoothRealTorus_cosTestFn k).continuous
        (fun x ↦ (Complex.abs_re_le_norm _).trans (norm_mFourier_le_one _ x)) (torusCosCoeff_def
        _ k) (hF _ (Submodule.mem_sup_right (realTestVec_mem_divFree_of_supported k hk _
          (isSmoothRealTorus_cosTestFn k).continuous (mFourierCoeff_cosTestFn_ne k) (hdiv k).1)))
  have hsin0 (k : Fin d → ℤ) : torusSinCoeff F k = 0 := by
    by_cases hk : k = 0
    · subst hk; exact torusSinCoeff_zero _
    · exact coeff_eq_zero_of_inner_realTestVec (isSmoothRealTorus_sinTestFn k).continuous
        (fun x ↦ (Complex.abs_im_le_norm _).trans (norm_mFourier_le_one _ x)) (torusSinCoeff_def
        _ k) (hF _ (Submodule.mem_sup_right (realTestVec_mem_divFree_of_supported k hk _
          (isSmoothRealTorus_sinTestFn k).continuous (mFourierCoeff_sinTestFn_ne k) (hdiv k).2)))
  rw [Submodule.mem_bot]
  exact eq_of_periodicVecCoeff_eq (fun k ↦ (hcos0 k).trans (by simp [torusCosCoeff_def]))
    (fun k ↦ (hsin0 k).trans (by simp [torusSinCoeff_def]))

/-- Periodic Hodge orthogonal triple decomposition `[L^2_#(Ω)]^d = U ⊕⊥ E ⊕⊥ J`. -/
def periodicHodgeTriple :
    OrthogonalTriple 𝕜 (PeriodicVecL2 𝕜 d) where
  U := uniformSubspace 𝕜 d; E := curlFreeSubspace 𝕜 d; J := divFreeSubspace 𝕜 d
  isClosedU := isClosed_uniformSubspace 𝕜 d; isClosedE := isClosed_curlFreeSubspace 𝕜 d
  isClosedJ := isClosed_divFreeSubspace 𝕜 d
  orthoUE := isOrtho_uniform_curlFree 𝕜 d; orthoUJ := isOrtho_uniform_divFree 𝕜 d
  orthoEJ := isOrtho_curlFree_divFree 𝕜 d
  sup_eq_top := by
    have : CompleteSpace (uniformSubspace 𝕜 d) := (isClosed_uniformSubspace 𝕜 d).completeSpace_coe
    have : CompleteSpace (curlFreeSubspace 𝕜 d) :=
      (isClosed_curlFreeSubspace 𝕜 d).completeSpace_coe
    have : CompleteSpace (divFreeSubspace 𝕜 d) := (isClosed_divFreeSubspace 𝕜 d).completeSpace_coe
    exact (Submodule.orthogonal_sup_three_eq_bot_iff
      (isOrtho_uniform_curlFree 𝕜 d) (isOrtho_uniform_divFree 𝕜 d)
      (isOrtho_curlFree_divFree 𝕜 d)).mp (orthogonal_sup_three_hodge_eq_bot 𝕜 d)

/-- `U` component of `periodicHodgeTriple`. -/
@[simp, grind =] theorem periodicHodgeTriple_U :
    (periodicHodgeTriple 𝕜 d).U = uniformSubspace 𝕜 d := by rfl

/-- `E` component of `periodicHodgeTriple`. -/
@[simp, grind =] theorem periodicHodgeTriple_E :
    (periodicHodgeTriple 𝕜 d).E = curlFreeSubspace 𝕜 d := by rfl

/-- `J` component of `periodicHodgeTriple`. -/
@[simp, grind =] theorem periodicHodgeTriple_J :
    (periodicHodgeTriple 𝕜 d).J = divFreeSubspace 𝕜 d := by rfl

end

/-- Orthogonal projection `Γ₀` onto `U` acts as unit-cell spatial averaging. -/
theorem projU_eq_const_vecAvg (F : PeriodicVecL2 𝕜 d) :
    (periodicHodgeTriple 𝕜 d).projU F = Lp.const 2 volume (vecAvg F) := by
  rw [OrthogonalTriple.projU_def]
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := (periodicHodgeTriple 𝕜 d).U)
    ((mem_uniformSubspace_iff_exists_const _).mpr ⟨vecAvg F, rfl⟩) fun u hu ↦ ?_
  rw [periodicHodgeTriple_U, mem_uniformSubspace_iff] at hu; rw [hu]
  exact inner_const_of_vecAvg_eq_zero (vecAvg u) (by
    rw [← vecAvgCLM_apply, map_sub, vecAvgCLM_apply, vecAvgCLM_apply, vecAvg_const, sub_self])

section
variable (𝕜 d)

/-- `Γ₀² = Γ₀` for the unit-cell averaging projection. -/
theorem projU_idem :
    (periodicHodgeTriple 𝕜 d).projU ∘L (periodicHodgeTriple 𝕜 d).projU =
      (periodicHodgeTriple 𝕜 d).projU := by ext F; simp [projU_eq_const_vecAvg, vecAvg_const]

/-- `Γ₀` is self-adjoint (`Γ₀^* = Γ₀`). -/
theorem projU_isSelfAdjoint :
    IsSelfAdjoint (periodicHodgeTriple 𝕜 d).projU := by
  rw [OrthogonalTriple.projU_def]; exact isSelfAdjoint_starProjection _

end

private theorem integral_partialDeriv_mul_const (v : EuclideanSpace 𝕜 (Fin d)) (i j : Fin d)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothRealTorus d φ) :
    ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) *
        (Lp.const 2 volume v) x j = 0 := by
  have hae : (fun x ↦ ((torusPartialDeriv i φ x : ℝ) : 𝕜) * (Lp.const 2 volume v) x j) =ᵐ[volume]
      fun x ↦ ((torusPartialDeriv i φ x : ℝ) : 𝕜) * v j := by
    filter_upwards [Lp.coeFn_const 2 volume v] with x hx; rw [hx]; rfl
  rw [integral_congr_ae hae, integral_mul_const, integral_torusPartialDeriv i hφ, zero_mul]

private theorem curlCLM_const (v : EuclideanSpace 𝕜 (Fin d)) (i j : Fin d)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothRealTorus d φ) :
    curlCLM (𝕜 := 𝕜) i j φ hφ (Lp.const 2 volume v) = 0 := by
  rw [curlCLM_apply, integral_sub
    (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hφ).continuous j _)
    (integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv j hφ).continuous i _),
    integral_partialDeriv_mul_const v i j hφ, integral_partialDeriv_mul_const v j i hφ, sub_self]

/-- Characterization of `U ⊕⊥ E`: periodic fields with weak curl zero. -/
theorem mem_uniform_sup_curlFree_iff (F : PeriodicVecL2 𝕜 d) :
    F ∈ (periodicHodgeTriple 𝕜 d).U ⊔ (periodicHodgeTriple 𝕜 d).E ↔
      ∀ (i j : Fin d) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
        ∫ x : UnitAddTorus (Fin d), ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x j -
          ((torusPartialDeriv j φ x : ℝ) : 𝕜) * F x i = 0 := by
  simp only [periodicHodgeTriple_U, periodicHodgeTriple_E]; constructor
  · intro h i j φ hφ; obtain ⟨u, hu, e, he, rfl⟩ := Submodule.mem_sup.mp h
    rw [mem_uniformSubspace_iff] at hu; rw [← curlCLM_apply i j φ hφ, map_add, hu, curlCLM_const,
      curlCLM_apply, ((mem_curlFreeSubspace_iff e).mp he).2 i j φ hφ, zero_add]
  · intro hF; rw [← add_sub_cancel (Lp.const 2 volume (vecAvg F)) F]
    refine Submodule.add_mem_sup ((mem_uniformSubspace_iff_exists_const _).mpr ⟨vecAvg F, rfl⟩) ?_
    rw [mem_curlFreeSubspace_iff]
    refine ⟨by rw [← vecAvgCLM_apply, map_sub, vecAvgCLM_apply, vecAvgCLM_apply, vecAvg_const,
      sub_self], fun i j φ hφ ↦ ?_⟩
    rw [← curlCLM_apply i j φ hφ, map_sub, curlCLM_apply, curlCLM_const, hF i j φ hφ, sub_zero]

private theorem divCLM_const (v : EuclideanSpace 𝕜 (Fin d))
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsSmoothRealTorus d φ) :
    divCLM (𝕜 := 𝕜) φ hφ (Lp.const 2 volume v) = 0 := by
  rw [divCLM_apply, integral_finsetSum Finset.univ fun i _ ↦
    integrable_ofReal_mul_coord _ (isSmoothRealTorus_torusPartialDeriv i hφ).continuous i _]
  exact Finset.sum_eq_zero fun i _ ↦ integral_partialDeriv_mul_const v i i hφ

/-- Characterization of `U ⊕⊥ J`: periodic weakly divergence-free vector fields. -/
theorem mem_uniform_sup_divFree_iff (F : PeriodicVecL2 𝕜 d) :
    F ∈ (periodicHodgeTriple 𝕜 d).U ⊔ (periodicHodgeTriple 𝕜 d).J ↔
      ∀ (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothRealTorus d φ →
        ∫ x : UnitAddTorus (Fin d),
          ∑ i : Fin d, ((torusPartialDeriv i φ x : ℝ) : 𝕜) * F x i = 0 := by
  simp only [periodicHodgeTriple_U, periodicHodgeTriple_J]; constructor
  · intro h φ hφ; obtain ⟨u, hu, j, hj, rfl⟩ := Submodule.mem_sup.mp h
    rw [mem_uniformSubspace_iff] at hu; rw [← divCLM_apply φ hφ, map_add, hu, divCLM_const,
      divCLM_apply, ((mem_divFreeSubspace_iff j).mp hj).2 φ hφ, zero_add]
  · intro hF; rw [← add_sub_cancel (Lp.const 2 volume (vecAvg F)) F]
    refine Submodule.add_mem_sup ((mem_uniformSubspace_iff_exists_const _).mpr ⟨vecAvg F, rfl⟩) ?_
    rw [mem_divFreeSubspace_iff]
    refine ⟨by rw [← vecAvgCLM_apply, map_sub, vecAvgCLM_apply, vecAvgCLM_apply, vecAvg_const,
      sub_self], fun φ hφ ↦ ?_⟩
    rw [← divCLM_apply φ hφ, map_sub, divCLM_apply, divCLM_const, hF φ hφ, sub_zero]

end HodgeSubspaces

end Papers.arxiv_2512_09860

end
