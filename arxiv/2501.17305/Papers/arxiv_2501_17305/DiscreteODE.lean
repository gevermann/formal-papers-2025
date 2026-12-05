module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17305.Defs
public import Papers.arxiv_2501_17305.ContinuousPDE
public import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete Vaccination-Age SIRSV ODE Invariance, Equilibria, and PDE Correspondence

Formalizes Section 3 of the SIRSV waning-immunity and periodic re-vaccination paper under
standard Lean axioms: population conservation, inwardness and Lipschitz regularity on
`ODE.boxCube`, global simplex well-posedness via `ODE.existsUnique_simplex_sol_on_Icc`,
disease-free equilibria and basic reproduction numbers, and the constant-efficiency (`ω_k ≡ ω`)
endemic equilibrium reduction and equivalence with the Section 2 continuous PDE-ODE system.

## Main declarations

* `sum_sirsvVectorField_eq_zero`, `sirsv_total_population_const`, `sirsvVectorField_inward`,
  `sirsvVectorField_lipschitzOnWith_boxCube`, `existsUnique_sirsv_simplex_sol`: mass conservation,
  inwardness, Lipschitz regularity, and global simplex well-posedness.
* `sirsvVectorField_dfeZeroVacc`, `dfeZeroVacc_mem_massSimplex`, `sirsvVectorField_dfePosVacc`,
  `dfePosVacc_mem_massSimplex`, `eq_dfePosVacc_of_equilibrium_compI_eq_zero`: zero- and
  positive-vaccination disease-free equilibria and uniqueness.
* `ngm_ratio_eq_basicReproNum`, `basicReproNum_dfeZeroVacc`, `basicReproNum_dfePosVacc`,
  `basicReproNumPosVacc_const`, `basicReproNumPosVaccConst_one`,
  `basicReproNumPosVaccConst_zero`: next-generation matrix formula and limiting cases of `R₀`.
* `discrete_endemic_compR_eq`, `discrete_endemic_compV_eq`, `discrete_endemic_c_bounds`,
  `discrete_endemic_compS_eq`, `discrete_endemic_compV0_balance`,
  `discrete_endemic_total_population_eq`, `discrete_endemic_normalized_balance`,
  `discrete_endemic_endemicQuad_eq_zero`, `exists_discrete_endemic_of_endemicQuad_root`,
  `discrete_iff_continuous_endemic_of_lt`: constant-`ω` endemic equilibrium reduction, converse
  construction, and PDE-ODE equilibrium correspondence.

## Source correspondence

Formalizes Section 3 (`sirbg.tex:214–286`) and the introduction claim (`sirbg.tex:87`) of
`sirbg.tex` (`arXiv:2501.17305v1`):
* Eqs. `(3a)`–`(3e)` (`\label{E:ODEsys-SIRSV}`, `\label{E:S}`–`\label{E:Vk}`,
  `sirbg.tex:220–230`): `sum_sirsvVectorField_eq_zero`, `sirsv_total_population_const`,
  `sirsvVectorField_inward`, `sirsvVectorField_lipschitzOnWith_boxCube`,
  `existsUnique_sirsv_simplex_sol`.
* Disease-free equilibria (`sirbg.tex:235`): `sirsvVectorField_dfeZeroVacc`,
  `dfeZeroVacc_mem_massSimplex`, `sirsvVectorField_dfePosVacc`, `dfePosVacc_mem_massSimplex`,
  `eq_dfePosVacc_of_equilibrium_compI_eq_zero`.
* Basic reproduction number (`sirbg.tex:237–247`): `ngm_ratio_eq_basicReproNum`,
  `basicReproNum_dfeZeroVacc`, `basicReproNum_dfePosVacc`, `basicReproNumPosVacc_const`,
  `basicReproNumPosVaccConst_one`, `basicReproNumPosVaccConst_zero`.
* Constant-`ω` discrete endemic equilibria and PDE-ODE correspondence (`sirbg.tex:87, 249–285`):
  `discrete_endemic_compR_eq` through `discrete_iff_continuous_endemic_of_lt`.

## Formalization Notes

* `sirbg.tex:235`: The source prints `$V_k^0 = 0$ for all $k = 0, \dots, P$` for `ν = 0`, whereas
  the vaccinated compartments are indexed by `$k = 0, \dots, P - 1$` (`sirbg.tex:229, 235`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2501_17305

/-! ## Private Index, Coordinate, and Algebraic Helpers -/

@[elab_as_elim]
private lemma sirsv_cases {P : ℕ} {motive : Fin 3 ⊕ Fin P → Prop}
    (hS : motive (Sum.inl 0)) (hI : motive (Sum.inl 1)) (hR : motive (Sum.inl 2))
    (hV : ∀ k, motive (Sum.inr k)) (j : Fin 3 ⊕ Fin P) : motive j := by
  rcases j with i | k
  · fin_cases i
    · exact hS
    · exact hI
    · exact hR
  · exact hV k

private lemma compS_zero {P : ℕ} : compS (0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) = 0 := by
  rw [compS_def]; rfl

private lemma compI_zero {P : ℕ} : compI (0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) = 0 := by
  rw [compI_def]; rfl

private lemma compR_zero {P : ℕ} : compR (0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) = 0 := by
  rw [compR_def]; rfl

private lemma compV_zero {P : ℕ} (k : Fin P) :
    compV (0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) k = 0 := by
  rw [compV_def]; rfl

private lemma sum_sirsv_eq {P : ℕ} (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    (∑ j : Fin 3 ⊕ Fin P, Z j) = compS Z + compI Z + compR Z + ∑ k : Fin P, compV Z k := by
  rw [sum_univ_sirsv, compS_def, compI_def, compR_def]; simp only [compV_def]

private lemma fin_zero_sub_one_val (P : ℕ) [NeZero P] :
    ((0 - 1 : Fin P) : ℕ) = P - 1 := by
  have hP : 0 < P := NeZero.pos P
  let a : Fin P := ⟨P - 1, Nat.sub_lt hP zero_lt_one⟩
  have ha : a + 1 = 0 := by
    apply Fin.ext; change (P - 1 + (1 : Fin P).val) % P = 0
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP) with rfl | hP1
    · simp
    · rw [show (1 : Fin P).val = 1 from Nat.mod_eq_of_lt hP1, Nat.sub_add_cancel hP, Nat.mod_self]
  rw [(eq_sub_of_add_eq ha).symm]

private lemma fin_sub_one_val_of_ne_zero {P : ℕ} [NeZero P] {k : Fin P} (hk : k ≠ 0) :
    ((k - 1 : Fin P) : ℕ) = (k : ℕ) - 1 := by
  have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
  have hP1 : 1 < P := lt_of_le_of_lt hk_pos k.isLt
  let b : Fin P := ⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  have hb : b + 1 = k := by
    apply Fin.ext; change ((k : ℕ) - 1 + (1 : Fin P).val) % P = (k : ℕ)
    rw [show (1 : Fin P).val = 1 from Nat.mod_eq_of_lt hP1,
      Nat.sub_add_cancel hk_pos, Nat.mod_eq_of_lt k.isLt]
  rw [(eq_sub_of_add_eq hb).symm]

private lemma sum_fin_pow_eq {P : ℕ} {c : ℝ} (hc : c ≠ 1) :
    ∑ k : Fin P, c ^ (k : ℕ) = (1 - c ^ P) / (1 - c) := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ c ^ n), geom_sum_eq hc]
  have h1 : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have h2 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  field_simp; ring

private lemma endemicQuad_eq_mul_discrete_balance {R₀ lam δ ω z : ℝ}
    (hR₀ : R₀ ≠ 0) (hδ : 1 + δ ≠ 0) (hω : 1 - ω ≠ 0) (hlam : lam + z ≠ 0) :
    endemicQuad R₀ lam δ ω z =
      ((lam + z) / (1 + δ)) *
        ((lam + (1 - ω) * z) / (R₀ * (1 - ω) * (lam + z)) + (1 + δ) * z - 1) := by
  rw [endemicQuad_def]; field_simp; ring

/-! ## 1. Population Conservation and Global Simplex Well-Posedness -/

/-- The coordinate sum of the discrete-age SIRSV vector field vanishes identically. -/
theorem sum_sirsvVectorField_eq_zero (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ∑ j : Fin 3 ⊕ Fin P, sirsvVectorField P α β γ ν N ω Z j = 0 := by
  rw [sirsvVectorField_def, sum_mkSIRSVState]
  have hshift :
      ∑ k : Fin P, (1 - β * (1 - ω (k - 1)) * (compI Z / N)) * compV Z (k - 1) =
        ∑ k : Fin P, (1 - β * (1 - ω k) * (compI Z / N)) * compV Z k :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin P))
      (fun k ↦ (1 - β * (1 - ω k) * (compI Z / N)) * compV Z k)
  have hsumV :
      ∑ k : Fin P,
          ((1 - β * (1 - ω (k - 1)) * (compI Z / N)) * compV Z (k - 1) - compV Z k +
            if k = 0 then ν * compS Z else 0) =
        -(β * (compI Z / N) * ∑ k : Fin P, (1 - ω k) * compV Z k) + ν * compS Z := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift]
    have hite : (∑ k : Fin P, if k = 0 then ν * compS Z else 0) = ν * compS Z := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hterm (k : Fin P) :
        (1 - β * (1 - ω k) * (compI Z / N)) * compV Z k =
          compV Z k - β * (compI Z / N) * ((1 - ω k) * compV Z k) := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hite]; ring
  rw [hsumV]; ring

/-- Any continuous solution of the discrete-age SIRSV ODE on `[a, b]` conserves total
population. -/
theorem sirsv_total_population_const {P : ℕ} [NeZero P] {α β γ ν N a b : ℝ} {ω : Fin P → ℝ}
    {Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hZ_cont : ContinuousOn Z (Set.Icc a b))
    (hZ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt Z (sirsvVectorField P α β γ ν N ω (Z t)) t) :
    ∀ t ∈ Set.Icc a b, ∑ j, Z t j = ∑ j, Z a j :=
  ODE.sum_eq_const_of_sum_deriv_eq_zero hZ_cont hZ_deriv
    (fun t _ ↦ sum_sirsvVectorField_eq_zero P α β γ ν N ω (Z t))

/-- The discrete-age SIRSV vector field points inward on every zero face of the hypercube
`ODE.boxCube (Fin 3 ⊕ Fin P) 0 N`. -/
theorem sirsvVectorField_inward {P : ℕ} [NeZero P] {α β γ ν N : ℝ} {ω : Fin P → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hN : 0 < N)
    (hω : ∀ k, 0 ≤ ω k ∧ ω k ≤ 1) (hβω : ∀ k, β * (1 - ω k) ≤ 1)
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hZ : Z ∈ ODE.boxCube (Fin 3 ⊕ Fin P) 0 N)
    {j : Fin 3 ⊕ Fin P} (hj : Z j = 0) :
    0 ≤ sirsvVectorField P α β γ ν N ω Z j := by
  have hbox := ODE.mem_boxCube_iff.mp hZ
  have hS0 : 0 ≤ compS Z := by rw [compS_def]; exact (hbox (Sum.inl 0)).1
  have hI0 : 0 ≤ compI Z := by rw [compI_def]; exact (hbox (Sum.inl 1)).1
  have hIN : compI Z ≤ N := by rw [compI_def]; exact (hbox (Sum.inl 1)).2
  have hR0 : 0 ≤ compR Z := by rw [compR_def]; exact (hbox (Sum.inl 2)).1
  have hV0 (k : Fin P) : 0 ≤ compV Z k := by rw [compV_def]; exact (hbox (Sum.inr k)).1
  induction j using sirsv_cases with
  | hS =>
    rw [← compS_def] at hj ⊢; rw [compS_sirsvVectorField, hj]
    simp only [mul_zero, zero_mul, sub_zero, zero_add]; exact mul_nonneg hα hR0
  | hI =>
    rw [← compI_def] at hj ⊢; rw [compI_sirsvVectorField, hj]
    simp only [zero_div, mul_zero, zero_mul, sub_self, le_refl]
  | hR =>
    rw [← compR_def] at hj ⊢; rw [compR_sirsvVectorField, hj]
    simp only [mul_zero, sub_zero]; exact mul_nonneg hγ hI0
  | hV k =>
    rw [← compV_def] at hj ⊢; rw [compV_sirsvVectorField, hj, sub_zero]
    have h1ω : 0 ≤ 1 - ω (k - 1) := sub_nonneg.mpr (hω (k - 1)).2
    have hcoef : 0 ≤ 1 - β * (1 - ω (k - 1)) * (compI Z / N) := by
      have hmul := mul_le_mul_of_nonneg_left ((div_le_one hN).mpr hIN) (mul_nonneg hβ h1ω)
      linarith [hβω (k - 1)]
    refine add_nonneg (mul_nonneg hcoef (hV0 (k - 1))) ?_
    split_ifs
    · exact mul_nonneg hν hS0
    · exact le_rfl

/-- The discrete-age SIRSV vector field is Lipschitz on `ODE.boxCube (Fin 3 ⊕ Fin P) 0 N`. -/
theorem sirsvVectorField_lipschitzOnWith_boxCube (P : ℕ) [NeZero P] (α β γ ν N : ℝ)
    (ω : Fin P → ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (sirsvVectorField P α β γ ν N ω)
      (ODE.boxCube (Fin 3 ⊕ Fin P) 0 N) := by
  have hproj (j : Fin 3 ⊕ Fin P) :
      ContDiff ℝ (1 : ℕ∞) (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ Z j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) →L[ℝ] ℝ).contDiff
  have hcoord : ContDiff ℝ (1 : ℕ∞)
      (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦
        fun j ↦ sirsvVectorField P α β γ ν N ω Z j) := by
    rw [contDiff_pi]; intro j
    induction j using sirsv_cases with
    | hS =>
      simp_rw [← compS_def, compS_sirsvVectorField, compS_def, compI_def, compR_def]
      fun_prop
    | hI =>
      simp_rw [← compI_def, compI_sirsvVectorField, compS_def, compI_def, compV_def]
      fun_prop
    | hR =>
      simp_rw [← compR_def, compR_sirsvVectorField, compI_def, compR_def]
      fun_prop
    | hV k =>
      simp_rw [← compV_def, compV_sirsvVectorField, compS_def, compI_def, compV_def]
      split_ifs <;> fun_prop
  have hcd : ContDiff ℝ (1 : ℕ∞) (sirsvVectorField P α β γ ν N ω) := by
    have heq : sirsvVectorField P α β γ ν N ω =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ⊕ Fin P ↦ ℝ)).symm ∘
          fun Z j ↦ sirsvVectorField P α β γ ν N ω Z j := by
      ext Z j; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ⊕ Fin P ↦ ℝ)).symm.contDiff.comp hcoord
  have hcompact : IsCompact (ODE.boxCube (Fin 3 ⊕ Fin P) 0 N) := by
    refine Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube _ 0 N)
      (isBounded_iff_forall_norm_le.mpr ⟨(Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * max N 0,
        fun Z hZ ↦ ?_⟩)
    have hN0 : 0 ≤ max N 0 := le_max_right N 0
    have hcard1 : (1 : ℝ) ≤ (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(Sum.inl 0 : Fin 3 ⊕ Fin P)⟩
    rw [← sq_le_sq₀ (norm_nonneg Z) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin 3 ⊕ Fin P, Z j ^ 2
        ≤ ∑ _j : Fin 3 ⊕ Fin P, (max N 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj := (ODE.mem_boxCube_iff.mp hZ) j
          exact (sq_le_sq₀ hj.1 hN0).mpr (hj.2.trans (le_max_left N 0))
      _ = (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * (max N 0) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((Fintype.card (Fin 3 ⊕ Fin P) : ℝ) * max N 0) ^ 2 := by
          have : (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) ≤ (Fintype.card (Fin 3 ⊕ Fin P) : ℝ) ^ 2 := by
            nlinarith
          nlinarith [sq_nonneg (max N 0)]
  obtain ⟨C, hC⟩ :=
    hcompact.exists_bound_of_continuousOn (hcd.continuous_fderiv (by simp)).continuousOn
  exact ⟨C.toNNReal, (ODE.convex_boxCube _ 0 N).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun Z _ ↦ (hcd.differentiable (by simp)).differentiableAt)
    (fun Z hZ ↦ by exact_mod_cast (hC Z hZ).trans (Real.le_coe_toNNReal C))⟩

/-- Global existence, uniqueness, and forward invariance in `ODE.massSimplex` on `[a, b]` for the
discrete-age SIRSV ODE system. -/
theorem existsUnique_sirsv_simplex_sol {P : ℕ} [NeZero P] {α β γ ν N a b : ℝ} {ω : Fin P → ℝ}
    (hab : a ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hN : 0 < N)
    (hω : ∀ k, 0 ≤ ω k ∧ ω k ≤ 1) (hβω : ∀ k, β * (1 - ω k) ≤ 1)
    {Z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hZ₀ : Z₀ ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N) :
    ∃ Z : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P),
      ContinuousOn Z (Set.Icc a b) ∧ Z a = Z₀ ∧
      (∀ t ∈ Set.Icc a b, Z t ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N) ∧
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt Z (sirsvVectorField P α β γ ν N ω (Z t)) (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt Z (sirsvVectorField P α β γ ν N ω (Z t)) t) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin P), ContinuousOn Y (Set.Icc a b) → Y a = Z₀ →
        (∀ t ∈ Set.Ioo a b, Y t ∈ ODE.boxCube (Fin 3 ⊕ Fin P) 0 N) →
        (∀ t ∈ Set.Ioo a b, HasDerivAt Y (sirsvVectorField P α β γ ν N ω (Y t)) t) →
        Set.EqOn Y Z (Set.Icc a b) := by
  obtain ⟨L, hL⟩ := sirsvVectorField_lipschitzOnWith_boxCube P α β γ ν N ω
  exact ODE.existsUnique_simplex_sol_on_Icc
    (v := fun _ Z ↦ sirsvVectorField P α β γ ν N ω Z) hab hN.le hZ₀
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hL)
    (fun _ _ Z _ ↦ sum_sirsvVectorField_eq_zero P α β γ ν N ω Z)
    (fun _ _ Z hZ _ hj ↦ sirsvVectorField_inward hα hβ hγ hν hN hω hβω hZ hj)

/-! ## 2. Disease-Free Equilibria and Basic Reproduction Number -/

/-- The zero-vaccination state `dfeZeroVacc P N` is an equilibrium of `sirsvVectorField` when
`ν = 0`. -/
theorem sirsvVectorField_dfeZeroVacc (P : ℕ) [NeZero P] (α β γ N : ℝ) (ω : Fin P → ℝ) :
    sirsvVectorField P α β γ 0 N ω (dfeZeroVacc P N) = 0 := by
  apply sirsvState_ext
  · simp [compS_zero]
  · simp [compI_zero]
  · simp [compR_zero]
  · intro k; simp [compV_zero]

/-- For `0 ≤ N`, the zero-vaccination disease-free equilibrium lies in `ODE.massSimplex`. -/
theorem dfeZeroVacc_mem_massSimplex {P : ℕ} {N : ℝ} (hN : 0 ≤ N) :
    dfeZeroVacc P N ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N := by
  rw [ODE.mem_massSimplex_iff]
  refine ⟨fun j ↦ ?_, by rw [dfeZeroVacc_def, sum_mkSIRSVState]; simp⟩
  rw [dfeZeroVacc_def]
  induction j using sirsv_cases with
  | hS => simp [hN]
  | hI => simp
  | hR => simp
  | hV _ => simp

/-- The positive-vaccination state `dfePosVacc P N` is an equilibrium of `sirsvVectorField`. -/
theorem sirsvVectorField_dfePosVacc (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ) :
    sirsvVectorField P α β γ ν N ω (dfePosVacc P N) = 0 := by
  apply sirsvState_ext
  · simp [compS_zero]
  · simp [compI_zero]
  · simp [compR_zero]
  · intro k; simp [compV_zero]

/-- For `0 ≤ N` and `P ≥ 1`, the positive-vaccination disease-free equilibrium lies in
`ODE.massSimplex`. -/
theorem dfePosVacc_mem_massSimplex {P : ℕ} [NeZero P] {N : ℝ} (hN : 0 ≤ N) :
    dfePosVacc P N ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N := by
  rw [ODE.mem_massSimplex_iff]
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [dfePosVacc_def]
    induction j using sirsv_cases with
    | hS => simp
    | hI => simp
    | hR => simp
    | hV _ => simp [div_nonneg hN (Nat.cast_nonneg P)]
  · rw [dfePosVacc_def, sum_mkSIRSVState, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring

/-- Uniqueness of the positive-vaccination disease-free equilibrium: any equilibrium with
`compI Z = 0` and total population `N` under `α ≠ 0` and `ν ≠ 0` equals `dfePosVacc P N`. -/
theorem eq_dfePosVacc_of_equilibrium_compI_eq_zero {P : ℕ} [NeZero P] {α β γ ν N : ℝ}
    {ω : Fin P → ℝ} {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hα : α ≠ 0) (hν : ν ≠ 0)
    (hEq : sirsvVectorField P α β γ ν N ω Z = 0) (hI : compI Z = 0) (hSum : ∑ j, Z j = N) :
    Z = dfePosVacc P N := by
  have hR_eq : compR Z = 0 := by
    have hR := congr_arg compR hEq
    rw [compR_sirsvVectorField, hI, compR_zero] at hR
    simp only [mul_zero, zero_sub, neg_eq_zero] at hR
    exact (mul_eq_zero.mp hR).resolve_left hα
  have hS_eq : compS Z = 0 := by
    have hS := congr_arg compS hEq
    rw [compS_sirsvVectorField, hI, hR_eq, compS_zero] at hS
    simp only [zero_div, mul_zero, zero_sub, add_zero, neg_eq_zero] at hS
    exact (mul_eq_zero.mp hS).resolve_left hν
  have hV_step (k : Fin P) : compV Z k = compV Z (k - 1) := by
    have hVk := congr_arg (fun W ↦ compV W k) hEq
    rw [compV_sirsvVectorField, hI, hS_eq, compV_zero] at hVk
    simp only [zero_div, mul_zero, sub_zero, one_mul, ite_self, add_zero] at hVk
    linarith
  have hV_nat : ∀ n : ℕ, (hn : n < P) → compV Z ⟨n, hn⟩ = compV Z 0 := by
    intro n; induction n with
    | zero => intro hn; rw [show (⟨0, hn⟩ : Fin P) = 0 from Fin.ext rfl]
    | succ n ih =>
      intro hn
      have hk0 : (⟨n + 1, hn⟩ : Fin P) ≠ 0 := fun h ↦ Nat.succ_ne_zero n (congr_arg Fin.val h)
      rw [hV_step ⟨n + 1, hn⟩,
        show (⟨n + 1, hn⟩ : Fin P) - 1 = ⟨n, Nat.lt_of_succ_lt hn⟩ from
          Fin.ext (by rw [fin_sub_one_val_of_ne_zero hk0]; rfl)]
      exact ih (Nat.lt_of_succ_lt hn)
  have hV_const (k : Fin P) : compV Z k = compV Z 0 := hV_nat (k : ℕ) k.isLt
  have hV0_eq : compV Z 0 = N / P := by
    rw [sum_sirsv_eq, hS_eq, hI, hR_eq] at hSum
    rw [Finset.sum_congr rfl fun k _ ↦ hV_const k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hSum
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (NeZero.ne P)) (by linarith)
  apply sirsvState_ext
  · rw [compS_dfePosVacc, hS_eq]
  · rw [compI_dfePosVacc, hI]
  · rw [compR_dfePosVacc, hR_eq]
  · intro k; rw [compV_dfePosVacc, hV_const k, hV0_eq]

/-- Next-generation matrix ratio `F * V⁻¹` equals `basicReproNum` at any state `Z₀`. -/
theorem ngm_ratio_eq_basicReproNum (P : ℕ) (β γ N : ℝ) (ω : Fin P → ℝ)
    (Z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    (β / N * (compS Z₀ + ∑ k : Fin P, (1 - ω k) * compV Z₀ k)) * γ⁻¹ =
      basicReproNum P β γ N ω Z₀ := by
  rw [basicReproNum_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Basic reproduction number at the zero-vaccination DFE equals `β / γ`. -/
theorem basicReproNum_dfeZeroVacc {P : ℕ} {β γ N : ℝ} {ω : Fin P → ℝ} (hN : N ≠ 0) :
    basicReproNum P β γ N ω (dfeZeroVacc P N) = basicReproNumZeroVacc β γ := by
  rw [basicReproNum_def, basicReproNumZeroVacc_def]
  simp only [compS_dfeZeroVacc, compV_dfeZeroVacc, mul_zero, Finset.sum_const_zero, add_zero]
  rw [show β / (γ * N) * N = (β / γ) * (N / N) by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring, div_self hN, mul_one]

/-- Basic reproduction number at the positive-vaccination DFE equals `basicReproNumPosVacc`. -/
theorem basicReproNum_dfePosVacc {P : ℕ} {β γ N : ℝ} {ω : Fin P → ℝ} (hN : N ≠ 0) :
    basicReproNum P β γ N ω (dfePosVacc P N) = basicReproNumPosVacc P β γ ω := by
  rw [basicReproNum_def, basicReproNumPosVacc_def]
  simp only [compS_dfePosVacc, compV_dfePosVacc, zero_add, ← Finset.sum_mul]
  rw [show (β / (γ * N)) * ((∑ k : Fin P, (1 - ω k)) * (N / (P : ℝ))) =
      (β / ((P : ℝ) * γ)) * (∑ k : Fin P, (1 - ω k)) * (N / N) by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring,
    div_self hN, mul_one]

/-- Under constant vaccine efficiency `ω_k ≡ ω`, `basicReproNumPosVacc` simplifies to
`(β / γ) * (1 - ω)`. -/
theorem basicReproNumPosVacc_const {P : ℕ} [NeZero P] (β γ ω : ℝ) :
    basicReproNumPosVacc P β γ (fun _ ↦ ω) = basicReproNumPosVaccConst β γ ω := by
  rw [basicReproNumPosVacc_def, basicReproNumPosVaccConst_def, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [show (β / ((P : ℝ) * γ)) * ((P : ℝ) * (1 - ω)) =
      (β / γ) * (1 - ω) * ((P : ℝ) / (P : ℝ)) by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring, div_self hP, mul_one]

/-- A perfect vaccine (`ω = 1`) yields zero basic reproduction number under positive
vaccination. -/
theorem basicReproNumPosVaccConst_one (β γ : ℝ) :
    basicReproNumPosVaccConst β γ 1 = 0 := by
  rw [basicReproNumPosVaccConst_def]; ring

/-- An ineffective vaccine (`ω = 0`) recovers the classical SIR basic reproduction number
`β / γ`. -/
theorem basicReproNumPosVaccConst_zero (β γ : ℝ) :
    basicReproNumPosVaccConst β γ 0 = basicReproNumZeroVacc β γ := by
  rw [basicReproNumPosVaccConst_def, basicReproNumZeroVacc_def]; ring

/-! ## 3. Discrete ODE Endemic Equilibria and PDE-ODE Correspondence -/

/-- At any discrete-age SIRSV equilibrium with `0 < α`, the recovered compartment satisfies
`R = (γ / α) * I`. -/
theorem discrete_endemic_compR_eq {P : ℕ} [NeZero P] {α β γ ν N : ℝ} {ω : Fin P → ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hα : 0 < α)
    (hEq : sirsvVectorField P α β γ ν N ω Z = 0) :
    compR Z = (γ / α) * compI Z := by
  have hR := congr_arg compR hEq
  rw [compR_sirsvVectorField, compR_zero] at hR
  field_simp; linarith

/-- At a constant-efficiency (`ω_k ≡ ω`) discrete-age SIRSV equilibrium, the vaccinated
compartments form a geometric progression `V_k = c ^ k * V_0` with
`c = 1 - β * (1 - ω) * I / N`. -/
theorem discrete_endemic_compV_eq {P : ℕ} [NeZero P] {α β γ ν N ω : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0) :
    ∀ k : Fin P, compV Z k = (1 - β * (1 - ω) * compI Z / N) ^ (k : ℕ) * compV Z 0 := by
  set c : ℝ := 1 - β * (1 - ω) * compI Z / N
  have hrec : ∀ n : ℕ, (hn : n < P) → compV Z ⟨n, hn⟩ = c ^ n * compV Z 0 := by
    intro n; induction n with
    | zero => intro hn; rw [show (⟨0, hn⟩ : Fin P) = 0 from Fin.ext rfl, pow_zero, one_mul]
    | succ n ih =>
      intro hn
      let k : Fin P := ⟨n + 1, hn⟩
      have hk0 : k ≠ 0 := fun h ↦ Nat.succ_ne_zero n (congr_arg Fin.val h)
      have hk_prev : k - 1 = ⟨n, Nat.lt_of_succ_lt hn⟩ :=
        Fin.ext (by rw [fin_sub_one_val_of_ne_zero hk0]; rfl)
      have hVk := congr_arg (fun W ↦ compV W k) hEq
      rw [compV_sirsvVectorField, compV_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), add_zero] at hVk
      rw [show 1 - β * (1 - ω) * (compI Z / N) = c by dsimp only [c]; ring, hk_prev] at hVk
      have hstep : compV Z k = c * compV Z ⟨n, Nat.lt_of_succ_lt hn⟩ := by linarith
      rw [show (⟨n + 1, hn⟩ : Fin P) = k from rfl, hstep, ih (Nat.lt_of_succ_lt hn), pow_succ']
      ring
  exact fun k ↦ hrec (k : ℕ) k.isLt

/-- The decay factor `c = 1 - β * (1 - ω) * I / N` lies in `(0, 1)` if and only if
`0 < I / N < 1 / ((1 - ω) * β)`. -/
theorem discrete_endemic_c_bounds {P : ℕ} {β N ω : ℝ} {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hβ : 0 < β) (hω : ω < 1) :
    let c := 1 - β * (1 - ω) * compI Z / N
    (0 < c ∧ c < 1) ↔ 0 < compI Z / N ∧ compI Z / N < 1 / ((1 - ω) * β) := by
  have hA : 0 < (1 - ω) * β := mul_pos (sub_pos.mpr hω) hβ
  dsimp only
  rw [show 1 - β * (1 - ω) * compI Z / N = 1 - ((1 - ω) * β) * (compI Z / N) by ring]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨(mul_pos_iff_of_pos_left hA).mp (by linarith), (lt_div_iff₀' hA).mpr (by linarith)⟩
  · rintro ⟨hz0, hz1⟩
    rw [lt_div_iff₀' hA] at hz1
    have hprod : 0 < ((1 - ω) * β) * (compI Z / N) := mul_pos hA hz0
    exact ⟨by linarith, by linarith⟩

/-- At a constant-efficiency (`ω_k ≡ ω`) discrete-age SIRSV equilibrium with `0 < ν`, the
susceptible compartment satisfies `S = (1 / ν) * V_0 * (1 - c ^ P)`. -/
theorem discrete_endemic_compS_eq {P : ℕ} [NeZero P] {α β γ ν N ω : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hν : 0 < ν)
    (hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0) :
    let c := 1 - β * (1 - ω) * compI Z / N
    compS Z = (1 / ν) * compV Z 0 * (1 - c ^ P) := by
  set c : ℝ := 1 - β * (1 - ω) * compI Z / N
  have hV0 := congr_arg (fun W ↦ compV W 0) hEq
  rw [compV_sirsvVectorField, compV_zero] at hV0
  simp only [↓reduceIte] at hV0
  have hprev := discrete_endemic_compV_eq hEq (0 - 1 : Fin P)
  rw [fin_zero_sub_one_val P] at hprev
  rw [show 1 - β * (1 - ω) * (compI Z / N) = c by dsimp only [c]; ring, hprev] at hV0
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos P))] at hV0
  clear_value c; field_simp; linarith

/-- Infection-balance equation for `V_0 * (1 - c ^ P)` at a positive constant-`ω` discrete
endemic equilibrium. -/
theorem discrete_endemic_compV0_balance {P : ℕ} [NeZero P] {α β γ ν N ω : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hβ : 0 < β) (hν : 0 < ν) (hN : 0 < N) (hω : ω < 1)
    (hI : 0 < compI Z) (hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0) :
    let c := 1 - β * (1 - ω) * compI Z / N
    compV Z 0 * (1 - c ^ P) * (1 / ν + (1 - ω) / (1 - c)) = (γ / β) * N := by
  set c : ℝ := 1 - β * (1 - ω) * compI Z / N
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h1c_pos : 0 < 1 - c := by
    rw [show 1 - c = β * (1 - ω) * (compI Z / N) by dsimp only [c]; ring]; positivity
  have hc_ne : c ≠ 1 := fun h ↦ by linarith
  have hI_eq := congr_arg compI hEq
  rw [compI_sirsvVectorField, compI_zero] at hI_eq
  have hsumV : ∑ k : Fin P, (1 - ω) * compV Z k =
      (1 - ω) * ((1 - c ^ P) / (1 - c)) * compV Z 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [discrete_endemic_compV_eq hEq k],
      ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_pow_eq hc_ne]; ring
  have hS_eq : compS Z = (1 / ν) * compV Z 0 * (1 - c ^ P) := discrete_endemic_compS_eq hν hEq
  have hcancel : compI Z * ((β / N) * (compS Z + ∑ k : Fin P, (1 - ω) * compV Z k) - γ) = 0 := by
    calc _ = β * (compI Z / N) * (compS Z + ∑ k : Fin P, (1 - ω) * compV Z k) - γ * compI Z := by
          ring
      _ = 0 := hI_eq
  have hlin : (β / N) * (compS Z + ∑ k : Fin P, (1 - ω) * compV Z k) - γ = 0 :=
    (mul_eq_zero.mp hcancel).resolve_left hI.ne'
  rw [hS_eq, hsumV] at hlin
  clear_value c; field_simp at hlin ⊢; linarith

/-- Total-population decomposition in terms of `V_0 * (1 - c ^ P)` and `I` at a positive
constant-`ω` discrete endemic equilibrium. -/
theorem discrete_endemic_total_population_eq {P : ℕ} [NeZero P] {α β γ ν N ω : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hN : 0 < N)
    (hω : ω < 1) (hI : 0 < compI Z) (hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0)
    (hSum : ∑ j, Z j = N) :
    let c := 1 - β * (1 - ω) * compI Z / N
    N = compV Z 0 * (1 - c ^ P) * (1 / ν + 1 / (1 - c)) + ((α + γ) / α) * compI Z := by
  set c : ℝ := 1 - β * (1 - ω) * compI Z / N
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h1c_pos : 0 < 1 - c := by
    rw [show 1 - c = β * (1 - ω) * (compI Z / N) by dsimp only [c]; ring]; positivity
  have hc_ne : c ≠ 1 := fun h ↦ by linarith
  have hR_eq := discrete_endemic_compR_eq hα hEq
  have hS_eq : compS Z = (1 / ν) * compV Z 0 * (1 - c ^ P) := discrete_endemic_compS_eq hν hEq
  have hsumV : ∑ k : Fin P, compV Z k = ((1 - c ^ P) / (1 - c)) * compV Z 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ discrete_endemic_compV_eq hEq k,
      ← Finset.sum_mul, sum_fin_pow_eq hc_ne]
  rw [sum_sirsv_eq, hS_eq, hR_eq, hsumV] at hSum
  clear_value c; field_simp at hSum ⊢; linarith

/-- Normalized dimensionless balance equation for `z = I / N` at a positive constant-`ω` discrete
endemic equilibrium. -/
theorem discrete_endemic_normalized_balance {P : ℕ} [NeZero P] {α β γ ν N ω : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hN : 0 < N)
    (hω : ω < 1) (hI : 0 < compI Z) (hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0)
    (hSum : ∑ j, Z j = N) :
    let z := compI Z / N
    let R₀ := reproRatio β γ
    let lam := scaledVaccRate ν β
    let δ := recoveryLossRatio γ α
    1 = (lam + (1 - ω) * z) / (R₀ * (1 - ω) * (lam + z)) + (1 + δ) * z := by
  set c : ℝ := 1 - β * (1 - ω) * compI Z / N
  have hbal := discrete_endemic_compV0_balance hβ hν hN hω hI hEq
  have htot := discrete_endemic_total_population_eq hα hβ hν hN hω hI hEq hSum
  dsimp only at hbal htot
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h1c_eq : 1 - c = β * (1 - ω) * (compI Z / N) := by dsimp only [c]; ring
  have h1c_pos : 0 < 1 - c := by rw [h1c_eq]; positivity
  have hden_pos : 0 < 1 / ν + (1 - ω) / (1 - c) := by positivity
  rw [eq_div_of_mul_eq hden_pos.ne' hbal] at htot
  rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def]
  have hden_ne : 1 / ν + (1 - ω) / (β * (1 - ω) * (compI Z / N)) ≠ 0 := h1c_eq ▸ hden_pos.ne'
  have hratio :
      ((γ / β) * N / (1 / ν + (1 - ω) / (1 - c)) * (1 / ν + 1 / (1 - c)) +
        (α + γ) / α * compI Z) / N =
      (ν / β + (1 - ω) * (compI Z / N)) / ((β / γ) * (1 - ω) * (ν / β + compI Z / N)) +
        (1 + γ / α) * (compI Z / N) := by
    rw [h1c_eq]; field_simp; ring
  dsimp only; rw [← hratio, ← htot, div_self hN.ne']

/-- Every positive constant-`ω` discrete-age SIRSV endemic equilibrium with total population `N`
yields a root `z = I / N` of `endemicQuad`. -/
theorem discrete_endemic_endemicQuad_eq_zero {P : ℕ} [NeZero P] {α β γ ν N ω : ℝ}
    {Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hN : 0 < N) (hω : ω < 1) (hI : 0 < compI Z)
    (hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0) (hSum : ∑ j, Z j = N) :
    endemicQuad (reproRatio β γ) (scaledVaccRate ν β) (recoveryLossRatio γ α) ω
      (compI Z / N) = 0 := by
  have hbal := discrete_endemic_normalized_balance hα hβ hν hN hω hI hEq hSum
  dsimp only at hbal
  have hR₀ : reproRatio β γ ≠ 0 := by rw [reproRatio_def]; positivity
  have hδ : 1 + recoveryLossRatio γ α ≠ 0 := by rw [recoveryLossRatio_def]; positivity
  have h1ω : 1 - ω ≠ 0 := (sub_pos.mpr hω).ne'
  have hlam : scaledVaccRate ν β + compI Z / N ≠ 0 := by rw [scaledVaccRate_def]; positivity
  rw [endemicQuad_eq_mul_discrete_balance hR₀ hδ h1ω hlam, ← hbal]; ring

/-- Converse construction: from any root `z ∈ (0, 1 / ((1 - ω) * β))` of `endemicQuad`, construct
a strictly positive constant-`ω` discrete-age SIRSV endemic equilibrium in `ODE.massSimplex` with
`compI Z = z * N`. -/
theorem exists_discrete_endemic_of_endemicQuad_root {P : ℕ} [NeZero P] {α β γ ν N ω z : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hN : 0 < N) (hω : ω < 1)
    (hz : 0 < z) (hz_lt : z < 1 / ((1 - ω) * β))
    (hquad : endemicQuad (reproRatio β γ) (scaledVaccRate ν β)
      (recoveryLossRatio γ α) ω z = 0) :
    ∃ Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P),
      compI Z = z * N ∧
      sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0 ∧
      ∑ j, Z j = N ∧
      (∀ j, 0 < Z j) ∧
      Z ∈ ODE.massSimplex (Fin 3 ⊕ Fin P) N := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  let c : ℝ := 1 - β * (1 - ω) * z
  have hc_pos : 0 < c := by
    have hlt := (lt_div_iff₀' (mul_pos h1ω hβ)).mp hz_lt; dsimp only [c]; linarith
  have hc_lt : c < 1 := by
    have : 0 < β * (1 - ω) * z := by positivity
    dsimp only [c]; linarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have h1cP_pos : 0 < 1 - c ^ P := sub_pos.mpr (pow_lt_one₀ hc_pos.le hc_lt (NeZero.ne P))
  have hden_pos : 0 < 1 / ν + (1 - ω) / (1 - c) := by positivity
  let M : ℝ := (γ / β) * N / (1 / ν + (1 - ω) / (1 - c))
  let I : ℝ := z * N
  let R : ℝ := (γ / α) * I
  let S : ℝ := (1 / ν) * M
  let V₀ : ℝ := M / (1 - c ^ P)
  let V : Fin P → ℝ := fun k ↦ c ^ (k : ℕ) * V₀
  let Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) := mkSIRSVState S I R V
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hI_pos : 0 < I := mul_pos hz hN
  have hV₀_pos : 0 < V₀ := div_pos hM_pos h1cP_pos
  have hpos : ∀ j : Fin 3 ⊕ Fin P, 0 < Z j := by
    intro j
    induction j using sirsv_cases with
    | hS => simpa [Z, S] using mul_pos (one_div_pos.mpr hν) hM_pos
    | hI => simpa [Z] using hI_pos
    | hR => simpa [Z, R] using mul_pos (div_pos hγ hα) hI_pos
    | hV k => simpa [Z, V] using mul_pos (pow_pos hc_pos (k : ℕ)) hV₀_pos
  have h1c_eq : 1 - c = β * (1 - ω) * z := by dsimp only [c]; ring
  have hden_ne : 1 / ν + (1 - ω) / (β * (1 - ω) * z) ≠ 0 := h1c_eq ▸ hden_pos.ne'
  have hsumV : ∑ k : Fin P, V k = M / (1 - c) := by
    dsimp only [V, V₀]; rw [← Finset.sum_mul, sum_fin_pow_eq hc_lt.ne]; field_simp
  have hEq : sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0 := by
    apply sirsvState_ext
    · rw [compS_sirsvVectorField, compS_zero]
      simp only [Z, compS_mkSIRSVState, compI_mkSIRSVState, compR_mkSIRSVState]
      dsimp only [S, M, R, I]; rw [h1c_eq]; field_simp; ring
    · rw [compI_sirsvVectorField, compI_zero]
      simp only [Z, compS_mkSIRSVState, compI_mkSIRSVState, compV_mkSIRSVState]
      rw [← Finset.mul_sum, hsumV]; dsimp only [S, M, I]; field_simp; ring
    · rw [compR_sirsvVectorField, compR_zero]
      simp only [Z, compI_mkSIRSVState, compR_mkSIRSVState]; dsimp only [R]; field_simp; ring
    · intro k
      rw [compV_sirsvVectorField, compV_zero]
      simp only [Z, compS_mkSIRSVState, compI_mkSIRSVState, compV_mkSIRSVState]
      rw [show 1 - β * (1 - ω) * (I / N) = c by dsimp only [I, c]; field_simp]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, V, Fin.val_zero, pow_zero, one_mul]
        rw [fin_zero_sub_one_val P, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos P))]
        dsimp only [S, V₀]; field_simp; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), add_zero]
        dsimp only [V]
        rw [fin_sub_one_val_of_ne_zero hk, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h))),
          sub_self]
  have hSum : ∑ j, Z j = N := by
    have hR₀ : reproRatio β γ ≠ 0 := by rw [reproRatio_def]; positivity
    have hδ : 1 + recoveryLossRatio γ α ≠ 0 := by rw [recoveryLossRatio_def]; positivity
    have hlam : scaledVaccRate ν β + z ≠ 0 := by rw [scaledVaccRate_def]; positivity
    rw [endemicQuad_eq_mul_discrete_balance hR₀ hδ h1ω.ne' hlam] at hquad
    have hbal : (scaledVaccRate ν β + (1 - ω) * z) /
        (reproRatio β γ * (1 - ω) * (scaledVaccRate ν β + z)) +
        (1 + recoveryLossRatio γ α) * z = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left (div_ne_zero hlam hδ))
    rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def] at hbal
    rw [sum_mkSIRSVState, hsumV]
    calc S + I + R + M / (1 - c)
        = N * ((ν / β + (1 - ω) * z) / ((β / γ) * (1 - ω) * (ν / β + z)) +
            (1 + γ / α) * z) := by
          dsimp only [S, I, R, M]; rw [h1c_eq]; field_simp; ring
      _ = N * 1 := by rw [hbal]
      _ = N := mul_one N
  exact ⟨Z, compI_mkSIRSVState S I R V, hEq, hSum, hpos,
    ODE.mem_massSimplex_iff.mpr ⟨fun j ↦ (hpos j).le, hSum⟩⟩

/-- PDE-ODE endemic equilibrium correspondence: for any `z ∈ (0, 1 / ((1 - ω) * β))`, a
constant-`ω` discrete-age SIRSV ODE endemic equilibrium with `I = z * N` and total population `N`
exists if and only if a continuous-age SIRSV PDE endemic equilibrium with `I = z * N` and total
population `N` exists, if and only if `endemicQuad R₀ lam δ ω z = 0`. -/
theorem discrete_iff_continuous_endemic_of_lt {P : ℕ} [NeZero P] {α β γ ν N ω z : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hN : 0 < N) (hω : ω < 1)
    (hz : 0 < z) (hz_lt : z < 1 / ((1 - ω) * β)) :
    ((∃ Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P),
        compI Z = z * N ∧ sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0 ∧
        ∑ j, Z j = N) ↔
      (∃ (S I R : ℝ) (V : ℝ → ℝ),
        I = z * N ∧ IsSIRSVPDEEquilibrium α β γ ν N (P : ℝ) (fun _ ↦ ω) S I R V ∧
        S + I + R + ∫ x in (0 : ℝ)..(P : ℝ), V x = N)) ∧
    ((∃ (S I R : ℝ) (V : ℝ → ℝ),
        I = z * N ∧ IsSIRSVPDEEquilibrium α β γ ν N (P : ℝ) (fun _ ↦ ω) S I R V ∧
        S + I + R + ∫ x in (0 : ℝ)..(P : ℝ), V x = N) ↔
      endemicQuad (reproRatio β γ) (scaledVaccRate ν β) (recoveryLossRatio γ α) ω z = 0) := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hdisc_quad :
      (∃ Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P),
          compI Z = z * N ∧ sirsvVectorField P α β γ ν N (fun _ ↦ ω) Z = 0 ∧
          ∑ j, Z j = N) ↔
        endemicQuad (reproRatio β γ) (scaledVaccRate ν β) (recoveryLossRatio γ α) ω z = 0 := by
    constructor
    · rintro ⟨Z, hI_eq, hEq, hSum⟩
      have hquad := discrete_endemic_endemicQuad_eq_zero hα hβ hγ hν hN hω
        (hI_eq ▸ mul_pos hz hN) hEq hSum
      rwa [hI_eq, mul_div_cancel_right₀ z hN.ne'] at hquad
    · intro hquad
      obtain ⟨Z, hI_eq, hEq, hSum, -, -⟩ :=
        exists_discrete_endemic_of_endemicQuad_root (P := P) hα hβ hγ hν hN hω hz hz_lt hquad
      exact ⟨Z, hI_eq, hEq, hSum⟩
  have hcont_quad :
      (∃ (S I R : ℝ) (V : ℝ → ℝ),
          I = z * N ∧ IsSIRSVPDEEquilibrium α β γ ν N (P : ℝ) (fun _ ↦ ω) S I R V ∧
          S + I + R + ∫ x in (0 : ℝ)..(P : ℝ), V x = N) ↔
        endemicQuad (reproRatio β γ) (scaledVaccRate ν β) (recoveryLossRatio γ α) ω z = 0 := by
    constructor
    · rintro ⟨S, I, R, V, hI_eq, hEq, hTotal⟩
      have hquad := pdeEquilibrium_endemicQuad_eq_zero hα hβ hγ hν hN hω
        (hI_eq ▸ mul_pos hz hN) hEq hTotal
      rwa [hI_eq, mul_div_cancel_right₀ z hN.ne'] at hquad
    · intro hquad
      obtain ⟨S, I, R, V, hI_eq, hEq, -, -, -, -, hTotal⟩ :=
        exists_isSIRSVPDEEquilibrium_of_endemicQuad_eq_zero hα hβ hγ hν hN hP hω hz hquad
      exact ⟨S, I, R, V, hI_eq, hEq, hTotal⟩
  exact ⟨hdisc_quad.trans hcont_quad.symm, hcont_quad⟩

end Papers.arxiv_2501_17305
