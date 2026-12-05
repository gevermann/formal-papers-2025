module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.DyerJimm
public import Papers.arxiv_2509_06036.QuantizationRepresentations
public import Papers.arxiv_2509_06036.QuantizationSpecializations

/-!
# Equivariant Quantizations of Rational Numbers

Formalization of Section 1.2 and Section 3 of Topkara and Uludağ (`arXiv:2509.06036v1`) under
standard Lean axioms: generator characterizations of equivariance for the Morier-Genoud–Ovsienko
representation `Ψ` and the conjugate representations `Ψ^±`, fixed-point obstructions over
`PGL(2, ℤ)`, stabilizer matrix computations at basepoint `1`, the existence and complete
classification of `PSL(2, ℤ)`-equivariant quantization maps (`[x]_q^♯`, `[x]_q^♭`, and their sixth-
root conjugates), polynomial integrality over `ℤ[q]`, and complex specializations at `q = r`
(`r ≠ 0`).

## Main declarations

* `ModularGroup.isEquivariantPair_mgoPSLRep_iff_T_S`,
  `ModularGroup.isEquivariantPair_mgoPSLRep_iff_S_L`,
  `ModularGroup.isEquivariantPair_mgoPSLRep_iff_T_L`,
 * `ModularGroup.isEquivariantPair_mgoPGLRep_iff_V_U_K`,
  `ModularGroup.isEquivariantPair_mgoPGLRep_iff_U_T`: generator characterizations of
  `Ψ`-equivariance on `PSL(2, ℤ)` and `PGL(2, ℤ)`.
* `ModularGroup.quantU_smul_one`, `ModularGroup.quantU_smul_X`,
  `ModularGroup.quantU_smul_ne_self`, `ModularGroup.not_exists_isEquivariantPair_mgoPGLRep`:
  inconsistency at `ψ 1 = 1` and `ψ 1 = q` and global fixed-point obstruction on `PGL(2, ℤ)`.
* `ModularGroup.mgoPSLRep_pslStabOneGen`, `ModularGroup.mgoPSLRep_pslStabOneGen_smul_eq_self_iff`,
  `ModularGroup.mgoQuantSharp`, `ModularGroup.mgoQuantFlat`,
  `ModularGroup.mgoQuantSharp_one_add`, `ModularGroup.mgoQuantSharp_natCast`,
  `ModularGroup.mgoQuantSharp_mem_polynomial_int`,
  `ModularGroup.isEquivariantPair_mgoPSLRep_iff`: Proposition 3.2, quantization recurrence, closed
  form `(1 - q ^ n) / (1 - q)`, `ℙ¹(ℤ[q])` integrality, basepoint equivalences, and classification.
* `ModularGroup.isEquivariantPair_conjPSLRepPlus_iff_T_S`,
  `ModularGroup.isEquivariantPair_conjPSLRepMinus_iff_T_S`,
  `ModularGroup.not_exists_isEquivariantPair_conjPGLRepPlus`,
  `ModularGroup.not_exists_isEquivariantPair_conjPGLRepMinus`,
  `ModularGroup.conjPSLRepPlus_pslStabOneGen`, `ModularGroup.conjPSLRepMinus_pslStabOneGen`,
  `ModularGroup.conjQuantPlusSharp`, `ModularGroup.conjQuantPlusFlat`,
  `ModularGroup.conjQuantMinusSharp`, `ModularGroup.conjQuantMinusFlat`,
  `ModularGroup.isEquivariantPair_conjPSLRepPlus_iff`,
  `ModularGroup.isEquivariantPair_conjPSLRepMinus_iff`: Section 3.2 and Proposition 3.3,
  intertwining with `mgoQuantSharp`/`mgoQuantFlat` via `conjNPlus`/`conjNMinus`, and classification.
* `ModularGroup.mgoSpecQuantSharp`, `ModularGroup.mgoSpecQuantFlat`,
  `ModularGroup.conjSpecQuantPlusSharp`, `ModularGroup.conjSpecQuantPlusFlat`,
  `ModularGroup.conjSpecQuantMinusSharp`, `ModularGroup.conjSpecQuantMinusFlat`: specialized
  `PSL(2, ℤ)`-equivariant quantization maps over `OnePoint ℂ` (`r : ℂ`, `r ≠ 0`).

## Source correspondence

* `arXiv:2509.06036v1`, Section 1.2 (lines 130–143): `mgoQuantSharp`, `mgoQuantSharp_natCast`,
  `mgoQuantSharp_mem_polynomial_int`.
* `arXiv:2509.06036v1`, Section 3.1, Eq. (`\label{MGOequivariance}`, lines 980–1011) and
  Proposition 3.2 (`\label{thm:MGOconsistent}`, lines 1038–1087): generator characterizations,
  `PGL(2, ℤ)` obstruction, stabilizer matrix `[[0, q], [-1, q + 1]]`, `mgoQuantSharp`,
  `mgoQuantFlat`, basepoint equivalences, and classification.
* `arXiv:2509.06036v1`, Section 3.2, Eqs. (`\label{topkaraq}`, `\label{topkarapgl}`,
  lines 1089–1109) and Proposition 3.3 (lines 1110–1145): conjugate generator equations,
  `PGL(2, ℤ)` obstructions, stabilizer matrices `[[-1, 1], [q - ω^{±1}, ω^{±1} + ω^{±2} q]]`,
  and classification of `Ψ^±`-equivariant maps.
* `arXiv:2509.06036v1`, Section 4 (lines 1158–1165): specialized equivariant maps at `q = r`.
-/

public section

open OnePoint MulAction
open Matrix.ProjectiveSpecialLinearGroup (toPGL)
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.MulAction
open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_mul
  mkFinTwo_eq_mkFinTwo_iff mkFinTwo_smul_coe mkFinTwo_smul_infty)
open ModularGroup.QuantAux
open scoped Papers.arxiv_2509_06036.OnePoint Papers.arxiv_2509_06036.ModularGroup

namespace ModularGroup

private lemma isEquivariantPair_iff_closure {G H X Y : Type*} [Group G] [Monoid H]
    [MulAction G X] [MulAction H Y] {s : Set G} (hs : Subgroup.closure s = ⊤)
    (Ψ : G →* H) (f : X → Y) :
    IsEquivariantPair Ψ f ↔ ∀ g ∈ s, ∀ x : X, f (g • x) = Ψ g • f x := by
  refine ⟨fun h g _ x ↦ h.map_smul g x, fun h ↦ ?_⟩
  rw [isEquivariantPair_iff]
  intro g
  have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction h (fun x ↦ by simp) (fun a b _ _ ha hb x ↦ ?_)
    (fun a _ ha x ↦ ?_) hg
  · rw [mul_smul, map_mul, mul_smul, ha, hb]
  · have ha' := ha (a⁻¹ • x)
    rw [smul_inv_smul] at ha'
    have hinv : Ψ a⁻¹ • Ψ a • f (a⁻¹ • x) = Ψ a⁻¹ • f x := congrArg (Ψ a⁻¹ • ·) ha'.symm
    rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hinv

private lemma isEquivariantPair_iff_pair {G H X Y : Type*} [Group G] [Monoid H]
    [MulAction G X] [MulAction H Y] {a b : G} (hs : Subgroup.closure ({a, b} : Set G) = ⊤)
    (Ψ : G →* H) (f : X → Y) :
    IsEquivariantPair Ψ f ↔ (∀ x, f (a • x) = Ψ a • f x) ∧ (∀ x, f (b • x) = Ψ b • f x) := by
  rw [isEquivariantPair_iff_closure hs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

private lemma closure_pslS_pslT : Subgroup.closure ({pslS, pslT} : Set PSL(2, ℤ)) = ⊤ := by
  rw [pslS_def, pslT_def]; exact TauCeti.ModularGroup.closure_coe_S_coe_T

private lemma closure_pslS_pslL : Subgroup.closure ({pslS, pslL} : Set PSL(2, ℤ)) = ⊤ := by
  rw [pslL_eq_pslT_mul_pslS, pslS_def, pslT_def]
  exact TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S

private lemma closure_pslT_pslL : Subgroup.closure ({pslT, pslL} : Set PSL(2, ℤ)) = ⊤ := by
  rw [eq_top_iff, ← closure_pslS_pslT, Subgroup.closure_le]
  let H := Subgroup.closure ({pslT, pslL} : Set PSL(2, ℤ))
  have ht : pslT ∈ H := Subgroup.subset_closure (by simp)
  have hl : pslL ∈ H := Subgroup.subset_closure (by simp)
  have hs : pslS ∈ H := (by rw [pslL_eq_pslT_mul_pslS, ← mul_assoc, inv_mul_cancel, one_mul] :
    pslT⁻¹ * pslL = pslS) ▸ mul_mem (inv_mem ht) hl
  rintro _ (rfl | rfl); exacts [hs, ht]

private lemma pslStabOneGen_eq_pslL_sq_mul_pslT_inv :
    pslStabOneGen = pslL * pslL * pslT⁻¹ := by
  rw [pslStabOneGen_def, pslL_eq_pslT_mul_pslS]; simp only [mul_assoc]

private lemma mgoTAux_inv {F : Type*} [Field F] {q : F} (hq : q ≠ 0) :
    (mgoTAux q hq)⁻¹ = mkFinTwo 1 (-1) 0 q (by simpa using hq.isUnit) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mgoTAux, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring) (by ring) (by ring)

lemma conj_stabOneGen_det {F : Type*} [Field F] {q z : F} (hq : q ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    IsUnit ((-1 : F) * (z + z ^ 2 * q) - 1 * (q - z)) := by
  rw [show (-1 : F) * (z + z ^ 2 * q) - 1 * (q - z) = -z * q by linear_combination -q * hz]
  exact (mul_ne_zero (neg_ne_zero.mpr (cyc_ne_zero hz)) hq).isUnit

private lemma conj_stabOneGen_aux {F : Type*} [Field F] {q z : F} (hq : q ≠ 0)
    (hz : z ^ 2 - z + 1 = 0) :
    conjLAux q z hz * conjLAux q z hz * (mgoTAux q hq)⁻¹ =
      mkFinTwo (-1) 1 (q - z) (z + z ^ 2 * q) (conj_stabOneGen_det hq hz) := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 (cyc_ne_zero hz)
  rw [mgoTAux_inv hq, conjLAux, mkFinTwo_mul, mkFinTwo_mul]
  refine (mkFinTwo_eq_of_scale _ _ (neg_ne_zero.mpr hz2) ?_ ?_ ?_ ?_).symm
  · ring
  · ring
  · linear_combination -(q - z) * hz
  · linear_combination (-q * z ^ 2 - q * z - z) * hz

/-! ### 1. Stabilizer matrices over `RatFunc ℂ` -/

/-- Image of the stabilizer generator `A = T S T S T⁻¹` under `mgoPSLRep`:
`[[0, q], [-1, q + 1]]`. -/
theorem mgoPSLRep_pslStabOneGen :
    mgoPSLRep pslStabOneGen =
      mkFinTwo 0 (RatFunc.X : RatFunc ℂ) (-1) (RatFunc.X + 1)
        (by simpa using RatFunc.X_ne_zero.isUnit) := by
  rw [pslStabOneGen_eq_pslL_sq_mul_pslT_inv, map_mul, map_mul, map_inv, mgoPSLRep_pslL,
    mgoPSLRep_pslT, quantL_def, quantT_def, Matrix.ProjGenLinGroup.mkFinTwo_inv, mkFinTwo_mul,
    mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ (neg_ne_zero.mpr one_ne_zero)
    (by ring) (by ring) (by ring) (by ring)

/-- Image of `pslStabOneGen` under `conjPSLRepPlus`: `[[-1, 1], [q - ω, ω + ω^2 q]]`. -/
theorem conjPSLRepPlus_pslStabOneGen :
    conjPSLRepPlus pslStabOneGen =
      mkFinTwo (-1) 1 ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega)
        (RatFunc.C Complex.sixthRootOmega + RatFunc.C (Complex.sixthRootOmega ^ 2) * RatFunc.X)
        (by
          rw [map_pow]
          exact conj_stabOneGen_det RatFunc.X_ne_zero
            ratFunc_C_sixthRootOmega_sq_sub_add_one) := by
  rw [pslStabOneGen_eq_pslL_sq_mul_pslT_inv, map_mul, map_mul, map_inv, conjPSLRepPlus_pslL,
    conjPSLRepPlus_pslT, quantLPlus_def, quantT_def]
  convert conj_stabOneGen_aux RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one using 2
  · rfl
  · rfl
  · rw [map_pow]

/-- Image of `pslStabOneGen` under `conjPSLRepMinus`: `[[-1, 1], [q - ω⁻¹, ω⁻¹ + ω⁻² q]]`. -/
theorem conjPSLRepMinus_pslStabOneGen :
    conjPSLRepMinus pslStabOneGen =
      mkFinTwo (-1) 1 ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹)
        (RatFunc.C Complex.sixthRootOmega⁻¹ +
          RatFunc.C ((Complex.sixthRootOmega⁻¹) ^ 2) * RatFunc.X)
        (by
          rw [map_pow]
          exact conj_stabOneGen_det RatFunc.X_ne_zero
            ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by
  rw [pslStabOneGen_eq_pslL_sq_mul_pslT_inv, map_mul, map_mul, map_inv, conjPSLRepMinus_pslL,
    conjPSLRepMinus_pslT, quantLMinus_def, quantT_def]
  convert conj_stabOneGen_aux RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one using 2
  · rfl
  · rfl
  · rw [map_pow]

section RatFuncQuant
variable [DecidableEq (RatFunc ℂ)]

/-! ### 2. Generator characterizations and `PGL(2, ℤ)` obstructions -/

/-- A map `ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)` is `mgoPSLRep`-equivariant iff it satisfies
`T`- and `S`-equivariance (`\label{MGOequivariance}`). -/
theorem isEquivariantPair_mgoPSLRep_iff_T_S (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair mgoPSLRep ψ ↔
      (∀ x, ψ (pslT • x) = quantT • ψ x) ∧ (∀ x, ψ (pslS • x) = quantS • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pslS_pslT, mgoPSLRep_pslS, mgoPSLRep_pslT, and_comm]

/-- A map `ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)` is `mgoPSLRep`-equivariant iff it satisfies
`S`- and `L`-equivariance (`\label{MGOequivariance}`). -/
theorem isEquivariantPair_mgoPSLRep_iff_S_L (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair mgoPSLRep ψ ↔
      (∀ x, ψ (pslS • x) = quantS • ψ x) ∧ (∀ x, ψ (pslL • x) = quantL • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pslS_pslL, mgoPSLRep_pslS, mgoPSLRep_pslL]

/-- A map `ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)` is `mgoPSLRep`-equivariant iff it satisfies
`T`- and `L`-equivariance (`\label{MGOequivariance}`). -/
theorem isEquivariantPair_mgoPSLRep_iff_T_L (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair mgoPSLRep ψ ↔
      (∀ x, ψ (pslT • x) = quantT • ψ x) ∧ (∀ x, ψ (pslL • x) = quantL • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pslT_pslL, mgoPSLRep_pslT, mgoPSLRep_pslL]

/-- A map `ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)` is `mgoPGLRep`-equivariant iff it satisfies
`V`-, `U`-, and `K`-equivariance. -/
theorem isEquivariantPair_mgoPGLRep_iff_V_U_K (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair mgoPGLRep ψ ↔
      (∀ x, ψ (pglV • x) = quantV • ψ x) ∧
      (∀ x, ψ (pglU • x) = quantU • ψ x) ∧
      (∀ x, ψ (pglK • x) = quantK • ψ x) := by
  rw [isEquivariantPair_iff_closure closure_pglU_pglV_pglK]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mgoPGLRep_pglU, mgoPGLRep_pglV, mgoPGLRep_pglK]; tauto

/-- A map `ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)` is `mgoPGLRep`-equivariant iff it satisfies
`U`- and `T`-equivariance. -/
theorem isEquivariantPair_mgoPGLRep_iff_U_T (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair mgoPGLRep ψ ↔
      (∀ x, ψ (pglU • x) = quantU • ψ x) ∧ (∀ x, ψ (pglT • x) = quantT • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pglU_pglT, mgoPGLRep_pglU, mgoPGLRep_pglT]

/-- Action of `quantU` on `1 : OnePoint (RatFunc ℂ)` yields `q`, witnessing the inconsistency of
`[1]_q = 1` with `U`-equivariance. -/
@[simp, grind =]
theorem quantU_smul_one :
    quantU • ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) =
      ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  have hden : (RatFunc.X : RatFunc ℂ) * 1 + (1 - RatFunc.X) ≠ 0 := by
    rw [show (RatFunc.X : RatFunc ℂ) * 1 + (1 - RatFunc.X) = 1 by ring]; exact one_ne_zero
  rw [quantU_smul_coe hden, OnePoint.coe_eq_coe,
    show (RatFunc.X : RatFunc ℂ) * 1 + (1 - RatFunc.X) = 1 by ring, div_one]
  ring

/-- Action of `quantU` on `q : OnePoint (RatFunc ℂ)` yields `1`, witnessing the inconsistency of
`[1]_q = q` with `U`-equivariance. -/
@[simp, grind =]
theorem quantU_smul_X :
    quantU • ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) =
      ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  rw [← quantU_smul_one, ← mul_smul, ← sq, quantU_sq, one_smul]

/-- The element `quantU` has no fixed points in `OnePoint (RatFunc ℂ)` because `q ^ 2 - q + 1` is
not a square in `RatFunc ℂ`. -/
theorem quantU_smul_ne_self (y : OnePoint (RatFunc ℂ)) : quantU • y ≠ y := by
  cases y with
  | infty =>
    rw [quantU_def, mkFinTwo_smul_infty, ite_eq_right RatFunc.X_ne_zero]
    exact OnePoint.coe_ne_infty _
  | coe z =>
    by_cases hden : (RatFunc.X : RatFunc ℂ) * z + (1 - RatFunc.X) = 0
    · rw [quantU_def, mkFinTwo_smul_coe, ite_eq_left hden]
      exact (OnePoint.coe_ne_infty _).symm
    · rw [quantU_smul_coe hden, ne_eq, OnePoint.coe_eq_coe, div_eq_iff hden]
      intro hquad
      apply RatFunc.not_isSquare_X_sq_sub_X_add_one
      refine ⟨(RatFunc.X : RatFunc ℂ) * z - (RatFunc.X - 1), ?_⟩
      linear_combination RatFunc.X * hquad

/-- No map `OnePoint ℚ → OnePoint (RatFunc ℂ)` forms an equivariant pair with `mgoPGLRep`. -/
theorem not_exists_isEquivariantPair_mgoPGLRep :
    ¬ ∃ ψ : OnePoint ℚ → OnePoint (RatFunc ℂ), IsEquivariantPair mgoPGLRep ψ :=
  not_exists_isEquivariantPair_of_no_fixedPoint
    (g := pglU) (x₀ := ((1 : ℚ) : OnePoint ℚ)) pglU_smul_one
    (fun y ↦ by rw [mgoPGLRep_pglU]; exact quantU_smul_ne_self y)

/-! ### 3. Proposition 3.2: `mgoQuantSharp`, `mgoQuantFlat`, and classification -/

/-- The fixed points of `mgoPSLRep pslStabOneGen` on `OnePoint (RatFunc ℂ)` are `1` and `q`. -/
theorem mgoPSLRep_pslStabOneGen_smul_eq_self_iff (y : OnePoint (RatFunc ℂ)) :
    mgoPSLRep pslStabOneGen • y = y ↔
      y = ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) ∨
      y = ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  rw [mgoPSLRep_pslStabOneGen]
  cases y with
  | infty =>
    rw [mkFinTwo_smul_infty, ite_eq_right (neg_ne_zero.mpr one_ne_zero)]
    exact ⟨fun h ↦ absurd h (OnePoint.coe_ne_infty _),
      fun h ↦ h.elim (fun h1 ↦ absurd h1.symm (OnePoint.coe_ne_infty _))
        (fun hq ↦ absurd hq.symm (OnePoint.coe_ne_infty _))⟩
  | coe z =>
    rw [mkFinTwo_smul_coe]
    by_cases hden : (-1 : RatFunc ℂ) * z + (RatFunc.X + 1) = 0
    · rw [ite_eq_left hden]
      refine ⟨fun h ↦ absurd h.symm (OnePoint.coe_ne_infty _), fun h ↦ ?_⟩
      rcases h with h1 | hq
      · obtain rfl := OnePoint.coe_injective h1
        exact absurd (by linear_combination hden : (RatFunc.X : RatFunc ℂ) = 0) RatFunc.X_ne_zero
      · obtain rfl := OnePoint.coe_injective hq
        exact absurd (by linear_combination hden : (1 : RatFunc ℂ) = 0) one_ne_zero
    · rw [ite_eq_right hden, OnePoint.coe_eq_coe, div_eq_iff hden]
      constructor
      · intro h
        have hfac : (z - 1) * (z - RatFunc.X) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h1 | hq
        · left; congr 1; exact sub_eq_zero.mp h1
        · right; congr 1; exact sub_eq_zero.mp hq
      · rintro (h1 | hq)
        · obtain rfl := OnePoint.coe_injective h1; ring
        · obtain rfl := OnePoint.coe_injective hq; ring

/-- The sharp Morier-Genoud–Ovsienko quantization map `[x]_q^♯ : OnePoint ℚ → OnePoint (RatFunc ℂ)`
normalized by `[1]_q^♯ = 1`. -/
noncomputable def mgoQuantSharp : OnePoint ℚ → OnePoint (RatFunc ℂ) :=
  inducedEquivariantMap mgoPSLRep ((1 : ℚ) : OnePoint ℚ)
    ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers mgoPSLRep stabilizer_psl2z_one _).mpr
      ((mgoPSLRep_pslStabOneGen_smul_eq_self_iff _).mpr (Or.inl rfl)))

/-- The flat Morier-Genoud–Ovsienko quantization map `[x]_q^♭ : OnePoint ℚ → OnePoint (RatFunc ℂ)`
normalized by `[1]_q^♭ = q`. -/
noncomputable def mgoQuantFlat : OnePoint ℚ → OnePoint (RatFunc ℂ) :=
  inducedEquivariantMap mgoPSLRep ((1 : ℚ) : OnePoint ℚ)
    ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers mgoPSLRep stabilizer_psl2z_one _).mpr
      ((mgoPSLRep_pslStabOneGen_smul_eq_self_iff _).mpr (Or.inr rfl)))

/-- `mgoQuantSharp` forms an equivariant pair with `mgoPSLRep`. -/
theorem isEquivariantPair_mgoQuantSharp : IsEquivariantPair mgoPSLRep mgoQuantSharp :=
  isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `mgoQuantFlat` forms an equivariant pair with `mgoPSLRep`. -/
theorem isEquivariantPair_mgoQuantFlat : IsEquivariantPair mgoPSLRep mgoQuantFlat :=
  isEquivariantPair_inducedEquivariantMap _ _ _ _

@[simp, grind =]
theorem mgoQuantSharp_one :
    mgoQuantSharp ((1 : ℚ) : OnePoint ℚ) = ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem mgoQuantFlat_one :
    mgoQuantFlat ((1 : ℚ) : OnePoint ℚ) = ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem mgoQuantSharp_zero :
    mgoQuantSharp ((0 : ℚ) : OnePoint ℚ) = ((0 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  rw [← pslL_smul_one, isEquivariantPair_mgoQuantSharp.map_smul, mgoPSLRep_pslL,
    mgoQuantSharp_one, quantL_smul_coe one_ne_zero]
  simp

@[simp, grind =]
theorem mgoQuantSharp_infty : mgoQuantSharp (∞ : OnePoint ℚ) = ∞ := by
  conv_lhs => rw [← pslS_smul_zero]
  rw [isEquivariantPair_mgoQuantSharp.map_smul, mgoPSLRep_pslS, mgoQuantSharp_zero,
    quantS_smul_zero]

@[simp, grind =]
theorem mgoQuantFlat_zero :
    mgoQuantFlat ((0 : ℚ) : OnePoint ℚ) =
      ((1 - (RatFunc.X : RatFunc ℂ)⁻¹ : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  rw [← pslL_smul_one, isEquivariantPair_mgoQuantFlat.map_smul, mgoPSLRep_pslL,
    mgoQuantFlat_one, quantL_smul_coe RatFunc.X_ne_zero, one_div]

@[simp, grind =]
theorem mgoQuantFlat_infty :
    mgoQuantFlat (∞ : OnePoint ℚ) =
      ((1 / (1 - (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  have h1X : 1 - (RatFunc.X : RatFunc ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by simpa [eq_comm] using ratFunc_X_ne_C ℂ 1)
  have hXm1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := by intro h; exact h1X (by linear_combination -h)
  have hne : 1 - (RatFunc.X : RatFunc ℂ)⁻¹ ≠ 0 := by
    intro h
    have hmul := congrArg (· * (RatFunc.X : RatFunc ℂ)) h
    rw [sub_mul, one_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, zero_mul] at hmul
    exact h1X (by linear_combination -hmul)
  rw [← pslS_smul_zero, isEquivariantPair_mgoQuantFlat.map_smul, mgoPSLRep_pslS,
    mgoQuantFlat_zero, quantS_smul_coe hne, OnePoint.coe_eq_coe]
  field_simp [RatFunc.X_ne_zero, h1X]
  ring

/-- The two `mgoPSLRep`-equivariant maps `mgoQuantSharp` and `mgoQuantFlat` are distinct. -/
theorem mgoQuantSharp_ne_mgoQuantFlat : mgoQuantSharp ≠ mgoQuantFlat := by
  intro h
  have h1 := congrFun h ((1 : ℚ) : OnePoint ℚ)
  rw [mgoQuantSharp_one, mgoQuantFlat_one, OnePoint.coe_eq_coe] at h1
  exact ratFunc_X_ne_C ℂ 1 (by simpa using h1.symm)

/-- Complete classification of `mgoPSLRep`-equivariant maps `OnePoint ℚ → OnePoint (RatFunc ℂ)`
(Proposition 3.2). -/
theorem isEquivariantPair_mgoPSLRep_iff (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair mgoPSLRep ψ ↔ ψ = mgoQuantSharp ∨ ψ = mgoQuantFlat := by
  refine ⟨fun hψ ↦ ?_, fun h ↦ h.elim (· ▸ isEquivariantPair_mgoQuantSharp)
    (· ▸ isEquivariantPair_mgoQuantFlat)⟩
  have hfix := hψ.smul_eq_of_smul_eq (stabilizer_psl2z_one ▸ Subgroup.mem_zpowers pslStabOneGen)
  rcases (mgoPSLRep_pslStabOneGen_smul_eq_self_iff _).mp hfix with h1 | hq
  · left; exact hψ.eq_of_apply_eq isEquivariantPair_mgoQuantSharp (h1.trans mgoQuantSharp_one.symm)
  · right; exact hψ.eq_of_apply_eq isEquivariantPair_mgoQuantFlat (hq.trans mgoQuantFlat_one.symm)

/-- For a `mgoPSLRep`-equivariant map `ψ`, `ψ 1 = 1` holds iff `ψ ∞ = ∞`. -/
theorem isEquivariantPair_mgoPSLRep_apply_one_eq_one_iff_infty
    {ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)} (hψ : IsEquivariantPair mgoPSLRep ψ) :
    ψ ((1 : ℚ) : OnePoint ℚ) = ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) ↔
      ψ (∞ : OnePoint ℚ) = ∞ := by
  refine ⟨fun h1 ↦ ?_, fun hinf ↦ ?_⟩
  · rw [hψ.eq_of_apply_eq isEquivariantPair_mgoQuantSharp (h1.trans mgoQuantSharp_one.symm),
      mgoQuantSharp_infty]
  · rw [← pslL_smul_infty, hψ.map_smul, mgoPSLRep_pslL, hinf, quantL_smul_infty]

/-- For a `mgoPSLRep`-equivariant map `ψ`, `ψ 1 = q` holds iff `ψ ∞ = 1 / (1 - q)`. -/
theorem isEquivariantPair_mgoPSLRep_apply_one_eq_X_iff_infty
    {ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)} (hψ : IsEquivariantPair mgoPSLRep ψ) :
    ψ ((1 : ℚ) : OnePoint ℚ) = ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) ↔
      ψ (∞ : OnePoint ℚ) =
        ((1 / (1 - (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  refine ⟨fun hq ↦ ?_, fun hinf ↦ ?_⟩
  · rw [hψ.eq_of_apply_eq isEquivariantPair_mgoQuantFlat (hq.trans mgoQuantFlat_one.symm),
      mgoQuantFlat_infty]
  · rcases (isEquivariantPair_mgoPSLRep_iff ψ).mp hψ with rfl | rfl
    · rw [mgoQuantSharp_infty] at hinf; exact absurd hinf.symm (OnePoint.coe_ne_infty _)
    · exact mgoQuantFlat_one

/-- Translation recurrence `[1 + x]_q^♯ = 𝒯 • [x]_q^♯` for `x : ℚ`. -/
theorem mgoQuantSharp_one_add (x : ℚ) :
    mgoQuantSharp (((1 + x : ℚ) : OnePoint ℚ)) =
      quantT • mgoQuantSharp (x : OnePoint ℚ) := by
  rw [← pslT_smul_coe, isEquivariantPair_mgoQuantSharp.map_smul, mgoPSLRep_pslT]

/-- Closed-form polynomial and rational formula `[n]_q^♯ = (1 - q ^ n) / (1 - q)` for all
`n : ℕ`. -/
theorem mgoQuantSharp_natCast (n : ℕ) :
    mgoQuantSharp ((n : ℚ) : OnePoint ℚ) =
      ((((1 - (RatFunc.X : RatFunc ℂ) ^ n) / (1 - RatFunc.X)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ)) := by
  have h1X : 1 - (RatFunc.X : RatFunc ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by simpa [eq_comm] using ratFunc_X_ne_C ℂ 1)
  induction n with
  | zero => simp [mgoQuantSharp_zero]
  | succ n ih =>
    have hcast : (((n + 1 : ℕ) : ℚ) : OnePoint ℚ) = (((1 + (n : ℚ) : ℚ) : OnePoint ℚ)) := by
      push_cast; ring_nf
    rw [hcast, mgoQuantSharp_one_add, ih, quantT_smul_coe, OnePoint.coe_eq_coe, pow_succ']
    field_simp [h1X]; ring

/-- Polynomial integrality in `ℙ¹(ℤ[q])`: every value `mgoQuantSharp x` (`x : OnePoint ℚ`) is
represented by homogeneous polynomial coordinates `[P(q) : Q(q)]` with `P, Q ∈ ℤ[q]`. -/
theorem mgoQuantSharp_mem_polynomial_int (x : OnePoint ℚ) :
    ∃ P Q : Polynomial ℤ, (P ≠ 0 ∨ Q ≠ 0) ∧
      mgoQuantSharp x =
        if Q = 0 then ∞
        else ((algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.map (Int.castRingHom ℂ)) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.map (Int.castRingHom ℂ)) : RatFunc ℂ) :
          OnePoint (RatFunc ℂ)) := by
  classical
  obtain ⟨g, rfl⟩ := exists_smul_eq PSL(2, ℤ) ((1 : ℚ) : OnePoint ℚ) x
  rw [isEquivariantPair_mgoQuantSharp.map_smul, mgoQuantSharp_one, ← map_mgoPSLRepRat]
  have hact :
      Matrix.ProjGenLinGroup.map ratFuncRatToComplex (mgoPSLRepRat g) •
        ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) =
      OnePoint.map ratFuncRatToComplex
        (mgoPSLRepRat g • ((1 : RatFunc ℚ) : OnePoint (RatFunc ℚ))) := by
    induction mgoPSLRepRat g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
      rw [Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul, OnePoint.pglMk_smul]
      simpa using
        (OnePoint.map_smul ratFuncRatToComplex A ((1 : RatFunc ℚ) : OnePoint (RatFunc ℚ))).symm
  rw [hact]
  cases hy : mgoPSLRepRat g • ((1 : RatFunc ℚ) : OnePoint (RatFunc ℚ)) with
  | infty => exact ⟨1, 0, Or.inl one_ne_zero, by simp⟩
  | coe f =>
    let D : ℕ := (f.num.support ∪ f.denom.support).prod fun i ↦
      (f.num.coeff i).den * (f.denom.coeff i).den
    have hD_pos : 0 < D :=
      Finset.prod_pos fun i _ ↦ Nat.mul_pos (f.num.coeff i).pos (f.denom.coeff i).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hdvd_num (i : ℕ) : (f.num.coeff i).den ∣ D := by
      by_cases hi : i ∈ f.num.support ∪ f.denom.support
      · exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hi)
      · have h0 : f.num.coeff i = 0 :=
          Polynomial.notMem_support_iff.mp fun h ↦ hi (Finset.mem_union_left _ h)
        simp [h0]
    have hdvd_den (i : ℕ) : (f.denom.coeff i).den ∣ D := by
      by_cases hi : i ∈ f.num.support ∪ f.denom.support
      · exact dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hi)
      · have h0 : f.denom.coeff i = 0 :=
          Polynomial.notMem_support_iff.mp fun h ↦ hi (Finset.mem_union_right _ h)
        simp [h0]
    let P : Polynomial ℤ := ∑ i ∈ f.num.support,
      Polynomial.monomial i ((f.num.coeff i).num * ↑(D / (f.num.coeff i).den))
    let Q : Polynomial ℤ := ∑ i ∈ f.denom.support,
      Polynomial.monomial i ((f.denom.coeff i).num * ↑(D / (f.denom.coeff i).den))
    have hP_map : P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f.num := by
      calc P.map (Int.castRingHom ℚ)
          = ∑ i ∈ f.num.support, Polynomial.monomial i
              (((f.num.coeff i).num * (D / (f.num.coeff i).den : ℕ) : ℤ) : ℚ) := by
            simp [P, Polynomial.map_sum, Polynomial.map_monomial]
        _ = ∑ i ∈ f.num.support, Polynomial.monomial i ((D : ℚ) * f.num.coeff i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hdiv : ((D / (f.num.coeff i).den : ℕ) : ℚ) = (D : ℚ) / (f.num.coeff i).den :=
              Nat.cast_div (hdvd_num i) (Nat.cast_ne_zero.mpr (f.num.coeff i).den_nz)
            have hden_ne : ((f.num.coeff i).den : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (f.num.coeff i).den_nz
            rw [Int.cast_mul, Int.cast_natCast, hdiv]
            congr 1
            rw [mul_div_assoc', div_eq_iff hden_ne]
            calc ((f.num.coeff i).num : ℚ) * (D : ℚ)
                = (D : ℚ) * (f.num.coeff i * ((f.num.coeff i).den : ℚ)) := by
                  rw [Rat.mul_den_eq_num]; ring
              _ = (D : ℚ) * f.num.coeff i * ((f.num.coeff i).den : ℚ) := by ring
        _ = Polynomial.C (D : ℚ) * ∑ i ∈ f.num.support, Polynomial.monomial i (f.num.coeff i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.C_mul_monomial]
        _ = Polynomial.C (D : ℚ) * f.num := by rw [← f.num.as_sum_support]
    have hQ_map : Q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f.denom := by
      calc Q.map (Int.castRingHom ℚ)
          = ∑ i ∈ f.denom.support, Polynomial.monomial i
              (((f.denom.coeff i).num * (D / (f.denom.coeff i).den : ℕ) : ℤ) : ℚ) := by
            simp [Q, Polynomial.map_sum, Polynomial.map_monomial]
        _ = ∑ i ∈ f.denom.support, Polynomial.monomial i ((D : ℚ) * f.denom.coeff i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hdiv : ((D / (f.denom.coeff i).den : ℕ) : ℚ) = (D : ℚ) / (f.denom.coeff i).den :=
              Nat.cast_div (hdvd_den i) (Nat.cast_ne_zero.mpr (f.denom.coeff i).den_nz)
            have hden_ne : ((f.denom.coeff i).den : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (f.denom.coeff i).den_nz
            rw [Int.cast_mul, Int.cast_natCast, hdiv]
            congr 1
            rw [mul_div_assoc', div_eq_iff hden_ne]
            calc ((f.denom.coeff i).num : ℚ) * (D : ℚ)
                = (D : ℚ) * (f.denom.coeff i * ((f.denom.coeff i).den : ℚ)) := by
                  rw [Rat.mul_den_eq_num]; ring
              _ = (D : ℚ) * f.denom.coeff i * ((f.denom.coeff i).den : ℚ) := by ring
        _ = Polynomial.C (D : ℚ) *
              ∑ i ∈ f.denom.support, Polynomial.monomial i (f.denom.coeff i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.C_mul_monomial]
        _ = Polynomial.C (D : ℚ) * f.denom := by rw [← f.denom.as_sum_support]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
      rw [Polynomial.map_zero, hQ_map, mul_eq_zero, Polynomial.C_eq_zero] at hm
      exact hm.elim hD_ne f.denom_ne_zero
    refine ⟨P, Q, Or.inr hQ_ne, ?_⟩
    have hnum_c : algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.map (Int.castRingHom ℂ)) =
        ratFuncRatToComplex
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ))) := by
      rw [ratFuncRatToComplex_algebraMap, Polynomial.map_map]; congr 2
    have hden_c : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.map (Int.castRingHom ℂ)) =
        ratFuncRatToComplex
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q.map (Int.castRingHom ℚ))) := by
      rw [ratFuncRatToComplex_algebraMap, Polynomial.map_map]; congr 2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hQ_ne), OnePoint.map_some, OnePoint.coe_eq_coe,
      ← RatFunc.num_div_denom f, map_div₀, hnum_c, hden_c, hP_map, hQ_map, map_mul, map_mul,
      map_mul, map_mul, mul_div_mul_left _ _
        ((map_ne_zero_iff _ ratFuncRatToComplex.injective).mpr
          (RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hD_ne)))]

/-! ### 4. Conjugate representations `Ψ^±` and Proposition 3.3 -/

/-- Generator characterization of `conjPSLRepPlus`-equivariance (`\label{topkaraq}`). -/
theorem isEquivariantPair_conjPSLRepPlus_iff_T_S (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair conjPSLRepPlus ψ ↔
      (∀ x, ψ (pslT • x) = quantT • ψ x) ∧ (∀ x, ψ (pslS • x) = quantSPlus • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pslS_pslT, conjPSLRepPlus_pslS, conjPSLRepPlus_pslT,
    and_comm]

/-- Generator characterization of `conjPSLRepMinus`-equivariance (`\label{topkaraq}`). -/
theorem isEquivariantPair_conjPSLRepMinus_iff_T_S (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair conjPSLRepMinus ψ ↔
      (∀ x, ψ (pslT • x) = quantT • ψ x) ∧ (∀ x, ψ (pslS • x) = quantSMinus • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pslS_pslT, conjPSLRepMinus_pslS, conjPSLRepMinus_pslT,
    and_comm]

/-- Generator characterization of `conjPGLRepPlus`-equivariance (`\label{topkarapgl}`). -/
theorem isEquivariantPair_conjPGLRepPlus_iff_U_T (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair conjPGLRepPlus ψ ↔
      (∀ x, ψ (pglU • x) = quantUPlus • ψ x) ∧ (∀ x, ψ (pglT • x) = quantT • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pglU_pglT, conjPGLRepPlus_pglU, conjPGLRepPlus_pglT]

/-- Generator characterization of `conjPGLRepMinus`-equivariance (`\label{topkarapgl}`). -/
theorem isEquivariantPair_conjPGLRepMinus_iff_U_T (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair conjPGLRepMinus ψ ↔
      (∀ x, ψ (pglU • x) = quantUMinus • ψ x) ∧ (∀ x, ψ (pglT • x) = quantT • ψ x) := by
  rw [isEquivariantPair_iff_pair closure_pglU_pglT, conjPGLRepMinus_pglU, conjPGLRepMinus_pglT]

/-- No map `OnePoint ℚ → OnePoint (RatFunc ℂ)` forms an equivariant pair with `conjPGLRepPlus`. -/
theorem not_exists_isEquivariantPair_conjPGLRepPlus :
    ¬ ∃ ψ : OnePoint ℚ → OnePoint (RatFunc ℂ), IsEquivariantPair conjPGLRepPlus ψ := by
  rintro ⟨ψ, hψ⟩
  apply not_exists_isEquivariantPair_mgoPGLRep
  refine ⟨fun x ↦ conjNPlus • ψ x, ?_⟩
  have hc := hψ.conj_smul conjNPlus
  rwa [conj_conjNPlus_comp_conjPGLRepPlus] at hc

/-- No map `OnePoint ℚ → OnePoint (RatFunc ℂ)` forms an equivariant pair with `conjPGLRepMinus`. -/
theorem not_exists_isEquivariantPair_conjPGLRepMinus :
    ¬ ∃ ψ : OnePoint ℚ → OnePoint (RatFunc ℂ), IsEquivariantPair conjPGLRepMinus ψ := by
  rintro ⟨ψ, hψ⟩
  apply not_exists_isEquivariantPair_mgoPGLRep
  refine ⟨fun x ↦ conjNMinus • ψ x, ?_⟩
  have hc := hψ.conj_smul conjNMinus
  rwa [conj_conjNMinus_comp_conjPGLRepMinus] at hc

private lemma conjNPlus_smul_inv_omega :
    conjNPlus • ((RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) : OnePoint (RatFunc ℂ)) =
      ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  have h1ω : 1 - (RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) ≠ 0 :=
    cyc_one_sub_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one
  rw [conjNPlus_def, mkFinTwo_smul_coe, zero_mul, zero_add, ite_eq_right h1ω, OnePoint.coe_eq_coe,
    div_eq_iff h1ω, Complex.sixthRootOmega_inv, map_sub, map_one]
  linear_combination ratFunc_C_sixthRootOmega_sq_sub_add_one

private lemma conjNPlus_smul_flat :
    conjNPlus •
      (((1 / (1 + RatFunc.C (Complex.sixthRootOmega ^ 2) * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ))) = ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  have h1ω : 1 - (RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) ≠ 0 :=
    cyc_one_sub_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one
  have hxz : (RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega ≠ 0 :=
    sub_ne_zero.mpr (ratFunc_X_ne_C ℂ _)
  have hfac : 1 + RatFunc.C (Complex.sixthRootOmega ^ 2) * (RatFunc.X : RatFunc ℂ) =
      -(1 - RatFunc.C Complex.sixthRootOmega) * (RatFunc.X - RatFunc.C Complex.sixthRootOmega) := by
    rw [map_pow]
    linear_combination (RatFunc.X + 1) * ratFunc_C_sixthRootOmega_sq_sub_add_one
  rw [conjNPlus_def, mkFinTwo_smul_coe, zero_mul, zero_add, ite_eq_right h1ω, OnePoint.coe_eq_coe,
    div_eq_iff h1ω, one_mul, hfac]
  field_simp [h1ω, hxz]
  linear_combination -ratFunc_C_sixthRootOmega_sq_sub_add_one

private lemma conjNMinus_smul_omega :
    conjNMinus • ((RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) : OnePoint (RatFunc ℂ)) =
      ((RatFunc.X : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  have h1ω : 1 - (RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) ≠ 0 :=
    cyc_one_sub_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
  have hω : (RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) =
      1 - RatFunc.C Complex.sixthRootOmega⁻¹ := by
    rw [Complex.sixthRootOmega_inv, map_sub, map_one]; ring
  rw [conjNMinus_def, mkFinTwo_smul_coe, zero_mul, zero_add, ite_eq_right h1ω, OnePoint.coe_eq_coe,
    div_eq_iff h1ω, hω]
  linear_combination ratFunc_C_sixthRootOmega_inv_sq_sub_add_one

private lemma conjNMinus_smul_flat :
    conjNMinus •
      (((1 / (1 - RatFunc.C Complex.sixthRootOmega * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ))) = ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := by
  have h1ω : 1 - (RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) ≠ 0 :=
    cyc_one_sub_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
  have hxz : (RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (ratFunc_X_ne_C ℂ _)
  have hfac : 1 - RatFunc.C Complex.sixthRootOmega * (RatFunc.X : RatFunc ℂ) =
      -(1 - RatFunc.C Complex.sixthRootOmega⁻¹) *
        (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹) := by
    rw [Complex.sixthRootOmega_inv, map_sub, map_one]
    linear_combination ratFunc_C_sixthRootOmega_sq_sub_add_one
  have hD : -(1 - RatFunc.C Complex.sixthRootOmega⁻¹) *
      ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h1ω) hxz
  rw [conjNMinus_def, mkFinTwo_smul_coe, zero_mul, zero_add, ite_eq_right h1ω, OnePoint.coe_eq_coe,
    div_eq_iff h1ω, one_mul, hfac, ← mul_right_inj' hD, mul_add, ← mul_assoc,
    mul_comm _ ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹), mul_assoc,
    mul_one_div_cancel hD]
  linear_combination
    ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹) *
      ratFunc_C_sixthRootOmega_inv_sq_sub_add_one

/-- Fixed points of `conjPSLRepPlus pslStabOneGen` are `ω⁻¹` and `1 / (1 + ω^2 q)`. -/
theorem conjPSLRepPlus_pslStabOneGen_smul_eq_self_iff (y : OnePoint (RatFunc ℂ)) :
    conjPSLRepPlus pslStabOneGen • y = y ↔
      y = ((RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) : OnePoint (RatFunc ℂ)) ∨
      y = (((1 / (1 + RatFunc.C (Complex.sixthRootOmega ^ 2) * (RatFunc.X : RatFunc ℂ)) :
        RatFunc ℂ) : OnePoint (RatFunc ℂ))) := by
  have hconj : mgoPSLRep pslStabOneGen • (conjNPlus • y) = conjNPlus • y ↔
      conjPSLRepPlus pslStabOneGen • y = y := by
    rw [← conj_conjNPlus_conjPSLRepPlus pslStabOneGen, MulAut.conj_apply, mul_smul, mul_smul,
      inv_smul_smul, smul_left_cancel_iff]
  rw [← hconj, mgoPSLRep_pslStabOneGen_smul_eq_self_iff, ← conjNPlus_smul_inv_omega,
    ← conjNPlus_smul_flat, smul_left_cancel_iff, smul_left_cancel_iff, or_comm]

/-- Fixed points of `conjPSLRepMinus pslStabOneGen` are `ω` and `1 / (1 - ω q)`. -/
theorem conjPSLRepMinus_pslStabOneGen_smul_eq_self_iff (y : OnePoint (RatFunc ℂ)) :
    conjPSLRepMinus pslStabOneGen • y = y ↔
      y = ((RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) : OnePoint (RatFunc ℂ)) ∨
      y = (((1 / (1 - RatFunc.C Complex.sixthRootOmega * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ))) := by
  have hconj : mgoPSLRep pslStabOneGen • (conjNMinus • y) = conjNMinus • y ↔
      conjPSLRepMinus pslStabOneGen • y = y := by
    rw [← conj_conjNMinus_conjPSLRepMinus pslStabOneGen, MulAut.conj_apply, mul_smul, mul_smul,
      inv_smul_smul, smul_left_cancel_iff]
  rw [← hconj, mgoPSLRep_pslStabOneGen_smul_eq_self_iff, ← conjNMinus_smul_omega,
    ← conjNMinus_smul_flat, smul_left_cancel_iff, smul_left_cancel_iff, or_comm]

/-- Positive conjugate quantization map `[x]_q^{+, ♯}` normalized by `[1]_q^{+, ♯} = ω⁻¹`. -/
noncomputable def conjQuantPlusSharp : OnePoint ℚ → OnePoint (RatFunc ℂ) :=
  inducedEquivariantMap conjPSLRepPlus ((1 : ℚ) : OnePoint ℚ)
    ((RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) : OnePoint (RatFunc ℂ))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers conjPSLRepPlus stabilizer_psl2z_one _).mpr
      ((conjPSLRepPlus_pslStabOneGen_smul_eq_self_iff _).mpr (Or.inl rfl)))

/-- Positive conjugate quantization map `[x]_q^{+, ♭}` normalized by
`[1]_q^{+, ♭} = 1 / (1 + ω^2 q)`. -/
noncomputable def conjQuantPlusFlat : OnePoint ℚ → OnePoint (RatFunc ℂ) :=
  inducedEquivariantMap conjPSLRepPlus ((1 : ℚ) : OnePoint ℚ)
    (((1 / (1 + RatFunc.C (Complex.sixthRootOmega ^ 2) * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
      OnePoint (RatFunc ℂ)))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers conjPSLRepPlus stabilizer_psl2z_one _).mpr
      ((conjPSLRepPlus_pslStabOneGen_smul_eq_self_iff _).mpr (Or.inr rfl)))

/-- Negative conjugate quantization map `[x]_q^{-, ♯}` normalized by `[1]_q^{-, ♯} = ω`. -/
noncomputable def conjQuantMinusSharp : OnePoint ℚ → OnePoint (RatFunc ℂ) :=
  inducedEquivariantMap conjPSLRepMinus ((1 : ℚ) : OnePoint ℚ)
    ((RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) : OnePoint (RatFunc ℂ))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers conjPSLRepMinus stabilizer_psl2z_one _).mpr
      ((conjPSLRepMinus_pslStabOneGen_smul_eq_self_iff _).mpr (Or.inl rfl)))

/-- Negative conjugate quantization map `[x]_q^{-, ♭}` normalized by
`[1]_q^{-, ♭} = 1 / (1 - ω q)`. -/
noncomputable def conjQuantMinusFlat : OnePoint ℚ → OnePoint (RatFunc ℂ) :=
  inducedEquivariantMap conjPSLRepMinus ((1 : ℚ) : OnePoint ℚ)
    (((1 / (1 - RatFunc.C Complex.sixthRootOmega * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
      OnePoint (RatFunc ℂ)))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers conjPSLRepMinus stabilizer_psl2z_one _).mpr
      ((conjPSLRepMinus_pslStabOneGen_smul_eq_self_iff _).mpr (Or.inr rfl)))

/-- `conjQuantPlusSharp` forms an equivariant pair with `conjPSLRepPlus`. -/
theorem isEquivariantPair_conjQuantPlusSharp :
    IsEquivariantPair conjPSLRepPlus conjQuantPlusSharp :=
  isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjQuantPlusFlat` forms an equivariant pair with `conjPSLRepPlus`. -/
theorem isEquivariantPair_conjQuantPlusFlat :
    IsEquivariantPair conjPSLRepPlus conjQuantPlusFlat :=
  isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjQuantMinusSharp` forms an equivariant pair with `conjPSLRepMinus`. -/
theorem isEquivariantPair_conjQuantMinusSharp :
    IsEquivariantPair conjPSLRepMinus conjQuantMinusSharp :=
  isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjQuantMinusFlat` forms an equivariant pair with `conjPSLRepMinus`. -/
theorem isEquivariantPair_conjQuantMinusFlat :
    IsEquivariantPair conjPSLRepMinus conjQuantMinusFlat :=
  isEquivariantPair_inducedEquivariantMap _ _ _ _

@[simp, grind =]
theorem conjQuantPlusSharp_one :
    conjQuantPlusSharp ((1 : ℚ) : OnePoint ℚ) =
      ((RatFunc.C Complex.sixthRootOmega⁻¹ : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem conjQuantPlusFlat_one :
    conjQuantPlusFlat ((1 : ℚ) : OnePoint ℚ) =
      (((1 / (1 + RatFunc.C (Complex.sixthRootOmega ^ 2) * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ))) :=
  inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem conjQuantMinusSharp_one :
    conjQuantMinusSharp ((1 : ℚ) : OnePoint ℚ) =
      ((RatFunc.C Complex.sixthRootOmega : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem conjQuantMinusFlat_one :
    conjQuantMinusFlat ((1 : ℚ) : OnePoint ℚ) =
      (((1 / (1 - RatFunc.C Complex.sixthRootOmega * (RatFunc.X : RatFunc ℂ)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ))) :=
  inducedEquivariantMap_self _ _ _ _

/-- Intertwining `conjNPlus • conjQuantPlusSharp x = mgoQuantFlat x`. -/
theorem conjNPlus_smul_conjQuantPlusSharp (x : OnePoint ℚ) :
    conjNPlus • conjQuantPlusSharp x = mgoQuantFlat x := by
  have hc := isEquivariantPair_conjQuantPlusSharp.conj_smul conjNPlus
  rw [conj_conjNPlus_comp_conjPSLRepPlus] at hc
  exact congrFun (hc.eq_of_apply_eq isEquivariantPair_mgoQuantFlat (x₀ := ((1 : ℚ) : OnePoint ℚ))
    (by rw [conjQuantPlusSharp_one, conjNPlus_smul_inv_omega, mgoQuantFlat_one])) x

/-- Intertwining `conjNPlus • conjQuantPlusFlat x = mgoQuantSharp x`. -/
theorem conjNPlus_smul_conjQuantPlusFlat (x : OnePoint ℚ) :
    conjNPlus • conjQuantPlusFlat x = mgoQuantSharp x := by
  have hc := isEquivariantPair_conjQuantPlusFlat.conj_smul conjNPlus
  rw [conj_conjNPlus_comp_conjPSLRepPlus] at hc
  exact congrFun (hc.eq_of_apply_eq isEquivariantPair_mgoQuantSharp (x₀ := ((1 : ℚ) : OnePoint ℚ))
    (by rw [conjQuantPlusFlat_one, conjNPlus_smul_flat, mgoQuantSharp_one])) x

/-- Intertwining `conjNMinus • conjQuantMinusSharp x = mgoQuantFlat x`. -/
theorem conjNMinus_smul_conjQuantMinusSharp (x : OnePoint ℚ) :
    conjNMinus • conjQuantMinusSharp x = mgoQuantFlat x := by
  have hc := isEquivariantPair_conjQuantMinusSharp.conj_smul conjNMinus
  rw [conj_conjNMinus_comp_conjPSLRepMinus] at hc
  exact congrFun (hc.eq_of_apply_eq isEquivariantPair_mgoQuantFlat (x₀ := ((1 : ℚ) : OnePoint ℚ))
    (by rw [conjQuantMinusSharp_one, conjNMinus_smul_omega, mgoQuantFlat_one])) x

/-- Intertwining `conjNMinus • conjQuantMinusFlat x = mgoQuantSharp x`. -/
theorem conjNMinus_smul_conjQuantMinusFlat (x : OnePoint ℚ) :
    conjNMinus • conjQuantMinusFlat x = mgoQuantSharp x := by
  have hc := isEquivariantPair_conjQuantMinusFlat.conj_smul conjNMinus
  rw [conj_conjNMinus_comp_conjPSLRepMinus] at hc
  exact congrFun (hc.eq_of_apply_eq isEquivariantPair_mgoQuantSharp (x₀ := ((1 : ℚ) : OnePoint ℚ))
    (by rw [conjQuantMinusFlat_one, conjNMinus_smul_flat, mgoQuantSharp_one])) x

/-- Complete classification of `conjPSLRepPlus`-equivariant maps `OnePoint ℚ → OnePoint (RatFunc ℂ)`
(Proposition 3.3, positive branch). -/
theorem isEquivariantPair_conjPSLRepPlus_iff (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair conjPSLRepPlus ψ ↔
      ψ = conjQuantPlusSharp ∨ ψ = conjQuantPlusFlat := by
  refine ⟨fun hψ ↦ ?_, fun h ↦ h.elim (· ▸ isEquivariantPair_conjQuantPlusSharp)
    (· ▸ isEquivariantPair_conjQuantPlusFlat)⟩
  have hfix := hψ.smul_eq_of_smul_eq (stabilizer_psl2z_one ▸ Subgroup.mem_zpowers pslStabOneGen)
  rcases (conjPSLRepPlus_pslStabOneGen_smul_eq_self_iff _).mp hfix with h1 | h2
  · left; exact hψ.eq_of_apply_eq isEquivariantPair_conjQuantPlusSharp
      (h1.trans conjQuantPlusSharp_one.symm)
  · right; exact hψ.eq_of_apply_eq isEquivariantPair_conjQuantPlusFlat
      (h2.trans conjQuantPlusFlat_one.symm)

/-- Complete classification of `conjPSLRepMinus`-equivariant maps
`OnePoint ℚ → OnePoint (RatFunc ℂ)` (Proposition 3.3, negative branch). -/
theorem isEquivariantPair_conjPSLRepMinus_iff (ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)) :
    IsEquivariantPair conjPSLRepMinus ψ ↔
      ψ = conjQuantMinusSharp ∨ ψ = conjQuantMinusFlat := by
  refine ⟨fun hψ ↦ ?_, fun h ↦ h.elim (· ▸ isEquivariantPair_conjQuantMinusSharp)
    (· ▸ isEquivariantPair_conjQuantMinusFlat)⟩
  have hfix := hψ.smul_eq_of_smul_eq (stabilizer_psl2z_one ▸ Subgroup.mem_zpowers pslStabOneGen)
  rcases (conjPSLRepMinus_pslStabOneGen_smul_eq_self_iff _).mp hfix with h1 | h2
  · left; exact hψ.eq_of_apply_eq isEquivariantPair_conjQuantMinusSharp
      (h1.trans conjQuantMinusSharp_one.symm)
  · right; exact hψ.eq_of_apply_eq isEquivariantPair_conjQuantMinusFlat
      (h2.trans conjQuantMinusFlat_one.symm)

end RatFuncQuant

/-! ### 5. Specialized equivariant quantization maps (`r : ℂ`, `r ≠ 0`) -/

/-- Image of `pslStabOneGen` under `mgoSpecPSLRep r hr`: `[[0, r], [-1, r + 1]]`. -/
theorem mgoSpecPSLRep_pslStabOneGen {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr pslStabOneGen =
      mkFinTwo 0 r (-1) (r + 1) (by simpa using hr.isUnit) := by
  rw [pslStabOneGen_eq_pslL_sq_mul_pslT_inv, map_mul, map_mul, map_inv, mgoSpecPSLRep_pslL,
    mgoSpecPSLRep_pslT, specL_def, specT_def, Matrix.ProjGenLinGroup.mkFinTwo_inv, mkFinTwo_mul,
    mkFinTwo_mul]
  exact mkFinTwo_eq_of_scale _ _ (neg_ne_zero.mpr one_ne_zero)
    (by ring) (by ring) (by ring) (by ring)

/-- Image of `pslStabOneGen` under `conjSpecPSLRepPlus r hr`:
`[[-1, 1], [r - ω, ω + ω^2 r]]`. -/
theorem conjSpecPSLRepPlus_pslStabOneGen {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepPlus r hr pslStabOneGen =
      mkFinTwo (-1) 1 (r - Complex.sixthRootOmega)
        (Complex.sixthRootOmega + Complex.sixthRootOmega ^ 2 * r)
        (conj_stabOneGen_det hr Complex.sixthRootOmega_sq_sub_add_one) := by
  rw [pslStabOneGen_eq_pslL_sq_mul_pslT_inv, map_mul, map_mul, map_inv, conjSpecPSLRepPlus_pslL,
    conjSpecPSLRepPlus_pslT, specLPlus_def, specT_def]
  exact conj_stabOneGen_aux hr Complex.sixthRootOmega_sq_sub_add_one

/-- Image of `pslStabOneGen` under `conjSpecPSLRepMinus r hr`:
`[[-1, 1], [r - ω⁻¹, ω⁻¹ + ω⁻² r]]`. -/
theorem conjSpecPSLRepMinus_pslStabOneGen {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepMinus r hr pslStabOneGen =
      mkFinTwo (-1) 1 (r - Complex.sixthRootOmega⁻¹)
        (Complex.sixthRootOmega⁻¹ + (Complex.sixthRootOmega⁻¹) ^ 2 * r)
        (conj_stabOneGen_det hr Complex.sixthRootOmega_inv_sq_sub_add_one) := by
  rw [pslStabOneGen_eq_pslL_sq_mul_pslT_inv, map_mul, map_mul, map_inv, conjSpecPSLRepMinus_pslL,
    conjSpecPSLRepMinus_pslT, specLMinus_def, specT_def]
  exact conj_stabOneGen_aux hr Complex.sixthRootOmega_inv_sq_sub_add_one

private lemma conj_stabOneGen_smul_sharp {F : Type*} [Field F] [DecidableEq F] {q z : F}
    (hz : z ^ 2 - z + 1 = 0)
    (hdet : IsUnit ((-1 : F) * (z + z ^ 2 * q) - 1 * (q - z))) :
    mkFinTwo (-1) 1 (q - z) (z + z ^ 2 * q) hdet • ((1 - z : F) : OnePoint F) =
      ((1 - z : F) : OnePoint F) := by
  have hden : (q - z) * (1 - z) + (z + z ^ 2 * q) = -(1 - z) := by
    linear_combination (q + 1) * hz
  rw [mkFinTwo_smul_coe, hden, ite_eq_right (neg_ne_zero.mpr (cyc_one_sub_ne_zero hz)),
    OnePoint.coe_eq_coe, div_eq_iff (neg_ne_zero.mpr (cyc_one_sub_ne_zero hz))]
  linear_combination hz

private lemma conj_stabOneGen_smul_flat {F : Type*} [Field F] [DecidableEq F] {q z : F}
    (hq : q ≠ 0) (hz : z ^ 2 - z + 1 = 0)
    (hdet : IsUnit ((-1 : F) * (z + z ^ 2 * q) - 1 * (q - z))) :
    mkFinTwo (-1) 1 (q - z) (z + z ^ 2 * q) hdet •
      (if 1 + z ^ 2 * q = 0 then ∞ else ((1 / (1 + z ^ 2 * q) : F) : OnePoint F)) =
      if 1 + z ^ 2 * q = 0 then ∞ else ((1 / (1 + z ^ 2 * q) : F) : OnePoint F) := by
  have hz0 : z ≠ 0 := cyc_ne_zero hz
  have hfac : 1 + z ^ 2 * q = -(1 - z) * (q - z) + (q + 1) * (z ^ 2 - z + 1) := by ring
  split_ifs with h0
  · have hmul0 : (1 - z) * (q - z) = 0 := by linear_combination -h0 + hfac + (q + 1) * hz
    have hqz : q - z = 0 := (mul_eq_zero.mp hmul0).resolve_left (cyc_one_sub_ne_zero hz)
    rw [mkFinTwo_smul_infty, ite_eq_left hqz]
  · have h0' : 1 + q * z ^ 2 ≠ 0 := by rwa [mul_comm q]
    have hden : (q - z) * (1 / (1 + z ^ 2 * q)) + (z + z ^ 2 * q) = z ^ 2 * q := by
      field_simp [h0, h0']
      linear_combination q * (z + 1) * hz
    have hden_ne : (q - z) * (1 / (1 + z ^ 2 * q)) + (z + z ^ 2 * q) ≠ 0 := by
      rw [hden]
      exact mul_ne_zero (pow_ne_zero 2 hz0) hq
    rw [mkFinTwo_smul_coe, ite_eq_right hden_ne, OnePoint.coe_eq_coe, hden]
    field_simp [h0, h0', hz0, hq]; ring

private lemma mgoSpecPSLRep_pslStabOneGen_smul_one {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr pslStabOneGen • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  classical
  rw [mgoSpecPSLRep_pslStabOneGen hr, mkFinTwo_smul_coe,
    show (-1 : ℂ) * 1 + (r + 1) = r by ring, ite_eq_right hr, OnePoint.coe_eq_coe,
    div_eq_iff hr]; ring

private lemma mgoSpecPSLRep_pslStabOneGen_smul_r {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr pslStabOneGen • (r : OnePoint ℂ) = (r : OnePoint ℂ) := by
  classical
  rw [mgoSpecPSLRep_pslStabOneGen hr, mkFinTwo_smul_coe,
    show (-1 : ℂ) * r + (r + 1) = 1 by ring, ite_eq_right one_ne_zero, OnePoint.coe_eq_coe,
    div_one]; ring

/-- Specialized sharp Morier-Genoud–Ovsienko quantization map `OnePoint ℚ → OnePoint ℂ` at `q = r`
(`r ≠ 0`), normalized by `1 ↦ 1`. -/
noncomputable def mgoSpecQuantSharp (r : ℂ) (hr : r ≠ 0) : OnePoint ℚ → OnePoint ℂ := by
  classical
  exact inducedEquivariantMap (mgoSpecPSLRep r hr) ((1 : ℚ) : OnePoint ℚ)
    ((1 : ℂ) : OnePoint ℂ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (mgoSpecPSLRep r hr) stabilizer_psl2z_one _).mpr
      (mgoSpecPSLRep_pslStabOneGen_smul_one hr))

/-- Specialized flat Morier-Genoud–Ovsienko quantization map `OnePoint ℚ → OnePoint ℂ` at `q = r`
(`r ≠ 0`), normalized by `1 ↦ r`. -/
noncomputable def mgoSpecQuantFlat (r : ℂ) (hr : r ≠ 0) : OnePoint ℚ → OnePoint ℂ := by
  classical
  exact inducedEquivariantMap (mgoSpecPSLRep r hr) ((1 : ℚ) : OnePoint ℚ)
    (r : OnePoint ℂ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (mgoSpecPSLRep r hr) stabilizer_psl2z_one _).mpr
      (mgoSpecPSLRep_pslStabOneGen_smul_r hr))

/-- Specialized positive conjugate sharp quantization map `OnePoint ℚ → OnePoint ℂ` at `q = r`
(`r ≠ 0`), normalized by `1 ↦ ω⁻¹`. -/
noncomputable def conjSpecQuantPlusSharp (r : ℂ) (hr : r ≠ 0) : OnePoint ℚ → OnePoint ℂ := by
  classical
  refine inducedEquivariantMap (conjSpecPSLRepPlus r hr) ((1 : ℚ) : OnePoint ℚ)
    ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (conjSpecPSLRepPlus r hr)
      stabilizer_psl2z_one _).mpr ?_)
  rw [conjSpecPSLRepPlus_pslStabOneGen hr,
    congrArg (fun x : ℂ ↦ (x : OnePoint ℂ)) Complex.sixthRootOmega_inv]
  exact conj_stabOneGen_smul_sharp Complex.sixthRootOmega_sq_sub_add_one _

/-- Specialized positive conjugate flat quantization map `OnePoint ℚ → OnePoint ℂ` at `q = r`
(`r ≠ 0`), normalized by `1 ↦ 1 / (1 + ω^2 r)` (or `∞` when `r = ω`). -/
noncomputable def conjSpecQuantPlusFlat (r : ℂ) (hr : r ≠ 0) : OnePoint ℚ → OnePoint ℂ := by
  classical
  refine inducedEquivariantMap (conjSpecPSLRepPlus r hr) ((1 : ℚ) : OnePoint ℚ)
    (if 1 + Complex.sixthRootOmega ^ 2 * r = 0 then ∞
      else ((1 / (1 + Complex.sixthRootOmega ^ 2 * r) : ℂ) : OnePoint ℂ))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (conjSpecPSLRepPlus r hr)
      stabilizer_psl2z_one _).mpr ?_)
  rw [conjSpecPSLRepPlus_pslStabOneGen hr]
  exact conj_stabOneGen_smul_flat hr Complex.sixthRootOmega_sq_sub_add_one _

/-- Specialized negative conjugate sharp quantization map `OnePoint ℚ → OnePoint ℂ` at `q = r`
(`r ≠ 0`), normalized by `1 ↦ ω`. -/
noncomputable def conjSpecQuantMinusSharp (r : ℂ) (hr : r ≠ 0) : OnePoint ℚ → OnePoint ℂ := by
  classical
  refine inducedEquivariantMap (conjSpecPSLRepMinus r hr) ((1 : ℚ) : OnePoint ℚ)
    ((Complex.sixthRootOmega : ℂ) : OnePoint ℂ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (conjSpecPSLRepMinus r hr)
      stabilizer_psl2z_one _).mpr ?_)
  have hω : Complex.sixthRootOmega = 1 - Complex.sixthRootOmega⁻¹ := by
    rw [Complex.sixthRootOmega_inv]; ring
  rw [conjSpecPSLRepMinus_pslStabOneGen hr, congrArg (fun x : ℂ ↦ (x : OnePoint ℂ)) hω]
  exact conj_stabOneGen_smul_sharp Complex.sixthRootOmega_inv_sq_sub_add_one _

/-- Specialized negative conjugate flat quantization map `OnePoint ℚ → OnePoint ℂ` at `q = r`
(`r ≠ 0`), normalized by `1 ↦ 1 / (1 - ω r)` (or `∞` when `r = ω⁻¹`). -/
noncomputable def conjSpecQuantMinusFlat (r : ℂ) (hr : r ≠ 0) : OnePoint ℚ → OnePoint ℂ := by
  classical
  refine inducedEquivariantMap (conjSpecPSLRepMinus r hr) ((1 : ℚ) : OnePoint ℚ)
    (if 1 - Complex.sixthRootOmega * r = 0 then ∞
      else ((1 / (1 - Complex.sixthRootOmega * r) : ℂ) : OnePoint ℂ))
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (conjSpecPSLRepMinus r hr)
      stabilizer_psl2z_one _).mpr ?_)
  have hsq : (Complex.sixthRootOmega⁻¹) ^ 2 = -Complex.sixthRootOmega := by
    rw [Complex.sixthRootOmega_inv]
    linear_combination Complex.sixthRootOmega_sq_sub_add_one
  have hden_eq : 1 - Complex.sixthRootOmega * r = 1 + (Complex.sixthRootOmega⁻¹) ^ 2 * r := by
    rw [hsq]; ring
  simp only [hden_eq]
  rw [conjSpecPSLRepMinus_pslStabOneGen hr]
  exact conj_stabOneGen_smul_flat hr Complex.sixthRootOmega_inv_sq_sub_add_one _

/-- `mgoSpecQuantSharp r hr` forms an equivariant pair with `mgoSpecPSLRep r hr`. -/
theorem isEquivariantPair_mgoSpecQuantSharp {r : ℂ} (hr : r ≠ 0) :
    IsEquivariantPair (mgoSpecPSLRep r hr) (mgoSpecQuantSharp r hr) := by
  classical exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `mgoSpecQuantFlat r hr` forms an equivariant pair with `mgoSpecPSLRep r hr`. -/
theorem isEquivariantPair_mgoSpecQuantFlat {r : ℂ} (hr : r ≠ 0) :
    IsEquivariantPair (mgoSpecPSLRep r hr) (mgoSpecQuantFlat r hr) := by
  classical exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjSpecQuantPlusSharp r hr` forms an equivariant pair with `conjSpecPSLRepPlus r hr`. -/
theorem isEquivariantPair_conjSpecQuantPlusSharp {r : ℂ} (hr : r ≠ 0) :
    IsEquivariantPair (conjSpecPSLRepPlus r hr) (conjSpecQuantPlusSharp r hr) := by
  classical exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjSpecQuantPlusFlat r hr` forms an equivariant pair with `conjSpecPSLRepPlus r hr`. -/
theorem isEquivariantPair_conjSpecQuantPlusFlat {r : ℂ} (hr : r ≠ 0) :
    IsEquivariantPair (conjSpecPSLRepPlus r hr) (conjSpecQuantPlusFlat r hr) := by
  classical exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjSpecQuantMinusSharp r hr` forms an equivariant pair with `conjSpecPSLRepMinus r hr`. -/
theorem isEquivariantPair_conjSpecQuantMinusSharp {r : ℂ} (hr : r ≠ 0) :
    IsEquivariantPair (conjSpecPSLRepMinus r hr) (conjSpecQuantMinusSharp r hr) := by
  classical exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `conjSpecQuantMinusFlat r hr` forms an equivariant pair with `conjSpecPSLRepMinus r hr`. -/
theorem isEquivariantPair_conjSpecQuantMinusFlat {r : ℂ} (hr : r ≠ 0) :
    IsEquivariantPair (conjSpecPSLRepMinus r hr) (conjSpecQuantMinusFlat r hr) := by
  classical exact isEquivariantPair_inducedEquivariantMap _ _ _ _

@[simp, grind =]
theorem mgoSpecQuantSharp_one {r : ℂ} (hr : r ≠ 0) :
    mgoSpecQuantSharp r hr ((1 : ℚ) : OnePoint ℚ) = ((1 : ℂ) : OnePoint ℂ) := by
  classical exact inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem mgoSpecQuantFlat_one {r : ℂ} (hr : r ≠ 0) :
    mgoSpecQuantFlat r hr ((1 : ℚ) : OnePoint ℚ) = (r : OnePoint ℂ) := by
  classical exact inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem conjSpecQuantPlusSharp_one {r : ℂ} (hr : r ≠ 0) :
    conjSpecQuantPlusSharp r hr ((1 : ℚ) : OnePoint ℚ) =
      ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ) := by
  classical exact inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem conjSpecQuantMinusSharp_one {r : ℂ} (hr : r ≠ 0) :
    conjSpecQuantMinusSharp r hr ((1 : ℚ) : OnePoint ℚ) =
      ((Complex.sixthRootOmega : ℂ) : OnePoint ℂ) := by
  classical exact inducedEquivariantMap_self _ _ _ _

@[simp, grind =]
theorem mgoSpecQuantSharp_zero {r : ℂ} (hr : r ≠ 0) :
    mgoSpecQuantSharp r hr ((0 : ℚ) : OnePoint ℚ) = ((0 : ℂ) : OnePoint ℂ) := by
  classical
  rw [← pslL_smul_one, (isEquivariantPair_mgoSpecQuantSharp hr).map_smul, mgoSpecPSLRep_pslL,
    mgoSpecQuantSharp_one hr, specL_smul_coe one_ne_zero]
  simp

@[simp, grind =]
theorem mgoSpecQuantSharp_infty {r : ℂ} (hr : r ≠ 0) :
    mgoSpecQuantSharp r hr (∞ : OnePoint ℚ) = ∞ := by
  classical
  conv_lhs => rw [← pslS_smul_zero]
  rw [(isEquivariantPair_mgoSpecQuantSharp hr).map_smul, mgoSpecPSLRep_pslS,
    mgoSpecQuantSharp_zero hr, specS_smul_zero hr]

/-- Translation recurrence `[1 + x]_r^♯ = T_r • [x]_r^♯` for `x : ℚ`. -/
theorem mgoSpecQuantSharp_one_add {r : ℂ} (hr : r ≠ 0) (x : ℚ) :
    mgoSpecQuantSharp r hr (((1 + x : ℚ) : OnePoint ℚ)) =
      specT r hr • mgoSpecQuantSharp r hr (x : OnePoint ℚ) := by
  rw [← pslT_smul_coe, (isEquivariantPair_mgoSpecQuantSharp hr).map_smul, mgoSpecPSLRep_pslT]

/-- Polynomial evaluation `[n]_r^♯ = ∑_{i < n} r ^ i` for all `n : ℕ`. -/
theorem mgoSpecQuantSharp_natCast {r : ℂ} (hr : r ≠ 0) (n : ℕ) :
    mgoSpecQuantSharp r hr ((n : ℚ) : OnePoint ℚ) =
      ((∑ i ∈ Finset.range n, r ^ i : ℂ) : OnePoint ℂ) := by
  classical
  induction n with
  | zero => simp [mgoSpecQuantSharp_zero]
  | succ n ih =>
    have hcast : (((n + 1 : ℕ) : ℚ) : OnePoint ℚ) = (((1 + (n : ℚ) : ℚ) : OnePoint ℚ)) := by
      push_cast; ring_nf
    rw [hcast, mgoSpecQuantSharp_one_add hr, ih, specT_smul_coe hr, Finset.sum_range_succ',
      pow_zero, Finset.mul_sum, OnePoint.coe_eq_coe, add_comm]
    simp_rw [← pow_succ']

end ModularGroup

end Papers.arxiv_2509_06036
