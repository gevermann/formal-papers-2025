module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan S. Mihai, Florin Stoican, Martin
   Monnigmann, Bogdan D. Ciubotaru, "Explicit MPC for the constrained zonotope case with
   low-rank matrix updates", arXiv:2511.02433 (v2), https://arxiv.org/abs/2511.02433. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02433.CriticalRegion

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Reduced Active-Set Quick Check, Strict-Region Facet Necessity, and Non-Vacuity

Formalization of Section 4.2 Proposition 4.9 of Stefan S. Mihai, Florin Stoican,
Martin Mönnigmann,
and Bogdan D. Ciubotaru, *Explicit MPC for the constrained zonotope case with low-rank matrix
updates* (`arXiv:2511.02433v2`), strictly inside `namespace Papers.arxiv_2511_02433`, under
standard Lean axioms.

## Main declarations

- **Reduced polyhedral active set and quick-check predicate (Equations (67)–(68))**:
  `czReducedActiveSet`, `czReducedActiveSet_def`, `mem_czReducedActiveSet_iff`,
  `czReducedActiveSet_antitone`, `czQuickCheckCond`, `czQuickCheckCond_def`,
  `czQuickCheckCond_iff`, `czQuickCheckCond_subset`.
- **Convexity of strict critical regions and KKT facet necessity**:
  `convex_czCriticalRegionStrict`, `czReducedActiveSet_nonempty_of_strictCriticalRegion`.
- **Joint non-vacuity and Proposition 4.9 counterexample**:
  `czQuickCheckCond_nonvacuous`, `czQuickCheck_erratum_counterexample`.

## Formalization Notes

- In `arXiv:2511.02433v2` (`main.tex`, Section 4.2, Proposition 4.9, lines 951–963), the
  unqualified implication
  $(\nexists j,\; \bar{\mathbb{A}}_{\mathrm{red}} = \mathbb{A}_{\mathrm{red}} \cup \{j\})
  \implies \mathrm{CR}_{(\bar{\mathbb{A}})} = \emptyset$ fails when activating a lifted
  hypercube face projects into the strict interior of $\{u \mid A u \le b + F x_0\}$ or onto a
  higher-codimension polyhedral face. `czQuickCheck_erratum_counterexample` refutes the unqualified
  implication on a 3-generator, 1-equality-constraint lifted constrained-zonotope mpQP satisfying
  all Proposition 4.1 standing hypotheses, while
  `czReducedActiveSet_nonempty_of_strictCriticalRegion` proves the genuine KKT and exact-projection
  necessary condition $\bar{\mathbb{A}}_{\mathrm{red}} \neq \emptyset$ whenever $\bar{\mathbb{A}}$
  is nonempty and $\mathrm{CR}_{(\bar{\mathbb{A}})}^{\circ} \neq \emptyset$.
-/

public section

namespace Papers.arxiv_2511_02433

open Matrix Convex

/-! ### Reduced Polyhedral Active Set and Quick-Check Predicate (Equations (67)–(68)) -/

section QuickCheckDefs

/-- Reduced polyhedral active set $\mathbb{A}_{\mathrm{red}}$ (Equation (67), `main.tex:955`) of
constraints $A_j u \le b_j + F_j x_0$ identically saturated by `uLaw` across `CR`. -/
@[nolint defsWithUnderscore]
def czReducedActiveSet {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (uLaw : (n → ℝ) → (U → ℝ)) (CR : Set (n → ℝ)) : Set q :=
  {j : q | ∀ x₀ ∈ CR, (A *ᵥ uLaw x₀) j = b j + (F *ᵥ x₀) j}

/-- Definitional unfolding of `czReducedActiveSet`. -/
theorem czReducedActiveSet_def {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (uLaw : (n → ℝ) → (U → ℝ)) (CR : Set (n → ℝ)) :
    czReducedActiveSet A b F uLaw CR =
      {j : q | ∀ x₀ ∈ CR, (A *ᵥ uLaw x₀) j = b j + (F *ᵥ x₀) j} := by rfl

/-- Membership characterization for `czReducedActiveSet`. -/
@[simp, grind =]
theorem mem_czReducedActiveSet_iff {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (uLaw : (n → ℝ) → (U → ℝ)) (CR : Set (n → ℝ)) (j : q) :
    j ∈ czReducedActiveSet A b F uLaw CR ↔
      ∀ x₀ ∈ CR, (A *ᵥ uLaw x₀) j = b j + (F *ᵥ x₀) j := Iff.rfl

/-- Shrinking the critical region `CR` enlarges `czReducedActiveSet`. -/
theorem czReducedActiveSet_antitone {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ) (uLaw : (n → ℝ) → (U → ℝ)) :
    Antitone (czReducedActiveSet A b F uLaw) :=
  fun _ _ hsub _ hj x₀ hx₀ ↦ hj x₀ (hsub hx₀)

/-- Necessary single-facet transition condition checked in Proposition 4.9
and Algorithm 1 Step 19 (`main.tex:999`). -/
@[nolint defsWithUnderscore]
def czQuickCheckCond {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (uLaw_A uLaw_Abar : (n → ℝ) → (U → ℝ)) (CR_A CR_Abar : Set (n → ℝ)) : Prop :=
  ∃ j : q,
    czReducedActiveSet A b F uLaw_Abar CR_Abar =
      czReducedActiveSet A b F uLaw_A CR_A ∪ {j}

/-- Definitional unfolding of `czQuickCheckCond`. -/
theorem czQuickCheckCond_def {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (uLaw_A uLaw_Abar : (n → ℝ) → (U → ℝ)) (CR_A CR_Abar : Set (n → ℝ)) :
    czQuickCheckCond A b F uLaw_A uLaw_Abar CR_A CR_Abar =
      (∃ j : q,
        czReducedActiveSet A b F uLaw_Abar CR_Abar =
          czReducedActiveSet A b F uLaw_A CR_A ∪ {j}) := by rfl

/-- Equivalence characterization for `czQuickCheckCond`. -/
theorem czQuickCheckCond_iff {q U n : Type*} [Fintype U] [Fintype n]
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (uLaw_A uLaw_Abar : (n → ℝ) → (U → ℝ)) (CR_A CR_Abar : Set (n → ℝ)) :
    czQuickCheckCond A b F uLaw_A uLaw_Abar CR_A CR_Abar ↔
      ∃ j : q,
        czReducedActiveSet A b F uLaw_Abar CR_Abar =
          czReducedActiveSet A b F uLaw_A CR_A ∪ {j} := Iff.rfl

/-- `czQuickCheckCond` implies $\mathbb{A}_{\mathrm{red}} \subseteq
\bar{\mathbb{A}}_{\mathrm{red}}$. -/
theorem czQuickCheckCond_subset {q U n : Type*} [Fintype U] [Fintype n]
    {A : Matrix q U ℝ} {b : q → ℝ} {F : Matrix q n ℝ}
    {uLaw_A uLaw_Abar : (n → ℝ) → (U → ℝ)} {CR_A CR_Abar : Set (n → ℝ)}
    (hqc : czQuickCheckCond A b F uLaw_A uLaw_Abar CR_A CR_Abar) :
    czReducedActiveSet A b F uLaw_A CR_A ⊆ czReducedActiveSet A b F uLaw_Abar CR_Abar := by
  obtain ⟨j, hj⟩ := hqc
  rw [hj]
  exact Set.subset_union_left

end QuickCheckDefs

/-! ### Convexity of `czCriticalRegionStrict` and KKT Facet Necessity -/

section StrictCriticalRegionNecessity

/-- Every strict-complementarity critical region `czCriticalRegionStrict` is convex in
$\mathbb{R}^n$. -/
theorem convex_czCriticalRegionStrict {D n nc A I d : Type*}
    [Fintype D] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (YI : Matrix I D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ) (κ1 : d ⊕ (nc ⊕ A) → ℝ)
    (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (SA : Matrix (nc ⊕ A) n ℝ) (sA : nc ⊕ A → ℝ) :
    Convex ℝ (czCriticalRegionStrict YI Kinv κ1 κ2 SA sA) := by
  intro x₀ hx₀ y₀ hy₀ a b ha hb hab
  rw [czCriticalRegionStrict_def] at hx₀ hy₀ ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hxi := hx₀.1 i
    have hyi := hy₀.1 i
    have hlin : ((YI * Kinv * κ2) *ᵥ (a • x₀ + b • y₀) + (YI * Kinv) *ᵥ κ1) i =
        a * ((YI * Kinv * κ2) *ᵥ x₀ + (YI * Kinv) *ᵥ κ1) i +
          b * ((YI * Kinv * κ2) *ᵥ y₀ + (YI * Kinv) *ᵥ κ1) i := by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * ((YI * Kinv * κ2) *ᵥ x₀) i + b * ((YI * Kinv * κ2) *ᵥ y₀) i +
            ((YI * Kinv) *ᵥ κ1) i
          = a * ((YI * Kinv * κ2) *ᵥ x₀) i + b * ((YI * Kinv * κ2) *ᵥ y₀) i +
              (a + b) * ((YI * Kinv) *ᵥ κ1) i := by rw [hab, one_mul]
        _ = a * (((YI * Kinv * κ2) *ᵥ x₀) i + ((YI * Kinv) *ᵥ κ1) i) +
              b * (((YI * Kinv * κ2) *ᵥ y₀) i + ((YI * Kinv) *ᵥ κ1) i) := by ring
    rw [hlin]
    nlinarith
  · have hxj := hx₀.2 j
    have hyj := hy₀.2 j
    have hlin : (czMatrixS2 SA *ᵥ (a • x₀ + b • y₀) + czVecs2 sA) j =
        a * (czMatrixS2 SA *ᵥ x₀ + czVecs2 sA) j +
          b * (czMatrixS2 SA *ᵥ y₀ + czVecs2 sA) j := by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * (czMatrixS2 SA *ᵥ x₀) j + b * (czMatrixS2 SA *ᵥ y₀) j + czVecs2 sA j
          = a * (czMatrixS2 SA *ᵥ x₀) j + b * (czMatrixS2 SA *ᵥ y₀) j +
              (a + b) * czVecs2 sA j := by rw [hab, one_mul]
        _ = a * ((czMatrixS2 SA *ᵥ x₀) j + czVecs2 sA j) +
              b * ((czMatrixS2 SA *ᵥ y₀) j + czVecs2 sA j) := by ring
    rw [hlin]
    by_cases ha0 : 0 < a
    · have h1 : 0 < a * (czMatrixS2 SA *ᵥ x₀ + czVecs2 sA) j := mul_pos ha0 hxj
      have h2 : 0 ≤ b * (czMatrixS2 SA *ᵥ y₀ + czVecs2 sA) j := mul_nonneg hb hyj.le
      linarith
    · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
      have hb_eq : b = 1 := by linarith
      rw [ha_eq, hb_eq, zero_mul, one_mul, zero_add]
      exact hyj

private lemma mpqpObj_subst_affine {D U n : Type*} [Fintype D] [Fintype U] [Fintype n]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQsymm : Qtilde.IsSymm)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (x₀ : n → ℝ) (ξ : D → ℝ) :
    mpqpObj Qtilde Htilde x₀ (cD + GD *ᵥ ξ) =
      (1 / 2 : ℝ) * (ξ ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) +
        x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξ) + x₀ ⬝ᵥ (Htilde *ᵥ cD) +
        (1 / 2 : ℝ) * (cD ⬝ᵥ (Qtilde *ᵥ cD)) := by
  have hsym : (GD *ᵥ ξ) ⬝ᵥ (Qtilde *ᵥ cD) = cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) := by
    conv_lhs =>
      rw [dotProduct_comm, ← hQsymm.eq, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  have hquad : (GD *ᵥ ξ) ⬝ᵥ (Qtilde *ᵥ (GD *ᵥ ξ)) = ξ ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ) := by
    rw [dotProduct_transpose_mul_mul_mulVec]
  rw [mpqpObj_def]
  change (1 / 2 : ℝ) * ((cD + GD *ᵥ ξ) ⬝ᵥ (Qtilde *ᵥ (cD + GD *ᵥ ξ))) +
      x₀ ⬝ᵥ (Htilde *ᵥ (cD + GD *ᵥ ξ)) = _
  rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    hsym, hquad, mulVec_mulVec, mulVec_mulVec]
  ring

private lemma kkt_primal_grad_ne_zero_of_mem_strict {D U n nc q d : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc] [DecidableEq nc]
    [Fintype d] [DecidableEq d]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (Abar : Set (D ⊕ D)) [DecidablePred (· ∈ Abar)] [DecidableEq Abar] (hAbar_ne : Abar.Nonempty)
    (ZAbar : Matrix D d ℝ) (KinvAbar : Matrix D (d ⊕ (nc ⊕ Abar)) ℝ)
    (hproj : ∀ (x₀ : n → ℝ) (u : U → ℝ),
      (∃ ξ : D → ℝ,
        FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
        hypercubeMatrix D *ᵥ ξ - 1 ≤ 0 ∧
        cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀)
    (hZ_ker : ∀ z : D → ℝ,
      (czMatrixT FD (activeRows (hypercubeMatrix D) Abar))ᵀ *ᵥ z = 0 ↔
        ∃ v : d → ℝ, ZAbar *ᵥ v = z)
    (hT_inj : Function.Injective (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).mulVec)
    (hK1 : czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix D) Abar) ZAbar * KinvAbar = 1)
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ czCriticalRegionStrict (inactiveRows (hypercubeMatrix D) Abar) KinvAbar
      (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
      (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
      (czMatrixS GD Qtilde Htilde
        (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czVecs GD Qtilde cD
        (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar))) :
    let κ1Abar := czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar
    let κ2Abar := czKappa2 (A := Abar) GD Htilde θ2D ZAbar
    let uStar := czOptInputLaw cD GD KinvAbar κ1Abar κ2Abar x₀
    A *ᵥ uStar ≤ b + F *ᵥ x₀ ∧
      (∀ u : U → ℝ, A *ᵥ u ≤ b + F *ᵥ x₀ →
        mpqpObj Qtilde Htilde x₀ uStar ≤ mpqpObj Qtilde Htilde x₀ u) ∧
      Qtilde *ᵥ uStar + Htildeᵀ *ᵥ x₀ ≠ 0 := by
  intro κ1Abar κ2Abar uStar
  rw [czCriticalRegionStrict_def] at hx₀
  let YAbar := activeRows (hypercubeMatrix D) Abar
  let Tpinv := (czMatrixT FD YAbar).pinv
  let ξStar := czOptGenLaw KinvAbar κ1Abar κ2Abar x₀
  have hKξ : czMatrixK GD Qtilde FD YAbar ZAbar *ᵥ ξStar = κ2Abar *ᵥ x₀ + κ1Abar := by
    dsimp only [ξStar]
    rw [czOptGenLaw_def, mulVec_mulVec, hK1, one_mulVec]
  obtain ⟨hstat_red, hFDStar, hYAStar⟩ :=
    (czMatrixK_mulVec_eq_iff GD Qtilde Htilde cD FD θ1D θ2D YAbar ZAbar x₀ ξStar).mp hKξ
  let w := -((GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀)
  have hw : ZAbarᵀ *ᵥ w = 0 := by
    dsimp only [w]
    rw [mulVec_neg, hstat_red, neg_zero]
  obtain ⟨y, hy⟩ :=
    exists_mulVec_eq_of_transpose_mulVec_eq_zero (czMatrixT FD YAbar) ZAbar hZ_ker hw
  let lam : nc → ℝ := y ∘ Sum.inl
  let muAbar : Abar → ℝ := y ∘ Sum.inr
  have hy_eq : Sum.elim lam muAbar = y := by ext (i | a) <;> rfl
  have hstat : (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD + (GDᵀ * Htildeᵀ) *ᵥ x₀ +
      FDᵀ *ᵥ lam + YAbarᵀ *ᵥ muAbar = 0 := by
    rw [add_assoc _ (FDᵀ *ᵥ lam) (YAbarᵀ *ᵥ muAbar), ← czMatrixT_mulVec_sumElim FD YAbar lam muAbar,
      hy_eq, hy]
    dsimp only [w]
    exact add_neg_cancel _
  have hTpinv : Tpinv * czMatrixT FD YAbar = 1 := pinv_mul_self_of_mulVec_injective hT_inj
  have hdual := czDualLaw_eq_of_stationarity GD Qtilde Htilde cD FD YAbar hTpinv KinvAbar
    κ1Abar κ2Abar x₀ lam muAbar hstat
  have hmu_eq : muAbar =
      czMatrixS2 (czMatrixS GD Qtilde Htilde Tpinv KinvAbar κ2Abar) *ᵥ x₀ +
        czVecs2 (czVecs GD Qtilde cD Tpinv KinvAbar κ1Abar) := by
    ext a
    have ha := congr_fun hdual (Sum.inr a)
    rw [Sum.elim_inr, czDualLaw_def, Pi.add_apply] at ha
    rw [ha, Pi.add_apply, czMatrixS2_def, czVecs2_def]
    rfl
  have hmu_pos : ∀ a : Abar, 0 < muAbar a := fun a ↦ by
    rw [hmu_eq]
    exact hx₀.2 a
  have hmu_nn : 0 ≤ muAbar := fun a ↦ (hmu_pos a).le
  have hYIStar : inactiveRows (hypercubeMatrix D) Abar *ᵥ ξStar - 1 ≤ 0 := by
    intro i
    have hi := hx₀.1 i
    dsimp only [ξStar]
    rw [czOptGenLaw_def]
    simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply, Pi.sub_apply,
      Pi.one_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hYStar : hypercubeMatrix D *ᵥ ξStar - 1 ≤ 0 :=
    (mulVec_sub_one_le_zero_iff_activeRows_and_inactiveRows _ Abar ξStar).mpr
      ⟨by rw [hYAStar], hYIStar⟩
  have huStar_eq : cD + GD *ᵥ ξStar = uStar :=
    czOptInputLaw_eq_add_mulVec_czOptGenLaw cD GD KinvAbar κ1Abar κ2Abar x₀
  have hQsymm : Qtilde.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  refine ⟨?_, ?_, ?_⟩
  · exact (hproj x₀ uStar).mp ⟨ξStar, hFDStar, hYStar, huStar_eq⟩
  · intro u hu
    obtain ⟨ξ, hFD, hY, rfl⟩ := (hproj x₀ u).mpr hu
    have hle := czLiftedQuadObj_le_of_kkt GD hQ.posSemidef Htilde cD FD θ1D θ2D Abar x₀
      ξStar ξ lam muAbar hstat hFDStar hYAStar hmu_nn hFD hY
    rw [← huStar_eq, mpqpObj_subst_affine GD hQsymm Htilde cD x₀ ξStar,
      mpqpObj_subst_affine GD hQsymm Htilde cD x₀ ξ]
    linarith
  · intro hg0
    have hGDg : (GDᵀ * Qtilde * GD) *ᵥ ξStar + (GDᵀ * Qtilde) *ᵥ cD +
        (GDᵀ * Htildeᵀ) *ᵥ x₀ = 0 := by
      have hmul := congrArg (GDᵀ *ᵥ ·) hg0
      rw [← huStar_eq, mulVec_zero, mulVec_add, mulVec_add, mulVec_add, mulVec_mulVec,
        mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        add_comm ((GDᵀ * Qtilde) *ᵥ cD) ((GDᵀ * Qtilde * GD) *ᵥ ξStar)] at hmul
      exact hmul
    rw [hGDg, zero_add, ← czMatrixT_mulVec_sumElim FD YAbar lam muAbar] at hstat
    have hzero : Sum.elim lam muAbar = 0 :=
      hT_inj (by rw [hstat, mulVec_zero])
    obtain ⟨a₀, ha₀⟩ := hAbar_ne
    have hpos := hmu_pos ⟨a₀, ha₀⟩
    have h0 : muAbar ⟨a₀, ha₀⟩ = 0 := by
      simpa using congr_fun hzero (Sum.inr ⟨a₀, ha₀⟩)
    linarith

private lemma exists_saturated_of_mem_strict {D U n nc q d : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc] [DecidableEq nc]
    [Finite q] [Fintype d] [DecidableEq d]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (Abar : Set (D ⊕ D)) [DecidablePred (· ∈ Abar)] [DecidableEq Abar] (hAbar_ne : Abar.Nonempty)
    (ZAbar : Matrix D d ℝ) (KinvAbar : Matrix D (d ⊕ (nc ⊕ Abar)) ℝ)
    (hproj : ∀ (x₀ : n → ℝ) (u : U → ℝ),
      (∃ ξ : D → ℝ,
        FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
        hypercubeMatrix D *ᵥ ξ - 1 ≤ 0 ∧
        cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀)
    (hZ_ker : ∀ z : D → ℝ,
      (czMatrixT FD (activeRows (hypercubeMatrix D) Abar))ᵀ *ᵥ z = 0 ↔
        ∃ v : d → ℝ, ZAbar *ᵥ v = z)
    (hT_inj : Function.Injective (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).mulVec)
    (hK1 : czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix D) Abar) ZAbar * KinvAbar = 1)
    {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ czCriticalRegionStrict (inactiveRows (hypercubeMatrix D) Abar) KinvAbar
      (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
      (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
      (czMatrixS GD Qtilde Htilde
        (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czVecs GD Qtilde cD
        (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar))) :
    let κ1Abar := czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar
    let κ2Abar := czKappa2 (A := Abar) GD Htilde θ2D ZAbar
    let uStar := czOptInputLaw cD GD KinvAbar κ1Abar κ2Abar x₀
    ∃ j : q, b j + (F *ᵥ x₀) j ≤ (A *ᵥ uStar) j := by
  intro κ1Abar κ2Abar uStar
  have := Fintype.ofFinite q
  obtain ⟨_, hmin, hg_ne⟩ := kkt_primal_grad_ne_zero_of_mem_strict GD hQ Htilde cD FD θ1D θ2D
    A b F Abar hAbar_ne ZAbar KinvAbar hproj hZ_ker hT_inj hK1 hx₀
  by_contra hnone
  push Not at hnone
  let g := Qtilde *ᵥ uStar + Htildeᵀ *ᵥ x₀
  have hα_pos : 0 < g ⬝ᵥ g := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg_ne
    have hsq : 0 < g i₀ * g i₀ := mul_self_pos.mpr hi₀
    have hle : g i₀ * g i₀ ≤ g ⬝ᵥ g := Finset.single_le_sum (f := fun i : U ↦ g i * g i)
      (fun i _ ↦ mul_self_nonneg (g i)) (Finset.mem_univ i₀)
    linarith
  have hβ_pos : 0 < g ⬝ᵥ (Qtilde *ᵥ g) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hg_ne
  let α := g ⬝ᵥ g
  let β := g ⬝ᵥ (Qtilde *ᵥ g)
  have ht_exists : ∃ t : ℝ, 0 < t ∧ t ≤ α / (2 * β) ∧
      ∀ j : q, t * (-(A *ᵥ g) j) ≤ b j + (F *ᵥ x₀) j - (A *ᵥ uStar) j := by
    by_cases hq : Nonempty q
    · have huniv : (Finset.univ : Finset q).Nonempty := Finset.univ_nonempty
      let δ : q → ℝ := fun j ↦ (b j + (F *ᵥ x₀) j - (A *ᵥ uStar) j) / (1 + |(A *ᵥ g) j|)
      have hδ_pos : ∀ j : q, 0 < δ j := fun j ↦ by
        have hnum : 0 < b j + (F *ᵥ x₀) j - (A *ᵥ uStar) j := sub_pos.mpr (hnone j)
        have hden : 0 < 1 + |(A *ᵥ g) j| := by positivity
        exact div_pos hnum hden
      let δmin := (Finset.univ : Finset q).inf' huniv δ
      have hδmin_pos : 0 < δmin :=
        (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hδ_pos j
      refine ⟨min δmin (α / (2 * β)), lt_min hδmin_pos (by positivity), min_le_right _ _,
        fun j ↦ ?_⟩
      have ht_le_δj : min δmin (α / (2 * β)) ≤ δ j :=
        (min_le_left _ _).trans (Finset.inf'_le δ (Finset.mem_univ j))
      have hden_pos : 0 < 1 + |(A *ᵥ g) j| := by positivity
      have hneg_le : -(A *ᵥ g) j ≤ 1 + |(A *ᵥ g) j| :=
        (neg_le_abs ((A *ᵥ g) j)).trans (le_add_of_nonneg_left zero_le_one)
      have ht_nonneg : 0 ≤ min δmin (α / (2 * β)) :=
        (lt_min hδmin_pos (by positivity)).le
      calc min δmin (α / (2 * β)) * (-(A *ᵥ g) j)
          ≤ min δmin (α / (2 * β)) * (1 + |(A *ᵥ g) j|) :=
            mul_le_mul_of_nonneg_left hneg_le ht_nonneg
        _ ≤ δ j * (1 + |(A *ᵥ g) j|) :=
            mul_le_mul_of_nonneg_right ht_le_δj hden_pos.le
        _ = b j + (F *ᵥ x₀) j - (A *ᵥ uStar) j := div_mul_cancel₀ _ hden_pos.ne'
    · exact ⟨α / (2 * β), by positivity, le_rfl, fun j ↦ False.elim (hq ⟨j⟩)⟩
  obtain ⟨t, ht_pos, ht_le, ht_feas⟩ := ht_exists
  let u := uStar + (-t) • g
  have hu_feas : A *ᵥ u ≤ b + F *ᵥ x₀ := by
    intro j
    dsimp only [u]
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hj := ht_feas j
    linarith
  have hQsymm : Qtilde.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hobj_sub : mpqpObj Qtilde Htilde x₀ u - mpqpObj Qtilde Htilde x₀ uStar =
      t * (-α + (1 / 2 : ℝ) * t * β) := by
    rw [mpqpObj_eq_qpObj, mpqpObj_eq_qpObj]
    dsimp only [u]
    rw [Optimization.qpObj_add hQsymm (Htildeᵀ *ᵥ x₀) uStar ((-t) • g)]
    have hgrad_eq : Htildeᵀ *ᵥ x₀ + Qtilde *ᵥ uStar = g := by
      dsimp only [g]
      exact add_comm _ _
    rw [hgrad_eq, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    dsimp only [α, β]
    ring
  have hquad_lt : -α + (1 / 2 : ℝ) * t * β < 0 := by
    have h1 : (1 / 2 : ℝ) * t * β ≤ (1 / 2 : ℝ) * (α / (2 * β)) * β := by
      have hβ0 : 0 ≤ (1 / 2 : ℝ) * β := by positivity
      calc (1 / 2 : ℝ) * t * β = ((1 / 2 : ℝ) * β) * t := by ring
        _ ≤ ((1 / 2 : ℝ) * β) * (α / (2 * β)) := mul_le_mul_of_nonneg_left ht_le hβ0
        _ = (1 / 2 : ℝ) * (α / (2 * β)) * β := by ring
    have h2 : (1 / 2 : ℝ) * (α / (2 * β)) * β = α / 4 := by
      calc (1 / 2 : ℝ) * (α / (2 * β)) * β = (α / 4) * (β / β) := by ring
        _ = α / 4 := by rw [div_self hβ_pos.ne', mul_one]
    linarith
  have hlt : mpqpObj Qtilde Htilde x₀ u < mpqpObj Qtilde Htilde x₀ uStar := by
    have hneg : t * (-α + (1 / 2 : ℝ) * t * β) < 0 := mul_neg_of_pos_of_neg ht_pos hquad_lt
    linarith
  have hle := hmin u hu_feas
  linarith

private lemma centerMass_affine_apply {q U n : Type*} [Fintype U] [Fintype n]
    (M : Matrix q U ℝ) (K : Matrix U n ℝ) (v : U → ℝ) (w : q → ℝ) (x : q → (n → ℝ))
    (t : Finset q) (hw : ∑ j ∈ t, w j = 1) (k : q) :
    (M *ᵥ (K *ᵥ (∑ j ∈ t, w j • x j) + v)) k =
      ∑ j ∈ t, w j * (M *ᵥ (K *ᵥ x j + v)) k := by
  have hsum_vec : M *ᵥ (K *ᵥ (∑ j ∈ t, w j • x j) + v) =
      ∑ j ∈ t, w j • (M *ᵥ (K *ᵥ x j + v)) := by
    calc M *ᵥ (K *ᵥ (∑ j ∈ t, w j • x j) + v)
        = (M * K) *ᵥ (∑ j ∈ t, w j • x j) + M *ᵥ v := by
          rw [mulVec_add, mulVec_mulVec]
      _ = ∑ j ∈ t, w j • ((M * K) *ᵥ x j) + (∑ j ∈ t, w j) • (M *ᵥ v) := by
          rw [mulVec_sum, hw, one_smul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mulVec_smul]
      _ = ∑ j ∈ t, w j • ((M * K) *ᵥ x j + M *ᵥ v) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_add]
      _ = ∑ j ∈ t, w j • (M *ᵥ (K *ᵥ x j + v)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mulVec_add, mulVec_mulVec]
  rw [hsum_vec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]

private lemma centerMass_rhs_apply {q n : Type*} [Fintype n]
    (b : q → ℝ) (F : Matrix q n ℝ) (w : q → ℝ) (x : q → (n → ℝ))
    (t : Finset q) (hw : ∑ j ∈ t, w j = 1) (k : q) :
    b k + (F *ᵥ (∑ j ∈ t, w j • x j)) k =
      ∑ j ∈ t, w j * (b k + (F *ᵥ x j) k) := by
  have hsum : F *ᵥ (∑ j ∈ t, w j • x j) = ∑ j ∈ t, w j • (F *ᵥ x j) := by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_smul]
  rw [hsum, Finset.sum_apply]
  calc b k + ∑ j ∈ t, (w j • (F *ᵥ x j)) k
      = (∑ j ∈ t, w j) * b k + ∑ j ∈ t, w j * (F *ᵥ x j) k := by
        rw [hw, one_mul]
        simp only [Pi.smul_apply, smul_eq_mul]
    _ = ∑ j ∈ t, (w j * b k + w j * (F *ᵥ x j) k) := by
        rw [Finset.sum_mul, Finset.sum_add_distrib]
    _ = ∑ j ∈ t, w j * (b k + (F *ᵥ x j) k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **Genuine KKT + exact-projection necessary condition on `czCriticalRegionStrict`**:
for any strictly convex lifted constrained-zonotope mpQP (`Qtilde.PosDef`, exact polyhedral
projection `hproj`, null-space basis `hZ_ker`, LICQ `hT_inj`, KKT right-inverse `hK1`) and
nonempty active set `Abar`, if `czCriticalRegionStrict` is nonempty then the reduced polyhedral
active set `czReducedActiveSet` on `czCriticalRegionStrict` is nonempty. -/
theorem czReducedActiveSet_nonempty_of_strictCriticalRegion {D U n nc q d : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc] [DecidableEq nc]
    [Finite q] [Fintype d] [DecidableEq d]
    (GD : Matrix U D ℝ) {Qtilde : Matrix U U ℝ} (hQ : Qtilde.PosDef)
    (Htilde : Matrix n U ℝ) (cD : U → ℝ) (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (A : Matrix q U ℝ) (b : q → ℝ) (F : Matrix q n ℝ)
    (Abar : Set (D ⊕ D)) [DecidablePred (· ∈ Abar)] [DecidableEq Abar] (hAbar_ne : Abar.Nonempty)
    (ZAbar : Matrix D d ℝ) (KinvAbar : Matrix D (d ⊕ (nc ⊕ Abar)) ℝ)
    (hproj : ∀ (x₀ : n → ℝ) (u : U → ℝ),
      (∃ ξ : D → ℝ,
        FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
        hypercubeMatrix D *ᵥ ξ - 1 ≤ 0 ∧
        cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀)
    (hZ_ker : ∀ z : D → ℝ,
      (czMatrixT FD (activeRows (hypercubeMatrix D) Abar))ᵀ *ᵥ z = 0 ↔
        ∃ v : d → ℝ, ZAbar *ᵥ v = z)
    (hT_inj : Function.Injective (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).mulVec)
    (hK1 : czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix D) Abar) ZAbar * KinvAbar = 1)
    (hCR_ne : (czCriticalRegionStrict (inactiveRows (hypercubeMatrix D) Abar) KinvAbar
      (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
      (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
      (czMatrixS GD Qtilde Htilde
        (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czVecs GD Qtilde cD
        (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar))).Nonempty) :
    (czReducedActiveSet A b F
      (czOptInputLaw cD GD KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czCriticalRegionStrict (inactiveRows (hypercubeMatrix D) Abar) KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
        (czMatrixS GD Qtilde Htilde
          (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
          (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
        (czVecs GD Qtilde cD
          (czMatrixT FD (activeRows (hypercubeMatrix D) Abar)).pinv KinvAbar
          (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)))).Nonempty := by
  classical
  have := Fintype.ofFinite q
  let YAbar := activeRows (hypercubeMatrix D) Abar
  let YIbar := inactiveRows (hypercubeMatrix D) Abar
  let κ1Abar := czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar
  let κ2Abar := czKappa2 (A := Abar) GD Htilde θ2D ZAbar
  let SAbar := czMatrixS GD Qtilde Htilde (czMatrixT FD YAbar).pinv KinvAbar κ2Abar
  let sAbar := czVecs GD Qtilde cD (czMatrixT FD YAbar).pinv KinvAbar κ1Abar
  let CR := czCriticalRegionStrict YIbar KinvAbar κ1Abar κ2Abar SAbar sAbar
  let uLaw := czOptInputLaw cD GD KinvAbar κ1Abar κ2Abar
  by_contra hnot
  obtain ⟨x₀, hx₀⟩ := hCR_ne
  obtain ⟨j₀, _⟩ := exists_saturated_of_mem_strict GD hQ Htilde cD FD θ1D θ2D A b F Abar hAbar_ne
    ZAbar KinvAbar hproj hZ_ker hT_inj hK1 hx₀
  have hq_pos : 0 < (Fintype.card q : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j₀⟩
  have hlt_all : ∀ j : q, ∃ x ∈ CR, (A *ᵥ uLaw x) j < b j + (F *ᵥ x) j := by
    intro j
    have hj_not : j ∉ czReducedActiveSet A b F uLaw CR := fun hj ↦ hnot ⟨j, hj⟩
    rw [mem_czReducedActiveSet_iff] at hj_not
    push Not at hj_not
    obtain ⟨x, hxCR, hne⟩ := hj_not
    obtain ⟨hfeas, _, _⟩ := kkt_primal_grad_ne_zero_of_mem_strict GD hQ Htilde cD FD θ1D θ2D
      A b F Abar hAbar_ne ZAbar KinvAbar hproj hZ_ker hT_inj hK1 hxCR
    exact ⟨x, hxCR, lt_of_le_of_ne (hfeas j) hne⟩
  choose x hx_mem hx_lt using hlt_all
  let w : q → ℝ := fun _ ↦ (1 : ℝ) / (Fintype.card q : ℝ)
  have hw_nn : ∀ j ∈ (Finset.univ : Finset q), 0 ≤ w j := fun _ _ ↦ by positivity
  have hw_pos : ∀ j : q, 0 < w j := fun _ ↦ by positivity
  have hw_sum : ∑ j ∈ (Finset.univ : Finset q), w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hq_pos.ne']
  have hconv : Convex ℝ CR := convex_czCriticalRegionStrict YIbar KinvAbar κ1Abar κ2Abar SAbar sAbar
  have hxbar_mem : (Finset.univ : Finset q).centerMass w x ∈ CR :=
    hconv.centerMass_mem hw_nn (by rw [hw_sum]; exact zero_lt_one) fun j _ ↦ hx_mem j
  have hxbar_eq : (Finset.univ : Finset q).centerMass w x = ∑ j ∈ Finset.univ, w j • x j :=
    Finset.centerMass_eq_of_sum_1 Finset.univ (w := w) x hw_sum
  let xbar := (Finset.univ : Finset q).centerMass w x
  have hbar_lt : ∀ k : q, (A *ᵥ uLaw xbar) k < b k + (F *ᵥ xbar) k := by
    intro k
    have hLHS : (A *ᵥ uLaw xbar) k = ∑ j ∈ Finset.univ, w j * (A *ᵥ uLaw (x j)) k := by
      dsimp only [uLaw, xbar]
      rw [czOptInputLaw_def, hxbar_eq, centerMass_affine_apply A (GD * KinvAbar * κ2Abar)
        (cD + GD *ᵥ (KinvAbar *ᵥ κ1Abar)) w x Finset.univ hw_sum k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [czOptInputLaw_def]
    have hRHS : b k + (F *ᵥ xbar) k = ∑ j ∈ Finset.univ, w j * (b k + (F *ᵥ x j) k) := by
      dsimp only [xbar]
      rw [hxbar_eq]
      exact centerMass_rhs_apply b F w x Finset.univ hw_sum k
    rw [hLHS, hRHS]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · obtain ⟨hfeas_j, _, _⟩ := kkt_primal_grad_ne_zero_of_mem_strict GD hQ Htilde cD FD θ1D θ2D
        A b F Abar hAbar_ne ZAbar KinvAbar hproj hZ_ker hT_inj hK1 (hx_mem j)
      exact mul_le_mul_of_nonneg_left (hfeas_j k) (hw_nn j (Finset.mem_univ j))
    · exact mul_lt_mul_of_pos_left (hx_lt k) (hw_pos k)
  obtain ⟨k₀, hk₀⟩ := exists_saturated_of_mem_strict GD hQ Htilde cD FD θ1D θ2D A b F Abar
    hAbar_ne ZAbar KinvAbar hproj hZ_ker hT_inj hK1 hxbar_mem
  exact (not_lt_of_ge hk₀) (hbar_lt k₀)

end StrictCriticalRegionNecessity

/-! ### Non-Degenerate Producer for `czQuickCheckCond` & Proposition 4.9 Counterexample -/

section NonVacuousAndErratum

private lemma czMatrixS_mulVec_add_czVecs {D U n nc A d : Type*}
    [Fintype D] [Fintype U] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) :
    czMatrixS GD Qtilde Htilde Tpinv Kinv κ2 *ᵥ x₀ + czVecs GD Qtilde cD Tpinv Kinv κ1 =
      (-Tpinv * GDᵀ) *ᵥ (Qtilde *ᵥ (GD *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ + cD) + Htildeᵀ *ᵥ x₀) := by
  rw [czMatrixS_def, czVecs_def, czOptGenLaw_def]
  simp only [Matrix.mul_add, add_mulVec, mulVec_add, Matrix.mul_assoc, mulVec_mulVec]
  abel

private lemma czMatrixS2_mulVec_add_czVecs2_apply {D U n nc A d : Type*}
    [Fintype D] [Fintype U] [Fintype n] [Fintype nc] [Fintype A] [Fintype d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (Tpinv : Matrix (nc ⊕ A) D ℝ) (Kinv : Matrix D (d ⊕ (nc ⊕ A)) ℝ)
    (κ1 : d ⊕ (nc ⊕ A) → ℝ) (κ2 : Matrix (d ⊕ (nc ⊕ A)) n ℝ) (x₀ : n → ℝ) (a : A) :
    (czMatrixS2 (czMatrixS GD Qtilde Htilde Tpinv Kinv κ2) *ᵥ x₀ +
      czVecs2 (czVecs GD Qtilde cD Tpinv Kinv κ1)) a =
      ((-Tpinv * GDᵀ) *ᵥ
        (Qtilde *ᵥ (GD *ᵥ czOptGenLaw Kinv κ1 κ2 x₀ + cD) + Htildeᵀ *ᵥ x₀)) (Sum.inr a) := by
  rw [← czMatrixS_mulVec_add_czVecs GD Qtilde Htilde cD Tpinv Kinv κ1 κ2 x₀,
    czMatrixS2_def, czVecs2_def]
  rfl

/-- **Non-degenerate witness for `czQuickCheckCond`**: constructs a 1D full-dimensional adjacent
parent→child explicit MPC pair ($D = U = n = 1, \bar{n}_c = 0$, $\tilde{Q} = [1] \succ 0$,
$\tilde{H} = [-1]$, $c_{\mathcal{D}} = 0$, $G_{\mathcal{D}} = [1]$, projecting identically onto
$[-1, 1]$) with parent active set $\mathbb{A} = \emptyset$ ($\mathrm{CR}_{(\mathbb{A})} =
[-1, 1]$, $\mathbb{A}_{\mathrm{red}} = \emptyset$) and child active set
$\bar{\mathbb{A}} = \{\mathrm{Sum.inl}\; 0\}$ ($\mathrm{CR}_{(\bar{\mathbb{A}})} = [1, \infty)$,
$\mathrm{CR}_{(\bar{\mathbb{A}})}^{\circ} = (1, \infty)$, $\bar{\mathbb{A}}_{\mathrm{red}} =
\{\mathrm{Sum.inl}\; 0\}$), verifying all Proposition 4.1 standing hypotheses and
`czQuickCheckCond`. -/
theorem czQuickCheckCond_nonvacuous :
    let GD : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qtilde : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Htilde : Matrix (Fin 1) (Fin 1) ℝ := -1
    let cD : Fin 1 → ℝ := 0
    let FD : Matrix Empty (Fin 1) ℝ := 0
    let θ1D : Empty → ℝ := 0
    let θ2D : Matrix Empty (Fin 1) ℝ := 0
    let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := hypercubeMatrix (Fin 1)
    let b : Fin 1 ⊕ Fin 1 → ℝ := 1
    let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
    let AsetFin : Finset (Fin 1 ⊕ Fin 1) := ∅
    let AbarFin : Finset (Fin 1 ⊕ Fin 1) := {Sum.inl 0}
    let Aset : Set (Fin 1 ⊕ Fin 1) := AsetFin
    let Abar : Set (Fin 1 ⊕ Fin 1) := AbarFin
    ∃ (ZA : Matrix (Fin 1) (Fin 1) ℝ) (ZAbar : Matrix (Fin 1) Empty ℝ)
      (KinvA : Matrix (Fin 1) (Fin 1 ⊕ (Empty ⊕ ↑Aset)) ℝ)
      (KinvAbar : Matrix (Fin 1) (Empty ⊕ (Empty ⊕ ↑Abar)) ℝ),
      let YA := activeRows (hypercubeMatrix (Fin 1)) Aset
      let YI := inactiveRows (hypercubeMatrix (Fin 1)) Aset
      let YAbar := activeRows (hypercubeMatrix (Fin 1)) Abar
      let YIbar := inactiveRows (hypercubeMatrix (Fin 1)) Abar
      let κ1A := czKappa1 (A := Aset) GD Qtilde cD θ1D ZA
      let κ2A := czKappa2 (A := Aset) GD Htilde θ2D ZA
      let SA := czMatrixS GD Qtilde Htilde (czMatrixT FD YA).pinv KinvA κ2A
      let sA := czVecs GD Qtilde cD (czMatrixT FD YA).pinv KinvA κ1A
      let CR_A := czCriticalRegion YI KinvA κ1A κ2A SA sA
      let uLaw_A := czOptInputLaw cD GD KinvA κ1A κ2A
      let κ1Abar := czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar
      let κ2Abar := czKappa2 (A := Abar) GD Htilde θ2D ZAbar
      let SAbar := czMatrixS GD Qtilde Htilde (czMatrixT FD YAbar).pinv KinvAbar κ2Abar
      let sAbar := czVecs GD Qtilde cD (czMatrixT FD YAbar).pinv KinvAbar κ1Abar
      let CR_Abar := czCriticalRegion YIbar KinvAbar κ1Abar κ2Abar SAbar sAbar
      let CR_Abar_strict := czCriticalRegionStrict YIbar KinvAbar κ1Abar κ2Abar SAbar sAbar
      let uLaw_Abar := czOptInputLaw cD GD KinvAbar κ1Abar κ2Abar
      Qtilde.PosDef ∧
      Aset = ∅ ∧ Abar = {Sum.inl 0} ∧
      (∀ (x₀ u : Fin 1 → ℝ),
        (∃ ξ : Fin 1 → ℝ,
          FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
          hypercubeMatrix (Fin 1) *ᵥ ξ - 1 ≤ 0 ∧
          cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀) ∧
      (∀ z : Fin 1 → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : Fin 1 → ℝ, ZA *ᵥ v = z) ∧
      Function.Injective ZA.mulVec ∧
      (ZAᵀ * GDᵀ * Qtilde * GD * ZA).PosDef ∧
      Function.Injective (czMatrixT FD YA).mulVec ∧
      (czMatrixT FD YA).pinv * czMatrixT FD YA = 1 ∧
      czMatrixK GD Qtilde FD YA ZA * KinvA = 1 ∧
      KinvA * czMatrixK GD Qtilde FD YA ZA = 1 ∧
      (∀ z : Fin 1 → ℝ, (czMatrixT FD YAbar)ᵀ *ᵥ z = 0 ↔ ∃ w : Empty → ℝ, ZAbar *ᵥ w = z) ∧
      Function.Injective ZAbar.mulVec ∧
      (ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar).PosDef ∧
      Function.Injective (czMatrixT FD YAbar).mulVec ∧
      (czMatrixT FD YAbar).pinv * czMatrixT FD YAbar = 1 ∧
      czMatrixK GD Qtilde FD YAbar ZAbar * KinvAbar = 1 ∧
      KinvAbar * czMatrixK GD Qtilde FD YAbar ZAbar = 1 ∧
      CR_A.Nonempty ∧ CR_Abar_strict.Nonempty ∧ ¬ (CR_Abar ⊆ CR_A) ∧
      czReducedActiveSet A b F uLaw_A CR_A = ∅ ∧
      czReducedActiveSet A b F uLaw_Abar CR_Abar = {Sum.inl 0} ∧
      czQuickCheckCond A b F uLaw_A uLaw_Abar CR_A CR_Abar := by
  intro GD Qtilde Htilde cD FD θ1D θ2D A b F AsetFin AbarFin Aset Abar
  let ZA : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ZAbar : Matrix (Fin 1) Empty ℝ := 0
  let KinvA : Matrix (Fin 1) (Fin 1 ⊕ (Empty ⊕ ↑Aset)) ℝ :=
    Matrix.of fun r c ↦ match c with
      | Sum.inl j => if r = j then 1 else 0
      | Sum.inr (Sum.inl e) => Empty.elim e
      | Sum.inr (Sum.inr a) => False.elim (by have ha := a.2; simp [Aset, AsetFin] at ha)
  let KinvAbar : Matrix (Fin 1) (Empty ⊕ (Empty ⊕ ↑Abar)) ℝ :=
    Matrix.of fun _ c ↦ match c with
      | Sum.inl e => Empty.elim e
      | Sum.inr (Sum.inl e) => Empty.elim e
      | Sum.inr (Sum.inr _) => 1
  have hAset_eq : Aset = ∅ := by simp [Aset, AsetFin]
  have hAbar_eq : Abar = {Sum.inl 0} := by simp [Abar, AbarFin]
  have ha0 : (Sum.inl 0 : Fin 1 ⊕ Fin 1) ∈ Abar := by simp [Abar, AbarFin]
  have hmemAbar : ∀ x, x ∈ Abar ↔ x = Sum.inl 0 := fun x ↦ by simp [Abar, AbarFin]
  have hsumAset : ∀ f : ↑Aset → ℝ, ∑ a : ↑Aset, f a = 0 := by
    intro f
    have hempty : (Finset.univ : Finset ↑Aset) = ∅ := by
      ext ⟨x, hx⟩
      simp [Aset, AsetFin] at hx
    rw [hempty, Finset.sum_empty]
  have hproj : ∀ (x₀ u : Fin 1 → ℝ),
      (∃ ξ : Fin 1 → ℝ,
        FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
        hypercubeMatrix (Fin 1) *ᵥ ξ - 1 ≤ 0 ∧
        cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀ := by
    intro x₀ u
    constructor
    · rintro ⟨ξ, _, hbox, rfl⟩
      intro k
      have hk := hbox k
      simpa [A, b, F, cD, GD, mulVec_zero, add_zero] using hk
    · intro hu
      refine ⟨u, ?_, ?_, ?_⟩
      · ext e; exact Empty.elim e
      · intro k
        have hk := hu k
        simpa [A, b, F, mulVec_zero, add_zero] using hk
      · simp [cD, GD]
  have hZA_ker : ∀ z : Fin 1 → ℝ,
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset))ᵀ *ᵥ z = 0 ↔
        ∃ v : Fin 1 → ℝ, ZA *ᵥ v = z := by
    intro z
    constructor
    · intro _; exact ⟨z, by simp [ZA]⟩
    · intro _; ext (e | ⟨_, ha⟩)
      · exact Empty.elim e
      · simp [Aset, AsetFin] at ha
  have hZA_inj : Function.Injective ZA.mulVec := by
    intro v₁ v₂ h
    simpa [ZA] using h
  have hredA_pd : (ZAᵀ * GDᵀ * Qtilde * GD * ZA).PosDef := by
    have heq : ZAᵀ * GDᵀ * Qtilde * GD * ZA = 1 := by simp [ZA, GD, Qtilde]
    rw [heq]; exact PosDef.one
  have hTA_inj : Function.Injective
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).mulVec := by
    intro v₁ v₂ _
    ext (e | ⟨_, ha⟩)
    · exact Empty.elim e
    · simp [Aset, AsetFin] at ha
  have hKA1 : czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 1)) Aset) ZA * KinvA =
    1 := by
    ext (i | (e | ⟨_, ha⟩)) (j | (e' | ⟨_, ha'⟩))
    · fin_cases i; fin_cases j
      simp [czMatrixK_def, GD, Qtilde, ZA, KinvA, Matrix.mul_apply]
    · exact Empty.elim e'
    · simp [Aset, AsetFin] at ha'
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
    · simp [Aset, AsetFin] at ha
    · simp [Aset, AsetFin] at ha
    · simp [Aset, AsetFin] at ha
  have hKA2 : KinvA * czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 1)) Aset) ZA =
    1 := by
    ext i j; fin_cases i; fin_cases j
    simp [czMatrixK_def, GD, Qtilde, ZA, KinvA, Matrix.mul_apply, Fintype.sum_sum_type, hsumAset]
  have hZAbar_ker : ∀ z : Fin 1 → ℝ,
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar))ᵀ *ᵥ z = 0 ↔
        ∃ w : Empty → ℝ, ZAbar *ᵥ w = z := by
    intro z
    rw [czMatrixT_transpose_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨_, hY⟩
      have h0 := congr_fun hY ⟨Sum.inl 0, ha0⟩
      simp [activeRows_mulVec_apply, hypercubeMatrix_mulVec_inl] at h0
      refine ⟨Empty.elim, ?_⟩
      ext i; fin_cases i; simp [ZAbar, h0]
    · rintro ⟨w, rfl⟩
      refine ⟨?_, ?_⟩
      · ext e; exact Empty.elim e
      · ext ⟨a, ha⟩; rw [hmemAbar] at ha; subst ha; simp [ZAbar]
  have hZAbar_inj : Function.Injective ZAbar.mulVec := by
    intro w₁ w₂ _; ext e; exact Empty.elim e
  have hredAbar_pd : (ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar).PosDef := by
    have heq : ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar = 1 := by ext e; exact Empty.elim e
    rw [heq]; exact PosDef.one
  have hTAbar_inj : Function.Injective
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).mulVec := by
    intro v₁ v₂ hv
    have h0 := congr_fun hv 0
    have hsum : ∀ f : Empty ⊕ ↑Abar →
      ℝ, ∑ x : Empty ⊕ ↑Abar, f x = f (Sum.inr ⟨Sum.inl 0, ha0⟩) := by
      intro f
      rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
      have hu : (Finset.univ : Finset ↑Abar) = {⟨Sum.inl 0, ha0⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact (hmemAbar x).mp hx
      rw [hu, Finset.sum_singleton]
    have h0' : v₁ (Sum.inr ⟨Sum.inl 0, ha0⟩) = v₂ (Sum.inr ⟨Sum.inl 0, ha0⟩) := by
      simpa [czMatrixT_def, mulVec, dotProduct, hsum, activeRows_apply,
        hypercubeMatrix_apply_inl] using h0
    ext (e | ⟨a, ha⟩)
    · exact Empty.elim e
    · have ha' : a = Sum.inl 0 := (hmemAbar a).mp ha
      subst ha'
      exact h0'
  have hKAbar1 :
      czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 1)) Abar) ZAbar * KinvAbar = 1 := by
    ext (e | (e | ⟨a, ha⟩)) (e' | (e'' | ⟨b', hb'⟩))
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e'
    · exact Empty.elim e''
    · have ha' : a = Sum.inl 0 := (hmemAbar a).mp ha
      have hb'' : b' = Sum.inl 0 := (hmemAbar b').mp hb'
      subst ha'; subst hb''
      simp [czMatrixK_def, KinvAbar, Matrix.mul_apply, hypercubeMatrix_apply_inl]
  have hKAbar2 :
      KinvAbar * czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 1)) Abar) ZAbar = 1 := by
    ext i j; fin_cases i; fin_cases j
    have hsum : ∀ f : ↑Abar → ℝ, ∑ a : ↑Abar, f a = f ⟨Sum.inl 0, ha0⟩ := by
      intro f
      have hu : (Finset.univ : Finset ↑Abar) = {⟨Sum.inl 0, ha0⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact (hmemAbar x).mp hx
      rw [hu, Finset.sum_singleton]
    simp [czMatrixK_def, KinvAbar, Matrix.mul_apply, Fintype.sum_sum_type, hsum,
      hypercubeMatrix_apply_inl]
  have huA : ∀ x₀ : Fin 1 → ℝ,
      czOptGenLaw KinvA (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
        (czKappa2 (A := Aset) GD Htilde θ2D ZA) x₀ = x₀ := by
    intro x₀
    ext i; fin_cases i
    simp [czOptGenLaw_def, czKappa1_def, czKappa2_def, GD, Qtilde, Htilde, cD, ZA, KinvA,
      mulVec, dotProduct, Fintype.sum_sum_type, hsumAset]
  have huAbar : ∀ x₀ : Fin 1 → ℝ,
      czOptGenLaw KinvAbar (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar) x₀ = 1 := by
    intro x₀
    have hsum : ∀ f : ↑Abar → ℝ, ∑ a : ↑Abar, f a = f ⟨Sum.inl 0, ha0⟩ := by
      intro f
      have hu : (Finset.univ : Finset ↑Abar) = {⟨Sum.inl 0, ha0⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact (hmemAbar x).mp hx
      rw [hu, Finset.sum_singleton]
    ext i; fin_cases i
    simp [czOptGenLaw_def, czKappa1_def, czKappa2_def, GD, Qtilde, Htilde, cD, ZAbar, KinvAbar,
      mulVec, dotProduct, Fintype.sum_sum_type, hsum]
  have hTpinv_entry :
      ((czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv)
        (Sum.inr ⟨Sum.inl 0, ha0⟩) 0 = 1 := by
    have hTpinv := pinv_mul_self_of_mulVec_injective hTAbar_inj
    have hentry := congr_fun (congr_fun hTpinv (Sum.inr ⟨Sum.inl 0, ha0⟩))
      (Sum.inr ⟨Sum.inl 0, ha0⟩)
    simpa [czMatrixT_def, Matrix.mul_apply, activeRows_apply, hypercubeMatrix_apply_inl]
      using hentry
  have hdualAbar : ∀ (x₀ : Fin 1 → ℝ) (a : ↑Abar),
      (czMatrixS2 (czMatrixS GD Qtilde Htilde
          (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv KinvAbar
          (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)) *ᵥ x₀ +
        czVecs2 (czVecs GD Qtilde cD
          (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv KinvAbar
          (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar))) a = x₀ 0 - 1 := by
    intro x₀ ⟨a, ha⟩
    have ha' : a = Sum.inl 0 := (hmemAbar a).mp ha
    subst ha'
    rw [czMatrixS2_mulVec_add_czVecs2_apply, huAbar]
    have hgrad : Qtilde *ᵥ (GD *ᵥ (1 : Fin 1 → ℝ) + cD) + Htildeᵀ *ᵥ x₀ =
        fun _ ↦ 1 - x₀ 0 := by
      ext i; fin_cases i
      simp [GD, Qtilde, cD, Htilde, mulVec, dotProduct]
      ring
    rw [hgrad]
    simp [GD, mulVec, dotProduct, hTpinv_entry]
  have hCR_A_zero : (0 : Fin 1 → ℝ) ∈ czCriticalRegion
      (inactiveRows (hypercubeMatrix (Fin 1)) Aset) KinvA
      (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
      (czKappa2 (A := Aset) GD Htilde θ2D ZA)
      (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).pinv
        KinvA (czKappa2 (A := Aset) GD Htilde θ2D ZA))
      (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).pinv
        KinvA (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)) := by
    rw [mem_czCriticalRegion_iff, huA]
    refine ⟨fun i ↦ ?_, fun ⟨a, ha⟩ ↦ by simp [Aset, AsetFin] at ha⟩
    simp
  have hCR_A_not_two : (![2] : Fin 1 → ℝ) ∉ czCriticalRegion
      (inactiveRows (hypercubeMatrix (Fin 1)) Aset) KinvA
      (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
      (czKappa2 (A := Aset) GD Htilde θ2D ZA)
      (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).pinv
        KinvA (czKappa2 (A := Aset) GD Htilde θ2D ZA))
      (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).pinv
        KinvA (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)) := by
    intro hmem
    rw [mem_czCriticalRegion_iff, huA] at hmem
    have h0 := hmem.1 ⟨Sum.inl 0, by simp [Aset, AsetFin]⟩
    simp [inactiveRows_mulVec_apply, hypercubeMatrix_mulVec_inl] at h0
  have hCR_Abar_strict_two : (![2] : Fin 1 → ℝ) ∈ czCriticalRegionStrict
      (inactiveRows (hypercubeMatrix (Fin 1)) Abar) KinvAbar
      (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
      (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
      (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv
        KinvAbar (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv
        KinvAbar (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)) := by
    rw [czCriticalRegionStrict_def]
    refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
    · have hi : ((inactiveRows (hypercubeMatrix (Fin 1)) Abar * KinvAbar *
          czKappa2 (A := Abar) GD Htilde θ2D ZAbar) *ᵥ (![2] : Fin 1 → ℝ) +
          (inactiveRows (hypercubeMatrix (Fin 1)) Abar * KinvAbar) *ᵥ
            czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar) i =
          (inactiveRows (hypercubeMatrix (Fin 1)) Abar *ᵥ
            czOptGenLaw KinvAbar (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
              (czKappa2 (A := Abar) GD Htilde θ2D ZAbar) ![2]) i := by
        rw [czOptGenLaw_def, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          mulVec_mulVec, Matrix.mul_assoc]
      rw [hi, huAbar]
      rcases i with ⟨i, hi_mem⟩
      rcases i with i | i <;> fin_cases i
      · exact False.elim (hi_mem ha0)
      · simp
    · rw [hdualAbar]; norm_num
  have hredA : czReducedActiveSet A b F
      (czOptInputLaw cD GD KinvA
        (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
        (czKappa2 (A := Aset) GD Htilde θ2D ZA))
      (czCriticalRegion
        (inactiveRows (hypercubeMatrix (Fin 1)) Aset) KinvA
        (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
        (czKappa2 (A := Aset) GD Htilde θ2D ZA)
        (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).pinv
          KinvA (czKappa2 (A := Aset) GD Htilde θ2D ZA))
        (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Aset)).pinv
          KinvA (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA))) = ∅ := by
    ext j
    simp only [mem_czReducedActiveSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, hCR_A_zero, ?_⟩
    rw [← czOptInputLaw_eq_add_mulVec_czOptGenLaw, huA]
    rcases j with j | j <;> fin_cases j <;> simp [A, b, F, cD, GD]
  have hredAbar : czReducedActiveSet A b F
      (czOptInputLaw cD GD KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czCriticalRegion
        (inactiveRows (hypercubeMatrix (Fin 1)) Abar) KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
        (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv
          KinvAbar (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
        (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 1)) Abar)).pinv
          KinvAbar (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar))) = {Sum.inl 0} := by
    ext j
    rw [mem_czReducedActiveSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hj
      have hj2 := hj ![2]
        (czCriticalRegionStrict_subset_czCriticalRegion _ _ _ _ _ _ hCR_Abar_strict_two)
      rw [← czOptInputLaw_eq_add_mulVec_czOptGenLaw, huAbar] at hj2
      rcases j with j | j <;> fin_cases j
      · rfl
      · simp [A, b, F, cD, GD] at hj2
        norm_num at hj2
    · rintro rfl x₀ _
      rw [← czOptInputLaw_eq_add_mulVec_czOptGenLaw, huAbar]
      simp [A, b, F, cD, GD]
  refine ⟨ZA, ZAbar, KinvA, KinvAbar, PosDef.one, hAset_eq, hAbar_eq, hproj,
    hZA_ker, hZA_inj, hredA_pd, hTA_inj, pinv_mul_self_of_mulVec_injective hTA_inj, hKA1, hKA2,
    hZAbar_ker, hZAbar_inj, hredAbar_pd, hTAbar_inj, pinv_mul_self_of_mulVec_injective hTAbar_inj,
    hKAbar1, hKAbar2, ⟨0, hCR_A_zero⟩, ⟨![2], hCR_Abar_strict_two⟩, ?_, hredA, hredAbar, ?_⟩
  · intro hsub
    exact hCR_A_not_two
      (hsub (czCriticalRegionStrict_subset_czCriticalRegion _ _ _ _ _ _ hCR_Abar_strict_two))
  · rw [czQuickCheckCond_iff, hredA, hredAbar]
    exact ⟨Sum.inl 0, by simp⟩

/-- **Proposition 4.9 counterexample**: constructs a 3-generator, 1-equality-constraint lifted
constrained-zonotope mpQP satisfying all Proposition 4.1 standing hypotheses (including exact
polyhedral projection onto $[-1, 1]$, null-space bases `ZA` and `ZAbar`, reduced-Hessian `PosDef`,
full-column-rank $T_{(\mathbb{A})}, T_{(\bar{\mathbb{A}})}$, and two-sided inverses
$K_{(\mathbb{A})}^{-1}, K_{(\bar{\mathbb{A}})}^{-1}$) with parent active set
$\mathbb{A} = \{\mathrm{Sum.inl}\; 2\}$ and child active set
$\bar{\mathbb{A}} = \mathbb{A} \cup \{\mathrm{Sum.inr}\; 0\}$, where both
$\mathrm{CR}_{(\mathbb{A})}$ and $\mathrm{CR}_{(\bar{\mathbb{A}})}$ are nonempty,
$\mathbb{A}_{\mathrm{red}} = \emptyset$, $\bar{\mathbb{A}}_{\mathrm{red}} = \emptyset$, and
`¬ czQuickCheckCond`. -/
theorem czQuickCheck_erratum_counterexample :
    ∃ (GD : Matrix (Fin 1) (Fin 3) ℝ) (Qtilde : Matrix (Fin 1) (Fin 1) ℝ)
      (Htilde : Matrix (Fin 1) (Fin 1) ℝ) (cD : Fin 1 → ℝ)
      (FD : Matrix (Fin 1) (Fin 3) ℝ) (θ1D : Fin 1 → ℝ) (θ2D : Matrix (Fin 1) (Fin 1) ℝ)
      (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) (b : Fin 1 ⊕ Fin 1 → ℝ)
      (F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)
      (AsetFin AbarFin : Finset (Fin 3 ⊕ Fin 3)) (i₀ : Fin 3 ⊕ Fin 3)
      (ZA : Matrix (Fin 3) (Fin 1) ℝ) (ZAbar : Matrix (Fin 3) Empty ℝ)
      (KinvA : Matrix (Fin 3) (Fin 1 ⊕ (Fin 1 ⊕ ↑(AsetFin : Set (Fin 3 ⊕ Fin 3)))) ℝ)
      (KinvAbar : Matrix (Fin 3) (Empty ⊕ (Fin 1 ⊕ ↑(AbarFin : Set (Fin 3 ⊕ Fin 3)))) ℝ),
      let Aset : Set (Fin 3 ⊕ Fin 3) := AsetFin
      let Abar : Set (Fin 3 ⊕ Fin 3) := AbarFin
      Qtilde.PosDef ∧ i₀ ∉ Aset ∧ Abar = Aset ∪ {i₀} ∧
      (∀ (x₀ : Fin 1 → ℝ) (u : Fin 1 → ℝ),
        (∃ ξ : Fin 3 → ℝ,
          FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
          hypercubeMatrix (Fin 3) *ᵥ ξ - 1 ≤ 0 ∧
          cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀) ∧
      (let YA := activeRows (hypercubeMatrix (Fin 3)) Aset
       let YI := inactiveRows (hypercubeMatrix (Fin 3)) Aset
       let YAbar := activeRows (hypercubeMatrix (Fin 3)) Abar
       let YIbar := inactiveRows (hypercubeMatrix (Fin 3)) Abar
       let κ1A := czKappa1 (A := Aset) GD Qtilde cD θ1D ZA
       let κ2A := czKappa2 (A := Aset) GD Htilde θ2D ZA
       let SA := czMatrixS GD Qtilde Htilde (czMatrixT FD YA).pinv KinvA κ2A
       let sA := czVecs GD Qtilde cD (czMatrixT FD YA).pinv KinvA κ1A
       let CR_A := czCriticalRegion YI KinvA κ1A κ2A SA sA
       let uLaw_A := czOptInputLaw cD GD KinvA κ1A κ2A
       let κ1Abar := czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar
       let κ2Abar := czKappa2 (A := Abar) GD Htilde θ2D ZAbar
       let SAbar := czMatrixS GD Qtilde Htilde (czMatrixT FD YAbar).pinv KinvAbar κ2Abar
       let sAbar := czVecs GD Qtilde cD (czMatrixT FD YAbar).pinv KinvAbar κ1Abar
       let CR_Abar := czCriticalRegion YIbar KinvAbar κ1Abar κ2Abar SAbar sAbar
       let uLaw_Abar := czOptInputLaw cD GD KinvAbar κ1Abar κ2Abar
       (∀ z, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : Fin 1 → ℝ, ZA *ᵥ v = z) ∧
       (ZAᵀ * GDᵀ * Qtilde * GD * ZA).PosDef ∧
       czMatrixK GD Qtilde FD YA ZA * KinvA = 1 ∧
       KinvA * czMatrixK GD Qtilde FD YA ZA = 1 ∧
       (czMatrixT FD YA).pinv * czMatrixT FD YA = 1 ∧
       (∀ z, (czMatrixT FD YAbar)ᵀ *ᵥ z = 0 ↔ ∃ w : Empty → ℝ, ZAbar *ᵥ w = z) ∧
       (ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar).PosDef ∧
       czMatrixK GD Qtilde FD YAbar ZAbar * KinvAbar = 1 ∧
       KinvAbar * czMatrixK GD Qtilde FD YAbar ZAbar = 1 ∧
       (czMatrixT FD YAbar).pinv * czMatrixT FD YAbar = 1 ∧
       CR_A.Nonempty ∧ CR_Abar.Nonempty ∧
       czReducedActiveSet A b F uLaw_A CR_A = ∅ ∧
       czReducedActiveSet A b F uLaw_Abar CR_Abar = ∅ ∧
       ¬ czQuickCheckCond A b F uLaw_A uLaw_Abar CR_A CR_Abar) := by
  let GD : Matrix (Fin 1) (Fin 3) ℝ := !![1 / 2, 1 / 2, 0]
  let Qtilde : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Htilde : Matrix (Fin 1) (Fin 1) ℝ := -1
  let cD : Fin 1 → ℝ := 0
  let FD : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, 1]
  let θ1D : Fin 1 → ℝ := 0
  let θ2D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := hypercubeMatrix (Fin 1)
  let b : Fin 1 ⊕ Fin 1 → ℝ := 1
  let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
  let AsetFin : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 2}
  let i₀ : Fin 3 ⊕ Fin 3 := Sum.inr 0
  let AbarFin : Finset (Fin 3 ⊕ Fin 3) := insert i₀ AsetFin
  let Aset : Set (Fin 3 ⊕ Fin 3) := AsetFin
  let Abar : Set (Fin 3 ⊕ Fin 3) := AbarFin
  let ZA : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 0]
  let ZAbar : Matrix (Fin 3) Empty ℝ := 0
  let KinvA : Matrix (Fin 3) (Fin 1 ⊕ (Fin 1 ⊕ ↑Aset)) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | 0, Sum.inl _ => 1
      | 0, Sum.inr (Sum.inl _) => 1 / 2
      | 0, Sum.inr (Sum.inr _) => -1 / 2
      | 1, Sum.inl _ => 1
      | 1, Sum.inr (Sum.inl _) => -1 / 2
      | 1, Sum.inr (Sum.inr _) => 1 / 2
      | 2, Sum.inl _ => 0
      | 2, Sum.inr (Sum.inl _) => 0
      | 2, Sum.inr (Sum.inr _) => 1
  let KinvAbar : Matrix (Fin 3) (Empty ⊕ (Fin 1 ⊕ ↑Abar)) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | _, Sum.inl e => Empty.elim e
      | 0, Sum.inr (Sum.inl _) => 0
      | 0, Sum.inr (Sum.inr a) => if a.1 = Sum.inr 0 then -1 else 0
      | 1, Sum.inr (Sum.inl _) => -1
      | 1, Sum.inr (Sum.inr a) => if a.1 = Sum.inl 2 then 1 else -1
      | 2, Sum.inr (Sum.inl _) => 0
      | 2, Sum.inr (Sum.inr a) => if a.1 = Sum.inl 2 then 1 else 0
  have hi₀ : i₀ ∉ Aset := by simp [i₀, Aset, AsetFin]
  have hAbar_eq : Abar = Aset ∪ {i₀} := by
    ext x
    simp [Abar, AbarFin, Aset, AsetFin, Set.mem_singleton_iff, or_comm]
  have ha0A : (Sum.inl 2 : Fin 3 ⊕ Fin 3) ∈ Aset := by simp [Aset, AsetFin]
  have ha0B : (Sum.inl 2 : Fin 3 ⊕ Fin 3) ∈ Abar := by simp [Abar, AbarFin, AsetFin]
  have ha1B : (Sum.inr 0 : Fin 3 ⊕ Fin 3) ∈ Abar := by simp [Abar, AbarFin, i₀]
  have hmemA : ∀ x, x ∈ Aset ↔ x = Sum.inl 2 := fun x ↦ by simp [Aset, AsetFin]
  have hmemAbar : ∀ x, x ∈ Abar ↔ x = Sum.inr 0 ∨ x = Sum.inl 2 := fun x ↦ by
    simp [Abar, AbarFin, AsetFin, i₀]
  have hsumAset : ∀ f : ↑Aset → ℝ, ∑ a : ↑Aset, f a = f ⟨Sum.inl 2, ha0A⟩ := by
    intro f
    have hu : (Finset.univ : Finset ↑Aset) = {⟨Sum.inl 2, ha0A⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa [Aset, AsetFin] using hx
    rw [hu, Finset.sum_singleton]
  have hsumAbar : ∀ f : ↑Abar → ℝ,
      ∑ a : ↑Abar, f a = f ⟨Sum.inl 2, ha0B⟩ + f ⟨Sum.inr 0, ha1B⟩ := by
    intro f
    have hu : (Finset.univ : Finset ↑Abar) = {⟨Sum.inl 2, ha0B⟩, ⟨Sum.inr 0, ha1B⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simpa [Abar, AbarFin, AsetFin, i₀, or_comm] using hx
    rw [hu, Finset.sum_pair (by simp)]
  have hproj : ∀ (x₀ : Fin 1 → ℝ) (u : Fin 1 → ℝ),
      (∃ ξ : Fin 3 → ℝ,
        FD *ᵥ ξ - θ1D - θ2D *ᵥ x₀ = 0 ∧
        hypercubeMatrix (Fin 3) *ᵥ ξ - 1 ≤ 0 ∧
        cD + GD *ᵥ ξ = u) ↔ A *ᵥ u ≤ b + F *ᵥ x₀ := by
    intro x₀ u
    constructor
    · rintro ⟨ξ, _, hbox, rfl⟩
      have hcube := (Convex.mem_unitBox_iff).mp
        (mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero.mpr hbox)
      have h0 := abs_le.mp (hcube 0)
      have h1 := abs_le.mp (hcube 1)
      intro k
      rcases k with j | j <;> fin_cases j <;>
        simp [A, b, F, cD, GD, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
    · intro hu
      have hu0 : u 0 ≤ 1 := by
        simpa [A, b, F, mulVec, dotProduct] using hu (Sum.inl 0)
      have hu1 : -u 0 ≤ 1 := by
        simpa [A, b, F, mulVec, dotProduct] using hu (Sum.inr 0)
      refine ⟨![u 0, u 0, 0], ?_, ?_, ?_⟩
      · ext i; fin_cases i
        simp [FD, θ1D, θ2D]
      · rw [← mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero, Convex.mem_unitBox_iff]
        intro i; fin_cases i <;> rw [abs_le] <;> simp <;> constructor <;> linarith
      · ext i; fin_cases i
        simp [cD, GD]; ring
  have hZA_ker : ∀ z,
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Aset))ᵀ *ᵥ z = 0 ↔
        ∃ v : Fin 1 → ℝ, ZA *ᵥ v = z := by
    intro z
    rw [czMatrixT_transpose_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨hF, hY⟩
      have hF0 := congr_fun hF 0
      have hY0 := congr_fun hY ⟨Sum.inl 2, ha0A⟩
      simp [FD, mulVec, dotProduct, Fin.sum_univ_three, hypercubeMatrix_apply_inl] at hF0 hY0
      refine ⟨fun _ ↦ z 0, ?_⟩
      ext i; fin_cases i
      · simp [ZA]
      · simp [ZA]; linarith
      · simp [ZA]; linarith
    · rintro ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i
        simp [FD, ZA, mulVec, dotProduct, Fin.sum_univ_three]
      · ext ⟨a, ha⟩; rw [hmemA] at ha; subst ha
        simp [ZA, mulVec, dotProduct, Fin.sum_univ_three, hypercubeMatrix_apply_inl]
  have hredA_pd : (ZAᵀ * GDᵀ * Qtilde * GD * ZA).PosDef := by
    have heq : ZAᵀ * GDᵀ * Qtilde * GD * ZA = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [ZA, GD, Qtilde, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    rw [heq]; exact PosDef.one
  have hKA1 :
      czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 3)) Aset) ZA * KinvA = 1 := by
    ext (i | (i | a)) (j | (j | b))
    · fin_cases i; fin_cases j
      simp [czMatrixK_def, GD, Qtilde, ZA, KinvA, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    · fin_cases i; fin_cases j
      simp [czMatrixK_def, GD, Qtilde, ZA, KinvA, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    · fin_cases i; rcases b with ⟨b, hb⟩; rw [hmemA] at hb; subst hb
      simp [czMatrixK_def, GD, Qtilde, ZA, KinvA, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    · fin_cases i; fin_cases j
      simp [czMatrixK_def, FD, KinvA, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases i; fin_cases j
      simp [czMatrixK_def, FD, KinvA, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    · fin_cases i; rcases b with ⟨b, hb⟩; rw [hmemA] at hb; subst hb
      simp [czMatrixK_def, FD, KinvA, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    · rcases a with ⟨a, ha⟩; rw [hmemA] at ha; subst ha; fin_cases j
      simp [czMatrixK_def, hypercubeMatrix_apply_inl, KinvA, Matrix.mul_apply,
        Fin.sum_univ_three]
    · rcases a with ⟨a, ha⟩; rw [hmemA] at ha; subst ha; fin_cases j
      simp [czMatrixK_def, hypercubeMatrix_apply_inl, KinvA, Matrix.mul_apply,
        Fin.sum_univ_three]
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      rw [hmemA] at ha hb; subst ha; subst hb
      simp [czMatrixK_def, hypercubeMatrix_apply_inl, KinvA, Matrix.mul_apply,
        Fin.sum_univ_three]
  have hKA2 : KinvA * czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 3)) Aset) ZA =
      1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [czMatrixK_def, GD, Qtilde, FD, ZA, KinvA, hypercubeMatrix_apply_inl,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, hsumAset] <;> norm_num
  have hTA_inj : Function.Injective
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Aset)).mulVec := by
    intro v₁ v₂ hv
    have hr0 := congr_fun hv 0
    have hr1 := congr_fun hv 1
    have hr2 := congr_fun hv 2
    simp [czMatrixT_def, FD, hypercubeMatrix_apply_inl, mulVec, dotProduct,
      Fintype.sum_sum_type, hsumAset] at hr0 hr1 hr2
    ext (i | a)
    · have hi0' : i = 0 := Subsingleton.elim i 0; subst hi0'; linarith
    · rcases a with ⟨a, ha⟩; rw [hmemA] at ha; subst ha; linarith
  have hZAbar_ker : ∀ z,
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Abar))ᵀ *ᵥ z = 0 ↔
        ∃ w : Empty → ℝ, ZAbar *ᵥ w = z := by
    intro z
    rw [czMatrixT_transpose_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨hF, hY⟩
      have hF0 := congr_fun hF 0
      have hY0 := congr_fun hY ⟨Sum.inl 2, ha0B⟩
      have hY1 := congr_fun hY ⟨Sum.inr 0, ha1B⟩
      simp [FD, mulVec, dotProduct, Fin.sum_univ_three, hypercubeMatrix_apply_inl,
        hypercubeMatrix_apply_inr] at hF0 hY0 hY1
      refine ⟨Empty.elim, ?_⟩
      ext i; fin_cases i <;> simp [ZAbar] <;> linarith
    · rintro ⟨w, rfl⟩
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i; simp [FD, ZAbar]
      · ext ⟨a, ha⟩; rw [hmemAbar] at ha
        rcases ha with rfl | rfl <;> simp [ZAbar]
  have hredAbar_pd : (ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar).PosDef := by
    have heq : ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar = 1 := by ext e; exact Empty.elim e
    rw [heq]; exact PosDef.one
  have hKAbar1 :
      czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 3)) Abar) ZAbar * KinvAbar = 1 := by
    ext (e | (i | a)) (e' | (j | b))
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e'
    · fin_cases i; fin_cases j
      simp [czMatrixK_def, FD, KinvAbar, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases i; rcases b with ⟨b, hb⟩; rw [hmemAbar] at hb
      rcases hb with rfl | rfl <;>
        simp [czMatrixK_def, FD, KinvAbar, Matrix.mul_apply, Fin.sum_univ_three]
    · exact Empty.elim e'
    · rcases a with ⟨a, ha⟩; fin_cases j; rw [hmemAbar] at ha
      rcases ha with rfl | rfl <;>
        simp [czMatrixK_def, hypercubeMatrix_apply_inl, hypercubeMatrix_apply_inr, KinvAbar,
          Matrix.mul_apply, Fin.sum_univ_three]
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      rw [hmemAbar] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [czMatrixK_def, hypercubeMatrix_apply_inl, hypercubeMatrix_apply_inr, KinvAbar,
          Matrix.mul_apply, Fin.sum_univ_three]
  have hKAbar2 :
      KinvAbar * czMatrixK GD Qtilde FD (activeRows (hypercubeMatrix (Fin 3)) Abar) ZAbar = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [czMatrixK_def, FD, KinvAbar, hypercubeMatrix_apply_inl, hypercubeMatrix_apply_inr,
        Matrix.mul_apply, Fintype.sum_sum_type, hsumAbar]
  have hTAbar_inj : Function.Injective
      (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Abar)).mulVec := by
    intro v₁ v₂ hv
    have hr0 := congr_fun hv 0
    have hr1 := congr_fun hv 1
    have hr2 := congr_fun hv 2
    simp [czMatrixT_def, FD, hypercubeMatrix_apply_inl, hypercubeMatrix_apply_inr, mulVec,
      dotProduct, Fintype.sum_sum_type, hsumAbar] at hr0 hr1 hr2
    ext (i | a)
    · have hi0' : i = 0 := Subsingleton.elim i 0; subst hi0'; linarith
    · rcases a with ⟨a, ha⟩; rw [hmemAbar] at ha
      rcases ha with rfl | rfl <;> linarith
  refine ⟨GD, Qtilde, Htilde, cD, FD, θ1D, θ2D, A, b, F, AsetFin, AbarFin, i₀,
    ZA, ZAbar, KinvA, KinvAbar, PosDef.one, hi₀, hAbar_eq, hproj, ?_⟩
  dsimp only
  refine ⟨hZA_ker, hredA_pd, hKA1, hKA2, pinv_mul_self_of_mulVec_injective hTA_inj,
    hZAbar_ker, hredAbar_pd, hKAbar1, hKAbar2, pinv_mul_self_of_mulVec_injective hTAbar_inj, ?_⟩
  have hξA : czOptGenLaw KinvA
      (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
      (czKappa2 (A := Aset) GD Htilde θ2D ZA) ![-1 / 4] = ![-3 / 4, 1 / 4, 1] := by
    have hκ1 : KinvA *ᵥ czKappa1 (A := Aset) GD Qtilde cD θ1D ZA = ![-1 / 2, 1 / 2, 1] := by
      ext i; fin_cases i <;>
        simp [czKappa1_def, cD, θ1D, KinvA, mulVec, dotProduct, Fintype.sum_sum_type, hsumAset]
    have hκ2 : KinvA *ᵥ (czKappa2 (A := Aset) GD Htilde θ2D ZA *ᵥ ![-1 / 4]) =
        ![-1 / 4, -1 / 4, 0] := by
      have htop : (-(ZAᵀ * GDᵀ * Htildeᵀ)) *ᵥ ![-1 / 4] = ![-1 / 4] := by
        ext i; fin_cases i
        simp [ZA, GD, Htilde, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
        norm_num
      rw [czKappa2_def, fromRows_mulVec, fromRows_mulVec, htop]
      ext i; fin_cases i <;>
        simp [θ2D, KinvA, mulVec, dotProduct, Fintype.sum_sum_type]
    rw [czOptGenLaw_def, mulVec_add, hκ2, hκ1]
    ext i; fin_cases i <;> simp <;> norm_num
  have hCR_A_mem : ![-1 / 4] ∈ czCriticalRegion
      (inactiveRows (hypercubeMatrix (Fin 3)) Aset) KinvA
      (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
      (czKappa2 (A := Aset) GD Htilde θ2D ZA)
      (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Aset)).pinv
        KinvA (czKappa2 (A := Aset) GD Htilde θ2D ZA))
      (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Aset)).pinv
        KinvA (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)) := by
    rw [mem_czCriticalRegion_iff]
    refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
    · rcases i with ⟨i, hi⟩
      rcases i with i | i <;> fin_cases i
      · simp [hξA]; norm_num
      · simp [hξA]; norm_num
      · exact absurd ha0A hi
      · simp [hξA]; norm_num
      · simp [hξA]; norm_num
      · simp [hξA]
    · change 0 ≤ _
      rw [czMatrixS2_mulVec_add_czVecs2_apply, hξA]
      have hgrad : Qtilde *ᵥ (GD *ᵥ ![-3 / 4, 1 / 4, 1] + cD) + Htildeᵀ *ᵥ ![-1 / 4] = 0 := by
        ext i; fin_cases i
        simp [Qtilde, GD, cD, Htilde, mulVec, dotProduct]
        norm_num
      rw [hgrad, mulVec_zero, Pi.zero_apply]
  have hξAbar : czOptGenLaw KinvAbar
      (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
      (czKappa2 (A := Abar) GD Htilde θ2D ZAbar) ![-1 / 2] = ![-1, 0, 1] := by
    have hκ1 : KinvAbar *ᵥ czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar = ![-1, 0, 1] := by
      ext i; fin_cases i <;>
        simp [czKappa1_def, cD, θ1D, KinvAbar, mulVec, dotProduct, Fintype.sum_sum_type, hsumAbar]
    have hκ2 : czKappa2 (A := Abar) GD Htilde θ2D ZAbar *ᵥ ![-1 / 2] = 0 := by
      ext (e | (i | a))
      · exact Empty.elim e
      · fin_cases i; simp [czKappa2_def, θ2D, fromRows_mulVec]
      · simp [czKappa2_def, fromRows_mulVec]
    rw [czOptGenLaw_def, hκ2, zero_add, hκ1]
  have hCR_Abar_mem : ![-1 / 2] ∈ czCriticalRegion
      (inactiveRows (hypercubeMatrix (Fin 3)) Abar) KinvAbar
      (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
      (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
      (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Abar)).pinv
        KinvAbar (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Abar)).pinv
        KinvAbar (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)) := by
    rw [mem_czCriticalRegion_iff]
    refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
    · rcases i with ⟨i, hi⟩
      rcases i with i | i <;> fin_cases i
      · simp [hξAbar]
      · simp [hξAbar]
      · exact absurd ha0B hi
      · exact absurd ha1B hi
      · simp [hξAbar]
      · simp [hξAbar]
    · change 0 ≤ _
      rw [czMatrixS2_mulVec_add_czVecs2_apply, hξAbar]
      have hgrad : Qtilde *ᵥ (GD *ᵥ ![-1, 0, 1] + cD) + Htildeᵀ *ᵥ ![-1 / 2] = 0 := by
        ext i; fin_cases i
        simp [Qtilde, GD, cD, Htilde, mulVec, dotProduct]
        norm_num
      rw [hgrad, mulVec_zero, Pi.zero_apply]
  have hredA : czReducedActiveSet A b F
      (czOptInputLaw cD GD KinvA
        (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
        (czKappa2 (A := Aset) GD Htilde θ2D ZA))
      (czCriticalRegion
        (inactiveRows (hypercubeMatrix (Fin 3)) Aset) KinvA
        (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA)
        (czKappa2 (A := Aset) GD Htilde θ2D ZA)
        (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Aset)).pinv
          KinvA (czKappa2 (A := Aset) GD Htilde θ2D ZA))
        (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Aset)).pinv
          KinvA (czKappa1 (A := Aset) GD Qtilde cD θ1D ZA))) = ∅ := by
    ext j
    simp only [mem_czReducedActiveSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨![-1 / 4], hCR_A_mem, ?_⟩
    rw [← czOptInputLaw_eq_add_mulVec_czOptGenLaw, hξA]
    rcases j with j | j <;> fin_cases j
    · simp [A, b, F, cD, GD, hypercubeMatrix_apply_inl, mulVec, dotProduct]; norm_num
    · simp [A, b, F, cD, GD, hypercubeMatrix_apply_inr, mulVec, dotProduct]; norm_num
  have hredAbar : czReducedActiveSet A b F
      (czOptInputLaw cD GD KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
      (czCriticalRegion
        (inactiveRows (hypercubeMatrix (Fin 3)) Abar) KinvAbar
        (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar)
        (czKappa2 (A := Abar) GD Htilde θ2D ZAbar)
        (czMatrixS GD Qtilde Htilde (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Abar)).pinv
          KinvAbar (czKappa2 (A := Abar) GD Htilde θ2D ZAbar))
        (czVecs GD Qtilde cD (czMatrixT FD (activeRows (hypercubeMatrix (Fin 3)) Abar)).pinv
          KinvAbar (czKappa1 (A := Abar) GD Qtilde cD θ1D ZAbar))) = ∅ := by
    ext j
    simp only [mem_czReducedActiveSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨![-1 / 2], hCR_Abar_mem, ?_⟩
    rw [← czOptInputLaw_eq_add_mulVec_czOptGenLaw, hξAbar]
    rcases j with j | j <;> fin_cases j
    · simp [A, b, F, cD, GD, hypercubeMatrix_apply_inl, mulVec, dotProduct]; norm_num
    · simp [A, b, F, cD, GD, hypercubeMatrix_apply_inr, mulVec, dotProduct]
  refine ⟨⟨![-1 / 4], hCR_A_mem⟩, ⟨![-1 / 2], hCR_Abar_mem⟩, hredA, hredAbar, ?_⟩
  rw [czQuickCheckCond_iff, hredA, hredAbar]
  rintro ⟨j, hj⟩
  have hmem : j ∈ (∅ : Set (Fin 1 ⊕ Fin 1)) := by
    rw [hj]
    exact Set.mem_union_right _ (Set.mem_singleton j)
  exact Set.notMem_empty j hmem

end NonVacuousAndErratum

end Papers.arxiv_2511_02433
