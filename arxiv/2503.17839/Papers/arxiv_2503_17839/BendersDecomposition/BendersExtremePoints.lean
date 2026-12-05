module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.BendersDecomposition.BigMDualSubproblems
public import PaperLib.Optimization.Benders.IntegerLShaped

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointed Dual Extreme Points and Finite Big-$M$ Existence for ARO and ARSO

Formalization of the extreme-point finiteness and finite Big-$M$ existence underpinning
Section 5.1 (Algorithms 1 and 2) and Section 5.2 in García-Muñoz and Duran-Mateluna
(`arXiv:2503.17839v1`).

## Main declarations

- **Pointed half-space polyhedron vertex optimality**:
  `exists_mem_extremePoints_halfspacePolyhedron_max`, `finite_isBudgetedBinaryChoice`.
- **ARO dual extreme points and uniform finite Big-$M$ existence**:
  `AroDualHalfspaceRowIdx`, `aroDualHalfspaceMatrix`, `aroDualHalfspaceRhs`,
  `aroDualHalfspacePolyhedron`, `mem_aroDualHalfspacePolyhedron_iff`,
  `aroDualExtremePoints`, `aroDualFeasible_of_mem_aroDualExtremePoints`,
  `finite_aroDualExtremePoints`, `nonempty_aroDualExtremePoints`,
  `lpRecourse_attained_by_aroDualExtremePoints`, `aroLpRecourse_attained_by_extreme_cut`,
  `exists_bigM_sufficient_aro`.
- **ARSO dual extreme points and uniform finite Big-$M$ existence**:
  `arsoDualExtremePoints`, `arsoDualFeasible_of_mem_arsoDualExtremePoints`,
  `finite_arsoDualExtremePoints`, `nonempty_arsoDualExtremePoints`,
  `expectedLpRecourse_attained_by_arsoDualExtremePoints`,
  `arsoLpRecourse_attained_by_extreme_cut`, `exists_bigM_sufficient_arso`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

open scoped Matrix

/-! ### 1. Pointed Half-Space Polyhedron Vertex Optimality and Binary Indicator Finiteness -/

section PointedHalfspaceVertexMax

private lemma not_ray_mem_halfspacePolyhedron_of_nonneg_bddAbove {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {obj d y : n → ℝ} {M : ℝ}
    (hNonneg : ∀ z ∈ A.halfspacePolyhedron b, ∀ j : n, 0 ≤ z j)
    (hM : ∀ z ∈ A.halfspacePolyhedron b, obj ⬝ᵥ z ≤ M)
    (hy : y ∈ A.halfspacePolyhedron b) (hdObj : 0 ≤ obj ⬝ᵥ d)
    (hNoNeg : obj ⬝ᵥ d = 0 → ∃ j : n, d j < 0) :
    ¬ ∀ t : ℝ, 0 ≤ t → y + t • d ∈ A.halfspacePolyhedron b := by
  intro hRay
  rcases lt_or_eq_of_le hdObj with hPos | hZero
  · let t : ℝ := (|M - obj ⬝ᵥ y| + 1) / (obj ⬝ᵥ d)
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hPos.le
    have hUp : obj ⬝ᵥ (y + t • d) ≤ M := hM (y + t • d) (hRay t ht0)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hUp
    have hmul : t * (obj ⬝ᵥ d) = |M - obj ⬝ᵥ y| + 1 := div_mul_cancel₀ _ (ne_of_gt hPos)
    have habs : M - obj ⬝ᵥ y ≤ |M - obj ⬝ᵥ y| := le_abs_self _
    linarith
  · obtain ⟨j, hjNeg⟩ := hNoNeg hZero.symm
    let t : ℝ := y j / (-d j) + 1
    have ht0 : 0 ≤ t := by
      have hyj := hNonneg y hy j
      have hdPos : 0 < -d j := neg_pos.mpr hjNeg
      positivity
    have hNonnegT := hNonneg (y + t • d) (hRay t ht0) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t] at hNonnegT
    have hcalc : y j + (y j / (-d j) + 1) * d j = d j := by
      have hne : d j ≠ 0 := ne_of_lt hjNeg
      calc y j + (y j / (-d j) + 1) * d j
          = y j - (y j / d j) * d j + d j := by rw [div_neg]; ring
        _ = y j - y j + d j := by rw [div_mul_cancel₀ _ hne]
        _ = d j := by ring
    linarith

/-- Fundamental LP vertex attainment on any pointed (nonnegative-orthant-contained) half-space
polyhedron `A.halfspacePolyhedron b`: if `0 ≤ y j` for all `y ∈ A.halfspacePolyhedron b` and `j`,
`A.halfspacePolyhedron b` is nonempty, and `obj ⬝ᵥ ·` is bounded above on
`A.halfspacePolyhedron b`, then `obj ⬝ᵥ ·` attains a global maximum on `A.halfspacePolyhedron b`
at an extreme point of `A.halfspacePolyhedron b`. -/
theorem exists_mem_extremePoints_halfspacePolyhedron_max {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (obj : n → ℝ)
    (hNonneg : ∀ y ∈ A.halfspacePolyhedron b, ∀ j : n, 0 ≤ y j)
    (hNe : (A.halfspacePolyhedron b).Nonempty)
    (hBdd : BddAbove ((obj ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      ∀ y ∈ A.halfspacePolyhedron b, obj ⬝ᵥ y ≤ obj ⬝ᵥ v := by
  classical
  cases nonempty_fintype m
  obtain ⟨M, hMImg⟩ := hBdd
  have hM : ∀ y ∈ A.halfspacePolyhedron b, obj ⬝ᵥ y ≤ M := fun y hy ↦ hMImg ⟨y, hy, rfl⟩
  suffices hImprove : ∀ k : ℕ, ∀ y ∈ A.halfspacePolyhedron b,
      Fintype.card m - (Finset.univ.filter fun i : m ↦ (A *ᵥ y) i = b i).card ≤ k →
      ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b), obj ⬝ᵥ y ≤ obj ⬝ᵥ v by
    have hSub : ∀ y ∈ A.halfspacePolyhedron b,
        ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b), obj ⬝ᵥ y ≤ obj ⬝ᵥ v := fun y hy ↦
      hImprove _ y hy le_rfl
    obtain ⟨y₀, hy₀⟩ := hNe
    obtain ⟨v₀, hv₀, _⟩ := hSub y₀ hy₀
    have hExtFin : (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Finite :=
      Optimization.finite_extremePoints_halfspacePolyhedron A b
    have hExtNe : hExtFin.toFinset.Nonempty :=
      (Set.Finite.toFinset_nonempty hExtFin).mpr ⟨v₀, hv₀⟩
    obtain ⟨vStar, hvStarMem, hvStarMax⟩ := hExtFin.toFinset.exists_max_image (obj ⬝ᵥ ·) hExtNe
    rw [Set.Finite.mem_toFinset] at hvStarMem
    refine ⟨vStar, hvStarMem, fun y hy ↦ ?_⟩
    obtain ⟨v, hv, hyv⟩ := hSub y hy
    exact hyv.trans (hvStarMax v ((Set.Finite.mem_toFinset hExtFin).mpr hv))
  intro k
  induction k with
  | zero =>
    intro y hy hk
    by_cases hExt : y ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)
    · exact ⟨y, hExt, le_rfl⟩
    · exfalso
      rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff, not_and, not_forall] at hExt
      obtain ⟨w, hwImp⟩ := hExt hy
      rw [not_imp] at hwImp
      obtain ⟨hwAct, hwNe⟩ := hwImp
      have hCardEq : (Finset.univ.filter fun i : m ↦ (A *ᵥ y) i = b i) = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_le_univ (Finset.univ.filter fun i : m ↦ (A *ᵥ y) i = b i)
        omega
      have hwAllZero : ∀ i : m, (A *ᵥ w) i = 0 := fun i ↦ by
        have hMem : i ∈ Finset.univ.filter fun i : m ↦ (A *ᵥ y) i = b i := by
          rw [hCardEq]; exact Finset.mem_univ i
        exact hwAct i (Finset.mem_filter.mp hMem).2
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hwNe
      rw [Pi.zero_apply] at hj
      let d : n → ℝ := if 0 < w j then -w else w
      have hdNeg : d j < 0 := by
        dsimp only [d]; split_ifs with hpos
        · simp only [Pi.neg_apply]; linarith
        · exact lt_of_le_of_ne (le_of_not_gt hpos) hj
      have hdZero : ∀ i : m, (A *ᵥ d) i = 0 := fun i ↦ by
        dsimp only [d]; split_ifs <;> simp [Matrix.mulVec_neg, hwAllZero i]
      let t : ℝ := y j / (-d j) + 1
      have hMemT : y + t • d ∈ A.halfspacePolyhedron b := by
        rw [Matrix.mem_halfspacePolyhedron_iff] at hy ⊢
        intro i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hdZero i,
          smul_zero, add_zero]
        exact hy i
      have hNonnegT := hNonneg (y + t • d) hMemT j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t] at hNonnegT
      have hcalc : y j + (y j / (-d j) + 1) * d j = d j := by
        have hne : d j ≠ 0 := ne_of_lt hdNeg
        calc y j + (y j / (-d j) + 1) * d j
            = y j - (y j / d j) * d j + d j := by rw [div_neg]; ring
          _ = y j - y j + d j := by rw [div_mul_cancel₀ _ hne]
          _ = d j := by ring
      linarith
  | succ k ih =>
    intro y hy hk
    by_cases hExt : y ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)
    · exact ⟨y, hExt, le_rfl⟩
    · rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff, not_and, not_forall] at hExt
      obtain ⟨w, hwImp⟩ := hExt hy
      rw [not_imp] at hwImp
      obtain ⟨hwAct, hwNe⟩ := hwImp
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hwNe
      rw [Pi.zero_apply] at hj₀
      let d : n → ℝ :=
        if 0 < obj ⬝ᵥ w then w
        else if obj ⬝ᵥ w < 0 then -w
        else if w j₀ < 0 then w else -w
      have hdObj : 0 ≤ obj ⬝ᵥ d := by
        dsimp only [d]
        split_ifs with h1 h2 h3
        · exact h1.le
        · rw [dotProduct_neg]; linarith
        · linarith
        · rw [dotProduct_neg]; linarith
      have hdAct : ∀ i : m, (A *ᵥ y) i = b i → (A *ᵥ d) i = 0 := fun i hi ↦ by
        dsimp only [d]; split_ifs <;> simp [Matrix.mulVec_neg, hwAct i hi]
      have hNoNeg : obj ⬝ᵥ d = 0 → ∃ j : n, d j < 0 := by
        intro hZero
        refine ⟨j₀, ?_⟩
        dsimp only [d] at hZero ⊢
        split_ifs at hZero ⊢ with h1 h2 h3
        · linarith
        · rw [dotProduct_neg] at hZero; linarith
        · exact h3
        · simp only [Pi.neg_apply, Left.neg_neg_iff]
          exact lt_of_le_of_ne (le_of_not_gt h3) hj₀.symm
      have hNotRay :=
        not_ray_mem_halfspacePolyhedron_of_nonneg_bddAbove hNonneg hM hy hdObj hNoNeg
      have hPosSetNe : (Finset.univ.filter fun i : m ↦ 0 < (A *ᵥ d) i).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        apply hNotRay
        intro t ht
        rw [Matrix.mem_halfspacePolyhedron_iff] at hy ⊢
        intro i
        have hLe0 : (A *ᵥ d) i ≤ 0 := by
          by_contra hGt
          have hMem : i ∈ Finset.univ.filter fun i : m ↦ 0 < (A *ᵥ d) i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hGt⟩
          rw [hEmp] at hMem
          exact Finset.notMem_empty i hMem
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hy i]
      let stepRatio : m → ℝ := fun i ↦ (b i - (A *ᵥ y) i) / (A *ᵥ d) i
      obtain ⟨iStar, hiStarMem, hiStarMin⟩ :=
        (Finset.univ.filter fun i : m ↦ 0 < (A *ᵥ d) i).exists_min_image stepRatio hPosSetNe
      have hiStarPos : 0 < (A *ᵥ d) iStar := (Finset.mem_filter.mp hiStarMem).2
      have hiStarNotAct : (A *ᵥ y) iStar ≠ b iStar := fun hEq ↦ by
        linarith [hdAct iStar hEq]
      rw [Matrix.mem_halfspacePolyhedron_iff] at hy
      let α : ℝ := stepRatio iStar
      have hαNonneg : 0 ≤ α := div_nonneg (sub_nonneg.mpr (hy iStar)) hiStarPos.le
      let y' : n → ℝ := y + α • d
      have hy'Mem : y' ∈ A.halfspacePolyhedron b := by
        rw [Matrix.mem_halfspacePolyhedron_iff]
        intro i
        dsimp only [y']
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt ((A *ᵥ d) i) 0 with hLe0 | hGt0
        · nlinarith [hy i]
        · have hRatioLe : α ≤ (b i - (A *ᵥ y) i) / (A *ᵥ d) i :=
            hiStarMin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hGt0⟩)
          have hMulLe : α * (A *ᵥ d) i ≤ b i - (A *ᵥ y) i :=
            (le_div_iff₀ hGt0).mp hRatioLe
          linarith
      have hy'Obj : obj ⬝ᵥ y ≤ obj ⬝ᵥ y' := by
        dsimp only [y']
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        nlinarith
      have hActStrictSub :
          (Finset.univ.filter fun i : m ↦ (A *ᵥ y) i = b i) ⊂
            (Finset.univ.filter fun i : m ↦ (A *ᵥ y') i = b i) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨iStar, Finset.mem_filter.mpr ⟨Finset.mem_univ iStar, ?_⟩,
            fun hMem ↦ hiStarNotAct (Finset.mem_filter.mp hMem).2⟩
          dsimp only [y', α, stepRatio]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            div_mul_cancel₀ _ (ne_of_gt hiStarPos)]
          ring
        · intro i hi
          have hiEq : (A *ᵥ y) i = b i := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          dsimp only [y']
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hdAct i hiEq, mul_zero, add_zero, hiEq]
      have hCardLt :
          (Finset.univ.filter fun i : m ↦ (A *ᵥ y) i = b i).card <
            (Finset.univ.filter fun i : m ↦ (A *ᵥ y') i = b i).card :=
        Finset.card_lt_card hActStrictSub
      have hCardLeUniv := Finset.card_le_univ (Finset.univ.filter fun i : m ↦ (A *ᵥ y') i = b i)
      have hk' : Fintype.card m - (Finset.univ.filter fun i : m ↦ (A *ᵥ y') i = b i).card ≤ k := by
        omega
      obtain ⟨v, hvExt, hy'v⟩ := ih y' hy'Mem hk'
      exact ⟨v, hvExt, hy'Obj.trans hy'v⟩

private lemma finite_binaryFun {ι : Type*} [Finite ι] :
    ({u : ι → ℝ | ∀ i, Optimization.IsBinary (u i)}).Finite := by
  have hEq : {u : ι → ℝ | ∀ i, Optimization.IsBinary (u i)} =
      {u : ι → ℝ | ∀ i, u i ∈ ({0, 1} : Set ℝ)} := by
    ext u; simp [Optimization.isBinary_iff]
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton 1).insert 0

/-- Finiteness of `{c : BinaryUncChoice B T | IsBudgetedBinaryChoice βpl βpv c}` whenever `B` is
finite. -/
theorem finite_isBudgetedBinaryChoice (B : Type*) [Finite B] (T : ℕ) (βpl βpv : ℝ) :
    ({c : BinaryUncChoice B T | IsBudgetedBinaryChoice βpl βpv c}).Finite := by
  let toTuple : BinaryUncChoice B T →
      ((Fin T → ℝ) × (Fin T → ℝ)) × ((B × Fin T → ℝ) × (B × Fin T → ℝ)) :=
    fun c ↦ ((c.uPlus, c.uMinus), (Function.uncurry c.vPlus, Function.uncurry c.vMinus))
  have hinj : Function.Injective toTuple := fun c₁ c₂ h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨hu1, hu2⟩
    rcases Prod.mk.inj h2 with ⟨hv1, hv2⟩
    cases c₁; cases c₂
    simp only [BinaryUncChoice.mk.injEq] at hu1 hu2 hv1 hv2 ⊢
    exact ⟨hu1, hu2, funext₂ fun i t ↦ congrFun hv1 (i, t),
      funext₂ fun i t ↦ congrFun hv2 (i, t)⟩
  have hprod := ((finite_binaryFun (ι := Fin T)).prod (finite_binaryFun (ι := Fin T))).prod
    ((finite_binaryFun (ι := B × Fin T)).prod (finite_binaryFun (ι := B × Fin T)))
  refine Set.Finite.of_finite_image (hprod.subset ?_) hinj.injOn
  rintro _ ⟨c, hc, rfl⟩
  rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff] at hc
  exact ⟨⟨hc.1, hc.2.1⟩, ⟨fun p ↦ hc.2.2.1 p.1 p.2, fun p ↦ hc.2.2.2.1 p.1 p.2⟩⟩

end PointedHalfspaceVertexMax

/-! ### 2. ARO Dual Polyhedron Extreme Points and Finite Big-M Existence -/

section AroDualExtremeAndBigM

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Row index type for the half-space presentation `A *ᵥ y ≤ b` of
`IsUnrestrictedIneqDualFeasible (aroPrimalMatrix G) (aroPrimalCost G)`. -/
abbrev AroDualHalfspaceRowIdx (B L : Type*) (T : ℕ) (R : Type*) :=
  AroPrimalVarIdx B L T ⊕ (AroPrimalVarIdx B L T ⊕ AroDualRowIdx B L T R)

/-- Half-space constraint matrix representing `(aroPrimalMatrix G)ᵀ *ᵥ y ≤ aroPrimalCost G`,
`-(aroPrimalMatrix G)ᵀ *ᵥ y ≤ -aroPrimalCost G`, and `-y ≤ 0`. -/
noncomputable def aroDualHalfspaceMatrix
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) :
    Matrix (AroDualHalfspaceRowIdx B L T R) (AroDualRowIdx B L T R) ℝ :=
  Matrix.fromRows ((aroPrimalMatrix G)ᵀ)
    (Matrix.fromRows (-(aroPrimalMatrix G)ᵀ) (-1))

/-- Right-hand side vector for `aroDualHalfspaceMatrix G`. -/
def aroDualHalfspaceRhs (G : DistributionGrid B L T R) :
    AroDualHalfspaceRowIdx B L T R → ℝ :=
  Sum.elim (aroPrimalCost G) (Sum.elim (-aroPrimalCost G) 0)

/-- Pointed half-space polyhedron of inequality dual vectors for
`(aroPrimalMatrix G, aroPrimalCost G)`. -/
noncomputable def aroDualHalfspacePolyhedron [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) : Set (AroDualRowIdx B L T R → ℝ) :=
  (aroDualHalfspaceMatrix G).halfspacePolyhedron (aroDualHalfspaceRhs G)

/-- Membership in `aroDualHalfspacePolyhedron G` is equivalent to
`IsUnrestrictedIneqDualFeasible (aroPrimalMatrix G) (aroPrimalCost G) y`. -/
theorem mem_aroDualHalfspacePolyhedron_iff [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (y : AroDualRowIdx B L T R → ℝ) :
    y ∈ aroDualHalfspacePolyhedron G ↔
      LinearProgramming.IsUnrestrictedIneqDualFeasible (aroPrimalMatrix G) (aroPrimalCost G) y := by
  rw [aroDualHalfspacePolyhedron, Matrix.mem_halfspacePolyhedron_iff,
    LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
  constructor
  · intro h
    refine ⟨funext fun col ↦ le_antisymm ?_ ?_, fun row ↦ ?_⟩
    · simpa [aroDualHalfspaceMatrix, aroDualHalfspaceRhs] using h (Sum.inl col)
    · have hneg := h (Sum.inr (Sum.inl col))
      simp only [aroDualHalfspaceMatrix, aroDualHalfspaceRhs, Matrix.fromRows_mulVec,
        Sum.elim_inr, Sum.elim_inl, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] at hneg
      exact hneg
    · have hrow := h (Sum.inr (Sum.inr row))
      simp only [aroDualHalfspaceMatrix, aroDualHalfspaceRhs, Matrix.fromRows_mulVec,
        Sum.elim_inr, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
        Left.neg_nonpos_iff] at hrow
      exact hrow
  · rintro ⟨hEq, hNonneg⟩ row
    rcases row with col | (col | r)
    · simp [aroDualHalfspaceMatrix, aroDualHalfspaceRhs, hEq]
    · simp [aroDualHalfspaceMatrix, aroDualHalfspaceRhs, Matrix.neg_mulVec, hEq]
    · simp [aroDualHalfspaceMatrix, aroDualHalfspaceRhs, Matrix.neg_mulVec, hNonneg r]

/-- Finite candidate pool of ARO dual multiplier vectors projected from extreme points of
`aroDualHalfspacePolyhedron G`. -/
noncomputable def aroDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) : Set (AroDualVars B L T R) :=
  aroDualVarsOfVec '' Set.extremePoints ℝ (aroDualHalfspacePolyhedron G)

theorem aroDualExtremePoints_def [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R] (G : DistributionGrid B L T R) :
    aroDualExtremePoints G =
      aroDualVarsOfVec '' Set.extremePoints ℝ (aroDualHalfspacePolyhedron G) := rfl

/-- Every extreme dual candidate in `aroDualExtremePoints G` satisfies `AroDualFeasible G`. -/
theorem aroDualFeasible_of_mem_aroDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R] {G : DistributionGrid B L T R}
    {μ : AroDualVars B L T R} (hμ : μ ∈ aroDualExtremePoints G) :
    AroDualFeasible G μ := by
  rcases hμ with ⟨y, hyExt, rfl⟩
  exact aroDualFeasible_aroDualVarsOfVec G
    ((mem_aroDualHalfspacePolyhedron_iff G y).mp (extremePoints_subset hyExt))

/-- Finiteness of `aroDualExtremePoints G`, inherited from
`Optimization.finite_extremePoints_halfspacePolyhedron`. -/
theorem finite_aroDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R] (G : DistributionGrid B L T R) :
    (aroDualExtremePoints G).Finite :=
  (Optimization.finite_extremePoints_halfspacePolyhedron
    (aroDualHalfspaceMatrix G) (aroDualHalfspaceRhs G)).image aroDualVarsOfVec

/-- Nonemptiness of `aroDualExtremePoints G` for every distribution grid `G`. -/
theorem nonempty_aroDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R] (G : DistributionGrid B L T R) :
    (aroDualExtremePoints G).Nonempty := by
  obtain ⟨μ₀, hμ₀⟩ := exists_aroDualFeasible G
  obtain ⟨slack₀, hy₀⟩ := (aroDual_iff_isUnrestrictedIneqDualFeasible G μ₀).mp hμ₀
  have hNe : (aroDualHalfspacePolyhedron G).Nonempty :=
    ⟨aroDualVec μ₀ slack₀, (mem_aroDualHalfspacePolyhedron_iff G _).mpr hy₀⟩
  have hNonneg : ∀ y ∈ aroDualHalfspacePolyhedron G, ∀ r, 0 ≤ y r := fun y hy r ↦
    ((mem_aroDualHalfspacePolyhedron_iff G y).mp hy).nonneg r
  have hBdd0 :
      BddAbove (((0 : AroDualRowIdx B L T R → ℝ) ⬝ᵥ ·) '' aroDualHalfspacePolyhedron G) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; simp⟩
  obtain ⟨v, hvExt, _⟩ := exists_mem_extremePoints_halfspacePolyhedron_max
    (aroDualHalfspaceMatrix G) (aroDualHalfspaceRhs G) 0 hNonneg hNe hBdd0
  exact ⟨aroDualVarsOfVec v, v, hvExt, rfl⟩

/-- For any fixed uncertainty realization `u`, if the continuous dispatch LP is feasible at
`(x, w)`, its LP recourse `lpRecourse` is attained at a dual extreme point
`μ ∈ aroDualExtremePoints G`. -/
theorem lpRecourse_attained_by_aroDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R] (G : DistributionGrid B L T R)
    (x : InvestmentPlan B) (w : B → Fin T → ℝ) (u : UncertaintyPoint B T)
    (hP : ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w) :
    ∃ μ ∈ aroDualExtremePoints G,
      lpRecourse (G.withLoadsAndPv u.pl u.pv) x w = aroDualObj G x w u μ := by
  obtain ⟨yPrimal, hyPrimal, hyPrimalW⟩ := hP
  obtain ⟨μ₀, hμ₀⟩ := exists_aroDualFeasible G
  obtain ⟨slack₀, hy₀⟩ := (aroDual_iff_isUnrestrictedIneqDualFeasible G μ₀).mp hμ₀
  have hNe : (aroDualHalfspacePolyhedron G).Nonempty :=
    ⟨aroDualVec μ₀ slack₀, (mem_aroDualHalfspacePolyhedron_iff G _).mpr hy₀⟩
  have hNonneg : ∀ y ∈ aroDualHalfspacePolyhedron G, ∀ r, 0 ≤ y r := fun y hy r ↦
    ((mem_aroDualHalfspacePolyhedron_iff G y).mp hy).nonneg r
  have hBdd : BddAbove ((aroPrimalRhs G x w u ⬝ᵥ ·) '' aroDualHalfspacePolyhedron G) := by
    refine ⟨totalOpCost (G.withLoadsAndPv u.pl u.pv) yPrimal, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    have hyLP := (mem_aroDualHalfspacePolyhedron_iff G y).mp hy
    rw [aroPrimalRhs_dot_eq]
    exact aro_single_weak_duality G x w u yPrimal (aroDualVarsOfVec y) hyPrimal hyPrimalW
      (aroDualFeasible_aroDualVarsOfVec G hyLP)
  obtain ⟨vStar, hvStarExt, hvStarMax⟩ := exists_mem_extremePoints_halfspacePolyhedron_max
    (aroDualHalfspaceMatrix G) (aroDualHalfspaceRhs G) (aroPrimalRhs G x w u) hNonneg hNe hBdd
  obtain ⟨hStrongVal, yOpt, μOpt, hyOpt, hyOptW, hμOpt, hOptEq⟩ :=
    aro_single_strong_duality G x w u ⟨yPrimal, hyPrimal, hyPrimalW⟩ ⟨μ₀, hμ₀⟩
  obtain ⟨slackOpt, hyOptLP⟩ := (aroDual_iff_isUnrestrictedIneqDualFeasible G μOpt).mp hμOpt
  have hLe1 : lpRecourse (G.withLoadsAndPv u.pl u.pv) x w ≤
      aroDualObj G x w u (aroDualVarsOfVec vStar) := by
    have h1 : lpRecourse (G.withLoadsAndPv u.pl u.pv) x w ≤
        totalOpCost (G.withLoadsAndPv u.pl u.pv) yOpt :=
      lpRecourse_le (bddBelow_lpRecourse_set _ x w) hyOpt hyOptW
    have h2 : aroDualObj G x w u μOpt ≤ aroDualObj G x w u (aroDualVarsOfVec vStar) := by
      rw [← aroPrimalRhs_dot_aroDualVec G x w u μOpt slackOpt, ← aroPrimalRhs_dot_eq]
      exact hvStarMax _ ((mem_aroDualHalfspacePolyhedron_iff G _).mpr hyOptLP)
    linarith
  have hLe2 : aroDualObj G x w u (aroDualVarsOfVec vStar) ≤
      lpRecourse (G.withLoadsAndPv u.pl u.pv) x w :=
    le_lpRecourse ⟨yPrimal, hyPrimal, hyPrimalW⟩ fun y hy hyw ↦
      aro_single_weak_duality G x w u y (aroDualVarsOfVec vStar) hy hyw
        (aroDualFeasible_of_mem_aroDualExtremePoints ⟨vStar, hvStarExt, rfl⟩)
  exact ⟨aroDualVarsOfVec vStar, ⟨vStar, hvStarExt, rfl⟩, le_antisymm hLe1 hLe2⟩

/-- Joint extreme-point attainment of `aroLpRecourse`: under integer budgets `kpl, kpv` and primal
recourse feasibility across `decomposedBudgetedSet`, `aroLpRecourse` is attained at a binary
uncertainty choice `c` and a dual extreme point `μ ∈ aroDualExtremePoints G`. -/
theorem aroLpRecourse_attained_by_extreme_cut [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (kpl kpv : ℕ) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (hP : ∀ u ∈ decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ),
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w) :
    ∃ (c : BinaryUncChoice B T) (μ : AroDualVars B L T R),
      IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c ∧
      μ ∈ aroDualExtremePoints G ∧
      aroLpRecourse G U (kpl : ℝ) (kpv : ℝ) x w =
        aroDualObj G x w (realizeBinaryUnc U c) μ := by
  classical
  let C : Set (BinaryUncChoice B T) := {c | IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c}
  have hCne : C.Nonempty := ⟨⟨0, 0, 0, 0⟩, by
    rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff]
    exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, by simp, fun _ ↦ by simp⟩⟩
  have hCfin : C.Finite := finite_isBudgetedBinaryChoice B T (kpl : ℝ) (kpv : ℝ)
  have hPoolFin : (C ×ˢ aroDualExtremePoints G).Finite :=
    hCfin.prod (finite_aroDualExtremePoints G)
  have hPoolNe : hPoolFin.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty hPoolFin).mpr (hCne.prod (nonempty_aroDualExtremePoints G))
  obtain ⟨⟨cStar, μStar⟩, hMemStar, hMaxStar⟩ := hPoolFin.toFinset.exists_max_image
    (fun p : BinaryUncChoice B T × AroDualVars B L T R ↦
      aroDualObj G x w (realizeBinaryUnc U p.1) p.2) hPoolNe
  rw [Set.Finite.mem_toFinset] at hMemStar
  rcases hMemStar with ⟨hcStar, hμStar⟩
  refine ⟨cStar, μStar, hcStar, hμStar, le_antisymm ?_ ?_⟩
  · rw [aroLpRecourse_apply]
    obtain ⟨c₀, hc₀⟩ := hCne
    refine csSup_le ⟨_, realizeBinaryUnc U c₀,
      realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV hc₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    obtain ⟨μ, hμExt, hLpEq⟩ := lpRecourse_attained_by_aroDualExtremePoints G x w u (hP u hu)
    rw [hLpEq]
    have hSupBin := sSup_decomposedBudgetedSet_bilinear_eq_max_binary hPL hPV kpl kpv
      (fun i t ↦ -μ.a i t) (fun i t ↦ x.gammaPv i * μ.iDual i t)
    let fUnc (u' : UncertaintyPoint B T) : ℝ :=
      ∑ i : B, ∑ t : Fin T, ((-μ.a i t) * u'.pl i t + (x.gammaPv i * μ.iDual i t) * u'.pv t)
    have hImgFin : ((fun c ↦ fUnc (realizeBinaryUnc U c)) '' C).Finite := hCfin.image _
    obtain ⟨mVal, hmMem, hmMax⟩ := hImgFin.toFinset.exists_max_image id
      ((Set.Finite.toFinset_nonempty hImgFin).mpr ⟨fUnc (realizeBinaryUnc U c₀), c₀, hc₀, rfl⟩)
    rw [Set.Finite.mem_toFinset] at hmMem
    have hmGreatest : IsGreatest ((fun c ↦ fUnc (realizeBinaryUnc U c)) '' C) mVal :=
      ⟨hmMem, fun y hy ↦ hmMax y ((Set.Finite.mem_toFinset hImgFin).mpr hy)⟩
    obtain ⟨cOpt, hcOpt, rfl⟩ := hmMem
    have hBddU : BddAbove (fUnc '' decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) := by
      refine ⟨∑ i : B, ∑ t : Fin T, (|-μ.a i t| * (U.nomPL i t + U.devPL i t) +
        |x.gammaPv i * μ.iDual i t| * (U.nomPV t + U.devPV t)), ?_⟩
      rintro _ ⟨u', hu', rfl⟩
      dsimp only [fUnc]
      rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff, mem_decomposedPvSet_iff] at hu'
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ add_le_add ?_ ?_
      · have hpl : u'.pl i t ≤ U.nomPL i t + U.devPL i t := by
          linarith [(abs_le.mp (hu'.1.2.1 i t)).2]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hu'.1.1 i t)).trans
          (mul_le_mul_of_nonneg_left hpl (abs_nonneg _))
      · have hpv : u'.pv t ≤ U.nomPV t + U.devPV t := by
          linarith [(abs_le.mp (hu'.2.2.1 t)).2]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hu'.2.1 t)).trans
          (mul_le_mul_of_nonneg_left hpv (abs_nonneg _))
    have hfLe : fUnc u ≤ fUnc (realizeBinaryUnc U cOpt) := by
      have h1 : fUnc u ≤ sSup (fUnc '' decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) :=
        le_csSup hBddU ⟨u, hu, rfl⟩
      have hSupBin' :
          sSup (fUnc '' decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) =
            sSup ((fun c ↦ fUnc (realizeBinaryUnc U c)) '' C) := hSupBin
      rwa [hSupBin', hmGreatest.csSup_eq] at h1
    have hObjSplit : ∀ u' : UncertaintyPoint B T,
        aroDualObj G x w u' μ = fUnc u' + aroDualObj G x w ⟨0, 0⟩ μ := fun u' ↦ by
      rw [aroDualObj_apply, aroDualObj_apply]
      dsimp only [fUnc]
      have hSum : ∀ i : B,
          (∑ t : Fin T, (-u'.pl i t * μ.a i t - G.loadQ i t * μ.b i t + G.genPmax i * μ.f i t +
              G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
              G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
              u'.pv t * x.gammaPv i * μ.iDual i t + G.socMin * x.gammaBat i * μ.kMin i t +
              G.socMax * x.gammaBat i * μ.kMax i t + G.maxBatPower * w i t * μ.lDual i t +
              (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
              G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) =
          (∑ t : Fin T, ((-μ.a i t) * u'.pl i t + (x.gammaPv i * μ.iDual i t) * u'.pv t)) +
          (∑ t : Fin T, (-(0 : B → Fin T → ℝ) i t * μ.a i t - G.loadQ i t * μ.b i t +
              G.genPmax i * μ.f i t + G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
              G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
              (0 : Fin T → ℝ) t * x.gammaPv i * μ.iDual i t +
              G.socMin * x.gammaBat i * μ.kMin i t + G.socMax * x.gammaBat i * μ.kMax i t +
              G.maxBatPower * w i t * μ.lDual i t +
              (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
              G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) :=
        fun i ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by simp only [Pi.zero_apply]; ring
      simp_rw [hSum, Finset.sum_add_distrib]
      ring
    have hLeCOpt : aroDualObj G x w u μ ≤ aroDualObj G x w (realizeBinaryUnc U cOpt) μ := by
      rw [hObjSplit u, hObjSplit (realizeBinaryUnc U cOpt)]
      exact add_le_add_left hfLe _
    exact hLeCOpt.trans
      (hMaxStar (cOpt, μ) ((Set.Finite.mem_toFinset hPoolFin).mpr ⟨hcOpt, hμExt⟩))
  · have huStar := realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV hcStar
    have hWeak : aroDualObj G x w (realizeBinaryUnc U cStar) μStar ≤
        lpRecourse (G.withLoadsAndPv (realizeBinaryUnc U cStar).pl
          (realizeBinaryUnc U cStar).pv) x w :=
      le_lpRecourse (hP _ huStar) fun y hy hyw ↦
        aro_single_weak_duality G x w _ y μStar hy hyw
          (aroDualFeasible_of_mem_aroDualExtremePoints hμStar)
    rw [aroLpRecourse_apply]
    exact hWeak.trans
      (le_csSup (bddAbove_aroLpRecourse_image G U (kpl : ℝ) (kpv : ℝ) x w)
        ⟨realizeBinaryUnc U cStar, huStar, rfl⟩)

/-- Existence of a finite uniform Big-$M$ constant `0 ≤ M` depending only on the network `G`
(independent of `U, kpl, kpv, x, w`) such that the Big-$M$ linearized ARO dual subproblem
`(15)--(16)` is exact for every feasible `(x, w)`. -/
theorem exists_bigM_sufficient_aro [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R] (G : DistributionGrid B L T R) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ μ ∈ aroDualExtremePoints G, IsAroDualBoundedByM M μ) ∧
      ∀ (U : ForecastDeviation B T),
        (∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) →
        (∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) →
        ∀ (kpl kpv : ℕ) (x : InvestmentPlan B) (w : B → Fin T → ℝ),
          (∀ u ∈ decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ),
            ∃ y : DispatchSchedule B L T,
              IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w) →
          aroLpRecourse G U (kpl : ℝ) (kpv : ℝ) x w =
            sSup ((aroBigMDspObj G U x w ·) '' {s | IsAroBigMDspFeasible G kpl kpv M s}) := by
  classical
  have hFin := finite_aroDualExtremePoints G
  let dualBound (μ : AroDualVars B L T R) : ℝ :=
    ∑ i : B, ∑ t : Fin T, (|μ.a i t| + |μ.iDual i t|)
  let M : ℝ := hFin.toFinset.sup'
    ((Set.Finite.toFinset_nonempty hFin).mpr (nonempty_aroDualExtremePoints G)) dualBound
  obtain ⟨μ₀, hμ₀⟩ := nonempty_aroDualExtremePoints G
  have hM0 : 0 ≤ M := by
    have h0 : 0 ≤ dualBound μ₀ :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ by positivity
    exact h0.trans (Finset.le_sup' dualBound ((Set.Finite.mem_toFinset hFin).mpr hμ₀))
  have hMBdd : ∀ μ ∈ aroDualExtremePoints G, IsAroDualBoundedByM M μ := fun μ hμ ↦ by
    have hleM : dualBound μ ≤ M :=
      Finset.le_sup' dualBound ((Set.Finite.mem_toFinset hFin).mpr hμ)
    rw [isAroDualBoundedByM_iff]
    have hTermLe : ∀ i t, |μ.a i t| + |μ.iDual i t| ≤ dualBound μ := fun i t ↦ by
      have h1 : |μ.a i t| + |μ.iDual i t| ≤ ∑ t' : Fin T, (|μ.a i t'| + |μ.iDual i t'|) :=
        Finset.single_le_sum (f := fun t' ↦ |μ.a i t'| + |μ.iDual i t'|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ t)
      have h2 : (∑ t' : Fin T, (|μ.a i t'| + |μ.iDual i t'|)) ≤ dualBound μ :=
        Finset.single_le_sum (f := fun i' ↦ ∑ t' : Fin T, (|μ.a i' t'| + |μ.iDual i' t'|))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
      exact h1.trans h2
    exact ⟨fun i t ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans ((hTermLe i t).trans hleM),
      fun i t ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans ((hTermLe i t).trans hleM)⟩
  refine ⟨M, hM0, hMBdd, fun U hPL hPV kpl kpv x w hP ↦ ?_⟩
  refine aroLpRecourse_eq_sSup_bigMDsp G U hPL hPV kpl kpv M x w hP fun u hu ↦ ?_
  obtain ⟨μ, hμExt, hEq⟩ := lpRecourse_attained_by_aroDualExtremePoints G x w u (hP u hu)
  exact ⟨μ, aroDualFeasible_of_mem_aroDualExtremePoints hμExt, hMBdd μ hμExt, hEq.le⟩

end AroDualExtremeAndBigM

/-! ### 3. ARSO Dual Extreme Points and Finite Big-M Existence -/

section ArsoDualExtremeAndBigM

variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Finite candidate pool of ARSO scenario-indexed dual multiplier families where each scenario `s`
lies in `aroDualExtremePoints (G.withScaledScenario sc s)`. -/
def arsoDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) :
    Set (S → AroDualVars B L T R) :=
  {μ | ∀ s : S, μ s ∈ aroDualExtremePoints (G.withScaledScenario sc s)}

theorem arsoDualExtremePoints_def [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) :
    arsoDualExtremePoints G sc =
      {μ | ∀ s : S, μ s ∈ aroDualExtremePoints (G.withScaledScenario sc s)} := rfl

/-- Every candidate in `arsoDualExtremePoints G sc` satisfies `ArsoDualFeasible G sc`. -/
theorem arsoDualFeasible_of_mem_arsoDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    {G : DistributionGrid B L T R} {sc : ScenarioEnsemble B S T}
    {μ : S → AroDualVars B L T R} (hμ : μ ∈ arsoDualExtremePoints G sc) :
    ArsoDualFeasible G sc μ :=
  fun s ↦ aroDualFeasible_of_mem_aroDualExtremePoints (hμ s)

/-- Finiteness of `arsoDualExtremePoints G sc` for finite scenario set `S`. -/
theorem finite_arsoDualExtremePoints [Fintype B] [Fintype L] [Fintype R] [Finite S]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) :
    (arsoDualExtremePoints G sc).Finite :=
  Set.Finite.pi' fun s ↦ finite_aroDualExtremePoints (G.withScaledScenario sc s)

/-- Nonemptiness of `arsoDualExtremePoints G sc`. -/
theorem nonempty_arsoDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) :
    (arsoDualExtremePoints G sc).Nonempty := by
  choose μ hμ using fun s : S ↦ nonempty_aroDualExtremePoints (G.withScaledScenario sc s)
  exact ⟨μ, hμ⟩

private lemma isContinuousDispatchFeasible_withScaledScenario_iff
    [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S)
    (pl : B → Fin T → ℝ) (x : InvestmentPlan B) (y : DispatchSchedule B L T) :
    IsContinuousDispatchFeasible
        ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)) x y ↔
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y := by
  rw [isContinuousDispatchFeasible_iff, isContinuousDispatchFeasible_iff]
  simp only [netActiveInj_apply, netReactiveInj_apply,
    DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_toBus,
    DistributionGrid.withLoadsAndPv_lineRes, DistributionGrid.withLoadsAndPv_lineReact,
    DistributionGrid.withLoadsAndPv_thermA, DistributionGrid.withLoadsAndPv_thermB,
    DistributionGrid.withLoadsAndPv_thermC, DistributionGrid.withLoadsAndPv_lineSmax,
    DistributionGrid.withLoadsAndPv_loadP, DistributionGrid.withLoadsAndPv_loadQ,
    DistributionGrid.withLoadsAndPv_genPmax, DistributionGrid.withLoadsAndPv_genQmin,
    DistributionGrid.withLoadsAndPv_genQmax, DistributionGrid.withLoadsAndPv_voltMin,
    DistributionGrid.withLoadsAndPv_voltMax, DistributionGrid.withLoadsAndPv_angleMin,
    DistributionGrid.withLoadsAndPv_angleMax, DistributionGrid.withLoadsAndPv_pvAvail,
    DistributionGrid.withLoadsAndPv_socMin, DistributionGrid.withLoadsAndPv_socMax,
    DistributionGrid.withLoadsAndPv_socInit, DistributionGrid.withLoadsAndPv_effCh,
    DistributionGrid.withLoadsAndPv_effDs, DistributionGrid.withLoadsAndPv_maxBatPower,
    DistributionGrid.withLoadsAndPv_deltaT,
    DistributionGrid.withScaledScenario_fromBus, DistributionGrid.withScaledScenario_toBus,
    DistributionGrid.withScaledScenario_lineRes, DistributionGrid.withScaledScenario_lineReact,
    DistributionGrid.withScaledScenario_thermA, DistributionGrid.withScaledScenario_thermB,
    DistributionGrid.withScaledScenario_thermC, DistributionGrid.withScaledScenario_lineSmax,
    DistributionGrid.withScaledScenario_loadQ, DistributionGrid.withScaledScenario_genPmax,
    DistributionGrid.withScaledScenario_genQmin, DistributionGrid.withScaledScenario_genQmax,
    DistributionGrid.withScaledScenario_voltMin, DistributionGrid.withScaledScenario_voltMax,
    DistributionGrid.withScaledScenario_angleMin, DistributionGrid.withScaledScenario_angleMax,
    DistributionGrid.withScaledScenario_socMin, DistributionGrid.withScaledScenario_socMax,
    DistributionGrid.withScaledScenario_socInit, DistributionGrid.withScaledScenario_effCh,
    DistributionGrid.withScaledScenario_effDs, DistributionGrid.withScaledScenario_maxBatPower,
    DistributionGrid.withScaledScenario_deltaT,
    DistributionGrid.withLoadAndScenarioPv_fromBus, DistributionGrid.withLoadAndScenarioPv_toBus,
    DistributionGrid.withLoadAndScenarioPv_lineRes,
    DistributionGrid.withLoadAndScenarioPv_lineReact,
    DistributionGrid.withLoadAndScenarioPv_thermA, DistributionGrid.withLoadAndScenarioPv_thermB,
    DistributionGrid.withLoadAndScenarioPv_thermC, DistributionGrid.withLoadAndScenarioPv_lineSmax,
    DistributionGrid.withLoadAndScenarioPv_loadP, DistributionGrid.withLoadAndScenarioPv_loadQ,
    DistributionGrid.withLoadAndScenarioPv_genPmax, DistributionGrid.withLoadAndScenarioPv_genQmin,
    DistributionGrid.withLoadAndScenarioPv_genQmax, DistributionGrid.withLoadAndScenarioPv_voltMin,
    DistributionGrid.withLoadAndScenarioPv_voltMax,
    DistributionGrid.withLoadAndScenarioPv_angleMin,
    DistributionGrid.withLoadAndScenarioPv_angleMax,
    DistributionGrid.withLoadAndScenarioPv_pvAvail, DistributionGrid.withLoadAndScenarioPv_socMin,
    DistributionGrid.withLoadAndScenarioPv_socMax, DistributionGrid.withLoadAndScenarioPv_socInit,
    DistributionGrid.withLoadAndScenarioPv_effCh, DistributionGrid.withLoadAndScenarioPv_effDs,
    DistributionGrid.withLoadAndScenarioPv_maxBatPower,
    DistributionGrid.withLoadAndScenarioPv_deltaT]
  exact Iff.rfl

/-- For any fixed load profile `pl`, expected scenario LP recourse is attained at an extreme-point
family `μ ∈ arsoDualExtremePoints G sc`. -/
theorem expectedLpRecourse_attained_by_arsoDualExtremePoints [Fintype B] [Fintype L] [Fintype R]
    [Fintype S] [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (hP : ∀ s : S, ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s) :
    ∃ μ ∈ arsoDualExtremePoints G sc,
      (∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) =
        arsoDualObj G sc x w pl μ := by
  have hScen : ∀ s : S, ∃ ν ∈ aroDualExtremePoints (G.withScaledScenario sc s),
      sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) =
        aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ ν := fun s ↦ by
    obtain ⟨y₀, hy₀, hy₀w⟩ := hP s
    have hFeasIff := isContinuousDispatchFeasible_withScaledScenario_iff G sc s pl x
    have hyScaled : IsContinuousDispatchFeasible
        ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)) x y₀ :=
      (hFeasIff y₀).mpr hy₀
    obtain ⟨ν, hνExt, hνEq⟩ := lpRecourse_attained_by_aroDualExtremePoints
      (G.withScaledScenario sc s) x (w s) ⟨pl, sc.pvAvail s⟩ ⟨y₀, hyScaled, hy₀w⟩
    have hDualObjEq : aroDualObj (G.withScaledScenario sc s) x (w s) ⟨pl, sc.pvAvail s⟩ ν =
        aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ ν := rfl
    have hCostScale : ∀ y : DispatchSchedule B L T,
        totalOpCost ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)) y =
          sc.prob s * totalOpCost (G.withLoadAndScenarioPv pl sc s) y := fun y ↦ by
      simp only [totalOpCost_eq, slotOpCost_apply, DistributionGrid.withLoadsAndPv_gridPrice,
        DistributionGrid.withLoadsAndPv_pvOpCost, DistributionGrid.withLoadsAndPv_batOpCost,
        DistributionGrid.withScaledScenario_gridPrice,
        DistributionGrid.withScaledScenario_pvOpCost,
        DistributionGrid.withScaledScenario_batOpCost,
        DistributionGrid.withLoadAndScenarioPv_gridPrice,
        DistributionGrid.withLoadAndScenarioPv_pvOpCost,
        DistributionGrid.withLoadAndScenarioPv_batOpCost, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have hScaleLp :
        sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) =
          lpRecourse ((G.withScaledScenario sc s).withLoadsAndPv pl (sc.pvAvail s)) x (w s) := by
      refine le_antisymm ?_ ?_
      · refine le_lpRecourse ⟨y₀, hyScaled, hy₀w⟩ fun y hy hyw ↦ ?_
        rw [hCostScale y]
        exact mul_le_mul_of_nonneg_left
          (lpRecourse_le (bddBelow_lpRecourse_set _ x (w s)) ((hFeasIff y).mp hy) hyw) (hProb s)
      · rcases (hProb s).eq_or_lt with hp0 | hpPos
        · rw [← hp0, zero_mul]
          refine (lpRecourse_le (bddBelow_lpRecourse_set _ x (w s)) hyScaled hy₀w).trans ?_
          rw [hCostScale y₀, ← hp0, zero_mul]
        · rw [← div_le_iff₀' hpPos]
          refine le_lpRecourse ⟨y₀, hy₀, hy₀w⟩ fun y hy hyw ↦ ?_
          rw [div_le_iff₀' hpPos, ← hCostScale y]
          exact lpRecourse_le (bddBelow_lpRecourse_set _ x (w s)) ((hFeasIff y).mpr hy) hyw
    exact ⟨ν, hνExt, hScaleLp.trans (hνEq.trans hDualObjEq)⟩
  choose μ hμExt hμEq using hScen
  refine ⟨μ, hμExt, ?_⟩
  rw [arsoDualObj_apply]
  exact Finset.sum_congr rfl fun s _ ↦ hμEq s

/-- Joint extreme-point attainment of `arsoLpRecourse` under integer load budget `kpl`, producing
an extreme binary load indicator choice `c` with `IsBudgetedBinaryChoice (kpl : ℝ) 0 c` and a
scenario-indexed dual extreme-point family `μ ∈ arsoDualExtremePoints G sc`. -/
theorem arsoLpRecourse_attained_by_extreme_cut [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (kpl : ℕ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (hP : ∀ pl ∈ decomposedLoadSet U (kpl : ℝ), ∀ s : S,
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s) :
    ∃ (c : BinaryUncChoice B T) (μ : S → AroDualVars B L T R),
      IsBudgetedBinaryChoice (kpl : ℝ) 0 c ∧
      μ ∈ arsoDualExtremePoints G sc ∧
      arsoLpRecourse G sc U (kpl : ℝ) x w =
        arsoDualObj G sc x w (realizeBinaryUnc U c).pl μ := by
  classical
  let U' : ForecastDeviation B T := { U with nomPV := fun _ ↦ 1, devPV := fun _ ↦ 1 }
  have hPV' : ∀ t, 0 < U'.devPV t ∧ U'.devPV t ≤ U'.nomPV t := fun _ ↦ by norm_num
  have hPL' : ∀ i t, 0 < U'.devPL i t ∧ U'.devPL i t ≤ U'.nomPL i t := hPL
  let C : Set (BinaryUncChoice B T) :=
    {c | IsBudgetedBinaryChoice (kpl : ℝ) ((0 : ℕ) : ℝ) c}
  have hCne : C.Nonempty := ⟨⟨0, 0, 0, 0⟩, by
    rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff]
    exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, by simp, fun _ ↦ by simp⟩⟩
  have hCfin : C.Finite := finite_isBudgetedBinaryChoice B T (kpl : ℝ) ((0 : ℕ) : ℝ)
  have hPoolFin : (C ×ˢ arsoDualExtremePoints G sc).Finite :=
    hCfin.prod (finite_arsoDualExtremePoints G sc)
  have hPoolNe : hPoolFin.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty hPoolFin).mpr (hCne.prod (nonempty_arsoDualExtremePoints G sc))
  obtain ⟨⟨cStar, μStar⟩, hMemStar, hMaxStar⟩ := hPoolFin.toFinset.exists_max_image
    (fun p : BinaryUncChoice B T × (S → AroDualVars B L T R) ↦
      arsoDualObj G sc x w (realizeBinaryUnc U' p.1).pl p.2) hPoolNe
  rw [Set.Finite.mem_toFinset] at hMemStar
  rcases hMemStar with ⟨hcStar, hμStar⟩
  have hPlMemOfChoice : ∀ c ∈ C, (realizeBinaryUnc U' c).pl ∈ decomposedLoadSet U (kpl : ℝ) :=
    fun c hc ↦ by
      have h := (mem_decomposedBudgetedSet_iff.mp
        (realizeBinaryUnc_mem_decomposedBudgetedSet hPL' hPV' hc)).1
      rw [mem_decomposedLoadSet_iff] at h ⊢
      simpa only [U'] using h
  refine ⟨cStar, μStar,
    (Nat.cast_zero (R := ℝ) ▸ hcStar : IsBudgetedBinaryChoice (kpl : ℝ) 0 cStar),
    hμStar, le_antisymm ?_ ?_⟩
  · rw [arsoLpRecourse_apply]
    obtain ⟨c₀, hc₀⟩ := hCne
    refine csSup_le ⟨_, (realizeBinaryUnc U' c₀).pl, hPlMemOfChoice c₀ hc₀, rfl⟩ ?_
    rintro _ ⟨pl, hpl, rfl⟩
    dsimp only
    obtain ⟨μ, hμExt, hExpEq⟩ :=
      expectedLpRecourse_attained_by_arsoDualExtremePoints G sc x w pl hProb (hP pl hpl)
    rw [hExpEq]
    let fLoad (u' : UncertaintyPoint B T) : ℝ :=
      ∑ i : B, ∑ t : Fin T, ((-(∑ s : S, (μ s).a i t)) * u'.pl i t + 0 * u'.pv t)
    have hSupBin := sSup_decomposedBudgetedSet_bilinear_eq_max_binary hPL' hPV' kpl 0
      (fun i t ↦ -(∑ s : S, (μ s).a i t)) (fun _ _ ↦ 0)
    have hImgFin : ((fun c ↦ fLoad (realizeBinaryUnc U' c)) '' C).Finite := hCfin.image _
    obtain ⟨mVal, hmMem, hmMax⟩ := hImgFin.toFinset.exists_max_image id
      ((Set.Finite.toFinset_nonempty hImgFin).mpr ⟨fLoad (realizeBinaryUnc U' c₀), c₀, hc₀, rfl⟩)
    rw [Set.Finite.mem_toFinset] at hmMem
    have hmGreatest : IsGreatest ((fun c ↦ fLoad (realizeBinaryUnc U' c)) '' C) mVal :=
      ⟨hmMem, fun y hy ↦ hmMax y ((Set.Finite.mem_toFinset hImgFin).mpr hy)⟩
    obtain ⟨cOpt, hcOpt, rfl⟩ := hmMem
    have hu'Mem : (⟨pl, U'.nomPV⟩ : UncertaintyPoint B T) ∈
        decomposedBudgetedSet U' (kpl : ℝ) ((0 : ℕ) : ℝ) := by
      rw [mem_decomposedBudgetedSet_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_decomposedLoadSet_iff] at hpl ⊢; exact hpl
      · rw [mem_decomposedPvSet_iff]
        exact ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp [U'], by simp [U']⟩
    have hBddU : BddAbove (fLoad '' decomposedBudgetedSet U' (kpl : ℝ) ((0 : ℕ) : ℝ)) := by
      refine ⟨∑ i : B, ∑ t : Fin T, |-(∑ s : S, (μ s).a i t)| * (U'.nomPL i t + U'.devPL i t), ?_⟩
      rintro _ ⟨u', hu', rfl⟩
      dsimp only [fLoad]
      rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff] at hu'
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
      rw [zero_mul, add_zero]
      have hplLe : u'.pl i t ≤ U'.nomPL i t + U'.devPL i t := by
        linarith [(abs_le.mp (hu'.1.2.1 i t)).2]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hu'.1.1 i t)).trans
        (mul_le_mul_of_nonneg_left hplLe (abs_nonneg _))
    have hfLe : fLoad ⟨pl, U'.nomPV⟩ ≤ fLoad (realizeBinaryUnc U' cOpt) := by
      have h1 := le_csSup hBddU ⟨⟨pl, U'.nomPV⟩, hu'Mem, rfl⟩
      have hSupBin' :
          sSup (fLoad '' decomposedBudgetedSet U' (kpl : ℝ) ((0 : ℕ) : ℝ)) =
            sSup ((fun c ↦ fLoad (realizeBinaryUnc U' c)) '' C) := hSupBin
      rwa [hSupBin', hmGreatest.csSup_eq] at h1
    have hSplit : ∀ pl' : B → Fin T → ℝ,
        arsoDualObj G sc x w pl' μ =
          (∑ i : B, ∑ t : Fin T, (-(∑ s : S, (μ s).a i t)) * pl' i t) +
            arsoDualObj G sc x w 0 μ := fun pl' ↦ by
      rw [arsoDualObj_apply, arsoDualObj_apply]
      have hS : ∀ s : S,
          aroDualObj (G.withLoadAndScenarioPv pl' sc s) x (w s) ⟨pl', sc.pvAvail s⟩ (μ s) =
          (∑ i : B, ∑ t : Fin T, (-(μ s).a i t) * pl' i t) +
            aroDualObj (G.withLoadAndScenarioPv 0 sc s) x (w s) ⟨0, sc.pvAvail s⟩ (μ s) :=
        fun s ↦ by
        rw [aroDualObj_apply, aroDualObj_apply]
        dsimp only
        have hSum : ∀ i : B,
            (∑ t : Fin T, (-pl' i t * (μ s).a i t - sc.loadQ s i t * (μ s).b i t +
                G.genPmax i * (μ s).f i t + G.genQmin i * (μ s).gMin i t +
                G.genQmax i * (μ s).gMax i t + G.voltMin i * (μ s).hMin i t +
                G.voltMax i * (μ s).hMax i t + sc.pvAvail s t * x.gammaPv i * (μ s).iDual i t +
                G.socMin * x.gammaBat i * (μ s).kMin i t +
                G.socMax * x.gammaBat i * (μ s).kMax i t +
                G.maxBatPower * w s i t * (μ s).lDual i t +
                (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
                  (μ s).mDual i t +
                G.angleMin i * (μ s).nMin i t + G.angleMax i * (μ s).nMax i t)) =
            (∑ t : Fin T, (-(μ s).a i t) * pl' i t) +
            (∑ t : Fin T, (-(0 : B → Fin T → ℝ) i t * (μ s).a i t -
                sc.loadQ s i t * (μ s).b i t + G.genPmax i * (μ s).f i t +
                G.genQmin i * (μ s).gMin i t + G.genQmax i * (μ s).gMax i t +
                G.voltMin i * (μ s).hMin i t + G.voltMax i * (μ s).hMax i t +
                sc.pvAvail s t * x.gammaPv i * (μ s).iDual i t +
                G.socMin * x.gammaBat i * (μ s).kMin i t +
                G.socMax * x.gammaBat i * (μ s).kMax i t +
                G.maxBatPower * w s i t * (μ s).lDual i t +
                (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
                  (μ s).mDual i t +
                G.angleMin i * (μ s).nMin i t + G.angleMax i * (μ s).nMax i t)) := fun i ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by simp only [Pi.zero_apply]; ring
        simp only [DistributionGrid.withLoadAndScenarioPv_loadQ,
          DistributionGrid.withLoadAndScenarioPv_genPmax,
          DistributionGrid.withLoadAndScenarioPv_genQmin,
          DistributionGrid.withLoadAndScenarioPv_genQmax,
          DistributionGrid.withLoadAndScenarioPv_voltMin,
          DistributionGrid.withLoadAndScenarioPv_voltMax,
          DistributionGrid.withLoadAndScenarioPv_angleMin,
          DistributionGrid.withLoadAndScenarioPv_angleMax,
          DistributionGrid.withLoadAndScenarioPv_socMin,
          DistributionGrid.withLoadAndScenarioPv_socMax,
          DistributionGrid.withLoadAndScenarioPv_maxBatPower,
          DistributionGrid.withLoadAndScenarioPv_lineSmax,
          DistributionGrid.withLoadAndScenarioPv_thermC,
          DistributionGrid.withLoadAndScenarioPv_socInit]
        simp_rw [hSum, Finset.sum_add_distrib]
        ring
      simp_rw [hS, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    have hLeCOpt : arsoDualObj G sc x w pl μ ≤
        arsoDualObj G sc x w (realizeBinaryUnc U' cOpt).pl μ := by
      rw [hSplit pl, hSplit (realizeBinaryUnc U' cOpt).pl]
      refine add_le_add_left ?_ _
      simpa only [fLoad, zero_mul, add_zero] using hfLe
    exact hLeCOpt.trans
      (hMaxStar (cOpt, μ) ((Set.Finite.mem_toFinset hPoolFin).mpr ⟨hcOpt, hμExt⟩))
  · have hplStar := hPlMemOfChoice cStar hcStar
    have hWeak : arsoDualObj G sc x w (realizeBinaryUnc U cStar).pl μStar ≤
        ∑ s : S, sc.prob s * lpRecourse
          (G.withLoadAndScenarioPv (realizeBinaryUnc U cStar).pl sc s) x (w s) := by
      rw [arsoDualObj_apply]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rcases (hProb s).eq_or_lt with hp0 | hpPos
      · obtain ⟨y, hy, hyw⟩ := hP _ hplStar s
        have hw := arso_scenario_weak_duality G sc s x (w s) _ y (μStar s) hy hyw
          ((arsoDualFeasible_of_mem_arsoDualExtremePoints hμStar) s)
        rw [← hp0, zero_mul] at hw ⊢; exact hw
      · rw [← div_le_iff₀' hpPos]
        refine le_lpRecourse (hP _ hplStar s) fun y hy hyw ↦ ?_
        rw [div_le_iff₀' hpPos]
        exact arso_scenario_weak_duality G sc s x (w s) _ y (μStar s) hy hyw
          ((arsoDualFeasible_of_mem_arsoDualExtremePoints hμStar) s)
    rw [arsoLpRecourse_apply]
    exact hWeak.trans (le_csSup (bddAbove_arsoLpRecourse_image G sc U (kpl : ℝ) hProb x w)
      ⟨(realizeBinaryUnc U cStar).pl, hplStar, rfl⟩)

/-- Existence of a finite uniform Big-$M$ constant `0 ≤ M` depending only on `(G, sc)` such that
the Big-$M$ linearized ARSO dual subproblem (Eq. (18) / Appendix C) is exact for every feasible
`(x, w)`. -/
theorem exists_bigM_sufficient_arso [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (hProb : ∀ s : S, 0 ≤ sc.prob s) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ μ ∈ arsoDualExtremePoints G sc, IsArsoDualBoundedByM M μ) ∧
      ∀ (U : ForecastDeviation B T),
        (∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) →
        ∀ (kpl : ℕ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ),
          (∀ pl ∈ decomposedLoadSet U (kpl : ℝ), ∀ s : S,
            ∃ y : DispatchSchedule B L T,
              IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s) →
          arsoLpRecourse G sc U (kpl : ℝ) x w =
            sSup ((arsoBigMDspObj G sc U x w ·) ''
              {sol | IsArsoBigMDspFeasible G sc kpl M sol}) := by
  classical
  have hFin := finite_arsoDualExtremePoints G sc
  let dualBound (μ : S → AroDualVars B L T R) : ℝ :=
    ∑ s : S, ∑ i : B, ∑ t : Fin T, |(μ s).a i t|
  let M : ℝ := hFin.toFinset.sup'
    ((Set.Finite.toFinset_nonempty hFin).mpr (nonempty_arsoDualExtremePoints G sc)) dualBound
  obtain ⟨μ₀, hμ₀⟩ := nonempty_arsoDualExtremePoints G sc
  have hM0 : 0 ≤ M := by
    have h0 : 0 ≤ dualBound μ₀ :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦
        abs_nonneg _
    exact h0.trans (Finset.le_sup' dualBound ((Set.Finite.mem_toFinset hFin).mpr hμ₀))
  have hMBdd : ∀ μ ∈ arsoDualExtremePoints G sc, IsArsoDualBoundedByM M μ := fun μ hμ ↦ by
    have hleM : dualBound μ ≤ M :=
      Finset.le_sup' dualBound ((Set.Finite.mem_toFinset hFin).mpr hμ)
    rw [isArsoDualBoundedByM_iff]
    intro s i t
    have h1 : |(μ s).a i t| ≤ ∑ t' : Fin T, |(μ s).a i t'| :=
      Finset.single_le_sum (f := fun t' ↦ |(μ s).a i t'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ t)
    have h2 : (∑ t' : Fin T, |(μ s).a i t'|) ≤ ∑ i' : B, ∑ t' : Fin T, |(μ s).a i' t'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ t' : Fin T, |(μ s).a i' t'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h3 : (∑ i' : B, ∑ t' : Fin T, |(μ s).a i' t'|) ≤ dualBound μ :=
      Finset.single_le_sum (f := fun s' ↦ ∑ i' : B, ∑ t' : Fin T, |(μ s').a i' t'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ s)
    exact (h1.trans h2).trans (h3.trans hleM)
  refine ⟨M, hM0, hMBdd, fun U hPL kpl x w hP ↦ ?_⟩
  refine arsoLpRecourse_eq_sSup_bigMDsp G sc U hPL kpl M x w hProb hP fun pl hpl ↦ ?_
  obtain ⟨μ, hμExt, hEq⟩ :=
    expectedLpRecourse_attained_by_arsoDualExtremePoints G sc x w pl hProb (hP pl hpl)
  exact ⟨μ, arsoDualFeasible_of_mem_arsoDualExtremePoints hμExt, hMBdd μ hμExt, hEq.le⟩

end ArsoDualExtremeAndBigM

end Papers.arxiv_2503_17839
