module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Linear Bilevel Optimization Problems, Bit-Encoding Size, and Standing Assumptions

This module defines the four canonical linear bilevel optimization formulations studied in
*On Coupling Constraints in Pessimistic Linear Bilevel Optimization* (`arXiv:2503.01563v3`):
`UncoupledOptimisticBilevel`, `CoupledOptimisticBilevel`, `UncoupledPessimisticBilevel`, and
`CoupledPessimisticBilevel`, together with the parametric lower-level linear program, compactness
and attainment lemmas, rational bit-encoding size and denominator-clearing bounds, and standing
assumptions (i)–(iii).

## Main declarations

- `Papers.arxiv_2503_01563.lowerFeasibleSet`, `Papers.arxiv_2503_01563.lowerArgmin`,
  `Papers.arxiv_2503_01563.lowerOptVal`, `Papers.arxiv_2503_01563.effectiveUpperSet`,
  `Papers.arxiv_2503_01563.lowerArgmin_nonempty_and_isCompact`,
  `Papers.arxiv_2503_01563.effectiveUpperSet_eq_self`,
  `Papers.arxiv_2503_01563.exists_mem_isMin_dotProduct_of_isCompact`,
  `Papers.arxiv_2503_01563.exists_mem_isMax_dotProduct_of_isCompact`.
- `Papers.arxiv_2503_01563.UncoupledOptimisticBilevel`,
  `Papers.arxiv_2503_01563.CoupledOptimisticBilevel`,
  `Papers.arxiv_2503_01563.UncoupledPessimisticBilevel`,
  `Papers.arxiv_2503_01563.CoupledPessimisticBilevel`.
- `Papers.arxiv_2503_01563.ratEntryBitSize`, `Papers.arxiv_2503_01563.ratVecBitSize`,
  `Papers.arxiv_2503_01563.ratMatBitSize`, `Papers.arxiv_2503_01563.ratVecDenomProd`,
  `Papers.arxiv_2503_01563.ratMatDenomProd`, `Papers.arxiv_2503_01563.scaleRatToInt`.

## Source correspondence

Anchored to `problem-statement.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- Eq. (2) (`problem-statement.tex:16-21`): `lowerFeasibleSet`, `lowerArgmin`, `lowerOptVal`,
  `lowerArgmin_nonempty_and_isCompact`.
- Eq. (1) (`problem-statement.tex:8-13`): `UncoupledOptimisticBilevel` and its API.
- Eq. (3) (`problem-statement.tex:32-37`): `CoupledOptimisticBilevel` and its API
  (`coupledLowerArgmin`).
- Eqs. (4)–(5) (`problem-statement.tex:45-54`): `effectiveUpperSet`, `UncoupledPessimisticBilevel`
  and its API.
- Eqs. (6a)–(6b) (`problem-statement.tex:63-73`): `CoupledPessimisticBilevel` and its API
  (`SatisfiesCouplingAt`, `SatisfiesAllCoupling`).
- Standing Assumption (i)–(iii) (`problem-statement.tex:115-124`): `SatisfiesStandingAssumptions`
  on all four structures.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

/-! ### Continuous linear functionals and `sInf`/`sSup` attainment -/

section LinearExtrema
variable {ι : Type*} [Fintype ι]
private lemma continuous_dotProduct_left (v : ι → ℝ) : Continuous (fun y : ι → ℝ ↦ v ⬝ᵥ y) := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ j : ι, v j • ContinuousLinearMap.proj j
  have hℓ : (fun y : ι → ℝ ↦ v ⬝ᵥ y) = ℓ := by ext y; simp [ℓ, dotProduct]
  exact hℓ ▸ ℓ.continuous
/-- A real linear functional `v ⬝ᵥ ·` attains its minimum on any nonempty compact set. -/
theorem exists_mem_isMin_dotProduct_of_isCompact (v : ι → ℝ) {K : Set (ι → ℝ)}
    (hne : K.Nonempty) (hK : IsCompact K) : ∃ y ∈ K, ∀ y' ∈ K, v ⬝ᵥ y ≤ v ⬝ᵥ y' := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne (continuous_dotProduct_left v).continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmin hy'⟩
/-- A real linear functional `v ⬝ᵥ ·` attains its maximum on any nonempty compact set. -/
theorem exists_mem_isMax_dotProduct_of_isCompact (v : ι → ℝ) {K : Set (ι → ℝ)}
    (hne : K.Nonempty) (hK : IsCompact K) : ∃ y ∈ K, ∀ y' ∈ K, v ⬝ᵥ y' ≤ v ⬝ᵥ y := by
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne (continuous_dotProduct_left v).continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmax hy'⟩
/-- If `y ∈ K` minimizes `v ⬝ᵥ ·` over `K`, then `sInf ((v ⬝ᵥ ·) '' K) = v ⬝ᵥ y`. -/
theorem sInf_image_dotProduct_eq_of_isMin {v : ι → ℝ} {K : Set (ι → ℝ)} {y : ι → ℝ}
    (hy : y ∈ K) (hmin : ∀ y' ∈ K, v ⬝ᵥ y ≤ v ⬝ᵥ y') : sInf ((v ⬝ᵥ ·) '' K) = v ⬝ᵥ y :=
  le_antisymm (csInf_le ⟨v ⬝ᵥ y, Set.forall_mem_image.mpr hmin⟩ ⟨y, hy, rfl⟩)
    (le_csInf ⟨v ⬝ᵥ y, y, hy, rfl⟩ (Set.forall_mem_image.mpr hmin))
/-- If `y ∈ K` maximizes `v ⬝ᵥ ·` over `K`, then `sSup ((v ⬝ᵥ ·) '' K) = v ⬝ᵥ y`. -/
theorem sSup_image_dotProduct_eq_of_isMax {v : ι → ℝ} {K : Set (ι → ℝ)} {y : ι → ℝ}
    (hy : y ∈ K) (hmax : ∀ y' ∈ K, v ⬝ᵥ y' ≤ v ⬝ᵥ y) : sSup ((v ⬝ᵥ ·) '' K) = v ⬝ᵥ y :=
  le_antisymm (csSup_le ⟨v ⬝ᵥ y, y, hy, rfl⟩ (Set.forall_mem_image.mpr hmax))
    (le_csSup ⟨v ⬝ᵥ y, Set.forall_mem_image.mpr hmax⟩ ⟨y, hy, rfl⟩)
/-- On a nonempty compact set `K`, `sInf ((v ⬝ᵥ ·) '' K)` is attained by some `y ∈ K`. -/
theorem exists_mem_dotProduct_eq_sInf_of_isCompact (v : ι → ℝ) {K : Set (ι → ℝ)}
    (hne : K.Nonempty) (hK : IsCompact K) :
    ∃ y ∈ K, v ⬝ᵥ y = sInf ((v ⬝ᵥ ·) '' K) ∧ ∀ y' ∈ K, v ⬝ᵥ y ≤ v ⬝ᵥ y' := by
  obtain ⟨y, hy, hmin⟩ := exists_mem_isMin_dotProduct_of_isCompact v hne hK
  exact ⟨y, hy, (sInf_image_dotProduct_eq_of_isMin hy hmin).symm, hmin⟩
/-- On a nonempty compact set `K`, `sSup ((v ⬝ᵥ ·) '' K)` is attained by some `y ∈ K`. -/
theorem exists_mem_dotProduct_eq_sSup_of_isCompact (v : ι → ℝ) {K : Set (ι → ℝ)}
    (hne : K.Nonempty) (hK : IsCompact K) :
    ∃ y ∈ K, v ⬝ᵥ y = sSup ((v ⬝ᵥ ·) '' K) ∧ ∀ y' ∈ K, v ⬝ᵥ y' ≤ v ⬝ᵥ y := by
  obtain ⟨y, hy, hmax⟩ := exists_mem_isMax_dotProduct_of_isCompact v hne hK
  exact ⟨y, hy, (sSup_image_dotProduct_eq_of_isMax hy hmax).symm, hmax⟩
end LinearExtrema

private lemma sInf_image_eq_of_isMin {α : Type*} {s : Set α} {φ : α → ℝ} {x : α}
    (hx : x ∈ s) (hmin : ∀ x' ∈ s, φ x ≤ φ x') : φ x = sInf (φ '' s) :=
  le_antisymm (le_csInf ⟨φ x, x, hx, rfl⟩ (Set.forall_mem_image.mpr hmin))
    (csInf_le ⟨φ x, Set.forall_mem_image.mpr hmin⟩ ⟨x, hx, rfl⟩)
private lemma sInf_image_ereal_eq_of_isMin {α : Type*} {s : Set α} {φ : α → ℝ} {x : α}
    (hx : x ∈ s) (hmin : ∀ x' ∈ s, φ x ≤ φ x') :
    (φ x : EReal) = sInf ((fun a ↦ (φ a : EReal)) '' s) :=
  le_antisymm
    (le_sInf <| Set.forall_mem_image.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hmin x' hx'))
    (sInf_le ⟨x, hx, rfl⟩)
private lemma isRationalPolyhedron_ge_system {μ ι : Type*} [Finite μ] [Fintype ι]
    (G : Matrix μ ι ℚ) (g : μ → ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt ι)
      {x : ι → ℝ | (fun i ↦ (g i : ℝ)) ≤ G.map (Rat.cast : ℚ → ℝ) *ᵥ x} := by
  have heq : {x : ι → ℝ | (fun i ↦ (g i : ℝ)) ≤ G.map (Rat.cast : ℚ → ℝ) *ᵥ x} =
      ((-G).map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ ((-g) i : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.neg_apply,
      Rat.cast_neg, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, neg_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff]
  rw [heq]; exact isRationalPolyhedron_rat_halfspacePolyhedron (-G) (-g)

/-! ### Parametric lower-level linear program -/

section LowerLevel
variable {ι_x ι_y μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- The $x$-parameterized lower-level feasible set $\{y \mid C x + D y \ge b\}$. -/
@[expose] def lowerFeasibleSet (C : Matrix μ_l ι_x ℝ) (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ)
    (x : ι_x → ℝ) : Set (ι_y → ℝ) := {y | b ≤ C *ᵥ x + D *ᵥ y}
lemma lowerFeasibleSet_def (C : Matrix μ_l ι_x ℝ) (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ)
    (x : ι_x → ℝ) : lowerFeasibleSet C D b x = {y | b ≤ C *ᵥ x + D *ᵥ y} := rfl
@[simp, grind =] lemma mem_lowerFeasibleSet_iff {C : Matrix μ_l ι_x ℝ} {D : Matrix μ_l ι_y ℝ}
    {b : μ_l → ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ} :
    y ∈ lowerFeasibleSet C D b x ↔ b ≤ C *ᵥ x + D *ᵥ y := Iff.rfl
/-- Membership in `lowerFeasibleSet C D b x` rewritten as `b - C *ᵥ x ≤ D *ᵥ y`. -/
lemma mem_lowerFeasibleSet_iff_sub_le {C : Matrix μ_l ι_x ℝ} {D : Matrix μ_l ι_y ℝ}
    {b : μ_l → ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ} :
    y ∈ lowerFeasibleSet C D b x ↔ b - C *ᵥ x ≤ D *ᵥ y := by
  simp only [mem_lowerFeasibleSet_iff, Pi.le_def, Pi.sub_apply, Pi.add_apply]
  exact forall_congr' fun _ ↦ sub_le_iff_le_add'.symm
/-- Optimal solution set $S(x) = \arg\min_y \{ f^\top y \mid C x + D y \ge b \}$. -/
@[expose] def lowerArgmin (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ) (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ)
    (x : ι_x → ℝ) : Set (ι_y → ℝ) :=
  {y ∈ lowerFeasibleSet C D b x | ∀ y' ∈ lowerFeasibleSet C D b x, f ⬝ᵥ y ≤ f ⬝ᵥ y'}
lemma lowerArgmin_def (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ) (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ)
    (x : ι_x → ℝ) : lowerArgmin f C D b x =
      {y ∈ lowerFeasibleSet C D b x | ∀ y' ∈ lowerFeasibleSet C D b x, f ⬝ᵥ y ≤ f ⬝ᵥ y'} := rfl
@[simp, grind =] lemma mem_lowerArgmin_iff {f : ι_y → ℝ} {C : Matrix μ_l ι_x ℝ}
    {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ} :
    y ∈ lowerArgmin f C D b x ↔
      y ∈ lowerFeasibleSet C D b x ∧ ∀ y' ∈ lowerFeasibleSet C D b x, f ⬝ᵥ y ≤ f ⬝ᵥ y' := Iff.rfl
lemma lowerArgmin_subset_lowerFeasibleSet (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ)
    (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ) (x : ι_x → ℝ) :
    lowerArgmin f C D b x ⊆ lowerFeasibleSet C D b x := fun _ hy ↦ hy.1
/-- Optimal value $\varphi(x) = \inf \{ f^\top y \mid C x + D y \ge b \}$ of the lower-level LP.
Meaningful whenever `lowerArgmin f C D b x` is nonempty. -/
@[expose] noncomputable def lowerOptVal (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ) (D : Matrix μ_l ι_y ℝ)
    (b : μ_l → ℝ) (x : ι_x → ℝ) : ℝ := sInf ((f ⬝ᵥ ·) '' lowerFeasibleSet C D b x)
lemma lowerOptVal_def (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ) (D : Matrix μ_l ι_y ℝ)
    (b : μ_l → ℝ) (x : ι_x → ℝ) :
    lowerOptVal f C D b x = sInf ((f ⬝ᵥ ·) '' lowerFeasibleSet C D b x) := rfl
/-- Any optimal follower reaction `y ∈ lowerArgmin f C D b x` achieves `lowerOptVal f C D b x`. -/
theorem dotProduct_eq_lowerOptVal_of_mem_lowerArgmin {f : ι_y → ℝ} {C : Matrix μ_l ι_x ℝ}
    {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hy : y ∈ lowerArgmin f C D b x) : f ⬝ᵥ y = lowerOptVal f C D b x :=
  (sInf_image_dotProduct_eq_of_isMin hy.1 hy.2).symm
/-- When `lowerArgmin f C D b x` is nonempty, `lowerOptVal f C D b x ≤ f ⬝ᵥ y` for all
lower-level feasible `y`. -/
theorem lowerOptVal_le_dotProduct_of_mem {f : ι_y → ℝ} {C : Matrix μ_l ι_x ℝ}
    {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hane : (lowerArgmin f C D b x).Nonempty) (hy : y ∈ lowerFeasibleSet C D b x) :
    lowerOptVal f C D b x ≤ f ⬝ᵥ y := by
  obtain ⟨y₀, hy₀⟩ := hane
  rw [← dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hy₀]; exact hy₀.2 y hy
/-- Value-function characterization of `lowerArgmin` when `lowerArgmin f C D b x` is nonempty. -/
theorem mem_lowerArgmin_iff_le_lowerOptVal {f : ι_y → ℝ} {C : Matrix μ_l ι_x ℝ}
    {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hane : (lowerArgmin f C D b x).Nonempty) :
    y ∈ lowerArgmin f C D b x ↔
      y ∈ lowerFeasibleSet C D b x ∧ f ⬝ᵥ y ≤ lowerOptVal f C D b x :=
  ⟨fun hy ↦ ⟨hy.1, (dotProduct_eq_lowerOptVal_of_mem_lowerArgmin hy).le⟩,
   fun ⟨hy, hle⟩ ↦ ⟨hy, fun _ hy' ↦ hle.trans (lowerOptVal_le_dotProduct_of_mem hane hy')⟩⟩
/-- Effective upper-level feasible set $\bar{X} = X \cap \{x \mid S(x) \ne \emptyset\}$. -/
@[expose] def effectiveUpperSet (X : Set (ι_x → ℝ)) (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ)
    (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ) : Set (ι_x → ℝ) :=
  X ∩ {x | (lowerArgmin f C D b x).Nonempty}
lemma effectiveUpperSet_def (X : Set (ι_x → ℝ)) (f : ι_y → ℝ) (C : Matrix μ_l ι_x ℝ)
    (D : Matrix μ_l ι_y ℝ) (b : μ_l → ℝ) :
    effectiveUpperSet X f C D b = X ∩ {x | (lowerArgmin f C D b x).Nonempty} := rfl
@[simp, grind =] lemma mem_effectiveUpperSet_iff {X : Set (ι_x → ℝ)} {f : ι_y → ℝ}
    {C : Matrix μ_l ι_x ℝ} {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ} {x : ι_x → ℝ} :
    x ∈ effectiveUpperSet X f C D b ↔ x ∈ X ∧ (lowerArgmin f C D b x).Nonempty := Iff.rfl
/-- If `lowerFeasibleSet C D b x` is nonempty and compact, then `lowerArgmin f C D b x` is
nonempty and compact. -/
theorem lowerArgmin_nonempty_and_isCompact {f : ι_y → ℝ} {C : Matrix μ_l ι_x ℝ}
    {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ} {x : ι_x → ℝ}
    (hne : (lowerFeasibleSet C D b x).Nonempty) (hK : IsCompact (lowerFeasibleSet C D b x)) :
    (lowerArgmin f C D b x).Nonempty ∧ IsCompact (lowerArgmin f C D b x) := by
  obtain ⟨y₀, hy₀, hmin⟩ := exists_mem_isMin_dotProduct_of_isCompact f hne hK
  have hane : (lowerArgmin f C D b x).Nonempty := ⟨y₀, hy₀, hmin⟩
  have heq : lowerArgmin f C D b x =
      lowerFeasibleSet C D b x ∩ {y | f ⬝ᵥ y ≤ lowerOptVal f C D b x} := by
    ext y; exact mem_lowerArgmin_iff_le_lowerOptVal hane
  exact ⟨hane, heq ▸ hK.inter_right (isClosed_le (continuous_dotProduct_left f) continuous_const)⟩
/-- Under nonempty compact lower-level feasible sets on `X`, `effectiveUpperSet X f C D b = X`. -/
theorem effectiveUpperSet_eq_self {X : Set (ι_x → ℝ)} {f : ι_y → ℝ} {C : Matrix μ_l ι_x ℝ}
    {D : Matrix μ_l ι_y ℝ} {b : μ_l → ℝ}
    (h : ∀ x ∈ X, (lowerFeasibleSet C D b x).Nonempty ∧ IsCompact (lowerFeasibleSet C D b x)) :
    effectiveUpperSet X f C D b = X := by
  ext x; simp only [mem_effectiveUpperSet_iff, and_iff_left_iff_imp]
  exact fun hx ↦ (lowerArgmin_nonempty_and_isCompact (h x hx).1 (h x hx).2).1
end LowerLevel

/-! ### Bit-encoding length and denominator clearing for rational data -/

section BitSize
/-- Bit-encoding length of a rational number `q`: `Nat.log2 |q.num| + Nat.log2 q.den + 3`. -/
@[expose] def ratEntryBitSize (q : ℚ) : ℕ := Nat.log2 q.num.natAbs + Nat.log2 q.den + 3
lemma ratEntryBitSize_def (q : ℚ) :
    ratEntryBitSize q = Nat.log2 q.num.natAbs + Nat.log2 q.den + 3 := rfl
lemma three_le_ratEntryBitSize (q : ℚ) : 3 ≤ ratEntryBitSize q := Nat.le_add_left 3 _
/-- The numerator magnitude `|q.num|` is strictly bounded by `2 ^ ratEntryBitSize q`. -/
theorem natAbs_num_lt_two_pow_ratEntryBitSize (q : ℚ) : q.num.natAbs < 2 ^ ratEntryBitSize q := by
  rw [ratEntryBitSize_def]
  have h1 : q.num.natAbs < 2 ^ (Nat.log2 q.num.natAbs + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two q.num.natAbs
  exact h1.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
/-- The denominator `q.den` is strictly bounded by `2 ^ ratEntryBitSize q`. -/
theorem den_lt_two_pow_ratEntryBitSize (q : ℚ) : q.den < 2 ^ ratEntryBitSize q := by
  rw [ratEntryBitSize_def]
  have h1 : q.den < 2 ^ (Nat.log2 q.den + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two q.den
  exact h1.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
/-- Exact bit-encoding size of an integer power of two `(2 ^ k : ℚ)`. -/
theorem ratEntryBitSize_two_pow (k : ℕ) : ratEntryBitSize ((2 ^ k : ℕ) : ℚ) = k + 3 := by
  rw [ratEntryBitSize_def]
  have hnum : (((2 ^ k : ℕ) : ℚ).num).natAbs = 2 ^ k := by rw [Rat.num_natCast, Int.natAbs_natCast]
  rw [hnum, Rat.den_natCast (2 ^ k), Nat.log2_eq_log_two, Nat.log_pow Nat.one_lt_two k]; simp
/-- Bit-encoding length of a rational vector `v : ι → ℚ`. -/
@[expose] def ratVecBitSize {ι : Type*} [Fintype ι] (v : ι → ℚ) : ℕ :=
  ∑ i : ι, ratEntryBitSize (v i)
lemma ratVecBitSize_def {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ratVecBitSize v = ∑ i : ι, ratEntryBitSize (v i) := rfl
lemma ratEntryBitSize_le_ratVecBitSize {ι : Type*} [Fintype ι] (v : ι → ℚ) (i : ι) :
    ratEntryBitSize (v i) ≤ ratVecBitSize v :=
  Finset.single_le_sum (f := fun j ↦ ratEntryBitSize (v j)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
/-- Bit-encoding length of a rational matrix `M : Matrix μ ι ℚ`. -/
@[expose] def ratMatBitSize {μ ι : Type*} [Fintype μ] [Fintype ι] (M : Matrix μ ι ℚ) : ℕ :=
  ∑ i : μ, ∑ j : ι, ratEntryBitSize (M i j)
lemma ratMatBitSize_def {μ ι : Type*} [Fintype μ] [Fintype ι] (M : Matrix μ ι ℚ) :
    ratMatBitSize M = ∑ i : μ, ∑ j : ι, ratEntryBitSize (M i j) := rfl
lemma ratEntryBitSize_le_ratMatBitSize {μ ι : Type*} [Fintype μ] [Fintype ι]
    (M : Matrix μ ι ℚ) (i : μ) (j : ι) : ratEntryBitSize (M i j) ≤ ratMatBitSize M :=
  (Finset.single_le_sum (f := fun j' ↦ ratEntryBitSize (M i j')) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j' : ι, ratEntryBitSize (M i' j'))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
/-- Product of all denominators in a rational vector `v : ι → ℚ`. -/
@[expose] def ratVecDenomProd {ι : Type*} [Fintype ι] (v : ι → ℚ) : ℕ := ∏ i : ι, (v i).den
lemma ratVecDenomProd_def {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ratVecDenomProd v = ∏ i : ι, (v i).den := rfl
lemma ratVecDenomProd_pos {ι : Type*} [Fintype ι] (v : ι → ℚ) : 0 < ratVecDenomProd v :=
  Finset.prod_pos fun i _ ↦ (v i).den_pos
lemma den_dvd_ratVecDenomProd {ι : Type*} [Fintype ι] (v : ι → ℚ) (i : ι) :
    (v i).den ∣ ratVecDenomProd v := Finset.dvd_prod_of_mem (fun j ↦ (v j).den) (Finset.mem_univ i)
/-- `ratVecDenomProd v` is bounded by `2 ^ ratVecBitSize v`. -/
theorem ratVecDenomProd_le_two_pow_ratVecBitSize {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ratVecDenomProd v ≤ 2 ^ ratVecBitSize v := by
  rw [ratVecDenomProd_def, ratVecBitSize_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ ↦ (den_lt_two_pow_ratEntryBitSize (v i)).le
/-- Product of all denominators in a rational matrix `M : Matrix μ ι ℚ`. -/
@[expose] def ratMatDenomProd {μ ι : Type*} [Fintype μ] [Fintype ι] (M : Matrix μ ι ℚ) : ℕ :=
  ∏ i : μ, ∏ j : ι, (M i j).den
lemma ratMatDenomProd_def {μ ι : Type*} [Fintype μ] [Fintype ι] (M : Matrix μ ι ℚ) :
    ratMatDenomProd M = ∏ i : μ, ∏ j : ι, (M i j).den := rfl
lemma ratMatDenomProd_pos {μ ι : Type*} [Fintype μ] [Fintype ι] (M : Matrix μ ι ℚ) :
    0 < ratMatDenomProd M := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (M i j).den_pos
lemma den_dvd_ratMatDenomProd {μ ι : Type*} [Fintype μ] [Fintype ι]
    (M : Matrix μ ι ℚ) (i : μ) (j : ι) : (M i j).den ∣ ratMatDenomProd M :=
  dvd_trans (Finset.dvd_prod_of_mem (fun j' ↦ (M i j').den) (Finset.mem_univ j))
    (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j' : ι, (M i' j').den) (Finset.mem_univ i))
/-- `ratMatDenomProd M` is bounded by `2 ^ ratMatBitSize M`. -/
theorem ratMatDenomProd_le_two_pow_ratMatBitSize {μ ι : Type*} [Fintype μ] [Fintype ι]
    (M : Matrix μ ι ℚ) : ratMatDenomProd M ≤ 2 ^ ratMatBitSize M := by
  rw [ratMatDenomProd_def, ratMatBitSize_def, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ ↦ (den_lt_two_pow_ratEntryBitSize (M i j)).le
/-- Scale a rational number `q` by a common multiple `Q : ℕ` of its denominator. -/
@[expose] def scaleRatToInt (Q : ℕ) (q : ℚ) : ℤ := q.num * ((Q / q.den : ℕ) : ℤ)
lemma scaleRatToInt_def (Q : ℕ) (q : ℚ) :
    scaleRatToInt Q q = q.num * ((Q / q.den : ℕ) : ℤ) := rfl
/-- Whenever `q.den ∣ Q`, casting `scaleRatToInt Q q` to `ℝ` equals `(Q : ℝ) * (q : ℝ)`. -/
theorem cast_scaleRatToInt {Q : ℕ} {q : ℚ} (hd : q.den ∣ Q) :
    ((scaleRatToInt Q q : ℤ) : ℝ) = (Q : ℝ) * (q : ℝ) := by
  rw [scaleRatToInt_def]
  have hmul : q.den * (Q / q.den) = Q := Nat.mul_div_cancel' hd
  have hq : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  calc
    ((q.num * ((Q / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (q.num : ℝ) * ((Q / q.den : ℕ) : ℝ) := by
      push_cast; rfl
    _ = (q : ℝ) * ((q.den * (Q / q.den) : ℕ) : ℝ) := by rw [hq, Nat.cast_mul, mul_assoc]
    _ = (Q : ℝ) * (q : ℝ) := by rw [hmul, mul_comm]
/-- Magnitude bound `(scaleRatToInt Q q).natAbs ≤ q.num.natAbs * Q`. -/
theorem natAbs_scaleRatToInt_le (Q : ℕ) (q : ℚ) :
    (scaleRatToInt Q q).natAbs ≤ q.num.natAbs * Q := by
  rw [scaleRatToInt_def, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.div_le_self Q q.den)
/-- Bit-size magnitude bound `(scaleRatToInt Q q).natAbs ≤ 2 ^ ratEntryBitSize q * Q`. -/
theorem natAbs_scaleRatToInt_le_two_pow_mul (Q : ℕ) (q : ℚ) :
    (scaleRatToInt Q q).natAbs ≤ 2 ^ ratEntryBitSize q * Q :=
  (natAbs_scaleRatToInt_le Q q).trans
    (Nat.mul_le_mul_right Q (natAbs_num_lt_two_pow_ratEntryBitSize q).le)
end BitSize

/-! ### 1. Optimistic linear bilevel problems without coupling constraints -/
/-- Optimistic linear bilevel problem without coupling constraints:
$\min_{x \in X} \{ c^\top x + \min_{y \in S(x)} d^\top y \}$. -/
@[ext] structure UncoupledOptimisticBilevel (ι_x ι_y μ_u μ_l R : Type*) where
  /-- Upper-level constraint matrix $G$. -/
  G : Matrix μ_u ι_x R
  /-- Upper-level right-hand side vector $g$. -/
  g : μ_u → R
  /-- Upper-level leader objective vector $c$. -/
  c : ι_x → R
  /-- Upper-level follower objective vector $d$. -/
  d : ι_y → R
  /-- Lower-level follower objective vector $f$. -/
  f : ι_y → R
  /-- Lower-level leader constraint matrix $C$. -/
  C : Matrix μ_l ι_x R
  /-- Lower-level follower constraint matrix $D$. -/
  D : Matrix μ_l ι_y R
  /-- Lower-level right-hand side vector $b$. -/
  b : μ_l → R

namespace UncoupledOptimisticBilevel
section Map
variable {ι_x ι_y μ_u μ_l R S : Type*}
/-- Map all matrix and vector entries of an `UncoupledOptimisticBilevel` problem by `φ`. -/
@[expose, simps -fullyApplied]
def map (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l R) (φ : R → S) :
    UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l S where
  G := P.G.map φ; g := fun i ↦ φ (P.g i); c := fun i ↦ φ (P.c i); d := fun i ↦ φ (P.d i)
  f := fun i ↦ φ (P.f i); C := P.C.map φ; D := P.D.map φ; b := fun i ↦ φ (P.b i)
/-- Cast a rational `UncoupledOptimisticBilevel` problem to `ℝ`. -/
@[expose, simps! -fullyApplied G g c d f C D b]
def toReal (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ := P.map (Rat.cast : ℚ → ℝ)
lemma toReal_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    P.toReal = P.map (Rat.cast : ℚ → ℝ) := rfl
end Map

section UpperAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x]
/-- The upper-level polyhedron $X = \{ x \mid G x \ge g \}$. -/
@[expose] def upperSet (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) : Set (ι_x → ℝ) :=
  {x | P.g ≤ P.G *ᵥ x}
lemma upperSet_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.upperSet = {x | P.g ≤ P.G *ᵥ x} := rfl
@[simp, grind =] lemma mem_upperSet_iff {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.upperSet ↔ P.g ≤ P.G *ᵥ x := Iff.rfl
/-- For a rational instance with finite `μ_u`, `P.toReal.upperSet` is a rational polyhedron. -/
theorem isRationalPolyhedron_upperSet [Finite μ_u]
    (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt ι_x) P.toReal.upperSet :=
  isRationalPolyhedron_ge_system P.G P.g
end UpperAPI

section RealAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Lower-level feasible set at leader decision `x`. -/
@[expose] def lowerFeasible (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := lowerFeasibleSet P.C P.D P.b x
lemma lowerFeasible_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerFeasible x = lowerFeasibleSet P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerFeasible_iff {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerFeasible x ↔ P.b ≤ P.C *ᵥ x + P.D *ᵥ y := Iff.rfl
/-- Lower-level optimal solution set $S(x)$. -/
@[expose] def lowerArgmin (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x
lemma lowerArgmin_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerArgmin x = Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerArgmin_iff {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerArgmin x ↔
      y ∈ P.lowerFeasible x ∧ ∀ y' ∈ P.lowerFeasible x, P.f ⬝ᵥ y ≤ P.f ⬝ᵥ y' := Iff.rfl
/-- Effective upper-level set $\bar{X} = X \cap \{ x \mid S(x) \ne \emptyset \}$. -/
@[expose] def effectiveUpperSet (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    Set (ι_x → ℝ) :=
  Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b
lemma effectiveUpperSet_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.effectiveUpperSet =
      Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b := rfl
@[simp, grind =] lemma mem_effectiveUpperSet_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ} :
    x ∈ P.effectiveUpperSet ↔ x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty := Iff.rfl
/-- Bilevel feasibility for an optimistic problem without coupling constraints. -/
@[expose] def IsFeasible (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) : Prop :=
  x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty ∧ BddBelow ((P.d ⬝ᵥ ·) '' P.lowerArgmin x)
lemma isFeasible_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.IsFeasible x = (x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty ∧
      BddBelow ((P.d ⬝ᵥ ·) '' P.lowerArgmin x)) := rfl
@[simp, grind =] lemma isFeasible_iff {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : P.IsFeasible x ↔ x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty ∧
      BddBelow ((P.d ⬝ᵥ ·) '' P.lowerArgmin x) := Iff.rfl
/-- Optimistic upper-level objective $c^\top x + \inf_{y \in S(x)} d^\top y$. -/
@[expose] noncomputable def objective (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ)
    (x : ι_x → ℝ) : ℝ := P.c ⬝ᵥ x + sInf ((P.d ⬝ᵥ ·) '' P.lowerArgmin x)
lemma objective_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.objective x = P.c ⬝ᵥ x + sInf ((P.d ⬝ᵥ ·) '' P.lowerArgmin x) := rfl
/-- Guarded lower bound for `UncoupledOptimisticBilevel.objective`. -/
theorem objective_le_of_mem_lowerArgmin {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} (hx : P.IsFeasible x) (hy : y ∈ P.lowerArgmin x) :
    P.objective x ≤ P.c ⬝ᵥ x + P.d ⬝ᵥ y := add_le_add_right (csInf_le hx.2.2 ⟨y, hy, rfl⟩) _
/-- Guarded evaluation of `UncoupledOptimisticBilevel.objective` at an inner minimizer. -/
theorem objective_eq_of_isMin {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} (hy : y ∈ P.lowerArgmin x)
    (hmin : ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y') :
    P.objective x = P.c ⬝ᵥ x + P.d ⬝ᵥ y := by
  rw [objective_def, sInf_image_dotProduct_eq_of_isMin hy hmin]
/-- Under nonempty compact `P.lowerFeasible x`, `x ∈ P.upperSet` implies `P.IsFeasible x` and
attainment of `P.objective x` by some `y ∈ P.lowerArgmin x`. -/
theorem isFeasible_and_exists_attains_of_isCompact
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet) (hne : (P.lowerFeasible x).Nonempty)
    (hK : IsCompact (P.lowerFeasible x)) :
    P.IsFeasible x ∧ ∃ y ∈ P.lowerArgmin x, P.objective x = P.c ⬝ᵥ x + P.d ⬝ᵥ y ∧
      ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y' := by
  obtain ⟨hane, hKS⟩ := lowerArgmin_nonempty_and_isCompact (f := P.f) hne hK
  obtain ⟨y, hy, hmin⟩ := exists_mem_isMin_dotProduct_of_isCompact P.d hane hKS
  exact ⟨⟨hx, hane, ⟨P.d ⬝ᵥ y, Set.forall_mem_image.mpr hmin⟩⟩, y, hy,
    objective_eq_of_isMin hy hmin, hmin⟩
/-- Global optimality for an optimistic bilevel problem without coupling constraints. -/
@[expose] def IsGloballyOptimal (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ)
    (x : ι_x → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x'
lemma isGloballyOptimal_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.IsGloballyOptimal x =
      (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl
@[simp, grind =] lemma isGloballyOptimal_iff {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : P.IsGloballyOptimal x ↔
      P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl
/-- Set of globally optimal leader decisions of `P`. -/
@[expose] def globalOptima (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) : Set (ι_x → ℝ) :=
  {x | P.IsGloballyOptimal x}
lemma globalOptima_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.globalOptima = {x | P.IsGloballyOptimal x} := rfl
@[simp, grind =] lemma mem_globalOptima_iff {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.globalOptima ↔ P.IsGloballyOptimal x := Iff.rfl
/-- Real-valued optimal objective value of `P`. Meaningful when feasible and bounded below. -/
@[expose] noncomputable def optValue (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) : ℝ :=
  sInf (P.objective '' {x | P.IsFeasible x})
lemma optValue_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.optValue = sInf (P.objective '' {x | P.IsFeasible x}) := rfl
/-- Extended-real optimal objective value of `P` in `EReal`. -/
@[expose] noncomputable def optValueEReal (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    EReal :=
  sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x})
lemma optValueEReal_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.optValueEReal = sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x}) := rfl
/-- Any globally optimal point achieves `P.optValue`. -/
theorem objective_eq_optValue_of_isGloballyOptimal
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : P.objective x = P.optValue := sInf_image_eq_of_isMin hx.1 hx.2
/-- Any globally optimal point achieves `P.optValueEReal`. -/
theorem objective_eq_optValueEReal_of_isGloballyOptimal
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : (P.objective x : EReal) = P.optValueEReal :=
  sInf_image_ereal_eq_of_isMin hx.1 hx.2
end RealAPI

section RatAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
/-- Total bit-encoding length of a rational `UncoupledOptimisticBilevel` instance. -/
@[expose] def bitSize (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) : ℕ :=
  Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_l + 2 +
    ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
    ratVecBitSize P.f + ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b
lemma bitSize_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    P.bitSize = Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_l + 2 +
      ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
      ratVecBitSize P.f + ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b := rfl
lemma two_le_bitSize (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) : 2 ≤ P.bitSize := by
  rw [bitSize_def]; omega
lemma card_le_bitSize (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    Fintype.card ι_x ≤ P.bitSize ∧ Fintype.card ι_y ≤ P.bitSize ∧
      Fintype.card μ_u ≤ P.bitSize ∧ Fintype.card μ_l ≤ P.bitSize := by rw [bitSize_def]; omega
end RatAPI

section StandingAssumptions
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Standing assumptions (i)–(iii) for a rational `UncoupledOptimisticBilevel` problem. -/
@[expose] def SatisfiesStandingAssumptions (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    Prop :=
  (∀ x ∈ P.toReal.upperSet,
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
  P.toReal.upperSet.Nonempty ∧ BddBelow (P.toReal.objective '' P.toReal.upperSet)
lemma satisfiesStandingAssumptions_def (P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    P.SatisfiesStandingAssumptions =
      ((∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧ BddBelow (P.toReal.objective '' P.toReal.upperSet)) := rfl
@[simp, grind =] lemma satisfiesStandingAssumptions_iff
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ} : P.SatisfiesStandingAssumptions ↔
      (∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧ BddBelow (P.toReal.objective '' P.toReal.upperSet) := Iff.rfl
lemma SatisfiesStandingAssumptions.lowerFeasible_nonempty_isCompact
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ} (hP : P.SatisfiesStandingAssumptions)
    {x : ι_x → ℝ} (hx : x ∈ P.toReal.upperSet) :
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x) := hP.1 x hx
lemma SatisfiesStandingAssumptions.upperSet_nonempty
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.upperSet.Nonempty := hP.2.1
lemma SatisfiesStandingAssumptions.bddBelow_objective
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    BddBelow (P.toReal.objective '' P.toReal.upperSet) := hP.2.2
/-- Under standing assumption (i), `BddBelow (P.toReal.objective '' P.toReal.upperSet)` is
equivalent to a uniform lower bound on `c ⬝ᵥ x + d ⬝ᵥ y` over `x ∈ X` and `y ∈ S(x)`. -/
theorem bddBelow_objective_iff_exists_lower_bound
    {P : UncoupledOptimisticBilevel ι_x ι_y μ_u μ_l ℚ}
    (h1 : ∀ x ∈ P.toReal.upperSet,
      (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) :
    BddBelow (P.toReal.objective '' P.toReal.upperSet) ↔
      ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
        M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun x hx y hy ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · have hfx := (isFeasible_and_exists_attains_of_isCompact hx (h1 x hx).1 (h1 x hx).2).1
    exact (hM ⟨x, hx, rfl⟩).trans (objective_le_of_mem_lowerArgmin hfx hy)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, y, hy, hobj, _⟩ :=
      isFeasible_and_exists_attains_of_isCompact hx (h1 x hx).1 (h1 x hx).2
    rw [hobj]; exact hM x hx y hy
end StandingAssumptions
end UncoupledOptimisticBilevel

/-! ### 2. Optimistic linear bilevel problems with coupling constraints -/
/-- Optimistic linear bilevel problem with coupling constraints:
$\min_{x \in X} \{ c^\top x + \min \{ d^\top y \mid y \in S(x),\ A x + B y \ge a \} \}$. -/
@[ext] structure CoupledOptimisticBilevel (ι_x ι_y μ_u μ_c μ_l R : Type*) where
  /-- Upper-level constraint matrix $G$. -/
  G : Matrix μ_u ι_x R
  /-- Upper-level right-hand side vector $g$. -/
  g : μ_u → R
  /-- Upper-level leader objective vector $c$. -/
  c : ι_x → R
  /-- Upper-level follower objective vector $d$. -/
  d : ι_y → R
  /-- Lower-level follower objective vector $f$. -/
  f : ι_y → R
  /-- Coupling constraint leader matrix $A$. -/
  A : Matrix μ_c ι_x R
  /-- Coupling constraint follower matrix $B$. -/
  B : Matrix μ_c ι_y R
  /-- Coupling constraint right-hand side vector $a$. -/
  a : μ_c → R
  /-- Lower-level leader constraint matrix $C$. -/
  C : Matrix μ_l ι_x R
  /-- Lower-level follower constraint matrix $D$. -/
  D : Matrix μ_l ι_y R
  /-- Lower-level right-hand side vector $b$. -/
  b : μ_l → R

namespace CoupledOptimisticBilevel
section Map
variable {ι_x ι_y μ_u μ_c μ_l R S : Type*}
/-- Map all matrix and vector entries of a `CoupledOptimisticBilevel` problem by `φ`. -/
@[expose, simps -fullyApplied]
def map (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (φ : R → S) :
    CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l S where
  G := P.G.map φ; g := fun i ↦ φ (P.g i); c := fun i ↦ φ (P.c i); d := fun i ↦ φ (P.d i)
  f := fun i ↦ φ (P.f i); A := P.A.map φ; B := P.B.map φ; a := fun i ↦ φ (P.a i)
  C := P.C.map φ; D := P.D.map φ; b := fun i ↦ φ (P.b i)
/-- Cast a rational `CoupledOptimisticBilevel` problem to `ℝ`. -/
@[expose, simps! -fullyApplied G g c d f A B a C D b]
def toReal (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ := P.map (Rat.cast : ℚ → ℝ)
lemma toReal_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    P.toReal = P.map (Rat.cast : ℚ → ℝ) := rfl
end Map

section UpperAPI
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x]
/-- The upper-level polyhedron $X = \{ x \mid G x \ge g \}$. -/
@[expose] def upperSet (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) : Set (ι_x → ℝ) :=
  {x | P.g ≤ P.G *ᵥ x}
lemma upperSet_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.upperSet = {x | P.g ≤ P.G *ᵥ x} := rfl
@[simp, grind =] lemma mem_upperSet_iff {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.upperSet ↔ P.g ≤ P.G *ᵥ x := Iff.rfl
/-- For a rational instance with finite `μ_u`, `P.toReal.upperSet` is a rational polyhedron. -/
theorem isRationalPolyhedron_upperSet [Finite μ_u]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt ι_x) P.toReal.upperSet :=
  isRationalPolyhedron_ge_system P.G P.g
end UpperAPI

section RealAPI
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Lower-level feasible set at leader decision `x`. -/
@[expose] def lowerFeasible (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := lowerFeasibleSet P.C P.D P.b x
lemma lowerFeasible_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerFeasible x = lowerFeasibleSet P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerFeasible_iff {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerFeasible x ↔ P.b ≤ P.C *ᵥ x + P.D *ᵥ y := Iff.rfl
/-- Lower-level optimal solution set $S(x)$. -/
@[expose] def lowerArgmin (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x
lemma lowerArgmin_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerArgmin x = Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerArgmin_iff {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerArgmin x ↔
      y ∈ P.lowerFeasible x ∧ ∀ y' ∈ P.lowerFeasible x, P.f ⬝ᵥ y ≤ P.f ⬝ᵥ y' := Iff.rfl
/-- Effective upper-level set $\bar{X} = X \cap \{ x \mid S(x) \ne \emptyset \}$. -/
@[expose] def effectiveUpperSet (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    Set (ι_x → ℝ) :=
  Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b
lemma effectiveUpperSet_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.effectiveUpperSet =
      Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b := rfl
@[simp, grind =] lemma mem_effectiveUpperSet_iff
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} :
    x ∈ P.effectiveUpperSet ↔ x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty := Iff.rfl
/-- Optimal follower reactions satisfying the coupling constraints. -/
@[expose] def coupledLowerArgmin (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := {y ∈ P.lowerArgmin x | P.a ≤ P.A *ᵥ x + P.B *ᵥ y}
lemma coupledLowerArgmin_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.coupledLowerArgmin x = {y ∈ P.lowerArgmin x | P.a ≤ P.A *ᵥ x + P.B *ᵥ y} := rfl
@[simp, grind =] lemma mem_coupledLowerArgmin_iff
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ} :
    y ∈ P.coupledLowerArgmin x ↔ y ∈ P.lowerArgmin x ∧ P.a ≤ P.A *ᵥ x + P.B *ᵥ y := Iff.rfl
/-- If `P.lowerFeasible x` is nonempty and compact, then `P.coupledLowerArgmin x` is compact. -/
theorem isCompact_coupledLowerArgmin {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} (hne : (P.lowerFeasible x).Nonempty) (hK : IsCompact (P.lowerFeasible x)) :
    IsCompact (P.coupledLowerArgmin x) := by
  have hKS := (lowerArgmin_nonempty_and_isCompact (f := P.f) hne hK).2
  have heq : {y : ι_y → ℝ | P.a ≤ P.A *ᵥ x + P.B *ᵥ y} =
      ⋂ i : μ_c, {y : ι_y → ℝ | P.a i ≤ (P.A *ᵥ x) i + P.B i ⬝ᵥ y} := by
    ext y; simp [Pi.le_def, Matrix.mulVec]
  exact hKS.inter_right <| heq ▸ isClosed_iInter fun i ↦
    isClosed_le continuous_const (continuous_const.add (continuous_dotProduct_left (P.B i)))
/-- Bilevel feasibility for a coupled optimistic problem. -/
@[expose] def IsFeasible (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Prop :=
  x ∈ P.upperSet ∧ (P.coupledLowerArgmin x).Nonempty ∧
    BddBelow ((P.d ⬝ᵥ ·) '' P.coupledLowerArgmin x)
lemma isFeasible_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.IsFeasible x = (x ∈ P.upperSet ∧ (P.coupledLowerArgmin x).Nonempty ∧
      BddBelow ((P.d ⬝ᵥ ·) '' P.coupledLowerArgmin x)) := rfl
@[simp, grind =] lemma isFeasible_iff {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : P.IsFeasible x ↔ x ∈ P.upperSet ∧ (P.coupledLowerArgmin x).Nonempty ∧
      BddBelow ((P.d ⬝ᵥ ·) '' P.coupledLowerArgmin x) := Iff.rfl
/-- Coupled optimistic upper-level objective
$c^\top x + \inf \{ d^\top y \mid y \in S(x),\ A x + B y \ge a \}$. -/
@[expose] noncomputable def objective (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) : ℝ := P.c ⬝ᵥ x + sInf ((P.d ⬝ᵥ ·) '' P.coupledLowerArgmin x)
lemma objective_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.objective x = P.c ⬝ᵥ x + sInf ((P.d ⬝ᵥ ·) '' P.coupledLowerArgmin x) := rfl
/-- Guarded lower bound for `CoupledOptimisticBilevel.objective`. -/
theorem objective_le_of_mem_coupledLowerArgmin
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {y : ι_y → ℝ}
    (hx : P.IsFeasible x) (hy : y ∈ P.coupledLowerArgmin x) :
    P.objective x ≤ P.c ⬝ᵥ x + P.d ⬝ᵥ y := add_le_add_right (csInf_le hx.2.2 ⟨y, hy, rfl⟩) _
/-- Guarded evaluation of `CoupledOptimisticBilevel.objective` at an inner minimizer. -/
theorem objective_eq_of_isMin {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} (hy : y ∈ P.coupledLowerArgmin x)
    (hmin : ∀ y' ∈ P.coupledLowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y') :
    P.objective x = P.c ⬝ᵥ x + P.d ⬝ᵥ y := by
  rw [objective_def, sInf_image_dotProduct_eq_of_isMin hy hmin]
/-- Under compact `P.lowerFeasible x`, any `x ∈ P.upperSet` with nonempty `P.coupledLowerArgmin x`
is feasible and attains `P.objective x`. -/
theorem isFeasible_and_exists_attains_of_isCompact
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet) (hne : (P.lowerFeasible x).Nonempty)
    (hK : IsCompact (P.lowerFeasible x)) (hcne : (P.coupledLowerArgmin x).Nonempty) :
    P.IsFeasible x ∧ ∃ y ∈ P.coupledLowerArgmin x, P.objective x = P.c ⬝ᵥ x + P.d ⬝ᵥ y ∧
      ∀ y' ∈ P.coupledLowerArgmin x, P.d ⬝ᵥ y ≤ P.d ⬝ᵥ y' := by
  obtain ⟨y, hy, hmin⟩ :=
    exists_mem_isMin_dotProduct_of_isCompact P.d hcne (isCompact_coupledLowerArgmin hne hK)
  exact ⟨⟨hx, hcne, ⟨P.d ⬝ᵥ y, Set.forall_mem_image.mpr hmin⟩⟩, y, hy,
    objective_eq_of_isMin hy hmin, hmin⟩
/-- Global optimality for a coupled optimistic bilevel problem. -/
@[expose] def IsGloballyOptimal (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x'
lemma isGloballyOptimal_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.IsGloballyOptimal x =
      (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl
@[simp, grind =] lemma isGloballyOptimal_iff {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : P.IsGloballyOptimal x ↔
      P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl
/-- Set of globally optimal leader decisions of `P`. -/
@[expose] def globalOptima (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    Set (ι_x → ℝ) :=
  {x | P.IsGloballyOptimal x}
lemma globalOptima_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.globalOptima = {x | P.IsGloballyOptimal x} := rfl
@[simp, grind =] lemma mem_globalOptima_iff {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.globalOptima ↔ P.IsGloballyOptimal x := Iff.rfl
/-- Real-valued optimal objective value of `P`. Meaningful when feasible and bounded below. -/
@[expose] noncomputable def optValue (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) : ℝ :=
  sInf (P.objective '' {x | P.IsFeasible x})
lemma optValue_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.optValue = sInf (P.objective '' {x | P.IsFeasible x}) := rfl
/-- Extended-real optimal objective value of `P` in `EReal`. -/
@[expose] noncomputable def optValueEReal (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    EReal :=
  sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x})
lemma optValueEReal_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.optValueEReal = sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x}) := rfl
/-- Any globally optimal point achieves `P.optValue`. -/
theorem objective_eq_optValue_of_isGloballyOptimal
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : P.objective x = P.optValue := sInf_image_eq_of_isMin hx.1 hx.2
/-- Any globally optimal point achieves `P.optValueEReal`. -/
theorem objective_eq_optValueEReal_of_isGloballyOptimal
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : (P.objective x : EReal) = P.optValueEReal :=
  sInf_image_ereal_eq_of_isMin hx.1 hx.2
end RealAPI

section RatAPI
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c]
  [Fintype μ_l]
/-- Total bit-encoding length of a rational `CoupledOptimisticBilevel` instance. -/
@[expose] def bitSize (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_c +
    Fintype.card μ_l + 2 +
    ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
    ratVecBitSize P.f + ratMatBitSize P.A + ratMatBitSize P.B + ratVecBitSize P.a +
    ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b
lemma bitSize_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    P.bitSize = Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_c +
      Fintype.card μ_l + 2 +
      ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
      ratVecBitSize P.f + ratMatBitSize P.A + ratMatBitSize P.B + ratVecBitSize P.a +
      ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b := rfl
lemma two_le_bitSize (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : 2 ≤ P.bitSize := by
  rw [bitSize_def]; omega
lemma card_le_bitSize (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    Fintype.card ι_x ≤ P.bitSize ∧ Fintype.card ι_y ≤ P.bitSize ∧
      Fintype.card μ_u ≤ P.bitSize ∧ Fintype.card μ_c ≤ P.bitSize ∧
      Fintype.card μ_l ≤ P.bitSize := by rw [bitSize_def]; omega
end RatAPI

section StandingAssumptions
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Standing assumptions (i)–(iii) for a rational `CoupledOptimisticBilevel` problem:
(i) nonempty compact lower-level feasible sets on `upperSet`, (ii) nonempty upper-level
polyhedron, and (iii) the coupled upper-level objective `P.toReal.objective` is bounded from
below on the bilevel feasible set `{x | P.toReal.IsFeasible x}` (where the extended-real
coupled objective takes value $+\infty$ outside the bilevel feasible set). -/
@[expose] def SatisfiesStandingAssumptions
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : Prop :=
  (∀ x ∈ P.toReal.upperSet,
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
  P.toReal.upperSet.Nonempty ∧
  BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x})
lemma satisfiesStandingAssumptions_def (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    P.SatisfiesStandingAssumptions =
      ((∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧
      BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x})) := rfl
@[simp, grind =] lemma satisfiesStandingAssumptions_iff
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} : P.SatisfiesStandingAssumptions ↔
      (∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧
      BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x}) := Iff.rfl
lemma SatisfiesStandingAssumptions.lowerFeasible_nonempty_isCompact
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions)
    {x : ι_x → ℝ} (hx : x ∈ P.toReal.upperSet) :
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x) := hP.1 x hx
lemma SatisfiesStandingAssumptions.upperSet_nonempty
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.upperSet.Nonempty := hP.2.1
lemma SatisfiesStandingAssumptions.bddBelow_objective
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x}) := hP.2.2
/-- Under standing assumption (i), an uncoupled lower bound on `c ⬝ᵥ x + d ⬝ᵥ y` over
`x ∈ P.toReal.upperSet` and `y ∈ P.toReal.lowerArgmin x` implies
`BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x})`. -/
theorem bddBelow_objective_of_exists_uncoupled_lower_bound
    {P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ}
    (h1 : ∀ x ∈ P.toReal.upperSet,
      (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x))
    (hunc : ∃ M : ℝ, ∀ x ∈ P.toReal.upperSet, ∀ y ∈ P.toReal.lowerArgmin x,
      M ≤ P.toReal.c ⬝ᵥ x + P.toReal.d ⬝ᵥ y) :
    BddBelow (P.toReal.objective '' {x | P.toReal.IsFeasible x}) := by
  obtain ⟨M, hM⟩ := hunc
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hLF := h1 x hx.1
  obtain ⟨_, y, hy, hobj, _⟩ :=
    P.toReal.isFeasible_and_exists_attains_of_isCompact hx.1 hLF.1 hLF.2 hx.2.1
  rw [hobj]
  exact hM x hx.1 y hy.1
end StandingAssumptions
end CoupledOptimisticBilevel

/-! ### 3. Pessimistic linear bilevel problems without coupling constraints -/
/-- Pessimistic linear bilevel problem without coupling constraints:
$\min_{x \in \bar{X}} \{ c^\top x + \max_{y \in S(x)} d^\top y \}$. -/
@[ext] structure UncoupledPessimisticBilevel (ι_x ι_y μ_u μ_l R : Type*) where
  /-- Upper-level constraint matrix $G$. -/
  G : Matrix μ_u ι_x R
  /-- Upper-level right-hand side vector $g$. -/
  g : μ_u → R
  /-- Upper-level leader objective vector $c$. -/
  c : ι_x → R
  /-- Upper-level follower objective vector $d$. -/
  d : ι_y → R
  /-- Lower-level follower objective vector $f$. -/
  f : ι_y → R
  /-- Lower-level leader constraint matrix $C$. -/
  C : Matrix μ_l ι_x R
  /-- Lower-level follower constraint matrix $D$. -/
  D : Matrix μ_l ι_y R
  /-- Lower-level right-hand side vector $b$. -/
  b : μ_l → R

namespace UncoupledPessimisticBilevel
section Map
variable {ι_x ι_y μ_u μ_l R S : Type*}
/-- Map all matrix and vector entries of an `UncoupledPessimisticBilevel` problem by `φ`. -/
@[expose, simps -fullyApplied]
def map (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l R) (φ : R → S) :
    UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l S where
  G := P.G.map φ; g := fun i ↦ φ (P.g i); c := fun i ↦ φ (P.c i); d := fun i ↦ φ (P.d i)
  f := fun i ↦ φ (P.f i); C := P.C.map φ; D := P.D.map φ; b := fun i ↦ φ (P.b i)
/-- Cast a rational `UncoupledPessimisticBilevel` problem to `ℝ`. -/
@[expose, simps! -fullyApplied G g c d f C D b]
def toReal (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ := P.map (Rat.cast : ℚ → ℝ)
lemma toReal_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    P.toReal = P.map (Rat.cast : ℚ → ℝ) := rfl
end Map

section UpperAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x]
/-- The upper-level polyhedron $X = \{ x \mid G x \ge g \}$. -/
@[expose] def upperSet (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) : Set (ι_x → ℝ) :=
  {x | P.g ≤ P.G *ᵥ x}
lemma upperSet_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.upperSet = {x | P.g ≤ P.G *ᵥ x} := rfl
@[simp, grind =] lemma mem_upperSet_iff {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.upperSet ↔ P.g ≤ P.G *ᵥ x := Iff.rfl
/-- For a rational instance with finite `μ_u`, `P.toReal.upperSet` is a rational polyhedron. -/
theorem isRationalPolyhedron_upperSet [Finite μ_u]
    (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt ι_x) P.toReal.upperSet :=
  isRationalPolyhedron_ge_system P.G P.g
end UpperAPI

section RealAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Lower-level feasible set at leader decision `x`. -/
@[expose] def lowerFeasible (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := lowerFeasibleSet P.C P.D P.b x
lemma lowerFeasible_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerFeasible x = lowerFeasibleSet P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerFeasible_iff {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerFeasible x ↔ P.b ≤ P.C *ᵥ x + P.D *ᵥ y := Iff.rfl
/-- Lower-level optimal solution set $S(x)$. -/
@[expose] def lowerArgmin (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x
lemma lowerArgmin_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerArgmin x = Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerArgmin_iff {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerArgmin x ↔
      y ∈ P.lowerFeasible x ∧ ∀ y' ∈ P.lowerFeasible x, P.f ⬝ᵥ y ≤ P.f ⬝ᵥ y' := Iff.rfl
/-- Effective upper-level set $\bar{X} = X \cap \{ x \mid S(x) \ne \emptyset \}$. -/
@[expose] def effectiveUpperSet (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    Set (ι_x → ℝ) :=
  Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b
lemma effectiveUpperSet_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.effectiveUpperSet =
      Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b := rfl
@[simp, grind =] lemma mem_effectiveUpperSet_iff
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ} :
    x ∈ P.effectiveUpperSet ↔ x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty := Iff.rfl
/-- Bilevel feasibility for a pessimistic problem without coupling constraints. -/
@[expose] def IsFeasible (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    Prop :=
  x ∈ P.effectiveUpperSet ∧ BddAbove ((P.d ⬝ᵥ ·) '' P.lowerArgmin x)
lemma isFeasible_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.IsFeasible x = (x ∈ P.effectiveUpperSet ∧ BddAbove ((P.d ⬝ᵥ ·) '' P.lowerArgmin x)) := rfl
@[simp, grind =] lemma isFeasible_iff {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : P.IsFeasible x ↔
      x ∈ P.effectiveUpperSet ∧ BddAbove ((P.d ⬝ᵥ ·) '' P.lowerArgmin x) := Iff.rfl
/-- Pessimistic upper-level objective $c^\top x + \sup_{y \in S(x)} d^\top y$. -/
@[expose] noncomputable def objective (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ)
    (x : ι_x → ℝ) : ℝ := P.c ⬝ᵥ x + sSup ((P.d ⬝ᵥ ·) '' P.lowerArgmin x)
lemma objective_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.objective x = P.c ⬝ᵥ x + sSup ((P.d ⬝ᵥ ·) '' P.lowerArgmin x) := rfl
/-- Guarded upper bound for `UncoupledPessimisticBilevel.objective`. -/
theorem le_objective_of_mem_lowerArgmin {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} (hx : P.IsFeasible x) (hy : y ∈ P.lowerArgmin x) :
    P.c ⬝ᵥ x + P.d ⬝ᵥ y ≤ P.objective x := add_le_add_right (le_csSup hx.2 ⟨y, hy, rfl⟩) _
/-- Guarded evaluation of `UncoupledPessimisticBilevel.objective` at an inner maximizer. -/
theorem objective_eq_of_isMax {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} (hy : y ∈ P.lowerArgmin x)
    (hmax : ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y' ≤ P.d ⬝ᵥ y) :
    P.objective x = P.c ⬝ᵥ x + P.d ⬝ᵥ y := by
  rw [objective_def, sSup_image_dotProduct_eq_of_isMax hy hmax]
/-- Under nonempty compact `P.lowerFeasible x`, `x ∈ P.upperSet` implies `P.IsFeasible x` and
attainment of `P.objective x` by some `y ∈ P.lowerArgmin x`. -/
theorem isFeasible_and_exists_attains_of_isCompact
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : x ∈ P.upperSet) (hne : (P.lowerFeasible x).Nonempty)
    (hK : IsCompact (P.lowerFeasible x)) :
    P.IsFeasible x ∧ ∃ y ∈ P.lowerArgmin x, P.objective x = P.c ⬝ᵥ x + P.d ⬝ᵥ y ∧
      ∀ y' ∈ P.lowerArgmin x, P.d ⬝ᵥ y' ≤ P.d ⬝ᵥ y := by
  obtain ⟨hane, hKS⟩ := lowerArgmin_nonempty_and_isCompact (f := P.f) hne hK
  obtain ⟨y, hy, hmax⟩ := exists_mem_isMax_dotProduct_of_isCompact P.d hane hKS
  exact ⟨⟨⟨hx, hane⟩, ⟨P.d ⬝ᵥ y, Set.forall_mem_image.mpr hmax⟩⟩, y, hy,
    objective_eq_of_isMax hy hmax, hmax⟩
/-- Global optimality for a pessimistic bilevel problem without coupling constraints. -/
@[expose] def IsGloballyOptimal (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ)
    (x : ι_x → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x'
lemma isGloballyOptimal_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) (x : ι_x → ℝ) :
    P.IsGloballyOptimal x =
      (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl
@[simp, grind =] lemma isGloballyOptimal_iff {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : P.IsGloballyOptimal x ↔
      P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl
/-- Set of globally optimal leader decisions of `P`. -/
@[expose] def globalOptima (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    Set (ι_x → ℝ) :=
  {x | P.IsGloballyOptimal x}
lemma globalOptima_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.globalOptima = {x | P.IsGloballyOptimal x} := rfl
@[simp, grind =] lemma mem_globalOptima_iff {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.globalOptima ↔ P.IsGloballyOptimal x := Iff.rfl
/-- Real-valued optimal objective value of `P`. Meaningful when feasible and bounded below. -/
@[expose] noncomputable def optValue (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) : ℝ :=
  sInf (P.objective '' {x | P.IsFeasible x})
lemma optValue_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.optValue = sInf (P.objective '' {x | P.IsFeasible x}) := rfl
/-- Extended-real optimal objective value of `P` in `EReal`. -/
@[expose] noncomputable def optValueEReal (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    EReal :=
  sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x})
lemma optValueEReal_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ) :
    P.optValueEReal = sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x}) := rfl
/-- Any globally optimal point achieves `P.optValue`. -/
theorem objective_eq_optValue_of_isGloballyOptimal
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : P.objective x = P.optValue := sInf_image_eq_of_isMin hx.1 hx.2
/-- Any globally optimal point achieves `P.optValueEReal`. -/
theorem objective_eq_optValueEReal_of_isGloballyOptimal
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : (P.objective x : EReal) = P.optValueEReal :=
  sInf_image_ereal_eq_of_isMin hx.1 hx.2
end RealAPI

section RatAPI
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_l]
/-- Total bit-encoding length of a rational `UncoupledPessimisticBilevel` instance. -/
@[expose] def bitSize (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) : ℕ :=
  Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_l + 2 +
    ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
    ratVecBitSize P.f + ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b
lemma bitSize_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    P.bitSize = Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_l + 2 +
      ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
      ratVecBitSize P.f + ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b := rfl
lemma two_le_bitSize (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) : 2 ≤ P.bitSize := by
  rw [bitSize_def]; omega
lemma card_le_bitSize (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    Fintype.card ι_x ≤ P.bitSize ∧ Fintype.card ι_y ≤ P.bitSize ∧
      Fintype.card μ_u ≤ P.bitSize ∧ Fintype.card μ_l ≤ P.bitSize := by rw [bitSize_def]; omega
end RatAPI

section StandingAssumptions
variable {ι_x ι_y μ_u μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Standing assumptions (i)–(iii) for a rational `UncoupledPessimisticBilevel` problem. -/
@[expose] def SatisfiesStandingAssumptions (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    Prop :=
  (∀ x ∈ P.toReal.upperSet,
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
  P.toReal.upperSet.Nonempty ∧ BddBelow (P.toReal.objective '' P.toReal.upperSet)
lemma satisfiesStandingAssumptions_def (P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ) :
    P.SatisfiesStandingAssumptions =
      ((∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧ BddBelow (P.toReal.objective '' P.toReal.upperSet)) := rfl
@[simp, grind =] lemma satisfiesStandingAssumptions_iff
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ} : P.SatisfiesStandingAssumptions ↔
      (∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧ BddBelow (P.toReal.objective '' P.toReal.upperSet) := Iff.rfl
lemma SatisfiesStandingAssumptions.lowerFeasible_nonempty_isCompact
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ} (hP : P.SatisfiesStandingAssumptions)
    {x : ι_x → ℝ} (hx : x ∈ P.toReal.upperSet) :
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x) := hP.1 x hx
lemma SatisfiesStandingAssumptions.upperSet_nonempty
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.upperSet.Nonempty := hP.2.1
lemma SatisfiesStandingAssumptions.bddBelow_objective
    {P : UncoupledPessimisticBilevel ι_x ι_y μ_u μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    BddBelow (P.toReal.objective '' P.toReal.upperSet) := hP.2.2
end StandingAssumptions
end UncoupledPessimisticBilevel

/-! ### 4. Pessimistic linear bilevel problems with coupling constraints -/
/-- Pessimistic linear bilevel problem with coupling constraints and leader-only objective:
$\min_{x \in \bar{X}} \{ c^\top x \mid A x + B y \ge a \ \forall y \in S(x) \}$. -/
@[ext] structure CoupledPessimisticBilevel (ι_x ι_y μ_u μ_c μ_l R : Type*) where
  /-- Upper-level constraint matrix $G$. -/
  G : Matrix μ_u ι_x R
  /-- Upper-level right-hand side vector $g$. -/
  g : μ_u → R
  /-- Upper-level leader objective vector $c$. -/
  c : ι_x → R
  /-- Lower-level follower objective vector $f$. -/
  f : ι_y → R
  /-- Coupling constraint leader matrix $A$. -/
  A : Matrix μ_c ι_x R
  /-- Coupling constraint follower matrix $B$. -/
  B : Matrix μ_c ι_y R
  /-- Coupling constraint right-hand side vector $a$. -/
  a : μ_c → R
  /-- Lower-level leader constraint matrix $C$. -/
  C : Matrix μ_l ι_x R
  /-- Lower-level follower constraint matrix $D$. -/
  D : Matrix μ_l ι_y R
  /-- Lower-level right-hand side vector $b$. -/
  b : μ_l → R

namespace CoupledPessimisticBilevel
section Map
variable {ι_x ι_y μ_u μ_c μ_l R S : Type*}
/-- Map all matrix and vector entries of a `CoupledPessimisticBilevel` problem by `φ`. -/
@[expose, simps -fullyApplied]
def map (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (φ : R → S) :
    CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l S where
  G := P.G.map φ; g := fun i ↦ φ (P.g i); c := fun i ↦ φ (P.c i); f := fun i ↦ φ (P.f i)
  A := P.A.map φ; B := P.B.map φ; a := fun i ↦ φ (P.a i)
  C := P.C.map φ; D := P.D.map φ; b := fun i ↦ φ (P.b i)
/-- Cast a rational `CoupledPessimisticBilevel` problem to `ℝ`. -/
@[expose, simps! -fullyApplied G g c f A B a C D b]
def toReal (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ := P.map (Rat.cast : ℚ → ℝ)
lemma toReal_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    P.toReal = P.map (Rat.cast : ℚ → ℝ) := rfl
end Map

section UpperAPI
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x]
/-- The upper-level polyhedron $X = \{ x \mid G x \ge g \}$. -/
@[expose] def upperSet (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) : Set (ι_x → ℝ) :=
  {x | P.g ≤ P.G *ᵥ x}
lemma upperSet_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.upperSet = {x | P.g ≤ P.G *ᵥ x} := rfl
@[simp, grind =] lemma mem_upperSet_iff {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.upperSet ↔ P.g ≤ P.G *ᵥ x := Iff.rfl
/-- For a rational instance with finite `μ_u`, `P.toReal.upperSet` is a rational polyhedron. -/
theorem isRationalPolyhedron_upperSet [Finite μ_u]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt ι_x) P.toReal.upperSet :=
  isRationalPolyhedron_ge_system P.G P.g
/-- Leader-only objective $F_{\mathrm{pc}}(x) = c^\top x$. -/
@[expose] def objective (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    ℝ := P.c ⬝ᵥ x
lemma objective_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.objective x = P.c ⬝ᵥ x := rfl
@[simp, grind =] lemma objective_apply (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) : P.objective x = P.c ⬝ᵥ x := rfl
end UpperAPI

section RealAPI
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Lower-level feasible set at leader decision `x`. -/
@[expose] def lowerFeasible (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := lowerFeasibleSet P.C P.D P.b x
lemma lowerFeasible_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerFeasible x = lowerFeasibleSet P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerFeasible_iff {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerFeasible x ↔ P.b ≤ P.C *ᵥ x + P.D *ᵥ y := Iff.rfl
/-- Lower-level optimal solution set $S(x)$. -/
@[expose] def lowerArgmin (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Set (ι_y → ℝ) := Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x
lemma lowerArgmin_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.lowerArgmin x = Papers.arxiv_2503_01563.lowerArgmin P.f P.C P.D P.b x := rfl
@[simp, grind =] lemma mem_lowerArgmin_iff {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} {y : ι_y → ℝ} : y ∈ P.lowerArgmin x ↔
      y ∈ P.lowerFeasible x ∧ ∀ y' ∈ P.lowerFeasible x, P.f ⬝ᵥ y ≤ P.f ⬝ᵥ y' := Iff.rfl
/-- Effective upper-level set $\bar{X} = X \cap \{ x \mid S(x) \ne \emptyset \}$. -/
@[expose] def effectiveUpperSet (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    Set (ι_x → ℝ) :=
  Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b
lemma effectiveUpperSet_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.effectiveUpperSet =
      Papers.arxiv_2503_01563.effectiveUpperSet P.upperSet P.f P.C P.D P.b := rfl
@[simp, grind =] lemma mem_effectiveUpperSet_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} :
    x ∈ P.effectiveUpperSet ↔ x ∈ P.upperSet ∧ (P.lowerArgmin x).Nonempty := Iff.rfl
/-- Leader decision `x` satisfies the `i`-th coupling constraint pessimistically. -/
@[expose] def SatisfiesCouplingAt (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (i : μ_c) : Prop :=
  ∀ y ∈ P.lowerArgmin x, P.a i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i
lemma satisfiesCouplingAt_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (i : μ_c) :
    P.SatisfiesCouplingAt x i = (∀ y ∈ P.lowerArgmin x, P.a i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i) := rfl
@[simp, grind =] lemma satisfiesCouplingAt_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {i : μ_c} :
    P.SatisfiesCouplingAt x i ↔
      ∀ y ∈ P.lowerArgmin x, P.a i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i := Iff.rfl
/-- Leader decision `x` satisfies all coupling constraints pessimistically. -/
@[expose] def SatisfiesAllCoupling (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) : Prop := ∀ y ∈ P.lowerArgmin x, P.a ≤ P.A *ᵥ x + P.B *ᵥ y
lemma satisfiesAllCoupling_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) :
    P.SatisfiesAllCoupling x = (∀ y ∈ P.lowerArgmin x, P.a ≤ P.A *ᵥ x + P.B *ᵥ y) := rfl
/-- Componentwise characterization of `SatisfiesAllCoupling`. -/
@[simp, grind =] lemma satisfiesAllCoupling_iff_forall_satisfiesCouplingAt
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} :
    P.SatisfiesAllCoupling x ↔ ∀ i : μ_c, P.SatisfiesCouplingAt x i :=
  ⟨fun h i y hy ↦ h y hy i, fun h y hy i ↦ h i y hy⟩
/-- Bilevel feasibility for a coupled pessimistic problem. -/
@[expose] def IsFeasible (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    Prop :=
  x ∈ P.effectiveUpperSet ∧ P.SatisfiesAllCoupling x
lemma isFeasible_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.IsFeasible x = (x ∈ P.effectiveUpperSet ∧ P.SatisfiesAllCoupling x) := rfl
@[simp, grind =] lemma isFeasible_iff {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : P.IsFeasible x ↔ x ∈ P.effectiveUpperSet ∧ P.SatisfiesAllCoupling x := Iff.rfl
/-- Global optimality for a coupled pessimistic bilevel problem. -/
@[expose] def IsGloballyOptimal (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) :
    Prop := P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x'
lemma isGloballyOptimal_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (x : ι_x → ℝ) :
    P.IsGloballyOptimal x =
      (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl
@[simp, grind =] lemma isGloballyOptimal_iff {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : P.IsGloballyOptimal x ↔
      P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl
/-- Set of globally optimal leader decisions of `P`. -/
@[expose] def globalOptima (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    Set (ι_x → ℝ) :=
  {x | P.IsGloballyOptimal x}
lemma globalOptima_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.globalOptima = {x | P.IsGloballyOptimal x} := rfl
@[simp, grind =] lemma mem_globalOptima_iff {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {x : ι_x → ℝ} : x ∈ P.globalOptima ↔ P.IsGloballyOptimal x := Iff.rfl
/-- Real-valued optimal objective value of `P`. Meaningful when feasible and bounded below. -/
@[expose] noncomputable def optValue (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) : ℝ :=
  sInf (P.objective '' {x | P.IsFeasible x})
lemma optValue_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.optValue = sInf (P.objective '' {x | P.IsFeasible x}) := rfl
/-- Extended-real optimal objective value of `P` in `EReal`. -/
@[expose] noncomputable def optValueEReal (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    EReal :=
  sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x})
lemma optValueEReal_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) :
    P.optValueEReal = sInf ((fun x ↦ (P.objective x : EReal)) '' {x | P.IsFeasible x}) := rfl
/-- Any globally optimal point achieves `P.optValue`. -/
theorem objective_eq_optValue_of_isGloballyOptimal
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : P.objective x = P.optValue := sInf_image_eq_of_isMin hx.1 hx.2
/-- Any globally optimal point achieves `P.optValueEReal`. -/
theorem objective_eq_optValueEReal_of_isGloballyOptimal
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hx : P.IsGloballyOptimal x) : (P.objective x : EReal) = P.optValueEReal :=
  sInf_image_ereal_eq_of_isMin hx.1 hx.2
end RealAPI

section RatAPI
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c]
  [Fintype μ_l]
/-- Total bit-encoding length of a rational `CoupledPessimisticBilevel` instance. -/
@[expose] def bitSize (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_c +
    Fintype.card μ_l + 2 +
    ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.f +
    ratMatBitSize P.A + ratMatBitSize P.B + ratVecBitSize P.a +
    ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b
lemma bitSize_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    P.bitSize = Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u + Fintype.card μ_c +
      Fintype.card μ_l + 2 +
      ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.f +
      ratMatBitSize P.A + ratMatBitSize P.B + ratVecBitSize P.a +
      ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b := rfl
lemma two_le_bitSize (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : 2 ≤ P.bitSize := by
  rw [bitSize_def]; omega
lemma card_le_bitSize (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    Fintype.card ι_x ≤ P.bitSize ∧ Fintype.card ι_y ≤ P.bitSize ∧
      Fintype.card μ_u ≤ P.bitSize ∧ Fintype.card μ_c ≤ P.bitSize ∧
      Fintype.card μ_l ≤ P.bitSize := by rw [bitSize_def]; omega
end RatAPI

section StandingAssumptions
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
/-- Standing assumptions (i)–(iii) for a rational `CoupledPessimisticBilevel` problem. -/
@[expose] def SatisfiesStandingAssumptions
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : Prop :=
  (∀ x ∈ P.toReal.upperSet,
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
  P.toReal.upperSet.Nonempty ∧ BddBelow ((P.toReal.c ⬝ᵥ ·) '' P.toReal.upperSet)
lemma satisfiesStandingAssumptions_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    P.SatisfiesStandingAssumptions =
      ((∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧ BddBelow ((P.toReal.c ⬝ᵥ ·) '' P.toReal.upperSet)) := rfl
@[simp, grind =] lemma satisfiesStandingAssumptions_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} : P.SatisfiesStandingAssumptions ↔
      (∀ x ∈ P.toReal.upperSet,
        (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x)) ∧
      P.toReal.upperSet.Nonempty ∧ BddBelow ((P.toReal.c ⬝ᵥ ·) '' P.toReal.upperSet) := Iff.rfl
lemma SatisfiesStandingAssumptions.lowerFeasible_nonempty_isCompact
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions)
    {x : ι_x → ℝ} (hx : x ∈ P.toReal.upperSet) :
    (P.toReal.lowerFeasible x).Nonempty ∧ IsCompact (P.toReal.lowerFeasible x) := hP.1 x hx
lemma SatisfiesStandingAssumptions.upperSet_nonempty
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.upperSet.Nonempty := hP.2.1
lemma SatisfiesStandingAssumptions.bddBelow_objective
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    BddBelow ((P.toReal.c ⬝ᵥ ·) '' P.toReal.upperSet) := hP.2.2
end StandingAssumptions
end CoupledPessimisticBilevel

end Papers.arxiv_2503_01563

end
