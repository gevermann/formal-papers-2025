module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.LittleLipschitzSpace
public import PaperLib.Analysis.SequenceSpace.WeightedC0
public import TauCeti.Analysis.Normed.Lp.Dual

/-!
# The Plus Norm on Lipschitz Spaces and Little Lipschitz Duality

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 2, lines 208–215 and 286).

## Main declarations

- `Papers.arxiv_2505_02397.lipPlusNorm`: the original sum norm on
  `LipschitzSpace hG o`, with equivalence bounds `‖f‖ ≤ lipPlusNorm f ≤ 2 * ‖f‖` and norm laws.
- `Papers.arxiv_2505_02397.LipschitzPlusSpace` and
  `Papers.arxiv_2505_02397.LittleLipschitzPlusSpace`: Banach spaces endowed with `lipPlusNorm`,
  topologically isomorphic to `LipschitzSpace hG o` and `LittleLipschitzSpace hG o` via
  `toLipEquiv` and `toLittleEquiv`, with closed isometric embedding `toLipPlus`.
- `Papers.arxiv_2505_02397.littleLipschitzStrongDualEquiv`,
  `Papers.arxiv_2505_02397.weightedLpOneConstEquivLp`,
  `Papers.arxiv_2505_02397.littleLipschitzStrongDualEquivLp`,
  `Papers.arxiv_2505_02397.lipschitzEquivStrongDualLpOne`, and
  `Papers.arxiv_2505_02397.lipschitzEquivBidualLittle`: isometric identification of
  `StrongDual ℂ (LittleLipschitzSpace hG o)` with `ℓ¹(V, ℂ)` and of `LipschitzSpace hG o` as its
  dual/bidual (`[CoMar2017, Proposition 4.2]`).

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 2 (`\label{Sec_2:preliminar}`, lines 208–215).
- Section 2 (line 286, `[CoEas2010]` and `[CoMar2017, Proposition 4.2]`).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter SimpleGraph Topology
open scoped ENNReal ZeroAtInfty BigOperators

private lemma completeSpace_of_continuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (e : E ≃L[ℂ] F) : CompleteSpace E :=
  ({ toEquiv := e.toEquiv
     uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
     uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous } :
    E ≃ᵤ F).completeSpace_iff.mpr inferInstance

section LipPlusNorm

variable {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}

/-- The original sum norm on `LipschitzSpace hG o`:
`‖f‖_+ = ‖f o‖ + ⨆ v ≠ o, ‖f v - f v⁻‖`. -/
def lipPlusNorm (f : LipschitzSpace hG o) : ℝ :=
  ‖f o‖ + ⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖

theorem lipPlusNorm_def (f : LipschitzSpace hG o) :
    lipPlusNorm f = ‖f o‖ + ⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖ := rfl

theorem lipPlusNorm_nonneg (f : LipschitzSpace hG o) : 0 ≤ lipPlusNorm f :=
  add_nonneg (norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)

/-- Lower norm equivalence bound: `‖f‖ ≤ lipPlusNorm f`. -/
theorem norm_le_lipPlusNorm (f : LipschitzSpace hG o) : ‖f‖ ≤ lipPlusNorm f := by
  rw [LipschitzSpace.norm_def, lipPlusNorm_def]
  exact max_le (le_add_of_nonneg_right (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

/-- Upper norm equivalence bound: `lipPlusNorm f ≤ 2 * ‖f‖`. -/
theorem lipPlusNorm_le_two_mul_norm (f : LipschitzSpace hG o) : lipPlusNorm f ≤ 2 * ‖f‖ := by
  rw [LipschitzSpace.norm_def, lipPlusNorm_def]
  linarith [le_max_left ‖f o‖ (⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖),
    le_max_right ‖f o‖ (⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖)]

theorem lipPlusNorm_zero : lipPlusNorm (0 : LipschitzSpace hG o) = 0 := by simp [lipPlusNorm_def]

theorem lipPlusNorm_neg (f : LipschitzSpace hG o) : lipPlusNorm (-f) = lipPlusNorm f := by
  simp only [lipPlusNorm_def, LipschitzSpace.neg_apply, norm_neg]
  exact congrArg _ (iSup_congr fun v ↦ by rw [neg_sub_neg, norm_sub_rev])

theorem lipPlusNorm_add_le (f g : LipschitzSpace hG o) :
    lipPlusNorm (f + g) ≤ lipPlusNorm f + lipPlusNorm g := by
  simp only [lipPlusNorm_def, LipschitzSpace.add_apply]
  have hroot : ‖f o + g o‖ ≤ ‖f o‖ + ‖g o‖ := norm_add_le _ _
  have hsup : (⨆ v : {v : V // v ≠ o},
      ‖(f v.1 + g v.1) - (f (hG.treeParent o v.1) + g (hG.treeParent o v.1))‖) ≤
      (⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖) +
        (⨆ v : {v : V // v ≠ o}, ‖g v.1 - g (hG.treeParent o v.1)‖) := by
    refine Real.iSup_le (fun v ↦ ?_) (add_nonneg
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    calc ‖(f v.1 + g v.1) - (f (hG.treeParent o v.1) + g (hG.treeParent o v.1))‖
        = ‖(f v.1 - f (hG.treeParent o v.1)) + (g v.1 - g (hG.treeParent o v.1))‖ := by ring_nf
      _ ≤ ‖f v.1 - f (hG.treeParent o v.1)‖ + ‖g v.1 - g (hG.treeParent o v.1)‖ :=
          norm_add_le _ _
      _ ≤ _ := add_le_add (le_ciSup f.bddAbove_diff' v) (le_ciSup g.bddAbove_diff' v)
  linarith

theorem lipPlusNorm_smul (c : ℂ) (f : LipschitzSpace hG o) :
    lipPlusNorm (c • f) = ‖c‖ * lipPlusNorm f := by
  simp only [lipPlusNorm_def, LipschitzSpace.smul_apply, smul_eq_mul]
  have hterm : (fun v : {v : V // v ≠ o} ↦ ‖c * f v.1 - c * f (hG.treeParent o v.1)‖) =
      fun v : {v : V // v ≠ o} ↦ ‖c‖ * ‖f v.1 - f (hG.treeParent o v.1)‖ := by
    ext v; rw [← mul_sub, norm_mul]
  rw [norm_mul, hterm, ← Real.mul_iSup_of_nonneg (norm_nonneg c), mul_add]

theorem lipPlusNorm_eq_zero_iff (f : LipschitzSpace hG o) : lipPlusNorm f = 0 ↔ f = 0 :=
  ⟨fun hf ↦ norm_eq_zero.mp (le_antisymm ((norm_le_lipPlusNorm f).trans_eq hf) (norm_nonneg f)),
    by rintro rfl; exact lipPlusNorm_zero⟩

theorem norm_root_le_lipPlusNorm (f : LipschitzSpace hG o) : ‖f o‖ ≤ lipPlusNorm f :=
  (f.norm_root_le).trans (norm_le_lipPlusNorm f)

theorem norm_diff_parent_le_lipPlusNorm (f : LipschitzSpace hG o) {v : V} (hv : v ≠ o) :
    ‖f v - f (hG.treeParent o v)‖ ≤ lipPlusNorm f :=
  (f.norm_diff_parent_le hv).trans (norm_le_lipPlusNorm f)

end LipPlusNorm

section LipschitzPlusSpaceDef

variable {V : Type*} {G : SimpleGraph V}

/-- The Lipschitz space $\mathcal{L}(T)$ endowed with the original sum norm
`‖f‖ = ‖f o‖ + ⨆ v ≠ o, ‖f v - f v⁻‖`. -/
structure LipschitzPlusSpace (hG : G.IsTree) (o : V) : Type _ where
  /-- Underlying element of `LipschitzSpace hG o`. -/
  toLip : LipschitzSpace hG o

namespace LipschitzPlusSpace

variable {hG : G.IsTree} {o : V}

instance instFunLike : FunLike (LipschitzPlusSpace hG o) V ℂ where
  coe f := f.toLip
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : LipschitzPlusSpace hG o} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

theorem toLip_injective : Function.Injective (toLip (hG := hG) (o := o)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v

@[simp] theorem toLip_apply (f : LipschitzPlusSpace hG o) (v : V) : f.toLip v = f v := rfl

instance instAddCommGroup : AddCommGroup (LipschitzPlusSpace hG o) where
  zero := ⟨0⟩
  add f g := ⟨f.toLip + g.toLip⟩
  neg f := ⟨-f.toLip⟩
  sub f g := ⟨f.toLip - g.toLip⟩
  nsmul n f := ⟨n • f.toLip⟩
  zsmul n f := ⟨n • f.toLip⟩
  add_assoc f g h := congrArg LipschitzPlusSpace.mk (add_assoc f.toLip g.toLip h.toLip)
  zero_add f := congrArg LipschitzPlusSpace.mk (zero_add f.toLip)
  add_zero f := congrArg LipschitzPlusSpace.mk (add_zero f.toLip)
  nsmul_zero f := congrArg LipschitzPlusSpace.mk (zero_nsmul f.toLip)
  nsmul_succ n f := congrArg LipschitzPlusSpace.mk (succ_nsmul f.toLip n)
  zsmul_zero' f := congrArg LipschitzPlusSpace.mk (zero_zsmul f.toLip)
  zsmul_succ' n f := ext fun v ↦ by
    change (((n + 1 : ℕ) : ℤ) • f.toLip v) = (n : ℤ) • f.toLip v + f.toLip v
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun v ↦ by
    change (Int.negSucc n • f.toLip v) = -((n.succ : ℤ) • f.toLip v)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := congrArg LipschitzPlusSpace.mk (neg_add_cancel f.toLip)
  add_comm f g := congrArg LipschitzPlusSpace.mk (add_comm f.toLip g.toLip)
  sub_eq_add_neg f g := congrArg LipschitzPlusSpace.mk (sub_eq_add_neg f.toLip g.toLip)

instance instNorm : Norm (LipschitzPlusSpace hG o) where norm f := lipPlusNorm f.toLip

instance instNormedAddCommGroup : NormedAddCommGroup (LipschitzPlusSpace hG o) where
  dist f g := lipPlusNorm (f.toLip - g.toLip)
  edist f g := ENNReal.ofReal (lipPlusNorm (f.toLip - g.toLip))
  dist_self f := by simp [lipPlusNorm_zero]
  dist_comm f g := by rw [← neg_sub, lipPlusNorm_neg]
  dist_triangle f g h := by
    calc lipPlusNorm (f.toLip - h.toLip)
        = lipPlusNorm ((f.toLip - g.toLip) + (g.toLip - h.toLip)) := by rw [sub_add_sub_cancel]
      _ ≤ lipPlusNorm (f.toLip - g.toLip) + lipPlusNorm (g.toLip - h.toLip) :=
          lipPlusNorm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {f g} h := toLip_injective (sub_eq_zero.mp ((lipPlusNorm_eq_zero_iff _).mp h))
  dist_eq f g := by
    change lipPlusNorm (f.toLip - g.toLip) = lipPlusNorm (-f.toLip + g.toLip)
    rw [← lipPlusNorm_neg, neg_sub, sub_eq_neg_add]

instance instModule : Module ℂ (LipschitzPlusSpace hG o) where
  smul c f := ⟨c • f.toLip⟩
  one_smul f := congrArg LipschitzPlusSpace.mk (one_smul ℂ f.toLip)
  mul_smul a b f := congrArg LipschitzPlusSpace.mk (mul_smul a b f.toLip)
  smul_zero a := congrArg LipschitzPlusSpace.mk (smul_zero a)
  smul_add a f g := congrArg LipschitzPlusSpace.mk (smul_add a f.toLip g.toLip)
  add_smul a b f := congrArg LipschitzPlusSpace.mk (add_smul a b f.toLip)
  zero_smul f := congrArg LipschitzPlusSpace.mk (zero_smul ℂ f.toLip)

instance instNormedSpace : NormedSpace ℂ (LipschitzPlusSpace hG o) where
  norm_smul_le c f := (lipPlusNorm_smul c f.toLip).le

@[simp] theorem coe_zero : ⇑(0 : LipschitzPlusSpace hG o) = 0 := rfl
@[simp] theorem coe_add (f g : LipschitzPlusSpace hG o) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : LipschitzPlusSpace hG o) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : LipschitzPlusSpace hG o) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℂ) (f : LipschitzPlusSpace hG o) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem coe_sum {κ : Type*} (s : Finset κ) (F : κ → LipschitzPlusSpace hG o) :
    ⇑(∑ k ∈ s, F k) = ∑ k ∈ s, ⇑(F k) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    LipschitzPlusSpace hG o →+ (V → ℂ)) F s

@[simp] theorem zero_apply (v : V) : (0 : LipschitzPlusSpace hG o) v = 0 := rfl
@[simp] theorem add_apply (f g : LipschitzPlusSpace hG o) (v : V) : (f + g) v = f v + g v := rfl
@[simp] theorem neg_apply (f : LipschitzPlusSpace hG o) (v : V) : (-f) v = -f v := rfl
@[simp] theorem sub_apply (f g : LipschitzPlusSpace hG o) (v : V) : (f - g) v = f v - g v := rfl
@[simp] theorem smul_apply (c : ℂ) (f : LipschitzPlusSpace hG o) (v : V) :
    (c • f) v = c • f v := rfl
@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → LipschitzPlusSpace hG o) (v : V) :
    (∑ k ∈ s, F k) v = ∑ k ∈ s, F k v := by simp [coe_sum]

theorem norm_def (f : LipschitzPlusSpace hG o) : ‖f‖ = lipPlusNorm f.toLip := rfl

theorem norm_eq_add_iSup (f : LipschitzPlusSpace hG o) :
    ‖f‖ = ‖f o‖ + ⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖ := rfl

/-- Canonical topological linear isomorphism
`(\mathcal{L}(T), \|\cdot\|) \simeq_L (\mathcal{L}(T), \|\cdot\|_{\mathcal{L}})`. -/
def toLipEquiv (hG : G.IsTree) (o : V) :
    LipschitzPlusSpace hG o ≃L[ℂ] LipschitzSpace hG o where
  toFun := toLip
  invFun := LipschitzPlusSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (({ toFun := toLip, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      LipschitzPlusSpace hG o →ₗ[ℂ] LipschitzSpace hG o).mkContinuous 1 fun f ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_def]
        exact norm_le_lipPlusNorm f.toLip).continuous
  continuous_invFun :=
    (({ toFun := LipschitzPlusSpace.mk, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } :
      LipschitzSpace hG o →ₗ[ℂ] LipschitzPlusSpace hG o).mkContinuous 2
      lipPlusNorm_le_two_mul_norm).continuous

@[simp] theorem toLipEquiv_apply (f : LipschitzPlusSpace hG o) : toLipEquiv hG o f = f.toLip := rfl

@[simp] theorem toLipEquiv_symm_apply (f : LipschitzSpace hG o) (v : V) :
    (toLipEquiv hG o).symm f v = f v := rfl

theorem norm_toLipEquiv_le (f : LipschitzPlusSpace hG o) : ‖toLipEquiv hG o f‖ ≤ ‖f‖ :=
  norm_le_lipPlusNorm f.toLip

theorem norm_le_two_mul_norm_toLipEquiv (f : LipschitzPlusSpace hG o) :
    ‖f‖ ≤ 2 * ‖toLipEquiv hG o f‖ :=
  lipPlusNorm_le_two_mul_norm f.toLip

instance instCompleteSpace : CompleteSpace (LipschitzPlusSpace hG o) :=
  completeSpace_of_continuousLinearEquiv (toLipEquiv hG o)

end LipschitzPlusSpace

end LipschitzPlusSpaceDef

section LittleLipschitzPlusSpaceDef

variable {V : Type*} {G : SimpleGraph V}

/-- The little Lipschitz space $\mathcal{L}_0(T)$ endowed with the original sum norm
`‖f‖ = ‖f o‖ + ⨆ v ≠ o, ‖f v - f v⁻‖`. -/
structure LittleLipschitzPlusSpace (hG : G.IsTree) (o : V) : Type _ where
  /-- Underlying element of `LittleLipschitzSpace hG o`. -/
  toLittle : LittleLipschitzSpace hG o

namespace LittleLipschitzPlusSpace

variable {hG : G.IsTree} {o : V}

instance instFunLike : FunLike (LittleLipschitzPlusSpace hG o) V ℂ where
  coe f := f.toLittle
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : LittleLipschitzPlusSpace hG o} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

theorem toLittle_injective : Function.Injective (toLittle (hG := hG) (o := o)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v

@[simp]
theorem toLittle_apply (f : LittleLipschitzPlusSpace hG o) (v : V) : f.toLittle v = f v := rfl

instance instAddCommGroup : AddCommGroup (LittleLipschitzPlusSpace hG o) where
  zero := ⟨0⟩
  add f g := ⟨f.toLittle + g.toLittle⟩
  neg f := ⟨-f.toLittle⟩
  sub f g := ⟨f.toLittle - g.toLittle⟩
  nsmul n f := ⟨n • f.toLittle⟩
  zsmul n f := ⟨n • f.toLittle⟩
  add_assoc f g h :=
    congrArg LittleLipschitzPlusSpace.mk (add_assoc f.toLittle g.toLittle h.toLittle)
  zero_add f := congrArg LittleLipschitzPlusSpace.mk (zero_add f.toLittle)
  add_zero f := congrArg LittleLipschitzPlusSpace.mk (add_zero f.toLittle)
  nsmul_zero f := congrArg LittleLipschitzPlusSpace.mk (zero_nsmul f.toLittle)
  nsmul_succ n f := congrArg LittleLipschitzPlusSpace.mk (succ_nsmul f.toLittle n)
  zsmul_zero' f := congrArg LittleLipschitzPlusSpace.mk (zero_zsmul f.toLittle)
  zsmul_succ' n f := ext fun v ↦ by
    change (((n + 1 : ℕ) : ℤ) • f.toLittle v) = (n : ℤ) • f.toLittle v + f.toLittle v
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun v ↦ by
    change (Int.negSucc n • f.toLittle v) = -((n.succ : ℤ) • f.toLittle v)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := congrArg LittleLipschitzPlusSpace.mk (neg_add_cancel f.toLittle)
  add_comm f g := congrArg LittleLipschitzPlusSpace.mk (add_comm f.toLittle g.toLittle)
  sub_eq_add_neg f g := congrArg LittleLipschitzPlusSpace.mk (sub_eq_add_neg f.toLittle g.toLittle)

instance instNorm : Norm (LittleLipschitzPlusSpace hG o) where
  norm f := lipPlusNorm f.toLittle.toLipFun

instance instNormedAddCommGroup : NormedAddCommGroup (LittleLipschitzPlusSpace hG o) where
  dist f g := lipPlusNorm (f.toLittle.toLipFun - g.toLittle.toLipFun)
  edist f g := ENNReal.ofReal (lipPlusNorm (f.toLittle.toLipFun - g.toLittle.toLipFun))
  dist_self f := by simp [lipPlusNorm_zero]
  dist_comm f g := by rw [← neg_sub, lipPlusNorm_neg]
  dist_triangle f g h := by
    calc lipPlusNorm (f.toLittle.toLipFun - h.toLittle.toLipFun)
        = lipPlusNorm ((f.toLittle.toLipFun - g.toLittle.toLipFun) +
            (g.toLittle.toLipFun - h.toLittle.toLipFun)) := by rw [sub_add_sub_cancel]
      _ ≤ lipPlusNorm (f.toLittle.toLipFun - g.toLittle.toLipFun) +
            lipPlusNorm (g.toLittle.toLipFun - h.toLittle.toLipFun) := lipPlusNorm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {f g} h := toLittle_injective <|
    LittleLipschitzSpace.toLipFun_injective <| sub_eq_zero.mp ((lipPlusNorm_eq_zero_iff _).mp h)
  dist_eq f g := by
    change lipPlusNorm (f.toLittle.toLipFun - g.toLittle.toLipFun) =
      lipPlusNorm ((-f + g).toLittle.toLipFun)
    have hfg : (-f + g).toLittle.toLipFun = -(f.toLittle.toLipFun - g.toLittle.toLipFun) :=
      LipschitzSpace.ext fun v ↦ by
        change (-f.toLittle + g.toLittle) v = -(f.toLittle v - g.toLittle v)
        simp only [LittleLipschitzSpace.add_apply, LittleLipschitzSpace.neg_apply]; ring
    rw [hfg, lipPlusNorm_neg]

instance instModule : Module ℂ (LittleLipschitzPlusSpace hG o) where
  smul c f := ⟨c • f.toLittle⟩
  one_smul f := congrArg LittleLipschitzPlusSpace.mk (one_smul ℂ f.toLittle)
  mul_smul a b f := congrArg LittleLipschitzPlusSpace.mk (mul_smul a b f.toLittle)
  smul_zero a := congrArg LittleLipschitzPlusSpace.mk (smul_zero a)
  smul_add a f g := congrArg LittleLipschitzPlusSpace.mk (smul_add a f.toLittle g.toLittle)
  add_smul a b f := congrArg LittleLipschitzPlusSpace.mk (add_smul a b f.toLittle)
  zero_smul f := congrArg LittleLipschitzPlusSpace.mk (zero_smul ℂ f.toLittle)

instance instNormedSpace : NormedSpace ℂ (LittleLipschitzPlusSpace hG o) where
  norm_smul_le c f := by
    change lipPlusNorm ((c • f.toLittle).toLipFun) ≤ ‖c‖ * lipPlusNorm f.toLittle.toLipFun
    have hcf : (c • f.toLittle).toLipFun = c • f.toLittle.toLipFun :=
      LipschitzSpace.ext fun _ ↦ rfl
    rw [hcf, lipPlusNorm_smul]

@[simp] theorem coe_zero : ⇑(0 : LittleLipschitzPlusSpace hG o) = 0 := rfl
@[simp] theorem coe_add (f g : LittleLipschitzPlusSpace hG o) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : LittleLipschitzPlusSpace hG o) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : LittleLipschitzPlusSpace hG o) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℂ) (f : LittleLipschitzPlusSpace hG o) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem coe_sum {κ : Type*} (s : Finset κ) (F : κ → LittleLipschitzPlusSpace hG o) :
    ⇑(∑ k ∈ s, F k) = ∑ k ∈ s, ⇑(F k) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    LittleLipschitzPlusSpace hG o →+ (V → ℂ)) F s

@[simp] theorem zero_apply (v : V) : (0 : LittleLipschitzPlusSpace hG o) v = 0 := rfl
@[simp] theorem add_apply (f g : LittleLipschitzPlusSpace hG o) (v : V) :
    (f + g) v = f v + g v := rfl
@[simp] theorem neg_apply (f : LittleLipschitzPlusSpace hG o) (v : V) : (-f) v = -f v := rfl
@[simp] theorem sub_apply (f g : LittleLipschitzPlusSpace hG o) (v : V) :
    (f - g) v = f v - g v := rfl
@[simp] theorem smul_apply (c : ℂ) (f : LittleLipschitzPlusSpace hG o) (v : V) :
    (c • f) v = c • f v := rfl
@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → LittleLipschitzPlusSpace hG o)
    (v : V) : (∑ k ∈ s, F k) v = ∑ k ∈ s, F k v := by simp [coe_sum]

theorem norm_def (f : LittleLipschitzPlusSpace hG o) :
    ‖f‖ = lipPlusNorm f.toLittle.toLipFun := rfl

theorem norm_eq_add_iSup (f : LittleLipschitzPlusSpace hG o) :
    ‖f‖ = ‖f o‖ + ⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖ := rfl

/-- Canonical topological linear isomorphism
`(\mathcal{L}_0(T), \|\cdot\|) \simeq_L (\mathcal{L}_0(T), \|\cdot\|_{\mathcal{L}})`. -/
def toLittleEquiv (hG : G.IsTree) (o : V) :
    LittleLipschitzPlusSpace hG o ≃L[ℂ] LittleLipschitzSpace hG o where
  toFun := toLittle
  invFun := LittleLipschitzPlusSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (({ toFun := toLittle, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      LittleLipschitzPlusSpace hG o →ₗ[ℂ] LittleLipschitzSpace hG o).mkContinuous 1 fun f ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_def]
        exact norm_le_lipPlusNorm f.toLittle.toLipFun).continuous
  continuous_invFun :=
    (({ toFun := LittleLipschitzPlusSpace.mk, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } :
      LittleLipschitzSpace hG o →ₗ[ℂ] LittleLipschitzPlusSpace hG o).mkContinuous 2 fun f ↦
        lipPlusNorm_le_two_mul_norm f.toLipFun).continuous

@[simp] theorem toLittleEquiv_apply (f : LittleLipschitzPlusSpace hG o) :
    toLittleEquiv hG o f = f.toLittle := rfl

@[simp] theorem toLittleEquiv_symm_apply (f : LittleLipschitzSpace hG o) (v : V) :
    (toLittleEquiv hG o).symm f v = f v := rfl

theorem norm_toLittleEquiv_le (f : LittleLipschitzPlusSpace hG o) :
    ‖toLittleEquiv hG o f‖ ≤ ‖f‖ :=
  norm_le_lipPlusNorm f.toLittle.toLipFun

theorem norm_le_two_mul_norm_toLittleEquiv (f : LittleLipschitzPlusSpace hG o) :
    ‖f‖ ≤ 2 * ‖toLittleEquiv hG o f‖ :=
  lipPlusNorm_le_two_mul_norm f.toLittle.toLipFun

/-- Canonical linear isometric embedding
`(\mathcal{L}_0(T), \|\cdot\|) \hookrightarrow (\mathcal{L}(T), \|\cdot\|)`. -/
def toLipPlus (hG : G.IsTree) (o : V) :
    LittleLipschitzPlusSpace hG o →ₗᵢ[ℂ] LipschitzPlusSpace hG o where
  toFun f := ⟨f.toLittle.toLipFun⟩
  map_add' _ _ := LipschitzPlusSpace.ext fun _ ↦ rfl
  map_smul' _ _ := LipschitzPlusSpace.ext fun _ ↦ rfl
  norm_map' _ := rfl

@[simp] theorem toLipPlus_apply (f : LittleLipschitzPlusSpace hG o) (v : V) :
    toLipPlus hG o f v = f v := rfl

/-- `(\mathcal{L}_0(T), \|\cdot\|)` is closed in `(\mathcal{L}(T), \|\cdot\|)` (`[CoEas2010]`). -/
theorem isClosed_range_toLipPlus (hG : G.IsTree) (o : V) :
    IsClosed (Set.range (toLipPlus hG o)) := by
  have hpre : Set.range (toLipPlus hG o) =
      (LipschitzPlusSpace.toLipEquiv hG o) ⁻¹'
        (LittleLipschitzSpace.littleLipschitzSubmodule hG o : Set (LipschitzSpace hG o)) := by
    ext f
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.toLittle.tendsto_diff', fun hf ↦
      ⟨⟨⟨f.toLip.toFun, f.toLip.bddAbove_diff', hf⟩⟩, LipschitzPlusSpace.ext fun _ ↦ rfl⟩⟩
  rw [hpre]
  exact (LittleLipschitzSpace.isClosed_littleLipschitzSubmodule hG o).preimage
    (LipschitzPlusSpace.toLipEquiv hG o).continuous

instance instCompleteSpace : CompleteSpace (LittleLipschitzPlusSpace hG o) :=
  completeSpace_of_continuousLinearEquiv (toLittleEquiv hG o)

/-- Separability of `LittleLipschitzPlusSpace hG o` for any locally finite rooted tree `(G, o)`
(`[CoEas2010]`). -/
theorem separableSpace_littleLipschitzPlusSpace [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    TopologicalSpace.SeparableSpace (LittleLipschitzPlusSpace hG o) := by
  have _ : TopologicalSpace.SeparableSpace (LittleLipschitzSpace hG o) :=
    LittleLipschitzSpace.separableSpace_littleLipschitzSpace hG o
  let e := (toLittleEquiv hG o).symm
  exact e.surjective.denseRange.separableSpace e.continuous

end LittleLipschitzPlusSpace

end LittleLipschitzPlusSpaceDef

section Duality

variable {V : Type*} {G : SimpleGraph V}

/-- Pullback linear isometric equivalence on strong duals induced by a `LinearIsometryEquiv`. -/
def strongDualCongr {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) : StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 E where
  toFun Λ := Λ.comp e.toLinearIsometry.toContinuousLinearMap
  invFun Φ := Φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv Λ := by ext x; simp
  right_inv Φ := by ext y; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' Λ := by
    let Ψ : StrongDual 𝕜 E := Λ.comp e.toLinearIsometry.toContinuousLinearMap
    change ‖Ψ‖ = ‖Λ‖
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound Ψ (norm_nonneg Λ) fun x ↦ by
        simpa [Ψ, e.norm_map] using Λ.le_opNorm (e x))
      (ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg Ψ) fun y ↦ by
        simpa [Ψ, e.symm.norm_map] using Ψ.le_opNorm (e.symm y))

/-- Isometric isomorphism between `SequenceSpace.WeightedLp 1 (fun _ : V ↦ (1 : ℝ)⁻¹)` and
unweighted `lp (fun _ : V ↦ ℂ) 1`. -/
def weightedLpOneConstEquivLp (V : Type*) :
    SequenceSpace.WeightedLp 1 (fun _ : V ↦ (1 : ℝ)⁻¹)
        (SequenceSpace.WeightedC0.invPos fun _ ↦ zero_lt_one) ℂ ≃ₗᵢ[ℂ]
      lp (fun _ : V ↦ ℂ) 1 where
  toFun a := ⟨⇑a, (memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_one, Real.rpow_one, inv_one, one_mul] using
      SequenceSpace.WeightedLp.summable_mul_norm_one a)⟩
  invFun b := SequenceSpace.WeightedLp.ofSummableOne (⇑b) (by
    have hb := (memℓp_gen_iff (by norm_num)).mp (lp.memℓp b)
    simpa only [ENNReal.toReal_one, Real.rpow_one, inv_one, one_mul] using hb)
  left_inv _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  right_inv _ := lp.ext rfl
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' a := by
    change ‖(⟨⇑a, _⟩ : lp (fun _ : V ↦ ℂ) 1)‖ = ‖a‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
    simp

@[simp] theorem weightedLpOneConstEquivLp_apply
    (a : SequenceSpace.WeightedLp 1 (fun _ : V ↦ (1 : ℝ)⁻¹)
      (SequenceSpace.WeightedC0.invPos fun _ ↦ zero_lt_one) ℂ) (v : V) :
    weightedLpOneConstEquivLp V a v = a v := rfl

@[simp] theorem weightedLpOneConstEquivLp_symm_apply (b : lp (fun _ : V ↦ ℂ) 1) (v : V) :
    (weightedLpOneConstEquivLp V).symm b v = b v := rfl

/-- Canonical linear isometric isomorphism
`LittleLipschitzSpace hG o ≃ₗᵢ[ℂ] SequenceSpace.WeightedC0 (fun _ : V ↦ (1 : ℝ)) ... ℂ`. -/
def littleLipschitzEquivWeightedC0 [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    LittleLipschitzSpace hG o ≃ₗᵢ[ℂ]
      SequenceSpace.WeightedC0 (fun _ : V ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ℂ :=
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  (LittleLipschitzSpace.littleLipschitzEquivC0 hG o).trans
    (SequenceSpace.WeightedC0.toC0Equiv (hw := fun _ ↦ zero_lt_one) ℂ).symm

@[simp] theorem littleLipschitzEquivWeightedC0_apply [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (f : LittleLipschitzSpace hG o) (v : V) :
    littleLipschitzEquivWeightedC0 hG o f v = diffMap hG o f v := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  simp [littleLipschitzEquivWeightedC0]

@[simp] theorem littleLipschitzEquivWeightedC0_symm_single_apply [G.LocallyFinite] [DecidableEq V]
    {hG : G.IsTree} {o : V} (w v : V) :
    ((littleLipschitzEquivWeightedC0 hG o).symm (SequenceSpace.WeightedC0.single w 1)) v =
      Set.indicator (hG.sector o w) (fun _ ↦ (1 : ℂ)) v := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have hsymm :
      (littleLipschitzEquivWeightedC0 hG o).symm (SequenceSpace.WeightedC0.single w 1) =
        (LittleLipschitzSpace.littleLipschitzEquivC0 hG o).symm
          (ZeroAtInftyContinuousMap.single w 1) := by
    simp [littleLipschitzEquivWeightedC0]
  rw [hsymm, LittleLipschitzSpace.littleLipschitzEquivC0_symm_apply]
  simp only [ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq']
  by_cases hv : v ∈ hG.sector o w
  · rw [ite_eq_left (hG.mem_ancestorFinset_iff.mpr ((hG.mem_sector_iff).mp hv)),
      Set.indicator_of_mem hv]
  · rw [ite_eq_right fun h ↦ hv ((hG.mem_sector_iff).mpr (hG.mem_ancestorFinset_iff.mp h)),
      Set.indicator_of_notMem hv]

/-- Isometric identification of the strong dual of `LittleLipschitzSpace hG o` with weighted `ℓ¹`
(`Section 2, line 286`, `[CoMar2017, Proposition 4.2]`). -/
def littleLipschitzStrongDualEquiv [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    SequenceSpace.WeightedLp 1 (fun _ : V ↦ (1 : ℝ)⁻¹)
        (SequenceSpace.WeightedC0.invPos fun _ ↦ zero_lt_one) ℂ ≃ₗᵢ[ℂ]
      StrongDual ℂ (LittleLipschitzSpace hG o) :=
  (SequenceSpace.WeightedC0.dualEquiv (w := fun _ : V ↦ (1 : ℝ)) fun _ ↦ zero_lt_one).trans
    (strongDualCongr (littleLipschitzEquivWeightedC0 hG o))

/-- Pairing formula for `littleLipschitzStrongDualEquiv` (`[CoMar2017, Proposition 4.2]`):
`(littleLipschitzStrongDualEquiv hG o a) f = ∑' v : V, a v * diffMap hG o f v`. -/
@[simp] theorem littleLipschitzStrongDualEquiv_apply [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (a : SequenceSpace.WeightedLp 1 (fun _ : V ↦ (1 : ℝ)⁻¹)
      (SequenceSpace.WeightedC0.invPos fun _ ↦ zero_lt_one) ℂ)
    (f : LittleLipschitzSpace hG o) :
    (littleLipschitzStrongDualEquiv hG o a) f = ∑' v : V, a v * diffMap hG o f v := by
  have h := SequenceSpace.WeightedC0.dualEquiv_apply
    (w := fun _ : V ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) a (littleLipschitzEquivWeightedC0 hG o f)
  change SequenceSpace.WeightedC0.dualEquiv (w := fun _ : V ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    a (littleLipschitzEquivWeightedC0 hG o f) = _
  rw [h]
  exact tsum_congr fun v ↦ by rw [littleLipschitzEquivWeightedC0_apply]

/-- Unweighted `ℓ¹` isometric identification
`lp (fun _ : V ↦ ℂ) 1 ≃ₗᵢ[ℂ] StrongDual ℂ (LittleLipschitzSpace hG o)`. -/
def littleLipschitzStrongDualEquivLp [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    lp (fun _ : V ↦ ℂ) 1 ≃ₗᵢ[ℂ] StrongDual ℂ (LittleLipschitzSpace hG o) :=
  (weightedLpOneConstEquivLp V).symm.trans (littleLipschitzStrongDualEquiv hG o)

@[simp] theorem littleLipschitzStrongDualEquivLp_apply [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (a : lp (fun _ : V ↦ ℂ) 1) (f : LittleLipschitzSpace hG o) :
    (littleLipschitzStrongDualEquivLp hG o a) f = ∑' v : V, a v * diffMap hG o f v := by
  simp [littleLipschitzStrongDualEquivLp]

theorem littleLipschitzStrongDualEquiv_symm_apply [G.LocallyFinite] [DecidableEq V]
    {hG : G.IsTree} {o : V} (Λ : StrongDual ℂ (LittleLipschitzSpace hG o)) (w : V) :
    (littleLipschitzStrongDualEquiv hG o).symm Λ w =
      Λ ((littleLipschitzEquivWeightedC0 hG o).symm (SequenceSpace.WeightedC0.single w 1)) := by
  change (SequenceSpace.WeightedC0.dualEquiv
    (w := fun _ : V ↦ (1 : ℝ)) fun _ ↦ zero_lt_one).symm
      ((strongDualCongr (littleLipschitzEquivWeightedC0 hG o)).symm Λ) w = _
  rw [SequenceSpace.WeightedC0.dualEquiv_symm_apply]; rfl

/-- Predual identification of `LipschitzSpace hG o` (`Section 2, line 286`,
`[CoMar2017, Proposition 4.2]`): `LipschitzSpace hG o ≃ₗᵢ[ℂ] StrongDual ℂ (lp (fun _ : V ↦ ℂ) 1)`.
-/
def lipschitzEquivStrongDualLpOne (hG : G.IsTree) (o : V) :
    LipschitzSpace hG o ≃ₗᵢ[ℂ] StrongDual ℂ (lp (fun _ : V ↦ ℂ) 1) :=
  (LipschitzSpace.lipschitzEquivLp hG o).trans (lp.dualEquiv ℂ V ∞ 1 ENNReal.one_ne_top)

@[simp] theorem lipschitzEquivStrongDualLpOne_apply {hG : G.IsTree} {o : V}
    (f : LipschitzSpace hG o) (a : lp (fun _ : V ↦ ℂ) 1) :
    (lipschitzEquivStrongDualLpOne hG o f) a = ∑' v : V, diffMap hG o f v * a v := by
  change lp.dualEquiv ℂ V ∞ 1 ENNReal.one_ne_top (LipschitzSpace.lipschitzEquivLp hG o f) a = _
  rw [lp.dualEquiv_apply]
  exact tsum_congr fun v ↦ by rw [LipschitzSpace.lipschitzEquivLp_apply]

/-- Canonical bidual isometric isomorphism
`LipschitzSpace hG o ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ (LittleLipschitzSpace hG o))`
(`Section 2, line 286`, `[CoMar2017, Proposition 4.2]`). -/
def lipschitzEquivBidualLittle [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    LipschitzSpace hG o ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ (LittleLipschitzSpace hG o)) :=
  (lipschitzEquivStrongDualLpOne hG o).trans
    (strongDualCongr (littleLipschitzStrongDualEquivLp hG o).symm)

@[simp] theorem lipschitzEquivBidualLittle_apply_toLip [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (f : LittleLipschitzSpace hG o) (Λ : StrongDual ℂ (LittleLipschitzSpace hG o)) :
    lipschitzEquivBidualLittle hG o (LittleLipschitzSpace.toLip hG o f) Λ = Λ f := by
  set a : lp (fun _ : V ↦ ℂ) 1 := (littleLipschitzStrongDualEquivLp hG o).symm Λ
  have hΛ : Λ = littleLipschitzStrongDualEquivLp hG o a :=
    ((littleLipschitzStrongDualEquivLp hG o).apply_symm_apply Λ).symm
  change (lipschitzEquivStrongDualLpOne hG o (LittleLipschitzSpace.toLip hG o f)) a = Λ f
  rw [lipschitzEquivStrongDualLpOne_apply, hΛ, littleLipschitzStrongDualEquivLp_apply]
  exact tsum_congr fun v ↦ mul_comm _ _

end Duality

end Papers.arxiv_2505_02397
