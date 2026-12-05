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

public import Papers.arxiv_2505_02397.LipschitzPlusNorm
public import Papers.arxiv_2505_02397.LipschitzBasis
public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import PaperLib.Analysis.SequenceSpace.WeightedC0

/-!
# Weighted Lipschitz Spaces and Sequence-Space Isomorphisms

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 4, lines 747–785):
`WeightedLipschitzSpace` (`X`), `WeightedLittleLipschitzSpace` (`X₀`), sum-norm spaces
`WeightedLipschitzPlusSpace` / `WeightedLittleLipschitzPlusSpace`, isometric isomorphisms onto
`WeightedLp ∞ c hc ℂ`, `WeightedC0 c hc ℂ`, `lp _ ∞`, and `C₀(V, ℂ)`, and basis identities.

## Formalization Notes
None.
-/

public noncomputable section
namespace Papers.arxiv_2505_02397
open Filter SimpleGraph Topology
open scoped ENNReal ZeroAtInfty BigOperators

section WeightedDiffHelpers
variable {V : Type*} {G : SimpleGraph V}
/-- Combined vertex weight taking value `1` at the root `o` and `c v` at `v ≠ o`. -/
def weightedDiffWeight (c : V → ℝ) (o v : V) : ℝ := by
  classical exact if v = o then 1 else c v
@[simp] theorem weightedDiffWeight_root (c : V → ℝ) (o : V) :
    weightedDiffWeight c o o = 1 := by classical simp [weightedDiffWeight]
@[simp] theorem weightedDiffWeight_ne_root (c : V → ℝ) {o v : V} (hv : v ≠ o) :
    weightedDiffWeight c o v = c v := by classical simp [weightedDiffWeight, hv]
theorem weightedDiffWeight_pos {c : V → ℝ} (hc : ∀ v, 0 < c v) (o v : V) :
    0 < weightedDiffWeight c o v := by by_cases hv : v = o <;> simp [hv, hc]
theorem weightedDiffWeight_eq_self {c : V → ℝ} (o : V) (hc₀ : c o = 1) :
    weightedDiffWeight c o = c := by ext v; by_cases hv : v = o <;> simp [hv, hc₀]
private lemma bddAbove_weightedDiffMap_iff (hG : G.IsTree) (o : V) (c : V → ℝ) (f : V → ℂ) :
    BddAbove (Set.range fun v : V ↦ weightedDiffWeight c o v * ‖diffMap hG o f v‖) ↔
      BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
        c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun _ ⟨⟨v, hv⟩, h⟩ ↦ ?_⟩,
    fun ⟨B, hB⟩ ↦ ⟨max ‖f o‖ B, fun _ ⟨v, h⟩ ↦ ?_⟩⟩
  · subst h; dsimp only; rw [← weightedDiffWeight_ne_root c hv, ← diffMap_ne_root hG o f hv]
    exact hB ⟨v, rfl⟩
  · subst h; dsimp only; by_cases hv : v = o
    · subst hv; simp
    · rw [weightedDiffWeight_ne_root c hv, diffMap_ne_root hG o f hv]
      exact le_max_of_le_right (hB ⟨⟨v, hv⟩, rfl⟩)
section WdiffBounds
variable {hG : G.IsTree} {o : V} {c : V → ℝ}
theorem bddAbove_wdiff_of_le_add (hc : ∀ v, 0 < c v) {f g h : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖)) (hg : BddAbove (Set.range fun
      v : {v : V // v ≠ o} ↦ c v.1 * ‖g v.1 - g (hG.treeParent o v.1)‖))
    (hle : ∀ v, ‖h v - h (hG.treeParent o v)‖ ≤ ‖f v - f (hG.treeParent o v)‖ +
      ‖g v - g (hG.treeParent o v)‖) : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      c v.1 * ‖h v.1 - h (hG.treeParent o v.1)‖) := by
  obtain ⟨Bf, hBf⟩ := hf; obtain ⟨Bg, hBg⟩ := hg; refine ⟨Bf + Bg, fun _ ⟨⟨v, hv⟩, h'⟩ ↦ ?_⟩
  subst h'; exact (mul_le_mul_of_nonneg_left (hle v) (hc v).le).trans
    ((mul_add _ _ _).trans_le (add_le_add (hBf ⟨⟨v, hv⟩, rfl⟩) (hBg ⟨⟨v, hv⟩, rfl⟩)))
theorem bddAbove_wdiff_of_le_mul (hc : ∀ v, 0 < c v) {f h : V → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖)) (hle : ∀ v, ‖h v - h (hG.treeParent o v)‖ ≤
      r * ‖f v - f (hG.treeParent o v)‖) : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      c v.1 * ‖h v.1 - h (hG.treeParent o v.1)‖) := by
  obtain ⟨B, hB⟩ := hf; refine ⟨r * B, fun _ ⟨⟨v, hv⟩, h'⟩ ↦ ?_⟩; subst h'
  exact ((mul_le_mul_of_nonneg_left (hle v) (hc v).le).trans_eq (mul_left_comm _ _ _)).trans
    (mul_le_mul_of_nonneg_left (hB ⟨⟨v, hv⟩, rfl⟩) hr)
theorem tendsto_wdiff_of_le_add (hc : ∀ v, 0 < c v) {f g h : V → ℂ}
    (hf : Tendsto (fun v ↦ c v * ‖f v - f (hG.treeParent o v)‖)
      (comap (G.vertexLength o) atTop) (𝓝 0)) (hg : Tendsto (fun v ↦ c v *
      ‖g v - g (hG.treeParent o v)‖) (comap (G.vertexLength o) atTop) (𝓝 0))
    (hle : ∀ v, ‖h v - h (hG.treeParent o v)‖ ≤ ‖f v - f (hG.treeParent o v)‖ +
      ‖g v - g (hG.treeParent o v)‖) : Tendsto (fun v ↦ c v * ‖h v - h (hG.treeParent o v)‖)
      (comap (G.vertexLength o) atTop) (𝓝 0) :=
  squeeze_zero (fun v ↦ mul_nonneg (hc v).le (norm_nonneg _)) (fun v ↦
    (mul_le_mul_of_nonneg_left (hle v) (hc v).le).trans_eq (mul_add _ _ _))
    (by simpa using hf.add hg)
theorem tendsto_wdiff_of_le_mul (hc : ∀ v, 0 < c v) {f h : V → ℂ} {r : ℝ}
    (hf : Tendsto (fun v ↦ c v * ‖f v - f (hG.treeParent o v)‖)
      (comap (G.vertexLength o) atTop) (𝓝 0)) (hle : ∀ v, ‖h v - h (hG.treeParent o v)‖ ≤
      r * ‖f v - f (hG.treeParent o v)‖) : Tendsto (fun v ↦ c v *
      ‖h v - h (hG.treeParent o v)‖) (comap (G.vertexLength o) atTop) (𝓝 0) :=
  squeeze_zero (fun v ↦ mul_nonneg (hc v).le (norm_nonneg _)) (fun v ↦
    (mul_le_mul_of_nonneg_left (hle v) (hc v).le).trans_eq (mul_left_comm _ _ _))
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := r)).mul hf)
end WdiffBounds
private lemma completeSpace_of_continuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (e : E ≃L[ℂ] F) : CompleteSpace E :=
  ({ toEquiv := e.toEquiv, uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
     uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous } :
    E ≃ᵤ F).completeSpace_iff.mpr inferInstance
end WeightedDiffHelpers

section WeightedLipschitzSpaceDef
variable {V : Type*} {G : SimpleGraph V}
/-- Weighted Lipschitz space `X` on a rooted tree `(G, o)` with positive weight `c`. -/
structure WeightedLipschitzSpace (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    Type _ where
  /-- Underlying function `V → ℂ`. -/
  toFun : V → ℂ
  /-- Weighted edge differences `c v * ‖toFun v - toFun v⁻‖` are bounded above over `v ≠ o`. -/
  bddAbove_diff' : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    c v.1 * ‖toFun v.1 - toFun (hG.treeParent o v.1)‖)
namespace WeightedLipschitzSpace
variable {hG : G.IsTree} {o : V} {c : V → ℝ} {hc : ∀ v, 0 < c v}
instance instFunLike : FunLike (WeightedLipschitzSpace hG o c hc) V ℂ where
  coe := WeightedLipschitzSpace.toFun; coe_injective f g h := by cases f; cases g; congr
@[ext] theorem ext {f g : WeightedLipschitzSpace hG o c hc} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h
/-- Construct an element of `WeightedLipschitzSpace hG o c hc` from bounded differences. -/
def ofBddAbove (f : V → ℂ) (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖)) : WeightedLipschitzSpace hG o c hc := ⟨f, hf⟩
@[simp] theorem ofBddAbove_apply (f : V → ℂ) (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖)) (v : V) :
    ofBddAbove (hc := hc) f hf v = f v := by rfl
theorem bddAbove_diff (f : WeightedLipschitzSpace hG o c hc) : BddAbove
    (Set.range fun v : {v : V // v ≠ o} ↦ c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) :=
  f.bddAbove_diff'
theorem bddAbove_diffMap (f : WeightedLipschitzSpace hG o c hc) :
    BddAbove (Set.range fun v : V ↦ weightedDiffWeight c o v * ‖diffMap hG o f v‖) :=
  (bddAbove_weightedDiffMap_iff hG o c f).mpr f.bddAbove_diff'
/-- Underlying weighted `ℓ^∞` element `diffMap hG o f` with weight `weightedDiffWeight c o`. -/
def toWeightedDiffLp (f : WeightedLipschitzSpace hG o c hc) :
    SequenceSpace.WeightedLp ∞ (weightedDiffWeight c o) (weightedDiffWeight_pos hc o) ℂ :=
  SequenceSpace.WeightedLp.ofBddAbove (diffMap hG o f) f.bddAbove_diffMap
@[simp] theorem toWeightedDiffLp_apply (f : WeightedLipschitzSpace hG o c hc) (v : V) :
    f.toWeightedDiffLp v = diffMap hG o f v := by rfl
theorem toWeightedDiffLp_injective :
    Function.Injective (toWeightedDiffLp (hG := hG) (o := o) (c := c) (hc := hc)) := fun _ _ h ↦
  ext fun v ↦ congrFun (diffMap_injective hG o (funext fun w ↦ DFunLike.congr_fun h w)) v
instance instAddCommGroup : AddCommGroup (WeightedLipschitzSpace hG o c hc) where
  zero := ⟨0, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  add f g := ⟨⇑f + ⇑g, bddAbove_wdiff_of_le_add hc f.bddAbove_diff g.bddAbove_diff fun v ↦ by
    dsimp only [Pi.add_apply]; rw [add_sub_add_comm]; exact norm_add_le _ _⟩
  neg f := ⟨-⇑f, bddAbove_wdiff_of_le_mul hc zero_le_one f.bddAbove_diff fun v ↦ by
    dsimp only [Pi.neg_apply]; rw [one_mul, neg_sub_neg, norm_sub_rev]⟩
  sub f g := ⟨⇑f - ⇑g, bddAbove_wdiff_of_le_add hc f.bddAbove_diff g.bddAbove_diff fun v ↦ by
    dsimp only [Pi.sub_apply]; rw [sub_sub_sub_comm]; exact norm_sub_le _ _⟩
  nsmul n f := ⟨n • ⇑f, bddAbove_wdiff_of_le_mul hc n.cast_nonneg f.bddAbove_diff fun v ↦ by
    dsimp only [Pi.smul_apply]; rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_sub, norm_mul,
      Complex.norm_natCast]⟩
  zsmul n f := ⟨n • ⇑f, bddAbove_wdiff_of_le_mul hc (abs_nonneg (n : ℝ)) f.bddAbove_diff fun v ↦
    by dsimp only [Pi.smul_apply]; rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_sub, norm_mul,
      Complex.norm_intCast]⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _; zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n f := ext fun v ↦ SubNegMonoid.zsmul_succ' n (f v)
  zsmul_neg' n f := ext fun v ↦ SubNegMonoid.zsmul_neg' n (f v)
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
instance instNorm : Norm (WeightedLipschitzSpace hG o c hc) where norm f := ‖f.toWeightedDiffLp‖
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedLipschitzSpace hG o c hc) where
  dist f g := dist f.toWeightedDiffLp g.toWeightedDiffLp
  edist f g := edist f.toWeightedDiffLp g.toWeightedDiffLp
  dist_self f := dist_self f.toWeightedDiffLp; dist_comm f g := dist_comm f.toWeightedDiffLp _
  dist_triangle _ _ _ := dist_triangle _ _ _; edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := toWeightedDiffLp_injective (eq_of_dist_eq_zero h)
  dist_eq f g := by
    have hfg : (-f + g).toWeightedDiffLp = -f.toWeightedDiffLp + g.toWeightedDiffLp :=
      SequenceSpace.WeightedLp.ext fun v ↦ by
        change diffMap hG o (-⇑f + ⇑g) v = -diffMap hG o f v + diffMap hG o g v
        rw [diffMap_add, diffMap_neg]; rfl
    exact (dist_eq_norm_neg_add _ _).trans (congrArg norm hfg.symm)
instance instModule : Module ℂ (WeightedLipschitzSpace hG o c hc) where
  smul a f := ⟨a • ⇑f, bddAbove_wdiff_of_le_mul hc (norm_nonneg a) f.bddAbove_diff fun v ↦ by
    dsimp only [Pi.smul_apply]; rw [← smul_sub, norm_smul]⟩
  one_smul f := ext fun v ↦ one_smul ℂ (f v); mul_smul a b f := ext fun v ↦ mul_smul a b (f v)
  smul_zero a := ext fun _ ↦ smul_zero a; smul_add a f g := ext fun v ↦ smul_add a (f v) (g v)
  add_smul a b f := ext fun v ↦ add_smul a b (f v); zero_smul f := ext fun v ↦ zero_smul ℂ (f v)
instance instNormedSpace : NormedSpace ℂ (WeightedLipschitzSpace hG o c hc) where
  norm_smul_le a f := by
    have haf : (a • f).toWeightedDiffLp = a • f.toWeightedDiffLp :=
      SequenceSpace.WeightedLp.ext fun v ↦ by
        change diffMap hG o (a • ⇑f) v = a • diffMap hG o f v; rw [diffMap_smul]; rfl
    exact (congrArg norm haf).trans_le (norm_smul_le a f.toWeightedDiffLp)
section SimpApply
variable (a : ℂ) (f g : WeightedLipschitzSpace hG o c hc) (v : V)
@[simp] theorem coe_zero : ⇑(0 : WeightedLipschitzSpace hG o c hc) = 0 := by rfl
@[simp] theorem coe_add : ⇑(f + g) = ⇑f + ⇑g := by rfl
@[simp] theorem coe_neg : ⇑(-f) = -⇑f := by rfl
@[simp] theorem coe_sub : ⇑(f - g) = ⇑f - ⇑g := by rfl
@[simp] theorem coe_smul : ⇑(a • f) = a • ⇑f := by rfl
@[simp] theorem zero_apply : (0 : WeightedLipschitzSpace hG o c hc) v = 0 := by rfl
@[simp] theorem add_apply : (f + g) v = f v + g v := by rfl
@[simp] theorem neg_apply : (-f) v = -f v := by rfl
@[simp] theorem sub_apply : (f - g) v = f v - g v := by rfl
@[simp] theorem smul_apply : (a • f) v = a • f v := by rfl
theorem nsmul_apply (n : ℕ) : (n • f) v = n • f v := by rfl
theorem zsmul_apply (n : ℤ) : (n • f) v = n • f v := by rfl
end SimpApply
theorem norm_eq_norm_toWeightedDiffLp (f : WeightedLipschitzSpace hG o c hc) :
    ‖f‖ = ‖f.toWeightedDiffLp‖ := by rfl
/-- Exact max-norm formula: `‖f‖ = max ‖f o‖ (⨆ v ≠ o, c v * ‖f v - f v⁻‖)`. -/
theorem norm_def (f : WeightedLipschitzSpace hG o c hc) :
    ‖f‖ = max ‖f o‖ (⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) := by
  rw [norm_eq_norm_toWeightedDiffLp, SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
  simp_rw [toWeightedDiffLp_apply]; refine le_antisymm (Real.iSup_le (fun v ↦ ?_)
    (by positivity)) (max_le ?_ (Real.iSup_le (fun ⟨v, hv⟩ ↦ ?_) (Real.iSup_nonneg fun w ↦
    mul_nonneg (weightedDiffWeight_pos hc o w).le (norm_nonneg _))))
  · by_cases hv : v = o
    · subst hv; simp
    · rw [weightedDiffWeight_ne_root c hv, diffMap_ne_root hG o f hv]
      exact le_max_of_le_right (le_ciSup f.bddAbove_diff' ⟨v, hv⟩)
  · rw [← one_mul ‖f o‖, ← weightedDiffWeight_root c o, ← diffMap_root hG o f]
    exact le_ciSup f.bddAbove_diffMap o
  · rw [← weightedDiffWeight_ne_root c hv, ← diffMap_ne_root hG o f hv]
    exact le_ciSup f.bddAbove_diffMap v
theorem norm_root_le (f : WeightedLipschitzSpace hG o c hc) : ‖f o‖ ≤ ‖f‖ :=
  f.norm_def ▸ le_max_left _ _
theorem norm_diff_parent_le (f : WeightedLipschitzSpace hG o c hc) {v : V} (hv : v ≠ o) :
    c v * ‖f v - f (hG.treeParent o v)‖ ≤ ‖f‖ :=
  f.norm_def ▸ le_max_of_le_right (le_ciSup f.bddAbove_diff' ⟨v, hv⟩)
theorem norm_diff_parent_le_of_all (f : WeightedLipschitzSpace hG o c hc) (v : V) :
    c v * ‖f v - f (hG.treeParent o v)‖ ≤ ‖f‖ := by
  by_cases hv : v = o
  · subst hv; rw [hG.treeParent_root, sub_self, norm_zero, mul_zero]; exact norm_nonneg f
  · exact norm_diff_parent_le f hv
theorem norm_le_iff {f : WeightedLipschitzSpace hG o c hc} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ‖f o‖ ≤ C ∧ ∀ v : V, v ≠ o → c v * ‖f v - f (hG.treeParent o v)‖ ≤ C := by
  rw [norm_def, max_le_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, fun v hv ↦ (le_ciSup f.bddAbove_diff' ⟨v, hv⟩).trans h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨h0, Real.iSup_le (fun ⟨v, hv⟩ ↦ h1 v hv) hC⟩⟩
/-- Isometric identification with `WeightedLp ∞ (weightedDiffWeight c o) ... ℂ`. -/
def equivWeightedDiffLp (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    WeightedLipschitzSpace hG o c hc ≃ₗᵢ[ℂ]
      SequenceSpace.WeightedLp ∞ (weightedDiffWeight c o) (weightedDiffWeight_pos hc o) ℂ where
  toFun := toWeightedDiffLp
  invFun x := ofBddAbove (antidiffMap hG o x) ((bddAbove_weightedDiffMap_iff hG o c _).mp (by
    rw [diffMap_antidiffMap]; exact SequenceSpace.WeightedLp.bddAbove_range_mul_norm x))
  left_inv f := ext (congrFun (antidiffMap_diffMap hG o f))
  right_inv x := SequenceSpace.WeightedLp.ext (congrFun (diffMap_antidiffMap hG o x))
  map_add' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ by simp [diffMap_add]
  map_smul' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ by simp [diffMap_smul]
  norm_map' _ := rfl
@[simp] theorem equivWeightedDiffLp_apply (f : WeightedLipschitzSpace hG o c hc) (v : V) :
    equivWeightedDiffLp hG o c hc f v = diffMap hG o f v := by rfl
instance instCompleteSpace : CompleteSpace (WeightedLipschitzSpace hG o c hc) :=
  (equivWeightedDiffLp hG o c hc).toIsometryEquiv.completeSpace_iff.mpr inferInstance
end WeightedLipschitzSpace
end WeightedLipschitzSpaceDef

section WeightedLittleLipschitzSpaceDef
variable {V : Type*} {G : SimpleGraph V}
/-- Weighted little Lipschitz space `X₀` of `f ∈ X` with `c v * ‖f v - f v⁻‖ → 0`. -/
structure WeightedLittleLipschitzSpace (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    Type _ where
  /-- Underlying weighted Lipschitz function in `WeightedLipschitzSpace hG o c hc`. -/
  toWeightedLipFun : WeightedLipschitzSpace hG o c hc
  /-- Weighted edge differences vanish as `G.vertexLength o v → ∞`. -/
  tendsto_diff' : Tendsto (fun v : V ↦
      c v * ‖toWeightedLipFun v - toWeightedLipFun (hG.treeParent o v)‖)
    (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)
namespace WeightedLittleLipschitzSpace
variable {hG : G.IsTree} {o : V} {c : V → ℝ} {hc : ∀ v, 0 < c v}
instance instFunLike : FunLike (WeightedLittleLipschitzSpace hG o c hc) V ℂ where
  coe f := f.toWeightedLipFun
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h
@[ext] theorem ext {f g : WeightedLittleLipschitzSpace hG o c hc} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h
@[simp] theorem toWeightedLipFun_apply (f : WeightedLittleLipschitzSpace hG o c hc) (v : V) :
    f.toWeightedLipFun v = f v := by rfl
theorem toWeightedLipFun_injective :
    Function.Injective (toWeightedLipFun (hG := hG) (o := o) (c := c) (hc := hc)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v
theorem bddAbove_diff (f : WeightedLittleLipschitzSpace hG o c hc) : BddAbove
    (Set.range fun v : {v : V // v ≠ o} ↦ c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) :=
  f.toWeightedLipFun.bddAbove_diff'
theorem tendsto_diff (f : WeightedLittleLipschitzSpace hG o c hc) :
    Tendsto (fun v : V ↦ c v * ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := f.tendsto_diff'
/-- Construct `WeightedLittleLipschitzSpace` from vanishing differences along `vertexLength`. -/
def ofTendsto [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ c v * ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) :
    WeightedLittleLipschitzSpace hG o c hc :=
  ⟨⟨f, by rw [comap_vertexLength_atTop_eq_cofinite hG o] at hf
          obtain ⟨M, hM⟩ := LittleLipschitzSpace.bddAbove_of_tendsto_cofinite hf
          exact ⟨M, fun _ ⟨⟨v, _⟩, h⟩ ↦ h ▸ hM ⟨v, rfl⟩⟩⟩, hf⟩
@[simp] theorem ofTendsto_apply [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ c v * ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) (v : V) :
    ofTendsto (hc := hc) f hf v = f v := by rfl
/-- Construct `WeightedLittleLipschitzSpace` from vanishing differences along `cofinite`. -/
def ofTendstoCofinite [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ c v * ‖f v - f (hG.treeParent o v)‖) Filter.cofinite (𝓝 0)) :
    WeightedLittleLipschitzSpace hG o c hc :=
  ofTendsto f (by rwa [comap_vertexLength_atTop_eq_cofinite hG o])
@[simp] theorem ofTendstoCofinite_apply [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ c v * ‖f v - f (hG.treeParent o v)‖) Filter.cofinite (𝓝 0))
    (v : V) : ofTendstoCofinite (hc := hc) f hf v = f v := by rfl
/-- The weighted little Lipschitz space as a `Submodule ℂ (WeightedLipschitzSpace hG o c hc)`. -/
def weightedLittleLipschitzSubmodule (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    Submodule ℂ (WeightedLipschitzSpace hG o c hc) where
  carrier := {f | Tendsto (fun v ↦ c v * ‖f v - f (hG.treeParent o v)‖)
    (comap (G.vertexLength o) atTop) (𝓝 0)}
  add_mem' hf hg := tendsto_wdiff_of_le_add hc hf hg fun v ↦ by
    simp only [WeightedLipschitzSpace.add_apply]; rw [add_sub_add_comm]; exact norm_add_le _ _
  zero_mem' := by simpa using tendsto_const_nhds
  smul_mem' a _ hf := tendsto_wdiff_of_le_mul hc hf fun v ↦ by
    simp only [WeightedLipschitzSpace.smul_apply]; rw [← smul_sub, norm_smul]
@[simp] theorem mem_weightedLittleLipschitzSubmodule_iff (f : WeightedLipschitzSpace hG o c hc) :
    f ∈ weightedLittleLipschitzSubmodule hG o c hc ↔
      Tendsto (fun v : V ↦ c v * ‖f v - f (hG.treeParent o v)‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by rfl
instance instAddCommGroup : AddCommGroup (WeightedLittleLipschitzSpace hG o c hc) where
  zero := ⟨0, by simpa using tendsto_const_nhds⟩
  add f g := ⟨f.toWeightedLipFun + g.toWeightedLipFun,
    tendsto_wdiff_of_le_add hc f.tendsto_diff' g.tendsto_diff' fun v ↦ by
      simp only [WeightedLipschitzSpace.add_apply]; rw [add_sub_add_comm]; exact norm_add_le _ _⟩
  neg f := ⟨-f.toWeightedLipFun, tendsto_wdiff_of_le_mul hc f.tendsto_diff' (r := 1) fun v ↦ by
    simp only [WeightedLipschitzSpace.neg_apply]; rw [one_mul, neg_sub_neg, norm_sub_rev]⟩
  sub f g := ⟨f.toWeightedLipFun - g.toWeightedLipFun,
    tendsto_wdiff_of_le_add hc f.tendsto_diff' g.tendsto_diff' fun v ↦ by
      simp only [WeightedLipschitzSpace.sub_apply]; rw [sub_sub_sub_comm]; exact norm_sub_le _ _⟩
  nsmul n f := ⟨n • f.toWeightedLipFun,
    tendsto_wdiff_of_le_mul hc f.tendsto_diff' (r := (n : ℝ)) fun v ↦ by
      rw [WeightedLipschitzSpace.nsmul_apply, WeightedLipschitzSpace.nsmul_apply,
        nsmul_eq_mul, nsmul_eq_mul, ← mul_sub, norm_mul, Complex.norm_natCast]⟩
  zsmul n f := ⟨n • f.toWeightedLipFun,
    tendsto_wdiff_of_le_mul hc f.tendsto_diff' (r := |(n : ℝ)|) fun v ↦ by
      rw [WeightedLipschitzSpace.zsmul_apply, WeightedLipschitzSpace.zsmul_apply,
        zsmul_eq_mul, zsmul_eq_mul, ← mul_sub, norm_mul, Complex.norm_intCast]⟩
  add_assoc f g h := toWeightedLipFun_injective (add_assoc f.toWeightedLipFun _ _)
  zero_add f := toWeightedLipFun_injective (zero_add f.toWeightedLipFun)
  add_zero f := toWeightedLipFun_injective (add_zero f.toWeightedLipFun)
  nsmul_zero f := toWeightedLipFun_injective (zero_nsmul f.toWeightedLipFun)
  nsmul_succ n f := toWeightedLipFun_injective (succ_nsmul f.toWeightedLipFun n)
  zsmul_zero' f := toWeightedLipFun_injective (zero_zsmul f.toWeightedLipFun)
  zsmul_succ' n f := ext fun v ↦ by
    change (((n + 1 : ℕ) : ℤ) • f.toWeightedLipFun v) =
      (n : ℤ) • f.toWeightedLipFun v + f.toWeightedLipFun v
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun v ↦ by
    change (Int.negSucc n • f.toWeightedLipFun v) = -((n.succ : ℤ) • f.toWeightedLipFun v)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := toWeightedLipFun_injective (neg_add_cancel f.toWeightedLipFun)
  add_comm f g := toWeightedLipFun_injective (add_comm f.toWeightedLipFun g.toWeightedLipFun)
  sub_eq_add_neg f g :=
    toWeightedLipFun_injective (sub_eq_add_neg f.toWeightedLipFun g.toWeightedLipFun)
instance instNorm : Norm (WeightedLittleLipschitzSpace hG o c hc) where
  norm f := ‖f.toWeightedLipFun‖
instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedLittleLipschitzSpace hG o c hc) where
  dist f g := dist f.toWeightedLipFun g.toWeightedLipFun
  edist f g := edist f.toWeightedLipFun g.toWeightedLipFun
  dist_self f := dist_self f.toWeightedLipFun; dist_comm f g := dist_comm f.toWeightedLipFun _
  dist_triangle _ _ _ := dist_triangle _ _ _; edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := toWeightedLipFun_injective (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toWeightedLipFun g.toWeightedLipFun = ‖(-f + g).toWeightedLipFun‖
    have hfg : (-f + g).toWeightedLipFun = -f.toWeightedLipFun + g.toWeightedLipFun :=
      WeightedLipschitzSpace.ext fun v ↦ rfl
    rw [hfg]; exact dist_eq_norm_neg_add f.toWeightedLipFun g.toWeightedLipFun
instance instModule : Module ℂ (WeightedLittleLipschitzSpace hG o c hc) where
  smul a f := ⟨a • f.toWeightedLipFun,
    tendsto_wdiff_of_le_mul hc f.tendsto_diff' (r := ‖a‖) fun v ↦ by
      simp only [WeightedLipschitzSpace.smul_apply]; rw [← smul_sub, norm_smul]⟩
  one_smul f := toWeightedLipFun_injective (one_smul ℂ f.toWeightedLipFun)
  mul_smul a b f := toWeightedLipFun_injective (mul_smul a b f.toWeightedLipFun)
  smul_zero a := toWeightedLipFun_injective (smul_zero a)
  smul_add a f g := toWeightedLipFun_injective (smul_add a f.toWeightedLipFun g.toWeightedLipFun)
  add_smul a b f := toWeightedLipFun_injective (add_smul a b f.toWeightedLipFun)
  zero_smul f := toWeightedLipFun_injective (zero_smul ℂ f.toWeightedLipFun)
instance instNormedSpace : NormedSpace ℂ (WeightedLittleLipschitzSpace hG o c hc) where
  norm_smul_le a f := by
    change ‖(a • f).toWeightedLipFun‖ ≤ ‖a‖ * ‖f.toWeightedLipFun‖
    have haf : (a • f).toWeightedLipFun = a • f.toWeightedLipFun :=
      WeightedLipschitzSpace.ext fun _ ↦ rfl
    rw [haf]; exact norm_smul_le a f.toWeightedLipFun
section SimpApply
variable (a : ℂ) (f g : WeightedLittleLipschitzSpace hG o c hc) (v : V)
@[simp] theorem coe_zero : ⇑(0 : WeightedLittleLipschitzSpace hG o c hc) = 0 :=
  WeightedLipschitzSpace.coe_zero
@[simp] theorem coe_add : ⇑(f + g) = ⇑f + ⇑g :=
  WeightedLipschitzSpace.coe_add f.toWeightedLipFun g.toWeightedLipFun
@[simp] theorem coe_neg : ⇑(-f) = -⇑f :=
  WeightedLipschitzSpace.coe_neg f.toWeightedLipFun
@[simp] theorem coe_sub : ⇑(f - g) = ⇑f - ⇑g :=
  WeightedLipschitzSpace.coe_sub f.toWeightedLipFun g.toWeightedLipFun
@[simp] theorem coe_smul : ⇑(a • f) = a • ⇑f :=
  WeightedLipschitzSpace.coe_smul a f.toWeightedLipFun
@[simp] theorem zero_apply : (0 : WeightedLittleLipschitzSpace hG o c hc) v = 0 :=
  WeightedLipschitzSpace.zero_apply v
@[simp] theorem add_apply : (f + g) v = f v + g v :=
  WeightedLipschitzSpace.add_apply f.toWeightedLipFun g.toWeightedLipFun v
@[simp] theorem neg_apply : (-f) v = -f v :=
  WeightedLipschitzSpace.neg_apply f.toWeightedLipFun v
@[simp] theorem sub_apply : (f - g) v = f v - g v :=
  WeightedLipschitzSpace.sub_apply f.toWeightedLipFun g.toWeightedLipFun v
@[simp] theorem smul_apply : (a • f) v = a • f v :=
  WeightedLipschitzSpace.smul_apply a f.toWeightedLipFun v
end SimpApply
theorem norm_toWeightedLipFun (f : WeightedLittleLipschitzSpace hG o c hc) :
    ‖f.toWeightedLipFun‖ = ‖f‖ := by rfl
theorem norm_def (f : WeightedLittleLipschitzSpace hG o c hc) :
    ‖f‖ = max ‖f o‖ (⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) :=
  f.toWeightedLipFun.norm_def
theorem norm_root_le (f : WeightedLittleLipschitzSpace hG o c hc) : ‖f o‖ ≤ ‖f‖ :=
  f.toWeightedLipFun.norm_root_le
theorem norm_diff_parent_le (f : WeightedLittleLipschitzSpace hG o c hc) {v : V} (hv : v ≠ o) :
    c v * ‖f v - f (hG.treeParent o v)‖ ≤ ‖f‖ := f.toWeightedLipFun.norm_diff_parent_le hv
theorem norm_le_iff {f : WeightedLittleLipschitzSpace hG o c hc} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ‖f o‖ ≤ C ∧ ∀ v : V, v ≠ o → c v * ‖f v - f (hG.treeParent o v)‖ ≤ C :=
  WeightedLipschitzSpace.norm_le_iff hC
/-- Canonical embedding `WeightedLittleLipschitzSpace →ₗᵢ[ℂ] WeightedLipschitzSpace`. -/
def toWeightedLip (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    WeightedLittleLipschitzSpace hG o c hc →ₗᵢ[ℂ] WeightedLipschitzSpace hG o c hc where
  toFun := toWeightedLipFun
  map_add' _ _ := WeightedLipschitzSpace.ext fun _ ↦ rfl
  map_smul' _ _ := WeightedLipschitzSpace.ext fun _ ↦ rfl
  norm_map' _ := rfl
@[simp] theorem toWeightedLip_apply (f : WeightedLittleLipschitzSpace hG o c hc) (v : V) :
    toWeightedLip hG o c hc f v = f v := by rfl
theorem range_toWeightedLip_eq_weightedLittleLipschitzSubmodule :
    Set.range (toWeightedLip hG o c hc) =
      (weightedLittleLipschitzSubmodule hG o c hc : Set (WeightedLipschitzSpace hG o c hc)) := by
  ext f; rw [SetLike.mem_coe, mem_weightedLittleLipschitzSubmodule_iff]
  exact ⟨by
      rintro ⟨g, rfl⟩
      simpa only [toWeightedLip_apply, toWeightedLipFun_apply] using g.tendsto_diff',
    fun hf ↦ ⟨⟨f, hf⟩, WeightedLipschitzSpace.ext fun v ↦ toWeightedLip_apply ⟨f, hf⟩ v⟩⟩
/-- `WeightedLittleLipschitzSpace hG o c hc` is closed in `WeightedLipschitzSpace hG o c hc`. -/
theorem isClosed_weightedLittleLipschitzSubmodule (hG : G.IsTree) (o : V) (c : V → ℝ)
    (hc : ∀ v, 0 < c v) : IsClosed (weightedLittleLipschitzSubmodule hG o c hc :
      Set (WeightedLipschitzSpace hG o c hc)) := by
  refine IsSeqClosed.isClosed fun u f hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_weightedLittleLipschitzSubmodule_iff, Metric.tendsto_nhds]
  intro ε hε; obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  have hKu : ‖f - u K‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hK K le_rfl
  filter_upwards [((mem_weightedLittleLipschitzSubmodule_iff _).mp (hu K)).eventually
    (gt_mem_nhds (half_pos hε))] with v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hc v).le (norm_nonneg _))]
  have heq : f v - f (hG.treeParent o v) = ((f - u K) v - (f - u K) (hG.treeParent o v)) +
      (u K v - u K (hG.treeParent o v)) := by simp only [WeightedLipschitzSpace.sub_apply]; ring
  have hdiff : c v * ‖f v - f (hG.treeParent o v)‖ ≤ c v * ‖(f - u K) v -
      (f - u K) (hG.treeParent o v)‖ + c v * ‖u K v - u K (hG.treeParent o v)‖ :=
    (mul_le_mul_of_nonneg_left (heq ▸ norm_add_le _ _) (hc v).le).trans_eq (mul_add _ _ _)
  linarith [(f - u K).norm_diff_parent_le_of_all v]
instance instCompleteSpace : CompleteSpace (WeightedLittleLipschitzSpace hG o c hc) := by
  let e : WeightedLittleLipschitzSpace hG o c hc ≃ᵢ
      weightedLittleLipschitzSubmodule hG o c hc :=
    { toFun := fun f ↦ ⟨toWeightedLip hG o c hc f,
        (mem_weightedLittleLipschitzSubmodule_iff _).mpr <| by
          simpa only [toWeightedLip_apply, toWeightedLipFun_apply] using f.tendsto_diff'⟩
      invFun := fun g ↦ ⟨g.1, g.2⟩
      left_inv := fun _ ↦ ext fun v ↦ toWeightedLip_apply _ v
      right_inv := fun _ ↦ Subtype.ext (WeightedLipschitzSpace.ext fun v ↦ toWeightedLip_apply _ v)
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have _ := (isClosed_weightedLittleLipschitzSubmodule hG o c hc).completeSpace_coe
  exact e.completeSpace_iff.mpr inferInstance
end WeightedLittleLipschitzSpace
end WeightedLittleLipschitzSpaceDef

section WeightedPlusNorm
variable {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V} {c : V → ℝ} {hc : ∀ v, 0 < c v}
/-- The weighted sum norm `‖f‖ = ‖f o‖ + ⨆ v ≠ o, c v * ‖f v - f v⁻‖`. -/
def weightedLipPlusNorm (f : WeightedLipschitzSpace hG o c hc) : ℝ :=
  ‖f o‖ + ⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖
theorem weightedLipPlusNorm_def (f : WeightedLipschitzSpace hG o c hc) :
    weightedLipPlusNorm f =
      ‖f o‖ + ⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖ := by rfl
theorem weightedLipPlusNorm_nonneg (f : WeightedLipschitzSpace hG o c hc) :
    0 ≤ weightedLipPlusNorm f :=
  add_nonneg (norm_nonneg _) (Real.iSup_nonneg fun v ↦ mul_nonneg (hc v.1).le (norm_nonneg _))
theorem norm_le_weightedLipPlusNorm (f : WeightedLipschitzSpace hG o c hc) :
    ‖f‖ ≤ weightedLipPlusNorm f :=
  (WeightedLipschitzSpace.norm_def f).trans_le (max_le (le_add_of_nonneg_right
    (Real.iSup_nonneg fun v ↦ mul_nonneg (hc v.1).le (norm_nonneg _)))
    (le_add_of_nonneg_left (norm_nonneg _)))
theorem weightedLipPlusNorm_le_two_mul_norm (f : WeightedLipschitzSpace hG o c hc) :
    weightedLipPlusNorm f ≤ 2 * ‖f‖ := by
  rw [WeightedLipschitzSpace.norm_def, weightedLipPlusNorm_def]
  linarith [le_max_left ‖f o‖ (⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖),
    le_max_right ‖f o‖ (⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖)]
theorem weightedLipPlusNorm_zero :
    weightedLipPlusNorm (0 : WeightedLipschitzSpace hG o c hc) = 0 := by
  simp [weightedLipPlusNorm_def]
theorem weightedLipPlusNorm_neg (f : WeightedLipschitzSpace hG o c hc) :
    weightedLipPlusNorm (-f) = weightedLipPlusNorm f := by
  simp only [weightedLipPlusNorm_def, WeightedLipschitzSpace.neg_apply, norm_neg]
  exact congrArg _ (iSup_congr fun v ↦ by rw [neg_sub_neg, norm_sub_rev])
theorem weightedLipPlusNorm_add_le (f g : WeightedLipschitzSpace hG o c hc) :
    weightedLipPlusNorm (f + g) ≤ weightedLipPlusNorm f + weightedLipPlusNorm g := by
  simp only [weightedLipPlusNorm_def, WeightedLipschitzSpace.add_apply]
  have hsup : (⨆ v : {v : V // v ≠ o}, c v.1 * ‖(f v.1 + g v.1) -
      (f (hG.treeParent o v.1) + g (hG.treeParent o v.1))‖) ≤ (⨆ v : {v : V // v ≠ o},
      c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) + (⨆ v : {v : V // v ≠ o},
      c v.1 * ‖g v.1 - g (hG.treeParent o v.1)‖) := by
    refine Real.iSup_le (fun v ↦ ?_) (add_nonneg
      (Real.iSup_nonneg fun w ↦ mul_nonneg (hc w.1).le (norm_nonneg _))
      (Real.iSup_nonneg fun w ↦ mul_nonneg (hc w.1).le (norm_nonneg _)))
    have htr : ‖(f v.1 + g v.1) - (f (hG.treeParent o v.1) + g (hG.treeParent o v.1))‖ ≤
        ‖f v.1 - f (hG.treeParent o v.1)‖ + ‖g v.1 - g (hG.treeParent o v.1)‖ := by
      rw [add_sub_add_comm]; exact norm_add_le _ _
    exact ((mul_le_mul_of_nonneg_left htr (hc v.1).le).trans_eq (mul_add _ _ _)).trans
      (add_le_add (le_ciSup f.bddAbove_diff' v) (le_ciSup g.bddAbove_diff' v))
  linarith [norm_add_le (f o) (g o)]
theorem weightedLipPlusNorm_smul (a : ℂ) (f : WeightedLipschitzSpace hG o c hc) :
    weightedLipPlusNorm (a • f) = ‖a‖ * weightedLipPlusNorm f := by
  simp only [weightedLipPlusNorm_def, WeightedLipschitzSpace.smul_apply, smul_eq_mul]
  have ht : (fun v : {v : V // v ≠ o} ↦ c v.1 * ‖a * f v.1 - a * f (hG.treeParent o v.1)‖) =
      fun v : {v : V // v ≠ o} ↦ ‖a‖ * (c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖) := by
    ext v; rw [← mul_sub, norm_mul, mul_left_comm]
  rw [norm_mul, ht, ← Real.mul_iSup_of_nonneg (norm_nonneg a), mul_add]
theorem weightedLipPlusNorm_eq_zero_iff (f : WeightedLipschitzSpace hG o c hc) :
    weightedLipPlusNorm f = 0 ↔ f = 0 :=
  ⟨fun hf ↦ norm_eq_zero.mp (le_antisymm ((norm_le_weightedLipPlusNorm f).trans_eq hf)
    (norm_nonneg f)), by rintro rfl; exact weightedLipPlusNorm_zero⟩
end WeightedPlusNorm

section WeightedPlusSpaces
variable {V : Type*} {G : SimpleGraph V}
/-- The weighted Lipschitz space `X` endowed with `weightedLipPlusNorm`. -/
structure WeightedLipschitzPlusSpace (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    Type _ where
  /-- Underlying element of `WeightedLipschitzSpace hG o c hc`. -/
  toWeightedLip : WeightedLipschitzSpace hG o c hc
namespace WeightedLipschitzPlusSpace
variable {hG : G.IsTree} {o : V} {c : V → ℝ} {hc : ∀ v, 0 < c v}
instance instFunLike : FunLike (WeightedLipschitzPlusSpace hG o c hc) V ℂ where
  coe f := f.toWeightedLip
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h
@[ext] theorem ext {f g : WeightedLipschitzPlusSpace hG o c hc} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h
theorem toWeightedLip_injective :
    Function.Injective (toWeightedLip (hG := hG) (o := o) (c := c) (hc := hc)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v
@[simp] theorem toWeightedLip_apply (f : WeightedLipschitzPlusSpace hG o c hc) (v : V) :
    f.toWeightedLip v = f v := by rfl
instance instAddCommGroup : AddCommGroup (WeightedLipschitzPlusSpace hG o c hc) :=
  (⟨toWeightedLip, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    _ ≃ WeightedLipschitzSpace hG o c hc).addCommGroup
instance instNorm : Norm (WeightedLipschitzPlusSpace hG o c hc) where
  norm f := weightedLipPlusNorm f.toWeightedLip
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedLipschitzPlusSpace hG o c hc) where
  dist f g := weightedLipPlusNorm (f.toWeightedLip - g.toWeightedLip)
  edist f g := ENNReal.ofReal (weightedLipPlusNorm (f.toWeightedLip - g.toWeightedLip))
  dist_self _ := by simp [weightedLipPlusNorm_zero]
  dist_comm _ _ := by rw [← neg_sub, weightedLipPlusNorm_neg]
  dist_triangle f g h := (sub_add_sub_cancel f.toWeightedLip g.toWeightedLip
    h.toWeightedLip).symm ▸ weightedLipPlusNorm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h :=
    toWeightedLip_injective (sub_eq_zero.mp ((weightedLipPlusNorm_eq_zero_iff _).mp h))
  dist_eq f g := by
    change weightedLipPlusNorm (f.toWeightedLip - g.toWeightedLip) =
      weightedLipPlusNorm (-f.toWeightedLip + g.toWeightedLip)
    rw [← weightedLipPlusNorm_neg, neg_sub, sub_eq_neg_add]
instance instModule : Module ℂ (WeightedLipschitzPlusSpace hG o c hc) :=
  AddEquiv.module ℂ (⟨⟨toWeightedLip, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    _ ≃+ WeightedLipschitzSpace hG o c hc)
instance instNormedSpace : NormedSpace ℂ (WeightedLipschitzPlusSpace hG o c hc) where
  norm_smul_le a f := (weightedLipPlusNorm_smul a f.toWeightedLip).le
section SimpApply
variable (a : ℂ) (f g : WeightedLipschitzPlusSpace hG o c hc) (v : V)
@[simp] theorem zero_apply : (0 : WeightedLipschitzPlusSpace hG o c hc) v = 0 := by rfl
@[simp] theorem add_apply : (f + g) v = f v + g v := by rfl
@[simp] theorem neg_apply : (-f) v = -f v := by rfl
@[simp] theorem sub_apply : (f - g) v = f v - g v := by rfl
@[simp] theorem smul_apply : (a • f) v = a • f v := by rfl
end SimpApply
theorem norm_def (f : WeightedLipschitzPlusSpace hG o c hc) :
    ‖f‖ = weightedLipPlusNorm f.toWeightedLip := by rfl
theorem norm_eq_add_iSup (f : WeightedLipschitzPlusSpace hG o c hc) :
    ‖f‖ = ‖f o‖ + ⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖ := by rfl
/-- Topological linear isomorphism `(X, ‖·‖) ≃L[ℂ] (X, ‖·‖_X)`. -/
def toWeightedLipEquiv (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    WeightedLipschitzPlusSpace hG o c hc ≃L[ℂ] WeightedLipschitzSpace hG o c hc where
  toFun := toWeightedLip; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := (LinearMap.mkContinuous
    ({ toFun := toWeightedLip, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      _ →ₗ[ℂ] _) 1 fun f ↦ (norm_le_weightedLipPlusNorm f.toWeightedLip).trans_eq
    (one_mul _).symm).continuous
  continuous_invFun := (LinearMap.mkContinuous
    ({ toFun := mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℂ] _)
    2 weightedLipPlusNorm_le_two_mul_norm).continuous
@[simp] theorem toWeightedLipEquiv_apply (f : WeightedLipschitzPlusSpace hG o c hc) :
    toWeightedLipEquiv hG o c hc f = f.toWeightedLip := by rfl
@[simp] theorem toWeightedLipEquiv_symm_apply (f : WeightedLipschitzSpace hG o c hc) (v : V) :
    (toWeightedLipEquiv hG o c hc).symm f v = f v := by rfl
instance instCompleteSpace : CompleteSpace (WeightedLipschitzPlusSpace hG o c hc) :=
  completeSpace_of_continuousLinearEquiv (toWeightedLipEquiv hG o c hc)
end WeightedLipschitzPlusSpace

/-- The weighted little Lipschitz space `X₀` endowed with `weightedLipPlusNorm`. -/
structure WeightedLittleLipschitzPlusSpace (hG : G.IsTree) (o : V) (c : V → ℝ)
    (hc : ∀ v, 0 < c v) : Type _ where
  /-- Underlying element of `WeightedLittleLipschitzSpace hG o c hc`. -/
  toWeightedLittle : WeightedLittleLipschitzSpace hG o c hc
namespace WeightedLittleLipschitzPlusSpace
variable {hG : G.IsTree} {o : V} {c : V → ℝ} {hc : ∀ v, 0 < c v}
instance instFunLike : FunLike (WeightedLittleLipschitzPlusSpace hG o c hc) V ℂ where
  coe f := f.toWeightedLittle
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h
@[ext] theorem ext {f g : WeightedLittleLipschitzPlusSpace hG o c hc} (h : ∀ v, f v = g v) :
    f = g := DFunLike.ext f g h
theorem toWeightedLittle_injective :
    Function.Injective (toWeightedLittle (hG := hG) (o := o) (c := c) (hc := hc)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v
@[simp] theorem toWeightedLittle_apply (f : WeightedLittleLipschitzPlusSpace hG o c hc) (v : V) :
    f.toWeightedLittle v = f v := by rfl
instance instAddCommGroup : AddCommGroup (WeightedLittleLipschitzPlusSpace hG o c hc) :=
  (⟨toWeightedLittle, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    _ ≃ WeightedLittleLipschitzSpace hG o c hc).addCommGroup
instance instNorm : Norm (WeightedLittleLipschitzPlusSpace hG o c hc) where
  norm f := weightedLipPlusNorm f.toWeightedLittle.toWeightedLipFun
instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedLittleLipschitzPlusSpace hG o c hc) where
  dist f g := weightedLipPlusNorm (f.toWeightedLittle.toWeightedLipFun -
    g.toWeightedLittle.toWeightedLipFun)
  edist f g := ENNReal.ofReal (weightedLipPlusNorm (f.toWeightedLittle.toWeightedLipFun -
    g.toWeightedLittle.toWeightedLipFun))
  dist_self _ := by simp [weightedLipPlusNorm_zero]
  dist_comm _ _ := by rw [← neg_sub, weightedLipPlusNorm_neg]
  dist_triangle f g h := (sub_add_sub_cancel f.toWeightedLittle.toWeightedLipFun
    g.toWeightedLittle.toWeightedLipFun h.toWeightedLittle.toWeightedLipFun).symm ▸
    weightedLipPlusNorm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h := toWeightedLittle_injective <|
    WeightedLittleLipschitzSpace.toWeightedLipFun_injective <|
      sub_eq_zero.mp ((weightedLipPlusNorm_eq_zero_iff _).mp h)
  dist_eq f g := by
    change weightedLipPlusNorm (f.toWeightedLittle.toWeightedLipFun -
        g.toWeightedLittle.toWeightedLipFun) =
      weightedLipPlusNorm (-f.toWeightedLittle + g.toWeightedLittle).toWeightedLipFun
    rw [← weightedLipPlusNorm_neg]; refine congrArg _ (WeightedLipschitzSpace.ext fun v ↦ ?_)
    simp [sub_eq_neg_add]
instance instModule : Module ℂ (WeightedLittleLipschitzPlusSpace hG o c hc) :=
  AddEquiv.module ℂ (⟨⟨toWeightedLittle, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    _ ≃+ WeightedLittleLipschitzSpace hG o c hc)
instance instNormedSpace : NormedSpace ℂ (WeightedLittleLipschitzPlusSpace hG o c hc) where
  norm_smul_le a f := (weightedLipPlusNorm_smul a f.toWeightedLittle.toWeightedLipFun).le
section SimpApply
variable (a : ℂ) (f g : WeightedLittleLipschitzPlusSpace hG o c hc) (v : V)
@[simp] theorem zero_apply :
    (0 : WeightedLittleLipschitzPlusSpace hG o c hc) v = 0 := by rfl
@[simp] theorem add_apply : (f + g) v = f v + g v := by rfl
@[simp] theorem neg_apply : (-f) v = -f v := by rfl
@[simp] theorem sub_apply : (f - g) v = f v - g v := by rfl
@[simp] theorem smul_apply : (a • f) v = a • f v := by rfl
end SimpApply
theorem norm_def (f : WeightedLittleLipschitzPlusSpace hG o c hc) :
    ‖f‖ = weightedLipPlusNorm f.toWeightedLittle.toWeightedLipFun := by rfl
theorem norm_eq_add_iSup (f : WeightedLittleLipschitzPlusSpace hG o c hc) :
    ‖f‖ = ‖f o‖ + ⨆ v : {v : V // v ≠ o}, c v.1 * ‖f v.1 - f (hG.treeParent o v.1)‖ := by rfl
/-- Topological linear isomorphism `(X₀, ‖·‖) ≃L[ℂ] (X₀, ‖·‖_X)`. -/
def toWeightedLittleEquiv (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    WeightedLittleLipschitzPlusSpace hG o c hc ≃L[ℂ]
      WeightedLittleLipschitzSpace hG o c hc where
  toFun := toWeightedLittle; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := (LinearMap.mkContinuous
    ({ toFun := toWeightedLittle, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      _ →ₗ[ℂ] _) 1 fun f ↦ (norm_le_weightedLipPlusNorm
    f.toWeightedLittle.toWeightedLipFun).trans_eq (one_mul _).symm).continuous
  continuous_invFun := (LinearMap.mkContinuous
    ({ toFun := mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℂ] _)
    2 fun f ↦ weightedLipPlusNorm_le_two_mul_norm f.toWeightedLipFun).continuous
@[simp] theorem toWeightedLittleEquiv_apply (f : WeightedLittleLipschitzPlusSpace hG o c hc) :
    toWeightedLittleEquiv hG o c hc f = f.toWeightedLittle := by rfl
@[simp] theorem toWeightedLittleEquiv_symm_apply
    (f : WeightedLittleLipschitzSpace hG o c hc) (v : V) :
    (toWeightedLittleEquiv hG o c hc).symm f v = f v := by rfl
/-- Canonical linear isometric embedding `(X₀, ‖·‖) ↪ (X, ‖·‖)`. -/
def toWeightedLipPlus (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) :
    WeightedLittleLipschitzPlusSpace hG o c hc →ₗᵢ[ℂ]
      WeightedLipschitzPlusSpace hG o c hc where
  toFun f := ⟨f.toWeightedLittle.toWeightedLipFun⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl
@[simp] theorem toWeightedLipPlus_apply (f : WeightedLittleLipschitzPlusSpace hG o c hc)
    (v : V) : toWeightedLipPlus hG o c hc f v = f v := by rfl
/-- `WeightedLittleLipschitzPlusSpace` is closed in `WeightedLipschitzPlusSpace`. -/
theorem isClosed_range_toWeightedLipPlus (hG : G.IsTree) (o : V) (c : V → ℝ)
    (hc : ∀ v, 0 < c v) : IsClosed (Set.range (toWeightedLipPlus hG o c hc)) := by
  have hpre : Set.range (toWeightedLipPlus hG o c hc) =
      (WeightedLipschitzPlusSpace.toWeightedLipEquiv hG o c hc) ⁻¹'
        (WeightedLittleLipschitzSpace.weightedLittleLipschitzSubmodule hG o c hc :
          Set (WeightedLipschitzSpace hG o c hc)) := by
    ext f; rw [Set.mem_preimage, SetLike.mem_coe,
      WeightedLittleLipschitzSpace.mem_weightedLittleLipschitzSubmodule_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.toWeightedLittle.tendsto_diff',
      fun hf ↦ ⟨⟨⟨f.toWeightedLip, hf⟩⟩, rfl⟩⟩
  exact hpre ▸ (WeightedLittleLipschitzSpace.isClosed_weightedLittleLipschitzSubmodule
    hG o c hc).preimage (WeightedLipschitzPlusSpace.toWeightedLipEquiv hG o c hc).continuous
instance instCompleteSpace : CompleteSpace (WeightedLittleLipschitzPlusSpace hG o c hc) :=
  completeSpace_of_continuousLinearEquiv (toWeightedLittleEquiv hG o c hc)
end WeightedLittleLipschitzPlusSpace
end WeightedPlusSpaces

section SequenceSpaceIsomorphisms
variable {V : Type*} {G : SimpleGraph V}
private lemma memℓp_infty_mul {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    (x : SequenceSpace.WeightedLp ∞ w hw ℂ) : Memℓp (fun i ↦ (w i : ℂ) * x i) ∞ :=
  memℓp_infty ⟨‖x‖, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_of_nonneg (hw i).le] using
    SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero x i⟩
/-- Diagonal isometric isomorphism `SequenceSpace.WeightedLp ∞ w hw ℂ ≃ₗᵢ[ℂ] lp (fun _ ↦ ℂ) ∞`. -/
def weightedLpInftyEquivLp {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    SequenceSpace.WeightedLp ∞ w hw ℂ ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) ∞ where
  toFun x := ⟨fun i ↦ (w i : ℂ) * x i, memℓp_infty_mul x⟩
  invFun y := SequenceSpace.WeightedLp.ofForallMulLe (fun i ↦ (w i : ℂ)⁻¹ * y i) (C := ‖y‖)
    fun i ↦ by rw [Complex.norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw i).le,
      ← mul_assoc, mul_inv_cancel₀ (hw i).ne', one_mul]
               exact lp.norm_apply_le_norm ENNReal.top_ne_zero y i
  left_inv x := SequenceSpace.WeightedLp.ext fun i ↦ by simp [(hw i).ne']
  right_inv y := lp.ext <| funext fun i ↦ by simp [(hw i).ne']
  map_add' x y := lp.ext <| funext fun i ↦ by
    change (w i : ℂ) * (x i + y i) = (w i : ℂ) * x i + (w i : ℂ) * y i; rw [mul_add]
  map_smul' a x := lp.ext <| funext fun i ↦ by
    change (w i : ℂ) * (a * x i) = a * ((w i : ℂ) * x i); ring
  norm_map' x := by
    rw [lp.norm_eq_ciSup, SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
    exact iSup_congr fun i ↦ by simp [Real.norm_of_nonneg (hw i).le]
@[simp] theorem weightedLpInftyEquivLp_apply {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (x : SequenceSpace.WeightedLp ∞ w hw ℂ) (i : ι) :
    weightedLpInftyEquivLp w hw x i = (w i : ℂ) * x i := by rfl
@[simp] theorem weightedLpInftyEquivLp_symm_apply {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (y : lp (fun _ : ι ↦ ℂ) ∞) (i : ι) :
    (weightedLpInftyEquivLp w hw).symm y i = (w i : ℂ)⁻¹ * y i := by rfl
/-- Isometric isomorphism `D : (X, ‖·‖_X) ≃ₗᵢ[ℂ] ℓ^∞(V, c)`. -/
def weightedLipschitzEquivWeightedLp (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v)
    (hc₀ : c o = 1) :
    WeightedLipschitzSpace hG o c hc ≃ₗᵢ[ℂ] SequenceSpace.WeightedLp ∞ c hc ℂ where
  toFun f := SequenceSpace.WeightedLp.ofBddAbove (diffMap hG o f) (by
    have h := f.bddAbove_diffMap; rwa [weightedDiffWeight_eq_self o hc₀] at h)
  invFun x := WeightedLipschitzSpace.ofBddAbove (antidiffMap hG o x)
    ((bddAbove_weightedDiffMap_iff hG o c _).mp (by
      rw [diffMap_antidiffMap, weightedDiffWeight_eq_self o hc₀]
      exact SequenceSpace.WeightedLp.bddAbove_range_mul_norm x))
  left_inv f := WeightedLipschitzSpace.ext (congrFun (antidiffMap_diffMap hG o f))
  right_inv x := SequenceSpace.WeightedLp.ext (congrFun (diffMap_antidiffMap hG o x))
  map_add' f g := SequenceSpace.WeightedLp.ext fun v ↦ by
    simp only [SequenceSpace.WeightedLp.ofBddAbove_apply, SequenceSpace.WeightedLp.add_apply,
      WeightedLipschitzSpace.coe_add]; exact congrFun (diffMap_add hG o f g) v
  map_smul' a f := SequenceSpace.WeightedLp.ext fun v ↦ by
    simp only [SequenceSpace.WeightedLp.ofBddAbove_apply, SequenceSpace.WeightedLp.smul_apply,
      WeightedLipschitzSpace.coe_smul, RingHom.id_apply]; exact congrFun (diffMap_smul hG o a f) v
  norm_map' f := by
    rw [SequenceSpace.WeightedLp.norm_eq_ciSup_mul,
      WeightedLipschitzSpace.norm_eq_norm_toWeightedDiffLp,
      SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
    exact iSup_congr fun v ↦ by simp [weightedDiffWeight_eq_self o hc₀]
/-- Isometric isomorphism `D : (X₀, ‖·‖_X) ≃ₗᵢ[ℂ] c₀(V, c)`. -/
def weightedLittleLipschitzEquivWeightedC0 [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (c : V → ℝ) (hc : ∀ v, 0 < c v) (hc₀ : c o = 1) :
    WeightedLittleLipschitzSpace hG o c hc ≃ₗᵢ[ℂ] SequenceSpace.WeightedC0 c hc ℂ where
  toFun f := SequenceSpace.WeightedC0.ofTendsto (diffMap hG o f)
    (((comap_vertexLength_atTop_eq_cofinite hG o) ▸ f.tendsto_diff').congr'
      ((eventually_cofinite_ne o).mono fun v hv ↦
        congrArg (fun z : ℂ ↦ c v * ‖z‖) (diffMap_ne_root hG o f hv).symm))
  invFun x := WeightedLittleLipschitzSpace.ofTendstoCofinite (antidiffMap hG o x) (by
    refine x.tendsto_mul_norm.congr' ((eventually_cofinite_ne o).mono fun v hv ↦ ?_)
    have hdiff := congrFun (diffMap_antidiffMap hG o x) v
    rw [diffMap_ne_root hG o _ hv] at hdiff; exact congrArg (fun z : ℂ ↦ c v * ‖z‖) hdiff.symm)
  left_inv f := WeightedLittleLipschitzSpace.ext (congrFun (antidiffMap_diffMap hG o f))
  right_inv x := SequenceSpace.WeightedC0.ext (congrFun (diffMap_antidiffMap hG o x))
  map_add' f g := SequenceSpace.WeightedC0.ext fun v ↦ by
    simp only [SequenceSpace.WeightedC0.ofTendsto_apply, SequenceSpace.WeightedC0.add_apply,
      WeightedLittleLipschitzSpace.coe_add]; exact congrFun (diffMap_add hG o f g) v
  map_smul' a f := SequenceSpace.WeightedC0.ext fun v ↦ by
    simp only [SequenceSpace.WeightedC0.ofTendsto_apply, SequenceSpace.WeightedC0.smul_apply,
      WeightedLittleLipschitzSpace.coe_smul, RingHom.id_apply]
    exact congrFun (diffMap_smul hG o a f) v
  norm_map' f := by
    change ‖SequenceSpace.WeightedC0.ofTendsto (diffMap hG o f) _‖ = ‖f‖
    rw [SequenceSpace.WeightedC0.norm_eq_ciSup_mul,
      ← WeightedLittleLipschitzSpace.norm_toWeightedLipFun,
      WeightedLipschitzSpace.norm_eq_norm_toWeightedDiffLp,
      SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
    refine iSup_congr fun v ↦ ?_
    rw [SequenceSpace.WeightedC0.ofTendsto_apply,
      WeightedLipschitzSpace.toWeightedDiffLp_apply, weightedDiffWeight_eq_self o hc₀]; rfl
/-- Isometric isomorphism `(X, ‖·‖_X) ≃ₗᵢ[ℂ] ℓ^∞(V)`. -/
def weightedLipschitzEquivLp (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v)
    (hc₀ : c o = 1) : WeightedLipschitzSpace hG o c hc ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) ∞ :=
  (weightedLipschitzEquivWeightedLp hG o c hc hc₀).trans (weightedLpInftyEquivLp c hc)
/-- Isometric isomorphism `(X₀, ‖·‖_X) ≃ₗᵢ[ℂ] C₀(V, ℂ)`. -/
def weightedLittleLipschitzEquivC0 [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) (hc₀ : c o = 1) :
    WeightedLittleLipschitzSpace hG o c hc ≃ₗᵢ[ℂ] C₀(V, ℂ) :=
  (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).trans
    (SequenceSpace.WeightedC0.toC0Equiv (hw := hc) ℂ)
section IsoLemmas
variable {hG : G.IsTree} {o : V} {c : V → ℝ} {hc : ∀ v, 0 < c v} {hc₀ : c o = 1}
@[simp] theorem weightedLipschitzEquivWeightedLp_apply
    (f : WeightedLipschitzSpace hG o c hc) (v : V) :
    weightedLipschitzEquivWeightedLp hG o c hc hc₀ f v = diffMap hG o f v := by rfl
theorem weightedLipschitzEquivWeightedLp_symm_apply [DecidableEq V]
    (x : SequenceSpace.WeightedLp ∞ c hc ℂ) (v : V) :
    (weightedLipschitzEquivWeightedLp hG o c hc hc₀).symm x v =
      ∑ w ∈ hG.ancestorFinset o v, x w := antidiffMap_eq_sum hG o x v
@[simp] theorem weightedLittleLipschitzEquivWeightedC0_apply [G.LocallyFinite]
    (f : WeightedLittleLipschitzSpace hG o c hc) (v : V) :
    weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀ f v = diffMap hG o f v := by rfl
theorem weightedLittleLipschitzEquivWeightedC0_compat [G.LocallyFinite]
    (f : WeightedLittleLipschitzSpace hG o c hc) (v : V) :
    weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀ f v =
      weightedLipschitzEquivWeightedLp hG o c hc hc₀
        (WeightedLittleLipschitzSpace.toWeightedLip hG o c hc f) v := by
  rw [weightedLittleLipschitzEquivWeightedC0_apply, weightedLipschitzEquivWeightedLp_apply]; rfl
theorem weightedLittleLipschitzEquivWeightedC0_symm_apply [G.LocallyFinite] [DecidableEq V]
    (x : SequenceSpace.WeightedC0 c hc ℂ) (v : V) :
    (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).symm x v =
      ∑ w ∈ hG.ancestorFinset o v, x w := antidiffMap_eq_sum hG o x v
@[simp] theorem weightedLipschitzEquivLp_apply (f : WeightedLipschitzSpace hG o c hc) (v : V) :
    weightedLipschitzEquivLp hG o c hc hc₀ f v = (c v : ℂ) * diffMap hG o f v := by rfl
theorem weightedLipschitzEquivLp_symm_apply [DecidableEq V] (y : lp (fun _ : V ↦ ℂ) ∞) (v : V) :
    (weightedLipschitzEquivLp hG o c hc hc₀).symm y v =
      ∑ w ∈ hG.ancestorFinset o v, (c w : ℂ)⁻¹ * y w := by
  change (weightedLipschitzEquivWeightedLp hG o c hc hc₀).symm
    ((weightedLpInftyEquivLp c hc).symm y) v = _
  rw [weightedLipschitzEquivWeightedLp_symm_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [weightedLpInftyEquivLp_symm_apply]
@[simp] theorem weightedLittleLipschitzEquivC0_apply [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (f : WeightedLittleLipschitzSpace hG o c hc) (v : V) :
    weightedLittleLipschitzEquivC0 hG o c hc hc₀ f v = (c v : ℂ) * diffMap hG o f v := by
  change (SequenceSpace.WeightedC0.toC0Equiv (hw := hc) ℂ)
    (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀ f) v = _
  rw [SequenceSpace.WeightedC0.toC0Equiv_apply, weightedLittleLipschitzEquivWeightedC0_apply]; rfl
theorem weightedLittleLipschitzEquivC0_symm_apply [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] [DecidableEq V] (g : C₀(V, ℂ)) (v : V) :
    (weightedLittleLipschitzEquivC0 hG o c hc hc₀).symm g v =
      ∑ w ∈ hG.ancestorFinset o v, (c w : ℂ)⁻¹ * g w := by
  change (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).symm
    ((SequenceSpace.WeightedC0.toC0Equiv (hw := hc) ℂ).symm g) v = _
  rw [weightedLittleLipschitzEquivWeightedC0_symm_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [SequenceSpace.WeightedC0.toC0Equiv_symm_apply]; rfl
end IsoLemmas
end SequenceSpaceIsomorphisms

section BasisImages
variable {V : Type*} {G : SimpleGraph V}
/-- Sector indicator `χ_{S_w}` in `WeightedLittleLipschitzSpace hG o c hc`. -/
def sectorIndicatorWeightedLip (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v)
    (w : V) : WeightedLittleLipschitzSpace hG o c hc where
  toWeightedLipFun := ⟨sectorIndicatorFun hG o w, ⟨c w, by
    classical
    rintro _ ⟨⟨v, hv⟩, rfl⟩; dsimp only
    rw [sectorIndicatorFun_apply, sectorIndicatorFun_apply,
      indicator_sector_sub_treeParent hG hv w]
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Set.indicator_of_notMem (by simpa using hvw), norm_zero, mul_zero]; exact (hc w).le⟩⟩
  tendsto_diff' := tendsto_const_nhds.congr' <| Filter.eventually_comap.mpr <|
    Filter.mem_atTop_sets.mpr ⟨G.vertexLength o w + 1, fun _ _ v hv_len ↦ by
      classical
      have hvo : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv_len; omega
      change 0 = c v * ‖sectorIndicatorFun hG o w v -
        sectorIndicatorFun hG o w (hG.treeParent o v)‖
      rw [sectorIndicatorFun_apply, sectorIndicatorFun_apply,
        indicator_sector_sub_treeParent hG hvo w,
        Set.indicator_of_notMem (by rintro rfl; omega : v ∉ ({w} : Set V)), norm_zero, mul_zero]⟩
@[simp] theorem sectorIndicatorWeightedLip_apply (hG : G.IsTree) (o : V) (c : V → ℝ)
    (hc : ∀ v, 0 < c v) (w v : V) :
    sectorIndicatorWeightedLip hG o c hc w v = sectorIndicatorFun hG o w v := by rfl
/-- Singleton indicator `χ_{\{w\}}` in `WeightedLittleLipschitzSpace hG o c hc`. -/
def singletonIndicatorWeightedLip [G.LocallyFinite] (hG : G.IsTree) (o : V) (c : V → ℝ)
    (hc : ∀ v, 0 < c v) (w : V) : WeightedLittleLipschitzSpace hG o c hc where
  toWeightedLipFun := ⟨singletonIndicatorFun w, by
    classical
    refine ⟨∑ u ∈ insert w (hG.childrenFinset o w), c u, ?_⟩
    rintro _ ⟨⟨v, hv⟩, rfl⟩; dsimp only
    rw [singletonIndicatorFun_apply, singletonIndicatorFun_apply]
    by_cases hvw : v = w
    · subst hvw; rw [Set.indicator_of_mem (Set.mem_singleton v), Set.indicator_of_notMem
        (by simpa using (hG.adj_treeParent hv).ne), sub_zero, norm_one, mul_one]
      exact Finset.single_le_sum (fun u _ ↦ (hc u).le) (Finset.mem_insert_self v _)
    · rw [Set.indicator_of_notMem (by simpa using hvw), zero_sub, norm_neg]
      by_cases hpar : hG.treeParent o v = w
      · rw [hpar, Set.indicator_of_mem (Set.mem_singleton w), norm_one, mul_one]
        exact Finset.single_le_sum (fun u _ ↦ (hc u).le) (Finset.mem_insert_of_mem
          ((hG.mem_childrenFinset_iff).mpr ((hG.treeParent_eq_iff hv).mp hpar)))
      · rw [Set.indicator_of_notMem (by simpa using hpar), norm_zero, mul_zero]
        exact Finset.sum_nonneg fun u _ ↦ (hc u).le⟩
  tendsto_diff' := tendsto_const_nhds.congr' <| Filter.eventually_comap.mpr <|
    Filter.mem_atTop_sets.mpr ⟨G.vertexLength o w + 2, fun _ _ v hv_len ↦ by
      classical
      have hvo : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv_len; omega
      have hp : hG.treeParent o v ∉ ({w} : Set V) := fun h ↦ by
        rw [Set.mem_singleton_iff] at h
        have := hG.vertexLength_treeParent_add_one hvo; rw [h] at this; omega
      change 0 = c v * ‖singletonIndicatorFun w v - singletonIndicatorFun w (hG.treeParent o v)‖
      rw [singletonIndicatorFun_apply, singletonIndicatorFun_apply,
        Set.indicator_of_notMem (by rintro rfl; omega : v ∉ ({w} : Set V)),
        Set.indicator_of_notMem hp, sub_self, norm_zero, mul_zero]⟩
@[simp] theorem singletonIndicatorWeightedLip_apply [G.LocallyFinite] (hG : G.IsTree) (o : V)
    (c : V → ℝ) (hc : ∀ v, 0 < c v) (w v : V) :
    singletonIndicatorWeightedLip hG o c hc w v = singletonIndicatorFun w v := by rfl
private lemma diffMap_singleton_eq [G.LocallyFinite] (hG : G.IsTree) (o w v : V) (f : V → ℂ)
    (hf : ∀ x, f x = singletonIndicatorFun w x) : diffMap hG o f v =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v -
        ∑ u ∈ hG.childrenFinset o w, Set.indicator ({u} : Set V) (fun _ ↦ (1 : ℂ)) v := by
  classical
  have hfe : f = fun x ↦ Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) x :=
    funext fun x ↦ by rw [hf x, singletonIndicatorFun_apply]
  subst hfe; by_cases hv : v = o
  · subst hv; rw [diffMap_root]; exact indicator_singleton_root hG v w
  · rw [diffMap_ne_root hG o _ hv]; exact indicator_singleton_sub_treeParent hG hv w
/-- Weighted image identity: `D(χ_{S_w}) = e^{(w)}` in `SequenceSpace.WeightedC0`. -/
theorem weightedLittleLipschitzEquivWeightedC0_sectorIndicatorWeightedLip [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v)
    (hc₀ : c o = 1) (w : V) :
    weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀
        (sectorIndicatorWeightedLip hG o c hc w) = SequenceSpace.WeightedC0.single w (1 : ℂ) := by
  ext v; rw [weightedLittleLipschitzEquivWeightedC0_apply, SequenceSpace.WeightedC0.single_apply]
  have hd : diffMap hG o (sectorIndicatorWeightedLip hG o c hc w) v =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v := by
    by_cases hv : v = o
    · subst hv; rw [diffMap_root]; simp only [sectorIndicatorWeightedLip_apply,
        sectorIndicatorFun_apply]; exact indicator_sector_root hG v w
    · rw [diffMap_ne_root hG o _ hv]; simp only [sectorIndicatorWeightedLip_apply,
        sectorIndicatorFun_apply]; exact indicator_sector_sub_treeParent hG hv w
  rw [hd]; by_cases h : v = w <;> simp [h]
/-- Weighted inverse image identity: `D⁻¹(e^{(w)}) = χ_{S_w}`. -/
theorem weightedLittleLipschitzEquivWeightedC0_symm_single [G.LocallyFinite] [DecidableEq V]
    (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) (hc₀ : c o = 1) (w : V) :
    (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).symm
        (SequenceSpace.WeightedC0.single w (1 : ℂ)) = sectorIndicatorWeightedLip hG o c hc w :=
  (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).symm_apply_eq.mpr
    (weightedLittleLipschitzEquivWeightedC0_sectorIndicatorWeightedLip hG o c hc hc₀ w).symm
/-- Weighted image identity for `singletonIndicatorWeightedLip`. -/
theorem weightedLittleLipschitzEquivWeightedC0_singletonIndicatorWeightedLip [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v)
    (hc₀ : c o = 1) (w : V) :
    weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀
        (singletonIndicatorWeightedLip hG o c hc w) = SequenceSpace.WeightedC0.single w (1 : ℂ) -
      ∑ u ∈ hG.childrenFinset o w, SequenceSpace.WeightedC0.single u (1 : ℂ) := by
  ext v; rw [weightedLittleLipschitzEquivWeightedC0_apply, SequenceSpace.WeightedC0.sub_apply,
    SequenceSpace.WeightedC0.sum_apply, SequenceSpace.WeightedC0.single_apply]
  have hs : ∑ u ∈ hG.childrenFinset o w, (SequenceSpace.WeightedC0.single u (1 : ℂ) :
      SequenceSpace.WeightedC0 c hc ℂ) v = ∑ u ∈ hG.childrenFinset o w,
      Set.indicator ({u} : Set V) (fun _ ↦ (1 : ℂ)) v := Finset.sum_congr rfl fun u _ ↦ by
    rw [SequenceSpace.WeightedC0.single_apply]; by_cases h : v = u <;> simp [h]
  rw [hs, show (Pi.single w (1 : ℂ) : V → ℂ) v = Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v
    by by_cases h : v = w <;> simp [h]]
  exact diffMap_singleton_eq hG o w v _ (singletonIndicatorWeightedLip_apply hG o c hc w)
/-- Weighted inverse image identity for `singletonIndicatorWeightedLip`. -/
theorem weightedLittleLipschitzEquivWeightedC0_symm_partial [G.LocallyFinite] [DecidableEq V]
    (hG : G.IsTree) (o : V) (c : V → ℝ) (hc : ∀ v, 0 < c v) (hc₀ : c o = 1) (w : V) :
    (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).symm
        (SequenceSpace.WeightedC0.single w (1 : ℂ) -
          ∑ u ∈ hG.childrenFinset o w, SequenceSpace.WeightedC0.single u (1 : ℂ)) =
      singletonIndicatorWeightedLip hG o c hc w :=
  (weightedLittleLipschitzEquivWeightedC0 hG o c hc hc₀).symm_apply_eq.mpr
    (weightedLittleLipschitzEquivWeightedC0_singletonIndicatorWeightedLip hG o c hc hc₀ w).symm
/-- Unweighted `ℓ^∞` image identity: `lipschitzEquivLp (toLip (sectorIndicatorLip w))`. -/
theorem lipschitzEquivLp_sectorIndicatorLip [DecidableEq V] (hG : G.IsTree) (o w : V) :
    LipschitzSpace.lipschitzEquivLp hG o
        (LittleLipschitzSpace.toLip hG o (sectorIndicatorLip hG o w)) =
      lp.single (E := fun _ : V ↦ ℂ) ∞ w (1 : ℂ) := by
  refine lp.ext (funext fun v ↦ ?_)
  change diffMap hG o (sectorIndicatorLip hG o w) v = _
  rw [diffMap_sectorIndicatorLip, lp.single_apply]; by_cases h : v = w <;> simp [h]
/-- Unweighted `ℓ^∞` inverse image identity for `lp.single ∞ w 1`. -/
theorem lipschitzEquivLp_symm_single [DecidableEq V] (hG : G.IsTree) (o w : V) :
    (LipschitzSpace.lipschitzEquivLp hG o).symm (lp.single (E := fun _ : V ↦ ℂ) ∞ w (1 : ℂ)) =
      LittleLipschitzSpace.toLip hG o (sectorIndicatorLip hG o w) :=
  (LipschitzSpace.lipschitzEquivLp hG o).symm_apply_eq.mpr
    (lipschitzEquivLp_sectorIndicatorLip hG o w).symm
/-- Unweighted `ℓ^∞` image identity for `singletonIndicatorLip`. -/
theorem lipschitzEquivLp_singletonIndicatorLip [G.LocallyFinite] [DecidableEq V]
    (hG : G.IsTree) (o w : V) :
    LipschitzSpace.lipschitzEquivLp hG o
        (LittleLipschitzSpace.toLip hG o (singletonIndicatorLip hG o w)) =
      lp.single (E := fun _ : V ↦ ℂ) ∞ w (1 : ℂ) -
        ∑ u ∈ hG.childrenFinset o w, lp.single (E := fun _ : V ↦ ℂ) ∞ u (1 : ℂ) := by
  refine lp.ext (funext fun v ↦ ?_)
  have hsum : ∀ s : Finset V, (∑ u ∈ s, lp.single (E := fun _ : V ↦ ℂ) ∞ u (1 : ℂ)) v =
      ∑ u ∈ s, Set.indicator ({u} : Set V) (fun _ ↦ (1 : ℂ)) v := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, lp.coeFn_add,
        Pi.add_apply, ih, lp.single_apply]; congr 1; by_cases h : v = u <;> simp [h]
  change diffMap hG o (LittleLipschitzSpace.toLip hG o (singletonIndicatorLip hG o w)) v = _
  rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, hsum, show (Pi.single w (1 : ℂ) : V → ℂ) v =
    Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v by by_cases h : v = w <;> simp [h]]
  exact diffMap_singleton_eq hG o w v _ (singletonIndicatorLip_apply hG o w)
/-- Unweighted `ℓ^∞` inverse image identity for `singletonIndicatorLip`. -/
theorem lipschitzEquivLp_symm_partial [G.LocallyFinite] [DecidableEq V]
    (hG : G.IsTree) (o w : V) :
    (LipschitzSpace.lipschitzEquivLp hG o).symm
        (lp.single (E := fun _ : V ↦ ℂ) ∞ w (1 : ℂ) -
          ∑ u ∈ hG.childrenFinset o w, lp.single (E := fun _ : V ↦ ℂ) ∞ u (1 : ℂ)) =
      LittleLipschitzSpace.toLip hG o (singletonIndicatorLip hG o w) :=
  (LipschitzSpace.lipschitzEquivLp hG o).symm_apply_eq.mpr
    (lipschitzEquivLp_singletonIndicatorLip hG o w).symm
end BasisImages

section NonVacuityWitness

/-- Joint non-vacuity witness for weighted Lipschitz spaces on `(SimpleGraph.hasse ℕ, 0)` with
the non-constant positive weight `c(j) = j + 1` (`c 0 = 1`, `c 1 = 2 ≠ 1`): both
`WeightedLipschitzSpace` and `WeightedLittleLipschitzSpace` are nontrivial, complete, and
isometrically isomorphic to `lp _ ∞` and `C₀(ℕ, ℂ)`. -/
theorem exists_nontrivial_weightedLittleLipschitzSpace_hasse_nat :
    let c : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
    let hc : ∀ j : ℕ, 0 < c j := fun j ↦ by positivity
    IsPaperRootedTree (hasse ℕ) isTree_hasse_nat 0 ∧
      c 0 = 1 ∧ c 1 ≠ 1 ∧
      Nontrivial (WeightedLittleLipschitzSpace isTree_hasse_nat 0 c hc) ∧
      Nontrivial (WeightedLipschitzSpace isTree_hasse_nat 0 c hc) := by
  intro c hc
  have h1_ne : singletonIndicatorWeightedLip isTree_hasse_nat 0 c hc 1 ≠ 0 := fun h ↦ by
    have hval := congrArg (fun f ↦ f 1) h
    simp [singletonIndicatorWeightedLip_apply] at hval
  refine ⟨isPaperRootedTree_hasse_nat, by simp [c], by norm_num [c],
    ⟨⟨singletonIndicatorWeightedLip isTree_hasse_nat 0 c hc 1, 0, h1_ne⟩⟩,
    ⟨⟨(WeightedLittleLipschitzSpace.toWeightedLip isTree_hasse_nat 0 c hc)
        (singletonIndicatorWeightedLip isTree_hasse_nat 0 c hc 1), 0, fun h ↦
      h1_ne ((WeightedLittleLipschitzSpace.toWeightedLip isTree_hasse_nat 0 c hc).injective h)⟩⟩⟩

end NonVacuityWitness
end Papers.arxiv_2505_02397
