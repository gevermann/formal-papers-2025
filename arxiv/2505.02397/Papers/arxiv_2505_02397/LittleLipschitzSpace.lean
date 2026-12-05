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

public import Papers.arxiv_2505_02397.LipschitzSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Little Lipschitz Space of a Rooted Tree and `C_0(T, \mathbb{C})` Isometry

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 2, lines 206–244 and 286).

## Main declarations

- `Papers.arxiv_2505_02397.LittleLipschitzSpace`: $\mathcal{L}_0(T)$ consisting of functions in
  $\mathcal{L}(T)$ whose parent differences vanish along `comap (G.vertexLength o) atTop`.
- `Papers.arxiv_2505_02397.LittleLipschitzSpace.toLip`,
  `Papers.arxiv_2505_02397.LittleLipschitzSpace.littleLipschitzSubmodule`,
  `Papers.arxiv_2505_02397.LittleLipschitzSpace.isClosed_littleLipschitzSubmodule`: isometric
  embedding of $\mathcal{L}_0(T)$ as a closed subspace of $\mathcal{L}(T)$ (`[CoEas2010]`).
- `Papers.arxiv_2505_02397.LittleLipschitzSpace.littleLipschitzEquivC0`: Remark 2.1 isometric
  isomorphism `D : \mathcal{L}_0(T) \simeq_{\ell_i} C_0(T, \mathbb{C})`.
- `Papers.arxiv_2505_02397.LittleLipschitzSpace.separableSpace_c0_of_countable`,
  `Papers.arxiv_2505_02397.LittleLipschitzSpace.separableSpace_littleLipschitzSpace`: separability
  of $\mathcal{L}_0(T)$ for any locally finite rooted tree (`[CoEas2010]`).

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 2 (`\label{Sec_2:preliminar}`, lines 206–215) and Remark 2.1 (`\label{Rem:1-isom}`,
  lines 218–244).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter SimpleGraph Topology
open scoped ZeroAtInfty

section LittleLipschitzSpaceDef

variable {V : Type*} {G : SimpleGraph V}

/-- The little Lipschitz space $\mathcal{L}_0(T)$ of a rooted tree `(G, o)`, consisting of
functions in $\mathcal{L}(T)$ whose edge differences `‖f v - f v⁻‖` vanish as `|v| → ∞`. -/
structure LittleLipschitzSpace (hG : G.IsTree) (o : V) : Type _ where
  /-- Underlying function `V → ℂ`. -/
  toFun : V → ℂ
  /-- Edge differences are bounded above over `v ≠ o`. -/
  bddAbove_diff' : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    ‖toFun v.1 - toFun (hG.treeParent o v.1)‖)
  /-- Edge differences vanish as `G.vertexLength o v → ∞`. -/
  tendsto_diff' : Tendsto (fun v : V ↦ ‖toFun v - toFun (hG.treeParent o v)‖)
    (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)

namespace LittleLipschitzSpace

variable {hG : G.IsTree} {o : V}

instance instFunLike : FunLike (LittleLipschitzSpace hG o) V ℂ where
  coe := LittleLipschitzSpace.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : LittleLipschitzSpace hG o} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- Underlying Lipschitz function in `LipschitzSpace hG o`. -/
def toLipFun (f : LittleLipschitzSpace hG o) : LipschitzSpace hG o :=
  ⟨f.toFun, f.bddAbove_diff'⟩

@[simp]
theorem toLipFun_apply (f : LittleLipschitzSpace hG o) (v : V) : f.toLipFun v = f v := rfl

theorem toLipFun_injective : Function.Injective (toLipFun (hG := hG) (o := o)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v

theorem bddAbove_diff (f : LittleLipschitzSpace hG o) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖) :=
  f.bddAbove_diff'

theorem tendsto_diff (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) :=
  f.tendsto_diff'

theorem bddAbove_of_tendsto_cofinite {g : V → ℝ} (hg : Tendsto g Filter.cofinite (𝓝 0)) :
    BddAbove (Set.range g) := by
  have hg_norm : Tendsto (fun v : V ↦ ‖g v‖) Filter.cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hg
  have hfin : {v : V | ¬ ‖g v‖ < 1}.Finite :=
    eventually_cofinite.mp (hg_norm.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := (hfin.image g).bddAbove
  refine ⟨max 1 M, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases hv : ¬ ‖g v‖ < 1
  · exact le_max_of_le_right (hM ⟨v, hv, rfl⟩)
  · exact le_max_of_le_left ((le_abs_self (g v)).trans (not_not.mp hv).le)

/-- Construct `LittleLipschitzSpace hG o` on a locally finite tree from vanishing differences along
`Filter.comap (G.vertexLength o) Filter.atTop`. -/
def ofTendsto [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) : LittleLipschitzSpace hG o where
  toFun := f
  bddAbove_diff' := by
    rw [comap_vertexLength_atTop_eq_cofinite hG o] at hf
    obtain ⟨M, hM⟩ := bddAbove_of_tendsto_cofinite hf
    exact ⟨M, by rintro _ ⟨⟨v, _⟩, rfl⟩; exact hM ⟨v, rfl⟩⟩
  tendsto_diff' := hf

@[simp]
theorem ofTendsto_apply [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) (v : V) :
    ofTendsto f hf v = f v := rfl

/-- Construct `LittleLipschitzSpace hG o` on a locally finite tree from vanishing differences along
`Filter.cofinite`. -/
def ofTendstoCofinite [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖) Filter.cofinite (𝓝 0)) :
    LittleLipschitzSpace hG o :=
  ofTendsto f (by rwa [comap_vertexLength_atTop_eq_cofinite hG o])

@[simp]
theorem ofTendstoCofinite_apply [G.LocallyFinite] (f : V → ℂ)
    (hf : Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖) Filter.cofinite (𝓝 0)) (v : V) :
    ofTendstoCofinite f hf v = f v := rfl

theorem tendsto_add (f g : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖(⇑f + ⇑g) v - (⇑f + ⇑g) (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (by simpa using f.tendsto_diff'.add g.tendsto_diff')
  calc ‖(f v + g v) - (f (hG.treeParent o v) + g (hG.treeParent o v))‖
      = ‖(f v - f (hG.treeParent o v)) + (g v - g (hG.treeParent o v))‖ := by ring_nf
    _ ≤ ‖f v - f (hG.treeParent o v)‖ + ‖g v - g (hG.treeParent o v)‖ := norm_add_le _ _

theorem tendsto_neg (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖(-⇑f) v - (-⇑f) (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  refine f.tendsto_diff'.congr fun v ↦ ?_
  change ‖f v - f (hG.treeParent o v)‖ = ‖-f v - -f (hG.treeParent o v)‖
  rw [neg_sub_neg, norm_sub_rev]

theorem tendsto_sub (f g : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖(⇑f - ⇑g) v - (⇑f - ⇑g) (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (by simpa using f.tendsto_diff'.add g.tendsto_diff')
  calc ‖(f v - g v) - (f (hG.treeParent o v) - g (hG.treeParent o v))‖
      = ‖(f v - f (hG.treeParent o v)) - (g v - g (hG.treeParent o v))‖ := by ring_nf
    _ ≤ ‖f v - f (hG.treeParent o v)‖ + ‖g v - g (hG.treeParent o v)‖ := norm_sub_le _ _

theorem tendsto_nsmul (n : ℕ) (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖(n • ⇑f) v - (n • ⇑f) (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := (n : ℝ))).mul f.tendsto_diff')
  change ‖n • f v - n • f (hG.treeParent o v)‖ ≤ (n : ℝ) * ‖f v - f (hG.treeParent o v)‖
  rw [← smul_sub]
  exact norm_nsmul_le

theorem tendsto_zsmul (n : ℤ) (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖(n • ⇑f) v - (n • ⇑f) (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := ‖n‖)).mul f.tendsto_diff')
  change ‖n • f v - n • f (hG.treeParent o v)‖ ≤ ‖n‖ * ‖f v - f (hG.treeParent o v)‖
  rw [← smul_sub]
  exact norm_zsmul_le n _

theorem tendsto_smul (c : ℂ) (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖(c • ⇑f) v - (c • ⇑f) (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := ‖c‖)).mul f.tendsto_diff')
  change ‖c • f v - c • f (hG.treeParent o v)‖ ≤ ‖c‖ * ‖f v - f (hG.treeParent o v)‖
  rw [← smul_sub, norm_smul]

instance instAddCommGroup : AddCommGroup (LittleLipschitzSpace hG o) where
  zero := ⟨0, bddAbove_diff_zero hG o, by simpa using tendsto_const_nhds⟩
  add f g := ⟨⇑f + ⇑g, bddAbove_diff_add f.bddAbove_diff' g.bddAbove_diff', tendsto_add f g⟩
  neg f := ⟨-⇑f, bddAbove_diff_neg f.bddAbove_diff', tendsto_neg f⟩
  sub f g := ⟨⇑f - ⇑g, bddAbove_diff_sub f.bddAbove_diff' g.bddAbove_diff', tendsto_sub f g⟩
  nsmul n f := ⟨n • ⇑f, bddAbove_diff_nsmul n f.bddAbove_diff', tendsto_nsmul n f⟩
  zsmul n f := ⟨n • ⇑f, bddAbove_diff_zsmul n f.bddAbove_diff', tendsto_zsmul n f⟩
  add_assoc f g h := ext fun v ↦ add_assoc (f v) (g v) (h v)
  zero_add f := ext fun v ↦ zero_add (f v)
  add_zero f := ext fun v ↦ add_zero (f v)
  nsmul_zero f := ext fun v ↦ zero_nsmul (f v)
  nsmul_succ n f := ext fun v ↦ succ_nsmul (f v) n
  zsmul_zero' f := ext fun v ↦ zero_zsmul (f v)
  zsmul_succ' n f := ext fun v ↦ by
    change (((n + 1 : ℕ) : ℤ) • f v) = (n : ℤ) • f v + f v
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun v ↦ by
    change (Int.negSucc n • f v) = -((n.succ : ℤ) • f v)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := ext fun v ↦ neg_add_cancel (f v)
  add_comm f g := ext fun v ↦ add_comm (f v) (g v)
  sub_eq_add_neg f g := ext fun v ↦ sub_eq_add_neg (f v) (g v)

instance instNorm : Norm (LittleLipschitzSpace hG o) where
  norm f := ‖f.toLipFun‖

instance instNormedAddCommGroup : NormedAddCommGroup (LittleLipschitzSpace hG o) where
  dist f g := dist f.toLipFun g.toLipFun
  edist f g := edist f.toLipFun g.toLipFun
  dist_self f := dist_self f.toLipFun
  dist_comm f g := dist_comm f.toLipFun g.toLipFun
  dist_triangle f g h := dist_triangle f.toLipFun g.toLipFun h.toLipFun
  edist_dist f g := edist_dist f.toLipFun g.toLipFun
  eq_of_dist_eq_zero h := toLipFun_injective (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toLipFun g.toLipFun = ‖(-f + g).toLipFun‖
    have hfg : (-f + g).toLipFun = -f.toLipFun + g.toLipFun := LipschitzSpace.ext fun _ ↦ rfl
    rw [hfg]; exact dist_eq_norm_neg_add f.toLipFun g.toLipFun

instance instModule : Module ℂ (LittleLipschitzSpace hG o) where
  smul c f := ⟨c • ⇑f, bddAbove_diff_smul c f.bddAbove_diff', tendsto_smul c f⟩
  one_smul f := ext fun v ↦ one_smul ℂ (f v)
  mul_smul a b f := ext fun v ↦ mul_smul a b (f v)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun v ↦ smul_add a (f v) (g v)
  add_smul a b f := ext fun v ↦ add_smul a b (f v)
  zero_smul f := ext fun v ↦ zero_smul ℂ (f v)

instance instNormedSpace : NormedSpace ℂ (LittleLipschitzSpace hG o) where
  norm_smul_le c f := by
    change ‖(c • f).toLipFun‖ ≤ ‖c‖ * ‖f.toLipFun‖
    have hcf : (c • f).toLipFun = c • f.toLipFun := LipschitzSpace.ext fun _ ↦ rfl
    rw [hcf]; exact norm_smul_le c f.toLipFun

@[simp] theorem coe_zero : ⇑(0 : LittleLipschitzSpace hG o) = 0 := rfl
@[simp] theorem coe_add (f g : LittleLipschitzSpace hG o) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : LittleLipschitzSpace hG o) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : LittleLipschitzSpace hG o) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℂ) (f : LittleLipschitzSpace hG o) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem coe_sum {κ : Type*} (s : Finset κ) (F : κ → LittleLipschitzSpace hG o) :
    ⇑(∑ k ∈ s, F k) = ∑ k ∈ s, ⇑(F k) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    LittleLipschitzSpace hG o →+ (V → ℂ)) F s

@[simp] theorem zero_apply (v : V) : (0 : LittleLipschitzSpace hG o) v = 0 := rfl
@[simp] theorem add_apply (f g : LittleLipschitzSpace hG o) (v : V) : (f + g) v = f v + g v := rfl
@[simp] theorem neg_apply (f : LittleLipschitzSpace hG o) (v : V) : (-f) v = -f v := rfl
@[simp] theorem sub_apply (f g : LittleLipschitzSpace hG o) (v : V) : (f - g) v = f v - g v := rfl
@[simp] theorem smul_apply (c : ℂ) (f : LittleLipschitzSpace hG o) (v : V) :
    (c • f) v = c • f v := rfl
@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → LittleLipschitzSpace hG o)
    (v : V) : (∑ k ∈ s, F k) v = ∑ k ∈ s, F k v := by simp [coe_sum]

theorem norm_toLipFun (f : LittleLipschitzSpace hG o) : ‖f.toLipFun‖ = ‖f‖ := rfl

theorem norm_def (f : LittleLipschitzSpace hG o) :
    ‖f‖ = max ‖f o‖ (⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖) :=
  f.toLipFun.norm_def

/-- Canonical linear isometric embedding $\mathcal{L}_0(T) \hookrightarrow \mathcal{L}(T)$. -/
def toLip (hG : G.IsTree) (o : V) :
    LittleLipschitzSpace hG o →ₗᵢ[ℂ] LipschitzSpace hG o where
  toFun := toLipFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem toLip_apply (f : LittleLipschitzSpace hG o) (v : V) : toLip hG o f v = f v := rfl

/-- The little Lipschitz space as a `Submodule ℂ (LipschitzSpace hG o)`. -/
def littleLipschitzSubmodule (hG : G.IsTree) (o : V) : Submodule ℂ (LipschitzSpace hG o) where
  carrier := {f : LipschitzSpace hG o |
    Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)}
  add_mem' {f g} hf hg := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) (by simpa using hf.add hg)
    calc ‖(f + g) v - (f + g) (hG.treeParent o v)‖
        = ‖(f v - f (hG.treeParent o v)) + (g v - g (hG.treeParent o v))‖ := by
          simp; ring_nf
      _ ≤ ‖f v - f (hG.treeParent o v)‖ + ‖g v - g (hG.treeParent o v)‖ := norm_add_le _ _
  zero_mem' := by simpa using tendsto_const_nhds
  smul_mem' c f hf := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := ‖c‖)).mul hf)
    simp only [LipschitzSpace.smul_apply, ← smul_sub, norm_smul, le_refl]

@[simp]
theorem mem_littleLipschitzSubmodule_iff (f : LipschitzSpace hG o) :
    f ∈ littleLipschitzSubmodule hG o ↔
      Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) :=
  Iff.rfl

theorem mem_littleLipschitzSubmodule_iff_tendsto_cofinite [G.LocallyFinite]
    (f : LipschitzSpace hG o) :
    f ∈ littleLipschitzSubmodule hG o ↔
      Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖) Filter.cofinite (𝓝 0) := by
  rw [mem_littleLipschitzSubmodule_iff, comap_vertexLength_atTop_eq_cofinite hG o]

theorem range_toLip_eq_littleLipschitzSubmodule :
    Set.range (toLip hG o) = (littleLipschitzSubmodule hG o : Set (LipschitzSpace hG o)) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩; exact g.tendsto_diff'
  · intro hf; exact ⟨⟨f.toFun, f.bddAbove_diff', hf⟩, rfl⟩

/-- $\mathcal{L}_0(T)$ is closed in $\mathcal{L}(T)$ (`[CoEas2010]`). -/
theorem isClosed_littleLipschitzSubmodule (hG : G.IsTree) (o : V) :
    IsClosed (littleLipschitzSubmodule hG o : Set (LipschitzSpace hG o)) := by
  refine IsSeqClosed.isClosed fun u f hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_littleLipschitzSubmodule_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  have hKu : ‖u K - f‖ < ε / 2 := by simpa [dist_eq_norm] using hK K le_rfl
  have huK : Tendsto (fun v : V ↦ ‖u K v - u K (hG.treeParent o v)‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := hu K
  filter_upwards [huK.eventually (gt_mem_nhds (half_pos hε))] with v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hdiff : ‖f v - f (hG.treeParent o v)‖ ≤
      ‖(f - u K) v - (f - u K) (hG.treeParent o v)‖ + ‖u K v - u K (hG.treeParent o v)‖ := by
    calc ‖f v - f (hG.treeParent o v)‖
        = ‖((f - u K) v - (f - u K) (hG.treeParent o v)) +
            (u K v - u K (hG.treeParent o v))‖ := by
          simp only [LipschitzSpace.sub_apply]; ring_nf
      _ ≤ _ := norm_add_le _ _
  have h1 : ‖(f - u K) v - (f - u K) (hG.treeParent o v)‖ ≤ ‖f - u K‖ :=
    (f - u K).norm_diff_parent_le_of_all v
  have hnorm : ‖f - u K‖ < ε / 2 := by simpa [norm_sub_rev] using hKu
  linarith

instance instCompleteSpace : CompleteSpace (LittleLipschitzSpace hG o) := by
  let e : LittleLipschitzSpace hG o ≃ᵢ littleLipschitzSubmodule hG o :=
    { toFun := fun f ↦ ⟨toLip hG o f, f.tendsto_diff'⟩
      invFun := fun g ↦ ⟨g.1.toFun, g.1.bddAbove_diff', g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have _ : CompleteSpace (littleLipschitzSubmodule hG o) :=
    (isClosed_littleLipschitzSubmodule hG o).completeSpace_coe
  exact e.completeSpace_iff.mpr inferInstance

theorem tendsto_diffMap_cofinite_of_little [G.LocallyFinite] (f : LittleLipschitzSpace hG o) :
    Tendsto (diffMap hG o f) Filter.cofinite (𝓝 0) := by
  have h1 : Tendsto (fun v : V ↦ ‖f v - f (hG.treeParent o v)‖) Filter.cofinite (𝓝 0) := by
    rw [← comap_vertexLength_atTop_eq_cofinite hG o]; exact f.tendsto_diff'
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine h1.congr' ((eventually_cofinite_ne o).mono fun v hv ↦ ?_)
  dsimp only
  rw [diffMap_ne_root hG o f hv]

/-- Remark 2.1: the isometric isomorphism
`D : (\mathcal{L}_0(T), \|\cdot\|_{\mathcal{L}}) \simeq_{\ell_i} (C_0(T, \mathbb{C}), \infty)`
for any locally finite rooted tree `(G, o)` with discrete vertex topology. -/
def littleLipschitzEquivC0 [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    LittleLipschitzSpace hG o ≃ₗᵢ[ℂ] C₀(V, ℂ) where
  toFun f := ZeroAtInftyContinuousMap.mkOfDiscrete (diffMap hG o f)
    (tendsto_diffMap_cofinite_of_little f)
  invFun x := ofTendstoCofinite (antidiffMap hG o x) (by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp x.tendsto_cofinite).congr'
      ((eventually_cofinite_ne o).mono fun v hv ↦ ?_)
    have hdiff := congrFun (diffMap_antidiffMap hG o x) v
    rw [diffMap_ne_root hG o _ hv] at hdiff
    dsimp only
    rw [hdiff])
  left_inv f := ext fun v ↦ by
    simp only [ofTendstoCofinite_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    exact congrFun (antidiffMap_diffMap hG o f) v
  right_inv x := by
    ext v
    simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    exact congrFun (diffMap_antidiffMap hG o x) v
  map_add' f g := by
    ext v
    simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add,
      Pi.add_apply, coe_add]
    exact congrFun (diffMap_add hG o f g) v
  map_smul' c f := by
    ext v
    simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_smul,
      Pi.smul_apply, coe_smul, RingHom.id_apply]
    exact congrFun (diffMap_smul hG o c f) v
  norm_map' f := by
    change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (diffMap hG o f) _‖ = ‖f.toLipFun‖
    rw [LipschitzSpace.norm_eq_norm_toDiffLp, lp.norm_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).mpr
        fun v ↦ ?_
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact le_ciSup (f.toLipFun.bddAbove_diffMap) v
    · refine Real.iSup_le (fun v ↦ ?_) (norm_nonneg _)
      have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm
        (ZeroAtInftyContinuousMap.mkOfDiscrete (diffMap hG o f)
          (tendsto_diffMap_cofinite_of_little f)) v
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete] at hle
      exact hle

@[simp]
theorem littleLipschitzEquivC0_apply [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (f : LittleLipschitzSpace hG o) (v : V) :
    littleLipschitzEquivC0 hG o f v = diffMap hG o f v := by
  simp [littleLipschitzEquivC0]

theorem littleLipschitzEquivC0_compat [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (f : LittleLipschitzSpace hG o) (v : V) :
    littleLipschitzEquivC0 hG o f v = LipschitzSpace.lipschitzEquivLp hG o (toLip hG o f) v := by
  rw [littleLipschitzEquivC0_apply]
  rfl

theorem littleLipschitzEquivC0_symm_apply [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] [DecidableEq V] (x : C₀(V, ℂ)) (v : V) :
    (littleLipschitzEquivC0 hG o).symm x v = ∑ w ∈ hG.ancestorFinset o v, x w :=
  antidiffMap_eq_sum hG o x v

theorem littleLipschitzEquivC0_symm_apply_root [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (x : C₀(V, ℂ)) :
    (littleLipschitzEquivC0 hG o).symm x o = x o :=
  antidiffMap_root hG o x

theorem littleLipschitzEquivC0_symm_apply_ne [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (x : C₀(V, ℂ)) {v : V} (hv : v ≠ o) :
    (littleLipschitzEquivC0 hG o).symm x v =
      x v + (littleLipschitzEquivC0 hG o).symm x (hG.treeParent o v) :=
  antidiffMap_eq_add_treeParent hG o x hv

/-- Separability of `C₀(V, ℂ)` for any countable discrete vertex type `V`. -/
theorem separableSpace_c0_of_countable [TopologicalSpace V] [DiscreteTopology V] [Countable V] :
    TopologicalSpace.SeparableSpace C₀(V, ℂ) := by
  classical
  set S : Set C₀(V, ℂ) := ⋃ w : V, Set.range (ZeroAtInftyContinuousMap.singleCLM ℂ w)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun w ↦
    TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℂ w).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun w _ ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨w, f w,
          ZeroAtInftyContinuousMap.singleCLM_apply w (f w)⟩))

/-- Separability of `LittleLipschitzSpace hG o` for any locally finite rooted tree `(G, o)`
(`[CoEas2010]`). -/
theorem separableSpace_littleLipschitzSpace [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    TopologicalSpace.SeparableSpace (LittleLipschitzSpace hG o) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : Countable V := hG.countable_of_locallyFinite
  have _ : TopologicalSpace.SeparableSpace C₀(V, ℂ) := separableSpace_c0_of_countable
  let e := littleLipschitzEquivC0 hG o
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

end LittleLipschitzSpace

end LittleLipschitzSpaceDef

end Papers.arxiv_2505_02397
