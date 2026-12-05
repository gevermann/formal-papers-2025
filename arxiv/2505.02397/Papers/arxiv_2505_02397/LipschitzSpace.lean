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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2505_02397.TreePaths
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lipschitz and Little Lipschitz Spaces of a Rooted Tree and the Isometric Isomorphism `D`

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 2, lines 201–245 and 286).

## Main declarations

- `Papers.arxiv_2505_02397.diffMap`, `Papers.arxiv_2505_02397.antidiffMap`: discrete difference
  and root-path partial-sum operators on `V → ℂ`.
- `Papers.arxiv_2505_02397.LipschitzSpace`: $\mathcal{L}(T)$ endowed with the Banach norm
  `‖f‖ = max ‖f o‖ (⨆ v ≠ o, ‖f v - f v⁻‖)` (`eq:norm_L`), Remark 2.1 isometric isomorphism
  `lipschitzEquivLp`, coordinate bound `norm_apply_le_vertexLength_add_one_mul`, and
  `not_separableSpace_lipschitzSpace`.
- `Papers.arxiv_2505_02397.LittleLipschitzSpace`,
  `Papers.arxiv_2505_02397.LittleLipschitzSpace.littleLipschitzSubmodule`: $\mathcal{L}_0(T)$ as
  a closed separable Banach subspace of $\mathcal{L}(T)$, together with Remark 2.1's isometric
  isomorphism `littleLipschitzEquivC0 : \mathcal{L}_0(T) \simeq_{\ell_i} C_0(T, \mathbb{C})`.

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 2 (`\label{Sec_2:preliminar}`, lines 201–216).
- Remark 2.1 (`\label{Rem:1-isom}`, lines 218–244) and line 286.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter SimpleGraph Topology
open scoped ENNReal ZeroAtInfty

section DiffAndAntidiff

variable {V : Type*} {G : SimpleGraph V}

/-- Discrete tree difference operator `D` on arbitrary functions `V → ℂ`: sends `f` to
`f o` at the root and `f v - f v⁻` at non-root vertices `v ≠ o`. -/
def diffMap (hG : G.IsTree) (o : V) (f : V → ℂ) (v : V) : ℂ := by
  classical exact if v = o then f o else f v - f (hG.treeParent o v)

@[simp]
theorem diffMap_root (hG : G.IsTree) (o : V) (f : V → ℂ) :
    diffMap hG o f o = f o := by classical simp [diffMap]

@[simp]
theorem diffMap_ne_root (hG : G.IsTree) (o : V) (f : V → ℂ) {v : V} (hv : v ≠ o) :
    diffMap hG o f v = f v - f (hG.treeParent o v) := by classical simp [diffMap, hv]

@[simp]
theorem diffMap_zero (hG : G.IsTree) (o : V) : diffMap hG o 0 = 0 := by
  ext v; by_cases hv : v = o <;> simp [hv]

@[simp]
theorem diffMap_add (hG : G.IsTree) (o : V) (f g : V → ℂ) :
    diffMap hG o (f + g) = diffMap hG o f + diffMap hG o g := by
  ext v; by_cases hv : v = o <;> simp [hv]; ring

@[simp]
theorem diffMap_neg (hG : G.IsTree) (o : V) (f : V → ℂ) :
    diffMap hG o (-f) = -diffMap hG o f := by
  ext v; by_cases hv : v = o <;> simp [hv]; ring

@[simp]
theorem diffMap_sub (hG : G.IsTree) (o : V) (f g : V → ℂ) :
    diffMap hG o (f - g) = diffMap hG o f - diffMap hG o g := by
  ext v; by_cases hv : v = o <;> simp [hv]; ring

@[simp]
theorem diffMap_smul (hG : G.IsTree) (o : V) (c : ℂ) (f : V → ℂ) :
    diffMap hG o (c • f) = c • diffMap hG o f := by
  ext v; by_cases hv : v = o <;> simp [hv]; ring

/-- Path-sum antidifference operator `D⁻¹` on arbitrary functions `V → ℂ`: sums `x w` over the
unique root-to-`v` path `hG.ancestorFinset o v`. -/
def antidiffMap (hG : G.IsTree) (o : V) (x : V → ℂ) (v : V) : ℂ := by
  classical exact ∑ w ∈ hG.ancestorFinset o v, x w

theorem antidiffMap_eq_sum [DecidableEq V] (hG : G.IsTree) (o : V) (x : V → ℂ) (v : V) :
    antidiffMap hG o x v = ∑ w ∈ hG.ancestorFinset o v, x w := by
  unfold antidiffMap
  refine Finset.sum_congr (Finset.ext fun w ↦ ?_) fun _ _ ↦ rfl
  simp [hG.mem_ancestorFinset_iff]

@[simp]
theorem antidiffMap_root (hG : G.IsTree) (o : V) (x : V → ℂ) :
    antidiffMap hG o x o = x o := by
  classical simp [antidiffMap]

theorem antidiffMap_eq_add_treeParent (hG : G.IsTree) (o : V) (x : V → ℂ) {v : V} (hv : v ≠ o) :
    antidiffMap hG o x v = x v + antidiffMap hG o x (hG.treeParent o v) := by
  classical
  rw [antidiffMap_eq_sum, antidiffMap_eq_sum]
  exact sum_ancestorFinset_eq_add_treeParent hG x hv

@[simp]
theorem diffMap_antidiffMap (hG : G.IsTree) (o : V) (x : V → ℂ) :
    diffMap hG o (antidiffMap hG o x) = x := by
  ext v
  by_cases hv : v = o
  · subst hv; simp
  · rw [diffMap_ne_root hG o _ hv, antidiffMap_eq_add_treeParent hG o x hv, add_sub_cancel_right]

@[simp]
theorem antidiffMap_diffMap (hG : G.IsTree) (o : V) (f : V → ℂ) :
    antidiffMap hG o (diffMap hG o f) = f := by
  ext v
  suffices ∀ n : ℕ, ∀ w : V, G.vertexLength o w = n →
      antidiffMap hG o (diffMap hG o f) w = f w from
    this (G.vertexLength o v) v rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl : w = o := hG.vertexLength_eq_zero_iff.mp hw
    simp
  | succ n ih =>
    intro w hw
    have hw_ne : w ≠ o := by rintro rfl; simp at hw
    have hpar_len : G.vertexLength o (hG.treeParent o w) = n := by
      have h1 := hG.vertexLength_treeParent_add_one hw_ne; omega
    rw [antidiffMap_eq_add_treeParent hG o _ hw_ne, diffMap_ne_root hG o f hw_ne,
      ih (hG.treeParent o w) hpar_len, sub_add_cancel]

theorem diffMap_injective (hG : G.IsTree) (o : V) : Function.Injective (diffMap hG o) := by
  intro f g hfg
  have h1 := congrArg (antidiffMap hG o) hfg
  rwa [antidiffMap_diffMap, antidiffMap_diffMap] at h1

theorem antidiffMap_injective (hG : G.IsTree) (o : V) : Function.Injective (antidiffMap hG o) := by
  intro x y hxy
  have h1 := congrArg (diffMap hG o) hxy
  rwa [diffMap_antidiffMap, diffMap_antidiffMap] at h1

theorem bddAbove_diffMap_iff (hG : G.IsTree) (o : V) (f : V → ℂ) :
    BddAbove (Set.range fun v : V ↦ ‖diffMap hG o f v‖) ↔
      BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
        ‖f v.1 - f (hG.treeParent o v.1)‖) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    dsimp only
    rw [← diffMap_ne_root hG o f hv]
    exact hB ⟨v, rfl⟩
  · rintro ⟨B, hB⟩
    refine ⟨max ‖f o‖ B, ?_⟩
    rintro _ ⟨v, rfl⟩
    dsimp only
    by_cases hv : v = o
    · subst hv; simp
    · rw [diffMap_ne_root hG o f hv]
      exact le_max_of_le_right (hB ⟨⟨v, hv⟩, rfl⟩)

theorem memℓp_diffMap_iff (hG : G.IsTree) (o : V) (f : V → ℂ) :
    Memℓp (diffMap hG o f) ∞ ↔
      BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖) := by
  rw [memℓp_infty_iff, bddAbove_diffMap_iff]

theorem bddAbove_diff_zero (hG : G.IsTree) (o : V) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(0 : V → ℂ) v.1 - (0 : V → ℂ) (hG.treeParent o v.1)‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩

theorem bddAbove_diff_add {hG : G.IsTree} {o : V} {f g : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖))
    (hg : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖g v.1 - g (hG.treeParent o v.1)‖)) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(f + g) v.1 - (f + g) (hG.treeParent o v.1)‖) := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  refine ⟨Bf + Bg, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  calc ‖(f v + g v) - (f (hG.treeParent o v) + g (hG.treeParent o v))‖
      = ‖(f v - f (hG.treeParent o v)) + (g v - g (hG.treeParent o v))‖ := by ring_nf
    _ ≤ ‖f v - f (hG.treeParent o v)‖ + ‖g v - g (hG.treeParent o v)‖ := norm_add_le _ _
    _ ≤ Bf + Bg := add_le_add (hBf ⟨⟨v, hv⟩, rfl⟩) (hBg ⟨⟨v, hv⟩, rfl⟩)

theorem bddAbove_diff_neg {hG : G.IsTree} {o : V} {f : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖)) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(-f) v.1 - (-f) (hG.treeParent o v.1)‖) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  dsimp only
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  exact hB ⟨⟨v, hv⟩, rfl⟩

theorem bddAbove_diff_sub {hG : G.IsTree} {o : V} {f g : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖))
    (hg : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖g v.1 - g (hG.treeParent o v.1)‖)) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(f - g) v.1 - (f - g) (hG.treeParent o v.1)‖) := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  refine ⟨Bf + Bg, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  calc ‖(f v - g v) - (f (hG.treeParent o v) - g (hG.treeParent o v))‖
      = ‖(f v - f (hG.treeParent o v)) - (g v - g (hG.treeParent o v))‖ := by ring_nf
    _ ≤ ‖f v - f (hG.treeParent o v)‖ + ‖g v - g (hG.treeParent o v)‖ := norm_sub_le _ _
    _ ≤ Bf + Bg := add_le_add (hBf ⟨⟨v, hv⟩, rfl⟩) (hBg ⟨⟨v, hv⟩, rfl⟩)

theorem bddAbove_diff_nsmul {hG : G.IsTree} {o : V} (n : ℕ) {f : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖)) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(n • f) v.1 - (n • f) (hG.treeParent o v.1)‖) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨(n : ℝ) * B, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  dsimp only
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  exact norm_nsmul_le.trans
    (mul_le_mul_of_nonneg_left (hB ⟨⟨v, hv⟩, rfl⟩) (Nat.cast_nonneg n))

theorem bddAbove_diff_zsmul {hG : G.IsTree} {o : V} (n : ℤ) {f : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖)) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(n • f) v.1 - (n • f) (hG.treeParent o v.1)‖) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨‖n‖ * B, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  dsimp only
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  exact (norm_zsmul_le n _).trans (mul_le_mul_of_nonneg_left (hB ⟨⟨v, hv⟩, rfl⟩) (norm_nonneg n))

theorem bddAbove_diff_smul {hG : G.IsTree} {o : V} (c : ℂ) {f : V → ℂ}
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖)) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖(c • f) v.1 - (c • f) (hG.treeParent o v.1)‖) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨‖c‖ * B, ?_⟩
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  dsimp only
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (hB ⟨⟨v, hv⟩, rfl⟩) (norm_nonneg c)

end DiffAndAntidiff

section LipschitzSpaceDef

variable {V : Type*} {G : SimpleGraph V}

/-- The Lipschitz space $\mathcal{L}(T)$ of a rooted tree `(G, o)`, consisting of complex-valued
vertex functions `f : V → ℂ` with bounded edge differences `‖f v - f v⁻‖` over `v ≠ o`. -/
structure LipschitzSpace (hG : G.IsTree) (o : V) : Type _ where
  /-- Underlying function `V → ℂ`. -/
  toFun : V → ℂ
  /-- Edge differences `‖toFun v - toFun v⁻‖` are bounded above over `v ≠ o`. -/
  bddAbove_diff' : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    ‖toFun v.1 - toFun (hG.treeParent o v.1)‖)

namespace LipschitzSpace

variable {hG : G.IsTree} {o : V}

instance instFunLike : FunLike (LipschitzSpace hG o) V ℂ where
  coe := LipschitzSpace.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : LipschitzSpace hG o} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- Construct an element of `LipschitzSpace hG o` from `f : V → ℂ` and bounded edge differences. -/
def ofBddAbove (f : V → ℂ)
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖)) :
    LipschitzSpace hG o :=
  ⟨f, hf⟩

@[simp]
theorem ofBddAbove_apply (f : V → ℂ)
    (hf : BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖))
    (v : V) : ofBddAbove f hf v = f v := rfl

theorem bddAbove_diff (f : LipschitzSpace hG o) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦ ‖f v.1 - f (hG.treeParent o v.1)‖) :=
  f.bddAbove_diff'

theorem bddAbove_diffMap (f : LipschitzSpace hG o) :
    BddAbove (Set.range fun v : V ↦ ‖diffMap hG o f v‖) :=
  (bddAbove_diffMap_iff hG o f).mpr f.bddAbove_diff'

/-- Underlying `ℓ^∞(V)` element `diffMap hG o f` of `f : LipschitzSpace hG o`. -/
def toDiffLp (f : LipschitzSpace hG o) : lp (fun _ : V ↦ ℂ) ∞ :=
  ⟨diffMap hG o f, memℓp_infty f.bddAbove_diffMap⟩

@[simp]
theorem toDiffLp_apply (f : LipschitzSpace hG o) (v : V) :
    f.toDiffLp v = diffMap hG o f v := rfl

theorem toDiffLp_injective : Function.Injective (toDiffLp (hG := hG) (o := o)) := by
  intro f g h
  ext v
  exact congrFun (diffMap_injective hG o (funext fun w ↦ congrArg (fun z : lp _ ∞ ↦ z w) h)) v

instance instAddCommGroup : AddCommGroup (LipschitzSpace hG o) where
  zero := ⟨0, bddAbove_diff_zero hG o⟩
  add f g := ⟨⇑f + ⇑g, bddAbove_diff_add f.bddAbove_diff' g.bddAbove_diff'⟩
  neg f := ⟨-⇑f, bddAbove_diff_neg f.bddAbove_diff'⟩
  sub f g := ⟨⇑f - ⇑g, bddAbove_diff_sub f.bddAbove_diff' g.bddAbove_diff'⟩
  nsmul n f := ⟨n • ⇑f, bddAbove_diff_nsmul n f.bddAbove_diff'⟩
  zsmul n f := ⟨n • ⇑f, bddAbove_diff_zsmul n f.bddAbove_diff'⟩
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

instance instNorm : Norm (LipschitzSpace hG o) where
  norm f := ‖f.toDiffLp‖

instance instNormedAddCommGroup : NormedAddCommGroup (LipschitzSpace hG o) where
  dist f g := dist f.toDiffLp g.toDiffLp
  edist f g := edist f.toDiffLp g.toDiffLp
  dist_self f := dist_self f.toDiffLp
  dist_comm f g := dist_comm f.toDiffLp g.toDiffLp
  dist_triangle f g h := dist_triangle f.toDiffLp g.toDiffLp h.toDiffLp
  edist_dist f g := edist_dist f.toDiffLp g.toDiffLp
  eq_of_dist_eq_zero h := toDiffLp_injective (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toDiffLp g.toDiffLp = ‖(-f + g).toDiffLp‖
    have hfg : (-f + g).toDiffLp = -f.toDiffLp + g.toDiffLp := by
      ext v
      simp only [toDiffLp_apply, AddSubgroup.coe_add, NegMemClass.coe_neg, PreLp.add_apply,
        PreLp.neg_apply]
      change diffMap hG o (-⇑f + ⇑g) v = -diffMap hG o f v + diffMap hG o g v
      rw [diffMap_add, diffMap_neg]; rfl
    rw [hfg]; exact dist_eq_norm_neg_add f.toDiffLp g.toDiffLp

instance instModule : Module ℂ (LipschitzSpace hG o) where
  smul c f := ⟨c • ⇑f, bddAbove_diff_smul c f.bddAbove_diff'⟩
  one_smul f := ext fun v ↦ one_smul ℂ (f v)
  mul_smul a b f := ext fun v ↦ mul_smul a b (f v)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun v ↦ smul_add a (f v) (g v)
  add_smul a b f := ext fun v ↦ add_smul a b (f v)
  zero_smul f := ext fun v ↦ zero_smul ℂ (f v)

instance instNormedSpace : NormedSpace ℂ (LipschitzSpace hG o) where
  norm_smul_le c f := by
    change ‖(c • f).toDiffLp‖ ≤ ‖c‖ * ‖f.toDiffLp‖
    have hcf : (c • f).toDiffLp = c • f.toDiffLp := by
      ext v; change diffMap hG o (c • ⇑f) v = c • diffMap hG o f v; rw [diffMap_smul]; rfl
    rw [hcf]; exact norm_smul_le c f.toDiffLp

@[simp] theorem coe_zero : ⇑(0 : LipschitzSpace hG o) = 0 := rfl
@[simp] theorem coe_add (f g : LipschitzSpace hG o) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : LipschitzSpace hG o) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : LipschitzSpace hG o) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℂ) (f : LipschitzSpace hG o) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem coe_sum {κ : Type*} (s : Finset κ) (F : κ → LipschitzSpace hG o) :
    ⇑(∑ k ∈ s, F k) = ∑ k ∈ s, ⇑(F k) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    LipschitzSpace hG o →+ (V → ℂ)) F s

@[simp] theorem zero_apply (v : V) : (0 : LipschitzSpace hG o) v = 0 := rfl
@[simp] theorem add_apply (f g : LipschitzSpace hG o) (v : V) : (f + g) v = f v + g v := rfl
@[simp] theorem neg_apply (f : LipschitzSpace hG o) (v : V) : (-f) v = -f v := rfl
@[simp] theorem sub_apply (f g : LipschitzSpace hG o) (v : V) : (f - g) v = f v - g v := rfl
@[simp] theorem smul_apply (c : ℂ) (f : LipschitzSpace hG o) (v : V) : (c • f) v = c • f v := rfl
@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → LipschitzSpace hG o) (v : V) :
    (∑ k ∈ s, F k) v = ∑ k ∈ s, F k v := by simp [coe_sum]

theorem norm_eq_norm_toDiffLp (f : LipschitzSpace hG o) : ‖f‖ = ‖f.toDiffLp‖ := rfl

/-- Exact formula for `‖f‖`: `max ‖f o‖ (⨆ v ≠ o, ‖f v - f v⁻‖)`. -/
theorem norm_def (f : LipschitzSpace hG o) :
    ‖f‖ = max ‖f o‖ (⨆ v : {v : V // v ≠ o}, ‖f v.1 - f (hG.treeParent o v.1)‖) := by
  have hiSup : ‖f.toDiffLp‖ = ⨆ v : V, ‖diffMap hG o f v‖ := by
    rw [lp.norm_eq_ciSup]
    simp [toDiffLp]
  rw [norm_eq_norm_toDiffLp, hiSup]
  have hbV : BddAbove (Set.range fun v : V ↦ ‖diffMap hG o f v‖) := f.bddAbove_diffMap
  have hbSub := f.bddAbove_diff'
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun v ↦ ?_) (by positivity)
    by_cases hv : v = o
    · subst hv; simp
    · rw [diffMap_ne_root hG o f hv]
      exact le_max_of_le_right (le_ciSup hbSub ⟨v, hv⟩)
  · refine max_le ?_ ?_
    · rw [← diffMap_root hG o f]
      exact le_ciSup hbV o
    · refine Real.iSup_le (fun ⟨v, hv⟩ ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      rw [← diffMap_ne_root hG o f hv]
      exact le_ciSup hbV v

theorem norm_root_le (f : LipschitzSpace hG o) : ‖f o‖ ≤ ‖f‖ := by
  rw [norm_def]; exact le_max_left _ _

theorem norm_diff_parent_le (f : LipschitzSpace hG o) {v : V} (hv : v ≠ o) :
    ‖f v - f (hG.treeParent o v)‖ ≤ ‖f‖ := by
  rw [norm_def]
  exact le_max_of_le_right (le_ciSup f.bddAbove_diff' ⟨v, hv⟩)

theorem norm_diff_parent_le_of_all (f : LipschitzSpace hG o) (v : V) :
    ‖f v - f (hG.treeParent o v)‖ ≤ ‖f‖ := by
  by_cases hv : v = o
  · subst hv; simp
  · exact norm_diff_parent_le f hv

theorem norm_le_iff {f : LipschitzSpace hG o} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ‖f o‖ ≤ C ∧ ∀ v : V, v ≠ o → ‖f v - f (hG.treeParent o v)‖ ≤ C := by
  rw [norm_def, max_le_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun v hv ↦ ?_⟩
    exact (le_ciSup f.bddAbove_diff' ⟨v, hv⟩).trans h1
  · rintro ⟨h0, h1⟩
    exact ⟨h0, Real.iSup_le (fun ⟨v, hv⟩ ↦ h1 v hv) hC⟩

/-- Coordinate growth bound (`[CoEas2010, Lemma 3.4]` / `[MarRi2020, Lemma 2.2]`):
`‖f v‖ ≤ (|v| + 1) * ‖f‖`. -/
theorem norm_apply_le_vertexLength_add_one_mul (f : LipschitzSpace hG o) (v : V) :
    ‖f v‖ ≤ ((G.vertexLength o v : ℝ) + 1) * ‖f‖ := by
  classical
  have hrec : f v = ∑ w ∈ hG.ancestorFinset o v, diffMap hG o f w := by
    rw [← antidiffMap_eq_sum]; exact congrFun (antidiffMap_diffMap hG o f).symm v
  rw [hrec]
  calc ‖∑ w ∈ hG.ancestorFinset o v, diffMap hG o f w‖
      ≤ ∑ w ∈ hG.ancestorFinset o v, ‖diffMap hG o f w‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ hG.ancestorFinset o v, ‖f‖ := Finset.sum_le_sum fun w _ ↦ by
        rw [norm_eq_norm_toDiffLp, ← toDiffLp_apply]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero f.toDiffLp w
    _ = ((G.vertexLength o v : ℝ) + 1) * ‖f‖ := by
        rw [Finset.sum_const, hG.card_ancestorFinset, nsmul_eq_mul]; push_cast; ring

/-- Remark 2.1: the isometric isomorphism
`D : (\mathcal{L}(T), \|\cdot\|_{\mathcal{L}}) \simeq_{\ell_i} (\ell^\infty(T), \|\cdot\|_\infty)`.
-/
def lipschitzEquivLp (hG : G.IsTree) (o : V) :
    LipschitzSpace hG o ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) ∞ where
  toFun := toDiffLp
  invFun x :=
    { toFun := antidiffMap hG o x
      bddAbove_diff' := (bddAbove_diffMap_iff hG o (antidiffMap hG o x)).mp (by
        rw [diffMap_antidiffMap]; exact memℓp_infty_iff.mp x.2) }
  left_inv f := ext fun v ↦ congrFun (antidiffMap_diffMap hG o f) v
  right_inv x := Subtype.ext (diffMap_antidiffMap hG o x)
  map_add' f g := Subtype.ext (diffMap_add hG o f g)
  map_smul' c f := Subtype.ext (diffMap_smul hG o c f)
  norm_map' _ := rfl

@[simp]
theorem lipschitzEquivLp_apply (f : LipschitzSpace hG o) (v : V) :
    lipschitzEquivLp hG o f v = diffMap hG o f v := rfl

theorem lipschitzEquivLp_symm_apply [DecidableEq V] (x : lp (fun _ : V ↦ ℂ) ∞) (v : V) :
    (lipschitzEquivLp hG o).symm x v = ∑ w ∈ hG.ancestorFinset o v, x w :=
  antidiffMap_eq_sum hG o x v

theorem lipschitzEquivLp_symm_apply_root (x : lp (fun _ : V ↦ ℂ) ∞) :
    (lipschitzEquivLp hG o).symm x o = x o :=
  antidiffMap_root hG o x

theorem lipschitzEquivLp_symm_apply_ne (x : lp (fun _ : V ↦ ℂ) ∞) {v : V} (hv : v ≠ o) :
    (lipschitzEquivLp hG o).symm x v = x v + (lipschitzEquivLp hG o).symm x (hG.treeParent o v) :=
  antidiffMap_eq_add_treeParent hG o x hv

instance instCompleteSpace : CompleteSpace (LipschitzSpace hG o) :=
  (lipschitzEquivLp hG o).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Non-separability of `LipschitzSpace hG o` whenever `V` is infinite (`[CoMar2017, Prop. 3.1]`).
-/
theorem not_separableSpace_lipschitzSpace [Infinite V] (hG : G.IsTree) (o : V) :
    ¬ TopologicalSpace.SeparableSpace (LipschitzSpace hG o) := by
  classical
  intro hsep
  let e := lipschitzEquivLp hG o
  have hsep_lp : TopologicalSpace.SeparableSpace (lp (fun _ : V ↦ ℂ) ∞) :=
    e.surjective.denseRange.separableSpace e.continuous
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (lp (fun _ : V ↦ ℂ) ∞)
  let emb : ℕ ↪ V := Infinite.natEmbedding V
  let x : Set ℕ → lp (fun _ : V ↦ ℂ) ∞ := fun S ↦
    ⟨fun v ↦ if ∃ n ∈ S, emb n = v then 1 else 0, memℓp_infty ⟨1, by
      rintro _ ⟨v, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩
  have hdist : ∀ {S T : Set ℕ}, S ≠ T → dist (x S) (x T) = 1 := by
    intro S T hST
    rw [dist_eq_norm]
    have hdiff : ∃ n : ℕ, (n ∈ S ∧ n ∉ T) ∨ (n ∈ T ∧ n ∉ S) := by
      by_contra hno
      apply hST
      ext n
      constructor <;> intro hn <;> by_contra hnot <;> exact hno ⟨n, by tauto⟩
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun v ↦ ?_) ?_
    · change ‖(x S v) - (x T v)‖ ≤ 1
      dsimp only [x]
      split_ifs <;> simp
    · obtain ⟨n, hn⟩ := hdiff
      refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero (x S - x T) (emb n))
      change 1 ≤ ‖(x S (emb n)) - (x T (emb n))‖
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [x, h1, h2]
  have hball : ∀ S : Set ℕ, ∃ d : D, dist (d : lp (fun _ : V ↦ ℂ) ∞) (x S) < 1 / 2 := by
    intro S
    obtain ⟨d, hdb, hdD⟩ := Metric.dense_iff.mp hD_dense (x S) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdb⟩
  choose d hd using hball
  have hd_inj : Function.Injective d := by
    intro S T hST
    by_contra hne
    have h1 := hd S
    have h2 := hd T
    rw [hST] at h1
    have hlt := (dist_triangle_left (x S) (x T) (d T)).trans_lt (add_lt_add h1 h2)
    rw [hdist hne] at hlt
    linarith
  have _ : Countable D := hD_count.to_subtype
  have hcount : Countable (Set ℕ) := hd_inj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end LipschitzSpace

end LipschitzSpaceDef

end Papers.arxiv_2505_02397
