module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2511_10663.OscillatorGroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgroup Lattice, Center, and Representations of the Oscillator Group

This file formalizes Remarks `subgroups` and Section 2.1.1's faithful representations and
non-isomorphism of `Osc V` from Puzio–McCrosson, *Convolutions and Gaussians in Renormalization*
(`arXiv:2511.10663v1`):

* `ofGL`, `ofDual`, `ofVec`, `ofScalar`, `ofILin`, `ofIGL`, `ofHeis`: canonical subgroup embeddings
  into `Osc V`, together with all inclusion, meet (`⊓`), join (`⊔`), and normality relations in
  the Hasse diagram of Remark `subgroups`, and `center_osc_eq_range_ofScalar`.
* `oscToEnd`, `oscToGL`, `oscToBlockMatrix`, `oscToMatrix`, `oscToMatrixGL`: faithful linear and
  `(n + 2) × (n + 2)` block-matrix representations of `Osc V`.
* `not_nonempty_mulEquiv_gl_prod`, `isEmpty_mulEquiv_gl_prod`: `Osc V` is not isomorphic to
  `GL(V × ℝ)` although both share the same parameter space.
-/

public section

namespace Papers.arxiv_2511_10663

section SubgroupLattice

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Canonical embedding `GL(V) →* Osc V` (`M ↦ (M, 0, 0, 0)`). -/
def ofGL : LinearMap.GeneralLinearGroup ℝ V →* Osc V where
  toFun M := ⟨M, 0, 0, 0⟩
  map_one' := rfl
  map_mul' L M := by ext <;> simp

theorem ofGL_def : (ofGL (V := V) : _ → _) = fun M ↦ (⟨M, 0, 0, 0⟩ : Osc V) := (rfl)
@[simp] theorem ofGL_apply (M : LinearMap.GeneralLinearGroup ℝ V) :
    ofGL M = (⟨M, 0, 0, 0⟩ : Osc V) := (rfl)

theorem ofGL_injective : Function.Injective (ofGL (V := V)) :=
  fun _ _ h ↦ by simpa using congrArg Osc.mat h

theorem mem_range_ofGL_iff {g : Osc V} :
    g ∈ (ofGL (V := V)).range ↔ g.dual = 0 ∧ g.vec = 0 ∧ g.scalar = 0 :=
  ⟨by rintro ⟨M, rfl⟩; simp, by rintro ⟨hd, hv, hs⟩; exact ⟨g.mat, by ext <;> simp [hd, hv, hs]⟩⟩

/-- Canonical embedding `Multiplicative (Module.Dual ℝ V) →* Osc V` (`k ↦ (1, k, 0, 0)`). -/
def ofDual : Multiplicative (Module.Dual ℝ V) →* Osc V where
  toFun k := ⟨1, k.toAdd, 0, 0⟩
  map_one' := rfl
  map_mul' j k := by ext <;> simp [toAdd_mul]

theorem ofDual_def :
    (ofDual (V := V) : _ → _) = fun k : Multiplicative (Module.Dual ℝ V) ↦
      (⟨1, k.toAdd, 0, 0⟩ : Osc V) := (rfl)

@[simp] theorem ofDual_apply (k : Multiplicative (Module.Dual ℝ V)) :
    ofDual k = (⟨1, k.toAdd, 0, 0⟩ : Osc V) := (rfl)

theorem ofDual_injective : Function.Injective (ofDual (V := V)) :=
  fun _ _ h ↦ Multiplicative.ext (by simpa using congrArg Osc.dual h)

theorem mem_range_ofDual_iff {g : Osc V} :
    g ∈ (ofDual (V := V)).range ↔ g.mat = 1 ∧ g.vec = 0 ∧ g.scalar = 0 :=
  ⟨by rintro ⟨k, rfl⟩; simp,
    by rintro ⟨hm, hv, hs⟩; exact ⟨Multiplicative.ofAdd g.dual, by ext <;> simp [hm, hv, hs]⟩⟩

/-- Canonical embedding `Multiplicative V →* Osc V` (`v ↦ (1, 0, v, 0)`). -/
def ofVec : Multiplicative V →* Osc V where
  toFun v := ⟨1, 0, v.toAdd, 0⟩
  map_one' := rfl
  map_mul' u v := by ext <;> simp [toAdd_mul]

theorem ofVec_def :
    (ofVec (V := V) : _ → _) = fun v : Multiplicative V ↦ (⟨1, 0, v.toAdd, 0⟩ : Osc V) := (rfl)

@[simp] theorem ofVec_apply (v : Multiplicative V) :
    ofVec v = (⟨1, 0, v.toAdd, 0⟩ : Osc V) := (rfl)

theorem ofVec_injective : Function.Injective (ofVec (V := V)) :=
  fun _ _ h ↦ Multiplicative.ext (by simpa using congrArg Osc.vec h)

theorem mem_range_ofVec_iff {g : Osc V} :
    g ∈ (ofVec (V := V)).range ↔ g.mat = 1 ∧ g.dual = 0 ∧ g.scalar = 0 :=
  ⟨by rintro ⟨v, rfl⟩; simp,
    by rintro ⟨hm, hd, hs⟩; exact ⟨Multiplicative.ofAdd g.vec, by ext <;> simp [hm, hd, hs]⟩⟩

/-- Canonical embedding `Multiplicative ℝ →* Osc V` (`c ↦ (1, 0, 0, c)`). -/
def ofScalar : Multiplicative ℝ →* Osc V where
  toFun c := ⟨1, 0, 0, c.toAdd⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [toAdd_mul]

theorem ofScalar_def :
    (ofScalar (V := V) : _ → _) = fun c : Multiplicative ℝ ↦ (⟨1, 0, 0, c.toAdd⟩ : Osc V) := (rfl)

@[simp] theorem ofScalar_apply (c : Multiplicative ℝ) :
    ofScalar c = (⟨1, 0, 0, c.toAdd⟩ : Osc V) := (rfl)

theorem ofScalar_injective : Function.Injective (ofScalar (V := V)) :=
  fun _ _ h ↦ Multiplicative.ext (by simpa using congrArg Osc.scalar h)

theorem mem_range_ofScalar_iff {g : Osc V} :
    g ∈ (ofScalar (V := V)).range ↔ g.mat = 1 ∧ g.dual = 0 ∧ g.vec = 0 :=
  ⟨by rintro ⟨c, rfl⟩; simp,
    by rintro ⟨hm, hd, hv⟩; exact ⟨Multiplicative.ofAdd g.scalar, by ext <;> simp [hm, hd, hv]⟩⟩

/-- Canonical embedding `ILin V →* Osc V` (`(v, c) ↦ (1, 0, v, c)`). -/
def ofILin : ILin V →* Osc V where
  toFun x := ⟨1, 0, x.vec, x.scalar⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp

theorem ofILin_def :
    (ofILin (V := V) : _ → _) = fun x : ILin V ↦ (⟨1, 0, x.vec, x.scalar⟩ : Osc V) := (rfl)

@[simp] theorem ofILin_apply (x : ILin V) :
    ofILin x = (⟨1, 0, x.vec, x.scalar⟩ : Osc V) := (rfl)

theorem ofILin_injective : Function.Injective (ofILin (V := V)) :=
  fun _ _ h ↦ ILin.ext (by simpa using congrArg Osc.vec h) (by simpa using congrArg Osc.scalar h)

theorem mem_range_ofILin_iff {g : Osc V} :
    g ∈ (ofILin (V := V)).range ↔ g.mat = 1 ∧ g.dual = 0 :=
  ⟨by rintro ⟨x, rfl⟩; simp,
    by rintro ⟨hm, hd⟩; exact ⟨⟨g.vec, g.scalar⟩, by ext <;> simp [hm, hd]⟩⟩

/-- Canonical embedding `IGL V →* Osc V` (`(M, k) ↦ (M, k, 0, 0)`). -/
def ofIGL : IGL V →* Osc V where
  toFun g := ⟨g.mat, g.dual, 0, 0⟩
  map_one' := rfl
  map_mul' g h := by ext <;> simp

theorem ofIGL_def :
    (ofIGL (V := V) : _ → _) = fun g : IGL V ↦ (⟨g.mat, g.dual, 0, 0⟩ : Osc V) := (rfl)

@[simp] theorem ofIGL_apply (g : IGL V) : ofIGL g = (⟨g.mat, g.dual, 0, 0⟩ : Osc V) := (rfl)

theorem ofIGL_injective : Function.Injective (ofIGL (V := V)) :=
  fun _ _ h ↦ IGL.ext (by simpa using congrArg Osc.mat h) (by simpa using congrArg Osc.dual h)

theorem mem_range_ofIGL_iff {g : Osc V} :
    g ∈ (ofIGL (V := V)).range ↔ g.vec = 0 ∧ g.scalar = 0 :=
  ⟨by rintro ⟨x, rfl⟩; simp,
    by rintro ⟨hv, hs⟩; exact ⟨⟨g.mat, g.dual⟩, by ext <;> simp [hv, hs]⟩⟩

/-- Canonical embedding `Heis V →* Osc V` (`(k, v, a) ↦ (1, k, v, a)`). -/
def ofHeis : Heis V →* Osc V where
  toFun h := ⟨1, h.dual, h.vec, h.scalar⟩
  map_one' := rfl
  map_mul' h₁ h₂ := by ext <;> simp

theorem ofHeis_def :
    (ofHeis (V := V) : _ → _) = fun h : Heis V ↦ (⟨1, h.dual, h.vec, h.scalar⟩ : Osc V) := (rfl)

@[simp] theorem ofHeis_apply (h : Heis V) :
    ofHeis h = (⟨1, h.dual, h.vec, h.scalar⟩ : Osc V) := (rfl)

theorem ofHeis_injective : Function.Injective (ofHeis (V := V)) :=
  fun _ _ h ↦ Heis.ext (by simpa using congrArg Osc.dual h)
    (by simpa using congrArg Osc.vec h) (by simpa using congrArg Osc.scalar h)

theorem mem_range_ofHeis_iff {g : Osc V} :
    g ∈ (ofHeis (V := V)).range ↔ g.mat = 1 :=
  ⟨by rintro ⟨h, rfl⟩; simp, by intro hm; exact ⟨⟨g.dual, g.vec, g.scalar⟩, by ext <;> simp [hm]⟩⟩

theorem ofGL_range_le_ofIGL_range : (ofGL (V := V)).range ≤ (ofIGL (V := V)).range := by
  intro g hg; rw [mem_range_ofGL_iff] at hg; rw [mem_range_ofIGL_iff]; exact hg.2

theorem ofDual_range_le_ofIGL_range : (ofDual (V := V)).range ≤ (ofIGL (V := V)).range := by
  intro g hg; rw [mem_range_ofDual_iff] at hg; rw [mem_range_ofIGL_iff]; exact hg.2

theorem ofVec_range_le_ofILin_range : (ofVec (V := V)).range ≤ (ofILin (V := V)).range := by
  intro g hg; rw [mem_range_ofVec_iff] at hg; rw [mem_range_ofILin_iff]; exact ⟨hg.1, hg.2.1⟩

theorem ofScalar_range_le_ofILin_range :
    (ofScalar (V := V)).range ≤ (ofILin (V := V)).range := by
  intro g hg; rw [mem_range_ofScalar_iff] at hg; rw [mem_range_ofILin_iff]; exact ⟨hg.1, hg.2.1⟩

theorem ofILin_range_le_ofHeis_range : (ofILin (V := V)).range ≤ (ofHeis (V := V)).range := by
  intro g hg; rw [mem_range_ofILin_iff] at hg; rw [mem_range_ofHeis_iff]; exact hg.1

theorem ofDual_range_le_ofHeis_range : (ofDual (V := V)).range ≤ (ofHeis (V := V)).range := by
  intro g hg; rw [mem_range_ofDual_iff] at hg; rw [mem_range_ofHeis_iff]; exact hg.1

theorem ofIGL_range_inf_ofHeis_range :
    (ofIGL (V := V)).range ⊓ (ofHeis (V := V)).range = (ofDual (V := V)).range := by
  ext g
  simp only [Subgroup.mem_inf, mem_range_ofIGL_iff, mem_range_ofHeis_iff, mem_range_ofDual_iff]
  tauto

theorem ofILin_range_inf_ofIGL_range :
    (ofILin (V := V)).range ⊓ (ofIGL (V := V)).range = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  simp only [Subgroup.mem_inf, mem_range_ofILin_iff, mem_range_ofIGL_iff] at hg
  ext <;> simp [hg.1.1, hg.1.2, hg.2.1, hg.2.2]

theorem ofILin_range_sup_ofIGL_range :
    (ofILin (V := V)).range ⊔ (ofIGL (V := V)).range = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hfact : ofILin ⟨g.vec, g.scalar⟩ * ofIGL ⟨g.mat, g.dual⟩ = g := by ext <;> simp
  rw [← hfact]
  exact Subgroup.mul_mem_sup ⟨⟨g.vec, g.scalar⟩, rfl⟩ ⟨⟨g.mat, g.dual⟩, rfl⟩

theorem ofIGL_range_sup_ofHeis_range :
    (ofIGL (V := V)).range ⊔ (ofHeis (V := V)).range = ⊤ := by
  rw [eq_top_iff, ← ofILin_range_sup_ofIGL_range, sup_comm]
  exact sup_le_sup_left ofILin_range_le_ofHeis_range _

theorem ofGL_range_inf_ofHeis_range :
    (ofGL (V := V)).range ⊓ (ofHeis (V := V)).range = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  simp only [Subgroup.mem_inf, mem_range_ofGL_iff, mem_range_ofHeis_iff] at hg
  ext <;> simp [hg.1.1, hg.1.2.1, hg.1.2.2, hg.2]

theorem ofGL_range_sup_ofHeis_range :
    (ofGL (V := V)).range ⊔ (ofHeis (V := V)).range = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hfact : ofGL g.mat * ofHeis ⟨g.dual, g.mat⁻¹.val g.vec, g.scalar⟩ = g := by
    have hv : g.mat.val (g.mat⁻¹.val g.vec) = g.vec := by
      change (g.mat * g.mat⁻¹).val g.vec = g.vec; simp
    ext <;> simp [hv]
  rw [← hfact]
  exact Subgroup.mul_mem_sup ⟨g.mat, rfl⟩ ⟨⟨g.dual, g.mat⁻¹.val g.vec, g.scalar⟩, rfl⟩

theorem ofVec_range_inf_ofScalar_range :
    (ofVec (V := V)).range ⊓ (ofScalar (V := V)).range = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  simp only [Subgroup.mem_inf, mem_range_ofVec_iff, mem_range_ofScalar_iff] at hg
  ext <;> simp [hg.1.1, hg.1.2.1, hg.1.2.2, hg.2.2.2]

theorem ofVec_range_sup_ofScalar_range :
    (ofVec (V := V)).range ⊔ (ofScalar (V := V)).range = (ofILin (V := V)).range := by
  apply le_antisymm (sup_le ofVec_range_le_ofILin_range ofScalar_range_le_ofILin_range)
  intro g hg; rw [mem_range_ofILin_iff] at hg
  have hfact : ofVec (Multiplicative.ofAdd g.vec) *
      ofScalar (Multiplicative.ofAdd g.scalar) = g := by ext <;> simp [hg.1, hg.2]
  rw [← hfact]
  exact Subgroup.mul_mem_sup ⟨Multiplicative.ofAdd g.vec, rfl⟩
    ⟨Multiplicative.ofAdd g.scalar, rfl⟩

theorem ofGL_range_inf_ofDual_range :
    (ofGL (V := V)).range ⊓ (ofDual (V := V)).range = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  simp only [Subgroup.mem_inf, mem_range_ofGL_iff, mem_range_ofDual_iff] at hg
  ext <;> simp [hg.1.1, hg.1.2.1, hg.1.2.2, hg.2.1]

theorem ofGL_range_sup_ofDual_range :
    (ofGL (V := V)).range ⊔ (ofDual (V := V)).range = (ofIGL (V := V)).range := by
  apply le_antisymm (sup_le ofGL_range_le_ofIGL_range ofDual_range_le_ofIGL_range)
  intro g hg; rw [mem_range_ofIGL_iff] at hg
  have hfact : ofGL g.mat * ofDual (Multiplicative.ofAdd g.dual) = g := by
    ext <;> simp [hg.1, hg.2]
  rw [← hfact]
  exact Subgroup.mul_mem_sup ⟨g.mat, rfl⟩ ⟨Multiplicative.ofAdd g.dual, rfl⟩

theorem ofDual_range_inf_ofILin_range :
    (ofDual (V := V)).range ⊓ (ofILin (V := V)).range = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  simp only [Subgroup.mem_inf, mem_range_ofDual_iff, mem_range_ofILin_iff] at hg
  ext <;> simp [hg.1.1, hg.1.2.1, hg.1.2.2, hg.2.2]

theorem ofDual_range_sup_ofILin_range :
    (ofDual (V := V)).range ⊔ (ofILin (V := V)).range = (ofHeis (V := V)).range := by
  apply le_antisymm (sup_le ofDual_range_le_ofHeis_range ofILin_range_le_ofHeis_range)
  intro g hg; rw [mem_range_ofHeis_iff] at hg
  have hfact : ofILin ⟨g.vec, g.scalar⟩ * ofDual (Multiplicative.ofAdd g.dual) = g := by
    ext <;> simp [hg]
  rw [← hfact, sup_comm]
  exact Subgroup.mul_mem_sup ⟨⟨g.vec, g.scalar⟩, rfl⟩ ⟨Multiplicative.ofAdd g.dual, rfl⟩

theorem ofScalar_mem_center (c : ℝ) :
    ofScalar (Multiplicative.ofAdd c) ∈ Subgroup.center (Osc V) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext <;> simp [add_comm]

theorem center_osc_eq_range_ofScalar :
    Subgroup.center (Osc V) = (ofScalar (V := V)).range := by
  apply le_antisymm
  · intro z hz
    rw [Subgroup.mem_center_iff] at hz
    let twoGL : LinearMap.GeneralLinearGroup ℝ V :=
      Units.mk ((2 : ℝ) • LinearMap.id) (((2 : ℝ)⁻¹) • LinearMap.id)
        (by ext x; simp [smul_smul]) (by ext x; simp [smul_smul])
    have h0 := hz ⟨twoGL, 0, 0, 0⟩
    have hd : z.dual = 0 := by
      have hdual := congrArg Osc.dual h0
      ext x
      have hx := congrArg (fun f : Module.Dual ℝ V ↦ f x) hdual
      simp [twoGL, smul_eq_mul] at hx
      change z.dual x = 0
      linarith
    have hv : z.vec = 0 := by
      have hvec := congrArg Osc.vec h0
      have hmul : z.vec + z.vec = z.vec + 0 := by
        simpa [twoGL, two_smul] using hvec
      exact add_left_cancel hmul
    have hm : z.mat = 1 := by
      apply Units.ext; apply LinearMap.ext; intro u
      simpa [hv] using (congrArg Osc.vec (hz ⟨1, 0, u, 0⟩)).symm
    rw [mem_range_ofScalar_iff]
    exact ⟨hm, hd, hv⟩
  · rintro g ⟨c, rfl⟩; simpa using ofScalar_mem_center (V := V) c.toAdd

instance ofILin_range_normal : (ofILin (V := V)).range.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_range_ofILin_iff] at hn ⊢
  exact ⟨by simp [hn.1], by simp [hn.1, hn.2]⟩

instance ofHeis_range_normal : (ofHeis (V := V)).range.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_range_ofHeis_iff] at hn ⊢
  simp [hn]

end SubgroupLattice

section Representations

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Basis-free faithful linear representation `Osc V →* Module.End ℝ (ℝ × V × ℝ)`, acting by
`(M, k, v, b) • (r, x, s) = (r + k x + b * s, M x + s • v, s)`. -/
def oscToEnd : Osc V →* Module.End ℝ (ℝ × V × ℝ) where
  toFun g :=
    { toFun := fun p ↦ (p.1 + g.dual p.2.1 + g.scalar * p.2.2,
        g.mat.val p.2.1 + p.2.2 • g.vec, p.2.2)
      map_add' := fun p q ↦ by
        refine Prod.ext (by simp [map_add]; ring) (Prod.ext ?_ rfl)
        simp [map_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        refine Prod.ext (by simp [map_smul, smul_eq_mul]; ring) (Prod.ext ?_ rfl)
        simp [map_smul, smul_add, smul_smul] }
  map_one' := by
    apply LinearMap.ext; rintro ⟨r, x, s⟩; simp
  map_mul' g h := by
    apply LinearMap.ext; rintro ⟨r, x, s⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [map_add, map_smul, smul_eq_mul]; ring
    · simp [Units.val_mul, smul_add]; abel

theorem oscToEnd_def (g : Osc V) :
    ⇑(oscToEnd g) = fun p : ℝ × V × ℝ ↦
      (p.1 + g.dual p.2.1 + g.scalar * p.2.2, g.mat.val p.2.1 + p.2.2 • g.vec, p.2.2) := (rfl)

@[simp] theorem oscToEnd_apply (g : Osc V) (p : ℝ × V × ℝ) :
    oscToEnd g p = (p.1 + g.dual p.2.1 + g.scalar * p.2.2,
      g.mat.val p.2.1 + p.2.2 • g.vec, p.2.2) := (rfl)

theorem oscToEnd_injective : Function.Injective (oscToEnd (V := V)) := by
  intro g h hgh
  have h1 := DFunLike.congr_fun hgh (0, 0, 1)
  have hx : ∀ x : V, g.dual x = h.dual x ∧ g.mat.val x = h.mat.val x := fun x ↦ by
    have hx' := DFunLike.congr_fun hgh (0, x, 0)
    exact ⟨by simpa using congrArg Prod.fst hx',
      by simpa using congrArg (fun p : ℝ × V × ℝ ↦ p.2.1) hx'⟩
  ext
  · exact (hx _).2
  · exact (hx _).1
  · simpa using congrArg (fun p : ℝ × V × ℝ ↦ p.2.1) h1
  · simpa using congrArg Prod.fst h1

theorem oscToEnd_fixed_first (g : Osc V) (r : ℝ) : oscToEnd g (r, 0, 0) = (r, 0, 0) := by simp

/-- Basis-free faithful general linear representation
`Osc V →* LinearMap.GeneralLinearGroup ℝ (ℝ × V × ℝ)`. -/
def oscToGL : Osc V →* LinearMap.GeneralLinearGroup ℝ (ℝ × V × ℝ) := oscToEnd.toHomUnits

theorem oscToGL_def : (oscToGL (V := V)) = oscToEnd.toHomUnits := (rfl)

@[simp] theorem oscToGL_val (g : Osc V) : (oscToGL g).val = oscToEnd g := by
  simp [oscToGL]

theorem oscToGL_injective : Function.Injective (oscToGL (V := V)) :=
  fun _ _ h ↦ oscToEnd_injective (by simpa [oscToGL] using congrArg Units.val h)

/-- Product basis on `ℝ × V × ℝ` indexed by `Unit ⊕ (ι ⊕ Unit)`. -/
noncomputable def oscProdBasis {ι : Type*} (b : Module.Basis ι ℝ V) :
    Module.Basis (Unit ⊕ (ι ⊕ Unit)) ℝ (ℝ × V × ℝ) :=
  (Module.Basis.singleton Unit ℝ).prod (b.prod (Module.Basis.singleton Unit ℝ))

/-- Index equivalence `Unit ⊕ (Fin n ⊕ Unit) ≃ Fin (n + 2)` placing the top `1 × 1` block at
`0`, the `V` block at `1 .. n`, and the bottom `1 × 1` block at `n + 1`. -/
def oscFinEquiv (n : ℕ) : (Unit ⊕ (Fin n ⊕ Unit)) ≃ Fin (n + 2) where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl i) => i.castSucc.succ
    | Sum.inr (Sum.inr ()) => Fin.last (n + 1)
  invFun k :=
    if h0 : k = 0 then Sum.inl ()
    else if hlast : k = Fin.last (n + 1) then Sum.inr (Sum.inr ())
    else Sum.inr (Sum.inl ⟨k.1 - 1, by
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have hkl : k.1 ≠ n + 1 := fun h ↦ hlast (Fin.ext h)
      omega⟩)
  left_inv
    | Sum.inl () => by simp
    | Sum.inr (Sum.inl i) => by
      dsimp only
      split_ifs with h0 hlast
      · exact absurd (congrArg Fin.val h0) (by simp)
      · exfalso; have := congrArg Fin.val hlast; simp at this; omega
      · simp
    | Sum.inr (Sum.inr ()) => by
      dsimp only
      split_ifs with h0 hlast
      · exact absurd (congrArg Fin.val h0) (by simp)
      · rfl
      · exact absurd rfl hlast
  right_inv k := by
    dsimp only
    split_ifs with h0 hlast
    · exact h0.symm
    · exact hlast.symm
    · ext; have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc]; omega

theorem oscFinEquiv_inl (n : ℕ) : oscFinEquiv n (Sum.inl ()) = 0 := (rfl)
theorem oscFinEquiv_inr_inl {n : ℕ} (i : Fin n) :
    oscFinEquiv n (Sum.inr (Sum.inl i)) = i.castSucc.succ := (rfl)
theorem oscFinEquiv_inr_inr (n : ℕ) :
    oscFinEquiv n (Sum.inr (Sum.inr ())) = Fin.last (n + 1) := (rfl)

@[simp] theorem oscFinEquiv_symm_zero (n : ℕ) : (oscFinEquiv n).symm 0 = Sum.inl () :=
  (oscFinEquiv n).symm_apply_eq.mpr (oscFinEquiv_inl n).symm

@[simp] theorem oscFinEquiv_symm_mid {n : ℕ} (i : Fin n) :
    (oscFinEquiv n).symm i.castSucc.succ = Sum.inr (Sum.inl i) :=
  (oscFinEquiv n).symm_apply_eq.mpr (oscFinEquiv_inr_inl i).symm

@[simp] theorem oscFinEquiv_symm_last (n : ℕ) :
    (oscFinEquiv n).symm (Fin.last (n + 1)) = Sum.inr (Sum.inr ()) :=
  (oscFinEquiv n).symm_apply_eq.mpr (oscFinEquiv_inr_inr n).symm

/-- Block-matrix representation of `Osc V` in a basis `b : Basis ι ℝ V` over
`Unit ⊕ (ι ⊕ Unit)`. -/
noncomputable def oscToBlockMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) : Osc V →* Matrix (Unit ⊕ (ι ⊕ Unit)) (Unit ⊕ (ι ⊕ Unit)) ℝ :=
  (LinearMap.toMatrixAlgEquiv (oscProdBasis b)).toMonoidHom.comp oscToEnd

theorem oscToBlockMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    oscToBlockMatrix b =
      (LinearMap.toMatrixAlgEquiv (oscProdBasis b)).toMonoidHom.comp oscToEnd := (rfl)

theorem oscToBlockMatrix_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) : Function.Injective (oscToBlockMatrix b) :=
  fun _ _ h ↦ oscToEnd_injective ((LinearMap.toMatrixAlgEquiv (oscProdBasis b)).injective h)

theorem oscToBlockMatrix_eq_fromBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (g : Osc V) :
    oscToBlockMatrix b g =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
        (Matrix.of fun _ ↦ Sum.elim (fun j ↦ g.dual (b j)) (fun _ ↦ g.scalar)) 0
        (Matrix.fromBlocks (LinearMap.toMatrixAlgEquiv b g.mat.val)
          (Matrix.of fun i _ ↦ b.repr g.vec i) 0 (1 : Matrix Unit Unit ℝ)) := by
  ext r c
  rcases r with u | (i | u) <;> rcases c with v | (j | v)
  · cases u; cases v; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases u; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases u; cases v; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases v; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases v; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases u; cases v; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases u; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]
  · cases u; cases v; simp [oscToBlockMatrix, oscProdBasis, LinearMap.toMatrixAlgEquiv_apply]

/-- Faithful `(n + 2) × (n + 2)` matrix representation of `Osc V` in a finite basis
`b : Basis (Fin n) ℝ V`, corresponding to `[1, k, b; 0, M, v; 0, 0, 1]`. -/
noncomputable def oscToMatrix {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Osc V →* Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (Matrix.reindexAlgEquiv ℝ ℝ (oscFinEquiv n)).toMonoidHom.comp (oscToBlockMatrix b)

theorem oscToMatrix_def {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    oscToMatrix b =
      (Matrix.reindexAlgEquiv ℝ ℝ (oscFinEquiv n)).toMonoidHom.comp (oscToBlockMatrix b) := (rfl)

theorem oscToMatrix_injective {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Function.Injective (oscToMatrix b) :=
  fun _ _ h ↦ oscToBlockMatrix_injective b
    ((Matrix.reindexAlgEquiv ℝ ℝ (oscFinEquiv n)).injective h)

theorem oscToMatrix_mul {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g h : Osc V) :
    oscToMatrix b (g * h) = oscToMatrix b g * oscToMatrix b h := map_mul (oscToMatrix b) g h

theorem oscToMatrix_apply_zero_zero {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V) :
    oscToMatrix b g 0 0 = 1 := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_zero_mid {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V)
    (j : Fin n) : oscToMatrix b g 0 j.castSucc.succ = g.dual (b j) := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_zero_last {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V) :
    oscToMatrix b g 0 (Fin.last (n + 1)) = g.scalar := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_mid_zero {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V)
    (i : Fin n) : oscToMatrix b g i.castSucc.succ 0 = 0 := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_mid_mid {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V)
    (i j : Fin n) :
    oscToMatrix b g i.castSucc.succ j.castSucc.succ =
      LinearMap.toMatrixAlgEquiv b g.mat.val i j := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_mid_last {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V)
    (i : Fin n) : oscToMatrix b g i.castSucc.succ (Fin.last (n + 1)) = b.repr g.vec i := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_last_zero {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V) :
    oscToMatrix b g (Fin.last (n + 1)) 0 = 0 := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_last_mid {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V)
    (j : Fin n) : oscToMatrix b g (Fin.last (n + 1)) j.castSucc.succ = 0 := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

theorem oscToMatrix_apply_last_last {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V) :
    oscToMatrix b g (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
  simp [oscToMatrix, oscToBlockMatrix_eq_fromBlocks]

/-- Faithful matrix general-linear-group representation
`Osc V →* Matrix.GeneralLinearGroup (Fin (n + 2)) ℝ`. -/
noncomputable def oscToMatrixGL {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Osc V →* Matrix.GeneralLinearGroup (Fin (n + 2)) ℝ :=
  (oscToMatrix b).toHomUnits

theorem oscToMatrixGL_def {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    oscToMatrixGL b = (oscToMatrix b).toHomUnits := (rfl)

@[simp] theorem oscToMatrixGL_val {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : Osc V) :
    (oscToMatrixGL b g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) = oscToMatrix b g := by
  simp [oscToMatrixGL]

theorem oscToMatrixGL_injective {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Function.Injective (oscToMatrixGL b) :=
  fun _ _ h ↦ oscToMatrix_injective b (by simpa [oscToMatrixGL] using congrArg Units.val h)

/-- `Osc V` is never isomorphic to `GL(V × ℝ)` (even though both have the same underlying
parameter space): the center of `GL(V × ℝ)` contains `-1` of order `2`, whereas the center of
`Osc V` is `ofScalar.range ≃* ℝ⁺`, which is torsion-free. -/
theorem not_nonempty_mulEquiv_gl_prod :
    ¬ Nonempty (Osc V ≃* LinearMap.GeneralLinearGroup ℝ (V × ℝ)) := by
  rintro ⟨e⟩
  let negId : LinearMap.GeneralLinearGroup ℝ (V × ℝ) :=
    Units.mk (-LinearMap.id) (-LinearMap.id) (by ext <;> simp) (by ext <;> simp)
  have hmem : negId ∈ Subgroup.center (LinearMap.GeneralLinearGroup ℝ (V × ℝ)) := by
    rw [Subgroup.mem_center_iff]; intro g; ext x <;> simp [negId]
  have hsq : negId * negId = 1 := by ext x <;> simp [negId]
  have hne : negId ≠ 1 := by
    intro h
    have h01 := congrArg (fun u : LinearMap.GeneralLinearGroup ℝ (V × ℝ) ↦ u.val (0, (1 : ℝ))) h
    have h1 : (-1 : ℝ) = 1 := by simpa [negId] using congrArg Prod.snd h01
    linarith
  let z : Osc V := e.symm negId
  have hzmem : z ∈ Subgroup.center (Osc V) := by
    rw [← Subgroup.map_center_eq e.symm]; exact ⟨negId, hmem, rfl⟩
  rw [center_osc_eq_range_ofScalar] at hzmem
  obtain ⟨c, hc⟩ := hzmem
  have hzsq : z * z = 1 := by simp only [z, ← map_mul, hsq, map_one]
  have hc2 : c * c = 1 := ofScalar_injective (by rw [map_mul, hc, hzsq, map_one])
  have hadd : c.toAdd + c.toAdd = 0 := by
    have := congrArg Multiplicative.toAdd hc2
    simpa [toAdd_mul] using this
  have h0 : c.toAdd = 0 := by linarith
  have hc1 : c = 1 := Multiplicative.ext h0
  have hz1 : z = 1 := by rw [← hc, hc1, map_one]
  exact hne (by simpa [z] using congrArg e hz1)

instance isEmpty_mulEquiv_gl_prod :
    IsEmpty (Osc V ≃* LinearMap.GeneralLinearGroup ℝ (V × ℝ)) :=
  ⟨fun e ↦ not_nonempty_mulEquiv_gl_prod ⟨e⟩⟩

end Representations

end Papers.arxiv_2511_10663
