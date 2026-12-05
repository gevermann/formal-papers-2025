module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Papers.arxiv_2511_15834.Defs
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Dihedral Symmetries, Rotational Equivalence Classes, and Symmetry Categories

Dihedral action on `InscribedPolygon n`, rotational equivalence `RotEquiv`, rotational equivalence
classes `InscribedPolygonClass n` ($X(n)$), symmetry axes, Burnside's lemma on
`InscribedPolygonClass n`, $p$-circularity, and the symmetry-category subtypes.

## Main declarations

- **Dihedral action and rotational classes ($X(n)$)**: `InscribedPolygon.instSMulDihedralGroup`,
  `InscribedPolygon.instMulActionDihedralGroup`, `InscribedPolygon.smul_ofEquiv`,
  `InscribedPolygon.RotEquiv`, `InscribedPolygonClass`, `InscribedPolygon.toClass`,
  `InscribedPolygon.toClass_surjective`, `InscribedPolygon.toClass_eq_iff`.
- **Symmetry axes, stabilizers, Burnside's lemma, and $p$-circularity**:
  `InscribedPolygon.symmetryAxes`, `InscribedPolygon.numSymmetryAxes`,
  `InscribedPolygon.rotStabilizer`, `InscribedPolygon.card_toClass_fiber_mul_card_rotStabilizer`,
  `InscribedPolygon.numSymmetryAxes_smul`, `InscribedPolygonClass.numSymmetryAxes`,
  `InscribedPolygonClass.card_mul_eq_sum_card_fixedBy`, `InscribedPolygon.IsPCircular`,
  `InscribedPolygonClass.IsPCircular`.
- **Symmetry-category subtypes and partitions**: `RegularPolygonClass`, `SymmetricPolygonClass`,
  `UniAxialPolygonClass`, `ZeroAxisPolygonClass`, `PAxialOrRegularClass`, `PAxialPolygonClass`,
  `PCircularPolygonClass`, `AsymmetricNonCircularClass`,
  `InscribedPolygonClass.card_zeroAxis_add_card_symmetric`,
  `InscribedPolygonClass.card_pCircular_add_card_asymmetricNonCircular`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex`:
- Part I, Sections 3–4: `InscribedPolygon.RotEquiv`,
  `InscribedPolygonClass`, `InscribedPolygon.toClass`, `InscribedPolygon.symmetryAxes`,
  `InscribedPolygon.numSymmetryAxes`, `InscribedPolygon.IsPCircular`,
  `InscribedPolygonClass.IsPCircular`.
- Part II, Sections 5–6 and Part III, Sections 8–9:
  `RegularPolygonClass`, `SymmetricPolygonClass`, `UniAxialPolygonClass`,
  `ZeroAxisPolygonClass`, `PAxialOrRegularClass`, `PAxialPolygonClass`,
  `PCircularPolygonClass`, `AsymmetricNonCircularClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Dihedral Action and Rotational Equivalence on `InscribedPolygon n` -/

namespace InscribedPolygon
section DihedralSymmetry

/-- Left action of `DihedralGroup n` on `InscribedPolygon n` pushing edges along `ZMod n`. -/
instance instSMulDihedralGroup (n : ℕ) : SMul (DihedralGroup n) (InscribedPolygon n) where
  smul g P :=
    { graph := ⟨fun u v ↦ P.graph.Adj (g⁻¹ • u) (g⁻¹ • v), ⟨fun _ _ h ↦ h.symm⟩,
        ⟨fun _ h ↦ P.graph.loopless.irrefl _ h⟩⟩
      three_le := P.three_le
      nonempty_iso_cycleGraph := P.nonempty_iso_cycleGraph.map fun φ ↦ φ.trans
        { toEquiv := dihedralEquivZMod g, map_rel_iff' := @fun _ _ ↦ by simp } }

theorem smul_graph_def {n : ℕ} (g : DihedralGroup n) (P : InscribedPolygon n) : (g • P).graph =
    ⟨fun u v ↦ P.graph.Adj (g⁻¹ • u) (g⁻¹ • v), ⟨fun _ _ h ↦ h.symm⟩,
      ⟨fun _ h ↦ P.graph.loopless.irrefl _ h⟩⟩ := by rfl

@[simp, grind =] theorem adj_smul_iff {n : ℕ} (g : DihedralGroup n) (P : InscribedPolygon n)
    {u v : ZMod n} : (g • P).graph.Adj u v ↔ P.graph.Adj (g⁻¹ • u) (g⁻¹ • v) := by rfl

/-- Left `MulAction` of `DihedralGroup n` on `InscribedPolygon n`. -/
instance instMulActionDihedralGroup (n : ℕ) : MulAction (DihedralGroup n) (InscribedPolygon n) where
  one_smul P := ext_adj fun _ _ ↦ by simp
  mul_smul g h P := ext_adj fun _ _ ↦ by simp [mul_inv_rev, mul_smul]

variable {n : ℕ}

@[simp, grind =] theorem smul_ofEquiv (hn : 3 ≤ n) (g : DihedralGroup n) (σ : ZMod n ≃ ZMod n) :
    g • ofEquiv hn σ = ofEquiv hn (σ.trans (dihedralEquivZMod g)) :=
  ext_adj fun _ _ ↦ by simp

/-- Two inscribed `n`-polygons `P₁` and `P₂` are rotationally equivalent (`P₁ ≡ P₂`) if some
element of `TauCeti.dihedralRotations n` carries `P₁` to `P₂`. -/
def RotEquiv (P₁ P₂ : InscribedPolygon n) : Prop := ∃ g : TauCeti.dihedralRotations n, g • P₁ = P₂

theorem rotEquiv_def (P₁ P₂ : InscribedPolygon n) :
    P₁.RotEquiv P₂ ↔ ∃ g : TauCeti.dihedralRotations n, g • P₁ = P₂ := by rfl

/-- Rotational equivalence characterized via rotations `DihedralGroup.r r` (`r : ZMod n`). -/
theorem rotEquiv_iff_exists_r {P₁ P₂ : InscribedPolygon n} :
    P₁.RotEquiv P₂ ↔ ∃ r : ZMod n, DihedralGroup.r r • P₁ = P₂ := by
  refine ⟨fun ⟨g, hEq⟩ ↦ ?_, fun ⟨r, hEq⟩ ↦ ⟨⟨DihedralGroup.r r, TauCeti.r_mem_dihedralRotations r⟩,
    by rwa [Subgroup.smul_def]⟩⟩
  obtain ⟨r, hr⟩ := TauCeti.mem_dihedralRotations_iff.mp g.2
  rw [Subgroup.smul_def, hr] at hEq; exact ⟨r, hEq⟩

/-- Reflexivity of `InscribedPolygon.RotEquiv`. -/
@[refl] theorem RotEquiv.refl (P : InscribedPolygon n) : P.RotEquiv P := ⟨1, one_smul _ P⟩

/-- Symmetry of `InscribedPolygon.RotEquiv`. -/
@[symm] theorem RotEquiv.symm {P₁ P₂ : InscribedPolygon n} (h : P₁.RotEquiv P₂) :
    P₂.RotEquiv P₁ :=
  let ⟨g, hg⟩ := h; ⟨g⁻¹, hg ▸ inv_smul_smul g P₁⟩

/-- Transitivity of `InscribedPolygon.RotEquiv`. -/
@[trans] theorem RotEquiv.trans {P₁ P₂ P₃ : InscribedPolygon n} (h₁₂ : P₁.RotEquiv P₂)
    (h₂₃ : P₂.RotEquiv P₃) : P₁.RotEquiv P₃ := by
  obtain ⟨g₁, rfl⟩ := h₁₂; obtain ⟨g₂, rfl⟩ := h₂₃; exact ⟨g₂ * g₁, mul_smul g₂ g₁ P₁⟩

end DihedralSymmetry
end InscribedPolygon

/-! ### 2. Rotational Equivalence Classes `InscribedPolygonClass n` and Symmetry Axes -/

/-- Rotational equivalence classes $X(n)$ of inscribed `n`-polygons modulo the rotation subgroup
`TauCeti.dihedralRotations n`. -/
@[expose] def InscribedPolygonClass (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (TauCeti.dihedralRotations n) (InscribedPolygon n)

namespace InscribedPolygon
section SymmetryAndCircularity
variable {n : ℕ}

/-- Projection of an inscribed `n`-polygon to its rotational equivalence class. -/
def toClass (P : InscribedPolygon n) : InscribedPolygonClass n := ⟦P⟧

theorem toClass_def (P : InscribedPolygon n) : P.toClass = ⟦P⟧ := by rfl

/-- Every rotational equivalence class in `InscribedPolygonClass n` has a polygon representative. -/
theorem toClass_surjective : Function.Surjective (@toClass n) := Quotient.mk''_surjective

@[simp] theorem toClass_eq_iff {P₁ P₂ : InscribedPolygon n} :
    P₁.toClass = P₂.toClass ↔ P₁.RotEquiv P₂ := by
  change (⟦P₁⟧ : MulAction.orbitRel.Quotient _ _) = ⟦P₂⟧ ↔ P₁.RotEquiv P₂
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

@[simp] theorem toClass_r_smul (r : ZMod n) (P : InscribedPolygon n) :
    (DihedralGroup.r r • P).toClass = P.toClass :=
  toClass_eq_iff.mpr (rotEquiv_iff_exists_r.mpr ⟨-r, by
    rw [← mul_smul, DihedralGroup.r_mul_r, neg_add_cancel, DihedralGroup.r_zero, one_smul]⟩)

@[simp] theorem toClass_rotations_smul (g : TauCeti.dihedralRotations n) (P : InscribedPolygon n) :
    (g • P).toClass = P.toClass := by
  obtain ⟨r, hr⟩ := TauCeti.mem_dihedralRotations_iff.mp g.2
  rw [Subgroup.smul_def, hr, toClass_r_smul]

/-- Set of reflection indices `s : ZMod n` whose reflection `DihedralGroup.sr s` fixes `P`. -/
def symmetryAxes (P : InscribedPolygon n) : Set (ZMod n) :=
  { s : ZMod n | DihedralGroup.sr s • P = P }

theorem symmetryAxes_def (P : InscribedPolygon n) :
    P.symmetryAxes = { s : ZMod n | DihedralGroup.sr s • P = P } := by rfl

@[simp, grind =] theorem mem_symmetryAxes_iff {P : InscribedPolygon n} {s : ZMod n} :
    s ∈ P.symmetryAxes ↔ DihedralGroup.sr s • P = P := by rfl

/-- Number of symmetry axes of an inscribed `n`-polygon `P`. -/
noncomputable def numSymmetryAxes (P : InscribedPolygon n) : ℕ := P.symmetryAxes.ncard

theorem numSymmetryAxes_def (P : InscribedPolygon n) :
    P.numSymmetryAxes = P.symmetryAxes.ncard := by rfl

/-- Every inscribed `n`-polygon has at most `n` symmetry axes. -/
theorem numSymmetryAxes_le (P : InscribedPolygon n) : P.numSymmetryAxes ≤ n := by
  have : NeZero n := P.neZero
  exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card])

/-- Rotational stabilizer of an inscribed `n`-polygon inside `TauCeti.dihedralRotations n`. -/
def rotStabilizer (P : InscribedPolygon n) : Subgroup (TauCeti.dihedralRotations n) :=
  MulAction.stabilizer (TauCeti.dihedralRotations n) P

theorem rotStabilizer_def (P : InscribedPolygon n) :
    P.rotStabilizer = MulAction.stabilizer (TauCeti.dihedralRotations n) P := by rfl

@[simp, grind =] theorem mem_rotStabilizer_iff {P : InscribedPolygon n}
    {g : TauCeti.dihedralRotations n} : g ∈ P.rotStabilizer ↔ g • P = P := by rfl

/-- Orbit-stabilizer theorem for the rotational fiber of `P.toClass`. -/
theorem card_toClass_fiber_mul_card_rotStabilizer (P : InscribedPolygon n) :
    Nat.card { Q : InscribedPolygon n // Q.toClass = P.toClass } *
      Nat.card P.rotStabilizer = n := by
  classical
  have : NeZero n := P.neZero
  have heq : ∀ Q : InscribedPolygon n,
      Q.toClass = P.toClass ↔ Q ∈ MulAction.orbit (TauCeti.dihedralRotations n) P := fun Q ↦ by
    simp only [toClass_eq_iff, rotEquiv_def, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq), rotStabilizer_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (TauCeti.dihedralRotations n) P,
    ← Nat.card_eq_fintype_card, TauCeti.card_dihedralRotations]

/-- Rotational equivariance of reflection symmetry axes under `DihedralGroup.r r`. -/
@[grind =] theorem mem_symmetryAxes_r_smul_iff (r : ZMod n) (P : InscribedPolygon n)
    {s : ZMod n} : s ∈ (DihedralGroup.r r • P).symmetryAxes ↔ s + 2 * r ∈ P.symmetryAxes := by
  have hcomm : DihedralGroup.sr s * DihedralGroup.r r =
      DihedralGroup.r r * DihedralGroup.sr (s + 2 * r) := by
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]; ring
  rw [mem_symmetryAxes_iff, mem_symmetryAxes_iff, ← mul_smul, hcomm, mul_smul,
    (MulAction.injective (DihedralGroup.r r)).eq_iff]

/-- Reflection equivariance of reflection symmetry axes under `DihedralGroup.sr t`. -/
@[grind =] theorem mem_symmetryAxes_sr_smul_iff (t : ZMod n) (P : InscribedPolygon n)
    {s : ZMod n} : s ∈ (DihedralGroup.sr t • P).symmetryAxes ↔ 2 * t - s ∈ P.symmetryAxes := by
  have hcomm : DihedralGroup.sr s * DihedralGroup.sr t =
      DihedralGroup.sr t * DihedralGroup.sr (2 * t - s) := by
    simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]; ring
  rw [mem_symmetryAxes_iff, mem_symmetryAxes_iff, ← mul_smul, hcomm, mul_smul,
    (MulAction.injective (DihedralGroup.sr t)).eq_iff]

/-- The number of symmetry axes of an inscribed `n`-polygon is invariant under `DihedralGroup n`. -/
@[simp, grind =] theorem numSymmetryAxes_smul (g : DihedralGroup n) (P : InscribedPolygon n) :
    (g • P).numSymmetryAxes = P.numSymmetryAxes := by
  rcases g with r | t
  · have himg : (DihedralGroup.r r • P).symmetryAxes =
        (fun x : ZMod n ↦ x - 2 * r) '' P.symmetryAxes := by
      ext s; simp only [mem_symmetryAxes_r_smul_iff, Set.mem_image]
      exact ⟨fun h ↦ ⟨s + 2 * r, h, by ring⟩,
        fun ⟨x, hx, heq⟩ ↦ by rwa [show s + 2 * r = x by rw [← heq]; ring]⟩
    rw [numSymmetryAxes_def, numSymmetryAxes_def, himg,
      Set.ncard_image_of_injective _ fun _ _ h ↦ sub_left_inj.mp h]
  · have himg : (DihedralGroup.sr t • P).symmetryAxes =
        (fun x : ZMod n ↦ 2 * t - x) '' P.symmetryAxes := by
      ext s; simp only [mem_symmetryAxes_sr_smul_iff, Set.mem_image]
      exact ⟨fun h ↦ ⟨2 * t - s, h, by ring⟩,
        fun ⟨x, hx, heq⟩ ↦ by rwa [show 2 * t - s = x by rw [← heq]; ring]⟩
    rw [numSymmetryAxes_def, numSymmetryAxes_def, himg,
      Set.ncard_image_of_injective _ fun _ _ h ↦ sub_right_inj.mp h]

/-- An inscribed `p^2`-polygon is `$p$-circular` if it has no symmetry axes and is invariant under
`DihedralGroup.r p`. -/
def IsPCircular {p : ℕ} (P : InscribedPolygon (p ^ 2)) : Prop :=
  P.numSymmetryAxes = 0 ∧ DihedralGroup.r (p : ZMod (p ^ 2)) • P = P

theorem isPCircular_def {p : ℕ} (P : InscribedPolygon (p ^ 2)) :
    P.IsPCircular ↔ P.numSymmetryAxes = 0 ∧ DihedralGroup.r (p : ZMod (p ^ 2)) • P = P := by rfl

/-- Equivalent characterization of `$p$-circularity` via `DihedralGroup.r (-p : ZMod (p ^ 2))`. -/
theorem isPCircular_iff_neg {p : ℕ} (P : InscribedPolygon (p ^ 2)) :
    P.IsPCircular ↔ P.numSymmetryAxes = 0 ∧ DihedralGroup.r (-p : ZMod (p ^ 2)) • P = P := by
  rw [isPCircular_def]; refine and_congr_right' ?_
  rw [← (MulAction.injective (DihedralGroup.r (-p : ZMod (p ^ 2)))).eq_iff, ← mul_smul,
    DihedralGroup.r_mul_r, neg_add_cancel, DihedralGroup.r_zero, one_smul, eq_comm]

/-- Dihedral invariance of `$p$-circularity`. -/
@[simp, grind =] theorem isPCircular_smul {p : ℕ} (g : DihedralGroup (p ^ 2))
    (P : InscribedPolygon (p ^ 2)) : (g • P).IsPCircular ↔ P.IsPCircular := by
  rcases g with r | s
  · have hcomm : DihedralGroup.r (p : ZMod (p ^ 2)) * DihedralGroup.r r =
        DihedralGroup.r r * DihedralGroup.r (p : ZMod (p ^ 2)) := by simp [add_comm]
    rw [isPCircular_def, isPCircular_def, numSymmetryAxes_smul]
    exact and_congr_right' (by rw [← mul_smul, hcomm, mul_smul,
      (MulAction.injective (DihedralGroup.r r)).eq_iff])
  · have hcomm : DihedralGroup.r (p : ZMod (p ^ 2)) * DihedralGroup.sr s =
        DihedralGroup.sr s * DihedralGroup.r (-p : ZMod (p ^ 2)) := by simp [sub_eq_add_neg]
    rw [isPCircular_def, isPCircular_iff_neg, numSymmetryAxes_smul]
    exact and_congr_right' (by rw [← mul_smul, hcomm, mul_smul,
      (MulAction.injective (DihedralGroup.sr s)).eq_iff])

/-- Rotational invariance of `$p$-circularity`. -/
theorem isPCircular_r_smul {p : ℕ} (r : ZMod (p ^ 2)) (P : InscribedPolygon (p ^ 2)) :
    (DihedralGroup.r r • P).IsPCircular ↔ P.IsPCircular := isPCircular_smul (DihedralGroup.r r) P

end SymmetryAndCircularity
end InscribedPolygon

namespace InscribedPolygonClass

/-- Classical `DecidableEq` instance on `InscribedPolygonClass n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (InscribedPolygonClass n) := by
  classical infer_instance

/-- Finite enumeration of rotational equivalence classes `InscribedPolygonClass n` for all `n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (InscribedPolygonClass n) := by
  classical
  exact @Quotient.fintype (InscribedPolygon n) _
    (MulAction.orbitRel (TauCeti.dihedralRotations n) (InscribedPolygon n)) (Classical.decRel _)

/-- For `n < 3`, `InscribedPolygonClass n` is empty. -/
theorem isEmpty_of_lt_three {n : ℕ} (h : n < 3) : IsEmpty (InscribedPolygonClass n) := by
  have : IsEmpty (InscribedPolygon n) := InscribedPolygon.isEmpty_of_lt_three h
  exact ⟨fun C ↦ Quotient.inductionOn' C isEmptyElim⟩

/-- Induction principle for `InscribedPolygonClass n` via `InscribedPolygon.toClass`. -/
theorem ind {n : ℕ} {motive : InscribedPolygonClass n → Prop}
    (h : ∀ P : InscribedPolygon n, motive P.toClass) (C : InscribedPolygonClass n) :
    motive C := Quotient.inductionOn' C h

/-- Number of symmetry axes of a rotational equivalence class `C : InscribedPolygonClass n`. -/
noncomputable def numSymmetryAxes {n : ℕ} (C : InscribedPolygonClass n) : ℕ :=
  Quotient.liftOn' C InscribedPolygon.numSymmetryAxes fun _ P₂ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
    rw [Subgroup.smul_def]; exact P₂.numSymmetryAxes_smul (g : DihedralGroup n)

theorem numSymmetryAxes_def {n : ℕ} (C : InscribedPolygonClass n) : C.numSymmetryAxes =
    Quotient.liftOn' C InscribedPolygon.numSymmetryAxes (fun _ P₂ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
      rw [Subgroup.smul_def]; exact P₂.numSymmetryAxes_smul (g : DihedralGroup n)) := by rfl

@[simp, grind =] theorem numSymmetryAxes_toClass {n : ℕ} (P : InscribedPolygon n) :
    P.toClass.numSymmetryAxes = P.numSymmetryAxes := by rfl

/-- Every rotational equivalence class of inscribed `n`-polygons has at most `n` symmetry axes. -/
theorem numSymmetryAxes_le {n : ℕ} (C : InscribedPolygonClass n) : C.numSymmetryAxes ≤ n := by
  induction C using ind with | h P => exact P.numSymmetryAxes_le

/-- **Burnside's lemma for `InscribedPolygonClass n`**: for `n ≠ 0`, `n` times the number of
rotational classes equals the sum over `r : ZMod n` of fixed-point counts of `DihedralGroup.r r`. -/
theorem card_mul_eq_sum_card_fixedBy {n : ℕ} [NeZero n] :
    Nat.card (InscribedPolygonClass n) * n =
      ∑ r : ZMod n, Nat.card { P : InscribedPolygon n // DihedralGroup.r r • P = P } := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := TauCeti.dihedralRotations n) (X := InscribedPolygon n)
  have hG : Fintype.card (TauCeti.dihedralRotations n) = n := by
    rw [← Nat.card_eq_fintype_card, TauCeti.card_dihedralRotations]
  change (∑ g : TauCeti.dihedralRotations n,
      Fintype.card (MulAction.fixedBy (InscribedPolygon n) g)) =
    Fintype.card (InscribedPolygonClass n) * Fintype.card (TauCeti.dihedralRotations n) at hburn
  rw [hG, ← Nat.card_eq_fintype_card (α := InscribedPolygonClass n)] at hburn
  let e : ZMod n ≃ TauCeti.dihedralRotations n :=
    Multiplicative.ofAdd.trans (TauCeti.dihedralRotationsMulEquiv n).symm.toEquiv
  rw [← hburn, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ?_)
  have her : (e r : DihedralGroup n) = DihedralGroup.r r :=
    TauCeti.coe_dihedralRotationsMulEquiv_symm (Multiplicative.ofAdd r)
  rw [MulAction.mem_fixedBy, Subgroup.smul_def, her]

/-- `$p$-circularity` descended to rotational equivalence classes of inscribed `p^2`-polygons. -/
def IsPCircular {p : ℕ} (C : InscribedPolygonClass (p ^ 2)) : Prop :=
  Quotient.liftOn' C InscribedPolygon.IsPCircular fun _ P₂ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
    rw [Subgroup.smul_def]; exact propext (P₂.isPCircular_smul (g : DihedralGroup (p ^ 2)))

theorem isPCircular_def {p : ℕ} (C : InscribedPolygonClass (p ^ 2)) : C.IsPCircular ↔
    Quotient.liftOn' C InscribedPolygon.IsPCircular (fun _ P₂ h ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp h
      rw [Subgroup.smul_def]; exact propext (P₂.isPCircular_smul (g : DihedralGroup (p ^ 2)))) := by
  rfl

@[simp, grind =] theorem isPCircular_toClass {p : ℕ} (P : InscribedPolygon (p ^ 2)) :
    P.toClass.IsPCircular ↔ P.IsPCircular := by rfl

/-- Classical `DecidablePred` instance for `InscribedPolygonClass.IsPCircular`. -/
noncomputable instance instDecidablePredIsPCircular (p : ℕ) :
    DecidablePred (@IsPCircular p) := by classical infer_instance

/-- Every `$p$-circular` rotational equivalence class has `0` symmetry axes. -/
theorem IsPCircular.numSymmetryAxes_eq_zero {p : ℕ} {C : InscribedPolygonClass (p ^ 2)}
    (hC : C.IsPCircular) : C.numSymmetryAxes = 0 := by
  induction C using ind with | h P => exact hC.1

end InscribedPolygonClass

/-! ### 3. Symmetry-Category Subtypes of Rotational Equivalence Classes -/

/-- Rotational equivalence classes of regular (or regular star) `n`-polygons ($X_n(n)$). -/
abbrev RegularPolygonClass (n : ℕ) : Type :=
  { C : InscribedPolygonClass n // C.numSymmetryAxes = n }

/-- Rotational equivalence classes of `n`-polygons with `≥ 1` symmetry axis ($X_{1+}(n)$). -/
abbrev SymmetricPolygonClass (n : ℕ) : Type :=
  { C : InscribedPolygonClass n // 1 ≤ C.numSymmetryAxes }

/-- Rotational equivalence classes of `n`-polygons with `1` symmetry axis ($X_1(n)$). -/
abbrev UniAxialPolygonClass (n : ℕ) : Type :=
  { C : InscribedPolygonClass n // C.numSymmetryAxes = 1 }

/-- Rotational equivalence classes of `n`-polygons with `0` symmetry axes ($X_0(n)$). -/
abbrev ZeroAxisPolygonClass (n : ℕ) : Type :=
  { C : InscribedPolygonClass n // C.numSymmetryAxes = 0 }

/-- Rotational equivalence classes of `p^2`-polygons with `≥ p` symmetry axes ($X_{p+}(p^2)$). -/
abbrev PAxialOrRegularClass (p : ℕ) : Type :=
  { C : InscribedPolygonClass (p ^ 2) // p ≤ C.numSymmetryAxes }

/-- Rotational equivalence classes of `p^2`-polygons with `p` symmetry axes ($X_p(p^2)$). -/
abbrev PAxialPolygonClass (p : ℕ) : Type :=
  { C : InscribedPolygonClass (p ^ 2) // C.numSymmetryAxes = p }

/-- Rotational equivalence classes of `$p$-circular` `p^2`-polygons ($X_c(p^2)$). -/
abbrev PCircularPolygonClass (p : ℕ) : Type :=
  { C : InscribedPolygonClass (p ^ 2) // C.IsPCircular }

/-- Rotational equivalence classes of asymmetric non-circular `p^2`-polygons ($X_a(p^2)$). -/
abbrev AsymmetricNonCircularClass (p : ℕ) : Type :=
  { C : InscribedPolygonClass (p ^ 2) // C.numSymmetryAxes = 0 ∧ ¬ C.IsPCircular }

namespace InscribedPolygonClass

/-- Partition of `InscribedPolygonClass n` into `ZeroAxisPolygonClass n` and
`SymmetricPolygonClass n`. -/
theorem card_zeroAxis_add_card_symmetric (n : ℕ) :
    Nat.card (ZeroAxisPolygonClass n) + Nat.card (SymmetricPolygonClass n) =
      Nat.card (InscribedPolygonClass n) := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr ⟨Sum.elim Subtype.val Subtype.val, fun C ↦
    if h : C.numSymmetryAxes = 0 then Sum.inl ⟨C, h⟩
    else Sum.inr ⟨C, Nat.one_le_iff_ne_zero.mpr h⟩, ?_, fun C ↦ by
      by_cases h : C.numSymmetryAxes = 0 <;> simp [h]⟩
  rintro (⟨C, hC⟩ | ⟨C, hC⟩)
  · simp [hC]
  · simp [show C.numSymmetryAxes ≠ 0 by omega]

/-- Partition of `ZeroAxisPolygonClass (p ^ 2)` into `PCircularPolygonClass p` and
`AsymmetricNonCircularClass p`. -/
theorem card_pCircular_add_card_asymmetricNonCircular (p : ℕ) :
    Nat.card (PCircularPolygonClass p) + Nat.card (AsymmetricNonCircularClass p) =
      Nat.card (ZeroAxisPolygonClass (p ^ 2)) := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr ⟨Sum.elim (fun x ↦ ⟨x.1, x.2.numSymmetryAxes_eq_zero⟩)
    (fun x ↦ ⟨x.1, x.2.1⟩), fun x ↦
    if hc : x.1.IsPCircular then Sum.inl ⟨x.1, hc⟩ else Sum.inr ⟨x.1, x.2, hc⟩, ?_,
    fun ⟨C, _⟩ ↦ by by_cases hc : C.IsPCircular <;> simp [hc]⟩
  rintro (⟨C, hC⟩ | ⟨C, _, hnc⟩) <;> simp [*]

end InscribedPolygonClass

end Papers.arxiv_2511_15834
