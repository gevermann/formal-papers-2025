module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups
public import PaperLib.RepresentationTheory.SU2.McKayCorrespondence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2507_23171.DihedralCharacters
public import TauCeti.RepresentationTheory.Pseudoreflection
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Small Subgroups of $GL(2,\mathbb{C})$ and $U(2)$: Goursat & $\mathbb{C}_{n,q}$

Formalizes Section 4.1–4.2.1 of José Luis Cisneros-Molina and Meral Tosun,
*"McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under
standard Lean axioms:

1. Pseudo-reflections and smallness (`Representation.pseudoreflectionSubgroup = ⊥`) in
   $GL(2,\mathbb{C})$ and $U(2)$, together with Weyl's unitary reduction.
2. The $2:1$ cover $\Phi \colon \mathbb{S}^1 \times SU(2) \to U(2)$ (`u2CoverHom`) and Goursat's
   correspondence $(L, L_K; R, R_K)_\phi$, plus the eigenvalue criterion for smallness.
3. Finite subgroups of $\mathbb{S}^1$ (`circleCyclic`) and the smallness and conjugacy
   classification of cyclic subgroups $\mathbb{C}_{n,q} \le U(2)$ (`isSmallU2_cyclicSubgroupU2`,
   `cyclicSubgroupU2_conj_iff`, `isSmallU2_diagonal_eq_cyclicSubgroupU2`).

## Main declarations
* `gl2NatRep`, `u2NatRep`, `IsSmallGL2`, `IsSmallU2`, `isSmallGL2_iff`, `isSmallU2_iff`,
  `exists_conj_u2_of_isSmallGL2`.
* `u2CoverHom`, `u2CoverHom_surjective`, `mem_ker_u2CoverHom`, `natCard_ker_u2CoverHom`,
  `u2CoverPreimage`, `u2L`, `u2LK`, `u2R`, `u2RK`, `u2GoursatEquiv`, `u2FromGoursat`,
  `det_smul_sub_one_eq_zero_iff`.
* `circleGen`, `circleCyclic`, `natCard_circleCyclic`, `eq_circleCyclic_of_finite`,
  `isSmallU2_cyclicSubgroupU2`, `cyclicSubgroupU2_conj_iff`,
  `isSmallU2_diagonal_eq_cyclicSubgroupU2`.

## Source correspondence
* `sec:QS`, `ssec:fs.U2`, `eq:PHI`: `IsSmallGL2`, `IsSmallU2`, `exists_conj_u2_of_isSmallGL2`,
  `u2CoverHom`, `u2GoursatEquiv`, `u2FromGoursat`.
* `sssec:sfsU2` (Cyclic subgroups of $U(2)$): `isSmallU2_cyclicSubgroupU2`,
  `cyclicSubgroupU2_conj_iff`, `isSmallU2_diagonal_eq_cyclicSubgroupU2`.
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Quaternion
open TauCeti (SU2)

private abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

/-! ### 1. Pseudo-Reflections and Smallness in `GL(2, ℂ)` and `U(2)` -/

/-- The natural two-dimensional representation of `G ≤ GL(2, ℂ)` on `Fin 2 → ℂ`. -/
def gl2NatRep (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
    Representation ℂ G (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (g.1 : Mat2)
  map_one' := by ext i j; simp
  map_mul' g₁ g₂ := by ext i j; simp [Module.End.mul_eq_comp]

@[simp] theorem gl2NatRep_apply (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))
    (g : G) (v : Fin 2 → ℂ) :
    gl2NatRep G g v = Matrix.mulVec (g.1 : Matrix (Fin 2) (Fin 2) ℂ) v := by rfl

/-- The natural two-dimensional representation of `G ≤ U(2)` on `Fin 2 → ℂ`. -/
def u2NatRep (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    Representation ℂ G (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (g.1 : Mat2)
  map_one' := by ext i j; simp
  map_mul' g₁ g₂ := by ext i j; simp [Module.End.mul_eq_comp]

@[simp] theorem u2NatRep_apply (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    (g : G) (v : Fin 2 → ℂ) :
    u2NatRep G g v = Matrix.mulVec (g.1 : Matrix (Fin 2) (Fin 2) ℂ) v := by rfl

/-- Canonical group embedding `U(2) →* GL(2, ℂ)`. -/
def u2ToGL2Hom : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun u := ⟨u.1, star u.1, by simp, by simp⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp] theorem coe_u2ToGL2Hom (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    (u2ToGL2Hom u : Matrix (Fin 2) (Fin 2) ℂ) = u.1 := by rfl

theorem u2ToGL2Hom_injective : Function.Injective u2ToGL2Hom := fun _ _ h ↦
  Subtype.ext (congrArg Units.val h)

/-- A subgroup `G ≤ GL(2, ℂ)` is *small* if it contains no pseudo-reflections
(`pseudoreflectionSubgroup = ⊥`). -/
def IsSmallGL2 (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) : Prop :=
  (gl2NatRep G).pseudoreflectionSubgroup = ⊥

/-- A subgroup `G ≤ U(2)` is *small* if it contains no pseudo-reflections. -/
def IsSmallU2 (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : Prop :=
  (u2NatRep G).pseudoreflectionSubgroup = ⊥

private theorem fixedSubmodule_toLin'_eq_ker (M : Mat2) :
    (Matrix.toLin' M).fixedSubmodule = LinearMap.ker (Matrix.toLin' (M - 1)) := by
  ext v; simp [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_ker, map_sub, Matrix.toLin'_one,
    sub_eq_zero]

/-- A non-identity `2 × 2` matrix `M` is a pseudo-reflection (`codim fix(M) = 1`) iff
`det (M - 1) = 0`. -/
theorem finrank_quotient_fixedSubmodule_eq_one_iff {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ≠ 1) :
    Module.finrank ℂ ((Fin 2 → ℂ) ⧸ (Matrix.toLin' M).fixedSubmodule) = 1 ↔
      (M - 1).det = 0 := by
  rw [fixedSubmodule_toLin'_eq_ker]
  set f := Matrix.toLin' (M - 1)
  have hdim : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  have hquot : Module.finrank ℂ ((Fin 2 → ℂ) ⧸ LinearMap.ker f) +
      Module.finrank ℂ (LinearMap.ker f) = 2 := by
    simpa [hdim] using (LinearMap.ker f).finrank_quotient_add_finrank
  have hlt2 : Module.finrank ℂ (LinearMap.ker f) < 2 := by
    by_contra! hge
    have htop : LinearMap.ker f = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
    have hf0 : f = 0 := LinearMap.ker_eq_top.mp htop
    have hM0 : M - 1 = 0 := Matrix.toLin'.injective (by simpa [f] using hf0)
    exact hM (sub_eq_zero.mp hM0)
  have hker_pos : (M - 1).det = 0 ↔ 1 ≤ Module.finrank ℂ (LinearMap.ker f) := by
    rw [← not_iff_not, not_le, Nat.lt_one_iff, Submodule.finrank_eq_zero]
    constructor
    · intro hdet
      have hm : IsUnit (M - 1) := (Matrix.isUnit_iff_isUnit_det (M - 1)).mpr (Ne.isUnit hdet)
      rcases hm.exists_left_inv with ⟨N, hNM⟩
      rw [LinearMap.ker_eq_bot]
      intro u v huv
      have heq := congrArg (Matrix.mulVec N)
        (by rw [← Matrix.toLin'_apply, ← Matrix.toLin'_apply]; exact huv :
          Matrix.mulVec (M - 1) u = Matrix.mulVec (M - 1) v)
      simpa [Matrix.mulVec_mulVec, hNM] using heq
    · intro hker
      have htop : LinearMap.range f = ⊤ :=
        (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mp hker
      have hbij : Function.Bijective f :=
        ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp htop⟩
      let e := LinearEquiv.ofBijective f hbij
      have hcomp : (e.symm : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)).comp f = LinearMap.id := by
        ext v; simp [e]
      have hdet_mul := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id, LinearMap.det_toLin'] at hdet_mul
      exact right_ne_zero_of_mul_eq_one hdet_mul
  rw [hker_pos]; omega

/-- A subgroup `G ≤ GL(2, ℂ)` is small iff every non-identity `g ∈ G` satisfies
`det (g - 1) ≠ 0`. -/
theorem isSmallGL2_iff (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
    IsSmallGL2 G ↔
      ∀ g ∈ G, g ≠ 1 → ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1).det ≠ 0 := by
  rw [IsSmallGL2, eq_bot_iff, Representation.pseudoreflectionSubgroup_le_iff]
  constructor
  · intro h g hg hg1 hdet
    have hmem : (⟨g, hg⟩ : G) = 1 := h ⟨g, hg⟩ (by
      change Module.finrank ℂ ((Fin 2 → ℂ) ⧸ (Matrix.toLin' (g : Mat2)).fixedSubmodule) = 1
      exact (finrank_quotient_fixedSubmodule_eq_one_iff
        (fun h1 ↦ hg1 (Units.ext h1))).mpr hdet)
    exact hg1 (congrArg Subtype.val hmem)
  · intro h ⟨g, hg⟩ hcodim
    have hg1 : g ≠ 1 := fun h1 ↦
      (Representation.ne_one_of_finrank_quotient_fixedSubmodule_eq_one (gl2NatRep G) hcodim)
        (Subtype.ext h1)
    exact absurd ((finrank_quotient_fixedSubmodule_eq_one_iff
      (fun h1 ↦ hg1 (Units.ext h1))).mp hcodim) (h g hg hg1)

/-- A subgroup `G ≤ U(2)` is small iff every non-identity `g ∈ G` satisfies `det (g - 1) ≠ 0`. -/
theorem isSmallU2_iff (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    IsSmallU2 G ↔
      ∀ g ∈ G, g ≠ 1 → ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1).det ≠ 0 := by
  rw [IsSmallU2, eq_bot_iff, Representation.pseudoreflectionSubgroup_le_iff]
  constructor
  · intro h g hg hg1 hdet
    have hmem : (⟨g, hg⟩ : G) = 1 := h ⟨g, hg⟩ (by
      change Module.finrank ℂ ((Fin 2 → ℂ) ⧸ (Matrix.toLin' (g : Mat2)).fixedSubmodule) = 1
      exact (finrank_quotient_fixedSubmodule_eq_one_iff
        (fun h1 ↦ hg1 (Subtype.ext h1))).mpr hdet)
    exact hg1 (congrArg Subtype.val hmem)
  · intro h ⟨g, hg⟩ hcodim
    have hg1 : g ≠ 1 := fun h1 ↦
      (Representation.ne_one_of_finrank_quotient_fixedSubmodule_eq_one (u2NatRep G) hcodim)
        (Subtype.ext h1)
    exact absurd ((finrank_quotient_fixedSubmodule_eq_one_iff
      (fun h1 ↦ hg1 (Subtype.ext h1))).mp hcodim) (h g hg hg1)

theorem isSmallU2_iff_map_gl2 (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    IsSmallU2 G ↔ IsSmallGL2 (G.map u2ToGL2Hom) := by
  rw [isSmallU2_iff, isSmallGL2_iff]
  constructor
  · rintro h _ ⟨g, hg, rfl⟩ hne
    exact h g hg (fun h1 ↦ hne (by rw [h1, map_one]))
  · intro h g hg hne
    exact h (u2ToGL2Hom g) ⟨g, hg, rfl⟩ (fun h1 ↦ hne (u2ToGL2Hom_injective (by simpa using h1)))

theorem isSmallGL2_conj (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))
    (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsSmallGL2 (G.map (MulAut.conj P).toMonoidHom) ↔ IsSmallGL2 G := by
  rw [isSmallGL2_iff, isSmallGL2_iff]
  have hdet (g : GL2) : (((P * g * P⁻¹ : GL2) : Mat2) - 1).det = ((g : Mat2) - 1).det := by
    rw [show ((P * g * P⁻¹ : GL2) : Mat2) - 1 = (P : Mat2) * ((g : Mat2) - 1) * (P⁻¹ : GL2) by
      simp [mul_sub, sub_mul, mul_assoc]]
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (((g : Mat2) - 1).det), mul_assoc,
      ← Matrix.det_mul, show (P : Mat2) * (P⁻¹ : GL2) = 1 from
        congrArg Units.val (mul_inv_cancel P), Matrix.det_one, mul_one]
  constructor
  · intro h g hg hne h0
    refine h (P * g * P⁻¹) ⟨g, hg, rfl⟩ (fun h1 ↦ hne ?_) ?_
    · exact (MulAut.conj P).injective (by simpa [MulAut.conj_apply] using h1)
    · rw [hdet g]; exact h0
  · rintro h _ ⟨g, hg, rfl⟩ hne h0
    refine h g hg (fun h1 ↦ hne ?_) ?_
    · rw [h1]; simp
    · change (((P * g * P⁻¹ : GL2) : Mat2) - 1).det = 0 at h0
      rw [hdet g] at h0; exact h0

theorem isSmallU2_conj (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    (P : Matrix.unitaryGroup (Fin 2) ℂ) :
    IsSmallU2 (G.map (MulAut.conj P).toMonoidHom) ↔ IsSmallU2 G := by
  rw [isSmallU2_iff_map_gl2, isSmallU2_iff_map_gl2, Subgroup.map_map,
    show u2ToGL2Hom.comp (MulAut.conj P).toMonoidHom =
      (MulAut.conj (u2ToGL2Hom P)).toMonoidHom.comp u2ToGL2Hom by ext; simp,
    ← Subgroup.map_map, isSmallGL2_conj]

/-- Every small finite subgroup of `GL(2, ℂ)` is conjugate in `GL(2, ℂ)` to a small finite
subgroup of `U(2)`. -/
theorem exists_conj_u2_of_isSmallGL2
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) [Finite G] (hG : IsSmallGL2 G) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℂ)
      (G' : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)), Finite G' ∧ IsSmallU2 G' ∧
      G.map (MulAut.conj P⁻¹).toMonoidHom = G'.map u2ToGL2Hom := by
  obtain ⟨P, hP⟩ := Matrix.exists_conj_mem_unitaryGroup_of_finite G
  let G' : Subgroup U2 := (G.map (MulAut.conj P⁻¹).toMonoidHom).comap u2ToGL2Hom
  have hmap : G'.map u2ToGL2Hom = G.map (MulAut.conj P⁻¹).toMonoidHom := by
    ext x
    simp only [G', Subgroup.mem_map, Subgroup.mem_comap]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨((P⁻¹ * g * P : GL2) : Mat2), hP g hg⟩,
        ⟨g, hg, Units.ext (by simp)⟩, Units.ext rfl⟩
  have hfin_map : Finite (G.map (MulAut.conj P⁻¹).toMonoidHom) :=
    Finite.of_surjective _ ((MulAut.conj P⁻¹).toMonoidHom.subgroupMap_surjective G)
  have hfin : Finite G' :=
    Finite.of_injective (fun x : G' ↦
        (⟨u2ToGL2Hom x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩ : G.map (MulAut.conj P⁻¹).toMonoidHom))
      fun _ _ h ↦ Subtype.ext (u2ToGL2Hom_injective (congrArg Subtype.val h))
  have hsm : IsSmallU2 G' := by
    rw [isSmallU2_iff_map_gl2, hmap, isSmallGL2_conj]; exact hG
  exact ⟨P, G', hfin, hsm, hmap.symm⟩

/-! ### 2. The Double Cover `Circle × SU(2) →* U(2)` and Goursat Correspondence -/

private lemma unitNorm_star_mul_self {w : ℂ} (hw : ‖w‖ = 1) : star w * w = 1 := by
  have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hns, Complex.ofReal_one]

/-- Canonical `2 : 1` homomorphism `Φ : Circle × SU(2) →* U(2)` given by `(z, r) ↦ z • r`. -/
noncomputable def u2CoverHom : Circle × SU2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun p := ⟨(p.1 : ℂ) • (p.2 : Mat2), Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      unitNorm_star_mul_self (mem_sphere_zero_iff_norm.mp p.1.2), one_smul]
    exact Matrix.mem_unitaryGroup_iff'.mp p.2.2.1)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by
    simp only [Prod.fst_mul, Prod.snd_mul, Circle.coe_mul, Submonoid.coe_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (q.1 : ℂ)])

@[simp] theorem coe_u2CoverHom (z : Circle) (r : SU2) :
    (u2CoverHom (z, r) : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) • (r : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- `u2CoverHom : Circle × SU(2) →* U(2)` is surjective. -/
theorem u2CoverHom_surjective : Function.Surjective u2CoverHom := fun u ↦ by
  let δC : ℂ := (u : Mat2).det
  have hδ1 : ‖δC‖ = 1 := by
    have hmu : star (u : Mat2) * (u : Mat2) = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2
    have hd := congrArg Matrix.det hmu
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_one] at hd
    have hns : Complex.normSq δC = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, ← Complex.star_def]
      simpa [δC] using hd
    have hsq : ‖δC‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg δC])
  let δ : Circle := ⟨δC, mem_sphere_zero_iff_norm.mpr hδ1⟩
  let z : Circle := Circle.exp (Complex.arg δ / 2)
  have hz2 : z ^ 2 = δ := by
    rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]
  let rM : Mat2 := (z : ℂ)⁻¹ • (u : Mat2)
  have hz2c : (z : ℂ) ^ 2 = δC := by
    simpa [δ, sq] using congrArg (fun x : Circle ↦ (x : ℂ)) hz2
  have hr_det : rM.det = 1 := by
    dsimp [rM]
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hz2c]
    exact inv_mul_cancel₀ δ.coe_ne_zero
  have hr_u : rM ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.mem_unitaryGroup_iff'.mpr (by
    dsimp [rM]
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      unitNorm_star_mul_self (by simp), one_smul]
    exact Matrix.mem_unitaryGroup_iff'.mp u.2)
  refine ⟨(z, ⟨rM, hr_u, hr_det⟩), Subtype.ext ?_⟩
  dsimp [rM]
  rw [coe_u2CoverHom, smul_smul, mul_inv_cancel₀ z.coe_ne_zero, one_smul]

/-- Exact characterization of `ker u2CoverHom = {(1, 1), (-1, -I)}`. -/
theorem mem_ker_u2CoverHom (p : Circle × SU2) :
    p ∈ u2CoverHom.ker ↔ (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = -1 ∧ p.2 = Matrix.su2NegOne) := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Submonoid.coe_one, coe_u2CoverHom]
  constructor
  · intro h
    have hd : ((p.1 : ℂ) • (p.2 : Mat2)).det = (1 : Mat2).det := congrArg Matrix.det h
    have hdet2 : (p.2 : Mat2).det = 1 := p.2.2.2
    rw [Matrix.det_smul, Fintype.card_fin, hdet2, mul_one, Matrix.det_one] at hd
    have hd2 : (p.1 : ℂ) ^ 2 = 1 := by simpa using hd
    rcases sq_eq_one_iff.mp hd2 with h1 | hm1
    · have hp1 : p.1 = 1 := Subtype.ext h1
      rw [hp1, Circle.coe_one, one_smul] at h
      exact .inl ⟨hp1, Subtype.ext h⟩
    · have hp1 : p.1 = -1 := Subtype.ext hm1
      rw [hp1, Circle.coe_neg, Circle.coe_one, neg_one_smul] at h
      exact .inr ⟨hp1, Subtype.ext (neg_eq_iff_eq_neg.mp h)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]

theorem natCard_ker_u2CoverHom : Nat.card u2CoverHom.ker = 2 := by
  classical
  let e : u2CoverHom.ker ≃ Fin 2 :=
    { toFun := fun p ↦ if p.1.1 = 1 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨(1, 1), (mem_ker_u2CoverHom _).mpr (.inl ⟨rfl, rfl⟩)⟩
        else ⟨(-1, Matrix.su2NegOne), (mem_ker_u2CoverHom _).mpr (.inr ⟨rfl, rfl⟩)⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        rcases (mem_ker_u2CoverHom p).mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp; simp only [h1, ite_true]; exact Subtype.ext (Prod.ext h1.symm h2.symm)
        · have hne : p.1 ≠ 1 := fun hc ↦ absurd (h1.symm.trans hc) (by
            intro hc2; exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hc2) (by norm_num))
          dsimp; simp only [hne, ite_false]; exact Subtype.ext (Prod.ext h1.symm h2.symm)
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · dsimp
          split_ifs with h
          · exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) h) (by norm_num)
          · rfl }
  rw [Nat.card_congr e, Nat.card_fin]

section GoursatU2

/-- Preimage subgroup `H_G := Φ⁻¹(G) ≤ Circle × SU(2)` for `G ≤ U(2)`. -/
noncomputable def u2CoverPreimage (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    Subgroup (Circle × SU2) := G.comap u2CoverHom

/-- First projection `L ≤ Circle` of `Φ⁻¹(G)`. -/
noncomputable def u2L (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : Subgroup Circle :=
  (u2CoverPreimage G).map (MonoidHom.fst Circle SU2)

/-- First kernel `L_K = {z ∈ Circle | (z, 1) ∈ Φ⁻¹(G)}`. -/
noncomputable def u2LK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : Subgroup Circle :=
  (u2CoverPreimage G).comap (MonoidHom.inl Circle SU2)

/-- Second projection `R ≤ SU(2)` of `Φ⁻¹(G)`. -/
noncomputable def u2R (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : Subgroup SU2 :=
  (u2CoverPreimage G).map (MonoidHom.snd Circle SU2)

/-- Second kernel `R_K = {r ∈ SU(2) | (1, r) ∈ Φ⁻¹(G)}`. -/
noncomputable def u2RK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : Subgroup SU2 :=
  (u2CoverPreimage G).comap (MonoidHom.inr Circle SU2)

@[simp] theorem mem_u2CoverPreimage (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    (p : Circle × SU2) : p ∈ u2CoverPreimage G ↔ u2CoverHom p ∈ G := Iff.rfl

@[simp] theorem mem_u2L (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) (z : Circle) :
    z ∈ u2L G ↔ ∃ r : SU2, (z, r) ∈ u2CoverPreimage G :=
  ⟨fun ⟨⟨_, r⟩, h, rfl⟩ ↦ ⟨r, h⟩, fun ⟨r, h⟩ ↦ ⟨(z, r), h, rfl⟩⟩

@[simp] theorem mem_u2LK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) (z : Circle) :
    z ∈ u2LK G ↔ (z, (1 : SU2)) ∈ u2CoverPreimage G := Iff.rfl

@[simp] theorem mem_u2R (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) (r : SU2) :
    r ∈ u2R G ↔ ∃ z : Circle, (z, r) ∈ u2CoverPreimage G :=
  ⟨fun ⟨⟨z, _⟩, h, rfl⟩ ↦ ⟨z, h⟩, fun ⟨z, h⟩ ↦ ⟨(z, r), h, rfl⟩⟩

@[simp] theorem mem_u2RK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) (r : SU2) :
    r ∈ u2RK G ↔ ((1 : Circle), r) ∈ u2CoverPreimage G := Iff.rfl

theorem u2LK_le_u2L (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : u2LK G ≤ u2L G :=
  fun z h ↦ (mem_u2L G z).mpr ⟨1, h⟩

theorem u2RK_le_u2R (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) : u2RK G ≤ u2R G :=
  fun r h ↦ (mem_u2R G r).mpr ⟨1, h⟩

theorem neg_one_mem_u2L (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    (-1 : Circle) ∈ u2L G :=
  (mem_u2L G (-1)).mpr ⟨Matrix.su2NegOne, by
    rw [mem_u2CoverPreimage, show u2CoverHom (-1, Matrix.su2NegOne) = 1 from
      (mem_ker_u2CoverHom _).mpr (.inr ⟨rfl, rfl⟩)]
    exact G.one_mem⟩

theorem su2NegOne_mem_u2R (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    Matrix.su2NegOne ∈ u2R G :=
  (mem_u2R G Matrix.su2NegOne).mpr ⟨-1, by
    rw [mem_u2CoverPreimage, show u2CoverHom (-1, Matrix.su2NegOne) = 1 from
      (mem_ker_u2CoverHom _).mpr (.inr ⟨rfl, rfl⟩)]
    exact G.one_mem⟩

theorem neg_one_mem_u2LK_iff (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    (-1 : Circle) ∈ u2LK G ↔ Matrix.su2NegOne ∈ u2RK G := by
  rw [mem_u2LK, mem_u2RK, mem_u2CoverPreimage, mem_u2CoverPreimage]
  have heq : u2CoverHom ((-1 : Circle), (1 : SU2)) = u2CoverHom ((1 : Circle), Matrix.su2NegOne) :=
    Subtype.ext (by simp)
  rw [heq]

theorem finite_u2CoverPreimage (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] :
    Finite (u2CoverPreimage G) := by
  classical
  let sgn (z : Circle) : Bool := decide (0 < (z : ℂ).im ∨ ((z : ℂ).im = 0 ∧ 0 ≤ (z : ℂ).re))
  have hsgn_neg (z : Circle) : sgn (-z) ≠ sgn z := by
    intro h
    have hiff : (0 < -(z : ℂ).im ∨ (-(z : ℂ).im = 0 ∧ 0 ≤ -(z : ℂ).re)) ↔
        (0 < (z : ℂ).im ∨ ((z : ℂ).im = 0 ∧ 0 ≤ (z : ℂ).re)) := by
      simpa [sgn, show ((-z : Circle) : ℂ).re = -(z : ℂ).re from rfl,
        show ((-z : Circle) : ℂ).im = -(z : ℂ).im from rfl] using
        congrArg (fun b : Bool ↦ b = true) h
    rcases lt_trichotomy (z : ℂ).im 0 with him | him | him
    · exact absurd (hiff.mp (.inl (by linarith))) (by rintro (h | ⟨h, _⟩) <;> linarith)
    · have hre : (z : ℂ).re ≠ 0 := fun hr ↦ z.coe_ne_zero (Complex.ext hr him)
      rcases lt_or_gt_of_ne hre with hlt | hgt
      · exact absurd (hiff.mp (.inr ⟨by linarith, by linarith⟩))
          (by rintro (h | ⟨_, h⟩) <;> linarith)
      · exact absurd (hiff.mpr (.inr ⟨him, hgt.le⟩)) (by rintro (h | ⟨_, h⟩) <;> linarith)
    · exact absurd (hiff.mpr (.inl him)) (by rintro (h | ⟨h, _⟩) <;> linarith)
  refine Finite.of_injective (fun x : u2CoverPreimage G ↦
      ((⟨u2CoverHom x.1, x.2⟩, sgn x.1.1) : G × Bool)) fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ ?_
  simp only [Prod.mk.injEq] at h
  have hu : u2CoverHom a = u2CoverHom b := congrArg Subtype.val h.1
  have hker : a * b⁻¹ ∈ u2CoverHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hu, mul_inv_cancel]
  rcases (mem_ker_u2CoverHom _).mp hker with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext (mul_inv_eq_one.mp h1) (mul_inv_eq_one.mp h2))
  · have ha1 : a.1 = -b.1 := by
      have hmul := congrArg (· * b.1) (show a.1 * b.1⁻¹ = -1 from h1)
      simpa [mul_assoc] using hmul
    exfalso; exact hsgn_neg b.1 (by simpa [ha1] using h.2)

theorem finite_u2L (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] : Finite (u2L G) :=
  have := finite_u2CoverPreimage G
  Finite.of_surjective _ ((MonoidHom.fst Circle SU2).subgroupMap_surjective _)

theorem finite_u2R (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] : Finite (u2R G) :=
  have := finite_u2CoverPreimage G
  Finite.of_surjective _ ((MonoidHom.snd Circle SU2).subgroupMap_surjective _)

theorem finite_u2LK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] : Finite (u2LK G) :=
  have := finite_u2L G
  Finite.of_injective (Subgroup.inclusion (u2LK_le_u2L G)) (Subgroup.inclusion_injective _)

theorem finite_u2RK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] : Finite (u2RK G) :=
  have := finite_u2R G
  Finite.of_injective (Subgroup.inclusion (u2RK_le_u2R G)) (Subgroup.inclusion_injective _)

/-- Normalized subgroup `I_G ≤ L × R` projecting surjectively onto both `L` and `R`. -/
noncomputable def u2Subdirect (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    Subgroup (u2L G × u2R G) :=
  (u2CoverPreimage G).comap ((u2L G).subtype.prodMap (u2R G).subtype)

theorem u2Subdirect_surj_fst (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    Function.Surjective (Prod.fst ∘ (u2Subdirect G).subtype) := fun ⟨z, hz⟩ ↦ by
  obtain ⟨r, hr⟩ := (mem_u2L G z).mp hz
  exact ⟨⟨(⟨z, hz⟩, ⟨r, (mem_u2R G r).mpr ⟨z, hr⟩⟩), hr⟩, rfl⟩

theorem u2Subdirect_surj_snd (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    Function.Surjective (Prod.snd ∘ (u2Subdirect G).subtype) := fun ⟨r, hr⟩ ↦ by
  obtain ⟨z, hz⟩ := (mem_u2R G r).mp hr
  exact ⟨⟨(⟨z, (mem_u2L G z).mpr ⟨r, hz⟩⟩, ⟨r, hr⟩), hz⟩, rfl⟩

theorem u2Subdirect_goursatFst (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    (u2Subdirect G).goursatFst = (u2LK G).subgroupOf (u2L G) := by
  ext z; simp [Subgroup.mem_goursatFst, u2Subdirect]; rfl

theorem u2Subdirect_goursatSnd (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    (u2Subdirect G).goursatSnd = (u2RK G).subgroupOf (u2R G) := by
  ext r; simp [Subgroup.mem_goursatSnd, u2Subdirect]; rfl

instance instNormalU2RKSubgroupOf (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    ((u2RK G).subgroupOf (u2R G)).Normal := by
  rw [← u2Subdirect_goursatSnd G]
  exact Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)

/-- Goursat isomorphism `ϕ : L / L_K ≃* R / R_K` for any subgroup `G ≤ U(2)`. -/
noncomputable def u2GoursatEquiv (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    (u2L G ⧸ (u2LK G).subgroupOf (u2L G)) ≃* (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) :=
  have := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
  have := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
  (QuotientGroup.quotientMulEquivOfEq (u2Subdirect_goursatFst G).symm).trans
    ((Subgroup.goursatMulEquiv (u2Subdirect_surj_fst G) (u2Subdirect_surj_snd G)).trans
      (QuotientGroup.quotientMulEquivOfEq (u2Subdirect_goursatSnd G)))

theorem mem_u2CoverPreimage_iff_goursat (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    {z : Circle} {r : SU2} :
    (z, r) ∈ u2CoverPreimage G ↔ ∃ (hz : z ∈ u2L G) (hr : r ∈ u2R G),
      u2GoursatEquiv G (QuotientGroup.mk ⟨z, hz⟩) = QuotientGroup.mk ⟨r, hr⟩ := by
  have := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
  have := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
  have heval (hz : z ∈ u2L G) (hr : r ∈ u2R G) :
      u2GoursatEquiv G (QuotientGroup.mk ⟨z, hz⟩) = QuotientGroup.mk ⟨r, hr⟩ ↔
        Subgroup.goursatMulEquiv (u2Subdirect_surj_fst G) (u2Subdirect_surj_snd G)
          (QuotientGroup.mk ⟨z, hz⟩) = QuotientGroup.mk ⟨r, hr⟩ := by
    dsimp [u2GoursatEquiv]
    have hmk : QuotientGroup.quotientMulEquivOfEq (u2Subdirect_goursatSnd G)
        (QuotientGroup.mk ⟨r, hr⟩) = QuotientGroup.mk ⟨r, hr⟩ :=
      QuotientGroup.quotientMulEquivOfEq_mk _ _
    conv_lhs => rhs; rw [← hmk]
    exact (QuotientGroup.quotientMulEquivOfEq (u2Subdirect_goursatSnd G)).injective.eq_iff
  constructor
  · intro hp
    have hz : z ∈ u2L G := (mem_u2L G z).mpr ⟨r, hp⟩
    have hr : r ∈ u2R G := (mem_u2R G r).mpr ⟨z, hp⟩
    refine ⟨hz, hr, (heval hz hr).mpr ?_⟩
    exact Subgroup.goursatMulEquiv_mk_of_mem (u2Subdirect_surj_fst G) (u2Subdirect_surj_snd G)
      (show (⟨z, hz⟩, ⟨r, hr⟩) ∈ u2Subdirect G from hp)
  · rintro ⟨hz, hr, heq⟩
    exact (Subgroup.mem_iff_goursatMulEquiv_mk_eq (u2Subdirect_surj_fst G)
      (u2Subdirect_surj_snd G)).mpr ((heval hz hr).mp heq)

/-- Reconstruct a subgroup `G = Φ((L, L_K; R, R_K)_ϕ) ≤ U(2)` from Goursat data. -/
noncomputable def u2FromGoursat {L : Subgroup Circle} {L_K : Subgroup L} [L_K.Normal]
    {R : Subgroup SU2} {R_K : Subgroup R} [R_K.Normal]
    (ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K)) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  ((QuotientGroup.goursatSubgroup L_K R_K ϕ).map (L.subtype.prodMap R.subtype)).map u2CoverHom

theorem finite_u2FromGoursat {L : Subgroup Circle} {L_K : Subgroup L} [L_K.Normal]
    {R : Subgroup SU2} {R_K : Subgroup R} [R_K.Normal]
    (ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K)) [Finite L] [Finite R] : Finite (u2FromGoursat ϕ) := by
  have _ : Finite (QuotientGroup.goursatSubgroup L_K R_K ϕ) := Subtype.finite
  have _ : Finite ((QuotientGroup.goursatSubgroup L_K R_K ϕ).map (L.subtype.prodMap R.subtype)) :=
    Finite.of_surjective _ ((L.subtype.prodMap R.subtype).subgroupMap_surjective _)
  exact Finite.of_surjective _ (u2CoverHom.subgroupMap_surjective _)

theorem mem_u2FromGoursat_iff {L : Subgroup Circle} {L_K : Subgroup L} [L_K.Normal]
    {R : Subgroup SU2} {R_K : Subgroup R} [R_K.Normal]
    (ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K)) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    u ∈ u2FromGoursat ϕ ↔ ∃ (z : L) (r : R),
      ϕ (QuotientGroup.mk z) = QuotientGroup.mk r ∧ u2CoverHom (z.1, r.1) = u := by
  simp only [u2FromGoursat, Subgroup.mem_map, QuotientGroup.mem_goursatSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨⟨z, r⟩, hϕ, rfl⟩, hu⟩; exact ⟨z, r, hϕ, hu⟩
  · rintro ⟨z, r, hϕ, hu⟩; exact ⟨_, ⟨(z, r), hϕ, rfl⟩, hu⟩

/-- Reconstructing `G` from its Goursat invariants recovers `G` identically. -/
theorem u2FromGoursat_u2GoursatEquiv (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) :
    u2FromGoursat (u2GoursatEquiv G) = G := by
  ext u; rw [mem_u2FromGoursat_iff]
  constructor
  · rintro ⟨z, r, hϕ, rfl⟩
    exact (mem_u2CoverPreimage_iff_goursat G).mpr ⟨z.2, r.2, hϕ⟩
  · intro hu
    obtain ⟨⟨z, r⟩, h⟩ := u2CoverHom_surjective u
    have hp : (z, r) ∈ u2CoverPreimage G := by simpa [h] using hu
    obtain ⟨hz, hr, hϕ⟩ := (mem_u2CoverPreimage_iff_goursat G).mp hp
    exact ⟨⟨z, hz⟩, ⟨r, hr⟩, hϕ, h⟩

theorem natCard_u2CoverPreimage_eq_two_mul
    (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] :
    Nat.card (u2CoverPreimage G) = 2 * Nat.card G := by
  let φ : u2CoverPreimage G →* G :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨u2CoverHom p, hp⟩,
      map_one' := Subtype.ext u2CoverHom.map_one,
      map_mul' := fun _ _ ↦ Subtype.ext (u2CoverHom.map_mul _ _) }
  have hsurj : Function.Surjective φ := fun ⟨g, hg⟩ ↦
    let ⟨p, hp⟩ := u2CoverHom_surjective g; ⟨⟨p, by simpa [hp] using hg⟩, Subtype.ext hp⟩
  have hker : φ.ker ≃* u2CoverHom.ker :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, MonoidHom.mem_ker.mpr (congrArg Subtype.val
        (MonoidHom.mem_ker.mp hx))⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨⟨p, by simp [MonoidHom.mem_ker.mp hp]⟩,
        MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hp))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have _ := finite_u2CoverPreimage G
  have hq := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rwa [Nat.card_congr hq.toEquiv, Nat.card_congr hker.toEquiv, natCard_ker_u2CoverHom,
    mul_comm] at hc

theorem natCard_u2L_mul_u2RK (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] :
    Nat.card (u2CoverPreimage G) = Nat.card (u2L G) * Nat.card (u2RK G) := by
  let φ : u2CoverPreimage G →* u2L G :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, (mem_u2L G p.1).mpr ⟨p.2, hp⟩⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective φ := fun ⟨z, hz⟩ ↦
    let ⟨r, hr⟩ := (mem_u2L G z).mp hz; ⟨⟨(z, r), hr⟩, rfl⟩
  have hker : φ.ker ≃* u2RK G :=
    { toFun := fun ⟨⟨⟨z, r⟩, hp⟩, hx⟩ ↦ ⟨r, by
        have h1 : z = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
        simpa [mem_u2RK, h1] using hp⟩
      invFun := fun ⟨r, hr⟩ ↦ ⟨⟨(1, r), hr⟩, MonoidHom.mem_ker.mpr rfl⟩
      left_inv := fun ⟨⟨⟨z, r⟩, hp⟩, hx⟩ ↦ by
        have h1 : z = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx); subst h1; rfl
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have _ := finite_u2CoverPreimage G
  have hq := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rwa [Nat.card_congr hq.toEquiv, Nat.card_congr hker.toEquiv] at hc

theorem natCard_u2LK_mul_u2R (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] :
    Nat.card (u2CoverPreimage G) = Nat.card (u2LK G) * Nat.card (u2R G) := by
  let φ : u2CoverPreimage G →* u2R G :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.2, (mem_u2R G p.2).mpr ⟨p.1, hp⟩⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective φ := fun ⟨r, hr⟩ ↦
    let ⟨z, hz⟩ := (mem_u2R G r).mp hr; ⟨⟨(z, r), hz⟩, rfl⟩
  have hker : φ.ker ≃* u2LK G :=
    { toFun := fun ⟨⟨⟨z, r⟩, hp⟩, hx⟩ ↦ ⟨z, by
        have h1 : r = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
        simpa [mem_u2LK, h1] using hp⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨⟨(z, 1), hz⟩, MonoidHom.mem_ker.mpr rfl⟩
      left_inv := fun ⟨⟨⟨z, r⟩, hp⟩, hx⟩ ↦ by
        have h1 : r = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx); subst h1; rfl
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have _ := finite_u2CoverPreimage G
  have hq := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rwa [Nat.card_congr hq.toEquiv, Nat.card_congr hker.toEquiv, mul_comm] at hc

/-- **Trace/real-part pseudo-reflection criterion** on `Circle × unitary ℍ[ℝ]`:
`det (z • toSU q - 1) = 0 ↔ Re(z) = Re(q)`. -/
theorem det_smul_sub_one_eq_zero_iff (z : Circle) (q : unitary ℍ[ℝ]) :
    (((z : ℂ) • (Quaternion.unitaryEquivSpecialUnitaryGroup q : Matrix (Fin 2) (Fin 2) ℂ)) -
      1).det = 0 ↔ (z : ℂ).re = (q : ℍ[ℝ]).re := by
  set M := (Quaternion.unitaryEquivSpecialUnitaryGroup q : Mat2)
  have hdetM : M.det = 1 := (Quaternion.unitaryEquivSpecialUnitaryGroup q).2.2
  have htrM : M.trace = ((2 * (q : ℍ[ℝ]).re : ℝ) : ℂ) := by
    dsimp [M]
    rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.trace_toComplexMatrix]
  have hid : (((z : ℂ) • M) - 1).det =
      (z : ℂ) * ((z : ℂ) + ((z⁻¹ : Circle) : ℂ) - M.trace) := by
    have hm : ((z : ℂ) • M - 1).det = (z : ℂ) ^ 2 * M.det - (z : ℂ) * M.trace + 1 := by
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.trace_fin_two]
      have h00 : (1 : Mat2) 0 0 = 1 := rfl
      have h11 : (1 : Mat2) 1 1 = 1 := rfl
      have h01 : (1 : Mat2) 0 1 = 0 := rfl
      have h10 : (1 : Mat2) 1 0 = 0 := rfl
      rw [h00, h11, h01, h10]; ring
    rw [hm, hdetM, Circle.coe_inv]
    have h0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
    field_simp [h0]; ring
  have hre : (z : ℂ) + ((z⁻¹ : Circle) : ℂ) = ((2 * (z : ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [hid, hre, htrM, mul_eq_zero]
  simp only [z.coe_ne_zero, false_or, sub_eq_zero, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

end GoursatU2

/-! ### 3. Finite Subgroups of `Circle` and Smallness / Conjugacy of `C_{n,q}` -/

/-- Canonical generator `exp (2π i / n)` of the cyclic subgroup of order `n` in `Circle`. -/
noncomputable def circleGen (n : ℕ) : Circle := Circle.exp (2 * Real.pi / n)

theorem circleGen_def (n : ℕ) : circleGen n = Circle.exp (2 * Real.pi / n) := by rfl

/-- Canonical cyclic subgroup `C_n ≤ Circle` of order `n`. -/
noncomputable def circleCyclic (n : ℕ) : Subgroup Circle := Subgroup.zpowers (circleGen n)

theorem circleCyclic_def (n : ℕ) : circleCyclic n = Subgroup.zpowers (circleGen n) := by rfl

theorem orderOf_circleGen {n : ℕ} (hn : 0 < n) : orderOf (circleGen n) = n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (orderOf_eq_iff hn).mpr ⟨?_, fun m hm hpos hm1 ↦ ?_⟩
  · have hpow (k : ℕ) : circleGen n ^ k = Circle.exp ((k : ℝ) * (2 * Real.pi / n)) := by
      induction k with
      | zero => simp [Circle.exp_zero]
      | succ k ih => rw [pow_succ, ih, circleGen, ← Circle.exp_add]; congr 1; push_cast; ring
    rw [hpow n, mul_div_cancel₀ _ hnR]; exact Circle.exp_two_pi
  · have hpow (k : ℕ) : circleGen n ^ k = Circle.exp ((k : ℝ) * (2 * Real.pi / n)) := by
      induction k with
      | zero => simp [Circle.exp_zero]
      | succ k ih => rw [pow_succ, ih, circleGen, ← Circle.exp_add]; congr 1; push_cast; ring
    rw [hpow m, ← Circle.exp_zero, Circle.exp_eq_exp] at hm1
    rcases hm1 with ⟨k, hk⟩
    have hmul : (m : ℝ) / n = k := mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (by linarith [(show (m : ℝ) / n * (2 * Real.pi) = m * (2 * Real.pi / n) by ring)])
    have hmZ : (m : ℤ) = k * n := by exact_mod_cast (div_eq_iff hnR).mp hmul
    have : 0 < k := by by_contra! hle; nlinarith
    have : (n : ℤ) ≤ m := by nlinarith
    omega

theorem natCard_circleCyclic {n : ℕ} (hn : 0 < n) : Nat.card (circleCyclic n) = n := by
  rw [circleCyclic, Nat.card_zpowers, orderOf_circleGen hn]

/-- Every finite subgroup `K ≤ Circle` equals `circleCyclic (Nat.card K)`. -/
theorem eq_circleCyclic_of_finite (K : Subgroup Circle) [Finite K] :
    K = circleCyclic (Nat.card K) := by
  let _ := Fintype.ofFinite K
  set n := Nat.card K
  have hn : 0 < n := Nat.card_pos
  have _ : Finite (circleCyclic n) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_circleCyclic hn]; omega)
  have hpow (k : ℤ) : circleGen n ^ k = Circle.exp ((k : ℝ) * (2 * Real.pi / n)) := by
    induction k using Int.induction_on with
    | zero => simp [Circle.exp_zero]
    | succ m ih => rw [zpow_add_one, ih, circleGen, ← Circle.exp_add]; congr 1; push_cast; ring
    | pred m ih =>
      rw [zpow_sub_one, ih, circleGen, ← Circle.exp_neg, ← Circle.exp_add]
      congr 1; push_cast; ring
  have hle : K ≤ circleCyclic n := fun z hz ↦ by
    have hzn : z ^ n = 1 := by
      have := pow_card_eq_one (x := (⟨z, hz⟩ : K))
      rw [← Nat.card_eq_fintype_card] at this
      exact congrArg Subtype.val this
    rw [← Circle.exp_arg z, show (Circle.exp (Complex.arg z)) ^ n =
        Circle.exp ((n : ℝ) * Complex.arg z) by
      induction n with
      | zero => simp [Circle.exp_zero]
      | succ m ih => rw [pow_succ, ih, ← Circle.exp_add]; congr 1; push_cast; ring,
      ← Circle.exp_zero, Circle.exp_eq_exp] at hzn
    rcases hzn with ⟨k, hk⟩
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : Complex.arg z = (k : ℝ) * (2 * Real.pi / n) := by
      rw [zero_add] at hk
      calc Complex.arg z = ((n : ℝ) * Complex.arg z) / n := by rw [mul_div_cancel_left₀ _ hnR]
        _ = ((k : ℝ) * (2 * Real.pi)) / n := by rw [hk]
        _ = (k : ℝ) * (2 * Real.pi / n) := by ring
    exact ⟨k, by dsimp only; rw [hpow k, ← harg, Circle.exp_arg]⟩
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [natCard_circleCyclic hn])

/-- The cyclic subgroups `C_{n, q} ≤ U(2)` with `0 < q < n` and `gcd(n, q) = 1` are small. -/
theorem isSmallU2_cyclicSubgroupU2 {n q : ℕ} (hq0 : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) : IsSmallU2 (cyclicSubgroupU2 n q) := by
  have hn : 0 < n := by omega
  rw [isSmallU2_iff]; intro g hg hne hdet
  rw [cyclicSubgroupU2_def, Subgroup.mem_zpowers_iff] at hg
  rcases hg with ⟨k, rfl⟩
  have hm : ((cyclicGenU2 n q ^ k : U2) : Mat2) =
      Matrix.diagonal ![zeta n ^ k, (zeta n ^ q) ^ k] := by
    have hz (a : ℕ) : ((cyclicGenU2 n q ^ a : U2) : Mat2) =
        Matrix.diagonal ![zeta n ^ a, (zeta n ^ q) ^ a] := by
      induction a with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ a ih =>
        rw [pow_succ, Submonoid.coe_mul, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [coe_cyclicGenU2, cyclicGenMatrix_def, pow_succ]
    cases k with
    | ofNat a => simpa using hz a
    | negSucc a =>
      have coe_u2_inv (x : U2) : ((x⁻¹ : U2) : Mat2) = star (x : Mat2) := by
        calc ((x⁻¹ : U2) : Mat2)
            = ((x⁻¹ : U2) : Mat2) * ((x : Mat2) * star (x : Mat2)) := by
              rw [Matrix.mem_unitaryGroup_iff.mp x.2, Matrix.mul_one]
          _ = ((x⁻¹ * x : U2) : Mat2) * star (x : Mat2) := by
              rw [Submonoid.coe_mul, Matrix.mul_assoc]
          _ = star (x : Mat2) := by rw [inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]
      have hstar_zeta : (starRingEnd ℂ) (zeta n) = (zeta n)⁻¹ := by
        rw [← Complex.star_def, star_zeta]
      rw [zpow_negSucc, coe_u2_inv, hz (a + 1)]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [zpow_negSucc, hstar_zeta, inv_pow, ← pow_mul]
  rw [hm] at hdet
  have hdiag : Matrix.diagonal ![zeta n ^ k, (zeta n ^ q) ^ k] - 1 =
      Matrix.diagonal ![zeta n ^ k - 1, (zeta n ^ q) ^ k - 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two, mul_eq_zero] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero] at hdet
  have hord := isPrimitiveRoot_zeta hn
  have hzqn : (zeta n ^ q) ^ n = 1 := by
    rw [← pow_mul, mul_comm q n, pow_mul, zeta_pow_self, one_pow]
  have h1 : (cyclicGenU2 n q ^ k : U2) = 1 := by
    rcases hdet with hk | hqk
    · obtain ⟨m, hm'⟩ := hord.zpow_eq_one_iff_dvd k |>.mp hk
      apply Subtype.ext; rw [hm]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hm', zpow_mul, zpow_natCast, zeta_pow_self, hzqn]
    · rw [← zpow_natCast, ← zpow_mul] at hqk
      have hdvd : (n : ℤ) ∣ (q : ℤ) * k := (hord.zpow_eq_one_iff_dvd _).mp hqk
      have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
      have hndvd : (n : ℤ) ∣ k := hcopZ.dvd_of_dvd_mul_left hdvd
      obtain ⟨m, hm'⟩ := hndvd
      apply Subtype.ext; rw [hm]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hm', zpow_mul, zpow_natCast, zeta_pow_self, hzqn]
  exact hne h1

/-- **Conjugacy criterion for `C_{n,q}` and `C_{n',q'}`** in `GL(2, ℂ)`:
with `2 ≤ n, n'`, `0 < q < n`, `0 < q' < n'`, `C_{n,q}` and `C_{n',q'}` are conjugate in
`GL(2, ℂ)` iff `n = n'` and (`q = q'` or `q * q' ≡ 1 [MOD n]`) (generalizing the coprime/small
statement in the paper). -/
theorem cyclicSubgroupU2_conj_iff {n q n' q' : ℕ} (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hq0 : 0 < q) (hqn : q < n) (hq0' : 0 < q') (hqn' : q' < n') :
    (∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      ((cyclicSubgroupU2 n q).map u2ToGL2Hom).map (MulAut.conj P).toMonoidHom =
        (cyclicSubgroupU2 n' q').map u2ToGL2Hom) ↔
      n = n' ∧ (q = q' ∨ (q * q') % n = 1 % n) := by
  have hn_pos : 0 < n := by omega
  have hn'_pos : 0 < n' := by omega
  have heq_card (m r : ℕ) (hm : 0 < m) :
      Nat.card ((cyclicSubgroupU2 m r).map u2ToGL2Hom) = m := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ u2ToGL2Hom_injective).toEquiv.symm,
      Nat.card_congr (cyclicSubgroupU2Equiv m r hm).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  constructor
  · rintro ⟨P, hconj⟩
    have hcard := congrArg (fun S : Subgroup GL2 ↦ Nat.card S) hconj
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _
        (MulAut.conj P).injective).toEquiv.symm, heq_card n q hn_pos,
      heq_card n' q' hn'_pos] at hcard
    subst hcard
    refine ⟨rfl, ?_⟩
    have hgen : u2ToGL2Hom (cyclicGenU2 n q) ∈
        ((cyclicSubgroupU2 n q).map u2ToGL2Hom) :=
      ⟨cyclicGenU2 n q, by rw [cyclicSubgroupU2_def]; exact Subgroup.mem_zpowers _, rfl⟩
    have himg : P * u2ToGL2Hom (cyclicGenU2 n q) * P⁻¹ ∈
        (cyclicSubgroupU2 n q').map u2ToGL2Hom := hconj ▸ ⟨_, hgen, rfl⟩
    rcases himg with ⟨u, hu, hk⟩
    rw [SetLike.mem_coe, cyclicSubgroupU2_def, Subgroup.mem_zpowers_iff] at hu
    rcases hu with ⟨k, rfl⟩
    have hkmat : (P : Mat2) * cyclicGenMatrix n q * (P⁻¹ : GL2) =
        ((cyclicGenU2 n q' ^ k : U2) : Mat2) := by
      calc (P : Mat2) * cyclicGenMatrix n q * (P⁻¹ : GL2)
          = ((P * u2ToGL2Hom (cyclicGenU2 n q) * P⁻¹ : GL2) : Mat2) := by
              simp [coe_cyclicGenU2]
        _ = ((u2ToGL2Hom (cyclicGenU2 n q' ^ k) : GL2) : Mat2) := by rw [hk]
        _ = ((cyclicGenU2 n q' ^ k : U2) : Mat2) := rfl
    have hpowM : ∀ a : ℕ, ((cyclicGenU2 n q' ^ a : U2) : Mat2) =
        Matrix.diagonal ![zeta n ^ a, (zeta n ^ q') ^ a] := fun a ↦ by
      induction a with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ a ih =>
        rw [pow_succ, Submonoid.coe_mul, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [coe_cyclicGenU2, cyclicGenMatrix_def, pow_succ]
    obtain ⟨m, hm_lt, hm_eq⟩ : ∃ m < n, ((cyclicGenU2 n q' ^ k : U2) : Mat2) =
        Matrix.diagonal ![zeta n ^ m, zeta n ^ (m * q')] := by
      let m := (k % (n : ℤ)).toNat
      have hm0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      have hm_lt : m < n := by
        have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n); omega
      have hkm : (m : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hm0
      have hsub : cyclicGenU2 n q' ^ k = cyclicGenU2 n q' ^ m := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, k = n * t + m :=
          ⟨k / n, by linarith [Int.emod_add_mul_ediv k n, hkm]⟩
        have hzq' : (zeta n ^ q') ^ n = 1 := by
          rw [← pow_mul, mul_comm q' n, pow_mul, zeta_pow_self, one_pow]
        have hn1 : cyclicGenU2 n q' ^ n = 1 := by
          apply Subtype.ext; rw [Submonoid.coe_one, hpowM n]
          ext i j; fin_cases i <;> fin_cases j <;> simp [hzq', zeta_pow_self]
        rw [ht, zpow_add, zpow_mul, zpow_natCast, hn1, one_zpow, one_mul, zpow_natCast]
      refine ⟨m, hm_lt, ?_⟩
      rw [hsub, hpowM m, ← pow_mul, mul_comm q' m]
    rw [← hkmat] at hm_eq
    have htr : (cyclicGenMatrix n q).trace =
        (Matrix.diagonal ![zeta n ^ m, zeta n ^ (m * q')]).trace := by
      rw [← hm_eq, Matrix.trace_mul_cycle, show (P⁻¹ : GL2).1 * (P : GL2).1 = 1 from
        congrArg Units.val (inv_mul_cancel P), Matrix.one_mul]
    have hdet : (cyclicGenMatrix n q).det =
        (Matrix.diagonal ![zeta n ^ m, zeta n ^ (m * q')]).det := by
      calc (cyclicGenMatrix n q).det
          = (cyclicGenMatrix n q).det * ((P : GL2).1 * (P⁻¹ : GL2).1).det := by
              rw [show (P : GL2).1 * (P⁻¹ : GL2).1 = 1 from
                congrArg Units.val (mul_inv_cancel P), Matrix.det_one, mul_one]
        _ = (P : Mat2).det * (cyclicGenMatrix n q).det * (P⁻¹ : GL2).1.det := by
              rw [Matrix.det_mul]; ring
        _ = ((P : Mat2) * cyclicGenMatrix n q * (P⁻¹ : GL2).1).det := by
              rw [Matrix.det_mul, Matrix.det_mul]
        _ = (Matrix.diagonal ![zeta n ^ m, zeta n ^ (m * q')]).det := by rw [hm_eq]
    simp only [cyclicGenMatrix_def, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at htr hdet
    have hroot : (zeta n - zeta n ^ m) * (zeta n - zeta n ^ (m * q')) = 0 := by
      linear_combination (zeta n) * htr - hdet
    have hprim := isPrimitiveRoot_zeta hn_pos
    rcases mul_eq_zero.mp hroot with h1 | h2
    · have hzm : zeta n ^ 1 = zeta n ^ m := by simpa [sub_eq_zero] using h1
      have hm1 : 1 = m := hprim.pow_inj (by omega) hm_lt hzm
      subst hm1
      have hzq : zeta n ^ q = zeta n ^ q' := by linear_combination htr - sub_eq_zero.mp h1
      exact .inl (hprim.pow_inj hqn hqn' hzq)
    · have hzm : zeta n ^ 1 = zeta n ^ (m * q') := by simpa [sub_eq_zero] using h2
      have hzq : zeta n ^ q = zeta n ^ m := by linear_combination htr - sub_eq_zero.mp h2
      have hqm : q = m := hprim.pow_inj hqn hm_lt hzq
      rw [← hqm] at hzm
      have hmod_pow : zeta n ^ ((q * q') % n) = zeta n ^ 1 := by
        calc zeta n ^ ((q * q') % n)
            = zeta n ^ ((q * q') % n) * (zeta n ^ n) ^ ((q * q') / n) := by
                rw [zeta_pow_self, one_pow, mul_one]
          _ = zeta n ^ (q * q') := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
          _ = zeta n ^ 1 := by rw [← hzm]
      have hmod : (q * q') % n = 1 := hprim.pow_inj (Nat.mod_lt _ hn_pos) (by omega) hmod_pow
      exact .inr (hmod.trans (Nat.mod_eq_of_lt (by omega)).symm)
  · rintro ⟨rfl, hq | hmod⟩
    · refine ⟨1, ?_⟩; subst hq; ext x; simp
    · let Pmat : Mat2 := Matrix.of ![![0, 1], ![1, 0]]
      have hP2 : Pmat * Pmat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Pmat]
      let P : GL2 := ⟨Pmat, Pmat, hP2, hP2⟩
      refine ⟨P, ?_⟩
      have hconj_gen : P * u2ToGL2Hom (cyclicGenU2 n q) * P⁻¹ =
          u2ToGL2Hom ⟨Matrix.diagonal ![zeta n ^ q, zeta n], by
            have hmul1 (a : ℕ) : zeta n ^ a * (starRingEnd ℂ) (zeta n) ^ a = 1 := by
              rw [← Complex.star_def, star_zeta, ← mul_pow,
                mul_inv_cancel₀ (zeta_ne_zero n), one_pow]
            have hmul0 : zeta n * (starRingEnd ℂ) (zeta n) = 1 := by simpa using hmul1 1
            rw [Matrix.mem_unitaryGroup_iff]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hmul1, hmul0]⟩ := by
        apply Units.ext
        change Pmat * (cyclicGenU2 n q : Mat2) * Pmat = Matrix.diagonal ![zeta n ^ q, zeta n]
        rw [coe_cyclicGenU2, cyclicGenMatrix_def]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      have hle1 : ((cyclicSubgroupU2 n q).map u2ToGL2Hom).map (MulAut.conj P).toMonoidHom ≤
          (cyclicSubgroupU2 n q').map u2ToGL2Hom := by
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, cyclicSubgroupU2_def, Subgroup.mem_zpowers_iff] at hg
        rcases hg with ⟨k, rfl⟩
        rw [show (MulAut.conj P).toMonoidHom (u2ToGL2Hom (cyclicGenU2 n q ^ k)) =
            (P * u2ToGL2Hom (cyclicGenU2 n q) * P⁻¹) ^ k by
          simp [MulAut.conj_apply]]
        have hstep : P * u2ToGL2Hom (cyclicGenU2 n q) * P⁻¹ =
            u2ToGL2Hom (cyclicGenU2 n q' ^ q) := by
          rw [hconj_gen]; apply congrArg u2ToGL2Hom; apply Subtype.ext
          have hpow_q' (a : ℕ) : ((cyclicGenU2 n q' ^ a : U2) : Mat2) =
              Matrix.diagonal ![zeta n ^ a, (zeta n ^ q') ^ a] := by
            induction a with
            | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
            | succ a ih =>
              rw [pow_succ, Submonoid.coe_mul, ih]
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [coe_cyclicGenU2, cyclicGenMatrix_def, pow_succ]
          rw [hpow_q' q]
          have hpow1 : zeta n ^ (q * q') = zeta n := by
            calc zeta n ^ (q * q') = zeta n ^ ((q * q') % n) := by
                  conv_lhs => rw [← Nat.mod_add_div (q * q') n, pow_add, pow_mul, zeta_pow_self,
                    one_pow, mul_one]
              _ = zeta n ^ (1 % n) := by rw [hmod]
              _ = zeta n := by rw [Nat.mod_eq_of_lt (by omega), pow_one]
          ext i j; fin_cases i <;> fin_cases j
          · simp
          · simp
          · simp
          · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Nat.succ_eq_add_one, Nat.reduceAdd, ← pow_mul]
            rw [mul_comm q' q, hpow1]
        rw [hstep, ← map_zpow, ← zpow_natCast, ← zpow_mul]
        refine ⟨cyclicGenU2 n q' ^ ((q : ℤ) * k), ?_, rfl⟩
        rw [cyclicSubgroupU2_def]
        exact Subgroup.zpow_mem (Subgroup.zpowers (cyclicGenU2 n q'))
          (Subgroup.mem_zpowers (cyclicGenU2 n q')) _
      have _ : Finite (Multiplicative (ZMod n)) :=
        Nat.finite_of_card_ne_zero
          (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; omega)
      have _ : Finite (cyclicSubgroupU2 n q') :=
        Finite.of_equiv _ (cyclicSubgroupU2Equiv n q' hn_pos).symm.toEquiv
      have _ : Finite ((cyclicSubgroupU2 n q').map u2ToGL2Hom) :=
        Finite.of_surjective _ (u2ToGL2Hom.subgroupMap_surjective _)
      refine Subgroup.eq_of_le_of_card_ge hle1 ?_
      rw [Nat.card_congr (Subgroup.equivMapOfInjective ((cyclicSubgroupU2 n q).map u2ToGL2Hom)
          (MulAut.conj P).toMonoidHom (MulAut.conj P).injective).toEquiv.symm,
        heq_card n q hn_pos, heq_card n q' hn_pos]

/-- Every finite small subgroup of `U(2)` whose `SU(2)` projection `u2R G` lies in `SU2.torus`
is either trivial or equal to `cyclicSubgroupU2 n q` (`2 ≤ n, 0 < q < n, gcd(n, q) = 1`). -/
theorem isSmallU2_diagonal_eq_cyclicSubgroupU2
    (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G] (hG : IsSmallU2 G)
    (hdiag : u2R G ≤ SU2.torus) :
    G = ⊥ ∨ ∃ (n q : ℕ), 2 ≤ n ∧ 0 < q ∧ q < n ∧ Nat.Coprime n q ∧
      G = cyclicSubgroupU2 n q := by
  classical
  have hmem_diag (g : U2) (hg : g ∈ G) : (g : Mat2).IsDiag := by
    obtain ⟨⟨z, r⟩, hgr⟩ := u2CoverHom_surjective g
    have hp : (z, r) ∈ u2CoverPreimage G := by simpa [hgr] using hg
    have hrT : r ∈ SU2.torus := hdiag ((mem_u2R G r).mpr ⟨z, hp⟩)
    rw [← hgr, coe_u2CoverHom]
    intro i j hij
    simp [(SU2.mem_torus_iff.mp hrT) hij]
  let π₀ : G →* Circle :=
    { toFun := fun g ↦ ⟨(g.1 : Mat2) 0 0, mem_sphere_zero_iff_norm.mpr (by
        have hmu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp g.1.2) 0) 0
        have h10 : (g.1 : Mat2) 1 0 = 0 := hmem_diag g.1 g.2 (by decide : (1 : Fin 2) ≠ 0)
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h10, star_zero,
          mul_zero, add_zero, Matrix.one_apply_eq] at hmu
        have hns : ‖(g.1 : Mat2) 0 0‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          apply Complex.ofReal_injective
          rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, ← Complex.star_def]
          exact hmu
        exact (sq_eq_one_iff.mp hns).resolve_right (by linarith [norm_nonneg ((g.1 : Mat2) 0 0)]))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
        have h10 : (g₂.1 : Mat2) 1 0 = 0 := hmem_diag g₂.1 g₂.2 (by decide : (1 : Fin 2) ≠ 0)
        change ((g₁.1 * g₂.1 : U2) : Mat2) 0 0 = ((g₁.1 : Mat2) 0 0) * ((g₂.1 : Mat2) 0 0)
        rw [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero]) }
  let π₁ : G →* Circle :=
    { toFun := fun g ↦ ⟨(g.1 : Mat2) 1 1, mem_sphere_zero_iff_norm.mpr (by
        have hmu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp g.1.2) 1) 1
        have h01 : (g.1 : Mat2) 0 1 = 0 := hmem_diag g.1 g.2 (by decide : (0 : Fin 2) ≠ 1)
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h01, star_zero,
          mul_zero, zero_add, Matrix.one_apply_eq] at hmu
        have hns : ‖(g.1 : Mat2) 1 1‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          apply Complex.ofReal_injective
          rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, ← Complex.star_def]
          exact hmu
        exact (sq_eq_one_iff.mp hns).resolve_right (by linarith [norm_nonneg ((g.1 : Mat2) 1 1)]))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
        have h10 : (g₁.1 : Mat2) 1 0 = 0 := hmem_diag g₁.1 g₁.2 (by decide : (1 : Fin 2) ≠ 0)
        change ((g₁.1 * g₂.1 : U2) : Mat2) 1 1 = ((g₁.1 : Mat2) 1 1) * ((g₂.1 : Mat2) 1 1)
        rw [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add]) }
  have hdet_diag (g : U2) (hg : g ∈ G) :
      ((g : Mat2) - 1).det = ((g : Mat2) 0 0 - 1) * ((g : Mat2) 1 1 - 1) := by
    have h01 := hmem_diag g hg (by decide : (0 : Fin 2) ≠ 1)
    have h10 := hmem_diag g hg (by decide : (1 : Fin 2) ≠ 0)
    simp [Matrix.det_fin_two, h01, h10]
  have hπ₀ : Function.Injective π₀ := (injective_iff_map_eq_one π₀).mpr fun g hg ↦ by
    by_contra hne
    have h00 : (g.1 : Mat2) 0 0 = 1 := congrArg Subtype.val hg
    have hdet : ((g.1 : Mat2) - 1).det = 0 := by rw [hdet_diag g.1 g.2, h00, sub_self, zero_mul]
    exact (isSmallU2_iff G).mp hG g.1 g.2 (fun h1 ↦ hne (Subtype.ext h1)) hdet
  have hπ₁ : Function.Injective π₁ := (injective_iff_map_eq_one π₁).mpr fun g hg ↦ by
    by_contra hne
    have h11 : (g.1 : Mat2) 1 1 = 1 := congrArg Subtype.val hg
    have hdet : ((g.1 : Mat2) - 1).det = 0 := by rw [hdet_diag g.1 g.2, h11, sub_self, mul_zero]
    exact (isSmallU2_iff G).mp hG g.1 g.2 (fun h1 ↦ hne (Subtype.ext h1)) hdet
  set n := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  rcases Nat.lt_trichotomy n 2 with hn1 | hn2 | hn2
  · left; exact Subgroup.eq_bot_of_card_eq G (by omega)
  all_goals
    right
    let eπ₀ : G ≃* π₀.range :=
      MulEquiv.ofBijective π₀.rangeRestrict
        ⟨fun a b h ↦ hπ₀ (congrArg Subtype.val h), π₀.rangeRestrict_surjective⟩
    have hL : π₀.range = circleCyclic n := by
      have _ : Finite π₀.range := Finite.of_surjective _ π₀.rangeRestrict_surjective
      have hc : Nat.card π₀.range = n := Nat.card_congr eπ₀.toEquiv.symm
      rw [eq_circleCyclic_of_finite π₀.range, hc]
    obtain ⟨⟨g₀, hg₀⟩, hπg₀⟩ : circleGen n ∈ π₀.range :=
      hL ▸ Subgroup.mem_zpowers (circleGen n)
    have hg₀_ord : orderOf (⟨g₀, hg₀⟩ : G) = n := by
      rw [← MulEquiv.orderOf_eq eπ₀,
        show eπ₀ ⟨g₀, hg₀⟩ = ⟨circleGen n, hL ▸ Subgroup.mem_zpowers (circleGen n)⟩ from
          Subtype.ext hπg₀,
        Subgroup.orderOf_mk, orderOf_circleGen hn_pos]
    have h11_ord : orderOf (π₁ ⟨g₀, hg₀⟩) = n := by
      rw [orderOf_injective π₁ hπ₁, hg₀_ord]
    have h11_mem : π₁ ⟨g₀, hg₀⟩ ∈ circleCyclic n := by
      have _ : Finite (Subgroup.zpowers (π₁ ⟨g₀, hg₀⟩)) :=
        Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, h11_ord]; omega)
      have hK := eq_circleCyclic_of_finite (Subgroup.zpowers (π₁ ⟨g₀, hg₀⟩))
      have hcard : Nat.card (Subgroup.zpowers (π₁ ⟨g₀, hg₀⟩)) = n := by
        rw [Nat.card_zpowers, h11_ord]
      rw [hcard] at hK; rw [← hK]; exact Subgroup.mem_zpowers _
    obtain ⟨qZ, hqZ⟩ := h11_mem
    dsimp only at hqZ
    let q := (qZ % (n : ℤ)).toNat
    have hq_lt : q < n := by
      have := Int.emod_lt_of_pos qZ (by omega : (0 : ℤ) < n); omega
    have hq_eq : (π₁ ⟨g₀, hg₀⟩ : ℂ) = zeta n ^ q := by
      have hpow_cg : circleGen n ^ (n : ℤ) = 1 := by
        calc circleGen n ^ (n : ℤ) = circleGen n ^ orderOf (circleGen n) := by
              rw [zpow_natCast, orderOf_circleGen hn_pos]
          _ = 1 := pow_orderOf_eq_one _
      have hsub : circleGen n ^ qZ = circleGen n ^ q := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, qZ = n * t + q :=
          ⟨qZ / n, by linarith [Int.emod_add_mul_ediv qZ n,
            Int.toNat_of_nonneg (Int.emod_nonneg qZ (by omega : (n : ℤ) ≠ 0))]⟩
        rw [ht, zpow_add, zpow_mul, hpow_cg, one_zpow, one_mul, zpow_natCast]
      rw [← hqZ, hsub, Circle.coe_pow, circleGen, Circle.coe_exp, zeta_def]
      congr 2; push_cast; ring
    have hpow_q : circleGen n ^ q = π₁ ⟨g₀, hg₀⟩ := by
      apply Subtype.ext; rw [Circle.coe_pow, circleGen, Circle.coe_exp, hq_eq, zeta_def]
      congr 2; push_cast; ring
    have hcop : Nat.Coprime n q := by
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      set d := n.gcd q
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hn_pos
      have hdn : d ∣ n := Nat.gcd_dvd_left n q
      have hdq : d ∣ q := Nat.gcd_dvd_right n q
      have hord_pow : circleGen n ^ n = 1 := by
        nth_rw 2 [← orderOf_circleGen hn_pos]
        exact pow_orderOf_eq_one (circleGen n)
      have hpow_d : (circleGen n ^ q) ^ (n / d) = 1 := by
        rw [← pow_mul, show q * (n / d) = n * (q / d) by
          calc q * (n / d) = (d * (q / d)) * (n / d) := by rw [Nat.mul_div_cancel' hdq]
            _ = (d * (n / d)) * (q / d) := by ring
            _ = n * (q / d) := by rw [Nat.mul_div_cancel' hdn],
          pow_mul, hord_pow, one_pow]
      rw [hpow_q] at hpow_d
      have hdvd := h11_ord ▸ orderOf_dvd_of_pow_eq_one hpow_d
      have hle : n ≤ n / d := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn_pos hdn) hd_pos) hdvd
      have hnd : n / d = n := le_antisymm (Nat.div_le_self n d) hle
      have hmul : d * n = 1 * n := by simpa [hnd] using Nat.mul_div_cancel' hdn
      exact Nat.mul_right_cancel hn_pos hmul
    have hq_pos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, Nat.coprime_zero_right] at hcop; omega
    have hg₀_eq : g₀ = cyclicGenU2 n q := by
      apply Subtype.ext; ext i j
      have h00 : (g₀ : Mat2) 0 0 = zeta n := by
        have hπ₀' : ((g₀ : Mat2) 0 0) = (circleGen n : ℂ) :=
          congrArg (fun x : Circle ↦ (x : ℂ)) hπg₀
        rw [hπ₀', circleGen, Circle.coe_exp, zeta_def]
        congr 1; push_cast; ring
      have h11 : (g₀ : Mat2) 1 1 = zeta n ^ q := hq_eq
      have h01 := hmem_diag g₀ hg₀ (by decide : (0 : Fin 2) ≠ 1)
      have h10 := hmem_diag g₀ hg₀ (by decide : (1 : Fin 2) ≠ 0)
      fin_cases i <;> fin_cases j <;>
        simp [coe_cyclicGenU2, cyclicGenMatrix_def, h00, h11, h01, h10]
    have hG_eq : G = cyclicSubgroupU2 n q := by
      rw [cyclicSubgroupU2_def, ← hg₀_eq]
      refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg₀) ?_).symm
      rw [Nat.card_zpowers, (Subgroup.orderOf_mk g₀ hg₀).symm, hg₀_ord]
    exact ⟨n, q, by omega, hq_pos, hq_lt, hcop, hG_eq⟩

end Papers.arxiv_2507_23171
