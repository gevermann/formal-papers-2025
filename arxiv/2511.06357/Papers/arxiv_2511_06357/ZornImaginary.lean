module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06357.ZornOctonion
public import Papers.arxiv_2511_06357.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# 7-Dimensional Imaginary Split-Octonion Banach–Malcev Algebra

Formalization of the 7-dimensional non-Lie special Banach–Malcev algebra `ZornImaginary` (`Im(𝕆_s)`)
and the Euclidean split-octonion counterexample (`Section 4.1`, `Section 4.3`, and `Section 5`,
`main.tex:546–562`, `665`, `680–683`, `749–770`) of Nassim Athmouni, *Explicit
Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of Shifts* (`arXiv:2511.06357v1`),
under standard Lean axioms:

1. **Diamond-free Banach–Malcev algebra `ZornImaginary`**: trace-zero split octonions equipped with
   the induced `ℓ¹` split-Fano basis norm `‖u‖ = ∑ i : Fin 7, |zornImagCoord u i|` and commutator
   bracket `⁅u, v⁆ = u * v - v * u`, `norm_lie_zornImaginary_le` (`B = 2`), speciality
   `isSpecialMalcev_zornImaginary`, and non-Lie witness
   `exists_malcevJacobian_ne_zero_zornImaginary`.
2. **Euclidean split-octonion counterexample**: positive-definite Euclidean inner product
   `zornImagEuclideanInner` and norm square `zornImagEuclideanNormSq`, with an explicit orthogonal
   isotropic pair (`x = e_1 + e_5`, `y = e_2 - e_4`) satisfying `‖[x, y]‖₂^2 = 32 > 16 =
   4 (‖x‖₂^2 ‖y‖₂^2 - ⟨x, y⟩₂^2)` (`splitOctonion_euclidean_commutator_counterexample`).

## Main declarations

- `Papers.arxiv_2511_06357.ZornImaginary`, `Papers.arxiv_2511_06357.zornImagUnit`,
  `Papers.arxiv_2511_06357.zornImagCoord`, `Papers.arxiv_2511_06357.norm_zornImaginary`
- `Papers.arxiv_2511_06357.norm_lie_zornImaginary_le`,
  `Papers.arxiv_2511_06357.zornImaginaryToAlt`,
  `Papers.arxiv_2511_06357.isSpecialMalcev_zornImaginary`,
  `Papers.arxiv_2511_06357.exists_malcevJacobian_ne_zero_zornImaginary`
- `Papers.arxiv_2511_06357.zornImagEuclideanInner`,
  `Papers.arxiv_2511_06357.zornImagEuclideanNormSq`,
  `Papers.arxiv_2511_06357.splitOctonion_euclidean_commutator_counterexample`,
  `Papers.arxiv_2511_06357.exists_splitOctonion_euclidean_commutator_gt`
-/

public noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2511_06357

/-! ### 1. `ZornImaginary` as a 7-dimensional non-Lie special Banach–Malcev algebra -/

section ZornImaginaryAlgebra

/-- The 7-dimensional imaginary split-octonion Banach–Malcev algebra `Im(𝕆_s)`, equipped with the
induced `ℓ¹` split-Fano basis norm and commutator bracket `⁅u, v⁆ = u * v - v * u`
(`main.tex:546–562`, `665`, `749–770`). -/
@[ext]
structure ZornImaginary where
  /-- Underlying split octonion in `TauCeti.Octonion ℝ`. -/
  val : TauCeti.Octonion ℝ
  /-- Membership in `TauCeti.Octonion.imaginary ℝ` (`trace = 0`). -/
  property : val ∈ TauCeti.Octonion.imaginary ℝ

attribute [nolint defsWithUnderscore] ZornImaginary.val

/-- Embedding of `ZornImaginary` into `PiLp 1 (fun _ : Fin 7 ↦ ℝ)` via `zornCoord`. -/
@[nolint defsWithUnderscore]
def zornImagToPiLp (u : ZornImaginary) : PiLp 1 (fun _ : Fin 7 ↦ ℝ) :=
  WithLp.toLp 1 (fun i : Fin 7 ↦ zornCoord u.val i.succ)

/-- Definitional unfolding of `zornImagToPiLp`. -/
theorem zornImagToPiLp_def :
    zornImagToPiLp = fun u : ZornImaginary ↦
      WithLp.toLp 1 (fun i : Fin 7 ↦ zornCoord u.val i.succ) := by rfl

/-- Evaluation formula for `zornImagToPiLp`. -/
@[simp, grind =]
theorem zornImagToPiLp_apply (u : ZornImaginary) :
    zornImagToPiLp u = WithLp.toLp 1 (fun i : Fin 7 ↦ zornCoord u.val i.succ) := by rfl

/-- Injectivity of `zornImagToPiLp`. -/
theorem zornImagToPiLp_injective : Function.Injective zornImagToPiLp := fun u v h ↦ by
  have hc : (fun i : Fin 7 ↦ zornCoord u.val i.succ) =
      (fun i : Fin 7 ↦ zornCoord v.val i.succ) := congrArg WithLp.ofLp h
  have hfull : zornCoord u.val = zornCoord v.val := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ congrFun hc i) μ
    have hu : zornCoord u.val 0 = 0 := (mem_imaginary_iff_zornCoord_zero u.val).mp u.property
    have hv : zornCoord v.val 0 = 0 := (mem_imaginary_iff_zornCoord_zero v.val).mp v.property
    exact hu.trans hv.symm
  exact ZornImaginary.ext (zornCoord.injective hfull)

@[nolint defsWithUnderscore]
instance instNormedAddCommGroupZornImaginary : NormedAddCommGroup ZornImaginary where
  zero := ⟨0, Submodule.zero_mem _⟩
  add u v := ⟨u.val + v.val, Submodule.add_mem _ u.property v.property⟩
  neg u := ⟨-u.val, Submodule.neg_mem _ u.property⟩
  sub u v := ⟨u.val - v.val, Submodule.sub_mem _ u.property v.property⟩
  nsmul n u := ⟨n • u.val,
    (by simpa [Nat.cast_smul_eq_nsmul] using Submodule.smul_mem _ (n : ℝ) u.property)⟩
  zsmul n u := ⟨n • u.val,
    (by simpa [Int.cast_smul_eq_zsmul] using Submodule.smul_mem _ (n : ℝ) u.property)⟩
  norm u := ‖zornImagToPiLp u‖
  dist u v := dist (zornImagToPiLp u) (zornImagToPiLp v)
  edist u v := edist (zornImagToPiLp u) (zornImagToPiLp v)
  add_assoc u v w := ZornImaginary.ext (add_assoc u.val v.val w.val)
  zero_add u := ZornImaginary.ext (zero_add u.val)
  add_zero u := ZornImaginary.ext (add_zero u.val)
  nsmul_zero u := ZornImaginary.ext (zero_nsmul u.val)
  nsmul_succ n u := ZornImaginary.ext (succ_nsmul u.val n)
  zsmul_zero' u := ZornImaginary.ext (zero_zsmul u.val)
  zsmul_succ' n u := ZornImaginary.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := ZornImaginary.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := ZornImaginary.ext (neg_add_cancel u.val)
  add_comm u v := ZornImaginary.ext (add_comm u.val v.val)
  sub_eq_add_neg u v := ZornImaginary.ext (sub_eq_add_neg u.val v.val)
  dist_self u := dist_self _
  dist_comm u v := dist_comm _ _
  dist_triangle u v w := dist_triangle _ _ _
  edist_dist u v := edist_dist _ _
  eq_of_dist_eq_zero {u v} h := zornImagToPiLp_injective (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist (zornImagToPiLp u) (zornImagToPiLp v) =
      ‖zornImagToPiLp ⟨-u.val + v.val,
        Submodule.add_mem _ (Submodule.neg_mem _ u.property) v.property⟩‖
    have hmap : zornImagToPiLp ⟨-u.val + v.val,
        Submodule.add_mem _ (Submodule.neg_mem _ u.property) v.property⟩ =
        -zornImagToPiLp u + zornImagToPiLp v := by
      ext i
      change zornCoord (-u.val + v.val) i.succ = -zornCoord u.val i.succ + zornCoord v.val i.succ
      rw [map_add, map_neg]
      rfl
    rw [hmap]
    exact dist_eq_norm_neg_add _ _

@[simp, grind =]
theorem ZornImaginary.val_zero : (0 : ZornImaginary).val = 0 := by rfl

@[simp, grind =]
theorem ZornImaginary.val_add (u v : ZornImaginary) : (u + v).val = u.val + v.val := by rfl

@[simp, grind =]
theorem ZornImaginary.val_neg (u : ZornImaginary) : (-u).val = -u.val := by rfl

@[simp, grind =]
theorem ZornImaginary.val_sub (u v : ZornImaginary) : (u - v).val = u.val - v.val := by rfl

@[nolint defsWithUnderscore]
instance instNormedSpaceZornImaginary : NormedSpace ℝ ZornImaginary where
  smul r u := ⟨r • u.val, Submodule.smul_mem _ r u.property⟩
  one_smul u := ZornImaginary.ext (one_smul ℝ u.val)
  mul_smul r s u := ZornImaginary.ext (mul_smul r s u.val)
  smul_zero r := ZornImaginary.ext (smul_zero r)
  smul_add r u v := ZornImaginary.ext (smul_add r u.val v.val)
  add_smul r s u := ZornImaginary.ext (add_smul r s u.val)
  zero_smul u := ZornImaginary.ext (zero_smul ℝ u.val)
  norm_smul_le r u := by
    change ‖WithLp.toLp 1 (fun i : Fin 7 ↦ zornCoord (r • u.val) i.succ)‖ ≤
      ‖r‖ * ‖zornImagToPiLp u‖
    have hmap : WithLp.toLp 1 (fun i : Fin 7 ↦ zornCoord (r • u.val) i.succ) =
        r • zornImagToPiLp u := by
      ext i
      change zornCoord (r • u.val) i.succ = r * zornCoord u.val i.succ
      rw [map_smul]
      rfl
    rw [hmap]
    exact norm_smul_le r (zornImagToPiLp u)

@[simp, grind =]
theorem ZornImaginary.val_smul (r : ℝ) (u : ZornImaginary) : (r • u).val = r • u.val := by rfl

@[nolint defsWithUnderscore]
instance instBracketZornImaginary : Bracket ZornImaginary ZornImaginary where
  bracket u v := ⟨u.val * v.val - v.val * u.val, comm_mem_imaginary u.val v.val⟩

/-- Underlying octonion of `⁅u, v⁆` in `ZornImaginary` is `u.val * v.val - v.val * u.val`. -/
@[simp, grind =]
theorem val_lie_zornImaginary (u v : ZornImaginary) :
    ⁅u, v⁆.val = u.val * v.val - v.val * u.val := by rfl

@[nolint defsWithUnderscore]
instance instNormedMalcevRingZornImaginary : NormedMalcevRing ZornImaginary :=
  @NormedMalcevRing.mk ZornImaginary instNormedAddCommGroupZornImaginary instBracketZornImaginary
    (fun u v w ↦ by
      ext : 1
      simp only [ZornImaginary.val_add, val_lie_zornImaginary]
      exact congrArg AltMalcev.toRing
        (MalcevRing.add_lie (AltMalcev.of u.val) (AltMalcev.of v.val) (AltMalcev.of w.val)))
    (fun u v w ↦ by
      ext : 1
      simp only [ZornImaginary.val_add, val_lie_zornImaginary]
      exact congrArg AltMalcev.toRing
        (MalcevRing.lie_add (AltMalcev.of u.val) (AltMalcev.of v.val) (AltMalcev.of w.val)))
    (fun u ↦ by
      ext : 1
      simp [val_lie_zornImaginary, ZornImaginary.val_zero])
    (fun u v w ↦ by
      ext : 1
      simp only [malcevJacobian_apply, ZornImaginary.val_add, val_lie_zornImaginary]
      have hm := congrArg AltMalcev.toRing
        (MalcevRing.malcev_jacobi_eq
          (AltMalcev.of u.val) (AltMalcev.of v.val) (AltMalcev.of w.val))
      simp only [malcevJacobian_apply, AltMalcev.toRing_add, AltMalcev.lie_def,
        AltMalcev.toRing_of] at hm
      exact hm)

@[nolint defsWithUnderscore]
instance instNormedMalcevAlgebraZornImaginary : NormedMalcevAlgebra ℝ ZornImaginary :=
  @NormedMalcevAlgebra.mk ℝ _ ZornImaginary
    instNormedMalcevRingZornImaginary instNormedSpaceZornImaginary
    (fun r u v ↦ by
      ext : 1
      simp only [ZornImaginary.val_smul, val_lie_zornImaginary]
      have hm := congrArg AltMalcev.toRing
        (MalcevAlgebra.smul_lie r (AltMalcev.of u.val) (AltMalcev.of v.val))
      simp only [AltMalcev.toRing_smul, AltMalcev.lie_def, AltMalcev.toRing_of] at hm
      exact hm)
    (fun r u v ↦ by
      ext : 1
      simp only [ZornImaginary.val_smul, val_lie_zornImaginary]
      have hm := congrArg AltMalcev.toRing
        (MalcevAlgebra.lie_smul r (AltMalcev.of u.val) (AltMalcev.of v.val))
      simp only [AltMalcev.toRing_smul, AltMalcev.lie_def, AltMalcev.toRing_of] at hm
      exact hm)

/-- Split-Fano basis units packaged in `ZornImaginary`. -/
@[nolint defsWithUnderscore]
def zornImagUnit (i : Fin 7) : ZornImaginary :=
  ⟨zornImagBasis i, zornImagBasis_mem_imaginary i⟩

/-- Underlying octonion of `zornImagUnit i`. -/
@[simp, grind =]
theorem val_zornImagUnit (i : Fin 7) : (zornImagUnit i).val = zornImagBasis i := by rfl

private def zornImagValAddHom : ZornImaginary →+ TauCeti.Octonion ℝ where
  toFun := ZornImaginary.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Linear coordinate isomorphism `ZornImaginary ≃ₗ[ℝ] (Fin 7 → ℝ)` in `zornImagBasis`. -/
@[nolint defsWithUnderscore]
def zornImagCoord : ZornImaginary ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun u i := zornCoord u.val i.succ
  invFun c := ∑ i : Fin 7, c i • zornImagUnit i
  map_add' u v := by
    ext i
    exact congrFun (zornCoord.map_add u.val v.val) i.succ
  map_smul' r u := by
    ext i
    exact congrFun (zornCoord.map_smul r u.val) i.succ
  left_inv u := by
    ext : 1
    have hsum : (∑ i : Fin 7, zornCoord u.val i.succ • zornImagUnit i).val =
        ∑ i : Fin 7, zornCoord u.val i.succ • zornImagBasis i := by
      change zornImagValAddHom (∑ i : Fin 7, zornCoord u.val i.succ • zornImagUnit i) = _
      rw [map_sum]
      simp [zornImagValAddHom]
    have h0 : zornCoord u.val 0 = 0 := (mem_imaginary_iff_zornCoord_zero u.val).mp u.property
    have hfull := sum_zornCoord_smul_zornFullBasis u.val
    rw [Fin.sum_univ_succ, h0, zero_smul, zero_add] at hfull
    simp_rw [zornFullBasis_succ] at hfull
    exact hsum.trans hfull
  right_inv c := by
    ext i
    have hsum : (∑ j : Fin 7, c j • zornImagUnit j).val =
        ∑ j : Fin 7, c j • zornImagBasis j := by
      change zornImagValAddHom (∑ j : Fin 7, c j • zornImagUnit j) = _
      rw [map_sum]
      simp [zornImagValAddHom]
    change zornCoord (∑ j : Fin 7, c j • zornImagUnit j).val i.succ = c i
    rw [hsum, map_sum]
    simp [Finset.sum_apply, map_smul, ← zornFullBasis_succ, zornCoord_zornFullBasis,
      Fin.succ_inj]

/-- Coordinates of `zornImagUnit i` under `zornImagCoord`. -/
@[simp, grind =]
theorem zornImagCoord_zornImagUnit (i j : Fin 7) :
    zornImagCoord (zornImagUnit i) j = if j = i then 1 else 0 := by
  change zornCoord (zornImagBasis i) j.succ = if j = i then 1 else 0
  simp [← zornFullBasis_succ, zornCoord_zornFullBasis, Fin.succ_inj]

instance instCompleteSpaceZornImaginary : CompleteSpace ZornImaginary :=
  let e : ZornImaginary ≃ᵢ PiLp 1 (fun _ : Fin 7 ↦ ℝ) :=
    { toFun := zornImagToPiLp
      invFun := fun y ↦ zornImagCoord.symm (WithLp.ofLp y)
      left_inv := fun u ↦ zornImagCoord.symm_apply_apply u
      right_inv := fun y ↦ by
        ext i
        exact congrFun (zornImagCoord.apply_symm_apply (WithLp.ofLp y)) i
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.mpr inferInstance

/-- Explicit `ℓ¹` norm formula `‖u‖ = ∑ i : Fin 7, |zornImagCoord u i|` on `ZornImaginary`. -/
@[simp, grind =]
theorem norm_zornImaginary (u : ZornImaginary) :
    ‖u‖ = ∑ i : Fin 7, |zornImagCoord u i| := by
  change ‖WithLp.toLp 1 (fun i : Fin 7 ↦ zornCoord u.val i.succ)‖ = _
  rw [PiLp.norm_eq_of_nat 1 (by norm_num)]
  simp [Real.norm_eq_abs]
  rfl

/-- Embedding `ZornImaginary → ZornOctonion` is norm-preserving. -/
theorem norm_zornOctonion_of_zornImaginary (u : ZornImaginary) :
    ‖(⟨u.val⟩ : ZornOctonion)‖ = ‖u‖ := by
  rw [norm_zornOctonion, Fin.sum_univ_succ,
    (mem_imaginary_iff_zornCoord_zero u.val).mp u.property, abs_zero, zero_add,
    norm_zornImaginary]
  rfl

/-- Unit norm `‖zornImagUnit i‖ = 1` of each imaginary split-Fano basis unit. -/
theorem norm_zornImagUnit (i : Fin 7) : ‖zornImagUnit i‖ = 1 := by
  rw [← norm_zornOctonion_of_zornImaginary, val_zornImagUnit, ← zornFullBasis_succ,
    norm_zornFullBasis]

instance instNontrivialZornImaginary : Nontrivial ZornImaginary :=
  ⟨⟨zornImagUnit 0, 0, fun h ↦ by
    have h1 : ‖zornImagUnit 0‖ = ‖(0 : ZornImaginary)‖ := congrArg (‖·‖) h
    rw [norm_zornImagUnit, norm_zero] at h1
    norm_num at h1⟩⟩

/-- Bracket continuity bound `‖⁅u, v⁆‖ ≤ 2 * ‖u‖ * ‖v‖` on `ZornImaginary` (`main.tex:554`). -/
theorem norm_lie_zornImaginary_le (u v : ZornImaginary) :
    ‖⁅u, v⁆‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [← norm_zornOctonion_of_zornImaginary ⁅u, v⁆, ← norm_zornOctonion_of_zornImaginary u,
    ← norm_zornOctonion_of_zornImaginary v]
  let xu : ZornOctonion := ⟨u.val⟩
  let xv : ZornOctonion := ⟨v.val⟩
  have hsub : (⟨⁅u, v⁆.val⟩ : ZornOctonion) = xu * xv - xv * xu := rfl
  calc ‖(⟨⁅u, v⁆.val⟩ : ZornOctonion)‖
      = ‖xu * xv - xv * xu‖ := congrArg (‖·‖) hsub
    _ ≤ ‖xu * xv‖ + ‖xv * xu‖ := norm_sub_le _ _
    _ ≤ ‖xu‖ * ‖xv‖ + ‖xv‖ * ‖xu‖ :=
        add_le_add (norm_mul_zornOctonion_le xu xv) (norm_mul_zornOctonion_le xv xu)
    _ = 2 * ‖xu‖ * ‖xv‖ := by ring

/-- Explicit `MalcevHom` embedding of `ZornImaginary` into `AltMalcev ZornOctonion`. -/
@[nolint defsWithUnderscore]
def zornImaginaryToAlt : MalcevHom ℝ ZornImaginary (AltMalcev ZornOctonion) where
  toFun u := AltMalcev.of ⟨u.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' _ _ := rfl

/-- `ZornImaginary` is a special Malcev algebra (`main.tex:556`, `770`). -/
theorem isSpecialMalcev_zornImaginary : IsSpecialMalcev ℝ ZornImaginary :=
  IsSpecialMalcev.of_altMalcevEmbedding zornImaginaryToAlt fun _ _ h ↦
    ZornImaginary.ext (congrArg ZornOctonion.val (congrArg AltMalcev.toRing h))

private def zornImagBasisInt : Fin 7 → TauCeti.Octonion ℤ
  | ⟨0, _⟩ => ⟨1, -1, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, ![1, 0, 0], ![1, 0, 0]⟩
  | ⟨2, _⟩ => ⟨0, 0, ![0, 1, 0], ![0, 1, 0]⟩
  | ⟨3, _⟩ => ⟨0, 0, ![0, 0, 1], ![0, 0, 1]⟩
  | ⟨4, _⟩ => ⟨0, 0, ![1, 0, 0], ![-1, 0, 0]⟩
  | ⟨5, _⟩ => ⟨0, 0, ![0, 1, 0], ![0, -1, 0]⟩
  | ⟨6, _⟩ => ⟨0, 0, ![0, 0, 1], ![0, 0, -1]⟩

private def octIntEq (x y : TauCeti.Octonion ℤ) : Bool :=
  decide (x.a = y.a ∧ x.b = y.b ∧
    x.v 0 = y.v 0 ∧ x.v 1 = y.v 1 ∧ x.v 2 = y.v 2 ∧
    x.w 0 = y.w 0 ∧ x.w 1 = y.w 1 ∧ x.w 2 = y.w 2)

private theorem octIntEq_eq_true_iff {x y : TauCeti.Octonion ℤ} :
    octIntEq x y = true ↔ x = y := by
  rw [octIntEq, decide_eq_true_iff]
  constructor
  · rintro ⟨ha, hb, hv0, hv1, hv2, hw0, hw1, hw2⟩
    ext i
    · exact ha
    · exact hb
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem intCast_zornImagBasisInt (i : Fin 7) :
    TauCeti.Octonion.intCast ℝ (zornImagBasisInt i) = zornImagBasis i := by
  fin_cases i <;>
    refine TauCeti.Octonion.ext ?_ ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
    first
    | (simp [zornImagBasisInt]; done)
    | (fin_cases j <;> simp [zornImagBasisInt])

private theorem intCast_zsmul (c : ℤ) (x : TauCeti.Octonion ℤ) :
    TauCeti.Octonion.intCast ℝ (c • x) = (c : ℝ) • TauCeti.Octonion.intCast ℝ x := by
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_zsmul, one_zsmul, TauCeti.Octonion.intCast_add, ih, Int.cast_add, Int.cast_one,
      add_smul, one_smul]
  | pred k ih =>
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg, TauCeti.Octonion.intCast_add,
      TauCeti.Octonion.intCast_neg, ih]
    push_cast
    simp [add_smul]

/-- Explicit Malcev Jacobian evaluation `J(e_0, e_1, e_2) = 12 • e_3` in `ZornImaginary`. -/
theorem malcevJacobian_zornImagUnit_zero_one_two :
    malcevJacobian (zornImagUnit 0) (zornImagUnit 1) (zornImagUnit 2) =
      (12 : ℝ) • zornImagUnit 3 := by
  ext : 1
  have hint :
      ((zornImagBasisInt 0 * zornImagBasisInt 1 - zornImagBasisInt 1 * zornImagBasisInt 0) *
          zornImagBasisInt 2 -
        zornImagBasisInt 2 *
          (zornImagBasisInt 0 * zornImagBasisInt 1 - zornImagBasisInt 1 * zornImagBasisInt 0)) +
      ((zornImagBasisInt 1 * zornImagBasisInt 2 - zornImagBasisInt 2 * zornImagBasisInt 1) *
          zornImagBasisInt 0 -
        zornImagBasisInt 0 *
          (zornImagBasisInt 1 * zornImagBasisInt 2 - zornImagBasisInt 2 * zornImagBasisInt 1)) +
      ((zornImagBasisInt 2 * zornImagBasisInt 0 - zornImagBasisInt 0 * zornImagBasisInt 2) *
          zornImagBasisInt 1 -
        zornImagBasisInt 1 *
          (zornImagBasisInt 2 * zornImagBasisInt 0 - zornImagBasisInt 0 * zornImagBasisInt 2)) =
      (12 : ℤ) • zornImagBasisInt 3 :=
    octIntEq_eq_true_iff.mp (by decide)
  have hreal := congrArg (TauCeti.Octonion.intCast ℝ) hint
  simp only [sub_eq_add_neg, TauCeti.Octonion.intCast_add, TauCeti.Octonion.intCast_neg,
    TauCeti.Octonion.intCast_mul, intCast_zsmul, intCast_zornImagBasisInt,
    Int.cast_ofNat] at hreal
  change (malcevJacobian (zornImagUnit 0) (zornImagUnit 1) (zornImagUnit 2)).val =
    (12 : ℝ) • zornImagBasis 3
  rw [malcevJacobian_apply]
  simpa [sub_eq_add_neg] using hreal

/-- `ZornImaginary` is genuinely non-Lie (`main.tex:556`, `770`). -/
theorem exists_malcevJacobian_ne_zero_zornImaginary :
    ∃ u v w : ZornImaginary, malcevJacobian u v w ≠ 0 := by
  refine ⟨zornImagUnit 0, zornImagUnit 1, zornImagUnit 2, fun h ↦ ?_⟩
  have hnorm : ‖malcevJacobian (zornImagUnit 0) (zornImagUnit 1) (zornImagUnit 2)‖ = 0 := by
    rw [h, norm_zero]
  rw [malcevJacobian_zornImagUnit_zero_one_two, norm_smul, Real.norm_eq_abs,
    norm_zornImagUnit] at hnorm
  norm_num at hnorm

end ZornImaginaryAlgebra

/-! ### 2. Positive-definite Euclidean counterexample on `ZornImaginary` (`main.tex:681`) -/

section EuclideanCounterexample

/-- Positive-definite Euclidean inner product on `ZornImaginary` in `zornImagBasis`. -/
@[nolint defsWithUnderscore]
def zornImagEuclideanInner (u v : ZornImaginary) : ℝ :=
  ∑ i : Fin 7, zornImagCoord u i * zornImagCoord v i

/-- Definitional unfolding of `zornImagEuclideanInner`. -/
theorem zornImagEuclideanInner_def :
    zornImagEuclideanInner = fun u v : ZornImaginary ↦
      ∑ i : Fin 7, zornImagCoord u i * zornImagCoord v i := by rfl

/-- Evaluation formula for `zornImagEuclideanInner`. -/
@[simp, grind =]
theorem zornImagEuclideanInner_apply (u v : ZornImaginary) :
    zornImagEuclideanInner u v = ∑ i : Fin 7, zornImagCoord u i * zornImagCoord v i := by rfl

/-- Squared positive-definite Euclidean norm `‖u‖₂^2 = ∑ i : Fin 7, (zornImagCoord u i) ^ 2`
on `ZornImaginary`. -/
@[nolint defsWithUnderscore]
def zornImagEuclideanNormSq (u : ZornImaginary) : ℝ :=
  ∑ i : Fin 7, (zornImagCoord u i) ^ 2

/-- Definitional unfolding of `zornImagEuclideanNormSq`. -/
theorem zornImagEuclideanNormSq_def :
    zornImagEuclideanNormSq = fun u : ZornImaginary ↦
      ∑ i : Fin 7, (zornImagCoord u i) ^ 2 := by rfl

/-- Evaluation formula for `zornImagEuclideanNormSq`. -/
@[simp, grind =]
theorem zornImagEuclideanNormSq_apply (u : ZornImaginary) :
    zornImagEuclideanNormSq u = ∑ i : Fin 7, (zornImagCoord u i) ^ 2 := by rfl

/-- **Euclidean counterexample on split octonions clarifying `main.tex:681`**: for the positive-
definite Euclidean inner product on `ZornImaginary` (`Im(𝕆_s)`), the orthogonal isotropic pair
`x = e_1 + e_5` (`p_0 + q_1`) and `y = e_2 - e_4` (`p_1 - q_0`) satisfies `‖x‖₂^2 = 2`,
`‖y‖₂^2 = 2`, and `⟪x, y⟫₂ = 0`, yet `‖⁅x, y⁆‖₂^2 = 32 > 16 = 4 * (‖x‖₂^2 * ‖y‖₂^2 - ⟪x, y⟫₂^2)`. -/
theorem splitOctonion_euclidean_commutator_counterexample :
    let x : ZornImaginary := zornImagUnit 1 + zornImagUnit 5
    let y : ZornImaginary := zornImagUnit 2 - zornImagUnit 4
    zornImagEuclideanNormSq x = 2 ∧
    zornImagEuclideanNormSq y = 2 ∧
    zornImagEuclideanInner x y = 0 ∧
    zornImagEuclideanNormSq ⁅x, y⁆ = 32 ∧
    4 * (zornImagEuclideanNormSq x * zornImagEuclideanNormSq y -
      (zornImagEuclideanInner x y) ^ 2) < zornImagEuclideanNormSq ⁅x, y⁆ := by
  dsimp only
  let x : ZornImaginary := zornImagUnit 1 + zornImagUnit 5
  let y : ZornImaginary := zornImagUnit 2 - zornImagUnit 4
  have hcomm : ⁅x, y⁆ = (4 : ℝ) • zornImagUnit 0 - (4 : ℝ) • zornImagUnit 6 := by
    ext : 1
    have hint :
        (zornImagBasisInt 1 + zornImagBasisInt 5) * (zornImagBasisInt 2 - zornImagBasisInt 4) -
          (zornImagBasisInt 2 - zornImagBasisInt 4) * (zornImagBasisInt 1 + zornImagBasisInt 5) =
          (4 : ℤ) • zornImagBasisInt 0 - (4 : ℤ) • zornImagBasisInt 6 :=
      octIntEq_eq_true_iff.mp (by decide)
    have hreal := congrArg (TauCeti.Octonion.intCast ℝ) hint
    simp only [sub_eq_add_neg, TauCeti.Octonion.intCast_add, TauCeti.Octonion.intCast_neg,
      TauCeti.Octonion.intCast_mul, intCast_zsmul, intCast_zornImagBasisInt,
      Int.cast_ofNat] at hreal
    simp only [x, y, ZornImaginary.val_add, ZornImaginary.val_smul,
      val_lie_zornImaginary, val_zornImagUnit, sub_eq_add_neg]
    exact hreal
  have hxsq : zornImagEuclideanNormSq x = 2 := by
    rw [zornImagEuclideanNormSq_apply]
    simp [x, Fin.sum_univ_seven]
    norm_num
  have hysq : zornImagEuclideanNormSq y = 2 := by
    rw [zornImagEuclideanNormSq_apply]
    simp [y, Fin.sum_univ_seven]
    norm_num
  have hxy : zornImagEuclideanInner x y = 0 := by
    rw [zornImagEuclideanInner_apply]
    simp [x, y, Fin.sum_univ_seven]
  have hbrsq : zornImagEuclideanNormSq ⁅x, y⁆ = 32 := by
    rw [hcomm, zornImagEuclideanNormSq_apply]
    simp [Fin.sum_univ_seven]
    norm_num
  refine ⟨hxsq, hysq, hxy, hbrsq, ?_⟩
  rw [hxsq, hysq, hxy, hbrsq]
  norm_num

/-- Existential form of `splitOctonion_euclidean_commutator_counterexample`: the division-octonion
Euclidean norm inequality `‖⁅x, y⁆‖₂^2 ≤ 4 * ‖x‖₂^2 * ‖y‖₂^2` fails on `ZornImaginary`. -/
theorem exists_splitOctonion_euclidean_commutator_gt :
    ∃ x y : ZornImaginary,
      4 * (zornImagEuclideanNormSq x * zornImagEuclideanNormSq y -
        (zornImagEuclideanInner x y) ^ 2) < zornImagEuclideanNormSq ⁅x, y⁆ :=
  ⟨zornImagUnit 1 + zornImagUnit 5, zornImagUnit 2 - zornImagUnit 4,
    splitOctonion_euclidean_commutator_counterexample.2.2.2.2⟩

end EuclideanCounterexample

end Papers.arxiv_2511_06357
