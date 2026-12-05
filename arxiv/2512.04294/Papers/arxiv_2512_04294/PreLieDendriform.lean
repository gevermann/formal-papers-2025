module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294, https://arxiv.org/abs/2512.04294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Papers.arxiv_2512_04294.StructureLemmas

/-!
# Induced Pre-Lie and Dendriform Structures on Modified Witt

Induced pre-Lie and dendriform operations associated to weight-zero Rota--Baxter operators on
`ModifiedWitt R` (see `Papers.arxiv_2512_04294.NonIsomorphism` for ideal-lattice
non-isomorphism and the classical Yang--Baxter equation).

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.rbPreLieMul`, `rbDendriformPrec`, `rbDendriformSucc`,
  `rbDendriformPrec_eq_rbPreLieMul`, `lieRotaBaxterPreLieLinearEquiv`,
  `lieRotaBaxterPreLieAlgEquiv`: induced operations `x ▷ y = ⁅P x, y⁆`, `x ≺ y = ⁅P x, y⁆`,
  `x ≻ y = -⁅x, P y⁆`, and equivalences with `RotaBaxter.LieRotaBaxterPreLie P`.
- `Papers.arxiv_2512_04294.ModifiedWitt.rbPreLieMul_oddOp_L_L`, `_L_G`, `_G_L`, `_G_G`,
  `_gZero_G`, `_fZero_L`, `_fZero_G_L`, `_fZero_G_G`, `rbDendriformPrec_oddOp_L_L`, `_L_G`,
  `_G_L`, `_G_G`, `_fZero_L`, `_gZero_G`, `rbDendriformSucc_oddOp_L_L`, `_L_G`, `_G_L`, `_G_G`,
  `_fZero_L`, `_gZero_G`, `isWeightZeroRotaBaxter_oddOp_gZero`: generator formulas on `oddOp`.
- `Papers.arxiv_2512_04294.ModifiedWitt.prop_preLie_sign_discrepancy`,
  `not_prop_preLie_gZero_formula`, `prop_dendriform_caseOne_succ_nonzero`,
  `not_prop_dendriform_caseOne_succ_zero`, `prop_dendriform_caseTwo_LG_discrepancy`,
  `not_prop_dendriform_caseTwo_LG_formula`, `prop_dendriform_caseTwo_GG_nonzero`,
  `not_prop_dendriform_caseTwo_GG_zero`: discrepancy witnesses and universal-negation refutations.
- `Papers.arxiv_2512_04294.ModifiedWitt.isLeftSymmetric_rbPreLieMul`,
  `isLieAdmissible_rbPreLieMul`, `isLeftPreLieSuper_rbPreLieMul_even`, `evenRBWitness`,
  `evenRBWitness_ne_zero`, `isHomogeneous_zero_evenRBWitness`,
  `isWeightZeroRotaBaxter_evenRBWitness`, `isLeftPreLieSuper_evenRBWitness`,
  `rbPreLieMul_evenRBWitness_ne_zero`, `not_isSuperDendriform_evenRBWitness`,
  `isHomogeneousBilinearMap_one_rbPreLieMul_oddOp`,
  `isHomogeneousBilinearMap_one_rbDendriformPrec_oddOp`,
  `isHomogeneousBilinearMap_one_rbDendriformSucc_oddOp`, `rbPreLieMul_oddOp_gZero_triple_zero`,
  `rbDendriform_oddOp_gZero_triple_zero`, `nonUnitalRBWitness`,
  `isWeightZeroRotaBaxter_nonUnitalRBWitness`,
  `not_isHomogeneousBilinearMap_zero_rbPreLieMul_oddOp`,
  `not_isLeftPreLieSuper_nonUnitalRBWitness`, `not_isSuperDendriform_nonUnitalRBWitness`,
  `prop_nonInvertible_commutator_counterexample`, `not_gradedPreLieAssociator_of_g_ne_zero`,
  `not_cor_preLie_super`, `not_cor_preLie_gNeZero_L_action_zero`: validity and refutations.

## Source correspondence & errata (`main.tex`)

- Section 5: `rbPreLieMul` is ungraded
  left-symmetric and, for even weight-zero Rota--Baxter operators (witnessed by `evenRBWitness`),
  left pre-Lie super. For odd `oddOp k f g`, `rbPreLieMul` has parity `1`, its `g = 0` sign is
  `(m + k - n + 1)` rather than `(m + k - n - 1)` (`not_prop_preLie_gZero_formula`), graded
  associator super-symmetry fails whenever `g ≠ 0` (`not_gradedPreLieAssociator_of_g_ne_zero`,
  `not_cor_preLie_super`), and `L_m ▷ y = 0` need not hold when `g ≠ 0`
  (`not_cor_preLie_gNeZero_L_action_zero`).
- Section 6 (`main.tex:433-437`):
  `IsSuperDendriform` fails even on `evenRBWitness ℂ` (`not_isSuperDendriform_evenRBWitness`);
  `prop:dendriform` omits `L_m ≻ L_n` in Case 1 (`not_prop_dendriform_caseOne_succ_zero`),
  miswrites `L_m ≻ G_n` and omits `G_m ≻ G_n` in Case 2
  (`not_prop_dendriform_caseTwo_LG_formula`, `not_prop_dendriform_caseTwo_GG_zero`), and fails all
  three dendriform axioms on `nonUnitalRBWitness`; and the alternative non-invertibility
  commutator identity fails on `(G_{-3}, G_{-4})` (`prop_nonInvertible_commutator_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section InducedOperations

/-- The `R`-bilinear multiplication `x ▷ y = ⁅P x, y⁆` induced by `P`. -/
noncomputable def rbPreLieMul {R : Type*} [CommRing R] (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  LinearMap.mk₂ R (fun x y ↦ ⁅P x, y⁆)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
/-- Definitional unfolding of `rbPreLieMul P`. -/
theorem rbPreLieMul_def {R : Type*} [CommRing R] (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    rbPreLieMul P = LinearMap.mk₂ R (fun x y ↦ ⁅P x, y⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul]) := rfl
/-- Evaluation of `rbPreLieMul P x y` yields `⁅P x, y⁆`. -/
@[simp, grind =] theorem rbPreLieMul_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) (x y : ModifiedWitt R) :
    rbPreLieMul P x y = ⁅P x, y⁆ := rfl

/-- The left dendriform `R`-bilinear multiplication `x ≺ y = ⁅P x, y⁆` induced by `P`. -/
noncomputable def rbDendriformPrec {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  LinearMap.mk₂ R (fun x y ↦ ⁅P x, y⁆)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
/-- Definitional unfolding of `rbDendriformPrec P`. -/
theorem rbDendriformPrec_def {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    rbDendriformPrec P = LinearMap.mk₂ R (fun x y ↦ ⁅P x, y⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul]) := rfl
/-- Evaluation of `rbDendriformPrec P x y` yields `⁅P x, y⁆`. -/
@[simp, grind =] theorem rbDendriformPrec_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) (x y : ModifiedWitt R) :
    rbDendriformPrec P x y = ⁅P x, y⁆ := rfl
/-- `rbDendriformPrec P` coincides with `rbPreLieMul P`. -/
theorem rbDendriformPrec_eq_rbPreLieMul {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) : rbDendriformPrec P = rbPreLieMul P :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- The right dendriform `R`-bilinear multiplication `x ≻ y = -⁅x, P y⁆` induced by `P`. -/
noncomputable def rbDendriformSucc {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  LinearMap.mk₂ R (fun x y ↦ -⁅x, P y⁆)
    (fun _ _ _ ↦ by rw [add_lie, neg_add]) (fun _ _ _ ↦ by rw [smul_lie, smul_neg])
    (fun _ _ _ ↦ by rw [map_add, lie_add, neg_add])
    (fun _ _ _ ↦ by rw [map_smul, lie_smul, smul_neg])
/-- Definitional unfolding of `rbDendriformSucc P`. -/
theorem rbDendriformSucc_def {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    rbDendriformSucc P = LinearMap.mk₂ R (fun x y ↦ -⁅x, P y⁆)
      (fun _ _ _ ↦ by rw [add_lie, neg_add]) (fun _ _ _ ↦ by rw [smul_lie, smul_neg])
      (fun _ _ _ ↦ by rw [map_add, lie_add, neg_add])
      (fun _ _ _ ↦ by rw [map_smul, lie_smul, smul_neg]) := rfl
/-- Evaluation of `rbDendriformSucc P x y` yields `-⁅x, P y⁆`. -/
@[simp, grind =] theorem rbDendriformSucc_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) (x y : ModifiedWitt R) :
    rbDendriformSucc P x y = -⁅x, P y⁆ := rfl

/-- Canonical `R`-linear equivalence between `RotaBaxter.LieRotaBaxterPreLie P` and
`LinearMap.BilinAlg (rbPreLieMul P)`. -/
noncomputable def lieRotaBaxterPreLieLinearEquiv {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    RotaBaxter.LieRotaBaxterPreLie P ≃ₗ[R] LinearMap.BilinAlg (rbPreLieMul P) where
  toFun x := LinearMap.toBilinAlg (rbPreLieMul P) ((RotaBaxter.LieRotaBaxterPreLie.ofLie P).symm x)
  invFun y := RotaBaxter.LieRotaBaxterPreLie.ofLie P (LinearMap.ofBilinAlg (rbPreLieMul P) y)
  left_inv x := by dsimp only; rw [LinearMap.ofBilinAlg_toBilinAlg, Equiv.apply_symm_apply]
  right_inv y := by dsimp only; rw [Equiv.symm_apply_apply, LinearMap.toBilinAlg_ofBilinAlg]
  map_add' x₁ x₂ := by rw [RotaBaxter.LieRotaBaxterPreLie.symm_add, map_add]
  map_smul' r x := by rw [RotaBaxter.LieRotaBaxterPreLie.symm_smul, map_smul, RingHom.id_apply]
/-- Definitional unfolding of `lieRotaBaxterPreLieLinearEquiv P`. -/
theorem lieRotaBaxterPreLieLinearEquiv_def {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    lieRotaBaxterPreLieLinearEquiv P =
      { toFun := fun x ↦
          LinearMap.toBilinAlg (rbPreLieMul P) ((RotaBaxter.LieRotaBaxterPreLie.ofLie P).symm x)
        invFun := fun y ↦
          RotaBaxter.LieRotaBaxterPreLie.ofLie P (LinearMap.ofBilinAlg (rbPreLieMul P) y)
        left_inv := fun x ↦ by dsimp only; rw [LinearMap.ofBilinAlg_toBilinAlg,
          Equiv.apply_symm_apply]
        right_inv := fun y ↦ by dsimp only; rw [Equiv.symm_apply_apply,
          LinearMap.toBilinAlg_ofBilinAlg]
        map_add' := fun x₁ x₂ ↦ by rw [RotaBaxter.LieRotaBaxterPreLie.symm_add, map_add]
        map_smul' := fun r x ↦ by
          rw [RotaBaxter.LieRotaBaxterPreLie.symm_smul, map_smul, RingHom.id_apply] } := rfl
/-- Forward evaluation of `lieRotaBaxterPreLieLinearEquiv P`. -/
@[simp, grind =] theorem lieRotaBaxterPreLieLinearEquiv_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) (x : RotaBaxter.LieRotaBaxterPreLie P) :
    lieRotaBaxterPreLieLinearEquiv P x =
      LinearMap.toBilinAlg (rbPreLieMul P) ((RotaBaxter.LieRotaBaxterPreLie.ofLie P).symm x) := rfl
/-- Inverse evaluation of `lieRotaBaxterPreLieLinearEquiv P`. -/
@[simp, grind =] theorem lieRotaBaxterPreLieLinearEquiv_symm_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) (y : LinearMap.BilinAlg (rbPreLieMul P)) :
    (lieRotaBaxterPreLieLinearEquiv P).symm y =
      RotaBaxter.LieRotaBaxterPreLie.ofLie P (LinearMap.ofBilinAlg (rbPreLieMul P) y) := rfl
/-- `lieRotaBaxterPreLieLinearEquiv P` preserves multiplication. -/
theorem lieRotaBaxterPreLieLinearEquiv_mul {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) (x y : RotaBaxter.LieRotaBaxterPreLie P) :
    lieRotaBaxterPreLieLinearEquiv P (x * y) =
      lieRotaBaxterPreLieLinearEquiv P x * lieRotaBaxterPreLieLinearEquiv P y := by
  rw [lieRotaBaxterPreLieLinearEquiv_apply, RotaBaxter.LieRotaBaxterPreLie.symm_mul,
    ← rbPreLieMul_apply P, LinearMap.toBilinAlg_mul, lieRotaBaxterPreLieLinearEquiv_apply,
    lieRotaBaxterPreLieLinearEquiv_apply]
/-- Canonical non-unital non-associative `R`-algebra equivalence between
`RotaBaxter.LieRotaBaxterPreLie P` and `LinearMap.BilinAlg (rbPreLieMul P)`. -/
noncomputable def lieRotaBaxterPreLieAlgEquiv {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    RotaBaxter.LieRotaBaxterPreLie P ≃ₙₐ[R] LinearMap.BilinAlg (rbPreLieMul P) where
  toEquiv := (lieRotaBaxterPreLieLinearEquiv P).toEquiv
  map_mul' := lieRotaBaxterPreLieLinearEquiv_mul P
  map_add' := map_add (lieRotaBaxterPreLieLinearEquiv P)
  map_smul' := map_smul (lieRotaBaxterPreLieLinearEquiv P)
/-- Definitional unfolding of `lieRotaBaxterPreLieAlgEquiv P`. -/
theorem lieRotaBaxterPreLieAlgEquiv_def {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    lieRotaBaxterPreLieAlgEquiv P =
      { toEquiv := (lieRotaBaxterPreLieLinearEquiv P).toEquiv
        map_mul' := lieRotaBaxterPreLieLinearEquiv_mul P
        map_add' := map_add (lieRotaBaxterPreLieLinearEquiv P)
        map_smul' := map_smul (lieRotaBaxterPreLieLinearEquiv P) } := rfl
/-- Forward evaluation of `lieRotaBaxterPreLieAlgEquiv P`. -/
@[simp, grind =] theorem lieRotaBaxterPreLieAlgEquiv_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R)
    (x : RotaBaxter.LieRotaBaxterPreLie P) :
    lieRotaBaxterPreLieAlgEquiv P x = lieRotaBaxterPreLieLinearEquiv P x := rfl
/-- Inverse evaluation of `lieRotaBaxterPreLieAlgEquiv P`. -/
@[simp, grind =] theorem lieRotaBaxterPreLieAlgEquiv_symm_apply {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R)
    (y : LinearMap.BilinAlg (rbPreLieMul P)) :
    (lieRotaBaxterPreLieAlgEquiv P).symm y = (lieRotaBaxterPreLieLinearEquiv P).symm y := rfl

end InducedOperations

section GeneratorFormulas

/-- Evaluation of `rbPreLieMul (oddOp k f g)` on `(L R m, L R n)`. -/
theorem rbPreLieMul_oddOp_L_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbPreLieMul (oddOp k f g) (L R m) (L R n) =
      (((m + k - n + 1 : ℤ) : R) * f (m + k)) • G R (m + n + k) := by
  simp only [rbPreLieMul_apply, oddOp_L, smul_lie, lie_G_L, smul_smul]
  rw [show m + k + n = m + n + k by omega, mul_comm (f (m + k))]
/-- Evaluation of `rbPreLieMul (oddOp k f g)` on `(L R m, G R n)` vanishes identically. -/
theorem rbPreLieMul_oddOp_L_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbPreLieMul (oddOp k f g) (L R m) (G R n) = 0 := by simp
/-- Evaluation of `rbPreLieMul (oddOp k f g)` on `(G R m, L R n)`. -/
theorem rbPreLieMul_oddOp_G_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbPreLieMul (oddOp k f g) (G R m) (L R n) =
      (((m + k - n : ℤ) : R) * g (m + k)) • L R (m + n + k) := by
  simp only [rbPreLieMul_apply, oddOp_G, smul_lie, lie_L_L, smul_smul]
  rw [show m + k + n = m + n + k by omega, mul_comm (g (m + k))]
/-- Evaluation of `rbPreLieMul (oddOp k f g)` on `(G R m, G R n)`. -/
theorem rbPreLieMul_oddOp_G_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbPreLieMul (oddOp k f g) (G R m) (G R n) =
      (((m + k - n - 1 : ℤ) : R) * g (m + k)) • G R (m + n + k) := by
  simp only [rbPreLieMul_apply, oddOp_G, smul_lie, lie_L_G, smul_smul]
  rw [show m + k + n = m + n + k by omega, mul_comm (g (m + k))]
/-- When `g = 0`, `rbPreLieMul (oddOp k f 0) (G R m) y = 0`. -/
theorem rbPreLieMul_oddOp_gZero_G {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R) (m : ℤ)
    (y : ModifiedWitt R) : rbPreLieMul (oddOp k f 0) (G R m) y = 0 := by simp
/-- When `f = 0`, `rbPreLieMul (oddOp k 0 g) (L R m) y = 0`. -/
theorem rbPreLieMul_oddOp_fZero_L {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) (m : ℤ)
    (y : ModifiedWitt R) : rbPreLieMul (oddOp k 0 g) (L R m) y = 0 := by simp
/-- Specialization of `rbPreLieMul_oddOp_G_L` at `f = 0`. -/
theorem rbPreLieMul_oddOp_fZero_G_L {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) (m n : ℤ) :
    rbPreLieMul (oddOp k 0 g) (G R m) (L R n) =
      (((m + k - n : ℤ) : R) * g (m + k)) • L R (m + n + k) :=
  rbPreLieMul_oddOp_G_L k 0 g m n
/-- Specialization of `rbPreLieMul_oddOp_G_G` at `f = 0`. -/
theorem rbPreLieMul_oddOp_fZero_G_G {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) (m n : ℤ) :
    rbPreLieMul (oddOp k 0 g) (G R m) (G R n) =
      (((m + k - n - 1 : ℤ) : R) * g (m + k)) • G R (m + n + k) :=
  rbPreLieMul_oddOp_G_G k 0 g m n

/-- Evaluation of `rbDendriformPrec (oddOp k f g)` on `(L R m, L R n)`. -/
theorem rbDendriformPrec_oddOp_L_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformPrec (oddOp k f g) (L R m) (L R n) =
      (((m + k - n + 1 : ℤ) : R) * f (m + k)) • G R (m + n + k) := by
  rw [rbDendriformPrec_eq_rbPreLieMul, rbPreLieMul_oddOp_L_L]
/-- Evaluation of `rbDendriformPrec (oddOp k f g)` on `(L R m, G R n)`. -/
theorem rbDendriformPrec_oddOp_L_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformPrec (oddOp k f g) (L R m) (G R n) = 0 := by
  rw [rbDendriformPrec_eq_rbPreLieMul, rbPreLieMul_oddOp_L_G]
/-- Evaluation of `rbDendriformPrec (oddOp k f g)` on `(G R m, L R n)`. -/
theorem rbDendriformPrec_oddOp_G_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformPrec (oddOp k f g) (G R m) (L R n) =
      (((m + k - n : ℤ) : R) * g (m + k)) • L R (m + n + k) := by
  rw [rbDendriformPrec_eq_rbPreLieMul, rbPreLieMul_oddOp_G_L]
/-- Evaluation of `rbDendriformPrec (oddOp k f g)` on `(G R m, G R n)`. -/
theorem rbDendriformPrec_oddOp_G_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformPrec (oddOp k f g) (G R m) (G R n) =
      (((m + k - n - 1 : ℤ) : R) * g (m + k)) • G R (m + n + k) := by
  rw [rbDendriformPrec_eq_rbPreLieMul, rbPreLieMul_oddOp_G_G]
/-- When `f = 0`, `rbDendriformPrec (oddOp k 0 g) (L R m) y = 0`. -/
theorem rbDendriformPrec_oddOp_fZero_L {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) (m : ℤ)
    (y : ModifiedWitt R) : rbDendriformPrec (oddOp k 0 g) (L R m) y = 0 := by simp
/-- When `g = 0`, `rbDendriformPrec (oddOp k f 0) (G R m) y = 0`. -/
theorem rbDendriformPrec_oddOp_gZero_G {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R) (m : ℤ)
    (y : ModifiedWitt R) : rbDendriformPrec (oddOp k f 0) (G R m) y = 0 := by simp

/-- Evaluation of `rbDendriformSucc (oddOp k f g)` on `(L R m, L R n)`. -/
theorem rbDendriformSucc_oddOp_L_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformSucc (oddOp k f g) (L R m) (L R n) =
      (-((m - n - k - 1 : ℤ) : R) * f (n + k)) • G R (m + n + k) := by
  simp only [rbDendriformSucc_apply, oddOp_L, lie_smul, lie_L_G, smul_smul, ← neg_smul]
  rw [show m + (n + k) = m + n + k by omega, show m - (n + k) - 1 = m - n - k - 1 by omega,
    mul_comm (f (n + k)), neg_mul]
/-- Evaluation of `rbDendriformSucc (oddOp k f g)` on `(L R m, G R n)`. -/
theorem rbDendriformSucc_oddOp_L_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformSucc (oddOp k f g) (L R m) (G R n) =
      (-((m - n - k : ℤ) : R) * g (n + k)) • L R (m + n + k) := by
  simp only [rbDendriformSucc_apply, oddOp_G, lie_smul, lie_L_L, smul_smul, ← neg_smul]
  rw [show m + (n + k) = m + n + k by omega, show m - (n + k) = m - n - k by omega,
    mul_comm (g (n + k)), neg_mul]
/-- Evaluation of `rbDendriformSucc (oddOp k f g)` on `(G R m, L R n)` vanishes identically. -/
theorem rbDendriformSucc_oddOp_G_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformSucc (oddOp k f g) (G R m) (L R n) = 0 := by simp
/-- Evaluation of `rbDendriformSucc (oddOp k f g)` on `(G R m, G R n)`. -/
theorem rbDendriformSucc_oddOp_G_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m n : ℤ) :
    rbDendriformSucc (oddOp k f g) (G R m) (G R n) =
      (-((m - n - k + 1 : ℤ) : R) * g (n + k)) • G R (m + n + k) := by
  simp only [rbDendriformSucc_apply, oddOp_G, lie_smul, lie_G_L, smul_smul, ← neg_smul]
  rw [show m + (n + k) = m + n + k by omega, show m - (n + k) + 1 = m - n - k + 1 by omega,
    mul_comm (g (n + k)), neg_mul]
/-- When `f = 0`, `rbDendriformSucc (oddOp k 0 g) x (L R n) = 0`. -/
theorem rbDendriformSucc_oddOp_fZero_L {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R)
    (x : ModifiedWitt R) (n : ℤ) : rbDendriformSucc (oddOp k 0 g) x (L R n) = 0 := by simp
/-- When `g = 0`, `rbDendriformSucc (oddOp k f 0) x (G R n) = 0`. -/
theorem rbDendriformSucc_oddOp_gZero_G {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R)
    (x : ModifiedWitt R) (n : ℤ) : rbDendriformSucc (oddOp k f 0) x (G R n) = 0 := by simp

/-- Every `g = 0` odd operator `oddOp k f 0` is a weight-zero Rota--Baxter operator. -/
theorem isWeightZeroRotaBaxter_oddOp_gZero {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R) :
    IsWeightZeroRotaBaxter (oddOp (R := R) k f 0) := by
  rw [isWeightZeroRotaBaxter_oddOp_iff]
  exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Concrete sign witness over `ℂ`: `rbPreLieMul (oddOp 0 1 0) (L ℂ 0) (L ℂ 0) = G ℂ 0 ≠ -G ℂ 0`. -/
theorem prop_preLie_sign_discrepancy :
    IsWeightZeroRotaBaxter (oddOp (R := ℂ) 0 1 0) ∧
      rbPreLieMul (oddOp (R := ℂ) 0 1 0) (L ℂ 0) (L ℂ 0) = G ℂ 0 ∧
      rbPreLieMul (oddOp (R := ℂ) 0 1 0) (L ℂ 0) (L ℂ 0) ≠ -G ℂ 0 := by
  refine ⟨isWeightZeroRotaBaxter_oddOp_gZero 0 1, by simp, fun h ↦ ?_⟩
  have h0 := congrArg (fun z : ModifiedWitt ℂ ↦ z.oddPart 0) h
  simp at h0; norm_num at h0
/-- Universal-negation refutation of the `g = 0` formula `(m + k - n - 1) f(m + k) G_{m + n + k}`
claimed in Section 5. -/
theorem not_prop_preLie_gZero_formula :
    ¬ ∀ (k : ℤ) (f : ℤ → ℂ) (m n : ℤ),
      rbPreLieMul (oddOp (R := ℂ) k f 0) (L ℂ m) (L ℂ n) =
        (((m + k - n - 1 : ℤ) : ℂ) * f (m + k)) • G ℂ (m + n + k) := by
  intro h; have h0 := h 0 1 0 0
  simp only [Int.reduceAdd, sub_self, zero_sub, Int.cast_neg, Int.cast_one, Pi.one_apply, mul_one,
    neg_smul, one_smul] at h0
  exact prop_preLie_sign_discrepancy.2.2 h0
/-- Concrete nonvanishing witness over `ℂ`: `rbDendriformSucc (oddOp 0 1 0) (L ℂ 0) (L ℂ 0) ≠ 0`.
-/
theorem prop_dendriform_caseOne_succ_nonzero :
    IsWeightZeroRotaBaxter (oddOp (R := ℂ) 0 1 0) ∧
      rbDendriformSucc (oddOp (R := ℂ) 0 1 0) (L ℂ 0) (L ℂ 0) = G ℂ 0 ∧
      rbDendriformSucc (oddOp (R := ℂ) 0 1 0) (L ℂ 0) (L ℂ 0) ≠ 0 :=
  ⟨isWeightZeroRotaBaxter_oddOp_gZero 0 1, by simp, by simp [G_ne_zero]⟩
/-- Universal-negation refutation of the Case 1 (`g = 0`) vanishing claim
`rbDendriformSucc (oddOp k f 0) (L ℂ m) (L ℂ n) = 0` in Section 6. -/
theorem not_prop_dendriform_caseOne_succ_zero :
    ¬ ∀ (k : ℤ) (f : ℤ → ℂ) (m n : ℤ),
      rbDendriformSucc (oddOp (R := ℂ) k f 0) (L ℂ m) (L ℂ n) = 0 := fun h ↦
  prop_dendriform_caseOne_succ_nonzero.2.2 (h 0 1 0 0)
/-- Concrete coefficient witness over `ℂ` for `k = 1` and `g = δ₀`:
`rbDendriformSucc (oddOp 1 0 g) (L ℂ 0) (G ℂ (-1)) = 0 ≠ L ℂ 0`. -/
theorem prop_dendriform_caseTwo_LG_discrepancy :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    IsWeightZeroRotaBaxter (oddOp (R := ℂ) 1 0 g) ∧
      rbDendriformSucc (oddOp (R := ℂ) 1 0 g) (L ℂ 0) (G ℂ (-1)) = 0 ∧
      rbDendriformSucc (oddOp (R := ℂ) 1 0 g) (L ℂ 0) (G ℂ (-1)) ≠ L ℂ 0 := by
  dsimp only
  exact ⟨isWeightZeroRotaBaxter_oddOp_deltaZero 1, by simp, by simp [Ne.symm (L_ne_zero 0)]⟩
/-- Universal-negation refutation of the Case 2 (`g ≠ 0`) formula
`-(m - n - k - 1) g(n + k) L_{m + n + k}` for `L_m ≻ G_n` in Section 6.
-/
theorem not_prop_dendriform_caseTwo_LG_formula :
    ¬ ∀ (k : ℤ) (g : ℤ → ℂ) (m n : ℤ),
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) k 0 g) →
        rbDendriformSucc (oddOp (R := ℂ) k 0 g) (L ℂ m) (G ℂ n) =
          (-((m - n - k - 1 : ℤ) : ℂ) * g (n + k)) • L ℂ (m + n + k) := by
  intro h
  let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
  have h0 := h 1 g 0 (-1) (isWeightZeroRotaBaxter_oddOp_deltaZero 1)
  have hrhs : (-((0 - (-1 : ℤ) - 1 - 1 : ℤ) : ℂ) * g (-1 + 1)) • L ℂ (0 + (-1) + 1) = L ℂ 0 := by
    simp [g]
  exact prop_dendriform_caseTwo_LG_discrepancy.2.2 (h0.trans hrhs)
/-- Concrete nonvanishing `G ≻ G` witness over `ℂ` for `k = 1` and `g = δ₀`:
`rbDendriformSucc (oddOp 1 0 g) (G ℂ 0) (G ℂ (-1)) = -G ℂ 0 ≠ 0`. -/
theorem prop_dendriform_caseTwo_GG_nonzero :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    IsWeightZeroRotaBaxter (oddOp (R := ℂ) 1 0 g) ∧
      rbDendriformSucc (oddOp (R := ℂ) 1 0 g) (G ℂ 0) (G ℂ (-1)) = -G ℂ 0 ∧
      rbDendriformSucc (oddOp (R := ℂ) 1 0 g) (G ℂ 0) (G ℂ (-1)) ≠ 0 := by
  dsimp only
  exact ⟨isWeightZeroRotaBaxter_oddOp_deltaZero 1, by simp, by simp [G_ne_zero]⟩
/-- Universal-negation refutation of the Case 2 (`g ≠ 0`) vanishing claim
`rbDendriformSucc (oddOp k 0 g) (G ℂ m) (G ℂ n) = 0` in Section 6. -/
theorem not_prop_dendriform_caseTwo_GG_zero :
    ¬ ∀ (k : ℤ) (g : ℤ → ℂ) (m n : ℤ),
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) k 0 g) →
        rbDendriformSucc (oddOp (R := ℂ) k 0 g) (G ℂ m) (G ℂ n) = 0 := by
  intro h
  let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
  exact prop_dendriform_caseTwo_GG_nonzero.2.2
    (h 1 g 0 (-1) (isWeightZeroRotaBaxter_oddOp_deltaZero 1))

end GeneratorFormulas

section PreLieAndDendriformValidity

/-- Every weight-zero Rota--Baxter operator `P` on `ModifiedWitt R` induces an ungraded
left-symmetric (left pre-Lie) bilinear multiplication `rbPreLieMul P`. -/
theorem isLeftSymmetric_rbPreLieMul {R : Type*} [CommRing R]
    {P : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hP : IsWeightZeroRotaBaxter P) :
    LinearMap.IsLeftSymmetric (rbPreLieMul P) := by
  intro x y z
  rw [LinearMap.mulAssociator_apply, LinearMap.mulAssociator_apply]
  simp only [rbPreLieMul_apply]
  have h1 : ⁅P ⁅P x, y⁆, z⁆ - ⁅P ⁅P y, x⁆, z⁆ = ⁅⁅P x, P y⁆, z⁆ := by
    rw [← sub_lie, ← map_sub, ← lie_skew (P y) x, sub_neg_eq_add, hP.map_bracket x y]
  have h2 : ⁅P x, ⁅P y, z⁆⁆ - ⁅P y, ⁅P x, z⁆⁆ = ⁅⁅P x, P y⁆, z⁆ := (lie_lie (P x) (P y) z).symm
  rw [← sub_eq_zero]
  calc ⁅P ⁅P x, y⁆, z⁆ - ⁅P x, ⁅P y, z⁆⁆ - (⁅P ⁅P y, x⁆, z⁆ - ⁅P y, ⁅P x, z⁆⁆)
      = (⁅P ⁅P x, y⁆, z⁆ - ⁅P ⁅P y, x⁆, z⁆) - (⁅P x, ⁅P y, z⁆⁆ - ⁅P y, ⁅P x, z⁆⁆) := by abel
    _ = ⁅⁅P x, P y⁆, z⁆ - ⁅⁅P x, P y⁆, z⁆ := by rw [h1, h2]
    _ = 0 := sub_self _
/-- Every weight-zero Rota--Baxter operator `P` on `ModifiedWitt R` induces a Lie-admissible
multiplication `rbPreLieMul P`. -/
theorem isLieAdmissible_rbPreLieMul {R : Type*} [CommRing R]
    {P : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hP : IsWeightZeroRotaBaxter P) :
    LinearMap.IsLieAdmissible (rbPreLieMul P) := (isLeftSymmetric_rbPreLieMul hP).isLieAdmissible
private lemma lie_eq_zero_of_mem_one' {R : Type*} [CommRing R] {x y : ModifiedWitt R}
    (hx : x ∈ grading R 1) (hy : y ∈ grading R 1) : ⁅x, y⁆ = 0 := by
  rw [eq_sum x, eq_sum y, mem_grading_one_iff.mp hx, mem_grading_one_iff.mp hy,
    Finsupp.sum_zero_index, zero_add]
  simp only [zero_add, Finsupp.sum, sum_lie, lie_sum, smul_lie, lie_smul, lie_G_G, smul_zero,
    Finset.sum_const_zero]
private lemma bracket_mem_one_of_mem_one_left' {R : Type*} [CommRing R] {x : ModifiedWitt R}
    (hx : x ∈ grading R 1) (y : ModifiedWitt R) : ⁅x, y⁆ ∈ grading R 1 := by
  rw [← Superalgebra.proj_zero_add_proj_one (grading R) y, lie_add,
    lie_eq_zero_of_mem_one' hx (Superalgebra.proj_mem (grading R) 1 y), add_zero]
  simpa only [← lieSuperalgebra_bracket_eq, add_zero] using
    LieSuperalgebra.bracket_mem_grading hx (Superalgebra.proj_mem (grading R) 0 y)
private lemma bracket_mem_one_of_mem_one_right' {R : Type*} [CommRing R] (x : ModifiedWitt R)
    {y : ModifiedWitt R} (hy : y ∈ grading R 1) : ⁅x, y⁆ ∈ grading R 1 := by
  have h := bracket_mem_one_of_mem_one_left' hy x; rwa [← lie_skew, neg_mem_iff] at h

/-- Every even (`0`-parity) weight-zero Rota--Baxter operator `P` on `ModifiedWitt R` induces a
left pre-Lie superalgebra structure `IsLeftPreLieSuper (grading R) (rbPreLieMul P)`. -/
theorem isLeftPreLieSuper_rbPreLieMul_even {R : Type*} [CommRing R]
    {P : ModifiedWitt R →ₗ[R] ModifiedWitt R}
    (hPeven : TauCeti.LinearMap.IsHomogeneous P (grading R) (grading R) 0)
    (hP : IsWeightZeroRotaBaxter P) :
    IsLeftPreLieSuper (grading R) (rbPreLieMul P) := by
  refine ⟨fun {i j x y} hx hy ↦ ?_, fun {i j x y} z hx hy ↦ ?_⟩
  · have hPx : P x ∈ grading R i := by simpa only [add_zero] using hPeven.map_mem hx
    simpa only [rbPreLieMul_apply, ← lieSuperalgebra_bracket_eq, add_zero] using
      LieSuperalgebra.bracket_mem_grading hPx hy
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [Superalgebra.koszulSign_zero_left, one_smul]; exact isLeftSymmetric_rbPreLieMul hP x y z
    · rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · rw [Superalgebra.koszulSign_zero_right,
        one_smul]; exact isLeftSymmetric_rbPreLieMul hP x y z
      · have hass : ∀ (a b : ModifiedWitt R), a ∈ grading R 1 → b ∈ grading R 1 →
            LinearMap.mulAssociator (rbPreLieMul P) a b z = 0 := by
          intro a b ha hb
          have hPa : P a ∈ grading R 1 := by simpa only [add_zero] using hPeven.map_mem ha
          have hPb : P b ∈ grading R 1 := by simpa only [add_zero] using hPeven.map_mem hb
          rw [LinearMap.mulAssociator_apply, rbPreLieMul_apply, rbPreLieMul_apply,
            rbPreLieMul_apply, rbPreLieMul_apply, lie_eq_zero_of_mem_one' hPa hb, map_zero,
            zero_lie,
            lie_eq_zero_of_mem_one' hPa (bracket_mem_one_of_mem_one_left' hPb z), sub_zero]
        rw [hass x y hx hy, hass y x hy hx, smul_zero]

/-- Explicit nonzero even weight-zero Rota--Baxter operator on `ModifiedWitt R` sending
`L_0 ↦ L_0`, `G_{-1} ↦ G_{-1}`, and all other generators to `0`. -/
noncomputable def evenRBWitness (R : Type*) [CommRing R] : ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  liftLG (fun m ↦ if m = 0 then L R 0 else 0) (fun n ↦ if n = -1 then G R (-1) else 0)
/-- Definitional unfolding of `evenRBWitness R`. -/
theorem evenRBWitness_def (R : Type*) [CommRing R] :
    evenRBWitness R =
      liftLG (fun m ↦ if m = 0 then L R 0 else 0) (fun n ↦ if n = -1 then G R (-1) else 0) :=
  rfl
/-- Evaluation of `evenRBWitness R` on the even generator `L R m`. -/
@[simp, grind =] theorem evenRBWitness_L {R : Type*} [CommRing R] (m : ℤ) :
    evenRBWitness R (L R m) = if m = 0 then L R 0 else 0 := by simp [evenRBWitness_def]
/-- Evaluation of `evenRBWitness R` on the odd generator `G R n`. -/
@[simp, grind =] theorem evenRBWitness_G {R : Type*} [CommRing R] (n : ℤ) :
    evenRBWitness R (G R n) = if n = -1 then G R (-1) else 0 := by simp [evenRBWitness_def]
/-- `evenRBWitness R` is nonzero whenever `R` is nontrivial. -/
theorem evenRBWitness_ne_zero {R : Type*} [CommRing R] [Nontrivial R] : evenRBWitness R ≠ 0 :=
  fun h ↦ L_ne_zero 0 (by simpa using LinearMap.congr_fun h (L R 0))
/-- `evenRBWitness R` is homogeneous of even parity `0`. -/
theorem isHomogeneous_zero_evenRBWitness {R : Type*} [CommRing R] :
    TauCeti.LinearMap.IsHomogeneous (evenRBWitness R) (grading R) (grading R) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [zero_add, eq_sum x, mem_grading_zero_iff.mp hx, Finsupp.sum_zero_index, add_zero,
      Finsupp.sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    rw [map_smul, evenRBWitness_L]
    split_ifs
    · exact Submodule.smul_mem _ _ (L_mem_zero 0)
    · rw [smul_zero]; exact zero_mem _
  · rw [add_zero, eq_sum x, mem_grading_one_iff.mp hx, Finsupp.sum_zero_index, zero_add,
      Finsupp.sum, map_sum]
    refine sum_mem fun n _ ↦ ?_
    rw [map_smul, evenRBWitness_G]
    split_ifs
    · exact Submodule.smul_mem _ _ (G_mem_one (-1))
    · rw [smul_zero]; exact zero_mem _
/-- `evenRBWitness R` satisfies the weight-zero Rota--Baxter identity. -/
theorem isWeightZeroRotaBaxter_evenRBWitness {R : Type*} [CommRing R] :
    IsWeightZeroRotaBaxter (evenRBWitness R) := by
  rw [isWeightZeroRotaBaxter_iff_LG]
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
  · by_cases hm : m = -1 <;> by_cases hn : n = -1 <;> simp [hm, hn]
  · rcases eq_or_ne m 0 with rfl | hm <;> rcases eq_or_ne n (-1) with rfl | hn
    · simp
    · simp [hn]
    · simp [hm, show m + (-1 : ℤ) ≠ -1 by omega]
    · simp [hm, hn]
/-- `rbPreLieMul (evenRBWitness R)` is a genuine left pre-Lie superalgebra on `ModifiedWitt R`. -/
theorem isLeftPreLieSuper_evenRBWitness {R : Type*} [CommRing R] :
    IsLeftPreLieSuper (grading R) (rbPreLieMul (evenRBWitness R)) :=
  isLeftPreLieSuper_rbPreLieMul_even isHomogeneous_zero_evenRBWitness
    isWeightZeroRotaBaxter_evenRBWitness
/-- `rbPreLieMul (evenRBWitness R)` is nondegenerate on `(L R 0, L R 1)` and `(G R (-1), L R 1)`
whenever `R` is nontrivial. -/
theorem rbPreLieMul_evenRBWitness_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    rbPreLieMul (evenRBWitness R) (L R 0) (L R 1) ≠ 0 ∧
      rbPreLieMul (evenRBWitness R) (G R (-1)) (L R 1) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [rbPreLieMul_apply, evenRBWitness_L, ↓reduceIte, lie_L_L, zero_sub, zero_add,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_eq_zero] at h
    exact L_ne_zero 1 h
  · simp only [rbPreLieMul_apply, evenRBWitness_G, ↓reduceIte, lie_G_L,
      show (-1 : ℤ) - 1 + 1 = -1 by omega, show (-1 : ℤ) + 1 = 0 by omega, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul, neg_eq_zero] at h
    exact G_ne_zero 0 h
/-- Refutation of `main.tex:433-437`: on `evenRBWitness ℂ`, `(rbDendriformPrec, rbDendriformSucc)`
fails `IsSuperDendriform` on `(L ℂ 0, L ℂ 1, L ℂ 0)`. -/
theorem not_isSuperDendriform_evenRBWitness :
    ¬ IsSuperDendriform (grading ℂ) (rbDendriformPrec (evenRBWitness ℂ))
        (rbDendriformSucc (evenRBWitness ℂ)) := by
  intro hsd
  have h3 := (hsd.2.2 (L_mem_zero 0) (L_mem_zero 1) (L_mem_zero 0)).2.2
  simp [rbDendriformPrec_apply, rbDendriformSucc_apply] at h3
  exact L_ne_zero 1 h3.symm
/-- For every odd operator `oddOp k f g`, `rbPreLieMul (oddOp k f g)` has odd parity `1`. -/
theorem isHomogeneousBilinearMap_one_rbPreLieMul_oddOp {R : Type*} [CommRing R]
    (k : ℤ) (f g : ℤ → R) :
    Superalgebra.IsHomogeneousBilinearMap (grading R) 1 (rbPreLieMul (oddOp k f g)) := by
  intro i j x y hx hy
  have hPx : oddOp (R := R) k f g x ∈ grading R (i + 1) := (isHomogeneous_oddOp k f g).map_mem hx
  simpa only [rbPreLieMul_apply, ← lieSuperalgebra_bracket_eq, add_right_comm] using
    LieSuperalgebra.bracket_mem_grading hPx hy
/-- For every odd operator `oddOp k f g`, `rbDendriformPrec (oddOp k f g)` has odd parity `1`. -/
theorem isHomogeneousBilinearMap_one_rbDendriformPrec_oddOp {R : Type*} [CommRing R]
    (k : ℤ) (f g : ℤ → R) :
    Superalgebra.IsHomogeneousBilinearMap (grading R) 1 (rbDendriformPrec (oddOp k f g)) := by
  rw [rbDendriformPrec_eq_rbPreLieMul]; exact isHomogeneousBilinearMap_one_rbPreLieMul_oddOp k f g
/-- For every odd operator `oddOp k f g`, `rbDendriformSucc (oddOp k f g)` has odd parity `1`. -/
theorem isHomogeneousBilinearMap_one_rbDendriformSucc_oddOp {R : Type*} [CommRing R]
    (k : ℤ) (f g : ℤ → R) :
    Superalgebra.IsHomogeneousBilinearMap (grading R) 1 (rbDendriformSucc (oddOp k f g)) := by
  intro i j x y hx hy
  have hPy : oddOp (R := R) k f g y ∈ grading R (j + 1) := (isHomogeneous_oddOp k f g).map_mem hy
  rw [rbDendriformSucc_apply]
  exact neg_mem (by
    simpa only [← lieSuperalgebra_bracket_eq, add_assoc] using
      LieSuperalgebra.bracket_mem_grading hx hPy)
private lemma oddOp_gZero_mem_one {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R)
    (x : ModifiedWitt R) : oddOp (R := R) k f 0 x ∈ grading R 1 := by
  rw [eq_sum x]
  simp only [Finsupp.sum, map_add, map_sum, map_smul, oddOp_L, oddOp_G, Pi.zero_apply,
    zero_smul, smul_zero, Finset.sum_const_zero, add_zero]
  exact sum_mem fun m _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (G_mem_one (m + k)))
private lemma oddOp_gZero_of_mem_one {R : Type*} [CommRing R] (k : ℤ) (f : ℤ → R)
    {z : ModifiedWitt R} (hz : z ∈ grading R 1) : oddOp (R := R) k f 0 z = 0 := by
  rw [eq_sum z, mem_grading_one_iff.mp hz, Finsupp.sum_zero_index, zero_add]
  simp only [Finsupp.sum, map_sum, map_smul, oddOp_G, Pi.zero_apply, zero_smul, smul_zero,
    Finset.sum_const_zero]
/-- When `g = 0`, both triple products for `rbPreLieMul (oddOp k f 0)` vanish identically. -/
theorem rbPreLieMul_oddOp_gZero_triple_zero {R : Type*} [CommRing R]
    (k : ℤ) (f : ℤ → R) (x y z : ModifiedWitt R) :
    rbPreLieMul (oddOp k f 0) (rbPreLieMul (oddOp k f 0) x y) z = 0 ∧
      rbPreLieMul (oddOp k f 0) x (rbPreLieMul (oddOp k f 0) y z) = 0 := by
  have hxy := bracket_mem_one_of_mem_one_left' (oddOp_gZero_mem_one k f x) y
  have hyz := bracket_mem_one_of_mem_one_left' (oddOp_gZero_mem_one k f y) z
  refine ⟨?_, lie_eq_zero_of_mem_one' (oddOp_gZero_mem_one k f x) hyz⟩
  rw [rbPreLieMul_apply, rbPreLieMul_apply, oddOp_gZero_of_mem_one k f hxy, zero_lie]
/-- When `g = 0`, all eight dendriform triple products for `oddOp k f 0` vanish identically. -/
theorem rbDendriform_oddOp_gZero_triple_zero {R : Type*} [CommRing R]
    (k : ℤ) (f : ℤ → R) (x y z : ModifiedWitt R) :
    let prec := rbDendriformPrec (oddOp k f 0)
    let succ := rbDendriformSucc (oddOp k f 0)
    prec (prec x y) z = 0 ∧ prec (succ x y) z = 0 ∧
      prec x (prec y z) = 0 ∧ prec x (succ y z) = 0 ∧
      succ (prec x y) z = 0 ∧ succ (succ x y) z = 0 ∧
      succ x (prec y z) = 0 ∧ succ x (succ y z) = 0 := by
  dsimp only
  have hp : ∀ u v : ModifiedWitt R, rbDendriformPrec (oddOp k f 0) u v ∈ grading R 1 := fun u v ↦
    bracket_mem_one_of_mem_one_left' (oddOp_gZero_mem_one k f u) v
  have hs : ∀ u v : ModifiedWitt R, rbDendriformSucc (oddOp k f 0) u v ∈ grading R 1 := fun u v ↦
    neg_mem (bracket_mem_one_of_mem_one_right' u (oddOp_gZero_mem_one k f v))
  refine ⟨?_, ?_, lie_eq_zero_of_mem_one' (oddOp_gZero_mem_one k f x) (hp y z),
    lie_eq_zero_of_mem_one' (oddOp_gZero_mem_one k f x) (hs y z), ?_, ?_, ?_, ?_⟩
  · rw [rbDendriformPrec_apply, oddOp_gZero_of_mem_one k f (hp x y), zero_lie]
  · rw [rbDendriformPrec_apply, oddOp_gZero_of_mem_one k f (hs x y), zero_lie]
  · rw [rbDendriformSucc_apply, lie_eq_zero_of_mem_one' (hp x y) (oddOp_gZero_mem_one k f z),
    neg_zero]
  · rw [rbDendriformSucc_apply, lie_eq_zero_of_mem_one' (hs x y) (oddOp_gZero_mem_one k f z),
    neg_zero]
  · rw [rbDendriformSucc_apply, oddOp_gZero_of_mem_one k f (hp y z), lie_zero, neg_zero]
  · rw [rbDendriformSucc_apply, oddOp_gZero_of_mem_one k f (hs y z), lie_zero, neg_zero]
/-- Explicit finite-support `k = 3` odd weight-zero Rota--Baxter operator over `ℂ` defined by
`L_m ↦ 0` and `G_n ↦ g(n + 3) L_{n + 3}` with `g(0) = 1`, `g(-1) = 2`, and `g = 0` elsewhere. -/
noncomputable def nonUnitalRBWitness : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ :=
  oddOp 3 0 (fun m ↦ if m = 0 then 1 else if m = -1 then 2 else 0)
/-- Definitional unfolding of `nonUnitalRBWitness`. -/
theorem nonUnitalRBWitness_def :
    nonUnitalRBWitness =
      oddOp (R := ℂ) 3 0 (fun m ↦ if m = 0 then 1 else if m = -1 then 2 else 0) := rfl
/-- `nonUnitalRBWitness` satisfies the weight-zero Rota--Baxter identity. -/
theorem isWeightZeroRotaBaxter_nonUnitalRBWitness :
    IsWeightZeroRotaBaxter nonUnitalRBWitness := by
  rw [nonUnitalRBWitness_def, isWeightZeroRotaBaxter_oddOp_iff]
  refine ⟨fun _ _ ↦ by simp, fun m n ↦ ?_, fun _ _ ↦ by simp⟩
  dsimp only
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n (-1) with rfl | hn1 <;> [simp; simp [hn0, hn1]]; norm_num
  · rcases eq_or_ne m (-1) with rfl | hm1
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp; norm_num
      · rcases eq_or_ne n (-1) with rfl | hn1
        · simp
        · rcases eq_or_ne n 1 with rfl | hn1'
          · simp
          · simp [hn0, hn1, show (-1 : ℤ) + n ≠ 0 by omega, show (-1 : ℤ) + n ≠ -1 by omega]
    · rcases eq_or_ne n (-1) with rfl | hn1
      · rcases eq_or_ne m 1 with rfl | hm1'
        · simp
        · simp [hm0, hm1, show m + (-1 : ℤ) ≠ 0 by omega, show m + (-1 : ℤ) ≠ -1 by omega]
      · by_cases hn0 : n = 0 <;> simp [hm0, hm1, hn0, hn1]

/-- Whenever `oddOp k f g ≠ 0`, `rbPreLieMul (oddOp k f g)` is not homogeneous of parity `0`. -/
theorem not_isHomogeneousBilinearMap_zero_rbPreLieMul_oddOp {R : Type*} [CommRing R]
    {k : ℤ} {f g : ℤ → R} (hne : oddOp (R := R) k f g ≠ 0) :
    ¬ Superalgebra.IsHomogeneousBilinearMap (grading R) 0 (rbPreLieMul (oddOp k f g)) := by
  intro h0
  have hex : (∃ m : ℤ, f (m + k) ≠ 0) ∨ (∃ n : ℤ, g (n + k) ≠ 0) := by
    by_contra h; push Not at h
    exact hne (linearMap_ext_LG (fun m ↦ by simp [h.1 m]) (fun n ↦ by simp [h.2 n]))
  rcases hex with ⟨m, hm⟩ | ⟨n, hn⟩
  · have hmem0 : rbPreLieMul (oddOp k f g) (L R m) (L R (m + k)) ∈ grading R 0 := by
      simpa only [zero_add] using h0 (L_mem_zero m) (L_mem_zero (m + k))
    have hmem1 : rbPreLieMul (oddOp k f g) (L R m) (L R (m + k)) ∈ grading R 1 := by
      simpa only [zero_add, add_zero] using
        isHomogeneousBilinearMap_one_rbPreLieMul_oddOp k f g (L_mem_zero m) (L_mem_zero (m + k))
    have heq := Superalgebra.eq_zero_of_mem_of_mem_add_one (grading R) hmem0 hmem1
    rw [rbPreLieMul_oddOp_L_L] at heq
    have hc := congrArg (fun z : ModifiedWitt R ↦ z.oddPart (m + (m + k) + k)) heq
    simp only [smul_oddPart, G_oddPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, mul_one, zero_oddPart, Finsupp.coe_zero, Pi.zero_apply] at hc
    rw [show m + k - (m + k) + 1 = 1 by omega, Int.cast_one, one_mul] at hc; exact hm hc
  · have hmem0 : rbPreLieMul (oddOp k f g) (G R n) (L R (n + k - 1)) ∈ grading R 1 := by
      simpa only [add_zero] using h0 (G_mem_one n) (L_mem_zero (n + k - 1))
    have hmem1 : rbPreLieMul (oddOp k f g) (G R n) (L R (n + k - 1)) ∈ grading R 0 := by
      simpa only [add_zero, show (1 : ZMod 2) + 1 = 0 by decide] using
        isHomogeneousBilinearMap_one_rbPreLieMul_oddOp k f g (G_mem_one n) (L_mem_zero (n + k - 1))
    have heq := Superalgebra.eq_zero_of_mem_of_mem_add_one (grading R) hmem1 hmem0
    rw [rbPreLieMul_oddOp_G_L] at heq
    have hc := congrArg (fun z : ModifiedWitt R ↦ z.evenPart (n + (n + k - 1) + k)) heq
    simp only [smul_evenPart, L_evenPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, mul_one, zero_evenPart, Finsupp.coe_zero, Pi.zero_apply] at hc
    rw [show ((n + k - (n + k - 1) : ℤ) : R) = 1 by push_cast; ring, one_mul] at hc; exact hn hc
/-- `rbPreLieMul nonUnitalRBWitness` fails `IsLeftPreLieSuper` (both parity-`0` homogeneity and
the graded associator super-symmetry fail on `(G ℂ (-3), G ℂ (-4), L ℂ 2)`). -/
theorem not_isLeftPreLieSuper_nonUnitalRBWitness :
    ¬ IsLeftPreLieSuper (grading ℂ) (rbPreLieMul nonUnitalRBWitness) ∧
      LinearMap.mulAssociator (rbPreLieMul nonUnitalRBWitness) (G ℂ (-3)) (G ℂ (-4)) (L ℂ 2) ≠
        Superalgebra.koszulSign 1 1 •
          LinearMap.mulAssociator (rbPreLieMul nonUnitalRBWitness)
            (G ℂ (-4)) (G ℂ (-3)) (L ℂ 2) := by
  let mul := rbPreLieMul nonUnitalRBWitness
  have hneq : LinearMap.mulAssociator mul (G ℂ (-3)) (G ℂ (-4)) (L ℂ 2) ≠
      Superalgebra.koszulSign 1 1 • LinearMap.mulAssociator mul (G ℂ (-4)) (G ℂ (-3)) (L ℂ 2) := by
    intro h
    have h1 : LinearMap.mulAssociator mul (G ℂ (-3)) (G ℂ (-4)) (L ℂ 2) = (-24 : ℂ) • L ℂ 1 := by
      simp [mul, LinearMap.mulAssociator_apply, nonUnitalRBWitness_def]; module
    have h2 : LinearMap.mulAssociator mul (G ℂ (-4)) (G ℂ (-3)) (L ℂ 2) = (-24 : ℂ) • L ℂ 1 := by
      simp [mul, LinearMap.mulAssociator_apply, nonUnitalRBWitness_def]; module
    rw [h1, h2, Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul] at h
    have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart 1) h
    simp only [smul_evenPart, L_evenPart, neg_evenPart, Finsupp.coe_neg, Pi.neg_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at hc
    norm_num at hc
  exact ⟨fun hsup ↦ hneq (hsup.2 (L ℂ 2) (G_mem_one (-3)) (G_mem_one (-4))), hneq⟩
/-- `nonUnitalRBWitness` fails `IsSuperDendriform` as well as each of the three dendriform
identities on concrete basis triples over `ℂ`. -/
theorem not_isSuperDendriform_nonUnitalRBWitness :
    let prec := rbDendriformPrec nonUnitalRBWitness
    let succ := rbDendriformSucc nonUnitalRBWitness
    ¬ IsSuperDendriform (grading ℂ) prec succ ∧
      prec (prec (G ℂ (-3)) (L ℂ 2)) (G ℂ (-4)) ≠
        prec (G ℂ (-3)) (prec (L ℂ 2) (G ℂ (-4)) + succ (L ℂ 2) (G ℂ (-4))) ∧
      prec (succ (L ℂ 2) (G ℂ (-3))) (G ℂ (-4)) ≠
        succ (L ℂ 2) (prec (G ℂ (-3)) (G ℂ (-4))) ∧
      succ (L ℂ 2) (succ (G ℂ (-4)) (G ℂ (-3))) ≠
        succ (prec (L ℂ 2) (G ℂ (-4)) + succ (L ℂ 2) (G ℂ (-4))) (G ℂ (-3)) := by
  dsimp only; let prec := rbDendriformPrec nonUnitalRBWitness; let succ :=
    rbDendriformSucc nonUnitalRBWitness
  have h1 : prec (prec (G ℂ (-3)) (L ℂ 2)) (G ℂ (-4)) ≠
      prec (G ℂ (-3)) (prec (L ℂ 2) (G ℂ (-4)) + succ (L ℂ 2) (G ℂ (-4))) := by
    intro h; have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart 1) h
    simp [prec, succ, nonUnitalRBWitness_def] at hc
  have h2 : prec (succ (L ℂ 2) (G ℂ (-3))) (G ℂ (-4)) ≠
      succ (L ℂ 2) (prec (G ℂ (-3)) (G ℂ (-4))) := fun h ↦
    L_ne_zero 1 (by simpa [prec, succ, nonUnitalRBWitness_def] using h)
  have h3 : succ (L ℂ 2) (succ (G ℂ (-4)) (G ℂ (-3))) ≠
      succ (prec (L ℂ 2) (G ℂ (-4)) + succ (L ℂ 2) (G ℂ (-4))) (G ℂ (-3)) := by
    intro h; have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart 1) h
    simp [prec, succ, nonUnitalRBWitness_def] at hc; norm_num at hc
  exact ⟨fun hsd ↦ h1 (hsd.2.2 (G_mem_one (-3)) (L_mem_zero 2) (G_mem_one (-4))).1, h1, h2, h3⟩
/-- Counterexample to `[R_k(x), R_k(y)] = R_k(x ▷ y - (-1)^{|x||y|} y ▷ x)` on
`(G ℂ (-3), G ℂ (-4))` for `nonUnitalRBWitness`. -/
theorem prop_nonInvertible_commutator_counterexample :
    ⁅nonUnitalRBWitness (G ℂ (-3)), nonUnitalRBWitness (G ℂ (-4))⁆ ≠
      nonUnitalRBWitness
        (rbPreLieMul nonUnitalRBWitness (G ℂ (-3)) (G ℂ (-4)) -
          Superalgebra.koszulSign 1 1 •
            rbPreLieMul nonUnitalRBWitness (G ℂ (-4)) (G ℂ (-3))) := by
  intro h; have hc := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart (-1)) h
  simp [nonUnitalRBWitness_def] at hc; norm_num at hc
/-- Whenever `g ≠ 0`, `rbPreLieMul (oddOp k f g)` fails the graded pre-Lie associator
super-symmetry on `(G ℂ (m₀ - k), G ℂ (m₀ - k), L ℂ p)` for `p ∈ {0, 1, 2}` where `g m₀ ≠ 0`. -/
theorem not_gradedPreLieAssociator_of_g_ne_zero (k : ℤ) (f g : ℤ → ℂ) (hg : g ≠ 0) :
    ¬ ∀ (i j : ZMod 2) (x y z : ModifiedWitt ℂ),
      x ∈ grading ℂ i → y ∈ grading ℂ j →
        LinearMap.mulAssociator (rbPreLieMul (oddOp (R := ℂ) k f g)) x y z =
          Superalgebra.koszulSign i j •
            LinearMap.mulAssociator (rbPreLieMul (oddOp (R := ℂ) k f g)) y x z := by
  intro h
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, g m₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hg (funext h0)
  let m : ℤ := m₀ - k; let C : ℂ := ((k - 1 : ℤ) : ℂ) * g m₀ * g (2 * m₀)
  have heval (p : ℤ) :
      C * ((2 * m₀ - p : ℤ) : ℂ) - ((m₀ - p : ℤ) : ℂ) * ((-p : ℤ) : ℂ) * (g m₀ * g m₀) = 0 := by
    have hp := h 1 1 (G ℂ m) (G ℂ m) (L ℂ p) (G_mem_one m) (G_mem_one m)
    rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul] at hp
    have hcoeff := congrArg (fun z : ModifiedWitt ℂ ↦ z.evenPart (2 * m₀ + p)) hp
    simp only [LinearMap.mulAssociator_apply, rbPreLieMul_oddOp_G_G, rbPreLieMul_oddOp_G_L,
      map_smul, LinearMap.smul_apply, neg_evenPart, sub_evenPart, smul_evenPart, L_evenPart,
      Finsupp.coe_neg, Finsupp.coe_sub, Finsupp.coe_smul, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, m, sub_add_cancel, show m₀ - (m₀ - k) - 1 = k - 1 by omega,
      show m₀ - k + (m₀ - k) + k + k = 2 * m₀ by omega,
      show m₀ - k + (m₀ - k) + k + p + k = 2 * m₀ + p by omega,
      show m₀ - (m₀ - k + p + k) = -p by omega,
      show m₀ - k + (m₀ - k + p + k) + k = 2 * m₀ + p by omega,
      Finsupp.single_eq_same, mul_one] at hcoeff
    have hdouble : 2 * ((((k - 1 : ℤ) : ℂ) * g m₀ * (((2 * m₀ - p : ℤ) : ℂ) * g (2 * m₀))) -
        (((m₀ - p : ℤ) : ℂ) * g m₀ * (((-p : ℤ) : ℂ) * g m₀))) = 0 := by
      linear_combination hcoeff
    linear_combination (1 / 2 : ℂ) * hdouble
  have eq0 := heval 0; have eq1 := heval 1; have eq2 := heval 2
  push_cast at eq0 eq1 eq2
  have hsq : g m₀ * g m₀ = 0 := by linear_combination -(1 / 2 : ℂ) * (eq0 - 2 * eq1 + eq2)
  exact hm₀ (mul_self_eq_zero.mp hsq)
/-- Universal-negation refutation of Corollary `\label{cor:pre-lie}` for odd weight-zero
Rota--Baxter operators over `ℂ`. -/
theorem not_cor_preLie_super :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) →
        IsLeftPreLieSuper (grading ℂ) (rbPreLieMul (oddOp (R := ℂ) k f g)) := fun h ↦
  not_isLeftPreLieSuper_nonUnitalRBWitness.1
    (h 3 0 (fun m ↦ if m = 0 then 1 else if m = -1 then 2 else 0)
      isWeightZeroRotaBaxter_nonUnitalRBWitness)
/-- Universal-negation refutation of the `g ≢ 0` claim in Section 5 that
`L_m ▷ y = 0` for all `m` and `y`. -/
theorem not_cor_preLie_gNeZero_L_action_zero :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) →
        g ≠ 0 →
          ∀ m : ℤ, ∀ y : ModifiedWitt ℂ,
            rbPreLieMul (oddOp (R := ℂ) k f g) (L ℂ m) y = 0 := by
  intro h
  let f : ℤ → ℂ := fun m ↦ ((1 - m : ℤ) : ℂ); let g : ℤ → ℂ := fun m ↦ if m = 1 then 1 else 0
  have hRB : IsWeightZeroRotaBaxter (oddOp (R := ℂ) 0 f g) := by
    rw [isWeightZeroRotaBaxter_oddOp_iff]
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
    · dsimp only [f, g]
      by_cases hmn : m + n = 1
      · have hn : n = 1 - m := by omega
        subst hn; simp only [hmn, ↓reduceIte, one_mul, sub_sub_self]; push_cast; ring
      · simp [hmn]
    · dsimp only [g]
      rcases eq_or_ne m 1 with rfl | hm <;> rcases eq_or_ne n 1 with rfl | hn
      · simp
      · simp [hn]
      · by_cases hm0 : m = 0 <;> simp [hm, hm0]
      · simp [hm, hn]
    · dsimp only [f, g]
      rcases eq_or_ne n 1 with rfl | hn
      · simp only [↓reduceIte, mul_one, sub_zero]; push_cast; ring
      · simp [hn]
  have hg : g ≠ 0 := fun hg0 ↦ by have h1 := congr_fun hg0 1; simp [g] at h1
  have h0 := h 0 f g hRB hg 0 (L ℂ 0)
  rw [rbPreLieMul_oddOp_L_L] at h0
  simp only [add_zero, sub_self, zero_add, Int.cast_one, f, Int.cast_sub, Int.cast_zero,
    sub_zero, mul_one, one_smul] at h0
  exact G_ne_zero 0 h0

end PreLieAndDendriformValidity
end ModifiedWitt
end Papers.arxiv_2512_04294
