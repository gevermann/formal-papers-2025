module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Tactic.Group

/-!
# Non-Abelian Tensor Square, Exterior Square, and Rocco's Construction

Formalizes in Lean with standard axioms the general group-theoretic constructions and commutator
identities from Sections 1 and 3 of Canella and Rocco (`arXiv:2510.16178`): right conjugation and
commutator calculus (`rconj`, `rcomm`), right biderivations (`IsRightBiderivation`), Brown–Loday
tensor/exterior squares (`NonabelianTensorSquare`, `NonabelianExteriorSquare`), Rocco's group
$\nu(G)$ and sections, $\nu(G) \simeq ((G \otimes G) \rtimes G) \rtimes G$, commutativity for
cyclic $G'$, and universal commutator, power, and abelianization-order identities in $\nu(G)$.

## Main declarations
- `rconj`, `rcomm`, `IsRightBiderivation`, `NonabelianTensorSquare`, `NonabelianExteriorSquare`,
  `NonabelianExteriorSquare.wmul_swap`, `NonabelianExteriorSquare.mul_conj_eq_conjAut_commHom`.
- `NuGroup`, `nuComm`, `NuGroup.swapEquiv`, `upsilonSubgroup`, `deltaSubgroup`, `rhoHom`,
  `thetaSubgroup`, `rhoPrimeHom`, `muSubgroup`, `outerAut`, `nuMulEquivSemidirect`,
  `upsilonMulEquivTensorSquare`, `upsilonQuotDeltaMulEquivExterior`,
  `upsilonQuotMuMulEquivCommutator`,
  `isMulCommutative_nonabelianTensorSquare_of_isCyclic_commutator`.
- `rcomm_nuComm_nuComm`, `nuComm_rcomm_right`, `rconj_nuComm_nuComm`, `rcomm_three_nuGroup_eq`,
  `nuComm_self_mem_center`, `nuComm_mul_nuComm_swap_mem_center`, `nuComm_mul_nuComm_swap`,
  `nuComm_self_eq_one_of_mem_commutator`, `symNuHom`, `nuComm_pow_self`, `nuComm_zpow_self`,
  `nuComm_mul_nuComm_swap_finOrder_and_orderOf_dvd_gcd`,
  `nuComm_self_finOrder_and_orderOf_dvd_gcd`, `orderOf_nuComm_self_dvd_of_odd`.

## Source correspondence
- Section 1 (`arXiv:2510.16178`, 128–168): `rconj`, `rcomm`, `IsRightBiderivation`,
  `NonabelianTensorSquare`, `NonabelianExteriorSquare`, `NuGroup`, `upsilonSubgroup`,
  `deltaSubgroup`, `rhoHom`, `thetaSubgroup`, `rhoPrimeHom`, `muSubgroup`.
-  (257–267),  (268–271),  (275–278):
  `outerAut`, `nuMulEquivSemidirect`, `upsilonMulEquivTensorSquare`,
  `upsilonQuotDeltaMulEquivExterior`, `thetaSubgroup_eq_closure`,
  `thetaSubgroup_mul_comm_upsilonSubgroup`, `muSubgroup_le_center`, `ker_rhoPrimeHom_eq_muSubgroup`,
  `upsilonQuotMuMulEquivCommutator`, `isMulCommutative_upsilonSubgroup_of_isCyclic_commutator`,
  `isMulCommutative_nonabelianTensorSquare_of_isCyclic_commutator`.
-  (281–292) &  (294–304): `rcomm_nuComm_nuComm`,
  `nuComm_rcomm_right`, `nuComm_rcomm_right'`, `rconj_nuComm_nuComm`, `rcomm_three_nuGroup_eq`,
  `nuComm_self_mem_center`, `nuComm_mul_nuComm_swap_mem_center`, `nuComm_mul_nuComm_swap`,
  `nuComm_self_eq_one_of_mem_commutator`,
  `nuComm_mul_nuComm_swap_eq_one_and_self_of_mem_commutator_right`,
  `nuComm_mul_nuComm_swap_eq_one_and_self_of_mem_commutator_left`,
  `nuComm_self_eq_of_abelianization_eq`, `nuComm_mul_nuComm_swap_finOrder_and_orderOf_dvd_gcd`,
  `nuComm_self_finOrder_and_orderOf_dvd_gcd`, `orderOf_nuComm_self_dvd_of_odd`.

## Formalization Notes
- In  item `(ii)` of `arXiv:2510.16178` (line 285), the universal identity from
  Rocco (1991, Lemma 2.1(ii)) under right-commutator and left-normed conventions is
  $[g_1, [g_2, g_3]^\varphi] = [g_2, g_3, g_1^\varphi]^{-1}$ rather than
  $[g_1, g_2, g_3^\varphi]^{-1}$. Proved in `nuComm_rcomm_right` and `nuComm_rcomm_right'`, with
  counterexample `nuComm_rcomm_right_printed_ne_permFin3` on $\mathrm{Perm}(\mathrm{Fin}\, 3)$.
-/

@[expose] public section
open scoped commutatorElement
namespace Papers.arxiv_2510_16178

/-! ### 1. Right Conjugation and Right Commutator Calculus -/

section RightCalculus
variable {G H F : Type*} [Group G] [Group H]

/-- Right group conjugation $x^y = y^{-1} x y$. -/
def rconj (x y : G) : G := y⁻¹ * x * y
/-- Definitional unfolding of right conjugation `rconj`. -/
theorem rconj_def (x y : G) : rconj x y = y⁻¹ * x * y := rfl
@[simp] theorem rconj_one_right (x : G) : rconj x 1 = x := by simp [rconj_def]
@[simp] theorem rconj_one_left (y : G) : rconj (1 : G) y = 1 := by simp [rconj_def]
@[simp] theorem rconj_self (x : G) : rconj x x = x := by rw [rconj_def]; group
@[simp] theorem rconj_mul_left (x₁ x₂ y : G) : rconj (x₁ * x₂) y = rconj x₁ y * rconj x₂ y := by
  simp [rconj_def, mul_assoc]
@[simp] theorem rconj_inv_left (x y : G) : rconj x⁻¹ y = (rconj x y)⁻¹ := by
  simp [rconj_def, mul_assoc]
@[simp] theorem rconj_pow_left (x y : G) (n : ℕ) : rconj (x ^ n) y = (rconj x y) ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, rconj_mul_left, ih, pow_succ]
@[simp] theorem rconj_zpow_left (x y : G) (n : ℤ) : rconj (x ^ n) y = (rconj x y) ^ n := by
  cases n <;> simp
@[simp] theorem rconj_rconj (x y z : G) : rconj (rconj x y) z = rconj x (y * z) := by
  simp [rconj_def, mul_assoc]
@[simp] theorem map_rconj [FunLike F G H] [MonoidHomClass F G H] (f : F) (x y : G) :
    f (rconj x y) = rconj (f x) (f y) := by simp [rconj_def]
/-- Right conjugation by $y$ followed by $y^{-1}$ is the identity. -/
theorem rconj_inv_cancel (x y : G) : rconj (rconj x y) y⁻¹ = x := by simp
private lemma rconj_rconj_rconj (a b x : G) : rconj (rconj a x) (rconj b x) = rconj (rconj a b) x :=
  by simp [rconj_def]; group
private lemma rconj_eq_self_of_mem_center {x : G} (hx : x ∈ Subgroup.center G) (y : G) :
    rconj x y = x := by
  rw [rconj_def, mul_assoc, ← Subgroup.mem_center_iff.mp hx y, inv_mul_cancel_left]
/-- Right group commutator $[x, y] = x^{-1} y^{-1} x y = x^{-1} x^y$. -/
def rcomm (x y : G) : G := x⁻¹ * y⁻¹ * x * y
/-- Definitional unfolding of the right commutator `rcomm`. -/
theorem rcomm_def (x y : G) : rcomm x y = x⁻¹ * y⁻¹ * x * y := rfl
/-- Right commutator expressed via right conjugation: $[x, y] = x^{-1} x^y$. -/
theorem rcomm_eq_inv_mul_rconj (x y : G) : rcomm x y = x⁻¹ * rconj x y := by
  simp [rcomm_def, rconj_def, mul_assoc]
/-- Rearranged right commutator identity $x [x, y] = x^y$. -/
theorem mul_rcomm (x y : G) : x * rcomm x y = rconj x y := by simp [rcomm_def, rconj_def, mul_assoc]
@[simp] theorem rcomm_self (x : G) : rcomm x x = 1 := by rw [rcomm_def]; group
@[simp] theorem rcomm_one_left (y : G) : rcomm (1 : G) y = 1 := by simp [rcomm_def]
@[simp] theorem rcomm_one_right (x : G) : rcomm x (1 : G) = 1 := by simp [rcomm_def]
@[simp] theorem rconj_rcomm (x y z : G) : rconj (rcomm x y) z = rcomm (rconj x z) (rconj y z) := by
  simp [rcomm_def, rconj_def, mul_assoc]
@[simp] theorem map_rcomm [FunLike F G H] [MonoidHomClass F G H] (f : F) (x y : G) :
    f (rcomm x y) = rcomm (f x) (f y) := by simp [rcomm_def]
/-- Inverting a right commutator swaps its arguments. -/
theorem rcomm_inv (x y : G) : (rcomm x y)⁻¹ = rcomm y x := by rw [rcomm_def, rcomm_def]; group
/-- Right-multiplicative commutator expansion $[x, y z] = [x, z] [x, y]^z$. -/
theorem rcomm_mul_right (x y z : G) : rcomm x (y * z) = rcomm x z * rconj (rcomm x y) z := by
  simp [rcomm_def, rconj_def, mul_assoc]
/-- Left-multiplicative commutator expansion $[x y, z] = [x, z]^y [y, z]$. -/
theorem rcomm_mul_left (x y z : G) : rcomm (x * y) z = rconj (rcomm x z) y * rcomm y z := by
  simp [rcomm_def, rconj_def, mul_assoc]
/-- Comparison between the right commutator `rcomm x y` and Mathlib's `⁅x⁻¹, y⁻¹⁆`. -/
theorem rcomm_eq_commutatorElement (x y : G) : rcomm x y = ⁅x⁻¹, y⁻¹⁆ := by
  simp [rcomm_def, commutatorElement_def, mul_assoc]
/-- Every right commutator belongs to the derived subgroup `_root_.commutator G`. -/
theorem rcomm_mem_commutator (x y : G) : rcomm x y ∈ _root_.commutator G :=
  rcomm_eq_commutatorElement x y ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top y⁻¹)
variable (G) in
/-- The subgroup generated by all right commutators equals `_root_.commutator G`. -/
theorem closure_rcomm_eq_commutator :
    Subgroup.closure {c : G | ∃ x y : G, rcomm x y = c} = _root_.commutator G := by
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩; exact rcomm_mem_commutator x y
  · rw [_root_.commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
    exact Subgroup.subset_closure ⟨x⁻¹, y⁻¹, by simp [rcomm_eq_commutatorElement]⟩
end RightCalculus

/-! ### 2. Biderivations, Non-Abelian Tensor Square, and Non-Abelian Exterior Square -/

section Biderivation
variable {G L M : Type*} [Group G] [Group L] [Group M]
/-- Right biderivation $f(a a_1, b) = f(a^{a_1}, b^{a_1}) f(a_1, b)$,
$f(a, b b_1) = f(a, b_1) f(a^{b_1}, b^{b_1})$. -/
def IsRightBiderivation (f : G → G → L) : Prop :=
  (∀ a a₁ b : G, f (a * a₁) b = f (rconj a a₁) (rconj b a₁) * f a₁ b) ∧
    (∀ a b b₁ : G, f a (b * b₁) = f a b₁ * f (rconj a b₁) (rconj b b₁))
theorem isRightBiderivation_iff {f : G → G → L} : IsRightBiderivation f ↔
    (∀ a a₁ b : G, f (a * a₁) b = f (rconj a a₁) (rconj b a₁) * f a₁ b) ∧
      (∀ a b b₁ : G, f a (b * b₁) = f a b₁ * f (rconj a b₁) (rconj b b₁)) := Iff.rfl
/-- Every right biderivation sends `1` in its first argument to `1`. -/
theorem IsRightBiderivation.map_one_left {f : G → G → L} (hf : IsRightBiderivation f) (b : G) :
    f 1 b = 1 := by simpa using (hf.1 1 1 b).symm
/-- Every right biderivation sends `1` in its second argument to `1`. -/
theorem IsRightBiderivation.map_one_right {f : G → G → L} (hf : IsRightBiderivation f) (a : G) :
    f a 1 = 1 := by simpa using (hf.2 a 1 1).symm
/-- Post-composing a right biderivation with a group homomorphism yields a right biderivation. -/
theorem IsRightBiderivation.comp_monoidHom {f : G → G → L} (hf : IsRightBiderivation f)
    (φ : L →* M) : IsRightBiderivation (fun a b ↦ φ (f a b)) :=
  ⟨fun a a₁ b ↦ by dsimp only; rw [hf.1, map_mul], fun a b b₁ ↦ by dsimp only; rw [hf.2, map_mul]⟩
private lemma IsRightBiderivation.comp_rconj {f : G → G → L} (hf : IsRightBiderivation f)
    (x : G) : IsRightBiderivation (fun u v ↦ f (rconj u x) (rconj v x)) :=
  ⟨fun a a₁ b ↦ by dsimp only; rw [rconj_mul_left, hf.1, rconj_rconj_rconj, rconj_rconj_rconj],
   fun a b b₁ ↦ by dsimp only; rw [rconj_mul_left, hf.2, rconj_rconj_rconj, rconj_rconj_rconj]⟩
variable (G) in
/-- The right commutator `rcomm` on any group is a right biderivation into the group itself. -/
theorem isRightBiderivation_rcomm : IsRightBiderivation (rcomm (G := G)) :=
  ⟨fun a a₁ b ↦ by rw [rcomm_mul_left, rconj_rcomm],
   fun a b b₁ ↦ by rw [rcomm_mul_right, rconj_rcomm]⟩
end Biderivation

/-- Defining relators of the Brown–Loday non-abelian tensor square $G \otimes G$. -/
def nonabelianTensorRelSet (G : Type*) [Group G] : Set (FreeGroup (G × G)) :=
  {w | (∃ a a₁ b : G, w = FreeGroup.of (a * a₁, b) *
          (FreeGroup.of (rconj a a₁, rconj b a₁) * FreeGroup.of (a₁, b))⁻¹) ∨
       (∃ a b b₁ : G, w = FreeGroup.of (a, b * b₁) *
          (FreeGroup.of (a, b₁) * FreeGroup.of (rconj a b₁, rconj b b₁))⁻¹)}
/-- Normal closure of `nonabelianTensorRelSet G` in $\mathrm{FreeGroup}(G \times G)$. -/
def nonabelianTensorRelSubgroup (G : Type*) [Group G] : Subgroup (FreeGroup (G × G)) :=
  Subgroup.normalClosure (nonabelianTensorRelSet G)
/-- `nonabelianTensorRelSubgroup G` is normal in $\mathrm{FreeGroup}(G \times G)$. -/
instance instNormalNonabelianTensorRelSubgroup {G : Type*} [Group G] :
    (nonabelianTensorRelSubgroup G).Normal := Subgroup.normalClosure_normal
/-- The Brown–Loday non-abelian tensor square $G \otimes G$ of a group $G$. -/
def NonabelianTensorSquare (G : Type*) [Group G] : Type _ :=
  FreeGroup (G × G) ⧸ nonabelianTensorRelSubgroup G
deriving Group

namespace NonabelianTensorSquare
variable {G L : Type*} [Group G] [Group L]
/-- Canonical quotient homomorphism $\mathrm{FreeGroup}(G \times G) \to_* G \otimes G$. -/
def mkHom : FreeGroup (G × G) →* NonabelianTensorSquare G :=
  QuotientGroup.mk' (nonabelianTensorRelSubgroup G)
/-- Canonical tensor generator $g \otimes h$ in `NonabelianTensorSquare G`. -/
def tmul (g h : G) : NonabelianTensorSquare G :=
  QuotientGroup.mk (s := nonabelianTensorRelSubgroup G) (FreeGroup.of (g, h))
@[simp] theorem mkHom_of (g h : G) : mkHom (FreeGroup.of (g, h)) = tmul g h := rfl
/-- Left biderivation relation $(a a_1) \otimes b = (a^{a_1} \otimes b^{a_1})(a_1 \otimes b)$. -/
theorem tmul_mul_left (a a₁ b : G) :
    tmul (a * a₁) b = tmul (rconj a a₁) (rconj b a₁) * tmul a₁ b := by
  apply mul_inv_eq_one.mp; rw [← mkHom_of, ← mkHom_of, ← mkHom_of, ← map_mul, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨a, a₁, b, rfl⟩))
/-- Right biderivation relation $a \otimes (b b_1) = (a \otimes b_1)(a^{b_1} \otimes b^{b_1})$. -/
theorem tmul_mul_right (a b b₁ : G) :
    tmul a (b * b₁) = tmul a b₁ * tmul (rconj a b₁) (rconj b b₁) := by
  apply mul_inv_eq_one.mp; rw [← mkHom_of, ← mkHom_of, ← mkHom_of, ← map_mul, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨a, b, b₁, rfl⟩))
variable (G) in
/-- The canonical pairing `tmul` is a right biderivation. -/
theorem isRightBiderivation_tmul : IsRightBiderivation (tmul (G := G)) :=
  ⟨tmul_mul_left, tmul_mul_right⟩
@[simp] theorem tmul_one_left (b : G) : tmul (1 : G) b = 1 :=
  (isRightBiderivation_tmul G).map_one_left b
@[simp] theorem tmul_one_right (a : G) : tmul a (1 : G) = 1 :=
  (isRightBiderivation_tmul G).map_one_right a
/-- Inverse identity $(a^{-1} \otimes b^{a})^{-1} = a \otimes b$ in $G \otimes G$. -/
theorem inv_tmul_inv_left_rconj (a b : G) : (tmul a⁻¹ (rconj b a))⁻¹ = tmul a b := by
  have h := tmul_mul_left a⁻¹ a b
  rw [inv_mul_cancel, tmul_one_left, rconj_inv_left, rconj_self] at h
  exact inv_eq_of_mul_eq_one_right h.symm
/-- Universal group homomorphism $(G \otimes G) \to_* L$ for a right biderivation $f$. -/
def lift (f : G → G → L) (hf : IsRightBiderivation f) : NonabelianTensorSquare G →* L :=
  QuotientGroup.lift (nonabelianTensorRelSubgroup G) (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2))
    (fun _ hx ↦ Subgroup.normalClosure_le_normal
      (by rintro _ (⟨a, a₁, b, rfl⟩ | ⟨a, b, b₁, rfl⟩) <;> simp [MonoidHom.mem_ker, hf.1, hf.2]) hx)
@[simp] theorem lift_tmul (f : G → G → L) (hf : IsRightBiderivation f) (g h : G) :
    lift f hf (tmul g h) = f g h := FreeGroup.lift_apply_of
@[ext] theorem hom_ext {φ₁ φ₂ : NonabelianTensorSquare G →* L}
    (h : ∀ g h : G, φ₁ (tmul g h) = φ₂ (tmul g h)) : φ₁ = φ₂ := by
  ext x; refine QuotientGroup.induction_on x fun z ↦
    DFunLike.congr_fun (FreeGroup.ext_hom (φ₁.comp mkHom) (φ₂.comp mkHom) fun p ↦ h p.1 p.2) z
/-- Universal property of $G \otimes G$: right biderivations factor uniquely through `tmul`. -/
theorem existsUnique_monoidHom_tmul (f : G → G → L) (hf : IsRightBiderivation f) :
    ∃! φ : NonabelianTensorSquare G →* L, ∀ g h : G, φ (tmul g h) = f g h :=
  ⟨lift f hf, lift_tmul f hf, fun _ hφ ↦ hom_ext fun g h ↦ by rw [hφ, lift_tmul]⟩
/-- Commutator homomorphism $\kappa : G \otimes G \to_* G$, $g \otimes h \mapsto [g, h]$. -/
def commHom : NonabelianTensorSquare G →* G := lift rcomm (isRightBiderivation_rcomm G)
@[simp] theorem commHom_tmul (g h : G) : commHom (tmul g h) = rcomm g h := lift_tmul _ _ g h
/-- Endomorphism of $G \otimes G$ induced by simultaneous right conjugation by $x \in G$. -/
def conjEnd (x : G) : NonabelianTensorSquare G →* NonabelianTensorSquare G :=
  lift (fun u v ↦ tmul (rconj u x) (rconj v x)) (by exact (isRightBiderivation_tmul G).comp_rconj x)
@[simp] theorem conjEnd_tmul (x u v : G) : conjEnd x (tmul u v) = tmul (rconj u x) (rconj v x) :=
  lift_tmul _ _ u v
private lemma conjEnd_comp (x y : G) : (conjEnd y).comp (conjEnd x) = conjEnd (x * y) := by
  ext u v; simp
private lemma conjEnd_one : conjEnd (1 : G) = MonoidHom.id (NonabelianTensorSquare G) := by
  ext u v; simp
/-- Left diagonal conjugation action $G \to_* \mathrm{MulAut}(G \otimes G)$ on $G \otimes G$. -/
def conjAut : G →* MulAut (NonabelianTensorSquare G) where
  toFun g :=
    { toFun := conjEnd g⁻¹, invFun := conjEnd g, map_mul' := map_mul (conjEnd g⁻¹),
      left_inv := fun t ↦ DFunLike.congr_fun (by rw [conjEnd_comp, inv_mul_cancel, conjEnd_one] :
        (conjEnd g).comp (conjEnd g⁻¹) = MonoidHom.id _) t,
      right_inv := fun t ↦ DFunLike.congr_fun (by rw [conjEnd_comp, mul_inv_cancel, conjEnd_one] :
        (conjEnd g⁻¹).comp (conjEnd g) = MonoidHom.id _) t }
  map_one' := by
    ext t; change conjEnd (1 : G)⁻¹ t = t; rw [inv_one]; exact DFunLike.congr_fun conjEnd_one t
  map_mul' x y := by
    ext t; change conjEnd (x * y)⁻¹ t = conjEnd x⁻¹ (conjEnd y⁻¹ t)
    rw [mul_inv_rev, ← DFunLike.congr_fun (conjEnd_comp y⁻¹ x⁻¹) t]; rfl
@[simp] theorem conjAut_tmul (g u v : G) :
    conjAut g (tmul u v) = tmul (rconj u g⁻¹) (rconj v g⁻¹) := conjEnd_tmul g⁻¹ u v
@[simp] theorem conjAut_symm_tmul (g u v : G) :
    (conjAut g).symm (tmul u v) = tmul (rconj u g) (rconj v g) := conjEnd_tmul g u v
/-- Right diagonal conjugation on `tmul u v` via `conjAut g⁻¹`. -/
theorem conjAut_inv_tmul (g u v : G) : conjAut g⁻¹ (tmul u v) = tmul (rconj u g) (rconj v g) := by
  simp
/-- Peiffer identity $(u \otimes v)^{a \otimes b} = u^{[a, b]} \otimes v^{[a, b]}$. -/
theorem rconj_tmul (u v a b : G) :
    rconj (tmul u v) (tmul a b) = tmul (rconj u (rcomm a b)) (rconj v (rcomm a b)) := by
  let x := rconj u (b * a)⁻¹; let y := rconj v (b * a)⁻¹
  have hL : tmul (x * a) (y * b) = tmul (rconj x a) (rconj b a) *
      (tmul (rconj x (b * a)) (rconj y (b * a)) * tmul a b) * tmul (rconj a b) (rconj y b) := by
    rw [tmul_mul_left, rconj_mul_left, tmul_mul_right (rconj x a), tmul_mul_right a y b]
    simp only [rconj_rconj, show a * rconj b a = b * a by rw [rconj_def]; group, mul_assoc]
  have hR : tmul (x * a) (y * b) = tmul (rconj x a) (rconj b a) *
      (tmul a b * tmul (rconj x (a * b)) (rconj y (a * b))) * tmul (rconj a b) (rconj y b) := by
    rw [tmul_mul_right, rconj_mul_left, tmul_mul_left x a b, tmul_mul_left (rconj x b)]
    simp only [rconj_rconj, show b * rconj a b = a * b by rw [rconj_def]; group, mul_assoc]
  have hmid := mul_left_cancel (mul_right_cancel (hL.symm.trans hR))
  have hc : (b * a)⁻¹ * (a * b) = rcomm a b := by simp [rcomm_def, mul_assoc]
  rw [show rconj x (b * a) = u by simp [x], show rconj y (b * a) = v by simp [y],
    show rconj x (a * b) = rconj u (rcomm a b) by simp only [x, rconj_rconj, hc],
    show rconj y (a * b) = rconj v (rcomm a b) by simp only [y, rconj_rconj, hc]] at hmid
  rw [rconj_def, mul_assoc, hmid, inv_mul_cancel_left]
/-- Left conjugation `t * s * t⁻¹` in $G \otimes G$ agrees with `conjAut (commHom t) s`. -/
theorem mul_conj_eq_conjAut_commHom (t s : NonabelianTensorSquare G) :
    t * s * t⁻¹ = conjAut (commHom t) s := by
  suffices hhom : MulAut.conj = conjAut.comp (commHom (G := G)) from
    DFunLike.congr_fun (DFunLike.congr_fun hhom t) s
  ext a b : 1; apply MulEquiv.symm_bijective.injective; apply MulEquiv.toMonoidHom_injective
  ext u v; simp only [MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply, commHom_tmul,
    MulAut.conj_symm_apply, conjAut_symm_tmul]; rw [← rconj_def, rconj_tmul]
end NonabelianTensorSquare

/-- Normal subgroup of `NonabelianTensorSquare G` generated by diagonal tensors $g \otimes g$. -/
def exteriorDiagSubgroup (G : Type*) [Group G] : Subgroup (NonabelianTensorSquare G) :=
  Subgroup.normalClosure {t | ∃ g : G, NonabelianTensorSquare.tmul g g = t}
/-- `exteriorDiagSubgroup G` is normal in `NonabelianTensorSquare G`. -/
instance instNormalExteriorDiagSubgroup {G : Type*} [Group G] :
    (exteriorDiagSubgroup G).Normal := Subgroup.normalClosure_normal
/-- The Miller–Brown–Loday non-abelian exterior square $G \wedge G$. -/
def NonabelianExteriorSquare (G : Type*) [Group G] : Type _ :=
  NonabelianTensorSquare G ⧸ exteriorDiagSubgroup G
deriving Group

namespace NonabelianExteriorSquare
variable {G L : Type*} [Group G] [Group L]
/-- Canonical quotient homomorphism $G \otimes G \to_* G \wedge G$. -/
def mk : NonabelianTensorSquare G →* NonabelianExteriorSquare G :=
  QuotientGroup.mk' (exteriorDiagSubgroup G)
variable (G) in
/-- `mk : NonabelianTensorSquare G →* NonabelianExteriorSquare G` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (G := G)) :=
  QuotientGroup.mk'_surjective (exteriorDiagSubgroup G)
/-- Exterior product generator $g \wedge h$ in `NonabelianExteriorSquare G`. -/
def wmul (g h : G) : NonabelianExteriorSquare G := mk (NonabelianTensorSquare.tmul g h)
@[simp] theorem mk_tmul (g h : G) : mk (NonabelianTensorSquare.tmul g h) = wmul g h := rfl
@[simp] theorem wmul_self (g : G) : wmul g g = 1 :=
  (QuotientGroup.eq_one_iff (NonabelianTensorSquare.tmul g g)).mpr
    (Subgroup.subset_normalClosure ⟨g, rfl⟩)
theorem wmul_mul_left (a a₁ b : G) :
    wmul (a * a₁) b = wmul (rconj a a₁) (rconj b a₁) * wmul a₁ b := by
  simpa only [mk_tmul, map_mul] using congr_arg mk (NonabelianTensorSquare.tmul_mul_left a a₁ b)
theorem wmul_mul_right (a b b₁ : G) :
    wmul a (b * b₁) = wmul a b₁ * wmul (rconj a b₁) (rconj b b₁) := by
  simpa only [mk_tmul, map_mul] using congr_arg mk (NonabelianTensorSquare.tmul_mul_right a b b₁)
variable (G) in
/-- The exterior pairing `wmul` is a right biderivation. -/
theorem isRightBiderivation_wmul : IsRightBiderivation (wmul (G := G)) :=
  ⟨wmul_mul_left, wmul_mul_right⟩
@[simp] theorem wmul_one_left (b : G) : wmul (1 : G) b = 1 :=
  (isRightBiderivation_wmul G).map_one_left b
@[simp] theorem wmul_one_right (a : G) : wmul a (1 : G) = 1 :=
  (isRightBiderivation_wmul G).map_one_right a
/-- Skew-symmetry $(g \wedge h)^{-1} = h \wedge g$ in $G \wedge G$. -/
theorem wmul_swap (g h : G) : (wmul g h)⁻¹ = wmul h g := by
  let a := rconj g h⁻¹; have hah : rconj a h = g := by simp [a]
  have h1 : wmul (a * h) (a * h) = wmul g h * wmul h g := by
    rw [wmul_mul_left a h (a * h), rconj_mul_left, hah, rconj_self, wmul_mul_right g g h,
      wmul_self, mul_one, wmul_mul_right h a h, wmul_self, one_mul, rconj_self, hah]
  rw [wmul_self] at h1; exact inv_eq_of_mul_eq_one_right h1.symm
/-- Universal group homomorphism $(G \wedge G) \to_* L$ for an alternating right biderivation. -/
def lift (f : G → G → L) (hf : IsRightBiderivation f) (halt : ∀ g : G, f g g = 1) :
    NonabelianExteriorSquare G →* L :=
  QuotientGroup.lift (exteriorDiagSubgroup G) (NonabelianTensorSquare.lift f hf)
    (fun _ hx ↦ Subgroup.normalClosure_le_normal
      (by rintro _ ⟨g, rfl⟩; simp [MonoidHom.mem_ker, halt g]) hx)
@[simp] theorem lift_wmul (f : G → G → L) (hf : IsRightBiderivation f) (halt : ∀ g : G, f g g = 1)
    (g h : G) : lift f hf halt (wmul g h) = f g h := NonabelianTensorSquare.lift_tmul f hf g h
@[ext] theorem hom_ext {φ₁ φ₂ : NonabelianExteriorSquare G →* L}
    (h : ∀ g h : G, φ₁ (wmul g h) = φ₂ (wmul g h)) : φ₁ = φ₂ := by
  have hcomp : φ₁.comp mk = φ₂.comp mk := NonabelianTensorSquare.hom_ext h
  ext x; obtain ⟨t, rfl⟩ := mk_surjective G x; exact DFunLike.congr_fun hcomp t
/-- Commutator homomorphism $\kappa' : G \wedge G \to_* G$, $g \wedge h \mapsto [g, h]$. -/
def commHom : NonabelianExteriorSquare G →* G := lift rcomm (isRightBiderivation_rcomm G) rcomm_self
@[simp] theorem commHom_wmul (g h : G) : commHom (wmul g h) = rcomm g h := lift_wmul _ _ _ g h
@[simp] theorem commHom_mk (t : NonabelianTensorSquare G) :
    commHom (mk t) = NonabelianTensorSquare.commHom t :=
  DFunLike.congr_fun (NonabelianTensorSquare.hom_ext (L := G)
    (φ₁ := commHom.comp mk) (φ₂ := NonabelianTensorSquare.commHom) fun u v ↦ by simp) t
/-- Endomorphism of $G \wedge G$ induced by simultaneous right conjugation by $x \in G$. -/
def conjEnd (x : G) : NonabelianExteriorSquare G →* NonabelianExteriorSquare G :=
  lift (fun u v ↦ wmul (rconj u x) (rconj v x)) (by exact (isRightBiderivation_wmul G).comp_rconj x)
    (fun g ↦ wmul_self (rconj g x))
@[simp] theorem conjEnd_wmul (x u v : G) : conjEnd x (wmul u v) = wmul (rconj u x) (rconj v x) :=
  lift_wmul _ _ _ u v
private lemma conjEnd_comp (x y : G) : (conjEnd y).comp (conjEnd x) = conjEnd (x * y) := by
  ext u v; simp
private lemma conjEnd_one : conjEnd (1 : G) = MonoidHom.id (NonabelianExteriorSquare G) := by
  ext u v; simp
/-- Left diagonal conjugation action $G \to_* \mathrm{MulAut}(G \wedge G)$ on $G \wedge G$. -/
def conjAut : G →* MulAut (NonabelianExteriorSquare G) where
  toFun g :=
    { toFun := conjEnd g⁻¹, invFun := conjEnd g, map_mul' := map_mul (conjEnd g⁻¹),
      left_inv := fun t ↦ DFunLike.congr_fun (by rw [conjEnd_comp, inv_mul_cancel, conjEnd_one] :
        (conjEnd g).comp (conjEnd g⁻¹) = MonoidHom.id _) t,
      right_inv := fun t ↦ DFunLike.congr_fun (by rw [conjEnd_comp, mul_inv_cancel, conjEnd_one] :
        (conjEnd g⁻¹).comp (conjEnd g) = MonoidHom.id _) t }
  map_one' := by
    ext t; change conjEnd (1 : G)⁻¹ t = t; rw [inv_one]; exact DFunLike.congr_fun conjEnd_one t
  map_mul' x y := by
    ext t; change conjEnd (x * y)⁻¹ t = conjEnd x⁻¹ (conjEnd y⁻¹ t)
    rw [mul_inv_rev, ← DFunLike.congr_fun (conjEnd_comp y⁻¹ x⁻¹) t]; rfl
@[simp] theorem conjAut_wmul (g u v : G) :
    conjAut g (wmul u v) = wmul (rconj u g⁻¹) (rconj v g⁻¹) := conjEnd_wmul g⁻¹ u v
@[simp] theorem conjAut_symm_wmul (g u v : G) :
    (conjAut g).symm (wmul u v) = wmul (rconj u g) (rconj v g) := conjEnd_wmul g u v
@[simp] theorem mk_conjAut (g : G) (t : NonabelianTensorSquare G) :
    mk (NonabelianTensorSquare.conjAut g t) = conjAut g (mk t) :=
  DFunLike.congr_fun (NonabelianTensorSquare.hom_ext (L := NonabelianExteriorSquare G)
    (φ₁ := mk.comp (NonabelianTensorSquare.conjAut g).toMonoidHom)
    (φ₂ := (conjAut g).toMonoidHom.comp mk) fun u v ↦ by simp) t
/-- Peiffer identity $(u \wedge v)^{a \wedge b} = u^{[a, b]} \wedge v^{[a, b]}$ in $G \wedge G$. -/
theorem rconj_wmul (u v a b : G) :
    rconj (wmul u v) (wmul a b) = wmul (rconj u (rcomm a b)) (rconj v (rcomm a b)) := by
  simpa only [mk_tmul, map_rconj] using congr_arg mk (NonabelianTensorSquare.rconj_tmul u v a b)
/-- Left conjugation `t * s * t⁻¹` in $G \wedge G$ agrees with `conjAut (commHom t) s`. -/
theorem mul_conj_eq_conjAut_commHom (t s : NonabelianExteriorSquare G) :
    t * s * t⁻¹ = conjAut (commHom t) s := by
  obtain ⟨t₀, rfl⟩ := mk_surjective G t; obtain ⟨s₀, rfl⟩ := mk_surjective G s
  rw [← map_inv, ← map_mul, ← map_mul, NonabelianTensorSquare.mul_conj_eq_conjAut_commHom,
    mk_conjAut, commHom_mk]
end NonabelianExteriorSquare

/-! ### 3. Rocco's Group $\nu(G)$ and Its Canonical Sections -/

/-- Defining relators of Rocco's group $\nu(G)$ in $\mathrm{FreeGroup}(G \oplus G)$. -/
def nuGroupRelSet (G : Type*) [Group G] : Set (FreeGroup (G ⊕ G)) :=
  {w | (∃ g₁ g₂ : G, w = FreeGroup.of (.inl (g₁ * g₂)) *
          (FreeGroup.of (.inl g₁) * FreeGroup.of (.inl g₂))⁻¹) ∨
       (∃ g₁ g₂ : G, w = FreeGroup.of (.inr (g₁ * g₂)) *
          (FreeGroup.of (.inr g₁) * FreeGroup.of (.inr g₂))⁻¹) ∨
       (∃ g₁ g₂ g₃ : G, w = rconj (rcomm (FreeGroup.of (.inl g₁)) (FreeGroup.of (.inr g₂)))
          (FreeGroup.of (.inl g₃)) *
          (rcomm (FreeGroup.of (.inl (rconj g₁ g₃))) (FreeGroup.of (.inr (rconj g₂ g₃))))⁻¹) ∨
       (∃ g₁ g₂ g₃ : G, w = rconj (rcomm (FreeGroup.of (.inl g₁)) (FreeGroup.of (.inr g₂)))
          (FreeGroup.of (.inr g₃)) *
          (rcomm (FreeGroup.of (.inl (rconj g₁ g₃))) (FreeGroup.of (.inr (rconj g₂ g₃))))⁻¹)}
/-- Normal closure of `nuGroupRelSet G` in $\mathrm{FreeGroup}(G \oplus G)$. -/
def nuGroupRelSubgroup (G : Type*) [Group G] : Subgroup (FreeGroup (G ⊕ G)) :=
  Subgroup.normalClosure (nuGroupRelSet G)
/-- `nuGroupRelSubgroup G` is normal in $\mathrm{FreeGroup}(G \oplus G)$. -/
instance instNormalNuGroupRelSubgroup {G : Type*} [Group G] :
    (nuGroupRelSubgroup G).Normal := Subgroup.normalClosure_normal
/-- Rocco's group $\nu(G) = \langle G \cup G^\varphi \mid [g_1, g_2^\varphi]^{g_3} =
[g_1^{g_3}, (g_2^{g_3})^\varphi] = [g_1, g_2^\varphi]^{g_3^\varphi} \rangle$. -/
def NuGroup (G : Type*) [Group G] : Type _ := FreeGroup (G ⊕ G) ⧸ nuGroupRelSubgroup G
deriving Group

namespace NuGroup
variable {G H : Type*} [Group G] [Group H]
/-- Canonical quotient homomorphism $\mathrm{FreeGroup}(G \oplus G) \to_* \nu(G)$. -/
def mkHom : FreeGroup (G ⊕ G) →* NuGroup G := QuotientGroup.mk' (nuGroupRelSubgroup G)
private lemma mk_inl_mul (g₁ g₂ : G) : mkHom (FreeGroup.of (.inl (g₁ * g₂))) =
    mkHom (FreeGroup.of (.inl g₁)) * mkHom (FreeGroup.of (.inl g₂)) := by
  apply mul_inv_eq_one.mp; rw [← map_mul, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨g₁, g₂, rfl⟩))
private lemma mk_inr_mul (g₁ g₂ : G) : mkHom (FreeGroup.of (.inr (g₁ * g₂))) =
    mkHom (FreeGroup.of (.inr g₁)) * mkHom (FreeGroup.of (.inr g₂)) := by
  apply mul_inv_eq_one.mp; rw [← map_mul, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr (Or.inl ⟨g₁, g₂, rfl⟩)))
/-- Canonical embedding $G \to_* \nu(G)$ onto the first copy $G \subseteq \nu(G)$. -/
def inlHom : G →* NuGroup G where
  toFun g := mkHom (FreeGroup.of (.inl g))
  map_one' := by
    have h := mk_inl_mul (1 : G) 1; rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  map_mul' := by exact mk_inl_mul
/-- Canonical embedding $G \to_* \nu(G)$ onto the isomorphic copy $G^\varphi \subseteq \nu(G)$. -/
def inrHom : G →* NuGroup G where
  toFun g := mkHom (FreeGroup.of (.inr g))
  map_one' := by
    have h := mk_inr_mul (1 : G) 1; rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  map_mul' := by exact mk_inr_mul
@[simp] theorem mkHom_of_inl (g : G) : mkHom (FreeGroup.of (.inl g)) = inlHom g := rfl
@[simp] theorem mkHom_of_inr (g : G) : mkHom (FreeGroup.of (.inr g)) = inrHom g := rfl
/-- Universal homomorphism $\nu(G) \to_* H$ from $f_1, f_2 : G \to_* H$ satisfying Rocco's laws. -/
def lift (f₁ f₂ : G →* H)
    (h₁ : ∀ g₁ g₂ g₃ : G,
      rconj (rcomm (f₁ g₁) (f₂ g₂)) (f₁ g₃) = rcomm (f₁ (rconj g₁ g₃)) (f₂ (rconj g₂ g₃)))
    (h₂ : ∀ g₁ g₂ g₃ : G,
      rconj (rcomm (f₁ g₁) (f₂ g₂)) (f₂ g₃) = rcomm (f₁ (rconj g₁ g₃)) (f₂ (rconj g₂ g₃))) :
    NuGroup G →* H :=
  QuotientGroup.lift (nuGroupRelSubgroup G) (FreeGroup.lift (Sum.elim f₁ f₂))
    (fun _ hx ↦ Subgroup.normalClosure_le_normal (fun _ hr ↦ by
      rcases hr with ⟨g₁, g₂, rfl⟩ | ⟨g₁, g₂, rfl⟩ | ⟨g₁, g₂, g₃, rfl⟩ | ⟨g₁, g₂, g₃, rfl⟩
      · simp [MonoidHom.mem_ker]
      · simp [MonoidHom.mem_ker]
      · change FreeGroup.lift (Sum.elim f₁ f₂) _ = 1
        simp only [map_mul, map_inv, map_rconj, map_rcomm, FreeGroup.lift_apply_of, Sum.elim_inl,
          Sum.elim_inr, h₁ g₁ g₂ g₃, mul_inv_cancel]
      · change FreeGroup.lift (Sum.elim f₁ f₂) _ = 1
        simp only [map_mul, map_inv, map_rconj, map_rcomm, FreeGroup.lift_apply_of, Sum.elim_inl,
          Sum.elim_inr, h₂ g₁ g₂ g₃, mul_inv_cancel]) hx)
@[simp] theorem lift_inlHom (f₁ f₂ : G →* H) (h₁ h₂) (g : G) :
    lift f₁ f₂ h₁ h₂ (inlHom g) = f₁ g := by
  change FreeGroup.lift (Sum.elim f₁ f₂) (FreeGroup.of (.inl g)) = f₁ g; simp
@[simp] theorem lift_inrHom (f₁ f₂ : G →* H) (h₁ h₂) (g : G) :
    lift f₁ f₂ h₁ h₂ (inrHom g) = f₂ g := by
  change FreeGroup.lift (Sum.elim f₁ f₂) (FreeGroup.of (.inr g)) = f₂ g; simp
@[ext] theorem hom_ext {φ₁ φ₂ : NuGroup G →* H} (h₁ : ∀ g : G, φ₁ (inlHom g) = φ₂ (inlHom g))
    (h₂ : ∀ g : G, φ₁ (inrHom g) = φ₂ (inrHom g)) : φ₁ = φ₂ := by
  ext x; refine QuotientGroup.induction_on x fun z ↦ DFunLike.congr_fun
    (FreeGroup.ext_hom (φ₁.comp mkHom) (φ₂.comp mkHom) fun s ↦ Sum.casesOn s h₁ h₂) z
end NuGroup

section NuCommAndSections
variable {G : Type*} [Group G]
private lemma nuGroup_forall_mem {P : Subgroup (NuGroup G)}
    (h₁ : ∀ g : G, NuGroup.inlHom g ∈ P) (h₂ : ∀ g : G, NuGroup.inrHom g ∈ P)
    (w : NuGroup G) : w ∈ P := by
  refine QuotientGroup.induction_on w fun z ↦ ?_; change NuGroup.mkHom z ∈ P
  exact FreeGroup.induction_on z (by rw [map_one]; exact P.one_mem) (fun s ↦ Sum.casesOn s h₁ h₂)
    (fun _ ih ↦ by rw [map_inv]; exact P.inv_mem ih)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact P.mul_mem ih₁ ih₂)
private lemma nuGroup_mem_center_of_rconj {z : NuGroup G}
    (h₁ : ∀ g : G, rconj z (NuGroup.inlHom g) = z)
    (h₂ : ∀ g : G, rconj z (NuGroup.inrHom g) = z) : z ∈ Subgroup.center (NuGroup G) := by
  rw [Subgroup.mem_center_iff]
  let P : Subgroup (NuGroup G) :=
    { carrier := {w | w * z = z * w}, one_mem' := by simp,
      mul_mem' := fun {a b} (ha : a * z = z * a) (hb : b * z = z * b) ↦ by
        change (a * b) * z = z * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc],
      inv_mem' := fun {a} (ha : a * z = z * a) ↦ by
        change a⁻¹ * z = z * a⁻¹
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_inv_cancel_right] }
  refine nuGroup_forall_mem (P := P) (fun g ↦ ?_) (fun g ↦ ?_)
  · have hc := h₁ g; rw [rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at hc; exact hc.symm
  · have hc := h₂ g; rw [rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at hc; exact hc.symm
/-- Mixed right commutator $[g, h^\varphi] = g^{-1} (h^\varphi)^{-1} g h^\varphi$ in `NuGroup G`. -/
def nuComm (g h : G) : NuGroup G := rcomm (NuGroup.inlHom g) (NuGroup.inrHom h)
/-- Definitional unfolding of `nuComm`. -/
theorem nuComm_def (g h : G) : nuComm g h = rcomm (NuGroup.inlHom g) (NuGroup.inrHom h) := rfl
@[simp] theorem rconj_nuComm_inl (g₁ g₂ g₃ : G) :
    rconj (nuComm g₁ g₂) (NuGroup.inlHom g₃) = nuComm (rconj g₁ g₃) (rconj g₂ g₃) :=
  mul_inv_eq_one.mp ((QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr (Or.inr (Or.inl ⟨g₁, g₂, g₃, rfl⟩)))))
@[simp] theorem rconj_nuComm_inr (g₁ g₂ g₃ : G) :
    rconj (nuComm g₁ g₂) (NuGroup.inrHom g₃) = nuComm (rconj g₁ g₃) (rconj g₂ g₃) :=
  mul_inv_eq_one.mp ((QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr (Or.inr (Or.inr ⟨g₁, g₂, g₃, rfl⟩)))))
/-- Left biderivation $[a a_1, b^\varphi] = [a^{a_1}, (b^{a_1})^\varphi] [a_1, b^\varphi]$. -/
theorem nuComm_mul_left (a a₁ b : G) :
    nuComm (a * a₁) b = nuComm (rconj a a₁) (rconj b a₁) * nuComm a₁ b := by
  rw [nuComm_def, map_mul, rcomm_mul_left, ← nuComm_def, rconj_nuComm_inl, ← nuComm_def]
/-- Right biderivation $[a, (b b_1)^\varphi] = [a, b_1^\varphi] [a^{b_1}, (b^{b_1})^\varphi]$. -/
theorem nuComm_mul_right (a b b₁ : G) :
    nuComm a (b * b₁) = nuComm a b₁ * nuComm (rconj a b₁) (rconj b b₁) := by
  rw [nuComm_def, map_mul, rcomm_mul_right, ← nuComm_def, ← nuComm_def, rconj_nuComm_inr]
variable (G) in
/-- The mixed commutator pairing `nuComm` is a right biderivation into `NuGroup G`. -/
theorem isRightBiderivation_nuComm : IsRightBiderivation (nuComm (G := G)) :=
  ⟨nuComm_mul_left, nuComm_mul_right⟩
@[simp] theorem nuComm_one_left (b : G) : nuComm (1 : G) b = 1 := by simp [nuComm_def]
@[simp] theorem nuComm_one_right (a : G) : nuComm a (1 : G) = 1 := by simp [nuComm_def]
/-- Homomorphism exchanging the two copies $G$ and $G^\varphi$ inside `NuGroup G`. -/
def NuGroup.swapHom : NuGroup G →* NuGroup G := NuGroup.lift NuGroup.inrHom NuGroup.inlHom
  (fun g₁ g₂ g₃ ↦ by rw [← rcomm_inv (NuGroup.inlHom g₂), ← nuComm_def, rconj_inv_left,
    rconj_nuComm_inr, nuComm_def, rcomm_inv])
  (fun g₁ g₂ g₃ ↦ by rw [← rcomm_inv (NuGroup.inlHom g₂), ← nuComm_def, rconj_inv_left,
    rconj_nuComm_inl, nuComm_def, rcomm_inv])
@[simp] theorem NuGroup.swapHom_inlHom (g : G) :
    NuGroup.swapHom (NuGroup.inlHom g) = NuGroup.inrHom g := NuGroup.lift_inlHom _ _ _ _ g
@[simp] theorem NuGroup.swapHom_inrHom (g : G) :
    NuGroup.swapHom (NuGroup.inrHom g) = NuGroup.inlHom g := NuGroup.lift_inrHom _ _ _ _ g
/-- Involutive automorphism of `NuGroup G` exchanging $G$ and $G^\varphi$. -/
def NuGroup.swapEquiv : NuGroup G ≃* NuGroup G :=
  { toFun := NuGroup.swapHom, invFun := NuGroup.swapHom, map_mul' := map_mul NuGroup.swapHom,
    left_inv := fun w ↦ DFunLike.congr_fun
      (by ext g <;> simp : (NuGroup.swapHom (G := G)).comp NuGroup.swapHom = MonoidHom.id _) w,
    right_inv := fun w ↦ DFunLike.congr_fun
      (by ext g <;> simp : (NuGroup.swapHom (G := G)).comp NuGroup.swapHom = MonoidHom.id _) w }
@[simp] theorem NuGroup.swapEquiv_inlHom (g : G) :
    NuGroup.swapEquiv (NuGroup.inlHom g) = NuGroup.inrHom g := NuGroup.swapHom_inlHom g
@[simp] theorem NuGroup.swapEquiv_inrHom (g : G) :
    NuGroup.swapEquiv (NuGroup.inrHom g) = NuGroup.inlHom g := NuGroup.swapHom_inrHom g
@[simp] theorem NuGroup.swapEquiv_nuComm (g h : G) :
    NuGroup.swapEquiv (nuComm g h) = (nuComm h g)⁻¹ := by
  rw [nuComm_def, map_rcomm, NuGroup.swapEquiv_inlHom, NuGroup.swapEquiv_inrHom, ← rcomm_inv,
    nuComm_def]
variable (G) in
/-- Rocco's subgroup $\Upsilon(G) = \langle [g, h^\varphi] \mid g, h \in G \rangle \le \nu(G)$. -/
def upsilonSubgroup : Subgroup (NuGroup G) := Subgroup.closure {x | ∃ g h : G, nuComm g h = x}
variable (G) in
/-- Explicit unfolding of `upsilonSubgroup`. -/
theorem upsilonSubgroup_def :
    upsilonSubgroup G = Subgroup.closure {x | ∃ g h : G, nuComm g h = x} := by rfl
/-- Every mixed commutator `nuComm g h` belongs to `upsilonSubgroup G`. -/
theorem nuComm_mem_upsilonSubgroup (g h : G) : nuComm g h ∈ upsilonSubgroup G :=
  Subgroup.subset_closure ⟨g, h, rfl⟩
private lemma rconj_mem_upsilon_of_gen {w : NuGroup G}
    (hw : ∀ a b : G, rconj (nuComm a b) w ∈ upsilonSubgroup G) {u : NuGroup G}
    (hu : u ∈ upsilonSubgroup G) : rconj u w ∈ upsilonSubgroup G := by
  have hle : upsilonSubgroup G ≤ (upsilonSubgroup G).comap (MulAut.conj w⁻¹).toMonoidHom := by
    rw [upsilonSubgroup, Subgroup.closure_le]; rintro _ ⟨a, b, rfl⟩
    change w⁻¹ * nuComm a b * (w⁻¹)⁻¹ ∈ upsilonSubgroup G; simpa [← rconj_def] using hw a b
  simpa [rconj_def] using hle hu
/-- `upsilonSubgroup G` is a normal subgroup of `NuGroup G`. -/
instance instNormalUpsilonSubgroup : (upsilonSubgroup G).Normal := by
  let P : Subgroup (NuGroup G) :=
    { carrier := {w | ∀ u ∈ upsilonSubgroup G,
        w * u * w⁻¹ ∈ upsilonSubgroup G ∧ w⁻¹ * u * w ∈ upsilonSubgroup G},
      one_mem' := fun u hu ↦ by
        change 1 * u * 1⁻¹ ∈ upsilonSubgroup G ∧ 1⁻¹ * u * 1 ∈ upsilonSubgroup G; simp [hu],
      mul_mem' := fun {a b} ha hb u hu ↦ ⟨by simpa [mul_assoc] using (ha _ (hb u hu).1).1,
        by simpa [mul_assoc] using (hb _ (ha u hu).2).2⟩,
      inv_mem' := fun {a} ha u hu ↦ by simpa using (ha u hu).symm }
  refine ⟨fun u hu w ↦ (nuGroup_forall_mem (P := P) (fun g v hv ↦ ?_) (fun g v hv ↦ ?_) w u hu).1⟩
  · exact ⟨by simpa [rconj_def] using rconj_mem_upsilon_of_gen (w := NuGroup.inlHom g⁻¹)
                (fun a b ↦ by simp [-map_inv, nuComm_mem_upsilonSubgroup]) hv,
      rconj_mem_upsilon_of_gen (w := NuGroup.inlHom g)
        (fun a b ↦ by simp [nuComm_mem_upsilonSubgroup]) hv⟩
  · exact ⟨by simpa [rconj_def] using rconj_mem_upsilon_of_gen (w := NuGroup.inrHom g⁻¹)
                (fun a b ↦ by simp [-map_inv, nuComm_mem_upsilonSubgroup]) hv,
      rconj_mem_upsilon_of_gen (w := NuGroup.inrHom g)
        (fun a b ↦ by simp [nuComm_mem_upsilonSubgroup]) hv⟩
variable (G) in
/-- $\Upsilon(G)$ coincides with the commutator subgroup $[G, G^\varphi]$ inside $\nu(G)$. -/
theorem upsilonSubgroup_eq_commutator :
    upsilonSubgroup G = ⁅(NuGroup.inlHom (G := G)).range, (NuGroup.inrHom (G := G)).range⁆ := by
  rw [upsilonSubgroup, Subgroup.commutator_def]; congr 1; ext x
  exact ⟨fun ⟨g, h, hx⟩ ↦ ⟨NuGroup.inlHom g⁻¹, ⟨g⁻¹, rfl⟩, NuGroup.inrHom h⁻¹, ⟨h⁻¹, rfl⟩,
      by simp [← hx, nuComm_def, rcomm_eq_commutatorElement]⟩, fun ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, hx⟩ ↦
    ⟨g⁻¹, h⁻¹, by simp [← hx, nuComm_def, rcomm_eq_commutatorElement]⟩⟩
/-- Every diagonal commutator $[g, g^\varphi]$ lies in the center of $\nu(G)$. -/
theorem nuComm_self_mem_center (g : G) : nuComm g g ∈ Subgroup.center (NuGroup G) := by
  have hinv (u : G) : nuComm (rconj u g) g⁻¹ = (nuComm u g)⁻¹ := by
    have h := nuComm_mul_right u g⁻¹ g; rw [inv_mul_cancel, nuComm_one_right, rconj_inv_left,
      rconj_self] at h; exact eq_inv_of_mul_eq_one_right h.symm
  have hab (a : G) : nuComm (a * g) g = nuComm g g * nuComm (rconj a g) g := by
    have h1 := nuComm_mul_right (a * g) g⁻¹ g
    rw [inv_mul_cancel, nuComm_one_right, rconj_mul_left, rconj_inv_left, rconj_self] at h1
    have h2 := nuComm_mul_left (rconj a g) g g⁻¹; rw [rconj_inv_left, rconj_self, hinv (rconj a g),
      show nuComm g g⁻¹ = (nuComm g g)⁻¹ by rw [← hinv g, rconj_self]] at h2
    rw [h2, ← mul_inv_rev] at h1; exact eq_of_mul_inv_eq_one h1.symm
  have hcomm_inl (h : G) : rconj (nuComm g g) (NuGroup.inlHom h) = nuComm g g := by
    let a := g * h * g⁻¹; have hL : nuComm (g * rconj a g) g =
        rconj (nuComm g g) (NuGroup.inlHom (rconj a g)) * nuComm (rconj a g) g := by
      rw [nuComm_mul_left, ← rconj_nuComm_inl]
    rw [show g * rconj a g = a * g by rw [rconj_def]; group, hab a,
      show rconj a g = h by simp [a, rconj_def, mul_assoc]] at hL; exact (mul_right_cancel hL).symm
  exact nuGroup_mem_center_of_rconj hcomm_inl fun h ↦ by
    rw [rconj_nuComm_inr, ← rconj_nuComm_inl, hcomm_inl h]
variable (G) in
/-- The diagonal subgroup $\Delta(G) = \langle [g, g^\varphi] \mid g \in G \rangle \le \nu(G)$. -/
def deltaSubgroup : Subgroup (NuGroup G) := Subgroup.closure {x | ∃ g : G, nuComm g g = x}
variable (G) in
/-- Explicit unfolding of `deltaSubgroup`. -/
theorem deltaSubgroup_def :
    deltaSubgroup G = Subgroup.closure {x | ∃ g : G, nuComm g g = x} := by rfl
/-- Every diagonal commutator `nuComm g g` belongs to `deltaSubgroup G`. -/
theorem nuComm_self_mem_deltaSubgroup (g : G) : nuComm g g ∈ deltaSubgroup G :=
  Subgroup.subset_closure ⟨g, rfl⟩
/-- The diagonal subgroup $\Delta(G)$ is contained in $\Upsilon(G)$. -/
theorem deltaSubgroup_le_upsilonSubgroup : deltaSubgroup G ≤ upsilonSubgroup G := by
  rw [deltaSubgroup, Subgroup.closure_le]; rintro _ ⟨g, rfl⟩; exact nuComm_mem_upsilonSubgroup g g
/-- The diagonal subgroup $\Delta(G)$ is central in $\nu(G)$. -/
theorem deltaSubgroup_le_center : deltaSubgroup G ≤ Subgroup.center (NuGroup G) := by
  rw [deltaSubgroup, Subgroup.closure_le]; rintro _ ⟨g, rfl⟩; exact nuComm_self_mem_center g
/-- `deltaSubgroup G` is a normal subgroup of `NuGroup G`. -/
instance instNormalDeltaSubgroup : (deltaSubgroup G).Normal := ⟨fun n hn w ↦ by
  rw [Subgroup.mem_center_iff.mp (deltaSubgroup_le_center hn) w, mul_inv_cancel_right]; exact hn⟩
/-- Canonical epimorphism $\rho : \nu(G) \to_* G$ mapping both $g$ and $g^\varphi$ to $g$. -/
def rhoHom : NuGroup G →* G :=
  NuGroup.lift (MonoidHom.id G) (MonoidHom.id G) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
@[simp] theorem rhoHom_inlHom (g : G) : rhoHom (NuGroup.inlHom g) = g :=
  NuGroup.lift_inlHom _ _ _ _ g
@[simp] theorem rhoHom_inrHom (g : G) : rhoHom (NuGroup.inrHom g) = g :=
  NuGroup.lift_inrHom _ _ _ _ g
@[simp] theorem rhoHom_nuComm (g h : G) : rhoHom (nuComm g h) = rcomm g h := by simp [nuComm_def]
/-- `rhoHom : NuGroup G →* G` is surjective. -/
theorem rhoHom_surjective : Function.Surjective (rhoHom (G := G)) :=
  fun g ↦ ⟨NuGroup.inlHom g, rhoHom_inlHom g⟩
variable (G) in
/-- The kernel $\Theta(G) = \ker \rho$ of `rhoHom : NuGroup G →* G`. -/
def thetaSubgroup : Subgroup (NuGroup G) := (rhoHom (G := G)).ker
/-- `thetaSubgroup G` is a normal subgroup of `NuGroup G`. -/
instance instNormalThetaSubgroup : (thetaSubgroup G).Normal :=
  inferInstanceAs (rhoHom (G := G)).ker.Normal
variable (G) in
/-- $\Theta(G)$ is generated by the elements $g^{-1} g^\varphi$ for $g \in G$. -/
theorem thetaSubgroup_eq_closure : thetaSubgroup G =
    Subgroup.closure {x : NuGroup G | ∃ g : G, (NuGroup.inlHom g)⁻¹ * NuGroup.inrHom g = x} := by
  let K := Subgroup.closure {x : NuGroup G | ∃ g : G, (NuGroup.inlHom g)⁻¹ * NuGroup.inrHom g = x}
  apply le_antisymm
  · have hconj (b : G) {k : NuGroup G} (hk : k ∈ K) : rconj k (NuGroup.inlHom b) ∈ K := by
      have hle : K ≤ K.comap (MulAut.conj (NuGroup.inlHom b⁻¹)).toMonoidHom := by
        rw [Subgroup.closure_le]; rintro _ ⟨a, rfl⟩
        change NuGroup.inlHom b⁻¹ * ((NuGroup.inlHom a)⁻¹ * NuGroup.inrHom a) *
          (NuGroup.inlHom b⁻¹)⁻¹ ∈ K
        rw [show NuGroup.inlHom b⁻¹ * ((NuGroup.inlHom a)⁻¹ * NuGroup.inrHom a) *
            (NuGroup.inlHom b⁻¹)⁻¹ = ((NuGroup.inlHom (a * b))⁻¹ * NuGroup.inrHom (a * b)) *
            ((NuGroup.inlHom b)⁻¹ * NuGroup.inrHom b)⁻¹ by simp [map_mul, mul_assoc]]
        exact K.mul_mem (Subgroup.subset_closure ⟨a * b, rfl⟩)
          (K.inv_mem (Subgroup.subset_closure ⟨b, rfl⟩))
      simpa [rconj_def] using hle hk
    let P : Subgroup (NuGroup G) :=
      { carrier := {w | (NuGroup.inlHom (rhoHom w))⁻¹ * w ∈ K}, one_mem' := by simp [K.one_mem],
        mul_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          change (NuGroup.inlHom (rhoHom (w₁ * w₂)))⁻¹ * (w₁ * w₂) ∈ K
          rw [show (NuGroup.inlHom (rhoHom (w₁ * w₂)))⁻¹ * (w₁ * w₂) =
            rconj ((NuGroup.inlHom (rhoHom w₁))⁻¹ * w₁) (NuGroup.inlHom (rhoHom w₂)) *
              ((NuGroup.inlHom (rhoHom w₂))⁻¹ * w₂) by simp [rconj_def, map_mul, mul_assoc]]
          exact K.mul_mem (hconj (rhoHom w₂) hw₁) hw₂
        inv_mem' := fun {w} hw ↦ by
          change (NuGroup.inlHom (rhoHom w⁻¹))⁻¹ * w⁻¹ ∈ K
          rw [show (NuGroup.inlHom (rhoHom w⁻¹))⁻¹ * w⁻¹ =
            rconj ((NuGroup.inlHom (rhoHom w))⁻¹ * w)⁻¹ (NuGroup.inlHom (rhoHom w)⁻¹) by
              simp [rconj_def, mul_assoc]]; exact hconj (rhoHom w)⁻¹ (K.inv_mem hw) }
    intro w (hw : rhoHom w = 1)
    have hwP : (NuGroup.inlHom (rhoHom w))⁻¹ * w ∈ K := nuGroup_forall_mem (P := P)
      (fun g ↦ by change (NuGroup.inlHom (rhoHom (NuGroup.inlHom g)))⁻¹ * _ ∈ K; simp [K.one_mem])
      (fun g ↦ by
        change (NuGroup.inlHom (rhoHom (NuGroup.inrHom g)))⁻¹ * _ ∈ K
        rw [rhoHom_inrHom]; exact Subgroup.subset_closure ⟨g, rfl⟩) w
    simpa [hw] using hwP
  · rw [Subgroup.closure_le]; rintro _ ⟨g, rfl⟩
    change rhoHom ((NuGroup.inlHom g)⁻¹ * NuGroup.inrHom g) = 1; simp
/-- Internal semidirect product spanning identity $\nu(G) = \Theta(G) \cdot G$. -/
theorem thetaSubgroup_sup_inlHom_range : thetaSubgroup G ⊔ (NuGroup.inlHom (G := G)).range = ⊤ := by
  rw [eq_top_iff]; intro w _; have ht : w * (NuGroup.inlHom (rhoHom w))⁻¹ ∈ thetaSubgroup G := by
    change rhoHom (w * (NuGroup.inlHom (rhoHom w))⁻¹) = 1; simp
  rw [← show (w * (NuGroup.inlHom (rhoHom w))⁻¹) * NuGroup.inlHom (rhoHom w) = w by simp]
  exact Subgroup.mul_mem_sup ht ⟨rhoHom w, rfl⟩
/-- Trivial intersection $\Theta(G) \cap G = \{1\}$ inside $\nu(G)$. -/
theorem thetaSubgroup_inf_inlHom_range : thetaSubgroup G ⊓ (NuGroup.inlHom (G := G)).range = ⊥ := by
  rw [eq_bot_iff]; rintro w ⟨ht, g, rfl⟩
  rw [show g = 1 by simpa [thetaSubgroup] using ht, map_one]; rfl
/-- $\Theta(G)$ centralizes $\Upsilon(G)$ in $\nu(G)$. -/
theorem thetaSubgroup_mul_comm_upsilonSubgroup :
    ∀ t ∈ thetaSubgroup G, ∀ u ∈ upsilonSubgroup G, t * u = u * t := by
  have hle : thetaSubgroup G ≤ Subgroup.centralizer (upsilonSubgroup G : Set (NuGroup G)) := by
    rw [thetaSubgroup_eq_closure, Subgroup.closure_le]; rintro _ ⟨g, rfl⟩
    have hu : upsilonSubgroup G ≤
        Subgroup.centralizer ({(NuGroup.inlHom g)⁻¹ * NuGroup.inrHom g} : Set (NuGroup G)) := by
      rw [upsilonSubgroup, Subgroup.closure_le]; rintro _ ⟨a, b, rfl⟩
      refine Subgroup.mem_centralizer_iff.mpr ?_; rintro _ rfl
      have hc : rconj (nuComm a b) ((NuGroup.inlHom g)⁻¹ * NuGroup.inrHom g) = nuComm a b := by
        rw [← map_inv, ← rconj_rconj, rconj_nuComm_inl, rconj_nuComm_inr]; simp
      rw [rconj_def, mul_assoc, inv_mul_eq_iff_eq_mul] at hc; exact hc.symm
    exact Subgroup.mem_centralizer_iff.mpr fun u hu_m ↦
      ((Subgroup.mem_centralizer_iff.mp (hu hu_m)) _ rfl).symm
  intro t ht u hu; exact ((Subgroup.mem_centralizer_iff.mp (hle ht)) u hu).symm
/-- Elements of $\nu(G)$ with equal $\rho$-images conjugate $\Upsilon(G)$ identically. -/
theorem rconj_eq_of_rhoHom_eq {u : NuGroup G} (hu : u ∈ upsilonSubgroup G)
    {w₁ w₂ : NuGroup G} (hw : rhoHom w₁ = rhoHom w₂) : rconj u w₁ = rconj u w₂ := by
  have ht : w₁⁻¹ * w₂ ∈ thetaSubgroup G := by change rhoHom (w₁⁻¹ * w₂) = 1; simp [hw]
  have hu' : rconj u w₁ ∈ upsilonSubgroup G := by
    simpa [rconj_def] using (inferInstance : (upsilonSubgroup G).Normal).conj_mem u hu w₁⁻¹
  have hcomm := thetaSubgroup_mul_comm_upsilonSubgroup (w₁⁻¹ * w₂) ht (rconj u w₁) hu'
  have h1 : rconj (rconj u w₁) (w₁⁻¹ * w₂) = rconj u w₁ := by
    rw [rconj_def, mul_assoc, ← hcomm, inv_mul_cancel_left]
  exact h1.symm.trans (by simp)
/-- Conjugating $[g_1, g_2^\varphi]$ by $[g_3, g_4^\varphi]$ agrees with $[g_3, g_4] \in G$. -/
theorem rconj_nuComm_nuComm (g₁ g₂ g₃ g₄ : G) : rconj (nuComm g₁ g₂) (nuComm g₃ g₄) =
    rconj (nuComm g₁ g₂) (NuGroup.inlHom (rcomm g₃ g₄)) :=
  rconj_eq_of_rhoHom_eq (nuComm_mem_upsilonSubgroup g₁ g₂) (by simp)
/-- Left-normed triple commutator identity $[g_1, g_2^\varphi, g_3] = [g_1, g_2, g_3^\varphi]$. -/
theorem rcomm_nuComm_inlHom (g₁ g₂ g₃ : G) :
    rcomm (nuComm g₁ g₂) (NuGroup.inlHom g₃) = nuComm (rcomm g₁ g₂) g₃ := by
  have h1 : nuComm g₁ (g₂ * g₃) = nuComm g₁ g₃ * rconj (nuComm g₁ g₂) (NuGroup.inlHom g₃) := by
    rw [nuComm_mul_right, ← rconj_nuComm_inl]
  have h2 : nuComm g₁ (g₂ * g₃) = nuComm g₁ g₃ * nuComm g₁ g₂ * nuComm (rcomm g₁ g₂) g₃ := by
    rw [show g₂ * g₃ = (g₂ * g₃ * g₂⁻¹) * g₂ by simp [mul_assoc], nuComm_mul_right,
      show rconj (g₂ * g₃ * g₂⁻¹) g₂ = g₃ by simp [rconj_def, mul_assoc], ← mul_rcomm,
      nuComm_mul_left, ← rconj_nuComm_inl, ← rconj_nuComm_nuComm]; simp [rconj_def, mul_assoc]
  have h12 := h1.symm.trans h2; rw [mul_assoc] at h12
  rw [rcomm_eq_inv_mul_rconj, mul_left_cancel h12, inv_mul_cancel_left]
private lemma rcomm_upsilon_inlHom {u : NuGroup G} (hu : u ∈ upsilonSubgroup G) (g : G) :
    rcomm u (NuGroup.inlHom g) = nuComm (rhoHom u) g := by
  let P : Subgroup (NuGroup G) :=
    { carrier := {w | w ∈ upsilonSubgroup G ∧
        ∀ x : G, rcomm w (NuGroup.inlHom x) = nuComm (rhoHom w) x},
      one_mem' := ⟨Subgroup.one_mem _, fun x ↦ by simp⟩,
      mul_mem' := fun {w₁ w₂} ⟨hw₁, ih₁⟩ ⟨hw₂, ih₂⟩ ↦ ⟨Subgroup.mul_mem _ hw₁ hw₂, fun x ↦ by
        rw [rcomm_mul_left, ih₁ x, ih₂ x, rconj_eq_of_rhoHom_eq (nuComm_mem_upsilonSubgroup _ _)
          (show rhoHom w₂ = rhoHom (NuGroup.inlHom (rhoHom w₂)) by simp),
          rconj_nuComm_inl, ← nuComm_mul_left, ← map_mul]⟩,
      inv_mem' := fun {w} ⟨hw, ih⟩ ↦ ⟨Subgroup.inv_mem _ hw, fun x ↦ by
        have hL := rcomm_mul_left w⁻¹ w (NuGroup.inlHom x)
        rw [inv_mul_cancel, rcomm_one_left, ih x] at hL
        have hR := nuComm_mul_left (rhoHom w⁻¹) (rhoHom w) x
        rw [← map_mul, inv_mul_cancel, map_one, nuComm_one_left, ← rconj_nuComm_inl,
          ← rconj_eq_of_rhoHom_eq (nuComm_mem_upsilonSubgroup _ _)
            (show rhoHom w = rhoHom (NuGroup.inlHom (rhoHom w)) by simp)] at hR
        simpa using congr_arg (fun z ↦ rconj z w⁻¹) (mul_right_cancel (hL.symm.trans hR))⟩ }
  have hle : upsilonSubgroup G ≤ P := by
    rw [upsilonSubgroup, Subgroup.closure_le]; rintro _ ⟨a, b, rfl⟩
    exact ⟨nuComm_mem_upsilonSubgroup a b, fun x ↦ by simp [rcomm_nuComm_inlHom]⟩
  exact (hle hu).2 g
/-- The derived homomorphism $\rho' : \Upsilon(G) \to_* G'$ obtained by restricting `rhoHom`. -/
def rhoPrimeHom : upsilonSubgroup G →* _root_.commutator G :=
  (rhoHom.comp (upsilonSubgroup G).subtype).codRestrict (_root_.commutator G) fun ⟨u, hu⟩ ↦ by
    have hle : upsilonSubgroup G ≤ (_root_.commutator G).comap rhoHom := by
      rw [upsilonSubgroup, Subgroup.closure_le]
      rintro _ ⟨g, h, rfl⟩; simpa using rcomm_mem_commutator g h
    exact hle hu
@[simp] theorem coe_rhoPrimeHom (u : upsilonSubgroup G) : (rhoPrimeHom u : G) = rhoHom u.1 := rfl
@[simp] theorem rhoPrimeHom_nuComm (g h : G) :
    rhoPrimeHom ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ =
      ⟨rcomm g h, rcomm_mem_commutator g h⟩ := Subtype.ext (by simp)
/-- The derived homomorphism $\rho' : \Upsilon(G) \to_* G'$ is surjective. -/
theorem rhoPrimeHom_surjective : Function.Surjective (rhoPrimeHom (G := G)) := by
  have hmap : _root_.commutator G ≤ (upsilonSubgroup G).map rhoHom := by
    rw [← closure_rcomm_eq_commutator, Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩; exact ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h, rhoHom_nuComm g h⟩
  rintro ⟨c, hc⟩; obtain ⟨u, hu, huc⟩ := hmap hc; exact ⟨⟨u, hu⟩, Subtype.ext huc⟩
variable (G) in
/-- Rocco's subgroup $\mu(G) = \Upsilon(G) \cap \Theta(G) \le \nu(G)$. -/
def muSubgroup : Subgroup (NuGroup G) := upsilonSubgroup G ⊓ thetaSubgroup G
/-- `muSubgroup G` is a normal subgroup of `NuGroup G`. -/
instance instNormalMuSubgroup : (muSubgroup G).Normal :=
  Subgroup.normal_inf_normal (upsilonSubgroup G) (thetaSubgroup G)
/-- The kernel of $\rho' : \Upsilon(G) \to_* G'$ equals $\mu(G)$ viewed inside $\Upsilon(G)$. -/
theorem ker_rhoPrimeHom_eq_muSubgroup :
    (rhoPrimeHom (G := G)).ker = (muSubgroup G).subgroupOf (upsilonSubgroup G) := by
  ext ⟨u, hu⟩; change rhoPrimeHom ⟨u, hu⟩ = 1 ↔ u ∈ upsilonSubgroup G ∧ u ∈ thetaSubgroup G
  simp [Subtype.ext_iff, thetaSubgroup, hu]
/-- The subgroup $\mu(G) = \Upsilon(G) \cap \Theta(G)$ is central in $\nu(G)$. -/
theorem muSubgroup_le_center : muSubgroup G ≤ Subgroup.center (NuGroup G) := by
  rintro m ⟨hmu, hmt : rhoHom m = 1⟩; have hinl (g : G) : rconj m (NuGroup.inlHom g) = m := by
    have hc := rcomm_upsilon_inlHom hmu g
    rw [hmt, nuComm_one_left, rcomm_eq_inv_mul_rconj, inv_mul_eq_one] at hc; exact hc.symm
  exact nuGroup_mem_center_of_rconj hinl fun g ↦ by
    rw [rconj_eq_of_rhoHom_eq hmu (by simp : rhoHom (NuGroup.inrHom g) = rhoHom (NuGroup.inlHom g)),
      hinl g]
end NuCommAndSections

/-! ### 4. Semidirect Product Decomposition and Canonical Isomorphisms -/

section SemidirectAndIsomorphisms
open NonabelianTensorSquare (tmul conjAut)
open NuGroup (inlHom inrHom)
variable {G : Type*} [Group G]
local notation "InnerSD" => NonabelianTensorSquare G ⋊[conjAut] G
/-- Endomorphism of $(G \otimes G) \rtimes G$ underlying the outer action of $g \in G$. -/
def outerAutHom (g : G) : InnerSD →* InnerSD where
  toFun p := ⟨conjAut g p.left * (tmul p.right⁻¹ g⁻¹)⁻¹, p.right⟩
  map_one' := by ext <;> simp
  map_mul' p₁ p₂ := by
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_inv]
      have hexp : (tmul (p₁.right * p₂.right)⁻¹ g⁻¹)⁻¹ = (tmul p₁.right⁻¹ g⁻¹)⁻¹ *
          (conjAut p₁.right (tmul p₂.right⁻¹ g⁻¹))⁻¹ := by
        rw [mul_inv_rev, NonabelianTensorSquare.tmul_mul_left,
          NonabelianTensorSquare.conjAut_tmul, mul_inv_rev]
      have hpeiff : conjAut g (conjAut p₁.right p₂.left) * (tmul p₁.right⁻¹ g⁻¹)⁻¹ =
          (tmul p₁.right⁻¹ g⁻¹)⁻¹ * conjAut p₁.right (conjAut g p₂.left) := by
        have hc := NonabelianTensorSquare.mul_conj_eq_conjAut_commHom
          (tmul p₁.right⁻¹ g⁻¹) (conjAut (g * p₁.right) p₂.left)
        rw [NonabelianTensorSquare.commHom_tmul, ← MulAut.mul_apply, ← map_mul,
          show rcomm p₁.right⁻¹ g⁻¹ * (g * p₁.right) = p₁.right * g by simp [rcomm_def, mul_assoc]]
          at hc; simp only [map_mul, MulAut.mul_apply] at hc; rw [← hc]; group
      rw [hexp, mul_assoc (conjAut g p₁.left),
        ← mul_assoc (conjAut g (conjAut p₁.right p₂.left)), hpeiff]; group
    · rfl
@[simp] theorem outerAutHom_left (g : G) (p : InnerSD) :
    (outerAutHom g p).left = conjAut g p.left * (tmul p.right⁻¹ g⁻¹)⁻¹ := rfl
@[simp] theorem outerAutHom_right (g : G) (p : InnerSD) : (outerAutHom g p).right = p.right := rfl
private lemma outerAutHom_one : outerAutHom (1 : G) = MonoidHom.id InnerSD := by ext ⟨t, x⟩ <;> simp
private lemma outerAutHom_comp (g₁ g₂ : G) :
    (outerAutHom g₁).comp (outerAutHom g₂) = outerAutHom (g₁ * g₂) := by
  ext ⟨t, x⟩
  · simp only [MonoidHom.comp_apply, outerAutHom_left, outerAutHom_right, map_mul, map_inv,
      NonabelianTensorSquare.conjAut_tmul, MulAut.mul_apply]
    rw [mul_assoc, ← mul_inv_rev, ← NonabelianTensorSquare.tmul_mul_right, ← mul_inv_rev]
  · rfl
/-- Outer semidirect action $G \to_* \mathrm{MulAut}((G \otimes G) \rtimes G)$ for $G^\varphi$. -/
def outerAut : G →* MulAut (NonabelianTensorSquare G ⋊[conjAut] G) where
  toFun g :=
    { toFun := outerAutHom g, invFun := outerAutHom g⁻¹, map_mul' := map_mul (outerAutHom g),
      left_inv := fun p ↦ DFunLike.congr_fun (by rw [outerAutHom_comp, inv_mul_cancel,
        outerAutHom_one] : (outerAutHom g⁻¹).comp (outerAutHom g) = MonoidHom.id _) p,
      right_inv := fun p ↦ DFunLike.congr_fun (by rw [outerAutHom_comp, mul_inv_cancel,
        outerAutHom_one] : (outerAutHom g).comp (outerAutHom g⁻¹) = MonoidHom.id _) p }
  map_one' := by exact MulEquiv.ext fun p ↦ DFunLike.congr_fun outerAutHom_one p
  map_mul' g₁ g₂ := by exact MulEquiv.ext fun p ↦ DFunLike.congr_fun (outerAutHom_comp g₁ g₂).symm p
@[simp] theorem outerAut_apply_left (g : G) (p : InnerSD) :
    (outerAut g p).left = conjAut g p.left * (tmul p.right⁻¹ g⁻¹)⁻¹ := rfl
@[simp] theorem outerAut_apply_right (g : G) (p : InnerSD) : (outerAut g p).right = p.right := rfl
@[simp] theorem outerAut_symm_apply_left (g : G) (p : InnerSD) :
    ((outerAut g).symm p).left = conjAut g⁻¹ p.left * (tmul p.right⁻¹ g)⁻¹ := by
  change (outerAutHom g⁻¹ p).left = _; simp
@[simp] theorem outerAut_symm_apply_right (g : G) (p : InnerSD) :
    ((outerAut g).symm p).right = p.right := rfl
/-- Canonical homomorphism $G \otimes G \to_* \nu(G)$, $g \otimes h \mapsto [g, h^\varphi]$. -/
def NonabelianTensorSquare.toNuGroupHom : NonabelianTensorSquare G →* NuGroup G :=
  NonabelianTensorSquare.lift nuComm (isRightBiderivation_nuComm G)
@[simp] theorem NonabelianTensorSquare.toNuGroupHom_tmul (g h : G) :
    NonabelianTensorSquare.toNuGroupHom (tmul g h) = nuComm g h :=
  NonabelianTensorSquare.lift_tmul _ _ g h
private lemma semidirect_rcomm_inl_inr (g₁ g₂ : G) :
    rcomm ((SemidirectProduct.inl.comp SemidirectProduct.inr : G →* InnerSD ⋊[outerAut] G) g₁)
      (SemidirectProduct.inr g₂) = ⟨⟨tmul g₁ g₂, 1⟩, 1⟩ := by
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ (by simp [rcomm_def]))
    (by simp [rcomm_def])
  simp only [rcomm_def, MonoidHom.comp_apply, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, map_one, MulAut.one_apply, MulAut.inv_apply,
    outerAut_symm_apply_left, map_inv, inv_one, mul_one, one_mul,
    NonabelianTensorSquare.conjAut_symm_tmul]
  rw [show rconj g₁⁻¹ g₁ = g₁⁻¹ by rw [rconj_def]; group,
    NonabelianTensorSquare.inv_tmul_inv_left_rconj]
/-- Canonical homomorphism $\nu(G) \to_* ((G \otimes G) \rtimes G) \rtimes G$. -/
def nuToSemidirectHom : NuGroup G →* (InnerSD ⋊[outerAut] G) :=
  NuGroup.lift (SemidirectProduct.inl.comp SemidirectProduct.inr) SemidirectProduct.inr
    (fun g₁ g₂ g₃ ↦ by
      rw [semidirect_rcomm_inl_inr, semidirect_rcomm_inl_inr]
      refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) ?_ <;> simp [rconj_def])
    (fun g₁ g₂ g₃ ↦ by
      rw [semidirect_rcomm_inl_inr, semidirect_rcomm_inl_inr]
      refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) ?_ <;> simp [rconj_def])
/-- Homomorphism $(G \otimes G) \rtimes G \to_* \nu(G)$ on the inner semidirect factor. -/
def innerSemidirectToNuHom : InnerSD →* NuGroup G :=
  SemidirectProduct.lift NonabelianTensorSquare.toNuGroupHom inlHom fun x ↦ by
    ext u v; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      NonabelianTensorSquare.conjAut_tmul, NonabelianTensorSquare.toNuGroupHom_tmul,
      MulAut.conj_apply]
    rw [show inlHom x * nuComm u v * (inlHom x)⁻¹ = rconj (nuComm u v) (inlHom x⁻¹) by
      simp [rconj_def], rconj_nuComm_inl]
@[simp] theorem innerSemidirectToNuHom_inl (t : NonabelianTensorSquare G) :
    innerSemidirectToNuHom (SemidirectProduct.inl t) = NonabelianTensorSquare.toNuGroupHom t :=
  SemidirectProduct.lift_inl _ _ _ t
@[simp] theorem innerSemidirectToNuHom_inr (x : G) :
    innerSemidirectToNuHom (SemidirectProduct.inr x) = inlHom x :=
  SemidirectProduct.lift_inr _ _ _ x
/-- Canonical inverse homomorphism $((G \otimes G) \rtimes G) \rtimes G \to_* \nu(G)$. -/
def semidirectToNuHom : (InnerSD ⋊[outerAut] G) →* NuGroup G :=
  SemidirectProduct.lift innerSemidirectToNuHom inrHom fun g ↦ by
    have hconjT (t : NonabelianTensorSquare G) :
        NonabelianTensorSquare.toNuGroupHom (conjAut g t) =
          inrHom g * NonabelianTensorSquare.toNuGroupHom t * (inrHom g)⁻¹ := by
      suffices hhom : NonabelianTensorSquare.toNuGroupHom.comp (conjAut g).toMonoidHom =
          (MulAut.conj (inrHom g)).toMonoidHom.comp NonabelianTensorSquare.toNuGroupHom from
        DFunLike.congr_fun hhom t
      ext u v; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        NonabelianTensorSquare.conjAut_tmul, NonabelianTensorSquare.toNuGroupHom_tmul,
        MulAut.conj_apply]
      rw [show inrHom g * nuComm u v * (inrHom g)⁻¹ = rconj (nuComm u v) (inrHom g⁻¹) by
        simp [rconj_def], rconj_nuComm_inr]
    ext ⟨t, x⟩; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hm (p : InnerSD) : innerSemidirectToNuHom p =
        NonabelianTensorSquare.toNuGroupHom p.left * inlHom p.right := by
      rcases p with ⟨a, b⟩; dsimp only; rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
        innerSemidirectToNuHom_inl, innerSemidirectToNuHom_inr]
    rw [hm, hm, outerAut_apply_left, outerAut_apply_right, map_mul, map_inv, hconjT t,
      NonabelianTensorSquare.toNuGroupHom_tmul]; simp [nuComm_def, rcomm_def, mul_assoc]
@[simp] theorem semidirectToNuHom_inl (p : InnerSD) :
    semidirectToNuHom (SemidirectProduct.inl p) = innerSemidirectToNuHom p :=
  SemidirectProduct.lift_inl _ _ _ p
@[simp] theorem semidirectToNuHom_inr (y : G) :
    semidirectToNuHom (SemidirectProduct.inr y) = inrHom y := SemidirectProduct.lift_inr _ _ _ y
private lemma nuToSemidirectHom_toNuGroupHom (t : NonabelianTensorSquare G) :
    nuToSemidirectHom (NonabelianTensorSquare.toNuGroupHom t) =
      SemidirectProduct.inl (SemidirectProduct.inl t) := by
  let jT : NonabelianTensorSquare G →* (InnerSD ⋊[outerAut] G) :=
    SemidirectProduct.inl.comp SemidirectProduct.inl
  suffices hhom : nuToSemidirectHom.comp NonabelianTensorSquare.toNuGroupHom = jT from
    DFunLike.congr_fun hhom t
  refine NonabelianTensorSquare.hom_ext fun u v ↦ ?_
  rw [MonoidHom.comp_apply, NonabelianTensorSquare.toNuGroupHom_tmul, nuComm_def, map_rcomm,
    nuToSemidirectHom, NuGroup.lift_inlHom, NuGroup.lift_inrHom, semidirect_rcomm_inl_inr]
  exact SemidirectProduct.ext (SemidirectProduct.ext rfl rfl) rfl
/-- Canonical isomorphism $\nu(G) \simeq_* ((G \otimes G) \rtimes G) \rtimes G$. -/
def nuMulEquivSemidirect : NuGroup G ≃* ((NonabelianTensorSquare G ⋊[conjAut] G) ⋊[outerAut] G) :=
  { toFun := nuToSemidirectHom, invFun := semidirectToNuHom, map_mul' := map_mul nuToSemidirectHom,
    left_inv := fun w ↦ DFunLike.congr_fun (by ext g <;> simp [nuToSemidirectHom] :
      (semidirectToNuHom (G := G)).comp nuToSemidirectHom = MonoidHom.id _) w,
    right_inv := fun ⟨⟨t, x⟩, y⟩ ↦ by
      rw [show (⟨⟨t, x⟩, y⟩ : InnerSD ⋊[outerAut] G) =
          SemidirectProduct.inl (SemidirectProduct.inl t * SemidirectProduct.inr x) *
            SemidirectProduct.inr y by simp, map_mul, semidirectToNuHom_inl, semidirectToNuHom_inr,
        map_mul innerSemidirectToNuHom, innerSemidirectToNuHom_inl, innerSemidirectToNuHom_inr,
        map_mul, map_mul, nuToSemidirectHom_toNuGroupHom]; simp [nuToSemidirectHom] }
@[simp] theorem nuMulEquivSemidirect_inlHom (g : G) :
    nuMulEquivSemidirect (inlHom g) = ⟨⟨1, g⟩, 1⟩ := by
  change nuToSemidirectHom (inlHom g) = ⟨⟨1, g⟩, 1⟩; rw [nuToSemidirectHom, NuGroup.lift_inlHom]
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) ?_ <;> simp
@[simp] theorem nuMulEquivSemidirect_inrHom (g : G) :
    nuMulEquivSemidirect (inrHom g) = ⟨⟨1, 1⟩, g⟩ := by
  change nuToSemidirectHom (inrHom g) = ⟨⟨1, 1⟩, g⟩; rw [nuToSemidirectHom, NuGroup.lift_inrHom]
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) ?_ <;> simp
@[simp] theorem nuMulEquivSemidirect_nuComm (g h : G) :
    nuMulEquivSemidirect (nuComm g h) = ⟨⟨tmul g h, 1⟩, 1⟩ := by
  change nuToSemidirectHom (rcomm (inlHom g) (inrHom h)) = _
  rw [map_rcomm, nuToSemidirectHom, NuGroup.lift_inlHom, NuGroup.lift_inrHom]
  exact semidirect_rcomm_inl_inr g h
/-- The embedding `NuGroup.inlHom : G →* NuGroup G` is injective. -/
theorem NuGroup.inlHom_injective : Function.Injective (inlHom (G := G)) :=
  fun _ _ h ↦ by simpa using congr_arg (fun s ↦ (nuMulEquivSemidirect s).left.right) h
/-- The embedding `NuGroup.inrHom : G →* NuGroup G` is injective. -/
theorem NuGroup.inrHom_injective : Function.Injective (inrHom (G := G)) :=
  fun _ _ h ↦ by simpa using congr_arg (fun s ↦ (nuMulEquivSemidirect s).right) h
private lemma nuMulEquivSemidirect_upsilon_coords {u : NuGroup G} (hu : u ∈ upsilonSubgroup G) :
    (nuMulEquivSemidirect u).left.right = 1 ∧ (nuMulEquivSemidirect u).right = 1 := by
  let jT : NonabelianTensorSquare G →* (InnerSD ⋊[outerAut] G) :=
    SemidirectProduct.inl.comp SemidirectProduct.inl
  have hle : upsilonSubgroup G ≤ jT.range.comap nuMulEquivSemidirect.toMonoidHom := by
    rw [upsilonSubgroup, Subgroup.closure_le]; rintro _ ⟨g, h, rfl⟩; refine ⟨tmul g h, ?_⟩
    change jT (tmul g h) = nuMulEquivSemidirect (nuComm g h); rw [nuMulEquivSemidirect_nuComm]
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) ?_ <;> simp [jT]
  obtain ⟨t, ht⟩ := hle hu; rw [show nuMulEquivSemidirect u = jT t from ht.symm]; simp [jT]
/-- Internal semidirect disjointness $\Upsilon(G) \cap G = \{1\}$ in $\nu(G)$. -/
theorem upsilonSubgroup_inf_inlHom_range : upsilonSubgroup G ⊓ (inlHom (G := G)).range = ⊥ := by
  rw [eq_bot_iff]; rintro w ⟨hu, g, rfl⟩
  rw [show g = 1 by simpa using (nuMulEquivSemidirect_upsilon_coords hu).1, map_one]; rfl
/-- Internal semidirect disjointness $(\Upsilon(G) \cdot G) \cap G^\varphi = \{1\}$ in $\nu(G)$. -/
theorem upsilonSubgroup_sup_inlHom_range_inf_inrHom_range :
    (upsilonSubgroup G ⊔ (inlHom (G := G)).range) ⊓ (inrHom (G := G)).range = ⊥ := by
  have hker : upsilonSubgroup G ⊔ (inlHom (G := G)).range ≤
      (SemidirectProduct.rightHom.comp nuMulEquivSemidirect.toMonoidHom).ker := by
    refine sup_le (fun u hu ↦ (nuMulEquivSemidirect_upsilon_coords hu).2) ?_
    rintro _ ⟨g, rfl⟩; change (nuMulEquivSemidirect (inlHom g)).right = 1; simp
  rw [eq_bot_iff]; rintro w ⟨hsup, g, rfl⟩
  have hmem : (nuMulEquivSemidirect (inrHom g)).right = 1 := hker hsup
  rw [nuMulEquivSemidirect_inrHom] at hmem; rw [show g = 1 from hmem, map_one]; rfl
/-- Internal semidirect spanning $(\Upsilon(G) \cdot G) \cdot G^\varphi = \nu(G)$. -/
theorem upsilonSubgroup_sup_inlHom_range_sup_inrHom_range :
    upsilonSubgroup G ⊔ (inlHom (G := G)).range ⊔ (inrHom (G := G)).range = ⊤ := by
  let H := upsilonSubgroup G ⊔ (inlHom (G := G)).range ⊔ (inrHom (G := G)).range
  rw [eq_top_iff]; intro w _; exact nuGroup_forall_mem (P := H)
    (fun g ↦ Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨g, rfl⟩))
    (fun g ↦ Subgroup.mem_sup_right ⟨g, rfl⟩) w
/-- Homomorphism $(G \otimes G) \to_* \Upsilon(G)$, $g \otimes h \mapsto [g, h^\varphi]$. -/
def tensorToUpsilonHom : NonabelianTensorSquare G →* upsilonSubgroup G :=
  NonabelianTensorSquare.toNuGroupHom.codRestrict (upsilonSubgroup G) fun t ↦ by
    refine QuotientGroup.induction_on t fun z ↦ ?_
    change NonabelianTensorSquare.toNuGroupHom (NonabelianTensorSquare.mkHom z) ∈ upsilonSubgroup G
    exact FreeGroup.induction_on z (by simp [(upsilonSubgroup G).one_mem])
      (fun ⟨g, h⟩ ↦ by simp [nuComm_mem_upsilonSubgroup g h])
      (fun _ ih ↦ by rw [map_inv, map_inv]; exact (upsilonSubgroup G).inv_mem ih)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_mul, map_mul]; exact (upsilonSubgroup G).mul_mem ih₁ ih₂)
/-- Homomorphism $\Upsilon(G) \to_* (G \otimes G)$ extracted from `nuMulEquivSemidirect`. -/
def upsilonToTensorHom : upsilonSubgroup G →* NonabelianTensorSquare G where
  toFun u := (nuMulEquivSemidirect u.1).left.left
  map_one' := by simp
  map_mul' u₁ u₂ := by
    obtain ⟨hx₁, hy₁⟩ := nuMulEquivSemidirect_upsilon_coords u₁.2
    change (nuMulEquivSemidirect (u₁.1 * u₂.1)).left.left = _
    rw [map_mul nuMulEquivSemidirect u₁.1 u₂.1]; simp [hy₁, hx₁]
/-- Rocco's isomorphism $\Upsilon(G) \simeq_* G \otimes G$, $[g, h^\varphi] \mapsto g \otimes h$. -/
def upsilonMulEquivTensorSquare : upsilonSubgroup G ≃* NonabelianTensorSquare G :=
  { toFun := upsilonToTensorHom, invFun := tensorToUpsilonHom,
    map_mul' := map_mul upsilonToTensorHom,
    left_inv := fun ⟨u, hu⟩ ↦ by
      obtain ⟨hx, hy⟩ := nuMulEquivSemidirect_upsilon_coords hu
      apply Subtype.ext; apply nuMulEquivSemidirect.injective
      change nuToSemidirectHom
        (NonabelianTensorSquare.toNuGroupHom (nuMulEquivSemidirect u).left.left) =
        nuMulEquivSemidirect u
      rw [nuToSemidirectHom_toNuGroupHom]
      exact SemidirectProduct.ext (SemidirectProduct.ext (by simp) (by simpa using hx.symm))
        (by simpa using hy.symm),
    right_inv := fun t ↦ DFunLike.congr_fun
      (by ext g h; change (nuMulEquivSemidirect (nuComm g h)).left.left = _; simp :
        (upsilonToTensorHom (G := G)).comp tensorToUpsilonHom = MonoidHom.id _) t }
@[simp] theorem upsilonMulEquivTensorSquare_nuComm (g h : G) :
    upsilonMulEquivTensorSquare ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ = tmul g h := by
  change (nuMulEquivSemidirect (nuComm g h)).left.left = _; simp
@[simp] theorem upsilonMulEquivTensorSquare_symm_tmul (g h : G) :
    (upsilonMulEquivTensorSquare.symm (tmul g h) : NuGroup G) = nuComm g h := by
  change NonabelianTensorSquare.toNuGroupHom (tmul g h) = _; simp
/-- Canonical homomorphism $\Upsilon(G)/\Delta(G) \to_* G \wedge G$. -/
def upsilonQuotDeltaToExteriorHom :
    (upsilonSubgroup G ⧸ (deltaSubgroup G).subgroupOf (upsilonSubgroup G)) →*
      NonabelianExteriorSquare G :=
  QuotientGroup.lift _ (NonabelianExteriorSquare.mk.comp upsilonMulEquivTensorSquare.toMonoidHom)
    fun ⟨u, hu⟩ hdu ↦ by
      have hsub : deltaSubgroup G ≤
          ((NonabelianExteriorSquare.mk.comp upsilonMulEquivTensorSquare.toMonoidHom).ker).map
            (upsilonSubgroup G).subtype := by
        rw [deltaSubgroup, Subgroup.closure_le]; rintro _ ⟨g, rfl⟩
        refine ⟨⟨nuComm g g, nuComm_mem_upsilonSubgroup g g⟩, ?_, rfl⟩
        change NonabelianExteriorSquare.mk
          (upsilonMulEquivTensorSquare ⟨nuComm g g, nuComm_mem_upsilonSubgroup g g⟩) = 1; simp
      obtain ⟨u', hu', hu_eq⟩ := hsub hdu
      exact MonoidHom.mem_ker.mp ((Subtype.ext hu_eq : u' = ⟨u, hu⟩) ▸ hu')
@[simp] theorem upsilonQuotDeltaToExteriorHom_mk_nuComm (g h : G) : upsilonQuotDeltaToExteriorHom
    (QuotientGroup.mk (⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ : upsilonSubgroup G)) =
      NonabelianExteriorSquare.wmul g h := by
  change NonabelianExteriorSquare.mk
    (upsilonMulEquivTensorSquare ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩) = _; simp
/-- Canonical inverse homomorphism $G \wedge G \to_* \Upsilon(G)/\Delta(G)$. -/
def exteriorToUpsilonQuotDeltaHom : NonabelianExteriorSquare G →*
    (upsilonSubgroup G ⧸ (deltaSubgroup G).subgroupOf (upsilonSubgroup G)) :=
  NonabelianExteriorSquare.lift
    (fun g h ↦ QuotientGroup.mk (⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ : upsilonSubgroup G))
    ⟨fun a a₁ b ↦ by dsimp only; rw [← QuotientGroup.mk_mul]; exact congr_arg _ (Subtype.ext
        (nuComm_mul_left a a₁ b)),
     fun a b b₁ ↦ by dsimp only; rw [← QuotientGroup.mk_mul]; exact congr_arg _ (Subtype.ext
        (nuComm_mul_right a b b₁))⟩
    (fun g ↦ (QuotientGroup.eq_one_iff _).mpr (nuComm_self_mem_deltaSubgroup g))
@[simp] theorem exteriorToUpsilonQuotDeltaHom_wmul (g h : G) :
    exteriorToUpsilonQuotDeltaHom (NonabelianExteriorSquare.wmul g h) =
      QuotientGroup.mk (⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ : upsilonSubgroup G) :=
  NonabelianExteriorSquare.lift_wmul _ _ _ g h
/-- Canonical isomorphism $\Upsilon(G)/\Delta(G) \simeq_* G \wedge G$. -/
def upsilonQuotDeltaMulEquivExterior :
    (upsilonSubgroup G ⧸ (deltaSubgroup G).subgroupOf (upsilonSubgroup G)) ≃*
      NonabelianExteriorSquare G :=
  { toFun := upsilonQuotDeltaToExteriorHom, invFun := exteriorToUpsilonQuotDeltaHom,
    map_mul' := map_mul upsilonQuotDeltaToExteriorHom,
    left_inv := fun q ↦ by
      have hcomp : (exteriorToUpsilonQuotDeltaHom.comp upsilonQuotDeltaToExteriorHom).comp
          ((QuotientGroup.mk' ((deltaSubgroup G).subgroupOf (upsilonSubgroup G))).comp
            upsilonMulEquivTensorSquare.symm.toMonoidHom) =
          (QuotientGroup.mk' ((deltaSubgroup G).subgroupOf (upsilonSubgroup G))).comp
            upsilonMulEquivTensorSquare.symm.toMonoidHom := by
        ext g h; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [show upsilonMulEquivTensorSquare.symm (tmul g h) =
            ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ from
          Subtype.ext (upsilonMulEquivTensorSquare_symm_tmul g h)]; simp
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ q
      obtain ⟨t, rfl⟩ := upsilonMulEquivTensorSquare.symm.surjective u
      exact DFunLike.congr_fun hcomp t,
    right_inv := fun w ↦ DFunLike.congr_fun (by ext g h; simp :
      (upsilonQuotDeltaToExteriorHom (G := G)).comp exteriorToUpsilonQuotDeltaHom =
        MonoidHom.id _) w }
@[simp] theorem upsilonQuotDeltaMulEquivExterior_mk_nuComm (g h : G) :
    upsilonQuotDeltaMulEquivExterior
        (QuotientGroup.mk (⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ : upsilonSubgroup G)) =
      NonabelianExteriorSquare.wmul g h := upsilonQuotDeltaToExteriorHom_mk_nuComm g h
@[simp] theorem upsilonQuotDeltaMulEquivExterior_symm_wmul (g h : G) :
    upsilonQuotDeltaMulEquivExterior.symm (NonabelianExteriorSquare.wmul g h) =
      QuotientGroup.mk (⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ : upsilonSubgroup G) :=
  exteriorToUpsilonQuotDeltaHom_wmul g h
/-- Canonical isomorphism $\Upsilon(G)/\mu(G) \simeq_* G'$ induced by $\rho'$. -/
noncomputable def upsilonQuotMuMulEquivCommutator :
    (upsilonSubgroup G ⧸ (muSubgroup G).subgroupOf (upsilonSubgroup G)) ≃* _root_.commutator G :=
  (QuotientGroup.quotientMulEquivOfEq ker_rhoPrimeHom_eq_muSubgroup.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective rhoPrimeHom rhoPrimeHom_surjective)
@[simp] theorem upsilonQuotMuMulEquivCommutator_mk (u : upsilonSubgroup G) :
    upsilonQuotMuMulEquivCommutator (QuotientGroup.mk u) = rhoPrimeHom u := rfl
/-- Whenever the derived subgroup $G'$ is cyclic, $\Upsilon(G)$ is commutative. -/
theorem isMulCommutative_upsilonSubgroup_of_isCyclic_commutator
    [IsCyclic (_root_.commutator G)] : IsMulCommutative (upsilonSubgroup G) := by
  refine (rhoPrimeHom (G := G)).isMulCommutative_of_isCyclic_of_ker_le_center ?_
  rw [ker_rhoPrimeHom_eq_muSubgroup]; intro u hu; rw [Subgroup.mem_center_iff]; intro v
  exact Subtype.ext (Subgroup.mem_center_iff.mp (muSubgroup_le_center hu) v.1)
/-- Whenever the derived subgroup $G'$ is cyclic, $G \otimes G$ is commutative. -/
theorem isMulCommutative_nonabelianTensorSquare_of_isCyclic_commutator
    [IsCyclic (_root_.commutator G)] : IsMulCommutative (NonabelianTensorSquare G) := by
  have hcomm := isMulCommutative_upsilonSubgroup_of_isCyclic_commutator (G := G)
  refine ⟨⟨fun s t ↦ ?_⟩⟩; simpa using congr_arg upsilonMulEquivTensorSquare
    (hcomm.is_comm.comm (upsilonMulEquivTensorSquare.symm s) (upsilonMulEquivTensorSquare.symm t))
end SemidirectAndIsomorphisms

/-! ### 5. Universal Commutator and Order Identities in $\nu(G)$ -/

section CommutatorAndOrderIdentities
open NuGroup (inlHom inrHom)
variable {G : Type*} [Group G]
/-- Symmetrized commutator decomposition
$[g, h^\varphi][h, g^\varphi] = [g h, (g h)^\varphi] [h, h^\varphi]^{-1} [g, g^\varphi]^{-1}$. -/
theorem nuComm_mul_nuComm_swap (g h : G) :
    nuComm g h * nuComm h g = nuComm (g * h) (g * h) * (nuComm h h)⁻¹ * (nuComm g g)⁻¹ := by
  have hself_conj (x y : G) : nuComm (rconj x y) (rconj x y) = nuComm x x := by
    rw [← rconj_nuComm_inl, rconj_eq_self_of_mem_center (nuComm_self_mem_center x)]
  have hexp : nuComm (g * h) (g * h) =
      nuComm (rconj g h) h * nuComm g g * nuComm h h * nuComm h (rconj g h) := by
    rw [nuComm_mul_left g h (g * h), rconj_mul_left, rconj_self,
      nuComm_mul_right (rconj g h) (rconj g h) h, hself_conj, hself_conj, nuComm_mul_right h g h,
      rconj_self]; simp only [mul_assoc]
  have hconj := congr_arg (fun z ↦ rconj z (inlHom h⁻¹)) hexp
  simp only [rconj_mul_left, rconj_eq_self_of_mem_center (nuComm_self_mem_center (g * h)),
    rconj_eq_self_of_mem_center (nuComm_self_mem_center g),
    rconj_eq_self_of_mem_center (nuComm_self_mem_center h), rconj_nuComm_inl, rconj_rconj,
    mul_inv_cancel, rconj_one_right, show rconj h h⁻¹ = h by rw [rconj_def]; group] at hconj
  have hcent_gg := Subgroup.mem_center_iff.mp (nuComm_self_mem_center g) (nuComm h g)
  have hcent_hh := Subgroup.mem_center_iff.mp (nuComm_self_mem_center h) (nuComm h g)
  have hmove : nuComm g h * nuComm g g * nuComm h h * nuComm h g =
      nuComm g h * nuComm h g * nuComm g g * nuComm h h := by
    calc nuComm g h * nuComm g g * nuComm h h * nuComm h g
      _ = nuComm g h * nuComm g g * (nuComm h h * nuComm h g) := by group
      _ = nuComm g h * (nuComm g g * nuComm h g) * nuComm h h := by rw [← hcent_hh]; group
      _ = nuComm g h * nuComm h g * nuComm g g * nuComm h h := by rw [← hcent_gg]; group
  rw [hmove] at hconj; rw [hconj]; group
/-- Every symmetrized product $[g, h^\varphi][h, g^\varphi]$ belongs to $\Delta(G)$. -/
theorem nuComm_mul_nuComm_swap_mem_deltaSubgroup (g h : G) :
    nuComm g h * nuComm h g ∈ deltaSubgroup G := nuComm_mul_nuComm_swap g h ▸ Subgroup.mul_mem _
  (Subgroup.mul_mem _ (nuComm_self_mem_deltaSubgroup (g * h))
    (Subgroup.inv_mem _ (nuComm_self_mem_deltaSubgroup h)))
  (Subgroup.inv_mem _ (nuComm_self_mem_deltaSubgroup g))
/-- Every symmetrized product $[g_1, g_2^\varphi][g_2, g_1^\varphi]$ is central in $\nu(G)$. -/
theorem nuComm_mul_nuComm_swap_mem_center (g₁ g₂ : G) :
    nuComm g₁ g₂ * nuComm g₂ g₁ ∈ Subgroup.center (NuGroup G) :=
  deltaSubgroup_le_center (nuComm_mul_nuComm_swap_mem_deltaSubgroup g₁ g₂)
/-- Opposite mixed commutators $[g, h^\varphi]$ and $[h, g^\varphi]$ commute in $\nu(G)$. -/
theorem nuComm_mul_nuComm_swap_comm (g h : G) : nuComm g h * nuComm h g = nuComm h g * nuComm g h :=
  mul_left_cancel (by simpa only [mul_assoc] using
    Subgroup.mem_center_iff.mp (nuComm_mul_nuComm_swap_mem_center g h) (nuComm g h))
/-- Triple commutator identity $[g_1, g_2^\varphi, g_3^\varphi] = [g_1, g_2, g_3^\varphi]$. -/
theorem rcomm_nuComm_inrHom (g₁ g₂ g₃ : G) :
    rcomm (nuComm g₁ g₂) (inrHom g₃) = nuComm (rcomm g₁ g₂) g₃ := by
  rw [rcomm_eq_inv_mul_rconj, rconj_nuComm_inr, ← rconj_nuComm_inl, ← rcomm_eq_inv_mul_rconj,
    rcomm_nuComm_inlHom]
/-- Triple commutator identity $[g_1^\varphi, g_2, g_3] = [g_1, g_2, g_3^\varphi]$. -/
theorem rcomm_rcomm_inr_inl_inl (g₁ g₂ g₃ : G) :
    rcomm (rcomm (inrHom g₁) (inlHom g₂)) (inlHom g₃) = nuComm (rcomm g₁ g₂) g₃ := by
  let c := rcomm g₁ g₂; let u := nuComm g₂ g₁
  have hc_inv : (nuComm c⁻¹ g₃)⁻¹ = rconj (nuComm c g₃) (inlHom c⁻¹) := by
    have hmul := nuComm_mul_left c c⁻¹ g₃; rw [mul_inv_cancel, nuComm_one_left,
      ← rconj_nuComm_inl] at hmul; exact inv_eq_of_mul_eq_one_left hmul.symm
  have hmem : rconj (nuComm c g₃) (inlHom c⁻¹) ∈ upsilonSubgroup G := by
    rw [rconj_nuComm_inl]; exact nuComm_mem_upsilonSubgroup _ _
  rw [show rcomm (inrHom g₁) (inlHom g₂) = u⁻¹ by rw [← rcomm_inv]; rfl,
    show rcomm u⁻¹ (inlHom g₃) = rconj (rcomm u (inlHom g₃))⁻¹ u⁻¹ by
      simp [rcomm_def, rconj_def, mul_assoc],
    show rcomm u (inlHom g₃) = nuComm c⁻¹ g₃ by rw [rcomm_nuComm_inlHom, ← rcomm_inv g₁ g₂],
    hc_inv, rconj_eq_of_rhoHom_eq hmem (by simp [u, c, rcomm_inv] : rhoHom u⁻¹ = rhoHom (inlHom c))]
  simp [c]
/-- Triple commutator identity $[g_1^\varphi, g_2, g_3^\varphi] = [g_1, g_2, g_3^\varphi]$. -/
theorem rcomm_rcomm_inr_inl_inr (g₁ g₂ g₃ : G) :
    rcomm (rcomm (inrHom g₁) (inlHom g₂)) (inrHom g₃) = nuComm (rcomm g₁ g₂) g₃ := by
  have hmem : rcomm (inrHom g₁) (inlHom g₂) ∈ upsilonSubgroup G := by
    rw [← rcomm_inv, ← nuComm_def]; exact Subgroup.inv_mem _ (nuComm_mem_upsilonSubgroup g₂ g₁)
  rw [rcomm_eq_inv_mul_rconj, rconj_eq_of_rhoHom_eq hmem
    (by simp : rhoHom (inrHom g₃) = rhoHom (inlHom g₃)),
    ← rcomm_eq_inv_mul_rconj, rcomm_rcomm_inr_inl_inl]
/-- Triple commutator identity $[g_1^\varphi, g_2^\varphi, g_3] = [g_1, g_2, g_3^\varphi]$. -/
theorem rcomm_inrHom_rcomm_inlHom (g₁ g₂ g₃ : G) :
    rcomm (inrHom (rcomm g₁ g₂)) (inlHom g₃) = nuComm (rcomm g₁ g₂) g₃ := by
  have h := congr_arg NuGroup.swapEquiv (rcomm_nuComm_inrHom g₁ g₂ g₃)
  rw [map_rcomm, NuGroup.swapEquiv_nuComm, NuGroup.swapEquiv_inrHom, NuGroup.swapEquiv_nuComm,
    show (nuComm g₂ g₁)⁻¹ = rcomm (inrHom g₁) (inlHom g₂) by rw [nuComm_def, rcomm_inv],
    show (nuComm g₃ (rcomm g₁ g₂))⁻¹ = rcomm (inrHom (rcomm g₁ g₂)) (inlHom g₃) by
      rw [nuComm_def, rcomm_inv]] at h; exact h.symm.trans (rcomm_rcomm_inr_inl_inl g₁ g₂ g₃)
/-- Full six-way equality of left-normed triple commutators in $\nu(G)$. -/
theorem rcomm_three_nuGroup_eq (g₁ g₂ g₃ : G) :
    rcomm (rcomm (inlHom g₁) (inrHom g₂)) (inlHom g₃) =
        rcomm (rcomm (inlHom g₁) (inlHom g₂)) (inrHom g₃) ∧
      rcomm (rcomm (inlHom g₁) (inlHom g₂)) (inrHom g₃) =
        rcomm (rcomm (inlHom g₁) (inrHom g₂)) (inrHom g₃) ∧
      rcomm (rcomm (inlHom g₁) (inrHom g₂)) (inrHom g₃) =
        rcomm (rcomm (inrHom g₁) (inlHom g₂)) (inlHom g₃) ∧
      rcomm (rcomm (inrHom g₁) (inlHom g₂)) (inlHom g₃) =
        rcomm (rcomm (inrHom g₁) (inlHom g₂)) (inrHom g₃) ∧
      rcomm (rcomm (inrHom g₁) (inlHom g₂)) (inrHom g₃) =
        rcomm (rcomm (inrHom g₁) (inrHom g₂)) (inlHom g₃) := by
  simp only [← map_rcomm, ← nuComm_def]
  exact ⟨rcomm_nuComm_inlHom g₁ g₂ g₃, (rcomm_nuComm_inrHom g₁ g₂ g₃).symm,
    (rcomm_nuComm_inrHom g₁ g₂ g₃).trans (rcomm_rcomm_inr_inl_inl g₁ g₂ g₃).symm,
    (rcomm_rcomm_inr_inl_inl g₁ g₂ g₃).trans (rcomm_rcomm_inr_inl_inr g₁ g₂ g₃).symm,
    (rcomm_rcomm_inr_inl_inr g₁ g₂ g₃).trans (rcomm_inrHom_rcomm_inlHom g₁ g₂ g₃).symm⟩
/-- Mixed commutator law $[[g, h^\varphi], [x, y^\varphi]] = [[g, h], [x, y]^\varphi]$. -/
theorem rcomm_nuComm_nuComm (g h x y : G) :
    rcomm (nuComm g h) (nuComm x y) = nuComm (rcomm g h) (rcomm x y) := by
  rw [rcomm_eq_inv_mul_rconj, rconj_nuComm_nuComm, ← rcomm_eq_inv_mul_rconj, rcomm_nuComm_inlHom]
/-- Repaired identity $[g_1, [g_2, g_3]^\varphi] = [g_2, g_3, g_1^\varphi]^{-1}$ in $\nu(G)$. -/
theorem nuComm_rcomm_right (g₁ g₂ g₃ : G) :
    nuComm g₁ (rcomm g₂ g₃) = (rcomm (inlHom (rcomm g₂ g₃)) (inrHom g₁))⁻¹ := by
  rw [nuComm_def, ← rcomm_inv (inrHom (rcomm g₂ g₃)), rcomm_inrHom_rcomm_inlHom, nuComm_def]
/-- Equivalent form of `nuComm_rcomm_right` via $[g_2, g_3^\varphi, g_1]^{-1}$. -/
theorem nuComm_rcomm_right' (g₁ g₂ g₃ : G) :
    nuComm g₁ (rcomm g₂ g₃) = (rcomm (nuComm g₂ g₃) (inlHom g₁))⁻¹ := by
  rw [rcomm_nuComm_inlHom, nuComm_def (rcomm g₂ g₃) g₁, ← nuComm_rcomm_right]
/-- Counterexample on $S_3$ showing $[g_1, g_2, g_3^\varphi]^{-1} \ne [g_1, [g_2, g_3]^\varphi]$. -/
theorem nuComm_rcomm_right_printed_ne_permFin3 : ∃ g₁ g₂ g₃ : Equiv.Perm (Fin 3),
    nuComm g₁ (rcomm g₂ g₃) ≠ (rcomm (rcomm (inlHom g₁) (inlHom g₂)) (inrHom g₃))⁻¹ := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2, fun h ↦ ?_⟩
  have hrho := congr_arg rhoHom h
  simp only [rcomm_self, nuComm_one_right, map_one, map_inv, map_rcomm, rhoHom_inlHom,
    rhoHom_inrHom] at hrho; exact (by decide :
    (rcomm (rcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)) (Equiv.swap 1 2))⁻¹ ≠ 1) hrho.symm
/-- Symmetrized commutator homomorphism $x \mapsto [x, h^\varphi][h, x^\varphi]$. -/
def symNuHom (h : G) : G →* NuGroup G where
  toFun x := nuComm x h * nuComm h x
  map_one' := by simp
  map_mul' x₁ x₂ := by
    rw [nuComm_mul_left, nuComm_mul_right]
    have hc₂ := Subgroup.mem_center_iff.mp (nuComm_mul_nuComm_swap_mem_center x₂ h)
      (nuComm (rconj h x₂) (rconj x₁ x₂))
    have hconj : nuComm (rconj x₁ x₂) (rconj h x₂) * nuComm (rconj h x₂) (rconj x₁ x₂) =
        nuComm x₁ h * nuComm h x₁ := by
      rw [← rconj_nuComm_inl, ← rconj_nuComm_inl, ← rconj_mul_left,
        rconj_eq_self_of_mem_center (nuComm_mul_nuComm_swap_mem_center x₁ h)]
    calc (nuComm (rconj x₁ x₂) (rconj h x₂) * nuComm x₂ h) *
          (nuComm h x₂ * nuComm (rconj h x₂) (rconj x₁ x₂))
      _ = nuComm (rconj x₁ x₂) (rconj h x₂) *
          ((nuComm x₂ h * nuComm h x₂) * nuComm (rconj h x₂) (rconj x₁ x₂)) := by group
      _ = (nuComm (rconj x₁ x₂) (rconj h x₂) * nuComm (rconj h x₂) (rconj x₁ x₂)) *
          (nuComm x₂ h * nuComm h x₂) := by rw [← hc₂]; group
      _ = (nuComm x₁ h * nuComm h x₁) * (nuComm x₂ h * nuComm h x₂) := by rw [hconj]
@[simp] theorem symNuHom_apply (h x : G) : symNuHom h x = nuComm x h * nuComm h x := rfl
private lemma commutator_le_annihilator : _root_.commutator G ≤
    { carrier := {h : G | nuComm h h = 1 ∧ ∀ g : G, nuComm g h * nuComm h g = 1},
      one_mem' := ⟨by simp, fun g ↦ by simp⟩,
      mul_mem' := fun {h₁ h₂} ⟨hh₁, hs₁⟩ ⟨hh₂, hs₂⟩ ↦
        ⟨by have hswap := nuComm_mul_nuComm_swap h₁ h₂
            rw [hs₂ h₁, hh₁, hh₂] at hswap; simpa using hswap.symm, fun g ↦ by
           rw [nuComm_mul_nuComm_swap_comm g (h₁ * h₂), ← symNuHom_apply, map_mul, symNuHom_apply,
             symNuHom_apply, nuComm_mul_nuComm_swap_comm h₁ g, nuComm_mul_nuComm_swap_comm h₂ g,
             hs₁ g, hs₂ g, one_mul]⟩,
      inv_mem' := fun {h} ⟨hh, hs⟩ ↦ by
        have hsinv (g : G) : nuComm g h⁻¹ * nuComm h⁻¹ g = 1 := by
          rw [nuComm_mul_nuComm_swap_comm g h⁻¹, ← symNuHom_apply, map_inv, symNuHom_apply,
            nuComm_mul_nuComm_swap_comm h g, hs g, inv_one]
        refine ⟨?_, hsinv⟩; have hswap := nuComm_mul_nuComm_swap h h⁻¹
        rw [hsinv h, mul_inv_cancel, nuComm_one_left, hh, inv_one, mul_one, one_mul] at hswap
        exact inv_eq_one.mp hswap.symm } := by
  rw [← closure_rcomm_eq_commutator, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
  exact ⟨by rw [← rcomm_nuComm_nuComm, rcomm_self],
    fun g ↦ by rw [nuComm_rcomm_right, ← nuComm_def, inv_mul_cancel]⟩
/-- Every element of $G'$ has trivial diagonal commutator $[g, g^\varphi] = 1$ in $\nu(G)$. -/
theorem nuComm_self_eq_one_of_mem_commutator {g : G} (hg : g ∈ _root_.commutator G) :
    nuComm g g = 1 := (commutator_le_annihilator hg).1
/-- If $h \in G'$, then $[g, h^\varphi][h, g^\varphi] = 1$ and $[h, h^\varphi] = 1$. -/
theorem nuComm_mul_nuComm_swap_eq_one_and_self_of_mem_commutator_right {h : G}
    (hh : h ∈ _root_.commutator G) (g : G) : nuComm g h * nuComm h g = 1 ∧ nuComm h h = 1 :=
  ⟨(commutator_le_annihilator hh).2 g, (commutator_le_annihilator hh).1⟩
/-- If $h \in G'$, then $[g, h^\varphi][h, g^\varphi] = 1$ for every $g \in G$. -/
theorem nuComm_mul_nuComm_swap_eq_one_of_mem_commutator_right {h : G}
    (hh : h ∈ _root_.commutator G) (g : G) : nuComm g h * nuComm h g = 1 :=
  (commutator_le_annihilator hh).2 g
/-- If $g \in G'$, then $[g, h^\varphi][h, g^\varphi] = 1$ and $[g, g^\varphi] = 1$. -/
theorem nuComm_mul_nuComm_swap_eq_one_and_self_of_mem_commutator_left {g : G}
    (hg : g ∈ _root_.commutator G) (h : G) : nuComm g h * nuComm h g = 1 ∧ nuComm g g = 1 := by
  rw [nuComm_mul_nuComm_swap_comm]
  exact nuComm_mul_nuComm_swap_eq_one_and_self_of_mem_commutator_right hg h
/-- If $g \in G'$, then $[g, h^\varphi][h, g^\varphi] = 1$ for every $h \in G$. -/
theorem nuComm_mul_nuComm_swap_eq_one_of_mem_commutator_left {g : G}
    (hg : g ∈ _root_.commutator G) (h : G) : nuComm g h * nuComm h g = 1 :=
  (nuComm_mul_nuComm_swap_eq_one_and_self_of_mem_commutator_left hg h).1
/-- The derived subgroup $G'$ lies in the kernel of `symNuHom h`. -/
theorem commutator_le_ker_symNuHom (h : G) : _root_.commutator G ≤ (symNuHom h).ker :=
  fun _ hx ↦ nuComm_mul_nuComm_swap_eq_one_of_mem_commutator_left hx h
/-- Diagonal commutators $[g, g^\varphi]$ depend only on the coset $g G'$ in $G / G'$. -/
theorem nuComm_self_eq_of_quotient_commutator_eq {g h : G}
    (hgh : (QuotientGroup.mk g : G ⧸ _root_.commutator G) = QuotientGroup.mk h) :
    nuComm g g = nuComm h h := by
  have hc : g⁻¹ * h ∈ _root_.commutator G := QuotientGroup.eq.mp hgh
  have hswap := nuComm_mul_nuComm_swap g (g⁻¹ * h)
  rw [show g * (g⁻¹ * h) = h by simp, nuComm_mul_nuComm_swap_eq_one_of_mem_commutator_right hc g,
    nuComm_self_eq_one_of_mem_commutator hc, inv_one, mul_one, eq_comm, mul_inv_eq_one] at hswap
  exact hswap.symm
/-- Diagonal commutators $[g, g^\varphi]$ depend only on `Abelianization.of g`. -/
theorem nuComm_self_eq_of_abelianization_eq {g h : G}
    (hgh : Group.Abelianization.of g = Group.Abelianization.of h) : nuComm g g = nuComm h h :=
  nuComm_self_eq_of_quotient_commutator_eq hgh
private lemma orderOf_symNu_dvd_orderOf_abelianization_left (g h : G) :
    orderOf (nuComm g h * nuComm h g) ∣ orderOf (Group.Abelianization.of g) := by
  rw [orderOf_dvd_iff_pow_eq_one, ← symNuHom_apply, ← map_pow]
  refine commutator_le_ker_symNuHom h ?_
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
/-- The order of $[g, h^\varphi][h, g^\varphi]$ divides $\gcd(o'(g), o'(h))$. -/
theorem orderOf_nuComm_mul_nuComm_swap_dvd_gcd (g h : G) : orderOf (nuComm g h * nuComm h g) ∣
    Nat.gcd (orderOf (Group.Abelianization.of g)) (orderOf (Group.Abelianization.of h)) := by
  refine Nat.dvd_gcd (orderOf_symNu_dvd_orderOf_abelianization_left g h) ?_
  rw [nuComm_mul_nuComm_swap_comm]; exact orderOf_symNu_dvd_orderOf_abelianization_left h g
/-- If either $o'(g)$ or $o'(h)$ is finite, $[g, h^\varphi][h, g^\varphi]$ has finite order. -/
theorem isOfFinOrder_nuComm_mul_nuComm_swap {g h : G}
    (hfin : IsOfFinOrder (Group.Abelianization.of g) ∨ IsOfFinOrder (Group.Abelianization.of h)) :
    IsOfFinOrder (nuComm g h * nuComm h g) := by
  rcases hfin with hg | hh
  · exact hg.mono (orderOf_symNu_dvd_orderOf_abelianization_left g h)
  · rw [nuComm_mul_nuComm_swap_comm]
    exact hh.mono (orderOf_symNu_dvd_orderOf_abelianization_left h g)
/-- Finite order and $\gcd(o'(g), o'(h))$ divisibility for $[g, h^\varphi][h, g^\varphi]$. -/
theorem nuComm_mul_nuComm_swap_finOrder_and_orderOf_dvd_gcd {g h : G}
    (hfin : IsOfFinOrder (Group.Abelianization.of g) ∨ IsOfFinOrder (Group.Abelianization.of h)) :
    IsOfFinOrder (nuComm g h * nuComm h g) ∧ orderOf (nuComm g h * nuComm h g) ∣
      Nat.gcd (orderOf (Group.Abelianization.of g)) (orderOf (Group.Abelianization.of h)) :=
  ⟨isOfFinOrder_nuComm_mul_nuComm_swap hfin, orderOf_nuComm_mul_nuComm_swap_dvd_gcd g h⟩
private lemma nuComm_inv_left_comm {x y : G} (hxy : x * y = y * x) :
    nuComm x⁻¹ y = (nuComm x y)⁻¹ := by
  have hyx : rconj y x = y := by rw [rconj_def, mul_assoc, ← hxy, inv_mul_cancel_left]
  have h := nuComm_mul_left x⁻¹ x y
  rw [inv_mul_cancel, nuComm_one_left, rconj_inv_left, rconj_self, hyx] at h
  exact eq_inv_of_mul_eq_one_left h.symm
private lemma nuComm_inv_right_comm {x y : G} (hxy : x * y = y * x) :
    nuComm x y⁻¹ = (nuComm x y)⁻¹ := by
  have hxy' : rconj x y = x := by rw [rconj_def, mul_assoc, hxy, inv_mul_cancel_left]
  have h := nuComm_mul_right x y⁻¹ y
  rw [inv_mul_cancel, nuComm_one_right, hxy', rconj_inv_left, rconj_self] at h
  exact eq_inv_of_mul_eq_one_right h.symm
/-- For commuting $x y = y x$, $[x^k, y^\varphi] = [x, y^\varphi]^k$ for $k \in \mathbb{N}$. -/
theorem nuComm_pow_left_comm {x y : G} (hxy : x * y = y * x) (k : ℕ) :
    nuComm (x ^ k) y = (nuComm x y) ^ k := by
  have hyx : rconj y x = y := by rw [rconj_def, mul_assoc, ← hxy, inv_mul_cancel_left]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, nuComm_mul_left, rconj_pow_left, rconj_self, hyx, ih]
/-- For commuting $x y = y x$, $[x, (y^k)^\varphi] = [x, y^\varphi]^k$ for $k \in \mathbb{N}$. -/
theorem nuComm_pow_right_comm {x y : G} (hxy : x * y = y * x) (k : ℕ) :
    nuComm x (y ^ k) = (nuComm x y) ^ k := by
  have hxy' : rconj x y = x := by rw [rconj_def, mul_assoc, hxy, inv_mul_cancel_left]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ', nuComm_mul_right, hxy', rconj_pow_left, rconj_self, ih]
/-- For commuting $x y = y x$, $[x^k, y^\varphi] = [x, y^\varphi]^k$ for $k \in \mathbb{Z}$. -/
theorem nuComm_zpow_left_comm {x y : G} (hxy : x * y = y * x) (k : ℤ) :
    nuComm (x ^ k) y = (nuComm x y) ^ k := by
  cases k with
  | ofNat n => simpa using nuComm_pow_left_comm hxy n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc,
      nuComm_inv_left_comm ((show Commute x y from hxy).pow_left (n + 1)).eq,
      nuComm_pow_left_comm hxy]
/-- For commuting $x y = y x$, $[x, (y^k)^\varphi] = [x, y^\varphi]^k$ for $k \in \mathbb{Z}$. -/
theorem nuComm_zpow_right_comm {x y : G} (hxy : x * y = y * x) (k : ℤ) :
    nuComm x (y ^ k) = (nuComm x y) ^ k := by
  cases k with
  | ofNat n => simpa using nuComm_pow_right_comm hxy n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc,
      nuComm_inv_right_comm ((show Commute x y from hxy).pow_right (n + 1)).eq,
      nuComm_pow_right_comm hxy]
/-- Left power identity $[g^k, g^\varphi] = [g, g^\varphi]^k$ for $k \in \mathbb{N}$. -/
theorem nuComm_pow_self_left (g : G) (k : ℕ) : nuComm (g ^ k) g = (nuComm g g) ^ k :=
  nuComm_pow_left_comm rfl k
/-- Right power identity $[g, (g^k)^\varphi] = [g, g^\varphi]^k$ for $k \in \mathbb{N}$. -/
theorem nuComm_pow_self_right (g : G) (k : ℕ) : nuComm g (g ^ k) = (nuComm g g) ^ k :=
  nuComm_pow_right_comm rfl k
/-- Left integer power identity $[g^k, g^\varphi] = [g, g^\varphi]^k$ for $k \in \mathbb{Z}$. -/
theorem nuComm_zpow_self_left (g : G) (k : ℤ) : nuComm (g ^ k) g = (nuComm g g) ^ k :=
  nuComm_zpow_left_comm rfl k
/-- Right integer power identity $[g, (g^k)^\varphi] = [g, g^\varphi]^k$ for $k \in \mathbb{Z}$. -/
theorem nuComm_zpow_self_right (g : G) (k : ℤ) : nuComm g (g ^ k) = (nuComm g g) ^ k :=
  nuComm_zpow_right_comm rfl k
/-- Quadratic power law $[h^n, (h^n)^\varphi] = [h, h^\varphi]^{n^2}$ for all $n \in \mathbb{N}$. -/
theorem nuComm_pow_self (h : G) (n : ℕ) : nuComm (h ^ n) (h ^ n) = (nuComm h h) ^ (n ^ 2) := by
  rw [nuComm_pow_left_comm ((Commute.refl h).pow_right n).eq, nuComm_pow_self_right, sq, pow_mul]
/-- Quadratic integer law $[h^n, (h^n)^\varphi] = [h, h^\varphi]^{n^2}$ ($n \in \mathbb{Z}$). -/
theorem nuComm_zpow_self (h : G) (n : ℤ) : nuComm (h ^ n) (h ^ n) = (nuComm h h) ^ (n ^ 2) := by
  rw [nuComm_zpow_left_comm ((Commute.refl h).zpow_right n).eq, nuComm_zpow_self_right, sq,
    zpow_mul]
/-- The order of $[h, h^\varphi]$ divides $\gcd(o'(h)^2, 2 o'(h))$. -/
theorem orderOf_nuComm_self_dvd_gcd (h : G) : orderOf (nuComm h h) ∣
    Nat.gcd (orderOf (Group.Abelianization.of h) ^ 2) (2 * orderOf (Group.Abelianization.of h))
      := by
  have hmem : h ^ orderOf (Group.Abelianization.of h) ∈ _root_.commutator G := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  refine Nat.dvd_gcd ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, ← nuComm_pow_self]
    exact nuComm_self_eq_one_of_mem_commutator hmem
  · rw [orderOf_dvd_iff_pow_eq_one, pow_mul, sq, ← symNuHom_apply, ← map_pow]
    exact commutator_le_ker_symNuHom h hmem
/-- If $o'(h)$ is finite, then $[h, h^\varphi]$ has finite order. -/
theorem isOfFinOrder_nuComm_self {h : G} (hfin : IsOfFinOrder (Group.Abelianization.of h)) :
    IsOfFinOrder (nuComm h h) := orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos
  ((orderOf_nuComm_self_dvd_gcd h).trans (Nat.gcd_dvd_right _ _))
  (Nat.mul_pos (by decide) hfin.orderOf_pos))
/-- If $o'(h)$ is finite, $[h, h^\varphi]$ has finite order dividing $\gcd(o'(h)^2, 2 o'(h))$. -/
theorem nuComm_self_finOrder_and_orderOf_dvd_gcd {h : G}
    (hfin : IsOfFinOrder (Group.Abelianization.of h)) :
    IsOfFinOrder (nuComm h h) ∧ orderOf (nuComm h h) ∣
      Nat.gcd (orderOf (Group.Abelianization.of h) ^ 2) (2 * orderOf (Group.Abelianization.of h)) :=
  ⟨isOfFinOrder_nuComm_self hfin, orderOf_nuComm_self_dvd_gcd h⟩
/-- If $o'(h)$ is odd, then the order of $[h, h^\varphi]$ divides $o'(h)$. -/
theorem orderOf_nuComm_self_dvd_of_odd {h : G} (hodd : Odd (orderOf (Group.Abelianization.of h))) :
    orderOf (nuComm h h) ∣ orderOf (Group.Abelianization.of h) := by
  have hdvd := orderOf_nuComm_self_dvd_gcd h; obtain ⟨k, hk⟩ := hodd
  have hcop : Nat.gcd (orderOf (Group.Abelianization.of h)) 2 = 1 := by
    rw [hk, Nat.gcd_comm, Nat.gcd_rec, show (2 * k + 1) % 2 = 1 by omega, Nat.gcd_one_left]
  rwa [pow_two, Nat.gcd_mul_right, hcop, one_mul] at hdvd
/-- If $o'(h)$ is odd, $[h, h^\varphi]$ has finite order dividing $o'(h)$. -/
theorem nuComm_self_finOrder_and_orderOf_dvd_of_odd {h : G}
    (hodd : Odd (orderOf (Group.Abelianization.of h))) :
    IsOfFinOrder (nuComm h h) ∧ orderOf (nuComm h h) ∣ orderOf (Group.Abelianization.of h) :=
  ⟨isOfFinOrder_nuComm_self (orderOf_pos_iff.mp hodd.pos), orderOf_nuComm_self_dvd_of_odd hodd⟩
end CommutatorAndOrderIdentities

end Papers.arxiv_2510_16178
