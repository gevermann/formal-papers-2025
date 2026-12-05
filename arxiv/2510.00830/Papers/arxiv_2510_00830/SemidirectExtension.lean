module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Clément, "Structure groups and
   second homology groups of linear Alexander quandles", arXiv:2510.00830,
   https://arxiv.org/abs/2510.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Homology
public import PaperLib.Algebra.Quandle.EnvelopingOrbit
public import PaperLib.Algebra.Quandle.Composition
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Semidirect Extension of the Structure Group of an Alexander Quandle

Formalization of Section 2 of *Structure groups and second homology groups of linear Alexander
quandles* (arXiv:2510.00830v1) under standard Lean axioms: semidirect product
$\mathbb{Z} \ltimes M$, central extension $1 \to K(X) \to \mathrm{As}(X) \to
\mathbb{Z} \ltimes M \to 1$, weight $1$-cocycle $\omega$, injectivity and center of
$\mathrm{As}(\mathrm{Al}(M, T))$, stabilizer kernel, orbit-power formulas for
$H_2^{\mathrm{Q}}(\mathrm{Al}(M, T))$, connectedness, sharp conditions for $K(X) \cong
H_2^{\mathrm{Q}}(X)$, and an infinite connected counterexample on $\mathbb{Z}[1/2]/\mathbb{Z}$
with $T(x) = 3x$.

## Main declarations

- `Papers.arxiv_2510_00830.asElem`, `Papers.arxiv_2510_00830.asGen`,
  `Papers.arxiv_2510_00830.rightAct`, `Papers.arxiv_2510_00830.degMulHom`,
  `Papers.arxiv_2510_00830.degHom`: structure-group generators, right action, and degree map.
- `Papers.arxiv_2510_00830.rightAutAction`, `Papers.arxiv_2510_00830.RightSemidirect`,
  `Papers.arxiv_2510_00830.mkSD`, `Papers.arxiv_2510_00830.fstSD`,
  `Papers.arxiv_2510_00830.sndSD`: semidirect product $\mathbb{Z} \ltimes M$ and arithmetic.
- `Papers.arxiv_2510_00830.extHom`, `Papers.arxiv_2510_00830.extHom_surjective`,
  `Papers.arxiv_2510_00830.weight`, `Papers.arxiv_2510_00830.asGen_injective`,
  `Papers.arxiv_2510_00830.asElem_mul_eq_mul_asElem`,
  `Papers.arxiv_2510_00830.iInf_envelStabilizer_eq_center`,
  `Papers.arxiv_2510_00830.extKernel`, `Papers.arxiv_2510_00830.extHom_isCentralExtension`:
  extension morphism, cocycle, injectivity, center, and centrality.
- `Papers.arxiv_2510_00830.envelStabilizer_inf_ker_eq_comap`,
  `Papers.arxiv_2510_00830.secondHomologyEquivFinsupp`,
  `Papers.arxiv_2510_00830.nonempty_secondHomology_equiv_fin`,
  `Papers.arxiv_2510_00830.orbitQuotientEquivCosets`,
  `Papers.arxiv_2510_00830.secondHomologyEquivStabilizerOfIsConnected`,
  `Papers.arxiv_2510_00830.additiveExtKernelEquivSecondHomologyOfIsConnected`,
  `Papers.arxiv_2510_00830.not_forall_isConnected_additive_extKernel_equiv_secondHomology`:
  stabilizer-kernel classification, orbit-power homology, sharp connected isomorphisms, and
  counterexample to unguarded $K(X) \cong H_2^{\mathrm{Q}}(X)$.
-/

public section

namespace Papers.arxiv_2510_00830

open scoped Quandles DirectSum

/-! ### Structure-Group Generators, Right Action, and Degree Morphism -/

section StructureGroupBasics

variable {Q : Type*} [Rack Q]

/-- Canonical structure-group generator $e_x = (\mathrm{toEnvelGroup}\ x)^{-1}$ satisfying
$e_a e_b = e_b e_{b \triangleright a}$. -/
def asElem (x : Q) : Rack.EnvelGroup Q := (Rack.toEnvelGroup Q x)⁻¹

/-- Definitional unfolding of `asElem`. -/
theorem asElem_def (x : Q) : asElem x = (Rack.toEnvelGroup Q x)⁻¹ := by rfl

/-- Inverting `asElem x` recovers `Rack.toEnvelGroup Q x`. -/
@[simp]
theorem inv_asElem (x : Q) : (asElem x)⁻¹ = Rack.toEnvelGroup Q x := by rw [asElem_def, inv_inv]

/-- Fundamental relation $e_a e_b = e_b e_{b \triangleright a}$ for `asElem`. -/
theorem asElem_mul_asElem (a b : Q) : asElem a * asElem b = asElem b * asElem (b ◃ a) := by
  rw [asElem_def, asElem_def, asElem_def, Rack.toEnvelGroup_act]; group

variable (Q) in
/-- The generators `asElem x` generate `Rack.EnvelGroup Q`. -/
@[simp]
theorem closure_range_asElem :
    Subgroup.closure (Set.range (asElem : Q → Rack.EnvelGroup Q)) = ⊤ := by
  rw [← top_le_iff, ← Rack.EnvelGroup.closure_range_toEnvelGroup Q, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩; rw [← inv_asElem x]
  exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨x, rfl⟩)

/-- Right action $x \cdot g$ of `Rack.EnvelGroup Q` on `Q`, defined as `Rack.envelAction g⁻¹ x`. -/
def rightAct (x : Q) (g : Rack.EnvelGroup Q) : Q := Rack.envelAction g⁻¹ x

/-- Definitional unfolding of `rightAct`. -/
theorem rightAct_def (x : Q) (g : Rack.EnvelGroup Q) :
    rightAct x g = Rack.envelAction g⁻¹ x := by rfl

/-- The identity element acts trivially under `rightAct`. -/
@[simp, grind =]
theorem rightAct_one (x : Q) : rightAct x (1 : Rack.EnvelGroup Q) = x := by simp [rightAct_def]

/-- Right-action composition law `rightAct x (g * h) = rightAct (rightAct x g) h`. -/
@[simp, grind =]
theorem rightAct_mul (x : Q) (g h : Rack.EnvelGroup Q) :
    rightAct x (g * h) = rightAct (rightAct x g) h := by
  simp [rightAct_def, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- Action of a generator `asElem b` under `rightAct`: $x \cdot e_b = b \triangleright x$. -/
@[simp, grind =]
theorem rightAct_asElem (x b : Q) : rightAct x (asElem b) = b ◃ x := by
  simp [rightAct_def, asElem_def]

/-- Action of `Rack.toEnvelGroup Q b` under `rightAct`. -/
@[simp, grind =]
theorem rightAct_toEnvelGroup (x b : Q) : rightAct x (Rack.toEnvelGroup Q b) = b ◃⁻¹ x := by
  apply (Rack.envelAction (Rack.toEnvelGroup Q b)).injective
  rw [rightAct_def, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Equiv.Perm.coe_one, id_eq, Rack.envelAction_prop, Rack.act_invAct_eq]

/-- Action of an inverse generator `(asElem b)⁻¹` under `rightAct`. -/
theorem rightAct_asElem_inv (x b : Q) : rightAct x (asElem b)⁻¹ = b ◃⁻¹ x := by
  rw [inv_asElem, rightAct_toEnvelGroup]

/-- Cancellation of `g` and `g⁻¹` under `rightAct`. -/
@[simp]
theorem rightAct_inv_cancel (x : Q) (g : Rack.EnvelGroup Q) :
    rightAct (rightAct x g) g⁻¹ = x := by rw [← rightAct_mul, mul_inv_cancel, rightAct_one]

/-- Cancellation of `g⁻¹` and `g` under `rightAct`. -/
@[simp]
theorem rightAct_inv_cancel' (x : Q) (g : Rack.EnvelGroup Q) :
    rightAct (rightAct x g⁻¹) g = x := by rw [← rightAct_mul, inv_mul_cancel, rightAct_one]

/-- Characterization of `Rack.envelStabilizer Q x` via `rightAct`. -/
theorem mem_envelStabilizer_iff_rightAct {x : Q} {g : Rack.EnvelGroup Q} :
    g ∈ Rack.envelStabilizer Q x ↔ rightAct x g = x := by
  rw [Rack.mem_envelStabilizer_iff, rightAct_def, map_inv, Equiv.Perm.inv_def,
    (Rack.envelAction g).symm_apply_eq, eq_comm]

variable (Q) in
/-- Multiplicative degree homomorphism $\mathrm{As}(Q) \to^* \mathrm{Multiplicative}\ \mathbb{Z}$
sending `asElem x` to `Multiplicative.ofAdd 1`. -/
def degMulHom : Rack.EnvelGroup Q →* Multiplicative ℤ where
  toFun w := (Rack.envelAugmentation Q w)⁻¹
  map_one' := by simp
  map_mul' u v := by simp [map_mul, mul_comm]

/-- Definitional unfolding of `degMulHom`. -/
theorem degMulHom_def (w : Rack.EnvelGroup Q) :
    degMulHom Q w = (Rack.envelAugmentation Q w)⁻¹ := by rfl

/-- Evaluation of `degMulHom Q` on `Rack.toEnvelGroup Q x`. -/
@[simp, grind =]
theorem degMulHom_toEnvelGroup (x : Q) :
    degMulHom Q (Rack.toEnvelGroup Q x) = Multiplicative.ofAdd (-1 : ℤ) := by simp [degMulHom_def]

/-- Evaluation of `degMulHom Q` on a structure-group generator `asElem x`. -/
@[simp, grind =]
theorem degMulHom_asElem (x : Q) :
    degMulHom Q (asElem x) = Multiplicative.ofAdd (1 : ℤ) := by simp [degMulHom_def, asElem_def]

/-- The kernel of `degMulHom Q` coincides with `(Rack.envelAugmentation Q).ker`. -/
@[simp]
theorem ker_degMulHom : (degMulHom Q).ker = (Rack.envelAugmentation Q).ker := by
  ext w; simp [degMulHom_def, MonoidHom.mem_ker]

variable (Q) in
/-- Degree map $\varepsilon : \mathrm{As}(Q) \to \mathbb{Z}$ sending `asElem x` to `1`. -/
def degHom (w : Rack.EnvelGroup Q) : ℤ := (degMulHom Q w).toAdd

/-- Definitional unfolding of `degHom`. -/
theorem degHom_def (w : Rack.EnvelGroup Q) : degHom Q w = (degMulHom Q w).toAdd := by rfl

/-- Relationship between `degHom Q w` and `Rack.envelAugmentation Q w`. -/
theorem degHom_eq_neg_toAdd_envelAugmentation (w : Rack.EnvelGroup Q) :
    degHom Q w = -(Rack.envelAugmentation Q w).toAdd := by rw [degHom_def, degMulHom_def, toAdd_inv]

/-- `degHom Q 1 = 0`. -/
@[simp] theorem degHom_one : degHom Q 1 = 0 := by simp [degHom_def]

/-- `degHom Q` is additive under multiplication in `Rack.EnvelGroup Q`. -/
@[simp] theorem degHom_mul (u v : Rack.EnvelGroup Q) :
    degHom Q (u * v) = degHom Q u + degHom Q v := by simp [degHom_def, map_mul]

/-- `degHom Q` negates inverses. -/
@[simp] theorem degHom_inv (u : Rack.EnvelGroup Q) :
    degHom Q u⁻¹ = -degHom Q u := by simp [degHom_def, map_inv]

/-- `degHom Q` scales integer powers. -/
@[simp] theorem degHom_zpow (u : Rack.EnvelGroup Q) (k : ℤ) :
    degHom Q (u ^ k) = k * degHom Q u := by simp [degHom_def, map_zpow]

/-- `degHom Q` scales natural-number powers. -/
@[simp] theorem degHom_pow (u : Rack.EnvelGroup Q) (n : ℕ) :
    degHom Q (u ^ n) = (n : ℤ) * degHom Q u := by simp [degHom_def, map_pow]

/-- `degHom Q (Rack.toEnvelGroup Q x) = -1`. -/
@[simp] theorem degHom_toEnvelGroup (x : Q) :
    degHom Q (Rack.toEnvelGroup Q x) = -1 := by simp [degHom_def]

/-- `degHom Q (asElem x) = 1`. -/
@[simp, grind =] theorem degHom_asElem (x : Q) :
    degHom Q (asElem x) = 1 := by simp [degHom_def]

/-- An element has degree zero iff it lies in `(Rack.envelAugmentation Q).ker`. -/
theorem degHom_eq_zero_iff (w : Rack.EnvelGroup Q) :
    degHom Q w = 0 ↔ w ∈ (Rack.envelAugmentation Q).ker := by
  rw [← ker_degMulHom, MonoidHom.mem_ker, degHom_def]
  exact ⟨fun h ↦ Multiplicative.toAdd.injective (by simpa using h), fun h ↦ by rw [h, toAdd_one]⟩

variable (Q) in
/-- Additive-tag version `Additive (Rack.EnvelGroup Q) →+ ℤ` of the degree morphism. -/
def degAddHom : Additive (Rack.EnvelGroup Q) →+ ℤ := (degMulHom Q).toAdditiveLeft

/-- Evaluation of `degAddHom Q` on `Additive.ofMul w`. -/
@[simp] theorem degAddHom_ofMul (w : Rack.EnvelGroup Q) :
    degAddHom Q (Additive.ofMul w) = degHom Q w := by rfl

end StructureGroupBasics

section AlexanderGenerators

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- Structure-group generator $e_a \in \mathrm{As}(\mathrm{Al}(M, T))$ for $a \in M$. -/
def asGen (a : M) : Rack.EnvelGroup (Quandle.AddAlexander M T) :=
  asElem (Quandle.AddAlexander.ofVal a)

/-- Definitional unfolding of `asGen`. -/
theorem asGen_def (a : M) : asGen M T a = asElem (Quandle.AddAlexander.ofVal a) := by rfl

/-- Inverse of `asGen M T a` equals `Rack.toEnvelGroup _ (.ofVal a)`. -/
@[simp]
theorem inv_asGen (a : M) :
    (asGen M T a)⁻¹ = Rack.toEnvelGroup (Quandle.AddAlexander M T) (.ofVal a) := by
  rw [asGen_def, inv_asElem]

/-- Braid relation $e_a e_b = e_b e_{T a + (1 - T) b}$ in `Rack.EnvelGroup (AddAlexander M T)`. -/
theorem asGen_mul_asGen (a b : M) :
    asGen M T a * asGen M T b = asGen M T b * asGen M T (T a + b - T b) := by
  simpa [asGen_def, Quandle.AddAlexander.act_eq] using
    asElem_mul_asElem (Quandle.AddAlexander.ofVal (φ := T) a) (.ofVal b)

/-- Degree of `asGen M T a` equals `1`. -/
@[simp, grind =] theorem degHom_asGen (a : M) :
    degHom (Quandle.AddAlexander M T) (asGen M T a) = 1 := by rw [asGen_def, degHom_asElem]

/-- Right action of `asGen M T b` on `x : Quandle.AddAlexander M T`. -/
@[simp, grind =]
theorem rightAct_asGen (x : Quandle.AddAlexander M T) (b : M) :
    rightAct x (asGen M T b) = Quandle.AddAlexander.ofVal (T x.val + b - T b) := by
  simp [asGen_def, Quandle.AddAlexander.act_eq]

end AlexanderGenerators

/-! ### Semidirect Product `ℤ ⋉ M` -/

section SemidirectProduct

/-- Right action of `Multiplicative ℤ` on `Multiplicative M` sending `ofAdd m` to
`T.toMultiplicative ^ m`. -/
def rightAutAction {M : Type*} [AddCommGroup M] (T : AddAut M) :
    Multiplicative ℤ →* MulAut (Multiplicative M) where
  toFun m := T.toMultiplicative ^ m.toAdd
  map_one' := by simp
  map_mul' m₁ m₂ := by simp [zpow_add]

/-- Definitional unfolding of `rightAutAction`. -/
theorem rightAutAction_def {M : Type*} [AddCommGroup M] (T : AddAut M) (m : Multiplicative ℤ) :
    rightAutAction T m = T.toMultiplicative ^ m.toAdd := by rfl

private theorem toMultiplicative_zpow_eq {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℤ) :
    T.toMultiplicative ^ m = AddEquiv.toMultiplicative (m • T) := by
  apply (MulAutMultiplicative M).injective
  have hT : MulAutMultiplicative M T.toMultiplicative = Multiplicative.ofAdd T := rfl
  have hm : MulAutMultiplicative M (AddEquiv.toMultiplicative (m • T)) =
      Multiplicative.ofAdd (m • T) := rfl
  rw [map_zpow, hT, hm, ← ofAdd_zsmul]

private theorem zsmul_addAut_add {M : Type*} [AddCommGroup M] (T : AddAut M) (k m : ℤ) (a : M) :
    (k • T) ((m • T) a) = ((k + m) • T) a := by rw [add_zsmul]; rfl

private theorem apply_zsmul_addAut {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℤ) (a : M) :
    T ((m • T) a) = ((1 + m) • T) a := by simpa using zsmul_addAut_add T 1 m a

private theorem zsmul_addAut_apply_T {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℤ) (a : M) :
    (m • T) (T a) = ((m + 1) • T) a := by simpa using zsmul_addAut_add T m 1 a

/-- Evaluation of `rightAutAction T (Multiplicative.ofAdd m)` on `Multiplicative.ofAdd a`. -/
@[simp, grind =]
theorem rightAutAction_ofAdd {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℤ) (a : M) :
    rightAutAction T (Multiplicative.ofAdd m) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((m • T) a) := by
  rw [rightAutAction_def, toAdd_ofAdd, toMultiplicative_zpow_eq]; rfl

/-- Semidirect product $\mathbb{Z} \ltimes M$ with multiplication
$(k, a)(m, b) = (k + m, T^m a + b)$, realized as the opposite of
`Multiplicative M ⋊[rightAutAction T] Multiplicative ℤ`. -/
abbrev RightSemidirect (M : Type*) [AddCommGroup M] (T : AddAut M) :=
  (Multiplicative M ⋊[rightAutAction T] Multiplicative ℤ)ᵐᵒᵖ

variable {M : Type*} [AddCommGroup M] {T : AddAut M}

/-- Constructor $(k, a) \in \mathbb{Z} \ltimes M$. -/
def mkSD (k : ℤ) (a : M) : RightSemidirect M T :=
  MulOpposite.op ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd k⟩

/-- Definitional unfolding of `mkSD`. -/
theorem mkSD_def (k : ℤ) (a : M) :
    (mkSD k a : RightSemidirect M T) =
      MulOpposite.op ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd k⟩ := by rfl

variable (M T) in
/-- First-coordinate projection `RightSemidirect M T →* Multiplicative ℤ`. -/
def fstSDMulHom : RightSemidirect M T →* Multiplicative ℤ where
  toFun α := α.unop.right
  map_one' := rfl
  map_mul' _ _ := mul_comm _ _

/-- First-coordinate projection `(k, a) ↦ k` on `RightSemidirect M T`. -/
def fstSD (α : RightSemidirect M T) : ℤ := (fstSDMulHom M T α).toAdd

/-- Definitional unfolding of `fstSD`. -/
theorem fstSD_def (α : RightSemidirect M T) : fstSD α = (fstSDMulHom M T α).toAdd := by rfl

/-- Second-coordinate projection `(k, a) ↦ a` on `RightSemidirect M T`. -/
def sndSD (α : RightSemidirect M T) : M := α.unop.left.toAdd

/-- Definitional unfolding of `sndSD`. -/
theorem sndSD_def (α : RightSemidirect M T) : sndSD α = α.unop.left.toAdd := by rfl

/-- First coordinate of `mkSD k a`. -/
@[simp, grind =] theorem fstSD_mkSD (k : ℤ) (a : M) : fstSD (mkSD (T := T) k a) = k := by rfl

/-- Second coordinate of `mkSD k a`. -/
@[simp, grind =] theorem sndSD_mkSD (k : ℤ) (a : M) : sndSD (mkSD (T := T) k a) = a := by rfl

/-- Reconstruction `mkSD (fstSD α) (sndSD α) = α`. -/
@[simp] theorem mkSD_fst_snd (α : RightSemidirect M T) : mkSD (fstSD α) (sndSD α) = α := by
  apply MulOpposite.unop_injective; apply SemidirectProduct.ext <;> rfl

/-- Extensionality for `RightSemidirect M T` in terms of `fstSD` and `sndSD`. -/
@[ext] theorem RightSemidirect.ext {α β : RightSemidirect M T}
    (hfst : fstSD α = fstSD β) (hsnd : sndSD α = sndSD β) : α = β := by
  rw [← mkSD_fst_snd α, ← mkSD_fst_snd β, hfst, hsnd]

/-- `fstSD 1 = 0`. -/
@[simp] theorem fstSD_one : fstSD (1 : RightSemidirect M T) = 0 := by rfl

/-- `fstSD` is additive under multiplication. -/
@[simp] theorem fstSD_mul (α β : RightSemidirect M T) :
    fstSD (α * β) = fstSD α + fstSD β := by simp [fstSD_def, map_mul]

/-- `fstSD` negates inverses. -/
@[simp] theorem fstSD_inv (α : RightSemidirect M T) :
    fstSD α⁻¹ = -fstSD α := by simp [fstSD_def, map_inv]

/-- `fstSD` scales integer powers. -/
@[simp] theorem fstSD_zpow (α : RightSemidirect M T) (k : ℤ) :
    fstSD (α ^ k) = k * fstSD α := by simp [fstSD_def, map_zpow]

/-- `fstSD` scales natural-number powers. -/
@[simp] theorem fstSD_pow (α : RightSemidirect M T) (n : ℕ) :
    fstSD (α ^ n) = (n : ℤ) * fstSD α := by simp [fstSD_def, map_pow]

variable (M T) in
/-- Additive-tag version `Additive (RightSemidirect M T) →+ ℤ` of `fstSD`. -/
def fstSDAddHom : Additive (RightSemidirect M T) →+ ℤ := (fstSDMulHom M T).toAdditiveLeft

/-- Identity element $(0, 0) = 1$ in $\mathbb{Z} \ltimes M$. -/
@[simp] theorem mkSD_zero_zero : (mkSD 0 0 : RightSemidirect M T) = 1 := by rfl

/-- Multiplication formula $(k, a)(m, b) = (k + m, T^m a + b)$ in $\mathbb{Z} \ltimes M$. -/
theorem mkSD_mul (k m : ℤ) (a b : M) :
    (mkSD k a : RightSemidirect M T) * mkSD m b = mkSD (k + m) ((m • T) a + b) := by
  apply MulOpposite.unop_injective; apply SemidirectProduct.ext
  · change Multiplicative.ofAdd b * rightAutAction T (Multiplicative.ofAdd m)
        (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((m • T) a + b)
    rw [rightAutAction_ofAdd, ← ofAdd_add, add_comm]
  · change Multiplicative.ofAdd m * Multiplicative.ofAdd k = Multiplicative.ofAdd (k + m)
    rw [← ofAdd_add, add_comm]

/-- Inverse formula $(k, a)^{-1} = (-k, -T^{-k} a)$ in $\mathbb{Z} \ltimes M$. -/
theorem mkSD_inv (k : ℤ) (a : M) :
    (mkSD k a : RightSemidirect M T)⁻¹ = mkSD (-k) (-((-k) • T) a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mkSD_mul, add_neg_cancel, add_neg_cancel, mkSD_zero_zero]

/-- Conjugation formula $\beta^{-1} \alpha \beta = (k, T^m a + (1 - T^k) b)$ in
$\mathbb{Z} \ltimes M$. -/
theorem mkSD_conj (k m : ℤ) (a b : M) :
    (mkSD m b : RightSemidirect M T)⁻¹ * mkSD k a * mkSD m b =
      mkSD k ((m • T) a + (b - (k • T) b)) := by
  rw [mkSD_inv, mkSD_mul, mkSD_mul]
  have hcomp : (m • T) ((k • T) ((-m • T) b)) = (k • T) b := by
    rw [zsmul_addAut_add, zsmul_addAut_add, show m + k + -m = k by abel]
  rw [show -m + k + m = k by abel]
  simp only [map_add, map_neg, hcomp]; abel_nf

/-- `sndSD 1 = 0`. -/
@[simp] theorem sndSD_one : sndSD (1 : RightSemidirect M T) = 0 := by rfl

/-- Multiplication formula for `sndSD`. -/
@[simp] theorem sndSD_mul (α β : RightSemidirect M T) :
    sndSD (α * β) = (fstSD β • T) (sndSD α) + sndSD β := by
  conv_lhs => rw [← mkSD_fst_snd α, ← mkSD_fst_snd β, mkSD_mul, sndSD_mkSD]

/-- Inverse formula for `sndSD`. -/
@[simp] theorem sndSD_inv (α : RightSemidirect M T) :
    sndSD α⁻¹ = -((-fstSD α • T) (sndSD α)) := by
  conv_lhs => rw [← mkSD_fst_snd α, mkSD_inv, sndSD_mkSD]

/-- Powers of `(mkSD 1 0 : RightSemidirect M T)` equal `mkSD k 0`. -/
@[simp]
theorem mkSD_one_zero_zpow (k : ℤ) :
    (mkSD 1 (0 : M) : RightSemidirect M T) ^ k = mkSD k 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add, ih, zpow_one, mkSD_mul, map_zero, zero_add]
  | pred n ih =>
    rw [zpow_sub, ih, zpow_one, mkSD_inv, map_zero, neg_zero, mkSD_mul, map_zero, zero_add,
      sub_eq_add_neg]

end SemidirectProduct

/-! ### Structure Group as an Extension -/

section ExtensionHom

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

private def extShelfHom :
    @ShelfHom (Quandle.AddAlexander M T) (Quandle.Conj (RightSemidirect M T)) _
      (@Quandle.toRack _ (Quandle.Conj.quandle (RightSemidirect M T))).toShelf :=
  @ShelfHom.mk (Quandle.AddAlexander M T) (Quandle.Conj (RightSemidirect M T)) _
    (@Quandle.toRack _ (Quandle.Conj.quandle (RightSemidirect M T))).toShelf
    (fun x ↦ (mkSD 1 x.val : RightSemidirect M T)⁻¹) fun {x y} ↦ by
      change (mkSD 1 (x ◃ y).val : RightSemidirect M T)⁻¹ =
        (mkSD 1 x.val)⁻¹ * (mkSD 1 y.val)⁻¹ * ((mkSD 1 x.val)⁻¹)⁻¹
      rw [inv_inv, inv_eq_iff_eq_inv]
      have hinv : ((mkSD 1 x.val : RightSemidirect M T)⁻¹ * (mkSD 1 y.val)⁻¹ *
          mkSD 1 x.val)⁻¹ = (mkSD 1 x.val)⁻¹ * mkSD 1 y.val * mkSD 1 x.val := by group
      rw [hinv, mkSD_conj, one_zsmul, Quandle.AddAlexander.act_eq,
        Quandle.AddAlexander.val_ofVal]
      congr 1; abel

/-- Canonical group homomorphism `Rack.EnvelGroup (Quandle.AddAlexander M T) →* RightSemidirect M T`
sending each generator `asGen M T a` to `mkSD 1 a`. -/
def extHom : Rack.EnvelGroup (Quandle.AddAlexander M T) →* RightSemidirect M T :=
  Rack.toEnvelGroup.map (extShelfHom M T)

/-- Action of `extHom M T` on a generator `Rack.toEnvelGroup _ x`. -/
theorem extHom_toEnvelGroup (x : Quandle.AddAlexander M T) :
    extHom M T (Rack.toEnvelGroup (Quandle.AddAlexander M T) x) =
      (mkSD 1 x.val : RightSemidirect M T)⁻¹ := by
  rw [extHom, Rack.toEnvelGroup.map_toEnvelGroup]; rfl

/-- Action of `extHom M T` on a generator `asGen M T a` equals `mkSD 1 a`. -/
@[simp, grind =]
theorem extHom_asGen (a : M) : extHom M T (asGen M T a) = mkSD 1 a := by
  rw [asGen_def, asElem_def, map_inv, extHom_toEnvelGroup, inv_inv,
    Quandle.AddAlexander.val_ofVal]

/-- Surjectivity of `extHom M T` via the explicit preimage $e_0^{k - 1} e_a \mapsto (k, a)$. -/
theorem extHom_surjective : Function.Surjective (extHom M T) := by
  intro α
  refine ⟨asGen M T 0 ^ (fstSD α - 1) * asGen M T (sndSD α), ?_⟩
  rw [map_mul, map_zpow, extHom_asGen, extHom_asGen, mkSD_one_zero_zpow, mkSD_mul,
    map_zero, zero_add, sub_add_cancel, mkSD_fst_snd]

/-- Composing `extHom M T` with `fstSDMulHom M T` recovers `degMulHom`. -/
theorem fstSDMulHom_comp_extHom :
    (fstSDMulHom M T).comp (extHom M T) = degMulHom (Quandle.AddAlexander M T) := by
  apply Rack.EnvelGroup.hom_ext
  intro x; rw [MonoidHom.comp_apply, extHom_toEnvelGroup, map_inv, degMulHom_toEnvelGroup]; rfl

/-- Composing `extHom M T` with `fstSD` recovers `degHom`. -/
@[simp]
theorem fstSD_extHom_eq_degHom (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    fstSD (extHom M T g) = degHom (Quandle.AddAlexander M T) g := by
  rw [fstSD_def, degHom_def, ← MonoidHom.comp_apply (fstSDMulHom M T), fstSDMulHom_comp_extHom]

/-- Weight map $\omega : \mathrm{As}(\mathrm{Al}(M, T)) \to M$, the second coordinate of
`extHom M T`. -/
def weight (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) : M := sndSD (extHom M T g)

/-- Definitional unfolding of `weight`. -/
theorem weight_def (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    weight M T g = sndSD (extHom M T g) := by rfl

/-- `extHom M T g` decomposes as `mkSD (degHom _ g) (weight M T g)`. -/
theorem extHom_eq_mkSD (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    extHom M T g = mkSD (degHom (Quandle.AddAlexander M T) g) (weight M T g) := by
  rw [← fstSD_extHom_eq_degHom M T g, weight_def, mkSD_fst_snd]

/-- `weight M T 1 = 0`. -/
@[simp] theorem weight_one : weight M T 1 = 0 := by simp [weight_def]

/-- Weight of a generator `asGen M T a` equals `a`. -/
@[simp, grind =] theorem weight_asGen (a : M) :
    weight M T (asGen M T a) = a := by simp [weight_def]

/-- Weight of `Rack.toEnvelGroup _ x` equals `-(T.symm x.val)`. -/
theorem weight_toEnvelGroup (x : Quandle.AddAlexander M T) :
    weight M T (Rack.toEnvelGroup (Quandle.AddAlexander M T) x) = -(T.symm x.val) := by
  rw [weight_def, extHom_toEnvelGroup, mkSD_inv, sndSD_mkSD, neg_one_zsmul]; rfl

/-- The $1$-cocycle identity $\omega(gh) = T^{\varepsilon(h)}(\omega(g)) + \omega(h)$. -/
theorem weight_mul (g h : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    weight M T (g * h) =
      (degHom (Quandle.AddAlexander M T) h • T) (weight M T g) + weight M T h := by
  simp [weight_def, map_mul]

/-- Weight of an inverse `weight M T g⁻¹ = -((-degHom _ g • T) (weight M T g))`. -/
theorem weight_inv (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    weight M T g⁻¹ = -((-degHom (Quandle.AddAlexander M T) g • T) (weight M T g)) := by
  simp [weight_def, map_inv]

/-- Weight of `asGen M T a * asGen M T b` equals `T a + b`. -/
theorem weight_asGen_mul_asGen (a b : M) :
    weight M T (asGen M T a * asGen M T b) = T a + b := by
  rw [weight_mul, weight_asGen, weight_asGen, degHom_asGen, one_zsmul]

/-- Alexander quandles are injective: `asGen M T` is injective. -/
theorem asGen_injective : Function.Injective (asGen M T) :=
  Function.LeftInverse.injective (weight_asGen M T)

/-- Equivalently, `Rack.toEnvelGroup (Quandle.AddAlexander M T)` is injective. -/
theorem toEnvelGroup_addAlexander_injective :
    Function.Injective (Rack.toEnvelGroup (Quandle.AddAlexander M T)) := by
  intro x y hxy
  have hgen : asGen M T x.val = asGen M T y.val := by simp [asGen_def, asElem_def, hxy]
  exact (Quandle.AddAlexander.equiv M T).injective (asGen_injective M T hgen)

/-- Kernel $K(\mathrm{Al}(M, T)) = \ker(f)$ of the extension `extHom M T`. -/
def extKernel : Subgroup (Rack.EnvelGroup (Quandle.AddAlexander M T)) := (extHom M T).ker

/-- Definitional unfolding of `extKernel`. -/
theorem extKernel_def : extKernel M T = (extHom M T).ker := by rfl

/-- Membership in `extKernel M T` is characterized by vanishing degree and weight. -/
@[simp, grind =]
theorem mem_extKernel_iff {g : Rack.EnvelGroup (Quandle.AddAlexander M T)} :
    g ∈ extKernel M T ↔
      degHom (Quandle.AddAlexander M T) g = 0 ∧ weight M T g = 0 := by
  rw [extKernel_def, MonoidHom.mem_ker, extHom_eq_mkSD, ← mkSD_zero_zero (M := M) (T := T)]
  exact ⟨fun h ↦ ⟨by simpa using congrArg fstSD h, by simpa using congrArg sndSD h⟩,
    fun ⟨hd, hw⟩ ↦ by rw [hd, hw]⟩

end ExtensionHom

section ConjugationAndCenter

/-- For any quandle `Q`, $e_x g = g e_{x \cdot g}$ for all $x \in Q$ and $g \in \mathrm{As}(Q)$. -/
theorem asElem_mul_eq_mul_asElem {Q : Type*} [Quandle Q] (x : Q) (g : Rack.EnvelGroup Q) :
    asElem x * g = g * asElem (rightAct x g) := by
  have hconj := congrArg Inv.inv (Rack.conj_toEnvelGroup g⁻¹ x)
  simp only [inv_inv, Rack.envelAutAction_apply_eq_envelAction, mul_inv_rev] at hconj
  rw [asElem_def, asElem_def, rightAct_def, ← hconj]; group

/-- Alexander-quandle specialization of `asElem_mul_eq_mul_asElem` in terms of `asGen`. -/
theorem asGen_mul_eq_mul_asGen (M : Type*) [AddCommGroup M] (T : AddAut M) (a : M)
    (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    asGen M T a * g = g * asGen M T (rightAct (Quandle.AddAlexander.ofVal a) g).val := by
  simpa [asGen_def] using asElem_mul_eq_mul_asElem (Quandle.AddAlexander.ofVal (φ := T) a) g

/-- The intersection of all stabilizers $\bigcap_{x \in X} \mathrm{Stab}_{\mathrm{As}(X)}(x)$
equals the center $Z(\mathrm{As}(X))$ for $X = \mathrm{Al}(M, T)$. -/
theorem iInf_envelStabilizer_eq_center (M : Type*) [AddCommGroup M] (T : AddAut M) :
    (⨅ x : Quandle.AddAlexander M T, Rack.envelStabilizer (Quandle.AddAlexander M T) x) =
      Subgroup.center (Rack.EnvelGroup (Quandle.AddAlexander M T)) := by
  apply le_antisymm
  · intro g hg; rw [Subgroup.mem_iInf] at hg; rw [Subgroup.mem_center_iff]; intro u
    have hu : u ∈ Subgroup.closure (Set.range (asElem : Quandle.AddAlexander M T → _)) := by
      rw [closure_range_asElem]; trivial
    induction hu using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      have hcomm := asElem_mul_eq_mul_asElem x g
      rwa [mem_envelStabilizer_iff_rightAct.mp (hg x)] at hcomm
    | one => simp
    | mul _ _ _ _ iha ihb => rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
    | inv a _ iha =>
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, iha, mul_assoc, mul_inv_cancel, mul_one]
  · intro g hg; rw [Subgroup.mem_iInf]; intro x; rw [mem_envelStabilizer_iff_rightAct]
    have hcent := Subgroup.mem_center_iff.mp hg (asElem x)
    have hto : Rack.toEnvelGroup (Quandle.AddAlexander M T) (rightAct x g) =
        Rack.toEnvelGroup (Quandle.AddAlexander M T) x := by
      simpa [asElem_def] using
        congrArg Inv.inv (mul_left_cancel ((asElem_mul_eq_mul_asElem x g).symm.trans hcent))
    exact toEnvelGroup_addAlexander_injective M T hto

end ConjugationAndCenter

/-! ### Centrality, Stabilizer Kernel, and Second Homology -/

section ActionAndCentrality

variable {M : Type*} [AddCommGroup M] {T : AddAut M}

/-- Explicit formula for the right action of `Rack.EnvelGroup (AddAlexander M T)`:
$(x \cdot g).\mathrm{val} = T^{\varepsilon(g)}(x.\mathrm{val}) + (\omega(g) - T(\omega(g)))$. -/
theorem rightAct_addAlexander_val (x : Quandle.AddAlexander M T)
    (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    (rightAct x g).val =
      (degHom (Quandle.AddAlexander M T) g • T) x.val +
        (weight M T g - T (weight M T g)) := by
  have hg : g ∈ Subgroup.closure (Set.range (asElem : Quandle.AddAlexander M T → _)) := by
    rw [closure_range_asElem]; trivial
  revert x
  induction hg using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨b, rfl⟩ := hu; intro x
    have hgen : asElem b = asGen M T b.val := by rw [asGen_def, Quandle.AddAlexander.ofVal_val]
    rw [hgen, rightAct_asGen, Quandle.AddAlexander.val_ofVal, degHom_asGen, one_zsmul,
      weight_asGen]; abel
  | one => intro x; simp
  | mul u v _ _ ihu ihv =>
    intro x
    rw [rightAct_mul, ihv, ihu, degHom_mul, weight_mul, map_add, map_sub, map_add,
      zsmul_addAut_add, zsmul_addAut_apply_T, apply_zsmul_addAut,
      add_comm (degHom _ v) (degHom _ u), add_comm (1 : ℤ) (degHom _ v)]; abel
  | inv u _ ihu =>
    intro x
    have hinv := ihu (rightAct x u⁻¹); rw [rightAct_inv_cancel'] at hinv
    have happly := congrArg (fun m ↦ (-degHom (Quandle.AddAlexander M T) u • T) m) hinv
    rw [map_add, zsmul_addAut_add, neg_add_cancel, zero_zsmul, AddAut.zero_apply] at happly
    rw [eq_sub_of_add_eq happly.symm, degHom_inv, weight_inv, map_neg, map_sub,
      apply_zsmul_addAut, zsmul_addAut_apply_T, add_comm (1 : ℤ) (-degHom _ u)]; abel

/-- Value of `rightAct x g` as `Quandle.AddAlexander.ofVal`. -/
theorem rightAct_addAlexander (x : Quandle.AddAlexander M T)
    (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    rightAct x g = Quandle.AddAlexander.ofVal
      ((degHom (Quandle.AddAlexander M T) g • T) x.val +
        (weight M T g - T (weight M T g))) :=
  Quandle.AddAlexander.ext (rightAct_addAlexander_val x g)

variable (M T) in
/-- The kernel `extKernel M T` lies in the center of `Rack.EnvelGroup (AddAlexander M T)`. -/
theorem extKernel_le_center :
    extKernel M T ≤ Subgroup.center (Rack.EnvelGroup (Quandle.AddAlexander M T)) := by
  rw [← iInf_envelStabilizer_eq_center M T, le_iInf_iff]
  intro x g hg; rw [mem_extKernel_iff] at hg; rw [mem_envelStabilizer_iff_rightAct]; ext
  simp [rightAct_addAlexander_val, hg.1, hg.2]

variable (M T) in
/-- The extension $1 \to K(\mathrm{Al}(M, T)) \to \mathrm{As}(\mathrm{Al}(M, T)) \xrightarrow{f}
\mathbb{Z} \ltimes M \to 1$ is central. -/
theorem extHom_isCentralExtension : (extHom M T).IsCentralExtension :=
  ⟨extHom_surjective M T, extKernel_le_center M T⟩

end ActionAndCentrality

section StabilizerKernel

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- Subgroup of `RightSemidirect M T` consisting of pairs `(0, a)` with
$a \in \ker(\mathrm{id} - T)$. -/
def fixedWeightZeroSubgroup : Subgroup (RightSemidirect M T) where
  carrier := { α | fstSD α = 0 ∧ sndSD α ∈ (AddMonoidHom.id M - T.toAddMonoidHom).ker }
  one_mem' := ⟨rfl, AddSubgroup.zero_mem _⟩
  mul_mem' {α β} hα hβ := by
    refine ⟨by simp [hα.1, hβ.1], ?_⟩
    rw [sndSD_mul, hβ.1, zero_zsmul, AddAut.zero_apply]; exact AddSubgroup.add_mem _ hα.2 hβ.2
  inv_mem' {α} hα := by
    refine ⟨by simp [hα.1], ?_⟩
    rw [sndSD_inv, hα.1, neg_zero, zero_zsmul, AddAut.zero_apply]; exact AddSubgroup.neg_mem _ hα.2

/-- Membership characterization for `fixedWeightZeroSubgroup M T`. -/
@[simp, grind =]
theorem mem_fixedWeightZeroSubgroup_iff {α : RightSemidirect M T} :
    α ∈ fixedWeightZeroSubgroup M T ↔ fstSD α = 0 ∧ sndSD α - T (sndSD α) = 0 := by
  simp [fixedWeightZeroSubgroup, AddMonoidHom.mem_ker]

/-- Membership characterization for
`Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker`. -/
theorem mem_envelStabilizer_inf_ker_iff (x₀ : Quandle.AddAlexander M T)
    {g : Rack.EnvelGroup (Quandle.AddAlexander M T)} :
    g ∈ Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker ↔
      weight M T g - T (weight M T g) = 0 ∧
        degHom (Quandle.AddAlexander M T) g = 0 := by
  rw [Subgroup.mem_inf, mem_envelStabilizer_iff_rightAct, ← degHom_eq_zero_iff]
  constructor
  · rintro ⟨hstab, hdeg⟩
    have hval := congrArg Quandle.AddAlexander.val hstab
    rw [rightAct_addAlexander_val, hdeg, zero_zsmul, AddAut.zero_apply] at hval
    exact ⟨add_left_cancel (hval.trans (add_zero x₀.val).symm), hdeg⟩
  · rintro ⟨hfix, hdeg⟩; refine ⟨Quandle.AddAlexander.ext ?_, hdeg⟩
    rw [rightAct_addAlexander_val, hdeg, zero_zsmul, AddAut.zero_apply, hfix, add_zero]

/-- Explicit `Subgroup.comap` equality for
`Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker`. -/
theorem envelStabilizer_inf_ker_eq_comap (x₀ : Quandle.AddAlexander M T) :
    Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker =
      Subgroup.comap (extHom M T) (fixedWeightZeroSubgroup M T) := by
  ext g
  rw [mem_envelStabilizer_inf_ker_iff M T x₀, Subgroup.mem_comap,
    mem_fixedWeightZeroSubgroup_iff, fstSD_extHom_eq_degHom, weight_def, and_comm]

/-- On `(Rack.envelAugmentation _).ker`, `weight` restricts to a multiplicative homomorphism
`weightKerHom M T : ↥(envelAugmentation _).ker →* Multiplicative M`. -/
def weightKerHom :
    ↥(Rack.envelAugmentation (Quandle.AddAlexander M T)).ker →* Multiplicative M where
  toFun g := Multiplicative.ofAdd (weight M T g.1)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hdeg := (degHom_eq_zero_iff g₂.1).mpr g₂.2
    change Multiplicative.ofAdd (weight M T (g₁.1 * g₂.1)) =
      Multiplicative.ofAdd (weight M T g₁.1) * Multiplicative.ofAdd (weight M T g₂.1)
    rw [weight_mul, hdeg, zero_zsmul, AddAut.zero_apply, ofAdd_add]

/-- Evaluation of `weightKerHom M T`. -/
@[simp, grind =]
theorem weightKerHom_apply (g : ↥(Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) :
    weightKerHom M T g = Multiplicative.ofAdd (weight M T g.1) := by rfl

/-- Additive-tag version of `weightKerHom M T`. -/
def weightKerAddHom :
    Additive ↥(Rack.envelAugmentation (Quandle.AddAlexander M T)).ker →+ M :=
  (weightKerHom M T).toAdditiveLeft

/-- Evaluation of `weightKerAddHom M T`. -/
@[simp, grind =]
theorem weightKerAddHom_ofMul (g : ↥(Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) :
    weightKerAddHom M T (Additive.ofMul g) = weight M T g.1 := by rfl

/-- Preimage characterization inside `(Rack.envelAugmentation _).ker`:
`(envelStabilizer _ x₀).subgroupOf (envelAugmentation _).ker` equals the preimage of
`(AddMonoidHom.id M - T.toAddMonoidHom).ker` under `weightKerHom M T`. -/
theorem envelStabilizer_subgroupOf_ker_eq_comap (x₀ : Quandle.AddAlexander M T) :
    (Rack.envelStabilizer (Quandle.AddAlexander M T) x₀).subgroupOf
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker =
      Subgroup.comap (weightKerHom M T)
        (AddMonoidHom.id M - T.toAddMonoidHom).ker.toSubgroup := by
  ext ⟨g, hg⟩
  have hdeg : degHom (Quandle.AddAlexander M T) g = 0 := (degHom_eq_zero_iff g).mpr hg
  have hmem := mem_envelStabilizer_inf_ker_iff M T x₀ (g := g)
  simp only [Subgroup.mem_inf, hg, and_true, hdeg] at hmem
  simp [Subgroup.mem_subgroupOf, Subgroup.mem_comap, hmem]

/-- Additive-subgroup preimage characterization on `Additive ↥(Rack.envelAugmentation _).ker`. -/
theorem addSubgroup_envelStabilizer_subgroupOf_ker_eq_comap (x₀ : Quandle.AddAlexander M T) :
    Subgroup.toAddSubgroup
        ((Rack.envelStabilizer (Quandle.AddAlexander M T) x₀).subgroupOf
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) =
      AddSubgroup.comap (weightKerAddHom M T)
        (AddMonoidHom.id M - T.toAddMonoidHom).ker := by
  ext x
  have hker := (Additive.toMul x).2
  have h := mem_envelStabilizer_inf_ker_iff M T x₀ (g := (Additive.toMul x).1)
  simp only [Subgroup.mem_inf, hker, and_true, (degHom_eq_zero_iff _).mpr hker] at h
  simpa [Additive.mem_toAddSubgroup, Subgroup.mem_subgroupOf, AddSubgroup.mem_comap,
    ← weightKerAddHom_ofMul M T (Additive.toMul x)] using h

/-- Independence of `x₀` for `Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker`. -/
theorem envelStabilizer_inf_ker_eq (x₀ x₁ : Quandle.AddAlexander M T) :
    Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker =
      Rack.envelStabilizer (Quandle.AddAlexander M T) x₁ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker := by
  rw [envelStabilizer_inf_ker_eq_comap M T x₀, envelStabilizer_inf_ker_eq_comap M T x₁]

/-- `Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker` equals
`(⨅ x, Rack.envelStabilizer _ x) ⊓ (Rack.envelAugmentation _).ker`. -/
theorem envelStabilizer_inf_ker_eq_iInf_inf_ker (x₀ : Quandle.AddAlexander M T) :
    Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker =
      (⨅ x : Quandle.AddAlexander M T, Rack.envelStabilizer (Quandle.AddAlexander M T) x) ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf]
  refine ⟨fun ⟨hx₀, hker⟩ ↦ ⟨fun x ↦ ?_, hker⟩, fun ⟨hx, hker⟩ ↦ ⟨hx x₀, hker⟩⟩
  exact ((envelStabilizer_inf_ker_eq M T x x₀).ge ⟨hx₀, hker⟩).1

/-- `Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker` lies in the center of
`Rack.EnvelGroup (AddAlexander M T)`. -/
theorem envelStabilizer_inf_ker_le_center (x₀ : Quandle.AddAlexander M T) :
    Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker ≤
      Subgroup.center (Rack.EnvelGroup (Quandle.AddAlexander M T)) := by
  rw [envelStabilizer_inf_ker_eq_iInf_inf_ker M T x₀, ← iInf_envelStabilizer_eq_center M T]
  exact inf_le_left

/-- `Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker` is commutative. -/
theorem isMulCommutative_envelStabilizer_inf_ker (x₀ : Quandle.AddAlexander M T) :
    IsMulCommutative
      ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) :=
  IsMulCommutative.of_comm fun a b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (envelStabilizer_inf_ker_le_center M T x₀ b.2) a.1)

end StabilizerKernel

section SecondHomologyPower

private noncomputable def directSumEquivFinsupp (ι A : Type*) [AddCommMonoid A] :
    (⨁ _ : ι, A) ≃+ (ι →₀ A) := by
  classical
  exact
    { toFun := DirectSum.toAddMonoid fun i ↦ Finsupp.singleAddHom i
      invFun := Finsupp.liftAddHom fun i ↦ DirectSum.of _ i
      left_inv := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp
        | of i v =>
          rw [DirectSum.toAddMonoid_of, Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single]
        | add d₁ d₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
      right_inv := fun f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
        | single i v =>
          rw [Finsupp.liftAddHom_apply_single, DirectSum.toAddMonoid_of,
            Finsupp.singleAddHom_apply]
      map_add' := fun d₁ d₂ ↦ map_add _ d₁ d₂ }

private noncomputable def finsuppMapAddEquiv {ι A B : Type*} [AddZeroClass A] [AddZeroClass B]
    (e : A ≃+ B) : (ι →₀ A) ≃+ (ι →₀ B) where
  toEquiv := Finsupp.mapRange.equiv e.toEquiv e.map_zero
  map_add' f g := Finsupp.ext fun i ↦ map_add e (f i) (g i)

private def piCongrAddEquiv {κ ι A : Type*} [Add A] (e : κ ≃ ι) : (κ → A) ≃+ (ι → A) where
  toFun f i := f (e.symm i)
  invFun g k := g (e k)
  left_inv f := funext fun k ↦ congrArg f (e.symm_apply_apply k)
  right_inv g := funext fun i ↦ congrArg g (e.apply_symm_apply i)
  map_add' _ _ := rfl

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

private noncomputable def stabKerAbelianEquiv (x₀ x₁ : Quandle.AddAlexander M T) :
    Additive (Group.Abelianization
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₁ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) ≃+
      Additive (Group.Abelianization
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) :=
  MulEquiv.toAdditive
    (MulEquiv.abelianizationCongr (MulEquiv.subgroupCongr (envelStabilizer_inf_ker_eq M T x₁ x₀)))

private noncomputable def stabKerAbelianEquivSelf (x₀ : Quandle.AddAlexander M T) :
    Additive (Group.Abelianization
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) ≃+
      Additive
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) :=
  let _ := isMulCommutative_envelStabilizer_inf_ker M T x₀
  let _ : CommGroup
      ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) :=
    Group.commGroupOfCenterEqTop Subgroup.center_eq_top
  MulEquiv.toAdditive Group.Abelianization.equivOfComm.symm

/-- Direct-sum form of Eisermann's formula for `Quandle.AddAlexander M T`: $H_2^{\mathrm{Q}}(X)$
is isomorphic to the direct sum over $\mathrm{Inn}(X)$-orbits of copies of the abelianized
stabilizer intersection at any basepoint `x₀`. -/
noncomputable def secondHomologyEquivDirectSum (x₀ : Quandle.AddAlexander M T) :
    Quandle.SecondHomology (Quandle.AddAlexander M T) ≃+
      ⨁ _ : MulAction.orbitRel.Quotient
          (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T),
        Additive (Group.Abelianization
          ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
            (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) := by
  classical
  refine (Quandle.eisermannSecondHomologyEquiv (Quandle.AddAlexander M T)
    Quotient.out Quotient.out_eq).trans ?_
  exact
    { toFun := DirectSum.toAddMonoid fun 𝒪 ↦
        (DirectSum.of _ 𝒪).comp (stabKerAbelianEquiv M T x₀ 𝒪.out).toAddMonoidHom
      invFun := DirectSum.toAddMonoid fun 𝒪 ↦
        (DirectSum.of _ 𝒪).comp (stabKerAbelianEquiv M T x₀ 𝒪.out).symm.toAddMonoidHom
      left_inv := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp
        | of _ _ => simp [DirectSum.toAddMonoid_of]
        | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
      right_inv := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp
        | of _ _ => simp [DirectSum.toAddMonoid_of]
        | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
      map_add' := fun d₁ d₂ ↦ map_add _ d₁ d₂ }

/-- General `Finsupp` isomorphism for arbitrary `M`:
$H_2^{\mathrm{Q}}(\mathrm{Al}(M, T)) \simeq+ (\mathrm{Orb}(X) \to_0 (\mathrm{Stab}(x_0) \cap
\ker(\varepsilon)))$. -/
noncomputable def secondHomologyEquivFinsupp (x₀ : Quandle.AddAlexander M T) :
    Quandle.SecondHomology (Quandle.AddAlexander M T) ≃+
      (MulAction.orbitRel.Quotient
          (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T) →₀
        Additive
          ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
            (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) :=
  (secondHomologyEquivDirectSum M T x₀).trans
    ((directSumEquivFinsupp _ _).trans (finsuppMapAddEquiv (stabKerAbelianEquivSelf M T x₀)))

/-- Orbit-reindexed product form of Eisermann's formula given `Orb ≃ ι` with `[Finite ι]`. -/
noncomputable def secondHomologyEquivPiOfEquiv {ι : Type*} [Finite ι]
    (e : MulAction.orbitRel.Quotient
      (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T) ≃ ι)
    (x₀ : Quandle.AddAlexander M T) :
    Quandle.SecondHomology (Quandle.AddAlexander M T) ≃+
      (ι → Additive
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) :=
  let _ := Finite.of_equiv ι e.symm
  (secondHomologyEquivFinsupp M T x₀).trans
    (Finsupp.addEquivFunOnFinite.trans (piCongrAddEquiv e))

/-- Explicit `Fin m` product form of $H_2^{\mathrm{Q}}(\mathrm{Al}(M, T))$ given `Orb ≃ Fin m`. -/
noncomputable def secondHomologyEquivFinOfEquiv {m : ℕ}
    (e : MulAction.orbitRel.Quotient
      (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T) ≃ Fin m)
    (x₀ : Quandle.AddAlexander M T) :
    Quandle.SecondHomology (Quandle.AddAlexander M T) ≃+
      (Fin m → Additive
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker)) :=
  secondHomologyEquivPiOfEquiv M T e x₀

/-- Finite-orbit form of $H_2^{\mathrm{Q}}(\mathrm{Al}(M, T))$ when the orbit quotient has
cardinality `m`: $H_2^{\mathrm{Q}}(X) \cong (\mathrm{Stab}_{\mathrm{As}(X)}(0) \cap
\ker(\varepsilon))^m$. -/
theorem nonempty_secondHomology_equiv_fin
    [Finite (MulAction.orbitRel.Quotient
      (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T))]
    {m : ℕ}
    (hm : Nat.card (MulAction.orbitRel.Quotient
      (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T)) = m) :
    Nonempty (Quandle.SecondHomology (Quandle.AddAlexander M T) ≃+
      (Fin m → Additive
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) (Quandle.AddAlexander.ofVal 0) ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker))) :=
  ⟨secondHomologyEquivFinOfEquiv M T (Finite.equivFinOfCardEq hm) (.ofVal 0)⟩

end SecondHomologyPower

section OrbitsAndConnectedness

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

private theorem innerAutSubgroup_smul_sub_mem_range
    {g : Quandle.AddAlexander M T ≃◃ Quandle.AddAlexander M T}
    (hg : g ∈ Rack.innerAutSubgroup (Quandle.AddAlexander M T))
    (z : Quandle.AddAlexander M T) :
    (g z).val - z.val ∈ (AddMonoidHom.id M - T.toAddMonoidHom).range := by
  rw [Rack.innerAutSubgroup_def] at hg; revert z
  induction hg using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨a, rfl⟩ := hu; intro z; refine ⟨a.val - z.val, ?_⟩
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom,
      Rack.innerAut_apply, Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, map_sub]
    abel
  | one => intro z; simp
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro z
    simpa only [ShelfEquiv.mul_apply, sub_add_sub_cancel] using
      AddSubgroup.add_mem _ (ih₁ (g₂ z)) (ih₂ z)
  | inv g₁ _ ih =>
    intro z; simpa only [ShelfEquiv.apply_inv_self, neg_sub] using
      AddSubgroup.neg_mem _ (ih (g₁⁻¹ z))

/-- Two elements `x, y : Quandle.AddAlexander M T` lie in the same
`Rack.innerAutSubgroup`-orbit iff `x.val - y.val ∈ Set.range (fun a : M ↦ a - T a)`. -/
theorem orbitMk_eq_iff (x y : Quandle.AddAlexander M T) :
    Quotient.mk (MulAction.orbitRel
        (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T)) x =
      Quotient.mk _ y ↔ x.val - y.val ∈ Set.range (fun a : M ↦ a - T a) := by
  rw [Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨g, hg⟩, hxy⟩
    have hmem := innerAutSubgroup_smul_sub_mem_range M T hg y
    change g y = x at hxy; rwa [hxy] at hmem
  · rintro ⟨a, ha⟩
    refine ⟨⟨Rack.innerAut (.ofVal a) * (Rack.innerAut (.ofVal 0))⁻¹, Subgroup.mul_mem _
      (Rack.innerAut_mem_innerAutSubgroup _)
      (Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup _))⟩, ?_⟩
    ext; change (Rack.innerAut (.ofVal a) ((Rack.innerAut (.ofVal 0))⁻¹ y)).val = x.val
    simp only [Rack.innerAut_apply, Rack.innerAut_inv_apply, Quandle.AddAlexander.act_eq,
      Quandle.AddAlexander.invAct_eq, Quandle.AddAlexander.val_ofVal, map_zero, add_zero,
      sub_zero, AddEquiv.apply_symm_apply]
    dsimp only at ha; rw [← sub_add_cancel x.val y.val, ← ha]; abel

/-- Canonical bijection identifying the `Rack.innerAutSubgroup`-orbits of
`Quandle.AddAlexander M T` with the cosets `M ⧸ (AddMonoidHom.id M - (T : M →+ M)).range`. -/
def orbitQuotientEquivCosets :
    MulAction.orbitRel.Quotient
        (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T) ≃
      M ⧸ (AddMonoidHom.id M - (T : M →+ M)).range where
  toFun := Quotient.lift (fun x ↦ QuotientAddGroup.mk x.val) fun x y hrel ↦ by
    have hmk : Quotient.mk (MulAction.orbitRel
        (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T)) x =
        Quotient.mk _ y := Quotient.sound hrel
    rw [orbitMk_eq_iff] at hmk; rw [QuotientAddGroup.eq]
    obtain ⟨a, ha⟩ := hmk; refine ⟨-a, ?_⟩
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.coe_ofClass,
      map_neg, ha]; abel
  invFun := Quotient.lift (fun m ↦ Quotient.mk _ (Quandle.AddAlexander.ofVal m)) fun m₁ m₂ hm ↦ by
    have hm' : m₁ - m₂ ∈ (AddMonoidHom.id M - (T : M →+ M)).range := by
      have hneg := AddSubgroup.neg_mem _ (QuotientAddGroup.leftRel_apply.mp hm)
      rwa [show -(-m₁ + m₂) = m₁ - m₂ by abel] at hneg
    exact (orbitMk_eq_iff M T (.ofVal m₁) (.ofVal m₂)).mpr hm'
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ (Quandle.AddAlexander.ofVal x.val) = Quotient.mk _ x
      rw [Quandle.AddAlexander.ofVal_val]
  right_inv q := by induction q using QuotientAddGroup.induction_on with | _ _ => rfl

/-- Evaluation of `orbitQuotientEquivCosets M T` on an orbit class. -/
@[simp, grind =]
theorem orbitQuotientEquivCosets_mk (x : Quandle.AddAlexander M T) :
    orbitQuotientEquivCosets M T
        (Quotient.mk (MulAction.orbitRel
          (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T)) x) =
      QuotientAddGroup.mk x.val := by rfl

/-- Evaluation of `(orbitQuotientEquivCosets M T).symm` on a coset class. -/
@[simp, grind =]
theorem orbitQuotientEquivCosets_symm_mk (m : M) :
    (orbitQuotientEquivCosets M T).symm (QuotientAddGroup.mk m) =
      Quotient.mk (MulAction.orbitRel
        (Rack.innerAutSubgroup (Quandle.AddAlexander M T)) (Quandle.AddAlexander M T))
        (Quandle.AddAlexander.ofVal m) := by rfl

/-- Connectedness criterion for `Quandle.AddAlexander M T`: $X$ is connected iff
$1 - T : M \to M$ is surjective. -/
theorem isConnected_addAlexander_iff :
    Rack.IsConnected (Quandle.AddAlexander M T) ↔ Function.Surjective (fun a : M ↦ a - T a) :=
  Rack.isConnected_addAlexander_iff T

/-- When `Quandle.AddAlexander M T` is connected, $H_2^{\mathrm{Q}}(X)$ is isomorphic to
`Additive ↥(Rack.envelStabilizer _ (.ofVal 0) ⊓ (Rack.envelAugmentation _).ker)`. -/
noncomputable def secondHomologyEquivStabilizerOfIsConnected
    (hconn : Rack.IsConnected (Quandle.AddAlexander M T))
    (x₀ : Quandle.AddAlexander M T) :
    Quandle.SecondHomology (Quandle.AddAlexander M T) ≃+
      Additive
        ↥(Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
          (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker) :=
  (Rack.IsConnected.eisermannSecondHomologyEquiv hconn x₀).trans
    (stabKerAbelianEquivSelf M T x₀)

/-- Unconditional surjectivity of `weight` from
`Rack.envelStabilizer _ x₀ ⊓ (Rack.envelAugmentation _).ker` onto
`(AddMonoidHom.id M - T.toAddMonoidHom).ker`. -/
theorem weight_surjective_stabKer_to_ker_id_sub (x₀ : Quandle.AddAlexander M T) :
    ∀ a ∈ (AddMonoidHom.id M - T.toAddMonoidHom).ker,
      ∃ g ∈ Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker,
        weight M T g = a := by
  intro a ha; refine ⟨(asGen M T 0)⁻¹ * asGen M T a, ?_, ?_⟩
  · rw [mem_envelStabilizer_inf_ker_iff]; refine ⟨?_, by simp⟩
    rw [weight_mul, weight_inv, weight_asGen, weight_asGen, degHom_asGen, degHom_asGen]
    simp only [map_zero, neg_zero, sub_eq_zero]
    exact sub_eq_zero.mp (by simpa [AddMonoidHom.mem_ker] using ha)
  · rw [weight_mul, weight_inv, weight_asGen, weight_asGen, degHom_asGen]; simp

/-- Sharp condition for $K(X) = \mathrm{Stab}_{\mathrm{As}(X)}(x_0) \cap \ker(\varepsilon)$:
holds whenever $\mathrm{id} - T$ is injective. -/
theorem extKernel_eq_envelStabilizer_inf_ker_of_injective
    (hinj : Function.Injective (fun a : M ↦ a - T a)) (x₀ : Quandle.AddAlexander M T) :
    extKernel M T =
      Rack.envelStabilizer (Quandle.AddAlexander M T) x₀ ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander M T)).ker := by
  ext g; rw [mem_extKernel_iff, mem_envelStabilizer_inf_ker_iff M T x₀, and_comm]
  exact and_congr_left fun _ ↦
    ⟨fun hw ↦ by rw [hw, map_zero, sub_zero], fun hfix ↦ hinj (hfix.trans (by simp))⟩

/-- Sharp isomorphism $K(X) \simeq+ H_2^{\mathrm{Q}}(X)$ for a connected Alexander quandle with
$\mathrm{id} - T$ injective. -/
noncomputable def additiveExtKernelEquivSecondHomologyOfIsConnected
    (hconn : Rack.IsConnected (Quandle.AddAlexander M T))
    (hinj : Function.Injective (fun a : M ↦ a - T a)) :
    Additive ↥(extKernel M T) ≃+ Quandle.SecondHomology (Quandle.AddAlexander M T) :=
  (MulEquiv.toAdditive
    (MulEquiv.subgroupCongr
      (extKernel_eq_envelStabilizer_inf_ker_of_injective M T hinj (.ofVal 0)))).trans
    (secondHomologyEquivStabilizerOfIsConnected M T hconn (.ofVal 0)).symm

/-- Connected finite Alexander quandles satisfy $K(X) \simeq+ H_2^{\mathrm{Q}}(X)$ automatically,
since surjectivity of $\mathrm{id} - T$ implies injectivity on a finite type. -/
noncomputable def additiveExtKernelEquivSecondHomologyOfIsConnectedOfFinite
    (hconn : Rack.IsConnected (Quandle.AddAlexander M T)) [Finite M] :
    Additive ↥(extKernel M T) ≃+ Quandle.SecondHomology (Quandle.AddAlexander M T) :=
  additiveExtKernelEquivSecondHomologyOfIsConnected M T hconn
    ((Finite.injective_iff_surjective).mpr ((isConnected_addAlexander_iff M T).mp hconn))

/-- Connected faithful Alexander quandles satisfy $K(X) \simeq+ H_2^{\mathrm{Q}}(X)$. -/
noncomputable def additiveExtKernelEquivSecondHomologyOfIsConnectedOfIsFaithful
    (hconn : Rack.IsConnected (Quandle.AddAlexander M T))
    (hfaith : Rack.IsFaithful (Quandle.AddAlexander M T)) :
    Additive ↥(extKernel M T) ≃+ Quandle.SecondHomology (Quandle.AddAlexander M T) :=
  additiveExtKernelEquivSecondHomologyOfIsConnected M T hconn
    ((Rack.isFaithful_addAlexander_iff T).mp hfaith)

end OrbitsAndConnectedness

/-! ### Counterexample to the Unguarded Connected Isomorphism `K(X) ≅ H₂(X)` -/

section Counterexample

private abbrev RatModInt : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private def twoPrimarySubgroup : AddSubgroup RatModInt where
  carrier := { x | ∃ k : ℕ, (2 ^ k : ℕ) • x = 0 }
  zero_mem' := ⟨0, by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨k, hk⟩ := hx; obtain ⟨m, hm⟩ := hy
    refine ⟨k + m, ?_⟩
    rw [pow_add, nsmul_add, mul_nsmul x (2 ^ k) (2 ^ m), hk, smul_zero, zero_add,
      mul_comm (2 ^ k) (2 ^ m), mul_nsmul y (2 ^ m) (2 ^ k), hm, smul_zero]
  neg_mem' {x} hx := by obtain ⟨k, hk⟩ := hx; exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

private theorem twoPrimarySubgroup_two_div (x : twoPrimarySubgroup) :
    ∃ y : twoPrimarySubgroup, 2 • y = x := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective x.1
  have h2y : (2 : ℕ) • QuotientAddGroup.mk (q / 2) = x.1 := by
    rw [← hq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat]; congr 1; ring
  obtain ⟨k, hk⟩ := x.2
  exact ⟨⟨QuotientAddGroup.mk (q / 2), ⟨k + 1, by rw [pow_succ', mul_nsmul, h2y, hk]⟩⟩,
    Subtype.ext h2y⟩

private theorem twoPrimarySubgroup_pow_two_div (x : twoPrimarySubgroup) :
    ∀ k : ℕ, ∃ y : twoPrimarySubgroup, (2 ^ k : ℕ) • y = x
  | 0 => ⟨x, by simp⟩
  | k + 1 => by
    obtain ⟨z, hz⟩ := twoPrimarySubgroup_pow_two_div x k
    obtain ⟨y, hy⟩ := twoPrimarySubgroup_two_div z
    exact ⟨y, by rw [pow_succ', mul_nsmul, hy, hz]⟩

private noncomputable def mulThreeAddAut : AddAut twoPrimarySubgroup :=
  AddEquiv.ofBijective (3 • AddMonoidHom.id twoPrimarySubgroup) <| by
    have hbez (k : ℕ) :
        (3 : ℤ) * Int.gcdA 3 (2 ^ k : ℕ) + (2 ^ k : ℕ) * Int.gcdB 3 (2 ^ k : ℕ) = 1 := by
      have h := Int.gcd_eq_gcd_ab (3 : ℕ) (2 ^ k : ℕ)
      have hg : Int.gcd (3 : ℕ) (2 ^ k : ℕ) = 1 :=
        ((by decide : Nat.Coprime 2 3).pow_left k).symm.gcd_eq_one
      rw [hg] at h; simpa [mul_comm] using h.symm
    constructor
    · intro x y hxy; obtain ⟨k, hk⟩ := (x - y).2
      have hk' : ((2 ^ k : ℕ) : ℤ) • (x - y) = 0 := by rw [natCast_zsmul]; exact Subtype.ext hk
      have hsub : (3 : ℤ) • (x - y) = 0 := by
        change ((3 : ℕ) : ℤ) • (x - y) = 0; rw [natCast_zsmul, smul_sub, sub_eq_zero]; exact hxy
      have h0 := congrArg (· • (x - y)) (hbez k)
      simp only [add_zsmul, one_zsmul, mul_comm (3 : ℤ), mul_comm ((2 ^ k : ℕ) : ℤ),
        mul_zsmul, hsub, hk', smul_zero, add_zero] at h0
      exact sub_eq_zero.mp h0.symm
    · intro y; obtain ⟨k, hk⟩ := y.2
      have hk' : ((2 ^ k : ℕ) : ℤ) • y = 0 := by rw [natCast_zsmul]; exact Subtype.ext hk
      refine ⟨Int.gcdA 3 (2 ^ k : ℕ) • y, ?_⟩
      have h1 := congrArg (· • y) (hbez k)
      simp only [add_zsmul, one_zsmul, mul_comm ((2 ^ k : ℕ) : ℤ), mul_zsmul, hk', smul_zero,
        add_zero] at h1
      change (3 : ℕ) • (Int.gcdA 3 (2 ^ k : ℕ) • y) = y
      rw [← natCast_zsmul]; simpa using h1

private theorem mulThreeAddAut_apply (x : twoPrimarySubgroup) : mulThreeAddAut x = 3 • x := rfl

private theorem isConnected_twoPrimary_mulThree :
    Rack.IsConnected (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut) := by
  rw [isConnected_addAlexander_iff]
  intro y; obtain ⟨z, hz⟩ := twoPrimarySubgroup_two_div y
  exact ⟨-z, by dsimp only; rw [mulThreeAddAut_apply, ← hz]; abel⟩

private noncomputable def shiftGen {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    Rack.EnvelGroup (Quandle.AddAlexander M T) :=
  (asGen M T 0)⁻¹ * asGen M T a

private theorem shiftGen_zero {M : Type*} [AddCommGroup M] (T : AddAut M) :
    shiftGen T (0 : M) = 1 := by rw [shiftGen, inv_mul_cancel]

private theorem degHom_shiftGen {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    degHom (Quandle.AddAlexander M T) (shiftGen T a) = 0 := by
  rw [shiftGen, degHom_mul, degHom_inv, degHom_asGen, degHom_asGen, neg_add_cancel]

private theorem weight_shiftGen {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    weight M T (shiftGen T a) = a := by
  rw [shiftGen, weight_mul, weight_inv, weight_asGen, weight_asGen, degHom_asGen]; simp

private theorem shiftGen_conj_asGen {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    (asGen M T 0)⁻¹ * shiftGen T a * asGen M T 0 = shiftGen T (T a) := by
  have hrel := asGen_mul_asGen M T a 0; rw [map_zero, add_zero, sub_zero] at hrel
  rw [shiftGen, shiftGen]; group; rw [mul_assoc, hrel]; group

private theorem shiftGen_mul_shiftGen {M : Type*} [AddCommGroup M] (T : AddAut M) (a b : M) :
    shiftGen T a * shiftGen T b = shiftGen T (T b) * shiftGen T (a + (b - T b)) := by
  have hrel := asGen_mul_asGen M T (T.symm a) b; rw [AddEquiv.apply_symm_apply] at hrel
  have h0a := asGen_mul_asGen M T (T.symm a) 0
  rw [map_zero, add_zero, sub_zero, AddEquiv.apply_symm_apply] at h0a
  have h0b := asGen_mul_asGen M T b 0; rw [map_zero, add_zero, sub_zero] at h0b
  have hl : asGen M T 0 * asGen M T 0 * (shiftGen T a * shiftGen T b) =
      asGen M T (T.symm a) * asGen M T b := by
    rw [shiftGen, shiftGen]; group; rw [mul_assoc, ← h0a]; group
  have hr : asGen M T 0 * asGen M T 0 * (shiftGen T (T b) * shiftGen T (a + (b - T b))) =
      asGen M T b * asGen M T (a + b - T b) := by
    rw [shiftGen, shiftGen]; group; rw [← h0b, ← add_sub_assoc]; group
  exact mul_left_cancel (hl.trans (hrel.trans hr.symm))

private noncomputable def cocycleZero {M : Type*} [AddCommGroup M] (T : AddAut M) (a b : M) :
    ↥(extKernel M T) :=
  ⟨shiftGen T a * shiftGen T b * (shiftGen T (a + b))⁻¹, by
    rw [mem_extKernel_iff]; simp [degHom_shiftGen, weight_mul, weight_inv, weight_shiftGen]⟩

private theorem cocycleZero_comm {M : Type*} [AddCommGroup M] (T : AddAut M)
    (x y : ↥(extKernel M T)) : x * y = y * x :=
  Subtype.ext (Subgroup.mem_center_iff.mp (extKernel_le_center M T y.2) x.1)

private theorem cocycleZero_zero_left {M : Type*} [AddCommGroup M] (T : AddAut M) (b : M) :
    cocycleZero T 0 b = 1 := Subtype.ext <| by
  dsimp only [cocycleZero]; rw [shiftGen_zero, zero_add, one_mul, mul_inv_cancel]; rfl

private theorem cocycleZero_zero_right {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    cocycleZero T a 0 = 1 := Subtype.ext <| by
  dsimp only [cocycleZero]; rw [shiftGen_zero, add_zero, mul_one, mul_inv_cancel]; rfl

private theorem cocycleZero_assoc {M : Type*} [AddCommGroup M] (T : AddAut M) (a b c : M) :
    cocycleZero T b c * cocycleZero T a (b + c) =
      cocycleZero T (a + b) c * cocycleZero T a b := by
  apply Subtype.ext
  have hc (x y : M) : shiftGen T x * shiftGen T y = (cocycleZero T x y).1 * shiftGen T (x + y) := by
    dsimp only [cocycleZero]; group
  have hcomm (x y : M) (z : Rack.EnvelGroup _) :
      z * (cocycleZero T x y).1 = (cocycleZero T x y).1 * z :=
    Subgroup.mem_center_iff.mp (extKernel_le_center M T (cocycleZero T x y).2) z
  have h1 : shiftGen T a * (shiftGen T b * shiftGen T c) =
      (cocycleZero T b c).1 * (cocycleZero T a (b + c)).1 * shiftGen T (a + b + c) := by
    rw [hc b c, ← mul_assoc, hcomm, mul_assoc, hc a (b + c), add_assoc, mul_assoc]
  have h2 : (shiftGen T a * shiftGen T b) * shiftGen T c =
      (cocycleZero T (a + b) c).1 * (cocycleZero T a b).1 * shiftGen T (a + b + c) := by
    rw [hc a b, mul_assoc, hc (a + b) c, ← mul_assoc, hcomm (a + b) c (cocycleZero T a b).1]
  exact mul_right_cancel ((h1.symm.trans (mul_assoc _ _ _).symm).trans h2)

private theorem cocycleZero_tressage {M : Type*} [AddCommGroup M] (T : AddAut M) (a b : M) :
    cocycleZero T a b = cocycleZero T (T b) (a + (b - T b)) := by
  apply Subtype.ext
  change shiftGen T a * shiftGen T b * (shiftGen T (a + b))⁻¹ =
    shiftGen T (T b) * shiftGen T (a + (b - T b)) * (shiftGen T (T b + (a + (b - T b))))⁻¹
  rw [shiftGen_mul_shiftGen, show T b + (a + (b - T b)) = a + b by abel]

private noncomputable def commLambda {M : Type*} [AddCommGroup M] (T : AddAut M) (x y : M) :
    ↥(extKernel M T) :=
  cocycleZero T y x * (cocycleZero T x y)⁻¹

private theorem commLambda_eq_cocycleZero {M : Type*} [AddCommGroup M] (T : AddAut M) (x y : M) :
    commLambda T x y = cocycleZero T (y - T y) x := by
  have hassoc := cocycleZero_assoc T (T y) (y - T y) x
  have h1 : cocycleZero T (T y) (y - T y) = 1 := by
    have ht := cocycleZero_tressage T 0 y; rw [zero_add, cocycleZero_zero_left] at ht; exact ht.symm
  have h2 : cocycleZero T (T y) (y - T y + x) = cocycleZero T x y := by
    rw [add_comm (y - T y) x, ← cocycleZero_tressage T x y]
  rw [show T y + (y - T y) = y by abel, h1, mul_one, h2, cocycleZero_comm] at hassoc
  exact (cocycleZero_comm T _ _).trans (eq_inv_mul_of_mul_eq hassoc).symm

private theorem commLambda_zero_left {M : Type*} [AddCommGroup M] (T : AddAut M) (y : M) :
    commLambda T 0 y = 1 := by
  rw [commLambda, cocycleZero_zero_right, cocycleZero_zero_left, inv_one, mul_one]

private theorem commLambda_skew {M : Type*} [AddCommGroup M] (T : AddAut M) (x y : M) :
    commLambda T x y = (commLambda T y x)⁻¹ := by
  rw [commLambda, commLambda, mul_inv_rev, inv_inv, cocycleZero_comm]

private theorem commLambda_add_left {M : Type*} [AddCommGroup M] (T : AddAut M) (u v c : M) :
    commLambda T (u + v) c = commLambda T u c * commLambda T v c := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := cocycleZero_comm T }
  let φ : M → M → Additive ↥(extKernel M T) := fun a b ↦ Additive.ofMul (cocycleZero T a b)
  let lam : M → M → Additive ↥(extKernel M T) := fun x y ↦ Additive.ofMul (commLambda T x y)
  have hassoc (a b c : M) : φ b c + φ a (b + c) = φ (a + b) c + φ a b :=
    congrArg Additive.ofMul (cocycleZero_assoc T a b c)
  have hlameq (x y : M) : lam x y = φ (y - T y) x :=
    congrArg Additive.ofMul (commLambda_eq_cocycleZero T x y)
  have hlam0 : lam 0 c = 0 := congrArg Additive.ofMul (commLambda_zero_left T c)
  have hstep (a b : M) : lam (a + (b - T b)) c - lam (a + b) c = lam (b - T b) c - lam b c := by
    have hA : lam a b + lam (a + (b - T b)) c = lam a (b + c) + lam (b - T b) c := by
      rw [hlameq a b, hlameq (a + (b - T b)) c, hlameq a (b + c), hlameq (b - T b) c,
        show b + c - T (b + c) = (c - T c) + (b - T b) by rw [map_add]; abel, add_comm a (b - T b)]
      exact hassoc (c - T c) (b - T b) a
    have hB : lam (a + b) c + lam a b = lam a (b + c) + lam b c := by
      have h1 := hassoc a b c; have h2 := hassoc c b a; rw [add_comm b a, add_comm c b] at h2
      change (φ c (a + b) - φ (a + b) c) + (φ b a - φ a b) =
        (φ (b + c) a - φ a (b + c)) + (φ c b - φ b c)
      calc (φ c (a + b) - φ (a + b) c) + (φ b a - φ a b)
          = (φ b a + φ c (a + b)) - (φ (a + b) c + φ a b) := by abel
        _ = (φ (b + c) a + φ c b) - (φ b c + φ a (b + c)) := by rw [h2, ← h1]
        _ = (φ (b + c) a - φ a (b + c)) + (φ c b - φ b c) := by abel
    calc lam (a + (b - T b)) c - lam (a + b) c
        = (lam a b + lam (a + (b - T b)) c) - (lam (a + b) c + lam a b) := by abel
      _ = (lam a (b + c) + lam (b - T b) c) - (lam a (b + c) + lam b c) := by rw [hA, hB]
      _ = lam (b - T b) c - lam b c := by abel
  let b := -(T.symm v)
  have h1 : (u - b) + b = u := sub_add_cancel u b
  have h2 : -(T b) = v := by simp [b]
  have h3 : (u - b) + (b - T b) = u + v := by
    calc (u - b) + (b - T b) = ((u - b) + b) + -(T b) := by abel
      _ = u + v := by rw [h1, h2]
  have hs := (hstep (u - b) b).trans ((hstep (-b) b).symm.trans (by
    rw [neg_add_cancel, hlam0, sub_zero, show -b + (b - T b) = -(T b) by abel]))
  rw [h1, h2, h3] at hs
  exact congrArg Additive.toMul (show lam (u + v) c = lam u c + lam v c by
    rw [← sub_add_cancel (lam (u + v) c) (lam u c), hs, add_comm])

private theorem commLambda_add_right {M : Type*} [AddCommGroup M] (T : AddAut M) (a u v : M) :
    commLambda T a (u + v) = commLambda T a u * commLambda T a v := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := cocycleZero_comm T }
  rw [commLambda_skew, commLambda_add_left, mul_inv_rev, mul_comm,
    ← commLambda_skew, ← commLambda_skew]

private theorem commLambda_nsmul_left {M : Type*} [AddCommGroup M] (T : AddAut M) (x y : M) :
    ∀ n : ℕ, commLambda T (n • x) y = commLambda T x y ^ n
  | 0 => by rw [zero_smul, pow_zero, commLambda_zero_left]
  | n + 1 => by rw [succ_nsmul, commLambda_add_left, commLambda_nsmul_left T x y n, pow_succ]

private theorem commLambda_nsmul_right {M : Type*} [AddCommGroup M] (T : AddAut M) (x y : M) :
    ∀ n : ℕ, commLambda T x (n • y) = commLambda T x y ^ n
  | 0 => by rw [zero_smul, pow_zero, commLambda_skew, commLambda_zero_left, inv_one]
  | n + 1 => by rw [succ_nsmul, commLambda_add_right, commLambda_nsmul_right T x y n, pow_succ]

private theorem cocycleZero_twoPrimary_eq_one (a b : twoPrimarySubgroup) :
    cocycleZero mulThreeAddAut a b = 1 := by
  obtain ⟨y, hy⟩ := (isConnected_addAlexander_iff twoPrimarySubgroup mulThreeAddAut).mp
    isConnected_twoPrimary_mulThree a
  obtain ⟨k, hk⟩ := b.2; obtain ⟨w, hw⟩ := twoPrimarySubgroup_pow_two_div y k
  have hk' : (2 ^ k : ℕ) • b = 0 := Subtype.ext hk
  rw [← show y - mulThreeAddAut y = a from hy, ← commLambda_eq_cocycleZero, ← hw,
    commLambda_nsmul_right, ← commLambda_nsmul_left, hk', commLambda_zero_left]

private theorem shiftGen_twoPrimary_add (a b : twoPrimarySubgroup) :
    shiftGen mulThreeAddAut (a + b) = shiftGen mulThreeAddAut a * shiftGen mulThreeAddAut b := by
  have h1 : shiftGen mulThreeAddAut a * shiftGen mulThreeAddAut b *
      (shiftGen mulThreeAddAut (a + b))⁻¹ = 1 :=
    congrArg Subtype.val (cocycleZero_twoPrimary_eq_one a b)
  exact (mul_inv_eq_one.mp h1).symm

private theorem shiftGen_conj_zpow {M : Type*} [AddCommGroup M] (T : AddAut M)
    (k : ℤ) (a : M) :
    (asGen M T 0) ^ (-k) * shiftGen T a * (asGen M T 0) ^ k = shiftGen T ((k • T) a) := by
  have hconj_inv (b : M) :
      asGen M T 0 * shiftGen T b * (asGen M T 0)⁻¹ = shiftGen T (T.symm b) := by
    have h := shiftGen_conj_asGen T (T.symm b); rw [AddEquiv.apply_symm_apply] at h
    rw [← h]; group
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show -((n : ℤ) + 1) = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, zpow_add, zpow_one]
    calc ((asGen M T 0)⁻¹ * (asGen M T 0) ^ (-(n : ℤ))) * shiftGen T a *
          ((asGen M T 0) ^ (n : ℤ) * asGen M T 0)
        = (asGen M T 0)⁻¹ * ((asGen M T 0) ^ (-(n : ℤ)) * shiftGen T a *
            (asGen M T 0) ^ (n : ℤ)) * asGen M T 0 := by group
      _ = shiftGen T ((((n : ℤ) + 1) • T) a) := by
        rw [ih, shiftGen_conj_asGen, apply_zsmul_addAut, add_comm (1 : ℤ)]
  | pred n ih =>
    rw [show -(-(n : ℤ) - 1) = 1 + (n : ℤ) by ring, zpow_add, zpow_one,
      sub_eq_add_neg (-(n : ℤ)) 1, zpow_add, zpow_neg_one]
    have hT : T.symm (((-(n : ℤ)) • T) a) = ((-(n : ℤ) - 1) • T) a := by
      change ((-1 • T) + (-(n : ℤ) • T)) a = _
      rw [← add_zsmul, add_comm (-1 : ℤ), ← sub_eq_add_neg]
    calc (asGen M T 0 * (asGen M T 0) ^ (n : ℤ)) * shiftGen T a *
          ((asGen M T 0) ^ (-(n : ℤ)) * (asGen M T 0)⁻¹)
        = asGen M T 0 * ((asGen M T 0) ^ (-(-(n : ℤ))) * shiftGen T a *
            (asGen M T 0) ^ (-(n : ℤ))) * (asGen M T 0)⁻¹ := by rw [neg_neg]; group
      _ = shiftGen T (((-(n : ℤ) - 1) • T) a) := by rw [ih, hconj_inv, hT]

private noncomputable def sectionHomTwoPrimary :
    RightSemidirect twoPrimarySubgroup mulThreeAddAut →*
      Rack.EnvelGroup (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut) where
  toFun α := asGen _ mulThreeAddAut 0 ^ fstSD α * shiftGen mulThreeAddAut (sndSD α)
  map_one' := by simp [shiftGen_zero]
  map_mul' α β := by
    rw [fstSD_mul, sndSD_mul, zpow_add, shiftGen_twoPrimary_add]
    have hmul : shiftGen mulThreeAddAut (sndSD α) * (asGen _ mulThreeAddAut 0) ^ fstSD β =
        (asGen _ mulThreeAddAut 0) ^ fstSD β *
          shiftGen mulThreeAddAut ((fstSD β • mulThreeAddAut) (sndSD α)) := by
      rw [← shiftGen_conj_zpow mulThreeAddAut (fstSD β) (sndSD α)]
      simp [← mul_assoc]
    rw [← mul_assoc (asGen _ mulThreeAddAut 0 ^ fstSD α * _),
      mul_assoc (asGen _ mulThreeAddAut 0 ^ fstSD α), ← hmul]; group

private theorem subsingleton_extKernel_twoPrimary :
    Subsingleton ↥(extKernel twoPrimarySubgroup mulThreeAddAut) := by
  have hcomp : sectionHomTwoPrimary.comp (extHom twoPrimarySubgroup mulThreeAddAut) =
      MonoidHom.id _ := by
    apply Rack.EnvelGroup.hom_ext; intro x
    have hgen : sectionHomTwoPrimary (extHom twoPrimarySubgroup mulThreeAddAut
        (asGen twoPrimarySubgroup mulThreeAddAut x.val)) =
        asGen twoPrimarySubgroup mulThreeAddAut x.val := by
      rw [extHom_asGen]
      change asGen _ mulThreeAddAut 0 ^ (1 : ℤ) * shiftGen mulThreeAddAut x.val = _
      rw [zpow_one, shiftGen, mul_inv_cancel_left]
    have hinv := congrArg Inv.inv hgen
    rw [← map_inv, ← map_inv, inv_asGen] at hinv; exact hinv
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have hker : extHom twoPrimarySubgroup mulThreeAddAut a.1 =
      extHom twoPrimarySubgroup mulThreeAddAut b.1 := by
    rw [(extHom _ _).mem_ker.mp a.2, (extHom _ _).mem_ker.mp b.2]
  have ha := DFunLike.congr_fun hcomp a.1; have hb := DFunLike.congr_fun hcomp b.1
  change sectionHomTwoPrimary (extHom _ _ a.1) = a.1 at ha
  change sectionHomTwoPrimary (extHom _ _ b.1) = b.1 at hb
  rw [← ha, ← hb, hker]

private theorem nontrivial_stabKer_twoPrimary :
    Nontrivial
      ↥(Rack.envelStabilizer (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut) (.ofVal 0) ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut)).ker) := by
  let half : twoPrimarySubgroup :=
    ⟨QuotientAddGroup.mk (1 / 2 : ℚ), 1, by
      rw [pow_one, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; norm_num⟩
  have hne0 : half ≠ 0 := by
    intro h0; obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp (congrArg Subtype.val h0)
    have hn' : (n : ℚ) = -(1 / 2) := by simpa using hn
    have : (2 : ℤ) * n = -1 := by exact_mod_cast (by linarith : (2 : ℚ) * (n : ℚ) = -1)
    omega
  have hmem : shiftGen mulThreeAddAut half ∈
      Rack.envelStabilizer (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut) (.ofVal 0) ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut)).ker := by
    rw [mem_envelStabilizer_inf_ker_iff]
    refine ⟨?_, degHom_shiftGen mulThreeAddAut half⟩
    rw [weight_shiftGen, sub_eq_zero, mulThreeAddAut_apply]; apply Subtype.ext
    change QuotientAddGroup.mk (1 / 2 : ℚ) = (3 : ℕ) • QuotientAddGroup.mk (1 / 2 : ℚ)
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]; exact ⟨1, by norm_num⟩
  refine ⟨⟨⟨shiftGen mulThreeAddAut half, hmem⟩, 1, fun h1 ↦ hne0 ?_⟩⟩
  simpa [weight_shiftGen] using
    congrArg (weight twoPrimarySubgroup mulThreeAddAut ∘ Subtype.val) h1

/-- Counterexample showing that connectedness of $\mathrm{Al}(M, T)$ alone does not imply
$K(\mathrm{Al}(M, T)) \cong H_2^{\mathrm{Q}}(\mathrm{Al}(M, T))$ for general abelian groups $M$:
on the Prüfer $2$-group $M = \mathbb{Z}[1/2]/\mathbb{Z}$ with $T(x) = 3x$, $\mathrm{Al}(M, T)$
is connected while $K(X)$ is trivial and $H_2^{\mathrm{Q}}(X)$ is nontrivial. -/
theorem not_forall_isConnected_additive_extKernel_equiv_secondHomology :
    ¬ ∀ (M : Type) [AddCommGroup M] (T : AddAut M),
      Rack.IsConnected (Quandle.AddAlexander M T) →
        Nonempty (Additive ↥(extKernel M T) ≃+
          Quandle.SecondHomology (Quandle.AddAlexander M T)) := by
  intro h
  obtain ⟨e⟩ := h twoPrimarySubgroup mulThreeAddAut isConnected_twoPrimary_mulThree
  have hsub : Subsingleton (Additive ↥(extKernel twoPrimarySubgroup mulThreeAddAut)) :=
    let _ := subsingleton_extKernel_twoPrimary; Additive.toMul.injective.subsingleton
  have hnontriv_stab : Nontrivial
      (Additive ↥(Rack.envelStabilizer
        (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut) (.ofVal 0) ⊓
        (Rack.envelAugmentation
          (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut)).ker)) :=
    let _ := nontrivial_stabKer_twoPrimary; (Equiv.injective Additive.ofMul).nontrivial
  have hnontriv_h2 : Nontrivial (Quandle.SecondHomology
      (Quandle.AddAlexander twoPrimarySubgroup mulThreeAddAut)) :=
    let _ := hnontriv_stab
    (secondHomologyEquivStabilizerOfIsConnected twoPrimarySubgroup mulThreeAddAut
      isConnected_twoPrimary_mulThree (.ofVal 0)).symm.injective.nontrivial
  exact @false_of_nontrivial_of_subsingleton _ hnontriv_h2 e.symm.injective.subsingleton

end Counterexample

end Papers.arxiv_2510_00830

end
