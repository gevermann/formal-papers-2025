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

public import Papers.arxiv_2510_00830.SemidirectExtension
public import Mathlib.Algebra.Group.Commutator

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Extension 2-Cocycle for the Structure Group of an Alexander Quandle

Formalization of Section 3 of *Structure groups and second homology groups of linear Alexander
quandles* (arXiv:2510.00830v1) under standard Lean axioms: the explicit set-theoretic section
$s : \mathbb{Z} \ltimes M \to \mathrm{As}(\mathrm{Al}(M, T))$ of `extHom M T`, the associated
central group $2$-cocycle $\varphi$, its six algebraic identities (cocycle identity, left/right
normalizations, $T$-equivariance, degree-$1$ reduction, and braiding symmetry), generation of
$K(\mathrm{Al}(M, T))$ by $\mathrm{Im}(\varphi)$, conjugation laws for $s$, the degree-$0$
restriction $\varphi_0$, and the skew-symmetric bi-additive commutator pairing $\lambda$.

## Main declarations

- `Papers.arxiv_2510_00830.extKernel_mul_comm`,
  `Papers.arxiv_2510_00830.additive_extKernel_add_comm`: commutativity of `extKernel M T`
  derived from centrality without registering a global `CommGroup` instance.
- `Papers.arxiv_2510_00830.secMap`, `Papers.arxiv_2510_00830.extHom_secMap`,
  `Papers.arxiv_2510_00830.secMap_conj`, `Papers.arxiv_2510_00830.secMap_conj_one`:
  set-theoretic section $s(k, a) = e_0^{k - 1} e_a$ and its conjugation formulas.
- `Papers.arxiv_2510_00830.cocycle`, `Papers.arxiv_2510_00830.toMul_val_cocycle_mkSD`,
  `Papers.arxiv_2510_00830.cocycle_cocycle`, `Papers.arxiv_2510_00830.cocycle_mkSD_braid`,
  `Papers.arxiv_2510_00830.extKernel_eq_closure_range_cocycle`: the $2$-cocycle $\varphi$,
  its equivariance/reduction/braiding identities, and kernel generation $K(X) = \langle
  \mathrm{Im}(\varphi) \rangle$.
- `Papers.arxiv_2510_00830.cocycleZero`, `Papers.arxiv_2510_00830.cocycleZero_braid`,
  `Papers.arxiv_2510_00830.commCocycle`, `Papers.arxiv_2510_00830.commCocycle_add_left`,
  `Papers.arxiv_2510_00830.commCocycle_add_right`,
  `Papers.arxiv_2510_00830.cocycleZero_sub_right`: degree-$0$ cocycle $\varphi_0$ and
  bi-additive skew-symmetric commutator map $\lambda$.
-/

public section

namespace Papers.arxiv_2510_00830

open scoped Quandles commutatorElement

section PrivateHelpers

private theorem zsmul_addAut_add {M : Type*} [AddCommGroup M] (T : AddAut M) (k m : ℤ) (a : M) :
    (k • T) ((m • T) a) = ((k + m) • T) a := by rw [add_zsmul]; rfl

private theorem apply_zsmul_addAut {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℤ) (a : M) :
    T ((m • T) a) = ((1 + m) • T) a := by simpa using zsmul_addAut_add T 1 m a

private theorem zsmul_addAut_apply_T {M : Type*} [AddCommGroup M] (T : AddAut M) (m : ℤ) (a : M) :
    (m • T) (T a) = ((m + 1) • T) a := by simpa using zsmul_addAut_add T m 1 a

private theorem one_zsmul_addAut {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    ((1 : ℤ) • T) a = T a := by rfl

private theorem neg_one_zsmul_addAut {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    ((-1 : ℤ) • T) a = T.symm a := by rfl

private theorem asGen_mul_asGen_zero {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    asGen M T a * asGen M T 0 = asGen M T 0 * asGen M T (T a) := by
  simpa using asGen_mul_asGen M T a 0

private theorem asGen_mul_asGen_zero_inv {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M) :
    asGen M T a * (asGen M T 0)⁻¹ = (asGen M T 0)⁻¹ * asGen M T (T.symm a) := by
  have h := asGen_mul_asGen_zero T (T.symm a); rw [AddEquiv.apply_symm_apply] at h
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]

private theorem asGen_mul_asGen_zero_zpow {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M)
    (n : ℤ) : asGen M T a * asGen M T 0 ^ n = asGen M T 0 ^ n * asGen M T ((n • T) a) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, ← mul_assoc, ih, mul_assoc, asGen_mul_asGen_zero, apply_zsmul_addAut,
      add_comm (1 : ℤ), mul_assoc]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ← mul_assoc, ih, mul_assoc,
      asGen_mul_asGen_zero_inv, ← mul_assoc, ← zpow_neg_one, ← zpow_add, ← sub_eq_add_neg,
      ← neg_one_zsmul_addAut, zsmul_addAut_add, add_comm (-1 : ℤ), ← sub_eq_add_neg]

private theorem asGen_inv_mul_asGen_zero_zpow {M : Type*} [AddCommGroup M] (T : AddAut M) (a : M)
    (n : ℤ) :
    (asGen M T a)⁻¹ * asGen M T 0 ^ n = asGen M T 0 ^ n * (asGen M T ((n • T) a))⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, asGen_mul_asGen_zero_zpow, mul_inv_cancel_right]

end PrivateHelpers

/-! ### Kernel Commutativity -/

section KernelCommutativity

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- Elements of `extKernel M T` commute since `extKernel M T ≤ Subgroup.center _`. -/
theorem extKernel_mul_comm (x y : ↥(extKernel M T)) : x * y = y * x :=
  Subtype.ext (Subgroup.mem_center_iff.mp (extKernel_le_center M T y.2) x.1)

/-- Elements of `Additive ↥(extKernel M T)` commute additively. -/
theorem additive_extKernel_add_comm (x y : Additive ↥(extKernel M T)) : x + y = y + x :=
  congrArg Additive.ofMul (extKernel_mul_comm M T (Additive.toMul x) (Additive.toMul y))

private theorem extKernel_comm_envel {g : Rack.EnvelGroup (Quandle.AddAlexander M T)}
    (hg : g ∈ extKernel M T) (w : Rack.EnvelGroup (Quandle.AddAlexander M T)) :
    w * g = g * w :=
  Subgroup.mem_center_iff.mp (extKernel_le_center M T hg) w

end KernelCommutativity

/-! ### Set-Theoretic Section `s` and 2-Cocycle `φ` -/

section SectionAndCocycle

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- Set-theoretic section $s : \mathbb{Z} \ltimes M \to \mathrm{As}(\mathrm{Al}(M, T))$ of
`extHom M T`, sending `(k, a)` to $e_0^{k - 1} e_a$. -/
def secMap (α : RightSemidirect M T) : Rack.EnvelGroup (Quandle.AddAlexander M T) :=
  asGen M T 0 ^ (fstSD α - 1) * asGen M T (sndSD α)

/-- Definitional unfolding of `secMap`. -/
theorem secMap_def (α : RightSemidirect M T) :
    secMap M T α = asGen M T 0 ^ (fstSD α - 1) * asGen M T (sndSD α) := by rfl

/-- Evaluation of `secMap M T` on `mkSD k a`. -/
@[simp, grind =]
theorem secMap_mkSD (k : ℤ) (a : M) :
    secMap M T (mkSD k a) = asGen M T 0 ^ (k - 1) * asGen M T a := by
  rw [secMap_def, fstSD_mkSD, sndSD_mkSD]

/-- In degree `1`, `secMap M T (mkSD 1 a) = asGen M T a`. -/
theorem secMap_mkSD_one (a : M) : secMap M T (mkSD 1 a) = asGen M T a := by simp

/-- In degree `0`, `secMap M T (mkSD 0 a) = (asGen M T 0)⁻¹ * asGen M T a`. -/
theorem secMap_mkSD_zero (a : M) :
    secMap M T (mkSD 0 a) = (asGen M T 0)⁻¹ * asGen M T a := by simp

/-- `secMap M T 1 = 1`. -/
@[simp]
theorem secMap_one : secMap M T (1 : RightSemidirect M T) = 1 := by
  rw [secMap_def, fstSD_one, sndSD_one, zero_sub, zpow_neg_one, inv_mul_cancel]

/-- `secMap M T` is a right inverse (section) of `extHom M T`. -/
@[simp]
theorem extHom_secMap (α : RightSemidirect M T) : extHom M T (secMap M T α) = α := by
  rw [secMap_def, map_mul, map_zpow, extHom_asGen, extHom_asGen, mkSD_one_zero_zpow, mkSD_mul,
    map_zero, zero_add, sub_add_cancel, mkSD_fst_snd]

/-- Degree of `secMap M T α` equals `fstSD α`. -/
@[simp]
theorem degHom_secMap (α : RightSemidirect M T) :
    degHom (Quandle.AddAlexander M T) (secMap M T α) = fstSD α := by
  rw [← fstSD_extHom_eq_degHom, extHom_secMap]

/-- Weight of `secMap M T α` equals `sndSD α`. -/
@[simp]
theorem weight_secMap (α : RightSemidirect M T) : weight M T (secMap M T α) = sndSD α := by
  rw [weight_def, extHom_secMap]

/-- Pushing $e_0^n$ past $s(k, a)$ acts by $T^n$ on $a$: $s(k, a) e_0^n = e_0^n s(k, T^n a)$. -/
theorem secMap_mkSD_mul_asGen_zero_zpow (k : ℤ) (a : M) (n : ℤ) :
    secMap M T (mkSD k a) * asGen M T 0 ^ n =
      asGen M T 0 ^ n * secMap M T (mkSD k ((n • T) a)) := by
  rw [secMap_mkSD, secMap_mkSD, mul_assoc, asGen_mul_asGen_zero_zpow, ← mul_assoc,
    ← mul_assoc, ← zpow_add, ← zpow_add, add_comm (k - 1) n]

private theorem secMap_mkSD_inv_mul_asGen_zero_zpow (k : ℤ) (a : M) (n : ℤ) :
    (secMap M T (mkSD k a))⁻¹ * asGen M T 0 ^ n =
      asGen M T 0 ^ n * (secMap M T (mkSD k ((n • T) a)))⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, secMap_mkSD_mul_asGen_zero_zpow, mul_inv_cancel_right]

/-- Special case $s(k, a) e_0 = e_0 s(k, T a)$. -/
theorem secMap_mkSD_mul_asGen_zero (k : ℤ) (a : M) :
    secMap M T (mkSD k a) * asGen M T 0 = asGen M T 0 * secMap M T (mkSD k (T a)) := by
  simpa [one_zsmul_addAut] using secMap_mkSD_mul_asGen_zero_zpow M T k a 1

/-- The cocycle defect $s(\alpha) s(\beta) s(\alpha \beta)^{-1}$ belongs to `extKernel M T`. -/
theorem secMap_mul_secMap_mul_inv_mem_extKernel (α β : RightSemidirect M T) :
    secMap M T α * secMap M T β * (secMap M T (α * β))⁻¹ ∈ extKernel M T := by
  rw [extKernel_def, MonoidHom.mem_ker, map_mul, map_mul, map_inv, extHom_secMap, extHom_secMap,
    extHom_secMap, mul_inv_cancel]

/-- The group $2$-cocycle $\varphi : (\mathbb{Z} \ltimes M) \times (\mathbb{Z} \ltimes M) \to
K(\mathrm{Al}(M, T))$ defined by $\varphi(\alpha, \beta) = s(\alpha) s(\beta) s(\alpha \beta)^{-1}$.
-/
def cocycle (α β : RightSemidirect M T) : Additive ↥(extKernel M T) :=
  Additive.ofMul
    ⟨secMap M T α * secMap M T β * (secMap M T (α * β))⁻¹,
      secMap_mul_secMap_mul_inv_mem_extKernel M T α β⟩

/-- Definitional unfolding of `cocycle`. -/
theorem cocycle_def (α β : RightSemidirect M T) :
    cocycle M T α β = Additive.ofMul
      ⟨secMap M T α * secMap M T β * (secMap M T (α * β))⁻¹,
        secMap_mul_secMap_mul_inv_mem_extKernel M T α β⟩ := by rfl

/-- Underlying group element of `cocycle M T α β` in `Rack.EnvelGroup (AddAlexander M T)`. -/
@[simp, grind =]
theorem toMul_val_cocycle (α β : RightSemidirect M T) :
    (Additive.toMul (cocycle M T α β)).1 =
      secMap M T α * secMap M T β * (secMap M T (α * β))⁻¹ := by rfl

/-- Factorization $s(\alpha) s(\beta) = \varphi(\alpha, \beta) s(\alpha \beta)$. -/
theorem secMap_mul_secMap (α β : RightSemidirect M T) :
    secMap M T α * secMap M T β =
      (Additive.toMul (cocycle M T α β)).1 * secMap M T (α * β) := by
  rw [toMul_val_cocycle]; group

/-- Explicit generator formula
$\varphi((k, a), (m, b)) = e_0^{k - 1} e_a e_0^{m - 1} e_b e_{T^m a + b}^{-1} e_0^{1 - k - m}$. -/
theorem toMul_val_cocycle_mkSD (k m : ℤ) (a b : M) :
    (Additive.toMul (cocycle M T (mkSD k a) (mkSD m b))).1 =
      asGen M T 0 ^ (k - 1) * asGen M T a * (asGen M T 0 ^ (m - 1) * asGen M T b) *
        ((asGen M T ((m • T) a + b))⁻¹ * asGen M T 0 ^ (1 - k - m)) := by
  rw [toMul_val_cocycle, secMap_mkSD, secMap_mkSD, mkSD_mul, secMap_mkSD, mul_inv_rev,
    ← zpow_neg, show -(k + m - 1) = 1 - k - m by abel]

end SectionAndCocycle

/-! ### Properties of `φ` and Kernel Generation -/

section CocycleProperties

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- The $2$-cocycle identity
$\varphi(\beta, \gamma) - \varphi(\alpha \beta, \gamma) + \varphi(\alpha, \beta \gamma) -
\varphi(\alpha, \beta) = 0$. -/
theorem cocycle_cocycle (α β γ : RightSemidirect M T) :
    cocycle M T β γ - cocycle M T (α * β) γ + cocycle M T α (β * γ) - cocycle M T α β = 0 := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := extKernel_mul_comm M T }
  have h1 : secMap M T α * (secMap M T β * secMap M T γ) =
      (Additive.toMul (cocycle M T β γ)).1 * (Additive.toMul (cocycle M T α (β * γ))).1 *
        secMap M T (α * (β * γ)) := by
    rw [secMap_mul_secMap M T β γ, ← mul_assoc,
      extKernel_comm_envel M T (Additive.toMul (cocycle M T β γ)).2, mul_assoc,
      secMap_mul_secMap M T α (β * γ), mul_assoc]
  have h2 : (secMap M T α * secMap M T β) * secMap M T γ =
      (Additive.toMul (cocycle M T (α * β) γ)).1 * (Additive.toMul (cocycle M T α β)).1 *
        secMap M T (α * β * γ) := by
    rw [secMap_mul_secMap M T α β, mul_assoc, secMap_mul_secMap M T (α * β) γ, ← mul_assoc,
      extKernel_comm_envel M T (Additive.toMul (cocycle M T (α * β) γ)).2]
  have hmul : Additive.toMul (cocycle M T β γ) * Additive.toMul (cocycle M T α (β * γ)) =
      Additive.toMul (cocycle M T (α * β) γ) * Additive.toMul (cocycle M T α β) :=
    Subtype.ext (mul_right_cancel (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← h1, ← mul_assoc, h2, mul_assoc α β γ]))
  have hadd : cocycle M T β γ + cocycle M T α (β * γ) =
      cocycle M T (α * β) γ + cocycle M T α β := by
    apply Additive.toMul.injective; rw [toMul_add, toMul_add]; exact hmul
  calc cocycle M T β γ - cocycle M T (α * β) γ + cocycle M T α (β * γ) - cocycle M T α β
      = (cocycle M T β γ + cocycle M T α (β * γ)) -
          (cocycle M T (α * β) γ + cocycle M T α β) := by abel
    _ = 0 := by rw [hadd, sub_self]

/-- Right normalization $\varphi(\alpha, (m, 0)) = 0$. -/
@[simp]
theorem cocycle_mkSD_zero_right (α : RightSemidirect M T) (m : ℤ) :
    cocycle M T α (mkSD m 0) = 0 := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [toMul_val_cocycle, toMul_zero, OneMemClass.coe_one, mul_inv_eq_one]
  conv_lhs => rw [← mkSD_fst_snd α, secMap_mkSD, secMap_mkSD]
  conv_rhs => rw [← mkSD_fst_snd α, mkSD_mul, add_zero, secMap_mkSD]
  have hz : asGen M T 0 ^ (m - 1) * asGen M T 0 = asGen M T 0 ^ m := by
    rw [← zpow_add_one, sub_add_cancel]
  rw [mul_assoc (asGen M T 0 ^ (fstSD α - 1)), hz, asGen_mul_asGen_zero_zpow, ← mul_assoc,
    ← zpow_add, show fstSD α - 1 + m = fstSD α + m - 1 by abel]

/-- Left normalization $\varphi((k, 0), \beta) = 0$. -/
@[simp]
theorem cocycle_mkSD_zero_left (k : ℤ) (β : RightSemidirect M T) :
    cocycle M T (mkSD k 0) β = 0 := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [toMul_val_cocycle, toMul_zero, OneMemClass.coe_one, mul_inv_eq_one]
  conv_lhs => rw [← mkSD_fst_snd β, secMap_mkSD, secMap_mkSD]
  conv_rhs => rw [← mkSD_fst_snd β, mkSD_mul, map_zero, zero_add, secMap_mkSD]
  have hk : asGen M T 0 ^ (k - 1) * asGen M T 0 = asGen M T 0 ^ k := by
    rw [← zpow_add_one, sub_add_cancel]
  rw [hk, ← mul_assoc, ← zpow_add, show k + (fstSD β - 1) = k + fstSD β - 1 by abel]

/-- `cocycle M T 1 β = 0`. -/
@[simp]
theorem cocycle_one_left (β : RightSemidirect M T) : cocycle M T 1 β = 0 := by
  simpa [mkSD_zero_zero] using cocycle_mkSD_zero_left M T 0 β

/-- `cocycle M T α 1 = 0`. -/
@[simp]
theorem cocycle_one_right (α : RightSemidirect M T) : cocycle M T α 1 = 0 := by
  simpa [mkSD_zero_zero] using cocycle_mkSD_zero_right M T α 0

/-- Iterated equivariance $\varphi((k, T^n a), (m, T^n b)) = \varphi((k, a), (m, b))$. -/
theorem cocycle_mkSD_zsmul_map (n k m : ℤ) (a b : M) :
    cocycle M T (mkSD k ((n • T) a)) (mkSD m ((n • T) b)) =
      cocycle M T (mkSD k a) (mkSD m b) := by
  apply Additive.toMul.injective; apply Subtype.ext
  have hconj := extKernel_comm_envel M T
    (Additive.toMul (cocycle M T (mkSD k a) (mkSD m b))).2 (asGen M T 0 ^ n)
  have hpush : (Additive.toMul (cocycle M T (mkSD k a) (mkSD m b))).1 * asGen M T 0 ^ n =
      asGen M T 0 ^ n *
        (Additive.toMul (cocycle M T (mkSD k ((n • T) a)) (mkSD m ((n • T) b)))).1 := by
    calc (Additive.toMul (cocycle M T (mkSD k a) (mkSD m b))).1 * asGen M T 0 ^ n
        = secMap M T (mkSD k a) * secMap M T (mkSD m b) *
            ((secMap M T (mkSD (k + m) ((m • T) a + b)))⁻¹ * asGen M T 0 ^ n) := by
          rw [toMul_val_cocycle, mkSD_mul, mul_assoc]
      _ = secMap M T (mkSD k a) * (secMap M T (mkSD m b) * asGen M T 0 ^ n) *
            (secMap M T (mkSD (k + m) ((n • T) ((m • T) a + b))))⁻¹ := by
          rw [secMap_mkSD_inv_mul_asGen_zero_zpow]; simp only [mul_assoc]
      _ = (secMap M T (mkSD k a) * asGen M T 0 ^ n) * secMap M T (mkSD m ((n • T) b)) *
            (secMap M T (mkSD (k + m) ((m • T) ((n • T) a) + (n • T) b)))⁻¹ := by
          rw [secMap_mkSD_mul_asGen_zero_zpow, map_add, zsmul_addAut_add, zsmul_addAut_add,
            add_comm n m]; simp only [mul_assoc]
      _ = asGen M T 0 ^ n *
            (Additive.toMul (cocycle M T (mkSD k ((n • T) a)) (mkSD m ((n • T) b)))).1 := by
          rw [secMap_mkSD_mul_asGen_zero_zpow, toMul_val_cocycle, mkSD_mul]; simp only [mul_assoc]
  exact (mul_left_cancel (hconj.trans hpush)).symm

/-- Equivariance under $T$: $\varphi((k, T a), (m, T b)) = \varphi((k, a), (m, b))$. -/
@[simp]
theorem cocycle_mkSD_map (k m : ℤ) (a b : M) :
    cocycle M T (mkSD k (T a)) (mkSD m (T b)) = cocycle M T (mkSD k a) (mkSD m b) := by
  simpa [one_zsmul_addAut] using cocycle_mkSD_zsmul_map M T 1 k m a b

/-- Reduced form $\varphi((k, a), (m, b)) = e_0^{-1} e_{T^{-k} a} e_{T^{-k + 1 - m} b}
e_{T^{-k}(T a + T^{1 - m} b)}^{-1}$. -/
theorem toMul_val_cocycle_mkSD_reduced (k m : ℤ) (a b : M) :
    (Additive.toMul (cocycle M T (mkSD k a) (mkSD m b))).1 =
      (asGen M T 0)⁻¹ * asGen M T (((-k) • T) a) * asGen M T (((-k + 1 - m) • T) b) *
        (asGen M T (((-k) • T) (T a + ((1 - m) • T) b)))⁻¹ := by
  have hw : ((1 - k - m) • T) ((m • T) a + b) = ((-k) • T) (T a + ((1 - m) • T) b) := by
    rw [map_add, zsmul_addAut_add, map_add, zsmul_addAut_apply_T, zsmul_addAut_add,
      show 1 - k - m + m = -k + 1 by abel, show 1 - k - m = -k + (1 - m) by abel]
  calc (Additive.toMul (cocycle M T (mkSD k a) (mkSD m b))).1
      = asGen M T 0 ^ (k - 1) * asGen M T a * asGen M T 0 ^ (m - 1) * asGen M T b *
          ((asGen M T ((m • T) a + b))⁻¹ * asGen M T 0 ^ (1 - k - m)) := by
        rw [toMul_val_cocycle_mkSD]; simp only [mul_assoc]
    _ = asGen M T 0 ^ (k - 1) * asGen M T a * asGen M T 0 ^ (m - 1) *
          (asGen M T b * asGen M T 0 ^ (1 - k - m)) *
          (asGen M T (((1 - k - m) • T) ((m • T) a + b)))⁻¹ := by
        rw [asGen_inv_mul_asGen_zero_zpow]; simp only [mul_assoc]
    _ = asGen M T 0 ^ (k - 1) * asGen M T a *
          (asGen M T 0 ^ (m - 1) * asGen M T 0 ^ (1 - k - m)) *
          asGen M T (((1 - k - m) • T) b) *
          (asGen M T (((1 - k - m) • T) ((m • T) a + b)))⁻¹ := by
        rw [asGen_mul_asGen_zero_zpow]; simp only [mul_assoc]
    _ = asGen M T 0 ^ (k - 1) * (asGen M T a * asGen M T 0 ^ (-k)) *
          asGen M T (((-k + 1 - m) • T) b) *
          (asGen M T (((-k) • T) (T a + ((1 - m) • T) b)))⁻¹ := by
        rw [← zpow_add, show m - 1 + (1 - k - m) = -k by abel, hw,
          show 1 - k - m = -k + 1 - m by abel]; simp only [mul_assoc]
    _ = (asGen M T 0)⁻¹ * asGen M T (((-k) • T) a) * asGen M T (((-k + 1 - m) • T) b) *
          (asGen M T (((-k) • T) (T a + ((1 - m) • T) b)))⁻¹ := by
        rw [asGen_mul_asGen_zero_zpow, ← mul_assoc (asGen M T 0 ^ (k - 1)), ← zpow_add,
          show k - 1 + -k = -1 by abel, zpow_neg_one]

/-- First degree-$1$ reduction:
$\varphi((k, a), (m, b)) = \varphi((1, T^{1 - k} a), (m, T^{1 - k} b))$. -/
theorem cocycle_mkSD_eq_one_left_zsmul (k m : ℤ) (a b : M) :
    cocycle M T (mkSD k a) (mkSD m b) =
      cocycle M T (mkSD 1 (((1 - k) • T) a)) (mkSD m (((1 - k) • T) b)) := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [toMul_val_cocycle_mkSD_reduced, toMul_val_cocycle_mkSD_reduced]
  simp only [zsmul_addAut_add, zsmul_addAut_apply_T, map_add,
    show (-1 : ℤ) + (1 - k) = -k by abel, show (-1 : ℤ) + 1 - m + (1 - k) = -k + 1 - m by abel,
    show (-1 : ℤ) + 1 + (1 - k) = -k + 1 by abel,
    show (-1 : ℤ) + (1 - m + (1 - k)) = -k + (1 - m) by abel]

/-- Second degree-$1$ reduction:
$\varphi((1, T^{1 - k} a), (m, T^{1 - k} b)) = \varphi((1, a), (m, b))$. -/
theorem cocycle_mkSD_one_left_zsmul (k m : ℤ) (a b : M) :
    cocycle M T (mkSD 1 (((1 - k) • T) a)) (mkSD m (((1 - k) • T) b)) =
      cocycle M T (mkSD 1 a) (mkSD m b) :=
  cocycle_mkSD_zsmul_map M T (1 - k) 1 m a b

/-- Left degree-$1$ reduction $\varphi((k, a), (m, b)) = \varphi((1, a), (m, b))$. -/
theorem cocycle_mkSD_eq_one_left (k m : ℤ) (a b : M) :
    cocycle M T (mkSD k a) (mkSD m b) = cocycle M T (mkSD 1 a) (mkSD m b) :=
  (cocycle_mkSD_eq_one_left_zsmul M T k m a b).trans (cocycle_mkSD_one_left_zsmul M T k m a b)

/-- Right degree-$1$ reduction $\varphi((k, a), (m, b)) = \varphi((k, a), (1, T^{1 - m} b))$. -/
theorem cocycle_mkSD_eq_one_right (k m : ℤ) (a b : M) :
    cocycle M T (mkSD k a) (mkSD m b) =
      cocycle M T (mkSD k a) (mkSD 1 (((1 - m) • T) b)) := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [toMul_val_cocycle_mkSD_reduced, toMul_val_cocycle_mkSD_reduced]
  simp only [sub_self, zero_zsmul, AddAut.zero_apply, zsmul_addAut_add,
    show (-k : ℤ) + 1 - 1 + (1 - m) = -k + 1 - m by abel]

/-- Combined degree-$1$ reduction $\varphi((k, a), (m, b)) = \varphi((1, a), (1, T^{1 - m} b))$. -/
theorem cocycle_mkSD_eq_one_one (k m : ℤ) (a b : M) :
    cocycle M T (mkSD k a) (mkSD m b) =
      cocycle M T (mkSD 1 a) (mkSD 1 (((1 - m) • T) b)) :=
  (cocycle_mkSD_eq_one_left M T k m a b).trans (cocycle_mkSD_eq_one_right M T 1 m a b)

/-- Degree-$(1, 1)$ braiding symmetry
$\varphi((1, a), (1, b)) = \varphi((1, b), (1, T a + b - T b))$. -/
theorem cocycle_mkSD_one_one_braid (a b : M) :
    cocycle M T (mkSD 1 a) (mkSD 1 b) =
      cocycle M T (mkSD 1 b) (mkSD 1 (T a + (b - T b))) := by
  apply Additive.toMul.injective; apply Subtype.ext
  rw [toMul_val_cocycle_mkSD, toMul_val_cocycle_mkSD]
  simp only [sub_self, zpow_zero, one_mul, one_zsmul_addAut, zero_sub, zpow_neg_one]
  rw [asGen_mul_asGen, show T b + (T a + (b - T b)) = T a + b by abel,
    show T a + b - T b = T a + (b - T b) by abel]

/-- General braiding symmetry
$\varphi((k, a), (m, b)) = \varphi((m, T^{1 - k} b), (k, T^m a + (b - T b)))$. -/
theorem cocycle_mkSD_braid (k m : ℤ) (a b : M) :
    cocycle M T (mkSD k a) (mkSD m b) =
      cocycle M T (mkSD m (((1 - k) • T) b)) (mkSD k ((m • T) a + (b - T b))) := by
  rw [cocycle_mkSD_eq_one_one, cocycle_mkSD_one_one_braid,
    cocycle_mkSD_eq_one_one M T m k (((1 - k) • T) b) ((m • T) a + (b - T b)),
    ← cocycle_mkSD_zsmul_map M T (m - k) 1 1 (((1 - m) • T) b)
      (T a + (((1 - m) • T) b - T (((1 - m) • T) b)))]
  simp only [map_add, map_sub, zsmul_addAut_apply_T, zsmul_addAut_add,
    show m - k + (1 - m) = 1 - k by abel, show m - k + 1 = 1 - k + m by abel,
    show 1 - k + m + (1 - m) = 1 - k + 1 by abel]

/-- The image of `cocycle M T` generates `Additive ↥(extKernel M T)` as an additive subgroup. -/
theorem closure_range_cocycle_eq_top :
    AddSubgroup.closure (Set.range (Function.uncurry (cocycle M T))) = ⊤ := by
  rw [eq_top_iff]; intro x _
  let K := AddSubgroup.closure (Set.range (Function.uncurry (cocycle M T)))
  let defect (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) : Additive ↥(extKernel M T) :=
    Additive.ofMul ⟨g * (secMap M T (extHom M T g))⁻¹, by
      rw [extKernel_def, MonoidHom.mem_ker, map_mul, map_inv, extHom_secMap, mul_inv_cancel]⟩
  have hgen (g : Rack.EnvelGroup (Quandle.AddAlexander M T)) : defect g ∈ K := by
    have hg : g ∈ Subgroup.closure (Set.range (asElem : Quandle.AddAlexander M T → _)) := by
      rw [closure_range_asElem]; trivial
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨q, rfl⟩ := h
      have h1 : defect (asElem q) = 0 := Additive.toMul.injective (Subtype.ext <| by
        change asElem q * (secMap M T (extHom M T (asElem q)))⁻¹ = 1
        rw [show asElem q = asGen M T q.val by rw [asGen_def, Quandle.AddAlexander.ofVal_val],
          extHom_asGen, secMap_mkSD_one, mul_inv_cancel])
      rw [h1]; exact AddSubgroup.zero_mem K
    | one =>
      have h1 : defect 1 = 0 := Additive.toMul.injective (Subtype.ext <| by
        change 1 * (secMap M T (extHom M T 1))⁻¹ = 1; simp)
      rw [h1]; exact AddSubgroup.zero_mem K
    | mul u v _ _ ihu ihv =>
      have hmul : defect (u * v) =
          defect u + defect v + cocycle M T (extHom M T u) (extHom M T v) := by
        apply Additive.toMul.injective; apply Subtype.ext
        rw [toMul_add, toMul_add, Subgroup.coe_mul, Subgroup.coe_mul, toMul_val_cocycle]
        have hcomm := extKernel_comm_envel M T (Additive.toMul (defect v)).2
          (secMap M T (extHom M T u))
        change secMap M T (extHom M T u) * (v * (secMap M T (extHom M T v))⁻¹) =
          (v * (secMap M T (extHom M T v))⁻¹) * secMap M T (extHom M T u) at hcomm
        change u * v * (secMap M T (extHom M T (u * v)))⁻¹ =
          (u * (secMap M T (extHom M T u))⁻¹) * (v * (secMap M T (extHom M T v))⁻¹) *
            (secMap M T (extHom M T u) * secMap M T (extHom M T v) *
              (secMap M T (extHom M T u * extHom M T v))⁻¹)
        calc u * v * (secMap M T (extHom M T (u * v)))⁻¹
            = u * ((secMap M T (extHom M T u))⁻¹ *
                (secMap M T (extHom M T u) * (v * (secMap M T (extHom M T v))⁻¹))) *
                secMap M T (extHom M T v) * (secMap M T (extHom M T u * extHom M T v))⁻¹ := by
              rw [map_mul]; group
          _ = _ := by rw [hcomm]; group
      rw [hmul]
      exact AddSubgroup.add_mem K (AddSubgroup.add_mem K ihu ihv)
        (AddSubgroup.subset_closure ⟨(extHom M T u, extHom M T v), rfl⟩)
    | inv u _ ihu =>
      have hinv : defect u⁻¹ = -(defect u + cocycle M T (extHom M T u) (extHom M T u⁻¹)) := by
        apply Additive.toMul.injective; apply Subtype.ext
        rw [toMul_neg, toMul_add, InvMemClass.coe_inv, Subgroup.coe_mul, toMul_val_cocycle]
        have hcomm := extKernel_comm_envel M T (Additive.toMul (defect u⁻¹)).2 u
        change u * (u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹) =
          (u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹) * u at hcomm
        change u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹ =
          ((u * (secMap M T (extHom M T u))⁻¹) *
            (secMap M T (extHom M T u) * secMap M T (extHom M T u⁻¹) *
              (secMap M T (extHom M T u * extHom M T u⁻¹))⁻¹))⁻¹
        have hswap : u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹ =
            (secMap M T (extHom M T u⁻¹))⁻¹ * u⁻¹ := by
          calc u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹
              = (u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹) * u * u⁻¹ := by group
            _ = u * (u⁻¹ * (secMap M T (extHom M T u⁻¹))⁻¹) * u⁻¹ := by rw [← hcomm]
            _ = (secMap M T (extHom M T u⁻¹))⁻¹ * u⁻¹ := by group
        rw [← map_mul, mul_inv_cancel, map_one, secMap_one, inv_one, mul_one, hswap]; group
      rw [hinv]
      exact AddSubgroup.neg_mem K (AddSubgroup.add_mem K ihu
        (AddSubgroup.subset_closure ⟨(extHom M T u, extHom M T u⁻¹), rfl⟩))
  have hx : defect (Additive.toMul x).1 = x := Additive.toMul.injective (Subtype.ext <| by
    change (Additive.toMul x).1 * (secMap M T (extHom M T (Additive.toMul x).1))⁻¹ =
      (Additive.toMul x).1
    have hker : extHom M T (Additive.toMul x).1 = 1 :=
      MonoidHom.mem_ker.mp (by rw [← extKernel_def]; exact (Additive.toMul x).2)
    rw [hker, secMap_one, inv_one, mul_one])
  simpa only [hx] using hgen (Additive.toMul x).1

/-- The $2$-cocycle $\varphi$ generates $K(\mathrm{Al}(M, T))$:
$K(\mathrm{Al}(M, T)) = \langle \mathrm{Im}(\varphi) \rangle$. -/
theorem extKernel_eq_closure_range_cocycle :
    extKernel M T =
      Subgroup.closure (Set.range fun p : RightSemidirect M T × RightSemidirect M T ↦
        (Additive.toMul (cocycle M T p.1 p.2)).1) := by
  apply le_antisymm
  · intro g hg
    have hx : Additive.ofMul ⟨g, hg⟩ ∈
        AddSubgroup.closure (Set.range (Function.uncurry (cocycle M T))) := by
      rw [closure_range_cocycle_eq_top]; trivial
    let S := Subgroup.closure (Set.range fun p : RightSemidirect M T × RightSemidirect M T ↦
      (Additive.toMul (cocycle M T p.1 p.2)).1)
    have hind : ∀ y ∈ AddSubgroup.closure (Set.range (Function.uncurry (cocycle M T))),
        (Additive.toMul y).1 ∈ S := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem _ h => obtain ⟨⟨α, β⟩, rfl⟩ := h; exact Subgroup.subset_closure ⟨(α, β), rfl⟩
      | zero => exact Subgroup.one_mem S
      | add _ _ _ _ iha ihb => exact Subgroup.mul_mem S iha ihb
      | neg _ _ iha => exact Subgroup.inv_mem S iha
    exact hind _ hx
  · rw [Subgroup.closure_le]; rintro _ ⟨⟨α, β⟩, rfl⟩
    exact (Additive.toMul (cocycle M T α β)).2

end CocycleProperties

/-! ### Conjugation Compatibility of `secMap` -/

section SectionConjugation

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- Section conjugation: $s(\gamma^{-1} (k, a) \gamma) = s(k, T^p a + (1 - T^k) c)$ where
$\gamma = (p, c)$. -/
theorem secMap_conj (γ : RightSemidirect M T) (k : ℤ) (a : M) :
    secMap M T (γ⁻¹ * mkSD k a * γ) =
      secMap M T (mkSD k ((fstSD γ • T) a + (sndSD γ - (k • T) (sndSD γ)))) := by
  conv_lhs => rw [← mkSD_fst_snd γ, mkSD_conj]

/-- Explicit `(mkSD p c)` form of `secMap_conj`. -/
theorem secMap_conj_mkSD (p k : ℤ) (c a : M) :
    secMap M T ((mkSD p c)⁻¹ * mkSD k a * mkSD p c) =
      secMap M T (mkSD k ((p • T) a + (c - (k • T) c))) := by
  rw [mkSD_conj]

/-- Degree-$0$ conjugation remark: $s((0, c)^{-1} (0, a) (0, c)) = s(0, a)$. -/
theorem secMap_conj_mkSD_zero_zero (c a : M) :
    secMap M T ((mkSD 0 c)⁻¹ * mkSD 0 a * mkSD 0 c) = secMap M T (mkSD 0 a) := by
  simp only [secMap_conj_mkSD, zero_zsmul, AddAut.zero_apply, sub_self, add_zero]

/-- Degree-$1$ conjugation remark: $s((1, c)^{-1} (1, a) (1, c)) = s(1, T a + c - T c)$. -/
theorem secMap_conj_mkSD_one_one (c a : M) :
    secMap M T ((mkSD 1 c)⁻¹ * mkSD 1 a * mkSD 1 c) =
      secMap M T (mkSD 1 (T a + (c - T c))) := by
  simp only [secMap_conj_mkSD, one_zsmul_addAut]

/-- In degree `1`, `secMap M T` is compatible with conjugation:
$s(\gamma^{-1} (1, a) \gamma) = s(\gamma)^{-1} s(1, a) s(\gamma)$. -/
theorem secMap_conj_one (γ : RightSemidirect M T) (a : M) :
    secMap M T (γ⁻¹ * mkSD 1 a * γ) =
      (secMap M T γ)⁻¹ * secMap M T (mkSD 1 a) * secMap M T γ := by
  rw [secMap_conj, one_zsmul_addAut, secMap_mkSD_one, secMap_def, secMap_mkSD_one, mul_inv_rev,
    ← zpow_neg, show -(fstSD γ - 1) = 1 - fstSD γ by abel]
  calc asGen M T ((fstSD γ • T) a + (sndSD γ - T (sndSD γ)))
      = (asGen M T (sndSD γ))⁻¹ * asGen M T (((fstSD γ - 1) • T) a) * asGen M T (sndSD γ) := by
        rw [mul_assoc, asGen_mul_asGen,
          show T (((fstSD γ - 1) • T) a) + sndSD γ - T (sndSD γ) =
            (fstSD γ • T) a + (sndSD γ - T (sndSD γ)) by
            rw [apply_zsmul_addAut, add_comm 1 (fstSD γ - 1), sub_add_cancel]; abel,
          inv_mul_cancel_left]
    _ = (asGen M T (sndSD γ))⁻¹ *
          (asGen M T 0 ^ (1 - fstSD γ) * (asGen M T 0 ^ (fstSD γ - 1) *
            asGen M T (((fstSD γ - 1) • T) a))) * asGen M T (sndSD γ) := by
        rw [← mul_assoc (asGen M T 0 ^ (1 - fstSD γ)), ← zpow_add,
          show 1 - fstSD γ + (fstSD γ - 1) = 0 by abel, zpow_zero, one_mul]
    _ = (asGen M T (sndSD γ))⁻¹ * asGen M T 0 ^ (1 - fstSD γ) * asGen M T a *
          (asGen M T 0 ^ (fstSD γ - 1) * asGen M T (sndSD γ)) := by
        rw [← asGen_mul_asGen_zero_zpow]; simp only [mul_assoc]

end SectionConjugation

/-! ### Degree-0 Restriction `φ₀` and Commutator Pairing `λ` -/

section DegreeZeroCocycle

variable (M : Type*) [AddCommGroup M] (T : AddAut M)

/-- Degree-$0$ restriction $\varphi_0(a, b) = \varphi((0, a), (0, b))$. -/
def cocycleZero (a b : M) : Additive ↥(extKernel M T) :=
  cocycle M T (mkSD 0 a) (mkSD 0 b)

/-- Definitional unfolding of `cocycleZero`. -/
theorem cocycleZero_def (a b : M) :
    cocycleZero M T a b = cocycle M T (mkSD 0 a) (mkSD 0 b) := by rfl

/-- Explicit generator formula $\varphi_0(a, b) = e_0^{-1} e_a e_0^{-1} e_b e_{a + b}^{-1} e_0$.
-/
@[simp, grind =]
theorem toMul_val_cocycleZero (a b : M) :
    (Additive.toMul (cocycleZero M T a b)).1 =
      (asGen M T 0)⁻¹ * asGen M T a * ((asGen M T 0)⁻¹ * asGen M T b) *
        ((asGen M T (a + b))⁻¹ * asGen M T 0) := by
  rw [cocycleZero_def, toMul_val_cocycle_mkSD]
  simp only [zero_sub, zpow_neg_one, zero_zsmul, AddAut.zero_apply, sub_zero, zpow_one]

/-- Degree-$0$ cocycle identity
$\varphi_0(b, c) - \varphi_0(a + b, c) + \varphi_0(a, b + c) - \varphi_0(a, b) = 0$. -/
theorem cocycleZero_cocycle (a b c : M) :
    cocycleZero M T b c - cocycleZero M T (a + b) c +
      cocycleZero M T a (b + c) - cocycleZero M T a b = 0 := by
  simpa [cocycleZero_def, mkSD_mul] using
    cocycle_cocycle M T (mkSD 0 a) (mkSD 0 b) (mkSD 0 c)

/-- Right normalization $\varphi_0(a, 0) = 0$. -/
@[simp]
theorem cocycleZero_zero_right (a : M) : cocycleZero M T a 0 = 0 :=
  cocycle_mkSD_zero_right M T (mkSD 0 a) 0

/-- Left normalization $\varphi_0(0, b) = 0$. -/
@[simp]
theorem cocycleZero_zero_left (b : M) : cocycleZero M T 0 b = 0 :=
  cocycle_mkSD_zero_left M T 0 (mkSD 0 b)

/-- $T$-invariance $\varphi_0(T a, T b) = \varphi_0(a, b)$. -/
@[simp]
theorem cocycleZero_map (a b : M) : cocycleZero M T (T a) (T b) = cocycleZero M T a b :=
  cocycle_mkSD_map M T 0 0 a b

/-- Braiding identity $\varphi_0(a, b) = \varphi_0(T b, a + (b - T b))$. -/
theorem cocycleZero_braid (a b : M) :
    cocycleZero M T a b = cocycleZero M T (T b) (a + (b - T b)) := by
  simpa [cocycleZero_def, one_zsmul_addAut] using cocycle_mkSD_braid M T 0 0 a b

/-- Commutator pairing $\lambda(x, y) = \varphi_0(y, x) - \varphi_0(x, y)$ on $M$. -/
def commCocycle (x y : M) : Additive ↥(extKernel M T) :=
  cocycleZero M T y x - cocycleZero M T x y

/-- Definitional unfolding of `commCocycle`. -/
theorem commCocycle_def (x y : M) :
    commCocycle M T x y = cocycleZero M T y x - cocycleZero M T x y := by rfl

/-- Commutator interpretation
$\lambda(x, y) = [s(0, y), s(0, x)] = [e_0^{-1} e_y, e_0^{-1} e_x]$. -/
theorem toMul_val_commCocycle_eq_commutator (x y : M) :
    (Additive.toMul (commCocycle M T x y)).1 =
      ⁅secMap M T (mkSD 0 y), secMap M T (mkSD 0 x)⁆ := by
  rw [commCocycle_def, toMul_sub, Subgroup.coe_div, div_eq_mul_inv]
  change (Additive.toMul (cocycleZero M T y x)).1 *
      ((Additive.toMul (cocycleZero M T x y)).1)⁻¹ = _
  rw [toMul_val_cocycleZero, toMul_val_cocycleZero, secMap_mkSD_zero, secMap_mkSD_zero,
    commutatorElement_def, add_comm x y]
  group

/-- First expression $\lambda(u, v) = \varphi_0(v - T v, u)$. -/
theorem commCocycle_eq_cocycleZero_left (u v : M) :
    commCocycle M T u v = cocycleZero M T (v - T v) u := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := extKernel_mul_comm M T }
  have h1 : cocycleZero M T (T v) (v - T v) = 0 := by
    have hb := cocycleZero_braid M T 0 v; rw [zero_add, cocycleZero_zero_left] at hb; exact hb.symm
  have h2 : cocycleZero M T (T v) ((v - T v) + u) = cocycleZero M T u v := by
    rw [add_comm (v - T v) u, ← cocycleZero_braid M T u v]
  have hcoc := cocycleZero_cocycle M T (T v) (v - T v) u
  rw [show T v + (v - T v) = v by abel, h1, h2, sub_zero] at hcoc
  rw [commCocycle_def, ← sub_zero (cocycleZero M T (v - T v) u), ← hcoc]; abel

/-- Skew-symmetry $\lambda(u, v) = -\lambda(v, u)$. -/
theorem commCocycle_skew (u v : M) : commCocycle M T u v = -commCocycle M T v u := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := extKernel_mul_comm M T }
  rw [commCocycle_def, commCocycle_def]; abel

/-- Left zero property $\lambda(0, v) = 0$. -/
@[simp]
theorem commCocycle_zero_left (v : M) : commCocycle M T 0 v = 0 := by
  rw [commCocycle_def, cocycleZero_zero_right, cocycleZero_zero_left, sub_self]

/-- Right zero property $\lambda(u, 0) = 0$. -/
@[simp]
theorem commCocycle_zero_right (u : M) : commCocycle M T u 0 = 0 := by
  rw [commCocycle_skew, commCocycle_zero_left, neg_zero]

/-- Left additivity $\lambda(u + v, w) = \lambda(u, w) + \lambda(v, w)$. -/
theorem commCocycle_add_left (u v w : M) :
    commCocycle M T (u + v) w = commCocycle M T u w + commCocycle M T v w := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := extKernel_mul_comm M T }
  have hassoc (a b c : M) :
      cocycleZero M T b c + cocycleZero M T a (b + c) =
        cocycleZero M T (a + b) c + cocycleZero M T a b := by
    have h := cocycleZero_cocycle M T a b c
    rw [← zero_add (cocycleZero M T (a + b) c + cocycleZero M T a b), ← h]; abel
  have hstep (a b : M) :
      commCocycle M T (a + (b - T b)) w - commCocycle M T (a + b) w =
        commCocycle M T (b - T b) w - commCocycle M T b w := by
    have hA : commCocycle M T a b + commCocycle M T (a + (b - T b)) w =
        commCocycle M T a (b + w) + commCocycle M T (b - T b) w := by
      rw [commCocycle_eq_cocycleZero_left, commCocycle_eq_cocycleZero_left,
        commCocycle_eq_cocycleZero_left, commCocycle_eq_cocycleZero_left,
        show b + w - T (b + w) = (w - T w) + (b - T b) by rw [map_add]; abel,
        add_comm a (b - T b)]
      exact hassoc (w - T w) (b - T b) a
    have hB : commCocycle M T (a + b) w + commCocycle M T a b =
        commCocycle M T a (b + w) + commCocycle M T b w := by
      have h1 := hassoc a b w; have h2 := hassoc w b a
      rw [add_comm b a, add_comm w b] at h2
      rw [commCocycle_def, commCocycle_def, commCocycle_def, commCocycle_def]
      calc (cocycleZero M T w (a + b) - cocycleZero M T (a + b) w) +
            (cocycleZero M T b a - cocycleZero M T a b)
          = (cocycleZero M T b a + cocycleZero M T w (a + b)) -
              (cocycleZero M T (a + b) w + cocycleZero M T a b) := by abel
        _ = (cocycleZero M T (b + w) a + cocycleZero M T w b) -
              (cocycleZero M T b w + cocycleZero M T a (b + w)) := by rw [h2, ← h1]
        _ = _ := by abel
    calc commCocycle M T (a + (b - T b)) w - commCocycle M T (a + b) w
        = (commCocycle M T a b + commCocycle M T (a + (b - T b)) w) -
            (commCocycle M T (a + b) w + commCocycle M T a b) := by abel
      _ = _ := by rw [hA, hB]; abel
  let b := -(T.symm v)
  have h1 : (u - b) + b = u := sub_add_cancel u b
  have h2 : -(T b) = v := by simp [b]
  have h3 : (u - b) + (b - T b) = u + v := by
    calc (u - b) + (b - T b) = ((u - b) + b) + -(T b) := by abel
      _ = u + v := by rw [h1, h2]
  have hs := (hstep (u - b) b).trans ((hstep (-b) b).symm.trans (by
    rw [neg_add_cancel, commCocycle_zero_left, sub_zero,
      show -b + (b - T b) = -(T b) by abel]))
  rw [h1, h2, h3] at hs
  calc commCocycle M T (u + v) w
      = (commCocycle M T (u + v) w - commCocycle M T u w) + commCocycle M T u w := by abel
    _ = commCocycle M T u w + commCocycle M T v w := by rw [hs]; abel

/-- Right additivity $\lambda(u, v + w) = \lambda(u, v) + \lambda(u, w)$. -/
theorem commCocycle_add_right (u v w : M) :
    commCocycle M T u (v + w) = commCocycle M T u v + commCocycle M T u w := by
  let _ : CommGroup ↥(extKernel M T) :=
    { (inferInstance : Group ↥(extKernel M T)) with mul_comm := extKernel_mul_comm M T }
  rw [commCocycle_skew, commCocycle_add_left, neg_add, ← commCocycle_skew,
    ← commCocycle_skew, add_comm]

/-- Vanishing on the diagonal $\lambda(u, u) = 0$. -/
@[simp]
theorem commCocycle_self (u : M) : commCocycle M T u u = 0 := by
  rw [commCocycle_def, sub_self]

/-- $T$-invariance $\lambda(T u, T v) = \lambda(u, v)$. -/
@[simp]
theorem commCocycle_map (u v : M) : commCocycle M T (T u) (T v) = commCocycle M T u v := by
  rw [commCocycle_def, cocycleZero_map, cocycleZero_map, ← commCocycle_def]

/-- Antisymmetry identity $\varphi_0(a, b - T b) = -\varphi_0(a - T a, T b)$. -/
theorem cocycleZero_sub_right (a b : M) :
    cocycleZero M T a (b - T b) = -cocycleZero M T (a - T a) (T b) := by
  have hvan : cocycleZero M T (T (b - T b)) ((b - T b) - T (b - T b)) = 0 := by
    have hb := cocycleZero_braid M T 0 (b - T b)
    rw [zero_add, cocycleZero_zero_left] at hb; exact hb.symm
  calc cocycleZero M T a (b - T b)
      = cocycleZero M T (T (b - T b)) (a + ((b - T b) - T (b - T b))) :=
          cocycleZero_braid M T a (b - T b)
    _ = commCocycle M T (a + ((b - T b) - T (b - T b))) (T b) := by
          rw [commCocycle_eq_cocycleZero_left, map_sub]
    _ = commCocycle M T a (T b) + commCocycle M T ((b - T b) - T (b - T b)) (T b) :=
          commCocycle_add_left M T _ _ _
    _ = commCocycle M T a (T b) := by
          rw [commCocycle_eq_cocycleZero_left M T ((b - T b) - T (b - T b)) (T b), ← map_sub,
            hvan, add_zero]
    _ = -commCocycle M T (T b) a := commCocycle_skew M T a (T b)
    _ = -cocycleZero M T (a - T a) (T b) := by rw [commCocycle_eq_cocycleZero_left]

/-- Second expression $\lambda(u, v) = \varphi_0(u, T^{-1} v - v)$. -/
theorem commCocycle_eq_cocycleZero_right (u v : M) :
    commCocycle M T u v = cocycleZero M T u (T.symm v - v) := by
  have h := cocycleZero_sub_right M T u (T.symm v)
  rw [AddEquiv.apply_symm_apply, ← commCocycle_eq_cocycleZero_left] at h
  rw [h, ← commCocycle_skew]

end DegreeZeroCocycle

end Papers.arxiv_2510_00830

end
