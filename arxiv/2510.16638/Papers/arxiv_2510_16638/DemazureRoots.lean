module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Papers.arxiv_2510_16638.Defs

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Demazure Roots, Locally Nilpotent Derivations, and Root Comultiplication

Formalization of Section 2.2 (Demazure roots, homogeneous locally nilpotent derivations,
and one-parameter unipotent $\mathbb{G}_a$-actions $H_e$) and Definition 4.1 (compatible
families of Demazure roots and the root monoid comultiplication formula `\eqref{1fin_mult}`)
from Nistiuk and Zaitseva (`arXiv:2510.16638`).

## Main declarations

- **Demazure roots and derivations**: `IsDemazureRoot`, `demazureShift`,
  `demazureDerivation`, `isLocallyNilpotent_demazureDerivation`.
- **One-parameter unipotent actions $H_e$**: `demazureExpAlgHom`, `demazureExpAlgEquiv`,
  `demazureActPoint`, `torusActPoint_demazureActPoint`.
- **Compatible root families and root monoid operations**: `IsCompatibleRootFamily`,
  `rootIndexBox`, `rootBinomCoeff`, `rootShiftSnd`, `rootShiftFstCompl`, `rootComulLinear`,
  `rootCounit`, `rootMulVal`.
-/

public section

open scoped TensorProduct
open TauCeti.Toric

namespace Papers.arxiv_2510_16638

section DemazureRoots

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A Demazure root $e \in \mathfrak{R}_\rho \subseteq M$ of an affine toric cone $\sigma$
associated to a ray $\rho \in \mathrm{Ray}(\sigma)$ (Section 2.2):
$\langle p_\rho, e \rangle = -1$ and $\langle p_{\rho'}, e \rangle \ge 0$ for $\rho' \ne \rho$. -/
def IsDemazureRoot (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) (e : N →+ ℤ) : Prop :=
  e (primitiveGenerator hi hσ ρ) = -1 ∧
    ∀ ρ' : ToricRay σ, ρ' ≠ ρ → 0 ≤ e (primitiveGenerator hi hσ ρ')

/-- Definitional unfolding of `IsDemazureRoot`. -/
theorem isDemazureRoot_iff (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) (e : N →+ ℤ) :
    IsDemazureRoot hi hσ ρ e ↔
      e (primitiveGenerator hi hσ ρ) = -1 ∧
        ∀ ρ' : ToricRay σ, ρ' ≠ ρ → 0 ≤ e (primitiveGenerator hi hσ ρ') := by
  rfl

theorem add_nsmul_mem_dualSemigroup_of_isDemazureRoot {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) {u : dualSemigroup hi σ} {m : ℕ}
    (hm : (m : ℤ) ≤ u.1 (primitiveGenerator hi hσ ρ)) :
    u.1 + m • e ∈ dualSemigroup hi σ := by
  rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ]
  intro ρ'
  rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
  by_cases hρ' : ρ' = ρ
  · subst hρ'
    rw [he.1]
    linarith
  · have hu' : 0 ≤ u.1 (primitiveGenerator hi hσ ρ') :=
      (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ'
    have he' : 0 ≤ e (primitiveGenerator hi hσ ρ') := he.2 ρ' hρ'
    nlinarith

/-- The shifted dual semigroup element $u + m e \in S_\sigma$ for $m \le \langle p_\rho, u \rangle$
(defaulting to $u$ out of range). -/
noncomputable def demazureShift {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (u : dualSemigroup hi σ) (m : ℕ) : dualSemigroup hi σ :=
  if hm : (m : ℤ) ≤ u.1 (primitiveGenerator hi hσ ρ) then
    ⟨u.1 + m • e, add_nsmul_mem_dualSemigroup_of_isDemazureRoot he hm⟩
  else u

theorem demazureShift_coe {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (u : dualSemigroup hi σ) {m : ℕ} (hm : (m : ℤ) ≤ u.1 (primitiveGenerator hi hσ ρ)) :
    (demazureShift he u m : N →+ ℤ) = u.1 + m • e := by
  simp [demazureShift, hm]

@[simp]
theorem demazureShift_zero {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (u : dualSemigroup hi σ) :
    demazureShift he u 0 = u := by
  have hu0 : (0 : ℤ) ≤ u.1 (primitiveGenerator hi hσ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ
  ext n
  simp [demazureShift, hu0]

/-- The homogeneous locally nilpotent derivation $\delta_e$ on $K[S_\sigma]$ attached to a
Demazure root $e \in \mathfrak{R}_\rho$, defined on monomials by
$\delta_e(\chi^u) = \langle p_\rho, u \rangle \chi^{u + e}$. -/
noncomputable def demazureDerivation (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) :
    Derivation K (ToricRing K hi σ) (ToricRing K hi σ) := by
  classical
  let f : dualSemigroup hi σ → ToricRing K hi σ := fun u =>
    if 1 ≤ u.1 (primitiveGenerator hi hσ ρ) then
      (u.1 (primitiveGenerator hi hσ ρ) : K) • charMonomial K (demazureShift he u 1)
    else 0
  let L : ToricRing K hi σ →ₗ[K] ToricRing K hi σ := toricRingLinear f
  refine
    { toLinearMap := L
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · rw [← charMonomial_zero K]
    change toricRingLinear f (charMonomial K 0) = 0
    rw [toricRingLinear_charMonomial]
    simp [f]
  · intro a b
    simp only [smul_eq_mul]
    refine toricRing_induction_linear
      (P := fun a => L (a * b) = a * L b + b * L a) ?_ ?_ ?_ a
    · simp
    · intro x y hx hy
      rw [add_mul, map_add, map_add, add_mul, mul_add, hx, hy]
      abel
    · intro u c
      refine toricRing_induction_linear
        (P := fun b => L (AddMonoidAlgebra.single u c * b) =
          AddMonoidAlgebra.single u c * L b + b * L (AddMonoidAlgebra.single u c)) ?_ ?_ ?_ b
      · simp
      · intro x y hx hy
        rw [mul_add, map_add, map_add, mul_add, add_mul, hx, hy]
        abel
      · intro v d
        have hsingle : ∀ (w : dualSemigroup hi σ) (r : K),
            L (AddMonoidAlgebra.single w r) = r • f w := fun w r => toricRingLinear_single f w r
        rw [AddMonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle]
        have hu0 : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
          (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ
        have hv0 : 0 ≤ v.1 (primitiveGenerator hi hσ ρ) :=
          (mem_dualSemigroup_iff_primitiveGenerator hi hσ v.1).mp v.2 ρ
        have hadd : (u + v).1 (primitiveGenerator hi hσ ρ) =
            u.1 (primitiveGenerator hi hσ ρ) + v.1 (primitiveGenerator hi hσ ρ) := rfl
        by_cases hu : 1 ≤ u.1 (primitiveGenerator hi hσ ρ) <;>
          by_cases hv : 1 ≤ v.1 (primitiveGenerator hi hσ ρ)
        · have huv : 1 ≤ (u + v).1 (primitiveGenerator hi hσ ρ) := by omega
          simp only [f, hu, hv, huv, ↓reduceIte, charMonomial_def]
          rw [smul_smul, smul_smul, smul_smul,
            AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
            AddMonoidAlgebra.smul_single, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single]
          have h1 : v + demazureShift he u 1 = demazureShift he (u + v) 1 := by
            ext n
            simp [demazureShift_coe he u (by exact_mod_cast hu),
              demazureShift_coe he (u + v) (by exact_mod_cast huv)]
            ring
          have h2 : u + demazureShift he v 1 = demazureShift he (u + v) 1 := by
            ext n
            simp [demazureShift_coe he v (by exact_mod_cast hv),
              demazureShift_coe he (u + v) (by exact_mod_cast huv), add_assoc]
          rw [h1, h2, ← AddMonoidAlgebra.single_add]
          congr 1
          rw [hadd]
          push_cast
          ring
        · have hvz : v.1 (primitiveGenerator hi hσ ρ) = 0 := by omega
          have huv : 1 ≤ (u + v).1 (primitiveGenerator hi hσ ρ) := by omega
          simp only [f, hu, hv, huv, ↓reduceIte, smul_zero, mul_zero, zero_add, charMonomial_def]
          rw [smul_smul, smul_smul, AddMonoidAlgebra.smul_single,
            AddMonoidAlgebra.smul_single, AddMonoidAlgebra.single_mul_single]
          have h1 : v + demazureShift he u 1 = demazureShift he (u + v) 1 := by
            ext n
            simp [demazureShift_coe he u (by exact_mod_cast hu),
              demazureShift_coe he (u + v) (by exact_mod_cast huv)]
            ring
          rw [h1]
          congr 1
          rw [hadd, hvz, add_zero]
          ring
        · have huz : u.1 (primitiveGenerator hi hσ ρ) = 0 := by omega
          have huv : 1 ≤ (u + v).1 (primitiveGenerator hi hσ ρ) := by omega
          simp only [f, hu, hv, huv, ↓reduceIte, smul_zero, mul_zero, add_zero, charMonomial_def]
          rw [smul_smul, smul_smul, AddMonoidAlgebra.smul_single,
            AddMonoidAlgebra.smul_single, AddMonoidAlgebra.single_mul_single]
          have h2 : u + demazureShift he v 1 = demazureShift he (u + v) 1 := by
            ext n
            simp [demazureShift_coe he v (by exact_mod_cast hv),
              demazureShift_coe he (u + v) (by exact_mod_cast huv), add_assoc]
          rw [h2]
          congr 1
          rw [hadd, huz, zero_add]
          ring
        · have huz : u.1 (primitiveGenerator hi hσ ρ) = 0 := by omega
          have hvz : v.1 (primitiveGenerator hi hσ ρ) = 0 := by omega
          have huv : ¬ 1 ≤ (u + v).1 (primitiveGenerator hi hσ ρ) := by omega
          simp only [f, hu, hv, huv, ↓reduceIte, smul_zero, mul_zero, add_zero]

/-- Evaluation of `demazureDerivation` on a character monomial when
$\langle p_\rho, u \rangle \ge 1$. -/
theorem demazureDerivation_charMonomial_of_pos {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (u : dualSemigroup hi σ) (hu : 1 ≤ u.1 (primitiveGenerator hi hσ ρ)) :
    demazureDerivation K hσ ρ he (charMonomial K u) =
      (u.1 (primitiveGenerator hi hσ ρ) : K) • charMonomial K (demazureShift he u 1) := by
  classical
  change toricRingLinear _ (charMonomial K u) = _
  rw [toricRingLinear_charMonomial]
  simp [hu]

/-- Evaluation of `demazureDerivation` on a character monomial when
$\langle p_\rho, u \rangle = 0$. -/
theorem demazureDerivation_charMonomial_of_zero {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (u : dualSemigroup hi σ) (hu : u.1 (primitiveGenerator hi hσ ρ) = 0) :
    demazureDerivation K hσ ρ he (charMonomial K u) = 0 := by
  classical
  change toricRingLinear _ (charMonomial K u) = _
  rw [toricRingLinear_charMonomial]
  simp [hu]

/-- Every Demazure derivation $\delta_e$ is locally nilpotent on $K[S_\sigma]$ (Section 2.2). -/
theorem isLocallyNilpotent_demazureDerivation {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) :
    (demazureDerivation K hσ ρ he).IsLocallyNilpotent := by
  let D := demazureDerivation K hσ ρ he
  have hlin : ∀ (k : ℕ) (c : K) (a : ToricRing K hi σ), D^[k] (c • a) = c • D^[k] a := by
    intro k
    induction k with
    | zero => intro c a; rfl
    | succ k ihk =>
      intro c a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]
      exact D.toLinearMap.map_smul c (D^[k] a)
  have hzero : ∀ (k : ℕ), D^[k] (0 : ToricRing K hi σ) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
  have hadd : ∀ (k : ℕ) (x y : ToricRing K hi σ), D^[k] (x + y) = D^[k] x + D^[k] y := by
    intro k
    induction k with
    | zero => intro x y; rfl
    | succ k ihk =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ihk, map_add]
  have hmono_k : ∀ {k₁ k₂ : ℕ} {x : ToricRing K hi σ}, k₁ ≤ k₂ → D^[k₁] x = 0 →
      D^[k₂] x = 0 := by
    intro k₁ k₂ x hle hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, Function.iterate_add_apply, hx, hzero]
  have hmono : ∀ (n : ℕ) (u : dualSemigroup hi σ),
      u.1 (primitiveGenerator hi hσ ρ) < n → D^[n] (charMonomial K u) = 0 := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have h0 : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
        (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ
      omega
    | succ n ih =>
      intro u hu
      rw [Function.iterate_succ_apply]
      by_cases hpos : 1 ≤ u.1 (primitiveGenerator hi hσ ρ)
      · rw [demazureDerivation_charMonomial_of_pos hσ ρ he u hpos, hlin]
        have hlt : (demazureShift he u 1).1 (primitiveGenerator hi hσ ρ) < n := by
          rw [demazureShift_coe he u (by exact_mod_cast hpos), AddMonoidHom.add_apply,
            one_nsmul, he.1]
          omega
        rw [ih _ hlt, smul_zero]
      · have h0 : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
          (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ
        have hz : u.1 (primitiveGenerator hi hσ ρ) = 0 := by omega
        rw [demazureDerivation_charMonomial_of_zero hσ ρ he u hz, hzero]
  rw [Derivation.isLocallyNilpotent_iff]
  intro f
  refine toricRing_induction_linear
    (P := fun f => ∃ n, D^[n] f = 0) ?_ ?_ ?_ f
  · exact ⟨0, rfl⟩
  · rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    refine ⟨max na nb, ?_⟩
    rw [hadd, hmono_k (le_max_left _ _) ha, hmono_k (le_max_right _ _) hb, add_zero]
  · intro u c
    refine ⟨(u.1 (primitiveGenerator hi hσ ρ)).toNat + 1, ?_⟩
    have hsmul : AddMonoidAlgebra.single u c = c • charMonomial K u := by
      simp [charMonomial_def, AddMonoidAlgebra.smul_single]
    rw [hsmul, hlin, hmono, smul_zero]
    omega

/-- The algebra endomorphism $\exp(t \delta_e) : K[S_\sigma] \to K[S_\sigma]$ attached to a
Demazure root $e \in \mathfrak{R}_\rho$ and scalar $t \in K$, sending
$\chi^u \mapsto \sum_{m=0}^{\langle p_\rho, u \rangle} \binom{\langle p_\rho, u \rangle}{m} t^m
\chi^{u + m e}$. -/
noncomputable def demazureExpAlgHom {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : K) : ToricRing K hi σ →ₐ[K] ToricRing K hi σ := by
  let g : dualSemigroup hi σ → ToricRing K hi σ := fun u =>
    ∑ m ∈ Finset.range ((u.1 (primitiveGenerator hi hσ ρ)).toNat + 1),
      ((Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) * t ^ m) •
        charMonomial K (demazureShift he u m)
  refine AddMonoidAlgebra.lift K (ToricRing K hi σ) (dualSemigroup hi σ)
    { toFun := fun u => g (Multiplicative.toAdd u)
      map_one' := by
        change g 0 = 1
        simp [g]
      map_mul' := fun u v => ?_ }
  change g (Multiplicative.toAdd u + Multiplicative.toAdd v) =
    g (Multiplicative.toAdd u) * g (Multiplicative.toAdd v)
  set a := Multiplicative.toAdd u
  set b := Multiplicative.toAdd v
  set da := (a.1 (primitiveGenerator hi hσ ρ)).toNat
  set db := (b.1 (primitiveGenerator hi hσ ρ)).toNat
  have ha0 : 0 ≤ a.1 (primitiveGenerator hi hσ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hσ a.1).mp a.2 ρ
  have hb0 : 0 ≤ b.1 (primitiveGenerator hi hσ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hσ b.1).mp b.2 ρ
  have hab : ((a + b).1 (primitiveGenerator hi hσ ρ)).toNat = da + db := by
    change (a.1 (primitiveGenerator hi hσ ρ) + b.1 (primitiveGenerator hi hσ ρ)).toNat = _
    omega
  simp only [g, hab]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← charMonomial_add]
  rw [← Finset.sum_product']
  have hpart :
      (∑ k ∈ Finset.range (da + db + 1),
          ((Nat.choose (da + db) k : K) * t ^ k) • charMonomial K (demazureShift he (a + b) k)) =
      ∑ k ∈ Finset.range (da + db + 1),
        ∑ p ∈ (Finset.range (da + 1) ×ˢ Finset.range (db + 1)).filter (fun p => p.1 + p.2 = k),
          (((Nat.choose da p.1 : K) * t ^ p.1) * ((Nat.choose db p.2 : K) * t ^ p.2)) •
            charMonomial K (demazureShift he a p.1 + demazureShift he b p.2) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ da + db := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmon : ∀ p ∈ (Finset.range (da + 1) ×ˢ Finset.range (db + 1)).filter
        (fun p => p.1 + p.2 = k),
        demazureShift he a p.1 + demazureShift he b p.2 = demazureShift he (a + b) k := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      ext n
      rw [AddSubmonoid.coe_add, demazureShift_coe he a (by omega),
        demazureShift_coe he b (by omega),
        demazureShift_coe he (a + b) (by
          change (k : ℤ) ≤ a.1 (primitiveGenerator hi hσ ρ) + b.1 (primitiveGenerator hi hσ ρ)
          omega)]
      simp only [AddSubmonoid.coe_add, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
        nsmul_eq_mul]
      rw [← hp.2]
      push_cast
      ring
    trans ∑ p ∈ (Finset.range (da + 1) ×ˢ Finset.range (db + 1)).filter (fun p => p.1 + p.2 = k),
        (((Nat.choose da p.1 : K) * (Nat.choose db p.2 : K)) * t ^ k) •
          charMonomial K (demazureShift he (a + b) k)
    · rw [← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_mul]
      congr 1
      have hvand := Nat.add_choose_eq da db k
      have hcast : (Nat.choose (da + db) k : K) =
          ∑ p ∈ Finset.antidiagonal k, (Nat.choose da p.1 : K) * (Nat.choose db p.2 : K) := by
        rw [hvand]
        push_cast
        rfl
      rw [hcast]
      symm
      apply Finset.sum_subset_zero_on_sdiff
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_antidiagonal.mpr hp.2
      · intro p hp
        rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        push Not at hp
        have hgt : da < p.1 ∨ db < p.2 := by
          by_contra hle
          push Not at hle
          exact hp.2 ⟨by omega, by omega⟩ hp.1
        rcases hgt with h1 | h2
        · simp [Nat.choose_eq_zero_of_lt h1]
        · simp [Nat.choose_eq_zero_of_lt h2]
      · intro _ _; rfl
    · apply Finset.sum_congr rfl
      intro p hp
      rw [hmon p hp]
      have hp' := (Finset.mem_filter.mp hp).2
      congr 1
      rw [← hp', pow_add]
      ring
  rw [hpart]
  symm
  rw [Finset.sum_fiberwise_of_maps_to]
  intro p hp
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  rw [Finset.mem_range]
  omega

/-- Evaluation of `demazureExpAlgHom` on a character monomial $\chi^u$. -/
theorem demazureExpAlgHom_charMonomial {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : K) (u : dualSemigroup hi σ) :
    demazureExpAlgHom hσ ρ he t (charMonomial K u) =
      ∑ m ∈ Finset.range ((u.1 (primitiveGenerator hi hσ ρ)).toNat + 1),
        ((Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) * t ^ m) •
          charMonomial K (demazureShift he u m) := by
  simp [demazureExpAlgHom, charMonomial_def]

@[simp]
theorem demazureExpAlgHom_zero {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) :
    demazureExpAlgHom (K := K) hσ ρ he 0 = AlgHom.id K (ToricRing K hi σ) := by
  apply toricRing_algHom_ext
  intro u
  rw [demazureExpAlgHom_charMonomial, AlgHom.id_apply, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    simp [zero_pow hm0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

theorem demazureExpAlgHom_comp {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t₁ t₂ : K) :
    (demazureExpAlgHom hσ ρ he t₁).comp (demazureExpAlgHom hσ ρ he t₂) =
      demazureExpAlgHom hσ ρ he (t₁ + t₂) := by
  apply toricRing_algHom_ext
  intro u
  rw [AlgHom.comp_apply]
  set d := (u.1 (primitiveGenerator hi hσ ρ)).toNat
  have hu0 : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ
  rw [demazureExpAlgHom_charMonomial, map_sum, demazureExpAlgHom_charMonomial]
  simp_rw [map_smul, demazureExpAlgHom_charMonomial]
  have hinner : ∀ m ∈ Finset.range (d + 1),
      ((demazureShift he u m).1 (primitiveGenerator hi hσ ρ)).toNat = d - m := by
    intro m hm
    have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [demazureShift_coe he u (by omega), AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      nsmul_eq_mul, he.1]
    omega
  trans ∑ k ∈ Finset.range (d + 1),
      ∑ m ∈ Finset.range (k + 1),
        ((Nat.choose d m : K) * t₂ ^ m * ((Nat.choose (d - m) (k - m) : K) * t₁ ^ (k - m))) •
          charMonomial K (demazureShift he u k)
  · have hrew :
        (∑ m ∈ Finset.range (d + 1),
          ((Nat.choose d m : K) * t₂ ^ m) •
            ∑ l ∈ Finset.range (((demazureShift he u m).1 (primitiveGenerator hi hσ ρ)).toNat + 1),
              ((Nat.choose ((demazureShift he u m).1 (primitiveGenerator hi hσ ρ)).toNat l : K) *
                  t₁ ^ l) •
                charMonomial K (demazureShift he (demazureShift he u m) l)) =
        ∑ m ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d - m + 1),
          ((Nat.choose d m : K) * t₂ ^ m * ((Nat.choose (d - m) l : K) * t₁ ^ l)) •
            charMonomial K (demazureShift he u (m + l)) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.smul_sum, hinner m hm]
      apply Finset.sum_congr rfl
      intro l hl
      have hlle : l ≤ d - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [smul_smul]
      congr 2
      ext n
      have hdm : (l : ℤ) ≤ (demazureShift he u m).1 (primitiveGenerator hi hσ ρ) := by
        rw [demazureShift_coe he u (by omega), AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
          nsmul_eq_mul, he.1]
        omega
      rw [demazureShift_coe he (demazureShift he u m) hdm,
        demazureShift_coe he u (by omega), demazureShift_coe he u (by omega)]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [hrew, Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
    · intro ⟨m, l⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro ⟨m₁, l₁⟩ _ ⟨m₂, l₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨h1, rfl⟩
      exact Sigma.ext rfl (heq_of_eq (by dsimp at h1 ⊢; omega))
    · intro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨m, k - m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro ⟨m, l⟩ _
      simp only [Nat.add_sub_cancel_left]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_smul]
    congr 1
    rw [add_comm t₁ t₂, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hbinom : Nat.choose d m * Nat.choose (d - m) (k - m) =
        Nat.choose d k * Nat.choose k m :=
      (Nat.choose_mul (n := d) (k := k) (s := m) hmk).symm
    have hcast : (Nat.choose d m : K) * (Nat.choose (d - m) (k - m) : K) =
        (Nat.choose d k : K) * (Nat.choose k m : K) := by
      have h := congrArg (Nat.cast (R := K)) hbinom
      simpa using h
    calc
      (Nat.choose d m : K) * t₂ ^ m * ((Nat.choose (d - m) (k - m) : K) * t₁ ^ (k - m))
          = ((Nat.choose d m : K) * (Nat.choose (d - m) (k - m) : K)) *
              (t₂ ^ m * t₁ ^ (k - m)) := by ring
      _ = (Nat.choose d k : K) * (Nat.choose k m : K) * (t₂ ^ m * t₁ ^ (k - m)) := by
            rw [hcast]
      _ = (Nat.choose d k : K) * (t₂ ^ m * t₁ ^ (k - m) * (Nat.choose k m : K)) := by ring

/-- The algebra automorphism $\exp(t \delta_e) \in \mathrm{Aut}_K(K[S_\sigma])$ corresponding to
a Demazure root $e \in \mathfrak{R}_\rho$ and scalar $t \in K$. -/
noncomputable def demazureExpAlgEquiv {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : K) : ToricRing K hi σ ≃ₐ[K] ToricRing K hi σ :=
  AlgEquiv.ofAlgHom (demazureExpAlgHom hσ ρ he t) (demazureExpAlgHom hσ ρ he (-t))
    (by rw [demazureExpAlgHom_comp, add_neg_cancel, demazureExpAlgHom_zero])
    (by rw [demazureExpAlgHom_comp, neg_add_cancel, demazureExpAlgHom_zero])

/-- The one-parameter unipotent subgroup action $H_e(t) : X_\sigma(K) \to X_\sigma(K)$ attached
to a Demazure root $e \in \mathfrak{R}_\rho$ (Section 2.2 & Section 8.1). -/
noncomputable def demazureActPoint {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : K) (x : ToricPoint K hi σ) : ToricPoint K hi σ :=
  x.comp (demazureExpAlgHom hσ ρ he t)

/-- Definitional unfolding of `demazureActPoint`. -/
theorem demazureActPoint_def {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : K) (x : ToricPoint K hi σ) :
    demazureActPoint hσ ρ he t x = x.comp (demazureExpAlgHom hσ ρ he t) := by
  rfl

@[simp]
theorem demazureActPoint_zero {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (x : ToricPoint K hi σ) :
    demazureActPoint hσ ρ he 0 x = x := by
  simp [demazureActPoint_def]

theorem demazureActPoint_add {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t₁ t₂ : K) (x : ToricPoint K hi σ) :
    demazureActPoint hσ ρ he (t₁ + t₂) x =
      demazureActPoint hσ ρ he t₂ (demazureActPoint hσ ρ he t₁ x) := by
  simp [demazureActPoint_def, AlgHom.comp_assoc, demazureExpAlgHom_comp]

theorem demazureActPoint_charMonomial {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : K) (x : ToricPoint K hi σ)
    (u : dualSemigroup hi σ) :
    demazureActPoint hσ ρ he t x (charMonomial K u) =
      ∑ m ∈ Finset.range ((u.1 (primitiveGenerator hi hσ ρ)).toNat + 1),
        (Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) * t ^ m *
          x (charMonomial K (demazureShift he u m)) := by
  simp [demazureActPoint_def, demazureExpAlgHom_charMonomial, map_sum, smul_eq_mul]

/-- The action of $H_e$ is normalized by the torus $\mathbb{T}(K)$:
$t \cdot H_e(a) \cdot t^{-1} = H_e(t(e)^{-1} a)$. -/
theorem torusActPoint_demazureActPoint {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (t : LatticeTorus K N) (a : K) (x : ToricPoint K hi σ) :
    torusActPoint t (demazureActPoint hσ ρ he a x) =
      demazureActPoint hσ ρ he (((t (Multiplicative.ofAdd e))⁻¹ : Kˣ) * a) (torusActPoint t x) := by
  apply toricPoint_ext
  intro u
  have hu0 : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ
  rw [torusActPoint_charMonomial, demazureActPoint_charMonomial, demazureActPoint_charMonomial,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmle : m ≤ (u.1 (primitiveGenerator hi hσ ρ)).toNat :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [torusActPoint_charMonomial, demazureShift_coe he u (by omega)]
  have hte : (t (Multiplicative.ofAdd (u.1 + m • e)) : K) =
      (t (Multiplicative.ofAdd u.1) : K) * (t (Multiplicative.ofAdd e) : K) ^ m := by
    rw [ofAdd_add, map_mul, Units.val_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  rw [hte, mul_pow]
  have hinv : (((t (Multiplicative.ofAdd e))⁻¹ : Kˣ) : K) ^ m *
      (t (Multiplicative.ofAdd e) : K) ^ m = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  calc
    (t (Multiplicative.ofAdd u.1) : K) *
        ((Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) * a ^ m *
          x (charMonomial K (demazureShift he u m)))
      = (Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) * a ^ m *
          (t (Multiplicative.ofAdd u.1) : K) * 1 * x (charMonomial K (demazureShift he u m)) := by
            ring
    _ = (Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) * a ^ m *
          (t (Multiplicative.ofAdd u.1) : K) *
          ((((t (Multiplicative.ofAdd e))⁻¹ : Kˣ) : K) ^ m *
            (t (Multiplicative.ofAdd e) : K) ^ m) *
          x (charMonomial K (demazureShift he u m)) := by rw [hinv]
    _ = (Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) *
          ((((t (Multiplicative.ofAdd e))⁻¹ : Kˣ) : K) ^ m * a ^ m) *
          ((t (Multiplicative.ofAdd u.1) : K) * (t (Multiplicative.ofAdd e) : K) ^ m *
            x (charMonomial K (demazureShift he u m))) := by ring

end DemazureRoots

section CompatibleRootFamily

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Compatibility of a family of Demazure root pairs $\{e_1^{(\rho)}, e_2^{(\rho)} \mid \rho \in
\mathrm{Ray}(\tau)\}$ with a face $\tau \preceq \sigma$ (Definition 4.1):
each $e_1^{(\rho)}, e_2^{(\rho)}$ is a Demazure root for $\rho$ in $\sigma$, and
$\langle p_{\rho'}, e_1^{(\rho)} \rangle = \langle p_{\rho'}, e_2^{(\rho)} \rangle =
-\delta_{\rho\rho'}$ for all $\rho, \rho' \in \mathrm{Ray}(\tau)$. -/
structure IsCompatibleRootFamily (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ)
    (e₁ e₂ : ToricRay τ → (N →+ ℤ)) : Prop where
  isDemazureRoot_fst : ∀ ρ : ToricRay τ, IsDemazureRoot hi hσ (ToricRay.faceEmbedding hτ ρ) (e₁ ρ)
  isDemazureRoot_snd : ∀ ρ : ToricRay τ, IsDemazureRoot hi hσ (ToricRay.faceEmbedding hτ ρ) (e₂ ρ)
  pairing_fst_ne : ∀ ρ ρ' : ToricRay τ, ρ' ≠ ρ →
    e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0
  pairing_snd_ne : ∀ ρ ρ' : ToricRay τ, ρ' ≠ ρ →
    e₂ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0

theorem IsCompatibleRootFamily.pairing_fst_self {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) :
    e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = -1 := by
  have h := (hcomp.isDemazureRoot_fst ρ).1
  rwa [primitiveGenerator_faceEmbedding hi hσ hτ ρ] at h

theorem IsCompatibleRootFamily.pairing_snd_self {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) :
    e₂ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = -1 := by
  have h := (hcomp.isDemazureRoot_snd ρ).1
  rwa [primitiveGenerator_faceEmbedding hi hσ hτ ρ] at h

theorem IsCompatibleRootFamily.pairing_fst_apply {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [DecidableEq (ToricRay τ)] (ρ ρ' : ToricRay τ) :
    e₁ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = if ρ' = ρ then -1 else 0 := by
  split_ifs with h
  · subst h; exact hcomp.pairing_fst_self ρ'
  · exact hcomp.pairing_fst_ne ρ ρ' h

theorem IsCompatibleRootFamily.pairing_snd_apply {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [DecidableEq (ToricRay τ)] (ρ ρ' : ToricRay τ) :
    e₂ ρ (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = if ρ' = ρ then -1 else 0 := by
  split_ifs with h
  · subst h; exact hcomp.pairing_snd_self ρ'
  · exact hcomp.pairing_snd_ne ρ ρ' h

/-- For a compatible root family, the shifted lattice vector
$u + \sum_{\rho \in \mathrm{Ray}(\tau)} c_\rho e_2^{(\rho)}$ stays in $S_\sigma$ whenever
$0 \le c_\rho \le \langle p_\rho, u \rangle$ for all $\rho$. -/
theorem add_sum_mem_dualSemigroup_snd {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : ∀ ρ : ToricRay τ, (c ρ : ℤ) ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)) :
    u.1 + ∑ ρ : ToricRay τ, c ρ • e₂ ρ ∈ dualSemigroup hi σ := by
  classical
  rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ]
  intro q
  have hsum_eval :
      (∑ ρ : ToricRay τ, c ρ • e₂ ρ) (primitiveGenerator hi hσ q) =
        ∑ ρ : ToricRay τ, (c ρ • e₂ ρ) (primitiveGenerator hi hσ q) :=
    map_sum (AddMonoidHom.eval (primitiveGenerator hi hσ q)) _ _
  rw [AddMonoidHom.add_apply, hsum_eval]
  by_cases hq : ∃ ρ₀ : ToricRay τ, ToricRay.faceEmbedding hτ ρ₀ = q
  · rcases hq with ⟨ρ₀, rfl⟩
    rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ₀]
    have hsum :
        (∑ ρ : ToricRay τ, (c ρ • e₂ ρ) (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)) =
          -(c ρ₀ : ℤ) := by
      rw [Finset.sum_eq_single ρ₀]
      · simp [hcomp.pairing_snd_self ρ₀]
      · intro ρ _ hne
        simp [hcomp.pairing_snd_ne ρ ρ₀ (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ ρ₀) h
    rw [hsum]
    linarith [hc ρ₀]
  · have huq : 0 ≤ u.1 (primitiveGenerator hi hσ q) :=
      (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 q
    have hnonneg : 0 ≤ ∑ ρ : ToricRay τ, (c ρ • e₂ ρ) (primitiveGenerator hi hσ q) := by
      apply Finset.sum_nonneg
      intro ρ _
      have hne : q ≠ ToricRay.faceEmbedding hτ ρ := fun h => hq ⟨ρ, h.symm⟩
      have heq := (hcomp.isDemazureRoot_snd ρ).2 q hne
      rw [AddMonoidHom.smul_apply, nsmul_eq_mul]
      positivity
    linarith

/-- Symmetric version of `add_sum_mem_dualSemigroup_snd` for the first root family $e_1$. -/
theorem add_sum_mem_dualSemigroup_fst {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : ∀ ρ : ToricRay τ, (c ρ : ℤ) ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)) :
    u.1 + ∑ ρ : ToricRay τ, c ρ • e₁ ρ ∈ dualSemigroup hi σ := by
  have hswap : IsCompatibleRootFamily hi hσ hτ e₂ e₁ :=
    ⟨hcomp.isDemazureRoot_snd, hcomp.isDemazureRoot_fst, hcomp.pairing_snd_ne, hcomp.pairing_fst_ne⟩
  exact add_sum_mem_dualSemigroup_snd hswap hc

/-- The finite box of multi-indices $\overline{i} = (i_\rho)_{\rho \in \mathrm{Ray}(\tau)}$ with
$0 \le i_\rho \le \langle p_\rho, u \rangle$ appearing in Eq. `\eqref{1fin_mult}`. -/
noncomputable def rootIndexBox (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) [Fintype (ToricRay τ)]
    (u : dualSemigroup hi σ) : Finset (ToricRay τ → ℕ) := by
  classical
  exact Fintype.piFinset fun ρ =>
    Finset.range ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat + 1)

theorem mem_rootIndexBox_iff {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ} [Fintype (ToricRay τ)]
    {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ} :
    c ∈ rootIndexBox hi hσ hτ u ↔
      ∀ ρ : ToricRay τ, c ρ ≤ (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by
  classical
  simp [rootIndexBox]

/-- The product of binomial coefficients $\binom{\langle \overline{p}, u \rangle}{\overline{c}} =
\prod_{\rho \in \mathrm{Ray}(\tau)} \binom{\langle p_\rho, u \rangle}{c_\rho}$. -/
noncomputable def rootBinomCoeff (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) [Fintype (ToricRay τ)]
    (u : dualSemigroup hi σ) (c : ToricRay τ → ℕ) : ℕ :=
  ∏ ρ : ToricRay τ, Nat.choose (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat (c ρ)

/-- Definitional unfolding of `rootBinomCoeff`. -/
theorem rootBinomCoeff_def (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) [Fintype (ToricRay τ)]
    (u : dualSemigroup hi σ) (c : ToricRay τ → ℕ) :
    rootBinomCoeff hi hσ hτ u c =
      ∏ ρ : ToricRay τ,
        Nat.choose (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat (c ρ) := by
  rfl

/-- The shifted dual semigroup element $u + \sum_\rho c_\rho e_2^{(\rho)} \in S_\sigma$ for
$c \in \mathrm{rootIndexBox}(u)$. -/
noncomputable def rootShiftSnd {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) (c : ToricRay τ → ℕ) :
    dualSemigroup hi σ := by
  classical
  exact if hc : c ∈ rootIndexBox hi hσ hτ u then
    ⟨u.1 + ∑ ρ : ToricRay τ, c ρ • e₂ ρ,
      add_sum_mem_dualSemigroup_snd hcomp (fun ρ => by
        have hle := mem_rootIndexBox_iff.mp hc ρ
        have hu0 : 0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
          rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
          exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _
        omega)⟩
  else u

/-- The complementary shifted dual semigroup element
$u + \sum_\rho (\langle p_\rho, u \rangle - c_\rho) e_1^{(\rho)} \in S_\sigma$ for
$c \in \mathrm{rootIndexBox}(u)$. -/
noncomputable def rootShiftFstCompl {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) (c : ToricRay τ → ℕ) :
    dualSemigroup hi σ := by
  classical
  exact if hc : c ∈ rootIndexBox hi hσ hτ u then
    ⟨u.1 + ∑ ρ : ToricRay τ,
        ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ) • e₁ ρ,
      add_sum_mem_dualSemigroup_fst hcomp (fun ρ => by
        have hu0 : 0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
          rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
          exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _
        omega)⟩
  else u

theorem rootShiftSnd_coe {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) :
    (rootShiftSnd hcomp u c : N →+ ℤ) = u.1 + ∑ ρ : ToricRay τ, c ρ • e₂ ρ := by
  classical
  simp [rootShiftSnd, hc]

theorem rootShiftFstCompl_coe {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V}
    {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) :
    (rootShiftFstCompl hcomp u c : N →+ ℤ) =
      u.1 + ∑ ρ : ToricRay τ,
        ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - c ρ) • e₁ ρ := by
  classical
  simp [rootShiftFstCompl, hc]

/-- The root monoid comultiplication linear map $\Delta : K[S_\sigma] \to K[S_\sigma] \otimes_K
K[S_\sigma]$ given by Eq. `\eqref{1fin_mult}`. -/
noncomputable def rootComulLinear (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] :
    ToricRing K hi σ →ₗ[K] ToricRing K hi σ ⊗[K] ToricRing K hi σ :=
  toricRingLinear fun u =>
    ∑ c ∈ rootIndexBox hi hσ hτ u,
      (rootBinomCoeff hi hσ hτ u c : K) •
        (charMonomial K (rootShiftSnd hcomp u c) ⊗ₜ[K]
          charMonomial K (rootShiftFstCompl hcomp u c))

/-- Evaluation of `rootComulLinear` on a character monomial $\chi^u$ (Eq. `\eqref{1fin_mult}`). -/
theorem rootComulLinear_charMonomial {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) :
    rootComulLinear K hcomp (charMonomial K u) =
      ∑ c ∈ rootIndexBox hi hσ hτ u,
        (rootBinomCoeff hi hσ hτ u c : K) •
          (charMonomial K (rootShiftSnd hcomp u c) ⊗ₜ[K]
            charMonomial K (rootShiftFstCompl hcomp u c)) := by
  exact toricRingLinear_charMonomial _ u

/-- The root monoid counit $\varepsilon : K[S_\sigma] \to K$, equal to evaluation at the
distinguished point $x_\tau$. -/
noncomputable def rootCounit (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) : ToricRing K hi σ →ₐ[K] K :=
  distinguishedPoint K hi σ τ hτ.le

/-- Definitional unfolding of `rootCounit`. -/
theorem rootCounit_def (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) :
    rootCounit K hτ = distinguishedPoint K hi σ τ hτ.le := by
  rfl

/-- Multiplication $x * y$ on $K$-points of $X_\sigma$ induced by the root comultiplication
(Eq. `\eqref{sum_form}`). -/
noncomputable def rootMulVal {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (x y : ToricPoint K hi σ) (u : dualSemigroup hi σ) : K :=
  ∑ c ∈ rootIndexBox hi hσ hτ u,
    (rootBinomCoeff hi hσ hτ u c : K) *
      x (charMonomial K (rootShiftSnd hcomp u c)) *
      y (charMonomial K (rootShiftFstCompl hcomp u c))

/-- Definitional unfolding of `rootMulVal`. -/
theorem rootMulVal_def {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ} {hτ : τ.IsFaceOf σ}
    {e₁ e₂ : ToricRay τ → (N →+ ℤ)} (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (x y : ToricPoint K hi σ) (u : dualSemigroup hi σ) :
    rootMulVal hcomp x y u =
      ∑ c ∈ rootIndexBox hi hσ hτ u,
        (rootBinomCoeff hi hσ hτ u c : K) *
          x (charMonomial K (rootShiftSnd hcomp u c)) *
          y (charMonomial K (rootShiftFstCompl hcomp u c)) := by
  rfl

end CompatibleRootFamily

end Papers.arxiv_2510_16638
