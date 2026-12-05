module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan
   Hsieh, "Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)",
   arXiv:2510.13717v1, https://arxiv.org/abs/2510.13717v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13717.ProjectiveRatio
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card

/-!
# Galois/Frobenius Actions, Non-Collapsing Condition, and Global Product System

This module develops Sections 2.2 and 3 of `arXiv:2510.13717` under standard Lean axioms:
- The Galois action of $\mathrm{Gal}(E/F)$ and Frobenius map $z \mapsto z^q$ on
  $E^\times \setminus F^\times$ (`galNonBase`, `frobeniusNonBase`) and their commutativity with the
  Möbius action of $\mathrm{PGL}_2(F)$, inducing actions on $\mathcal{C}$ (`galRatioOrbit`,
  `frobeniusRatioOrbit`).
- The collapse degree `collapseDegree`, the non-collapsing predicate `IsNonCollapsing`, the general
  coprime commuting group-action lemmas `inter_orbit_eq_singleton_of_comm_coprime` and
  `natCard_inter_orbit_eq_one_of_comm_coprime`, and the coprimality sufficient condition
  $\gcd(n, q(q^2 - 1)) = 1$ (`isNonCollapsing_of_coprime`).
- The Section 3 global product construction: Galois-orbit products lie in $F^\times$
  (`prod_galOrbit_mem_baseField`), the Möbius shift $g_1 = (\alpha - 1)^{-1}$
  (`exists_pglMobius_eq_mul_of_nonBase`), and the representative system $\{c_1, \dots, c_r\}$
  (`exists_section3Representatives_of_witness`, `section3Representatives`) covering $\mathcal{C}$
  bijectively with product in $\alpha F^\times$.

## Main declarations

* `Papers.«arxiv-2510.13717».galNonBase`, `Papers.«arxiv-2510.13717».frobeniusNonBase`,
  `Papers.«arxiv-2510.13717».galRatioOrbit`, `Papers.«arxiv-2510.13717».frobeniusRatioOrbit`:
  Galois and Frobenius actions on $E^\times \setminus F^\times$ and $\mathcal{C}$.
* `Papers.«arxiv-2510.13717».collapseDegree`, `Papers.«arxiv-2510.13717».IsNonCollapsing`,
  `Papers.«arxiv-2510.13717».inter_orbit_eq_singleton_of_comm_coprime`,
  `Papers.«arxiv-2510.13717».natCard_inter_orbit_eq_one_of_comm_coprime`,
  `Papers.«arxiv-2510.13717».isNonCollapsing_of_coprime`: collapse degree and non-collapsing under
  $\gcd(n, q(q^2 - 1)) = 1$.
* `Papers.«arxiv-2510.13717».prod_galOrbit_mem_baseField`,
  `Papers.«arxiv-2510.13717».exists_pglMobius_eq_mul_of_nonBase`,
  `Papers.«arxiv-2510.13717».exists_section3Representatives_of_witness`,
  `Papers.«arxiv-2510.13717».section3Representatives`: Section 3 global product system.

## Source correspondence

* Section 2.2 ("Fibers and Non-Collapsing Condition") and Section 3 ("The Global Product
  Construction") of `arXiv:2510.13717`.
-/

public section

namespace Papers.arxiv_2510_13717

open scoped MatrixGroups

section GaloisAndFrobeniusActions

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

private lemma galNonBase_notMem (τ : E ≃ₐ[F] E) {z : E}
    (hz : z ∉ Set.range (algebraMap F E)) : τ z ∉ Set.range (algebraMap F E) := by
  rintro ⟨c, hc⟩
  exact hz ⟨c, τ.injective (by rw [τ.commutes c, hc])⟩

/-- Action of $\tau \in \mathrm{Gal}(E/F)$ on $E^\times \setminus F^\times$. -/
def galNonBase (τ : E ≃ₐ[F] E) (z : NonBaseField F E) : NonBaseField F E :=
  ⟨τ z.1, galNonBase_notMem F E τ z.2⟩

/-- Underlying element in $E$ of `galNonBase`. -/
@[simp]
theorem coe_galNonBase (τ : E ≃ₐ[F] E) (z : NonBaseField F E) :
    (galNonBase F E τ z : E) = τ z.1 := by rfl

/-- Identity law for `galNonBase`. -/
@[simp]
theorem galNonBase_one (z : NonBaseField F E) : galNonBase F E 1 z = z := by
  ext; simp

/-- Composition law for `galNonBase`. -/
@[simp]
theorem galNonBase_mul (τ σ : E ≃ₐ[F] E) (z : NonBaseField F E) :
    galNonBase F E (τ * σ) z = galNonBase F E τ (galNonBase F E σ z) := by
  ext; simp

/-- Commutativity of the Galois action and the $\mathrm{PGL}_2(F)$ Möbius action. -/
theorem galNonBase_pglMobius (τ : E ≃ₐ[F] E) (γ : PGL(2, F)) (z : NonBaseField F E) :
    galNonBase F E τ (pglMobius F E γ z) = pglMobius F E γ (galNonBase F E τ z) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  ext
  simp only [coe_galNonBase, pglMobius_mk, coe_glMobius, mobiusEval_def]
  simp only [map_div₀, map_add, map_mul, τ.commutes]

/-- Induced action of $\mathrm{Gal}(E/F)$ on the projective-ratio orbit space $\mathcal{C}$. -/
def galRatioOrbit (τ : E ≃ₐ[F] E) : RatioOrbit F E → RatioOrbit F E :=
  ratioOrbitLift F E (fun z ↦ ratioOrbitMk F E (galNonBase F E τ z)) fun γ z ↦ by
    rw [galNonBase_pglMobius, ratioOrbitMk_pglMobius]

/-- Action of `galRatioOrbit` on `ratioOrbitMk`. -/
@[simp]
theorem galRatioOrbit_mk (τ : E ≃ₐ[F] E) (z : NonBaseField F E) :
    galRatioOrbit F E τ (ratioOrbitMk F E z) = ratioOrbitMk F E (galNonBase F E τ z) := by
  simp [galRatioOrbit]

/-- Identity law for `galRatioOrbit`. -/
@[simp]
theorem galRatioOrbit_one (c : RatioOrbit F E) : galRatioOrbit F E 1 c = c := by
  induction c using ratioOrbit_induction_on with | h z => simp

/-- Composition law for `galRatioOrbit`. -/
@[simp]
theorem galRatioOrbit_mul (τ σ : E ≃ₐ[F] E) (c : RatioOrbit F E) :
    galRatioOrbit F E (τ * σ) c = galRatioOrbit F E τ (galRatioOrbit F E σ c) := by
  induction c using ratioOrbit_induction_on with | h z => simp

section FiniteFrobenius

variable [Finite F]

/-- The $q$-power Frobenius map $z \mapsto z^q$ on $E^\times \setminus F^\times$, where
$q = |F|$. -/
noncomputable def frobeniusNonBase (z : NonBaseField F E) : NonBaseField F E :=
  ⟨z.1 ^ Nat.card F, TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap z.2⟩

/-- Underlying element in $E$ of `frobeniusNonBase`. -/
@[simp]
theorem coe_frobeniusNonBase (z : NonBaseField F E) :
    (frobeniusNonBase F E z : E) = z.1 ^ Nat.card F := by rfl

/-- When $E$ is finite, `frobeniusNonBase` agrees with the Galois action of
`FiniteField.frobeniusAlgEquivOfAlgebraic F E`. -/
theorem frobeniusNonBase_eq_galNonBase [Finite E] (z : NonBaseField F E) :
    frobeniusNonBase F E z =
      let _ := Fintype.ofFinite F
      galNonBase F E (FiniteField.frobeniusAlgEquivOfAlgebraic F E) z := by
  let _ := Fintype.ofFinite F
  ext; simp [Nat.card_eq_fintype_card]

/-- Commutativity of Frobenius and the $\mathrm{PGL}_2(F)$ Möbius action. -/
theorem frobeniusNonBase_pglMobius (γ : PGL(2, F)) (z : NonBaseField F E) :
    frobeniusNonBase F E (pglMobius F E γ z) = pglMobius F E γ (frobeniusNonBase F E z) := by
  let _ := Fintype.ofFinite F
  let φ := FiniteField.frobeniusAlgHom F E
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  ext
  have hφ : ∀ x : E, x ^ Nat.card F = φ x := fun x ↦ by
    rw [Nat.card_eq_fintype_card, FiniteField.coe_frobeniusAlgHom]
  simp only [coe_frobeniusNonBase, pglMobius_mk, coe_glMobius, mobiusEval_def, hφ]
  simp only [map_div₀, map_add, map_mul, φ.commutes]

/-- Induced Frobenius map on $\mathcal{C}$. -/
noncomputable def frobeniusRatioOrbit : RatioOrbit F E → RatioOrbit F E :=
  ratioOrbitLift F E (fun z ↦ ratioOrbitMk F E (frobeniusNonBase F E z)) fun γ z ↦ by
    rw [frobeniusNonBase_pglMobius, ratioOrbitMk_pglMobius]

/-- Action of `frobeniusRatioOrbit` on `ratioOrbitMk`. -/
@[simp]
theorem frobeniusRatioOrbit_mk (z : NonBaseField F E) :
    frobeniusRatioOrbit F E (ratioOrbitMk F E z) =
      ratioOrbitMk F E (frobeniusNonBase F E z) := by
  simp [frobeniusRatioOrbit]

/-- When $E$ is finite, `frobeniusRatioOrbit` agrees with `galRatioOrbit` of the Frobenius
automorphism. -/
theorem frobeniusRatioOrbit_eq_galRatioOrbit [Finite E] (c : RatioOrbit F E) :
    frobeniusRatioOrbit F E c =
      let _ := Fintype.ofFinite F
      galRatioOrbit F E (FiniteField.frobeniusAlgEquivOfAlgebraic F E) c := by
  let _ := Fintype.ofFinite F
  induction c using ratioOrbit_induction_on with | h z => simp [frobeniusNonBase_eq_galNonBase]

end FiniteFrobenius

end GaloisAndFrobeniusActions

section CollapseDegree

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]

/-- The collapse degree $m_z = |\mathrm{PGL}_2(F) \cdot z \cap \langle \sigma \rangle \cdot z|$
measuring the intersection of the Möbius and Frobenius orbits of
$z \in E^\times \setminus F^\times$. -/
noncomputable def collapseDegree (z : NonBaseField F E) : ℕ :=
  Nat.card ↥(Set.range (fun γ : PGL(2, F) ↦ pglMobius F E γ z) ∩
    Set.range (fun k : ℕ ↦ (frobeniusNonBase F E)^[k] z))

/-- Unfolding characterization of `collapseDegree`. -/
theorem collapseDegree_def (z : NonBaseField F E) :
    collapseDegree F E z =
      Nat.card ↥(Set.range (fun γ : PGL(2, F) ↦ pglMobius F E γ z) ∩
        Set.range (fun k : ℕ ↦ (frobeniusNonBase F E)^[k] z)) := by rfl

/-- When $E$ is finite, the forward Frobenius orbit of $z$ equals its $\mathrm{Gal}(E/F)$-orbit.
-/
theorem range_iterate_frobeniusNonBase_eq_galNonBase [Finite E] (z : NonBaseField F E) :
    Set.range (fun k : ℕ ↦ (frobeniusNonBase F E)^[k] z) =
      Set.range (fun τ : E ≃ₐ[F] E ↦ galNonBase F E τ z) := by
  let _ := Fintype.ofFinite F
  let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hpow : ∀ k : ℕ, (frobeniusNonBase F E)^[k] z = galNonBase F E (σ ^ k) z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, frobeniusNonBase_eq_galNonBase, ← galNonBase_mul,
        ← pow_succ']
  ext w
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨σ ^ k, (hpow k).symm⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 τ
    exact ⟨k.1, by dsimp only at hk ⊢; rw [hpow k.1, hk]⟩

/-- Express `collapseDegree` via the $\mathrm{Gal}(E/F)$-orbit intersection when $E$ is finite. -/
theorem collapseDegree_eq_card_gal_inter [Finite E] (z : NonBaseField F E) :
    collapseDegree F E z =
      Nat.card ↥(Set.range (fun γ : PGL(2, F) ↦ pglMobius F E γ z) ∩
        Set.range (fun τ : E ≃ₐ[F] E ↦ galNonBase F E τ z)) := by
  rw [collapseDegree_def, range_iterate_frobeniusNonBase_eq_galNonBase]

/-- The non-collapsing condition: every element $z \in E^\times \setminus F^\times$ has collapse
degree $m_z = 1$. -/
def IsNonCollapsing : Prop :=
  ∀ z : NonBaseField F E, collapseDegree F E z = 1

/-- Characterization of `IsNonCollapsing`. -/
@[simp]
theorem isNonCollapsing_iff :
    IsNonCollapsing F E ↔ ∀ z : NonBaseField F E, collapseDegree F E z = 1 := by rfl

/-- Two commuting finite group actions with coprime orders have transversal orbits: every
intersection of a $G$-orbit and an $H$-orbit through $x$ is the singleton $\{x\}$. -/
theorem inter_orbit_eq_singleton_of_comm_coprime {G H α : Type*}
    [Group G] [Finite G] [Group H] [Finite H] [MulAction G α] [MulAction H α]
    (hcomm : ∀ (g : G) (h : H) (x : α), g • (h • x) = h • (g • x))
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (x : α) :
    Set.range (fun g : G ↦ g • x) ∩ Set.range (fun h : H ↦ h • x) = {x} := by
  ext y
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨h, hh⟩⟩
    dsimp only at hh
    have hpow : ∀ k : ℕ, (g ^ k) • x = (h ^ k) • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (g ^ (k + 1)) • x = g • ((g ^ k) • x) := by rw [pow_succ', mul_smul]
          _ = (h ^ k) • (h • x) := by rw [ih, hcomm g (h ^ k) x, ← hh]
          _ = (h ^ (k + 1)) • x := by rw [← mul_smul, ← pow_succ]
    let a : ℕ := Nat.card G
    let b : ℕ := Nat.card H
    have hga : g ^ a = 1 := by
      let _ := Fintype.ofFinite G; simp [a, Nat.card_eq_fintype_card]
    have hhb : h ^ b = 1 := by
      let _ := Fintype.ofFinite H; simp [b, Nat.card_eq_fintype_card]
    have hha_stab : h ^ a ∈ MulAction.stabilizer H x := by
      rw [MulAction.mem_stabilizer_iff, ← hpow a, hga, one_smul]
    have hhb_stab : h ^ b ∈ MulAction.stabilizer H x := by
      rw [MulAction.mem_stabilizer_iff, hhb, one_smul]
    have hbez : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
      have hg := Nat.gcd_eq_gcd_ab a b
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    have hh_eq : h = (h ^ a) ^ Nat.gcdA a b * (h ^ b) ^ Nat.gcdB a b := by
      calc h = h ^ ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by
              rw [← hbez, zpow_one]
        _ = (h ^ a) ^ Nat.gcdA a b * (h ^ b) ^ Nat.gcdB a b := by
              rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    have hh_stab : h • x = x := by
      rw [← MulAction.mem_stabilizer_iff, hh_eq]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hha_stab _) (Subgroup.zpow_mem _ hhb_stab _)
    dsimp only; rw [Set.mem_singleton_iff, ← hh, hh_stab]
  · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨⟨1, one_smul G _⟩, ⟨1, one_smul H _⟩⟩

/-- Cardinality form of `inter_orbit_eq_singleton_of_comm_coprime`. -/
theorem natCard_inter_orbit_eq_one_of_comm_coprime {G H α : Type*}
    [Group G] [Finite G] [Group H] [Finite H] [MulAction G α] [MulAction H α]
    (hcomm : ∀ (g : G) (h : H) (x : α), g • (h • x) = h • (g • x))
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (x : α) :
    Nat.card ↥(Set.range (fun g : G ↦ g • x) ∩ Set.range (fun h : H ↦ h • x)) = 1 := by
  rw [inter_orbit_eq_singleton_of_comm_coprime hcomm hcop x, Nat.card_unique]

/-- The coprimality condition $\gcd(n, q(q^2 - 1)) = 1$ automatically forces $n = [E : F]$ to be
odd, since $q(q^2 - 1)$ is always even. -/
theorem odd_finrank_of_coprime
    (hcop : Nat.Coprime (Module.finrank F E) (Nat.card F * (Nat.card F ^ 2 - 1))) :
    Odd (Module.finrank F E) := by
  have heven_prod : Even (Nat.card F * (Nat.card F ^ 2 - 1)) := by
    rw [Nat.even_mul]
    rcases Nat.even_or_odd (Nat.card F) with hq | hq
    · exact Or.inl hq
    · refine Or.inr ?_
      have hq2 : ¬ Even (Nat.card F ^ 2) := Nat.not_even_iff_odd.mpr hq.pow
      have hq1 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 (Nat.card F) Finite.card_pos
      exact (Nat.even_sub hq1).mpr (iff_of_false hq2 Nat.not_even_one)
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven_prod
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hdvd
  have h2 : 2 ∣ Nat.gcd (Module.finrank F E) (Nat.card F * (Nat.card F ^ 2 - 1)) :=
    Nat.dvd_gcd hdvd ⟨k, hk⟩
  rw [hcop.gcd_eq_one] at h2
  omega

/-- If $\gcd(n, q(q^2 - 1)) = 1$, then the actions of $\mathrm{PGL}_2(F)$ and $\mathrm{Gal}(E/F)$
satisfy the non-collapsing condition. -/
theorem isNonCollapsing_of_coprime [Finite E]
    (hcop : Nat.Coprime (Module.finrank F E) (Nat.card F * (Nat.card F ^ 2 - 1))) :
    IsNonCollapsing F E := by
  rw [isNonCollapsing_iff]
  intro z
  rw [collapseDegree_eq_card_gal_inter]
  let instPGL : MulAction PGL(2, F) (NonBaseField F E) :=
    { smul := pglMobius F E, one_smul := pglMobius_one F E, mul_smul := pglMobius_mul F E }
  let instGal : MulAction (E ≃ₐ[F] E) (NonBaseField F E) :=
    { smul := galNonBase F E, one_smul := galNonBase_one F E, mul_smul := galNonBase_mul F E }
  have hPGL : Nat.card PGL(2, F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
    let _ := Fintype.ofFinite F
    rw [TauCeti.natCard_PGL_fin_two F, ← Nat.card_eq_fintype_card,
      Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  have hGal : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := by
    have : FiniteDimensional F E := Module.Finite.of_finite
    exact IsGalois.card_aut_eq_finrank F E
  exact natCard_inter_orbit_eq_one_of_comm_coprime
    (fun γ τ w ↦ (galNonBase_pglMobius F E τ γ w).symm) (by rw [hPGL, hGal]; exact hcop.symm) z

end CollapseDegree

section GlobalProductConstruction

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

private noncomputable def upperOneGL : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, 1], ![0, 1]])
    (by rw [Matrix.det_fin_two]; simp)

private noncomputable def upperOnePGL : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk (upperOneGL F)

private lemma invSubOne_notMem (α : Eˣ) (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    ((α : E) - 1)⁻¹ ∉ Set.range (algebraMap F E) := by
  rintro ⟨c, hc⟩
  have hsub0 : (α : E) - 1 ≠ 0 := fun h0 ↦ hα ⟨1, by simp [sub_eq_zero.mp h0]⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact inv_ne_zero hsub0 (by simpa using hc.symm)
  exact hα ⟨c⁻¹ + 1, by rw [map_add, map_inv₀, map_one, hc, inv_inv, sub_add_cancel]⟩

private def invSubOneNonBase (α : Eˣ) (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    NonBaseField F E :=
  ⟨((α : E) - 1)⁻¹, invSubOne_notMem F E α hα⟩

private lemma pglMobius_upperOne_invSubOne (α : Eˣ)
    (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    (pglMobius F E (upperOnePGL F) (invSubOneNonBase F E α hα) : E) =
      (α : E) * (invSubOneNonBase F E α hα).1 := by
  have hsub0 : (α : E) - 1 ≠ 0 := fun h0 ↦ hα ⟨1, by simp [sub_eq_zero.mp h0]⟩
  rw [upperOnePGL, coe_pglMobius_mk, mobiusEval_def]
  have h00 : (upperOneGL F : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := rfl
  have h01 : (upperOneGL F : Matrix (Fin 2) (Fin 2) F) 0 1 = 1 := rfl
  have h10 : (upperOneGL F : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := rfl
  have h11 : (upperOneGL F : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := rfl
  rw [h00, h01, h10, h11]
  simp only [map_one, one_mul, map_zero, zero_mul, zero_add, div_one, invSubOneNonBase]
  field_simp [hsub0]; ring

/-- For any $\alpha \in E^\times \setminus F^\times$, taking $g_1 = (\alpha - 1)^{-1}$ and
$\gamma_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ gives $\gamma_1 \cdot g_1 = \alpha g_1$.
-/
theorem exists_pglMobius_eq_mul_of_nonBase (α : Eˣ)
    (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    ∃ (g₁ : NonBaseField F E) (γ₁ : PGL(2, F)),
      (pglMobius F E γ₁ g₁ : E) = (α : E) * g₁.1 :=
  ⟨invSubOneNonBase F E α hα, upperOnePGL F, pglMobius_upperOne_invSubOne F E α hα⟩

/-- Whenever $1 < [E : F]$, $E \setminus F$ is nonempty. -/
theorem exists_nonBaseField_of_one_lt_finrank (hn : 1 < Module.finrank F E) :
    Nonempty (NonBaseField F E) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsurj : Function.Surjective (algebraMap F E) := fun x ↦ by
    by_contra hx; exact h.false ⟨x, hx⟩
  have hfin : Module.finrank F E = 1 := by
    have e : F ≃ₗ[F] E := LinearEquiv.ofBijective (Algebra.linearMap F E)
      ⟨(algebraMap F E).injective, hsurj⟩
    rw [← e.finrank_eq, Module.finrank_self]
  omega

/-- When $1 < [E : F]$ and $E$ is finite, $|\mathcal{C}| > 0$. -/
theorem pos_card_ratioOrbit_of_one_lt_finrank [Finite E]
    (hn : 1 < Module.finrank F E) : 0 < Nat.card (RatioOrbit F E) := by
  have : Finite (RatioOrbit F E) := Finite.of_surjective _ (ratioOrbitMk_surjective F E)
  obtain ⟨z⟩ := exists_nonBaseField_of_one_lt_finrank F E hn
  have : Nonempty (RatioOrbit F E) := ⟨ratioOrbitMk F E z⟩
  exact Nat.card_pos

/-- Any generator $\alpha$ of $\Gamma = E^\times / F^\times$ has $\gamma(\alpha) \neq 1$ when
$1 < [E : F]$. -/
theorem gammaMk_ne_one_of_zpowers_eq_top (hn : 1 < Module.finrank F E) {α : Eˣ}
    (hgen : Subgroup.zpowers (gammaMk F E α) = ⊤) : gammaMk F E α ≠ 1 := by
  intro h1
  rw [h1, Subgroup.zpowers_one_eq_bot] at hgen
  obtain ⟨z⟩ := exists_nonBaseField_of_one_lt_finrank F E hn
  have htop : gammaMk F E (nonBaseFieldToUnit F E z) ∈ (⊤ : Subgroup (GammaGroup F E)) :=
    Subgroup.mem_top _
  rw [← hgen, Subgroup.mem_bot, gammaMk_eq_one_iff, coe_nonBaseFieldToUnit] at htop
  exact z.2 htop

/-- Existence of a unit $\alpha \in E^\times$ whose image generates $\Gamma = E^\times / F^\times$.
-/
theorem exists_generator_gammaGroup [Finite E] :
    ∃ α : Eˣ, Subgroup.zpowers (gammaMk F E α) = ⊤ := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := GammaGroup F E)
  obtain ⟨α, rfl⟩ := gammaMk_surjective F E g
  exact ⟨α, le_antisymm le_top fun x _ ↦ hg x⟩

variable [Finite F] [Finite E]

/-- Under `IsNonCollapsing`, two Galois conjugates of $z \in E^\times \setminus F^\times$ lie in
the same projective-ratio class in $\mathcal{C}$ if and only if they are equal. -/
theorem galNonBase_eq_of_ratioOrbitMk_eq (hnc : IsNonCollapsing F E)
    (τ τ' : E ≃ₐ[F] E) (z : NonBaseField F E) :
    ratioOrbitMk F E (galNonBase F E τ z) = ratioOrbitMk F E (galNonBase F E τ' z) ↔
      galNonBase F E τ z = galNonBase F E τ' z := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := (ratioOrbitMk_eq_iff F E).mp h
    let w : NonBaseField F E := galNonBase F E τ z
    let S : Set (NonBaseField F E) :=
      Set.range (fun δ : PGL(2, F) ↦ pglMobius F E δ w) ∩
        Set.range (fun k : ℕ ↦ (frobeniusNonBase F E)^[k] w)
    have hcard : Nat.card S = 1 := by rw [← collapseDegree_def]; exact hnc w
    have hfinS : Set.Finite S :=
      (Set.finite_range (fun δ : PGL(2, F) ↦ pglMobius F E δ w)).inter_of_left _
    have : Finite S := hfinS.to_subtype
    have hsub : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hw_mem : w ∈ S := ⟨⟨1, pglMobius_one F E w⟩, ⟨0, rfl⟩⟩
    have hw'_mem : galNonBase F E τ' z ∈ S := by
      refine ⟨⟨γ, hγ⟩, ?_⟩
      rw [range_iterate_frobeniusNonBase_eq_galNonBase]
      exact ⟨τ' * τ⁻¹, by dsimp only; rw [← galNonBase_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
    exact congr_arg Subtype.val (Subsingleton.elim ⟨w, hw_mem⟩ ⟨galNonBase F E τ' z, hw'_mem⟩)
  · exact fun h ↦ congrArg (ratioOrbitMk F E) h

/-- Under `IsNonCollapsing`, `ratioOrbitMk` restricts to a bijection from the $\mathrm{Gal}(E/F)$-
orbit of $z$ in $E^\times \setminus F^\times$ onto the $\mathrm{Gal}(E/F)$-orbit of
`ratioOrbitMk F E z` in $\mathcal{C}$. -/
theorem galNonBase_orbit_bijective_galRatioOrbit (hnc : IsNonCollapsing F E)
    (z : NonBaseField F E) :
    Function.Bijective
      (fun w : Set.range (fun τ : E ≃ₐ[F] E ↦ galNonBase F E τ z) ↦
        (⟨ratioOrbitMk F E w.1, by
          obtain ⟨τ, hτ⟩ := w.2
          dsimp only at hτ
          exact ⟨τ, by dsimp only; rw [galRatioOrbit_mk, hτ]⟩⟩ :
          Set.range (fun τ : E ≃ₐ[F] E ↦ galRatioOrbit F E τ (ratioOrbitMk F E z)))) := by
  constructor
  · rintro ⟨w₁, τ₁, rfl⟩ ⟨w₂, τ₂, rfl⟩ h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext ((galNonBase_eq_of_ratioOrbitMk_eq F E hnc τ₁ τ₂ z).mp h)
  · rintro ⟨c, τ, rfl⟩
    exact ⟨⟨galNonBase F E τ z, τ, rfl⟩, Subtype.ext (galRatioOrbit_mk F E τ z).symm⟩

omit [Finite F] in
/-- Finite $\mathrm{Gal}(E/F)$-orbit of $g \in E^\times \setminus F^\times$. -/
noncomputable def galOrbitFinset (g : NonBaseField F E) : Finset (NonBaseField F E) :=
  let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  let _ : DecidableEq (NonBaseField F E) := Classical.decEq _
  Finset.univ.image (fun τ : E ≃ₐ[F] E ↦ galNonBase F E τ g)

omit [Finite F] in
/-- Unfolding characterization of `galOrbitFinset`. -/
theorem galOrbitFinset_def (g : NonBaseField F E) :
    galOrbitFinset F E g =
      let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
      let _ : DecidableEq (NonBaseField F E) := Classical.decEq _
      Finset.univ.image (fun τ : E ≃ₐ[F] E ↦ galNonBase F E τ g) := by rfl

omit [Finite F] in
/-- Membership characterization for `galOrbitFinset`. -/
@[simp]
theorem mem_galOrbitFinset_iff {g w : NonBaseField F E} :
    w ∈ galOrbitFinset F E g ↔ ∃ τ : E ≃ₐ[F] E, galNonBase F E τ g = w := by
  classical
  simp [galOrbitFinset_def]

omit [Finite F] in
/-- Carrier set of `galOrbitFinset`. -/
@[simp]
theorem coe_galOrbitFinset (g : NonBaseField F E) :
    (galOrbitFinset F E g : Set (NonBaseField F E)) =
      Set.range (fun τ : E ≃ₐ[F] E ↦ galNonBase F E τ g) := by
  ext w; simp

/-- The product of all elements in a $\mathrm{Gal}(E/F)$-orbit of
$g \in E^\times \setminus F^\times$ is fixed by $x \mapsto x^q$ and therefore lies in $F$. -/
theorem prod_galOrbit_mem_baseField (g : NonBaseField F E) :
    (∏ z ∈ galOrbitFinset F E g, (z : E)) ∈ Set.range (algebraMap F E) := by
  let _ := Fintype.ofFinite F
  let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
  have hpow : ∀ x : E, x ^ Nat.card F = σ x := fun x ↦ by
    rw [Nat.card_eq_fintype_card, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hpow, map_prod]
  refine Finset.prod_bij (fun z _ ↦ galNonBase F E σ z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_galOrbitFinset_iff] at hz ⊢
    obtain ⟨τ, rfl⟩ := hz; exact ⟨σ * τ, galNonBase_mul F E σ τ g⟩
  · intro z₁ _ z₂ _ h
    exact Subtype.ext (σ.injective (by simpa using congr_arg Subtype.val h))
  · intro w hw
    rw [mem_galOrbitFinset_iff] at hw
    obtain ⟨τ, rfl⟩ := hw
    refine ⟨galNonBase F E (σ⁻¹ * τ) g, (mem_galOrbitFinset_iff F E).mpr ⟨σ⁻¹ * τ, rfl⟩, ?_⟩
    rw [← galNonBase_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro z _; exact (coe_galNonBase F E σ z).symm

/-- Consequently, the product of a $\mathrm{Gal}(E/F)$-orbit in $E^\times$ maps to $1$ in
$\Gamma = E^\times / F^\times$. -/
theorem gammaMk_prod_galOrbit (g : NonBaseField F E) :
    gammaMk F E (∏ z ∈ galOrbitFinset F E g, nonBaseFieldToUnit F E z) = 1 := by
  rw [gammaMk_eq_one_iff]
  have hcoe : ((∏ z ∈ galOrbitFinset F E g, nonBaseFieldToUnit F E z : Eˣ) : E) =
      ∏ z ∈ galOrbitFinset F E g, (z : E) := by
    change (Units.coeHom E) (∏ z ∈ galOrbitFinset F E g, nonBaseFieldToUnit F E z) = _
    rw [map_prod]; simp
  rw [hcoe]
  exact prod_galOrbit_mem_baseField F E g

private def galRatioOrbitSetoid : Setoid (RatioOrbit F E) where
  r c₁ c₂ := ∃ τ : E ≃ₐ[F] E, galRatioOrbit F E τ c₁ = c₂
  iseqv :=
    ⟨fun c ↦ ⟨1, galRatioOrbit_one F E c⟩,
     fun ⟨τ, h⟩ ↦ ⟨τ⁻¹, by rw [← h, ← galRatioOrbit_mul, inv_mul_cancel, galRatioOrbit_one]⟩,
     fun ⟨τ, h1⟩ ⟨σ, h2⟩ ↦ ⟨σ * τ, by rw [galRatioOrbit_mul, h1, h2]⟩⟩

/-- Global product construction (Section 3): given `IsNonCollapsing F E` and any witness
$g_1 \in E^\times \setminus F^\times$, $\gamma_1 \in \mathrm{PGL}_2(F)$ with
$\gamma_1 \cdot g_1 = \alpha g_1$, partitioning $\mathcal{C}$ into $\mathrm{Gal}(E/F)$-orbits and
replacing $g_1$ by $\gamma_1 \cdot g_1$ yields a system $\{c_1, \dots, c_r\}$ mapping bijectively
onto $\mathcal{C}$ whose product lies in $\alpha F^\times$. -/
theorem exists_section3Representatives_of_witness (hnc : IsNonCollapsing F E) (α : Eˣ)
    (g₁ : NonBaseField F E) (γ₁ : PGL(2, F))
    (hwit : (pglMobius F E γ₁ g₁ : E) = (α : E) * g₁.1) :
    ∃ c : Fin (Nat.card (RatioOrbit F E)) → NonBaseField F E,
      Function.Bijective (fun i ↦ ratioOrbitMk F E (c i)) ∧
      gammaMk F E (∏ i, nonBaseFieldToUnit F E (c i)) = gammaMk F E α ∧
      ∃ a : Fˣ, (∏ i, nonBaseFieldToUnit F E (c i)) = α * baseUnitsHom F E a := by
  classical
  let S := galRatioOrbitSetoid F E
  let Ω := Quotient S
  let ω₀ : Ω := Quotient.mk S (ratioOrbitMk F E g₁)
  let orbitAnchor : Ω → NonBaseField F E := fun ω ↦
    if ω = ω₀ then g₁ else (ratioOrbitMk_surjective F E ω.out).choose
  have hAnchor : ∀ ω : Ω, Quotient.mk S (ratioOrbitMk F E (orbitAnchor ω)) = ω := fun ω ↦ by
    by_cases hω : ω = ω₀
    · simp [orbitAnchor, hω, ω₀]
    · simp only [orbitAnchor, hω, ↓reduceIte]
      rw [(ratioOrbitMk_surjective F E ω.out).choose_spec, Quotient.out_eq]
  have hlift : ∀ c : RatioOrbit F E, ∃ τ : E ≃ₐ[F] E,
      galRatioOrbit F E τ (ratioOrbitMk F E (orbitAnchor (Quotient.mk S c))) = c :=
    fun c ↦ Quotient.exact (hAnchor (Quotient.mk S c))
  let baseRep : RatioOrbit F E → NonBaseField F E := fun c ↦
    galNonBase F E (hlift c).choose (orbitAnchor (Quotient.mk S c))
  have hbase_ratio : ∀ c : RatioOrbit F E, ratioOrbitMk F E (baseRep c) = c := fun c ↦ by
    simp only [baseRep, ← galRatioOrbit_mk]; exact (hlift c).choose_spec
  have hbase_g₁ : baseRep (ratioOrbitMk F E g₁) = g₁ := by
    have h1 : orbitAnchor (Quotient.mk S (ratioOrbitMk F E g₁)) = g₁ := by simp [orbitAnchor, ω₀]
    have hratio : ratioOrbitMk F E (galNonBase F E (hlift (ratioOrbitMk F E g₁)).choose g₁) =
        ratioOrbitMk F E (galNonBase F E 1 g₁) := by
      rw [galNonBase_one]; simpa [baseRep, h1] using hbase_ratio (ratioOrbitMk F E g₁)
    simpa [baseRep, h1] using (galNonBase_eq_of_ratioOrbitMk_eq F E hnc _ 1 g₁).mp hratio
  let c₀ : RatioOrbit F E := ratioOrbitMk F E g₁
  let rep : RatioOrbit F E → NonBaseField F E := fun c ↦
    if c = c₀ then pglMobius F E γ₁ g₁ else baseRep c
  have hrep_ratio : ∀ c : RatioOrbit F E, ratioOrbitMk F E (rep c) = c := fun c ↦ by
    by_cases hc : c = c₀
    · subst hc; simp [rep, c₀]
    · simp [rep, hc, hbase_ratio]
  have : Finite (RatioOrbit F E) := Finite.of_surjective _ (ratioOrbitMk_surjective F E)
  let _ : Fintype (RatioOrbit F E) := Fintype.ofFinite _
  let _ : Finite Ω := Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype Ω := Fintype.ofFinite _
  have hprod_fiber : ∀ ω : Ω,
      (∏ c : {c : RatioOrbit F E // Quotient.mk S c = ω}, nonBaseFieldToUnit F E (baseRep c.1)) =
        ∏ z ∈ galOrbitFinset F E (orbitAnchor ω), nonBaseFieldToUnit F E z := by
    intro ω
    refine Finset.prod_bij (fun c _ ↦ baseRep c.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨c, hc⟩ _
      rw [mem_galOrbitFinset_iff]
      exact ⟨(hlift c).choose, by simp [baseRep, hc]⟩
    · rintro ⟨c₁, _⟩ _ ⟨c₂, _⟩ _ h
      have hr := congr_arg (ratioOrbitMk F E) h
      rw [hbase_ratio, hbase_ratio] at hr
      exact Subtype.ext hr
    · intro z hz
      rw [mem_galOrbitFinset_iff] at hz; obtain ⟨τ, rfl⟩ := hz
      let c : RatioOrbit F E := ratioOrbitMk F E (galNonBase F E τ (orbitAnchor ω))
      have hcω : Quotient.mk S c = ω := by
        have hq : Quotient.mk S (ratioOrbitMk F E (orbitAnchor ω)) = Quotient.mk S c :=
          Quotient.sound ⟨τ, galRatioOrbit_mk F E τ (orbitAnchor ω)⟩
        exact hq.symm.trans (hAnchor ω)
      refine ⟨⟨c, hcω⟩, Finset.mem_univ _, ?_⟩
      have hratio : ratioOrbitMk F E (galNonBase F E (hlift c).choose (orbitAnchor ω)) =
          ratioOrbitMk F E (galNonBase F E τ (orbitAnchor ω)) := by
        simpa [baseRep, hcω] using hbase_ratio c
      simpa [baseRep, hcω] using
        (galNonBase_eq_of_ratioOrbitMk_eq F E hnc _ τ (orbitAnchor ω)).mp hratio
  have hgamma_base :
      gammaMk F E (∏ c : RatioOrbit F E, nonBaseFieldToUnit F E (baseRep c)) = 1 := by
    have hsigma : (∏ c : RatioOrbit F E, nonBaseFieldToUnit F E (baseRep c)) =
        ∏ ω : Ω, ∏ c : {c : RatioOrbit F E // Quotient.mk S c = ω},
          nonBaseFieldToUnit F E (baseRep c.1) :=
      (((Equiv.sigmaFiberEquiv (Quotient.mk S)).prod_comp
        (fun c ↦ nonBaseFieldToUnit F E (baseRep c))).symm).trans (Fintype.prod_sigma _)
    rw [hsigma, map_prod]
    exact Finset.prod_eq_one fun ω _ ↦ by rw [hprod_fiber ω]; exact gammaMk_prod_galOrbit F E _
  have hprod_rep :
      (∏ c : RatioOrbit F E, nonBaseFieldToUnit F E (rep c)) =
        α * ∏ c : RatioOrbit F E, nonBaseFieldToUnit F E (baseRep c) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun c ↦ nonBaseFieldToUnit F E (rep c))
      (Finset.mem_univ c₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun c ↦ nonBaseFieldToUnit F E (baseRep c))
      (Finset.mem_univ c₀)]
    have hrest : (∏ c ∈ Finset.univ.erase c₀, nonBaseFieldToUnit F E (rep c)) =
        ∏ c ∈ Finset.univ.erase c₀, nonBaseFieldToUnit F E (baseRep c) :=
      Finset.prod_congr rfl fun c hc ↦ by simp [rep, Finset.ne_of_mem_erase hc]
    have hc₀ : nonBaseFieldToUnit F E (rep c₀) = α * nonBaseFieldToUnit F E (baseRep c₀) := by
      apply Units.ext
      simp only [rep, ↓reduceIte, Units.val_mul, coe_nonBaseFieldToUnit, hwit]
      dsimp only [c₀]
      rw [hbase_g₁]
    rw [hc₀, hrest, mul_assoc]
  let e : Fin (Nat.card (RatioOrbit F E)) ≃ RatioOrbit F E :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := RatioOrbit F E)).symm).symm
  have hgamma : gammaMk F E (∏ i, nonBaseFieldToUnit F E ((rep ∘ e) i)) = gammaMk F E α := by
    dsimp only [Function.comp_def]
    rw [e.prod_comp (fun c ↦ nonBaseFieldToUnit F E (rep c)), hprod_rep, map_mul, hgamma_base,
      mul_one]
  refine ⟨rep ∘ e, ?_, hgamma, (gammaMk_eq_iff F E).mp hgamma⟩
  have hcomp : (fun i ↦ ratioOrbitMk F E ((rep ∘ e) i)) = e := by ext i; exact hrep_ratio (e i)
  rw [hcomp]; exact e.bijective

private lemma exists_section3_witness (hnc : IsNonCollapsing F E) {α : Eˣ}
    (hα : gammaMk F E α ≠ 1) :
    ∃ c : Fin (Nat.card (RatioOrbit F E)) → NonBaseField F E,
      Function.Bijective (fun i ↦ ratioOrbitMk F E (c i)) ∧
      gammaMk F E (∏ i, nonBaseFieldToUnit F E (c i)) = gammaMk F E α ∧
      ∃ a : Fˣ, (∏ i, nonBaseFieldToUnit F E (c i)) = α * baseUnitsHom F E a :=
  exists_section3Representatives_of_witness F E hnc α
    (invSubOneNonBase F E α ((gammaMk_eq_one_iff F E).not.mp hα)) (upperOnePGL F)
    (pglMobius_upperOne_invSubOne F E α ((gammaMk_eq_one_iff F E).not.mp hα))

/-- Canonical Section 3 representative system $\{c_1, \dots, c_r\}$ for any
$\alpha \in E^\times$ with $\gamma(\alpha) \neq 1$, built from the explicit witness
$g_1 = (\alpha - 1)^{-1}$. -/
noncomputable def section3Representatives
    (hnc : IsNonCollapsing F E) {α : Eˣ} (hα : gammaMk F E α ≠ 1) :
    Fin (Nat.card (RatioOrbit F E)) → NonBaseField F E :=
  (exists_section3_witness F E hnc hα).choose

/-- The Section 3 representatives map bijectively onto $\mathcal{C}$. -/
theorem ratioOrbitMk_section3Representatives_bijective
    (hnc : IsNonCollapsing F E) {α : Eˣ} (hα : gammaMk F E α ≠ 1) :
    Function.Bijective (fun i ↦ ratioOrbitMk F E (section3Representatives F E hnc hα i)) :=
  (exists_section3_witness F E hnc hα).choose_spec.1

/-- The product of `section3Representatives` maps to $\gamma(\alpha)$ in $\Gamma$. -/
theorem gammaMk_prod_section3Representatives
    (hnc : IsNonCollapsing F E) {α : Eˣ} (hα : gammaMk F E α ≠ 1) :
    gammaMk F E (∏ i, nonBaseFieldToUnit F E (section3Representatives F E hnc hα i)) =
      gammaMk F E α :=
  (exists_section3_witness F E hnc hα).choose_spec.2.1

/-- Explicit coset identity $c_1 c_2 \cdots c_r \in \alpha F^\times$ for `section3Representatives`.
-/
theorem prod_section3Representatives_mem_coset
    (hnc : IsNonCollapsing F E) {α : Eˣ} (hα : gammaMk F E α ≠ 1) :
    ∃ a : Fˣ,
      (∏ i, nonBaseFieldToUnit F E (section3Representatives F E hnc hα i)) =
        α * baseUnitsHom F E a :=
  (exists_section3_witness F E hnc hα).choose_spec.2.2

/-- Corollary for a generator $\alpha$ of $\Gamma$: the product of `section3Representatives`
generates $\Gamma = E^\times / F^\times$. -/
theorem zpowers_gammaMk_prod_section3Representatives
    (hnc : IsNonCollapsing F E) (hn : 1 < Module.finrank F E) {α : Eˣ}
    (hgen : Subgroup.zpowers (gammaMk F E α) = ⊤) :
    Subgroup.zpowers
      (gammaMk F E
        (∏ i, nonBaseFieldToUnit F E
          (section3Representatives F E hnc (gammaMk_ne_one_of_zpowers_eq_top F E hn hgen) i))) =
      ⊤ := by
  rw [gammaMk_prod_section3Representatives, hgen]

/-- Existence form of the Section 3 representative system for any generator $\alpha$ of $\Gamma$
when $1 < [E : F]$. -/
theorem exists_section3Representatives_of_generator
    (hnc : IsNonCollapsing F E) (hn : 1 < Module.finrank F E) {α : Eˣ}
    (hgen : Subgroup.zpowers (gammaMk F E α) = ⊤) :
    ∃ c : Fin (Nat.card (RatioOrbit F E)) → NonBaseField F E,
      Function.Bijective (fun i ↦ ratioOrbitMk F E (c i)) ∧
      gammaMk F E (∏ i, nonBaseFieldToUnit F E (c i)) = gammaMk F E α ∧
      ∃ a : Fˣ, (∏ i, nonBaseFieldToUnit F E (c i)) = α * baseUnitsHom F E a :=
  let hα := gammaMk_ne_one_of_zpowers_eq_top F E hn hgen
  ⟨section3Representatives F E hnc hα,
    ratioOrbitMk_section3Representatives_bijective F E hnc hα,
    gammaMk_prod_section3Representatives F E hnc hα,
    prod_section3Representatives_mem_coset F E hnc hα⟩

end GlobalProductConstruction

end Papers.arxiv_2510_13717
