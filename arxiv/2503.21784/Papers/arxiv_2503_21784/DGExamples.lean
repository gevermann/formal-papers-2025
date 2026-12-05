module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Oleg Muravev,
   "Description of the structure of DG--algebras via characters on a groupoid",
   arXiv:2503.21784, https://arxiv.org/abs/2503.21784, DOI: https://doi.org/10.46298/cm.15775.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2503_21784.DGStructure
public import Papers.arxiv_2503_21784.InnerCentral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Examples of Graded Derivations Defining DG-Algebra Structures

Formalizes the DG-algebra examples and obstructions from Section 4 (Example 4.6–Corollary 4.10)
of Arutyunov and Muravev, *"Description of the structure of DG--algebras via characters on a
groupoid"* (`arXiv:2503.21784v6`, `cimart.tex`), under standard Lean axioms: central degree-`1`
inner derivations,
the central derivation DG-algebra criterion, the quotient-epimorphism construction and `C₃ ⋊ ℤ`
counterexample, the `K[ℤ]` DG-algebra, the `TauCeti.HeisenbergGroup ℤ` obstruction, and joint
non-vacuity on `TauCeti.HeisenbergGroup ℤ × Multiplicative ℤ`.

## Main declarations

- `Papers.«arxiv-2503.21784».isDGAlgebra_innerPaperDerivation_of_mem_center`,
  `Papers.«arxiv-2503.21784».isDGAlgebra_innerPaperDerivation_of_mul_self_mem_center`
- `Papers.«arxiv-2503.21784».isDGAlgebra_centralDerivation_iff`,
  `Papers.«arxiv-2503.21784».oddDegChar`,
  `Papers.«arxiv-2503.21784».isDGAlgebra_centralDerivation_quotient_epimorphism`,
  `Papers.«arxiv-2503.21784».quotient_mulEquiv_int_decomp`,
  `Papers.«arxiv-2503.21784».example_3_2_quotient_center_counterexample`
- `Papers.«arxiv-2503.21784».isDGAlgebra_int_centralDerivation`,
  `Papers.«arxiv-2503.21784».heis_eq_ypow_zpow_xpow`,
  `Papers.«arxiv-2503.21784».heisenberg_c_coord_not_hom`,
  `Papers.«arxiv-2503.21784».heisenberg_degVal_center_eq_zero`,
  `Papers.«arxiv-2503.21784».heisExtZ_joint_nonvacuity`

## Source correspondence

- Example 4.6: `isSupportedOnDegSubgroupoid_altInnerChar_of_deg_one`,
  `isZeroCharConvolution_altInnerChar_of_deg_one`,
  `isDGAlgebra_innerPaperDerivation_of_mem_center`.
- Proposition 4.7: `centralDerivation_sq_single`,
  `centralDerivation_mem_gradeByDeg_succ`, `isDGAlgebra_centralDerivation_iff`.
- Example 4.8: `oddDegChar`, `isGradedGroupCharacter_oddDegChar`,
  `isDGAlgebra_centralDerivation_quotient_epimorphism`, `quotient_mulEquiv_int_decomp`,
  `example_3_2_quotient_center_counterexample`.
- Corollary 4.9: `isDGAlgebra_int_centralDerivation`, `int_centralDerivation_ne_zero`.
- Corollary 4.10: `heis_eq_ypow_zpow_xpow`, `heisenberg_c_coord_not_hom`,
  `heisenberg_gradeBy_z_not_gradedMul`, `heisenberg_gradeBy_z_sub_xy_not_gradedMul`,
  `center_heisenbergInt_eq_zAxis`, `heisenberg_degVal_center_eq_zero`,
  `heisenberg_no_central_deg_one`, `heisenberg_centralDerivation_not_isDGAlgebra`.

## Formalization notes

- **Centrality and injectivity in Example 4.8**: `cimart.tex` assumes only `z ∈ Z(G/N)` with
  `f(z) = 1`; on `C3SemidirectZ := Multiplicative (ZMod 3) ⋊ Multiplicative ℤ` (`N = inl.range`),
  `z ∈ Z(G/N)` and `G/N ≃* ℤ`, yet `centralDerivation K (oddDegChar K deg) z` fails the graded
  Leibniz rule (`example_3_2_quotient_center_counterexample`). Moreover, `g = z^k n` holds with
  `n ∈ (f.comp mk').ker` in general and needs injectivity of `f` to get `n ∈ N`.
- **No central degree-`1` grading on `H₃` in Corollary 4.10**: `cimart.tex` claims
  `y^b z^c x^a ↦ c` is an epimorphism `H₃ → ℤ` inducing a DG-algebra with `z ∈ A¹`. In
  `TauCeti.HeisenbergGroup ℤ`, neither `h ↦ h.z` nor `h ↦ h.z - h.x * h.y` is multiplicative,
  `gradeBy` fails `SetLike.GradedMul`, and since `Z(H₃) = zAxis = [H₃, H₃]`, every homomorphism
  `H₃ →* Multiplicative ℤ` vanishes on `Z(H₃)` (`heisenberg_degVal_center_eq_zero`).
-/

public section

open DirectSum MonoidAlgebra

namespace Papers.arxiv_2503_21784

private lemma monoidAlgebra_eq_sum_single {K G : Type*} [CommRing K] (u : MonoidAlgebra K G) :
    u = ∑ g ∈ u.coeff.support, single g (u.coeff g) :=
  (coeff_injective <| by rw [coeff_sum]; exact Finsupp.sum_single u.coeff).symm

/-! ### 1. Example 3.1: Central Degree-1 Inner Derivations -/

section Example31
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

private lemma altInnerChar_pos_evalPair_eq_zero_of_ne_mul {deg : G →* Multiplicative ℤ} {a u v : G}
    (h1 : u ≠ a * v) (h2 : u ≠ v * a) :
    (altInnerChar K deg (pos a)).evalPair (pos u) (pos v) = 0 := by
  classical
  have ht1 : signedTarget (pos u) (pos v) ≠ pos a := fun ht ↦
    h1 (eq_mul_of_mul_inv_eq (by simpa [signedTarget_snd] using congrArg Prod.snd ht))
  have ht2 : signedTarget (pos u) (pos v) ≠ negSign (pos a) := fun ht ↦
    h1 (eq_mul_of_mul_inv_eq (by simpa [signedTarget_snd] using congrArg Prod.snd ht))
  have hs1 : signedSource deg (pos u) (pos v) ≠ pos a := fun hs ↦
    h2 (eq_mul_of_inv_mul_eq (by simpa [signedSource_snd] using congrArg Prod.snd hs))
  have hs2 : signedSource deg (pos u) (pos v) ≠ negSign (pos a) := fun hs ↦
    h2 (eq_mul_of_inv_mul_eq (by simpa [signedSource_snd] using congrArg Prod.snd hs))
  rw [altInnerChar_evalPair, coboundaryGammaChar_evalPair, coboundaryGammaChar_evalPair,
    ite_eq_right_iff.mpr fun hc ↦ (ht1 hc).elim,
    ite_eq_right_iff.mpr fun hc ↦ (hs1 hc).elim,
    ite_eq_right_iff.mpr fun hc ↦ (ht2 hc).elim,
    ite_eq_right_iff.mpr fun hc ↦ (hs2 hc).elim]
  ring

/-- Every `altInnerChar K deg (pos a)` with `degVal deg a = 1` is supported on `Γ_{A_1}`. -/
theorem isSupportedOnDegSubgroupoid_altInnerChar_of_deg_one {deg : G →* Multiplicative ℤ}
    {a : G} (hdeg : degVal deg a = 1) :
    IsSupportedOnDegSubgroupoid 1 (altInnerChar K deg (pos a)) := by
  refine isSupportedOnDegSubgroupoid_iff_evalPair_pos.mpr fun h g hne ↦ ?_
  refine altInnerChar_pos_evalPair_eq_zero_of_ne_mul ?_ ?_
  · rintro rfl; exact hne (by rw [degVal_mul, hdeg, add_comm])
  · rintro rfl; exact hne (by rw [degVal_mul, hdeg])

private lemma altInnerChar_pos_evalPair_pos_of_even_mem_center {deg : G →* Multiplicative ℤ}
    {a : G} (ha : a ∈ Subgroup.center G) {u v : G} (hv : Even (degVal deg v)) :
    (altInnerChar K deg (pos a)).evalPair (pos u) (pos v) = 0 := by
  classical
  rw [altInnerChar_evalPair, coboundaryGammaChar_evalPair, coboundaryGammaChar_evalPair]
  have ht_neg : signedTarget (pos u) (pos v) ≠ negSign (pos a) := fun h ↦
    (by decide : (1 : ℤˣ) ≠ -1) (by simpa using congrArg Prod.fst h)
  have hs_neg : signedSource deg (pos u) (pos v) ≠ negSign (pos a) := fun h ↦ by
    have h1 := congrArg Prod.fst h
    simp only [signedSource_fst, pos_fst, pos_snd, inv_one, mul_one, Int.negOnePow_even _ hv,
      negSign_pos, neg_fst] at h1
    exact (by decide : (1 : ℤˣ) ≠ -1) h1
  have hts : signedTarget (pos u) (pos v) = pos a ↔
      signedSource deg (pos u) (pos v) = pos a := by
    simp only [Prod.ext_iff, signedTarget_fst, signedTarget_snd, signedSource_fst,
      signedSource_snd, pos_fst, pos_snd, inv_one, mul_one, one_mul, Int.negOnePow_even _ hv]
    exact and_congr_right fun _ ↦ by
      rw [mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, Subgroup.mem_center_iff.mp ha v]
  rw [ite_eq_right_iff.mpr fun h ↦ (ht_neg h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hs_neg h).elim, sub_self, sub_zero]
  by_cases hta : signedTarget (pos u) (pos v) = pos a
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hta).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (hts.mp hta)).elim, sub_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hta h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hta (hts.mpr h)).elim, sub_self]

/-- For `a ∈ Subgroup.center G` of degree `1`, every product `χ(h, g) χ(x, h)` vanishes by parity
(`|h| = |g| + 1 ≠ |g|`), so `altInnerChar K deg (pos a)` has zero convolution. -/
theorem isZeroCharConvolution_altInnerChar_of_deg_one {deg : G →* Multiplicative ℤ} {a : G}
    (ha : a ∈ Subgroup.center G) (hdeg : degVal deg a = 1) :
    IsZeroCharConvolution (altInnerChar K deg (pos a)) := by
  refine isZeroCharConvolution_iff.mpr fun g x ↦ ?_
  have hterm (h : G) :
      (altInnerChar K deg (pos a)).evalPair (pos h) (pos g) *
        (altInnerChar K deg (pos a)).evalPair (pos x) (pos h) = 0 := by
    by_cases h1 : (altInnerChar K deg (pos a)).evalPair (pos h) (pos g) = 0
    · rw [h1, zero_mul]
    · have hg_odd : Odd (degVal deg g) := (Int.even_or_odd (degVal deg g)).resolve_left fun hev ↦
        h1 (altInnerChar_pos_evalPair_pos_of_even_mem_center ha hev)
      have hh : h = a * g := by
        by_contra hne
        exact h1 (altInnerChar_pos_evalPair_eq_zero_of_ne_mul hne
          (fun h2 ↦ hne (h2.trans (Subgroup.mem_center_iff.mp ha g))))
      have hh_even : Even (degVal deg h) := by
        rw [hh, degVal_mul, hdeg, add_comm]; exact hg_odd.add_odd odd_one
      rw [altInnerChar_pos_evalPair_pos_of_even_mem_center ha hh_even, mul_zero]
  simp_rw [hterm, finsum_zero]

/-- An element `a ∈ Subgroup.center G` of degree `1` generates an inner graded derivation defining
a DG-algebra structure on `gradeByDeg K deg`. -/
theorem isDGAlgebra_innerPaperDerivation_of_mem_center {deg : G →* Multiplicative ℤ} {a : G}
    (ha : a ∈ Subgroup.center G) (hdeg : degVal deg a = 1) :
    TauCeti.IsDGAlgebra (gradeByDeg K deg) (innerPaperDerivation K deg (pos a)) := by
  rw [← derivationOfCharacter_altInnerChar, isDGAlgebra_derivationOfCharacter_iff]
  exact ⟨isZeroCharConvolution_altInnerChar_of_deg_one ha hdeg,
    isSupportedOnDegSubgroupoid_altInnerChar_of_deg_one hdeg⟩

/-- Over any commutative ring with `(2 : K) ≠ 0`, `innerPaperDerivation K deg (pos a) ≠ 0` when
`degVal deg a = 1`. -/
theorem innerPaperDerivation_pos_ne_zero_of_two_ne_zero {deg : G →* Multiplicative ℤ} {a : G}
    (hdeg : degVal deg a = 1) (h2 : (2 : K) ≠ 0) :
    innerPaperDerivation K deg (pos a) ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun L ↦ (L (single a (1 : K))).coeff (a * a)) h0
  rw [innerPaperDerivation_single, pos_fst, pos_snd, one_smul, hdeg,
    show (1 : ℤ).negOnePow = -1 by decide, one_mul, Units.neg_smul, one_smul, sub_neg_eq_add,
    coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_eq_same, one_add_one_eq_two,
    LinearMap.zero_apply, coeff_zero, Finsupp.zero_apply] at hcoeff
  exact h2 hcoeff

/-- More generally, `innerPaperDerivation K deg (pos a)` defines a DG-algebra whenever
`a * a ∈ Subgroup.center G` and `degVal deg a = 1`. -/
theorem isDGAlgebra_innerPaperDerivation_of_mul_self_mem_center {deg : G →* Multiplicative ℤ}
    {a : G} (ha2 : a * a ∈ Subgroup.center G) (hdeg : degVal deg a = 1) :
    TauCeti.IsDGAlgebra (gradeByDeg K deg) (innerPaperDerivation K deg (pos a)) := by
  rw [← derivationOfCharacter_altInnerChar, isDGAlgebra_derivationOfCharacter_iff]
  refine ⟨?_, isSupportedOnDegSubgroupoid_altInnerChar_of_deg_one hdeg⟩
  rw [← sq_zero_derivationOfCharacter_iff, derivationOfCharacter_altInnerChar]
  intro b
  have hlin : innerPaperDerivation K deg (pos a) ∘ₗ innerPaperDerivation K deg (pos a) = 0 := by
    refine (MonoidAlgebra.basis G K).ext fun g ↦ ?_
    rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      innerPaperDerivation_single, pos_fst, pos_snd, one_smul, one_mul]
    have hmul : (a * a) * g = g * (a * a) := (Subgroup.mem_center_iff.mp ha2 g).symm
    rcases Int.units_eq_one_or (degVal deg g).negOnePow with hg | hg
    · have h1 : (degVal deg (a * g)).negOnePow = -1 := by
        rw [degVal_mul, hdeg, Int.negOnePow_add, hg]; decide
      have h2 : (degVal deg (g * a)).negOnePow = -1 := by
        rw [degVal_mul, hdeg, Int.negOnePow_add, hg]; decide
      simp only [hg, one_smul, map_sub, innerPaperDerivation_single, pos_fst, pos_snd,
        one_smul, one_mul, h1, h2, Units.neg_smul, sub_neg_eq_add, mul_assoc]
      rw [← mul_assoc a a g, hmul]; abel
    · have h1 : (degVal deg (a * g)).negOnePow = 1 := by
        rw [degVal_mul, hdeg, Int.negOnePow_add, hg]; decide
      have h2 : (degVal deg (g * a)).negOnePow = 1 := by
        rw [degVal_mul, hdeg, Int.negOnePow_add, hg]; decide
      simp only [hg, Units.neg_smul, one_smul, sub_neg_eq_add, map_add,
        innerPaperDerivation_single, pos_fst, pos_snd, one_smul, one_mul, h1, h2, mul_assoc]
      rw [← mul_assoc a a g, hmul]; abel
  exact LinearMap.congr_fun hlin b

end Example31

/-! ### 2. Proposition 3.1: DG-Algebra Criterion for Central Derivations -/

section Proposition31
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- Square of a central derivation on a group basis element: `(d_z^τ)²(g) = τ(g) τ(g z) g z²`. -/
theorem centralDerivation_sq_single (τ : G → K) (z g : G) :
    centralDerivation K τ z (centralDerivation K τ z (single g 1)) =
      single (g * z * z) (τ g * τ (g * z)) := by
  rw [centralDerivation_single_one, centralDerivation_single]

/-- A central derivation with `degVal deg z = 1` shifts homogeneous degrees by `+1`. -/
theorem centralDerivation_mem_gradeByDeg_succ {deg : G →* Multiplicative ℤ} (τ : G → K)
    {z : G} (hdeg : degVal deg z = 1) {i : ℤ} {u : MonoidAlgebra K G}
    (hu : u ∈ gradeByDeg K deg i) :
    centralDerivation K τ z u ∈ gradeByDeg K deg (i + 1) := by
  rw [monoidAlgebra_eq_sum_single u, map_sum]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  rw [centralDerivation_single]
  exact single_mem_gradeByDeg_of_eq deg
    (by rw [degVal_mul, (mem_gradeByDeg_iff deg i u).mp hu g hg, hdeg]) _

/-- For a graded group character `τ` and a central element `z ∈ Subgroup.center G` of degree `1`,
`centralDerivation K τ z` defines a DG-algebra on `gradeByDeg K deg` iff `τ g * τ (g * z) = 0`
for all `g : G`. -/
theorem isDGAlgebra_centralDerivation_iff {deg : G →* Multiplicative ℤ} {τ : G → K} {z : G}
    (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G)
    (hdeg : degVal deg z = 1) :
    TauCeti.IsDGAlgebra (gradeByDeg K deg) (centralDerivation K τ z) ↔
      ∀ g : G, τ g * τ (g * z) = 0 := by
  rw [TauCeti.isDGAlgebra_iff_isGradedDerivation_and_sq_zero,
    isGradedDerivation_one_iff_isPaperGradedDerivation]
  have hgrad : IsPaperGradedDerivation K deg (centralDerivation K τ z) ∧
      ∀ ⦃i : ℤ⦄ ⦃u : MonoidAlgebra K G⦄,
        u ∈ gradeByDeg K deg i → centralDerivation K τ z u ∈ gradeByDeg K deg (i + 1) :=
    ⟨isPaperGradedDerivation_centralDerivation hτ hz,
      fun _ _ hu ↦ centralDerivation_mem_gradeByDeg_succ τ hdeg hu⟩
  refine ⟨fun ⟨_, hsq⟩ g ↦ ?_, fun hmul ↦ ⟨hgrad, fun a ↦ ?_⟩⟩
  · have hcoeff := congrArg (fun x : MonoidAlgebra K G ↦ x.coeff (g * z * z)) (hsq (single g 1))
    rwa [centralDerivation_sq_single, coeff_single, Finsupp.single_eq_same, coeff_zero,
      Finsupp.zero_apply] at hcoeff
  · have hlin : centralDerivation K τ z ∘ₗ centralDerivation K τ z = 0 :=
      (MonoidAlgebra.basis G K).ext fun g ↦ by
        rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, LinearMap.zero_apply,
          centralDerivation_sq_single, hmul g, single_zero]
    exact LinearMap.congr_fun hlin a

end Proposition31

/-! ### 3. Example 3.2: Parity Character, Quotient Epimorphism, and `C₃ ⋊ ℤ` Counterexample -/

section Example32

variable (K : Type*) [CommRing K] in
/-- Parity graded group character assigning `1` to odd-degree elements and `0` to even-degree
elements along `deg : G →* Multiplicative ℤ`. -/
noncomputable def oddDegChar {G : Type*} [Group G] (deg : G →* Multiplicative ℤ) (g : G) : K := by
  classical
  exact if Odd (degVal deg g) then 1 else 0

theorem oddDegChar_def {K : Type*} [CommRing K] {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) (g : G) [Decidable (Odd (degVal deg g))] :
    oddDegChar K deg g = if Odd (degVal deg g) then 1 else 0 := by
  dsimp only [oddDegChar]; split_ifs <;> rfl

@[simp] theorem oddDegChar_of_odd {K : Type*} [CommRing K] {G : Type*} [Group G]
    {deg : G →* Multiplicative ℤ} {g : G} (hg : Odd (degVal deg g)) :
    oddDegChar K deg g = 1 := by
  classical
  rw [oddDegChar_def, ite_eq_left_iff.mpr fun hn ↦ (hn hg).elim]

@[simp] theorem oddDegChar_of_even {K : Type*} [CommRing K] {G : Type*} [Group G]
    {deg : G →* Multiplicative ℤ} {g : G} (hg : Even (degVal deg g)) :
    oddDegChar K deg g = 0 := by
  classical
  rw [oddDegChar_def, ite_eq_right_iff.mpr fun ho ↦ (Int.not_odd_iff_even.mpr hg ho).elim]

theorem oddDegChar_one {K : Type*} [CommRing K] {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) : oddDegChar K deg 1 = 0 :=
  oddDegChar_of_even (by simp)

/-- Over any commutative ring `K`, `oddDegChar K deg` is a graded group character along `deg`. -/
theorem isGradedGroupCharacter_oddDegChar (K : Type*) [CommRing K] {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) : IsGradedGroupCharacter deg (oddDegChar K deg) := by
  rw [isGradedGroupCharacter_iff]
  intro a b
  rcases Int.even_or_odd (degVal deg a) with ha | ha <;>
    rcases Int.even_or_odd (degVal deg b) with hb | hb
  · rw [oddDegChar_of_even (by rw [degVal_mul]; exact ha.add hb), oddDegChar_of_even ha,
      oddDegChar_of_even hb, smul_zero, add_zero]
  · rw [oddDegChar_of_odd (by rw [degVal_mul]; exact ha.add_odd hb), oddDegChar_of_even ha,
      oddDegChar_of_odd hb, Int.negOnePow_even _ ha, one_smul, zero_add]
  · rw [oddDegChar_of_odd (by rw [degVal_mul]; exact ha.add_even hb), oddDegChar_of_odd ha,
      oddDegChar_of_even hb, smul_zero, add_zero]
  · rw [oddDegChar_of_even (by rw [degVal_mul]; exact ha.add_odd hb), oddDegChar_of_odd ha,
      oddDegChar_of_odd hb, Int.negOnePow_odd _ ha, Units.neg_smul, one_smul, add_neg_cancel]

/-- If `degVal deg z = 1`, then `oddDegChar K deg g * oddDegChar K deg (g * z) = 0`. -/
theorem oddDegChar_mul_succ_eq_zero (K : Type*) [CommRing K] {G : Type*} [Group G]
    {deg : G →* Multiplicative ℤ} {z : G} (hdeg : degVal deg z = 1) (g : G) :
    oddDegChar K deg g * oddDegChar K deg (g * z) = 0 := by
  rcases Int.even_or_odd (degVal deg g) with hg | hg
  · rw [oddDegChar_of_even hg, zero_mul]
  · rw [oddDegChar_of_even (g := g * z) (by rw [degVal_mul, hdeg]; exact hg.add_odd odd_one),
      mul_zero]

/-- Given `N ◁ G`, surjective `f : G ⧸ N →* Multiplicative ℤ`, and `z ∈ Subgroup.center G`
with `f(mk z) = ofAdd 1`, `deg := f.comp (QuotientGroup.mk' N)` is surjective with
`degVal deg z = 1`, every `g : G` decomposes as `z ^ (degVal deg g) * n` with `n ∈ deg.ker`
(`N ≤ deg.ker`), and `centralDerivation K (oddDegChar K deg) z` defines a DG-algebra. -/
theorem isDGAlgebra_centralDerivation_quotient_epimorphism (K : Type*) [CommRing K]
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (f : G ⧸ N →* Multiplicative ℤ)
    (hf : Function.Surjective f) {z : G} (hz : z ∈ Subgroup.center G)
    (hfz : Multiplicative.toAdd (f (QuotientGroup.mk z)) = 1) :
    let deg := f.comp (QuotientGroup.mk' N)
    degVal deg z = 1 ∧ Function.Surjective deg ∧
      (N ≤ deg.ker ∧ ∀ g : G, ∃ n ∈ deg.ker, g = z ^ degVal deg g * n) ∧
      TauCeti.IsDGAlgebra (gradeByDeg K deg) (centralDerivation K (oddDegChar K deg) z) := by
  intro deg
  have hdeg_z : degVal deg z = 1 := by rw [degVal_def]; exact hfz
  refine ⟨hdeg_z, hf.comp QuotientGroup.mk_surjective, ⟨fun n hn ↦ ?_, fun g ↦ ?_⟩,
    (isDGAlgebra_centralDerivation_iff (isGradedGroupCharacter_oddDegChar K deg) hz hdeg_z).mpr
      (oddDegChar_mul_succ_eq_zero K hdeg_z)⟩
  · change f (QuotientGroup.mk n) = 1
    rw [(QuotientGroup.eq_one_iff n).mpr hn, map_one]
  · refine ⟨(z ^ degVal deg g)⁻¹ * g, ?_, (mul_inv_cancel_left (z ^ degVal deg g) g).symm⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow,
      show deg z = Multiplicative.ofAdd 1 from Multiplicative.toAdd.injective hdeg_z,
      ← ofAdd_zsmul, smul_eq_mul, mul_one, show Multiplicative.ofAdd (degVal deg g) = deg g by
        rw [degVal_def, ofAdd_toAdd], inv_mul_cancel]

/-- When `f : G ⧸ N ≃* Multiplicative ℤ` is an isomorphism and `z ∈ Subgroup.center G` lifts a
degree-`1` element, `deg.ker = N` and every `g : G` decomposes uniquely as `z ^ k * n` (`n ∈ N`).
-/
theorem quotient_mulEquiv_int_decomp (K : Type*) [CommRing K] {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (f : G ⧸ N ≃* Multiplicative ℤ) {z : G}
    (hz : z ∈ Subgroup.center G) (hfz : Multiplicative.toAdd (f (QuotientGroup.mk z)) = 1) :
    let deg := (f : G ⧸ N →* Multiplicative ℤ).comp (QuotientGroup.mk' N)
    deg.ker = N ∧ (∀ g : G, ∃! n : N, g = z ^ degVal deg g * (n : G)) ∧
      (∀ k : ℤ, ∀ g : G, degVal deg g = k ↔ ∃ n ∈ N, g = z ^ k * n) ∧
      TauCeti.IsDGAlgebra (gradeByDeg K deg) (centralDerivation K (oddDegChar K deg) z) := by
  intro deg
  have hmain := isDGAlgebra_centralDerivation_quotient_epimorphism K N (f : G ⧸ N →* _)
    f.surjective hz hfz
  have hker : deg.ker = N := le_antisymm (fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hx
    exact (QuotientGroup.eq_one_iff x).mp (f.injective (hx.trans (map_one f).symm))) hmain.2.2.1.1
  refine ⟨hker, fun g ↦ ?_, fun k g ↦ ?_, hmain.2.2.2⟩
  · obtain ⟨n, hn, hgn⟩ := hmain.2.2.1.2 g
    exact ⟨⟨n, hker ▸ hn⟩, hgn, fun m hm ↦ Subtype.ext (mul_left_cancel (hm.symm.trans hgn))⟩
  · refine ⟨fun hgk ↦ ?_, ?_⟩
    · obtain ⟨n, hn, hgn⟩ := hmain.2.2.1.2 g
      exact ⟨n, hker ▸ hn, hgk ▸ hgn⟩
    · rintro ⟨n, hn, rfl⟩
      have hn0 : degVal deg n = 0 := by rw [degVal_def, (hker ▸ hn : n ∈ deg.ker), toAdd_one]
      have hpow : deg (z ^ k) = Multiplicative.ofAdd k := by
        rw [map_zpow, show deg z = Multiplicative.ofAdd 1 from
          Multiplicative.toAdd.injective hmain.1, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      rw [degVal_mul, degVal_def, hpow, toAdd_ofAdd, hn0, add_zero]

/-- Inversion action of `Multiplicative ℤ` on `Multiplicative (ZMod 3)` (`ofAdd 1` acts as `⁻¹`).
-/
def zmod3InvAut : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 3)) where
  toFun k :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd k).negOnePow •
        Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd k).negOnePow •
        Multiplicative.toAdd x)
      left_inv := fun x ↦ Multiplicative.toAdd.injective <| by
        change (Multiplicative.toAdd k).negOnePow •
          ((Multiplicative.toAdd k).negOnePow • Multiplicative.toAdd x) = Multiplicative.toAdd x
        rw [← mul_smul, Int.units_mul_self, one_smul]
      right_inv := fun x ↦ Multiplicative.toAdd.injective <| by
        change (Multiplicative.toAdd k).negOnePow •
          ((Multiplicative.toAdd k).negOnePow • Multiplicative.toAdd x) = Multiplicative.toAdd x
        rw [← mul_smul, Int.units_mul_self, one_smul]
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective <| by
        change (Multiplicative.toAdd k).negOnePow •
          (Multiplicative.toAdd x + Multiplicative.toAdd y) =
          (Multiplicative.toAdd k).negOnePow • Multiplicative.toAdd x +
            (Multiplicative.toAdd k).negOnePow • Multiplicative.toAdd y
        rw [smul_add] }
  map_one' := by ext x; simp [toAdd_one]
  map_mul' k₁ k₂ := by
    ext x
    change (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂).negOnePow •
        Multiplicative.toAdd x =
      (Multiplicative.toAdd k₁).negOnePow •
        ((Multiplicative.toAdd k₂).negOnePow • Multiplicative.toAdd x)
    rw [Int.negOnePow_add, mul_smul]

@[simp] theorem zmod3InvAut_apply (k : Multiplicative ℤ) (x : Multiplicative (ZMod 3)) :
    zmod3InvAut k x =
      Multiplicative.ofAdd ((Multiplicative.toAdd k).negOnePow •
        Multiplicative.toAdd x) := by rfl

/-- Semidirect product `C₃ ⋊ ℤ = Multiplicative (ZMod 3) ⋊[zmod3InvAut] Multiplicative ℤ`. -/
abbrev C3SemidirectZ := Multiplicative (ZMod 3) ⋊[zmod3InvAut] Multiplicative ℤ

/-- `C3SemidirectZ` is finitely generated (`2`-generated). -/
theorem group_fg_c3SemidirectZ : Group.FG C3SemidirectZ := by
  let x₀ : C3SemidirectZ := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))
  let z₀ : C3SemidirectZ := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  refine Group.fg_iff.mpr ⟨{x₀, z₀}, eq_top_iff.mpr fun w _ ↦ ?_, by simp⟩
  let H := Subgroup.closure ({x₀, z₀} : Set C3SemidirectZ)
  have hx₀ : x₀ ∈ H := Subgroup.subset_closure (by simp)
  have hz₀ : z₀ ∈ H := Subgroup.subset_closure (by simp)
  have hinl : SemidirectProduct.inl w.left ∈ H := by
    have hpow : x₀ ^ (Multiplicative.toAdd w.left).val = SemidirectProduct.inl w.left := by
      rw [← map_pow]; congr 1; apply Multiplicative.toAdd.injective
      change (Multiplicative.toAdd w.left).val • (1 : ZMod 3) = Multiplicative.toAdd w.left
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact hpow ▸ H.pow_mem hx₀ _
  have hinr : SemidirectProduct.inr w.right ∈ H := by
    have hpow : z₀ ^ Multiplicative.toAdd w.right = SemidirectProduct.inr w.right := by
      rw [← map_zpow]; congr 1; apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd w.right • (1 : ℤ) = Multiplicative.toAdd w.right
      rw [smul_eq_mul, mul_one]
    exact hpow ▸ H.zpow_mem hz₀ _
  rw [← SemidirectProduct.inl_left_mul_inr_right w]
  exact H.mul_mem hinl hinr

/-- **Counterexample without `z ∈ Subgroup.center G`**: on `C3SemidirectZ`,
`N = rightHom.ker = inl.range`, `deg = SemidirectProduct.rightHom`, and
`z = inr (Multiplicative.ofAdd 1)`, we have `Group.FG`, `QuotientGroup.mk z ∈ Z(G ⧸ N)`,
`G ⧸ N ≃* Multiplicative ℤ`, and `degVal deg z = 1`, yet `z ∉ Z(G)` and
`centralDerivation K (oddDegChar K deg) z` fails `IsPaperGradedDerivation` and
`TauCeti.IsDGAlgebra`. -/
theorem example_3_2_quotient_center_counterexample (K : Type*) [CommRing K] [Nontrivial K] :
    let deg : C3SemidirectZ →* Multiplicative ℤ := SemidirectProduct.rightHom
    let N : Subgroup C3SemidirectZ := deg.ker
    let z : C3SemidirectZ := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    Group.FG C3SemidirectZ ∧
      N = (SemidirectProduct.inl : Multiplicative (ZMod 3) →* C3SemidirectZ).range ∧
      N.Normal ∧ Nonempty (C3SemidirectZ ⧸ N ≃* Multiplicative ℤ) ∧
      QuotientGroup.mk z ∈ Subgroup.center (C3SemidirectZ ⧸ N) ∧
      degVal deg z = 1 ∧ z ∉ Subgroup.center C3SemidirectZ ∧
      ¬ IsPaperGradedDerivation K deg (centralDerivation K (oddDegChar K deg) z) ∧
      ¬ TauCeti.IsDGAlgebra (gradeByDeg K deg) (centralDerivation K (oddDegChar K deg) z) := by
  intro deg N z
  let eQN : C3SemidirectZ ⧸ N ≃* Multiplicative ℤ :=
    QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
      SemidirectProduct.rightHom_surjective
  have hcentQ : QuotientGroup.mk z ∈ Subgroup.center (C3SemidirectZ ⧸ N) :=
    Subgroup.mem_center_iff.mpr fun q ↦ eQN.injective (by rw [map_mul, map_mul, mul_comm])
  have hdeg_z : degVal deg z = 1 := rfl
  let x : C3SemidirectZ := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))
  have hzx_ne : z * x ≠ x * z := fun h ↦ by
    have hl := congrArg (fun w : C3SemidirectZ ↦ Multiplicative.toAdd w.left) h
    have hl1 : Multiplicative.toAdd (z * x).left = (2 : ZMod 3) := by
      simp only [z, x, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.left_inl, one_mul, zmod3InvAut_apply,
        toAdd_ofAdd]
      decide
    have hl2 : Multiplicative.toAdd (x * z).left = (1 : ZMod 3) := by simp [z, x]
    rw [hl1, hl2] at hl; exact (by decide : (2 : ZMod 3) ≠ 1) hl
  have hnot_der : ¬ IsPaperGradedDerivation K deg (centralDerivation K (oddDegChar K deg) z) := by
    intro hder
    have hleib := isPaperGradedDerivation_iff_single.mp hder z x
    have hdeg_x : degVal deg x = 0 := rfl
    have hdeg_zx : degVal deg (z * x) = 1 := by rw [degVal_mul, hdeg_z, hdeg_x, add_zero]
    rw [centralDerivation_single_one, centralDerivation_single_one, centralDerivation_single_one,
      oddDegChar_of_odd (hdeg_zx ▸ odd_one), oddDegChar_of_odd (hdeg_z ▸ odd_one),
      oddDegChar_of_even (hdeg_x ▸ (⟨0, rfl⟩ : Even (0 : ℤ))), single_zero, mul_zero,
      smul_zero, add_zero, single_mul_single, one_mul] at hleib
    have hcoeff := congrArg (fun p : MonoidAlgebra K C3SemidirectZ ↦ p.coeff (z * x * z)) hleib
    rw [coeff_single, Finsupp.single_eq_same, coeff_single, Finsupp.single_eq_of_ne] at hcoeff
    · exact one_ne_zero hcoeff
    · intro heq; rw [mul_assoc, mul_assoc] at heq; exact hzx_ne (mul_left_cancel heq).symm
  exact ⟨group_fg_c3SemidirectZ, SemidirectProduct.range_inl_eq_ker_rightHom.symm, inferInstance,
    ⟨eQN⟩, hcentQ, hdeg_z, fun h ↦ hzx_ne (Subgroup.mem_center_iff.mp h x).symm, hnot_der,
    fun hdg ↦ hnot_der
      (isGradedDerivation_one_iff_isPaperGradedDerivation.mp hdg.isGradedDerivation).1⟩

end Example32

/-! ### 4. Corollary 3.2: DG-Algebra Structure on `K[ℤ]` -/

section Corollary32

/-- On `Multiplicative ℤ` graded by `MonoidHom.id`, the central derivation
`centralDerivation K (oddDegChar K (MonoidHom.id _)) (Multiplicative.ofAdd 1)` defines a
DG-algebra structure on `MonoidAlgebra K (Multiplicative ℤ)`. -/
theorem isDGAlgebra_int_centralDerivation (K : Type*) [CommRing K] :
    TauCeti.IsDGAlgebra (gradeByDeg K (MonoidHom.id (Multiplicative ℤ)))
      (centralDerivation K (oddDegChar K (MonoidHom.id (Multiplicative ℤ)))
        (Multiplicative.ofAdd 1)) := by
  let deg := MonoidHom.id (Multiplicative ℤ)
  let x : Multiplicative ℤ := Multiplicative.ofAdd 1
  exact (isDGAlgebra_centralDerivation_iff (isGradedGroupCharacter_oddDegChar K deg)
    (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g x) rfl).mpr
    (oddDegChar_mul_succ_eq_zero K rfl)

/-- Over any nontrivial commutative ring `K`, `isDGAlgebra_int_centralDerivation` gives a nonzero
differential. -/
theorem int_centralDerivation_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    centralDerivation K (oddDegChar K (MonoidHom.id (Multiplicative ℤ)))
      (Multiplicative.ofAdd 1) ≠ 0 := by
  intro h0
  let x : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hcoeff := congrArg (fun L ↦ (L (single x (1 : K))).coeff (x * x)) h0
  rw [centralDerivation_single_one,
    oddDegChar_of_odd (show Odd (degVal (MonoidHom.id (Multiplicative ℤ)) x) from odd_one),
    coeff_single, Finsupp.single_eq_same, LinearMap.zero_apply, coeff_zero,
    Finsupp.zero_apply] at hcoeff
  exact one_ne_zero hcoeff

end Corollary32

/-! ### 5. Corollary 3.3: Heisenberg Group Counterexample & Valid Grading Analysis -/

section Corollary33

open TauCeti

/-- Generator `x = (1, 0, 0)` of `TauCeti.HeisenbergGroup ℤ`. -/
def heisX : HeisenbergGroup ℤ := ⟨1, 0, 0⟩
/-- Generator `y = (0, 1, 0)` of `TauCeti.HeisenbergGroup ℤ`. -/
def heisY : HeisenbergGroup ℤ := ⟨0, 1, 0⟩
/-- Central generator `z = (0, 0, 1)` of `TauCeti.HeisenbergGroup ℤ`. -/
def heisZ : HeisenbergGroup ℤ := ⟨0, 0, 1⟩

@[simp] theorem heisX_x : heisX.x = 1 := by rfl
@[simp] theorem heisX_y : heisX.y = 0 := by rfl
@[simp] theorem heisX_z : heisX.z = 0 := by rfl
@[simp] theorem heisY_x : heisY.x = 0 := by rfl
@[simp] theorem heisY_y : heisY.y = 1 := by rfl
@[simp] theorem heisY_z : heisY.z = 0 := by rfl
@[simp] theorem heisZ_x : heisZ.x = 0 := by rfl
@[simp] theorem heisZ_y : heisZ.y = 0 := by rfl
@[simp] theorem heisZ_z : heisZ.z = 1 := by rfl

theorem heisZ_eq_commutator : heisZ = heisX * heisY * heisX⁻¹ * heisY⁻¹ := by ext <;> simp
theorem heisX_mul_heisZ : heisX * heisZ = heisZ * heisX := by ext <;> simp
theorem heisY_mul_heisZ : heisY * heisZ = heisZ * heisY := by ext <;> simp
theorem heisX_mul_heisY : heisX * heisY = heisY * heisZ * heisX := by ext <;> simp

private lemma heis_zpow_of_coord (g : HeisenbergGroup ℤ) (hxy : g.x * g.y = 0) (k : ℤ) :
    g ^ k = ⟨k * g.x, k * g.y, k * g.z⟩ := by
  cases k with
  | ofNat n =>
    change g ^ (n : ℤ) = ⟨(n : ℤ) * g.x, (n : ℤ) * g.y, (n : ℤ) * g.z⟩
    rw [zpow_natCast, HeisenbergGroup.pow_eq, hxy, nsmul_zero, add_zero]
    simp
  | negSucc n =>
    rw [zpow_negSucc, HeisenbergGroup.pow_eq, hxy, nsmul_zero, add_zero]
    ext <;> simp only [Int.nsmul_eq_mul, Nat.cast_add, Nat.cast_one, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, HeisenbergGroup.inv_z, Int.negSucc_eq, neg_add_rev, Int.reduceNeg]
    · ring
    · ring
    · rw [show (↑n + 1) * g.x * ((↑n + 1) * g.y) = (↑n + 1) ^ 2 * (g.x * g.y) by ring,
        hxy, mul_zero, add_zero]
      ring

theorem heisX_zpow (a : ℤ) : heisX ^ a = ⟨a, 0, 0⟩ := by
  simpa using heis_zpow_of_coord heisX (by decide) a

theorem heisY_zpow (b : ℤ) : heisY ^ b = ⟨0, b, 0⟩ := by
  simpa using heis_zpow_of_coord heisY (by decide) b

theorem heisZ_zpow (c : ℤ) : heisZ ^ c = ⟨0, 0, c⟩ := by
  simpa using heis_zpow_of_coord heisZ (by decide) c

theorem heisY_zpow_mul_heisZ_zpow_mul_heisX_zpow (b c a : ℤ) :
    heisY ^ b * heisZ ^ c * heisX ^ a = ⟨a, b, c⟩ := by
  rw [heisY_zpow, heisZ_zpow, heisX_zpow]; ext <;> simp

/-- Every `h : TauCeti.HeisenbergGroup ℤ` has normal form `heisY ^ h.y * heisZ ^ h.z * heisX ^ h.x`.
-/
theorem heis_eq_ypow_zpow_xpow (h : HeisenbergGroup ℤ) :
    h = heisY ^ h.y * heisZ ^ h.z * heisX ^ h.x :=
  (heisY_zpow_mul_heisZ_zpow_mul_heisX_zpow h.y h.z h.x).symm

theorem heis_existsUnique_ypow_zpow_xpow (h : HeisenbergGroup ℤ) :
    ∃! p : ℤ × ℤ × ℤ, h = heisY ^ p.1 * heisZ ^ p.2.1 * heisX ^ p.2.2 := by
  refine ⟨(h.y, h.z, h.x), heis_eq_ypow_zpow_xpow h, fun ⟨b, c, a⟩ hp ↦ ?_⟩
  dsimp only at hp
  rw [heisY_zpow_mul_heisZ_zpow_mul_heisX_zpow] at hp
  exact Prod.ext (congrArg HeisenbergGroup.y hp).symm
    (Prod.ext (congrArg HeisenbergGroup.z hp).symm (congrArg HeisenbergGroup.x hp).symm)

theorem heis_eq_xpow_zpow_ypow (h : HeisenbergGroup ℤ) :
    h = heisX ^ h.x * heisZ ^ (h.z - h.x * h.y) * heisY ^ h.y := by
  rw [heisX_zpow, heisZ_zpow, heisY_zpow]; ext <;> simp

/-- `TauCeti.HeisenbergGroup ℤ` is finitely generated (generated by `{heisX, heisY}`). -/
theorem group_fg_heisenbergInt : Group.FG (HeisenbergGroup ℤ) := by
  refine Group.fg_iff.mpr ⟨{heisX, heisY}, eq_top_iff.mpr fun h _ ↦ ?_, by simp⟩
  let H := Subgroup.closure ({heisX, heisY} : Set (HeisenbergGroup ℤ))
  have hx : heisX ∈ H := Subgroup.subset_closure (by simp)
  have hy : heisY ∈ H := Subgroup.subset_closure (by simp)
  have hz : heisZ ∈ H := by
    rw [heisZ_eq_commutator]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  rw [heis_eq_ypow_zpow_xpow h]
  exact H.mul_mem (H.mul_mem (H.zpow_mem hy h.y) (H.zpow_mem hz h.z)) (H.zpow_mem hx h.x)

/-- `TauCeti.HeisenbergGroup ℤ` is nilpotent (`Group.IsNilpotent`). -/
theorem group_isNilpotent_heisenbergInt : Group.IsNilpotent (HeisenbergGroup ℤ) :=
  Subgroup.isNilpotent_of_ker_le_center HeisenbergGroup.projXY
    (HeisenbergGroup.ker_projXY.le.trans HeisenbergGroup.zAxis_le_center)

/-- Extracting the `z`-exponent `c` from `y^b z^c x^a` (`h ↦ h.z`) is not a group homomorphism. -/
theorem heisenberg_z_not_hom :
    ¬ ∃ f : HeisenbergGroup ℤ →* Multiplicative ℤ,
      ∀ h : HeisenbergGroup ℤ, f h = Multiplicative.ofAdd h.z := by
  rintro ⟨f, hf⟩
  have hm := congrArg Multiplicative.toAdd (map_mul f heisX heisY)
  rw [hf (heisX * heisY), hf heisX, hf heisY, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
    HeisenbergGroup.mul_z, heisX_z, heisY_z, heisX_x, heisY_y] at hm
  exact (by decide : (1 : ℤ) ≠ 0) hm

/-- Extracting `h.z - h.x * h.y` (the `z`-exponent in `x^a z^c y^b`) is not a group homomorphism.
-/
theorem heisenberg_z_sub_xy_not_hom :
    ¬ ∃ f : HeisenbergGroup ℤ →* Multiplicative ℤ,
      ∀ h : HeisenbergGroup ℤ, f h = Multiplicative.ofAdd (h.z - h.x * h.y) := by
  rintro ⟨f, hf⟩
  have hm := congrArg Multiplicative.toAdd (map_mul f heisY heisX)
  rw [hf (heisY * heisX), hf heisY, hf heisX, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
    HeisenbergGroup.mul_z, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, heisY_x, heisY_y,
    heisY_z, heisX_x, heisX_y, heisX_z] at hm
  exact (by decide : (-1 : ℤ) ≠ 0) hm

/-- Neither `h ↦ ofAdd h.z` nor `h ↦ ofAdd (h.z - h.x * h.y)` is a group homomorphism on
`TauCeti.HeisenbergGroup ℤ`. -/
theorem heisenberg_c_coord_not_hom :
    (¬ ∃ f : HeisenbergGroup ℤ →* Multiplicative ℤ,
        ∀ h : HeisenbergGroup ℤ, f h = Multiplicative.ofAdd h.z) ∧
      (¬ ∃ f : HeisenbergGroup ℤ →* Multiplicative ℤ,
        ∀ h : HeisenbergGroup ℤ, f h = Multiplicative.ofAdd (h.z - h.x * h.y)) :=
  ⟨heisenberg_z_not_hom, heisenberg_z_sub_xy_not_hom⟩

/-- Over any nontrivial `K`, `MonoidAlgebra.gradeBy K (·.z)` fails `SetLike.GradedMul`. -/
theorem heisenberg_gradeBy_z_not_gradedMul (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ SetLike.GradedMul (MonoidAlgebra.gradeBy K (fun h : HeisenbergGroup ℤ ↦ h.z)) := by
  intro hgrad
  have hx : single heisX (1 : K) ∈
      MonoidAlgebra.gradeBy K (fun h : HeisenbergGroup ℤ ↦ h.z) 0 :=
    MonoidAlgebra.single_mem_gradeBy_of_eq rfl 1
  have hy : single heisY (1 : K) ∈
      MonoidAlgebra.gradeBy K (fun h : HeisenbergGroup ℤ ↦ h.z) 0 :=
    MonoidAlgebra.single_mem_gradeBy_of_eq rfl 1
  have hmul := hgrad.mul_mem hx hy
  rw [single_mul_single, one_mul, MonoidAlgebra.mem_gradeBy_iff] at hmul
  have hz1 := hmul (heisX * heisY) (by simp)
  rw [HeisenbergGroup.mul_z, heisX_z, heisY_z, heisX_x, heisY_y] at hz1
  exact (by decide : (1 : ℤ) ≠ 0) hz1

/-- Over any nontrivial `K`, `MonoidAlgebra.gradeBy K (fun h ↦ h.z - h.x * h.y)` also fails
`SetLike.GradedMul`. -/
theorem heisenberg_gradeBy_z_sub_xy_not_gradedMul (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ SetLike.GradedMul
      (MonoidAlgebra.gradeBy K (fun h : HeisenbergGroup ℤ ↦ h.z - h.x * h.y)) := by
  intro hgrad
  have hy : single heisY (1 : K) ∈
      MonoidAlgebra.gradeBy K (fun h : HeisenbergGroup ℤ ↦ h.z - h.x * h.y) 0 :=
    MonoidAlgebra.single_mem_gradeBy_of_eq (by decide) 1
  have hx : single heisX (1 : K) ∈
      MonoidAlgebra.gradeBy K (fun h : HeisenbergGroup ℤ ↦ h.z - h.x * h.y) 0 :=
    MonoidAlgebra.single_mem_gradeBy_of_eq (by decide) 1
  have hmul := hgrad.mul_mem hy hx
  rw [single_mul_single, one_mul, MonoidAlgebra.mem_gradeBy_iff] at hmul
  have hz1 := hmul (heisY * heisX) (by simp)
  rw [HeisenbergGroup.mul_z, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, heisY_x, heisY_y,
    heisY_z, heisX_x, heisX_y, heisX_z] at hz1
  exact (by decide : (-1 : ℤ) ≠ 0) hz1

/-- The center of `TauCeti.HeisenbergGroup ℤ` equals `TauCeti.HeisenbergGroup.zAxis`. -/
theorem center_heisenbergInt_eq_zAxis :
    Subgroup.center (HeisenbergGroup ℤ) = HeisenbergGroup.zAxis := by
  refine le_antisymm (fun w hw ↦ ?_) HeisenbergGroup.zAxis_le_center
  rw [HeisenbergGroup.mem_zAxis_iff]
  have hwx := congrArg HeisenbergGroup.z (Subgroup.mem_center_iff.mp hw heisX)
  have hwy := congrArg HeisenbergGroup.z (Subgroup.mem_center_iff.mp hw heisY)
  simp only [HeisenbergGroup.mul_z, heisX_x, heisX_y, heisX_z, heisY_x, heisY_y, heisY_z,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at hwx hwy
  exact ⟨by omega, by omega⟩

/-- **Universal central-degree obstruction**: every homomorphism
`deg : TauCeti.HeisenbergGroup ℤ →* Multiplicative ℤ` vanishes on `Subgroup.center`. -/
theorem heisenberg_degVal_center_eq_zero (deg : HeisenbergGroup ℤ →* Multiplicative ℤ)
    {w : HeisenbergGroup ℤ} (hw : w ∈ Subgroup.center (HeisenbergGroup ℤ)) :
    degVal deg w = 0 := by
  obtain ⟨hwx, hwy⟩ := HeisenbergGroup.mem_zAxis_iff.mp (center_heisenbergInt_eq_zAxis ▸ hw)
  have hpow : w = heisZ ^ w.z := by rw [heisZ_zpow]; exact HeisenbergGroup.ext hwx hwy rfl
  have hdz : deg heisZ = 1 := by rw [heisZ_eq_commutator]; simp
  rw [hpow, degVal_def, map_zpow, hdz, one_zpow, toAdd_one]

/-- No homomorphism `deg : TauCeti.HeisenbergGroup ℤ →* Multiplicative ℤ` can assign degree `1`
to any central element of `TauCeti.HeisenbergGroup ℤ`. -/
theorem heisenberg_no_central_deg_one :
    ¬ ∃ (deg : HeisenbergGroup ℤ →* Multiplicative ℤ) (w : HeisenbergGroup ℤ),
      w ∈ Subgroup.center (HeisenbergGroup ℤ) ∧ degVal deg w = 1 := by
  rintro ⟨deg, w, hw, hdeg⟩
  rw [heisenberg_degVal_center_eq_zero deg hw] at hdeg
  exact (by decide : (0 : ℤ) ≠ 1) hdeg

/-- For any `deg : TauCeti.HeisenbergGroup ℤ →* Multiplicative ℤ` taking an odd value and any
central `w`, `centralDerivation K (oddDegChar K deg) w` fails `TauCeti.IsDGAlgebra`. -/
theorem heisenberg_centralDerivation_not_isDGAlgebra (K : Type*) [CommRing K] [Nontrivial K]
    (deg : HeisenbergGroup ℤ →* Multiplicative ℤ) (hodd : ∃ g, Odd (degVal deg g))
    {w : HeisenbergGroup ℤ} (hw : w ∈ Subgroup.center (HeisenbergGroup ℤ)) :
    ¬ TauCeti.IsDGAlgebra (gradeByDeg K deg) (centralDerivation K (oddDegChar K deg) w) := by
  intro hdg
  obtain ⟨g, hg⟩ := hodd
  have hsq := hdg.sq_zero (single g (1 : K))
  have hgw : Odd (degVal deg (g * w)) := by
    rw [degVal_mul, heisenberg_degVal_center_eq_zero deg hw, add_zero]; exact hg
  rw [centralDerivation_sq_single, oddDegChar_of_odd hg, oddDegChar_of_odd hgw, one_mul] at hsq
  have hcoeff := congrArg (fun x ↦ x.coeff (g * w * w)) hsq
  rw [coeff_single, Finsupp.single_eq_same, coeff_zero, Finsupp.zero_apply] at hcoeff
  exact one_ne_zero hcoeff

/-! #### Joint non-vacuity on `TauCeti.HeisenbergGroup ℤ × Multiplicative ℤ` -/

/-- Central extension `H₃ × ℤ` (`TauCeti.HeisenbergGroup ℤ × Multiplicative ℤ`). -/
abbrev HeisExtZ := HeisenbergGroup ℤ × Multiplicative ℤ

theorem heisExtZ_nonabelian : ∃ a b : HeisExtZ, a * b ≠ b * a := by
  refine ⟨(heisX, 1), (heisY, 1), fun h ↦ ?_⟩
  have hz := congrArg (fun p : HeisExtZ ↦ p.1.z) h
  rw [Prod.fst_mul, Prod.fst_mul, HeisenbergGroup.mul_z, HeisenbergGroup.mul_z,
    heisX_z, heisY_z, heisX_x, heisY_y, heisY_x, heisX_y] at hz
  exact (by decide : (1 : ℤ) ≠ 0) hz

theorem group_fg_heisExtZ : Group.FG HeisExtZ := by
  let g1 : HeisExtZ := (heisX, 1)
  let g2 : HeisExtZ := (heisY, 1)
  let g3 : HeisExtZ := (1, Multiplicative.ofAdd 1)
  refine Group.fg_iff.mpr ⟨{g1, g2, g3}, eq_top_iff.mpr fun p _ ↦ ?_, by simp⟩
  let H := Subgroup.closure ({g1, g2, g3} : Set HeisExtZ)
  have hg1 : g1 ∈ H := Subgroup.subset_closure (by simp)
  have hg2 : g2 ∈ H := Subgroup.subset_closure (by simp)
  have hg3 : g3 ∈ H := Subgroup.subset_closure (by simp)
  have hz : (heisZ, (1 : Multiplicative ℤ)) ∈ H := by
    rw [show (heisZ, (1 : Multiplicative ℤ)) = g1 * g2 * g1⁻¹ * g2⁻¹ from
      Prod.ext heisZ_eq_commutator (by simp [g1, g2])]
    exact H.mul_mem (H.mul_mem (H.mul_mem hg1 hg2) (H.inv_mem hg1)) (H.inv_mem hg2)
  have hp1 : (p.1, (1 : Multiplicative ℤ)) ∈ H := by
    rw [show (p.1, (1 : Multiplicative ℤ)) =
        g2 ^ p.1.y * (heisZ, (1 : Multiplicative ℤ)) ^ p.1.z * g1 ^ p.1.x from
      Prod.ext (heis_eq_ypow_zpow_xpow p.1) (by simp [g1, g2])]
    exact H.mul_mem (H.mul_mem (H.zpow_mem hg2 _) (H.zpow_mem hz _)) (H.zpow_mem hg1 _)
  have hp2 : ((1 : HeisenbergGroup ℤ), p.2) ∈ H := by
    rw [show ((1 : HeisenbergGroup ℤ), p.2) = g3 ^ Multiplicative.toAdd p.2 from
      Prod.ext (by simp [g3]) (by
        change p.2 = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd p.2
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])]
    exact H.zpow_mem hg3 _
  rw [show p = (p.1, (1 : Multiplicative ℤ)) * ((1 : HeisenbergGroup ℤ), p.2) from
    Prod.ext (mul_one p.1).symm (one_mul p.2).symm]
  exact H.mul_mem hp1 hp2

theorem group_isNilpotent_heisExtZ : Group.IsNilpotent HeisExtZ := by
  have : Group.IsNilpotent (HeisenbergGroup ℤ) := group_isNilpotent_heisenbergInt
  infer_instance

theorem nilpotencyClass_heisExtZ_eq_two :
    let _ : Group.IsNilpotent HeisExtZ := group_isNilpotent_heisExtZ
    Group.nilpotencyClass HeisExtZ = 2 := by
  have _ : Group.IsNilpotent (HeisenbergGroup ℤ) := group_isNilpotent_heisenbergInt
  have hle_proj : Group.nilpotencyClass (Multiplicative (ℤ × ℤ)) ≤ 1 :=
    CommGroup.nilpotencyClass_le_one
  have hle : Group.nilpotencyClass (HeisenbergGroup ℤ) ≤ 2 :=
    (Group.nilpotencyClass_le_of_ker_le_center HeisenbergGroup.projXY
      (HeisenbergGroup.ker_projXY.le.trans HeisenbergGroup.zAxis_le_center)).trans
      (Nat.add_le_add_right hle_proj 1)
  have hgt : 1 < Group.nilpotencyClass (HeisenbergGroup ℤ) := by
    by_contra! h1
    have hcomm := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp h1
    have hz := congrArg HeisenbergGroup.z (hcomm.is_comm.comm heisX heisY)
    rw [HeisenbergGroup.mul_z, HeisenbergGroup.mul_z, heisX_z, heisY_z, heisX_x, heisY_y,
      heisY_x, heisX_y] at hz
    exact (by decide : (1 : ℤ) ≠ 0) hz
  rw [Group.nilpotencyClass_prod, show Group.nilpotencyClass (HeisenbergGroup ℤ) = 2 by omega]
  have hZ : Group.nilpotencyClass (Multiplicative ℤ) ≤ 1 := CommGroup.nilpotencyClass_le_one
  omega

/-- **Joint non-vacuity check on `TauCeti.HeisenbergGroup ℤ × Multiplicative ℤ`**: over any
nontrivial commutative ring `K`, `HeisExtZ` is non-abelian, finitely generated, and nilpotent of
class `2`, and with `deg := MonoidHom.snd`, `z := (1, Multiplicative.ofAdd 1)`,
`d := centralDerivation K (oddDegChar K deg) z`, and `φ (h, k) := (heisX * h * heisX⁻¹, k)`,
the DG-algebra character, intertwining, automorphism-pullback, and central-derivation criteria hold
jointly and nontrivially. -/
theorem heisExtZ_joint_nonvacuity (K : Type*) [CommRing K] [Nontrivial K] :
    let deg : HeisExtZ →* Multiplicative ℤ := MonoidHom.snd (HeisenbergGroup ℤ) (Multiplicative ℤ)
    let N : Subgroup HeisExtZ := deg.ker
    let z : HeisExtZ := (1, Multiplicative.ofAdd 1)
    let d := centralDerivation K (oddDegChar K deg) z
    let d_inn := innerPaperDerivation K deg (pos z)
    (∃ a b : HeisExtZ, a * b ≠ b * a) ∧ Group.FG HeisExtZ ∧ Group.IsNilpotent HeisExtZ ∧
      N.Normal ∧ Nonempty (HeisExtZ ⧸ N ≃* Multiplicative ℤ) ∧
      z ∈ Subgroup.center HeisExtZ ∧ degVal deg z = 1 ∧ Function.Surjective deg ∧
      IsGradedGroupCharacter deg (oddDegChar K deg) ∧
      (∀ g : HeisExtZ, oddDegChar K deg g * oddDegChar K deg (g * z) = 0) ∧
      TauCeti.IsDGAlgebra (gradeByDeg K deg) d ∧
      (∃ hd : IsPaperGradedDerivation K deg d,
        IsZeroCharConvolution (charOfDerivation ⟨d, hd⟩) ∧
          IsSupportedOnDegSubgroupoid 1 (charOfDerivation ⟨d, hd⟩)) ∧
      d ≠ 0 ∧ TauCeti.IsDGAlgebra (gradeByDeg K deg) d_inn ∧
      (∃ φ : HeisExtZ ≃* HeisExtZ, φ ≠ MulEquiv.refl _ ∧ (∀ g, deg (φ g) = deg g) ∧
        ∃ hdg : TauCeti.IsDGAlgebra (gradeByDeg K deg) d,
          ∃ e : TauCeti.DGAlgEquiv hdg hdg,
            e.toAlgEquiv = MonoidAlgebra.domCongr K K φ) := by
  classical
  intro deg N z d d_inn
  have hz : z ∈ Subgroup.center HeisExtZ := Subgroup.mem_center_iff.mpr fun g ↦ by
    ext <;> simp [z, mul_comm]
  have hdeg_z : degVal deg z = 1 := rfl
  have htau := isGradedGroupCharacter_oddDegChar K deg
  have hprod := oddDegChar_mul_succ_eq_zero K hdeg_z
  have hdg : TauCeti.IsDGAlgebra (gradeByDeg K deg) d :=
    (isDGAlgebra_centralDerivation_iff htau hz hdeg_z).mpr hprod
  have hd_der : IsPaperGradedDerivation K deg d :=
    isPaperGradedDerivation_centralDerivation htau hz
  have hconv := (isDGAlgebra_iff_charOfDerivation ⟨d, hd_der⟩).mp hdg
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun L ↦ (L (single z (1 : K))).coeff (z * z)) h0
    rw [centralDerivation_single_one, oddDegChar_of_odd (by rw [hdeg_z]; exact odd_one),
      coeff_single, Finsupp.single_eq_same, LinearMap.zero_apply, coeff_zero,
      Finsupp.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  let φ : HeisExtZ ≃* HeisExtZ :=
    { toFun := fun p ↦ (heisX * p.1 * heisX⁻¹, p.2)
      invFun := fun p ↦ (heisX⁻¹ * p.1 * heisX, p.2)
      left_inv := fun p ↦ Prod.ext (by simp [mul_assoc]) rfl
      right_inv := fun p ↦ Prod.ext (by simp [mul_assoc]) rfl
      map_mul' := fun p q ↦ Prod.ext (by simp [mul_assoc]) rfl }
  have hφ_ne : φ ≠ MulEquiv.refl _ := fun h ↦ by
    have hy := congrArg (fun ψ : HeisExtZ ≃* HeisExtZ ↦ (ψ (heisY, 1)).1.z) h
    have hl : (φ (heisY, 1)).1.z = 1 := by simp [φ, HeisenbergGroup.mul_z]
    rw [hl, show ((MulEquiv.refl HeisExtZ) (heisY, 1)).1.z = 0 from rfl] at hy
    exact (by decide : (1 : ℤ) ≠ 0) hy
  have hφ_deg : ∀ g, deg (φ g) = deg g := fun _ ↦ rfl
  have hφ_lift : ∃ e : TauCeti.DGAlgEquiv hdg hdg,
      e.toAlgEquiv = MonoidAlgebra.domCongr K K φ := by
    refine (domCongr_lifts_to_dgAlgEquiv_iff hdg hdg φ hφ_deg).mpr fun h g ↦ ?_
    rw [charOfDerivation_evalPair_pos, charOfDerivation_evalPair_pos, coe_dgPaperDerivation,
      centralDerivation_single_one, centralDerivation_single_one, coeff_single, coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have hdeg_eq : degVal deg (φ g) = degVal deg g := by rw [degVal_def, hφ_deg, ← degVal_def]
    have htau_eq : oddDegChar K deg (φ g) = oddDegChar K deg g := by
      rcases Int.even_or_odd (degVal deg g) with hg | hg
      · rw [oddDegChar_of_even (hdeg_eq ▸ hg), oddDegChar_of_even hg]
      · rw [oddDegChar_of_odd (hdeg_eq ▸ hg), oddDegChar_of_odd hg]
    have hiff : g * z = h ↔ φ g * z = φ h := by
      rw [← show φ z = z from Prod.ext (by simp [φ, z]) rfl, ← map_mul φ g z]
      exact φ.injective.eq_iff.symm
    by_cases hgz : g * z = h
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hgz).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mp hgz)).elim, htau_eq]
    · rw [ite_eq_right_iff.mpr fun heq ↦ (hgz heq).elim,
        ite_eq_right_iff.mpr fun heq ↦ (hgz (hiff.mpr heq)).elim]
  exact ⟨heisExtZ_nonabelian, group_fg_heisExtZ, group_isNilpotent_heisExtZ, inferInstance,
    ⟨QuotientGroup.quotientKerEquivOfSurjective deg Prod.snd_surjective⟩, hz, hdeg_z,
    Prod.snd_surjective, htau, hprod, hdg, ⟨hd_der, hconv⟩, hd_ne,
    isDGAlgebra_innerPaperDerivation_of_mem_center hz hdeg_z, ⟨φ, hφ_ne, hφ_deg, hdg, hφ_lift⟩⟩

/-- Specialization of `heisExtZ_joint_nonvacuity` over `ℂ`, including `innerPaperDerivation ≠ 0`.
-/
theorem heisExtZ_joint_nonvacuity_complex :
    let deg : HeisExtZ →* Multiplicative ℤ := MonoidHom.snd (HeisenbergGroup ℤ) (Multiplicative ℤ)
    let z : HeisExtZ := (1, Multiplicative.ofAdd 1)
    TauCeti.IsDGAlgebra (gradeByDeg ℂ deg) (centralDerivation ℂ (oddDegChar ℂ deg) z) ∧
      centralDerivation ℂ (oddDegChar ℂ deg) z ≠ 0 ∧
      TauCeti.IsDGAlgebra (gradeByDeg ℂ deg) (innerPaperDerivation ℂ deg (pos z)) ∧
      innerPaperDerivation ℂ deg (pos z) ≠ 0 := by
  intro deg z
  have hmain := heisExtZ_joint_nonvacuity ℂ
  exact ⟨hmain.2.2.2.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    innerPaperDerivation_pos_ne_zero_of_two_ne_zero rfl two_ne_zero⟩

end Corollary33

end Papers.arxiv_2503_21784
