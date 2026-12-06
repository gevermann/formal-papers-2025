module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151v1,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Elliptic Quadrics `Q^-(5, q)` in `PG(5, q)` as Strongly Regular Graphs

Characteristic-uniform construction of the elliptic quadric `Q^-(5, q)` over every finite field
`F` (including characteristic `2`), proving existence of anisotropic binary quadratic forms,
nondegeneracy of the bilinear polarization, nonexistence of `3`-dimensional totally singular
subspaces, and the strongly regular graph parameters
`((q^3 + 1)(q + 1), q(q^2 + 1); q - 1, q^2 + 1)`
used by Haemers' rank-vs-Hoffman separation family in Abiad–Dalfó–Fiol (`arXiv:2510.16151v1`, §4).
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Papers.arxiv_2510_16151

/-! ### 1. Anisotropic Binary Forms, Quadric Form, and Bilinear Polarization -/

section QuadricSetup

/-- Over every finite field `F`, there exists an anisotropic binary quadratic form
`x^2 + α x y + β y^2`. -/
theorem exists_anisotropic_binary_quad (F : Type*) [Field F] [Finite F] :
    ∃ α β : F, ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let f : F × F → F × F := fun p ↦ (-(p.1 + p.2), p.1 * p.2)
  let wt : F × F → ℕ := fun p ↦ if p.1 = p.2 then 2 else 1
  have hwt_sum : ∑ p : F × F, wt p = Fintype.card F ^ 2 + Fintype.card F := by
    simp only [wt, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    have hdiag : (Finset.univ.filter fun p : F × F ↦ p.1 = p.2).card = Fintype.card F := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ Prod.ext hab ?_) (fun x _ ↦ ⟨(x, x), by simp, rfl⟩)
      rw [← (Finset.mem_filter.mp ha).2, ← (Finset.mem_filter.mp hb).2, hab]
    have hoff : (Finset.univ.filter fun p : F × F ↦ ¬ p.1 = p.2).card +
        (Finset.univ.filter fun p : F × F ↦ p.1 = p.2).card = Fintype.card (F × F) := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hprod : Fintype.card (F × F) = Fintype.card F ^ 2 := by
      rw [Fintype.card_prod, sq]
    omega
  have hfib : ∀ w ∈ (Finset.univ.image f),
      2 ≤ ∑ p ∈ Finset.univ.filter (fun p : F × F ↦ f p = w), wt p := by
    intro w hw
    obtain ⟨⟨r, s⟩, _, hrs⟩ := Finset.mem_image.mp hw
    by_cases hrs_eq : r = s
    · subst hrs_eq
      have hmem : (r, r) ∈ Finset.univ.filter (fun p : F × F ↦ f p = w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩
      have hle := Finset.single_le_sum (f := wt) (fun _ _ ↦ Nat.zero_le _) hmem
      simpa [wt] using hle
    · have h1 : (r, s) ∈ Finset.univ.filter (fun p : F × F ↦ f p = w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩
      have h2 : (s, r) ∈ Finset.univ.filter (fun p : F × F ↦ f p = w) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [f, add_comm, mul_comm] using hrs
      have hne : (r, s) ≠ (s, r) := fun h ↦ hrs_eq (congrArg Prod.fst h)
      have hpair := Finset.sum_le_sum_of_subset (f := wt)
        (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
      rw [Finset.sum_pair hne] at hpair
      have hwt1 : 1 ≤ wt (r, s) := by dsimp [wt]; simp [hrs_eq]
      have hwt2 : 1 ≤ wt (s, r) := by dsimp [wt]; simp [Ne.symm hrs_eq]
      omega
  have him_le : 2 * (Finset.univ.image f).card ≤ Fintype.card F ^ 2 + Fintype.card F := by
    calc 2 * (Finset.univ.image f).card
      _ = ∑ _w ∈ Finset.univ.image f, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Finset.univ.image f,
            ∑ p ∈ Finset.univ.filter (fun p : F × F ↦ f p = w), wt p := Finset.sum_le_sum hfib
      _ = ∑ p : F × F, wt p :=
            Finset.sum_fiberwise_of_maps_to
              (fun _ _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ _)) _
      _ = Fintype.card F ^ 2 + Fintype.card F := hwt_sum
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlt_card : (Finset.univ.image f).card < Fintype.card (F × F) := by
    rw [Fintype.card_prod, ← sq]
    nlinarith
  obtain ⟨⟨α, β⟩, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using hlt_card : (Finset.univ.image f).card < (Finset.univ : Finset (F × F)).card)
  refine ⟨α, β, fun x y hxy ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] at hxy
    exact ⟨hxy, rfl⟩
  · exfalso
    apply hnot
    refine Finset.mem_image.mpr ⟨(x / y, -α - x / y), Finset.mem_univ _, ?_⟩
    have hr : (x / y) ^ 2 + α * (x / y) + β = 0 := by
      have hdiv :
          ((x / y) ^ 2 + α * (x / y) + β) * y ^ 2 = x ^ 2 + α * x * y + β * y ^ 2 := by
        field_simp [hy]
      rw [hxy] at hdiv
      exact (mul_eq_zero.mp hdiv).resolve_right (pow_ne_zero 2 hy)
    have hβ : β = -((x / y) ^ 2 + α * (x / y)) := eq_neg_of_add_eq_zero_right hr
    ext <;> dsimp [f]
    · ring
    · rw [hβ]; ring

/-- Elliptic quadric form `Q(x) = x_0 x_1 + x_2 x_3 + x_4^2 + α x_4 x_5 + β x_5^2` on `F^6`. -/
@[nolint defsWithUnderscore]
def ellipticQuadricForm {F : Type*} [Ring F] (α β : F) (x : Fin 6 → F) : F :=
  x 0 * x 1 + x 2 * x 3 + x 4 ^ 2 + α * x 4 * x 5 + β * x 5 ^ 2

/-- Associated symmetric bilinear polarization `B(x, y) = Q(x + y) - Q(x) - Q(y)`. -/
@[nolint defsWithUnderscore]
def ellipticQuadricBilin {F : Type*} [Ring F] (α β : F) (x y : Fin 6 → F) : F :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + 2 * x 4 * y 4 +
    α * (x 4 * y 5 + x 5 * y 4) + 2 * β * x 5 * y 5

private lemma ellipticQuadricForm_smul {F : Type*} [CommRing F] (α β c : F) (x : Fin 6 → F) :
    ellipticQuadricForm α β (c • x) = c ^ 2 * ellipticQuadricForm α β x := by
  simp only [ellipticQuadricForm, Pi.smul_apply, smul_eq_mul]
  ring

private lemma ellipticQuadricForm_add {F : Type*} [CommRing F] (α β : F) (x y : Fin 6 → F) :
    ellipticQuadricForm α β (x + y) =
      ellipticQuadricForm α β x + ellipticQuadricBilin α β x y + ellipticQuadricForm α β y := by
  simp only [ellipticQuadricForm, ellipticQuadricBilin, Pi.add_apply]
  ring

private lemma ellipticQuadricBilin_smul_left {F : Type*} [CommRing F] (α β c : F)
    (x y : Fin 6 → F) :
    ellipticQuadricBilin α β (c • x) y = c * ellipticQuadricBilin α β x y := by
  simp only [ellipticQuadricBilin, Pi.smul_apply, smul_eq_mul]
  ring

private lemma ellipticQuadricBilin_smul_right {F : Type*} [CommRing F] (α β c : F)
    (x y : Fin 6 → F) :
    ellipticQuadricBilin α β x (c • y) = c * ellipticQuadricBilin α β x y := by
  simp only [ellipticQuadricBilin, Pi.smul_apply, smul_eq_mul]
  ring

private lemma ellipticQuadricBilin_add_right {F : Type*} [CommRing F] (α β : F)
    (x y z : Fin 6 → F) :
    ellipticQuadricBilin α β x (y + z) =
      ellipticQuadricBilin α β x y + ellipticQuadricBilin α β x z := by
  simp only [ellipticQuadricBilin, Pi.add_apply]
  ring

private lemma ellipticQuadricBilin_sub_right {F : Type*} [CommRing F] (α β : F)
    (x y z : Fin 6 → F) :
    ellipticQuadricBilin α β x (y - z) =
      ellipticQuadricBilin α β x y - ellipticQuadricBilin α β x z := by
  simp only [ellipticQuadricBilin, Pi.sub_apply]
  ring

private lemma ellipticQuadricBilin_symm {F : Type*} [CommRing F] (α β : F) (x y : Fin 6 → F) :
    ellipticQuadricBilin α β x y = ellipticQuadricBilin α β y x := by
  simp only [ellipticQuadricBilin]
  ring

private lemma ellipticQuadricBilin_add_left {F : Type*} [CommRing F] (α β : F)
    (x y z : Fin 6 → F) :
    ellipticQuadricBilin α β (x + y) z =
      ellipticQuadricBilin α β x z + ellipticQuadricBilin α β y z := by
  rw [ellipticQuadricBilin_symm, ellipticQuadricBilin_add_right,
    ellipticQuadricBilin_symm α β x z, ellipticQuadricBilin_symm α β y z]

private lemma ellipticQuadricBilin_self {F : Type*} [CommRing F] (α β : F) (x : Fin 6 → F) :
    ellipticQuadricBilin α β x x = 2 * ellipticQuadricForm α β x := by
  simp only [ellipticQuadricBilin, ellipticQuadricForm]
  ring

/-- Projective points of the elliptic quadric `Q^-(5, q)` in `ℙ F (Fin 6 → F)`. -/
@[nolint defsWithUnderscore]
def QuadricPoint (F : Type*) [Field F] (α β : F) : Type _ :=
  { p : ℙ F (Fin 6 → F) // ellipticQuadricForm α β p.rep = 0 }

@[nolint defsWithUnderscore]
noncomputable instance (F : Type*) [Field F] [Fintype F] (α β : F) :
    Fintype (QuadricPoint F α β) :=
  let _ : Finite (QuadricPoint F α β) := by unfold QuadricPoint; exact Subtype.finite
  Fintype.ofFinite (QuadricPoint F α β)

/-- Collinearity graph on `QuadricPoint F α β`: distinct singular points are adjacent iff they
are orthogonal under `ellipticQuadricBilin α β`. -/
@[nolint defsWithUnderscore]
noncomputable def ellipticQuadricGraph (F : Type*) [Field F] (α β : F) :
    SimpleGraph (QuadricPoint F α β) where
  Adj p q := p ≠ q ∧ ellipticQuadricBilin α β p.1.rep q.1.rep = 0
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [ellipticQuadricBilin_symm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

end QuadricSetup

/-! ### 2. Counting, Hyperbolic Decomposition, and No `3`-Plane Lemma -/

section QuadricCounting

private lemma card_projSubtype_mul_units_eq {F : Type*} [Field F] [Fintype F]
    {S : (Fin 6 → F) → Prop}
    [Fintype { p : ℙ F (Fin 6 → F) // S p.rep }]
    [Fintype { v : Fin 6 → F // v ≠ 0 ∧ S v }]
    (hS : ∀ (c : Fˣ) (v : Fin 6 → F), S (c • v) ↔ S v) :
    Fintype.card { p : ℙ F (Fin 6 → F) // S p.rep } * (Fintype.card F - 1) =
      Fintype.card { v : Fin 6 → F // v ≠ 0 ∧ S v } := by
  classical
  let f : { p : ℙ F (Fin 6 → F) // S p.rep } × Fˣ → { v : Fin 6 → F // v ≠ 0 ∧ S v } :=
    fun ⟨p, c⟩ ↦ ⟨(c : F) • p.1.rep, smul_ne_zero c.ne_zero p.1.rep_ne_zero,
      (hS c p.1.rep).mpr p.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ heq
    have hv : (c₁ : F) • p₁.1.rep = (c₂ : F) • p₂.1.rep := congrArg Subtype.val heq
    have hp1 : p₁.1 = p₂.1 := by
      have hmk : Projectivization.mk F ((c₁ : F) • p₁.1.rep)
          (smul_ne_zero c₁.ne_zero p₁.1.rep_ne_zero) =
          Projectivization.mk F ((c₂ : F) • p₂.1.rep)
            (smul_ne_zero c₂.ne_zero p₂.1.rep_ne_zero) := by
        congr 1
      have hm1 : Projectivization.mk F ((c₁ : F) • p₁.1.rep)
          (smul_ne_zero c₁.ne_zero p₁.1.rep_ne_zero) = p₁.1 := by
        calc Projectivization.mk F ((c₁ : F) • p₁.1.rep)
              (smul_ne_zero c₁.ne_zero p₁.1.rep_ne_zero)
          _ = Projectivization.mk F p₁.1.rep p₁.1.rep_ne_zero :=
              (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c₁, Units.smul_def c₁ _⟩
          _ = p₁.1 := p₁.1.mk_rep
      have hm2 : Projectivization.mk F ((c₂ : F) • p₂.1.rep)
          (smul_ne_zero c₂.ne_zero p₂.1.rep_ne_zero) = p₂.1 := by
        calc Projectivization.mk F ((c₂ : F) • p₂.1.rep)
              (smul_ne_zero c₂.ne_zero p₂.1.rep_ne_zero)
          _ = Projectivization.mk F p₂.1.rep p₂.1.rep_ne_zero :=
              (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c₂, Units.smul_def c₂ _⟩
          _ = p₂.1 := p₂.1.mk_rep
      exact hm1.symm.trans (hmk.trans hm2)
    have hp : p₁ = p₂ := Subtype.ext hp1
    subst hp
    have hdiff : ((c₁ : F) - (c₂ : F)) • p₁.1.rep = 0 := by
      rw [sub_smul, hv, sub_self]
    have hc : (c₁ : F) = (c₂ : F) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right p₁.1.rep_ne_zero)
    exact Prod.ext rfl (Units.ext hc)
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv, hSv⟩
    let p₀ : ℙ F (Fin 6 → F) := Projectivization.mk F v hv
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    have hSp : S p₀.rep := by
      have h1 : S (a • v) := (hS a v).mpr hSv
      rwa [ha] at h1
    refine ⟨(⟨p₀, hSp⟩, a⁻¹), Subtype.ext ?_⟩
    dsimp [f]
    rw [← ha, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ a.ne_zero,
      one_smul]
  rw [← Fintype.card_units (α := F), ← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

private lemma alpha_ne_zero_of_two_eq_zero {F : Type*} [Field F] [Finite F]
    {α β : F} (hQ : ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0)
    (h2 : (2 : F) = 0) : α ≠ 0 := by
  intro hα
  have hsq_inj : Function.Injective (fun r : F ↦ r ^ 2) := fun r₁ r₂ heq ↦ by
    dsimp only at heq
    have hdiff : (r₁ - r₂) ^ 2 = 0 := by
      calc (r₁ - r₂) ^ 2 = r₁ ^ 2 - (2 : F) * r₁ * r₂ + r₂ ^ 2 := by ring
        _ = r₁ ^ 2 + r₂ ^ 2 := by rw [h2]; ring
        _ = r₂ ^ 2 + r₂ ^ 2 := by rw [heq]
        _ = (2 : F) * r₂ ^ 2 := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  obtain ⟨r, hr⟩ := (Finite.injective_iff_bijective.mp hsq_inj).2 (-β)
  dsimp only at hr
  have h0 : r ^ 2 + α * r * 1 + β * 1 ^ 2 = 0 := by
    rw [hr, hα]; ring
  exact one_ne_zero (hQ r 1 h0).2

private lemma exists_hyperbolic_partner {F : Type*} [Field F] [Finite F]
    {α β : F} (hQ : ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0)
    {v : Fin 6 → F} (hv : v ≠ 0) (hvQ : ellipticQuadricForm α β v = 0) :
    ∃ u : Fin 6 → F, ellipticQuadricForm α β u = 0 ∧ ellipticQuadricBilin α β v u = 1 := by
  have hex : ∃ u : Fin 6 → F, ellipticQuadricBilin α β v u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 := hnone (Pi.single 1 1)
    have h1 := hnone (Pi.single 0 1)
    have h2 := hnone (Pi.single 3 1)
    have h3 := hnone (Pi.single 2 1)
    have h4 := hnone (Pi.single 4 1)
    have h5 := hnone (Pi.single 5 1)
    simp only [ellipticQuadricBilin, Pi.single_apply, Fin.isValue,
      mul_ite, mul_one, mul_zero] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    have hv45 : v 4 = 0 ∧ v 5 = 0 := by
      by_cases hchar : (2 : F) = 0
      · have hα : α ≠ 0 := alpha_ne_zero_of_two_eq_zero hQ hchar
        rw [hchar] at h4 h5
        simp only [zero_mul, zero_add, add_zero] at h4 h5
        exact ⟨(mul_eq_zero.mp h5).resolve_left hα, (mul_eq_zero.mp h4).resolve_left hα⟩
      · have h2Q : (2 : F) * (v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) = 0 := by
          calc (2 : F) * (v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2)
            _ = v 4 * (2 * v 4 + α * v 5) + v 5 * (α * v 4 + 2 * β * v 5) := by ring
            _ = 0 := by rw [h4, h5]; ring
        exact hQ (v 4) (v 5) ((mul_eq_zero.mp h2Q).resolve_left hchar)
    apply hv; ext j
    fin_cases j <;> simp [h0, h1, h2, h3, hv45.1, hv45.2]
  obtain ⟨w, hw⟩ := hex
  let u₁ : Fin 6 → F := (ellipticQuadricBilin α β v w)⁻¹ • w
  have hu₁ : ellipticQuadricBilin α β v u₁ = 1 := by
    rw [ellipticQuadricBilin_smul_right, inv_mul_cancel₀ hw]
  let u : Fin 6 → F := u₁ - ellipticQuadricForm α β u₁ • v
  have hv_self : ellipticQuadricBilin α β v v = 0 := by
    rw [ellipticQuadricBilin_self, hvQ, mul_zero]
  refine ⟨u, ?_, ?_⟩
  · have hsum : u = u₁ + (-ellipticQuadricForm α β u₁) • v := by simp [u, sub_eq_add_neg, neg_smul]
    rw [hsum, ellipticQuadricForm_add,
      ellipticQuadricForm_smul α β (-ellipticQuadricForm α β u₁) v, hvQ, mul_zero, add_zero,
      ellipticQuadricBilin_smul_right α β (-ellipticQuadricForm α β u₁) u₁ v,
      ellipticQuadricBilin_symm α β u₁ v, hu₁]
    ring
  · have hsub : u = u₁ - ellipticQuadricForm α β u₁ • v := rfl
    rw [hsub, ellipticQuadricBilin_sub_right, hu₁,
      ellipticQuadricBilin_smul_right α β (ellipticQuadricForm α β u₁) v v,
      hv_self, mul_zero, sub_zero]

private lemma card_ellipticQuadricForm_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α β : F} (hQ : ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0) :
    Fintype.card { v : Fin 6 → F // ellipticQuadricForm α β v = 0 } =
      1 + (Fintype.card F - 1) * (Fintype.card F ^ 3 + 1) * (Fintype.card F + 1) := by
  let S1 := Fˣ × F × F × F × F
  let S2 := F × Fˣ × F × F
  let S3 := F × F
  let φ : S1 ⊕ S2 ⊕ S3 → { v : Fin 6 → F // ellipticQuadricForm α β v = 0 } :=
    Sum.elim
      (fun ⟨u0, x2, x3, x4, x5⟩ ↦
        ⟨![u0.1, -((x2 * x3 + x4 ^ 2 + α * x4 * x5 + β * x5 ^ 2) * (u0.1)⁻¹), x2, x3, x4, x5],
          by
            simp only [ellipticQuadricForm, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            have h : (u0.1) * -((x2 * x3 + x4 ^ 2 + α * x4 * x5 + β * x5 ^ 2) * (u0.1)⁻¹) =
                -(x2 * x3 + x4 ^ 2 + α * x4 * x5 + β * x5 ^ 2) := by
              field_simp [u0.ne_zero]
            rw [h]; ring⟩)
      (Sum.elim
        (fun ⟨x1, u2, x4, x5⟩ ↦
          ⟨![0, x1, u2.1, -((x4 ^ 2 + α * x4 * x5 + β * x5 ^ 2) * (u2.1)⁻¹), x4, x5], by
            simp only [ellipticQuadricForm, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
            have h : (u2.1) * -((x4 ^ 2 + α * x4 * x5 + β * x5 ^ 2) * (u2.1)⁻¹) =
                -(x4 ^ 2 + α * x4 * x5 + β * x5 ^ 2) := by
              field_simp [u2.ne_zero]
            rw [h]; ring⟩)
        (fun ⟨x1, x3⟩ ↦
          ⟨![0, x1, 0, x3, 0, 0], by simp [ellipticQuadricForm]⟩))
  let ψ : { v : Fin 6 → F // ellipticQuadricForm α β v = 0 } → S1 ⊕ S2 ⊕ S3 := fun v ↦
    if h0 : v.1 0 ≠ 0 then Sum.inl (Units.mk0 (v.1 0) h0, v.1 2, v.1 3, v.1 4, v.1 5)
    else if h2 : v.1 2 ≠ 0 then Sum.inr (Sum.inl (v.1 1, Units.mk0 (v.1 2) h2, v.1 4, v.1 5))
    else Sum.inr (Sum.inr (v.1 1, v.1 3))
  have e : S1 ⊕ S2 ⊕ S3 ≃ { v : Fin 6 → F // ellipticQuadricForm α β v = 0 } :=
    { toFun := φ
      invFun := ψ
      left_inv := fun s ↦ by
        rcases s with ⟨u0, x2, x3, x4, x5⟩ | (⟨x1, u2, x4, x5⟩ | ⟨x1, x3⟩)
        · simp [φ, ψ, u0.ne_zero]
        · simp [φ, ψ, u2.ne_zero]
        · simp [φ, ψ]
      right_inv := fun ⟨v, hv⟩ ↦ by
        refine Subtype.ext ?_
        dsimp [φ, ψ]
        by_cases h0 : v 0 ≠ 0
        · simp only [h0]
          have h1 : -((v 2 * v 3 + v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) * (v 0)⁻¹) = v 1 := by
            have hv' : v 0 * v 1 + (v 2 * v 3 + v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) = 0 := by
              simpa [ellipticQuadricForm, add_assoc] using hv
            have hmul : -(v 2 * v 3 + v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) = v 1 * v 0 := by
              have heq := eq_neg_of_add_eq_zero_right hv'
              rw [mul_comm (v 0) (v 1)] at heq
              exact neg_eq_iff_eq_neg.mpr heq
            calc -((v 2 * v 3 + v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) * (v 0)⁻¹)
              _ = (-(v 2 * v 3 + v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2)) * (v 0)⁻¹ :=
                  (neg_mul _ _).symm
              _ = (v 1 * v 0) * (v 0)⁻¹ := by rw [hmul]
              _ = v 1 := mul_inv_cancel_right₀ h0 (v 1)
          ext j; fin_cases j <;> simp [h1]
        · have h0' : v 0 = 0 := not_not.mp h0
          by_cases h2 : v 2 ≠ 0
          · simp only [h0, h2]
            have h3 : -((v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) * (v 2)⁻¹) = v 3 := by
              have hv' : v 2 * v 3 + (v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) = 0 := by
                simpa [ellipticQuadricForm, h0', add_assoc] using hv
              have hmul : -(v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) = v 3 * v 2 := by
                have heq := eq_neg_of_add_eq_zero_right hv'
                rw [mul_comm (v 2) (v 3)] at heq
                exact neg_eq_iff_eq_neg.mpr heq
              calc -((v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2) * (v 2)⁻¹)
                _ = (-(v 4 ^ 2 + α * v 4 * v 5 + β * v 5 ^ 2)) * (v 2)⁻¹ := (neg_mul _ _).symm
                _ = (v 3 * v 2) * (v 2)⁻¹ := by rw [hmul]
                _ = v 3 := mul_inv_cancel_right₀ h2 (v 3)
            ext j; fin_cases j <;> simp [h0', h3]
          · have h2' : v 2 = 0 := not_not.mp h2
            simp only [h0, h2]
            have h45 : v 4 = 0 ∧ v 5 = 0 :=
              hQ (v 4) (v 5) (by simpa [ellipticQuadricForm, h0', h2'] using hv)
            ext j; fin_cases j <;> simp [h0', h2', h45.1, h45.2] }
  rw [← Fintype.card_congr e]
  simp only [S1, S2, S3, Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  zify [show 1 ≤ q by omega]
  ring

private lemma card_orth_perp_nonzero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α β : F} (hQ : ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0)
    {v₀ u₀ : Fin 6 → F} (hvQ : ellipticQuadricForm α β v₀ = 0)
    (huQ : ellipticQuadricForm α β u₀ = 0) (hvu : ellipticQuadricBilin α β v₀ u₀ = 1) :
    let W := { w : Fin 6 → F //
      ellipticQuadricBilin α β v₀ w = 0 ∧ ellipticQuadricBilin α β u₀ w = 0 }
    Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 ∧ w.1 ≠ 0 } =
      (Fintype.card F ^ 2 + 1) * (Fintype.card F - 1) := by
  intro W
  have hv_self : ellipticQuadricBilin α β v₀ v₀ = 0 := by
    rw [ellipticQuadricBilin_self, hvQ, mul_zero]
  have hu_self : ellipticQuadricBilin α β u₀ u₀ = 0 := by
    rw [ellipticQuadricBilin_self, huQ, mul_zero]
  have huv : ellipticQuadricBilin α β u₀ v₀ = 1 := by
    rw [ellipticQuadricBilin_symm, hvu]
  let φ : F × F × W → (Fin 6 → F) := fun ⟨a, b, w⟩ ↦ a • v₀ + b • u₀ + w.1
  let ψ : (Fin 6 → F) → F × F × W := fun x ↦
    (ellipticQuadricBilin α β u₀ x, ellipticQuadricBilin α β v₀ x,
      ⟨x - ellipticQuadricBilin α β u₀ x • v₀ - ellipticQuadricBilin α β v₀ x • u₀, by
        simp only [ellipticQuadricBilin_sub_right, ellipticQuadricBilin_smul_right,
          hv_self, hu_self, hvu, huv, mul_zero, mul_one, sub_zero, sub_self, and_self]⟩)
  have hsplit_left : ∀ p : F × F × W, ψ (φ p) = p := fun ⟨a, b, ⟨w, hw1, hw2⟩⟩ ↦ by
    have hBu : ellipticQuadricBilin α β u₀ (a • v₀ + b • u₀ + w) = a := by
      simp [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right, huv, hu_self, hw2]
    have hBv : ellipticQuadricBilin α β v₀ (a • v₀ + b • u₀ + w) = b := by
      simp [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right, hv_self, hvu, hw1]
    refine Prod.ext hBu (Prod.ext hBv (Subtype.ext ?_))
    dsimp [φ, ψ]
    rw [hBu, hBv]
    abel
  have hsplit_right : ∀ x : Fin 6 → F, φ (ψ x) = x := fun x ↦ by
    dsimp [φ, ψ]
    abel
  let hsplit : F × F × W ≃ (Fin 6 → F) :=
    { toFun := φ
      invFun := ψ
      left_inv := hsplit_left
      right_inv := hsplit_right }
  have hQ_split : ∀ p : F × F × W,
      ellipticQuadricForm α β (φ p) = p.1 * p.2.1 + ellipticQuadricForm α β p.2.2.1 := by
    rintro ⟨a, b, ⟨w, hw1, hw2⟩⟩
    dsimp [φ]
    rw [ellipticQuadricForm_add, ellipticQuadricForm_add, ellipticQuadricForm_smul, hvQ, mul_zero,
      zero_add, ellipticQuadricForm_smul, huQ, mul_zero, add_zero,
      ellipticQuadricBilin_smul_left, ellipticQuadricBilin_smul_right, hvu,
      ellipticQuadricBilin_add_left, ellipticQuadricBilin_smul_left,
      ellipticQuadricBilin_smul_left, hw1, hw2, mul_zero, mul_zero, add_zero, add_zero]
    ring
  have hW_card : Fintype.card W = Fintype.card F ^ 4 := by
    have hprod := Fintype.card_congr hsplit
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hprod
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    have hpow : Fintype.card F ^ 6 = Fintype.card F * (Fintype.card F * Fintype.card F ^ 4) := by
      ring
    rw [hpow] at hprod
    exact mul_left_cancel₀ hq_pos.ne' (mul_left_cancel₀ hq_pos.ne' hprod)
  let eQ : { p : F × F × W // p.1 * p.2.1 + ellipticQuadricForm α β p.2.2.1 = 0 } ≃
      { x : Fin 6 → F // ellipticQuadricForm α β x = 0 } :=
    { toFun := fun p ↦ ⟨φ p.1, (hQ_split p.1).symm ▸ p.2⟩
      invFun := fun x ↦ ⟨ψ x.1, by
        rw [← hQ_split (ψ x.1), hsplit_right x.1]
        exact x.2⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (hsplit_left p)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (hsplit_right x) }
  let eZ : (Fˣ × W) ⊕ (F × { w : W // ellipticQuadricForm α β w.1 = 0 }) ≃
      { p : F × F × W // p.1 * p.2.1 + ellipticQuadricForm α β p.2.2.1 = 0 } :=
    { toFun := Sum.elim
        (fun ⟨b, w⟩ ↦ ⟨(-(ellipticQuadricForm α β w.1 * (b.1)⁻¹), b.1, w), by
          have hb : (-(ellipticQuadricForm α β w.1 * (b.1)⁻¹)) * b.1 =
              -ellipticQuadricForm α β w.1 := by
            field_simp [b.ne_zero]
          rw [hb]; ring⟩)
        (fun ⟨a, w⟩ ↦ ⟨(a, 0, w.1), by simp [w.2]⟩)
      invFun := fun ⟨⟨a, b, w⟩, hab⟩ ↦
        if hb : b ≠ 0 then Sum.inl (Units.mk0 b hb, w)
        else Sum.inr (a, ⟨w, by rw [not_not.mp hb, mul_zero, zero_add] at hab; exact hab⟩)
      left_inv := fun s ↦ by
        rcases s with ⟨b, w⟩ | ⟨a, ⟨w, hw⟩⟩
        · simp [b.ne_zero]
        · simp
      right_inv := fun ⟨⟨a, b, w⟩, hab⟩ ↦ by
        refine Subtype.ext ?_
        dsimp
        by_cases hb : b ≠ 0
        · simp only [hb]
          refine Prod.ext ?_ (Prod.ext rfl rfl)
          have hmul : -ellipticQuadricForm α β w.1 = a * b :=
            (eq_neg_of_add_eq_zero_left hab).symm
          calc -(ellipticQuadricForm α β w.1 * b⁻¹)
            _ = (-ellipticQuadricForm α β w.1) * b⁻¹ := by ring
            _ = (a * b) * b⁻¹ := by rw [hmul]
            _ = a := mul_inv_cancel_right₀ hb a
        · have hb0 : b = 0 := not_not.mp hb
          simp only [hb, ↓reduceDIte, Sum.elim_inr]
          subst hb0
          rfl }
  have htotal : Fintype.card { x : Fin 6 → F // ellipticQuadricForm α β x = 0 } =
      (Fintype.card F - 1) * Fintype.card W +
        Fintype.card F * Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 } := by
    rw [← Fintype.card_congr eQ, ← Fintype.card_congr eZ]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  rw [card_ellipticQuadricForm_eq_zero hQ, hW_card] at htotal
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : q ≠ 0 := by omega
  have hZ4 : Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 } =
      q ^ 3 - q ^ 2 + q := by
    have hpow_eq : q * Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 } =
        q * (q ^ 3 - q ^ 2 + q) := by
      zify [show 1 ≤ q by omega, show q ^ 2 ≤ q ^ 3 by nlinarith] at htotal ⊢
      calc (q : ℤ) * (Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 } : ℤ)
        _ = 1 + ((q : ℤ) - 1) * ((q : ℤ) ^ 3 + 1) * ((q : ℤ) + 1) -
            ((q : ℤ) - 1) * (q : ℤ) ^ 4 := by
          rw [htotal]; ring
        _ = (q : ℤ) * ((q : ℤ) ^ 3 - (q : ℤ) ^ 2 + q) := by ring
    exact mul_left_cancel₀ hq0 hpow_eq
  let ew : { w : W // ellipticQuadricForm α β w.1 = 0 ∧ w.1 ≠ 0 } ⊕ Unit ≃
      { w : W // ellipticQuadricForm α β w.1 = 0 } :=
    { toFun := Sum.elim (fun w ↦ ⟨w.1, w.2.1⟩) (fun _ ↦ ⟨⟨0, by simp [ellipticQuadricBilin],
        by simp [ellipticQuadricBilin]⟩, by simp [ellipticQuadricForm]⟩)
      invFun := fun w ↦ if hw : w.1.1 = 0 then Sum.inr () else Sum.inl ⟨w.1, w.2, hw⟩
      left_inv := fun w ↦ by
        rcases w with ⟨⟨w, _⟩, _, hw0⟩ | ⟨⟩
        · simp [hw0]
        · simp
      right_inv := fun ⟨⟨w, _⟩, hw⟩ ↦ by by_cases h0 : w = 0 <;> simp [h0] }
  have hc := Fintype.card_congr ew
  rw [Fintype.card_sum, Fintype.card_unit, hZ4] at hc
  zify [show 1 ≤ q by omega, show q ^ 2 ≤ q ^ 3 by nlinarith] at hc ⊢
  calc (Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 ∧ w.1 ≠ 0 } : ℤ)
    _ = ((Fintype.card { w : W // ellipticQuadricForm α β w.1 = 0 ∧ w.1 ≠ 0 } : ℤ) + 1) - 1 := by
      ring
    _ = ((q : ℤ) ^ 3 - (q : ℤ) ^ 2 + q) - 1 := by rw [hc]
    _ = ((q : ℤ) ^ 2 + 1) * ((q : ℤ) - 1) := by ring

private lemma no_three_dim_totally_singular_subspace {F : Type*} [Field F]
    {α β : F} (hQ : ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0)
    (U : Submodule F (Fin 6 → F)) (hU : ∀ y ∈ U, ellipticQuadricForm α β y = 0) :
    Module.finrank F U ≤ 2 := by
  classical
  by_contra hlt
  have h3 : 3 ≤ Module.finrank F U := by omega
  have hU_bilin : ∀ y ∈ U, ∀ z ∈ U, ellipticQuadricBilin α β y z = 0 := by
    intro y hy z hz
    have hadd := hU (y + z) (U.add_mem hy hz)
    rw [ellipticQuadricForm_add, hU y hy, hU z hz] at hadd
    simpa using hadd
  let π : U →ₗ[F] (Fin 2 → F) :=
    { toFun := fun y ↦ ![y.1 0, y.1 2]
      map_add' := fun y z ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp }
  let K := LinearMap.ker π
  let e1 : Fin 6 → F := Pi.single 1 1
  let e3 : Fin 6 → F := Pi.single 3 1
  have he13_ind : LinearIndependent F ![e1, e3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg 1
    have h3 := congrFun hg 3
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e1, e3, Pi.single_apply] at h1 h3
    norm_num at h1 h3
    fin_cases i <;> simp [h1, h3]
  have hspan_dim : Module.finrank F (Submodule.span F ({e1, e3} : Set (Fin 6 → F))) = 2 := by
    have hset : Set.range ![e1, e3] = ({e1, e3} : Set (Fin 6 → F)) := by
      ext x; simp [or_comm]
    rw [← hset, finrank_span_eq_card he13_ind, Fintype.card_fin]
  have hker_le : K.map U.subtype ≤ Submodule.span F {e1, e3} := by
    rintro x ⟨y, hyK, rfl⟩
    have hpi : π y = 0 := LinearMap.mem_ker.mp hyK
    have hy0 : y.1 0 = 0 := congrFun hpi 0
    have hy2 : y.1 2 = 0 := congrFun hpi 1
    have hy45 : y.1 4 = 0 ∧ y.1 5 = 0 :=
      hQ (y.1 4) (y.1 5) (by simpa [ellipticQuadricForm, hy0, hy2] using hU y.1 y.2)
    have hdecomp : y.1 = y.1 1 • e1 + y.1 3 • e3 := by
      ext j; fin_cases j <;> simp [e1, e3, hy0, hy2, hy45.1, hy45.2]
    change (y : Fin 6 → F) ∈ Submodule.span F {e1, e3}
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hker_dim : Module.finrank F K ≤ 2 := by
    calc Module.finrank F K = Module.finrank F (K.map U.subtype) :=
          (Submodule.finrank_map_subtype_eq U K).symm
      _ ≤ Module.finrank F (Submodule.span F ({e1, e3} : Set (Fin 6 → F))) :=
          Submodule.finrank_mono hker_le
      _ = 2 := hspan_dim
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  change Module.finrank F (LinearMap.range π) + Module.finrank F K = Module.finrank F U at hrn
  have hrange_dim : Module.finrank F (LinearMap.range π) ≤ 2 :=
    (Submodule.finrank_le (LinearMap.range π)).trans_eq (by simp)
  have hK_pos : 0 < Module.finrank F K := by omega
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hK_pos; omega
  obtain ⟨k, hk_mem, hk_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  have hk_pi : π k = 0 := LinearMap.mem_ker.mp hk_mem
  have hk0 : k.1 0 = 0 := congrFun hk_pi 0
  have hk2 : k.1 2 = 0 := congrFun hk_pi 1
  have hk45 : k.1 4 = 0 ∧ k.1 5 = 0 :=
    hQ (k.1 4) (k.1 5) (by simpa [ellipticQuadricForm, hk0, hk2] using hU k.1 k.2)
  have hk13 : k.1 1 ≠ 0 ∨ k.1 3 ≠ 0 := by
    by_contra hzero; push Not at hzero
    apply hk_ne; apply Subtype.ext; ext j
    fin_cases j <;> simp [hk0, hzero.1, hk2, hzero.2, hk45.1, hk45.2]
  let φk : (Fin 2 → F) →ₗ[F] F :=
    { toFun := fun z ↦ k.1 1 * z 0 + k.1 3 * z 1
      map_add' := fun z w ↦ by simp; ring
      map_smul' := fun c z ↦ by simp; ring }
  have hrange_le_ker : LinearMap.range π ≤ LinearMap.ker φk := by
    rintro z ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have hBy : ellipticQuadricBilin α β k.1 y.1 = 0 := hU_bilin k.1 k.2 y.1 y.2
    simpa [φk, π, ellipticQuadricBilin, hk0, hk2, hk45.1, hk45.2] using hBy
  have hker_phi_dim : Module.finrank F (LinearMap.ker φk) ≤ 1 := by
    have hsurj : Function.Surjective φk := fun r ↦ by
      rcases hk13 with h1 | h3
      · refine ⟨![r * (k.1 1)⁻¹, 0], ?_⟩
        dsimp [φk]
        rw [mul_zero, add_zero, mul_left_comm, mul_inv_cancel₀ h1, mul_one]
      · refine ⟨![0, r * (k.1 3)⁻¹], ?_⟩
        dsimp [φk]
        rw [mul_zero, zero_add, mul_left_comm, mul_inv_cancel₀ h3, mul_one]
    have hrn2 := LinearMap.finrank_range_add_finrank_ker φk
    rw [LinearMap.range_eq_top.mpr hsurj] at hrn2
    simp only [finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn2
    omega
  have hrange_le1 : Module.finrank F (LinearMap.range π) ≤ 1 :=
    (Submodule.finrank_mono hrange_le_ker).trans hker_phi_dim
  have hK_ge2 : 2 ≤ Module.finrank F K := by omega
  have hK_eq2 : Module.finrank F (K.map U.subtype) = 2 := by
    rw [Submodule.finrank_map_subtype_eq]; omega
  have hmap_eq : K.map U.subtype = Submodule.span F {e1, e3} :=
    Submodule.eq_of_le_of_finrank_eq hker_le (by rw [hK_eq2, hspan_dim])
  have he1U : e1 ∈ U := by
    have hm : e1 ∈ K.map U.subtype := hmap_eq ▸ Submodule.subset_span (by simp)
    rcases hm with ⟨y, _, hy⟩; exact hy ▸ y.2
  have he3U : e3 ∈ U := by
    have hm : e3 ∈ K.map U.subtype := hmap_eq ▸ Submodule.subset_span (by simp)
    rcases hm with ⟨y, _, hy⟩; exact hy ▸ y.2
  have hU_le_ker : U ≤ (K.map U.subtype) := by
    intro y hy
    rw [hmap_eq]
    have hy0 : y 0 = 0 := by simpa [ellipticQuadricBilin, e1] using hU_bilin e1 he1U y hy
    have hy2 : y 2 = 0 := by simpa [ellipticQuadricBilin, e3] using hU_bilin e3 he3U y hy
    have hy45 : y 4 = 0 ∧ y 5 = 0 :=
      hQ (y 4) (y 5) (by simpa [ellipticQuadricForm, hy0, hy2] using hU y hy)
    have hdecomp : y = y 1 • e1 + y 3 • e3 := by
      ext j; fin_cases j <;> simp [e1, e3, hy0, hy2, hy45.1, hy45.2]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hU_dim2 : Module.finrank F U ≤ 2 := by
    calc Module.finrank F U ≤ Module.finrank F (K.map U.subtype) := Submodule.finrank_mono hU_le_ker
      _ = 2 := hK_eq2
  omega

end QuadricCounting

/-! ### 3. Strongly Regular Graph Theorem for `Q^-(5, q)` -/

section QuadricSRG

private lemma proj_eq_of_rep_eq_smul {F : Type*} [Field F] {p q : ℙ F (Fin 6 → F)}
    {c : F} (hc : p.rep = c • q.rep) : p = q := by
  have hc0 : c ≠ 0 := fun h0 ↦ p.rep_ne_zero (by rw [hc, h0, zero_smul])
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨Units.mk0 c hc0, by simpa [Units.smul_def] using hc.symm⟩

private lemma units_mul_cancel {F : Type*} [Field F] [Fintype F] {a b : ℕ}
    (h : a * (Fintype.card F - 1) = b * (Fintype.card F - 1)) : a = b := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Nat.mul_right_cancel (by omega) h

private def commonOrthoPred {F : Type*} [Field F] (α β : F) (v₁ v₂ x : Fin 6 → F) : Prop :=
  ellipticQuadricForm α β x = 0 ∧ ellipticQuadricBilin α β v₁ x = 0 ∧
    ellipticQuadricBilin α β v₂ x = 0 ∧ (¬ ∃ c : F, x = c • v₁) ∧ ¬ ∃ c : F, x = c • v₂

private lemma card_commonNeighbors_mul_units_eq {F : Type*} [Field F] [Fintype F]
    {α β : F} [DecidableRel (ellipticQuadricGraph F α β).Adj]
    (p₁ p₂ : QuadricPoint F α β)
    [Fintype { x : Fin 6 → F // x ≠ 0 ∧ commonOrthoPred α β p₁.1.rep p₂.1.rep x }] :
    Fintype.card ((ellipticQuadricGraph F α β).commonNeighbors p₁ p₂) * (Fintype.card F - 1) =
      Fintype.card { x : Fin 6 → F // x ≠ 0 ∧ commonOrthoPred α β p₁.1.rep p₂.1.rep x } := by
  classical
  let v₁ := p₁.1.rep
  let v₂ := p₂.1.rep
  let _ : Finite { p : ℙ F (Fin 6 → F) // commonOrthoPred α β v₁ v₂ p.rep } := Subtype.finite
  let _ : Fintype { p : ℙ F (Fin 6 → F) // commonOrthoPred α β v₁ v₂ p.rep } :=
    Fintype.ofFinite _
  have hS_inv : ∀ (c : Fˣ) (x : Fin 6 → F),
      commonOrthoPred α β v₁ v₂ (c • x) ↔ commonOrthoPred α β v₁ v₂ x := by
    intro c x
    simp only [Units.smul_def, commonOrthoPred, ellipticQuadricForm_smul,
      ellipticQuadricBilin_smul_right, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      c.ne_zero, false_or]
    have hsm : ∀ v : Fin 6 → F, (¬ ∃ d : F, (c : F) • x = d • v) ↔ ¬ ∃ d : F, x = d • v :=
      fun v ↦ not_congr ⟨fun ⟨d, hd⟩ ↦ ⟨(c : F)⁻¹ * d, by
        rw [mul_smul, ← hd, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]⟩,
        fun ⟨d, hd⟩ ↦ ⟨c * d, by rw [hd, mul_smul]⟩⟩
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (hsm v₁) (hsm v₂))))
  have hmul := card_projSubtype_mul_units_eq (F := F) hS_inv
  have hcommon : Fintype.card ((ellipticQuadricGraph F α β).commonNeighbors p₁ p₂) =
      Fintype.card { p : ℙ F (Fin 6 → F) // commonOrthoPred α β v₁ v₂ p.rep } := by
    refine Fintype.card_congr ⟨fun w ↦ ⟨w.1.1, by
      have hw1 : (ellipticQuadricGraph F α β).Adj p₁ w.1 := w.2.1
      have hw2 : (ellipticQuadricGraph F α β).Adj p₂ w.1 := w.2.2
      exact ⟨w.1.2, hw1.2, hw2.2,
        fun ⟨c, hc⟩ ↦ hw1.1 (Subtype.ext (proj_eq_of_rep_eq_smul hc).symm),
        fun ⟨c, hc⟩ ↦ hw2.1 (Subtype.ext (proj_eq_of_rep_eq_smul hc).symm)⟩⟩,
      fun p ↦ ⟨⟨p.1, p.2.1⟩,
        ⟨fun h ↦ p.2.2.2.2.1 ⟨1, by
          simpa [v₁] using congrArg (fun q : QuadricPoint F α β ↦ q.1.rep) h.symm⟩, p.2.2.1⟩,
        ⟨fun h ↦ p.2.2.2.2.2 ⟨1, by
          simpa [v₂] using congrArg (fun q : QuadricPoint F α β ↦ q.1.rep) h.symm⟩, p.2.2.2.1⟩⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [hcommon]
  exact hmul

/-- **Elliptic quadric `Q^-(5, q)` theorem**: over any finite field `F` of cardinality `q` and any
anisotropic binary form `x^2 + α x y + β y^2`, the collinearity graph `ellipticQuadricGraph F α β`
on `QuadricPoint F α β` is strongly regular with parameters
`((q^3 + 1)(q + 1), q(q^2 + 1); q - 1, q^2 + 1)`. -/
theorem ellipticQuadricGraph_isSRGWith {F : Type*} [Field F] [Fintype F]
    {α β : F} (hQ : ∀ x y : F, x ^ 2 + α * x * y + β * y ^ 2 = 0 → x = 0 ∧ y = 0)
    [DecidableRel (ellipticQuadricGraph F α β).Adj] :
    (ellipticQuadricGraph F α β).IsSRGWith
      ((Fintype.card F ^ 3 + 1) * (Fintype.card F + 1))
      (Fintype.card F * (Fintype.card F ^ 2 + 1))
      (Fintype.card F - 1)
      (Fintype.card F ^ 2 + 1) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard_total : Fintype.card (QuadricPoint F α β) = (q ^ 3 + 1) * (q + 1) := by
    let _ : Finite { p : ℙ F (Fin 6 → F) // ellipticQuadricForm α β p.rep = 0 } := Subtype.finite
    let _ : Fintype { p : ℙ F (Fin 6 → F) // ellipticQuadricForm α β p.rep = 0 } :=
      Fintype.ofFinite _
    have hmul := card_projSubtype_mul_units_eq (F := F)
      (S := fun x ↦ ellipticQuadricForm α β x = 0)
      (fun c x ↦ by
        rw [Units.smul_def, ellipticQuadricForm_smul]
        exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 c.ne_zero),
          fun h ↦ by rw [h, mul_zero]⟩)
    have hnz : Fintype.card { v : Fin 6 → F // v ≠ 0 ∧ ellipticQuadricForm α β v = 0 } =
        (q ^ 3 + 1) * (q + 1) * (q - 1) := by
      let e : { v : Fin 6 → F // v ≠ 0 ∧ ellipticQuadricForm α β v = 0 } ⊕ Unit ≃
          { v : Fin 6 → F // ellipticQuadricForm α β v = 0 } :=
        { toFun := Sum.elim (fun v ↦ ⟨v.1, v.2.2⟩) (fun _ ↦ ⟨0, by simp [ellipticQuadricForm]⟩)
          invFun := fun v ↦ if hv : v.1 = 0 then Sum.inr () else Sum.inl ⟨v.1, hv, v.2⟩
          left_inv := fun v ↦ by
            rcases v with ⟨v, hv, _⟩ | ⟨⟩
            · simp [hv]
            · simp
          right_inv := fun ⟨v, hv⟩ ↦ by by_cases h0 : v = 0 <;> simp [h0] }
      have hc := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unit, card_ellipticQuadricForm_eq_zero hQ] at hc
      have hq_sub : ((Fintype.card F - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by simp [q]; omega
      zify [show 1 ≤ q by omega] at hc ⊢
      calc (Fintype.card { v : Fin 6 → F // v ≠ 0 ∧ ellipticQuadricForm α β v = 0 } : ℤ)
        _ = ((Fintype.card { v : Fin 6 → F // v ≠ 0 ∧ ellipticQuadricForm α β v = 0 } : ℤ) +
            1) - 1 := by ring
        _ = ((q : ℤ) - 1) * ((q : ℤ) ^ 3 + 1) * ((q : ℤ) + 1) := by
            rw [hc, hq_sub]; ring
        _ = ((q : ℤ) ^ 3 + 1) * ((q : ℤ) + 1) * ((q : ℤ) - 1) := by ring
    have hcard_eq : Fintype.card (QuadricPoint F α β) =
        Fintype.card { p : ℙ F (Fin 6 → F) // ellipticQuadricForm α β p.rep = 0 } :=
      Fintype.card_congr (Equiv.refl _)
    refine units_mul_cancel (F := F) ?_
    rw [hcard_eq, hmul, hnz]
  refine ⟨hcard_total, fun p₀ ↦ ?_, fun p₁ p₂ hadj ↦ ?_, fun p₁ p₂ hne hnadj ↦ ?_⟩
  · let v₀ : Fin 6 → F := p₀.1.rep
    have hv₀ : v₀ ≠ 0 := p₀.1.rep_ne_zero
    have hv₀Q : ellipticQuadricForm α β v₀ = 0 := p₀.2
    obtain ⟨u₀, hu₀Q, hvu⟩ := exists_hyperbolic_partner hQ hv₀ hv₀Q
    have hnzW := card_orth_perp_nonzero hQ hv₀Q hu₀Q hvu
    let S_deg : (Fin 6 → F) → Prop := fun x ↦
      ellipticQuadricForm α β x = 0 ∧ ellipticQuadricBilin α β v₀ x = 0 ∧ ¬ ∃ c : F, x = c • v₀
    let _ : Finite { p : ℙ F (Fin 6 → F) // S_deg p.rep } := Subtype.finite
    let _ : Fintype { p : ℙ F (Fin 6 → F) // S_deg p.rep } := Fintype.ofFinite _
    have hS_inv : ∀ (c : Fˣ) (x : Fin 6 → F), S_deg (c • x) ↔ S_deg x := fun c x ↦ by
      simp only [Units.smul_def, S_deg, ellipticQuadricForm_smul, ellipticQuadricBilin_smul_right,
        mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), c.ne_zero, false_or]
      refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h ⟨d, hd⟩ ↦ h ⟨c * d, ?_⟩,
        fun h ⟨d, hd⟩ ↦ h ⟨(c : F)⁻¹ * d, ?_⟩⟩)
      · rw [hd, mul_smul]
      · rw [mul_smul, ← hd, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
    have hmul := card_projSubtype_mul_units_eq (F := F) hS_inv
    let W := { w : Fin 6 → F //
      ellipticQuadricBilin α β v₀ w = 0 ∧ ellipticQuadricBilin α β u₀ w = 0 }
    let e_deg : F × { w : W // ellipticQuadricForm α β w.1 = 0 ∧ w.1 ≠ 0 } ≃
        { x : Fin 6 → F // x ≠ 0 ∧ S_deg x } :=
      { toFun := fun ⟨a, ⟨w, hwQ, hw0⟩⟩ ↦ ⟨a • v₀ + w.1,
          fun h0 ↦ by
            have hBu : ellipticQuadricBilin α β u₀ (a • v₀ + w.1) = 0 := by
              rw [h0]; simp [ellipticQuadricBilin]
            rw [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right,
              ellipticQuadricBilin_symm α β u₀ v₀, hvu, w.2.2, add_zero, mul_one] at hBu
            exact hw0 (by simpa [hBu] using h0),
          by
            have hv_self : ellipticQuadricBilin α β v₀ v₀ = 0 := by
              rw [ellipticQuadricBilin_self, hv₀Q, mul_zero]
            refine ⟨?_, ?_, fun ⟨c, hc⟩ ↦ ?_⟩
            · rw [ellipticQuadricForm_add, ellipticQuadricForm_smul, hv₀Q, mul_zero, zero_add,
                ellipticQuadricBilin_smul_left, w.2.1, mul_zero, zero_add, hwQ]
            · rw [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right, hv_self,
                w.2.1, mul_zero, add_zero]
            · have hBu : ellipticQuadricBilin α β u₀ (a • v₀ + w.1) =
                  ellipticQuadricBilin α β u₀ (c • v₀) := congrArg (ellipticQuadricBilin α β u₀) hc
              rw [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right,
                ellipticQuadricBilin_smul_right, ellipticQuadricBilin_symm α β u₀ v₀, hvu,
                w.2.2, add_zero, mul_one, mul_one] at hBu
              rw [hBu] at hc
              exact hw0 (by simpa using hc)⟩
        invFun := fun ⟨x, hx0, hQx, hBx, hnc⟩ ↦
          let a := ellipticQuadricBilin α β u₀ x
          let w : W := ⟨x - a • v₀,
            by rw [ellipticQuadricBilin_sub_right, ellipticQuadricBilin_smul_right, hBx,
                ellipticQuadricBilin_self, hv₀Q]; simp,
            by simp only [a, ellipticQuadricBilin_sub_right, ellipticQuadricBilin_smul_right,
                ellipticQuadricBilin_symm α β u₀ v₀, hvu, mul_one, sub_self]⟩
          ⟨a, ⟨w, by
            dsimp [w]
            rw [sub_eq_add_neg, ← neg_smul, ellipticQuadricForm_add, ellipticQuadricForm_smul,
              hv₀Q, mul_zero, add_zero, ellipticQuadricBilin_smul_right,
              ellipticQuadricBilin_symm α β x v₀, hBx, mul_zero, add_zero, hQx],
            fun hw ↦ hnc ⟨a, sub_eq_zero.mp hw⟩⟩⟩
        left_inv := fun ⟨a, ⟨w, _, _⟩⟩ ↦ by
          have hBu : ellipticQuadricBilin α β u₀ (a • v₀ + w.1) = a := by
            rw [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right,
              ellipticQuadricBilin_symm α β u₀ v₀, hvu, w.2.2, add_zero, mul_one]
          refine Prod.ext hBu (Subtype.ext (Subtype.ext ?_))
          dsimp; rw [hBu]; abel
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by dsimp; abel) }
    have hneigh : (ellipticQuadricGraph F α β).degree p₀ =
        Fintype.card { p : ℙ F (Fin 6 → F) // S_deg p.rep } := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
      let toPt : { p : ℙ F (Fin 6 → F) // S_deg p.rep } → QuadricPoint F α β :=
        fun p ↦ ⟨p.1, p.2.1⟩
      let e_neigh : ↥((ellipticQuadricGraph F α β).neighborFinset p₀) ≃
          { p : ℙ F (Fin 6 → F) // S_deg p.rep } :=
        { toFun := fun p ↦ ⟨p.1.1, by
            have hp := (SimpleGraph.mem_neighborFinset _ _ _).mp p.2
            exact ⟨p.1.2, hp.2, fun ⟨c, hc⟩ ↦ hp.1 (Subtype.ext (proj_eq_of_rep_eq_smul hc).symm)⟩⟩
          invFun := fun p ↦ ⟨toPt p, by
            rw [SimpleGraph.mem_neighborFinset]
            refine ⟨fun heq ↦ p.2.2.2 ?_, p.2.2.1⟩
            have hrep : p.1.rep = p₀.1.rep :=
              congrArg (fun q : QuadricPoint F α β ↦ q.1.rep) heq.symm
            exact ⟨1, by simpa using hrep⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact Fintype.card_congr e_neigh
    rw [hneigh]
    refine units_mul_cancel (F := F) ?_
    rw [hmul, ← Fintype.card_congr e_deg, Fintype.card_prod, hnzW]
    ring
  · let v₁ : Fin 6 → F := p₁.1.rep
    let v₂ : Fin 6 → F := p₂.1.rep
    have hv₁ : v₁ ≠ 0 := p₁.1.rep_ne_zero
    have hv₂ : v₂ ≠ 0 := p₂.1.rep_ne_zero
    have hv₁Q : ellipticQuadricForm α β v₁ = 0 := p₁.2
    have hv₂Q : ellipticQuadricForm α β v₂ = 0 := p₂.2
    have hBv₁₂ : ellipticQuadricBilin α β v₁ v₂ = 0 := hadj.2
    have hne12 : p₁.1 ≠ p₂.1 := fun h ↦ hadj.1 (Subtype.ext h)
    have hlin12 : ∀ c₁ c₂ : F, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hsum
      by_cases hc₁ : c₁ = 0
      · subst hc₁; simp only [zero_smul, zero_add] at hsum
        exact ⟨rfl, (smul_eq_zero.mp hsum).resolve_right hv₂⟩
      · exfalso; apply hne12
        have h1 : v₁ = -(c₂ / c₁) • v₂ := by
          have h0 : c₁⁻¹ • (c₁ • v₁ + c₂ • v₂) = 0 := by rw [hsum, smul_zero]
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc₁, one_smul] at h0
          rw [eq_neg_of_add_eq_zero_left h0, neg_smul, div_eq_inv_mul]
        exact proj_eq_of_rep_eq_smul h1
    have hadj_span : ∀ x : Fin 6 → F,
        ellipticQuadricForm α β x = 0 → ellipticQuadricBilin α β v₁ x = 0 →
          ellipticQuadricBilin α β v₂ x = 0 →
          x ∈ Submodule.span F ({v₁, v₂} : Set (Fin 6 → F)) := by
      intro x hQx hB1x hB2x
      let U := Submodule.span F ({v₁, v₂, x} : Set (Fin 6 → F))
      have hUQ : ∀ y ∈ U, ellipticQuadricForm α β y = 0 := by
        intro y hy
        rw [Submodule.mem_span_insert] at hy
        obtain ⟨c₁, y₁, hy₁, rfl⟩ := hy
        rw [Submodule.mem_span_insert] at hy₁
        obtain ⟨c₂, y₂, hy₂, rfl⟩ := hy₁
        rw [Submodule.mem_span_singleton] at hy₂
        obtain ⟨c₃, rfl⟩ := hy₂
        simp only [ellipticQuadricForm_add, ellipticQuadricForm_smul,
          ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_left,
          ellipticQuadricBilin_smul_right, hv₁Q, hv₂Q, hQx, hBv₁₂, hB1x, hB2x]
        ring
      have hfinU := no_three_dim_totally_singular_subspace hQ U hUQ
      by_contra hnotin
      have h123_ind : LinearIndependent F ![v₁, v₂, x] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hg' : g 0 • v₁ + g 1 • v₂ + g 2 • x = 0 := by
          simpa [Fin.sum_univ_three] using hg
        have hg2 : g 2 = 0 := by
          by_contra hne0
          apply hnotin
          have hx_eq : x = (-(g 2)⁻¹ * g 0) • v₁ + (-(g 2)⁻¹ * g 1) • v₂ := by
            have hmul := congrArg ((g 2)⁻¹ • ·) hg'
            simp only [smul_add, smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at hmul
            have hneg := eq_neg_of_add_eq_zero_right hmul
            rw [hneg, neg_add, ← neg_smul, ← neg_smul]
            simp only [neg_mul]
          rw [hx_eq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        rw [hg2, zero_smul, add_zero] at hg'
        have h01 := hlin12 (g 0) (g 1) hg'
        fin_cases i <;> simp [h01.1, h01.2, hg2]
      have hset : Set.range ![v₁, v₂, x] = ({v₁, v₂, x} : Set (Fin 6 → F)) := by
        ext y; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      have h3 : Module.finrank F U = 3 := by
        rw [show U = Submodule.span F ({v₁, v₂, x} : Set (Fin 6 → F)) from rfl,
          ← hset, finrank_span_eq_card h123_ind, Fintype.card_fin]
      omega
    let e_adj : Fˣ × Fˣ ≃ { x : Fin 6 → F // x ≠ 0 ∧ commonOrthoPred α β v₁ v₂ x } :=
      { toFun := fun ⟨c₁, c₂⟩ ↦ ⟨(c₁ : F) • v₁ + (c₂ : F) • v₂,
          fun h0 ↦ c₁.ne_zero (hlin12 c₁ c₂ h0).1,
          by
            have h11 : ellipticQuadricBilin α β v₁ v₁ = 0 := by
              rw [ellipticQuadricBilin_self, hv₁Q, mul_zero]
            have h22 : ellipticQuadricBilin α β v₂ v₂ = 0 := by
              rw [ellipticQuadricBilin_self, hv₂Q, mul_zero]
            refine ⟨?_, ?_, ?_, fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
            · rw [ellipticQuadricForm_add, ellipticQuadricForm_smul, ellipticQuadricForm_smul,
                hv₁Q, hv₂Q, ellipticQuadricBilin_smul_left, ellipticQuadricBilin_smul_right, hBv₁₂]
              ring
            · rw [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right,
                ellipticQuadricBilin_smul_right, h11, hBv₁₂]; ring
            · rw [ellipticQuadricBilin_add_right, ellipticQuadricBilin_smul_right,
                ellipticQuadricBilin_smul_right, ellipticQuadricBilin_symm α β v₂ v₁, hBv₁₂, h22]
              ring
            · have hsum : ((c₁ : F) - d) • v₁ + (c₂ : F) • v₂ = 0 := by
                calc ((c₁ : F) - d) • v₁ + (c₂ : F) • v₂
                  _ = ((c₁ : F) • v₁ + (c₂ : F) • v₂) - d • v₁ := by rw [sub_smul]; abel
                  _ = 0 := by rw [hd, sub_self]
              exact c₂.ne_zero (hlin12 _ _ hsum).2
            · have hsum : (c₁ : F) • v₁ + ((c₂ : F) - d) • v₂ = 0 := by
                calc (c₁ : F) • v₁ + ((c₂ : F) - d) • v₂
                  _ = ((c₁ : F) • v₁ + (c₂ : F) • v₂) - d • v₂ := by rw [sub_smul]; abel
                  _ = 0 := by rw [hd, sub_self]
              exact c₁.ne_zero (hlin12 _ _ hsum).1⟩
        invFun := fun ⟨x, _, hQx, hB1x, hB2x, hnc1, hnc2⟩ ↦
          let hspan := hadj_span x hQx hB1x hB2x
          let a := Classical.choose (Submodule.mem_span_pair.mp hspan)
          let ha := Classical.choose_spec (Submodule.mem_span_pair.mp hspan)
          let b := Classical.choose ha
          have hp : a • v₁ + b • v₂ = x := Classical.choose_spec ha
          (Units.mk0 a (fun ha0 ↦ hnc2 ⟨b, by rw [← hp, ha0, zero_smul, zero_add]⟩),
           Units.mk0 b (fun hb0 ↦ hnc1 ⟨a, by rw [← hp, hb0, zero_smul, add_zero]⟩))
        left_inv := fun ⟨c₁, c₂⟩ ↦ by
          dsimp
          have hmem : (c₁ : F) • v₁ + (c₂ : F) • v₂ ∈
              Submodule.span F ({v₁, v₂} : Set (Fin 6 → F)) :=
            Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          let a := Classical.choose (Submodule.mem_span_pair.mp hmem)
          have ha := Classical.choose_spec (Submodule.mem_span_pair.mp hmem)
          let b := Classical.choose ha
          have hp : a • v₁ + b • v₂ = (c₁ : F) • v₁ + (c₂ : F) • v₂ := Classical.choose_spec ha
          have hsum0 : (a - (c₁ : F)) • v₁ + (b - (c₂ : F)) • v₂ = 0 := by
            rw [sub_smul, sub_smul]
            calc a • v₁ - (c₁ : F) • v₁ + (b • v₂ - (c₂ : F) • v₂)
              _ = (a • v₁ + b • v₂) - ((c₁ : F) • v₁ + (c₂ : F) • v₂) := by abel
              _ = 0 := sub_eq_zero.mpr hp
          have h01 := hlin12 _ _ hsum0
          exact Prod.ext (Units.ext (sub_eq_zero.mp h01.1)) (Units.ext (sub_eq_zero.mp h01.2))
        right_inv := fun ⟨x, _, hQx, hB1x, hB2x, _, _⟩ ↦ by
          dsimp
          exact Subtype.ext (Classical.choose_spec
            (Classical.choose_spec (Submodule.mem_span_pair.mp (hadj_span x hQx hB1x hB2x)))) }
    refine units_mul_cancel (F := F) ?_
    rw [card_commonNeighbors_mul_units_eq p₁ p₂, ← Fintype.card_congr e_adj, Fintype.card_prod,
      Fintype.card_units]
  · let v₁ : Fin 6 → F := p₁.1.rep
    let v₂ : Fin 6 → F := p₂.1.rep
    have hv₁Q : ellipticQuadricForm α β v₁ = 0 := p₁.2
    have hv₂Q : ellipticQuadricForm α β v₂ = 0 := p₂.2
    have hBv₁₂ : ellipticQuadricBilin α β v₁ v₂ ≠ 0 := fun h0 ↦
      hnadj ⟨fun h ↦ hne (Subtype.ext (by exact congrArg Subtype.val h)), h0⟩
    let u₀ : Fin 6 → F := (ellipticQuadricBilin α β v₁ v₂)⁻¹ • v₂
    have hu₀Q : ellipticQuadricForm α β u₀ = 0 := by
      rw [ellipticQuadricForm_smul, hv₂Q, mul_zero]
    have hvu : ellipticQuadricBilin α β v₁ u₀ = 1 := by
      rw [ellipticQuadricBilin_smul_right, inv_mul_cancel₀ hBv₁₂]
    have hnzW := card_orth_perp_nonzero hQ hv₁Q hu₀Q hvu
    let W := { w : Fin 6 → F //
      ellipticQuadricBilin α β v₁ w = 0 ∧ ellipticQuadricBilin α β u₀ w = 0 }
    let e_non : { w : W // ellipticQuadricForm α β w.1 = 0 ∧ w.1 ≠ 0 } ≃
        { x : Fin 6 → F // x ≠ 0 ∧ commonOrthoPred α β v₁ v₂ x } :=
      { toFun := fun ⟨w, hwQ, hw0⟩ ↦ ⟨w.1, hw0, hwQ, w.2.1,
          by
            have hv2_eq : v₂ = ellipticQuadricBilin α β v₁ v₂ • u₀ := by
              simp only [u₀, smul_smul, mul_inv_cancel₀ hBv₁₂, one_smul]
            rw [hv2_eq, ellipticQuadricBilin_smul_left, w.2.2, mul_zero],
          fun ⟨c, hc⟩ ↦ by
            have h0 : ellipticQuadricBilin α β u₀ w.1 = ellipticQuadricBilin α β u₀ (c • v₁) :=
              congrArg (ellipticQuadricBilin α β u₀) hc
            rw [w.2.2, ellipticQuadricBilin_smul_right, ellipticQuadricBilin_symm α β u₀ v₁,
              hvu, mul_one] at h0
            exact hw0 (by simpa [← h0] using hc),
          fun ⟨c, hc⟩ ↦ by
            have h0 : ellipticQuadricBilin α β v₁ w.1 = ellipticQuadricBilin α β v₁ (c • v₂) :=
              congrArg (ellipticQuadricBilin α β v₁) hc
            rw [w.2.1, ellipticQuadricBilin_smul_right] at h0
            have hc0 : c = 0 := (mul_eq_zero.mp h0.symm).resolve_right hBv₁₂
            exact hw0 (by simpa [hc0] using hc)⟩
        invFun := fun ⟨x, hx0, hQx, hB1x, hB2x, _, _⟩ ↦
          ⟨⟨x, hB1x, by rw [ellipticQuadricBilin_smul_left, hB2x, mul_zero]⟩, hQx, hx0⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    refine units_mul_cancel (F := F) ?_
    rw [card_commonNeighbors_mul_units_eq p₁ p₂, ← Fintype.card_congr e_non, hnzW]

end QuadricSRG

end Papers.arxiv_2510_16151
