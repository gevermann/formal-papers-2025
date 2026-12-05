module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.BananaTrick

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Homogeneous Quotients, Cartan Subspace, and Lattice Shapes on $\mathfrak{a}$

Under standard Lean axioms, this module formalizes the ambient homogeneous spaces, diagonal
subgroups, Cartan subspace $\mathfrak{a}$, exponential isomorphism $\exp : \mathfrak{a} \to A$,
isometric plane coordinates $\mathfrak{a} \simeq_{\ell_2} \mathbb{R}^2$, and lattice shape map from
Sections 1 and 2 of Nguyen-Thi Dang, Nihar Gargava, and Jialun Li, *Density of shapes of periodic
tori in the cubic case* (`arXiv:2502.12754`):

1. **Three-dimensional lattice quotient and space of Weyl chambers**:
   `SL3Quotient := SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3`, the positive diagonal subgroup
   `posDiagSubgroup` ($A$), the four-element diagonal sign subgroup `signDiagSubgroup` ($M$,
   `natCard_signDiagSubgroup`), and the Hausdorff $4$-fold quotient `WeylChamberSpace`
   ($M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$) with its continuous
   left $A$-action.
2. **Cartan subspace, exponential isomorphism, and isometric plane coordinates**:
   `CartanSubspace` ($\mathfrak{a} = \{v \in \mathbb{R}^3 \mid v_0 + v_1 + v_2 = 0\}$),
   `cartanExp` ($\exp : \mathfrak{a} \xrightarrow{\sim} A$), `cartanToEuclidean2`
   ($\mathfrak{a} \simeq_{\ell_2} \mathbb{R}^2$), `cartanToPlane`, and `cartanLatticeShape`.

## Main declarations

- `Papers.arxiv_2502_12754.SL3Quotient`, `Papers.arxiv_2502_12754.posDiagSubgroup`,
  `Papers.arxiv_2502_12754.signDiagSubgroup`, `Papers.arxiv_2502_12754.WeylChamberSpace`,
  `Papers.arxiv_2502_12754.toWeylChamberSpace`, `Papers.arxiv_2502_12754.weylMk`
- `Papers.arxiv_2502_12754.CartanSubspace`, `Papers.arxiv_2502_12754.cartanExp`,
  `Papers.arxiv_2502_12754.cartanToEuclidean2`, `Papers.arxiv_2502_12754.cartanToPlane`,
  `Papers.arxiv_2502_12754.cartanLatticeToPlane`, `Papers.arxiv_2502_12754.cartanLatticeShape`

## Source correspondence

- `shape-density-periodic-tori.tex` (`arXiv:2502.12754`):
  - Section 1 (lines 135–150) and Section 2.1–2.2 (lines 333–351, 389, 410–412): `SL3Quotient`,
    `posDiagSubgroup`, `signDiagSubgroup`, `WeylChamberSpace`, `CartanSubspace`, `cartanExp`,
    `cartanToEuclidean2`, `cartanToPlane`, `cartanLatticeShape`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Function Matrix Module Set Topology
open scoped MatrixGroups

/-! ### 1. `SL(3, ℝ) / SL(3, ℤ)`, diagonal subgroups `A` and `M`, and Weyl chamber space -/

/-- The homogeneous lattice quotient $\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$. -/
abbrev SL3Quotient : Type := SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3

private lemma eq_diagonal_of_offDiag_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j : Fin 3, i ≠ j → M i j = 0) : M = Matrix.diagonal (fun i ↦ M i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, h i j hij]

private lemma sl3_inv_coe_eq_diagonal {g : SL(3, ℝ)}
    (hg : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) :
    ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i ↦ ((g : Matrix (Fin 3) (Fin 3) ℝ) i i)⁻¹) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := g
  have hM : M = Matrix.diagonal (fun i ↦ M i i) := eq_diagonal_of_offDiag_zero hg
  have hne : ∀ i : Fin 3, M i i ≠ 0 := by
    have hd : ∏ k : Fin 3, M k k = 1 := by
      have h1 : M.det = 1 := g.2
      rwa [hM, Matrix.det_diagonal] at h1
    have hprod_ne : ∏ k : Fin 3, M k k ≠ 0 := by rw [hd]; exact one_ne_zero
    exact fun i ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hmul : M * Matrix.diagonal (fun i ↦ (M i i)⁻¹) = 1 := by
    nth_rw 1 [hM]; rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hne i]
    · simp [hij]
  have hinv_l : ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) * M = 1 := by
    exact_mod_cast congrArg Subtype.val (inv_mul_cancel g)
  calc ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)
      = ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
          (M * Matrix.diagonal (fun i ↦ (M i i)⁻¹)) := by rw [hmul, mul_one]
    _ = (((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) * M) *
          Matrix.diagonal (fun i ↦ (M i i)⁻¹) := by rw [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (M i i)⁻¹) := by rw [hinv_l, one_mul]

/-- The positive diagonal subgroup $A \le \mathrm{SL}(3, \mathbb{R})$ consisting of diagonal
matrices with strictly positive diagonal entries. -/
def posDiagSubgroup : Subgroup SL(3, ℝ) where
  carrier := {g : SL(3, ℝ) |
    (∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) ∧
      ∀ i : Fin 3, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) i i}
  one_mem' := ⟨fun i j hij ↦ by simp [hij], fun _ ↦ by simp⟩
  mul_mem' := by
    rintro g h ⟨hg0, hgp⟩ ⟨hh0, hhp⟩
    have hm : ((g * h : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal (fun i ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i i *
          (h : Matrix (Fin 3) (Fin 3) ℝ) i i) := by
      rw [SpecialLinearGroup.coe_mul]
      nth_rw 1 [eq_diagonal_of_offDiag_zero hg0]
      nth_rw 1 [eq_diagonal_of_offDiag_zero hh0]
      rw [Matrix.diagonal_mul_diagonal]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [hm]; simp [hij]
    · rw [hm]; simp [mul_pos (hgp i) (hhp i)]
  inv_mem' := by
    rintro g ⟨hg0, hgp⟩
    have hinv := sl3_inv_coe_eq_diagonal hg0
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [hinv]; simp [hij]
    · rw [hinv]; simp [hgp i]

@[simp, grind =] theorem mem_posDiagSubgroup_iff {g : SL(3, ℝ)} :
    g ∈ posDiagSubgroup ↔
      (∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) ∧
        ∀ i : Fin 3, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) i i := by
  rw [posDiagSubgroup]; rfl

/-- Constructs an element of `posDiagSubgroup` from three positive reals multiplying to `1`. -/
def mkPosDiag (d : Fin 3 → ℝ) (hpos : ∀ i, 0 < d i) (hprod : d 0 * d 1 * d 2 = 1) :
    posDiagSubgroup :=
  ⟨⟨Matrix.diagonal d, by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hprod⟩,
    ⟨fun i j hij ↦ by simp [hij], fun i ↦ by simpa using hpos i⟩⟩

@[simp, grind =] theorem mkPosDiag_coe_apply (d : Fin 3 → ℝ) (hpos : ∀ i, 0 < d i)
    (hprod : d 0 * d 1 * d 2 = 1) (i j : Fin 3) :
    ((mkPosDiag d hpos hprod : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      Matrix.diagonal d i j := by
  rw [mkPosDiag]

/-- The finite diagonal sign subgroup $M \le \mathrm{SL}(3, \mathbb{R})$ with entries in
$\{\pm 1\}$. -/
def signDiagSubgroup : Subgroup SL(3, ℝ) where
  carrier := {g : SL(3, ℝ) |
    (∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) ∧
      ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℝ) i i = 1 ∨
        (g : Matrix (Fin 3) (Fin 3) ℝ) i i = -1}
  one_mem' := ⟨fun i j hij ↦ by simp [hij], fun _ ↦ Or.inl (by simp)⟩
  mul_mem' := by
    rintro g h ⟨hg0, hgs⟩ ⟨hh0, hhs⟩
    have hm : ((g * h : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal (fun i ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i i *
          (h : Matrix (Fin 3) (Fin 3) ℝ) i i) := by
      rw [SpecialLinearGroup.coe_mul]
      nth_rw 1 [eq_diagonal_of_offDiag_zero hg0]
      nth_rw 1 [eq_diagonal_of_offDiag_zero hh0]
      rw [Matrix.diagonal_mul_diagonal]
    refine ⟨fun i j hij ↦ by rw [hm]; simp [hij], fun i ↦ ?_⟩
    rw [hm]; simp only [Matrix.diagonal_apply_eq]
    rcases hgs i with h1 | h1 <;> rcases hhs i with h2 | h2 <;> simp [h1, h2]
  inv_mem' := by
    rintro g ⟨hg0, hgs⟩
    have hinv := sl3_inv_coe_eq_diagonal hg0
    refine ⟨fun i j hij ↦ by rw [hinv]; simp [hij], fun i ↦ ?_⟩
    rw [hinv]; simp only [Matrix.diagonal_apply_eq]
    rcases hgs i with h1 | h1 <;> simp [h1]

@[simp, grind =] theorem mem_signDiagSubgroup_iff {g : SL(3, ℝ)} :
    g ∈ signDiagSubgroup ↔
      (∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) ∧
        ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℝ) i i = 1 ∨
          (g : Matrix (Fin 3) (Fin 3) ℝ) i i = -1 := by
  rw [signDiagSubgroup]; rfl

/-- Constructs an element of `signDiagSubgroup` from $\pm 1$ signs multiplying to $1$. -/
def mkSignDiag (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hprod : ε 0 * ε 1 * ε 2 = 1) :
    signDiagSubgroup :=
  ⟨⟨Matrix.diagonal ε, by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hprod⟩,
    ⟨fun i j hij ↦ by simp [hij], fun i ↦ by simpa using hε i⟩⟩

@[simp, grind =] theorem mkSignDiag_coe_apply (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hprod : ε 0 * ε 1 * ε 2 = 1) (i j : Fin 3) :
    ((mkSignDiag ε hε hprod : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      Matrix.diagonal ε i j := by
  rw [mkSignDiag]

/-- Multiplication in `posDiagSubgroup` is commutative. -/
theorem posDiag_mul_comm (a b : posDiagSubgroup) : a * b = b * a := by
  apply Subtype.ext; apply SpecialLinearGroup.ext
  intro i j
  have ha := eq_diagonal_of_offDiag_zero (mem_posDiagSubgroup_iff.mp a.2).1
  have hb := eq_diagonal_of_offDiag_zero (mem_posDiagSubgroup_iff.mp b.2).1
  change (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((b : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j =
    (((b : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j
  rw [ha, hb, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij]

/-- Elements of $A$ and $M$ commute in $\mathrm{SL}(3, \mathbb{R})$. -/
theorem posDiag_coe_mul_signDiag_coe (a : posDiagSubgroup) (m : signDiagSubgroup) :
    (a : SL(3, ℝ)) * (m : SL(3, ℝ)) = (m : SL(3, ℝ)) * (a : SL(3, ℝ)) := by
  apply SpecialLinearGroup.ext
  intro i j
  have ha := eq_diagonal_of_offDiag_zero (mem_posDiagSubgroup_iff.mp a.2).1
  have hm := eq_diagonal_of_offDiag_zero (mem_signDiagSubgroup_iff.mp m.2).1
  change (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j =
    (((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j
  rw [ha, hm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij]

/-- Equivalence between `signDiagSubgroup` and `Bool × Bool` witnessing $|M| = 4$. -/
def signDiagEquivBoolProd : signDiagSubgroup ≃ Bool × Bool where
  toFun m :=
    (decide (((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = -1),
      decide (((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = -1))
  invFun p :=
    let s0 : ℝ := if p.1 then -1 else 1
    let s1 : ℝ := if p.2 then -1 else 1
    mkSignDiag ![s0, s1, s0 * s1]
      (fun i ↦ by
        fin_cases i <;> dsimp [s0, s1]
        · cases p.1 <;> simp
        · cases p.2 <;> simp
        · cases p.1 <;> cases p.2 <;> simp)
      (by dsimp [s0, s1]; cases p.1 <;> cases p.2 <;> norm_num)
  left_inv m := by
    apply Subtype.ext; apply SpecialLinearGroup.ext
    intro i j
    obtain ⟨hm0, hms⟩ := mem_signDiagSubgroup_iff.mp m.2
    have hdet : ((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 0 0 *
        ((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
        ((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by
      have hd : ((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := (m : SL(3, ℝ)).2
      rw [eq_diagonal_of_offDiag_zero hm0, Matrix.det_diagonal, Fin.prod_univ_three] at hd
      exact hd
    have h0 := hms 0; have h1 := hms 1; have h2 := hms 2
    by_cases hij : i = j
    · subst hij
      rw [mkSignDiag_coe_apply, Matrix.diagonal_apply_eq]
      dsimp only
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · fin_cases i <;> norm_num [h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
      · fin_cases i <;> norm_num [h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
      · fin_cases i <;> norm_num [h0, h1, h2]
      · fin_cases i <;> norm_num [h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
    · rw [mkSignDiag_coe_apply, Matrix.diagonal_apply_ne _ hij, hm0 i j hij]
  right_inv := by
    rintro ⟨b0, b1⟩
    cases b0 <;> cases b1 <;>
      simp only [mkSignDiag_coe_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num

/-- The diagonal sign subgroup $M$ is finite. -/
instance instFiniteSignDiagSubgroup : Finite signDiagSubgroup :=
  Finite.of_equiv (Bool × Bool) signDiagEquivBoolProd.symm

/-- The diagonal sign subgroup $M$ has cardinality $4$. -/
theorem natCard_signDiagSubgroup : Nat.card signDiagSubgroup = 4 := by
  rw [Nat.card_congr signDiagEquivBoolProd]; simp

/-- The space of Weyl chambers
$M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$. -/
abbrev WeylChamberSpace : Type :=
  MulAction.orbitRel.Quotient signDiagSubgroup SL3Quotient

/-- The $4$-fold covering quotient map
$\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z}) \to
M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$. -/
def toWeylChamberSpace : SL3Quotient → WeylChamberSpace := Quotient.mk''

/-- Double-coset projection $\mathrm{SL}(3, \mathbb{R}) \to
M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$. -/
def weylMk (g : SL(3, ℝ)) : WeylChamberSpace := toWeylChamberSpace (QuotientGroup.mk g)

theorem weylMk_def (g : SL(3, ℝ)) : weylMk g = toWeylChamberSpace (QuotientGroup.mk g) := by
  rw [weylMk]

theorem surjective_toWeylChamberSpace : Surjective toWeylChamberSpace := by
  rw [toWeylChamberSpace]; exact Quotient.mk''_surjective

theorem surjective_weylMk : Surjective weylMk :=
  surjective_toWeylChamberSpace.comp QuotientGroup.mk_surjective

theorem continuous_toWeylChamberSpace : Continuous toWeylChamberSpace := by
  rw [toWeylChamberSpace]; exact continuous_quotient_mk'

theorem isQuotientMap_toWeylChamberSpace : IsQuotientMap toWeylChamberSpace := by
  rw [toWeylChamberSpace]; exact isQuotientMap_quot_mk

@[simp, grind =] theorem toWeylChamberSpace_eq_iff {x y : SL3Quotient} :
    toWeylChamberSpace x = toWeylChamberSpace y ↔
      ∃ m : signDiagSubgroup, (m : SL(3, ℝ)) • x = y := by
  rw [toWeylChamberSpace, Quotient.eq'']
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m⁻¹, by simp [Subgroup.smul_def, smul_smul]⟩
  · rintro ⟨m, rfl⟩; exact ⟨m⁻¹, by simp [Subgroup.smul_def, smul_smul]⟩

theorem weylMk_eq_iff {g h : SL(3, ℝ)} :
    weylMk g = weylMk h ↔
      ∃ m : signDiagSubgroup, ∃ γ : SL(3, ℤ),
        (m : SL(3, ℝ)) * g = h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
  rw [weylMk_def, weylMk_def, toWeylChamberSpace_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    change QuotientGroup.mk ((m : SL(3, ℝ)) * g) = QuotientGroup.mk h at hm
    rw [QuotientGroup.eq] at hm
    rcases (mem_specialLinearIntSubgroup_iff _).mp hm with ⟨γ, hγ⟩
    refine ⟨m, γ⁻¹, ?_⟩
    have hmul : h = (m : SL(3, ℝ)) * g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ :=
      eq_mul_of_inv_mul_eq hγ.symm
    calc (m : SL(3, ℝ)) * g
        = h * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹ :=
          eq_mul_inv_of_mul_eq hmul.symm
      _ = h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ := by simp
  · rintro ⟨m, γ, hγ⟩
    refine ⟨m, ?_⟩
    change QuotientGroup.mk ((m : SL(3, ℝ)) * g) = QuotientGroup.mk h
    rw [QuotientGroup.eq]
    refine (mem_specialLinearIntSubgroup_iff _).mpr ⟨γ⁻¹, ?_⟩
    rw [map_inv, hγ]; group

/-- `toWeylChamberSpace` is an open map. -/
theorem isOpenMap_toWeylChamberSpace : IsOpenMap toWeylChamberSpace := by
  intro U hU
  rw [← isQuotientMap_toWeylChamberSpace.isOpen_preimage]
  have hpre : toWeylChamberSpace ⁻¹' (toWeylChamberSpace '' U) =
      ⋃ m : signDiagSubgroup, (fun x : SL3Quotient ↦ (m : SL(3, ℝ)) • x) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, toWeylChamberSpace_eq_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hyU, m, rfl⟩; exact ⟨m⁻¹, by simpa [smul_smul] using hyU⟩
    · rintro ⟨m, hm⟩; exact ⟨(m : SL(3, ℝ)) • x, hm, m⁻¹, by simp [smul_smul]⟩
  rw [hpre]
  exact isOpen_iUnion fun m ↦ hU.preimage (continuous_const_smul _)

/-- The space of Weyl chambers
$M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ is Hausdorff. -/
instance instT2SpaceWeylChamberSpace : T2Space WeylChamberSpace where
  t2 z₁ z₂ hne := by
    obtain ⟨x₁, rfl⟩ := surjective_toWeylChamberSpace z₁
    obtain ⟨x₂, rfl⟩ := surjective_toWeylChamberSpace z₂
    have hx_disj : ∀ m : signDiagSubgroup, (m : SL(3, ℝ)) • x₁ ≠ x₂ := fun m hm ↦
      hne (toWeylChamberSpace_eq_iff.mpr ⟨m, hm⟩)
    choose U V hU hV hxU hxV hUV using fun m : signDiagSubgroup ↦ t2_separation (hx_disj m)
    let U₀ : Set SL3Quotient :=
      ⋂ m : signDiagSubgroup, (fun x : SL3Quotient ↦ (m : SL(3, ℝ)) • x) ⁻¹' U m
    let V₀ : Set SL3Quotient := ⋂ m : signDiagSubgroup, V m
    have hU₀_open : IsOpen U₀ :=
      isOpen_iInter_of_finite fun m ↦ (hU m).preimage (continuous_const_smul _)
    have hV₀_open : IsOpen V₀ := isOpen_iInter_of_finite hV
    refine ⟨toWeylChamberSpace '' U₀, toWeylChamberSpace '' V₀,
      isOpenMap_toWeylChamberSpace U₀ hU₀_open, isOpenMap_toWeylChamberSpace V₀ hV₀_open,
      ⟨x₁, Set.mem_iInter.mpr fun m ↦ hxU m, rfl⟩,
      ⟨x₂, Set.mem_iInter.mpr fun m ↦ hxV m, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    obtain ⟨m, rfl⟩ := toWeylChamberSpace_eq_iff.mp huv.symm
    exact Set.disjoint_left.mp (hUV m) (Set.mem_iInter.mp hu m) (Set.mem_iInter.mp hv m)

/-- Left action of $A$ (`posDiagSubgroup`) on `WeylChamberSpace`. -/
instance instMulActionPosDiagWeylChamberSpace : MulAction posDiagSubgroup WeylChamberSpace where
  smul a := Quotient.map' (fun x : SL3Quotient ↦ (a : SL(3, ℝ)) • x) fun x y hxy ↦ by
    rcases hxy with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    change (m : SL(3, ℝ)) • ((a : SL(3, ℝ)) • y) = (a : SL(3, ℝ)) • ((m : SL(3, ℝ)) • y)
    rw [smul_smul, smul_smul, posDiag_coe_mul_signDiag_coe]
  one_smul z := by
    obtain ⟨x, rfl⟩ := surjective_toWeylChamberSpace z
    change toWeylChamberSpace ((1 : SL(3, ℝ)) • x) = toWeylChamberSpace x
    simp
  mul_smul a b z := by
    obtain ⟨x, rfl⟩ := surjective_toWeylChamberSpace z
    change toWeylChamberSpace (((a * b : posDiagSubgroup) : SL(3, ℝ)) • x) =
      toWeylChamberSpace ((a : SL(3, ℝ)) • ((b : SL(3, ℝ)) • x))
    rw [Subgroup.coe_mul, mul_smul]

@[simp, grind =] theorem posDiag_smul_toWeylChamberSpace (a : posDiagSubgroup) (x : SL3Quotient) :
    a • toWeylChamberSpace x = toWeylChamberSpace ((a : SL(3, ℝ)) • x) := by
  rw [toWeylChamberSpace]; rfl

@[simp, grind =] theorem posDiag_smul_weylMk (a : posDiagSubgroup) (g : SL(3, ℝ)) :
    a • weylMk g = weylMk ((a : SL(3, ℝ)) * g) := by
  rw [weylMk_def, weylMk_def, posDiag_smul_toWeylChamberSpace]; rfl

/-- The left action of $A$ on `WeylChamberSpace` is jointly continuous. -/
instance instContinuousSMulPosDiagWeylChamberSpace :
    ContinuousSMul posDiagSubgroup WeylChamberSpace where
  continuous_smul := by
    let pMap : posDiagSubgroup × SL3Quotient → posDiagSubgroup × WeylChamberSpace :=
      Prod.map id toWeylChamberSpace
    have hopen : IsOpenMap pMap := IsOpenMap.id.prodMap isOpenMap_toWeylChamberSpace
    have hcont : Continuous pMap := continuous_id.prodMap continuous_toWeylChamberSpace
    have hsurj : Surjective pMap := surjective_id.prodMap surjective_toWeylChamberSpace
    rw [(hopen.isQuotientMap hcont hsurj).continuous_iff]
    have hEq : (fun p : posDiagSubgroup × WeylChamberSpace ↦ p.1 • p.2) ∘ pMap =
        fun p : posDiagSubgroup × SL3Quotient ↦ toWeylChamberSpace ((p.1 : SL(3, ℝ)) • p.2) := by
      ext ⟨a, x⟩; exact posDiag_smul_toWeylChamberSpace a x
    rw [hEq]
    exact continuous_toWeylChamberSpace.comp
      ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)

/-! ### 2. Cartan subspace $\mathfrak{a}$, exponential map $\exp$, and isometric plane map -/

/-- The trace-zero Cartan subspace
$\mathfrak{a} = \{v \in \mathbb{R}^3 \mid v_0 + v_1 + v_2 = 0\}$ equipped with the induced
Euclidean metric. -/
def CartanSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {v : EuclideanSpace ℝ (Fin 3) | v 0 + v 1 + v 2 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change (u + v) 0 + (u + v) 1 + (u + v) 2 = 0
    have hu' : u 0 + u 1 + u 2 = 0 := hu
    have hv' : v 0 + v 1 + v 2 = 0 := hv
    simp only [PiLp.add_apply]; linarith
  smul_mem' c {v} hv := by
    change (c • v) 0 + (c • v) 1 + (c • v) 2 = 0
    have hv' : v 0 + v 1 + v 2 = 0 := hv
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc c * v 0 + c * v 1 + c * v 2 = c * (v 0 + v 1 + v 2) := by ring
      _ = 0 := by rw [hv', mul_zero]

@[simp, grind =] theorem mem_cartanSubspace_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ CartanSubspace ↔ v 0 + v 1 + v 2 = 0 := by
  rw [CartanSubspace]; rfl

/-- Constructs a vector in `CartanSubspace` from three real coordinates summing to `0`. -/
def mkCartan (x₀ x₁ x₂ : ℝ) (h : x₀ + x₁ + x₂ = 0) : CartanSubspace :=
  ⟨WithLp.toLp 2 ![x₀, x₁, x₂], by simpa [mem_cartanSubspace_iff] using h⟩

@[simp, grind =] theorem mkCartan_apply_zero (x₀ x₁ x₂ : ℝ) (h : x₀ + x₁ + x₂ = 0) :
    (mkCartan x₀ x₁ x₂ h : EuclideanSpace ℝ (Fin 3)) 0 = x₀ := by
  rw [mkCartan]; rfl

@[simp, grind =] theorem mkCartan_apply_one (x₀ x₁ x₂ : ℝ) (h : x₀ + x₁ + x₂ = 0) :
    (mkCartan x₀ x₁ x₂ h : EuclideanSpace ℝ (Fin 3)) 1 = x₁ := by
  rw [mkCartan]; rfl

@[simp, grind =] theorem mkCartan_apply_two (x₀ x₁ x₂ : ℝ) (h : x₀ + x₁ + x₂ = 0) :
    (mkCartan x₀ x₁ x₂ h : EuclideanSpace ℝ (Fin 3)) 2 = x₂ := by
  rw [mkCartan]; rfl

/-- Exponential homomorphism $\exp : \mathfrak{a} \to A$ sending $(v_0, v_1, v_2)$ to
$\mathrm{diag}(e^{v_0}, e^{v_1}, e^{v_2})$. -/
def cartanExp (v : CartanSubspace) : posDiagSubgroup :=
  mkPosDiag (fun i ↦ Real.exp ((v : EuclideanSpace ℝ (Fin 3)) i))
    (fun i ↦ Real.exp_pos _)
    (by rw [← Real.exp_add, ← Real.exp_add, mem_cartanSubspace_iff.mp v.2, Real.exp_zero])

@[simp, grind =] theorem cartanExp_coe_apply (v : CartanSubspace) (i j : Fin 3) :
    ((cartanExp v : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i j =
      Matrix.diagonal (fun k ↦ Real.exp ((v : EuclideanSpace ℝ (Fin 3)) k)) i j := by
  rw [cartanExp, mkPosDiag_coe_apply]

@[simp, grind =] theorem cartanExp_zero : cartanExp 0 = 1 := by
  apply Subtype.ext; apply SpecialLinearGroup.ext
  intro i j; rw [cartanExp_coe_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp, grind =] theorem cartanExp_add (u v : CartanSubspace) :
    cartanExp (u + v) = cartanExp u * cartanExp v := by
  apply Subtype.ext; apply SpecialLinearGroup.ext
  intro i j
  change ((cartanExp (u + v) : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i j =
    (((cartanExp u : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((cartanExp v : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j
  rw [cartanExp_coe_apply]
  have hu : ((cartanExp u : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun k ↦ Real.exp ((u : EuclideanSpace ℝ (Fin 3)) k)) := by
    ext r s; exact cartanExp_coe_apply u r s
  have hv : ((cartanExp v : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun k ↦ Real.exp ((v : EuclideanSpace ℝ (Fin 3)) k)) := by
    ext r s; exact cartanExp_coe_apply v r s
  rw [hu, hv, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [Real.exp_add]
  · simp [hij]

@[simp, grind =] theorem cartanExp_neg (v : CartanSubspace) : cartanExp (-v) = (cartanExp v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cartanExp_add, neg_add_cancel, cartanExp_zero]

@[simp, grind =] theorem cartanExp_sub (u v : CartanSubspace) :
    cartanExp (u - v) = cartanExp u * (cartanExp v)⁻¹ := by
  rw [sub_eq_add_neg, cartanExp_add, cartanExp_neg]

/-- `cartanExp` is injective. -/
theorem cartanExp_injective : Injective cartanExp := by
  intro u v huv
  apply Subtype.ext; ext i
  have h := congrArg
    (fun x : posDiagSubgroup ↦ ((x : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i i) huv
  simp only [cartanExp_coe_apply, Matrix.diagonal_apply_eq] at h
  exact Real.exp_injective h

/-- `cartanExp` is surjective onto `posDiagSubgroup`. -/
theorem cartanExp_surjective : Surjective cartanExp := by
  intro a
  obtain ⟨ha0, hap⟩ := mem_posDiagSubgroup_iff.mp a.2
  have hdet : ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 0 0 *
      ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
      ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by
    have hd : ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := (a : SL(3, ℝ)).2
    rw [eq_diagonal_of_offDiag_zero ha0, Matrix.det_diagonal, Fin.prod_univ_three] at hd
    exact hd
  have hsum : Real.log (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 0 0) +
      Real.log (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1) +
      Real.log (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 2 2) = 0 := by
    rw [← Real.log_mul (hap 0).ne' (hap 1).ne',
      ← Real.log_mul (mul_pos (hap 0) (hap 1)).ne' (hap 2).ne', hdet, Real.log_one]
  refine ⟨mkCartan (Real.log (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 0 0))
    (Real.log (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 1 1))
    (Real.log (((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) 2 2)) hsum, ?_⟩
  apply Subtype.ext; apply SpecialLinearGroup.ext
  intro i j
  rw [cartanExp_coe_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]
    fin_cases i <;> simp [Real.exp_log (hap _)]
  · rw [Matrix.diagonal_apply_ne _ hij, ha0 i j hij]

/-- `cartanExp` is continuous. -/
theorem continuous_cartanExp : Continuous cartanExp := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hcoord (k : Fin 3) :
      Continuous (fun v : CartanSubspace ↦ (v : EuclideanSpace ℝ (Fin 3)) k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact Real.continuous_exp.comp (hcoord i)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

/-- Isometric linear equivalence $\mathfrak{a} \simeq_{\ell_2} \mathbb{R}^2$ given by the
orthonormal basis $e_0 = \frac{1}{\sqrt{2}}(-1, 1, 0)$, $e_1 = \frac{1}{\sqrt{6}}(-1, -1, 2)$. -/
def cartanToEuclidean2 : CartanSubspace ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2
      ![((v : EuclideanSpace ℝ (Fin 3)) 1 - (v : EuclideanSpace ℝ (Fin 3)) 0) / Real.sqrt 2,
        3 * (v : EuclideanSpace ℝ (Fin 3)) 2 / Real.sqrt 6]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
    invFun := fun w ↦ mkCartan
      (-w 0 / Real.sqrt 2 - w 1 / Real.sqrt 6)
      (w 0 / Real.sqrt 2 - w 1 / Real.sqrt 6)
      (2 * w 1 / Real.sqrt 6)
      (by ring)
    left_inv := fun v ↦ by
      have hv := mem_cartanSubspace_iff.mp v.2
      apply Subtype.ext; ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, mkCartan_apply_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [neg_div, div_div, div_div, Real.mul_self_sqrt (by norm_num),
          Real.mul_self_sqrt (by norm_num)]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, mkCartan_apply_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_div, div_div, Real.mul_self_sqrt (by norm_num),
          Real.mul_self_sqrt (by norm_num)]
        linarith
      · simp only [Fin.reduceFinMk, Fin.isValue, mkCartan_apply_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_div_assoc, div_div, Real.mul_self_sqrt (by norm_num)]
        ring
    right_inv := fun w ↦ by
      have h6ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          mkCartan_apply_one, mkCartan_apply_zero]
        field_simp [h2ne, h6ne]
        rw [Real.sq_sqrt (by norm_num)]
        ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          mkCartan_apply_two]
        rw [mul_div_assoc, div_div, Real.mul_self_sqrt (by norm_num)]
        ring
    norm_map' := fun v ↦ by
      have hv := mem_cartanSubspace_iff.mp v.2
      have hv2 : (v : EuclideanSpace ℝ (Fin 3)) 2 =
          -((v : EuclideanSpace ℝ (Fin 3)) 0 + (v : EuclideanSpace ℝ (Fin 3)) 1) := by linarith
      change ‖(WithLp.toLp 2
          ![((v : EuclideanSpace ℝ (Fin 3)) 1 - (v : EuclideanSpace ℝ (Fin 3)) 0) / Real.sqrt 2,
            3 * (v : EuclideanSpace ℝ (Fin 3)) 2 / Real.sqrt 6] :
            EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [div_pow, div_pow, mul_pow, h2, h6, hv2]
      ring }

@[simp, grind =] theorem cartanToEuclidean2_apply_zero (v : CartanSubspace) :
    cartanToEuclidean2 v 0 =
      ((v : EuclideanSpace ℝ (Fin 3)) 1 - (v : EuclideanSpace ℝ (Fin 3)) 0) / Real.sqrt 2 := by
  rw [cartanToEuclidean2]; rfl

@[simp, grind =] theorem cartanToEuclidean2_apply_one (v : CartanSubspace) :
    cartanToEuclidean2 v 1 =
      3 * (v : EuclideanSpace ℝ (Fin 3)) 2 / Real.sqrt 6 := by
  rw [cartanToEuclidean2]; rfl

/-- Continuous linear coordinate equivalence $\mathfrak{a} \simeq \mathbb{R}^2$ (`Fin 2 → ℝ`). -/
def cartanToPlane : CartanSubspace ≃L[ℝ] (Fin 2 → ℝ) :=
  cartanToEuclidean2.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 2) ℝ)

@[simp, grind =] theorem cartanToPlane_apply_zero (v : CartanSubspace) :
    cartanToPlane v 0 =
      ((v : EuclideanSpace ℝ (Fin 3)) 1 - (v : EuclideanSpace ℝ (Fin 3)) 0) / Real.sqrt 2 := by
  rw [cartanToPlane]; rfl

@[simp, grind =] theorem cartanToPlane_apply_one (v : CartanSubspace) :
    cartanToPlane v 1 =
      3 * (v : EuclideanSpace ℝ (Fin 3)) 2 / Real.sqrt 6 := by
  rw [cartanToPlane]; rfl

theorem finrank_cartanSubspace : Module.finrank ℝ CartanSubspace = 2 := by
  rw [cartanToEuclidean2.toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]

/-- Pushforward of a $\mathbb{Z}$-submodule $L \le \mathfrak{a}$ to $\mathbb{R}^2$ along
`cartanToPlane`. -/
def cartanLatticeToPlane (L : Submodule ℤ CartanSubspace) : Submodule ℤ (Fin 2 → ℝ) :=
  L.map (cartanToPlane.toLinearEquiv.restrictScalars ℤ).toLinearMap

@[simp, grind =] theorem mem_cartanLatticeToPlane_iff {L : Submodule ℤ CartanSubspace}
    {w : Fin 2 → ℝ} :
    w ∈ cartanLatticeToPlane L ↔ ∃ v ∈ L, cartanToPlane v = w := by
  rw [cartanLatticeToPlane]; rfl

instance instDiscreteTopologyCartanLatticeToPlane (L : Submodule ℤ CartanSubspace)
    [DiscreteTopology L] : DiscreteTopology (cartanLatticeToPlane L) := by
  have hmem : ∀ y : cartanLatticeToPlane L, cartanToPlane.symm y.1 ∈ L := fun y ↦ by
    rcases mem_cartanLatticeToPlane_iff.mp y.2 with ⟨v, hv, hvy⟩
    rw [← hvy]
    simpa using hv
  exact DiscreteTopology.of_continuous_injective
    (f := fun y : cartanLatticeToPlane L ↦ (⟨cartanToPlane.symm y.1, hmem y⟩ : L))
    ((cartanToPlane.symm.continuous.comp continuous_subtype_val).subtype_mk hmem)
    (fun _ _ hab ↦ Subtype.ext (cartanToPlane.symm.injective (congrArg Subtype.val hab)))

instance instIsZLatticeCartanLatticeToPlane (L : Submodule ℤ CartanSubspace)
    [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (cartanLatticeToPlane L) where
  span_top := by
    rw [eq_top_iff]
    intro w _
    have hv : cartanToPlane.symm w ∈ Submodule.span ℝ (L : Set CartanSubspace) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L)]; trivial
    have hmap := Submodule.mem_map_of_mem (f := cartanToPlane.toLinearMap) hv
    rw [Submodule.map_span] at hmap
    have himg : cartanToPlane.toLinearMap '' (L : Set CartanSubspace) =
        (cartanLatticeToPlane L : Set (Fin 2 → ℝ)) := by
      ext u; simp [mem_cartanLatticeToPlane_iff]
    rw [himg] at hmap
    simpa using hmap

/-- Shape $[L] \in \mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ of a full discrete
$\mathbb{Z}$-lattice $L \le \mathfrak{a}$ (Definition 2.3, `de:shape`). -/
def cartanLatticeShape (L : Submodule ℤ CartanSubspace) [DiscreteTopology L] [IsZLattice ℝ L] :
    SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2 :=
  planarLatticeShape (cartanLatticeToPlane L)

theorem cartanLatticeShape_def (L : Submodule ℤ CartanSubspace) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    cartanLatticeShape L = planarLatticeShape (cartanLatticeToPlane L) := by
  rw [cartanLatticeShape]

end Papers.arxiv_2502_12754
