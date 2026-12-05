module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Ternary associator,
   ternary commutator and ternary Lie algebra at cube roots of unity", arXiv:2503.15919,
   https://arxiv.org/abs/2503.15919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2503_15919.MatrixRealizations

/-!
# Two-Dimensional Ternary Lie Algebras and the $\mathrm{GL}_2(\mathbb{C})$ Representation

This file formalizes the first half of Section 5 (`abramov.tex`, lines 639–765, Eqs. (40)–(48)) of
Viktor Abramov's paper *Ternary associator, ternary commutator and ternary Lie algebra at cube roots
of unity* (`arXiv:2503.15919`):

1. **Four-parameter structure-constant model on `ℂ^2` (Eqs. (40)–(47))**:
   - `twoDimStructConst ω c` and `twoDimBracket ω c` parameterized by
     `c = (c 0, c 1, c 2, c 3) = (C^1_{121}, C^2_{121}, C^1_{212}, C^2_{212}) : Fin 4 → ℂ`.
   - Cyclic-sum identities (Eq. (44), `twoDimStructConst_cyclic_sums`) and proof that the
     `GA(1,5)`-identity holds automatically for every `c : Fin 4 → ℂ`
     (`twoDimBracket_ga15_identity`, Eqs. (45)–(47)), yielding a genuine
     `TernaryLieAlgebra ω (Fin 2 → ℂ)` (`twoDimLieAlgebra`).
   - Coordinate reconstruction (`exists_twoDimBracket_equiv`) showing every 2-dimensional ternary
     `ω`-Lie algebra is isomorphic to `twoDimBracket ω c` for some `c : Fin 4 → ℂ`.
2. **`GL_2(ℂ)` basis-change representation and `ℂ^4 = 𝒲 ⊕ 𝒱` decomposition (Eq. (48))**:
   - Basis-change action `gl2TransformParams A c` (`A ∈ GL_2(ℂ)`, Eq. (48)) and explicit
     `TernaryLieEquiv ω` between `twoDimBracket ω c` and `twoDimBracket ω (gl2TransformParams A c)`
     (`gl2TransformParams_equiv`).
   - Direct-sum decomposition `ℂ^4 = 𝒲 ⊕ 𝒱` (`isCompl_subspaceW_subspaceV`) where
     `𝒲 = {c | c 0 = c 3}` and `𝒱 = span {(1, 0, 0, -1)}`, invariance of `𝒲` and `𝒱`,
     determinant scaling `(gl2TransformParams A c) 0 - (gl2TransformParams A c) 3 =
     (A.det)⁻¹ * (c 0 - c 3)`, and the absolute `GL_2(ℂ)`-invariant
     `discriminantRatio c = ((c 0 + c 3)^2 - 4 c 1 c 2) / (c 0 - c 3)^2` for `c 0 ≠ c 3`
     (`discriminantRatio_gl2TransformParams`).

## Source correspondence

Compiled source `abramov.tex` (`arXiv:2503.15919`):
- Section 5 (`abramov.tex`, lines 639–765, Eqs. (40)–(48)):
  `twoDimStructConst`, `twoDimBracket`, `twoDimStructConst_cyclic_sums`,
  `twoDimBracket_basis_eval`, `twoDimBracket_ga15_identity`, `twoDimLieAlgebra`,
  `exists_twoDimBracket_equiv`, `gl2TransformParams`, `gl2TransformParams_equiv`, `subspaceW`,
  `subspaceV`, `isCompl_subspaceW_subspaceV`, `gl2TransformParams_mem_W`,
  `gl2TransformParams_V_vec`, `gl2TransformParams_diff`, `discriminantRatio`,
  `discriminantRatio_gl2TransformParams`.

## Formalization Notes

None in Eqs. (40)–(48) (see `Classification2D.lean` for the mixed-coset omission in Theorem 2).
-/

@[expose] public section

namespace Papers.arxiv_2503_15919

open scoped Ternar

/-! ### 1. Four-Parameter Structure-Constant Model on $\mathbb{C}^2$ (Eqs. (40)–(47)) -/

section FourParameterModel

/-- Structure constants `C^m_{ijk}` on `ℂ^2` parameterized by
`c = (c 0, c 1, c 2, c 3) = (C^1_{121}, C^2_{121}, C^1_{212}, C^2_{212})` via the `ω`-skew-symmetry
relations (Eqs. (40)–(43) of Abramov, `abramov.tex`, lines 641–659). -/
def twoDimStructConst (ω : ℂ) (c : Fin 4 → ℂ) (i j k m : Fin 2) : ℂ :=
  let v121 : ℂ := if m = 0 then c 0 else c 1
  let v212 : ℂ := if m = 0 then c 2 else c 3
  if (i, j, k) = (0, 1, 0) then v121
  else if (i, j, k) = (1, 0, 0) then star ω * v121
  else if (i, j, k) = (0, 0, 1) then ω * v121
  else if (i, j, k) = (1, 0, 1) then v212
  else if (i, j, k) = (0, 1, 1) then star ω * v212
  else if (i, j, k) = (1, 1, 0) then ω * v212
  else 0

/-- Definitional expansion of `twoDimStructConst`. -/
theorem twoDimStructConst_def (ω : ℂ) (c : Fin 4 → ℂ) (i j k m : Fin 2) :
    twoDimStructConst ω c i j k m =
      let v121 : ℂ := if m = 0 then c 0 else c 1
      let v212 : ℂ := if m = 0 then c 2 else c 3
      if (i, j, k) = (0, 1, 0) then v121
      else if (i, j, k) = (1, 0, 0) then star ω * v121
      else if (i, j, k) = (0, 0, 1) then ω * v121
      else if (i, j, k) = (1, 0, 1) then v212
      else if (i, j, k) = (0, 1, 1) then star ω * v212
      else if (i, j, k) = (1, 1, 0) then ω * v212
      else 0 := rfl

/-- Ternary bracket on `ℂ^2` (`Fin 2 → ℂ`) determined by `twoDimStructConst ω c` (Eq. (41)). -/
def twoDimBracket (ω : ℂ) (c : Fin 4 → ℂ) (x y z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun m ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    x i * y j * z k * twoDimStructConst ω c i j k m

/-- Definitional expansion of `twoDimBracket`. -/
theorem twoDimBracket_def (ω : ℂ) (c : Fin 4 → ℂ) (x y z : Fin 2 → ℂ) (m : Fin 2) :
    twoDimBracket ω c x y z m =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        x i * y j * z k * twoDimStructConst ω c i j k m := rfl

/-- Cyclic-sum identities (Eq. (44) of Abramov, `abramov.tex`, line 662):
`C^m_{121} + C^m_{211} + C^m_{112} = 0` and `C^m_{212} + C^m_{221} + C^m_{122} = 0`. -/
theorem twoDimStructConst_cyclic_sums {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (m : Fin 2) :
    (twoDimStructConst ω c 0 1 0 m + twoDimStructConst ω c 1 0 0 m +
        twoDimStructConst ω c 0 0 1 m = 0) ∧
      (twoDimStructConst ω c 1 0 1 m + twoDimStructConst ω c 0 1 1 m +
        twoDimStructConst ω c 1 1 0 m = 0) := by
  have hs : star ω = -1 - ω := by linear_combination hω.one_add_add_star
  fin_cases m <;>
    (simp [twoDimStructConst, hs]; constructor <;> ring)

/-- Basis evaluation `[e₀, e₁, e₀] = ![c 0, c 1]` and `[e₁, e₀, e₁] = ![c 2, c 3]` (Eq. (41)). -/
theorem twoDimBracket_basis_eval (ω : ℂ) (c : Fin 4 → ℂ) :
    twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1) = ![c 0, c 1] ∧
      twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1) = ![c 2, c 3] := by
  constructor <;>
    (ext m; fin_cases m <;>
     simp [twoDimBracket, twoDimStructConst, Fin.sum_univ_two, Pi.single_apply])

/-- `twoDimBracket ω c` is `ℂ`-trilinear (`TernaryAlgebra`). -/
theorem twoDimBracket_ternaryAlgebra (ω : ℂ) (c : Fin 4 → ℂ) :
    @TernaryAlgebra (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ :=
  @TernaryAlgebra.mk (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩
    (fun x₁ x₂ y z ↦ by
      ext m
      simp only [twoDimBracket, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun x y₁ y₂ z ↦ by
      ext m
      simp only [twoDimBracket, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun x y z₁ z₂ ↦ by
      ext m
      simp only [twoDimBracket, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun a x y z ↦ by
      ext m
      simp only [twoDimBracket, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun a x y z ↦ by
      ext m
      simp only [twoDimBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun a x y z ↦ by
      ext m
      simp only [twoDimBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring)

/-- `twoDimBracket ω c` satisfies cyclic `ω`-skew-symmetry `[x, y, z] = ω • [y, z, x]`. -/
theorem twoDimBracket_skew {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (x y z : Fin 2 → ℂ) :
    twoDimBracket ω c x y z = ω • twoDimBracket ω c y z x := by
  have hs : star ω = ω ^ 2 := hω.sq_eq_star.symm
  have hcube : ω ^ 3 = 1 := hω.cube
  have hbasis : ∀ i j k m : Fin 2,
      twoDimStructConst ω c i j k m = ω * twoDimStructConst ω c j k i m := by
    intro i j k m
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
      simp only [twoDimStructConst, hs, ↓reduceIte, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, and_false, false_and,
        ← mul_assoc, ← pow_succ', hcube, one_mul] <;>
      ring
  ext m
  simp only [twoDimBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbasis i j k m]
  ring

private def tableDoubleBr (ω : ℂ) (c : Fin 4 → ℂ) (g : Fin 5 → Fin 5)
    (a : Fin 5 → (Fin 2 → ℂ)) : Fin 2 → ℂ :=
  doubleBr (twoDimBracket ω c) (a (g 0)) (a (g 1)) (a (g 2)) (a (g 3)) (a (g 4))

private theorem twoDimBracket_ga15_basis_apply (ω : ℂ)
    (c : Fin 4 → ℂ) (idx : Fin 5 → Fin 2) (m : Fin 2) :
    (@bracketOmegaPoly (Fin 2 → ℂ) _ ⟨twoDimBracket ω c⟩
      (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ))) m =
    ∑ j : Fin 5, ∑ k : Fin 4, ∑ p : Fin 2,
      twoDimStructConst ω c (idx (ga15Table j k 0)) (idx (ga15Table j k 1))
        (idx (ga15Table j k 2)) p *
      twoDimStructConst ω c p (idx (ga15Table j k 3)) (idx (ga15Table j k 4)) m := by
  have hbasis : ∀ i j k : Fin 2,
      twoDimBracket ω c (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) =
        fun r ↦ twoDimStructConst ω c i j k r := by
    intro i j k; ext r
    simp [twoDimBracket, Pi.single_apply]
  have hterm : ∀ (j : Fin 5) (k : Fin 4),
      tableDoubleBr ω c (ga15Table j k)
        (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ)) =
      fun r ↦ ∑ p : Fin 2,
        twoDimStructConst ω c (idx (ga15Table j k 0)) (idx (ga15Table j k 1))
          (idx (ga15Table j k 2)) p *
        twoDimStructConst ω c p (idx (ga15Table j k 3)) (idx (ga15Table j k 4)) r := by
    intro j k
    rw [tableDoubleBr, doubleBr_def, hbasis]
    ext r
    simp [twoDimBracket, Pi.single_apply]
  let φ : Fin 5 × Fin 4 ≃ ga15Subgroup :=
    Equiv.ofBijective
      (fun p : Fin 5 × Fin 4 ↦ (⟨sigmaPerm ^ p.1.val * tauPerm ^ p.2.val,
        by rw [← SetLike.mem_coe, ga15Subgroup_eq_range_cosets]; exact ⟨p, rfl⟩⟩ : ga15Subgroup))
      ⟨fun p q h ↦ coset_injective (congrArg Subtype.val h), fun ⟨ρ, hρ⟩ ↦ by
        rw [← SetLike.mem_coe, ga15Subgroup_eq_range_cosets] at hρ
        rcases hρ with ⟨p, rfl⟩
        exact ⟨p, rfl⟩⟩
  have hcoset : ∀ (j : Fin 5) (k : Fin 4) (r : Fin 5),
      (sigmaPerm ^ j.val * tauPerm ^ k.val) r = ga15Table j k r := by
    intro j k r
    fin_cases j <;> fin_cases k <;> fin_cases r <;> decide
  change (∑ ρ : ga15Subgroup, permDoubleBr (twoDimBracket ω c) ρ.1
    (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ))) m = _
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type]
  simp only [Finset.sum_apply]
  have heq_coset : ∀ (j : Fin 5) (k : Fin 4),
      permDoubleBr (twoDimBracket ω c) (φ (j, k)).1
        (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ)) m =
      tableDoubleBr ω c (ga15Table j k)
        (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ)) m := by
    intro j k
    change permDoubleBr (twoDimBracket ω c) (sigmaPerm ^ j.val * tauPerm ^ k.val)
        (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ)) m =
      tableDoubleBr ω c (ga15Table j k)
        (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ)) m
    rw [permDoubleBr_def, tableDoubleBr,
      hcoset j k 0, hcoset j k 1, hcoset j k 2, hcoset j k 3, hcoset j k 4, doubleBr_def]
  simp_rw [heq_coset, hterm]

private def sc0Nat (ω : ℂ) (c : Fin 4 → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, 1, 0 => c 0
  | 1, 0, 0 => (-1 - ω) * c 0
  | 0, 0, 1 => ω * c 0
  | 1, 0, 1 => c 2
  | 0, 1, 1 => (-1 - ω) * c 2
  | 1, 1, 0 => ω * c 2
  | _, _, _ => 0

private def sc1Nat (ω : ℂ) (c : Fin 4 → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, 1, 0 => c 1
  | 1, 0, 0 => (-1 - ω) * c 1
  | 0, 0, 1 => ω * c 1
  | 1, 0, 1 => c 3
  | 0, 1, 1 => (-1 - ω) * c 3
  | 1, 1, 0 => ω * c 3
  | _, _, _ => 0

private theorem twoDimStructConst_eq_sc0Nat {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (i j k : Fin 2) :
    twoDimStructConst ω c i j k 0 = sc0Nat ω c i.val j.val k.val := by
  have hs : star ω = -1 - ω := by linear_combination hω.one_add_add_star
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [twoDimStructConst, sc0Nat, hs]

private theorem twoDimStructConst_eq_sc1Nat {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (i j k : Fin 2) :
    twoDimStructConst ω c i j k 1 = sc1Nat ω c i.val j.val k.val := by
  have hs : star ω = -1 - ω := by linear_combination hω.one_add_add_star
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [twoDimStructConst, sc1Nat, hs]

private def ga15BasisSum0 (ω : ℂ) (c : Fin 4 → ℂ) (idx : Fin 5 → Fin 2) : ℂ :=
  ∑ j : Fin 5, ∑ k : Fin 4,
    (sc0Nat ω c (idx (ga15Table j k 0)).val (idx (ga15Table j k 1)).val
        (idx (ga15Table j k 2)).val *
      sc0Nat ω c 0 (idx (ga15Table j k 3)).val (idx (ga15Table j k 4)).val +
     sc1Nat ω c (idx (ga15Table j k 0)).val (idx (ga15Table j k 1)).val
        (idx (ga15Table j k 2)).val *
      sc0Nat ω c 1 (idx (ga15Table j k 3)).val (idx (ga15Table j k 4)).val)

private def ga15BasisSum1 (ω : ℂ) (c : Fin 4 → ℂ) (idx : Fin 5 → Fin 2) : ℂ :=
  ∑ j : Fin 5, ∑ k : Fin 4,
    (sc0Nat ω c (idx (ga15Table j k 0)).val (idx (ga15Table j k 1)).val
        (idx (ga15Table j k 2)).val *
      sc1Nat ω c 0 (idx (ga15Table j k 3)).val (idx (ga15Table j k 4)).val +
     sc1Nat ω c (idx (ga15Table j k 0)).val (idx (ga15Table j k 1)).val
        (idx (ga15Table j k 2)).val *
      sc1Nat ω c 1 (idx (ga15Table j k 3)).val (idx (ga15Table j k 4)).val)

private def ga15Quintuples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 3, 4), (0, 2, 4, 1, 3), (0, 4, 3, 2, 1), (0, 3, 1, 4, 2),
   (1, 2, 3, 4, 0), (1, 3, 0, 2, 4), (1, 0, 4, 3, 2), (1, 4, 2, 0, 3),
   (2, 3, 4, 0, 1), (2, 4, 1, 3, 0), (2, 1, 0, 4, 3), (2, 0, 3, 1, 4),
   (3, 4, 0, 1, 2), (3, 0, 2, 4, 1), (3, 2, 1, 0, 4), (3, 1, 4, 2, 0),
   (4, 0, 1, 2, 3), (4, 1, 3, 0, 2), (4, 3, 2, 1, 0), (4, 2, 0, 3, 1)]

private def at5 (a0 a1 a2 a3 a4 : ℕ) : ℕ → ℕ
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => a4

private theorem ga15BasisSum0_eq_list (ω : ℂ) (c : Fin 4 → ℂ) (i0 i1 i2 i3 i4 : Fin 2) :
    ga15BasisSum0 ω c ![i0, i1, i2, i3, i4] =
      (ga15Quintuples.map fun t ↦
        sc0Nat ω c (at5 i0.val i1.val i2.val i3.val i4.val t.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.1) *
          sc0Nat ω c 0 (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.1)
            (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.2) +
        sc1Nat ω c (at5 i0.val i1.val i2.val i3.val i4.val t.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.1) *
          sc0Nat ω c 1 (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.1)
            (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.2)).sum := by
  simp [ga15BasisSum0, ga15Quintuples, ga15Table_def, at5, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

private theorem ga15BasisSum1_eq_list (ω : ℂ) (c : Fin 4 → ℂ) (i0 i1 i2 i3 i4 : Fin 2) :
    ga15BasisSum1 ω c ![i0, i1, i2, i3, i4] =
      (ga15Quintuples.map fun t ↦
        sc0Nat ω c (at5 i0.val i1.val i2.val i3.val i4.val t.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.1) *
          sc1Nat ω c 0 (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.1)
            (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.2) +
        sc1Nat ω c (at5 i0.val i1.val i2.val i3.val i4.val t.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.1)
          (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.1) *
          sc1Nat ω c 1 (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.1)
            (at5 i0.val i1.val i2.val i3.val i4.val t.2.2.2.2)).sum := by
  simp [ga15BasisSum1, ga15Quintuples, ga15Table_def, at5, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

private theorem cyclotomic_mul_rules {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    (∀ x y : ℂ, (ω * x) * (ω * y) = (-1 - ω) * (x * y)) ∧
    (∀ x y : ℂ, (ω * x) * ((-1 - ω) * y) = x * y) ∧
    (∀ x y : ℂ, ((-1 - ω) * x) * (ω * y) = x * y) ∧
    (∀ x y : ℂ, ((-1 - ω) * x) * ((-1 - ω) * y) = ω * (x * y)) := by
  have hs : star ω = -1 - ω := by linear_combination hω.one_add_add_star
  have hsq : ω ^ 2 = -1 - ω := by rw [hω.sq_eq_star, hs]
  refine ⟨fun x y ↦ by linear_combination x * y * hsq,
    fun x y ↦ by linear_combination -x * y * hsq,
    fun x y ↦ by linear_combination -x * y * hsq,
    fun x y ↦ by linear_combination x * y * hsq⟩

private theorem ga15BasisSum0_eq_zero_of_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (c : Fin 4 → ℂ) (i1 i2 i3 i4 : Fin 2) :
    ga15BasisSum0 ω c ![0, i1, i2, i3, i4] = 0 := by
  rcases cyclotomic_mul_rules hω with ⟨hmul_ω, hmul_ωs, hmul_sω, hmul_ss⟩
  rw [ga15BasisSum0_eq_list]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    (simp only [ga15Quintuples, List.map, List.sum_cons, List.sum_nil,
       Fin.val_zero, at5, sc0Nat, sc1Nat];
     simp only [mul_zero, add_zero, zero_add, hmul_ω, hmul_ωs, hmul_sω, hmul_ss];
     ring)

private theorem ga15BasisSum0_eq_zero_of_one {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (c : Fin 4 → ℂ) (i1 i2 i3 i4 : Fin 2) :
    ga15BasisSum0 ω c ![1, i1, i2, i3, i4] = 0 := by
  rcases cyclotomic_mul_rules hω with ⟨hmul_ω, hmul_ωs, hmul_sω, hmul_ss⟩
  rw [ga15BasisSum0_eq_list]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    (simp only [ga15Quintuples, List.map, List.sum_cons, List.sum_nil,
       Fin.val_one, at5, sc0Nat, sc1Nat];
     simp only [mul_zero, add_zero, zero_add, hmul_ω, hmul_ωs, hmul_sω, hmul_ss];
     ring)

private theorem ga15BasisSum1_eq_zero_of_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (c : Fin 4 → ℂ) (i1 i2 i3 i4 : Fin 2) :
    ga15BasisSum1 ω c ![0, i1, i2, i3, i4] = 0 := by
  rcases cyclotomic_mul_rules hω with ⟨hmul_ω, hmul_ωs, hmul_sω, hmul_ss⟩
  rw [ga15BasisSum1_eq_list]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    (simp only [ga15Quintuples, List.map, List.sum_cons, List.sum_nil,
       Fin.val_zero, at5, sc0Nat, sc1Nat];
     simp only [mul_zero, add_zero, zero_add, hmul_ω, hmul_ωs, hmul_sω, hmul_ss];
     ring)

private theorem ga15BasisSum1_eq_zero_of_one {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (c : Fin 4 → ℂ) (i1 i2 i3 i4 : Fin 2) :
    ga15BasisSum1 ω c ![1, i1, i2, i3, i4] = 0 := by
  rcases cyclotomic_mul_rules hω with ⟨hmul_ω, hmul_ωs, hmul_sω, hmul_ss⟩
  rw [ga15BasisSum1_eq_list]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> fin_cases i4 <;>
    (simp only [ga15Quintuples, List.map, List.sum_cons, List.sum_nil,
       Fin.val_one, at5, sc0Nat, sc1Nat];
     simp only [mul_zero, add_zero, zero_add, hmul_ω, hmul_ωs, hmul_sω, hmul_ss];
     ring)

private theorem twoDimBracket_ga15_basis_comp {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (c : Fin 4 → ℂ) (idx : Fin 5 → Fin 2) (m : Fin 2) :
    (∑ j : Fin 5, ∑ k : Fin 4, ∑ p : Fin 2,
      twoDimStructConst ω c (idx (ga15Table j k 0)) (idx (ga15Table j k 1))
        (idx (ga15Table j k 2)) p *
      twoDimStructConst ω c p (idx (ga15Table j k 3)) (idx (ga15Table j k 4)) m) = 0 := by
  have hi : idx = ![idx 0, idx 1, idx 2, idx 3, idx 4] := by
    ext r; fin_cases r <;> rfl
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · simp only [Fin.sum_univ_two, twoDimStructConst_eq_sc0Nat hω, twoDimStructConst_eq_sc1Nat hω]
    change ga15BasisSum0 ω c idx = 0
    rw [hi]
    rcases Fin.exists_fin_two.mp ⟨idx 0, rfl⟩ with h0 | h0 <;> rw [h0]
    · exact ga15BasisSum0_eq_zero_of_zero hω c _ _ _ _
    · exact ga15BasisSum0_eq_zero_of_one hω c _ _ _ _
  · simp only [Fin.sum_univ_two, twoDimStructConst_eq_sc0Nat hω, twoDimStructConst_eq_sc1Nat hω]
    change ga15BasisSum1 ω c idx = 0
    rw [hi]
    rcases Fin.exists_fin_two.mp ⟨idx 0, rfl⟩ with h0 | h0 <;> rw [h0]
    · exact ga15BasisSum1_eq_zero_of_zero hω c _ _ _ _
    · exact ga15BasisSum1_eq_zero_of_one hω c _ _ _ _

private theorem twoDimBracket_ga15_basis {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (idx : Fin 5 → Fin 2) :
    @bracketOmegaPoly (Fin 2 → ℂ) _ ⟨twoDimBracket ω c⟩
      (fun r ↦ (Pi.single (idx r) (1 : ℂ) : Fin 2 → ℂ)) = 0 := by
  ext m
  rw [twoDimBracket_ga15_basis_apply ω c idx m, twoDimBracket_ga15_basis_comp hω c idx m]
  rfl

private theorem doubleBr_fin2_expand {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    [Ternar 𝒜] [TernaryAlgebra 𝒜] (v₀ v₁ v₂ v₃ v₄ : Fin 2 → ℂ) (e : Fin 2 → 𝒜) :
    doubleBr Ternar.br
        (∑ i : Fin 2, v₀ i • e i) (∑ i : Fin 2, v₁ i • e i)
        (∑ i : Fin 2, v₂ i • e i) (∑ i : Fin 2, v₃ i • e i) (∑ i : Fin 2, v₄ i • e i) =
      ∑ idx : Fin 5 → Fin 2,
        (v₀ (idx 0) * v₁ (idx 1) * v₂ (idx 2) * v₃ (idx 3) * v₄ (idx 4)) •
          doubleBr Ternar.br (e (idx 0)) (e (idx 1)) (e (idx 2)) (e (idx 3)) (e (idx 4)) := by
  rw [doubleBr_def]
  simp only [sum_br, br_sum_mid, br_sum, smul_br, br_smul_mid, br_smul, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  let toTuple : (Fin 5 → Fin 2) ≃ (((Fin 2 × Fin 2) × Fin 2) × Fin 2) × Fin 2 :=
    { toFun := fun f ↦ ((((f 4, f 3), f 2), f 1), f 0)
      invFun := fun t ↦ ![t.2, t.1.2, t.1.1.2, t.1.1.1.2, t.1.1.1.1]
      left_inv := fun f ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun t ↦ by rcases t with ⟨⟨⟨⟨i4, i3⟩, i2⟩, i1⟩, i0⟩; rfl }
  rw [← Equiv.sum_comp toTuple]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp only [toTuple, Equiv.coe_fn_mk]
  congr 1
  ring

/-- **Eqs. (45)–(47) of Abramov (`abramov.tex`, lines 669–699)**: in dimension `2`, the
`GA(1,5)`-identity holds automatically for every parameter vector `c : Fin 4 → ℂ`. -/
theorem twoDimBracket_ga15_identity {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (a : Fin 5 → (Fin 2 → ℂ)) :
    @bracketOmegaPoly (Fin 2 → ℂ) _ ⟨twoDimBracket ω c⟩ a = 0 := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω c⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω c
  let e : Fin 2 → (Fin 2 → ℂ) := fun i ↦ Pi.single i 1
  have hexp : ∀ v : Fin 2 → ℂ, v = ∑ i : Fin 2, v i • e i := by
    intro v; ext j; fin_cases j <;> simp [e, Fin.sum_univ_two]
  have hterm : ∀ ρ : ga15Subgroup,
      permDoubleBr (twoDimBracket ω c) ρ.1 a =
        ∑ j : Fin 5 → Fin 2,
          (a 0 (j 0) * a 1 (j 1) * a 2 (j 2) * a 3 (j 3) * a 4 (j 4)) •
            permDoubleBr (twoDimBracket ω c) ρ.1 (fun r ↦ e (j r)) := by
    intro ρ
    rw [permDoubleBr_def, hexp (a (ρ.1 0)), hexp (a (ρ.1 1)), hexp (a (ρ.1 2)),
      hexp (a (ρ.1 3)), hexp (a (ρ.1 4))]
    change doubleBr instT.br _ _ _ _ _ = _
    rw [@doubleBr_fin2_expand (Fin 2 → ℂ) _ _ instT instTA]
    let act : (Fin 5 → Fin 2) ≃ (Fin 5 → Fin 2) :=
      Equiv.piCongrLeft (fun _ ↦ Fin 2) ρ.1
    rw [← Equiv.sum_comp act.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ∀ r : Fin 5, act.symm j r = j (ρ.1 r) := fun r ↦ by
      simp [act]
    rw [hj 0, hj 1, hj 2, hj 3, hj 4]
    congr 1
    calc a (ρ.1 0) (j (ρ.1 0)) * a (ρ.1 1) (j (ρ.1 1)) * a (ρ.1 2) (j (ρ.1 2)) *
          a (ρ.1 3) (j (ρ.1 3)) * a (ρ.1 4) (j (ρ.1 4))
        = ∏ r : Fin 5, a (ρ.1 r) (j (ρ.1 r)) := by simp [Fin.prod_univ_five, mul_assoc]
      _ = ∏ r : Fin 5, a r (j r) := Equiv.prod_comp ρ.1 (fun r ↦ a r (j r))
      _ = a 0 (j 0) * a 1 (j 1) * a 2 (j 2) * a 3 (j 3) * a 4 (j 4) := by
          simp [Fin.prod_univ_five, mul_assoc]
  change ∑ ρ : ga15Subgroup, permDoubleBr (twoDimBracket ω c) ρ.1 a = 0
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.smul_sum]
  dsimp only [e]
  change (a 0 (j 0) * a 1 (j 1) * a 2 (j 2) * a 3 (j 3) * a 4 (j 4)) •
      (@bracketOmegaPoly (Fin 2 → ℂ) _ instT fun r ↦ Pi.single (j r) 1) = 0
  rw [twoDimBracket_ga15_basis hω c j, smul_zero]

/-- Any 4-tuple `c : Fin 4 → ℂ` defines a genuine 2-dimensional ternary `ω`-Lie algebra on `ℂ^2`
(`abramov.tex`, line 669). -/
theorem twoDimLieAlgebra {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ) :
    @TernaryLieAlgebra ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩
      (twoDimBracket_ternaryAlgebra ω c) :=
  @TernaryLieAlgebra.mk ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩
    (twoDimBracket_ternaryAlgebra ω c)
    (twoDimBracket_skew hω c)
    (twoDimBracket_ga15_identity hω c)

/-- **Coordinate reconstruction (`abramov.tex`, lines 640–655)**: any 2-dimensional ternary
`ω`-Lie algebra `(ℱ, br)` is isomorphic to `twoDimBracket ω c` for some `c : Fin 4 → ℂ`. -/
theorem exists_twoDimBracket_equiv {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {ℱ : Type*} [AddCommGroup ℱ] [Module ℂ ℱ] [Ternar ℱ] [TernaryAlgebra ℱ]
    [TernaryLieAlgebra ω ℱ] (hdim : Module.finrank ℂ ℱ = 2) :
    ∃ c : Fin 4 → ℂ,
      Nonempty (@TernaryLieEquiv ω ℱ (Fin 2 → ℂ) _ _ ‹Ternar ℱ› _ _ ⟨twoDimBracket ω c⟩) := by
  have hfin : FiniteDimensional ℂ ℱ := Module.finite_of_finrank_eq_succ hdim
  let b : Module.Basis (Fin 2) ℂ ℱ := Module.finBasisOfFinrankEq ℂ ℱ hdim
  let c : Fin 4 → ℂ :=
    ![structureConstants b 0 1 0 0,
      structureConstants b 0 1 0 1,
      structureConstants b 1 0 1 0,
      structureConstants b 1 0 1 1]
  let instT2 : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω c⟩
  let instTA2 : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω c
  let eLin : ℱ ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    b.repr.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 2))
  have hb : ∀ i : Fin 2, eLin (b i) = Pi.single i 1 := by
    intro i
    rw [LinearEquiv.trans_apply, b.repr_self]
    ext j; fin_cases i <;> fin_cases j <;> simp
  have hsc : ∀ i j k m : Fin 2,
      structureConstants b i j k m = twoDimStructConst ω c i j k m := by
    intro i j k m
    have h0 : ⁅b 0, b 0, b 0⁆ = (0 : ℱ) := TernaryLieAlgebra.br_self (ω := ω) hω (b 0)
    have h1 : ⁅b 1, b 1, b 1⁆ = (0 : ℱ) := TernaryLieAlgebra.br_self (ω := ω) hω (b 1)
    have h211 : ⁅b 1, b 0, b 0⁆ = star ω • ⁅b 0, b 1, b 0⁆ :=
      TernaryLieAlgebra.cyclic_twice (ω := ω) hω (b 1) (b 0) (b 0)
    have h112 : ⁅b 0, b 0, b 1⁆ = ω • ⁅b 0, b 1, b 0⁆ :=
      TernaryLieAlgebra.cyclic (ω := ω) (b 0) (b 0) (b 1)
    have h122 : ⁅b 0, b 1, b 1⁆ = star ω • ⁅b 1, b 0, b 1⁆ :=
      TernaryLieAlgebra.cyclic_twice (ω := ω) hω (b 0) (b 1) (b 1)
    have h221 : ⁅b 1, b 1, b 0⁆ = ω • ⁅b 1, b 0, b 1⁆ :=
      TernaryLieAlgebra.cyclic (ω := ω) (b 1) (b 1) (b 0)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
      simp only [structureConstants_def, Fin.zero_eta, Fin.mk_one,
        h0, h1, h211, h112, h122, h221, map_zero, map_smul,
        Finsupp.coe_zero, Finsupp.coe_smul, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        twoDimStructConst, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_false, and_true, ↓reduceIte]
  refine ⟨c, ⟨@TernaryLieEquiv.ofLinearEquiv ω ℱ (Fin 2 → ℂ) _ _ ‹Ternar ℱ› _ _ instT2 eLin
    fun x y z ↦ ?_⟩⟩
  have hx : x = ∑ i : Fin 2, b.repr x i • b i := (b.sum_repr x).symm
  have hy : y = ∑ j : Fin 2, b.repr y j • b j := (b.sum_repr y).symm
  have hz : z = ∑ k : Fin 2, b.repr z k • b k := (b.sum_repr z).symm
  rw [hx, hy, hz]
  conv_lhs =>
    rw [sum_br, map_sum]
  conv_rhs =>
    rw [map_sum, @sum_br (Fin 2 → ℂ) _ _ instT2 instTA2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    rw [br_sum_mid, map_sum]
  conv_rhs =>
    rw [map_sum, @br_sum_mid (Fin 2 → ℂ) _ _ instT2 instTA2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs =>
    rw [br_sum, map_sum]
  conv_rhs =>
    rw [map_sum, @br_sum (Fin 2 → ℂ) _ _ instT2 instTA2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs =>
    rw [smul_br, br_smul_mid, br_smul, map_smul, map_smul, map_smul]
  conv_rhs =>
    rw [map_smul, map_smul, map_smul,
      @smul_br (Fin 2 → ℂ) _ _ instT2 instTA2,
      @br_smul_mid (Fin 2 → ℂ) _ _ instT2 instTA2,
      @br_smul (Fin 2 → ℂ) _ _ instT2 instTA2]
  congr 3
  rw [hb i, hb j, hb k]
  ext m
  have hL : eLin ⁅b i, b j, b k⁆ m = structureConstants b i j k m := rfl
  have hR : (@Ternar.br _ instT2 (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) m =
      twoDimStructConst ω c i j k m := by
    change twoDimBracket ω c (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) m = _
    simp [twoDimBracket, Pi.single_apply]
  rw [hL, hR, hsc]

end FourParameterModel

/-! ### 2. $\mathrm{GL}_2(\mathbb{C})$ Representation and $\mathbb{C}^4 = \mathcal{W} \oplus
\mathcal{V}$ (Eq. (48)) -/

section GL2Representation

/-- Basis-change transformation of the 4-tuple `(C^1_{121}, C^2_{121}, C^1_{212}, C^2_{212})` under
`A = !![α¹₁, α¹₂; α²₁, α²₂] ∈ GL_2(ℂ)` (`e_i = ∑_j A_{ji} e'_j`, Eqs. (46)–(48) of Abramov,
`abramov.tex`, lines 703–754). -/
noncomputable def gl2TransformParams (A : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℂ) : Fin 4 → ℂ :=
  let d2 : ℂ := (A.det) ^ 2
  d2⁻¹ •
    ![A 0 0 * A 1 1 * c 0 + A 0 1 * A 1 1 * c 1 + A 0 0 * A 1 0 * c 2 + A 0 1 * A 1 0 * c 3,
      A 1 0 * A 1 1 * c 0 + (A 1 1) ^ 2 * c 1 + (A 1 0) ^ 2 * c 2 + A 1 0 * A 1 1 * c 3,
      A 0 0 * A 0 1 * c 0 + (A 0 1) ^ 2 * c 1 + (A 0 0) ^ 2 * c 2 + A 0 0 * A 0 1 * c 3,
      A 0 1 * A 1 0 * c 0 + A 0 1 * A 1 1 * c 1 + A 0 0 * A 1 0 * c 2 + A 0 0 * A 1 1 * c 3]

/-- Definitional expansion of `gl2TransformParams`. -/
theorem gl2TransformParams_def (A : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℂ) :
    gl2TransformParams A c =
      ((A.det) ^ 2)⁻¹ •
        ![A 0 0 * A 1 1 * c 0 + A 0 1 * A 1 1 * c 1 + A 0 0 * A 1 0 * c 2 + A 0 1 * A 1 0 * c 3,
          A 1 0 * A 1 1 * c 0 + (A 1 1) ^ 2 * c 1 + (A 1 0) ^ 2 * c 2 + A 1 0 * A 1 1 * c 3,
          A 0 0 * A 0 1 * c 0 + (A 0 1) ^ 2 * c 1 + (A 0 0) ^ 2 * c 2 + A 0 0 * A 0 1 * c 3,
          A 0 1 * A 1 0 * c 0 + A 0 1 * A 1 1 * c 1 + A 0 0 * A 1 0 * c 2 + A 0 0 * A 1 1 * c 3] :=
  rfl

/-- **Eq. (48) of Abramov (`abramov.tex`, lines 722–754)**: if `A.det ≠ 0`, then `twoDimBracket ω c`
is isomorphic to `twoDimBracket ω (gl2TransformParams A c)` via the basis change
`e_i ↦ A.mulVec e_i`. -/
noncomputable def gl2TransformParams_equiv {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) (c : Fin 4 → ℂ) :
    @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c⟩ _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA)
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := hunit.unit
  let eLin : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := A.mulVec
      map_add' := Matrix.mulVec_add A
      map_smul' := fun c v ↦ Matrix.mulVec_smul A c v
      invFun := (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      left_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec]
        have hu : (↑u : Matrix (Fin 2) (Fin 2) ℂ) = A := hunit.unit_spec
        rw [← hu, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec]
        have hu : (↑u : Matrix (Fin 2) (Fin 2) ℂ) = A := hunit.unit_spec
        rw [← hu, Units.mul_inv, Matrix.one_mulVec] }
  have he0 : eLin (Pi.single 0 1) = ![A 0 0, A 1 0] := by
    ext i; fin_cases i <;> simp [eLin, Matrix.mulVec]
  have he1 : eLin (Pi.single 1 1) = ![A 0 1, A 1 1] := by
    ext i; fin_cases i <;> simp [eLin, Matrix.mulVec]
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hA
  have hs : star ω = -1 - ω := by linear_combination hω.one_add_add_star
  have h121 :
      twoDimBracket ω (gl2TransformParams A c) (eLin (Pi.single 0 1))
        (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) =
      eLin (twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) := by
    rw [(twoDimBracket_basis_eval ω c).1, he0, he1]
    ext m
    fin_cases m
    · change twoDimBracket ω (gl2TransformParams A c) ![A 0 0, A 1 0] ![A 0 1, A 1 1]
          ![A 0 0, A 1 0] 0 = eLin ![c 0, c 1] 0
      simp only [twoDimBracket, twoDimStructConst, gl2TransformParams, eLin,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_false, and_true, ↓reduceIte]
      field_simp [hd]
      rw [hs]; ring
    · change twoDimBracket ω (gl2TransformParams A c) ![A 0 0, A 1 0] ![A 0 1, A 1 1]
          ![A 0 0, A 1 0] 1 = eLin ![c 0, c 1] 1
      simp only [twoDimBracket, twoDimStructConst, gl2TransformParams, eLin,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_false, and_true, ↓reduceIte]
      field_simp [hd]
      rw [hs]; ring
  have h212 :
      twoDimBracket ω (gl2TransformParams A c) (eLin (Pi.single 1 1))
        (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) =
      eLin (twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1)) := by
    rw [(twoDimBracket_basis_eval ω c).2, he0, he1]
    ext m
    fin_cases m
    · change twoDimBracket ω (gl2TransformParams A c) ![A 0 1, A 1 1] ![A 0 0, A 1 0]
          ![A 0 1, A 1 1] 0 = eLin ![c 2, c 3] 0
      simp only [twoDimBracket, twoDimStructConst, gl2TransformParams, eLin,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_false, and_true, ↓reduceIte]
      field_simp [hd]
      rw [hs]; ring
    · change twoDimBracket ω (gl2TransformParams A c) ![A 0 1, A 1 1] ![A 0 0, A 1 0]
          ![A 0 1, A 1 1] 1 = eLin ![c 2, c 3] 1
      simp only [twoDimBracket, twoDimStructConst, gl2TransformParams, eLin,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_false, and_true, ↓reduceIte]
      field_simp [hd]
      rw [hs]; ring
  have hTA1 : @TernaryAlgebra (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ :=
    twoDimBracket_ternaryAlgebra ω c
  have hTA2 : @TernaryAlgebra (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ :=
    twoDimBracket_ternaryAlgebra ω (gl2TransformParams A c)
  have L1 := twoDimLieAlgebra hω c
  have L2 := twoDimLieAlgebra hω (gl2TransformParams A c)
  have hbasis_br : ∀ i j k : Fin 2,
      eLin (twoDimBracket ω c (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) =
        twoDimBracket ω (gl2TransformParams A c)
          (eLin (Pi.single i 1)) (eLin (Pi.single j 1)) (eLin (Pi.single k 1)) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · change eLin (@Ternar.br _ ⟨twoDimBracket ω c⟩ _ _ _) =
        @Ternar.br _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ _ _
      rw [@TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ _ L1 hω,
        @TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _
          ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ L2 hω,
        map_zero]
    · calc eLin (twoDimBracket ω c (Pi.single 0 1) (Pi.single 0 1) (Pi.single 1 1))
          = eLin (@Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 0 1) (Pi.single 0 1) (Pi.single 1 1)) := rfl
        _ = eLin (ω • @Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) := by
            rw [@TernaryLieAlgebra.cyclic ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ _ L1]
        _ = ω • eLin (twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) :=
            map_smul _ _ _
        _ = ω • twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) := by
            rw [h121]
        _ = twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 0 1)) (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) :=
            (@TernaryLieAlgebra.cyclic ω (Fin 2 → ℂ) _ _
              ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ L2 _ _ _).symm
    · exact h121.symm
    · calc eLin (twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1))
          = eLin (@Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1)) := rfl
        _ = eLin (star ω • @Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1)) := by
            rw [@TernaryLieAlgebra.cyclic_twice ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ _ L1 hω]
        _ = star ω • eLin (twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1)) :=
            map_smul _ _ _
        _ = star ω • twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) := by
            rw [h212]
        _ = twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) (eLin (Pi.single 1 1)) :=
            (@TernaryLieAlgebra.cyclic_twice ω (Fin 2 → ℂ) _ _
              ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ L2 hω _ _ _).symm
    · calc eLin (twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 0 1))
          = eLin (@Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 1 1) (Pi.single 0 1) (Pi.single 0 1)) := rfl
        _ = eLin (star ω • @Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) := by
            rw [@TernaryLieAlgebra.cyclic_twice ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ _ L1 hω]
        _ = star ω • eLin (twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) :=
            map_smul _ _ _
        _ = star ω • twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) := by
            rw [h121]
        _ = twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) (eLin (Pi.single 0 1)) :=
            (@TernaryLieAlgebra.cyclic_twice ω (Fin 2 → ℂ) _ _
              ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ L2 hω _ _ _).symm
    · exact h212.symm
    · calc eLin (twoDimBracket ω c (Pi.single 1 1) (Pi.single 1 1) (Pi.single 0 1))
          = eLin (@Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 1 1) (Pi.single 1 1) (Pi.single 0 1)) := rfl
        _ = eLin (ω • @Ternar.br _ ⟨twoDimBracket ω c⟩
              (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1)) := by
            rw [@TernaryLieAlgebra.cyclic ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ _ L1]
        _ = ω • eLin (twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1)) :=
            map_smul _ _ _
        _ = ω • twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) (eLin (Pi.single 1 1)) := by
            rw [h212]
        _ = twoDimBracket ω (gl2TransformParams A c)
              (eLin (Pi.single 1 1)) (eLin (Pi.single 1 1)) (eLin (Pi.single 0 1)) :=
            (@TernaryLieAlgebra.cyclic ω (Fin 2 → ℂ) _ _
              ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ L2 _ _ _).symm
    · change eLin (@Ternar.br _ ⟨twoDimBracket ω c⟩ _ _ _) =
        @Ternar.br _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ _ _
      rw [@TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ _ L1 hω,
        @TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _
          ⟨twoDimBracket ω (gl2TransformParams A c)⟩ _ L2 hω,
        map_zero]
  refine @TernaryLieEquiv.ofLinearEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩
    _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ eLin (fun x y z ↦ ?_)
  have hexp : ∀ v : Fin 2 → ℂ, v = ∑ i : Fin 2, v i • (Pi.single i (1 : ℂ) : Fin 2 → ℂ) := by
    intro v; ext j; fin_cases j <;> simp [Fin.sum_univ_two]
  rw [hexp x, hexp y, hexp z]
  conv_lhs =>
    rw [@sum_br (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ hTA1, map_sum]
  conv_rhs =>
    rw [map_sum, @sum_br (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ hTA2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    rw [@br_sum_mid (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ hTA1, map_sum]
  conv_rhs =>
    rw [map_sum, @br_sum_mid (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ hTA2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs =>
    rw [@br_sum (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ hTA1, map_sum]
  conv_rhs =>
    rw [map_sum, @br_sum (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ hTA2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs =>
    rw [@smul_br (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ hTA1,
      @br_smul_mid (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ hTA1,
      @br_smul (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩ hTA1,
      map_smul, map_smul, map_smul]
  conv_rhs =>
    rw [map_smul, map_smul, map_smul,
      @smul_br (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ hTA2,
      @br_smul_mid (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ hTA2,
      @br_smul (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (gl2TransformParams A c)⟩ hTA2]
  exact congrArg (fun u ↦ x i • y j • z k • u) (hbasis_br i j k)

private theorem vec4_zero (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 0 = a := rfl
private theorem vec4_one (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 1 = b := rfl
private theorem vec4_two (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 2 = c := rfl
private theorem vec4_three (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 3 = d := rfl

private theorem fin4_ext {u v : Fin 4 → ℂ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Three-dimensional `GL_2(ℂ)`-invariant subspace `𝒲 = {c ∈ ℂ^4 : c 0 = c 3}` (`abramov.tex`,
line 759). -/
def subspaceW : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {c | c 0 = c 3}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = a 3 + b 3
    have ha' : a 0 = a 3 := ha
    have hb' : b 0 = b 3 := hb
    rw [ha', hb']
  smul_mem' k {a} ha := by
    change k * a 0 = k * a 3
    have ha' : a 0 = a 3 := ha
    rw [ha']

/-- Membership criterion for `subspaceW`. -/
theorem subspaceW_iff (c : Fin 4 → ℂ) : c ∈ subspaceW ↔ c 0 = c 3 := Iff.rfl

/-- One-dimensional `GL_2(ℂ)`-invariant subspace `𝒱 = span {(1, 0, 0, -1)}` (`abramov.tex`,
line 761). -/
def subspaceV : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.span ℂ ({(![1, 0, 0, -1] : Fin 4 → ℂ)} : Set (Fin 4 → ℂ))

/-- Definitional expansion of `subspaceV`. -/
theorem subspaceV_def :
    subspaceV = Submodule.span ℂ ({(![1, 0, 0, -1] : Fin 4 → ℂ)} : Set (Fin 4 → ℂ)) := rfl

/-- **Direct-sum decomposition `ℂ^4 = 𝒲 ⊕ 𝒱` (`abramov.tex`, line 761)**. -/
theorem isCompl_subspaceW_subspaceV : IsCompl subspaceW subspaceV := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro c hc
    rcases Submodule.mem_inf.mp hc with ⟨hcW, hcV⟩
    rw [subspaceV, Submodule.mem_span_singleton] at hcV
    rcases hcV with ⟨t, rfl⟩
    have h03 : (t • (![1, 0, 0, -1] : Fin 4 → ℂ)) 0 = (t • (![1, 0, 0, -1] : Fin 4 → ℂ)) 3 := hcW
    simp only [Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_three] at h03
    have ht : t = 0 := by linear_combination h03 / 2
    simp [ht]
  · rw [codisjoint_iff, eq_top_iff]
    intro c _
    let t : ℂ := (c 0 - c 3) / 2
    let w : Fin 4 → ℂ := c - t • (![1, 0, 0, -1] : Fin 4 → ℂ)
    have hw : w ∈ subspaceW := by
      change w 0 = w 3
      simp only [w, t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_three]
      ring
    have hv : t • (![1, 0, 0, -1] : Fin 4 → ℂ) ∈ subspaceV :=
      Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    have hsum : w + t • (![1, 0, 0, -1] : Fin 4 → ℂ) = c := sub_add_cancel c _
    rw [← hsum]
    exact Submodule.add_mem_sup hw hv

/-- `𝒲` is invariant under `gl2TransformParams A` (`abramov.tex`, line 761). -/
theorem gl2TransformParams_mem_W (A : Matrix (Fin 2) (Fin 2) ℂ) {c : Fin 4 → ℂ}
    (hc : c ∈ subspaceW) : gl2TransformParams A c ∈ subspaceW := by
  change gl2TransformParams A c 0 = gl2TransformParams A c 3
  have hc03 : c 0 = c 3 := hc
  simp only [gl2TransformParams, Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_three, hc03]
  ring

/-- Eigenvector action on `𝒱`: `gl2TransformParams A ![1, 0, 0, -1] = (A.det)⁻¹ • ![1, 0, 0, -1]`
(`abramov.tex`, line 761). -/
theorem gl2TransformParams_V_vec (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    gl2TransformParams A ![1, 0, 0, -1] = (A.det)⁻¹ • ![1, 0, 0, -1] := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hA
  refine fin4_ext ?_ ?_ ?_ ?_ <;>
    (simp only [gl2TransformParams, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
       vec4_zero, vec4_one, vec4_two, vec4_three];
     field_simp [hd]; ring)

/-- Determinant-inverse scaling of the asymmetry `c 0 - c 3`:
`(gl2TransformParams A c) 0 - (gl2TransformParams A c) 3 = (A.det)⁻¹ * (c 0 - c 3)`. -/
theorem gl2TransformParams_diff (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) (c : Fin 4 → ℂ) :
    gl2TransformParams A c 0 - gl2TransformParams A c 3 = (A.det)⁻¹ * (c 0 - c 3) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hA
  simp only [gl2TransformParams, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
    vec4_zero, vec4_three]
  field_simp [hd]
  ring

/-- Absolute `GL_2(ℂ)`-invariant `((c 0 + c 3)^2 - 4 c 1 c 2) / (c 0 - c 3)^2` on the open stratum
`c 0 ≠ c 3` (`ℂ^4 \ 𝒲`). -/
noncomputable def discriminantRatio (c : Fin 4 → ℂ) : ℂ :=
  ((c 0 + c 3) ^ 2 - 4 * c 1 * c 2) / (c 0 - c 3) ^ 2

/-- Definitional expansion of `discriminantRatio`. -/
theorem discriminantRatio_def (c : Fin 4 → ℂ) :
    discriminantRatio c = ((c 0 + c 3) ^ 2 - 4 * c 1 * c 2) / (c 0 - c 3) ^ 2 := rfl

/-- Invariance of `discriminantRatio` under `GL_2(ℂ)` basis changes when `c 0 ≠ c 3`. -/
theorem discriminantRatio_gl2TransformParams (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    {c : Fin 4 → ℂ} (hc : c 0 ≠ c 3) :
    discriminantRatio (gl2TransformParams A c) = discriminantRatio c := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hA
  have hdiff : c 0 - c 3 ≠ 0 := sub_ne_zero.mpr hc
  have hdiff' : gl2TransformParams A c 0 - gl2TransformParams A c 3 ≠ 0 := by
    rw [gl2TransformParams_diff A hA c]
    exact mul_ne_zero (inv_ne_zero hA) hdiff
  unfold discriminantRatio
  rw [gl2TransformParams_diff A hA c]
  simp only [gl2TransformParams, Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp [hd, hdiff]
  ring

end GL2Representation

end Papers.arxiv_2503_15919
