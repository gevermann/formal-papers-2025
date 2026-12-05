module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2506_18262.QuasiWhittakerDecomp

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Universal Quasi-Whittaker `W_2^+`-Modules and Reducibility Criterion

This module formalizes universal quasi-Whittaker modules `M(φ) = Ind_{𝔤_{≥ 1}}^{𝔤_{≥ 0}} K_φ` over
`𝔤_{≥ 0} = wittGe K (Fin 2) 0`, their smoothness and height-`2` property for `φ ≠ 0`, the `4 × 4`
determinant reducibility criterion, and the explicit irreducible height-`2` example (`det A_φ = -4`)
and reducible witness from the second half of Section 7.2 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2506_18262.QuasiWhittakerModule`,
  `Papers.arxiv_2506_18262.quasiWhittakerGen`,
  `Papers.arxiv_2506_18262.quasiWhittakerSpace`,
  `Papers.arxiv_2506_18262.quasiWhittakerMatrix`
* `Papers.arxiv_2506_18262.instNontrivialQuasiWhittakerModule`,
  `Papers.arxiv_2506_18262.instIsSmoothWittGeZeroModuleQuasiWhittakerModule`,
  `Papers.arxiv_2506_18262.wittGeZeroHeight_quasiWhittakerModule`,
  `Papers.arxiv_2506_18262.isHomogeneousSmoothModule_quasiWhittakerModule`
* `Papers.arxiv_2506_18262.quasiWhittakerModule_reducible_tfae`,
  `Papers.arxiv_2506_18262.isIrreducible_quasiWhittakerModule_iff_det_ne_zero`
* `Papers.arxiv_2506_18262.quasiWhittakerExampleChar`,
  `Papers.arxiv_2506_18262.det_quasiWhittakerMatrix_exampleChar`,
  `Papers.arxiv_2506_18262.isIrreducible_quasiWhittakerModule_exampleChar`,
  `Papers.arxiv_2506_18262.wittGeZeroHeight_quasiWhittakerModule_exampleChar`,
  `Papers.arxiv_2506_18262.exists_reducible_quasiWhittakerModule_witness`

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 7.2, universal quasi-Whittaker module `M(φ)` and subspace `M(φ)_φ` (L1090–1096):
  `QuasiWhittakerModule`, `quasiWhittakerGen`, `quasiWhittakerSpace`.
* Section 7.2, Lemma `\label{6.2}` (L1101–1114): `quasiWhittakerMatrix`,
  `quasiWhittakerModule_reducible_tfae` (generalizing to arbitrary `φ` with `φ(q_0) = φ(q_1) = 0`,
  since all three conditions hold when `φ = 0`).
* Section 7.2, Remark (L1115–1119): `quasiWhittakerExampleChar`,
  `det_quasiWhittakerMatrix_exampleChar`, `isIrreducible_quasiWhittakerModule_exampleChar`,
  `wittGeZeroHeight_quasiWhittakerModule`, `wittGeZeroHeight_quasiWhittakerModule_exampleChar`,
  `exists_reducible_quasiWhittakerModule_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial TauCeti.UniversalEnvelopingAlgebra

/-! ## Section 7.2.3: Universal quasi-Whittaker `𝔤_{≥ 0}`-modules and matrix `A_φ` -/

section QuasiWhittakerDefs

variable (K : Type*) [CommRing K]
  (φ : LieAlgebra.LieCharacter K
    (LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)))

local notation "G₀" => wittGe K (Fin 2) 0
local notation "B₁" => LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)

/-- The universal quasi-Whittaker `𝔤_{≥ 0}`-module `M(φ) = Ind_{𝔤_{≥ 1}}^{𝔤_{≥ 0}} K_φ`. -/
abbrev QuasiWhittakerModule :=
  LieModule.Induced K B₁ (LieModule.CharModule K B₁ φ)

/-- The canonical cyclic generator `w_φ = 1 ⊗ 1_φ` of `QuasiWhittakerModule K φ`. -/
def quasiWhittakerGen : QuasiWhittakerModule K φ :=
  LieModule.Induced.of K B₁ (LieModule.CharModule K B₁ φ) (LieModule.CharModule.gen φ)

/-- Defining formula for `quasiWhittakerGen`. -/
theorem quasiWhittakerGen_def :
    quasiWhittakerGen K φ =
      LieModule.Induced.of K B₁ (LieModule.CharModule K B₁ φ) (LieModule.CharModule.gen φ) := by
  rfl

/-- Elements of `𝔤_{≥ 1}` act on `quasiWhittakerGen K φ` via the character `φ`. -/
@[simp]
theorem lie_quasiWhittakerGen (x : B₁) :
    ⁅(x : G₀), quasiWhittakerGen K φ⁆ = φ x • quasiWhittakerGen K φ := by
  rw [quasiWhittakerGen_def, LieModule.Induced.lie_of, LieModule.CharModule.lie_gen, map_smul]

/-- The cyclic generator `quasiWhittakerGen K φ` generates `QuasiWhittakerModule K φ` as a
`𝔤_{≥ 0}`-Lie module. -/
theorem lieSpan_quasiWhittakerGen_eq_top :
    LieSubmodule.lieSpan K G₀ ({quasiWhittakerGen K φ} : Set (QuasiWhittakerModule K φ)) = ⊤ := by
  apply top_unique
  rw [← LieModule.Induced.lieSpan_range_of_eq_top K B₁ (LieModule.CharModule K B₁ φ)]
  refine LieSubmodule.lieSpan_le.mpr ?_
  rintro _ ⟨c, rfl⟩
  rw [← LieModule.CharModule.toChar_ofChar φ c, LieModule.CharModule.toChar_eq_smul_gen, map_smul]
  exact Submodule.smul_mem _ _ (LieSubmodule.subset_lieSpan (Set.mem_singleton _))

/-- The quasi-Whittaker subspace `M(φ)_φ = {v ∈ M(φ) | ∀ x ∈ 𝔤_{≥ 1}, ⁅x, v⁆ = φ x • v}`. -/
def quasiWhittakerSpace : Submodule K (QuasiWhittakerModule K φ) where
  carrier := { v | ∀ x : B₁, ⁅(x : G₀), v⁆ = φ x • v }
  add_mem' {_ _} h₁ h₂ x := by rw [lie_add, h₁ x, h₂ x, smul_add]
  zero_mem' x := by rw [lie_zero, smul_zero]
  smul_mem' _ {_} hv x := by rw [lie_smul, hv x, smul_comm]

/-- Defining formula for `quasiWhittakerSpace`. -/
theorem quasiWhittakerSpace_def :
    (quasiWhittakerSpace K φ : Set (QuasiWhittakerModule K φ)) =
      { v | ∀ x : B₁, ⁅(x : G₀), v⁆ = φ x • v } := by
  rfl

@[simp, grind =]
theorem mem_quasiWhittakerSpace_iff {v : QuasiWhittakerModule K φ} :
    v ∈ quasiWhittakerSpace K φ ↔ ∀ x : B₁, ⁅(x : G₀), v⁆ = φ x • v := by
  rfl

/-- The generator `quasiWhittakerGen K φ` lies in `quasiWhittakerSpace K φ`. -/
theorem quasiWhittakerGen_mem_quasiWhittakerSpace :
    quasiWhittakerGen K φ ∈ quasiWhittakerSpace K φ := fun x ↦ lie_quasiWhittakerGen K φ x

/-- The `4 × 4` reducibility test matrix `A_φ` associated to a character `φ` of `𝔤_{≥ 1}`. -/
def quasiWhittakerMatrix : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => -φ witt2P0 | 0, 2 => -3 * φ witt2P0 | 0, 3 => -φ witt2P1
    | 1, 0 => -3 * φ witt2P0 | 1, 1 => -φ witt2P1 | 1, 2 => -φ witt2P1 | 1, 3 => -φ witt2P2
    | 2, 0 => -4 * φ witt2P1 | 2, 1 => -φ witt2P2 | 2, 2 => φ witt2P2 | 2, 3 => -φ witt2P3
    | 3, 0 => -3 * φ witt2P2 | 3, 1 => -φ witt2P3 | 3, 2 => 3 * φ witt2P3 | 3, 3 => 0

/-- Defining formula for `quasiWhittakerMatrix`. -/
theorem quasiWhittakerMatrix_def :
    quasiWhittakerMatrix K φ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -φ witt2P0 | 0, 2 => -3 * φ witt2P0 | 0, 3 => -φ witt2P1
      | 1, 0 => -3 * φ witt2P0 | 1, 1 => -φ witt2P1 | 1, 2 => -φ witt2P1 | 1, 3 => -φ witt2P2
      | 2, 0 => -4 * φ witt2P1 | 2, 1 => -φ witt2P2 | 2, 2 => φ witt2P2 | 2, 3 => -φ witt2P3
      | 3, 0 => -3 * φ witt2P2 | 3, 1 => -φ witt2P3 | 3, 2 => 3 * φ witt2P3 | 3, 3 => 0 := by
  rfl

end QuasiWhittakerDefs

/-! ## Section 7.2.4: Nontriviality, smoothness, height `2`, and reducibility criterion -/

section QuasiWhittakerNontrivial

variable (K : Type*) [Field K]
  (φ : LieAlgebra.LieCharacter K
    (LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)))

/-- Over any field `K`, the cyclic generator `quasiWhittakerGen K φ` is nonzero. -/
theorem quasiWhittakerGen_ne_zero : quasiWhittakerGen K φ ≠ 0 :=
  LieModule.Induced.of_gen_ne_zero (wittZeroSub K) (isCompl_wittZeroSub_wittGeIdeal_one K) φ

/-- Over any field `K`, the universal quasi-Whittaker module `M(φ)` is nontrivial. -/
instance instNontrivialQuasiWhittakerModule : Nontrivial (QuasiWhittakerModule K φ) :=
  ⟨⟨quasiWhittakerGen K φ, 0, quasiWhittakerGen_ne_zero K φ⟩⟩

end QuasiWhittakerNontrivial

section QuasiWhittakerTheory

variable (K : Type*) [Field K] [CharZero K]
  (φ : LieAlgebra.LieCharacter K
    (LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)))

local notation "G₀" => wittGe K (Fin 2) 0
local notation "B₁" => LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)
local notation "UA" => UniversalEnvelopingAlgebra K (wittZeroSub K)

private def witt2P : Fin 4 → B₁
  | 0 => witt2P0 | 1 => witt2P1 | 2 => witt2P2 | 3 => witt2P3

private def idealBracket (x : B₁) (y : G₀) : B₁ :=
  ⟨⁅(x : G₀), y⁆, by rw [← lie_skew]; exact neg_mem ((wittGeIdeal K (Fin 2) 1).lie_mem x.2)⟩

private lemma quasiWhittakerMatrix_eq_phi_bracket (i j : Fin 4) :
    quasiWhittakerMatrix K φ i j =
      φ (idealBracket K (witt2P K i) (wittZeroSubBasis K j : G₀)) := by
  have hskew : ∀ (p : B₁) (b : G₀) (q : B₁) (c : K),
      ⁅b, (p : G₀)⁆ = c • (q : G₀) → φ (idealBracket K p b) = -c * φ q := fun p b q c h ↦ by
    have heq : idealBracket K p b = (-c) • q := Subtype.ext <| by
      change ⁅(p : G₀), b⁆ = (-c) • (q : G₀); rw [← lie_skew, h, neg_smul]
    rw [heq, map_smul, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [quasiWhittakerMatrix_def, Matrix.of_apply, witt2P, Fin.reduceFinMk,
      coe_wittZeroSubBasis_zero, coe_wittZeroSubBasis_one, coe_wittZeroSubBasis_two,
      coe_wittZeroSubBasis_three]
  · simpa using (hskew witt2P0 witt2E witt2P0 0 (by simp [lie_witt2E_witt2P0])).symm
  · simpa using (hskew witt2P0 witt2I witt2P0 1 (by simp [lie_witt2I_witt2P0])).symm
  · simpa using (hskew witt2P0 witt2H witt2P0 3 lie_witt2H_witt2P0).symm
  · simpa using (hskew witt2P0 witt2F witt2P1 1 (by simp [lie_witt2F_witt2P0])).symm
  · simpa using (hskew witt2P1 witt2E witt2P0 3 lie_witt2E_witt2P1).symm
  · simpa using (hskew witt2P1 witt2I witt2P1 1 (by simp [lie_witt2I_witt2P1])).symm
  · simpa using (hskew witt2P1 witt2H witt2P1 1 (by simp [lie_witt2H_witt2P1])).symm
  · simpa using (hskew witt2P1 witt2F witt2P2 1 (by simp [lie_witt2F_witt2P1])).symm
  · simpa using (hskew witt2P2 witt2E witt2P1 4 lie_witt2E_witt2P2).symm
  · simpa using (hskew witt2P2 witt2I witt2P2 1 (by simp [lie_witt2I_witt2P2])).symm
  · simpa using (hskew witt2P2 witt2H witt2P2 (-1) (by simp [lie_witt2H_witt2P2])).symm
  · simpa using (hskew witt2P2 witt2F witt2P3 1 (by simp [lie_witt2F_witt2P2])).symm
  · simpa using (hskew witt2P3 witt2E witt2P2 3 lie_witt2E_witt2P3).symm
  · simpa using (hskew witt2P3 witt2I witt2P3 1 (by simp [lie_witt2I_witt2P3])).symm
  · simpa using (hskew witt2P3 witt2H witt2P3 (-3) lie_witt2H_witt2P3).symm
  · simpa using (hskew witt2P3 witt2F witt2P3 0 (by simp [lie_witt2F_witt2P3])).symm

/-- Every element of `𝔤_{≥ 2}` annihilates the entire universal quasi-Whittaker module `M(φ)`. -/
theorem quasiWhittakerModule_lie_eq_zero_of_mem_wittGeIdeal_two
    {x : G₀} (hx : x ∈ wittGeIdeal K (Fin 2) 2) (v : QuasiWhittakerModule K φ) : ⁅x, v⁆ = 0 := by
  let S : LieSubmodule K G₀ (QuasiWhittakerModule K φ) :=
    { carrier := { w | ∀ y ∈ wittGeIdeal K (Fin 2) 2, ⁅y, w⁆ = 0 }
      add_mem' := fun {_ _} h₁ h₂ y hy ↦ by rw [lie_add, h₁ y hy, h₂ y hy, add_zero]
      zero_mem' := fun y _ ↦ lie_zero y
      smul_mem' := fun _ {_} hw y hy ↦ by rw [lie_smul, hw y hy, smul_zero]
      lie_mem := fun {z _} hw y hy ↦ by
        have hyz : ⁅y, z⁆ ∈ wittGeIdeal K (Fin 2) 2 := by
          rw [← lie_skew]; exact neg_mem ((wittGeIdeal K (Fin 2) 2).lie_mem hy)
        rw [leibniz_lie, hw ⁅y, z⁆ hyz, hw y hy, lie_zero, add_zero] }
  have hgen : quasiWhittakerGen K φ ∈ S := fun y hy ↦ by
    let y' : B₁ := ⟨y, wittGe_antitone K (Fin 2) (by norm_num : (1 : ℤ) ≤ 2) hy⟩
    change ⁅(y' : G₀), quasiWhittakerGen K φ⁆ = 0
    rw [lie_quasiWhittakerGen,
      lieCharacter_wittGeIdeal_one_eq_zero_of_mem_wittGeIdeal_two K φ hy, zero_smul]
  have htop : S = ⊤ := top_unique <|
    (lieSpan_quasiWhittakerGen_eq_top K φ) ▸ LieSubmodule.lieSpan_le.mpr
      (Set.singleton_subset_iff.mpr hgen)
  exact (show v ∈ S by rw [htop]; exact LieSubmodule.mem_top v) x hx

/-- Every universal quasi-Whittaker `𝔤_{≥ 0}`-module `M(φ)` is smooth over `𝔤_{≥ 0}` (in fact,
uniformly annihilated by `𝔤_{≥ 2}`). -/
instance instIsSmoothWittGeZeroModuleQuasiWhittakerModule :
    IsSmoothWittGeZeroModule K (Fin 2) (QuasiWhittakerModule K φ) where
  exists_wittGeIdeal_lie_eq_zero v :=
    ⟨2, fun _ hx ↦ quasiWhittakerModule_lie_eq_zero_of_mem_wittGeIdeal_two K φ hx v⟩

/-- The level-`2` annihilator submodule of `M(φ)` is the entire module `⊤`. -/
theorem wittGeZeroAnnSubmodule_quasiWhittakerModule_two :
    wittGeZeroAnnSubmodule K (Fin 2) (QuasiWhittakerModule K φ) 2 = ⊤ := by
  ext v
  simp only [mem_wittGeZeroAnnSubmodule_iff, LieSubmodule.mem_top, iff_true]
  exact fun x hx ↦ quasiWhittakerModule_lie_eq_zero_of_mem_wittGeIdeal_two K φ hx v

omit [CharZero K] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- When `φ ≠ 0`, some element of `𝔤_{≥ 1}` acts nontrivially on `quasiWhittakerGen K φ`. -/
theorem exists_wittGeIdeal_one_lie_ne_zero (hφ : φ ≠ 0) :
    ∃ x ∈ wittGeIdeal K (Fin 2) 1, ⁅x, quasiWhittakerGen K φ⁆ ≠ 0 := by
  have hex : ∃ y : B₁, φ y ≠ 0 := by
    by_contra h; push Not at h; exact hφ (LieHom.ext h)
  obtain ⟨y, hy⟩ := hex
  exact ⟨y.1, y.2, by
    rw [lie_quasiWhittakerGen]; exact smul_ne_zero hy (quasiWhittakerGen_ne_zero K φ)⟩

/-! ### PBW filtration, height `2`, and leading-term analysis of `δ_x(v) = ⁅x, v⁆ - φ x • v` -/

private noncomputable def charEquiv : UA ≃ₗ[K] QuasiWhittakerModule K φ :=
  LieModule.Induced.charPbwEquiv (wittZeroSub K) (isCompl_wittZeroSub_wittGeIdeal_one K) φ

omit [CharZero K] in
private lemma charEquiv_one : charEquiv K φ 1 = quasiWhittakerGen K φ := by
  rw [charEquiv, LieModule.Induced.charPbwEquiv_one]; rfl

omit [CharZero K] in
private lemma charEquiv_apply (u : UA) :
    charEquiv K φ u = map K (wittZeroSub K).incl u • quasiWhittakerGen K φ := by
  rw [charEquiv, LieModule.Induced.charPbwEquiv_apply]; rfl

omit [CharZero K] in
private lemma lie_charEquiv (a : wittZeroSub K) (u : UA) :
    ⁅(a : G₀), charEquiv K φ u⁆ = charEquiv K φ (UniversalEnvelopingAlgebra.ι K a * u) :=
  LieModule.Induced.lie_charPbwEquiv_of_mem_left (wittZeroSub K)
    (isCompl_wittZeroSub_wittGeIdeal_one K) φ a u

omit [CharZero K] in
private lemma charEquiv_symm_lie (a : wittZeroSub K) (v : QuasiWhittakerModule K φ) :
    (charEquiv K φ).symm ⁅(a : G₀), v⁆ =
      UniversalEnvelopingAlgebra.ι K a * (charEquiv K φ).symm v := by
  have h : ⁅(a : G₀), v⁆ =
      charEquiv K φ (UniversalEnvelopingAlgebra.ι K a * (charEquiv K φ).symm v) := by
    rw [← lie_charEquiv K φ, LinearEquiv.apply_symm_apply]
  rw [h, LinearEquiv.symm_apply_apply]

attribute [irreducible] charEquiv

private noncomputable def deltaOp (x : B₁) :
    QuasiWhittakerModule K φ →ₗ[K] QuasiWhittakerModule K φ where
  toFun v := ⁅(x : G₀), v⁆ - φ x • v
  map_add' _ _ := by simp only [lie_add, smul_add]; abel
  map_smul' r v := by dsimp only [RingHom.id_apply]; rw [lie_smul, smul_sub, smul_comm]

omit [CharZero K] in
private lemma deltaOp_gen (x : B₁) : deltaOp K φ x (quasiWhittakerGen K φ) = 0 := by
  change ⁅(x : G₀), quasiWhittakerGen K φ⁆ - φ x • quasiWhittakerGen K φ = 0
  rw [lie_quasiWhittakerGen, sub_self]

omit [CharZero K] in
private lemma deltaOp_lie_wittZeroSub (x : B₁) (a : wittZeroSub K) (v : QuasiWhittakerModule K φ) :
    deltaOp K φ x ⁅(a : G₀), v⁆ =
      ⁅(a : G₀), deltaOp K φ x v⁆ + deltaOp K φ (idealBracket K x a) v +
        φ (idealBracket K x a) • v := by
  change ⁅(x : G₀), ⁅(a : G₀), v⁆⁆ - φ x • ⁅(a : G₀), v⁆ =
    ⁅(a : G₀), ⁅(x : G₀), v⁆ - φ x • v⁆ +
      (⁅⁅(x : G₀), (a : G₀)⁆, v⁆ - φ (idealBracket K x a) • v) + φ (idealBracket K x a) • v
  rw [lie_sub, lie_smul, leibniz_lie]; abel

private noncomputable def pbwDeltaOp (x : B₁) : UA →ₗ[K] UA :=
  (charEquiv K φ).symm.toLinearMap.comp ((deltaOp K φ x).comp (charEquiv K φ).toLinearMap)

omit [CharZero K] in
private lemma pbwDeltaOp_apply (x : B₁) (u : UA) :
    pbwDeltaOp K φ x u = (charEquiv K φ).symm (deltaOp K φ x (charEquiv K φ u)) := by
  rfl

omit [CharZero K] in
private lemma pbwDeltaOp_symm (x : B₁) (v : QuasiWhittakerModule K φ) :
    pbwDeltaOp K φ x ((charEquiv K φ).symm v) = (charEquiv K φ).symm (deltaOp K φ x v) := by
  rw [pbwDeltaOp_apply, LinearEquiv.apply_symm_apply]

omit [CharZero K] in
private lemma pbwDeltaOp_one (x : B₁) : pbwDeltaOp K φ x 1 = 0 := by
  rw [pbwDeltaOp_apply, charEquiv_one, deltaOp_gen, (charEquiv K φ).symm.map_zero]

omit [CharZero K] in
private lemma deltaOp_charEquiv_ι_mul (x : B₁) (a : wittZeroSub K) (u : UA) :
    deltaOp K φ x (charEquiv K φ (UniversalEnvelopingAlgebra.ι K a * u)) =
      ⁅(a : G₀), deltaOp K φ x (charEquiv K φ u)⁆ +
        deltaOp K φ (idealBracket K x a) (charEquiv K φ u) +
        φ (idealBracket K x a) • charEquiv K φ u := by
  rw [← lie_charEquiv K φ a u, deltaOp_lie_wittZeroSub K φ x a (charEquiv K φ u)]

omit [CharZero K] in
private lemma charEquiv_symm_add_three (v₁ v₂ : QuasiWhittakerModule K φ) (c : K) (u : UA) :
    (charEquiv K φ).symm (v₁ + v₂ + c • charEquiv K φ u) =
      (charEquiv K φ).symm v₁ + (charEquiv K φ).symm v₂ + c • u := by
  have h1 := (charEquiv K φ).symm.map_add (v₁ + v₂) (c • charEquiv K φ u)
  have h2 := (charEquiv K φ).symm.map_add v₁ v₂
  have h3 := (charEquiv K φ).symm.map_smul c (charEquiv K φ u)
  rw [h1, h2, h3, LinearEquiv.symm_apply_apply]

omit [CharZero K] in
private lemma pbwDeltaOp_ι_mul (x : B₁) (a : wittZeroSub K) (u : UA) :
    pbwDeltaOp K φ x (UniversalEnvelopingAlgebra.ι K a * u) =
      UniversalEnvelopingAlgebra.ι K a * pbwDeltaOp K φ x u +
        pbwDeltaOp K φ (idealBracket K x a) u + φ (idealBracket K x a) • u := by
  rw [pbwDeltaOp_apply, deltaOp_charEquiv_ι_mul, charEquiv_symm_add_three,
    charEquiv_symm_lie, ← pbwDeltaOp_apply, ← pbwDeltaOp_apply]

attribute [irreducible] pbwDeltaOp

omit [CharZero K] in
private lemma deltaOp_mem_pbwFiltrationPrevious :
    ∀ (k : ℕ) (x : B₁) (u : UA), u ∈ pbwFiltration K (wittZeroSub K) k →
      pbwDeltaOp K φ x u ∈ pbwFiltrationPrevious K (wittZeroSub K) k := by
  intro k; induction k with
  | zero =>
    intro x u hu; rw [pbwFiltration_zero] at hu; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
    rw [Algebra.algebraMap_eq_smul_one, map_smul, pbwDeltaOp_one, smul_zero]; exact zero_mem _
  | succ k ih =>
    intro x u hu
    let P : Submodule K UA :=
      (pbwFiltrationPrevious K (wittZeroSub K) (k + 1)).comap (pbwDeltaOp K φ x)
    suffices hle : pbwFiltration K (wittZeroSub K) (k + 1) ≤ P from hle hu
    rw [pbwFiltration_le_iff]; intro l hl
    cases l with
    | nil =>
      change pbwDeltaOp K φ x 1 ∈ pbwFiltrationPrevious K (wittZeroSub K) (k + 1)
      rw [pbwDeltaOp_one]; exact zero_mem _
    | cons a l' =>
      let u' := (l'.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod
      have hu' : u' ∈ pbwFiltration K (wittZeroSub K) k :=
        prod_map_ι_mem_pbwFiltration K (wittZeroSub K) (by simpa using hl)
      change pbwDeltaOp K φ x (UniversalEnvelopingAlgebra.ι K a * u') ∈
        pbwFiltrationPrevious K (wittZeroSub K) (k + 1)
      rw [pbwDeltaOp_ι_mul, pbwFiltrationPrevious_succ]
      have hterm1 : UniversalEnvelopingAlgebra.ι K a * pbwDeltaOp K φ x u' ∈
          pbwFiltration K (wittZeroSub K) k := by
        have hprev := ih x u' hu'
        cases k with
        | zero =>
          rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hprev
          rw [hprev, mul_zero]; exact zero_mem _
        | succ m =>
          rw [pbwFiltrationPrevious_succ] at hprev
          simpa only [Nat.add_comm 1 m] using mul_mem_pbwFiltration K (wittZeroSub K)
            (ι_mem_pbwFiltration_one K (wittZeroSub K) a) hprev
      exact add_mem (add_mem hterm1 (pbwFiltrationPrevious_le K (wittZeroSub K) k
        (ih (idealBracket K x a) u' hu'))) (Submodule.smul_mem _ _ hu')

omit [CharZero K] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- For any nonzero Lie character `φ ≠ 0` of `𝔤_{≥ 1}`, the `𝔤_{≥ 1}`-annihilator submodule
`M(φ)^{(1)}` is trivial (`= ⊥`). -/
theorem wittGeZeroAnnSubmodule_quasiWhittakerModule_one_eq_bot (hφ : φ ≠ 0) :
    wittGeZeroAnnSubmodule K (Fin 2) (QuasiWhittakerModule K φ) 1 = ⊥ := by
  classical
  have hex : ∃ x₀ : B₁, φ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hφ (LieHom.ext h)
  obtain ⟨x₀, hx₀⟩ := hex
  rw [eq_bot_iff]
  intro v hv
  rw [LieSubmodule.mem_bot]
  by_contra hv0
  set u := (charEquiv K φ).symm v
  have hu0 : u ≠ 0 := fun h ↦ hv0 ((charEquiv K φ).symm.injective (h.trans (map_zero _).symm))
  have hex_k : ∃ k : ℕ, u ∈ pbwFiltration K (wittZeroSub K) k :=
    exists_mem_pbwFiltration K (wittZeroSub K) u
  let k := Nat.find hex_k
  have huk : u ∈ pbwFiltration K (wittZeroSub K) k := Nat.find_spec hex_k
  have hprev := deltaOp_mem_pbwFiltrationPrevious K φ k x₀ u huk
  have hdelta : deltaOp K φ x₀ v = -(φ x₀ • v) := by
    change ⁅(x₀ : G₀), v⁆ - φ x₀ • v = -(φ x₀ • v)
    rw [(mem_wittGeZeroAnnSubmodule_iff K (Fin 2) _).mp hv x₀.1 x₀.2, zero_sub]
  have hsymm : (charEquiv K φ).symm (-(φ x₀ • v)) = -(φ x₀ • u) := by
    rw [map_neg, map_smul]
  rw [pbwDeltaOp_symm K φ x₀ v, hdelta, hsymm] at hprev
  have hu_prev : u ∈ pbwFiltrationPrevious K (wittZeroSub K) k := by
    have hsmul := Submodule.smul_mem _ (-(φ x₀)⁻¹) hprev
    rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hx₀, one_smul] at hsmul
  rcases hk : k with _ | m
  · rw [hk, pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu_prev
    exact hu0 hu_prev
  · rw [hk, pbwFiltrationPrevious_succ] at hu_prev
    exact Nat.find_min hex_k (by omega : m < k) hu_prev

/-- For any nonzero Lie character `φ ≠ 0` of `𝔤_{≥ 1}`, the universal quasi-Whittaker
`𝔤_{≥ 0}`-module `M(φ)` has height `2`. -/
theorem wittGeZeroHeight_quasiWhittakerModule (hφ : φ ≠ 0) :
    wittGeZeroHeight K (Fin 2) (QuasiWhittakerModule K φ) = 2 := by
  rw [wittGeZeroHeight_eq_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [wittGeZeroAnnSubmodule_quasiWhittakerModule_two K φ]
    exact top_ne_bot
  · refine le_bot_iff.mp ?_
    rw [← wittGeZeroAnnSubmodule_quasiWhittakerModule_one_eq_bot K φ hφ]
    exact wittGeZeroAnnSubmodule_mono K (Fin 2) (QuasiWhittakerModule K φ) (by omega)

/-- For any nonzero Lie character `φ ≠ 0` of `𝔤_{≥ 1}`, `M(φ)` is a homogeneous smooth
`𝔤_{≥ 0}`-module (`M(φ)^{(2)} = M(φ)`). -/
theorem isHomogeneousSmoothModule_quasiWhittakerModule (hφ : φ ≠ 0) :
    IsHomogeneousSmoothModule K (Fin 2) (QuasiWhittakerModule K φ) := by
  rw [isHomogeneousSmoothModule_iff, wittGeZeroHeight_quasiWhittakerModule K φ hφ,
    wittGeZeroAnnSubmodule_quasiWhittakerModule_two K φ]

private noncomputable def wordDeriv (x : B₁) : List (wittZeroSub K) → UA
  | [] => 0
  | a :: l =>
      φ (idealBracket K x a) • (l.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod +
        UniversalEnvelopingAlgebra.ι K a * wordDeriv x l

omit [CharZero K] in
private lemma wordDeriv_append (x : B₁) (l₁ l₂ : List (wittZeroSub K)) :
    wordDeriv K φ x (l₁ ++ l₂) =
      wordDeriv K φ x l₁ * (l₂.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod +
        (l₁.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod * wordDeriv K φ x l₂ := by
  induction l₁ with
  | nil => simp [wordDeriv]
  | cons a l₁ ih =>
    simp only [List.cons_append, wordDeriv, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih, mul_add, add_mul, mul_assoc, smul_mul_assoc]
    abel

private lemma wordDeriv_replicate (x : B₁) (a : wittZeroSub K) (n : ℕ) :
    wordDeriv K φ x (List.replicate n a) =
      ((n : K) * φ (idealBracket K x a)) • UniversalEnvelopingAlgebra.ι K a ^ (n - 1) := by
  induction n with
  | zero => simp [wordDeriv]
  | succ n ih =>
    simp only [List.replicate_succ, wordDeriv, List.map_replicate, List.prod_replicate, ih,
      Nat.add_sub_cancel, Algebra.mul_smul_comm]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : φ (idealBracket K x a) • UniversalEnvelopingAlgebra.ι K a ^ (m + 1) =
          (1 * φ (idealBracket K x a)) • UniversalEnvelopingAlgebra.ι K a ^ (m + 1) := by
        rw [one_mul]
      rw [Nat.add_sub_cancel, ← pow_succ', h1, ← add_smul]
      congr 1; push_cast; ring

omit [CharZero K] in
private lemma deltaOp_word_sub_wordDeriv_mem (x : B₁) :
    ∀ l : List (wittZeroSub K),
      pbwDeltaOp K φ x (l.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod -
        wordDeriv K φ x l ∈ pbwFiltrationPrevious K (wittZeroSub K) (l.length - 1) := by
  intro l; induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, wordDeriv, sub_zero, List.length_nil, Nat.zero_sub,
      pbwFiltrationPrevious_zero, Submodule.mem_bot, pbwDeltaOp_one]
  | cons a l ih =>
    let u := (l.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod
    have hact : pbwDeltaOp K φ x (UniversalEnvelopingAlgebra.ι K a * u) -
        wordDeriv K φ x (a :: l) =
      UniversalEnvelopingAlgebra.ι K a * (pbwDeltaOp K φ x u - wordDeriv K φ x l) +
        pbwDeltaOp K φ (idealBracket K x a) u := by
      rw [pbwDeltaOp_ι_mul]
      simp only [wordDeriv, mul_sub]; abel
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    rw [hact]
    refine add_mem ?_ (deltaOp_mem_pbwFiltrationPrevious K φ l.length (idealBracket K x a) u
      (prod_map_ι_mem_pbwFiltration K (wittZeroSub K) le_rfl))
    cases l with
    | nil =>
      rw [List.length_nil, pbwFiltrationPrevious_zero, Submodule.mem_bot] at ih ⊢; rw [ih, mul_zero]
    | cons _ l' =>
      simpa only [List.length_cons, Nat.add_sub_cancel, Nat.add_comm 1 l'.length] using
        mul_mem_pbwFiltrationPrevious_right K (wittZeroSub K)
          (ι_mem_pbwFiltration_one K (wittZeroSub K) a) ih

private lemma pbwBasis_fin4_eq (α : Fin 4 →₀ ℕ) :
    (wittZeroSubBasis K).pbwBasis α =
      UniversalEnvelopingAlgebra.ι K (wittZeroSubBasis K 0) ^ α 0 *
      UniversalEnvelopingAlgebra.ι K (wittZeroSubBasis K 1) ^ α 1 *
      UniversalEnvelopingAlgebra.ι K (wittZeroSubBasis K 2) ^ α 2 *
      UniversalEnvelopingAlgebra.ι K (wittZeroSubBasis K 3) ^ α 3 := by
  have h := Module.Basis.pbwBasis_eq_prod_pow_fin (wittZeroSubBasis K) (fun i ↦ α i)
  have heq : Finsupp.equivFunOnFinite.symm (fun i ↦ α i) = α := by ext i; rfl
  rw [heq] at h
  simpa [List.finRange, mul_assoc] using h

private lemma deltaOp_pbwBasis_sub_mem (x : B₁) (α : Fin 4 →₀ ℕ) :
    pbwDeltaOp K φ x ((wittZeroSubBasis K).pbwBasis α) -
      ∑ r : Fin 4, ((α r : K) * φ (idealBracket K x (wittZeroSubBasis K r))) •
        (wittZeroSubBasis K).pbwBasis (α - Finsupp.single r 1) ∈
      pbwFiltrationPrevious K (wittZeroSub K) (α.degree - 1) := by
  let b := wittZeroSubBasis K
  let l := List.replicate (α 0) (b 0) ++ List.replicate (α 1) (b 1) ++
    List.replicate (α 2) (b 2) ++ List.replicate (α 3) (b 3)
  have hlen : l.length = α.degree := by
    simp [l, Finsupp.degree_eq_sum, Fin.sum_univ_four, add_assoc]
  have hprod : (l.map ⇑(UniversalEnvelopingAlgebra.ι K)).prod = b.pbwBasis α := by
    simp [l, pbwBasis_fin4_eq, b, mul_assoc]
  have hderiv : wordDeriv K φ x l =
      ∑ r : Fin 4, ((α r : K) * φ (idealBracket K x (b r))) •
        b.pbwBasis (α - Finsupp.single r 1) := by
    dsimp only [b, l]
    simp only [wordDeriv_append, wordDeriv_replicate, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, Fin.sum_univ_four, pbwBasis_fin4_eq,
      Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Nat.sub_zero, add_mul, smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
  simpa only [hlen, hprod, hderiv] using deltaOp_word_sub_wordDeriv_mem K φ x l

private lemma top_coeff_eq_zero_of_deltaOp_eq_zero
    (hdet : (quasiWhittakerMatrix K φ).det ≠ 0) {k : ℕ} {u : UA}
    (hu : u ∈ pbwFiltration K (wittZeroSub K) (k + 1))
    (hdelta : ∀ i : Fin 4, pbwDeltaOp K φ (witt2P K i) u = 0)
    {α : Fin 4 →₀ ℕ} (hαdeg : α.degree = k + 1) :
    (wittZeroSubBasis K).pbwBasis.repr u α = 0 := by
  classical
  set c := (wittZeroSubBasis K).pbwBasis.repr u
  have hsupp_le : ∀ γ ∈ c.support, γ.degree ≤ k + 1 :=
    (Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (wittZeroSubBasis K)).mp hu
  set sTop := c.support.filter (fun γ ↦ γ.degree = k + 1)
  set sLow := c.support.filter (fun γ ↦ γ.degree ≠ k + 1)
  set uTop := ∑ γ ∈ sTop, c γ • (wittZeroSubBasis K).pbwBasis γ
  set uLow := ∑ γ ∈ sLow, c γ • (wittZeroSubBasis K).pbwBasis γ
  have hu_split : u = uTop + uLow := by
    have h1 : u = ∑ γ ∈ c.support, c γ • (wittZeroSubBasis K).pbwBasis γ := by
      conv_lhs => rw [← (wittZeroSubBasis K).pbwBasis.linearCombination_repr u]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not c.support (fun γ ↦ γ.degree = k + 1)]
  have huLow_mem : uLow ∈ pbwFiltration K (wittZeroSub K) k := by
    refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _ ?_
    rw [Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (wittZeroSubBasis K)]
    intro δ hδ
    rw [Module.Basis.repr_self, Finsupp.mem_support_iff, Finsupp.single_apply] at hδ
    have hδγ : γ = δ := by by_contra hne; simp [hne] at hδ
    subst hδγ
    have h1 := hsupp_le γ (Finset.mem_filter.mp hγ).1
    have h2 := (Finset.mem_filter.mp hγ).2
    omega
  obtain ⟨r₀, hr₀⟩ := Finsupp.support_nonempty_iff.mpr
    (show α ≠ 0 from fun h0 ↦ by simp [h0] at hαdeg)
  have hr₀_ne : α r₀ ≠ 0 := Finsupp.mem_support_iff.mp hr₀
  set β := α - Finsupp.single r₀ 1
  have hβ_add : β + Finsupp.single r₀ 1 = α := Finsupp.sub_add_single_one_cancel hr₀_ne
  have hβ_deg : β.degree = k := by
    have h1 : β.degree + 1 = α.degree := by
      simpa only [← Finsupp.degree_eq_weight_one] using
        Finsupp.weight_sub_single_add (w := fun _ : Fin 4 ↦ (1 : ℕ)) hr₀_ne
    omega
  let vec : Fin 4 → K := fun r ↦ ((β r + 1 : ℕ) : K) * c (β + Finsupp.single r 1)
  have hmulVec : (quasiWhittakerMatrix K φ).mulVec vec = 0 := by
    funext i
    let x := witt2P K i
    let v_x : UA := ∑ γ ∈ sTop, c γ • ∑ r : Fin 4,
      ((γ r : K) * φ (idealBracket K x (wittZeroSubBasis K r))) •
        (wittZeroSubBasis K).pbwBasis (γ - Finsupp.single r 1)
    have hv_mem : v_x ∈ pbwFiltrationPrevious K (wittZeroSub K) k := by
      have htop_x : pbwDeltaOp K φ x uTop - v_x ∈ pbwFiltrationPrevious K (wittZeroSub K) k := by
        rw [show pbwDeltaOp K φ x uTop =
          ∑ γ ∈ sTop, c γ • pbwDeltaOp K φ x ((wittZeroSubBasis K).pbwBasis γ) by
          simp only [uTop, map_sum, map_smul], ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun γ hγ ↦ ?_
        rw [← smul_sub]
        exact Submodule.smul_mem _ _ <| by
          simpa only [(Finset.mem_filter.mp hγ).2, Nat.add_sub_cancel] using
            deltaOp_pbwBasis_sub_mem K φ x γ
      have hzero_x : pbwDeltaOp K φ x uTop + pbwDeltaOp K φ x uLow = 0 := by
        rw [← map_add, ← hu_split, hdelta i]
      have hsum_eq : v_x = -(pbwDeltaOp K φ x uTop - v_x) - pbwDeltaOp K φ x uLow := calc
        v_x = v_x - 0 := (sub_zero v_x).symm
        _ = v_x - (pbwDeltaOp K φ x uTop + pbwDeltaOp K φ x uLow) := by rw [hzero_x]
        _ = -(pbwDeltaOp K φ x uTop - v_x) - pbwDeltaOp K φ x uLow := by abel
      rw [hsum_eq]
      exact sub_mem (neg_mem htop_x) (deltaOp_mem_pbwFiltrationPrevious K φ k x uLow huLow_mem)
    have hrepr_zero : (wittZeroSubBasis K).pbwBasis.repr v_x β = 0 := by
      cases k with
      | zero =>
        rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hv_mem
        rw [hv_mem, map_zero, Finsupp.zero_apply]
      | succ k' =>
        rw [pbwFiltrationPrevious_succ,
          Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (wittZeroSubBasis K)] at hv_mem
        by_contra hne; have := hv_mem β (Finsupp.mem_support_iff.mpr hne); omega
    have hrepr_eval : (wittZeroSubBasis K).pbwBasis.repr v_x β =
        ((quasiWhittakerMatrix K φ).mulVec vec) i := by
      have hsum1 : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → ((Fin 4 →₀ ℕ) →₀ K)),
          (∑ γ ∈ s, g γ) β = ∑ γ ∈ s, g γ β := fun s g ↦ by
        induction s using Finset.induction_on <;> simp [*]
      have hsum2 : ∀ (g : Fin 4 → ((Fin 4 →₀ ℕ) →₀ K)),
          (∑ r : Fin 4, g r) β = ∑ r : Fin 4, g r β := fun g ↦ by
        simp [Fin.sum_univ_four]
      have hmulVec_i : (quasiWhittakerMatrix K φ).mulVec vec i =
          ∑ r : Fin 4, quasiWhittakerMatrix K φ i r * vec r := rfl
      rw [hmulVec_i]
      simp only [v_x, map_sum, map_smul, Module.Basis.repr_self, hsum1, hsum2,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [quasiWhittakerMatrix_eq_phi_bracket K φ i r]
      have hterm : ∀ γ ∈ sTop,
          c γ * (((γ r : K) * φ (idealBracket K x (wittZeroSubBasis K r))) *
            if γ - Finsupp.single r 1 = β then 1 else 0) =
          if γ = β + Finsupp.single r 1 then
            φ (idealBracket K x (wittZeroSubBasis K r)) * vec r else 0 := fun γ _ ↦ by
        by_cases hγr : γ = β + Finsupp.single r 1
        · subst hγr
          simp only [add_tsub_cancel_right, ↓reduceIte, mul_one, Finsupp.add_apply,
            Finsupp.single_eq_same, vec]; ring
        · simp only [hγr, ↓reduceIte]
          by_cases hsub : γ - Finsupp.single r 1 = β
          · by_cases hr0 : γ r = 0
            · simp [hr0]
            · exact absurd (by rw [← hsub, Finsupp.sub_add_single_one_cancel hr0]) hγr
          · simp [hsub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have hc0 : c (β + Finsupp.single r 1) = 0 := by
          by_contra hne; apply hmem
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, by
            rw [map_add, Finsupp.degree_single, hβ_deg]⟩
        simp [vec, hc0]
    rw [Pi.zero_apply, ← hrepr_eval, hrepr_zero]
  have hr0_eq : ((β r₀ + 1 : ℕ) : K) * c α = 0 := by
    simpa only [vec, hβ_add, Pi.zero_apply] using
      congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec) r₀
  exact (mul_eq_zero.mp hr0_eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

private lemma isIrreducible_of_det_ne_zero (hdet : (quasiWhittakerMatrix K φ).det ≠ 0) :
    LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K φ) := by
  refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
  have hex_deg : ∃ n : ℕ, ∃ w ∈ W, w ≠ 0 ∧
      (charEquiv K φ).symm w ∈ pbwFiltration K (wittZeroSub K) n := by
    have hex0 : ∃ w : QuasiWhittakerModule K φ, w ∈ W ∧ w ≠ 0 := by
      by_contra h; push Not at h; exact hW ((LieSubmodule.eq_bot_iff W).mpr h)
    obtain ⟨w₀, hw₀W, hw₀ne⟩ := hex0
    obtain ⟨n, hn⟩ := exists_mem_pbwFiltration K (wittZeroSub K) ((charEquiv K φ).symm w₀)
    exact ⟨n, w₀, hw₀W, hw₀ne, hn⟩
  classical
  let m := Nat.find hex_deg
  obtain ⟨w, hwW, hwne, hwm⟩ := Nat.find_spec hex_deg
  change (charEquiv K φ).symm w ∈ pbwFiltration K (wittZeroSub K) m at hwm
  cases hm : m with
  | zero =>
    rw [hm, pbwFiltration_zero] at hwm
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp hwm
    have hw_eq : w = c • quasiWhittakerGen K φ := by
      have h1 := congrArg (charEquiv K φ) hc
      rw [LinearEquiv.apply_symm_apply, Algebra.algebraMap_eq_smul_one, (charEquiv K φ).map_smul,
        charEquiv_one] at h1
      exact h1.symm
    have hc0 : c ≠ 0 := fun hc0 ↦ hwne (by rw [hw_eq, hc0, zero_smul])
    have hgenW : quasiWhittakerGen K φ ∈ W := by
      have := W.smul_mem c⁻¹ hwW
      rwa [hw_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    exact top_unique <| (lieSpan_quasiWhittakerGen_eq_top K φ) ▸
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hgenW)
  | succ k =>
    exfalso; rw [hm] at hwm
    have hmin : ∀ v ∈ W, (charEquiv K φ).symm v ∈ pbwFiltration K (wittZeroSub K) k → v = 0 :=
      fun v hvW hvk ↦ by_contra fun hvne ↦ Nat.find_min hex_deg (by omega) ⟨v, hvW, hvne, hvk⟩
    have hdelta : ∀ i : Fin 4,
        pbwDeltaOp K φ (witt2P K i) ((charEquiv K φ).symm w) = 0 := fun i ↦ by
      rw [pbwDeltaOp_symm]
      have h0 : deltaOp K φ (witt2P K i) w = 0 := by
        refine hmin _ (sub_mem (W.lie_mem hwW) (W.smul_mem (φ (witt2P K i)) hwW)) ?_
        have h := deltaOp_mem_pbwFiltrationPrevious K φ (k + 1) (witt2P K i)
          ((charEquiv K φ).symm w) hwm
        rwa [pbwDeltaOp_symm, pbwFiltrationPrevious_succ] at h
      rw [h0, (charEquiv K φ).symm.map_zero]
    have huk : (charEquiv K φ).symm w ∈ pbwFiltration K (wittZeroSub K) k := by
      rw [Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (wittZeroSubBasis K)]
      intro α hα
      have hle :=
        (Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (wittZeroSubBasis K)).mp hwm α hα
      have hne : α.degree ≠ k + 1 := fun heq ↦
        Finsupp.mem_support_iff.mp hα
          (top_coeff_eq_zero_of_deltaOp_eq_zero K φ hdet hwm hdelta heq)
      omega
    exact hwne (hmin w hwW huk)

private lemma mulVec_eq_zero_iff_mem_quasiWhittakerSpace
    (hq0 : φ (witt2Q0 (K := K)) = 0) (hq1 : φ (witt2Q1 (K := K)) = 0) (a : Fin 4 → K) :
    ⁅a 0 • witt2E (K := K) + a 1 • witt2I (K := K) + a 2 • witt2H (K := K) +
      a 3 • witt2F (K := K), quasiWhittakerGen K φ⁆ ∈ quasiWhittakerSpace K φ ↔
      (quasiWhittakerMatrix K φ).mulVec a = 0 := by
  let y : G₀ :=
    a 0 • witt2E (K := K) + a 1 • witt2I (K := K) + a 2 • witt2H (K := K) + a 3 • witt2F (K := K)
  have hy_sum : y = ∑ j : Fin 4, a j • (wittZeroSubBasis K j : G₀) := by simp [y, Fin.sum_univ_four]
  have hy0 : y ∈ wittZeroSub K :=
    add_mem (add_mem (add_mem (Submodule.smul_mem _ _ witt2E_mem_wittZeroSub)
      (Submodule.smul_mem _ _ witt2I_mem_wittZeroSub))
      (Submodule.smul_mem _ _ witt2H_mem_wittZeroSub))
      (Submodule.smul_mem _ _ witt2F_mem_wittZeroSub)
  have hcomm : ∀ x : B₁,
      ⁅(x : G₀), ⁅y, quasiWhittakerGen K φ⁆⁆ = φ x • ⁅y, quasiWhittakerGen K φ⁆ ↔
        φ (idealBracket K x y) = 0 := fun x ↦ by
    have h1 : ⁅(x : G₀), ⁅y, quasiWhittakerGen K φ⁆⁆ - φ x • ⁅y, quasiWhittakerGen K φ⁆ =
        φ (idealBracket K x y) • quasiWhittakerGen K φ := by
      rw [leibniz_lie, lie_quasiWhittakerGen, lie_smul, add_sub_cancel_right]
      exact lie_quasiWhittakerGen K φ (idealBracket K x y)
    rw [← sub_eq_zero, h1, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right (quasiWhittakerGen_ne_zero K φ), Or.inl⟩
  have hphi_P : ∀ i : Fin 4,
      φ (idealBracket K (witt2P K i) y) = ((quasiWhittakerMatrix K φ).mulVec a) i := fun i ↦ by
    have hid : idealBracket K (witt2P K i) y =
        ∑ j : Fin 4, a j • idealBracket K (witt2P K i) (wittZeroSubBasis K j : G₀) := Subtype.ext <|
      by simp only [idealBracket, hy_sum, Fin.sum_univ_four, lie_add, lie_smul,
        AddMemClass.coe_add, SetLike.val_smul]
    rw [hid, map_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, quasiWhittakerMatrix_eq_phi_bracket K φ i j, mul_comm]
  refine ⟨fun hmem ↦ funext fun i ↦ (hphi_P i) ▸ (hcomm (witt2P K i)).mp (hmem (witt2P K i)),
    fun hmul x ↦ (hcomm x).mpr ?_⟩
  obtain ⟨c, d, hrem⟩ := exists_sub_mem_wittGeIdeal_two K x
  let xP : B₁ :=
    c 0 • witt2P0 (K := K) + c 1 • witt2P1 (K := K) +
    c 2 • witt2P2 (K := K) + c 3 • witt2P3 (K := K)
  let xQ : B₁ := d 0 • witt2Q0 (K := K) + d 1 • witt2Q1 (K := K)
  let xRem : B₁ := x - (xP + xQ)
  have hxRem_mem : (xRem : G₀) ∈ wittGeIdeal K (Fin 2) 2 := by
    simpa only [xRem, xP, xQ, add_assoc] using hrem
  have hphi_rem : φ (idealBracket K xRem y) = 0 :=
    lieCharacter_wittGeIdeal_one_eq_zero_of_mem_wittGeIdeal_two K φ (by
      change ⁅(xRem : G₀), y⁆ ∈ wittGeIdeal K (Fin 2) 2
      rw [← lie_skew]; exact neg_mem ((wittGeIdeal K (Fin 2) 2).lie_mem hxRem_mem))
  have hphi_Q : φ (idealBracket K xQ y) = 0 := by
    obtain ⟨e0, e1, he⟩ := exists_lie_witt2Q_eq K hy0 (d 0) (d 1)
    have hbr_eq : idealBracket K xQ y = -(e0 • witt2Q0 (K := K) + e1 • witt2Q1 (K := K)) :=
      Subtype.ext <| by
        change ⁅(xQ : G₀), y⁆ = -((e0 • witt2Q0 (K := K) + e1 • witt2Q1 (K := K) : B₁) : G₀)
        rw [← lie_skew, he]
    rw [hbr_eq, map_neg, map_add, map_smul, map_smul, hq0, hq1, smul_zero, smul_zero, add_zero,
      neg_zero]
  have hphi_xP : φ (idealBracket K xP y) = 0 := by
    have hid : idealBracket K xP y =
        c 0 • idealBracket K (witt2P K 0) y + c 1 • idealBracket K (witt2P K 1) y +
        c 2 • idealBracket K (witt2P K 2) y + c 3 • idealBracket K (witt2P K 3) y :=
      Subtype.ext <| by simp [idealBracket, xP, witt2P, add_lie, smul_lie]
    rw [hid, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hphi_P 0, hphi_P 1, hphi_P 2, hphi_P 3, hmul]; simp
  have hsplit : idealBracket K x y =
      idealBracket K xP y + idealBracket K xQ y + idealBracket K xRem y := Subtype.ext <| by
    change ⁅(x : G₀), y⁆ = ⁅(xP : G₀), y⁆ + ⁅(xQ : G₀), y⁆ + ⁅(xRem : G₀), y⁆
    rw [show x = xP + xQ + xRem by simp [xRem]]; simp [add_lie]
  rw [hsplit, map_add, map_add, hphi_xP, hphi_Q, hphi_rem, add_zero, add_zero]

private lemma iota_wittZeroSubBasis_ne_zero {a : Fin 4 → K} (ha : a ≠ 0) :
    UniversalEnvelopingAlgebra.ι K
      (a 0 • wittZeroSubBasis K 0 + a 1 • wittZeroSubBasis K 1 +
        a 2 • wittZeroSubBasis K 2 + a 3 • wittZeroSubBasis K 3) ≠ 0 := by
  intro hι0
  let y₀ : wittZeroSub K :=
    a 0 • wittZeroSubBasis K 0 + a 1 • wittZeroSubBasis K 1 +
    a 2 • wittZeroSubBasis K 2 + a 3 • wittZeroSubBasis K 3
  have hy₀_eq : UniversalEnvelopingAlgebra.ι K y₀ =
      ∑ j : Fin 4, a j • (wittZeroSubBasis K).pbwBasis (Finsupp.single j 1) := by
    rw [show y₀ = ∑ j : Fin 4, a j • wittZeroSubBasis K j by simp [y₀, Fin.sum_univ_four],
      map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Module.Basis.pbwBasis_single, pow_one]
  have hinj : ∀ j k : Fin 4, Finsupp.single j (1 : ℕ) = Finsupp.single k 1 ↔ j = k :=
    fun j k ↦ ⟨fun h ↦ (Finsupp.single_left_inj one_ne_zero).mp h, fun h ↦ h ▸ rfl⟩
  apply ha; funext i
  have hc := congrArg (fun u ↦ (wittZeroSubBasis K).pbwBasis.repr u (Finsupp.single i 1))
    (hy₀_eq.symm.trans hι0)
  simp only [Fin.sum_univ_four, map_add, map_smul, Module.Basis.repr_self, map_zero,
    Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Finsupp.zero_apply] at hc
  fin_cases i <;> simpa [hinj] using hc

omit [CharZero K] in
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
private lemma not_exists_mul_ι_eq_one (y₀ : wittZeroSub K) :
    ¬ ∃ u : UA, u * UniversalEnvelopingAlgebra.ι K y₀ = 1 := by
  rintro ⟨u, hu_eq⟩
  let ε : UA →ₐ[K] K := UniversalEnvelopingAlgebra.lift K (0 : wittZeroSub K →ₗ⁅K⁆ K)
  exact zero_ne_one <| calc (0 : K) = ε u * 0 := (mul_zero _).symm
    _ = ε u * ε (UniversalEnvelopingAlgebra.ι K y₀) := by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
    _ = ε (u * UniversalEnvelopingAlgebra.ι K y₀) := (map_mul ε _ _).symm
    _ = 1 := by rw [hu_eq, map_one]

omit [CharZero K] in
private lemma apply_charEquiv_eq_charEquiv_mul
    (g : QuasiWhittakerModule K φ →ₗ⁅K,G₀⁆ QuasiWhittakerModule K φ) (u u₀ : UA)
    (hg : g (quasiWhittakerGen K φ) = charEquiv K φ u₀) :
    g (charEquiv K φ u) = charEquiv K φ (u * u₀) := by
  rw [charEquiv_apply, ← LieModule.Induced.representation_apply, map_representation,
    LieModule.Induced.representation_apply, hg, charEquiv_apply, charEquiv_apply,
    smul_smul, ← map_mul]

private noncomputable def quasiWhittakerEndo
    (v : QuasiWhittakerModule K φ) (hv_mem : v ∈ quasiWhittakerSpace K φ) :
    QuasiWhittakerModule K φ →ₗ⁅K,G₀⁆ QuasiWhittakerModule K φ :=
  LieModule.Induced.lift
    { toFun := fun c ↦ LieModule.CharModule.ofChar c • v
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_smul]
      map_lie' := fun {x c} ↦ by
        simp only [LieModule.CharModule.ofChar_lie, mul_smul]
        change (φ x) • (LieModule.CharModule.ofChar c • v) =
          ⁅(x : G₀), LieModule.CharModule.ofChar c • v⁆
        rw [lie_smul, (mem_quasiWhittakerSpace_iff K φ).mp hv_mem x, smul_comm] }

omit [CharZero K] in
private lemma quasiWhittakerEndo_gen
    (v : QuasiWhittakerModule K φ) (hv_mem : v ∈ quasiWhittakerSpace K φ) :
    quasiWhittakerEndo K φ v hv_mem (quasiWhittakerGen K φ) = v := by
  rw [quasiWhittakerEndo, quasiWhittakerGen_def, LieModule.Induced.lift_of]
  simp

attribute [irreducible] quasiWhittakerEndo

private lemma not_isIrreducible_of_exists_mem_quasiWhittakerSpace
    {a : Fin 4 → K} (ha : a ≠ 0)
    (hmem : ⁅a 0 • witt2E (K := K) + a 1 • witt2I (K := K) + a 2 • witt2H (K := K) +
      a 3 • witt2F (K := K), quasiWhittakerGen K φ⁆ ∈ quasiWhittakerSpace K φ) :
    ¬ LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K φ) := by
  let y₀ : wittZeroSub K :=
    a 0 • wittZeroSubBasis K 0 + a 1 • wittZeroSubBasis K 1 +
    a 2 • wittZeroSubBasis K 2 + a 3 • wittZeroSubBasis K 3
  have hy₀_coe : (y₀ : G₀) =
      a 0 • witt2E (K := K) + a 1 • witt2I (K := K) + a 2 • witt2H (K := K) +
        a 3 • witt2F (K := K) := by
    simp [y₀]
  let v : QuasiWhittakerModule K φ := ⁅(y₀ : G₀), quasiWhittakerGen K φ⁆
  have hv_mem : v ∈ quasiWhittakerSpace K φ := by rwa [← hy₀_coe] at hmem
  have hv_eq_pbw : v = charEquiv K φ (UniversalEnvelopingAlgebra.ι K y₀) := by
    change ⁅(y₀ : G₀), quasiWhittakerGen K φ⁆ = _
    rw [← charEquiv_one K φ, lie_charEquiv K φ y₀ 1, mul_one]
  have hv_ne : v ≠ 0 := fun hv0 ↦
    iota_wittZeroSubBasis_ne_zero K ha
      ((charEquiv K φ).injective (by rw [← hv_eq_pbw, hv0, (charEquiv K φ).map_zero]))
  let g := quasiWhittakerEndo K φ v hv_mem
  have hg_gen : g (quasiWhittakerGen K φ) = v := quasiWhittakerEndo_gen K φ v hv_mem
  intro hirr
  rcases hirr.eq_bot_or_eq_top g.range with hbot | htop
  · exact hv_ne (((LieSubmodule.eq_bot_iff g.range).mp hbot) v ⟨quasiWhittakerGen K φ, hg_gen⟩)
  · obtain ⟨w, hw⟩ : quasiWhittakerGen K φ ∈ g.range :=
      (SetLike.ext_iff.mp htop (quasiWhittakerGen K φ)).mpr (LieSubmodule.mem_top _)
    have hgw := apply_charEquiv_eq_charEquiv_mul K φ g ((charEquiv K φ).symm w)
      (UniversalEnvelopingAlgebra.ι K y₀) (hg_gen.trans hv_eq_pbw)
    rw [LinearEquiv.apply_symm_apply, hw, ← charEquiv_one K φ] at hgw
    exact not_exists_mul_ι_eq_one K y₀ ⟨(charEquiv K φ).symm w, (charEquiv K φ).injective hgw.symm⟩

/-- **Reducibility criterion for universal quasi-Whittaker `𝔤_{≥ 0}`-modules**: for any Lie
character `φ` of `𝔤_{≥ 1}` vanishing on `q_0` and `q_1`, reducibility of `M(φ)`, existence of a
nonzero linear combination of `{e, I, h, f}` sending `w_φ` into `M(φ)_φ`, and vanishing of
`det (quasiWhittakerMatrix K φ)` are equivalent. -/
theorem quasiWhittakerModule_reducible_tfae
    (hq0 : φ (witt2Q0 (K := K)) = 0) (hq1 : φ (witt2Q1 (K := K)) = 0) :
    List.TFAE
      [ ¬ LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K φ),
        ∃ a : Fin 4 → K, a ≠ 0 ∧
          ⁅a 0 • witt2E (K := K) + a 1 • witt2I (K := K) + a 2 • witt2H (K := K) +
            a 3 • witt2F (K := K), quasiWhittakerGen K φ⁆ ∈ quasiWhittakerSpace K φ,
        (quasiWhittakerMatrix K φ).det = 0 ] := by
  tfae_have 2 ↔ 3 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun a ↦
      and_congr_right fun _ ↦ mulVec_eq_zero_iff_mem_quasiWhittakerSpace K φ hq0 hq1 a
  tfae_have 2 → 1 := fun ⟨_, ha, hmem⟩ ↦
    not_isIrreducible_of_exists_mem_quasiWhittakerSpace K φ ha hmem
  tfae_have 1 → 3 := fun hnot ↦ by_contra fun hdet ↦ hnot (isIrreducible_of_det_ne_zero K φ hdet)
  tfae_finish

/-- For any Lie character `φ` of `𝔤_{≥ 1}` with `φ(q_0) = φ(q_1) = 0`, `M(φ)` is irreducible over
`𝔤_{≥ 0}` if and only if `(quasiWhittakerMatrix K φ).det ≠ 0`. -/
theorem isIrreducible_quasiWhittakerModule_iff_det_ne_zero
    (hq0 : φ (witt2Q0 (K := K)) = 0) (hq1 : φ (witt2Q1 (K := K)) = 0) :
    LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K φ) ↔
      (quasiWhittakerMatrix K φ).det ≠ 0 := by
  rw [← not_iff_not, not_not]
  exact (quasiWhittakerModule_reducible_tfae K φ hq0 hq1).out 1 3

end QuasiWhittakerTheory

/-! ## Section 7.2.5: Explicit irreducible height-`2` example and reducible witness -/

section ExamplesAndWitnesses

variable (K : Type*) [Field K] [CharZero K]

local notation "G₀" => wittGe K (Fin 2) 0
local notation "B₁" => LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)

/-- The explicit Lie character of `𝔤_{≥ 1}` with `φ(p_i) = 1` (`i = 0, 1, 2, 3`) and
`φ(q_j) = 0` (`j = 0, 1`), vanishing on `𝔤_{≥ 2}`. -/
def quasiWhittakerExampleChar : LieAlgebra.LieCharacter K B₁ :=
  mkWitt2Char K (fun _ ↦ 1) (fun _ ↦ 0)

/-- Defining formula for `quasiWhittakerExampleChar`. -/
theorem quasiWhittakerExampleChar_def :
    quasiWhittakerExampleChar K = mkWitt2Char K (fun _ ↦ 1) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem quasiWhittakerExampleChar_witt2P0 : quasiWhittakerExampleChar K witt2P0 = 1 :=
  mkWitt2Char_witt2P0 K _ _

@[simp]
theorem quasiWhittakerExampleChar_witt2P1 : quasiWhittakerExampleChar K witt2P1 = 1 :=
  mkWitt2Char_witt2P1 K _ _

@[simp]
theorem quasiWhittakerExampleChar_witt2P2 : quasiWhittakerExampleChar K witt2P2 = 1 :=
  mkWitt2Char_witt2P2 K _ _

@[simp]
theorem quasiWhittakerExampleChar_witt2P3 : quasiWhittakerExampleChar K witt2P3 = 1 :=
  mkWitt2Char_witt2P3 K _ _

@[simp]
theorem quasiWhittakerExampleChar_witt2Q0 : quasiWhittakerExampleChar K witt2Q0 = 0 :=
  mkWitt2Char_witt2Q0 K _ _

@[simp]
theorem quasiWhittakerExampleChar_witt2Q1 : quasiWhittakerExampleChar K witt2Q1 = 0 :=
  mkWitt2Char_witt2Q1 K _ _

/-- `quasiWhittakerExampleChar K` is a nonzero Lie character of `𝔤_{≥ 1}`. -/
theorem quasiWhittakerExampleChar_ne_zero : quasiWhittakerExampleChar K ≠ 0 := fun h ↦
  (one_ne_zero (α := K)) (by simpa using congrArg (fun ψ ↦ ψ (witt2P0 (K := K))) h)

/-- The determinant of `quasiWhittakerMatrix K (quasiWhittakerExampleChar K)` equals `-4`. -/
theorem det_quasiWhittakerMatrix_exampleChar :
    (quasiWhittakerMatrix K (quasiWhittakerExampleChar K)).det = -4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, quasiWhittakerMatrix_def,
    Matrix.of_apply, quasiWhittakerExampleChar_witt2P0, quasiWhittakerExampleChar_witt2P1,
    quasiWhittakerExampleChar_witt2P2, quasiWhittakerExampleChar_witt2P3]
  norm_num [Fin.succAbove]

/-- The universal quasi-Whittaker `𝔤_{≥ 0}`-module attached to `quasiWhittakerExampleChar K` is
irreducible. -/
theorem isIrreducible_quasiWhittakerModule_exampleChar :
    LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K (quasiWhittakerExampleChar K)) := by
  rw [isIrreducible_quasiWhittakerModule_iff_det_ne_zero K (quasiWhittakerExampleChar K)
    (quasiWhittakerExampleChar_witt2Q0 K) (quasiWhittakerExampleChar_witt2Q1 K),
    det_quasiWhittakerMatrix_exampleChar K]
  norm_num

/-- The universal quasi-Whittaker `𝔤_{≥ 0}`-module attached to `quasiWhittakerExampleChar K` is a
smooth `𝔤_{≥ 0}`-module of height `2`. -/
theorem wittGeZeroHeight_quasiWhittakerModule_exampleChar :
    wittGeZeroHeight K (Fin 2) (QuasiWhittakerModule K (quasiWhittakerExampleChar K)) = 2 :=
  wittGeZeroHeight_quasiWhittakerModule K _ (quasiWhittakerExampleChar_ne_zero K)

/-- Non-vacuity and reducible witness: there exists a nonzero character `φ` of `𝔤_{≥ 1}` vanishing
on `q_0, q_1` for which `det A_φ = 0`, `M(φ)` is reducible of height `2`, `w_φ ∈ M(φ)_φ`, and
`⁅e, w_φ⁆ ∉ M(φ)_φ`. -/
theorem exists_reducible_quasiWhittakerModule_witness :
    ∃ φ : LieAlgebra.LieCharacter K B₁,
      φ ≠ 0 ∧ φ witt2Q0 = 0 ∧ φ witt2Q1 = 0 ∧ (quasiWhittakerMatrix K φ).det = 0 ∧
      ¬ LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K φ) ∧
      wittGeZeroHeight K (Fin 2) (QuasiWhittakerModule K φ) = 2 ∧
      quasiWhittakerGen K φ ∈ quasiWhittakerSpace K φ ∧
      ⁅(witt2E : G₀), quasiWhittakerGen K φ⁆ ∉ quasiWhittakerSpace K φ := by
  let φ := mkWitt2Char K ![1, 0, 0, 0] ![0, 0]
  have hφ0 : φ witt2P0 = 1 := mkWitt2Char_witt2P0 K _ _
  have hφ1 : φ witt2P1 = 0 := mkWitt2Char_witt2P1 K _ _
  have hφ2 : φ witt2P2 = 0 := mkWitt2Char_witt2P2 K _ _
  have hφ3 : φ witt2P3 = 0 := mkWitt2Char_witt2P3 K _ _
  have hq0 : φ witt2Q0 = 0 := mkWitt2Char_witt2Q0 K _ _
  have hq1 : φ witt2Q1 = 0 := mkWitt2Char_witt2Q1 K _ _
  have hne : φ ≠ 0 := fun h ↦
    (one_ne_zero (α := K)) (by simpa [hφ0] using congrArg (fun ψ ↦ ψ (witt2P0 (K := K))) h)
  have hdet : (quasiWhittakerMatrix K φ).det = 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, quasiWhittakerMatrix_def,
      Matrix.of_apply, hφ0, hφ1, hφ2, hφ3]
    norm_num [Fin.succAbove]
  have hred : ¬ LieModule.IsIrreducible K G₀ (QuasiWhittakerModule K φ) :=
    ((quasiWhittakerModule_reducible_tfae K φ hq0 hq1).out 1 3).mpr hdet
  have hnotmem : ⁅(witt2E : G₀), quasiWhittakerGen K φ⁆ ∉ quasiWhittakerSpace K φ := by
    intro hmem
    have h1 := (mem_quasiWhittakerSpace_iff K φ).mp hmem witt2P1
    have h2 : ⁅(witt2P1 (K := K) : G₀), ⁅(witt2E : G₀), quasiWhittakerGen K φ⁆⁆ =
        (-3 : K) • quasiWhittakerGen K φ := by
      rw [leibniz_lie, lie_quasiWhittakerGen, hφ1, zero_smul, lie_zero, add_zero,
        ← lie_skew, lie_witt2E_witt2P1, neg_smul, neg_lie, smul_lie, lie_quasiWhittakerGen, hφ0,
        one_smul]
    rw [h2, hφ1, zero_smul] at h1
    exact smul_ne_zero (by norm_num : (-3 : K) ≠ 0) (quasiWhittakerGen_ne_zero K φ) h1
  exact ⟨φ, hne, hq0, hq1, hdet, hred, wittGeZeroHeight_quasiWhittakerModule K φ hne,
    quasiWhittakerGen_mem_quasiWhittakerSpace K φ, hnotmem⟩

end ExamplesAndWitnesses

end Papers.arxiv_2506_18262
