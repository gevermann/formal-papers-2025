module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.QuasiJordanCent
import Mathlib.Tactic.NoncommRing

/-!
# Grassmann and Four-by-Four Separating Centralizer Examples (Sections 3.3–3.4)

Formalization of Sections 3.3–3.4 of Dominik Benkovič and Mateja Grašič, *Generalized Jordan
derivations of unital algebras* (`arXiv:2501.19078`, lines 480–542):

- Noncommutative PI / Grassmann-type subalgebra of `T_3(A)` satisfying
  `QJCent(A) = JCent(A) ≠ Cent(A)` with its `ℤ/2`-grading `A₀ ⊕ A₁` (`A₀ = Z(A)`).
- Four-by-four matrix subalgebra separating
  `Cent(A) < JCent(A) < QJCent(A)`.

## Main declarations

- `Papers.arxiv_2501_19078.quasiJordanCent_eq_jordanCent_ne_cent_of_lie_central`
- `Papers.arxiv_2501_19078.grassmannThreeSubalgebra`
- `Papers.arxiv_2501_19078.grassmannThreeEvenSubmodule`,
  `Papers.arxiv_2501_19078.grassmannThreeOddSubmodule`,
  `Papers.arxiv_2501_19078.grassmannThreeEvenSubmodule_eq_center`,
  `Papers.arxiv_2501_19078.grassmannThree_isCompl_even_odd`,
  `Papers.arxiv_2501_19078.grassmannThree_grading_and_commutator`
- `Papers.arxiv_2501_19078.quasiJordanCent_grassmannThreeSubalgebra_eq_jordanCent_ne_cent`
- `Papers.arxiv_2501_19078.primerFourSubalgebra`,
  `Papers.arxiv_2501_19078.primerFourSubalgebra_strict_inclusions`

## Source correspondence

- `main.tex` lines 480–542.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

private lemma inv_two_smul_two_nsmul_ex {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] (x : A) :
    (2 : F)⁻¹ • ((2 : ℕ) • x) = x := by
  have h2 : ((2 : ℕ) • x) = (2 : F) • x := by rw [two_nsmul, two_smul]
  rw [h2, smul_smul, inv_mul_cancel₀ hchar, one_smul]

private lemma inv_two_smul_jordanMul_one_ex {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] (a : A) :
    (2 : F)⁻¹ • (a ∘ⱼ 1) = a := by
  rw [jordanMul_one]; exact inv_two_smul_two_nsmul_ex hchar a

private def jordanMulLeftLinearEx {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (a : A) : A →ₗ[F] A :=
  LinearMap.mulLeft F a + LinearMap.mulRight F a

private lemma jordanMulLeftLinearEx_apply {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (a x : A) : jordanMulLeftLinearEx (F := F) a x = a ∘ⱼ x := rfl

/-! ### 1. Algebras with `QJCent(A) = JCent(A) ≠ Cent(A)` (Subsection 3.3) -/

section GrassmannType

/-- Any noncommutative unital `F`-algebra `A` over a field `F` with `2 ≠ 0` satisfying the
polynomial identity `⁅⁅X, Y⁆, Z⁆ = 0` satisfies `QJCent(A) = JCent(A)` and
`JCent(A) ≠ Cent(A)`. -/
theorem quasiJordanCent_eq_jordanCent_ne_cent_of_lie_central
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A]
    (hnc : ∃ x y : A, ⁅x, y⁆ ≠ 0) (hlie : ∀ x y z : A, ⁅⁅x, y⁆, z⁆ = 0) :
    quasiJordanCentSubmodule F A = jordanCentSubmodule F A ∧
      jordanCentSubmodule F A ≠ centSubmodule F A := by
  have hj_top : jordanCenter F A = ⊤ :=
    eq_top_iff.mpr fun a _ ↦ mem_jordanCenter.mpr fun x y ↦ hlie a x y
  have hqj_top : quasiJordanCenter F A = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ jordanCenter_le_quasiJordanCenter (hj_top ▸ Submodule.mem_top)
  refine ⟨quasiJordanCent_eq_jordanCent_of_quasiJordanCenter_eq_jordanCenter hchar
    (hqj_top.trans hj_top.symm), fun heq ↦ ?_⟩
  obtain ⟨a, _, hab⟩ := hnc
  let f : A →ₗ[F] A := jordanMulLeftLinearEx (F := F) a
  have hf_j : f ∈ jordanCentSubmodule F A :=
    (mem_jordanCentSubmodule_iff hchar).mpr ⟨fun x ↦ by
      simp only [f, jordanMulLeftLinearEx_apply, jordanMul_one, two_nsmul, ← two_smul F a,
        smul_smul, inv_mul_cancel₀ hchar, one_smul],
      hj_top ▸ Submodule.mem_top⟩
  rw [heq, mem_centSubmodule_iff] at hf_j
  obtain ⟨c, hc, hfc⟩ := hf_j
  have hc_eq : (2 : F) • a = c := by
    have h1 := hfc 1
    simp only [f, jordanMulLeftLinearEx_apply, jordanMul_one, two_smul, mul_one] at h1
    rw [two_smul]
    exact h1
  have ha_center : a ∈ Subalgebra.center F A := by
    have ha_eq : a = (2 : F)⁻¹ • c := by
      rw [← hc_eq, smul_smul, inv_mul_cancel₀ hchar, one_smul]
    rw [ha_eq]
    exact Subalgebra.smul_mem _ hc (2 : F)⁻¹
  exact hab (sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp ha_center _).symm)

/-- The `3 × 3` Grassmann-type subalgebra `{[[r, s, u], [0, r, t], [0, 0, r]] | r, s, t, u ∈ A}`
of `T_3(A)` over a commutative unital `F`-algebra `A`. -/
def grassmannThreeSubalgebra (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    Subalgebra F (Matrix (Fin 3) (Fin 3) A) where
  carrier := {M : Matrix (Fin 3) (Fin 3) A |
    M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨hM10, hM20, hM21, hM11, hM22⟩
    rcases hN with ⟨hN10, hN20, hN21, hN11, hN22⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hM10, hM20, hM21, hM11, hM22,
        hN10, hN20, hN21, hN11, hN22]
  one_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  add_mem' {M N} hM hN := by
    rcases hM with ⟨hM10, hM20, hM21, hM11, hM22⟩
    rcases hN with ⟨hN10, hN20, hN21, hN11, hN22⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hM10, hM20, hM21, hM11, hM22, hN10, hN20, hN21, hN11, hN22]
  zero_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  algebraMap_mem' c := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Membership criterion for `grassmannThreeSubalgebra F A`. -/
@[simp]
lemma mem_grassmannThreeSubalgebra_iff {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    {M : Matrix (Fin 3) (Fin 3) A} :
    M ∈ grassmannThreeSubalgebra F A ↔
      M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 :=
  Iff.rfl

/-- For a nontrivial commutative `F`-algebra `A` over a field `F` with `2 ≠ 0`, the `3 × 3`
Grassmann-type subalgebra `grassmannThreeSubalgebra F A` satisfies `QJCent(A) = JCent(A)` and
`JCent(A) ≠ Cent(A)`. -/
theorem quasiJordanCent_grassmannThreeSubalgebra_eq_jordanCent_ne_cent
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [CommRing A] [Nontrivial A] [Algebra F A] :
    quasiJordanCentSubmodule F (grassmannThreeSubalgebra F A) =
        jordanCentSubmodule F (grassmannThreeSubalgebra F A) ∧
      jordanCentSubmodule F (grassmannThreeSubalgebra F A) ≠
        centSubmodule F (grassmannThreeSubalgebra F A) := by
  refine quasiJordanCent_eq_jordanCent_ne_cent_of_lie_central hchar ?_ ?_
  · let e₁₂ : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 0 1 (1 : A), by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    let e₂₃ : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 1 2 (1 : A), by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    refine ⟨e₁₂, e₂₃, fun h0 ↦ ?_⟩
    have h := congrFun (congrFun (congrArg Subtype.val h0) 0) 2
    simp [e₁₂, e₂₃, Ring.lie_def] at h
  · intro x y z
    ext i j
    rcases x with ⟨X, hX10, hX20, hX21, hX11, hX22⟩
    rcases y with ⟨Y, hY10, hY20, hY21, hY11, hY22⟩
    rcases z with ⟨Z, hZ10, hZ20, hZ21, hZ11, hZ22⟩
    have hXY : ⁅X, Y⁆ = Matrix.single (0 : Fin 3) (2 : Fin 3)
        (X 0 1 * Y 1 2 - Y 0 1 * X 1 2) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp_all [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
    have hXYZ : ⁅⁅X, Y⁆, Z⁆ = 0 := by
      rw [hXY]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp_all [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply];
        ring
    have hij := congrFun (congrFun hXYZ i) j
    simpa [Ring.lie_def] using hij

/-- The even (`0`-graded) submodule `A₀ = {[[r, 0, u], [0, r, 0], [0, 0, r]] | r, u ∈ A}` of
`grassmannThreeSubalgebra F A`. -/
def grassmannThreeEvenSubmodule (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    Submodule F (grassmannThreeSubalgebra F A) where
  carrier := {x | x.1 0 1 = 0 ∧ x.1 1 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨by simp [hx.1], by simp [hx.2]⟩

/-- The odd (`1`-graded) submodule `A₁ = {[[0, s, 0], [0, 0, t], [0, 0, 0]] | s, t ∈ A}` of
`grassmannThreeSubalgebra F A`. -/
def grassmannThreeOddSubmodule (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    Submodule F (grassmannThreeSubalgebra F A) where
  carrier := {x | x.1 0 0 = 0 ∧ x.1 0 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨by simp [hx.1], by simp [hx.2]⟩

@[simp]
lemma mem_grassmannThreeEvenSubmodule {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    {x : grassmannThreeSubalgebra F A} :
    x ∈ grassmannThreeEvenSubmodule F A ↔ x.1 0 1 = 0 ∧ x.1 1 2 = 0 := Iff.rfl

@[simp]
lemma mem_grassmannThreeOddSubmodule {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    {x : grassmannThreeSubalgebra F A} :
    x ∈ grassmannThreeOddSubmodule F A ↔ x.1 0 0 = 0 ∧ x.1 0 2 = 0 := Iff.rfl

/-- The even part `A₀` equals the center `Z(A)` of `grassmannThreeSubalgebra F A`. -/
theorem grassmannThreeEvenSubmodule_eq_center (F A : Type*) [CommRing F] [CommRing A]
    [Algebra F A] :
    grassmannThreeEvenSubmodule F A =
      Subalgebra.toSubmodule (Subalgebra.center F (grassmannThreeSubalgebra F A)) := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
    intro y
    ext i j
    rcases x with ⟨X, hX10, hX20, hX21, hX11, hX22⟩
    rcases y with ⟨Y, hY10, hY20, hY21, hY11, hY22⟩
    rcases hx with ⟨hX01, hX12⟩
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff] at hx
    let e₁₂ : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 0 1 (1 : A), by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    let e₂₃ : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 1 2 (1 : A), by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    have hc1 := congrFun (congrFun (congrArg Subtype.val (hx e₁₂)) 0) 2
    have hc2 := congrFun (congrFun (congrArg Subtype.val (hx e₂₃)) 0) 2
    rcases x with ⟨X, hX10, hX20, hX21, hX11, hX22⟩
    simp only [e₁₂, e₂₃, MulMemClass.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply, Fin.isValue] at hc1 hc2
    simp_all

/-- The subalgebra `grassmannThreeSubalgebra F A` decomposes as the direct sum `A = A₀ ⊕ A₁` of
its even and odd submodules. -/
theorem grassmannThree_isCompl_even_odd (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    IsCompl (grassmannThreeEvenSubmodule F A) (grassmannThreeOddSubmodule F A) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx0, hx1⟩ ↦ ?_), codisjoint_iff.mpr ?_⟩
  · ext i j
    rcases x with ⟨X, hX10, hX20, hX21, hX11, hX22⟩
    rcases hx0 with ⟨h01, h12⟩
    rcases hx1 with ⟨h00, h02⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [eq_top_iff]
    intro x _
    let x₀ : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 0 0 (x.1 0 0) + Matrix.single 1 1 (x.1 0 0) + Matrix.single 2 2 (x.1 0 0) +
        Matrix.single 0 2 (x.1 0 2), by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    let x₁ : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 0 1 (x.1 0 1) + Matrix.single 1 2 (x.1 1 2), by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    have hx_eq : x = x₀ + x₁ := by
      ext i j
      rcases x with ⟨X, hX10, hX20, hX21, hX11, hX22⟩
      fin_cases i <;> fin_cases j <;> simp_all [x₀, x₁]
    rw [hx_eq]
    exact Submodule.add_mem_sup ⟨by simp [x₀], by simp [x₀]⟩ ⟨by simp [x₁], by simp [x₁]⟩

/-- The `ℤ/2`-grading and commutator containment `[A, A] = [A₁, A₁] ⊆ A₀` for
`grassmannThreeSubalgebra F A`. -/
theorem grassmannThree_grading_and_commutator {F A : Type*} [CommRing F] [CommRing A]
    [Algebra F A] (x y : grassmannThreeSubalgebra F A) :
    (x ∈ grassmannThreeEvenSubmodule F A → y ∈ grassmannThreeEvenSubmodule F A →
      x * y ∈ grassmannThreeEvenSubmodule F A) ∧
    (x ∈ grassmannThreeEvenSubmodule F A → y ∈ grassmannThreeOddSubmodule F A →
      x * y ∈ grassmannThreeOddSubmodule F A) ∧
    (x ∈ grassmannThreeOddSubmodule F A → y ∈ grassmannThreeEvenSubmodule F A →
      x * y ∈ grassmannThreeOddSubmodule F A) ∧
    (x ∈ grassmannThreeOddSubmodule F A → y ∈ grassmannThreeOddSubmodule F A →
      x * y ∈ grassmannThreeEvenSubmodule F A) ∧
    ⁅x, y⁆ ∈ grassmannThreeEvenSubmodule F A ∧
    ∃ u ∈ grassmannThreeOddSubmodule F A, ∃ v ∈ grassmannThreeOddSubmodule F A,
      ⁅x, y⁆ = ⁅u, v⁆ := by
  rcases x with ⟨X, hX10, hX20, hX21, hX11, hX22⟩
  rcases y with ⟨Y, hY10, hY20, hY21, hY11, hY22⟩
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, ?_, ?_⟩
  · simp_all [Matrix.mul_apply, Fin.sum_univ_three]
  · simp_all [Matrix.mul_apply, Fin.sum_univ_three]
  · simp_all [Matrix.mul_apply, Fin.sum_univ_three]
  · simp_all [Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [mem_grassmannThreeEvenSubmodule, Ring.lie_def, AddSubgroupClass.coe_sub,
      MulMemClass.coe_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue]
    simp_all
    constructor <;> ring
  · let u : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 0 1 (X 0 1) + Matrix.single 1 2 (X 1 2), by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    let v : grassmannThreeSubalgebra F A :=
      ⟨Matrix.single 0 1 (Y 0 1) + Matrix.single 1 2 (Y 1 2), by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    refine ⟨u, ⟨by simp [u], by simp [u]⟩, v, ⟨by simp [v], by simp [v]⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp_all [u, v, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end GrassmannType

/-! ### 2. Four-by-Four Separating Example (`\label{Primer0}`, Subsec. 3.4) -/

section PrimerFour

private def IsPrimerFourMat {A : Type*} [Zero A] (M : Matrix (Fin 4) (Fin 4) A) : Prop :=
  M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 ∧
  M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 ∧ M 3 3 = M 0 0 ∧ M 2 3 = M 0 1

/-- The `4 × 4` upper-triangular subalgebra of `M_4(A)` consisting of matrices
`[[r, s, t₁, u], [0, r, v, t₂], [0, 0, r, s], [0, 0, 0, r]]` over a commutative unital
`F`-algebra `A`. -/
def primerFourSubalgebra (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    Subalgebra F (Matrix (Fin 4) (Fin 4) A) where
  carrier := {M : Matrix (Fin 4) (Fin 4) A | IsPrimerFourMat M}
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨hM10, hM20, hM21, hM30, hM31, hM32, hM11, hM22, hM33, hM23⟩
    rcases hN with ⟨hN10, hN20, hN21, hN30, hN31, hN32, hN11, hN22, hN33, hN23⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four,
        hM10, hM20, hM21, hM30, hM31, hM32, hM11, hM22, hM33, hM23,
        hN10, hN20, hN21, hN30, hN31, hN32, hN11, hN22, hN33, hN23] <;>
      ring
  one_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  add_mem' {M N} hM hN := by
    rcases hM with ⟨hM10, hM20, hM21, hM30, hM31, hM32, hM11, hM22, hM33, hM23⟩
    rcases hN with ⟨hN10, hN20, hN21, hN30, hN31, hN32, hN11, hN22, hN33, hN23⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hM10, hM20, hM21, hM30, hM31, hM32, hM11, hM22, hM33, hM23,
        hN10, hN20, hN21, hN30, hN31, hN32, hN11, hN22, hN33, hN23]
  zero_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  algebraMap_mem' c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Membership criterion for `primerFourSubalgebra F A`. -/
@[simp]
theorem mem_primerFourSubalgebra_iff {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    {M : Matrix (Fin 4) (Fin 4) A} :
    M ∈ primerFourSubalgebra F A ↔
      M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 ∧
      M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 ∧ M 3 3 = M 0 0 ∧ M 2 3 = M 0 1 :=
  Iff.rfl

/-- For a nontrivial commutative `F`-algebra `A` over a field `F` with `2 ≠ 0`, the `4 × 4`
subalgebra `primerFourSubalgebra F A` satisfies the strict inclusions `Z(A) < Z_J(A) < Z_Q(A)`
and `Cent(A) < JCent(A) < QJCent(A)`. -/
theorem primerFourSubalgebra_strict_inclusions
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [CommRing A] [Nontrivial A] [Algebra F A] :
    Subalgebra.toSubmodule (Subalgebra.center F (primerFourSubalgebra F A)) <
        jordanCenter F (primerFourSubalgebra F A) ∧
      jordanCenter F (primerFourSubalgebra F A) <
        quasiJordanCenter F (primerFourSubalgebra F A) ∧
      centSubmodule F (primerFourSubalgebra F A) <
        jordanCentSubmodule F (primerFourSubalgebra F A) ∧
      jordanCentSubmodule F (primerFourSubalgebra F A) <
        quasiJordanCentSubmodule F (primerFourSubalgebra F A) := by
  let P4 := primerFourSubalgebra F A
  let e₁₃ : P4 := ⟨Matrix.single 0 2 (1 : A), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
  let e₂₃ : P4 := ⟨Matrix.single 1 2 (1 : A), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
  let sElem : P4 := ⟨Matrix.single 0 1 (1 : A) + Matrix.single 2 3 (1 : A), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
  have he₁₃_not_center : e₁₃ ∉ Subalgebra.center F P4 := by
    intro hc
    have hcomm := congrFun (congrFun (congrArg Subtype.val
      (Subalgebra.mem_center_iff.mp hc sElem)) 0) 3
    simp [e₁₃, sElem, Matrix.mul_apply, Matrix.single_apply] at hcomm
  have he₁₃_jordan : e₁₃ ∈ jordanCenter F P4 := by
    rw [mem_jordanCenter]
    intro x y
    ext i j
    rcases x with ⟨X, hX10, hX20, hX21, hX30, hX31, hX32, hX11, hX22, hX33, hX23⟩
    rcases y with ⟨Y, hY10, hY20, hY21, hY30, hY31, hY32, hY11, hY22, hY33, hY23⟩
    have h1 : ⁅Matrix.single (0 : Fin 4) (2 : Fin 4) (1 : A), X⁆ =
        Matrix.single (0 : Fin 4) (3 : Fin 4) (X 2 3) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp_all [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
    have h2 : ⁅⁅Matrix.single (0 : Fin 4) (2 : Fin 4) (1 : A), X⁆, Y⁆ = 0 := by
      rw [h1]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp_all [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]; ring
    have hij := congrFun (congrFun h2 i) j
    simpa [e₁₃, Ring.lie_def] using hij
  have he₂₃_not_jordan : e₂₃ ∉ jordanCenter F P4 := by
    intro hj
    rw [mem_jordanCenter] at hj
    have h0 := congrFun (congrFun (congrArg Subtype.val (hj sElem sElem)) 0) 3
    have hcalc : ((⁅⁅e₂₃, sElem⁆, sElem⁆ : P4) : Matrix (Fin 4) (Fin 4) A) 0 3 = -(2 : A) := by
      simp only [e₂₃, sElem, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, Ring.lie_def,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]
      norm_num
    rw [hcalc, ZeroMemClass.coe_zero, Matrix.zero_apply, neg_eq_zero] at h0
    have h20 : algebraMap F A 2 = 0 := (map_ofNat (algebraMap F A) 2).trans h0
    exact hchar ((injective_iff_map_eq_zero (algebraMap F A)).mp
      (RingHom.injective (algebraMap F A)) 2 h20)
  have he₂₃_quasi : e₂₃ ∈ quasiJordanCenter F P4 := by
    rw [mem_quasiJordanCenter]
    intro x y
    ext i j
    rcases x with ⟨X, hX10, hX20, hX21, hX30, hX31, hX32, hX11, hX22, hX33, hX23⟩
    rcases y with ⟨Y, hY10, hY20, hY21, hY30, hY31, hY32, hY11, hY22, hY33, hY23⟩
    have hrow2 : ∀ k : Fin 4, ⁅X, Y⁆ 2 k = 0 := by
      intro k
      fin_cases k <;>
        simp_all [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hcol1 : ∀ k : Fin 4, ⁅X, Y⁆ k 1 = 0 := by
      intro k
      fin_cases k <;>
        simp_all [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hcomm : ⁅Matrix.single (1 : Fin 4) (2 : Fin 4) (1 : A), ⁅X, Y⁆⁆ = 0 := by
      rw [Ring.lie_def]
      ext r c
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, hrow2, hcol1]
    have hij := congrFun (congrFun hcomm i) j
    simpa [e₂₃, Ring.lie_def] using hij
  have hlt1 : Subalgebra.toSubmodule (Subalgebra.center F P4) < jordanCenter F P4 := by
    refine lt_of_le_of_ne center_le_jordanCenter fun h ↦ ?_
    have hmem : e₁₃ ∈ Subalgebra.toSubmodule (Subalgebra.center F P4) := h ▸ he₁₃_jordan
    rw [Subalgebra.mem_toSubmodule] at hmem
    exact he₁₃_not_center hmem
  have hlt2 : jordanCenter F P4 < quasiJordanCenter F P4 :=
    lt_of_le_of_ne jordanCenter_le_quasiJordanCenter fun h ↦
      he₂₃_not_jordan (h ▸ he₂₃_quasi)
  have hlt3 : centSubmodule F P4 < jordanCentSubmodule F P4 := by
    refine lt_of_le_of_ne centSubmodule_le_jordanCentSubmodule fun h ↦ ?_
    let f₁ : P4 →ₗ[F] P4 := jordanMulLeftLinearEx (F := F) e₁₃
    have h1_eq : (2 : F)⁻¹ • f₁ 1 = e₁₃ := by
      rw [jordanMulLeftLinearEx_apply]; exact inv_two_smul_jordanMul_one_ex hchar e₁₃
    have hf₁ : f₁ ∈ jordanCentSubmodule F P4 :=
      (mem_jordanCentSubmodule_iff hchar).mpr ⟨fun _ ↦ by rw [h1_eq]; rfl,
        by rw [h1_eq]; exact he₁₃_jordan⟩
    rw [← h, mem_centSubmodule_iff] at hf₁
    obtain ⟨c, hc, hfc⟩ := hf₁
    have h1 : (2 : F) • e₁₃ = c := by
      have h0 := hfc 1
      simp only [f₁, jordanMulLeftLinearEx_apply, jordanMul_one, two_smul, mul_one] at h0
      exact (two_smul F e₁₃).trans h0
    have he₁₃_c : e₁₃ ∈ Subalgebra.center F P4 := by
      have ha_eq : e₁₃ = (2 : F)⁻¹ • c := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hchar, one_smul]
      rw [ha_eq]
      exact Subalgebra.smul_mem _ hc (2 : F)⁻¹
    exact he₁₃_not_center he₁₃_c
  have hlt4 : jordanCentSubmodule F P4 < quasiJordanCentSubmodule F P4 := by
    refine lt_of_le_of_ne jordanCentSubmodule_le_quasiJordanCentSubmodule fun h ↦ ?_
    let f₂ : P4 →ₗ[F] P4 := jordanMulLeftLinearEx (F := F) e₂₃
    have h2_eq : (2 : F)⁻¹ • f₂ 1 = e₂₃ := by
      rw [jordanMulLeftLinearEx_apply]; exact inv_two_smul_jordanMul_one_ex hchar e₂₃
    have hf₂ : f₂ ∈ quasiJordanCentSubmodule F P4 :=
      (mem_quasiJordanCentSubmodule_iff hchar).mpr ⟨fun _ ↦ by rw [h2_eq]; rfl,
        by rw [h2_eq]; exact he₂₃_quasi⟩
    rw [← h, mem_jordanCentSubmodule_iff hchar] at hf₂
    have he₂₃_j : e₂₃ ∈ jordanCenter F P4 := by
      rw [← h2_eq]; exact hf₂.2
    exact he₂₃_not_jordan he₂₃_j
  exact ⟨hlt1, hlt2, hlt3, hlt4⟩

end PrimerFour

end Papers.arxiv_2501_19078
