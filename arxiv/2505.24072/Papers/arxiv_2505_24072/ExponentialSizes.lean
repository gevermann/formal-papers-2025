module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, "Code-based
   $[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$", arXiv:2505.24072,
   https://arxiv.org/abs/2505.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2505_24072.CodeConstruction
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.CoprodI

/-!
# Exponentially Many Sizes of $[3,1]$-Avoiders via Linear Code Transformations

This module formalizes Subsection 2.2 and Section 5 of Benedek Kovács, *Code-based
$[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$* (`arXiv:2505.24072`), in Lean with
standard axioms.

## Main declarations

* Base code transformations $\mathtt{a}$ and $\mathtt{b}$, generator matrices, and word
  application: `appendZero2Lin`, `vecB1`, `vecB2`, `transformA`, `transformB`,
  `disjoint_transformA_spanB`, `finrank_transformA`, `finrank_transformB`, `lem_transfA`,
  `lem_transfB`, `genMatA`, `genMatB`, `isGeneratorMatrix_genMatA`, `isGeneratorMatrix_genMatB`,
  `CodeOp`, `applyWord`, `finrank_applyWord`.
* Auxiliary weight-enumerator vector and matrix actions: `weightVec`, `matAInt`, `matBInt`,
  `wordMatrixInt`, `obs_twomatr`, `weightVec_applyWord`, `weightVec_bot_zero`.
* Ping-pong lemma and free rank-2 subgroup of $\mathrm{GL}_2(\mathbb{Q})$: `lem_pingPong`,
  `matA`, `matB`, `injective_freeGroupLift_matAB`, `prop_freeSubgroup`.
* Exponential lower bound on the number of code-based $[3,1]$-avoider sizes: `appendZero1Lin`,
  `appendZero1`, `central_binom_lower`, `thm_expmany`.
* Non-vacuity witness producing two distinct code-based $[3,1]$-avoiders in $\mathrm{AG}(8, 2)$ of
  cardinalities $112$ and $160$.

## Source correspondence

* `main.tex`:
  * Subsection 2.2 (Notions from group theory) & Section 5:
    `lem_pingPong`.
  * Section 5 (`\label{def:basecodetransformation}`, Figure 1):
    `transformA`, `transformB`, `lem_transfA`, `lem_transfB`, `genMatA`, `genMatB`,
    `isGeneratorMatrix_genMatA`, `isGeneratorMatrix_genMatB`, `CodeOp`, `applyWord`,
    `finrank_applyWord`.
  * Section 5:
    `weightVec`, `matAInt`, `matBInt`, `wordMatrixInt`, `obs_twomatr`, `matA`, `matB`,
    `injective_freeGroupLift_matAB`, `prop_freeSubgroup`.
  * Section 5: `central_binom_lower`, `thm_expmany`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_24072

/-- Operations generating the family of binary linear code transformations. -/
inductive CodeOp | a | b deriving DecidableEq

/-- `CodeOp` is a two-element finite type. -/
instance instFintypeCodeOp : Fintype CodeOp where
  elems := {CodeOp.a, CodeOp.b}; complete x := by cases x <;> simp

noncomputable section

open Finset Set
open scoped BigOperators Matrix Pointwise

/-! ### 1. Base code transformations, generator matrices, and word application -/

section CodeTransformations

/-- Linear embedding $\mathbb{F}_2^L \to \mathbb{F}_2^{L+2}$ appending two $0$ coordinates. -/
def appendZero2Lin {L : ℕ} : (Fin L → ZMod 2) →ₗ[ZMod 2] (Fin (L + 2) → ZMod 2) where
  toFun v i := if h : i.1 < L then v ⟨i.1, h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : i.1 < L <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i.1 < L <;> simp [h]

/-- Coordinate evaluation of `appendZero2Lin`. -/
@[simp, grind =]
theorem appendZero2Lin_apply {L : ℕ} (v : Fin L → ZMod 2) (i : Fin (L + 2)) :
    appendZero2Lin v i = if h : i.1 < L then v ⟨i.1, h⟩ else 0 := (rfl)

/-- `appendZero2Lin` is injective. -/
theorem injective_appendZero2Lin {L : ℕ} : Function.Injective (appendZero2Lin (L := L)) := by
  intro v w h; ext j; simpa [j.2] using congrFun h ⟨j.1, by omega⟩

/-- The vector $(1, \dots, 1, 1, 0) \in \mathbb{F}_2^{L+2}$. -/
def vecB1 (L : ℕ) : Fin (L + 2) → ZMod 2 := fun i ↦ if i.1 = L + 1 then 0 else 1

/-- Definitional formula for `vecB1`. -/
theorem vecB1_def (L : ℕ) :
    vecB1 L = fun i : Fin (L + 2) ↦ if i.1 = L + 1 then 0 else 1 := (rfl)

/-- Coordinate evaluation of `vecB1`. -/
@[simp, grind =]
theorem vecB1_apply (L : ℕ) (i : Fin (L + 2)) :
    vecB1 L i = if i.1 = L + 1 then 0 else 1 := (rfl)

/-- The vector $(1, \dots, 1, 0, 1) \in \mathbb{F}_2^{L+2}$. -/
def vecB2 (L : ℕ) : Fin (L + 2) → ZMod 2 := fun i ↦ if i.1 = L then 0 else 1

/-- Definitional formula for `vecB2`. -/
theorem vecB2_def (L : ℕ) :
    vecB2 L = fun i : Fin (L + 2) ↦ if i.1 = L then 0 else 1 := (rfl)

/-- Coordinate evaluation of `vecB2`. -/
@[simp, grind =]
theorem vecB2_apply (L : ℕ) (i : Fin (L + 2)) :
    vecB2 L i = if i.1 = L then 0 else 1 := (rfl)

/-- Code transformation $\mathtt{a}(C) \le \mathbb{F}_2^{L+2}$ appending two $0$ coordinates. -/
def transformA {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Submodule (ZMod 2) (Fin (L + 2) → ZMod 2) := C.map appendZero2Lin

/-- Definitional formula for `transformA`. -/
theorem transformA_def {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    transformA C = C.map appendZero2Lin := (rfl)

/-- Membership in `transformA C` via existence of a preimage codeword. -/
theorem mem_transformA_iff_exists {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2))
    (v : Fin (L + 2) → ZMod 2) :
    v ∈ transformA C ↔ ∃ c ∈ C, appendZero2Lin c = v := Submodule.mem_map

/-- Membership in `transformA C` via prefix restriction and vanishing tail coordinates. -/
@[simp, grind =]
theorem mem_transformA_iff {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2))
    (v : Fin (L + 2) → ZMod 2) :
    v ∈ transformA C ↔
      (fun j : Fin L ↦ v ⟨j.1, by omega⟩) ∈ C ∧
        v ⟨L, by omega⟩ = 0 ∧ v ⟨L + 1, by omega⟩ = 0 := by
  rw [mem_transformA_iff_exists]
  refine ⟨fun ⟨c, hc, hcv⟩ ↦ by subst hcv; refine ⟨by simpa [Fin.eta] using hc, by simp, by simp⟩,
    fun ⟨hc, hL, hL1⟩ ↦ ⟨fun j : Fin L ↦ v ⟨j.1, by omega⟩, hc, funext fun i ↦ ?_⟩⟩
  by_cases h : i.1 < L
  · simp [h]
  · rcases (by omega : i.1 = L ∨ i.1 = L + 1) with hi | hi
    · simp [(Fin.ext hi : i = ⟨L, by omega⟩), hL]
    · simp [(Fin.ext hi : i = ⟨L + 1, by omega⟩), hL1]

/-- Code transformation $\mathtt{b}(C) = \mathtt{a}(C) \sqcup \langle \mathrm{vecB1},
\mathrm{vecB2}\rangle \le \mathbb{F}_2^{L+2}$. -/
def transformB {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Submodule (ZMod 2) (Fin (L + 2) → ZMod 2) :=
  transformA C ⊔ Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2))

/-- Definitional formula for `transformB`. -/
theorem transformB_def {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    transformB C =
      transformA C ⊔ Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2)) :=
  (rfl)

private lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma mem_spanB_iff {L : ℕ} (w : Fin (L + 2) → ZMod 2) :
    w ∈ Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2)) ↔
      ∃ a b : ZMod 2, a • vecB1 L + b • vecB2 L = w := Submodule.mem_span_pair

private lemma linearIndependent_vecB1_vecB2 (L : ℕ) :
    LinearIndependent (ZMod 2) ![vecB1 L, vecB2 L] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hL := congrFun hg ⟨L, by omega⟩; have hL1 := congrFun hg ⟨L + 1, by omega⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, vecB1_apply, vecB2_apply, Pi.zero_apply] at hL hL1
  fin_cases i <;> [simpa [show ¬ L = L + 1 by omega] using hL;
    simpa [show ¬ L + 1 = L by omega] using hL1]

/-- The subspace $\mathtt{a}(C)$ is disjoint from $\langle \mathrm{vecB1}, \mathrm{vecB2}\rangle$,
so $\mathtt{b}(C)$ is a direct sum. -/
theorem disjoint_transformA_spanB {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Disjoint (transformA C)
      (Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2))) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]; rintro v hv
  obtain ⟨hvA, hvB⟩ := Submodule.mem_inf.mp hv
  obtain ⟨_, hvL, hvL1⟩ := (mem_transformA_iff C v).mp hvA
  obtain ⟨a, b, rfl⟩ := (mem_spanB_iff v).mp hvB
  have ha : a = 0 := by simpa [show ¬ L = L + 1 by omega] using hvL
  have hb : b = 0 := by simpa [show ¬ L + 1 = L by omega] using hvL1
  simp [ha, hb]

/-- `transformA` preserves dimension: $\dim \mathtt{a}(C) = \dim C$. -/
theorem finrank_transformA {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Module.finrank (ZMod 2) (transformA C) = Module.finrank (ZMod 2) C := by
  rw [transformA_def]
  exact (Submodule.equivMapOfInjective appendZero2Lin injective_appendZero2Lin C).symm.finrank_eq

/-- `transformB` increases dimension by $2$: $\dim \mathtt{b}(C) = \dim C + 2$. -/
theorem finrank_transformB {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Module.finrank (ZMod 2) (transformB C) = Module.finrank (ZMod 2) C + 2 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (transformA C)
    (Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2)))
  rw [disjoint_iff.mp (disjoint_transformA_spanB C), finrank_bot, add_zero] at hsum
  have hB_rk : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2))) = 2 := by
    rw [show Submodule.span (ZMod 2) ({vecB1 L, vecB2 L} : Set (Fin (L + 2) → ZMod 2)) =
      Submodule.span (ZMod 2) (Set.range ![vecB1 L, vecB2 L]) from by
        congr 1; ext x; simp [or_comm],
      finrank_span_eq_card (linearIndependent_vecB1_vecB2 L), Fintype.card_fin]
  rw [transformB_def, hsum, finrank_transformA, hB_rk]

private lemma hammingNorm_eq_sum_ite {m : ℕ} (v : Fin m → ZMod 2) :
    hammingNorm v = ∑ i : Fin m, if v i ≠ 0 then 1 else 0 := by rw [hammingNorm, Finset.card_filter]

private lemma sum_fin_add_two {L : ℕ} (f : Fin (L + 2) → ℕ) :
    (∑ i : Fin (L + 2), f i) =
      (∑ j : Fin L, f ⟨j.1, by omega⟩) + f ⟨L, by omega⟩ + f ⟨L + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

private lemma hammingNorm_appendZero2Lin {L : ℕ} (c : Fin L → ZMod 2) :
    hammingNorm (appendZero2Lin c) = hammingNorm c := by
  rw [hammingNorm_eq_sum_ite, sum_fin_add_two, hammingNorm_eq_sum_ite,
    show (∑ j : Fin L, if appendZero2Lin c ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) =
      ∑ j : Fin L, if c j ≠ 0 then 1 else 0 from Finset.sum_congr rfl fun j _ ↦ by simp [j.2]]
  simp

private lemma hammingNorm_compl_ones {L : ℕ} (c : Fin L → ZMod 2) :
    hammingNorm (fun i : Fin L ↦ c i + 1) = L - hammingNorm c := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
    (fun i ↦ c i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hcompl : #{i : Fin L | c i + 1 ≠ 0} = #{i : Fin L | ¬ c i ≠ 0} := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rcases zmod2_cases (c i) with h | h <;> simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
  rw [hammingNorm, hcompl, hammingNorm] at *; omega

/-- Weight enumerator transformation for $\mathtt{a}(C)$:
$W_{\mathtt{a}(C)}(x, y) = y^2 W_C(x, y)$. -/
theorem lem_transfA {L : ℕ} {R : Type*} [CommSemiring R]
    (C : Submodule (ZMod 2) (Fin L → ZMod 2)) (x y : R) :
    weightEnumeratorEval (transformA C : Set (Fin (L + 2) → ZMod 2)) x y =
      y ^ 2 * weightEnumeratorEval (C : Set (Fin L → ZMod 2)) x y := by
  classical
  have himg : (transformA C : Set (Fin (L + 2) → ZMod 2)).toFinite.toFinset =
      (C : Set (Fin L → ZMod 2)).toFinite.toFinset.image appendZero2Lin := by
    ext v; simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_image,
      mem_transformA_iff_exists]
  rw [weightEnumeratorEval_eq_sum, weightEnumeratorEval_eq_sum, Finset.mul_sum, himg,
    Finset.sum_image (fun c₁ _ c₂ _ h ↦ injective_appendZero2Lin h)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hle : hammingNorm c ≤ L := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := c))
  rw [hammingNorm_appendZero2Lin, show L + 2 - hammingNorm c = (L - hammingNorm c) + 2 by omega,
    pow_add]; ring

/-- Unique decomposition of elements of `transformB C`. -/
@[simp, grind =]
theorem mem_transformB_iff {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2))
    (v : Fin (L + 2) → ZMod 2) :
    v ∈ transformB C ↔
      ∃ c ∈ C, ∃ a b : ZMod 2, appendZero2Lin c + (a • vecB1 L + b • vecB2 L) = v := by
  rw [transformB_def, Submodule.mem_sup]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (mem_transformA_iff_exists C w₁).mp hw₁
    obtain ⟨a, b, rfl⟩ := (mem_spanB_iff w₂).mp hw₂
    exact ⟨c, hc, a, b, rfl⟩
  · rintro ⟨c, hc, a, b, rfl⟩
    exact ⟨appendZero2Lin c, (mem_transformA_iff_exists C _).mpr ⟨c, hc, rfl⟩,
      a • vecB1 L + b • vecB2 L, (mem_spanB_iff _).mpr ⟨a, b, rfl⟩, rfl⟩

private lemma transformB_pair_inj {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Set.InjOn
      (fun p : (Fin L → ZMod 2) × ZMod 2 × ZMod 2 ↦
        appendZero2Lin p.1 + (p.2.1 • vecB1 L + p.2.2 • vecB2 L))
      ↑((C : Set (Fin L → ZMod 2)).toFinite.toFinset ×ˢ
        (Finset.univ : Finset (ZMod 2 × ZMod 2))) := by
  rintro ⟨c₁, a₁, b₁⟩ hp₁ ⟨c₂, a₂, b₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset] at hp₁ hp₂
  have hdiff : appendZero2Lin (c₁ - c₂) = (a₂ - a₁) • vecB1 L + (b₂ - b₁) • vecB2 L := by
    ext i; have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, Pi.sub_apply] at hi ⊢
    linear_combination hi
  have hzero : appendZero2Lin (c₁ - c₂) = 0 :=
    (Submodule.eq_bot_iff _).mp (disjoint_iff.mp (disjoint_transformA_spanB C)) _
      ⟨(mem_transformA_iff_exists C _).mpr ⟨c₁ - c₂, C.sub_mem hp₁.1 hp₂.1, rfl⟩,
       by rw [hdiff]; exact (mem_spanB_iff _).mpr ⟨a₂ - a₁, b₂ - b₁, rfl⟩⟩
  have hc_eq : c₁ = c₂ := sub_eq_zero.mp (injective_appendZero2Lin (by simpa using hzero))
  rw [hzero] at hdiff
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_vecB1_vecB2 L)
    ![a₂ - a₁, b₂ - b₁]
    (by simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hdiff.symm)
  simp [hc_eq, (sub_eq_zero.mp (by simpa using hcoeff 0)).symm,
    (sub_eq_zero.mp (by simpa using hcoeff 1)).symm]

private lemma hammingNorm_appendZero2_add_B1 {L : ℕ} (c : Fin L → ZMod 2) :
    hammingNorm (appendZero2Lin c + vecB1 L) = (L - hammingNorm c) + 1 := by
  rw [hammingNorm_eq_sum_ite, sum_fin_add_two, ← hammingNorm_compl_ones c, hammingNorm_eq_sum_ite]
  rw [show (∑ j : Fin L, if (appendZero2Lin c + vecB1 L) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) =
    ∑ j : Fin L, if c j + 1 ≠ 0 then 1 else 0 from
      Finset.sum_congr rfl fun j _ ↦ by simp [j.2, show j.1 ≠ L + 1 by omega]]; simp

private lemma hammingNorm_appendZero2_add_B2 {L : ℕ} (c : Fin L → ZMod 2) :
    hammingNorm (appendZero2Lin c + vecB2 L) = (L - hammingNorm c) + 1 := by
  rw [hammingNorm_eq_sum_ite, sum_fin_add_two, ← hammingNorm_compl_ones c, hammingNorm_eq_sum_ite]
  rw [show (∑ j : Fin L, if (appendZero2Lin c + vecB2 L) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) =
    ∑ j : Fin L, if c j + 1 ≠ 0 then 1 else 0 from
      Finset.sum_congr rfl fun j _ ↦ by simp [j.2, show j.1 ≠ L by omega]]; simp

private lemma hammingNorm_appendZero2_add_B1_add_B2 {L : ℕ} (c : Fin L → ZMod 2) :
    hammingNorm (appendZero2Lin c + (vecB1 L + vecB2 L)) = hammingNorm c + 2 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [hammingNorm_eq_sum_ite, sum_fin_add_two, hammingNorm_eq_sum_ite]
  rw [show (∑ j : Fin L,
      if (appendZero2Lin c + (vecB1 L + vecB2 L)) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) =
    ∑ j : Fin L, if c j ≠ 0 then 1 else 0 from
      Finset.sum_congr rfl fun j _ ↦ by
        simp [j.2, show j.1 ≠ L by omega, show j.1 ≠ L + 1 by omega, h11]]; simp

/-- Weight enumerator transformation for $\mathtt{b}(C)$:
$W_{\mathtt{b}(C)}(x, y) = (x^2 + y^2) W_C(x, y) + 2 x y W_C(y, x)$. -/
theorem lem_transfB {L : ℕ} {R : Type*} [CommSemiring R]
    (C : Submodule (ZMod 2) (Fin L → ZMod 2)) (x y : R) :
    weightEnumeratorEval (transformB C : Set (Fin (L + 2) → ZMod 2)) x y =
      (x ^ 2 + y ^ 2) * weightEnumeratorEval (C : Set (Fin L → ZMod 2)) x y +
        2 * x * y * weightEnumeratorEval (C : Set (Fin L → ZMod 2)) y x := by
  classical
  let f : (Fin L → ZMod 2) × ZMod 2 × ZMod 2 → Fin (L + 2) → ZMod 2 :=
    fun p ↦ appendZero2Lin p.1 + (p.2.1 • vecB1 L + p.2.2 • vecB2 L)
  have himg : (transformB C : Set (Fin (L + 2) → ZMod 2)).toFinite.toFinset =
      ((C : Set (Fin L → ZMod 2)).toFinite.toFinset ×ˢ
        (Finset.univ : Finset (ZMod 2 × ZMod 2))).image f := by
    ext v; simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_true, mem_transformB_iff, f, Prod.exists]
    exact ⟨fun ⟨c, hc, a, b, h⟩ ↦ ⟨c, a, b, hc, h⟩, fun ⟨c, a, b, hc, h⟩ ↦ ⟨c, hc, a, b, h⟩⟩
  rw [weightEnumeratorEval_eq_sum, himg, Finset.sum_image (transformB_pair_inj C),
    Finset.sum_product, weightEnumeratorEval_eq_sum, weightEnumeratorEval_eq_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hle : hammingNorm c ≤ L := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := c))
  have hsum_z2 : ∀ g : ZMod 2 → R, (∑ a : ZMod 2, g a) = g 0 + g 1 := fun g ↦ by
    rw [← Finset.sum_coe_sort (Finset.univ : Finset (ZMod 2))]
    simp [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rw [Fintype.sum_prod_type]
  simp only [hsum_z2, zero_smul, one_smul, add_zero, zero_add]
  rw [hammingNorm_appendZero2Lin, hammingNorm_appendZero2_add_B1,
    hammingNorm_appendZero2_add_B2, hammingNorm_appendZero2_add_B1_add_B2,
    show L + 2 - hammingNorm c = (L - hammingNorm c) + 2 by omega,
    show L + 2 - (L - hammingNorm c + 1) = hammingNorm c + 1 by omega,
    show L + 2 - (hammingNorm c + 2) = L - hammingNorm c by omega,
    pow_add, pow_add, pow_add, pow_add]; ring

/-- Generator matrix $G_{\mathtt{a}(C)} \in M_{d \times (L+2)}(\mathbb{F}_2)$. -/
def genMatA {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2)) :
    Matrix (Fin d) (Fin (L + 2)) (ZMod 2) := Matrix.of fun r ↦ appendZero2Lin (G.row r)

/-- Definitional formula for `genMatA`. -/
theorem genMatA_def {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2)) :
    genMatA G = Matrix.of fun r ↦ appendZero2Lin (G.row r) := (rfl)

/-- Entry evaluation of `genMatA`. -/
@[simp, grind =]
theorem genMatA_apply {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2))
    (r : Fin d) (i : Fin (L + 2)) :
    genMatA G r i = if h : i.1 < L then G r ⟨i.1, h⟩ else 0 := (rfl)

/-- Generator matrix $G_{\mathtt{b}(C)} \in M_{(d+2) \times (L+2)}(\mathbb{F}_2)$. -/
def genMatB {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2)) :
    Matrix (Fin (d + 2)) (Fin (L + 2)) (ZMod 2) :=
  Matrix.of fun r ↦ if h : r.1 < d then appendZero2Lin (G.row ⟨r.1, h⟩)
    else if r.1 = d then vecB1 L else vecB2 L

/-- Definitional formula for `genMatB`. -/
theorem genMatB_def {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2)) :
    genMatB G = Matrix.of fun r ↦
      if h : r.1 < d then appendZero2Lin (G.row ⟨r.1, h⟩)
      else if r.1 = d then vecB1 L else vecB2 L := (rfl)

/-- Row evaluation of `genMatB`. -/
@[simp, grind =]
theorem genMatB_row {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2)) (r : Fin (d + 2)) :
    (genMatB G).row r =
      if h : r.1 < d then appendZero2Lin (G.row ⟨r.1, h⟩)
      else if r.1 = d then vecB1 L else vecB2 L := (rfl)

/-- If $G$ is a generator matrix for $C$, then `genMatA G` is one for `transformA C`. -/
theorem isGeneratorMatrix_genMatA {d L : ℕ} {C : Submodule (ZMod 2) (Fin L → ZMod 2)}
    {G : Matrix (Fin d) (Fin L) (ZMod 2)} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    TauCeti.LinearCode.IsGeneratorMatrix (transformA C) (genMatA G) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG ⊢
  rw [Matrix.generatedBy_eq_span_rows, transformA_def, ← hG, Matrix.generatedBy_eq_span_rows,
    Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl

/-- If $G$ has linearly independent rows, then so does `genMatA G`. -/
theorem linearIndependent_row_genMatA {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row) :
    LinearIndependent (ZMod 2) (genMatA G).row := by
  change LinearIndependent (ZMod 2) (appendZero2Lin ∘ G.row)
  exact hli.map' appendZero2Lin (LinearMap.ker_eq_bot.mpr injective_appendZero2Lin)

/-- If $G$ is a generator matrix for $C$, then `genMatB G` is one for `transformB C`. -/
theorem isGeneratorMatrix_genMatB {d L : ℕ} {C : Submodule (ZMod 2) (Fin L → ZMod 2)}
    {G : Matrix (Fin d) (Fin L) (ZMod 2)} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    TauCeti.LinearCode.IsGeneratorMatrix (transformB C) (genMatB G) := by
  have hA := isGeneratorMatrix_genMatA hG
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hA ⊢
  rw [transformB_def, ← hA, Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows,
    ← Submodule.span_union]
  congr 1; ext v
  simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, genMatB_row]
  constructor
  · rintro ⟨r, rfl⟩; by_cases h : r.1 < d
    · exact Or.inl ⟨⟨r.1, h⟩, by rw [dite_eq_left h]; rfl⟩
    · rcases (by omega : r.1 = d ∨ r.1 = d + 1) with hr | hr
      · exact Or.inr (Or.inl (by simp [hr]))
      · exact Or.inr (Or.inr (by simp [h, show r.1 ≠ d by omega]))
  · rintro (⟨r, rfl⟩ | rfl | rfl)
    · exact ⟨⟨r.1, by omega⟩, by rw [dite_eq_left r.2]; rfl⟩
    · exact ⟨⟨d, by omega⟩, by simp⟩
    · exact ⟨⟨d + 1, by omega⟩, by simp [show ¬ d + 1 < d by omega]⟩

/-- If $G$ has linearly independent rows, then so does `genMatB G`. -/
theorem linearIndependent_row_genMatB {d L : ℕ} (G : Matrix (Fin d) (Fin L) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row) :
    LinearIndependent (ZMod 2) (genMatB G).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg r
  let gA : Fin d → ZMod 2 := fun i ↦ g ⟨i.1, by omega⟩
  have hsum : (∑ i : Fin (d + 2), g i • (genMatB G).row i) =
      (∑ i : Fin d, gA i • (genMatA G).row i) +
        (g ⟨d, by omega⟩ • vecB1 L + g ⟨d + 1, by omega⟩ • vecB2 L) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [genMatB_row, Fin.val_castSucc, Fin.val_castSucc, dite_eq_left i.2]; rfl
    · simp [genMatB_row, Fin.val_castSucc, Fin.val_last, show ¬ d + 1 < d by omega]; rfl
  rw [hsum] at hg
  have hmemA : (∑ i : Fin d, gA i • (genMatA G).row i) ∈ transformA (G.generatedBy) := by
    have hgm := isGeneratorMatrix_genMatA (Matrix.isGeneratorMatrix_generatedBy G)
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hgm
    rw [← hgm, Matrix.generatedBy_eq_span_rows]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hneg : (∑ i : Fin d, gA i • (genMatA G).row i) =
      (-g ⟨d, by omega⟩) • vecB1 L + (-g ⟨d + 1, by omega⟩) • vecB2 L := by
    ext i; have hi := congrFun hg i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have hzero : (∑ i : Fin d, gA i • (genMatA G).row i) = 0 :=
    (Submodule.eq_bot_iff _).mp (disjoint_iff.mp (disjoint_transformA_spanB _)) _
      ⟨hmemA, by
        rw [hneg]; exact (mem_spanB_iff _).mpr ⟨-g ⟨d, by omega⟩, -g ⟨d + 1, by omega⟩, rfl⟩⟩
  have hliA := Fintype.linearIndependent_iff.mp (linearIndependent_row_genMatA G hli) gA hzero
  have hliB := Fintype.linearIndependent_iff.mp (linearIndependent_vecB1_vecB2 L)
    ![g ⟨d, by omega⟩, g ⟨d + 1, by omega⟩]
    (by
      simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        (by rwa [hzero, zero_add] at hg :
          g ⟨d, by omega⟩ • vecB1 L + g ⟨d + 1, by omega⟩ • vecB2 L = 0))
  by_cases hr : r.1 < d
  · simpa [gA] using hliA ⟨r.1, hr⟩
  · rcases (by omega : r.1 = d ∨ r.1 = d + 1) with hr2 | hr2
    · simpa [show r = ⟨d, by omega⟩ from Fin.ext hr2] using hliB 0
    · simpa [show r = ⟨d + 1, by omega⟩ from Fin.ext hr2] using hliB 1

/-- Iterative application of a word of transformations $w \in \{\mathtt{a}, \mathtt{b}\}^r$. -/
def applyWord : (w : List CodeOp) → {L : ℕ} →
    Submodule (ZMod 2) (Fin L → ZMod 2) →
    Submodule (ZMod 2) (Fin (L + 2 * w.length) → ZMod 2)
  | [], _, C => C
  | CodeOp.a :: w, _, C => transformA (applyWord w C)
  | CodeOp.b :: w, _, C => transformB (applyWord w C)

/-- `applyWord` on the empty word leaves $C$ unchanged. -/
@[simp] theorem applyWord_nil {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    applyWord [] C = C := (rfl)

/-- `applyWord` on `CodeOp.a :: w` applies `transformA` after `applyWord w`. -/
@[simp] theorem applyWord_cons_a (w : List CodeOp) {L : ℕ}
    (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    applyWord (CodeOp.a :: w) C = transformA (applyWord w C) := (rfl)

/-- `applyWord` on `CodeOp.b :: w` applies `transformB` after `applyWord w`. -/
@[simp] theorem applyWord_cons_b (w : List CodeOp) {L : ℕ}
    (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    applyWord (CodeOp.b :: w) C = transformB (applyWord w C) := (rfl)

/-- Dimension of `applyWord w C`: $\dim w(C) = \dim C + 2 \#_{\mathtt{b}}(w)$. -/
theorem finrank_applyWord (w : List CodeOp) {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Module.finrank (ZMod 2) (applyWord w C) =
      Module.finrank (ZMod 2) C + 2 * w.count CodeOp.b := by
  induction w with
  | nil => rfl
  | cons op w ih => cases op with
    | a => change Module.finrank (ZMod 2) (transformA (applyWord w C)) = _
           rw [finrank_transformA, ih, List.count_cons_of_ne (by decide)]
    | b => change Module.finrank (ZMod 2) (transformB (applyWord w C)) = _
           rw [finrank_transformB, ih, List.count_cons_self]; ring

end CodeTransformations

/-! ### 2. Auxiliary weight-enumerator vector and matrix actions -/

section WeightVectorAndMatrices

/-- Auxiliary vector $\mathbf{v}_C = (W_C(1, 3), W_C(3, 1))^T \in \mathbb{Z}^2$. -/
def weightVec {L : ℕ} (C : Set (Fin L → ZMod 2)) : Fin 2 → ℤ :=
  ![weightEnumeratorEval C (1 : ℤ) 3, weightEnumeratorEval C (3 : ℤ) 1]

/-- Definitional formula for `weightVec`. -/
theorem weightVec_def {L : ℕ} (C : Set (Fin L → ZMod 2)) :
    weightVec C = ![weightEnumeratorEval C (1 : ℤ) 3, weightEnumeratorEval C (3 : ℤ) 1] := (rfl)

/-- First entry of `weightVec C` is $W_C(1, 3)$. -/
@[simp, grind =] theorem weightVec_apply_zero {L : ℕ} (C : Set (Fin L → ZMod 2)) :
    weightVec C 0 = weightEnumeratorEval C (1 : ℤ) 3 := (rfl)

/-- Second entry of `weightVec C` is $W_C(3, 1)$. -/
@[simp, grind =] theorem weightVec_apply_one {L : ℕ} (C : Set (Fin L → ZMod 2)) :
    weightVec C 1 = weightEnumeratorEval C (3 : ℤ) 1 := (rfl)

/-- Integer matrix $M_{\mathtt{a}} = \begin{pmatrix} 9 & 0 \\ 0 & 1 \end{pmatrix}$. -/
def matAInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![ ![9, 0], ![0, 1] ]

/-- Definitional formula for `matAInt`. -/
theorem matAInt_def : matAInt = Matrix.of ![ ![9, 0], ![0, 1] ] := (rfl)

/-- Entries of `matAInt`. -/
@[simp, grind =] theorem matAInt_00 : matAInt 0 0 = 9 := (rfl)
@[simp, grind =] theorem matAInt_01 : matAInt 0 1 = 0 := (rfl)
@[simp, grind =] theorem matAInt_10 : matAInt 1 0 = 0 := (rfl)
@[simp, grind =] theorem matAInt_11 : matAInt 1 1 = 1 := (rfl)

/-- Integer matrix $M_{\mathtt{b}} = \begin{pmatrix} 10 & 6 \\ 6 & 10 \end{pmatrix}$. -/
def matBInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![ ![10, 6], ![6, 10] ]

/-- Definitional formula for `matBInt`. -/
theorem matBInt_def : matBInt = Matrix.of ![ ![10, 6], ![6, 10] ] := (rfl)

/-- Entries of `matBInt`. -/
@[simp, grind =] theorem matBInt_00 : matBInt 0 0 = 10 := (rfl)
@[simp, grind =] theorem matBInt_01 : matBInt 0 1 = 6 := (rfl)
@[simp, grind =] theorem matBInt_10 : matBInt 1 0 = 6 := (rfl)
@[simp, grind =] theorem matBInt_11 : matBInt 1 1 = 10 := (rfl)

/-- Matrix product $M_w = M_{\sigma_1} \cdots M_{\sigma_r} \in M_2(\mathbb{Z})$. -/
def wordMatrixInt : List CodeOp → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | CodeOp.a :: w => matAInt * wordMatrixInt w
  | CodeOp.b :: w => matBInt * wordMatrixInt w

/-- `wordMatrixInt` of the empty word is the identity matrix. -/
@[simp] theorem wordMatrixInt_nil : wordMatrixInt [] = 1 := (rfl)

/-- `wordMatrixInt` of `CodeOp.a :: w`. -/
@[simp] theorem wordMatrixInt_cons_a (w : List CodeOp) :
    wordMatrixInt (CodeOp.a :: w) = matAInt * wordMatrixInt w := (rfl)

/-- `wordMatrixInt` of `CodeOp.b :: w`. -/
@[simp] theorem wordMatrixInt_cons_b (w : List CodeOp) :
    wordMatrixInt (CodeOp.b :: w) = matBInt * wordMatrixInt w := (rfl)

/-- `wordMatrixInt` is multiplicative under list concatenation. -/
theorem wordMatrixInt_append (w₁ w₂ : List CodeOp) :
    wordMatrixInt (w₁ ++ w₂) = wordMatrixInt w₁ * wordMatrixInt w₂ := by
  induction w₁ with | nil => simp | cons op w₁ ih => cases op <;> simp [ih, Matrix.mul_assoc]

/-- Determinant of `wordMatrixInt w` equals $9^{\#_{\mathtt{a}}(w)} \cdot 64^{\#_{\mathtt{b}}(w)}$.
-/
theorem det_wordMatrixInt (w : List CodeOp) :
    (wordMatrixInt w).det = 9 ^ w.count CodeOp.a * 64 ^ w.count CodeOp.b := by
  induction w with
  | nil => simp
  | cons op w ih => cases op with
    | a => rw [wordMatrixInt_cons_a, Matrix.det_mul, show matAInt.det = 9 by norm_num
             [Matrix.det_fin_two], ih, List.count_cons_self, List.count_cons_of_ne (by decide),
             pow_succ']; ring
    | b => rw [wordMatrixInt_cons_b, Matrix.det_mul, show matBInt.det = 64 by norm_num
             [Matrix.det_fin_two], ih, List.count_cons_self, List.count_cons_of_ne (by decide),
             pow_succ']; ring

/-- Every entry of `wordMatrixInt w` is a nonnegative integer. -/
theorem wordMatrixInt_nonneg (w : List CodeOp) (i j : Fin 2) : 0 ≤ wordMatrixInt w i j := by
  induction w generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> simp
  | cons op w ih => cases op with
    | a => rw [wordMatrixInt_cons_a, Matrix.mul_apply, Fin.sum_univ_two]
           fin_cases i <;> simp <;> nlinarith [ih 0 j, ih 1 j]
    | b => rw [wordMatrixInt_cons_b, Matrix.mul_apply, Fin.sum_univ_two]
           fin_cases i <;> simp <;> nlinarith [ih 0 j, ih 1 j]

/-- Action of $\mathtt{a}$ and $\mathtt{b}$ on the auxiliary weight vector. -/
theorem obs_twomatr {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    weightVec (transformA C : Set (Fin (L + 2) → ZMod 2)) =
        matAInt *ᵥ weightVec (C : Set (Fin L → ZMod 2)) ∧
      weightVec (transformB C : Set (Fin (L + 2) → ZMod 2)) =
        matBInt *ᵥ weightVec (C : Set (Fin L → ZMod 2)) := by
  constructor <;> ext i <;> fin_cases i
  · change weightVec (transformA C : Set (Fin (L + 2) → ZMod 2)) 0 =
      (matAInt *ᵥ weightVec (C : Set (Fin L → ZMod 2))) 0
    rw [weightVec_apply_zero, lem_transfA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp
  · change weightVec (transformA C : Set (Fin (L + 2) → ZMod 2)) 1 =
      (matAInt *ᵥ weightVec (C : Set (Fin L → ZMod 2))) 1
    rw [weightVec_apply_one, lem_transfA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp
  · change weightVec (transformB C : Set (Fin (L + 2) → ZMod 2)) 0 =
      (matBInt *ᵥ weightVec (C : Set (Fin L → ZMod 2))) 0
    rw [weightVec_apply_zero, lem_transfB, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matBInt_00, matBInt_01, weightVec_apply_zero, weightVec_apply_one]; ring
  · change weightVec (transformB C : Set (Fin (L + 2) → ZMod 2)) 1 =
      (matBInt *ᵥ weightVec (C : Set (Fin L → ZMod 2))) 1
    rw [weightVec_apply_one, lem_transfB, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matBInt_10, matBInt_11, weightVec_apply_zero, weightVec_apply_one]; ring

/-- Iterative matrix action on the auxiliary weight vector: $\mathbf{v}_{w(C)} = M_w \mathbf{v}_C$.
-/
theorem weightVec_applyWord (w : List CodeOp) {L : ℕ}
    (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    weightVec (applyWord w C : Set (Fin (L + 2 * w.length) → ZMod 2)) =
      wordMatrixInt w *ᵥ weightVec (C : Set (Fin L → ZMod 2)) := by
  induction w with
  | nil => simp
  | cons op w ih =>
    cases op with
    | a => rw [applyWord_cons_a, (obs_twomatr _).1, ih, Matrix.mulVec_mulVec, wordMatrixInt_cons_a]
    | b => rw [applyWord_cons_b, (obs_twomatr _).2, ih, Matrix.mulVec_mulVec, wordMatrixInt_cons_b]

/-- The trivial zero-length code $C_0 = \perp \le \mathbb{F}_2^0$ has auxiliary vector $(1, 1)^T$.
-/
theorem weightVec_bot_zero :
    weightVec ((⊥ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) : Set (Fin 0 → ZMod 2)) = ![1, 1] := by
  have hbot : ∀ x y : ℤ,
      weightEnumeratorEval ((⊥ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) : Set (Fin 0 → ZMod 2))
        x y = 1 := fun x y ↦ by
    rw [weightEnumeratorEval_eq_sum,
      show ((⊥ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) : Set (Fin 0 → ZMod 2)).toFinite.toFinset =
        {0} by ext v; simp, Finset.sum_singleton]; simp [hammingNorm]
  ext i; fin_cases i <;> [exact hbot 1 3; exact hbot 3 1]

end WeightVectorAndMatrices

/-! ### 3. Ping-pong lemma -/

section PingPong

private def pingPongGroup {G : Type*} [Group G] (Γ₁ Γ₂ : Subgroup G) : Bool → Type _
  | false => ↥Γ₁ | true => ↥Γ₂

private instance instGroupPingPongGroup {G : Type*} [Group G] (Γ₁ Γ₂ : Subgroup G) :
    ∀ b : Bool, Group (pingPongGroup Γ₁ Γ₂ b)
  | false => inferInstanceAs (Group ↥Γ₁) | true => inferInstanceAs (Group ↥Γ₂)

private def coprodEquivCoprodI {G : Type*} [Group G] (Γ₁ Γ₂ : Subgroup G) :
    Monoid.Coprod Γ₁ Γ₂ ≃* Monoid.CoprodI (pingPongGroup Γ₁ Γ₂) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := pingPongGroup Γ₁ Γ₂) (i := false))
      (Monoid.CoprodI.of (M := pingPongGroup Γ₁ Γ₂) (i := true)))
    (Monoid.CoprodI.lift fun b ↦
      match b with | false => Monoid.Coprod.inl | true => Monoid.Coprod.inr)
    (Monoid.Coprod.hom_ext (by ext x; rfl) (by ext x; rfl))
    (Monoid.CoprodI.ext_hom _ _ fun b ↦ by cases b <;> ext x <;> rfl)

/-- Generalized ping-pong lemma: if $\Gamma_1, \Gamma_2 \le G$ act on $\alpha$ with
$\lvert\Gamma_1\rvert \ge 3$ and subsets $X_1, X_2 \subseteq \alpha$ satisfy
$X_2 \not\subseteq X_1$, $\gamma \cdot X_2 \subseteq X_1$ for all $1 \ne \gamma \in \Gamma_1$,
and $\gamma \cdot X_1 \subseteq X_2$ for all $1 \ne \gamma \in \Gamma_2$, then the natural map
$\Gamma_1 * \Gamma_2 \to G$ is injective and $\langle \Gamma_1, \Gamma_2\rangle \cong
\Gamma_1 * \Gamma_2$. (Note that $X_2 \not\subseteq X_1$ implies $X_2 \ne \emptyset$, which with
condition~(1) implies $X_1 \ne \emptyset$, and $\lvert\Gamma_2\rvert \ge 2$ is unneeded.) -/
theorem lem_pingPong {G α : Type*} [Group G] [MulAction G α]
    (Γ₁ Γ₂ : Subgroup G) (hΓ₁ : 3 ≤ ENat.card Γ₁)
    (X₁ X₂ : Set α) (hX₂_not_sub : ¬ X₂ ⊆ X₁)
    (h₁ : ∀ γ ∈ Γ₁, γ ≠ 1 → γ • X₂ ⊆ X₁) (h₂ : ∀ γ ∈ Γ₂, γ ≠ 1 → γ • X₁ ⊆ X₂) :
    Function.Injective (Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype) ∧
      Nonempty (↥(Γ₁ ⊔ Γ₂) ≃* Monoid.Coprod Γ₁ Γ₂) := by
  classical
  let H := pingPongGroup Γ₁ Γ₂
  let f : ∀ b : Bool, H b →* G := fun b ↦ match b with | false => Γ₁.subtype | true => Γ₂.subtype
  let X : Bool → Set α := fun b ↦ match b with | false => X₁ | true => X₂
  have hpp : Pairwise fun a b ↦ ∀ h : H a, h ≠ 1 → f a h • X b ⊆ X a := fun a b hab h hh ↦ by
    cases a <;> cases b <;> [exact absurd rfl hab;
      exact h₁ h.1 h.2 (fun heq ↦ hh (Subtype.ext heq));
      exact h₂ h.1 h.2 (fun heq ↦ hh (Subtype.ext heq)); exact absurd rfl hab]
  have hI_inj : Function.Injective (Monoid.CoprodI.lift f) := by
    rw [injective_iff_map_eq_one]; intro u hu
    let w := Monoid.CoprodI.Word.equiv u
    have hw_prod : w.prod = u := Monoid.CoprodI.Word.equiv.left_inv u
    by_contra hu_ne
    obtain ⟨i, j, w', hw'⟩ := Monoid.CoprodI.NeWord.of_word w
      fun hwe ↦ hu_ne (by rw [← hw_prod, hwe, Monoid.CoprodI.Word.prod_empty])
    have hw'_prod : Monoid.CoprodI.lift f w'.prod = 1 := by
      change Monoid.CoprodI.lift f w'.toWord.prod = 1; rw [hw', hw_prod, hu]
    have hff : ∀ w₀ : Monoid.CoprodI.NeWord H false false,
        Monoid.CoprodI.lift f w₀.prod = 1 → False := fun w₀ h0 ↦ by
      have hsub := Monoid.CoprodI.lift_word_ping_pong f X hpp w₀ (by decide : false ≠ true)
      rw [h0, one_smul] at hsub; exact hX₂_not_sub hsub
    have hH0 : 3 ≤ ENat.card (H false) := hΓ₁
    have hft : ∀ w₀ : Monoid.CoprodI.NeWord H false true,
        Monoid.CoprodI.lift f w₀.prod = 1 → False := fun w₀ h0 ↦ by
      obtain ⟨γ₁, hγ₁_ne1, hγ₁_ne_inv⟩ := ENat.exists_ne_ne_of_three_le hH0 (1 : H false) w₀.head⁻¹
      exact hff (Monoid.CoprodI.NeWord.append
        (w₀.mulHead γ₁ fun heq ↦ hγ₁_ne_inv (eq_inv_of_mul_eq_one_left heq))
        (by decide : true ≠ false) (Monoid.CoprodI.NeWord.singleton γ₁⁻¹ (inv_ne_one.mpr hγ₁_ne1)))
        (by simp [h0])
    cases i <;> cases j
    · exact hff w' hw'_prod
    · exact hft w' hw'_prod
    · exact hft w'.inv (by simp [hw'_prod])
    · obtain ⟨γ₁, hγ₁_ne1, _⟩ := ENat.exists_ne_ne_of_three_le hH0 (1 : H false) (1 : H false)
      exact hff (Monoid.CoprodI.NeWord.append (Monoid.CoprodI.NeWord.singleton γ₁ hγ₁_ne1)
        (by decide : false ≠ true) (Monoid.CoprodI.NeWord.append w' (by decide : true ≠ false)
          (Monoid.CoprodI.NeWord.singleton γ₁⁻¹ (inv_ne_one.mpr hγ₁_ne1)))) (by simp [hw'_prod])
  have hinj : Function.Injective (Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype) := by
    rw [show Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype =
      (Monoid.CoprodI.lift f).comp (coprodEquivCoprodI Γ₁ Γ₂).toMonoidHom from
        Monoid.Coprod.hom_ext (by ext x; rfl) (by ext x; rfl)]
    exact hI_inj.comp (coprodEquivCoprodI Γ₁ Γ₂).injective
  have hrange : (Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype).range = Γ₁ ⊔ Γ₂ := by
    rw [Monoid.Coprod.range_lift, Subgroup.range_subtype, Subgroup.range_subtype]
  exact ⟨hinj, ⟨(MulEquiv.ofBijective ((Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype).codRestrict
      (Γ₁ ⊔ Γ₂) fun x ↦ by rw [← hrange]; exact ⟨x, rfl⟩)
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
      rw [← hrange, MonoidHom.mem_range] at hg; obtain ⟨x, rfl⟩ := hg; exact ⟨x, rfl⟩⟩).symm⟩⟩

private lemma enat_le_card_of_nat_le_card {β : Type*} {k : ℕ}
    (hk : k ≤ Nat.card β) : (k : ℕ∞) ≤ ENat.card β := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hfin : Finite β := Nat.finite_of_card_ne_zero (by omega)
    rw [← ENat.toNat_card] at hk
    exact (by exact_mod_cast hk : (k : ℕ∞) ≤ (ENat.card β).toNat).trans_eq
      (ENat.natCast_toNat ENat.card_lt_top_of_finite.ne)

/-- Finite-subgroup specialization of `lem_pingPong` using `Nat.card`. -/
theorem lem_pingPong_of_natCard {G α : Type*} [Group G] [MulAction G α]
    (Γ₁ Γ₂ : Subgroup G) (hΓ₁ : 3 ≤ Nat.card Γ₁)
    (X₁ X₂ : Set α) (hX₂_not_sub : ¬ X₂ ⊆ X₁)
    (h₁ : ∀ γ ∈ Γ₁, γ ≠ 1 → γ • X₂ ⊆ X₁) (h₂ : ∀ γ ∈ Γ₂, γ ≠ 1 → γ • X₁ ⊆ X₂) :
    Function.Injective (Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype) ∧
      Nonempty (↥(Γ₁ ⊔ Γ₂) ≃* Monoid.Coprod Γ₁ Γ₂) :=
  lem_pingPong Γ₁ Γ₂ (enat_le_card_of_nat_le_card hΓ₁) X₁ X₂ hX₂_not_sub h₁ h₂

end PingPong

/-! ### 4. Free rank-2 subgroup of $\mathrm{GL}_2(\mathbb{Q})$ -/

section FreeSubgroup

/-- The matrix $M_{\mathtt{a}} = \begin{pmatrix} 9 & 0 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q})$. -/
def matA : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![ ![9, 0], ![0, 1] ])
    (by norm_num [Matrix.det_fin_two])

/-- The matrix $M_{\mathtt{b}} = \begin{pmatrix} 10 & 6 \\ 6 & 10 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q})$. -/
def matB : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![ ![10, 6], ![6, 10] ])
    (by norm_num [Matrix.det_fin_two])

/-- Underlying matrix of `matA`. -/
@[simp] theorem matA_val :
    (matA : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![ ![9, 0], ![0, 1] ] := (rfl)

/-- Underlying matrix of `matB`. -/
@[simp] theorem matB_val :
    (matB : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![ ![10, 6], ![6, 10] ] := (rfl)

private lemma zpow_eq_one_iff_of_one_lt_det (g : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hdet : 1 < ((g.det : ℚˣ) : ℚ)) (n : ℤ) : g ^ n = 1 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hd : (((g ^ n).det : ℚˣ) : ℚ) = 1 := by simp [h]
  rw [map_zpow, Units.val_zpow_eq_zpow_val] at hd
  by_contra hn
  have hgt : ∀ m : ℤ, 0 < m → 1 < ((g.det : ℚˣ) : ℚ) ^ m := fun m hm ↦ by
    have hle : ((g.det : ℚˣ) : ℚ) ≤ ((g.det : ℚˣ) : ℚ) ^ m.toNat :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at hle; linarith
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hlt := hgt (-n) (by omega); rw [zpow_neg, hd, inv_one] at hlt; exact lt_irrefl 1 hlt
  · have hlt := hgt n hn; linarith

/-- Local scalar action of $\mathrm{GL}_2(\mathbb{Q})$ on $\mathbb{Q}^2$. -/
local instance instSMulGLFin2Rat : SMul (Matrix.GeneralLinearGroup (Fin 2) ℚ) (Fin 2 → ℚ) where
  smul g v := (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v

/-- Local multiplicative group action of $\mathrm{GL}_2(\mathbb{Q})$ on $\mathbb{Q}^2$. -/
local instance instMulActionGLFin2Rat :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) ℚ) (Fin 2 → ℚ) where
  one_smul v := by change (1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v = v; simp
  mul_smul g₁ g₂ v := by
    change ((g₁ : Matrix (Fin 2) (Fin 2) ℚ) * (g₂ : Matrix (Fin 2) (Fin 2) ℚ)) *ᵥ v =
      (g₁ : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ((g₂ : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v)
    rw [Matrix.mulVec_mulVec]

private lemma gl_zpow_diag_conj (M : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (P Q : Matrix (Fin 2) (Fin 2) ℚ) (d₀ d₁ : ℚ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hM : (M : Matrix (Fin 2) (Fin 2) ℚ) = P * Matrix.diagonal ![d₀, d₁] * Q) (n : ℤ) :
    ((M ^ n : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      P * Matrix.diagonal ![d₀ ^ n, d₁ ^ n] * Q := by
  have conj_mul : ∀ D₁ D₂ : Matrix (Fin 2) (Fin 2) ℚ,
      (P * D₁ * Q) * (P * D₂ * Q) = P * (D₁ * D₂) * Q := fun D₁ D₂ ↦ by
    calc (P * D₁ * Q) * (P * D₂ * Q) = P * D₁ * (Q * P) * D₂ * Q := by simp [Matrix.mul_assoc]
      _ = P * (D₁ * D₂) * Q := by rw [hQP, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have diag_mul : ∀ a₀ a₁ b₀ b₁ : ℚ, Matrix.diagonal ![a₀, a₁] * Matrix.diagonal ![b₀, b₁] =
      Matrix.diagonal ![a₀ * b₀, a₁ * b₁] := fun _ _ _ _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have diag_one : (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      P * Matrix.diagonal ![d₀⁻¹, d₁⁻¹] * Q := by
    let cand := P * Matrix.diagonal ![d₀⁻¹, d₁⁻¹] * Q
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℚ) * cand = 1 := by
      rw [hM, conj_mul, diag_mul, mul_inv_cancel₀ hd₀, mul_inv_cancel₀ hd₁, diag_one,
        Matrix.mul_one, hPQ]
    calc ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
        = _ * ((M : Matrix (Fin 2) (Fin 2) ℚ) * cand) := by rw [hmul, Matrix.mul_one]
      _ = cand := by rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Matrix.GeneralLinearGroup.coe_one, zpow_zero, zpow_zero, diag_one,
      Matrix.mul_one, hPQ]
  | succ k ih => rw [zpow_add, zpow_one, Matrix.GeneralLinearGroup.coe_mul, ih, hM, conj_mul,
      diag_mul, ← zpow_add_one₀ hd₀, ← zpow_add_one₀ hd₁]
  | pred k ih => rw [zpow_sub, zpow_one, Matrix.GeneralLinearGroup.coe_mul, ih, hinv, conj_mul,
      diag_mul, ← zpow_sub_one₀ hd₀, ← zpow_sub_one₀ hd₁]

private def diagP : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![ ![1, 1], ![1, -1] ]
private def diagPInv : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![ ![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)] ]

private lemma matB_zpow_smul (n : ℤ) (v : Fin 2 → ℚ) :
    ((matB ^ n) • v) 0 = ((16 : ℚ) ^ n * (v 0 + v 1) + (4 : ℚ) ^ n * (v 0 - v 1)) / 2 ∧
    ((matB ^ n) • v) 1 = ((16 : ℚ) ^ n * (v 0 + v 1) - (4 : ℚ) ^ n * (v 0 - v 1)) / 2 := by
  have hB : ((matB ^ n : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      diagP * Matrix.diagonal ![(16 : ℚ) ^ n, (4 : ℚ) ^ n] * diagPInv := by
    refine gl_zpow_diag_conj matB diagP diagPInv 16 4 (by norm_num) (by norm_num) ?_ ?_ ?_ n <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matB_val, diagP, diagPInv, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two] <;> norm_num
  rw [show (matB ^ n) • v = diagP *ᵥ (Matrix.diagonal ![(16 : ℚ) ^ n, (4 : ℚ) ^ n] *ᵥ
      (diagPInv *ᵥ v)) from by
    change ((matB ^ n : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v = _
    rw [hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec],
    show Matrix.diagonal ![(16 : ℚ) ^ n, (4 : ℚ) ^ n] *ᵥ (diagPInv *ᵥ v) =
      fun i ↦ ![(16 : ℚ) ^ n, (4 : ℚ) ^ n] i * (diagPInv *ᵥ v) i from
        funext fun i ↦ Matrix.mulVec_diagonal _ _ i]
  constructor <;> simp only [diagP, diagPInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private def inX1 (v : Fin 2 → ℚ) : Prop :=
  v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ (|v 1| / |v 0| < 1 / 3 ∨ 3 < |v 1| / |v 0|)

private def inX2 (v : Fin 2 → ℚ) : Prop :=
  v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ 1 / 3 < |v 1| / |v 0| ∧ |v 1| / |v 0| < 3

private lemma zpow_ge_base_of_pos {b : ℚ} (hb : 1 ≤ b) {k : ℤ} (hk : 0 < k) : b ≤ b ^ k := by
  have h1 : b ≤ b ^ k.toNat := (pow_one _).symm.trans_le (pow_le_pow_right₀ hb (by omega))
  rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at h1

private lemma two_abs_sub_and_add_of_X1 {x y : ℚ} (h : 3 * |y| < |x| ∨ 3 * |x| < |y|) :
    |x - y| < 2 * |x + y| ∧ |x + y| < 2 * |x - y| := by
  have h1 : |x| - |y| ≤ |x + y| := by simpa using abs_sub_abs_le_abs_add x y
  have h2 : |y| - |x| ≤ |x + y| := by simpa [add_comm] using abs_sub_abs_le_abs_add y x
  have h3 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
  have h4 : |y| - |x| ≤ |x - y| := by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub y x
  have hsum := abs_add_le x y
  have hdiff : |x - y| ≤ |x| + |y| := (abs_sub_le x 0 y).trans (by simp)
  rcases h with hxy | hyx <;> constructor <;> linarith

private lemma ratio_mem_X2_of_bounds {r u w : ℚ} (hr : 4 ≤ r) (hwu : |w| < 2 * |u|)
    {c : ℚ} (hc : 0 < c) :
    c * ((r * u + w) / 2) ≠ 0 ∧ c * ((r * u - w) / 2) ≠ 0 ∧
      1 / 3 < |c * ((r * u - w) / 2)| / |c * ((r * u + w) / 2)| ∧
      |c * ((r * u - w) / 2)| / |c * ((r * u + w) / 2)| < 3 := by
  have hr_pos : 0 < r := by linarith
  have hu_pos : 0 < |u| := by have := abs_nonneg w; linarith
  have hru_gt : 2 * |w| < r * |u| := by nlinarith
  have h1 : r * |u| - |w| ≤ |r * u + w| := by
    simpa [abs_mul, abs_of_pos hr_pos] using abs_sub_abs_le_abs_add (r * u) w
  have h2 : |r * u + w| ≤ r * |u| + |w| := by
    simpa [abs_mul, abs_of_pos hr_pos] using abs_add_le (r * u) w
  have h3 : r * |u| - |w| ≤ |r * u - w| := by
    simpa [abs_mul, abs_of_pos hr_pos] using abs_sub_abs_le_abs_sub (r * u) w
  have h4 : |r * u - w| ≤ r * |u| + |w| := by
    simpa [abs_mul, abs_of_pos hr_pos] using abs_sub_le (r * u) 0 w
  have hpx : 0 < |r * u + w| := by linarith
  have hpy : 0 < |r * u - w| := by linarith
  have hx0 : (r * u + w) / 2 ≠ 0 := fun h ↦ by
    rw [show r * u + w = 0 by linarith, abs_zero] at hpx; exact lt_irrefl 0 hpx
  have hy0 : (r * u - w) / 2 ≠ 0 := fun h ↦ by
    rw [show r * u - w = 0 by linarith, abs_zero] at hpy; exact lt_irrefl 0 hpy
  have hratio : |c * ((r * u - w) / 2)| / |c * ((r * u + w) / 2)| =
      |r * u - w| / |r * u + w| := by
    rw [abs_mul, abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne', abs_div, abs_div,
      div_div_div_cancel_right₀ (by norm_num)]
  refine ⟨mul_ne_zero hc.ne' hx0, mul_ne_zero hc.ne' hy0,
    by rw [hratio, lt_div_iff₀ hpx]; linarith, by rw [hratio, div_lt_iff₀ hpx]; linarith⟩

private def zpowersEquivFreeGroupUnit {G : Type*} [Group G] (g : G)
    (hg : ∀ n : ℤ, g ^ n = 1 → n = 0) : Subgroup.zpowers g ≃* FreeGroup Unit := by
  classical
  let toFunAux : Subgroup.zpowers g → FreeGroup Unit :=
    fun x ↦ FreeGroup.of () ^ Classical.choose (Subgroup.mem_zpowers_iff.mp x.2)
  have hchoose : ∀ (x : Subgroup.zpowers g) (n : ℤ),
      g ^ n = x.1 → Classical.choose (Subgroup.mem_zpowers_iff.mp x.2) = n := fun x n hn ↦
    sub_eq_zero.mp (hg _ (by
      rw [zpow_sub, (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2)).trans hn.symm,
        mul_inv_cancel]))
  refine MonoidHom.toMulEquiv
    { toFun := toFunAux
      map_one' := by dsimp only [toFunAux]; rw [hchoose 1 0 (by simp), zpow_zero]
      map_mul' := fun x y ↦ by
        dsimp only [toFunAux]
        rw [hchoose (x * y) (Classical.choose (Subgroup.mem_zpowers_iff.mp x.2) +
            Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)) (by
          rw [zpow_add, Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2),
            Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)]; rfl), zpow_add] }
    (FreeGroup.lift fun _ ↦ ⟨g, Subgroup.mem_zpowers g⟩)
    (by ext x; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
        simp only [MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
          MonoidHom.id_apply, toFunAux]
        rw [hchoose x n hn, map_zpow, FreeGroup.lift_apply_of]; exact hn)
    (by refine FreeGroup.ext_hom _ _ fun () ↦ ?_
        simp only [MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
          MonoidHom.id_apply, toFunAux]
        rw [FreeGroup.lift_apply_of, hchoose ⟨g, Subgroup.mem_zpowers g⟩ 1 (zpow_one g), zpow_one])

private lemma matA_zpow_smul_mem_X1 (n : ℤ) (hn : n ≠ 0) (v : Fin 2 → ℚ) (hv : inX2 v) :
    inX1 ((matA ^ n) • v) := by
  have hA : ((matA ^ n : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.diagonal ![(9 : ℚ) ^ n, 1] := by
    simpa using gl_zpow_diag_conj matA 1 1 9 1 (by norm_num) (by norm_num) (Matrix.mul_one 1)
      (Matrix.mul_one 1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) n
  have hact : ((matA ^ n) • v) 0 = (9 : ℚ) ^ n * v 0 ∧ ((matA ^ n) • v) 1 = v 1 := by
    have hsm : (matA ^ n) • v = Matrix.diagonal ![(9 : ℚ) ^ n, 1] *ᵥ v := by
      change ((matA ^ n : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v = _; rw [hA]
    rw [hsm]; simp [Matrix.mulVec_diagonal]
  have h9n_pos : 0 < (9 : ℚ) ^ n := zpow_pos (by norm_num) n
  refine ⟨by rw [hact.1]; exact mul_ne_zero h9n_pos.ne' hv.1, by rw [hact.2]; exact hv.2.1, ?_⟩
  rw [hact.1, hact.2, abs_mul, abs_of_pos h9n_pos]
  have hv0_pos : 0 < |v 0| := abs_pos.mpr hv.1
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · right
    have h9m : (9 : ℚ) ≤ (9 : ℚ) ^ (-n) := zpow_ge_base_of_pos (by norm_num) (by omega)
    rw [zpow_neg] at h9m
    have h9inv : (9 : ℚ) ^ n ≤ 1 / 9 := by simpa using inv_anti₀ (by positivity) h9m
    have hlow := hv.2.2.1
    have hlt : 3 < |v 1| / ((1 / 9 : ℚ) * |v 0|) := by
      rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hv0_pos] at hlow; linarith
    have hle : |v 1| / ((1 / 9 : ℚ) * |v 0|) ≤ |v 1| / ((9 : ℚ) ^ n * |v 0|) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos h9n_pos hv0_pos)
        (mul_le_mul_of_nonneg_right h9inv (abs_nonneg _))
    linarith
  · left
    have h9m : (9 : ℚ) ≤ (9 : ℚ) ^ n := zpow_ge_base_of_pos (by norm_num) hn_pos
    rw [div_lt_iff₀ (mul_pos h9n_pos hv0_pos)]
    have hhigh := hv.2.2.2; rw [div_lt_iff₀ hv0_pos] at hhigh; nlinarith

private lemma matB_zpow_smul_mem_X2 (n : ℤ) (hn : n ≠ 0) (v : Fin 2 → ℚ) (hv : inX1 v) :
    inX2 ((matB ^ n) • v) := by
  have hv0_pos : 0 < |v 0| := abs_pos.mpr hv.1
  have hcond : 3 * |v 1| < |v 0| ∨ 3 * |v 0| < |v 1| := by
    rcases hv.2.2 with hlt | hgt
    · left; rw [div_lt_iff₀ hv0_pos] at hlt; linarith
    · right; rw [lt_div_iff₀ hv0_pos] at hgt; linarith
  have hwu := two_abs_sub_and_add_of_X1 hcond
  obtain ⟨hx', hy'⟩ := matB_zpow_smul n v
  dsimp only [inX2]
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have hr : 4 ≤ (4 : ℚ) ^ (-n) := zpow_ge_base_of_pos (by norm_num) (by omega)
    have h16 : (16 : ℚ) ^ n * (4 : ℚ) ^ (-n) = (4 : ℚ) ^ n := by
      rw [show (16 : ℚ) = 4 * 4 by norm_num, mul_zpow, zpow_neg, mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero n (by norm_num)), mul_one]
    have hx_eq : ((matB ^ n) • v) 0 =
        (16 : ℚ) ^ n * (((4 : ℚ) ^ (-n) * (v 0 - v 1) + (v 0 + v 1)) / 2) := by
      rw [hx', ← h16]; ring
    have hy_eq : -((matB ^ n) • v) 1 =
        (16 : ℚ) ^ n * (((4 : ℚ) ^ (-n) * (v 0 - v 1) - (v 0 + v 1)) / 2) := by
      rw [hy', ← h16]; ring
    have hres := ratio_mem_X2_of_bounds hr hwu.2 (zpow_pos (by norm_num : (0 : ℚ) < 16) n)
    rw [← hx_eq, ← hy_eq, abs_neg, neg_ne_zero] at hres; exact hres
  · have hr : 4 ≤ (4 : ℚ) ^ n := zpow_ge_base_of_pos (by norm_num) hn_pos
    have h16 : (4 : ℚ) ^ n * (4 : ℚ) ^ n = (16 : ℚ) ^ n := by rw [← mul_zpow]; norm_num
    have hx_eq : ((matB ^ n) • v) 0 =
        (4 : ℚ) ^ n * (((4 : ℚ) ^ n * (v 0 + v 1) + (v 0 - v 1)) / 2) := by
      rw [hx', ← h16]; ring
    have hy_eq : ((matB ^ n) • v) 1 =
        (4 : ℚ) ^ n * (((4 : ℚ) ^ n * (v 0 + v 1) - (v 0 - v 1)) / 2) := by
      rw [hy', ← h16]; ring
    have hres := ratio_mem_X2_of_bounds hr hwu.1 (zpow_pos (by norm_num : (0 : ℚ) < 4) n)
    rw [← hx_eq, ← hy_eq] at hres; exact hres

/-- `FreeGroup.lift ![matA, matB]` is injective: $M_{\mathtt{a}}$ and $M_{\mathtt{b}}$ generate
a free group of rank $2$ in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem injective_freeGroupLift_matAB : Function.Injective (FreeGroup.lift ![matA, matB]) := by
  let Γ₁ := Subgroup.zpowers matA; let Γ₂ := Subgroup.zpowers matB
  have hA1 : ∀ n : ℤ, matA ^ n = 1 → n = 0 := fun n ↦ (zpow_eq_one_iff_of_one_lt_det matA
    (by norm_num [Matrix.GeneralLinearGroup.det, Matrix.det_fin_two]) n).mp
  have hB1 : ∀ n : ℤ, matB ^ n = 1 → n = 0 := fun n ↦ (zpow_eq_one_iff_of_one_lt_det matB
    (by norm_num [Matrix.GeneralLinearGroup.det, Matrix.det_fin_two]) n).mp
  have hinf : ∀ g : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      (∀ n : ℤ, g ^ n = 1 → n = 0) → Infinite (Subgroup.zpowers g) := fun g hg ↦
    Infinite.of_injective (fun n : ℤ ↦ (⟨g ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩))
      fun n m h ↦ sub_eq_zero.mp (hg (n - m) (by
        have hv : g ^ n = g ^ m := congrArg Subtype.val h; rw [zpow_sub, hv, mul_inv_cancel]))
  have hΓ₁_inf : Infinite Γ₁ := hinf matA hA1
  let X₁ : Set (Fin 2 → ℚ) := {v | inX1 v}; let X₂ : Set (Fin 2 → ℚ) := {v | inX2 v}
  have hX₂_not_sub : ¬ X₂ ⊆ X₁ := fun hsub ↦ by
    have hmem : (![1, 1] : Fin 2 → ℚ) ∈ X₁ := hsub (by norm_num [X₂, inX2])
    norm_num [X₁, inX1] at hmem
  have hpp_inj := (lem_pingPong Γ₁ Γ₂ (by rw [ENat.card_eq_top_of_infinite]; exact le_top)
    X₁ X₂ hX₂_not_sub
    (by rintro γ hγ hne w ⟨v, hv, rfl⟩; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
        exact matA_zpow_smul_mem_X1 n (fun h0 ↦ hne (by simp [h0])) v hv)
    (by rintro γ hγ hne w ⟨v, hv, rfl⟩; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
        exact matB_zpow_smul_mem_X2 n (fun h0 ↦ hne (by simp [h0])) v hv)).1
  let eA := zpowersEquivFreeGroupUnit matA hA1; let eB := zpowersEquivFreeGroupUnit matB hB1
  have heA_self : eA ⟨matA, Subgroup.mem_zpowers matA⟩ = FreeGroup.of () := eA.symm.injective (by
    rw [eA.symm_apply_apply]; exact (FreeGroup.lift_apply_of (f := fun _ : Unit ↦
      (⟨matA, Subgroup.mem_zpowers matA⟩ : Γ₁)) (x := ())).symm)
  have heB_self : eB ⟨matB, Subgroup.mem_zpowers matB⟩ = FreeGroup.of () := eB.symm.injective (by
    rw [eB.symm_apply_apply]; exact (FreeGroup.lift_apply_of (f := fun _ : Unit ↦
      (⟨matB, Subgroup.mem_zpowers matB⟩ : Γ₂)) (x := ())).symm)
  let eCoprod : Monoid.Coprod Γ₁ Γ₂ ≃* FreeGroup (Fin 2) :=
    MonoidHom.toMulEquiv
      (Monoid.Coprod.lift ((FreeGroup.map (fun _ : Unit ↦ (0 : Fin 2))).comp eA.toMonoidHom)
        ((FreeGroup.map (fun _ : Unit ↦ (1 : Fin 2))).comp eB.toMonoidHom))
      (FreeGroup.lift ![Monoid.Coprod.inl ⟨matA, Subgroup.mem_zpowers matA⟩,
        Monoid.Coprod.inr ⟨matB, Subgroup.mem_zpowers matB⟩])
      (Monoid.Coprod.hom_ext
        (by ext x; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
            rw [show x = ⟨matA, Subgroup.mem_zpowers matA⟩ ^ n from Subtype.ext hn.symm]
            simp [heA_self])
        (by ext x; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
            rw [show x = ⟨matB, Subgroup.mem_zpowers matB⟩ ^ n from Subtype.ext hn.symm]
            simp [heB_self]))
      (by refine FreeGroup.ext_hom _ _ fun i ↦ ?_; fin_cases i <;> simp [heA_self, heB_self])
  rw [show FreeGroup.lift ![matA, matB] =
      (Monoid.Coprod.lift Γ₁.subtype Γ₂.subtype).comp eCoprod.symm.toMonoidHom from
    FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp [eCoprod]]
  exact hpp_inj.comp eCoprod.symm.injective

/-- The matrices $M_{\mathtt{a}}$ and $M_{\mathtt{b}}$ generate a subgroup of
$\mathrm{GL}_2(\mathbb{Q})$ isomorphic to the free group $F_2$ on two generators. -/
theorem prop_freeSubgroup :
    Nonempty
      (↥(Subgroup.closure ({matA, matB} : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ))) ≃*
        FreeGroup (Fin 2)) := by
  have hrange : (FreeGroup.lift ![matA, matB]).range =
      Subgroup.closure ({matA, matB} : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) := by
    rw [FreeGroup.range_lift_eq_closure]; congr 1; ext x; simp [or_comm]
  exact ⟨(MulEquiv.ofBijective ((FreeGroup.lift ![matA, matB]).codRestrict _ fun x ↦ by
    rw [← hrange]; exact ⟨x, rfl⟩)
    ⟨fun a b h ↦ injective_freeGroupLift_matAB (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
      rw [← hrange, MonoidHom.mem_range] at hg; obtain ⟨x, rfl⟩ := hg; exact ⟨x, rfl⟩⟩).symm⟩

end FreeSubgroup

/-! ### 5. Exponential lower bound on the number of code-based $[3,1]$-avoider sizes -/

section ExponentialManySizes

private def opToFin2 : CodeOp → Fin 2
  | CodeOp.a => 0 | CodeOp.b => 1

private lemma opToFin2_inj : Function.Injective opToFin2 := fun x y h ↦ by
  cases x <;> cases y <;> simp_all [opToFin2]

private lemma wordMatrixInt_toGL (w : List CodeOp) :
    ((FreeGroup.lift ![matA, matB] (FreeGroup.mk (w.map fun op ↦ (opToFin2 op, true))) :
      Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (wordMatrixInt w).map (Int.cast : ℤ → ℚ) := by
  induction w with
  | nil => change ((1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ).map _; ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons op w ih =>
    have hsplit : FreeGroup.mk ((op :: w).map fun x ↦ (opToFin2 x, true)) =
        FreeGroup.of (opToFin2 op) * FreeGroup.mk (w.map fun x ↦ (opToFin2 x, true)) := rfl
    rw [hsplit, map_mul, FreeGroup.lift_apply_of, Matrix.GeneralLinearGroup.coe_mul, ih]
    cases op <;> [change (matA : Matrix (Fin 2) (Fin 2) ℚ) * _ = _;
      change (matB : Matrix (Fin 2) (Fin 2) ℚ) * _ = _] <;>
    · simp only [matA_val, matB_val, wordMatrixInt_cons_a, wordMatrixInt_cons_b]
      ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num

private lemma freeGroup_mk_true_inj {α : Type*} :
    Function.Injective (fun L : List α ↦ FreeGroup.mk (L.map fun a ↦ (a, true))) := by
  have hno_step : ∀ {L : List α} {M : List (α × Bool)},
      ¬ FreeGroup.Red.Step (L.map fun a ↦ (a, true)) M := fun {L M} hstep ↦ by
    generalize hW : L.map (fun a ↦ (a, true)) = W at hstep
    cases hstep with
    | @not s e x b =>
      have hmem : (x, false) ∈ s ++ (x, b) :: (x, !b) :: e := by cases b <;> simp
      rw [← hW] at hmem; obtain ⟨_, _, hpair⟩ := List.mem_map.mp hmem
      exact Bool.noConfusion (congrArg Prod.snd hpair)
  have hred_eq : ∀ {W M : List (α × Bool)},
      FreeGroup.Red W M → (∀ L : List α, L.map (fun a ↦ (a, true)) = W → W = M) := fun hred ↦ by
    induction hred using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _; rfl
    | head hstep _ => intro L hW; subst hW; exact absurd hstep hno_step
  intro L₁ L₂ heq; obtain ⟨M, hM₁, hM₂⟩ := FreeGroup.Red.exact.mp heq
  exact List.map_injective_iff.mpr (fun _ _ h ↦ (Prod.mk.inj h).1)
    ((hred_eq hM₁ L₁ rfl).trans (hred_eq hM₂ L₂ rfl).symm)

/-- Injectivity of $w \mapsto M_w$: distinct words over $\{\mathtt{a}, \mathtt{b}\}$ yield
distinct integer matrices. -/
theorem injective_wordMatrixInt : Function.Injective wordMatrixInt := by
  intro w₁ w₂ h
  have hGL : FreeGroup.lift ![matA, matB] (FreeGroup.mk (w₁.map fun op ↦ (opToFin2 op, true))) =
      FreeGroup.lift ![matA, matB] (FreeGroup.mk (w₂.map fun op ↦ (opToFin2 op, true))) := by
    apply Matrix.GeneralLinearGroup.ext; intro i j
    have hij := congrFun (congrFun (congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) h) i) j
    exact (congrFun (congrFun (wordMatrixInt_toGL w₁) i) j).trans
      (hij.trans (congrFun (congrFun (wordMatrixInt_toGL w₂) i) j).symm)
  exact List.map_injective_iff.mpr opToFin2_inj (freeGroup_mk_true_inj (by
    simpa only [List.map_map, Function.comp_def] using injective_freeGroupLift_matAB hGL))

private lemma matrix_eq_of_first_row_sum_det {α β γ₁ δ₁ γ₂ δ₂ D : ℤ}
    (hD : 0 < D) (hnn : 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ₁ ∧ 0 ≤ δ₁ ∧ 0 ≤ γ₂ ∧ 0 ≤ δ₂)
    (hsum : γ₁ + δ₁ = γ₂ + δ₂) (hdet₁ : α * δ₁ - β * γ₁ = D) (hdet₂ : α * δ₂ - β * γ₂ = D) :
    γ₁ = γ₂ ∧ δ₁ = δ₂ := by
  have hlin : α * (δ₁ - δ₂) = β * (γ₁ - γ₂) := by linarith
  have hadd : (α + β) * (γ₁ - γ₂) = 0 := by
    rw [show δ₁ - δ₂ = -(γ₁ - γ₂) by omega] at hlin; linarith
  have hαβ_pos : 0 < α + β := by
    by_contra hle; have h0 : α = 0 ∧ β = 0 := by omega
    rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero] at hdet₁; omega
  have hγ : γ₁ = γ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hadd).resolve_left hαβ_pos.ne')
  exact ⟨hγ, by omega⟩

private lemma balancedWords_card (r : ℕ) :
    (Finset.univ.filter (fun f : Fin r → CodeOp ↦
      (List.ofFn f).count CodeOp.a = r / 2)).card = Nat.choose r (r / 2) := by
  classical
  let e : (Fin r → CodeOp) → Finset (Fin r) := fun f ↦ Finset.univ.filter fun i ↦ f i = CodeOp.a
  have hcount : ∀ f : Fin r → CodeOp, (List.ofFn f).count CodeOp.a = (e f).card := fun f ↦ by
    rw [List.count_ofFn]
  have he_inj : Function.Injective e := fun f₁ f₂ h ↦ funext fun i ↦ by
    have hi : i ∈ e f₁ ↔ i ∈ e f₂ := by rw [h]
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h₁ : f₁ i <;> cases h₂ : f₂ i <;> simp_all
  rw [← Finset.card_image_of_injective _ he_inj, show (Finset.univ.filter (fun f : Fin r → CodeOp ↦
      (List.ofFn f).count CodeOp.a = r / 2)).image e =
      (Finset.univ : Finset (Fin r)).powersetCard (r / 2) from by
    ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ (hcount f ▸ hf), fun hs ↦
      ⟨fun i ↦ if i ∈ s then CodeOp.a else CodeOp.b,
        by rw [hcount, ← hs]; congr 1; ext i; simp [e], by ext i; simp [e]⟩⟩,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma list_ofFn_snoc {α : Type*} {r : ℕ} (f : Fin r → α) (a : α) :
    List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases hi : i < r
  · rw [dite_eq_left (by simpa using hi), List.getElem_ofFn]; simp [Fin.snoc, hi]
  · have hi_eq : i = r := by simp only [List.length_ofFn] at h1; omega
    subst hi_eq; rw [dite_eq_right (by simp)]; simp [Fin.snoc]

private lemma pigeonhole_wordMatrixInt_card (r : ℕ) :
    let V : Finset ℤ := (Finset.univ : Finset (Fin (r + 1) → CodeOp)).image
      (fun f ↦ (wordMatrixInt (List.ofFn f) *ᵥ ![1, 1]) 0)
    Nat.choose r (r / 2) ≤ V.card ^ 3 := by
  classical
  intro V
  let S : Finset (Fin r → CodeOp) :=
    Finset.univ.filter fun f ↦ (List.ofFn f).count CodeOp.a = r / 2
  let Φ : (Fin r → CodeOp) → ℤ × ℤ × ℤ := fun f ↦
    ((wordMatrixInt (CodeOp.a :: List.ofFn f) *ᵥ ![1, 1]) 0,
     (wordMatrixInt (List.ofFn f ++ [CodeOp.a]) *ᵥ ![1, 1]) 0,
     (wordMatrixInt (CodeOp.b :: List.ofFn f) *ᵥ ![1, 1]) 0)
  have hmem : ∀ f ∈ S, Φ f ∈ V ×ˢ (V ×ˢ V) := fun f _ ↦ by
    simp only [Finset.mem_product, Φ, V, Finset.mem_image]
    exact ⟨⟨Fin.cons CodeOp.a f, Finset.mem_univ _, by rw [List.ofFn_cons]⟩,
      ⟨Fin.snoc f CodeOp.a, Finset.mem_univ _, by rw [list_ofFn_snoc]⟩,
      ⟨Fin.cons CodeOp.b f, Finset.mem_univ _, by rw [List.ofFn_cons]⟩⟩
  have hinj : Set.InjOn Φ S := fun f₁ hf₁ f₂ hf₂ heq ↦ by
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun p ↦ p.2.1) heq
    have h3 := congrArg (fun p ↦ p.2.2) heq; dsimp only [Φ] at h1 h2 h3
    set M₁ := wordMatrixInt (List.ofFn f₁); set M₂ := wordMatrixInt (List.ofFn f₂)
    have hr0 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ((matAInt * M) *ᵥ ![1, 1]) 0 = 9 * (M 0 0 + M 0 1) :=
      fun M ↦ by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hs0 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ((M * matAInt) *ᵥ ![1, 1]) 0 = 9 * M 0 0 + M 0 1 :=
      fun M ↦ by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hb0 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
        ((matBInt * M) *ᵥ ![1, 1]) 0 = 10 * (M 0 0 + M 0 1) + 6 * (M 1 0 + M 1 1) :=
      fun M ↦ by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have ha : wordMatrixInt [CodeOp.a] = matAInt := Matrix.mul_one _
    rw [wordMatrixInt_cons_a, hr0, wordMatrixInt_cons_a, hr0] at h1
    rw [wordMatrixInt_append, ha, hs0, wordMatrixInt_append, ha, hs0] at h2
    rw [wordMatrixInt_cons_b, hb0, wordMatrixInt_cons_b, hb0] at h3
    have hsum0 : M₁ 0 0 + M₁ 0 1 = M₂ 0 0 + M₂ 0 1 := by linarith
    have hlin0 : 9 * M₁ 0 0 + M₁ 0 1 = 9 * M₂ 0 0 + M₂ 0 1 := h2
    have hM00 : M₁ 0 0 = M₂ 0 0 := by omega
    have hM01 : M₁ 0 1 = M₂ 0 1 := by omega
    have hM1sum : M₁ 1 0 + M₁ 1 1 = M₂ 1 0 + M₂ 1 1 := by linarith
    have hcb : ∀ f : Fin r → CodeOp, (List.ofFn f).count CodeOp.a = r / 2 →
        (List.ofFn f).count CodeOp.b = r - r / 2 := fun f hf ↦ by
      have htot : ∀ l : List CodeOp, l.count CodeOp.a + l.count CodeOp.b = l.length := fun l ↦ by
        induction l with | nil => simp | cons op tl ih => cases op <;> simp <;> omega
      have := htot (List.ofFn f); rw [List.length_ofFn, hf] at this; omega
    have hdet₁ : M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 = 9 ^ (r / 2) * 64 ^ (r - r / 2) := by
      rw [← Matrix.det_fin_two, det_wordMatrixInt, hf₁, hcb f₁ hf₁]
    have hdet₂ : M₁ 0 0 * M₂ 1 1 - M₁ 0 1 * M₂ 1 0 = 9 ^ (r / 2) * 64 ^ (r - r / 2) := by
      rw [hM00, hM01, ← Matrix.det_fin_two, det_wordMatrixInt, hf₂, hcb f₂ hf₂]
    obtain ⟨h10, h11⟩ := matrix_eq_of_first_row_sum_det (by positivity)
      ⟨wordMatrixInt_nonneg _ 0 0, wordMatrixInt_nonneg _ 0 1, wordMatrixInt_nonneg _ 1 0,
       wordMatrixInt_nonneg _ 1 1, wordMatrixInt_nonneg _ 1 0, wordMatrixInt_nonneg _ 1 1⟩
      hM1sum hdet₁ hdet₂
    exact List.ofFn_injective (injective_wordMatrixInt
      (by ext i j; fin_cases i <;> fin_cases j <;> assumption))
  calc Nat.choose r (r / 2) = S.card := (balancedWords_card r).symm
    _ ≤ (V ×ˢ (V ×ˢ V)).card := Finset.card_le_card_of_injOn Φ hmem hinj
    _ = V.card ^ 3 := by simp [Finset.card_product]; ring

/-- Linear embedding $\mathbb{F}_2^L \to \mathbb{F}_2^{L+1}$ appending one zero coordinate. -/
def appendZero1Lin {L : ℕ} : (Fin L → ZMod 2) →ₗ[ZMod 2] (Fin (L + 1) → ZMod 2) where
  toFun v i := if h : i.1 < L then v ⟨i.1, h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : i.1 < L <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i.1 < L <;> simp [h]

/-- Coordinate evaluation of `appendZero1Lin`. -/
@[simp, grind =]
theorem appendZero1Lin_apply {L : ℕ} (v : Fin L → ZMod 2) (i : Fin (L + 1)) :
    appendZero1Lin v i = if h : i.1 < L then v ⟨i.1, h⟩ else 0 := (rfl)

/-- `appendZero1Lin` is injective. -/
theorem injective_appendZero1Lin {L : ℕ} : Function.Injective (appendZero1Lin (L := L)) := by
  intro v w h; ext j; simpa [j.2] using congrFun h ⟨j.1, by omega⟩

/-- Code transformation appending one $0$ coordinate to every codeword of $C \le \mathbb{F}_2^L$.
-/
def appendZero1 {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    Submodule (ZMod 2) (Fin (L + 1) → ZMod 2) := C.map appendZero1Lin

/-- Definitional formula for `appendZero1`. -/
theorem appendZero1_def {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2)) :
    appendZero1 C = C.map appendZero1Lin := (rfl)

/-- Membership in `appendZero1 C` via existence of a preimage codeword. -/
theorem mem_appendZero1_iff_exists {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2))
    (v : Fin (L + 1) → ZMod 2) :
    v ∈ appendZero1 C ↔ ∃ c ∈ C, appendZero1Lin c = v := Submodule.mem_map

/-- Membership in `appendZero1 C` via prefix restriction and vanishing last coordinate. -/
@[simp, grind =]
theorem mem_appendZero1_iff {L : ℕ} (C : Submodule (ZMod 2) (Fin L → ZMod 2))
    (v : Fin (L + 1) → ZMod 2) :
    v ∈ appendZero1 C ↔ (fun j : Fin L ↦ v ⟨j.1, by omega⟩) ∈ C ∧ v ⟨L, by omega⟩ = 0 := by
  rw [mem_appendZero1_iff_exists]
  refine ⟨fun ⟨c, hc, hcv⟩ ↦ by subst hcv; exact ⟨by simpa [Fin.eta] using hc, by simp⟩,
    fun ⟨hc, hL⟩ ↦ ⟨fun j : Fin L ↦ v ⟨j.1, by omega⟩, hc, funext fun i ↦ ?_⟩⟩
  by_cases h : i.1 < L
  · simp [h]
  · simp [(Fin.ext (by omega : i.1 = L) : i = ⟨L, by omega⟩), hL]

/-- Weight enumerator of `appendZero1 C`: $W_{\mathrm{appendZero1}(C)}(x, y) = y W_C(x, y)$. -/
theorem weightEnumeratorEval_appendZero1 {L : ℕ} {R : Type*} [CommSemiring R]
    (C : Submodule (ZMod 2) (Fin L → ZMod 2)) (x y : R) :
    weightEnumeratorEval (appendZero1 C : Set (Fin (L + 1) → ZMod 2)) x y =
      y * weightEnumeratorEval (C : Set (Fin L → ZMod 2)) x y := by
  classical
  have hnorm : ∀ c : Fin L → ZMod 2, hammingNorm (appendZero1Lin c) = hammingNorm c := fun c ↦ by
    rw [hammingNorm_eq_sum_ite, Fin.sum_univ_castSucc, hammingNorm_eq_sum_ite,
      show (∑ j : Fin L, if appendZero1Lin c j.castSucc ≠ 0 then 1 else 0) =
        ∑ j : Fin L, if c j ≠ 0 then 1 else 0 from
          Finset.sum_congr rfl fun j _ ↦ by simp [j.2]]
    simp
  have himg : (appendZero1 C : Set (Fin (L + 1) → ZMod 2)).toFinite.toFinset =
      (C : Set (Fin L → ZMod 2)).toFinite.toFinset.image appendZero1Lin := by
    ext v; simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_image,
      mem_appendZero1_iff_exists]
  rw [weightEnumeratorEval_eq_sum, weightEnumeratorEval_eq_sum, Finset.mul_sum, himg,
    Finset.sum_image (fun c₁ _ c₂ _ h ↦ injective_appendZero1Lin h)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hle : hammingNorm c ≤ L := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := c))
  rw [hnorm, show L + 1 - hammingNorm c = (L - hammingNorm c) + 1 by omega, pow_succ]; ring

/-- Elementary central binomial lower bound: for every $n \ge 4$,
$\binom{\lfloor (n-4)/4\rfloor}{\lfloor (n-4)/8\rfloor}^{1/3} \ge \frac{2^{-1/2} \cdot 2^{n/12}}
{\sqrt{n}}$. -/
theorem central_binom_lower {n : ℕ} (hn : 4 ≤ n) :
    ((Nat.choose ((n - 4) / 4) ((n - 4) / 8) : ℝ) ^ ((1 : ℝ) / 3)) ≥
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 12) / Real.sqrt (n : ℝ) := by
  set s : ℕ := (n - 4) / 4
  have hsum_bin : (2 : ℕ) ^ s ≤ (s + 1) * Nat.choose s (s / 2) := by
    simpa [smul_eq_mul] using (Nat.sum_range_choose s).symm.trans_le
      (Finset.sum_le_sum fun m _ ↦ Nat.choose_le_middle m s)
  have hbin_real : (2 : ℝ) ^ s / (s + 1 : ℝ) ≤ (Nat.choose s (s / 2) : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast hsum_bin
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_ge : (n : ℝ) / 4 - 7 / 4 ≤ (s : ℝ) := by
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((4 * s + 8 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [s]; omega)
    push_cast at hcast; linarith
  have hs1_le : (s : ℝ) + 1 ≤ (n : ℝ) / 4 := by
    have hr : (4 : ℝ) * ((s : ℝ) + 1) ≤ (n : ℝ) :=
      by exact_mod_cast (by dsimp only [s]; omega : 4 * (s + 1) ≤ n)
    linarith
  have hcube : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 12) / Real.sqrt (n : ℝ)) ^ (3 : ℝ) ≤
      (2 : ℝ) ^ (s : ℝ) / (s + 1 : ℝ) := by
    rw [show (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 12) =
        (2 : ℝ) ^ ((n : ℝ) / 12 - 1 / 2) from by rw [← Real.rpow_add (by norm_num)]; ring_nf,
      show ((2 : ℝ) ^ ((n : ℝ) / 12 - 1 / 2) / Real.sqrt (n : ℝ)) ^ (3 : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) / 4 - 3 / 2) / (n : ℝ) ^ (3 / 2 : ℝ) from by
          rw [Real.div_rpow (Real.rpow_pos_of_pos (by norm_num) _).le (Real.sqrt_nonneg _),
            ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; ring_nf,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by positivity)]
    have h2_le : (2 : ℝ) ^ ((n : ℝ) / 4 - 3 / 2) ≤ (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsqrt3 : ((n : ℝ) / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hle2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
        rw [Real.rpow_one] at hle2; linarith
      calc ((n : ℝ) / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) / 4) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          by gcongr
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]; ring
        _ = (n : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    calc (2 : ℝ) ^ ((n : ℝ) / 4 - 3 / 2) * ((s : ℝ) + 1)
        ≤ (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) / 4) := by gcongr
      _ = (2 : ℝ) ^ (s : ℝ) * (((n : ℝ) / 4) * (2 : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr
  rw [ge_iff_le, ← show s / 2 = (n - 4) / 8 from by dsimp only [s]; omega,
    show (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 12) / Real.sqrt (n : ℝ) =
      (((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 12) / Real.sqrt (n : ℝ)) ^ (3 : ℝ)) ^
        ((1 : ℝ) / 3) from by rw [← Real.rpow_mul (by positivity)]; norm_num]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [Real.rpow_natCast] at hcube; exact hcube.trans hbin_real

private lemma weightEnumeratorEval_one_three_le {ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) :
    weightEnumeratorEval C (1 : ℕ) 3 ≤ 2 ^ (2 * ℓ) := by
  classical
  rw [weightEnumeratorEval_eq_sum]
  refine (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)).trans_eq ?_
  have heq : ∀ c : Fin ℓ → ZMod 2,
      (1 : ℕ) ^ hammingNorm c * 3 ^ (ℓ - hammingNorm c) =
        ∏ i : Fin ℓ, if c i = 0 then 3 else 1 := fun c ↦ by
    have hp := TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm c 3 1
    rw [Fintype.card_fin] at hp; rw [hp, mul_comm]
  simp_rw [heq, ← Fintype.prod_sum (fun (_ : Fin ℓ) (z : ZMod 2) ↦ if z = 0 then (3 : ℕ) else 1),
    show ∑ z : ZMod 2, (if z = 0 then (3 : ℕ) else 1) = 4 by decide,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm]

private lemma weightEnumeratorEval_cast {a b : ℕ} (h : a = b)
    (C : Submodule (ZMod 2) (Fin a → ZMod 2)) (x y : ℕ) :
    weightEnumeratorEval ((h ▸ C : Submodule (ZMod 2) (Fin b → ZMod 2)) : Set (Fin b → ZMod 2))
        x y = weightEnumeratorEval (C : Set (Fin a → ZMod 2)) x y := by subst h; rfl

private lemma applyWord_bot_eval_eq_wordMatrixInt (w : List CodeOp) :
    ((weightEnumeratorEval (applyWord w (⊥ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) :
        Set (Fin (0 + 2 * w.length) → ZMod 2)) (1 : ℕ) 3 : ℕ) : ℤ) =
      (wordMatrixInt w *ᵥ ![1, 1]) 0 := by
  have h0 := congrFun (weightVec_applyWord w (⊥ : Submodule (ZMod 2) (Fin 0 → ZMod 2))) 0
  rw [weightVec_bot_zero, weightVec_apply_zero] at h0
  rw [← h0, weightEnumeratorEval_def, weightEnumeratorEval_def]; simp

/-- Exponential lower bound on the number of different sizes of code-based $[3, 1]$-avoiders in
$\mathbb{F}_2^n$ for even $n \ge 4$:
$\lvert\mathrm{codeBasedSizes}(n, 3)\rvert \ge
\binom{\lfloor(n-4)/4\rfloor}{\lfloor(n-4)/8\rfloor}^{1/3} \ge c \cdot 2^{n/12}/\sqrt{n}$
for an absolute constant $c > 0$. -/
theorem thm_expmany :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n → Even n →
      ((Nat.choose ((n - 4) / 4) ((n - 4) / 8) : ℝ) ^ ((1 : ℝ) / 3)) ≤
        ((codeBasedSizes n 3).ncard : ℝ) ∧
      c * (2 : ℝ) ^ ((n : ℝ) / 12) / Real.sqrt (n : ℝ) ≤
        ((Nat.choose ((n - 4) / 4) ((n - 4) / 8) : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨(2 : ℝ) ^ (-(1 / 2 : ℝ)), Real.rpow_pos_of_pos (by norm_num) _, fun n hn4 heven ↦ ?_⟩
  refine ⟨?_, central_binom_lower hn4⟩
  rcases heven with ⟨ℓ, hℓ_eq⟩
  let r : ℕ := (n - 4) / 4; let C₀ : Submodule (ZMod 2) (Fin 0 → ZMod 2) := ⊥
  let V : Finset ℤ := (Finset.univ : Finset (Fin (r + 1) → CodeOp)).image
    (fun f ↦ (wordMatrixInt (List.ofFn f) *ᵥ ![1, 1]) 0)
  have hS_fin : (codeBasedSizes n 3).Finite := (Set.finite_Iic (2 ^ n)).subset fun m hm ↦ by
    rcases (mem_codeBasedSizes_iff n 3 m).mp hm with ⟨ℓ', C', _, hℓ'n, rfl⟩
    rw [Set.mem_Iic, ← hℓ'n]
    simpa [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Fintype.card_fin] using Set.ncard_le_ncard
      (Set.subset_univ (codeBasedAvoider (k := 3) (C' : Set (Fin ℓ' → ZMod 2)))) (Set.toFinite _)
  have hV_le : V.card ≤ (codeBasedSizes n 3).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hS_fin]
    have hinj_aux : ∀ (M : ℕ), 0 < M → (∀ f : Fin (r + 1) → CodeOp,
        M * weightEnumeratorEval (applyWord (List.ofFn f) C₀ :
          Set (Fin (0 + 2 * (List.ofFn f).length) → ZMod 2)) (1 : ℕ) 3 ≤ 2 ^ n) →
        Set.InjOn (fun v : ℤ ↦ 2 ^ n - M * v.toNat) V := fun M hM_pos hM v₁ hv₁ v₂ hv₂ heq ↦ by
      rcases Finset.mem_image.mp hv₁ with ⟨f₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨f₂, _, rfl⟩
      have hw₁ := applyWord_bot_eval_eq_wordMatrixInt (List.ofFn f₁)
      have hw₂ := applyWord_bot_eval_eq_wordMatrixInt (List.ofFn f₂)
      have h1 := hM f₁; have h2 := hM f₂; dsimp only [C₀] at h1 h2
      dsimp only at heq; rw [← hw₁, ← hw₂] at heq ⊢; simp only [Int.toNat_natCast] at heq
      exact congrArg Nat.cast (mul_left_cancel₀ hM_pos.ne' (by omega))
    have hbound : ∀ f : Fin (r + 1) → CodeOp, weightEnumeratorEval (applyWord (List.ofFn f) C₀ :
        Set (Fin (0 + 2 * (List.ofFn f).length) → ZMod 2)) (1 : ℕ) 3 ≤ 2 ^ (2 * (2 * (r + 1))) :=
      fun f ↦ (weightEnumeratorEval_one_three_le _).trans_eq (by simp)
    rcases Nat.even_or_odd ℓ with ⟨n', hn'⟩ | ⟨n', hn'⟩
    · have hr1_eq : r + 1 = n' := by dsimp only [r]; omega
      refine Finset.card_le_card_of_injOn (fun v : ℤ ↦ 2 ^ n - 1 * v.toNat) (fun v hv ↦ ?_)
        (hinj_aux 1 (by decide) fun f ↦ (one_mul _).trans_le ((hbound f).trans
          (Nat.pow_le_pow_right (by decide) (by omega))))
      rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      rw [Finset.mem_coe, hS_fin.mem_toFinset, mem_codeBasedSizes_iff]
      have hlen : 0 + 2 * (List.ofFn f).length = ℓ := by simp [hn', ← hr1_eq]; omega
      refine ⟨ℓ, hlen ▸ applyWord (List.ofFn f) C₀, by omega, by omega, ?_⟩
      rw [ncard_codeBasedAvoider (k := 3), weightEnumeratorEval_cast hlen]
      change _ = 2 ^ n - 1 * _
      rw [show ℓ * (3 - 1) = n by omega, show (2 ^ (3 - 1) - 1 : ℕ) = 3 by decide,
        ← applyWord_bot_eval_eq_wordMatrixInt (List.ofFn f), Int.toNat_natCast, one_mul]
    · have hr1_eq : r + 1 = n' := by dsimp only [r]; omega
      refine Finset.card_le_card_of_injOn (fun v : ℤ ↦ 2 ^ n - 3 * v.toNat) (fun v hv ↦ ?_)
        (hinj_aux 3 (by decide) fun f ↦ by
          have hb := hbound f
          have h4 : 4 * 2 ^ (2 * (2 * (r + 1))) ≤ 2 ^ n := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      rw [Finset.mem_coe, hS_fin.mem_toFinset, mem_codeBasedSizes_iff]
      have hlen : 0 + 2 * (List.ofFn f).length = 2 * n' := by simp [← hr1_eq]
      have hlen1 : 2 * n' + 1 = ℓ := by omega
      refine ⟨ℓ, hlen1 ▸ appendZero1 (hlen ▸ applyWord (List.ofFn f) C₀), by omega, by omega, ?_⟩
      rw [ncard_codeBasedAvoider (k := 3), weightEnumeratorEval_cast hlen1,
        weightEnumeratorEval_appendZero1, weightEnumeratorEval_cast hlen]
      change _ = 2 ^ n - 3 * _
      rw [show ℓ * (3 - 1) = n by omega, show (2 ^ (3 - 1) - 1 : ℕ) = 3 by decide,
        ← applyWord_bot_eval_eq_wordMatrixInt (List.ofFn f), Int.toNat_natCast]
  have hcard_cube : (Nat.choose r (r / 2) : ℝ) ≤ ((codeBasedSizes n 3).ncard : ℝ) ^ (3 : ℝ) := by
    exact_mod_cast (pigeonhole_wordMatrixInt_card r).trans (Nat.pow_le_pow_left hV_le 3)
  rw [← show r / 2 = (n - 4) / 8 by dsimp only [r]; omega]
  calc (Nat.choose r (r / 2) : ℝ) ^ ((1 : ℝ) / 3)
      ≤ (((codeBasedSizes n 3).ncard : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_cube (by positivity)
    _ = ((codeBasedSizes n 3).ncard : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

end ExponentialManySizes

/-! ### 6. Non-vacuity witness in $\mathrm{AG}(8, 2)$ -/

section NonVacuity

/-- Non-vacuity witness for the iterative construction at $n = 8$ ($r = 2$): applying the words
`[CodeOp.a, CodeOp.b]` and `[CodeOp.b, CodeOp.a]` to $C_0 = \perp \le \mathbb{F}_2^0$ produces
two $[3,1]$-avoiders in $\mathbb{F}_2^8$ of distinct cardinalities $256 - 144 = 112$ and
$256 - 96 = 160$. -/
theorem nonvacuity_two_avoiders_8 :
    let C₀ : Submodule (ZMod 2) (Fin 0 → ZMod 2) := ⊥
    let C₁ := applyWord [CodeOp.a, CodeOp.b] C₀
    let C₂ := applyWord [CodeOp.b, CodeOp.a] C₀
    let S₁ := codeBasedAvoider (k := 3) (C₁ : Set (Fin 4 → ZMod 2))
    let S₂ := codeBasedAvoider (k := 3) (C₂ : Set (Fin 4 → ZMod 2))
    IsKTAvoider 3 1 S₁ ∧ IsKTAvoider 3 1 S₂ ∧ S₁.ncard = 112 ∧ S₂.ncard = 160 ∧
      S₁.ncard ≠ S₂.ncard := by
  classical
  intro C₀ C₁ C₂ S₁ S₂
  have h1 := isKTAvoider_and_ncard_codeBasedAvoider (k := 3) (ℓ := 4) (by omega) (by omega) C₁
  have h2 := isKTAvoider_and_ncard_codeBasedAvoider (k := 3) (ℓ := 4) (by omega) (by omega) C₂
  have he : ∀ (w : List CodeOp) (m : ℕ), (wordMatrixInt w *ᵥ ![1, 1]) 0 = m →
      weightEnumeratorEval (applyWord w C₀ : Set (Fin (0 + 2 * w.length) → ZMod 2)) (1 : ℕ) 3 =
        m := fun w m hm ↦ by
    dsimp only [C₀]; exact Nat.cast_injective ((applyWord_bot_eval_eq_wordMatrixInt w).trans hm)
  have he1 := he [CodeOp.a, CodeOp.b] 144 (by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two])
  have he2 := he [CodeOp.b, CodeOp.a] 96 (by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two])
  dsimp only [C₁, C₂] at h1 h2; dsimp only [S₁, S₂, C₁, C₂]
  refine ⟨h1.1, h2.1, ?_, ?_, ?_⟩ <;>
    simp only [h1.2, h2.2, show (2 ^ (3 - 1) - 1 : ℕ) = 3 by decide, he1, he2] <;> decide

end NonVacuity

end

end Papers.arxiv_2505_24072
