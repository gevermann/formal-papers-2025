module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.GroupoidBackground
public import Papers.arxiv_2511_05454.ProjectiveStabilizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Background Examples 1 and 2 from Section 2

Formalization of Examples 1 and 2 of Section 2 in Kettinger (arXiv:2511.05454) under standard
Lean axioms:

* **Example 1** (`ex1ParamLine`, `ex1LineSet`): the four lines $a, b, c, d \subset \mathbb{P}^3_K$
  ($\mathrm{char}(K) \neq 2$) lie on the smooth quadric $x w - y z = 0$, are pairwise skew, meet
  a common family of transversals `ex1Transversal`, and induce trivial vertex groups in both
  $(\mathcal{L}, \Pi)$ and $(\mathcal{L}, \Pi^*)$.
* **Example 2** (`ex2TargetMatrix`, `ex2_signatureMatrix_eq`): explicit $2 \times 2$ composition
  matrix for $\pi(c, d, a) \circ \pi(a, b, c)$, together with the sharp finite-order
  characterization in $\mathrm{PGL}(2, K)$ and $\mathrm{PGL}(2, \mathbb{C})$ (requiring
  diagonalizability when eigenvalues coincide).
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### Example 1: Four Skew Lines on the Quadric $xw - yz = 0$ -/

section Example1

private def ex1MatZ : Fin 4 → Fin 2 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 1, 0], ![0, 1, 0, 1]],
    ![![-1, 0, 1, 0], ![0, -1, 0, 1]]]

private lemma linearIndependent_ex1MatZ (K : Type*) [Field K] (i : Fin 4) :
    LinearIndependent K ![fun k ↦ (ex1MatZ i 0 k : K), fun k ↦ (ex1MatZ i 1 k : K)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  fin_cases i <;> fin_cases m
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 0
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 1
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 2
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 3
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 0
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 1
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 2
  · simpa [ex1MatZ, Fin.sum_univ_two] using congrFun hc 3

/-- The four parametrized lines `a, b, c, d` of Section 2, Example 1 over any field `K`. -/
def ex1ParamLine (K : Type*) [Field K] (i : Fin 4) : ParamLine K where
  p₀ k := (ex1MatZ i 0 k : K)
  p₁ k := (ex1MatZ i 1 k : K)
  linIndep := linearIndependent_ex1MatZ K i

/-- Explicit coordinates of `(ex1ParamLine K i).p₀` for `i = 0, 1, 2, 3`. -/
@[simp] theorem ex1ParamLine_p₀_val (K : Type*) [Field K] :
    (ex1ParamLine K 0).p₀ = ![1, 0, 0, 0] ∧ (ex1ParamLine K 1).p₀ = ![0, 0, 1, 0] ∧
      (ex1ParamLine K 2).p₀ = ![1, 0, 1, 0] ∧ (ex1ParamLine K 3).p₀ = ![-1, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp [ex1ParamLine, ex1MatZ]

/-- Explicit coordinates of `(ex1ParamLine K i).p₁` for `i = 0, 1, 2, 3`. -/
@[simp] theorem ex1ParamLine_p₁_val (K : Type*) [Field K] :
    (ex1ParamLine K 0).p₁ = ![0, 1, 0, 0] ∧ (ex1ParamLine K 1).p₁ = ![0, 0, 0, 1] ∧
      (ex1ParamLine K 2).p₁ = ![0, 1, 0, 1] ∧ (ex1ParamLine K 3).p₁ = ![0, -1, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp [ex1ParamLine, ex1MatZ]

/-- The `i`-th projective line of Example 1 in $\mathbb{P}^3_K$. -/
abbrev ex1Line (K : Type*) [Field K] (i : Fin 4) : ProjLine K := (ex1ParamLine K i).line

/-- The four-line configuration $\mathcal{L} = \{a, b, c, d\}$ of Example 1. -/
def ex1LineSet (K : Type*) [Field K] : Set (ProjLine K) := Set.range (ex1Line K)

/-- Membership characterization in `ex1LineSet K`. -/
@[simp] theorem mem_ex1LineSet_iff (K : Type*) [Field K] (L : ProjLine K) :
    L ∈ ex1LineSet K ↔ ∃ i : Fin 4, ex1Line K i = L := Iff.rfl

private lemma ex1_det4_eq (K : Type*) [Field K] (i j : Fin 4) :
    det4 (ex1ParamLine K i).p₀ (ex1ParamLine K i).p₁
      (ex1ParamLine K j).p₀ (ex1ParamLine K j).p₁ =
      ((det4 (ex1MatZ i 0) (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) : ℤ) : K) := by
  change det4 (Int.castRingHom K ∘ ex1MatZ i 0) (Int.castRingHom K ∘ ex1MatZ i 1)
      (Int.castRingHom K ∘ ex1MatZ j 0) (Int.castRingHom K ∘ ex1MatZ j 1) =
    Int.castRingHom K (det4 (ex1MatZ i 0) (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1))
  rw [det4_map]

private lemma ex1MatZ_det4_vals (i j : Fin 4) (hij : i ≠ j) :
    det4 (ex1MatZ i 0) (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) = 1 ∨
      det4 (ex1MatZ i 0) (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) = 4 := by
  fin_cases i <;> fin_cases j <;>
    (first | exact absurd rfl hij | (simp only [det4_eq, ex1MatZ]; norm_num))

/-- When $\mathrm{char}(K) \neq 2$, the four lines of Example 1 are pairwise skew. -/
theorem ex1Lines_pairwise_skew (K : Type*) [Field K] [NeZero (2 : K)] :
    ∀ i j : Fin 4, i ≠ j → AreSkew (ex1Line K i) (ex1Line K j) := by
  intro i j hij
  rw [areSkew_span_iff_det4_ne_zero (ex1ParamLine K i).line_submodule.symm
    (ex1ParamLine K j).line_submodule.symm, ex1_det4_eq]
  rcases ex1MatZ_det4_vals i j hij with h1 | h4
  · rw [h1, Int.cast_one]; exact one_ne_zero
  · rw [h4, show ((4 : ℤ) : K) = (2 : K) * (2 : K) by norm_num]
    exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))

/-- When $\mathrm{char}(K) \neq 2$, the indexing `ex1Line K : Fin 4 → ProjLine K` is injective. -/
theorem ex1Lines_injective (K : Type*) [Field K] [NeZero (2 : K)] :
    Function.Injective (ex1Line K) := fun i j hij ↦ by
  by_contra hne
  exact (ex1Lines_pairwise_skew K i j hne).ne hij

/-- The restricted groupoid $(\mathcal{L}, \Pi^*)$ of Example 1 is connected. -/
theorem ex1DistinctGroupoid_connected (K : Type*) [Field K] [NeZero (2 : K)] :
    IsConnectedGroupoid ↑(lineConfigDistinctSubgroupoid (ex1LineSet K)).objs := by
  rw [isConnectedGroupoid_iff]; rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  obtain ⟨i, rfl⟩ := (mem_lineConfigDistinctSubgroupoid_objs_iff (ex1LineSet K) L₁).mp hL₁
  obtain ⟨j, rfl⟩ := (mem_lineConfigDistinctSubgroupoid_objs_iff (ex1LineSet K) L₂).mp hL₂
  by_cases hij : i = j
  · subst hij; exact ⟨𝟙 _⟩
  · let m : Fin 4 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
    have him : i ≠ m := by fin_cases i <;> fin_cases j <;> decide
    have hmj : m ≠ j := by fin_cases i <;> fin_cases j <;> decide
    exact ⟨⟨lineProjHom (ex1Lines_pairwise_skew K i m him) (ex1Lines_pairwise_skew K m j hmj),
      lineProjHom_mem_lineConfigDistinctSubgroupoid (ℒ := ex1LineSet K) ⟨i, rfl⟩ ⟨m, rfl⟩
        ⟨j, rfl⟩ (ex1Lines_pairwise_skew K i m him) (ex1Lines_pairwise_skew K m j hmj)
        (fun h ↦ hij (ex1Lines_injective K h))⟩⟩

/-- The configuration groupoid $(\mathcal{L}, \Pi)$ of Example 1 is connected. -/
theorem ex1Groupoid_connected (K : Type*) [Field K] [NeZero (2 : K)] :
    IsConnectedGroupoid ↑(lineConfigSubgroupoid (ex1LineSet K)).objs := by
  rw [isConnectedGroupoid_iff]; rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  obtain ⟨i, rfl⟩ := (mem_lineConfigSubgroupoid_objs_iff (ex1LineSet K) L₁).mp hL₁
  obtain ⟨j, rfl⟩ := (mem_lineConfigSubgroupoid_objs_iff (ex1LineSet K) L₂).mp hL₂
  obtain ⟨f⟩ := isConnectedGroupoid_iff.mp (ex1DistinctGroupoid_connected K)
    ⟨ex1Line K i, (mem_lineConfigDistinctSubgroupoid_objs_iff (ex1LineSet K) _).mpr ⟨i, rfl⟩⟩
    ⟨ex1Line K j, (mem_lineConfigDistinctSubgroupoid_objs_iff (ex1LineSet K) _).mpr ⟨j, rfl⟩⟩
  exact ⟨⟨f.1, (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le (ex1LineSet K)) f.2⟩⟩

/-- Every point on any of the four lines of Example 1 lies on the smooth quadric
$x w - y z = 0$. -/
theorem ex1_mem_quadric {K : Type*} [Field K] (i : Fin 4) {v : Fin 4 → K}
    (hv : v ∈ (ex1Line K i).coe.submodule) : v 0 * v 3 - v 1 * v 2 = 0 := by
  rw [(ex1ParamLine K i).line_submodule, Submodule.mem_span_pair] at hv
  obtain ⟨α, β, rfl⟩ := hv
  fin_cases i <;> simp [ex1ParamLine, ex1MatZ] <;> ring

private lemma ex1Transversal_linIndep {K : Type*} [Field K] (u₀ u₁ : K) (hu : ![u₀, u₁] ≠ 0) :
    LinearIndependent K ![![u₀, u₁, 0, 0], ![0, 0, u₀, u₁]] := by
  have hne : u₀ ≠ 0 ∨ u₁ ≠ 0 := by
    by_contra h; push Not at h
    exact hu (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [Fintype.linearIndependent_iff]; intro c hc m
  have hc0 : c 0 * u₀ = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 0
  have hc1 : c 0 * u₁ = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 1
  have hc2 : c 1 * u₀ = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 2
  have hc3 : c 1 * u₁ = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 3
  have hc0z : c 0 = 0 := hne.elim (fun h ↦ (mul_eq_zero.mp hc0).resolve_right h)
    (fun h ↦ (mul_eq_zero.mp hc1).resolve_right h)
  have hc1z : c 1 = 0 := hne.elim (fun h ↦ (mul_eq_zero.mp hc2).resolve_right h)
    (fun h ↦ (mul_eq_zero.mp hc3).resolve_right h)
  fin_cases m <;> [exact hc0z; exact hc1z]

/-- The transversal line $\mathrm{span}((u_0, u_1, 0, 0), (0, 0, u_0, u_1))$ on the quadric
$xw - yz = 0$ passing through `[u₀ : u₁]` on all four lines of Example 1. -/
def ex1Transversal {K : Type*} [Field K] (u₀ u₁ : K) (hu : ![u₀, u₁] ≠ 0) : ParamLine K where
  p₀ := ![u₀, u₁, 0, 0]
  p₁ := ![0, 0, u₀, u₁]
  linIndep := ex1Transversal_linIndep u₀ u₁ hu

/-- Every point on `ex1Transversal u₀ u₁ hu` lies on the quadric $x w - y z = 0$. -/
theorem ex1Transversal_mem_quadric {K : Type*} [Field K] (u₀ u₁ : K) (hu : ![u₀, u₁] ≠ 0)
    {v : Fin 4 → K} (hv : v ∈ (ex1Transversal u₀ u₁ hu).line.coe.submodule) :
    v 0 * v 3 - v 1 * v 2 = 0 := by
  rw [(ex1Transversal u₀ u₁ hu).line_submodule, Submodule.mem_span_pair] at hv
  obtain ⟨α, β, rfl⟩ := hv
  simp [ex1Transversal]
  ring

/-- The transversal line `ex1Transversal u₀ u₁ hu` meets all four lines of Example 1 at the
point with homogeneous parameter `(u₀ : u₁)`. -/
theorem ex1Transversal_meets_all {K : Type*} [Field K] (u₀ u₁ : K) (hu : ![u₀, u₁] ≠ 0)
    (i : Fin 4) :
    Projectivization.map (ex1Line K i).coe.submodule.subtype (Submodule.subtype_injective _)
        ((ex1ParamLine K i).paramPoint u₀ u₁ hu) ∈
      ((ex1Transversal u₀ u₁ hu).line : Set (ℙ K (Fin 4 → K))) := by
  rw [ParamLine.paramPoint_eq_mk, Projectivization.map_mk, SetLike.mem_coe,
    ← Projectivization.mem_coe_line, ← Projectivization.Subspace.mem_submodule_iff]
  change ((ex1Line K i).coe.submodule.subtype ((ex1ParamLine K i).basisEquiv ![u₀, u₁])) ∈
    (ex1Transversal u₀ u₁ hu).line.coe.submodule
  rw [(ex1Transversal u₀ u₁ hu).line_submodule, Submodule.mem_span_pair, Submodule.coe_subtype,
    ParamLine.coe_basisEquiv_apply]
  fin_cases i
  · refine ⟨1, 0, ?_⟩; ext k; fin_cases k <;> simp [ex1Transversal]
  · refine ⟨0, 1, ?_⟩; ext k; fin_cases k <;> simp [ex1Transversal]
  · refine ⟨1, 1, ?_⟩; ext k; fin_cases k <;> simp [ex1Transversal]
  · refine ⟨-1, 1, ?_⟩; ext k; fin_cases k <;> simp [ex1Transversal]

private lemma ex1_sigMat_map (K : Type*) [Field K] (i j k : Fin 4) :
    (ex1ParamLine K i).signatureMatrix (ex1ParamLine K j) (ex1ParamLine K k) =
      (projSignatureMatrix (ex1MatZ i 0) (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1)
        (ex1MatZ k 0) (ex1MatZ k 1)).map (Int.castRingHom K) := by
  ext r s
  rw [ParamLine.signatureMatrix_def, projSignatureMatrix_def, Matrix.map_apply,
    projSignatureMatrix_def]
  fin_cases r <;> fin_cases s
  · change -det4 (Int.castRingHom K ∘ ex1MatZ i 0) (Int.castRingHom K ∘ ex1MatZ j 0)
        (Int.castRingHom K ∘ ex1MatZ j 1) (Int.castRingHom K ∘ ex1MatZ k 1) =
      Int.castRingHom K (-det4 (ex1MatZ i 0) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 1))
    rw [map_neg, det4_map]
  · change -det4 (Int.castRingHom K ∘ ex1MatZ i 1) (Int.castRingHom K ∘ ex1MatZ j 0)
        (Int.castRingHom K ∘ ex1MatZ j 1) (Int.castRingHom K ∘ ex1MatZ k 1) =
      Int.castRingHom K (-det4 (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 1))
    rw [map_neg, det4_map]
  · change det4 (Int.castRingHom K ∘ ex1MatZ i 0) (Int.castRingHom K ∘ ex1MatZ j 0)
        (Int.castRingHom K ∘ ex1MatZ j 1) (Int.castRingHom K ∘ ex1MatZ k 0) =
      Int.castRingHom K (det4 (ex1MatZ i 0) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 0))
    rw [det4_map]
  · change det4 (Int.castRingHom K ∘ ex1MatZ i 1) (Int.castRingHom K ∘ ex1MatZ j 0)
        (Int.castRingHom K ∘ ex1MatZ j 1) (Int.castRingHom K ∘ ex1MatZ k 0) =
      Int.castRingHom K (det4 (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 0))
    rw [det4_map]

private def det4Z (a b c d : Fin 4 → ℤ) : ℤ :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
    b 3 * (c 1 * d 2 - c 2 * d 1)) - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) -
    b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0)) +
  a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
    b 3 * (c 0 * d 1 - c 1 * d 0)) - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) -
    b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

private lemma det4Z_eq (a b c d : Fin 4 → ℤ) : det4Z a b c d = det4 a b c d := by
  simp only [det4Z, det4_eq]

private def projSigZ (i j k : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-det4Z (ex1MatZ i 0) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 1),
      -det4Z (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 1)],
    ![det4Z (ex1MatZ i 0) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 0),
      det4Z (ex1MatZ i 1) (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 0)]]

private lemma ex1MatZ_sig_isScalar :
    ∀ i j k : Fin 4, i ≠ j → j ≠ k →
      let M := projSignatureMatrix (ex1MatZ i 0) (ex1MatZ i 1)
        (ex1MatZ j 0) (ex1MatZ j 1) (ex1MatZ k 0) (ex1MatZ k 1)
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  have hz : ∀ i j k : Fin 4, i ≠ j → j ≠ k →
      let M := projSigZ i j k
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by decide
  intro i j k hij hjk
  simpa only [projSigZ, projSignatureMatrix_def, det4Z_eq] using hz i j k hij hjk

/-- Every triple signature matrix among `ex1ParamLine K` (`i ≠ j`, `j ≠ k`) is a nonzero scalar
multiple of the $2 \times 2$ identity matrix, so its class in $\mathrm{PGL}(2, K)$ is `1`. -/
theorem ex1_signaturePGL_eq_one {K : Type*} [Field K] [NeZero (2 : K)] {i j k : Fin 4}
    (hij : i ≠ j) (hjk : j ≠ k) :
    (ex1ParamLine K i).signaturePGL (ex1ParamLine K j) (ex1ParamLine K k)
        (ex1Lines_pairwise_skew K i j hij) (ex1Lines_pairwise_skew K j k hjk) = 1 := by
  rw [ParamLine.signaturePGL_def, ← pglOfMat_def, pglOfMat_eq_one_iff, ex1_sigMat_map]
  obtain ⟨h01, h10, hdiag⟩ := ex1MatZ_sig_isScalar i j k hij hjk
  simp only [Matrix.map_apply]
  exact ⟨by rw [h01, map_zero], by rw [h10, map_zero], by rw [hdiag]⟩

/-- Every simple projection $\pi(L_i, L_j, L_k)$ in Example 1 preserves the parameter
`paramEquiv z`. -/
theorem ex1_lineProjHom_paramEquiv {K : Type*} [Field K] [NeZero (2 : K)] [DecidableEq K]
    {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (z : OnePoint K) :
    (lineProjHom (ex1Lines_pairwise_skew K i j hij)
        (ex1Lines_pairwise_skew K j k hjk)).toEquiv ((ex1ParamLine K i).paramEquiv z) =
      (ex1ParamLine K k).paramEquiv z := by
  rw [lineProjHom_paramEquiv, ex1_signaturePGL_eq_one hij hjk, one_smul]

private def ex1TrivialSubgroupoid (K : Type*) [Field K] : Subgroupoid (ProjLine K) where
  arrows L₁ L₃ := {f : L₁ ⟶ L₃ | L₁ ∈ ex1LineSet K ∧ L₃ ∈ ex1LineSet K ∧
    ∀ (i j : Fin 4) (hi : ex1Line K i = L₁) (hj : ex1Line K j = L₃),
      homToPGL (eqToHom hi ≫ f ≫ eqToHom hj.symm) = 1}
  inv {L₁ L₃} f hf := by
    refine ⟨hf.2.1, hf.1, fun j i hj hi ↦ ?_⟩
    have heq : eqToHom hj ≫ Groupoid.inv f ≫ eqToHom hi.symm =
        CategoryTheory.inv (eqToHom hi ≫ f ≫ eqToHom hj.symm) := by
      simp [Category.assoc, Groupoid.inv_eq_inv]
    rw [heq, homToPGL_inv, hf.2.2 i j hi hj, inv_one]
  mul {L₁ L₂ L₃} f hf g hg := by
    refine ⟨hf.1, hg.2.1, fun i j hi hj ↦ ?_⟩
    obtain ⟨m, hm⟩ := (mem_ex1LineSet_iff K L₂).mp hf.2.1
    have heq : eqToHom hi ≫ (f ≫ g) ≫ eqToHom hj.symm =
        (eqToHom hi ≫ f ≫ eqToHom hm.symm) ≫ (eqToHom hm ≫ g ≫ eqToHom hj.symm) := by
      simp [Category.assoc]
    rw [heq, homToPGL_comp, hg.2.2 m j hm hj, hf.2.2 i m hi hm, mul_one]

private lemma ex1ConfigSubgroupoid_le_trivial (K : Type*) [Field K] [NeZero (2 : K)] :
    lineConfigSubgroupoid (ex1LineSet K) ≤ ex1TrivialSubgroupoid K := by
  refine lineConfigSubgroupoid_le (fun L hL ↦ ⟨hL, hL, fun i j hi hj ↦ ?_⟩) ?_
  · obtain rfl : i = j := ex1Lines_injective K (hi.trans hj.symm)
    cases hi
    simp
  · rintro L₁ L₂ L₃ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ h₁₂ h₂₃
    refine ⟨⟨i, rfl⟩, ⟨k, rfl⟩, fun i' k' hi' hk' ↦ ?_⟩
    have hii : i' = i := ex1Lines_injective K hi'
    have hkk : k' = k := ex1Lines_injective K hk'
    subst hii; subst hkk
    have hij : i' ≠ j := fun h ↦ h₁₂.ne (h ▸ rfl)
    have hjk : j ≠ k' := fun h ↦ h₂₃.ne (h ▸ rfl)
    simp [homToPGL_lineProjHom, ex1_signaturePGL_eq_one hij hjk]

/-- Every morphism in `lineConfigSubgroupoid (ex1LineSet K)` between `ex1Line K i` and
`ex1Line K j` has `homToPGL f = 1`. -/
theorem ex1_homToPGL_eq_one {K : Type*} [Field K] [NeZero (2 : K)] {i j : Fin 4}
    {f : ex1Line K i ⟶ ex1Line K j}
    (hf : f ∈ (lineConfigSubgroupoid (ex1LineSet K)).arrows (ex1Line K i) (ex1Line K j)) :
    homToPGL f = 1 := by
  have htriv := (Subgroupoid.le_iff _ _).mp (ex1ConfigSubgroupoid_le_trivial K) hf
  simpa using htriv.2.2 i j rfl rfl

private lemma ex1_hom_eq_id_of_mem {K : Type*} [Field K] [NeZero (2 : K)]
    {L : ProjLine K} {i : Fin 4} (hi : ex1Line K i = L) {f : L ⟶ L}
    (hf : f ∈ (lineConfigSubgroupoid (ex1LineSet K)).arrows L L) : f = 𝟙 L := by
  have htriv := (Subgroupoid.le_iff _ _).mp (ex1ConfigSubgroupoid_le_trivial K) hf
  have h1 := htriv.2.2 i i hi hi
  have hid := homToPGL_injective (h1.trans (homToPGL_id (ex1ParamLine K i)).symm)
  have hL : eqToHom hi.symm ≫ (eqToHom hi ≫ f ≫ eqToHom hi.symm) ≫ eqToHom hi =
      eqToHom hi.symm ≫ 𝟙 (ex1Line K i) ≫ eqToHom hi := by
    rw [hid]
  simpa [Category.assoc] using hL

/-- Every vertex group of `lineConfigSubgroupoid (ex1LineSet K)` is a `Subsingleton`. -/
theorem ex1_vertexGroup_subsingleton (K : Type*) [Field K] [NeZero (2 : K)]
    (L : ↑(lineConfigSubgroupoid (ex1LineSet K)).objs) : Subsingleton (L ⟶ L) := by
  obtain ⟨i, hi⟩ := (mem_lineConfigSubgroupoid_objs_iff (ex1LineSet K) L.1).mp L.2
  refine ⟨fun f g ↦ Subtype.ext ?_⟩
  exact (ex1_hom_eq_id_of_mem hi f.2).trans (ex1_hom_eq_id_of_mem hi g.2).symm

/-- The configuration groupoid $(\mathcal{L}, \Pi)$ of Example 1 has trivial vertex group. -/
theorem ex1_groupoid_trivial (K : Type*) [Field K] [NeZero (2 : K)] :
    HasGroupOfGroupoid ↑(lineConfigSubgroupoid (ex1LineSet K)).objs Unit := by
  rw [hasGroupOfGroupoid_iff]
  intro L
  have : Subsingleton (L ⟶ L) := ex1_vertexGroup_subsingleton K L
  exact ⟨MulEquiv.ofBijective (1 : (L ⟶ L) →* Unit)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun () ↦ ⟨1, rfl⟩⟩⟩

/-- The restricted configuration groupoid $(\mathcal{L}, \Pi^*)$ of Example 1 has trivial vertex
group. -/
theorem ex1_distinctGroupoid_trivial (K : Type*) [Field K] [NeZero (2 : K)] :
    HasGroupOfGroupoid ↑(lineConfigDistinctSubgroupoid (ex1LineSet K)).objs Unit := by
  rw [hasGroupOfGroupoid_iff]
  intro L
  obtain ⟨i, hi⟩ := (mem_lineConfigDistinctSubgroupoid_objs_iff (ex1LineSet K) L.1).mp L.2
  have : Subsingleton (L ⟶ L) := ⟨fun f g ↦ Subtype.ext <|
    (ex1_hom_eq_id_of_mem hi ((Subgroupoid.le_iff _ _).mp
      (lineConfigDistinctSubgroupoid_le _) f.2)).trans
    (ex1_hom_eq_id_of_mem hi ((Subgroupoid.le_iff _ _).mp
      (lineConfigDistinctSubgroupoid_le _) g.2)).symm⟩
  exact ⟨MulEquiv.ofBijective (1 : (L ⟶ L) →* Unit)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun () ↦ ⟨1, rfl⟩⟩⟩

end Example1

/-! ### Example 2: Signature Formula for $\pi(c, d, a) \circ \pi(a, b, c)$ and Finite Order -/

section Example2

/-- The explicit $2 \times 2$ composition matrix for $\pi(c, d, a) \circ \pi(a, b, c)$ in
Section 2, Example 2. -/
def ex2TargetMatrix {K : Type*} [Field K] (d : ParamLine K) : Matrix (Fin 2) (Fin 2) K :=
  ![![d.p₀ 3 * d.p₁ 0 - d.p₀ 3 * d.p₁ 2 - d.p₀ 0 * d.p₁ 3 + d.p₀ 2 * d.p₁ 3,
      -d.p₀ 2 * d.p₁ 0 + d.p₀ 0 * d.p₁ 2],
    ![d.p₀ 3 * d.p₁ 1 - d.p₀ 1 * d.p₁ 3,
      -d.p₀ 2 * d.p₁ 1 + d.p₀ 1 * d.p₁ 2 - d.p₀ 3 * d.p₁ 2 + d.p₀ 2 * d.p₁ 3]]

/-- Unapplied definitional equality for `ex2TargetMatrix`. -/
theorem ex2TargetMatrix_def {K : Type*} [Field K] (d : ParamLine K) :
    ex2TargetMatrix d =
      ![![d.p₀ 3 * d.p₁ 0 - d.p₀ 3 * d.p₁ 2 - d.p₀ 0 * d.p₁ 3 + d.p₀ 2 * d.p₁ 3,
          -d.p₀ 2 * d.p₁ 0 + d.p₀ 0 * d.p₁ 2],
        ![d.p₀ 3 * d.p₁ 1 - d.p₀ 1 * d.p₁ 3,
          -d.p₀ 2 * d.p₁ 1 + d.p₀ 1 * d.p₁ 2 - d.p₀ 3 * d.p₁ 2 + d.p₀ 2 * d.p₁ 3]] := by rfl

/-- Exact matrix equality `(c.signatureMatrix d a) * (a.signatureMatrix b c) = ex2TargetMatrix d`
matching Section 2, Example 2 of Kettinger (arXiv:2511.05454). -/
theorem ex2_signatureMatrix_eq {K : Type*} [Field K] (d : ParamLine K) :
    (ex1ParamLine K 2).signatureMatrix d (ex1ParamLine K 0) *
      (ex1ParamLine K 0).signatureMatrix (ex1ParamLine K 1) (ex1ParamLine K 2) =
      ex2TargetMatrix d := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [ParamLine.signatureMatrix_def, projSignatureMatrix_def, ex2TargetMatrix_def, det4_eq]
  all_goals ring

/-- Invertibility of `ex2TargetMatrix d` when `d` is skew to `c` and `a`. -/
theorem ex2TargetMatrix_det_ne_zero {K : Type*} [Field K] (d : ParamLine K)
    (h_cd : AreSkew (ex1Line K 2) d.line) (h_da : AreSkew d.line (ex1Line K 0)) :
    (ex2TargetMatrix d).det ≠ 0 := by
  rw [← ex2_signatureMatrix_eq d, Matrix.det_mul]
  have h_ab : AreSkew (ex1Line K 0) (ex1Line K 1) := by
    rw [areSkew_span_iff_det4_ne_zero (ex1ParamLine K 0).line_submodule.symm
      (ex1ParamLine K 1).line_submodule.symm, ex1_det4_eq]
    simp [det4_eq, ex1MatZ]
  have h_bc : AreSkew (ex1Line K 1) (ex1Line K 2) := by
    rw [areSkew_span_iff_det4_ne_zero (ex1ParamLine K 1).line_submodule.symm
      (ex1ParamLine K 2).line_submodule.symm, ex1_det4_eq]
    simp [det4_eq, ex1MatZ]
  exact mul_ne_zero
    ((signatureMatrix_det_ne_zero_iff (ex1ParamLine K 2) d (ex1ParamLine K 0)).mpr ⟨h_cd, h_da⟩)
    ((signatureMatrix_det_ne_zero_iff (ex1ParamLine K 0) (ex1ParamLine K 1)
      (ex1ParamLine K 2)).mpr ⟨h_ab, h_bc⟩)

/-- The $\mathrm{PGL}(2, K)$ element of $\pi(c, d, a) \circ \pi(a, b, c)$ equals
`pglOfMat (ex2TargetMatrix d)`. -/
theorem ex2_homToPGL_comp {K : Type*} [Field K] (d : ParamLine K)
    (h_ab : AreSkew (ex1Line K 0) (ex1Line K 1)) (h_bc : AreSkew (ex1Line K 1) (ex1Line K 2))
    (h_cd : AreSkew (ex1Line K 2) d.line) (h_da : AreSkew d.line (ex1Line K 0)) :
    homToPGL (lineProjHom h_ab h_bc ≫ lineProjHom h_cd h_da) =
      pglOfMat (ex2TargetMatrix d) (ex2TargetMatrix_det_ne_zero d h_cd h_da) := by
  rw [homToPGL_comp, homToPGL_lineProjHom, homToPGL_lineProjHom,
    ParamLine.signaturePGL_def, ParamLine.signaturePGL_def, ← pglOfMat_def, ← pglOfMat_def,
    pglOfMat_mul, pglOfMat_def, pglOfMat_def]
  congr 1; exact Units.ext (ex2_signatureMatrix_eq d)

/-- Diagonal `2 × 2` matrix in `PGL(2, K)` has finite order iff the ratio of its diagonal entries
is a root of unity. -/
theorem pglOfMat_diagonal_isOfFinOrder_iff {K : Type*} [Field K] (μ₁ μ₂ : K)
    (hD : (Matrix.diagonal ![μ₁, μ₂]).det ≠ 0) :
    IsOfFinOrder (pglOfMat (Matrix.diagonal ![μ₁, μ₂]) hD) ↔
      ∃ n : ℕ, 0 < n ∧ (μ₁ / μ₂) ^ n = 1 := by
  have hμ₂ : μ₂ ≠ 0 := by
    intro h0; apply hD; simp [Matrix.det_diagonal, h0]
  rw [isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [pglOfMat_pow, pglOfMat_eq_one_iff]
  simp only [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.diagonal_apply_eq,
    Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n hμ₂)]

/-- If `M` is conjugate to `Matrix.diagonal ![μ₁, μ₂]`, then `pglOfMat M hM` has finite order
iff `μ₁ / μ₂` is a root of unity. -/
theorem pglOfMat_isOfFinOrder_iff_of_conj_diagonal {K : Type*} [Field K]
    (M P : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) (hP : P.det ≠ 0) (μ₁ μ₂ : K)
    (hconj : M * P = P * Matrix.diagonal ![μ₁, μ₂]) :
    IsOfFinOrder (pglOfMat M hM) ↔ ∃ n : ℕ, 0 < n ∧ (μ₁ / μ₂) ^ n = 1 := by
  have hD : (Matrix.diagonal ![μ₁, μ₂]).det ≠ 0 := by
    have hdet : M.det * P.det = P.det * (Matrix.diagonal ![μ₁, μ₂]).det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hconj]
    intro h0; rw [h0, mul_zero] at hdet; exact mul_ne_zero hM hP hdet
  have hpgl : pglOfMat M hM * pglOfMat P hP =
      pglOfMat P hP * pglOfMat (Matrix.diagonal ![μ₁, μ₂]) hD := by
    rw [pglOfMat_mul, pglOfMat_mul, pglOfMat_def, pglOfMat_def]
    congr 1; exact Units.ext hconj
  have hsc : IsConj (pglOfMat (Matrix.diagonal ![μ₁, μ₂]) hD) (pglOfMat M hM) :=
    isConj_iff.mpr ⟨pglOfMat P hP, mul_inv_eq_iff_eq_mul.mpr hpgl.symm⟩
  rw [← pglOfMat_diagonal_isOfFinOrder_iff μ₁ μ₂ hD]
  exact ⟨fun h ↦ hsc.symm.isOfFinOrder h, fun h ↦ hsc.isOfFinOrder h⟩

private lemma charpoly_fin_two_root_iff {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (μ : K) : M.charpoly.IsRoot μ ↔ μ ^ 2 - M.trace * μ + M.det = 0 := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

private lemma vieta_of_distinct_roots {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    {μ₁ μ₂ : K} (hne : μ₁ ≠ μ₂) (h₁ : M.charpoly.IsRoot μ₁) (h₂ : M.charpoly.IsRoot μ₂) :
    M.trace = μ₁ + μ₂ ∧ M.det = μ₁ * μ₂ := by
  rw [charpoly_fin_two_root_iff] at h₁ h₂
  have hsub : (μ₁ - μ₂) * (μ₁ + μ₂ - M.trace) = 0 := by linear_combination h₁ - h₂
  have htr : M.trace = μ₁ + μ₂ := by
    have h := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    linear_combination -h
  have hdet : M.det = μ₁ * μ₂ := by
    rw [htr] at h₁
    linear_combination h₁
  exact ⟨htr, hdet⟩

private lemma exists_diagonalizer_of_distinct_roots {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K} (hne : μ₁ ≠ μ₂)
    (h₁ : M.charpoly.IsRoot μ₁) (h₂ : M.charpoly.IsRoot μ₂) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, P.det ≠ 0 ∧ M * P = P * Matrix.diagonal ![μ₁, μ₂] := by
  obtain ⟨htr, hdet⟩ := vieta_of_distinct_roots M hne h₁ h₂
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  by_cases h01 : M 0 1 ≠ 0
  · refine ⟨!![M 0 1, M 0 1; μ₁ - M 0 0, μ₂ - M 0 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      have h : M 0 1 * (μ₂ - M 0 0) - M 0 1 * (μ₁ - M 0 0) = M 0 1 * (μ₂ - μ₁) := by ring
      rw [h]
      exact mul_ne_zero h01 (sub_ne_zero.mpr hne.symm)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      · ring
      · ring
      · linear_combination μ₁ * htr - hdet
      · linear_combination μ₂ * htr - hdet
  · by_cases h10 : M 1 0 ≠ 0
    · refine ⟨!![μ₁ - M 1 1, μ₂ - M 1 1; M 1 0, M 1 0], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        have h : (μ₁ - M 1 1) * M 1 0 - (μ₂ - M 1 1) * M 1 0 = (μ₁ - μ₂) * M 1 0 := by ring
        rw [h]
        exact mul_ne_zero (sub_ne_zero.mpr hne) h10
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
        · linear_combination μ₁ * htr - hdet
        · linear_combination μ₂ * htr - hdet
        · ring
        · ring
    · have h01z : M 0 1 = 0 := not_not.mp h01
      have h10z : M 1 0 = 0 := not_not.mp h10
      rw [h01z, h10z, zero_mul, sub_zero] at hdet
      have hprod : (μ₁ - M 0 0) * (μ₁ - M 1 1) = 0 := by
        linear_combination -μ₁ * htr + hdet
      rcases mul_eq_zero.mp hprod with hm0 | hm1
      · have hμ₁ : μ₁ = M 0 0 := sub_eq_zero.mp hm0
        have hμ₂ : μ₂ = M 1 1 := by linear_combination -htr - hμ₁
        refine ⟨1, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01z, h10z, hμ₁, hμ₂]
      · have hμ₁ : μ₁ = M 1 1 := sub_eq_zero.mp hm1
        have hμ₂ : μ₂ = M 0 0 := by linear_combination -htr - hμ₁
        refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two_of], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01z, h10z, hμ₁, hμ₂]

/-- Sharp finite-order criterion for `2 × 2` matrices with distinct eigenvalues over any field:
`pglOfMat M hM` has finite order iff `μ₁ / μ₂` is a root of unity. -/
theorem pglOfMat_isOfFinOrder_iff_of_distinct_eigenvalues {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) {μ₁ μ₂ : K} (hne : μ₁ ≠ μ₂)
    (h₁ : M.charpoly.IsRoot μ₁) (h₂ : M.charpoly.IsRoot μ₂) :
    IsOfFinOrder (pglOfMat M hM) ↔ ∃ n : ℕ, 0 < n ∧ (μ₁ / μ₂) ^ n = 1 := by
  obtain ⟨P, hP, hconj⟩ := exists_diagonalizer_of_distinct_roots M hne h₁ h₂
  exact pglOfMat_isOfFinOrder_iff_of_conj_diagonal M P hM hP μ₁ μ₂ hconj

private lemma fin_two_cayley_hamilton {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma nilpotent_pow_of_equal_eigenvalues {K : Type*} [Field K] [NeZero (2 : K)]
    (M : Matrix (Fin 2) (Fin 2) K) (hdisc : M.trace ^ 2 = 4 * M.det) :
    let μ : K := M.trace / 2
    let N : Matrix (Fin 2) (Fin 2) K := M - μ • (1 : Matrix (Fin 2) (Fin 2) K)
    N ^ 2 = 0 ∧ ∀ k : ℕ, M ^ (k + 1) = (μ ^ (k + 1)) • (1 : Matrix (Fin 2) (Fin 2) K) +
      (((k + 1 : ℕ) : K) * μ ^ k) • N := by
  intro μ N
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hN2 : N ^ 2 = 0 := by
    have hch := fin_two_cayley_hamilton M
    have h2μ : (2 : K) * μ = M.trace := mul_div_cancel₀ _ h2
    have heq : N ^ 2 = (M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) K)) +
        ((μ ^ 2 - M.det) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
      dsimp only [N]
      simp only [sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      rw [← h2μ]
      module
    have hμ : μ ^ 2 - M.det = 0 := by
      dsimp only [μ]; rw [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 h2)]
      linear_combination hdisc
    rw [heq, hch, hμ, zero_smul, add_zero]
  refine ⟨hN2, fun k ↦ ?_⟩
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_one, mul_one, one_smul, N]
    ext i j; simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hMN : M = μ • (1 : Matrix (Fin 2) (Fin 2) K) + N := by
      dsimp only [N]; ext i j; simp
    calc (μ ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) K) +
            (((k + 1 : ℕ) : K) * μ ^ k) • N) * M
        = (μ ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) K) +
            (((k + 1 : ℕ) : K) * μ ^ k) • N) *
            (μ • (1 : Matrix (Fin 2) (Fin 2) K) + N) := by rw [← hMN]
      _ = (μ ^ (k + 2)) • (1 : Matrix (Fin 2) (Fin 2) K) +
            (((k + 2 : ℕ) : K) * μ ^ (k + 1)) • N := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            ← sq, hN2, smul_zero, add_zero]
          rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
          congr 2
          · rw [← pow_succ']
          · rw [mul_comm μ, mul_assoc, ← pow_succ]
            push_cast
            ring

/-- When `M.trace ^ 2 = 4 * M.det` over a field of characteristic `0`, eigenvalues coincide
(quotient `1`), yet `pglOfMat M hM` has finite order iff `M` is scalar. -/
theorem pglOfMat_isOfFinOrder_iff_of_equal_eigenvalues {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) (hdisc : M.trace ^ 2 = 4 * M.det) :
    IsOfFinOrder (pglOfMat M hM) ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  let μ : K := M.trace / 2
  have hμ : μ ≠ 0 := by
    intro h0
    have htr0 : M.trace = 0 := by
      have : M.trace / 2 = 0 := h0
      exact (div_eq_zero_iff.mp this).resolve_right h2
    rw [htr0, zero_pow (by decide)] at hdisc
    have hd0 : M.det = 0 := by
      have h4 : (4 : K) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hdisc.symm).resolve_left h4
    exact hM hd0
  obtain ⟨_, hpow⟩ := nilpotent_pow_of_equal_eigenvalues M hdisc
  constructor
  · intro hfin
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨n, hn, hpow1⟩ := hfin
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pglOfMat_pow, pglOfMat_eq_one_iff, hpow k] at hpow1
    have hcoeff : (((k + 1 : ℕ) : K) * μ ^ k) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (pow_ne_zero k hμ)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne
      (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_eq, mul_zero, zero_add, mul_one, Matrix.sub_apply, sub_zero] at hpow1
    rcases hpow1 with ⟨h01, h10, hdiag⟩
    have h01' := (mul_eq_zero.mp h01).resolve_left hcoeff
    have h10' := (mul_eq_zero.mp h10).resolve_left hcoeff
    have hdiag' : (((k + 1 : ℕ) : K) * μ ^ k) * ((M 0 0 - μ) - (M 1 1 - μ)) = 0 := by
      linear_combination hdiag
    have h0011 : M 0 0 - M 1 1 = 0 := by
      have hsub := (mul_eq_zero.mp hdiag').resolve_left hcoeff
      linear_combination hsub
    exact ⟨h01', h10', sub_eq_zero.mp h0011⟩
  · intro hsc
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨1, zero_lt_one, by rw [pow_one, pglOfMat_eq_one_iff]; exact hsc⟩

/-- Complete classification of finite-order `2 × 2` matrices in `PGL(2, ℂ)`:
when eigenvalues are distinct (`M.trace ^ 2 ≠ 4 * M.det`), finite order holds iff their quotient is
a root of unity; when eigenvalues coincide (`M.trace ^ 2 = 4 * M.det`), finite order holds iff
`M` is a scalar matrix. -/
theorem pglOfMat_complex_isOfFinOrder_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0) :
    (M.trace ^ 2 ≠ 4 * M.det → ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧ M.charpoly.IsRoot μ₁ ∧
      M.charpoly.IsRoot μ₂ ∧
      (IsOfFinOrder (pglOfMat M hM) ↔ ∃ n : ℕ, 0 < n ∧ (μ₁ / μ₂) ^ n = 1)) ∧
    (M.trace ^ 2 = 4 * M.det →
      (IsOfFinOrder (pglOfMat M hM) ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1)) := by
  refine ⟨fun hdisc ↦ ?_, fun hdisc ↦ pglOfMat_isOfFinOrder_iff_of_equal_eigenvalues M hM hdisc⟩
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (M.trace ^ 2 - 4 * M.det)
  have hδ0 : δ ≠ 0 := fun h0 ↦ hdisc (sub_eq_zero.mp (by rw [hδ, h0, mul_zero]))
  let μ₁ : ℂ := (M.trace + δ) / 2
  let μ₂ : ℂ := (M.trace - δ) / 2
  have hne : μ₁ ≠ μ₂ := fun h ↦ hδ0 (by
    have h' : (M.trace + δ) / 2 = (M.trace - δ) / 2 := h
    linear_combination h')
  have h1 : M.charpoly.IsRoot μ₁ := by
    rw [charpoly_fin_two_root_iff]
    dsimp only [μ₁]
    linear_combination -(1 / 4 : ℂ) * hδ
  have h2 : M.charpoly.IsRoot μ₂ := by
    rw [charpoly_fin_two_root_iff]
    dsimp only [μ₂]
    linear_combination -(1 / 4 : ℂ) * hδ
  exact ⟨μ₁, μ₂, hne, h1, h2, pglOfMat_isOfFinOrder_iff_of_distinct_eigenvalues M hM hne h1 h2⟩

/-- Sharp repair of Section 2, Example 2 (`main.tex` L261): for `M = ex2TargetMatrix d` over
$\mathbb{C}$, if its eigenvalues are distinct and their quotient is a root of unity, then
$\pi(c, d, a) \circ \pi(a, b, c)$ has finite order in $\mathrm{PGL}(2, \mathbb{C})$ (and in fact
iff when distinct, or when diagonalizable). -/
theorem ex2_comp_isOfFinOrder_of_distinct_eigenvalues (d : ParamLine ℂ)
    (h_ab : AreSkew (ex1Line ℂ 0) (ex1Line ℂ 1)) (h_bc : AreSkew (ex1Line ℂ 1) (ex1Line ℂ 2))
    (h_cd : AreSkew (ex1Line ℂ 2) d.line) (h_da : AreSkew d.line (ex1Line ℂ 0))
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) (h₁ : (ex2TargetMatrix d).charpoly.IsRoot μ₁)
    (h₂ : (ex2TargetMatrix d).charpoly.IsRoot μ₂) :
    IsOfFinOrder (homToPGL (lineProjHom h_ab h_bc ≫ lineProjHom h_cd h_da)) ↔
      ∃ n : ℕ, 0 < n ∧ (μ₁ / μ₂) ^ n = 1 := by
  rw [ex2_homToPGL_comp d h_ab h_bc h_cd h_da]
  exact pglOfMat_isOfFinOrder_iff_of_distinct_eigenvalues (ex2TargetMatrix d)
    (ex2TargetMatrix_det_ne_zero d h_cd h_da) hne h₁ h₂

end Example2

end Papers.arxiv_2511_05454
