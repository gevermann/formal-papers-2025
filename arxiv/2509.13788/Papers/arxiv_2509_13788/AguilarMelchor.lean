module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Giuseppe Grimaldi, "Homomorphic
   encryption schemes based on coding theory and polynomials", arXiv:2509.13788,
   https://arxiv.org/abs/2509.13788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13788.Preliminaries

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Aguilar-Melchor et al.'s Rank-Metric Ideal-Code Somewhat Homomorphic Encryption Scheme

Formalizes Section 3.4 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 478–512):

## Main definitions

* `Papers.arxiv_2509_13788.extPolyProd`: polynomial-quotient vector product on `E^n` modulo a
  monic base-field polynomial `f ∈ F[X]` of degree `n` (`main.tex:163, 488`).
* `Papers.arxiv_2509_13788.amErrorSpace`, `Papers.arxiv_2509_13788.amProductErrorSpace`:
  error support subspace `X = S(x)` and enlarged product error subspace
  `Xbar = S(x, g₁ x, (x_i x_j)_{1 ≤ i, j ≤ w})` (`main.tex:486`, noting the minor symbol typo
  `f_i f_j` for `x_i x_j`).
* `Papers.arxiv_2509_13788.amDualCol`, `Papers.arxiv_2509_13788.amEncrypt`,
  `Papers.arxiv_2509_13788.amDecrypt`, `Papers.arxiv_2509_13788.amEvalAdd`,
  `Papers.arxiv_2509_13788.amEvalPtMult`, `Papers.arxiv_2509_13788.amEvalMult`,
  `Papers.arxiv_2509_13788.amDecryptMult`: encryption, decryption, addition, plaintext
  absorption, and single-depth ciphertext multiplication (`main.tex:486–507`).
* `Papers.arxiv_2509_13788.IsIRSDInstanceSolution`: Ideal Rank Metric Decoding (IRSD) problem
  (`main.tex:509`).

## Main results

* `Papers.arxiv_2509_13788.extPolyProd_comm`, `Papers.arxiv_2509_13788.extPolyProd_assoc`,
  `Papers.arxiv_2509_13788.extPolyProd_mem_subspace`,
  `Papers.arxiv_2509_13788.extPolyProd_base_smul`.
* `Papers.arxiv_2509_13788.finrank_amProductErrorSpace_le`: dimension bound on `Xbar`
  (`main.tex:482, 486`).
* `Papers.arxiv_2509_13788.dualCol_vecMul_coordMatrix_eq_repr`,
  `Papers.arxiv_2509_13788.am_decrypt_encrypt`,
  `Papers.arxiv_2509_13788.am_evalAdd_correct`,
  `Papers.arxiv_2509_13788.am_evalPtMult_correct`,
  `Papers.arxiv_2509_13788.am_evalMult_correct`,
  `Papers.arxiv_2509_13788.amAdditive_decrypt_encrypt`,
  `Papers.arxiv_2509_13788.am_ciphertexts_irsd_syndrome`,
  `Papers.arxiv_2509_13788.aguilarMelchor_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Matrix Polynomial

/-! ### Polynomial-Quotient Product Over a Field Extension (`main.tex:163, 488`) -/

section ExtPolyProd

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Polynomial-quotient vector product on `E^n` induced by a monic polynomial `f ∈ F[X]` of
degree `n`, transported from `AdjoinRoot (f.map (algebraMap F E))`. -/
def extPolyProd {f : F[X]} (hf : f.Monic) (u v : Fin f.natDegree → E) : Fin f.natDegree → E :=
  let hdeg : (f.map (algebraMap F E)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective f
  let hfE : (f.map (algebraMap F E)).Monic := hf.map (algebraMap F E)
  fun k ↦ polyProd hfE (fun i ↦ u (Fin.cast hdeg i)) (fun i ↦ v (Fin.cast hdeg i))
    (Fin.cast hdeg.symm k)

/-- Structure-constant expansion of `extPolyProd`: every coordinate of `extPolyProd hf u v` is an
`F`-linear combination of products `u i * v j`, with coefficients given by the base-field product
`polyProd hf (Pi.single i 1) (Pi.single j 1) k ∈ F`. -/
theorem extPolyProd_apply {f : F[X]} (hf : f.Monic) (u v : Fin f.natDegree → E)
    (k : Fin f.natDegree) :
    extPolyProd hf u v k =
      ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
        polyProd hf (Pi.single i 1) (Pi.single j 1) k • (u i * v j) := by
  let hdeg : (f.map (algebraMap F E)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective f
  let hfE : (f.map (algebraMap F E)).Monic := hf.map (algebraMap F E)
  let e : Fin f.natDegree ≃ Fin (f.map (algebraMap F E)).natDegree := finCongr hdeg.symm
  let baseHom : F →+* AdjoinRoot (f.map (algebraMap F E)) :=
    (AdjoinRoot.of (f.map (algebraMap F E))).comp (algebraMap F E)
  let φ : AdjoinRoot f →+* AdjoinRoot (f.map (algebraMap F E)) :=
    AdjoinRoot.lift baseHom (AdjoinRoot.root (f.map (algebraMap F E))) (by
      have hroot := AdjoinRoot.eval₂_root (f.map (algebraMap F E))
      simpa [baseHom, Polynomial.eval₂_map] using hroot)
  have hφ_root : φ (AdjoinRoot.root f) = AdjoinRoot.root (f.map (algebraMap F E)) :=
    AdjoinRoot.lift_root _
  have hφ_of : ∀ a : F, φ (AdjoinRoot.of f a) =
      AdjoinRoot.of (f.map (algebraMap F E)) (algebraMap F E a) := fun a ↦ by
    change AdjoinRoot.lift baseHom _ _ (AdjoinRoot.of f a) = _
    rw [AdjoinRoot.lift_of]
    rfl
  have hφ_poly : ∀ w : Fin f.natDegree → F,
      φ (polyMap hf w) =
        polyMap hfE (fun idx ↦ algebraMap F E (w (e.symm idx))) := by
    intro w
    rw [polyMap_apply, map_sum, polyMap_apply]
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_)
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, hφ_of, map_pow, hφ_root]
    have hval : (e i : ℕ) = (i : ℕ) := rfl
    rw [hval, Equiv.symm_apply_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  let lhsVec : Fin (f.map (algebraMap F E)).natDegree → E :=
    polyProd hfE (fun idx ↦ u (Fin.cast hdeg idx)) (fun idx ↦ v (Fin.cast hdeg idx))
  let rhsVec : Fin (f.map (algebraMap F E)).natDegree → E :=
    fun idx ↦ ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
      polyProd hf (Pi.single i 1) (Pi.single j 1) (e.symm idx) • (u i * v j)
  have hvec_eq : lhsVec = rhsVec := by
    apply (polyMap hfE).injective
    dsimp only [lhsVec]
    rw [polyMap_polyProd, polyMap_apply, polyMap_apply, polyMap_apply]
    have hlhs_sum :
        (∑ idx : Fin (f.map (algebraMap F E)).natDegree,
            u (Fin.cast hdeg idx) • AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ)) *
        (∑ idx : Fin (f.map (algebraMap F E)).natDegree,
            v (Fin.cast hdeg idx) • AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ)) =
        ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
          (u i * v j) • (AdjoinRoot.root (f.map (algebraMap F E)) ^ (i : ℕ) *
            AdjoinRoot.root (f.map (algebraMap F E)) ^ (j : ℕ)) := by
      have hu_eq :
          ∑ idx : Fin (f.map (algebraMap F E)).natDegree,
              u (Fin.cast hdeg idx) • AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ) =
          ∑ i : Fin f.natDegree,
              u i • AdjoinRoot.root (f.map (algebraMap F E)) ^ (i : ℕ) :=
        Fintype.sum_equiv e.symm _ _ fun idx ↦ rfl
      have hv_eq :
          ∑ idx : Fin (f.map (algebraMap F E)).natDegree,
              v (Fin.cast hdeg idx) • AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ) =
          ∑ j : Fin f.natDegree,
              v j • AdjoinRoot.root (f.map (algebraMap F E)) ^ (j : ℕ) :=
        Fintype.sum_equiv e.symm _ _ fun idx ↦ rfl
      rw [hu_eq, hv_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_smul_comm]
    rw [hlhs_sum]
    have hprod_expand : ∀ i j : Fin f.natDegree,
        AdjoinRoot.root (f.map (algebraMap F E)) ^ (i : ℕ) *
          AdjoinRoot.root (f.map (algebraMap F E)) ^ (j : ℕ) =
        ∑ idx : Fin (f.map (algebraMap F E)).natDegree,
          algebraMap F E (polyProd hf (Pi.single i 1) (Pi.single j 1) (e.symm idx)) •
            AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ) := by
      intro i j
      have h1 : AdjoinRoot.root (f.map (algebraMap F E)) ^ (i : ℕ) *
          AdjoinRoot.root (f.map (algebraMap F E)) ^ (j : ℕ) =
          φ (polyMap hf (polyProd hf (Pi.single i 1) (Pi.single j 1))) := by
        rw [polyMap_polyProd, map_mul, polyMap_single_one, polyMap_single_one,
          map_pow, map_pow, hφ_root]
      rw [h1, hφ_poly, polyMap_apply]
    simp_rw [hprod_expand, Finset.smul_sum]
    calc
      ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
          ∑ idx : Fin (f.map (algebraMap F E)).natDegree,
            (u i * v j) •
              (algebraMap F E (polyProd hf (Pi.single i 1) (Pi.single j 1) (e.symm idx)) •
                AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ))
          = ∑ i : Fin f.natDegree, ∑ idx : Fin (f.map (algebraMap F E)).natDegree,
              ∑ j : Fin f.natDegree,
                (polyProd hf (Pi.single i 1) (Pi.single j 1) (e.symm idx) • (u i * v j)) •
                  AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
              mul_comm (u i * v j)]
      _ = ∑ idx : Fin (f.map (algebraMap F E)).natDegree,
            (∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
              polyProd hf (Pi.single i 1) (Pi.single j 1) (e.symm idx) • (u i * v j)) •
              AdjoinRoot.root (f.map (algebraMap F E)) ^ (idx : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp_rw [Finset.sum_smul]
  have hk := congr_fun hvec_eq (Fin.cast hdeg.symm k)
  simpa [extPolyProd, lhsVec, rhsVec, e] using hk

/-- Commutativity of `extPolyProd`. -/
theorem extPolyProd_comm {f : F[X]} (hf : f.Monic) (u v : Fin f.natDegree → E) :
    extPolyProd hf u v = extPolyProd hf v u := by
  ext k
  unfold extPolyProd
  rw [polyProd_comm]

/-- Associativity of `extPolyProd`. -/
theorem extPolyProd_assoc {f : F[X]} (hf : f.Monic) (u v w : Fin f.natDegree → E) :
    extPolyProd hf (extPolyProd hf u v) w = extPolyProd hf u (extPolyProd hf v w) := by
  ext k
  unfold extPolyProd
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  rw [polyProd_assoc]

/-- Left distributivity of `extPolyProd`. -/
theorem extPolyProd_add_left {f : F[X]} (hf : f.Monic) (u₁ u₂ v : Fin f.natDegree → E) :
    extPolyProd hf (u₁ + u₂) v = extPolyProd hf u₁ v + extPolyProd hf u₂ v := by
  ext k
  simp [extPolyProd_apply, add_mul, smul_add, Finset.sum_add_distrib]

/-- Right distributivity of `extPolyProd`. -/
theorem extPolyProd_add_right {f : F[X]} (hf : f.Monic) (u v₁ v₂ : Fin f.natDegree → E) :
    extPolyProd hf u (v₁ + v₂) = extPolyProd hf u v₁ + extPolyProd hf u v₂ := by
  ext k
  simp [extPolyProd_apply, mul_add, smul_add, Finset.sum_add_distrib]

/-- Negation on the left of `extPolyProd`. -/
theorem extPolyProd_neg_left {f : F[X]} (hf : f.Monic) (u v : Fin f.natDegree → E) :
    extPolyProd hf (-u) v = -extPolyProd hf u v := by
  ext k
  simp [extPolyProd_apply, Finset.sum_neg_distrib]

/-- Negation on the right of `extPolyProd`. -/
theorem extPolyProd_neg_right {f : F[X]} (hf : f.Monic) (u v : Fin f.natDegree → E) :
    extPolyProd hf u (-v) = -extPolyProd hf u v := by
  ext k
  simp [extPolyProd_apply, Finset.sum_neg_distrib]

/-- Subtraction on the left of `extPolyProd`. -/
theorem extPolyProd_sub_left {f : F[X]} (hf : f.Monic) (u₁ u₂ v : Fin f.natDegree → E) :
    extPolyProd hf (u₁ - u₂) v = extPolyProd hf u₁ v - extPolyProd hf u₂ v := by
  rw [sub_eq_add_neg, extPolyProd_add_left, extPolyProd_neg_left, ← sub_eq_add_neg]

/-- Subtraction on the right of `extPolyProd`. -/
theorem extPolyProd_sub_right {f : F[X]} (hf : f.Monic) (u v₁ v₂ : Fin f.natDegree → E) :
    extPolyProd hf u (v₁ - v₂) = extPolyProd hf u v₁ - extPolyProd hf u v₂ := by
  rw [sub_eq_add_neg, extPolyProd_add_right, extPolyProd_neg_right, ← sub_eq_add_neg]

/-- Subspace closure under `extPolyProd`: if `u` takes values in `X`, `v` takes values in `Y`,
and `X * Y ⊆ W` for `F`-subspaces `X, Y, W ≤ E`, then `extPolyProd hf u v` takes values in `W`. -/
theorem extPolyProd_mem_subspace {f : F[X]} (hf : f.Monic)
    {X Y W : Submodule F E} (hXY : ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ W)
    {u v : Fin f.natDegree → E} (hu : ∀ i, u i ∈ X) (hv : ∀ j, v j ∈ Y) :
    ∀ k, extPolyProd hf u v k ∈ W := by
  intro k
  rw [extPolyProd_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hXY (u i) (hu i) (v j) (hv j))

/-- Scalar-embedded vector product: `(g₁ • m) · (g₂ • m') = (g₁ * g₂) • (m · m')` for base-field
vectors `m, m' : Fin n → F` and extension scalars `g₁, g₂ : E`. -/
theorem extPolyProd_base_smul {f : F[X]} (hf : f.Monic)
    (g₁ g₂ : E) (m₁ m₂ : Fin f.natDegree → F) :
    extPolyProd hf (fun i ↦ m₁ i • g₁) (fun j ↦ m₂ j • g₂) =
      fun k ↦ polyProd hf m₁ m₂ k • (g₁ * g₂) := by
  ext k
  rw [extPolyProd_apply]
  have hbase : polyProd hf m₁ m₂ k =
      ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
        polyProd hf (Pi.single i 1) (Pi.single j 1) k * (m₁ i * m₂ j) := by
    have hm₁ : m₁ = ∑ i : Fin f.natDegree, m₁ i • Pi.single i (1 : F) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hm₂ : m₂ = ∑ j : Fin f.natDegree, m₂ j • Pi.single j (1 : F) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hpoly : polyProd hf m₁ m₂ =
        ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
          (m₁ i * m₂ j) • polyProd hf (Pi.single i 1) (Pi.single j 1) := by
      apply (polyMap hf).injective
      rw [polyMap_polyProd]
      conv_lhs => rw [hm₁, hm₂]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
        polyMap_polyProd]
      rw [Finset.sum_comm]
    have hk := congr_fun hpoly k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hbase, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul, mul_smul]

end ExtPolyProd

/-! ### Error Subspaces, Dual Extraction Matrix, and Scheme Correctness (`main.tex:482–510`) -/

section AguilarMelchorScheme

/-- Error support subspace `X = S(x) = span_F {x₁, …, x_w}` (`main.tex:486`). -/
def amErrorSpace (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {w : ℕ}
    (x : Fin w → E) : Submodule F E :=
  coordSpan F x

/-- Enlarged product error subspace `Xbar = span_F (X ∪ g₁ X ∪ {x_i x_j})` (`main.tex:486`). -/
def amProductErrorSpace (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {w : ℕ}
    (x : Fin w → E) (g₁ : E) : Submodule F E :=
  amErrorSpace F x ⊔
    Submodule.span F (Set.range fun i : Fin w ↦ g₁ * x i) ⊔
    Submodule.span F (Set.range fun p : {p : Fin w × Fin w // p.1 ≤ p.2} ↦ x p.1.1 * x p.1.2)

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `X ≤ Xbar`. -/
theorem amErrorSpace_le_product {w : ℕ} (x : Fin w → E) (g₁ : E) :
    amErrorSpace F x ≤ amProductErrorSpace F x g₁ :=
  le_sup_of_le_left le_sup_left

/-- `g₁ * v ∈ Xbar` whenever `v ∈ X`. -/
theorem mul_g1_mem_productErrorSpace {w : ℕ} (x : Fin w → E) (g₁ : E)
    {v : E} (hv : v ∈ amErrorSpace F x) :
    g₁ * v ∈ amProductErrorSpace F x g₁ := by
  rw [amErrorSpace, coordSpan_eq_span] at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  | zero =>
    rw [mul_zero]; exact Submodule.zero_mem _
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul a y _ ih =>
    rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih

/-- `u * v ∈ Xbar` whenever `u, v ∈ X`. -/
theorem mul_mem_productErrorSpace {w : ℕ} (x : Fin w → E) (g₁ : E)
    {u v : E} (hu : u ∈ amErrorSpace F x) (hv : v ∈ amErrorSpace F x) :
    u * v ∈ amProductErrorSpace F x g₁ := by
  rw [amErrorSpace, coordSpan_eq_span] at hu hv
  induction hu using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩
      by_cases hij : i ≤ j
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
      · have hji : j ≤ i := le_of_not_ge hij
        rw [mul_comm]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(j, i), hji⟩, rfl⟩)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul a z _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y₁ y₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul a y _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih

private lemma finrank_span_range_le {ι : Type*} [Fintype ι] (f : ι → E) :
    Module.finrank F (Submodule.span F (Set.range f)) ≤ Fintype.card ι := by
  classical
  have hrange : Set.range f = ((Finset.univ.image f : Finset E) : Set E) := by
    ext y; simp
  rw [hrange]
  have htoFin : ((Finset.univ.image f : Finset E) : Set E).toFinset = Finset.univ.image f := by
    ext x; simp
  exact (finrank_span_le_card _).trans (by
    rw [htoFin]
    exact Finset.card_image_le.trans (by simp))

/-- Dimension upper bound on `amProductErrorSpace F x g₁`:
`dim_F Xbar ≤ 2w + w(w + 1)/2` (`main.tex:482, 486`). -/
theorem finrank_amProductErrorSpace_le [FiniteDimensional F E] {w : ℕ}
    (x : Fin w → E) (g₁ : E) :
    Module.finrank F (amProductErrorSpace F x g₁) ≤ 2 * w + w * (w + 1) / 2 := by
  classical
  have h1 : Module.finrank F (amErrorSpace F x) ≤ w := by
    rw [amErrorSpace, coordSpan_eq_span]
    simpa using finrank_span_range_le (F := F) x
  have h2 : Module.finrank F (Submodule.span F (Set.range fun i : Fin w ↦ g₁ * x i)) ≤ w := by
    simpa using finrank_span_range_le (F := F) (fun i : Fin w ↦ g₁ * x i)
  have hpair_card : Fintype.card {p : Fin w × Fin w // p.1 ≤ p.2} = w * (w + 1) / 2 := by
    rw [Fintype.card_subtype]
    have hsum : (Finset.univ.filter fun p : Fin w × Fin w ↦ p.1 ≤ p.2).card =
        ∑ j : Fin w, (j.1 + 1) := by
      have hbi : (Finset.univ.filter fun p : Fin w × Fin w ↦ p.1 ≤ p.2) =
          Finset.univ.biUnion fun j : Fin w ↦
            (Finset.univ.filter fun i : Fin w ↦ i ≤ j).image fun i ↦ (i, j) := by
        ext ⟨i, j⟩
        simp
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
        have hbij : (Finset.univ.filter fun i : Fin w ↦ i ≤ j).card =
            (Finset.range (j.1 + 1)).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, ?_, rfl⟩)
          · rw [Finset.mem_filter] at hi
            rw [Finset.mem_range]; exact Nat.lt_succ_of_le hi.2
          · rw [Finset.mem_range] at hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hk⟩
        rw [hbij, Finset.card_range]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_image] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, h⟩ := hp₂
        exact hne (Prod.mk.inj h).2.symm
    rw [hsum]
    have hrange : ∑ j : Fin w, (j.1 + 1) = ∑ k ∈ Finset.range w, (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) w]
    rw [hrange]
    have htri : ∀ m : ℕ, (∑ k ∈ Finset.range m, (k + 1)) * 2 = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    have htri_w := htri w
    omega
  have h3 : Module.finrank F
      (Submodule.span F (Set.range fun p : {p : Fin w × Fin w // p.1 ≤ p.2} ↦
        x p.1.1 * x p.1.2)) ≤ w * (w + 1) / 2 := by
    rw [← hpair_card]
    exact finrank_span_range_le (F := F)
      (fun p : {p : Fin w × Fin w // p.1 ≤ p.2} ↦ x p.1.1 * x p.1.2)
  have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq
    (amErrorSpace F x ⊔ Submodule.span F (Set.range fun i : Fin w ↦ g₁ * x i))
    (Submodule.span F (Set.range fun p : {p : Fin w × Fin w // p.1 ≤ p.2} ↦ x p.1.1 * x p.1.2))
  have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq
    (amErrorSpace F x)
    (Submodule.span F (Set.range fun i : Fin w ↦ g₁ * x i))
  rw [amProductErrorSpace]
  omega

/-- The `k`-th column of `(B⁻¹)ᵀ` (equivalently, the `k`-th row of `B⁻¹`) where `B = MAT(b)` is
the change-of-basis matrix of `b` with respect to `γ` (`main.tex:486`). -/
def amDualCol {m : ℕ} (γ b : Module.Basis (Fin m) F E) (k : Fin m) : Fin m → F :=
  ((coordMatrix γ b)⁻¹).row k

/-- Fundamental dual-extraction identity (`main.tex:490, 496`): multiplying `MAT(v)` on the left
by the `k`-th dual vector `d_k^T` extracts the `k`-th coordinate of each entry `v j` in the
secret basis `b`. -/
theorem dualCol_vecMul_coordMatrix_eq_repr {m n : ℕ} (γ b : Module.Basis (Fin m) F E)
    (k : Fin m) (v : Fin n → E) (j : Fin n) :
    (amDualCol γ b k ᵥ* coordMatrix γ v) j = b.repr (v j) k := by
  let B : Matrix (Fin m) (Fin m) F := coordMatrix γ b
  have hB_eq : B = γ.toMatrix b := by
    ext r c
    dsimp only [B]
    rw [coordMatrix_apply, Module.Basis.toMatrix_apply]
  have hB_unit : IsUnit B.det := by
    rw [hB_eq]
    have hmul1 : γ.toMatrix b * b.toMatrix γ = 1 := Module.Basis.toMatrix_mul_toMatrix_flip γ b
    have hdet : (γ.toMatrix b).det * (b.toMatrix γ).det = 1 := by
      rw [← Matrix.det_mul, hmul1, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hchange : coordMatrix γ v = B * coordMatrix b v := by
    ext r c
    rw [coordMatrix_apply, Matrix.mul_apply]
    have hsum := (b.sum_repr (v c)).symm
    have hrepr : γ.repr (v c) r = ∑ l : Fin m, (b.repr (v c) l) * γ.repr (b l) r := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      change (Finsupp.applyAddHom r) (∑ l : Fin m, γ.repr ((b.repr (v c)) l • b l)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change γ.repr ((b.repr (v c)) l • b l) r = _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hrepr]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [B]
    rw [coordMatrix_apply, coordMatrix_apply, mul_comm]
  have hmul : B⁻¹ * coordMatrix γ v = coordMatrix b v := by
    rw [hchange, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mul]
  have entry := congr_fun (congr_fun hmul k) j
  rw [coordMatrix_apply] at entry
  simpa only [amDualCol, B, Matrix.mul_apply, vecMul, dotProduct, Matrix.row] using entry

/-- If every entry `v j` lies in the span of `{b i | i.1 < d}` and `d ≤ k.1`, then the `k`-th
dual vector annihilates `MAT(v)`. -/
theorem dualCol_vecMul_coordMatrix_zero_of_mem_span {m n d : ℕ}
    (γ b : Module.Basis (Fin m) F E) {k : Fin m} (hk : d ≤ k.1)
    {v : Fin n → E} (hv : ∀ j, v j ∈ Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e}) :
    amDualCol γ b k ᵥ* coordMatrix γ v = 0 := by
  ext j
  rw [dualCol_vecMul_coordMatrix_eq_repr, Pi.zero_apply]
  have hmem : v j ∈ Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e} := hv j
  generalize v j = y at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩
    rw [b.repr_self, Finsupp.single_eq_of_ne (fun h ↦ by omega)]
  | zero => simp
  | add y₁ y₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul a y _ ih => simp [ih]

/-- Applying the `k`-th dual vector to `MAT(m • b k)` recovers `m : Fin n → F`. -/
theorem dualCol_vecMul_coordMatrix_smul_basis {m n : ℕ}
    (γ b : Module.Basis (Fin m) F E) (k : Fin m) (msg : Fin n → F) :
    amDualCol γ b k ᵥ* coordMatrix γ (fun j ↦ msg j • b k) = msg := by
  ext j
  rw [dualCol_vecMul_coordMatrix_eq_repr, map_smul, Finsupp.smul_apply, b.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Aguilar-Melchor et al. ciphertext `(u, v) ∈ E^n × E^n` (`main.tex:488`). -/
@[ext]
structure AMCiphertext (E : Type*) (n : ℕ) where
  /-- First component `r₁` (`u`). -/
  u : Fin n → E
  /-- Second component `v = s · r₁ + e + g₁ m`. -/
  v : Fin n → E

/-- Aguilar-Melchor et al. encryption (`main.tex:488`):
`ct = (r₁, s · r₁ + e + g₁ m)` where `e = x R₂` has entries in `X = S(x)`. -/
def amEncrypt {f : F[X]} (hf : f.Monic) (s : Fin f.natDegree → E) (g₁ : E)
    (m : Fin f.natDegree → F) (r₁ : Fin f.natDegree → E) (e : Fin f.natDegree → E) :
    AMCiphertext E f.natDegree :=
  ⟨r₁, extPolyProd hf s r₁ + e + fun j ↦ m j • g₁⟩

/-- Aguilar-Melchor et al. decryption (`main.tex:490`):
`d^T * MAT(v - s · u)`. -/
def amDecrypt {m : ℕ} {f : F[X]} (hf : f.Monic)
    (γ : Module.Basis (Fin m) F E) (dVec : Fin m → F)
    (s : Fin f.natDegree → E) (ct : AMCiphertext E f.natDegree) : Fin f.natDegree → F :=
  dVec ᵥ* coordMatrix γ (ct.v - extPolyProd hf s ct.u)

/-- Homomorphic addition `ct + ct'` (`main.tex:494`). -/
def amEvalAdd {n : ℕ} (ct₁ ct₂ : AMCiphertext E n) : AMCiphertext E n :=
  ⟨ct₁.u + ct₂.u, ct₁.v + ct₂.v⟩

/-- Homomorphic plaintext absorption `m'' · ct = (m'' · u, m'' · v)` (`main.tex:500`). -/
def amEvalPtMult {f : F[X]} (hf : f.Monic) (m'' : Fin f.natDegree → F)
    (ct : AMCiphertext E f.natDegree) : AMCiphertext E f.natDegree :=
  ⟨extPolyProd hf (fun i ↦ algebraMap F E (m'' i)) ct.u,
   extPolyProd hf (fun i ↦ algebraMap F E (m'' i)) ct.v⟩

/-- Degree-2 ciphertext triple `(a, b, c)` from homomorphic multiplication (`main.tex:496`). -/
@[ext]
structure AMMultCiphertext (E : Type*) (n : ℕ) where
  /-- `a = v · v'`. -/
  a : Fin n → E
  /-- `b = -(u · v' + u' · v)`. -/
  b : Fin n → E
  /-- `c = u · u'`. -/
  c : Fin n → E

/-- Homomorphic ciphertext multiplication (`main.tex:496`):
`(v · v', -(u · v' + u' · v), u · u')`. -/
def amEvalMult {f : F[X]} (hf : f.Monic)
    (ct₁ ct₂ : AMCiphertext E f.natDegree) : AMMultCiphertext E f.natDegree :=
  ⟨extPolyProd hf ct₁.v ct₂.v,
   -(extPolyProd hf ct₁.u ct₂.v + extPolyProd hf ct₂.u ct₁.v),
   extPolyProd hf ct₁.u ct₂.u⟩

/-- Decryption of a multiplied ciphertext triple `(a, b, c)` using the second dual column `d'`
(`main.tex:496`): `d'^T * MAT(a + s · b + s · s · c)`. -/
def amDecryptMult {m : ℕ} {f : F[X]} (hf : f.Monic)
    (γ : Module.Basis (Fin m) F E) (dVec' : Fin m → F)
    (s : Fin f.natDegree → E) (mct : AMMultCiphertext E f.natDegree) : Fin f.natDegree → F :=
  dVec' ᵥ* coordMatrix γ
    (mct.a + extPolyProd hf s mct.b + extPolyProd hf (extPolyProd hf s s) mct.c)

/-- Decryption correctness for Aguilar-Melchor et al.'s somewhat homomorphic scheme
(`main.tex:486–490`): whenever `b` extends a `d`-element basis of `Xbar` with `b d = g₁` and
`e j ∈ X ≤ Xbar`, decrypting `amEncrypt hf s g₁ m r₁ e` with `d = amDualCol γ b d` outputs `m`. -/
theorem am_decrypt_encrypt {m w d : ℕ} {f : F[X]} (hf : f.Monic)
    (γ b : Module.Basis (Fin m) F E) (x : Fin w → E)
    (hd : d < m)
    (hspan : amProductErrorSpace F x (b ⟨d, hd⟩) ≤
      Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e})
    (s : Fin f.natDegree → E) (msg : Fin f.natDegree → F)
    (r₁ e : Fin f.natDegree → E) (he : ∀ j, e j ∈ amErrorSpace F x) :
    amDecrypt hf γ (amDualCol γ b ⟨d, hd⟩) s (amEncrypt hf s (b ⟨d, hd⟩) msg r₁ e) = msg := by
  unfold amDecrypt amEncrypt
  have hdiff : extPolyProd hf s r₁ + e + (fun j ↦ msg j • b ⟨d, hd⟩) - extPolyProd hf s r₁ =
      e + (fun j ↦ msg j • b ⟨d, hd⟩) := by abel
  rw [hdiff, coordMatrix_add, Matrix.vecMul_add]
  have he_zero : amDualCol γ b ⟨d, hd⟩ ᵥ* coordMatrix γ e = 0 :=
    dualCol_vecMul_coordMatrix_zero_of_mem_span γ b le_rfl fun j ↦
      hspan (amErrorSpace_le_product x (b ⟨d, hd⟩) (he j))
  rw [he_zero, zero_add, dualCol_vecMul_coordMatrix_smul_basis]

/-- Additive homomorphic correctness (`main.tex:494`): summing two ciphertexts decrypts to
`m₁ + m₂`. -/
theorem am_evalAdd_correct {m w d : ℕ} {f : F[X]} (hf : f.Monic)
    (γ b : Module.Basis (Fin m) F E) (x : Fin w → E)
    (hd : d < m)
    (hspan : amProductErrorSpace F x (b ⟨d, hd⟩) ≤
      Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e})
    (s : Fin f.natDegree → E) (m₁ m₂ : Fin f.natDegree → F)
    (r₁ r₂ e₁ e₂ : Fin f.natDegree → E)
    (he₁ : ∀ j, e₁ j ∈ amErrorSpace F x) (he₂ : ∀ j, e₂ j ∈ amErrorSpace F x) :
    amDecrypt hf γ (amDualCol γ b ⟨d, hd⟩) s
      (amEvalAdd (amEncrypt hf s (b ⟨d, hd⟩) m₁ r₁ e₁)
        (amEncrypt hf s (b ⟨d, hd⟩) m₂ r₂ e₂)) = m₁ + m₂ := by
  have heq : amEvalAdd (amEncrypt hf s (b ⟨d, hd⟩) m₁ r₁ e₁)
      (amEncrypt hf s (b ⟨d, hd⟩) m₂ r₂ e₂) =
      amEncrypt hf s (b ⟨d, hd⟩) (m₁ + m₂) (r₁ + r₂) (e₁ + e₂) := by
    ext j
    · rfl
    · simp only [amEvalAdd, amEncrypt, Pi.add_apply, extPolyProd_add_right, add_smul]
      ring
  rw [heq]
  exact am_decrypt_encrypt hf γ b x hd hspan s (m₁ + m₂) (r₁ + r₂) (e₁ + e₂) fun j ↦
    Submodule.add_mem _ (he₁ j) (he₂ j)

/-- Plaintext-absorption homomorphic correctness (`main.tex:500`): absorbing `m'' ∈ F^n` into
an encryption of `m` yields an encryption decrypting to `polyProd hf m'' m`. -/
theorem am_evalPtMult_correct {m w d : ℕ} {f : F[X]} (hf : f.Monic)
    (γ b : Module.Basis (Fin m) F E) (x : Fin w → E)
    (hd : d < m)
    (hspan : amProductErrorSpace F x (b ⟨d, hd⟩) ≤
      Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e})
    (s : Fin f.natDegree → E) (m'' msg : Fin f.natDegree → F)
    (r₁ e : Fin f.natDegree → E) (he : ∀ j, e j ∈ amErrorSpace F x) :
    amDecrypt hf γ (amDualCol γ b ⟨d, hd⟩) s
      (amEvalPtMult hf m'' (amEncrypt hf s (b ⟨d, hd⟩) msg r₁ e)) = polyProd hf m'' msg := by
  let g₁ : E := b ⟨d, hd⟩
  let m''E : Fin f.natDegree → E := fun i ↦ algebraMap F E (m'' i)
  have hm''_eq : m''E = fun i ↦ m'' i • (1 : E) := by
    ext i; simp [m''E, Algebra.smul_def]
  have hct_eq : amEvalPtMult hf m'' (amEncrypt hf s g₁ msg r₁ e) =
      amEncrypt hf s g₁ (polyProd hf m'' msg)
        (extPolyProd hf m''E r₁) (extPolyProd hf m''E e) := by
    ext j
    · rfl
    · simp only [amEvalPtMult, amEncrypt, extPolyProd_add_right]
      have hcomm : extPolyProd hf m''E (extPolyProd hf s r₁) =
          extPolyProd hf s (extPolyProd hf m''E r₁) := by
        rw [← extPolyProd_assoc, extPolyProd_comm hf m''E s, extPolyProd_assoc]
      have hmsg : extPolyProd hf m''E (fun k ↦ msg k • g₁) =
          fun k ↦ polyProd hf m'' msg k • g₁ := by
        rw [hm''_eq, extPolyProd_base_smul hf 1 g₁ m'' msg]
        simp
      rw [hcomm, hmsg]
  rw [hct_eq]
  refine am_decrypt_encrypt hf γ b x hd hspan s (polyProd hf m'' msg)
    (extPolyProd hf m''E r₁) (extPolyProd hf m''E e) ?_
  have hbase_mem : ∀ i, m''E i ∈ (Submodule.span F {(1 : E)}) := fun i ↦ by
    rw [hm''_eq]
    exact Submodule.smul_mem _ (m'' i) (Submodule.subset_span rfl)
  refine extPolyProd_mem_subspace hf (X := Submodule.span F {(1 : E)}) (Y := amErrorSpace F x)
    (W := amErrorSpace F x) ?_ hbase_mem he
  intro a ha y hy
  rw [Submodule.mem_span_singleton] at ha
  rcases ha with ⟨c, rfl⟩
  rw [smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ c hy

/-- Multiplicative homomorphic correctness (`main.tex:496`): with `g₁ = b d` and `g₂ = g₁^2 =
b (d + 1)`, multiplying two ciphertexts `ct₁, ct₂` for `m₁, m₂` and decrypting with the second
dual column `d' = amDualCol γ b (d + 1)` recovers `polyProd hf m₁ m₂`. -/
theorem am_evalMult_correct {m w d : ℕ} {f : F[X]} (hf : f.Monic)
    (γ b : Module.Basis (Fin m) F E) (x : Fin w → E)
    (hd1 : d < m) (hd2 : d + 1 < m)
    (hg2 : b ⟨d + 1, hd2⟩ = b ⟨d, hd1⟩ ^ 2)
    (hspan : amProductErrorSpace F x (b ⟨d, hd1⟩) ≤
      Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e})
    (s : Fin f.natDegree → E) (m₁ m₂ : Fin f.natDegree → F)
    (r₁ r₂ e₁ e₂ : Fin f.natDegree → E)
    (he₁ : ∀ j, e₁ j ∈ amErrorSpace F x) (he₂ : ∀ j, e₂ j ∈ amErrorSpace F x) :
    amDecryptMult hf γ (amDualCol γ b ⟨d + 1, hd2⟩) s
      (amEvalMult hf (amEncrypt hf s (b ⟨d, hd1⟩) m₁ r₁ e₁)
        (amEncrypt hf s (b ⟨d, hd1⟩) m₂ r₂ e₂)) = polyProd hf m₁ m₂ := by
  let g₁ : E := b ⟨d, hd1⟩
  let g₂ : E := b ⟨d + 1, hd2⟩
  let ct₁ := amEncrypt hf s g₁ m₁ r₁ e₁
  let ct₂ := amEncrypt hf s g₁ m₂ r₂ e₂
  let d₁ : Fin f.natDegree → E := e₁ + fun j ↦ m₁ j • g₁
  let d₂ : Fin f.natDegree → E := e₂ + fun j ↦ m₂ j • g₁
  -- Step 1: Factor `t = a + s·b + s·s·c = (v - s·u) · (v' - s·u') = d₁ · d₂`.
  have hv₁ : ct₁.v = extPolyProd hf s ct₁.u + d₁ := by
    simp [ct₁, amEncrypt, d₁, add_assoc]
  have hv₂ : ct₂.v = extPolyProd hf s ct₂.u + d₂ := by
    simp [ct₂, amEncrypt, d₂, add_assoc]
  have ht_eq :
      (amEvalMult hf ct₁ ct₂).a + extPolyProd hf s (amEvalMult hf ct₁ ct₂).b +
        extPolyProd hf (extPolyProd hf s s) (amEvalMult hf ct₁ ct₂).c =
      extPolyProd hf d₁ d₂ := by
    simp only [amEvalMult, extPolyProd_neg_right, extPolyProd_add_right, hv₁, hv₂,
      extPolyProd_add_left]
    have hc1 : extPolyProd hf (extPolyProd hf s ct₁.u) (extPolyProd hf s ct₂.u) =
        extPolyProd hf (extPolyProd hf s s) (extPolyProd hf ct₁.u ct₂.u) := by
      rw [extPolyProd_assoc, ← extPolyProd_assoc hf ct₁.u s ct₂.u,
        extPolyProd_comm hf ct₁.u s, extPolyProd_assoc, ← extPolyProd_assoc]
    have hc2 : extPolyProd hf s (extPolyProd hf ct₁.u (extPolyProd hf s ct₂.u)) =
        extPolyProd hf (extPolyProd hf s s) (extPolyProd hf ct₁.u ct₂.u) := by
      rw [← extPolyProd_assoc hf s ct₁.u (extPolyProd hf s ct₂.u),
        extPolyProd_comm hf s ct₁.u, extPolyProd_assoc hf ct₁.u s (extPolyProd hf s ct₂.u),
        ← extPolyProd_assoc hf s s ct₂.u, extPolyProd_comm hf ct₁.u _,
        extPolyProd_assoc hf (extPolyProd hf s s) ct₂.u ct₁.u, extPolyProd_comm hf ct₂.u ct₁.u]
    have hc3 : extPolyProd hf s (extPolyProd hf ct₂.u (extPolyProd hf s ct₁.u)) =
        extPolyProd hf (extPolyProd hf s s) (extPolyProd hf ct₁.u ct₂.u) := by
      rw [← extPolyProd_assoc hf s ct₂.u (extPolyProd hf s ct₁.u),
        extPolyProd_comm hf s ct₂.u, extPolyProd_assoc hf ct₂.u s (extPolyProd hf s ct₁.u),
        ← extPolyProd_assoc hf s s ct₁.u, extPolyProd_comm hf ct₂.u _,
        extPolyProd_assoc hf (extPolyProd hf s s) ct₁.u ct₂.u]
    have hc4 : extPolyProd hf s (extPolyProd hf ct₁.u d₂) =
        extPolyProd hf (extPolyProd hf s ct₁.u) d₂ := (extPolyProd_assoc hf s ct₁.u d₂).symm
    have hc5 : extPolyProd hf s (extPolyProd hf ct₂.u d₁) =
        extPolyProd hf d₁ (extPolyProd hf s ct₂.u) := by
      rw [← extPolyProd_assoc, extPolyProd_comm]
    rw [hc1, hc2, hc3, hc4, hc5]
    abel
  -- Step 2: Expand `d₁ · d₂ = e₁ · e₂ + e₁ · (g₁ m₂) + (g₁ m₁) · e₂ + g₂ (m₁ · m₂)`.
  have hexpand : extPolyProd hf d₁ d₂ =
      (extPolyProd hf e₁ e₂ +
        extPolyProd hf e₁ (fun j ↦ m₂ j • g₁) +
        extPolyProd hf (fun j ↦ m₁ j • g₁) e₂) +
      (fun j ↦ polyProd hf m₁ m₂ j • g₂) := by
    simp only [d₁, d₂, extPolyProd_add_left, extPolyProd_add_right]
    have hmsg : extPolyProd hf (fun j ↦ m₁ j • g₁) (fun j ↦ m₂ j • g₁) =
        fun j ↦ polyProd hf m₁ m₂ j • g₂ := by
      rw [extPolyProd_base_smul hf g₁ g₁ m₁ m₂]
      ext j
      rw [← sq, ← hg2]
    rw [hmsg]
    abel
  -- Step 3: Show the combined error term lies in `Xbar^n`, hence annihilated by `d'`.
  have hnoise_mem : ∀ j,
      (extPolyProd hf e₁ e₂ +
        extPolyProd hf e₁ (fun j ↦ m₂ j • g₁) +
        extPolyProd hf (fun j ↦ m₁ j • g₁) e₂) j ∈
      Submodule.span F {e | ∃ i : Fin m, i.1 < d ∧ b i = e} := by
    have h1 : ∀ j, extPolyProd hf e₁ e₂ j ∈ amProductErrorSpace F x g₁ :=
      extPolyProd_mem_subspace hf (X := amErrorSpace F x) (Y := amErrorSpace F x)
        (W := amProductErrorSpace F x g₁) (fun _ ha _ hb ↦ mul_mem_productErrorSpace x g₁ ha hb)
        he₁ he₂
    have h2 : ∀ j, extPolyProd hf e₁ (fun k ↦ m₂ k • g₁) j ∈ amProductErrorSpace F x g₁ := by
      refine extPolyProd_mem_subspace hf (X := amErrorSpace F x) (Y := Submodule.span F {g₁})
        (W := amProductErrorSpace F x g₁) ?_ he₁
        (fun k ↦ Submodule.smul_mem _ (m₂ k) (Submodule.subset_span rfl))
      intro a ha y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [mul_smul_comm, mul_comm a g₁]
      exact Submodule.smul_mem _ c (mul_g1_mem_productErrorSpace x g₁ ha)
    have h3 : ∀ j, extPolyProd hf (fun k ↦ m₁ k • g₁) e₂ j ∈ amProductErrorSpace F x g₁ := by
      refine extPolyProd_mem_subspace hf (X := Submodule.span F {g₁}) (Y := amErrorSpace F x)
        (W := amProductErrorSpace F x g₁) ?_
        (fun k ↦ Submodule.smul_mem _ (m₁ k) (Submodule.subset_span rfl)) he₂
      intro y hy a ha
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c (mul_g1_mem_productErrorSpace x g₁ ha)
    intro j
    exact hspan (Submodule.add_mem _ (Submodule.add_mem _ (h1 j) (h2 j)) (h3 j))
  unfold amDecryptMult
  change amDualCol γ b ⟨d + 1, hd2⟩ ᵥ* coordMatrix γ
      ((amEvalMult hf ct₁ ct₂).a + extPolyProd hf s (amEvalMult hf ct₁ ct₂).b +
        extPolyProd hf (extPolyProd hf s s) (amEvalMult hf ct₁ ct₂).c) = polyProd hf m₁ m₂
  rw [ht_eq, hexpand, coordMatrix_add, Matrix.vecMul_add]
  have hzero : amDualCol γ b ⟨d + 1, hd2⟩ ᵥ* coordMatrix γ
      (extPolyProd hf e₁ e₂ + extPolyProd hf e₁ (fun j ↦ m₂ j • g₁) +
        extPolyProd hf (fun j ↦ m₁ j • g₁) e₂) = 0 :=
    dualCol_vecMul_coordMatrix_zero_of_mem_span γ b (Nat.le_succ d) hnoise_mem
  rw [hzero, zero_add]
  exact dualCol_vecMul_coordMatrix_smul_basis γ b ⟨d + 1, hd2⟩ (polyProd hf m₁ m₂)

/-- Decryption correctness for the additive-only Keygen variant (`main.tex:503–507`), where `x`
of rank weight `w < m` is extended directly to a basis `b = (x₁, …, x_w, g₁, …, g_{m-w})`. -/
theorem amAdditive_decrypt_encrypt {m w : ℕ} {f : F[X]} (hf : f.Monic)
    (γ b : Module.Basis (Fin m) F E) (x : Fin w → E)
    (hw : w < m)
    (hspan : amErrorSpace F x ≤ Submodule.span F {e | ∃ i : Fin m, i.1 < w ∧ b i = e})
    (s : Fin f.natDegree → E) (msg : Fin f.natDegree → F)
    (r₁ e : Fin f.natDegree → E) (he : ∀ j, e j ∈ amErrorSpace F x) :
    amDecrypt hf γ (amDualCol γ b ⟨w, hw⟩) s (amEncrypt hf s (b ⟨w, hw⟩) msg r₁ e) = msg := by
  unfold amDecrypt amEncrypt
  have hdiff : extPolyProd hf s r₁ + e + (fun j ↦ msg j • b ⟨w, hw⟩) - extPolyProd hf s r₁ =
      e + (fun j ↦ msg j • b ⟨w, hw⟩) := by abel
  rw [hdiff, coordMatrix_add, Matrix.vecMul_add]
  have he_zero : amDualCol γ b ⟨w, hw⟩ ᵥ* coordMatrix γ e = 0 :=
    dualCol_vecMul_coordMatrix_zero_of_mem_span γ b le_rfl fun j ↦ hspan (he j)
  rw [he_zero, zero_add, dualCol_vecMul_coordMatrix_smul_basis]

end AguilarMelchorScheme

/-! ### Ideal Rank Metric Decoding (IRSD) Reduction (`main.tex:509–511`) -/

section AguilarMelchorIRSD

/-- A solution `z ∈ E^{sn}` to an Ideal Rank Metric Decoding (IRSD) instance `(H, y, w)`
satisfies `rw(z) = w` and `z ᵥ* Hᵀ = y` (equivalently `H *ᵥ z = y`, `main.tex:509`). -/
def IsIRSDInstanceSolution (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n k : ℕ} (H : Matrix (Fin k × Fin n) (Fin n ⊕ (Fin k × Fin n)) E)
    (y : Fin k × Fin n → E) (w : ℕ) (z : Fin n ⊕ (Fin k × Fin n) → E) : Prop :=
  rankWeight F z = w ∧ H *ᵥ z = y

/-- Syndrome equation linking `ℓ` zero-message Aguilar-Melchor ciphertexts `(u_b, v_b)` to an
`(ℓ + 1)`-ideal parity-check matrix (`main.tex:509`): for `v_b = s · u_b + e_b`, the vector
`z = (-s, e₁, …, e_ℓ)` satisfies `H *ᵥ z = (v₁, …, v_ℓ)` where
`H = (-(IM_{fE}(u_b))^T | I_{ℓ n})` is the `(ℓ + 1)`-ideal parity-check matrix. -/
theorem am_ciphertexts_irsd_syndrome {F E : Type*} [Field F] [Field E] [Algebra F E]
    {f : F[X]} (hf : f.Monic) {ℓ : ℕ}
    (s : Fin f.natDegree → E)
    (u e : Fin ℓ → Fin f.natDegree → E) :
    let hdeg : (f.map (algebraMap F E)).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective f
    let hfE : (f.map (algebraMap F E)).Monic := hf.map (algebraMap F E)
    let u' : Fin ℓ → Fin (f.map (algebraMap F E)).natDegree → E :=
      fun b i ↦ u b (Fin.cast hdeg i)
    let H := sIdealParityCheckMatrix hfE u'
    let z : Fin (f.map (algebraMap F E)).natDegree ⊕
        (Fin ℓ × Fin (f.map (algebraMap F E)).natDegree) → E :=
      Sum.elim (fun i ↦ -s (Fin.cast hdeg i)) (fun p ↦ e p.1 (Fin.cast hdeg p.2))
    ∀ (b : Fin ℓ) (j : Fin (f.map (algebraMap F E)).natDegree),
      (H *ᵥ z) (b, j) = (extPolyProd hf s (u b) + e b) (Fin.cast hdeg j) := by
  intro hdeg hfE u' H z b j
  have hmul : (H *ᵥ z) (b, j) =
      (∑ i : Fin (f.map (algebraMap F E)).natDegree,
        (-(idealMatrix hfE (u' b) i j)) * (-s (Fin.cast hdeg i))) +
      e b (Fin.cast hdeg j) := by
    simp only [H, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      sIdealParityCheckMatrix_apply_inl, sIdealParityCheckMatrix_apply_inr,
      Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hmul]
  have hprod : (∑ i : Fin (f.map (algebraMap F E)).natDegree,
      (-(idealMatrix hfE (u' b) i j)) * (-s (Fin.cast hdeg i))) =
      (extPolyProd hf s (u b)) (Fin.cast hdeg j) := by
    have hneg : ∀ i, (-(idealMatrix hfE (u' b) i j)) * (-s (Fin.cast hdeg i)) =
        s (Fin.cast hdeg i) * idealMatrix hfE (u' b) i j := fun i ↦ by ring
    simp_rw [hneg]
    have hvm : (∑ i : Fin (f.map (algebraMap F E)).natDegree,
        s (Fin.cast hdeg i) * idealMatrix hfE (u' b) i j) =
        ((fun i ↦ s (Fin.cast hdeg i)) ᵥ* idealMatrix hfE (u' b)) j := rfl
    rw [hvm, vecMul_idealMatrix_eq_polyProd]
    simp [extPolyProd, u']
  rw [hprod, Pi.add_apply]

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Aguilar-Melchor et al.'s somewhat homomorphic scheme over
`F = ZMod 2`, `E = AdjoinRoot (X^5 + X^2 + 1)` (`m = 5`, `w = 1`, `d = 3`, `d + 2 = 5`):
with `x = ![root]`, `g₁ = root^2 + 1`, `g₂ = g₁^2 = root^4 + 1`, the five elements
`(root, root^2, root^3 + root, root^2 + 1, root^4 + 1)` form an `F`-basis `b` of `E` whose first
`3` elements span `Xbar = amProductErrorSpace (ZMod 2) x g₁`, with `b 3 = g₁` and `b 4 = g₁^2`. -/
theorem aguilarMelchor_nonvacuity_witness :
    let q : (ZMod 2)[X] := X ^ 5 + X ^ 2 + 1
    have hq_monic : q.Monic := by
      have hlt : (X ^ 2 + 1 : (ZMod 2)[X]).degree < (X ^ 5 : (ZMod 2)[X]).degree := by
        compute_degree!
      simpa [q, add_assoc] using (Polynomial.monic_X_pow 5).add_of_left hlt
    have hq_deg : q.natDegree = 5 := by
      change (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 5
      compute_degree!
    let α : AdjoinRoot q := AdjoinRoot.root q
    let bVec : Fin 5 → AdjoinRoot q := ![α, α ^ 2, α ^ 3 + α, α ^ 2 + 1, α ^ 4 + 1]
    LinearIndependent (ZMod 2) bVec ∧ bVec 4 = bVec 3 ^ 2 ∧
      (∀ v : AdjoinRoot q, v ∈ Submodule.span (ZMod 2) (Set.range bVec)) := by
  intro q hq_monic hq_deg α bVec
  let pb := (AdjoinRoot.powerBasis' hq_monic).basis.reindex (finCongr hq_deg)
  have hpb_apply : ∀ i : Fin 5, pb i = α ^ (i : ℕ) := by
    intro i
    simp only [pb, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rfl
  have hr : ∀ i : Fin 5, pb.repr (α ^ (i : ℕ)) = Finsupp.single i 1 := fun i ↦ by
    rw [← hpb_apply i, pb.repr_self]
  have hr0 : pb.repr (1 : AdjoinRoot q) = Finsupp.single 0 1 := by
    simpa using hr 0
  have hr1 : pb.repr α = Finsupp.single 1 1 := by
    simpa using hr 1
  have hr2 : pb.repr (α ^ 2) = Finsupp.single 2 1 := hr 2
  have hr3 : pb.repr (α ^ 3) = Finsupp.single 3 1 := hr 3
  have hr4 : pb.repr (α ^ 4) = Finsupp.single 4 1 := hr 4
  have hrepr_b0 : pb.repr (bVec 0) = Finsupp.single 1 1 := hr1
  have hrepr_b1 : pb.repr (bVec 1) = Finsupp.single 2 1 := hr2
  have hrepr_b2 : pb.repr (bVec 2) = Finsupp.single 3 1 + Finsupp.single 1 1 := by
    change pb.repr (α ^ 3 + α) = _
    rw [map_add, hr3, hr1]
  have hrepr_b3 : pb.repr (bVec 3) = Finsupp.single 2 1 + Finsupp.single 0 1 := by
    change pb.repr (α ^ 2 + 1) = _
    rw [map_add, hr2, hr0]
  have hrepr_b4 : pb.repr (bVec 4) = Finsupp.single 4 1 + Finsupp.single 0 1 := by
    change pb.repr (α ^ 4 + 1) = _
    rw [map_add, hr4, hr0]
  have hli : LinearIndependent (ZMod 2) bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hcoord : ∀ r : Fin 5, ∑ i : Fin 5, c i * pb.repr (bVec i) r = 0 := by
      intro r
      have h0 := congrArg (fun z ↦ pb.repr z r) hsum
      rw [map_sum, map_zero, Finsupp.zero_apply] at h0
      change (Finsupp.applyAddHom r) (∑ i : Fin 5, pb.repr (c i • bVec i)) = 0 at h0
      rw [map_sum] at h0
      simpa only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] using h0
    have hc2 : c 2 = 0 := by
      have h := hcoord 3
      rw [Fin.sum_univ_five, hrepr_b0, hrepr_b1, hrepr_b2, hrepr_b3, hrepr_b4] at h
      simpa using h
    have hc4 : c 4 = 0 := by
      have h := hcoord 4
      rw [Fin.sum_univ_five, hrepr_b0, hrepr_b1, hrepr_b2, hrepr_b3, hrepr_b4] at h
      simpa using h
    have hc0 : c 0 = 0 := by
      have h := hcoord 1
      rw [Fin.sum_univ_five, hrepr_b0, hrepr_b1, hrepr_b2, hrepr_b3, hrepr_b4] at h
      simpa [hc2] using h
    have hc3 : c 3 = 0 := by
      have h := hcoord 0
      rw [Fin.sum_univ_five, hrepr_b0, hrepr_b1, hrepr_b2, hrepr_b3, hrepr_b4] at h
      simpa [hc4] using h
    have hc1 : c 1 = 0 := by
      have h := hcoord 2
      rw [Fin.sum_univ_five, hrepr_b0, hrepr_b1, hrepr_b2, hrepr_b3, hrepr_b4] at h
      simpa [hc3] using h
    intro i
    fin_cases i <;> assumption
  have h2_zero : (2 : AdjoinRoot q) = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hof : (1 : AdjoinRoot q) + 1 = 0 := by
      rw [← map_one (AdjoinRoot.of q), ← map_add, h11, map_zero]
    exact (one_add_one_eq_two (R := AdjoinRoot q)).symm.trans hof
  have hadd_self : ∀ z : AdjoinRoot q, z + z = 0 := fun z ↦ by
    calc z + z = 2 * z := by ring
    _ = 0 * z := by rw [h2_zero]
    _ = 0 := zero_mul z
  have hspan_pow : ∀ i : Fin 5, pb i ∈ Submodule.span (ZMod 2) (Set.range bVec) := by
    have hb : ∀ k : Fin 5, bVec k ∈ Submodule.span (ZMod 2) (Set.range bVec) := fun k ↦
      Submodule.subset_span ⟨k, rfl⟩
    intro i
    rw [hpb_apply i]
    fin_cases i
    · have h1 : (1 : AdjoinRoot q) = bVec 1 + bVec 3 := by
        change (1 : AdjoinRoot q) = α ^ 2 + (α ^ 2 + 1)
        rw [← add_assoc, hadd_self, zero_add]
      simpa [h1] using Submodule.add_mem _ (hb 1) (hb 3)
    · simpa [bVec] using hb 0
    · simpa [bVec] using hb 1
    · have h3 : α ^ 3 = bVec 2 + bVec 0 := by
        change α ^ 3 = (α ^ 3 + α) + α
        rw [add_assoc, hadd_self, add_zero]
      simpa [h3] using Submodule.add_mem _ (hb 2) (hb 0)
    · have h4 : α ^ 4 = bVec 4 + (bVec 1 + bVec 3) := by
        change α ^ 4 = (α ^ 4 + 1) + (α ^ 2 + (α ^ 2 + 1))
        rw [← add_assoc (α ^ 2), hadd_self, zero_add, add_assoc, hadd_self, add_zero]
      simpa [h4] using Submodule.add_mem _ (hb 4) (Submodule.add_mem _ (hb 1) (hb 3))
  have hspan : ∀ v : AdjoinRoot q, v ∈ Submodule.span (ZMod 2) (Set.range bVec) := by
    intro v
    rw [← pb.sum_repr v]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hspan_pow i)
  have hsq : bVec 4 = bVec 3 ^ 2 := by
    change α ^ 4 + 1 = (α ^ 2 + 1) ^ 2
    symm
    calc
      (α ^ 2 + 1) ^ 2 = α ^ 4 + 2 * α ^ 2 + 1 := by ring
      _ = α ^ 4 + 0 * α ^ 2 + 1 := by rw [h2_zero]
      _ = α ^ 4 + 1 := by ring
  exact ⟨hli, hsq, hspan⟩

end AguilarMelchorIRSD

end Papers.arxiv_2509_13788
