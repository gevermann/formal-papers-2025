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

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Papers.arxiv_2509_13788.Preliminaries

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Challa–Gunta's Binary Reed–Muller Fully Homomorphic Encryption Schemes

Formalizes Section 3.2 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 299–428):

## Main definitions

* `Papers.arxiv_2509_13788.binaryReedMuller`: binary Reed–Muller code `RM(r, m)` over `ZMod 2`
  recalled from `Cslib.Code.reedMuller` (`main.tex:305–316`).
* `Papers.arxiv_2509_13788.cg1EncodeWord`, `Papers.arxiv_2509_13788.cg1Embed`,
  `Papers.arxiv_2509_13788.cg1Decrypt`, `Papers.arxiv_2509_13788.cg1EvalAdd`,
  `Papers.arxiv_2509_13788.cg1EvalMult`: Challa–Gunta's first Reed–Muller FHE scheme
  (`main.tex:317–364`).
* `Papers.arxiv_2509_13788.rowScaledMatrix`, `Papers.arxiv_2509_13788.matrixPermOp`,
  `Papers.arxiv_2509_13788.matrixHadamard`, `Papers.arxiv_2509_13788.cg2Encrypt`,
  `Papers.arxiv_2509_13788.cg2RowSum`: Challa–Gunta's second (matrix) Reed–Muller FHE scheme
  (`main.tex:376–427`).

## Main results

* `Papers.arxiv_2509_13788.finrank_binaryReedMuller_eq_sum_choose` (`k = ∑_{i=0}^r choose m i`,
  `main.tex:311`).
* `Papers.arxiv_2509_13788.hammingMinDist_binaryReedMuller` (`d = 2^(m - r)`, `main.tex:311`).
* `Papers.arxiv_2509_13788.cg1_decrypt_encrypt`,
  `Papers.arxiv_2509_13788.cg1_evalAdd_correct`,
  `Papers.arxiv_2509_13788.cg1_evalMult_correct`, plus counterexamples
  `Papers.arxiv_2509_13788.cg1_higher_order_index_out_of_bounds` (`main.tex:345`) and
  `Papers.arxiv_2509_13788.cg1_anchor_mismatch_counterexample` (`main.tex:360`).
* `Papers.arxiv_2509_13788.cg2_decrypt_unique`,
  `Papers.arxiv_2509_13788.cg2_evalAdd_correct`,
  `Papers.arxiv_2509_13788.cg2_evalMult_correct`,
  `Papers.arxiv_2509_13788.challaGunta_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Matrix MvPolynomial TauCeti

/-! ### Binary Reed–Muller Dimension and Minimum Hamming Distance (`main.tex:305–316`) -/

section BinaryReedMuller

/-- The binary Reed–Muller code `RM(r, m)` over `ZMod 2`, recalled from `Cslib.Code.reedMuller`
(`main.tex:305–308`). -/
public abbrev binaryReedMuller (r m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  Cslib.Code.reedMuller (ZMod 2) m r

/-- Square-free monomial Boolean function `x ↦ ∏_{j ∈ S} x_j` on `(Fin m → ZMod 2)`. -/
def sqFreeMonomial (m : ℕ) (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ ∏ j ∈ S, x j

private lemma zmod2_pow_eq_self (a : ZMod 2) {e : ℕ} (he : e ≠ 0) : a ^ e = a := by
  fin_cases a
  · exact zero_pow he
  · exact one_pow e

private lemma sqFreeMonomial_mem_binaryReedMuller {r m : ℕ} {S : Finset (Fin m)}
    (hS : S.card ≤ r) :
    sqFreeMonomial m S ∈ binaryReedMuller r m := by
  refine Cslib.Code.mem_reedMuller.mpr
    ⟨∏ j ∈ S, MvPolynomial.X j, ?_, ?_⟩
  · calc
      (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).totalDegree
          ≤ ∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd S _
      _ = ∑ _j ∈ S, 1 := Finset.sum_congr rfl fun j _ ↦ MvPolynomial.totalDegree_X j
      _ = S.card := by simp
      _ ≤ r := hS
  · ext x
    simp [sqFreeMonomial]

private lemma linearIndependent_sqFreeMonomial (m : ℕ) :
    LinearIndependent (ZMod 2) (sqFreeMonomial m) := by
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hne
  push Not at hne
  let supp := s.filter fun S ↦ c S ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨S, hSs, hcS⟩ := hne
    exact ⟨S, Finset.mem_filter.mpr ⟨hSs, hcS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := supp.exists_min_image Finset.card hsupp_ne
  have hS₀_s : S₀ ∈ s := (Finset.mem_filter.mp hS₀_mem).1
  have hcS₀ : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀_mem).2
  let x₀ : Fin m → ZMod 2 := fun j ↦ if j ∈ S₀ then 1 else 0
  have heval := congr_fun hsum x₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : ∑ S ∈ s, c S * sqFreeMonomial m S x₀ = c S₀ := by
    rw [Finset.sum_eq_single S₀]
    · have hprod1 : sqFreeMonomial m S₀ x₀ = 1 := by
        simp [sqFreeMonomial, x₀]
      rw [hprod1, mul_one]
    · intro S hSs hSS₀
      by_cases hcS : c S = 0
      · simp [hcS]
      · have hS_mem : S ∈ supp := Finset.mem_filter.mpr ⟨hSs, hcS⟩
        have hcard : S₀.card ≤ S.card := hS₀_min S hS_mem
        have hnsub : ¬ S ⊆ S₀ := fun hsub ↦
          hSS₀ (Finset.eq_of_subset_of_card_le hsub hcard)
        rw [Finset.not_subset] at hnsub
        obtain ⟨j, hjS, hjS₀⟩ := hnsub
        have hprod0 : sqFreeMonomial m S x₀ = 0 := by
          unfold sqFreeMonomial
          exact Finset.prod_eq_zero hjS (by simp [x₀, hjS₀])
        rw [hprod0, mul_zero]
    · intro hnot
      exact absurd hS₀_s hnot
  rw [hsingle] at heval
  exact hcS₀ heval

private lemma span_sqFreeMonomial_eq_binaryReedMuller (r m : ℕ) :
    Submodule.span (ZMod 2)
      ((sqFreeMonomial m) '' {S : Finset (Fin m) | S.card ≤ r}) =
    binaryReedMuller r m := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    exact sqFreeMonomial_mem_binaryReedMuller hS
  · intro f hf
    obtain ⟨P, hPdeg, rfl⟩ := Cslib.Code.mem_reedMuller.mp hf
    have heq : (fun x ↦ MvPolynomial.eval x P) =
        ∑ d ∈ P.support, P.coeff d • sqFreeMonomial m d.support := by
      ext x
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial, sqFreeMonomial]
      congr 1
      rw [Finsupp.prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact zmod2_pow_eq_self (x j) (Finsupp.mem_support_iff.mp hj)
    rw [heq]
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨d.support, ?_, rfl⟩
    have h1 : d.support.card ≤ d.sum fun _ e ↦ e := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hne : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
      omega
    exact h1.trans ((MvPolynomial.le_totalDegree hd).trans hPdeg)

private lemma card_finset_card_le_eq_sum_choose (r m : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r).card =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  have hunion : (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r) =
      (Finset.range (r + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨i, hi, hcard⟩
      omega
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- Dimension formula for binary Reed–Muller codes (`main.tex:311`):
`dim(RM(r, m)) = ∑_{i=0}^r choose m i`. -/
theorem finrank_binaryReedMuller_eq_sum_choose (r m : ℕ) :
    Module.finrank (ZMod 2) (binaryReedMuller r m) =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  let idx := {S : Finset (Fin m) // S.card ≤ r}
  let v : idx → binaryReedMuller r m :=
    fun S ↦ ⟨sqFreeMonomial m S.1, sqFreeMonomial_mem_binaryReedMuller S.2⟩
  have hli : LinearIndependent (ZMod 2) v := by
    have hcomp : (binaryReedMuller r m).subtype ∘ v = (sqFreeMonomial m) ∘ Subtype.val := rfl
    have hli_sub : LinearIndependent (ZMod 2) ((sqFreeMonomial m) ∘ (Subtype.val : idx → _)) :=
      (linearIndependent_sqFreeMonomial m).comp Subtype.val Subtype.val_injective
    rw [← hcomp] at hli_sub
    exact LinearIndependent.of_comp (binaryReedMuller r m).subtype hli_sub
  have hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    intro ⟨f, hf⟩ _
    have hf' : f ∈ Submodule.span (ZMod 2)
        ((sqFreeMonomial m) '' {S : Finset (Fin m) | S.card ≤ r}) := by
      rw [span_sqFreeMonomial_eq_binaryReedMuller]
      exact hf
    have himg : (sqFreeMonomial m) '' {S : Finset (Fin m) | S.card ≤ r} =
        (binaryReedMuller r m).subtype '' Set.range v := by
      ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Submodule.coe_subtype,
        exists_exists_eq_and, v]
      constructor
      · rintro ⟨S, hS, rfl⟩; exact ⟨⟨S, hS⟩, rfl⟩
      · rintro ⟨⟨S, hS⟩, rfl⟩; exact ⟨S, hS, rfl⟩
    rw [himg, ← Submodule.map_span] at hf'
    obtain ⟨y, hy, hyEq⟩ := hf'
    have hyeq : y = ⟨f, hf⟩ := Subtype.ext hyEq
    exact hyeq ▸ hy
  let b : Module.Basis idx (ZMod 2) (binaryReedMuller r m) := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b, Fintype.card_subtype, card_finset_card_le_eq_sum_choose]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma finCons_zero_mem_binaryReedMuller {r m : ℕ}
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2} (hf : f ∈ binaryReedMuller r (m + 1)) :
    (fun x' : Fin m → ZMod 2 ↦ f (Fin.cons 0 x')) ∈ binaryReedMuller r m := by
  rw [← span_sqFreeMonomial_eq_binaryReedMuller] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨S, hS, rfl⟩
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hzero : (fun x' : Fin m → ZMod 2 ↦ sqFreeMonomial (m + 1) S (Fin.cons 0 x')) = 0 := by
        ext x'
        unfold sqFreeMonomial
        exact Finset.prod_eq_zero h0 (by simp)
      rw [hzero]
      exact Submodule.zero_mem _
    · let S' : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S
      have hcard : S'.card ≤ r := by
        have hinj : S'.image Fin.succ ⊆ S := by
          intro j hj
          rw [Finset.mem_image] at hj
          obtain ⟨i, hi, rfl⟩ := hj
          exact (Finset.mem_filter.mp hi).2
        calc
          S'.card = (S'.image Fin.succ).card :=
            (Finset.card_image_of_injective _ (Fin.succ_injective m)).symm
          _ ≤ S.card := Finset.card_le_card hinj
          _ ≤ r := hS
      have heq : (fun x' : Fin m → ZMod 2 ↦ sqFreeMonomial (m + 1) S (Fin.cons 0 x')) =
          sqFreeMonomial m S' := by
        ext x'
        have hS_eq : S = S'.image Fin.succ := by
          ext j
          simp only [Finset.mem_image, S', Finset.mem_filter, Finset.mem_univ, true_and]
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · simp [h0]
          · constructor
            · intro hj; exact ⟨i, hj, rfl⟩
            · rintro ⟨k, hk, hki⟩
              have := Fin.succ_injective m hki
              subst this
              exact hk
        unfold sqFreeMonomial
        rw [hS_eq, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective m h)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      rw [heq]
      exact sqFreeMonomial_mem_binaryReedMuller hcard
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul a g _ ih => exact Submodule.smul_mem _ a ih

private lemma finCons_diff_mem_binaryReedMuller {r m : ℕ}
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2} (hf : f ∈ binaryReedMuller (r + 1) (m + 1)) :
    (fun x' : Fin m → ZMod 2 ↦ f (Fin.cons 1 x') + f (Fin.cons 0 x')) ∈ binaryReedMuller r m := by
  rw [← span_sqFreeMonomial_eq_binaryReedMuller] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨S, hS, rfl⟩
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · let S' : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S
      have hS_eq : S = insert 0 (S'.image Fin.succ) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_image, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [h0]
        · constructor
          · intro hj; exact Or.inr ⟨i, hj, rfl⟩
          · rintro (habs | ⟨k, hk, hki⟩)
            · exact absurd habs (Fin.succ_ne_zero i)
            · have := Fin.succ_injective m hki
              subst this
              exact hk
      have hnotmem : (0 : Fin (m + 1)) ∉ S'.image Fin.succ := by
        simp
      have hcard : S'.card ≤ r := by
        have hS_le : S.card ≤ r + 1 := hS
        have hScard : S.card = S'.card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem hnotmem,
            Finset.card_image_of_injective _ (Fin.succ_injective m)]
        omega
      have heq : (fun x' : Fin m → ZMod 2 ↦
          sqFreeMonomial (m + 1) S (Fin.cons 1 x') +
            sqFreeMonomial (m + 1) S (Fin.cons 0 x')) = sqFreeMonomial m S' := by
        ext x'
        unfold sqFreeMonomial
        have h0_zero : ∏ j ∈ S, (Fin.cons (0 : ZMod 2) x') j = 0 :=
          Finset.prod_eq_zero h0 (by simp)
        rw [h0_zero, add_zero, hS_eq, Finset.prod_insert hnotmem, Fin.cons_zero, one_mul,
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective m h)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      rw [heq]
      exact sqFreeMonomial_mem_binaryReedMuller hcard
    · have hzero : (fun x' : Fin m → ZMod 2 ↦
          sqFreeMonomial (m + 1) S (Fin.cons 1 x') +
            sqFreeMonomial (m + 1) S (Fin.cons 0 x')) = 0 := by
        ext x'
        have hsame : sqFreeMonomial (m + 1) S (Fin.cons 1 x') =
            sqFreeMonomial (m + 1) S (Fin.cons 0 x') := by
          unfold sqFreeMonomial
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          refine Fin.cases (fun h ↦ absurd h h0) (fun i _ ↦ by simp) j hj
        rw [hsame]
        exact zmod2_add_self _
      rw [hzero]
      exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (fun x' : Fin m → ZMod 2 ↦
        (g₁ + g₂) (Fin.cons 1 x') + (g₁ + g₂) (Fin.cons 0 x')) =
        (fun x' ↦ g₁ (Fin.cons 1 x') + g₁ (Fin.cons 0 x')) +
        (fun x' ↦ g₂ (Fin.cons 1 x') + g₂ (Fin.cons 0 x')) := by
      ext x'
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul a g _ ih =>
    have heq : (fun x' : Fin m → ZMod 2 ↦
        (a • g) (Fin.cons 1 x') + (a • g) (Fin.cons 0 x')) =
        a • (fun x' ↦ g (Fin.cons 1 x') + g (Fin.cons 0 x')) := by
      ext x'
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem _ a ih

private lemma hammingNorm_finCons_split (m : ℕ) (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    hammingNorm f =
      hammingNorm (fun x' : Fin m → ZMod 2 ↦ f (Fin.cons 0 x')) +
      hammingNorm (fun x' : Fin m → ZMod 2 ↦ f (Fin.cons 1 x')) := by
  let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
    (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ZMod 2))
  have hcard : hammingNorm f =
      #(Finset.univ.filter fun p : ZMod 2 × (Fin m → ZMod 2) ↦ f (e p) ≠ 0) := by
    unfold hammingNorm
    refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ e.symm.injective h)
      (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa using hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hcard]
  have hsplit : (Finset.univ.filter fun p : ZMod 2 × (Fin m → ZMod 2) ↦ f (e p) ≠ 0) =
      ((Finset.univ.filter fun x' : Fin m → ZMod 2 ↦ f (Fin.cons 0 x') ≠ 0).image
        (fun x' ↦ ((0 : ZMod 2), x'))) ∪
      ((Finset.univ.filter fun x' : Fin m → ZMod 2 ↦ f (Fin.cons 1 x') ≠ 0).image
        (fun x' ↦ ((1 : ZMod 2), x'))) := by
    ext ⟨b, x'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq, exists_eq_right_right]
    have hb : b = 0 ∨ b = 1 := by
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hb with rfl | rfl
    · simp [e]
    · simp [e]
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    rfl
  · rw [Finset.disjoint_left]
    intro p hp0 hp1
    rw [Finset.mem_image] at hp0 hp1
    obtain ⟨_, _, rfl⟩ := hp0
    obtain ⟨_, _, h⟩ := hp1
    have h01 : (1 : ZMod 2) = 0 := (Prod.mk.inj h).1
    exact one_ne_zero h01

private lemma hammingNorm_ge_two_pow_binaryReedMuller :
    ∀ (m r : ℕ), r ≤ m → ∀ f ∈ binaryReedMuller r m, f ≠ 0 →
      2 ^ (m - r) ≤ hammingNorm f := by
  intro m
  induction m with
  | zero =>
    intro r hr f _ hf0
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.sub_zero, pow_zero]
    have hpos : 0 < hammingNorm f := hammingNorm_pos_iff.mpr hf0
    omega
  | succ m ih =>
    intro r hr f hf hf0
    rcases r with _ | r
    · -- `r = 0`: `f` is a nonzero constant function, so weight is `2^(m+1)`.
      rw [← span_sqFreeMonomial_eq_binaryReedMuller] at hf
      have hconst : ∀ x y : Fin (m + 1) → ZMod 2, f x = f y := by
        clear hf0
        induction hf using Submodule.span_induction with
        | mem g hg =>
          rcases hg with ⟨S, hS, rfl⟩
          have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
          subst hSe
          intro x y; simp [sqFreeMonomial]
        | zero => intro x y; rfl
        | add g₁ g₂ _ _ ih₁ ih₂ => intro x y; simp [ih₁ x y, ih₂ x y]
        | smul a g _ ihg => intro x y; simp [ihg x y]
      have hall : ∀ x : Fin (m + 1) → ZMod 2, f x ≠ 0 := by
        intro x hfx
        apply hf0
        ext y
        rw [hconst y x, hfx]
        rfl
      have hcard : hammingNorm f = Fintype.card (Fin (m + 1) → ZMod 2) := by
        unfold hammingNorm
        rw [Finset.filter_true_of_mem (fun x _ ↦ hall x), Finset.card_univ]
      rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.sub_zero]
    · by_cases hrm : r = m
      · subst hrm
        have hpos : 0 < hammingNorm f := hammingNorm_pos_iff.mpr hf0
        simp only [Nat.sub_self, pow_zero]
        omega
      · have hr_lt : r < m := by omega
        let u : (Fin m → ZMod 2) → ZMod 2 := fun x' ↦ f (Fin.cons 0 x')
        let u₁ : (Fin m → ZMod 2) → ZMod 2 := fun x' ↦ f (Fin.cons 1 x')
        let v : (Fin m → ZMod 2) → ZMod 2 := fun x' ↦ u₁ x' + u x'
        have hu_mem : u ∈ binaryReedMuller (r + 1) m := finCons_zero_mem_binaryReedMuller hf
        have hv_mem : v ∈ binaryReedMuller r m := finCons_diff_mem_binaryReedMuller hf
        have hsplit := hammingNorm_finCons_split m f
        change hammingNorm f = hammingNorm u + hammingNorm u₁ at hsplit
        by_cases hv0 : v = 0
        · have hu1_eq : u₁ = u := by
            ext x'
            have h0 := congr_fun hv0 x'
            simp only [v, Pi.zero_apply] at h0
            have hadd := congrArg (· + u x') h0
            simp only [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
            exact hadd
          have hu_ne : u ≠ 0 := by
            intro hu0
            apply hf0
            ext x
            have hcons : x = Fin.cons (x 0) (fun i ↦ x i.succ) := (Fin.cons_self_tail x).symm
            rw [hcons]
            have hx0 : x 0 = 0 ∨ x 0 = 1 := by
              generalize x 0 = b
              fin_cases b
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hx0 with hx0 | hx0
            · rw [hx0]
              exact congr_fun hu0 _
            · rw [hx0]
              have hu1_zero : u₁ = 0 := hu1_eq.trans hu0
              exact congr_fun hu1_zero _
          have hih := ih (r + 1) (by omega) u hu_mem hu_ne
          rw [hsplit, hu1_eq]
          have hexp : m + 1 - (r + 1) = (m - (r + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          omega
        · have hih := ih r (by omega) v hv_mem hv0
          have htri : hammingNorm v ≤ hammingNorm u + hammingNorm u₁ := by
            have hv_eq : v = u₁ + u := rfl
            rw [hv_eq, add_comm, ← card_vectorSupport_eq_hammingNorm,
              ← card_vectorSupport_eq_hammingNorm, ← card_vectorSupport_eq_hammingNorm]
            exact (Finset.card_le_card (vectorSupport_add_subset u u₁)).trans
              (Finset.card_union_le _ _)
          have hexp : m + 1 - (r + 1) = m - r := by omega
          rw [hexp, hsplit]
          omega

/-- Minimum Hamming distance of the binary Reed–Muller code `RM(r, m)` (`main.tex:311`):
for `0 ≤ r ≤ m`, `d(RM(r, m)) = 2^(m - r)`. -/
theorem hammingMinDist_binaryReedMuller {r m : ℕ} (hrm : r ≤ m) :
    (binaryReedMuller r m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (m - r) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < r
  have hScard : S.card = r := by
    have hbij : S.card = (Finset.range r).card := by
      refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, ?_, rfl⟩)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · rw [Finset.mem_range] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [hbij, Finset.card_range]
  let g : (Fin m → ZMod 2) → ZMod 2 := sqFreeMonomial m S
  have hg_mem : g ∈ binaryReedMuller r m := sqFreeMonomial_mem_binaryReedMuller hScard.le
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (fun _ ↦ 1)
    simp [g, sqFreeMonomial] at h1
  have hg_norm : hammingNorm g = 2 ^ (m - r) := by
    have hsupp : (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ g x ≠ 0) =
        (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ ∀ j ∈ S, x j = 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, sqFreeMonomial]
      constructor
      · intro hne j hj
        have hxj : x j ≠ 0 := fun h0 ↦ hne (Finset.prod_eq_zero hj h0)
        generalize hval : x j = a at hxj ⊢
        fin_cases a
        · exact absurd rfl hxj
        · rfl
      · intro hall
        rw [Finset.prod_eq_one hall]
        exact one_ne_zero
    unfold hammingNorm
    rw [hsupp]
    let rest := {j : Fin m // j ∉ S}
    have hrest_card : Fintype.card rest = m - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hScard]
    have hbij : (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ ∀ j ∈ S, x j = 1).card =
        Fintype.card (rest → ZMod 2) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ j ↦ x j.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y _ ↦ ?_)
      · have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        ext j
        by_cases hj : j ∈ S
        · rw [h1 j hj, h2 j hj]
        · exact congr_fun h ⟨j, hj⟩
      · refine ⟨fun j ↦ if hj : j ∈ S then 1 else y ⟨j, hj⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; simp [hj]
        · ext ⟨j, hj⟩; simp [hj]
    rw [hbij, Fintype.card_fun, ZMod.card, hrest_card]
  have hne_bot : binaryReedMuller r m ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hg_mem
    exact hg_ne hg_mem
  refine le_antisymm ?_ ?_
  · rw [← hg_norm]
    exact Set.hammingMinDist_le_hammingNorm (binaryReedMuller r m).zero_mem hg_mem hg_ne
  · have hne_sub : (binaryReedMuller r m).toAddSubgroup ≠ ⊥ := by
      intro hbot
      apply hne_bot
      exact Submodule.ext fun x ↦ by
        change x ∈ (binaryReedMuller r m).toAddSubgroup ↔
          x ∈ (⊥ : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2)).toAddSubgroup
        rw [hbot]; rfl
    have hle_sub :=
      (Set.le_hammingMinDist_iff_hammingNorm
        (E := (binaryReedMuller r m).toAddSubgroup) hne_sub).mpr
        (fun f hf hf0 ↦ hammingNorm_ge_two_pow_binaryReedMuller m r hrm f hf hf0)
    exact hle_sub

end BinaryReedMuller

/-! ### Challa–Gunta Scheme 1 (`main.tex:303–374`) -/

section ChallaGuntaScheme1

/-- First-order binary Reed–Muller codeword encoding of `p : Fin (m + 1) → ZMod 2`:
`w(a) = p 0 + ∑_{j < m} p (j.succ) * a j` (`main.tex:334`). -/
def cg1EncodeWord {m : ℕ} (p : Fin (m + 1) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun a ↦ p 0 + ∑ j : Fin m, p j.succ * a j

/-- Every word `cg1EncodeWord p` belongs to the first-order binary Reed–Muller code `RM(1, m)`. -/
theorem cg1EncodeWord_mem_binaryReedMuller {m : ℕ} (p : Fin (m + 1) → ZMod 2) :
    cg1EncodeWord p ∈ binaryReedMuller 1 m := by
  let P : MvPolynomial (Fin m) (ZMod 2) :=
    MvPolynomial.C (p 0) + ∑ j : Fin m, MvPolynomial.C (p j.succ) * MvPolynomial.X j
  refine Cslib.Code.mem_reedMuller.mpr ⟨P, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    calc
      (MvPolynomial.C (p j.succ) * (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2))).totalDegree
          ≤ (MvPolynomial.C (p j.succ)).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod 2)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  · ext a
    simp [P, cg1EncodeWord]

/-- Embeds a codeword `w : (Fin m → ZMod 2) → ZMod 2` into a ciphertext `c : Fin ℓ → ZMod 2`
by replacing the bits of random mask `u : Fin ℓ → ZMod 2` at the secret key locations
`K : (Fin m → ZMod 2) ↪ Fin ℓ` (`main.tex:336–338`). -/
def cg1Embed {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ)
    (w : (Fin m → ZMod 2) → ZMod 2) (u : Fin ℓ → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun i ↦ if h : ∃ a, K a = i then w (Classical.choose h) else u i

/-- Extracts the codeword at key locations `K` from a ciphertext `c`. -/
def cg1Extract {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ) (c : Fin ℓ → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 :=
  fun a ↦ c (K a)

/-- Extracting from `cg1Embed K w u` recovers `w` identically. -/
@[simp]
theorem cg1Extract_cg1Embed {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ)
    (w : (Fin m → ZMod 2) → ZMod 2) (u : Fin ℓ → ZMod 2) :
    cg1Extract K (cg1Embed K w u) = w := by
  ext a
  unfold cg1Extract cg1Embed
  split_ifs with hex
  · exact congrArg w (K.injective (Classical.choose_spec hex))
  · exact absurd ⟨a, rfl⟩ hex

/-- Challa–Gunta Scheme 1 decryption from extracted word `w` (`main.tex:342–346`, 0-indexed at
origin `0` and basis points `e_j = Pi.single j 1`): `p 0 = w 0`, `p (j + 1) = w 0 + w e_j`. -/
def cg1DecryptWord {m : ℕ} (w : (Fin m → ZMod 2) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  Fin.cases (w 0) (fun j ↦ w 0 + w (Pi.single j 1))

/-- Full ciphertext decryption for Challa–Gunta Scheme 1 (`main.tex:340–346`). -/
def cg1Decrypt {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ) (c : Fin ℓ → ZMod 2) :
    Fin (m + 1) → ZMod 2 :=
  cg1DecryptWord (cg1Extract K c)

/-- Homomorphic addition for Challa–Gunta Scheme 1: `c₃ = c₁ + c₂` (`main.tex:356`). -/
def cg1EvalAdd {ℓ : ℕ} (c₁ c₂ : Fin ℓ → ZMod 2) : Fin ℓ → ZMod 2 :=
  c₁ + c₂

/-- Homomorphic multiplication for Challa–Gunta Scheme 1 with anchor coordinate `anchor`
(`main.tex:360`): `z_i = x_i * y_i + x_i * y_anchor + y_i * x_anchor`. -/
def cg1EvalMult {ℓ : ℕ} (anchor : Fin ℓ) (c₁ c₂ : Fin ℓ → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun i ↦ c₁ i * c₂ i + c₁ i * c₂ anchor + c₂ i * c₁ anchor

/-- Decryption correctness for Challa–Gunta Scheme 1 (`main.tex:340–352`): decrypting any fresh
encryption of `p` recovers `p`. -/
theorem cg1_decrypt_encrypt {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ)
    (p : Fin (m + 1) → ZMod 2) (u : Fin ℓ → ZMod 2) :
    cg1Decrypt K (cg1Embed K (cg1EncodeWord p) u) = p := by
  rw [cg1Decrypt, cg1Extract_cg1Embed]
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [cg1DecryptWord, cg1EncodeWord]
  · simp only [cg1DecryptWord, Fin.cases_succ, cg1EncodeWord, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    have hsum : ∑ k : Fin m,
        p k.succ * (Pi.single (M := fun _ : Fin m ↦ ZMod 2) j 1 k) = p j.succ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, ← add_assoc, zmod2_add_self, zero_add]

/-- Additive homomorphic correctness for Challa–Gunta Scheme 1 (`main.tex:356`):
`cg1Decrypt K (c₁ + c₂) = cg1Decrypt K c₁ + cg1Decrypt K c₂` for all ciphertexts `c₁, c₂`. -/
theorem cg1_evalAdd_correct {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ)
    (c₁ c₂ : Fin ℓ → ZMod 2) :
    cg1Decrypt K (cg1EvalAdd c₁ c₂) = cg1Decrypt K c₁ + cg1Decrypt K c₂ := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [cg1Decrypt, cg1DecryptWord, cg1Extract, cg1EvalAdd]
  · simp only [cg1Decrypt, cg1DecryptWord, Fin.cases_succ, cg1Extract, cg1EvalAdd, Pi.add_apply]
    ring

/-- Multiplicative homomorphic correctness for Challa–Gunta Scheme 1 (`main.tex:358–362`):
with anchor `K 0`, `cg1Decrypt K (cg1EvalMult (K 0) c₁ c₂) = cg1Decrypt K c₁ ⊙ cg1Decrypt K c₂`
for all ciphertexts `c₁, c₂` (supporting arbitrary unbounded multiplication depth). -/
theorem cg1_evalMult_correct {m ℓ : ℕ} (K : (Fin m → ZMod 2) ↪ Fin ℓ)
    (c₁ c₂ : Fin ℓ → ZMod 2) :
    cg1Decrypt K (cg1EvalMult (K 0) c₁ c₂) =
      hadamardProd (cg1Decrypt K c₁) (cg1Decrypt K c₂) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [cg1Decrypt, cg1DecryptWord, Fin.cases_zero, cg1Extract, cg1EvalMult,
      hadamardProd_apply]
    have h2 : c₁ (K 0) * c₂ (K 0) + c₁ (K 0) * c₂ (K 0) = 0 := zmod2_add_self _
    rw [h2, zero_add, mul_comm]
  · simp only [cg1Decrypt, cg1DecryptWord, Fin.cases_succ, cg1Extract, cg1EvalMult,
      hadamardProd_apply]
    have h0 : c₁ (K 0) * c₂ (K 0) + c₁ (K 0) * c₂ (K 0) = 0 := zmod2_add_self _
    rw [h0, zero_add]
    ring

/-- Counterexample documenting `main.tex:345` for higher-order Reed–Muller codes (`2 ≤ r ≤ m`):
the dimension `k = ∑_{i=0}^r choose m i` satisfies `k ≥ m + 2`, so the decryption index
`2^(k - 1)` exceeds the codeword length `n = 2^m`. -/
theorem cg1_higher_order_index_out_of_bounds {r m : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) :
    2 ^ m < 2 ^ ((∑ i ∈ Finset.range (r + 1), m.choose i) - 1) := by
  have hk : m + 2 ≤ ∑ i ∈ Finset.range (r + 1), m.choose i := by
    have hsub : Finset.range 3 ⊆ Finset.range (r + 1) := Finset.range_mono (by omega)
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i ↦ m.choose i)
    have h3 : ∑ i ∈ Finset.range 3, m.choose i = m.choose 0 + m.choose 1 + m.choose 2 := by
      simp [Finset.sum_range_succ]
    have hc2 : 1 ≤ m.choose 2 := Nat.choose_pos (by omega)
    rw [h3, Nat.choose_zero_right, Nat.choose_one_right] at hle
    omega
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- Counterexample documenting `main.tex:360`: when ciphertext index `0` is NOT the anchor `K 0`
and holds a random mask bit `1`, evaluating `z_i = x_i y_i + x_i y_0 + y_i x_0` using position `0`
corrupts decryption of `(1, 0) ⊙ (0, 0) = (0, 0)` to a nonzero vector. -/
theorem cg1_anchor_mismatch_counterexample :
    ∃ (K : (Fin 1 → ZMod 2) ↪ Fin 3) (u₁ u₂ : Fin 3 → ZMod 2),
      let p₁ : Fin 2 → ZMod 2 := ![1, 0]
      let p₂ : Fin 2 → ZMod 2 := ![0, 0]
      let c₁ := cg1Embed K (cg1EncodeWord p₁) u₁
      let c₂ := cg1Embed K (cg1EncodeWord p₂) u₂
      cg1Decrypt K (cg1EvalMult (0 : Fin 3) c₁ c₂) ≠ hadamardProd p₁ p₂ := by
  let K : (Fin 1 → ZMod 2) ↪ Fin 3 :=
    ⟨fun a ↦ if a 0 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, by
      intro a b hab
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have ha : a 0 = 0 ∨ a 0 = 1 := by
        generalize a 0 = x; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
      have hb : b 0 = 0 ∨ b 0 = 1 := by
        generalize b 0 = y; fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
      dsimp only at hab
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab
      · rw [ha, hb]⟩
  refine ⟨K, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  intro p₁ p₂ c₁ c₂ hEq
  have h0 := congr_fun hEq 0
  have hc1_K0 : c₁ (K 0) = 1 := by
    have := congr_fun (cg1Extract_cg1Embed K (cg1EncodeWord p₁) (fun _ ↦ 1)) 0
    simpa [cg1Extract, cg1EncodeWord, p₁] using this
  have hc2_K0 : c₂ (K 0) = 0 := by
    have := congr_fun (cg1Extract_cg1Embed K (cg1EncodeWord p₂) (fun _ ↦ 1)) 0
    simpa [cg1Extract, cg1EncodeWord, p₂] using this
  have hnot0 : ¬ ∃ a, K a = (0 : Fin 3) := by
    rintro ⟨a, ha⟩
    have ha' : (if a 0 = 0 then (⟨1, by omega⟩ : Fin 3) else ⟨2, by omega⟩) = 0 := ha
    split_ifs at ha'
    · exact absurd (congrArg Fin.val ha') (by norm_num)
    · exact absurd (congrArg Fin.val ha') (by norm_num)
  have hc1_0 : c₁ 0 = 1 := by simp [c₁, cg1Embed, hnot0]
  have hc2_0 : c₂ 0 = 1 := by simp [c₂, cg1Embed, hnot0]
  simp only [cg1Decrypt, cg1DecryptWord, Fin.cases_zero, cg1Extract, cg1EvalMult,
    hadamardProd_apply, hc1_K0, hc2_K0, hc1_0, hc2_0, p₁, p₂, Matrix.cons_val_zero, mul_zero,
    mul_one, zero_add] at h0
  exact one_ne_zero h0

end ChallaGuntaScheme1

/-! ### Challa–Gunta Scheme 2: Matrix Reed–Muller FHE (`main.tex:376–427`) -/

section ChallaGuntaScheme2

/-- The message-scaled generator matrix `m × G_rm ∈ F_2^{k × n}` whose `i`-th row is `m i • G_i`
(`main.tex:378`). -/
def rowScaledMatrix {k n : ℕ} (m : Fin k → ZMod 2) (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ m i * G i j

/-- Entrywise evaluation of `rowScaledMatrix`. -/
@[simp]
theorem rowScaledMatrix_apply {k n : ℕ} (m : Fin k → ZMod 2)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (i : Fin k) (j : Fin n) :
    rowScaledMatrix m G i j = m i * G i j := by
  rfl

/-- Summing the rows of `m × G_rm` produces the codeword `m ᵥ* G_rm` (`main.tex:378`). -/
theorem sum_rows_rowScaledMatrix {k n : ℕ} (m : Fin k → ZMod 2)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (fun j : Fin n ↦ ∑ i : Fin k, rowScaledMatrix m G i j) = m ᵥ* G := by
  ext j
  simp [rowScaledMatrix, vecMul, dotProduct]

/-- Entrywise Hadamard product of matrices over `ZMod 2` (`main.tex:423`). -/
def matrixHadamard {k n : ℕ} (A B : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ A i j * B i j

/-- Entrywise evaluation of `matrixHadamard`. -/
@[simp]
theorem matrixHadamard_apply {k n : ℕ} (A B : Matrix (Fin k) (Fin n) (ZMod 2))
    (i : Fin k) (j : Fin n) :
    matrixHadamard A B i j = A i j * B i j := by
  rfl

/-- Coordinate permutation operator `σ_S : F_2^{k × n} → F_2^{k × n}` associated with a
permutation key `S : Equiv.Perm (Fin k × Fin n)` (`main.tex:385–389`):
`(σ_S W)(S(i', j')) = W(i', j')`. -/
def matrixPermOp {k n : ℕ} (S : Equiv.Perm (Fin k × Fin n))
    (W : Matrix (Fin k) (Fin n) (ZMod 2)) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ W (S.symm (i, j)).1 (S.symm (i, j)).2

/-- Defining permutation identity `(σ_S W)(S(i', j')) = W(i', j')` (`main.tex:387`). -/
theorem matrixPermOp_apply_perm {k n : ℕ} (S : Equiv.Perm (Fin k × Fin n))
    (W : Matrix (Fin k) (Fin n) (ZMod 2)) (i' : Fin k) (j' : Fin n) :
    matrixPermOp S W (S (i', j')).1 (S (i', j')).2 = W i' j' := by
  simp [matrixPermOp]

/-- `matrixPermOp S.symm` is a left inverse to `matrixPermOp S` (`main.tex:411–413`). -/
@[simp]
theorem matrixPermOp_symm_apply {k n : ℕ} (S : Equiv.Perm (Fin k × Fin n))
    (W : Matrix (Fin k) (Fin n) (ZMod 2)) :
    matrixPermOp S.symm (matrixPermOp S W) = W := by
  ext i j
  simp [matrixPermOp]

/-- `matrixPermOp S` is additive. -/
theorem matrixPermOp_add {k n : ℕ} (S : Equiv.Perm (Fin k × Fin n))
    (W₁ W₂ : Matrix (Fin k) (Fin n) (ZMod 2)) :
    matrixPermOp S (W₁ + W₂) = matrixPermOp S W₁ + matrixPermOp S W₂ := by
  ext i j
  simp [matrixPermOp]

/-- `matrixPermOp S` preserves entrywise Hadamard multiplication. -/
theorem matrixPermOp_hadamard {k n : ℕ} (S : Equiv.Perm (Fin k × Fin n))
    (W₁ W₂ : Matrix (Fin k) (Fin n) (ZMod 2)) :
    matrixPermOp S (matrixHadamard W₁ W₂) =
      matrixHadamard (matrixPermOp S W₁) (matrixPermOp S W₂) := by
  ext i j
  simp [matrixPermOp, matrixHadamard]

/-- Error-matrix support condition: every row `e_i` of `E` has `supp(e_i) ⊆ S₁`
(`main.tex:382, 405`). -/
def ErrorMatrixSupportedIn {k n : ℕ} (S₁ : Finset (Fin n))
    (E : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  ∀ i : Fin k, vectorSupport (E.row i) ⊆ S₁

/-- Challa–Gunta Scheme 2 encryption: `C = σ_{S₂}(m × G_rm + E)` (`main.tex:408`). -/
def cg2Encrypt {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S₂ : Equiv.Perm (Fin k × Fin n)) (m : Fin k → ZMod 2)
    (E : Matrix (Fin k) (Fin n) (ZMod 2)) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  matrixPermOp S₂ (rowScaledMatrix m G + E)

/-- Challa–Gunta Scheme 2 pre-decoding vector `w = w₁ + … + w_k` obtained by applying `σ_{S₂}⁻¹`
and summing the `k` rows (`main.tex:413–415`). -/
def cg2RowSum {k n : ℕ} (S₂ : Equiv.Perm (Fin k × Fin n))
    (C : Matrix (Fin k) (Fin n) (ZMod 2)) : Fin n → ZMod 2 :=
  fun j ↦ ∑ i : Fin k, matrixPermOp S₂.symm C i j

/-- Decryption correctness for Challa–Gunta Scheme 2 (`main.tex:411–415`):
if `G` has linearly independent rows, `2 * S₁.card < d(G.generatedBy)`, and `E` is supported in
`S₁`, then `m ᵥ* G` is the unique codeword in `G.generatedBy` within Hamming distance `< d / 2`
of `cg2RowSum S₂ (cg2Encrypt G S₂ m E)`, uniquely recovering `m`. -/
theorem cg2_decrypt_unique {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : LinearIndependent (ZMod 2) G.row) {S₁ : Finset (Fin n)}
    (hS₁ : 2 * S₁.card < (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist)
    (S₂ : Equiv.Perm (Fin k × Fin n)) (m : Fin k → ZMod 2)
    {E : Matrix (Fin k) (Fin n) (ZMod 2)} (hE : ErrorMatrixSupportedIn S₁ E) :
    let w := cg2RowSum S₂ (cg2Encrypt G S₂ m E)
    2 * hammingDist w (m ᵥ* G) < (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist ∧
    ∀ m' : Fin k → ZMod 2,
      2 * hammingDist w (m' ᵥ* G) < (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist →
      m' = m := by
  intro w
  let eSum : Fin n → ZMod 2 := fun j ↦ ∑ i : Fin k, E i j
  have hw_eq : w = m ᵥ* G + eSum := by
    ext j
    simp only [w, cg2RowSum, cg2Encrypt, matrixPermOp_symm_apply, Matrix.add_apply,
      Finset.sum_add_distrib, Pi.add_apply, eSum]
    rw [← sum_rows_rowScaledMatrix m G]
  have heSum_supp : vectorSupport eSum ⊆ S₁ := by
    have heq : eSum = ∑ i : Fin k, E.row i := by
      ext j
      rw [Finset.sum_apply]
      rfl
    rw [heq]
    exact vectorSupport_sum_subset Finset.univ E.row S₁ fun i _ ↦ hE i
  have hdist_le : hammingDist w (m ᵥ* G) ≤ S₁.card := by
    have hdist_eq : hammingDist w (m ᵥ* G) = hammingNorm eSum := by
      rw [hw_eq, hammingDist_eq_hammingNorm]
      have hsub : -(m ᵥ* G + eSum) + m ᵥ* G = eSum := by
        ext j
        have hadd := zmod2_add_self (eSum j)
        have hneg : -eSum j = eSum j := neg_eq_iff_add_eq_zero.mpr hadd
        simp only [Pi.add_apply, Pi.neg_apply, neg_add]
        rw [add_comm (-((m ᵥ* G) j)), add_assoc, neg_add_cancel, add_zero, hneg]
      rw [hsub]
    rw [hdist_eq, ← card_vectorSupport_eq_hammingNorm]
    exact Finset.card_le_card heSum_supp
  have hdist_lt : 2 * hammingDist w (m ᵥ* G) <
      (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist := by
    omega
  refine ⟨hdist_lt, fun m' hm' ↦ ?_⟩
  have hcw_eq : m' ᵥ* G = m ᵥ* G :=
    eq_of_two_mul_hammingDist_lt_minDist
      (Matrix.mem_generatedBy_iff.mpr ⟨m', rfl⟩)
      (Matrix.mem_generatedBy_iff.mpr ⟨m, rfl⟩)
      hm' hdist_lt
  have hlin : ∑ i : Fin k, m' i • G.row i = ∑ i : Fin k, m i • G.row i := by
    ext j
    have h1 := congr_fun hcw_eq j
    simpa [vecMul, dotProduct, Matrix.row, Finset.sum_apply, smul_eq_mul] using h1
  have hsub : ∑ i : Fin k, (m' i - m i) • G.row i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hlin, sub_self]
  ext i
  have hi := linearIndependent_iff'.mp hG Finset.univ (fun r ↦ m' r - m r) hsub i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp hi

/-- Additive homomorphic correctness for Challa–Gunta Scheme 2 (`main.tex:419`):
the sum `C₁ + C₂` is an encryption of `m₁ + m₂` with error matrix `E₁ + E₂` still supported
inside `S₁`. -/
theorem cg2_evalAdd_correct {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {S₁ : Finset (Fin n)} (S₂ : Equiv.Perm (Fin k × Fin n))
    (m₁ m₂ : Fin k → ZMod 2) {E₁ E₂ : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hE₁ : ErrorMatrixSupportedIn S₁ E₁) (hE₂ : ErrorMatrixSupportedIn S₁ E₂) :
    cg2Encrypt G S₂ m₁ E₁ + cg2Encrypt G S₂ m₂ E₂ =
      cg2Encrypt G S₂ (m₁ + m₂) (E₁ + E₂) ∧
    ErrorMatrixSupportedIn S₁ (E₁ + E₂) := by
  refine ⟨?_, ?_⟩
  · unfold cg2Encrypt
    rw [← matrixPermOp_add]
    congr 1
    ext i j
    simp only [Matrix.add_apply, rowScaledMatrix_apply, Pi.add_apply]
    ring
  · intro i
    have hrow : (E₁ + E₂).row i = E₁.row i + E₂.row i := rfl
    rw [hrow]
    exact (vectorSupport_add_subset _ _).trans (Finset.union_subset (hE₁ i) (hE₂ i))

/-- Multiplicative homomorphic correctness for Challa–Gunta Scheme 2 (`main.tex:421–425`):
the entrywise Hadamard product `C₁ ⊙ C₂` is an encryption of `m₁ ⊙ m₂` with an error matrix `E₃`
still supported inside `S₁` (using idempotence `a^2 = a` in `ZMod 2`). -/
theorem cg2_evalMult_correct {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {S₁ : Finset (Fin n)} (S₂ : Equiv.Perm (Fin k × Fin n))
    (m₁ m₂ : Fin k → ZMod 2) {E₁ E₂ : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hE₁ : ErrorMatrixSupportedIn S₁ E₁) (hE₂ : ErrorMatrixSupportedIn S₁ E₂) :
    ∃ E₃ : Matrix (Fin k) (Fin n) (ZMod 2),
      matrixHadamard (cg2Encrypt G S₂ m₁ E₁) (cg2Encrypt G S₂ m₂ E₂) =
        cg2Encrypt G S₂ (hadamardProd m₁ m₂) E₃ ∧
      ErrorMatrixSupportedIn S₁ E₃ := by
  let E₃ : Matrix (Fin k) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦
      m₁ i * G i j * E₂ i j + m₂ i * G i j * E₁ i j + E₁ i j * E₂ i j
  refine ⟨E₃, ?_, ?_⟩
  · unfold cg2Encrypt
    rw [← matrixPermOp_hadamard]
    congr 1
    ext i j
    simp only [matrixHadamard_apply, Matrix.add_apply, rowScaledMatrix_apply, hadamardProd_apply,
      E₃, Matrix.of_apply]
    have hGsq : G i j * G i j = G i j := by
      have := zmod2_pow_eq_self (G i j) (show 2 ≠ 0 by omega)
      simpa [sq] using this
    calc
      (m₁ i * G i j + E₁ i j) * (m₂ i * G i j + E₂ i j)
          = m₁ i * m₂ i * (G i j * G i j) +
            (m₁ i * G i j * E₂ i j + m₂ i * G i j * E₁ i j + E₁ i j * E₂ i j) := by ring
      _ = m₁ i * m₂ i * G i j +
            (m₁ i * G i j * E₂ i j + m₂ i * G i j * E₁ i j + E₁ i j * E₂ i j) := by rw [hGsq]
  · intro i j hj
    simp only [mem_vectorSupport_iff, Matrix.row, E₃, Matrix.of_apply] at hj
    by_contra hjS
    have h1 : E₁ i j = 0 := by
      by_contra hne
      exact hjS (hE₁ i (mem_vectorSupport_iff.mpr hne))
    have h2 : E₂ i j = 0 := by
      by_contra hne
      exact hjS (hE₂ i (mem_vectorSupport_iff.mpr hne))
    exact hj (by simp [h1, h2])

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Challa–Gunta's schemes on the binary Reed–Muller code `RM(1, 3)`
(`[8, 4, 4]`-code): dimension `4`, minimum Hamming distance `4`, bad-location set `S₁ = {0}` of
cardinality `1 < d / 2 = 2`, nontrivial permutation `S₂`, and nonzero error matrices `E₁, E₂`. -/
theorem challaGunta_nonvacuity_witness :
    Module.finrank (ZMod 2) (binaryReedMuller 1 3) = 4 ∧
    (binaryReedMuller 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 ∧
    ∃ (G : Matrix (Fin 4) (Fin 8) (ZMod 2)) (S₁ : Finset (Fin 8))
      (S₂ : Equiv.Perm (Fin 4 × Fin 8)) (E : Matrix (Fin 4) (Fin 8) (ZMod 2)),
      LinearIndependent (ZMod 2) G.row ∧
      2 * S₁.card < (G.generatedBy : Set (Fin 8 → ZMod 2)).hammingMinDist ∧
      S₁.Nonempty ∧ S₂ ≠ Equiv.refl _ ∧ E ≠ 0 ∧ ErrorMatrixSupportedIn S₁ E := by
  have hdim : Module.finrank (ZMod 2) (binaryReedMuller 1 3) = 4 := by
    rw [finrank_binaryReedMuller_eq_sum_choose]
    decide
  have hdist : (binaryReedMuller 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
    rw [hammingMinDist_binaryReedMuller (by omega)]
    norm_num
  refine ⟨hdim, hdist, ?_⟩
  let e : Fin 8 ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun k j ↦ if (k.1 / 2 ^ j.1) % 2 = 1 then 1 else 0
      invFun := fun a ↦ ⟨(a 0).val + 2 * (a 1).val + 4 * (a 2).val, by
        have h0 : (a 0).val < 2 := ZMod.val_lt (a 0)
        have h1 : (a 1).val < 2 := ZMod.val_lt (a 1)
        have h2 : (a 2).val < 2 := ZMod.val_lt (a 2)
        omega⟩
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun a ↦ by
        ext j
        have h0 : a 0 = 0 ∨ a 0 = 1 := by
          generalize a 0 = b; fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
        have h1 : a 1 = 0 ∨ a 1 = 1 := by
          generalize a 1 = b; fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
        have h2 : a 2 = 0 ∨ a 2 = 1 := by
          generalize a 2 = b; fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          fin_cases j <;> simp [h0, h1, h2, ZMod.val_one] }
  let G : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
    Matrix.of fun i k ↦
      Fin.cases (1 : ZMod 2) (fun j : Fin 3 ↦ e k j) i
  have hG_gen : G.generatedBy =
      (binaryReedMuller 1 3).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap := by
    apply le_antisymm
    · rw [Matrix.generatedBy_le_iff]
      intro i
      refine Submodule.mem_map.mpr ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · refine ⟨fun _ ↦ 1, sqFreeMonomial_mem_binaryReedMuller (S := ∅) (by simp), ?_⟩
        ext k; simp [G, Matrix.row]
      · refine ⟨sqFreeMonomial 3 {j}, sqFreeMonomial_mem_binaryReedMuller (by simp), ?_⟩
        ext k; simp [G, Matrix.row, sqFreeMonomial]
    · rintro _ ⟨f, hf, rfl⟩
      rw [← span_sqFreeMonomial_eq_binaryReedMuller] at hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨S, hS, rfl⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
        · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
          subst hSe
          have hrow : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e) (sqFreeMonomial 3 ∅) =
              G.row 0 := by
            ext k; simp [G, Matrix.row, sqFreeMonomial]
          rw [LinearEquiv.coe_toLinearMap, hrow]
          exact Matrix.row_mem_generatedBy G 0
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          have hrow : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e) (sqFreeMonomial 3 {j}) =
              G.row j.succ := by
            ext k; simp [G, Matrix.row, sqFreeMonomial]
          rw [LinearEquiv.coe_toLinearMap, hrow]
          exact Matrix.row_mem_generatedBy G j.succ
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul a g _ ih => rw [map_smul]; exact Submodule.smul_mem _ a ih
  have hG_dist : (G.generatedBy : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
    rw [hG_gen]
    have himg : ((binaryReedMuller 1 3).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap : Set (Fin 8 → ZMod 2)) =
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e) ''
          (binaryReedMuller 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)) := rfl
    rw [himg, Set.hammingMinDist_image _ (fun x _ y _ _ ↦ ?_)]
    · exact hdist
    · unfold hammingDist
      refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun a ha ↦ ⟨e.symm a, ?_, e.apply_symm_apply a⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        change x (e (e.symm a)) ≠ y (e (e.symm a))
        rw [e.apply_symm_apply]
        exact ha
  have hG_li : LinearIndependent (ZMod 2) G.row := by
    have hrank : Gᵀ.rank = 4 := by
      rw [Matrix.rank_transpose, ← Matrix.finrank_generatedBy, hG_gen,
        LinearEquiv.finrank_map_eq, hdim]
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.col_transpose] at hrank
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      (by simpa [Set.finrank] using hrank.symm)
  let S₁ : Finset (Fin 8) := {0}
  let S₂ : Equiv.Perm (Fin 4 × Fin 8) := Equiv.swap (0, 0) (0, 1)
  let E : Matrix (Fin 4) (Fin 8) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨G, S₁, S₂, E, hG_li, ?_, ⟨0, Finset.mem_singleton_self 0⟩, ?_, ?_, ?_⟩
  · rw [hG_dist]; simp [S₁]
  · intro h1
    have h00 := Equiv.congr_fun h1 (0, 0)
    simp [S₂] at h00
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [E] at h00
  · intro i j hj
    simp only [mem_vectorSupport_iff, Matrix.row, E, Matrix.of_apply] at hj
    split_ifs at hj with h
    · exact Finset.mem_singleton.mpr h.2
    · exact absurd rfl hj

end ChallaGuntaScheme2

end Papers.arxiv_2509_13788
