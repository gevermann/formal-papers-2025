module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_19141.Basic

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Lower Bound for Splitting Degrees of Iterated Polynomials

This module formalizes Remark 1.1 (`\label{thm:rmk}`) of Reis (arXiv:2502.19141) under standard
Lean axioms:
* If $F \in K[X]$ over a finite field $K$ is nonconstant and not exceptional for iteration
  (`¬ IsExceptionalIterPoly K F`), then there exists $c > 0$ such that for all $n \ge 1$,
  $F^{(n)}$ has an irreducible factor of degree at least $c n$, and hence
  $s_F(n) / n \ge c$.
* Conversely, if $F$ is exceptional (`IsExceptionalIterPoly K F`), then $s_F(n) = 1$ for all
  $n \ge 1$.

## Main declarations

* `distinctRootCount`, `distinctRootCount_def`: number of distinct roots in `AlgebraicClosure K`.
* `distinctRootCount_polyIterate_lower`: $2^{n-2} + 1 \le \mathrm{distinctRootCount}(F^{(n)})$ for
  nonconstant non-exceptional $F$ and $n \ge 2$.
* `exists_irred_factor_natDegree_ge_of_not_exceptional`: existence of $c > 0$ and an irreducible
  factor of $F^{(n)}$ of degree at least $c n$.
* `exists_splittingDegIter_ge_of_not_exceptional`,
  `exists_splittingDegIter_div_ge_of_not_exceptional`,
  `exists_irred_and_splittingDegIter_lower_of_not_exceptional`: linear lower bound on $s_F(n)$.
* `splittingDegIter_eq_one_of_isExceptionalIterPoly`: $s_F(n) = 1$ for exceptional polynomials.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

/-! ### 1. Distinct Root Count and Contract/Expand Decomposition -/

section ExpandDecomposition

/-- Number of distinct roots of $P \in K[X]$ in `AlgebraicClosure K`. -/
noncomputable def distinctRootCount (K : Type*) [Field K] (P : K[X]) : ℕ :=
  (P.rootSet (AlgebraicClosure K)).ncard

/-- Definitional unfolding of `distinctRootCount`. -/
theorem distinctRootCount_def (K : Type*) [Field K] (P : K[X]) :
    distinctRootCount K P = (P.rootSet (AlgebraicClosure K)).ncard := rfl

private lemma exists_expand_derivative_ne_zero_aux {K : Type*} [Field K] [Finite K] :
    ∀ (n : ℕ) (P : K[X]), P.natDegree = n → 1 ≤ P.natDegree →
      ∃ (h : ℕ) (G : K[X]), G.derivative ≠ 0 ∧ 1 ≤ G.natDegree ∧
        P = expand K (ringChar K ^ h) G := by
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  have _ : CharP K (ringChar K) := ringChar.charP K
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hPdeg
    by_cases hd : P.derivative = 0
    · let Q := contract (ringChar K) P
      have hPQ : expand K (ringChar K) Q = P := expand_contract (ringChar K) hd hp.ne_zero
      have hdeg_eq : P.natDegree = Q.natDegree * ringChar K := by
        rw [← hPQ, natDegree_expand]
      have hQdeg : 1 ≤ Q.natDegree := by
        by_contra h0
        have h0' : Q.natDegree = 0 := by omega
        rw [h0', zero_mul] at hdeg_eq; omega
      have hQlt : Q.natDegree < n := by
        rw [← hn, hdeg_eq]; exact lt_mul_of_one_lt_right hQdeg hp.one_lt
      obtain ⟨h, G, hGd, hGdeg, hQG⟩ := ih Q.natDegree hQlt Q rfl hQdeg
      refine ⟨h + 1, G, hGd, hGdeg, ?_⟩
      rw [← hPQ, hQG, ← expand_mul, ← pow_succ']
    · exact ⟨0, P, hd, hPdeg, by simp⟩

private lemma exists_expand_derivative_ne_zero {K : Type*} [Field K] [Finite K] {F : K[X]}
    (hdeg : 1 ≤ F.natDegree) (hF : ¬ IsExceptionalIterPoly K F) :
    ∃ (h : ℕ) (G : K[X]), G.derivative ≠ 0 ∧ 2 ≤ G.natDegree ∧
      F = expand K (ringChar K ^ h) G := by
  obtain ⟨h, G, hGd, hGdeg, hFG⟩ :=
    exists_expand_derivative_ne_zero_aux F.natDegree F rfl hdeg
  refine ⟨h, G, hGd, ?_, hFG⟩
  by_contra hlt
  have hle1 : G.natDegree ≤ 1 := by omega
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hle1
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, C_0, zero_mul, zero_add, natDegree_C] at hGdeg
    omega
  have hF_eq : F = C a * X ^ (ringChar K ^ h) + C b := by
    simpa only [map_add, map_mul, expand_C, expand_X] using hFG
  exact hF ⟨a, ha0, ringChar K ^ h, b, hF_eq, Or.inr ⟨h, rfl⟩⟩

end ExpandDecomposition

/-! ### 2. Single-Preimage Uniqueness and Exponential Lower Bound -/

section PreimageBounds

private lemma eq_C_mul_X_sub_C_pow_of_ncard_le_one {L : Type*} [Field L] [IsAlgClosed L]
    {P : L[X]} (hP : 2 ≤ P.natDegree) (hcard : (P.rootSet L).ncard ≤ 1)
    {u : L} (hu : P.IsRoot u) :
    P = C P.leadingCoeff * (X - C u) ^ P.natDegree := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP; omega
  have hu_mem : u ∈ P.rootSet L := mem_rootSet.mpr ⟨hP0, hu⟩
  have hroots : P.roots = Multiset.replicate P.roots.card u := by
    refine Multiset.eq_replicate_card.mpr fun x hx ↦ ?_
    have hx_mem : x ∈ P.rootSet L := mem_rootSet.mpr ⟨hP0, (mem_roots hP0).mp hx⟩
    by_contra hne
    have h2 : ({x, u} : Set L).ncard ≤ (P.rootSet L).ncard := by
      refine Set.ncard_le_ncard (fun z hz ↦ ?_) (P.rootSet_finite L)
      rcases hz with rfl | rfl <;> assumption
    rw [Set.ncard_pair hne] at h2; omega
  have hprod : (P.roots.map (X - C ·)).prod = (X - C u) ^ P.natDegree := by
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate,
      IsAlgClosed.card_roots_eq_natDegree]
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, hprod]

private lemma ncard_rootSet_sub_C_ge_one {L : Type*} [Field L] [IsAlgClosed L]
    (G_L : L[X]) (hG : 2 ≤ G_L.natDegree) (α : L) :
    1 ≤ ((G_L - C α).rootSet L).ncard := by
  have hdeg : (G_L - C α).natDegree = G_L.natDegree := natDegree_sub_C
  have hpos : 0 < (G_L - C α).natDegree := by omega
  have hne : G_L - C α ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hpos; omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (G_L - C α) (natDegree_pos_iff_degree_pos.mp hpos).ne'
  exact (Set.ncard_pos (rootSet_finite (G_L - C α) L)).mpr ⟨u, mem_rootSet.mpr ⟨hne, hu⟩⟩

private lemma eq_of_ncard_rootSet_sub_C_lt_two {L : Type*} [Field L] [IsAlgClosed L]
    {G_L : L[X]} (hGd : G_L.derivative ≠ 0) (hG : 2 ≤ G_L.natDegree) {α β : L}
    (hα : ((G_L - C α).rootSet L).ncard < 2) (hβ : ((G_L - C β).rootSet L).ncard < 2) :
    α = β := by
  have hG0 : G_L ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hG; omega
  let k := G_L.natDegree
  let a := G_L.leadingCoeff
  have hsub_deg (z : L) : (G_L - C z).natDegree = k := natDegree_sub_C
  have hsub_lc (z : L) : (G_L - C z).leadingCoeff = a := by
    simp only [leadingCoeff, hsub_deg, coeff_sub, coeff_C, show k ≠ 0 by omega, ↓reduceIte,
      sub_zero, k, a]
  have hsub_deg_pos (z : L) : (G_L - C z).degree ≠ 0 := by
    refine (natDegree_pos_iff_degree_pos.mp ?_).ne'
    rw [hsub_deg]; omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (G_L - C α) (hsub_deg_pos α)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root (G_L - C β) (hsub_deg_pos β)
  have hPα := eq_C_mul_X_sub_C_pow_of_ncard_le_one
    (by rw [hsub_deg]; exact hG) (by omega) hu
  have hPβ := eq_C_mul_X_sub_C_pow_of_ncard_le_one
    (by rw [hsub_deg]; exact hG) (by omega) hv
  rw [hsub_deg, hsub_lc] at hPα hPβ
  have hderiv (w r : L) (hw : G_L - C w = C a * (X - C r) ^ k) :
      G_L.derivative = (C a * C (k : L)) * (X - C r) ^ (k - 1) := by
    have hd := congrArg Polynomial.derivative hw
    rw [derivative_sub, derivative_C, sub_zero, derivative_C_mul, derivative_pow,
      derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hd
    rw [hd]; ring
  have hdu := hderiv α u hPα
  have hdv := hderiv β v hPβ
  have hck0 : C a * C (k : L) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdu; exact hGd hdu
  have hpow_eq : (X - C u) ^ (k - 1) = (X - C v) ^ (k - 1) :=
    mul_left_cancel₀ hck0 (hdu.symm.trans hdv)
  have hev := congrArg (eval u) hpow_eq
  simp only [eval_pow, eval_sub, eval_X, eval_C, sub_self,
    zero_pow (by omega : k - 1 ≠ 0)] at hev
  have huv : u = v := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev.symm)
  subst huv
  have hC : C α = C β := by
    linear_combination hPβ - hPα
  exact C_inj.mp hC

/-- For a nonconstant polynomial `F ∈ K[X]` that is not exceptional for iteration, the number of
distinct roots of `F.polyIterate n` in `AlgebraicClosure K` is at least `2 ^ (n - 2) + 1` for
every `n ≥ 2`. -/
theorem distinctRootCount_polyIterate_lower {K : Type*} [Field K] [Finite K] {F : K[X]}
    (hdeg : 1 ≤ F.natDegree) (hF : ¬ IsExceptionalIterPoly K F) {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) + 1 ≤ distinctRootCount K (F.polyIterate n) := by
  classical
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  have _ : Fact (ringChar K).Prime := ⟨hp⟩
  obtain ⟨h, G, hGd, hGdeg, hFG⟩ := exists_expand_derivative_ne_zero hdeg hF
  let L := AlgebraicClosure K
  let G_L : L[X] := G.map (algebraMap K L)
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hGL_deg : 2 ≤ G_L.natDegree := by
    rwa [natDegree_map_eq_of_injective hinj]
  have hGL_d : G_L.derivative ≠ 0 := by
    rw [derivative_map]; exact map_ne_zero hGd
  have hFn0 : ∀ m : ℕ, F.polyIterate m ≠ 0 := fun m h0 ↦ by
    have hd := natDegree_polyIterate F m
    rw [h0, natDegree_zero] at hd
    exact (pow_pos (by omega : 0 < F.natDegree) m).ne' hd.symm
  have hF0 : F ≠ 0 := by simpa [polyIterate_one] using hFn0 1
  let p := ringChar K
  have hph_pos : 0 < p ^ h := pow_pos hp.pos h
  let φ : L → L := fun x ↦ x ^ (p ^ h)
  have _ : CharP L p := charP_of_injective_algebraMap hinj p
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hsub : (x - y) ^ (p ^ h) = 0 := by
      dsimp only [φ] at hxy; rw [sub_pow_char_pow, hxy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hφ_surj : Function.Surjective φ := fun z ↦
    IsAlgClosed.exists_pow_nat_eq z hph_pos
  let S_F : L → Set L := fun z ↦ {y : L | aeval y F = z}
  have hS_img (z : L) : φ '' S_F z = (G_L - C z).rootSet L := by
    have hsub0 : G_L - C z ≠ 0 := fun h0 ↦ by
      have hd : (G_L - C z).natDegree = G_L.natDegree := natDegree_sub_C
      rw [h0, natDegree_zero] at hd; omega
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_rootSet]
      refine ⟨hsub0, ?_⟩
      have hy' : aeval (y ^ (p ^ h)) G = z := by
        simpa only [S_F, Set.mem_ofPred_eq, hFG, expand_aeval] using hy
      have hev : (G_L - C z).eval (φ y) = 0 := by
        simp only [eval_sub, G_L, eval_map_algebraMap, eval_C, sub_eq_zero]
        exact hy'
      simpa only [IsRoot.def, aeval_def, Algebra.algebraMap_self, eval₂_id] using hev
    · intro hw
      obtain ⟨y, rfl⟩ := hφ_surj w
      refine ⟨y, ?_, rfl⟩
      rw [mem_rootSet] at hw
      have hev : (G_L - C z).eval (φ y) = 0 := by
        simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hw.2
      have hrt : aeval (y ^ (p ^ h)) G = z := by
        simpa only [eval_sub, G_L, eval_map_algebraMap, eval_C, sub_eq_zero] using hev
      dsimp only [S_F]
      rwa [Set.mem_ofPred_eq, hFG, expand_aeval]
  have hS_fin (z : L) : (S_F z).Finite := by
    have himg : (φ '' S_F z).Finite := by
      rw [hS_img z]; exact (G_L - C z).rootSet_finite L
    exact Set.Finite.of_finite_image himg hφ_inj.injOn
  have hS_card (z : L) : (S_F z).ncard = ((G_L - C z).rootSet L).ncard := by
    rw [← hS_img z, Set.ncard_image_of_injective _ hφ_inj]
  have hS_ge1 (z : L) : 1 ≤ (S_F z).ncard := by
    rw [hS_card z]; exact ncard_rootSet_sub_C_ge_one G_L hGL_deg z
  have hS_uniq : ∀ α β : L, (S_F α).ncard < 2 → (S_F β).ncard < 2 → α = β := by
    intro α β hα hβ
    rw [hS_card] at hα hβ
    exact eq_of_ncard_rootSet_sub_C_lt_two hGL_d hGL_deg hα hβ
  have hroot_succ (m : ℕ) :
      (F.polyIterate (m + 1)).rootSet L = ⋃ z ∈ (F.polyIterate m).rootSet L, S_F z := by
    ext y
    simp only [mem_rootSet, ne_eq, hFn0 (m + 1), not_false_eq_true, true_and, Set.mem_iUnion,
      hFn0 m, S_F, Set.mem_ofPred_eq, exists_prop]
    rw [polyIterate_succ_right, aeval_comp]
    constructor
    · intro hy; exact ⟨aeval y F, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  have hroot_one : (F.polyIterate 1).rootSet L = S_F 0 := by
    ext y; simp [mem_rootSet, hF0, polyIterate_one, S_F]
  have hbase : 2 ≤ distinctRootCount K (F.polyIterate 2) := by
    rw [distinctRootCount_def]
    by_cases h0 : 2 ≤ (S_F 0).ncard
    · obtain ⟨z₁, hz₁⟩ := (Set.ncard_pos (hS_fin 0)).mp (by omega : 0 < (S_F 0).ncard)
      have hdiff_pos : 0 < (S_F 0 \ {z₁}).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hz₁]; omega
      obtain ⟨z₂, hz₂, hz₂ne⟩ := (Set.ncard_pos (hS_fin 0).sdiff).mp hdiff_pos
      have hz₁₂ : z₁ ≠ z₂ := fun heq ↦ hz₂ne (Set.mem_singleton_iff.mpr heq.symm)
      have hz₁' : z₁ ∈ (F.polyIterate 1).rootSet L := hroot_one ▸ hz₁
      have hz₂' : z₂ ∈ (F.polyIterate 1).rootSet L := hroot_one ▸ hz₂
      have htwo : 2 ≤ (S_F z₁).ncard ∨ 2 ≤ (S_F z₂).ncard := by
        by_contra hlt; push Not at hlt
        exact hz₁₂ (hS_uniq z₁ z₂ hlt.1 hlt.2)
      rcases htwo with htwo | htwo
      · have hsub : S_F z₁ ⊆ (F.polyIterate 2).rootSet L := by
          rw [hroot_succ 1]; exact Set.subset_biUnion_of_mem hz₁'
        exact htwo.trans (Set.ncard_le_ncard hsub (rootSet_finite _ L))
      · have hsub : S_F z₂ ⊆ (F.polyIterate 2).rootSet L := by
          rw [hroot_succ 1]; exact Set.subset_biUnion_of_mem hz₂'
        exact htwo.trans (Set.ncard_le_ncard hsub (rootSet_finite _ L))
    · have h0lt : (S_F 0).ncard < 2 := by omega
      obtain ⟨c, hc⟩ := (Set.ncard_pos (hS_fin 0)).mp (by have := hS_ge1 0; omega)
      have hc0 : c ≠ 0 := by
        rintro rfl
        have h0rt : G_L.IsRoot 0 := by
          have : aeval (0 : L) F = 0 := hc
          rw [hFG, expand_aeval, zero_pow hph_pos.ne', ← eval_map_algebraMap] at this
          exact this
        have hcard0 : (G_L.rootSet L).ncard ≤ 1 := by
          have h := hS_card 0
          rw [C_0, sub_zero] at h
          omega
        have hGL0 : G_L = C G_L.leadingCoeff * X ^ G_L.natDegree := by
          have := eq_C_mul_X_sub_C_pow_of_ncard_le_one hGL_deg hcard0 h0rt
          simpa only [C_0, sub_zero] using this
        have hG_eq : G = C G.leadingCoeff * X ^ G.natDegree := by
          apply Polynomial.map_injective (algebraMap K L) hinj
          simpa only [G_L, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, leadingCoeff_map_of_injective hinj,
            natDegree_map_eq_of_injective hinj] using hGL0
        have hG0 : G ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hGdeg; omega
        have hF_exc : F = C G.leadingCoeff * X ^ (p ^ h * G.natDegree) + C 0 := by
          conv_lhs => rw [hFG, hG_eq]
          rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, C_0, add_zero]
        exact hF ⟨G.leadingCoeff, leadingCoeff_ne_zero.mpr hG0, p ^ h * G.natDegree, 0,
          hF_exc, Or.inl rfl⟩
      have hSc : 2 ≤ (S_F c).ncard := by
        by_contra hlt; exact hc0 (hS_uniq 0 c h0lt (by omega)).symm
      have hc' : c ∈ (F.polyIterate 1).rootSet L := hroot_one ▸ hc
      have hsub : S_F c ⊆ (F.polyIterate 2).rootSet L := by
        rw [hroot_succ 1]; exact Set.subset_biUnion_of_mem hc'
      exact hSc.trans (Set.ncard_le_ncard hsub (rootSet_finite _ L))
  have hstep : ∀ m : ℕ, 2 ≤ m →
      2 * distinctRootCount K (F.polyIterate m) - 1 ≤
        distinctRootCount K (F.polyIterate (m + 1)) := by
    intro m _
    let R := ((F.polyIterate m).rootSet_finite L).toFinset
    let S_fin : L → Finset L := fun z ↦ (hS_fin z).toFinset
    have hR_card : R.card = distinctRootCount K (F.polyIterate m) := by
      rw [distinctRootCount_def, Set.ncard_eq_toFinset_card _ (rootSet_finite _ L)]
    have hS_fin_card (z : L) : (S_fin z).card = (S_F z).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (hS_fin z)]
    have hR_succ : ((F.polyIterate (m + 1)).rootSet_finite L).toFinset = R.biUnion S_fin := by
      ext y
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, R, S_fin, hroot_succ m,
        Set.mem_iUnion, exists_prop]
    have hdisj : Set.PairwiseDisjoint (R : Set L) S_fin := by
      intro z₁ _ z₂ _ hz12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [S_fin, Set.Finite.mem_toFinset, S_F, Set.mem_ofPred_eq] at hy₁ hy₂
      exact hz12 (hy₁.symm.trans hy₂)
    have hsum : distinctRootCount K (F.polyIterate (m + 1)) = ∑ z ∈ R, (S_fin z).card := by
      rw [distinctRootCount_def, Set.ncard_eq_toFinset_card _ (rootSet_finite _ L), hR_succ,
        Finset.card_biUnion hdisj]
    rw [hsum, ← hR_card]
    by_cases hall : ∀ z ∈ R, 2 ≤ (S_fin z).card
    · have h2 : ∑ _z ∈ R, 2 ≤ ∑ z ∈ R, (S_fin z).card := Finset.sum_le_sum hall
      simp only [Finset.sum_const, smul_eq_mul, mul_comm R.card 2] at h2
      omega
    · push Not at hall
      obtain ⟨z₀, hz₀, hz₀_lt⟩ := hall
      have hsplit := Finset.add_sum_erase R (fun z ↦ (S_fin z).card) hz₀
      have hother : ∀ z ∈ R.erase z₀, 2 ≤ (S_fin z).card := fun z hz ↦ by
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hz
        by_contra hlt
        exact hne (hS_uniq z z₀ (by rw [← hS_fin_card z]; omega)
          (by rw [← hS_fin_card z₀]; exact hz₀_lt))
      have hsum_erase : ∑ _z ∈ R.erase z₀, 2 ≤ ∑ z ∈ R.erase z₀, (S_fin z).card :=
        Finset.sum_le_sum hother
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hz₀,
        mul_comm (R.card - 1) 2] at hsum_erase
      have h1 : 1 ≤ (S_fin z₀).card := by rw [hS_fin_card]; exact hS_ge1 z₀
      have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨z₀, hz₀⟩
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hk := ih (by omega)
    have hs := hstep (k + 2) (by omega)
    have heq1 : k + 2 - 2 = k := by omega
    have hpow : 2 ^ (k + 1 + 2 - 2) = 2 * 2 ^ k := by
      rw [show k + 1 + 2 - 2 = k + 1 by omega, pow_succ']
    rw [heq1] at hk
    rw [show k + 1 + 2 = k + 2 + 1 by omega, hpow]
    omega

end PreimageBounds

/-! ### 3. Irreducible Factor Degree and Splitting Degree Bounds -/

section DegreeAndSplittingBounds

private lemma ncard_biUnion_le {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine (Set.ncard_union_le (f a) _).trans ?_
    exact Nat.add_le_add_left
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _

private lemma exists_max_irred_factor {K : Type*} [Field K] {P : K[X]}
    (hP : 1 ≤ P.natDegree) :
    ∃ f : K[X], Irreducible f ∧ f ∣ P ∧
      ∀ g : K[X], Irreducible g → g ∣ P → g.natDegree ≤ f.natDegree := by
  classical
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP; omega
  have hP_nu : ¬ IsUnit P := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨f₀, hf₀_irr, hf₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_nu hP0
  let S : Finset ℕ := (Finset.Icc 1 P.natDegree).filter
    (fun d ↦ ∃ g : K[X], Irreducible g ∧ g ∣ P ∧ g.natDegree = d)
  have hmem : ∀ {g : K[X]}, Irreducible g → g ∣ P → g.natDegree ∈ S := fun {g} hg hg_dvd ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hg.natDegree_pos, natDegree_le_of_dvd hg_dvd hP0⟩, ⟨g, hg, hg_dvd, rfl⟩⟩
  have hS_ne : S.Nonempty := ⟨f₀.natDegree, hmem hf₀_irr hf₀_dvd⟩
  obtain ⟨f, hf_irr, hf_dvd, hf_deg⟩ := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  exact ⟨f, hf_irr, hf_dvd, fun g hg hg_dvd ↦ hf_deg ▸ Finset.le_max' S _ (hmem hg hg_dvd)⟩

private lemma mem_extField_of_mem_rootSet {K : Type*} [Field K] [Finite K] {P : K[X]}
    (hP0 : P ≠ 0) {y : AlgebraicClosure K} (hy : y ∈ P.rootSet (AlgebraicClosure K)) :
    y ∈ extField K ((minpoly K y).natDegree) ∧ 1 ≤ (minpoly K y).natDegree ∧
      Irreducible (minpoly K y) ∧ minpoly K y ∣ P := by
  have hy_eval : aeval y P = 0 := (mem_rootSet.mp hy).2
  have hy_int : IsIntegral K y := isAlgebraic_iff_isIntegral.mp ⟨P, hP0, hy_eval⟩
  have hirr : Irreducible (minpoly K y) := minpoly.irreducible hy_int
  have hdvd : minpoly K y ∣ P := minpoly.dvd K y hy_eval
  have hpos : 1 ≤ (minpoly K y).natDegree := minpoly.natDegree_pos hy_int
  let E := IntermediateField.adjoin K ({y} : Set (AlgebraicClosure K))
  have _ : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hy_int
  have _ : Finite E := Module.finite_of_finite K
  have hfinrank : Module.finrank K E = (minpoly K y).natDegree :=
    IntermediateField.adjoin.finrank hy_int
  have hpow : (⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ : E) ^ Nat.card E =
      ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩ := by
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
  have hpow_coe : y ^ Nat.card K ^ (minpoly K y).natDegree = y := by
    simpa only [SubmonoidClass.coe_pow, Module.natCard_eq_pow_finrank (K := K) (V := E),
      hfinrank] using congrArg Subtype.val hpow
  exact ⟨mem_extField.mpr hpow_coe, hpos, hirr, hdvd⟩

private lemma sum_Icc_pow_lt_two_mul {q : ℕ} (hq : 2 ≤ q) (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, q ^ d < 2 * q ^ D := by
  suffices h : ∑ d ∈ Finset.Icc 1 D, q ^ d + 1 ≤ 2 * q ^ D by omega
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ D + 1)]
    have hmul : 2 * q ^ D ≤ q * q ^ D := Nat.mul_le_mul_right (q ^ D) hq
    rw [← pow_succ'] at hmul
    omega

private lemma distinctRootCount_lt_two_mul_pow {K : Type*} [Field K] [Finite K] {P : K[X]}
    (hP : 1 ≤ P.natDegree) {D : ℕ} (hD : ∀ g : K[X], Irreducible g → g ∣ P → g.natDegree ≤ D) :
    distinctRootCount K P < 2 * Nat.card K ^ D := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP; omega
  let L := AlgebraicClosure K
  have hsub : P.rootSet L ⊆ ⋃ d ∈ Finset.Icc 1 D, (extField K d : Set L) := by
    intro y hy
    obtain ⟨hmem, hpos, hirr, hdvd⟩ := mem_extField_of_mem_rootSet hP0 hy
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hpos, hD _ hirr hdvd⟩) hmem
  have hfin : ∀ d ∈ Finset.Icc 1 D, (extField K d : Set L).Finite := fun d hd ↦ by
    have _ : Finite (extField K d) := finite_extField K (Finset.mem_Icc.mp hd).1
    exact Set.toFinite _
  have hle : distinctRootCount K P ≤ ∑ d ∈ Finset.Icc 1 D, (extField K d : Set L).ncard := by
    rw [distinctRootCount_def]
    refine (Set.ncard_le_ncard hsub (Set.Finite.biUnion (Finset.finite_toSet _) hfin)).trans ?_
    exact ncard_biUnion_le _ _ hfin
  have hcard : ∑ d ∈ Finset.Icc 1 D, (extField K d : Set L).ncard =
      ∑ d ∈ Finset.Icc 1 D, Nat.card K ^ d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_extField K (Finset.mem_Icc.mp hd).1]
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  exact lt_of_le_of_lt (hle.trans_eq hcard) (sum_Icc_pow_lt_two_mul hq D)

private lemma natDegree_dvd_splittingDeg_of_irreducible_dvd {K : Type*} [Field K] [Finite K]
    {P f : K[X]} (hP0 : P ≠ 0) (hf_irr : Irreducible f) (hf_dvd : f ∣ P) :
    f.natDegree ∣ splittingDeg K P := by
  set s := splittingDeg K P
  have hs : 1 ≤ s := splittingDeg_pos K P
  have hsp : (P.map (algebraMap K (extField K s))).Splits := splits_extField_splittingDeg K P
  have hfsp : (f.map (algebraMap K (extField K s))).Splits :=
    hsp.of_dvd (map_ne_zero hP0) (Polynomial.map_dvd _ hf_dvd)
  have hf_deg : (f.map (algebraMap K (extField K s))).degree ≠ 0 := by
    refine (natDegree_pos_iff_degree_pos.mp ?_).ne'
    rw [natDegree_map_eq_of_injective (algebraMap K (extField K s)).injective]
    exact hf_irr.natDegree_pos
  obtain ⟨y, hy⟩ := hfsp.exists_eval_eq_zero hf_deg
  have hy_eval : aeval y f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hy_int : IsIntegral K y := isAlgebraic_iff_isIntegral.mp ⟨f, hf_irr.ne_zero, hy_eval⟩
  have hm_dvd : minpoly K y ∣ f := minpoly.dvd K y hy_eval
  obtain ⟨q, hq⟩ := hm_dvd
  have hq_unit : IsUnit q := by
    rcases hf_irr.isUnit_or_isUnit hq with hm_u | hq_u
    · exfalso
      have h0 : (minpoly K y).natDegree = 0 := natDegree_eq_zero_of_isUnit hm_u
      have hpos : 1 ≤ (minpoly K y).natDegree := minpoly.natDegree_pos hy_int
      omega
    · exact hq_u
  have hdeg_eq : f.natDegree = (minpoly K y).natDegree := by
    rw [hq, natDegree_mul (minpoly.ne_zero hy_int) hq_unit.ne_zero,
      natDegree_eq_zero_of_isUnit hq_unit, add_zero]
  let E' := IntermediateField.adjoin K ({y} : Set (extField K s))
  have _ : FiniteDimensional K E' := IntermediateField.adjoin.finiteDimensional hy_int
  have _ : Finite E' := Module.finite_of_finite K
  have _ : Finite (extField K s) := finite_extField K hs
  have hdvd := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨E'.val⟩
  rwa [IntermediateField.adjoin.finrank hy_int, ← hdeg_eq, finrank_extField K hs] at hdvd

end DegreeAndSplittingBounds

/-! ### 4. Main Theorems (Remark 1.1) -/

section MainRemark

/-- For nonconstant $F \in K[X]$ over a finite field $K$ that is not exceptional for iteration
(`¬ IsExceptionalIterPoly K F`), there exists $c > 0$ such that for every $n \ge 1$, $F^{(n)}$
has an irreducible factor of degree at least $c n$ and $s_F(n) / n \ge c$. -/
theorem exists_irred_and_splittingDegIter_lower_of_not_exceptional
    {K : Type*} [Field K] [Finite K] {F : K[X]}
    (hdeg : 1 ≤ F.natDegree) (hF : ¬ IsExceptionalIterPoly K F) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        (∃ f : K[X], Irreducible f ∧ f ∣ F.polyIterate n ∧ c * n ≤ f.natDegree) ∧
        c ≤ (splittingDegIter K F n : ℝ) / n := by
  let q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  let c : ℝ := min (1 / 6) (Real.log 2 / (2 * Real.log (q : ℝ)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  have hFn_deg : 1 ≤ (F.polyIterate n).natDegree := by
    rw [natDegree_polyIterate]; exact Nat.one_le_pow n F.natDegree hdeg
  have hFn0 : F.polyIterate n ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hFn_deg; omega
  obtain ⟨f, hf_irr, hf_dvd, hf_max⟩ := exists_max_irred_factor hFn_deg
  set D := f.natDegree
  have hD_pos : 1 ≤ D := hf_irr.natDegree_pos
  have hcn : c * (n : ℝ) ≤ (D : ℝ) := by
    by_cases hn6 : n ≤ 6
    · have h1 : c ≤ 1 / 6 := min_le_left _ _
      have h2 : (n : ℝ) ≤ 6 := Nat.cast_le.mpr hn6
      have h3 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    · have hn7 : 7 ≤ n := by omega
      have hpow_lt : 2 ^ (n - 2) + 1 < 2 * q ^ D :=
        lt_of_le_of_lt (distinctRootCount_polyIterate_lower hdeg hF (by omega))
          (distinctRootCount_lt_two_mul_pow hFn_deg hf_max)
      have hpow_lt' : 2 ^ (n - 3) < q ^ D := by
        have heq : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
          rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
        omega
      have hreal_lt : (2 : ℝ) ^ (n - 3) < (q : ℝ) ^ D := by exact_mod_cast hpow_lt'
      have hlog_lt : ((n - 3 : ℕ) : ℝ) * Real.log 2 < (D : ℝ) * Real.log (q : ℝ) := by
        simpa only [Real.log_pow] using Real.log_lt_log (by positivity) hreal_lt
      have hn_le : (n : ℝ) ≤ 2 * ((n - 3 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - 3) := by omega
        exact_mod_cast this
      have hc_le : c ≤ Real.log 2 / (2 * Real.log (q : ℝ)) := min_le_right _ _
      have hstep1 : c * (n : ℝ) ≤ (Real.log 2 / (2 * Real.log (q : ℝ))) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)
      have hstep2 : (Real.log 2 / (2 * Real.log (q : ℝ))) * (n : ℝ) ≤
          (Real.log 2 / (2 * Real.log (q : ℝ))) * (2 * ((n - 3 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
      have hstep3 : (Real.log 2 / (2 * Real.log (q : ℝ))) * (2 * ((n - 3 : ℕ) : ℝ)) =
          ((n - 3 : ℕ) : ℝ) * Real.log 2 / Real.log (q : ℝ) := by
        field_simp
      have hstep4 : ((n - 3 : ℕ) : ℝ) * Real.log 2 / Real.log (q : ℝ) < (D : ℝ) :=
        (div_lt_iff₀ hlogq).mpr hlog_lt
      linarith
  have hdvd_s : D ∣ splittingDegIter K F n :=
    natDegree_dvd_splittingDeg_of_irreducible_dvd hFn0 hf_irr hf_dvd
  have hle_s : D ≤ splittingDegIter K F n :=
    Nat.le_of_dvd (splittingDeg_pos K (F.polyIterate n)) hdvd_s
  have hcn_s : c * (n : ℝ) ≤ (splittingDegIter K F n : ℝ) :=
    hcn.trans (by exact_mod_cast hle_s)
  exact ⟨⟨f, hf_irr, hf_dvd, hcn⟩, (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr hcn_s⟩

/-- For nonconstant $F \in K[X]$ over a finite field $K$ with `¬ IsExceptionalIterPoly K F`,
there exists $c > 0$ such that for all $n \ge 1$, $F^{(n)}$ has an irreducible factor over $K$ of
degree at least $c n$. -/
theorem exists_irred_factor_natDegree_ge_of_not_exceptional
    {K : Type*} [Field K] [Finite K] {F : K[X]}
    (hdeg : 1 ≤ F.natDegree) (hF : ¬ IsExceptionalIterPoly K F) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : K[X], Irreducible f ∧ f ∣ F.polyIterate n ∧ c * n ≤ f.natDegree := by
  obtain ⟨c, hc, hmain⟩ := exists_irred_and_splittingDegIter_lower_of_not_exceptional hdeg hF
  exact ⟨c, hc, fun n hn ↦ (hmain n hn).1⟩

/-- For nonconstant $F \in K[X]$ over a finite field $K$ with `¬ IsExceptionalIterPoly K F`,
there exists $c > 0$ such that $c n \le s_F(n)$ for all $n \ge 1$. -/
theorem exists_splittingDegIter_ge_of_not_exceptional
    {K : Type*} [Field K] [Finite K] {F : K[X]}
    (hdeg : 1 ≤ F.natDegree) (hF : ¬ IsExceptionalIterPoly K F) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * n ≤ splittingDegIter K F n := by
  obtain ⟨c, hc, hmain⟩ := exists_irred_and_splittingDegIter_lower_of_not_exceptional hdeg hF
  exact ⟨c, hc, fun n hn ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp (hmain n hn).2⟩

/-- For nonconstant $F \in K[X]$ over a finite field $K$ with `¬ IsExceptionalIterPoly K F`,
there exists $c > 0$ such that $s_F(n) / n \ge c$ for all $n \ge 1$. -/
theorem exists_splittingDegIter_div_ge_of_not_exceptional
    {K : Type*} [Field K] [Finite K] {F : K[X]}
    (hdeg : 1 ≤ F.natDegree) (hF : ¬ IsExceptionalIterPoly K F) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (splittingDegIter K F n : ℝ) / n := by
  obtain ⟨c, hc, hmain⟩ := exists_irred_and_splittingDegIter_lower_of_not_exceptional hdeg hF
  exact ⟨c, hc, fun n hn ↦ (hmain n hn).2⟩

/-- If $F \in K[X]$ over a finite field $K$ is exceptional for iteration
(`IsExceptionalIterPoly K F`), then $s_F(n) = 1$ for every $n \ge 1$. -/
theorem splittingDegIter_eq_one_of_isExceptionalIterPoly
    (K : Type*) [Field K] [Finite K] {F : K[X]}
    (hF : IsExceptionalIterPoly K F) {n : ℕ} (hn : 1 ≤ n) :
    splittingDegIter K F n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a, _, s, b, rfl, hb | ⟨h, rfl⟩⟩ := hF
  · subst hb
    have hform : ∀ m : ℕ, ∃ aₘ : K,
        (C a * X ^ s + C 0).polyIterate (m + 1) = C aₘ * X ^ (s ^ (m + 1)) := by
      intro m; induction m with
      | zero => exact ⟨a, by simp [polyIterate_one]⟩
      | succ m ih =>
        obtain ⟨aₘ, hm⟩ := ih
        refine ⟨a * aₘ ^ s, ?_⟩
        rw [polyIterate_succ, hm, add_comp, mul_comp, C_comp, pow_comp, X_comp, C_0, zero_comp,
          add_zero, mul_pow, ← C_pow, ← pow_mul, ← pow_succ, ← mul_assoc, ← C_mul]
    obtain ⟨aₙ, hFn⟩ := hform k
    have hsp : (((C a * X ^ s + C 0).polyIterate (k + 1)).map
        (algebraMap K (extField K 1))).Splits := by
      rw [hFn, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      exact Splits.C_mul_X_pow _ _
    rw [splittingDegIter_def]
    exact Nat.dvd_one.mp ((splittingDeg_dvd_iff (le_refl 1)).mpr hsp)
  · have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
    have _ : CharP K (ringChar K) := ringChar.charP K
    let p := ringChar K
    have hform : ∀ m : ℕ, ∃ aₘ bₘ : K,
        (C a * X ^ (p ^ h) + C b).polyIterate (m + 1) =
          C aₘ * X ^ (p ^ (h * (m + 1))) + C bₘ := by
      intro m; induction m with
      | zero => exact ⟨a, b, by simp [polyIterate_one]⟩
      | succ m ih =>
        obtain ⟨aₘ, bₘ, hm⟩ := ih
        refine ⟨a * aₘ ^ (p ^ h), a * bₘ ^ (p ^ h) + b, ?_⟩
        rw [polyIterate_succ, hm, add_comp, mul_comp, C_comp, pow_comp, X_comp, C_comp,
          add_pow_char_pow, mul_pow, ← C_pow, ← C_pow, ← pow_mul, ← pow_add,
          show h * (m + 1) + h = h * (m + 1 + 1) by ring, mul_add, ← mul_assoc, ← C_mul, ← C_mul,
          add_assoc, ← C_add]
    obtain ⟨aₙ, bₙ, hFn⟩ := hform k
    let α := (iterateFrobeniusEquiv K p (h * (k + 1))).symm aₙ
    let β := (iterateFrobeniusEquiv K p (h * (k + 1))).symm bₙ
    have hα : α ^ (p ^ (h * (k + 1))) = aₙ := by
      dsimp only [α]
      rw [← iterateFrobeniusEquiv_def (R := K) p (h * (k + 1)), RingEquiv.apply_symm_apply]
    have hβ : β ^ (p ^ (h * (k + 1))) = bₙ := by
      dsimp only [β]
      rw [← iterateFrobeniusEquiv_def (R := K) p (h * (k + 1)), RingEquiv.apply_symm_apply]
    have hpow : (C a * X ^ (p ^ h) + C b).polyIterate (k + 1) =
        (C α * X + C β) ^ (p ^ (h * (k + 1))) := by
      rw [hFn, add_pow_char_pow, mul_pow, ← C_pow, ← C_pow, hα, hβ]
    have hlin : (C α * X + C β).Splits := by
      refine Splits.of_natDegree_le_one ?_
      exact (natDegree_add_le _ _).trans
        (max_le (by simpa using natDegree_C_mul_X_pow_le α 1)
          (by rw [natDegree_C]; exact Nat.zero_le 1))
    have hsp : (((C a * X ^ (p ^ h) + C b).polyIterate (k + 1)).map
        (algebraMap K (extField K 1))).Splits := by
      rw [hpow, Polynomial.map_pow]
      exact (hlin.map _).pow _
    rw [splittingDegIter_def]
    exact Nat.dvd_one.mp ((splittingDeg_dvd_iff (le_refl 1)).mpr hsp)

end MainRemark

end Papers.arxiv_2502_19141
