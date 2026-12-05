module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Mubayi–Zhao Subset-Sampling Concentration of Minimum Codegree

This module proves the subset-sampling minimum-codegree concentration theorem of Mubayi and Zhao
for finite `k`-uniform hypergraphs (`2 ≤ k`): if every `(k - 1)`-subset of a sufficiently large
vertex type `V` has codegree at least `q * |V|` in `H`, then at least half of all `m`-element
subsets `U ⊆ V` induce a subhypergraph `H[U]` in which every `(k - 1)`-subset `T ⊆ U` has codegree
at least `(q - ε) * m`. This concentration principle underlies both the existence of the codegree
Turán density limit `lim_{n → ∞} ex_co(n, ℱ) / n` and codegree supersaturation.

## Main declarations

- `Papers.arxiv_2502_13485.card_powersetCard_induce_codegree_ge`: at least half of all
  `m`-element vertex subsets preserve normalised minimum `(k - 1)`-codegree up to `-ε`.
- `Papers.arxiv_2502_13485.exists_powersetCard_induce_codegree_ge`: existence of an `m`-element
  vertex subset whose induced subhypergraph has all `(k - 1)`-codegrees at least `(q - ε) * m`.

## Source correspondence

- `main.tex` (`arXiv:2502.13485`, 2026-02-03):
  - `\label{SEC:Introduction}`: Mubayi–Zhao subset-sampling monotonicity for the existence of the
    codegree Turán density limit `lim_{n → ∞} ex_co(n, ℱ) / n`.
  - `\label{prop:supersaturation}`: subset-sampling concentration of minimum `(k - 1)`-codegree
    used to derive codegree supersaturation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Coneighbourhood identities for `(k - 1)`-subsets -/

section Coneighbourhood

variable {k : ℕ} {V : Type*} [DecidableEq V]

private lemma notMem_of_insert_mem_edges (hk : 1 ≤ k) {H : UniformHypergraph k V} {S : Finset V}
    (hS : #S = k - 1) {v : V} (hv : insert v S ∈ H.edges) : v ∉ S := by
  intro hmem
  have hcard := H.edge_card _ hv
  rw [insert_eq_of_mem hmem, hS] at hcard
  omega

private lemma codegree_induce_eq_card_filter_insert (hk : 1 ≤ k) (H : UniformHypergraph k V)
    {U T : Finset V} (hTU : T ⊆ U) (hT : #T = k - 1) :
    (H.induce U).codegree T = #(U.filter fun v ↦ insert v T ∈ H.edges) := by
  rw [codegree_def]
  symm
  refine card_bij (fun v _ ↦ insert v T) ?_ ?_ ?_
  · intro v hv
    rcases mem_filter.mp hv with ⟨hvU, hvH⟩
    exact mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨hvH, insert_subset hvU hTU⟩,
      subset_insert v T⟩
  · intro v₁ hv₁ v₂ _ hEq
    have hv₁T : v₁ ∉ T := notMem_of_insert_mem_edges hk hT (mem_filter.mp hv₁).2
    have hmem : v₁ ∈ insert v₂ T := hEq ▸ mem_insert_self v₁ T
    exact (mem_insert.mp hmem).resolve_right hv₁T
  · intro e he
    rcases mem_filter.mp he with ⟨heInd, hTe⟩
    rcases mem_induce_edges_iff.mp heInd with ⟨heH, heU⟩
    have hsdiff : #(e \ T) = 1 := by
      rw [card_sdiff_of_subset hTe, H.edge_card e heH, hT]; omega
    rcases card_eq_one.mp hsdiff with ⟨v, hv⟩
    have hins : insert v T = e := by
      rw [← singleton_union, ← hv, sdiff_union_of_subset hTe]
    have hvU : v ∈ U := heU (hins ▸ mem_insert_self v T)
    exact ⟨v, mem_filter.mpr ⟨hvU, hins.symm ▸ heH⟩, hins⟩

private lemma codegree_eq_card_filter_insert [Fintype V] (hk : 1 ≤ k) (H : UniformHypergraph k V)
    {S : Finset V} (hS : #S = k - 1) :
    H.codegree S = #((univ : Finset V).filter fun v ↦ insert v S ∈ H.edges) := by
  simpa only [induce_univ] using codegree_induce_eq_card_filter_insert hk H (subset_univ S) hS

private lemma codegree_le_card_sub [Fintype V] (hk : 1 ≤ k) (H : UniformHypergraph k V)
    {S : Finset V} (hS : #S = k - 1) :
    H.codegree S ≤ Fintype.card V - (k - 1) := by
  rw [codegree_eq_card_filter_insert hk H hS]
  refine (card_le_card fun v hv ↦ mem_sdiff.mpr
    ⟨mem_univ v, notMem_of_insert_mem_edges hk hS (mem_filter.mp hv).2⟩).trans_eq ?_
  rw [card_sdiff_of_subset (subset_univ S), card_univ, hS]

end Coneighbourhood

/-! ### Elementary exponential and binomial tail bounds -/

section AnalyticBounds

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hpos : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith [sq_nonneg (1 - t)]
  have hmul : 1 ≤ Real.exp t * (1 - t + t ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (t ^ 2)] :
        1 ≤ (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg ht) hpos)
  calc Real.exp (-t)
      ≤ Real.exp (-t) * (Real.exp t * (1 - t + t ^ 2 / 2)) :=
        le_mul_of_one_le_right (Real.exp_nonneg _) hmul
    _ = 1 - t + t ^ 2 / 2 := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma choose_mul_exp_neg_le_quarter (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, ∀ {m : ℕ}, M ≤ m → (m.choose d : ℝ) * Real.exp (-c * (m : ℝ)) ≤ 1 / 4 := by
  refine ⟨max 1 ⌈4 * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1)⌉₊, fun {m} hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hc_pow : 0 < c ^ (d + 1) := pow_pos hc (d + 1)
  have hceil : 4 * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hK : 4 * (Nat.factorial (d + 1) : ℝ) ≤ c ^ (d + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ hc_pow, mul_comm (m : ℝ)] at hceil
  have hpow_exp : (c * (m : ℝ)) ^ (d + 1) ≤
      (Nat.factorial (d + 1) : ℝ) * Real.exp (c * (m : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) (d + 1)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h
    linarith
  have hprod : 4 * (c ^ (d + 1) * (m : ℝ)) * ((m : ℝ) ^ d * Real.exp (-c * (m : ℝ))) ≤
      c ^ (d + 1) * (m : ℝ) := by
    calc 4 * (c ^ (d + 1) * (m : ℝ)) * ((m : ℝ) ^ d * Real.exp (-c * (m : ℝ)))
        = 4 * ((c * (m : ℝ)) ^ (d + 1) * Real.exp (-(c * (m : ℝ)))) := by
          rw [mul_pow, pow_succ', neg_mul]; ring
      _ ≤ 4 * ((Nat.factorial (d + 1) : ℝ) * Real.exp (c * (m : ℝ)) *
          Real.exp (-(c * (m : ℝ)))) := by
          gcongr
      _ = 4 * (Nat.factorial (d + 1) : ℝ) := by
          rw [mul_assoc (Nat.factorial (d + 1) : ℝ), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ ≤ c ^ (d + 1) * (m : ℝ) := hK
  have hpow_le : (m : ℝ) ^ d * Real.exp (-c * (m : ℝ)) ≤ 1 / 4 := by
    have hcm : 0 < c ^ (d + 1) * (m : ℝ) := mul_pos hc_pow hmR
    have h4 : 4 * ((m : ℝ) ^ d * Real.exp (-c * (m : ℝ))) ≤ 1 :=
      le_of_mul_le_mul_left (by linarith :
        (c ^ (d + 1) * (m : ℝ)) * (4 * ((m : ℝ) ^ d * Real.exp (-c * (m : ℝ)))) ≤
          (c ^ (d + 1) * (m : ℝ)) * 1) hcm
    linarith
  have hchoose : (m.choose d : ℝ) ≤ (m : ℝ) ^ d := by exact_mod_cast Nat.choose_le_pow m d
  exact (mul_le_mul_of_nonneg_right hchoose (Real.exp_nonneg _)).trans hpow_le

private lemma card_filter_tuple_hit_le {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (A : Finset V) {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ : 0 < δ) (hA : q * (Fintype.card V : ℝ) ≤ (#A : ℝ)) :
    (#((univ : Finset (J → V)).filter fun g ↦
        (#((univ : Finset J).filter fun j ↦ g j ∈ A) : ℝ) ≤
          (q - δ) * (Fintype.card J : ℝ)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ Fintype.card J *
        Real.exp (-(δ ^ 2 / 2) * (Fintype.card J : ℝ)) := by
  let L := Fintype.card J
  let N := Fintype.card V
  let X : (J → V) → ℕ := fun g ↦ #((univ : Finset J).filter fun j ↦ g j ∈ A)
  have hmarkov : (#((univ : Finset (J → V)).filter fun g ↦ (X g : ℝ) ≤ (q - δ) * (L : ℝ)) : ℝ) ≤
      ∑ g : J → V, Real.exp (δ * ((q - δ) * (L : ℝ) - (X g : ℝ))) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine (sum_le_sum fun g hg ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Real.exp_nonneg _)
    have hg' : (X g : ℝ) ≤ (q - δ) * (L : ℝ) := (mem_filter.mp hg).2
    exact Real.one_le_exp (mul_nonneg hδ.le (sub_nonneg.mpr hg'))
  have hmgf_term : ∀ g : J → V, Real.exp (δ * ((q - δ) * (L : ℝ) - (X g : ℝ))) =
      Real.exp (δ * (q - δ) * (L : ℝ)) *
        ∏ j : J, (if g j ∈ A then Real.exp (-δ) else (1 : ℝ)) := fun g ↦ by
    have hXg : (X g : ℝ) = ∑ j : J, (if g j ∈ A then (1 : ℝ) else 0) := by
      dsimp only [X]
      rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hexp_split : δ * ((q - δ) * (L : ℝ) - (X g : ℝ)) =
        δ * (q - δ) * (L : ℝ) + ∑ j : J, (if g j ∈ A then -δ else (0 : ℝ)) := by
      rw [hXg, mul_sub, sub_eq_add_neg, mul_sum, ← sum_neg_distrib, ← mul_assoc]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hexp_split, Real.exp_add, Real.exp_sum]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hmgf : ∑ g : J → V, Real.exp (δ * ((q - δ) * (L : ℝ) - (X g : ℝ))) =
      Real.exp (δ * (q - δ) * (L : ℝ)) *
        (∑ v : V, if v ∈ A then Real.exp (-δ) else (1 : ℝ)) ^ L := by
    simp_rw [hmgf_term, ← mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (_ : J) (v : V) ↦ if v ∈ A then Real.exp (-δ) else (1 : ℝ)),
      prod_const, card_univ]
  let S₁ : ℝ := ∑ v : V, if v ∈ A then Real.exp (-δ) else (1 : ℝ)
  have hS₁_nn : 0 ≤ S₁ := sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  have hS₁_eq : S₁ = (N : ℝ) + (#A : ℝ) * (Real.exp (-δ) - 1) := by
    have hterm : ∀ v : V, (if v ∈ A then Real.exp (-δ) else (1 : ℝ)) =
        1 + if v ∈ A then Real.exp (-δ) - 1 else 0 := fun v ↦ by split_ifs <;> ring
    dsimp only [S₁, N]
    simp_rw [hterm]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hS₁_le : S₁ ≤ (N : ℝ) * Real.exp (-q * δ + δ ^ 2 / 2) := by
    have hexp_sub_nonpos : Real.exp (-δ) - 1 ≤ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)]
    have h1 : S₁ ≤ (N : ℝ) * (1 + q * (Real.exp (-δ) - 1)) := by
      have hm := mul_le_mul_of_nonpos_right hA hexp_sub_nonpos
      linarith [hS₁_eq, show (N : ℝ) + q * (N : ℝ) * (Real.exp (-δ) - 1) =
        (N : ℝ) * (1 + q * (Real.exp (-δ) - 1)) by ring]
    have hquad : Real.exp (-δ) - 1 ≤ -δ + δ ^ 2 / 2 := by linarith [exp_neg_le_quad hδ.le]
    have h2 : 1 + q * (Real.exp (-δ) - 1) ≤ Real.exp (-q * δ + δ ^ 2 / 2) := by
      have hq_mul : q * (Real.exp (-δ) - 1) ≤ q * (-δ + δ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hquad hq0
      have hq_sq : q * (δ ^ 2 / 2) ≤ δ ^ 2 / 2 :=
        mul_le_of_le_one_left (by positivity) hq1
      linarith [Real.add_one_le_exp (-q * δ + δ ^ 2 / 2)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
  calc (#((univ : Finset (J → V)).filter fun g ↦ (X g : ℝ) ≤ (q - δ) * (L : ℝ)) : ℝ)
      ≤ Real.exp (δ * (q - δ) * (L : ℝ)) * S₁ ^ L := hmarkov.trans_eq hmgf
    _ ≤ Real.exp (δ * (q - δ) * (L : ℝ)) * ((N : ℝ) * Real.exp (-q * δ + δ ^ 2 / 2)) ^ L :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₁_nn hS₁_le L) (Real.exp_nonneg _)
    _ = (N : ℝ) ^ L * Real.exp (-(δ ^ 2 / 2) * (L : ℝ)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        exact congrArg ((N : ℝ) ^ L * Real.exp ·) (by ring)

end AnalyticBounds

/-! ### Tuple-sampling combinatorics on `Fin m → V` -/

section TupleCombinatorics

private lemma card_filter_injective_image_eq {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} (hU : #U = m) :
    #((univ : Finset (Fin m → V)).filter fun ω ↦ Function.Injective ω ∧ univ.image ω = U) =
      m.factorial := by
  have hcardU : Fintype.card ↥U = m := by rw [Fintype.card_coe, hU]
  let e₀ : Fin m ≃ ↥U := (Fintype.equivFinOfCardEq hcardU).symm
  have hperm : #(univ : Finset (Equiv.Perm (Fin m))) = m.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hperm]
  symm
  refine card_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ fun i ↦ (e₀ (σ i)).1) ?_ ?_ ?_
  · intro σ _
    refine mem_filter.mpr
      ⟨mem_univ _, Subtype.val_injective.comp (e₀.injective.comp σ.injective), ?_⟩
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₀ (σ i)).2, fun hv ↦
      ⟨σ.symm (e₀.symm ⟨v, hv⟩), by simp⟩⟩
  · intro σ₁ _ σ₂ _ hEq
    exact Equiv.ext fun i ↦ e₀.injective (Subtype.ext (congr_fun hEq i))
  · intro ω hω
    rcases mem_filter.mp hω with ⟨_, hinj, himg⟩
    have hmem : ∀ i : Fin m, ω i ∈ U := fun i ↦ himg ▸ mem_image_of_mem ω (mem_univ i)
    let f : Fin m → Fin m := fun i ↦ e₀.symm ⟨ω i, hmem i⟩
    have hfinj : Function.Injective f := fun i j hij ↦ by
      have hsub : (⟨ω i, hmem i⟩ : ↥U) = ⟨ω j, hmem j⟩ := e₀.symm.injective hij
      exact hinj (congrArg Subtype.val hsub)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, mem_univ σ, ?_⟩
    ext i
    change (e₀ (e₀.symm ⟨ω i, hmem i⟩)).1 = ω i
    simp

private lemma card_filter_injective_image_mem {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {𝒮 : Finset (Finset V)} (h𝒮 : 𝒮 ⊆ (univ : Finset V).powersetCard m) :
    #((univ : Finset (Fin m → V)).filter fun ω ↦ Function.Injective ω ∧ univ.image ω ∈ 𝒮) =
      #𝒮 * m.factorial := by
  have hEq : ((univ : Finset (Fin m → V)).filter fun ω ↦ Function.Injective ω ∧ univ.image ω ∈ 𝒮) =
      𝒮.biUnion (fun U ↦ (univ : Finset (Fin m → V)).filter
        fun ω ↦ Function.Injective ω ∧ univ.image ω = U) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨univ.image ω, h2, h1, rfl⟩, fun ⟨U, hU, h1, h2⟩ ↦ ⟨h1, h2 ▸ hU⟩⟩
  rw [hEq, card_biUnion]
  · have hfib : ∀ U ∈ 𝒮,
        #((univ : Finset (Fin m → V)).filter fun ω ↦ Function.Injective ω ∧ univ.image ω = U) =
          m.factorial := fun U hU ↦
      card_filter_injective_image_eq (mem_powersetCard.mp (h𝒮 hU)).2
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  · intro U₁ _ U₂ _ hne
    refine disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    rw [← (mem_filter.mp h₁).2.2, ← (mem_filter.mp h₂).2.2]

private lemma three_quarters_pow_le_card_injective {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [Fintype V] [DecidableEq V] (hN : 4 * m ^ 2 ≤ Fintype.card V) :
    (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ m ≤
      (#((univ : Finset (Fin m → V)).filter Function.Injective) : ℝ) := by
  let N := Fintype.card V
  let Ω : Finset (Fin m → V) := univ
  let Inj := Ω.filter Function.Injective
  let NonInj := Ω.filter (fun ω ↦ ¬ Function.Injective ω)
  have hpart : #Inj + #NonInj = N ^ m := by
    have h := card_filter_add_card_filter_not (s := Ω) Function.Injective
    simpa [Inj, NonInj, Ω, N, Fintype.card_fun, Fintype.card_fin] using h
  let Pairs := ((univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 ≠ p.2)
  have hcov : NonInj ⊆ Pairs.biUnion (fun p ↦ Ω.filter fun ω ↦ ω p.1 = ω p.2) := by
    intro ω hω
    have hnot : ¬ Function.Injective ω := (mem_filter.mp hω).2
    simp only [Function.Injective, not_forall] at hnot
    rcases hnot with ⟨i, j, hij_eq, hij_ne⟩
    exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij_ne⟩,
      mem_filter.mpr ⟨mem_univ _, hij_eq⟩⟩
  have hpair_le : ∀ p ∈ Pairs, #(Ω.filter fun ω ↦ ω p.1 = ω p.2) ≤ N ^ (m - 1) := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := (mem_filter.mp hp).2
    have hinj : Set.InjOn (fun (ω : Fin m → V) (x : ↥((univ : Finset (Fin m)).erase i)) ↦ ω x.1)
        (Ω.filter fun ω ↦ ω i = ω j) := by
      intro ω₁ hω₁ ω₂ hω₂ hEq
      have h₁ : ω₁ i = ω₁ j := (mem_filter.mp hω₁).2
      have h₂ : ω₂ i = ω₂ j := (mem_filter.mp hω₂).2
      ext x
      by_cases hxi : x = i
      · subst hxi
        rw [h₁, h₂]
        exact congr_fun hEq ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ j⟩⟩
      · exact congr_fun hEq ⟨x, mem_erase.mpr ⟨hxi, mem_univ x⟩⟩
    calc #(Ω.filter fun ω ↦ ω i = ω j)
        ≤ #(univ : Finset (↥((univ : Finset (Fin m)).erase i) → V)) :=
          card_le_card_of_injOn _ (fun _ _ ↦ mem_univ _) hinj
      _ = N ^ (m - 1) := by
          rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_erase_of_mem (mem_univ i),
            card_univ, Fintype.card_fin]
  have hPairs_card : #Pairs ≤ m ^ 2 := by
    refine (card_le_card (filter_subset _ _)).trans_eq ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hNonInj_le : 4 * #NonInj ≤ N ^ m := by
    have h1 : #NonInj ≤ m ^ 2 * N ^ (m - 1) :=
      (card_le_card hcov).trans <| card_biUnion_le.trans <|
        (sum_le_sum hpair_le).trans <| by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hPairs_card
    calc 4 * #NonInj
        ≤ 4 * (m ^ 2 * N ^ (m - 1)) := Nat.mul_le_mul_left 4 h1
      _ = (4 * m ^ 2) * N ^ (m - 1) := (Nat.mul_assoc 4 (m ^ 2) _).symm
      _ ≤ N * N ^ (m - 1) := Nat.mul_le_mul_right _ hN
      _ = N ^ m := by cases m with | zero => omega | succ m' => simp [pow_succ']
  have hpartR : (#Inj : ℝ) + (#NonInj : ℝ) = (N : ℝ) ^ m := by exact_mod_cast hpart
  have hNonInjR : 4 * (#NonInj : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast hNonInj_le
  linarith

private lemma card_filter_sdiff_eq_card_filter_subtype {m : ℕ} (I : Finset (Fin m))
    (P : Fin m → Prop) [DecidablePred P] :
    #(((univ : Finset (Fin m)) \ I).filter P) =
      #((univ : Finset ↥((univ : Finset (Fin m)) \ I)).filter fun j ↦ P j.1) := by
  symm
  refine card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨j.2, (mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ hEq
    exact Subtype.ext hEq
  · intro x hx
    rcases mem_filter.mp hx with ⟨hxI, hPx⟩
    exact ⟨⟨x, hxI⟩, mem_filter.mpr ⟨mem_univ _, hPx⟩, rfl⟩

private lemma card_badFor_le {k m : ℕ} (hk : 1 ≤ k) (hkm : 2 * (k - 1) ≤ m)
    {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ)
    (hcodeg : ∀ S : Finset V, #S = k - 1 → q * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ))
    {I : Finset (Fin m)} (hI : I ∈ (univ : Finset (Fin m)).powersetCard (k - 1)) :
    (#((univ : Finset (Fin m → V)).filter fun ω ↦
        #(I.image ω) = k - 1 ∧
          (#((univ \ I).filter fun j ↦ insert (ω j) (I.image ω) ∈ H.edges) : ℝ) ≤
            (q - δ) * ((m - (k - 1) : ℕ) : ℝ)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ m * Real.exp (-(δ ^ 2 / 4) * (m : ℝ)) := by
  let J := ↥((univ : Finset (Fin m)) \ I)
  let L := m - (k - 1)
  have hIcard : #I = k - 1 := (mem_powersetCard.mp hI).2
  have hJcard : Fintype.card J = L := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
  let Fset := (univ : Finset (↥I → V)).filter fun f ↦ #((univ : Finset ↥I).image f) = k - 1
  let Gset : (↥I → V) → Finset (J → V) := fun f ↦
    (univ : Finset (J → V)).filter fun g ↦
      (#((univ : Finset J).filter fun j ↦
          insert (g j) ((univ : Finset ↥I).image f) ∈ H.edges) : ℝ) ≤ (q - δ) * (L : ℝ)
  have hbij : #((univ : Finset (Fin m → V)).filter fun ω ↦
        #(I.image ω) = k - 1 ∧
          (#((univ \ I).filter fun j ↦ insert (ω j) (I.image ω) ∈ H.edges) : ℝ) ≤
            (q - δ) * (L : ℝ)) = #(Fset.sigma Gset) := by
    refine card_bij (fun ω _ ↦ ⟨fun i : ↥I ↦ ω i.1, fun j : J ↦ ω j.1⟩) ?_ ?_ ?_
    · intro ω hω
      rcases mem_filter.mp hω with ⟨_, hωI, hωJ⟩
      have himg : (univ : Finset ↥I).image (fun i : ↥I ↦ ω i.1) = I.image ω := by
        ext v; simp
      have hcnt : #((univ : Finset J).filter fun j : J ↦ insert (ω j.1) (I.image ω) ∈ H.edges) =
          #((univ \ I).filter fun j ↦ insert (ω j) (I.image ω) ∈ H.edges) :=
        (card_filter_sdiff_eq_card_filter_subtype I fun j ↦ insert (ω j) (I.image ω) ∈ H.edges).symm
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rwa [himg]⟩,
        mem_filter.mpr ⟨mem_univ _, by rwa [himg, hcnt]⟩⟩
    · intro ω₁ _ ω₂ _ hEq
      have hf := (Sigma.mk.inj_iff.mp hEq).1
      have hg := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      ext x
      by_cases hx : x ∈ I
      · exact congr_fun hf ⟨x, hx⟩
      · exact congr_fun hg ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
    · rintro ⟨f, g⟩ hfg
      rcases mem_sigma.mp hfg with ⟨hf, hg⟩
      let ω : Fin m → V := fun x ↦
        if hx : x ∈ I then f ⟨x, hx⟩ else g ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
      have hωf : (fun i : ↥I ↦ ω i.1) = f := by ext ⟨x, hx⟩; simp [ω, hx]
      have hωg : (fun j : J ↦ ω j.1) = g := by
        ext ⟨x, hx⟩; simp [ω, (mem_sdiff.mp hx).2]
      have himg : I.image ω = (univ : Finset ↥I).image f := by
        rw [← hωf]; ext v; simp
      have hcnt : #((univ \ I).filter fun j ↦ insert (ω j) (I.image ω) ∈ H.edges) =
          #((univ : Finset J).filter fun j ↦
            insert (g j) ((univ : Finset ↥I).image f) ∈ H.edges) := by
        rw [himg, card_filter_sdiff_eq_card_filter_subtype I
          (fun j ↦ insert (ω j) ((univ : Finset ↥I).image f) ∈ H.edges)]
        congr 1; ext j
        have hj : ω j.1 = g j := congr_fun hωg j
        simp only [J, mem_filter, mem_univ, true_and]
        rw [hj]
      exact ⟨ω, mem_filter.mpr ⟨mem_univ _, by rw [himg]; exact (mem_filter.mp hf).2,
        by rw [hcnt]; exact (mem_filter.mp hg).2⟩, Sigma.ext hωf (heq_of_eq hωg)⟩
  rw [hbij, card_sigma, Nat.cast_sum]
  have hinner : ∀ f ∈ Fset, (#(Gset f) : ℝ) ≤
      (Fintype.card V : ℝ) ^ L * Real.exp (-(δ ^ 2 / 2) * (L : ℝ)) := by
    intro f hf
    let S := (univ : Finset ↥I).image f
    have hScard : #S = k - 1 := (mem_filter.mp hf).2
    let A := (univ : Finset V).filter fun v ↦ insert v S ∈ H.edges
    have hA : q * (Fintype.card V : ℝ) ≤ (#A : ℝ) := by
      have hEqA : #A = H.codegree S := (codegree_eq_card_filter_insert hk H hScard).symm
      exact (hcodeg S hScard).trans_eq (by exact_mod_cast hEqA.symm)
    have hsub : Gset f ⊆ (univ : Finset (J → V)).filter fun g ↦
        (#((univ : Finset J).filter fun j ↦ g j ∈ A) : ℝ) ≤
          (q - δ) * (Fintype.card J : ℝ) := by
      intro g hg
      have hg' : (#((univ : Finset J).filter fun j ↦ insert (g j) S ∈ H.edges) : ℝ) ≤
          (q - δ) * (L : ℝ) := (mem_filter.mp hg).2
      have hJeq : ((univ : Finset J).filter fun j ↦ g j ∈ A) =
          ((univ : Finset J).filter fun j ↦ insert (g j) S ∈ H.edges) := by
        ext j; simp [A]
      exact mem_filter.mpr ⟨mem_univ g, by rwa [hJeq, hJcard]⟩
    refine ((Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_filter_tuple_hit_le (J := J) A hq0 hq1 hδ hA)).trans_eq ?_
    rw [hJcard]
  have hFcard : (#Fset : ℝ) ≤ (Fintype.card V : ℝ) ^ (k - 1) := by
    have hle : #Fset ≤ Fintype.card V ^ (k - 1) := by
      refine (card_le_card (filter_subset _ _)).trans_eq ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_coe, hIcard]
    exact_mod_cast hle
  have hLhalf : (m : ℝ) / 2 ≤ (L : ℝ) := by
    have h2 : m ≤ 2 * L := by omega
    have h2R : (m : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast h2
    linarith
  calc (∑ f ∈ Fset, (#(Gset f) : ℝ))
      ≤ ∑ _f ∈ Fset, (Fintype.card V : ℝ) ^ L * Real.exp (-(δ ^ 2 / 2) * (L : ℝ)) :=
        sum_le_sum hinner
    _ = (#Fset : ℝ) * ((Fintype.card V : ℝ) ^ L * Real.exp (-(δ ^ 2 / 2) * (L : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) ^ (k - 1) *
          ((Fintype.card V : ℝ) ^ L * Real.exp (-(δ ^ 2 / 2) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hFcard (by positivity)
    _ = (Fintype.card V : ℝ) ^ m * Real.exp (-(δ ^ 2 / 2) * (L : ℝ)) := by
        rw [← mul_assoc, ← pow_add, show k - 1 + L = m by omega]
    _ ≤ (Fintype.card V : ℝ) ^ m * Real.exp (-(δ ^ 2 / 4) * (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_nonneg δ]

private lemma card_bad_injective_le {k m : ℕ} (hk : 2 ≤ k) (hkm : 2 * (k - 1) ≤ m)
    {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    {q ε : ℝ} (hε : 0 < ε) (hqε : ε < q) (hq1 : q ≤ 1)
    (hm_lin : ((k - 1 : ℕ) : ℝ) ≤ (ε / 4) * (m : ℝ))
    (hm_tail : (m.choose (k - 1) : ℝ) * Real.exp (-((ε / 2) ^ 2 / 4) * (m : ℝ)) ≤ 1 / 4)
    (hcodeg : ∀ S : Finset V, #S = k - 1 → q * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) :
    (#((univ : Finset (Fin m → V)).filter fun ω ↦
        Function.Injective ω ∧
          univ.image ω ∉ (((univ : Finset V).powersetCard m).filter fun U ↦
            ∀ T ⊆ U, #T = k - 1 →
              (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ))) : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card V : ℝ) ^ m := by
  let δ : ℝ := ε / 2
  let L : ℕ := m - (k - 1)
  have hδ : 0 < δ := half_pos hε
  have hq0 : 0 ≤ q := (hε.trans hqε).le
  have hk1 : 1 ≤ k := by omega
  have hthresh : (q - ε) * (m : ℝ) ≤ (q - δ) * (L : ℝ) := by
    have hL : (L : ℝ) = (m : ℝ) - ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.cast_sub (by omega : k - 1 ≤ m)
    have hqd_le : (q - δ) * ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    have hdiff : (q - δ) * ((m : ℝ) - ((k - 1 : ℕ) : ℝ)) - (q - ε) * (m : ℝ) =
        (ε / 2) * (m : ℝ) - (q - δ) * ((k - 1 : ℕ) : ℝ) := by
      dsimp only [δ]; ring
    rw [hL]
    linarith
  let GoodSubsets := ((univ : Finset V).powersetCard m).filter fun U ↦
    ∀ T ⊆ U, #T = k - 1 → (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ)
  let BadFor : Finset (Fin m) → Finset (Fin m → V) := fun I ↦
    (univ : Finset (Fin m → V)).filter fun ω ↦
      #(I.image ω) = k - 1 ∧
        (#((univ \ I).filter fun j ↦ insert (ω j) (I.image ω) ∈ H.edges) : ℝ) ≤
          (q - δ) * (L : ℝ)
  have hcov : ((univ : Finset (Fin m → V)).filter fun ω ↦
        Function.Injective ω ∧ univ.image ω ∉ GoodSubsets) ⊆
      ((univ : Finset (Fin m)).powersetCard (k - 1)).biUnion BadFor := by
    intro ω hω
    rcases mem_filter.mp hω with ⟨_, hinj, hnotMem⟩
    have himg_mem : univ.image ω ∈ (univ : Finset V).powersetCard m := by
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hbad : ¬ ∀ T ⊆ univ.image ω, #T = k - 1 →
        (q - ε) * (m : ℝ) ≤ ((H.induce (univ.image ω)).codegree T : ℝ) :=
      fun hall ↦ hnotMem (mem_filter.mpr ⟨himg_mem, hall⟩)
    push Not at hbad
    rcases hbad with ⟨T, hTU, hTcard, hTlt⟩
    let I : Finset (Fin m) := univ.filter fun i ↦ ω i ∈ T
    have hIimg : I.image ω = T := by
      ext v
      simp only [I, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hv ↦
        let ⟨i, _, hEq⟩ := mem_image.mp (hTU hv); ⟨i, hEq.symm ▸ hv, hEq⟩⟩
    have hIcard : #I = k - 1 := by
      rw [← card_image_of_injective I hinj, hIimg, hTcard]
    have hcnt_le : #((univ \ I).filter fun j ↦ insert (ω j) T ∈ H.edges) ≤
        (H.induce (univ.image ω)).codegree T := by
      rw [codegree_induce_eq_card_filter_insert hk1 H hTU hTcard]
      exact card_le_card_of_injOn ω
        (fun j hj ↦ mem_filter.mpr ⟨mem_image_of_mem ω (mem_univ j), (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ hEq ↦ hinj hEq)
    have hcntR : (#((univ \ I).filter fun j ↦ insert (ω j) (I.image ω) ∈ H.edges) : ℝ) ≤
        (q - δ) * (L : ℝ) := by
      rw [hIimg]
      exact ((Nat.cast_le.mpr hcnt_le).trans hTlt.le).trans hthresh
    exact mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ I, hIcard⟩,
      mem_filter.mpr ⟨mem_univ ω, by rw [hIimg, hTcard], hcntR⟩⟩
  have hbiUnion_nat : #((univ : Finset (Fin m → V)).filter fun ω ↦
        Function.Injective ω ∧ univ.image ω ∉ GoodSubsets) ≤
      ∑ I ∈ (univ : Finset (Fin m)).powersetCard (k - 1), #(BadFor I) :=
    (card_le_card hcov).trans card_biUnion_le
  calc (#((univ : Finset (Fin m → V)).filter fun ω ↦
          Function.Injective ω ∧ univ.image ω ∉ GoodSubsets) : ℝ)
      ≤ ∑ I ∈ (univ : Finset (Fin m)).powersetCard (k - 1), (#(BadFor I) : ℝ) := by
        exact_mod_cast hbiUnion_nat
    _ ≤ ∑ _I ∈ (univ : Finset (Fin m)).powersetCard (k - 1),
          (Fintype.card V : ℝ) ^ m * Real.exp (-(δ ^ 2 / 4) * (m : ℝ)) :=
        sum_le_sum fun I hI ↦ card_badFor_le hk1 hkm H hq0 hq1 hδ hcodeg hI
    _ = ((m.choose (k - 1) : ℝ) * Real.exp (-(δ ^ 2 / 4) * (m : ℝ))) *
          (Fintype.card V : ℝ) ^ m := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hm_tail (by positivity)

end TupleCombinatorics

/-! ### Main subset-sampling concentration theorems -/

/-- **Subset-sampling concentration of minimum codegree (Mubayi–Zhao).**
For every uniformity `k ≥ 2`, real threshold `q`, and margin `ε > 0`, there exists `m₀ ≥ k` such
that for every `m ≥ m₀`, there exists `N₀ ≥ m` such that whenever `H` is a `k`-uniform hypergraph on
a finite vertex type `V` with `|V| ≥ N₀` whose `(k - 1)`-subsets all have codegree at least
`q * |V|`, at least half of all `m`-element vertex subsets `U ⊆ V` induce a subhypergraph in which
every `(k - 1)`-subset `T ⊆ U` has codegree at least `(q - ε) * m`. -/
theorem card_powersetCard_induce_codegree_ge
    {k : ℕ} (hk : 2 ≤ k) (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, k ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
      ∃ N₀ : ℕ, m ≤ N₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ S : Finset V, #S = k - 1 → q * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) →
        (1 / 2 : ℝ) * ((Fintype.card V).choose m : ℝ) ≤
          (#(((univ : Finset V).powersetCard m).filter fun U ↦
              ∀ T ⊆ U, #T = k - 1 → (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ)) : ℝ) := by
  by_cases hqε : q ≤ ε
  · refine ⟨k, le_rfl, fun {m} _ ↦ ⟨m, le_rfl, fun {V} _ _ H _ _ ↦ ?_⟩⟩
    have hall : (((univ : Finset V).powersetCard m).filter fun U ↦
        ∀ T ⊆ U, #T = k - 1 → (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ)) =
        (univ : Finset V).powersetCard m :=
      filter_true_of_mem fun U _ T _ _ ↦
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqε) (Nat.cast_nonneg m)).trans
          (Nat.cast_nonneg _)
    rw [hall, card_powersetCard, card_univ]
    have hnn : (0 : ℝ) ≤ ((Fintype.card V).choose m : ℝ) := Nat.cast_nonneg _
    linarith
  push Not at hqε
  by_cases hq1 : 1 < q
  · refine ⟨k, le_rfl, fun {m} hm ↦ ⟨m, le_rfl, fun {V} _ _ H hNV hcodeg ↦ ?_⟩⟩
    exfalso
    have hkN : k ≤ Fintype.card V := hm.trans hNV
    have hne : ((univ : Finset V).powersetCard (k - 1)).Nonempty := by
      rw [← card_pos, card_powersetCard, card_univ]
      exact Nat.choose_pos (by omega)
    rcases hne with ⟨S, hS⟩
    have hScard : #S = k - 1 := (mem_powersetCard.mp hS).2
    have hle : H.codegree S ≤ Fintype.card V - (k - 1) :=
      codegree_le_card_sub (by omega) H hScard
    have hlt_nat : H.codegree S < Fintype.card V := by omega
    have hltR : (H.codegree S : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hlt_nat
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      by exact_mod_cast (by omega : 0 < Fintype.card V)
    nlinarith [hcodeg S hScard]
  push Not at hq1
  obtain ⟨M, hM⟩ := choose_mul_exp_neg_le_quarter (k - 1)
    (by positivity : 0 < (ε / 2) ^ 2 / 4)
  let m₀ : ℕ := max (2 * (k - 1)) (max ⌈((k - 1 : ℕ) : ℝ) / (ε / 4)⌉₊ M)
  refine ⟨m₀, by omega, fun {m} hm ↦ ⟨max m (4 * m ^ 2), le_max_left _ _,
    fun {V} _ _ H hNV hcodeg ↦ ?_⟩⟩
  have hkm : 2 * (k - 1) ≤ m := (le_max_left _ _).trans hm
  have hm_rhs : max ⌈((k - 1 : ℕ) : ℝ) / (ε / 4)⌉₊ M ≤ m := (le_max_right _ _).trans hm
  have hm_lin : ((k - 1 : ℕ) : ℝ) ≤ (ε / 4) * (m : ℝ) := by
    have hceil : ((k - 1 : ℕ) : ℝ) / (ε / 4) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hm_rhs)
    rwa [div_le_iff₀ (by positivity), mul_comm (m : ℝ)] at hceil
  have hm_tail : (m.choose (k - 1) : ℝ) * Real.exp (-((ε / 2) ^ 2 / 4) * (m : ℝ)) ≤ 1 / 4 :=
    hM ((le_max_right _ _).trans hm_rhs)
  have hN4 : 4 * m ^ 2 ≤ Fintype.card V := (le_max_right _ _).trans hNV
  let GoodSubsets := ((univ : Finset V).powersetCard m).filter fun U ↦
    ∀ T ⊆ U, #T = k - 1 → (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ)
  let Inj := (univ : Finset (Fin m → V)).filter Function.Injective
  let GoodInj := (univ : Finset (Fin m → V)).filter fun ω ↦
    Function.Injective ω ∧ univ.image ω ∈ GoodSubsets
  let BadInj := (univ : Finset (Fin m → V)).filter fun ω ↦
    Function.Injective ω ∧ univ.image ω ∉ GoodSubsets
  have hGoodInj_card : #GoodInj = #GoodSubsets * m.factorial :=
    card_filter_injective_image_mem (filter_subset _ _)
  have hInj_le_pow : ((Fintype.card V).choose m : ℝ) * (m.factorial : ℝ) ≤
      (Fintype.card V : ℝ) ^ m := by
    have hInj_eq : #Inj = ((univ : Finset V).powersetCard m).card * m.factorial := by
      have h1 := card_filter_injective_image_mem (Subset.rfl :
        (univ : Finset V).powersetCard m ⊆ (univ : Finset V).powersetCard m)
      have h2 : ((univ : Finset (Fin m → V)).filter fun ω ↦
          Function.Injective ω ∧ univ.image ω ∈ (univ : Finset V).powersetCard m) = Inj := by
        ext ω
        simp only [Inj, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ,
          and_iff_left_iff_imp]
        intro hinj
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      rwa [h2] at h1
    have hle : #Inj ≤ Fintype.card V ^ m :=
      (card_le_card (filter_subset _ _)).trans_eq
        (by rw [card_univ, Fintype.card_fun, Fintype.card_fin])
    rw [hInj_eq, card_powersetCard, card_univ] at hle
    exact_mod_cast hle
  have hInj_split : #Inj ≤ #GoodInj + #BadInj := by
    refine (card_le_card fun ω hω ↦ ?_).trans (card_union_le _ _)
    have hinj : Function.Injective ω := (mem_filter.mp hω).2
    by_cases hgood : univ.image ω ∈ GoodSubsets
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ ω, hinj, hgood⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ ω, hinj, hgood⟩)
  have hInj_lb : (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ m ≤ (#Inj : ℝ) :=
    three_quarters_pow_le_card_injective (by omega) hN4
  have hBad_ub : (#BadInj : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ) ^ m :=
    card_bad_injective_le hk hkm H hε hqε hq1 hm_lin hm_tail hcodeg
  have hInj_splitR : (#Inj : ℝ) ≤ (#GoodSubsets : ℝ) * (m.factorial : ℝ) + (#BadInj : ℝ) := by
    have : #Inj ≤ #GoodSubsets * m.factorial + #BadInj := hGoodInj_card ▸ hInj_split
    exact_mod_cast this
  have hGood_lb : (1 / 2 : ℝ) * (((Fintype.card V).choose m : ℝ) * (m.factorial : ℝ)) ≤
      (#GoodSubsets : ℝ) * (m.factorial : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact le_of_mul_le_mul_right (by linarith :
    ((1 / 2 : ℝ) * ((Fintype.card V).choose m : ℝ)) * (m.factorial : ℝ) ≤
      (#GoodSubsets : ℝ) * (m.factorial : ℝ)) hfac_pos

/-- **Existence of a codegree-preserving sampled vertex subset (Mubayi–Zhao).**
For every uniformity `k ≥ 2`, real threshold `q`, and margin `ε > 0`, there exists `m₀ ≥ k` such
that for every `m ≥ m₀`, there exists `N₀ ≥ m` such that whenever `H` is a `k`-uniform hypergraph on
a finite vertex type `V` with `|V| ≥ N₀` whose `(k - 1)`-subsets all have codegree at least
`q * |V|`, there exists an `m`-element vertex subset `U ∈ (univ : Finset V).powersetCard m` such
that every `(k - 1)`-subset `T ⊆ U` satisfies `(q - ε) * m ≤ (H.induce U).codegree T`. -/
theorem exists_powersetCard_induce_codegree_ge
    {k : ℕ} (hk : 2 ≤ k) (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, k ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
      ∃ N₀ : ℕ, m ≤ N₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ S : Finset V, #S = k - 1 → q * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) →
        ∃ U ∈ (univ : Finset V).powersetCard m,
          ∀ T ⊆ U, #T = k - 1 → (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ) := by
  obtain ⟨m₀, hm₀, hmain⟩ := card_powersetCard_induce_codegree_ge hk q hε
  refine ⟨m₀, hm₀, fun {m} hm ↦ ?_⟩
  obtain ⟨N₀, hmN₀, hN₀⟩ := hmain hm
  refine ⟨N₀, hmN₀, fun {V} _ _ H hNV hcodeg ↦ ?_⟩
  have hchoose_pos : (0 : ℝ) < ((Fintype.card V).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hmN₀.trans hNV))
  have hcard_pos : (0 : ℝ) < (#(((univ : Finset V).powersetCard m).filter fun U ↦
      ∀ T ⊆ U, #T = k - 1 → (q - ε) * (m : ℝ) ≤ ((H.induce U).codegree T : ℝ)) : ℝ) :=
    (mul_pos (by norm_num) hchoose_pos).trans_le (hN₀ H hNV hcodeg)
  rcases card_pos.mp (Nat.cast_pos.mp hcard_pos) with ⟨U, hU⟩
  exact ⟨U, (mem_filter.mp hU).1, (mem_filter.mp hU).2⟩

end Papers.arxiv_2502_13485
