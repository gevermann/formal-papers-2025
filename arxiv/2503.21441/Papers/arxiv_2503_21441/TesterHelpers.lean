module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21441.Chernoff
public import Papers.arxiv_2503_21441.Container
import TauCeti.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Conditioning Helpers for the Tolerant Tester

This module provides the decision predicate, double-counting completeness lemma, fingerprint
counting bound, and conditioned hypergeometric tail lemma supporting Section 3 (`main.tex:311-395`)
of Cameron Seth, *A Tolerant Independent Set Tester* (`arXiv:2503.21441`).
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section TesterDecision

/-- The decision predicate of the canonical tolerant independent set tester (`main.tex:328`):
accepts a sampled graph `K` on `Fin s` iff it contains a subset `J` of size `m` with strictly
fewer than `thresh` edges. -/
def tolerantIndepSetDecision (s m : ℕ) (thresh : ℝ) (K : SimpleGraph (Fin s)) : Prop :=
  ∃ J : Finset (Fin s), J.card = m ∧ (inducedEdgeCount K J : ℝ) < thresh

/-- Embedding invariance of `tolerantIndepSetDecision`: `D (G.comap e)` holds iff `univ.image e`
contains an `m`-subset with strictly fewer than `thresh` edges in `G`. -/
theorem tolerantIndepSetDecision_comap_iff {n s : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (thresh : ℝ) (e : Fin s ↪ Fin n) :
    tolerantIndepSetDecision s m thresh (G.comap e) ↔
      ∃ J : Finset (Fin n), J ⊆ Finset.univ.image e ∧ J.card = m ∧
        (inducedEdgeCount G J : ℝ) < thresh := by
  constructor
  · rintro ⟨J, hJcard, hJedge⟩
    have hme : J.map e = J.image e := by ext; simp
    refine ⟨J.image e, Finset.image_subset_image (Finset.subset_univ J), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective, hJcard]
    · rwa [inducedEdgeCount_comap_embedding G e J, hme] at hJedge
  · rintro ⟨J', hJ'sub, hJ'card, hJ'edge⟩
    let J : Finset (Fin s) := Finset.univ.filter fun i ↦ e i ∈ J'
    have himg : J.image e = J' := by
      ext v
      simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        rcases Finset.mem_image.mp (hJ'sub hv) with ⟨i, _, rfl⟩
        exact ⟨i, hv, rfl⟩
    have hme : J.map e = J.image e := by ext; simp
    refine ⟨J, ?_, ?_⟩
    · rw [← Finset.card_image_of_injective J e.injective, himg, hJ'card]
    · rw [inducedEdgeCount_comap_embedding G e J, hme, himg]
      exact hJ'edge

/-- Embedding invariance of `IsClose · (HasRhoIndepSet · ρ) ε₁` on `Fin n` (used for the
full-graph deterministic tester when `n < s₀`). -/
theorem isClose_comap_iff_self {n : ℕ} (G : SimpleGraph (Fin n)) (ρ ε₁ : ℝ)
    (e : Fin n ↪ Fin n) :
    IsClose (G.comap e) (fun H ↦ HasRhoIndepSet H ρ) ε₁ ↔
      IsClose G (fun H ↦ HasRhoIndepSet H ρ) ε₁ := by
  rw [isClose_hasRhoIndepSet_iff, isClose_hasRhoIndepSet_iff]
  have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp e.injective
  constructor
  · rintro ⟨U, hUcard, hUedge⟩
    have hme : U.map e = U.image e := by ext; simp
    refine ⟨U.image e, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective, hUcard]
    · rwa [inducedEdgeCount_comap_embedding G e U, hme] at hUedge
  · rintro ⟨U', hU'card, hU'edge⟩
    let U : Finset (Fin n) := Finset.univ.filter fun i ↦ e i ∈ U'
    have himg : U.image e = U' := by
      ext v
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        rcases hbij.2 v with ⟨i, rfl⟩
        exact ⟨i, hv, rfl⟩
    have hme : U.map e = U.image e := by ext; simp
    refine ⟨U, ?_, ?_⟩
    · rw [← Finset.card_image_of_injective U e.injective, himg, hU'card]
    · rw [inducedEdgeCount_comap_embedding G e U, hme, himg]
      exact hU'edge

end TesterDecision

section CombinatorialHelpers

/-- Elementary binomial upper bound `s.choose f ≤ s ^ f`. -/
theorem choose_le_pow (s f : ℕ) : s.choose f ≤ s ^ f := by
  have h1 : f.factorial * s.choose f = s.descFactorial f :=
    (Nat.descFactorial_eq_factorial_mul_choose s f).symm
  have h2 : s.descFactorial f ≤ s ^ f := Nat.descFactorial_le_pow s f
  have h3 : s.choose f ≤ f.factorial * s.choose f :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos f)
  exact h3.trans (h1 ▸ h2)

/-- Number of `s`-subsets `S ⊆ Fin n` containing a fixed `m`-subset `J ⊆ U` and intersecting `U`
in exactly `k` vertices equals `((U.card - m).choose (k - m)) * ((n - U.card).choose (s - k))`. -/
private theorem card_powersetCard_superset_inter_eq {n s m k : ℕ}
    {U J : Finset (Fin n)} (hJU : J ⊆ U) (hJm : J.card = m) (hmk : m ≤ k) (hks : k ≤ s) :
    #(((Finset.univ : Finset (Fin n)).powersetCard s).filter
        fun S ↦ J ⊆ S ∧ (S ∩ U).card = k) =
      (U.card - m).choose (k - m) * (n - U.card).choose (s - k) := by
  let lhs := ((Finset.univ : Finset (Fin n)).powersetCard s).filter
    fun S ↦ J ⊆ S ∧ (S ∩ U).card = k
  let rhs := ((Finset.univ \ J).powersetCard (s - m)).filter
    fun W ↦ (W ∩ (U \ J)).card = k - m
  have hcard_eq : lhs.card = rhs.card := by
    refine Finset.card_bij (fun S _ ↦ S \ J) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hJS, hSU⟩
      rcases Finset.mem_powersetCard.mp hSpow with ⟨_, hScard⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hJS, hScard, hJm]
      · have heq : (S \ J) ∩ (U \ J) = (S ∩ U) \ J := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hJSU : J ⊆ S ∩ U := Finset.subset_inter hJS hJU
        rw [heq, Finset.card_sdiff_of_subset hJSU, hSU, hJm]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hJS₁ : J ⊆ S₁ := (Finset.mem_filter.mp hS₁).2.1
      have hJS₂ : J ⊆ S₂ := (Finset.mem_filter.mp hS₂).2.1
      rw [← Finset.sdiff_union_of_subset hJS₁, ← Finset.sdiff_union_of_subset hJS₂, heq]
    · intro W hW
      rcases Finset.mem_filter.mp hW with ⟨hWpow, hWU⟩
      rcases Finset.mem_powersetCard.mp hWpow with ⟨hWsub, hWcard⟩
      have hdisj : Disjoint W J := Disjoint.mono_left hWsub Finset.sdiff_disjoint
      refine ⟨W ∪ J, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hWcard, hJm]; omega
      · have heq : (W ∪ J) ∩ U = (W ∩ (U \ J)) ∪ J := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxW | hxJ, hxU⟩
            · by_cases h : x ∈ J
              · exact Or.inr h
              · exact Or.inl ⟨hxW, hxU, h⟩
            · exact Or.inr hxJ
          · rintro (⟨hxW, hxU, _⟩ | hxJ)
            · exact ⟨Or.inl hxW, hxU⟩
            · exact ⟨Or.inr hxJ, hJU hxJ⟩
        have hdisj2 : Disjoint (W ∩ (U \ J)) J :=
          Disjoint.mono_left Finset.inter_subset_left hdisj
        rw [heq, Finset.card_union_of_disjoint hdisj2, hWU, hJm]; omega
  rw [hcard_eq]
  have hcnt := Finset.card_filter_powersetCard_card_inter (Finset.univ \ J) (U \ J)
    (by omega : k - m ≤ s - m)
  have hinter : (Finset.univ \ J) ∩ (U \ J) = U \ J :=
    Finset.inter_eq_right.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ U) Finset.Subset.rfl)
  have hsdiff : (Finset.univ \ J) \ (U \ J) = Finset.univ \ U := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxJ, hnot⟩ hxU
      exact hnot ⟨hxU, hxJ⟩
    · intro hxU
      exact ⟨fun hxJ ↦ hxU (hJU hxJ), fun h ↦ hxU h.1⟩
  rw [hcnt, hinter, hsdiff, Finset.card_sdiff_of_subset hJU,
    Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hJm]
  have hsub : s - m - (k - m) = s - k := by omega
  rw [hsub]

/-- Double-counting Markov bound for completeness: among `s`-subsets `S ⊆ Fin n` with
`|S ∩ U| ≥ m`, the fraction containing no `m`-subset `J ⊆ S ∩ U` with `|E(J)| < thresh` is at
most `(average of |E(J)| over J ∈ U.powersetCard m) / thresh`. -/
theorem completeness_bad_count_le {n s m : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (thresh : ℝ) :
    let A := ((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S ↦ m ≤ (S ∩ U).card
    let bad := A.filter fun S ↦
      ∀ J ∈ (S ∩ U).powersetCard m, thresh ≤ (inducedEdgeCount G J : ℝ)
    (bad.card : ℝ) * thresh * (U.card.choose m : ℝ) ≤
      (A.card : ℝ) * ∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ) := by
  classical
  intro A bad
  have hbad_split :
      (bad.card : ℝ) = ∑ k ∈ Finset.Icc m s,
        (#(bad.filter fun S ↦ (S ∩ U).card = k) : ℝ) := by
    have hnat : bad.card = ∑ k ∈ Finset.Icc m s, #(bad.filter fun S ↦ (S ∩ U).card = k) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := fun S ↦ (S ∩ U).card) (t := Finset.Icc m s)]
      · refine Finset.sum_congr rfl fun k _ ↦ (Finset.card_eq_sum_ones _).symm
      · intro S hS
        have hSA : S ∈ A := (Finset.mem_filter.mp hS).1
        rcases Finset.mem_filter.mp hSA with ⟨hSpow, hmle⟩
        have hle_s : (S ∩ U).card ≤ s := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := U))
          rwa [(Finset.mem_powersetCard.mp hSpow).2] at this
        exact Finset.mem_Icc.mpr ⟨hmle, hle_s⟩
    exact_mod_cast hnat
  have hA_split :
      (A.card : ℝ) = ∑ k ∈ Finset.Icc m s,
        (#(A.filter fun S ↦ (S ∩ U).card = k) : ℝ) := by
    have hnat : A.card = ∑ k ∈ Finset.Icc m s, #(A.filter fun S ↦ (S ∩ U).card = k) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := fun S ↦ (S ∩ U).card) (t := Finset.Icc m s)]
      · refine Finset.sum_congr rfl fun k _ ↦ (Finset.card_eq_sum_ones _).symm
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSpow, hmle⟩
        have hle_s : (S ∩ U).card ≤ s := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := U))
          rwa [(Finset.mem_powersetCard.mp hSpow).2] at this
        exact Finset.mem_Icc.mpr ⟨hmle, hle_s⟩
    exact_mod_cast hnat
  rw [hbad_split, hA_split, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hmk, hks⟩
  let Ak := A.filter fun S ↦ (S ∩ U).card = k
  let badk := bad.filter fun S ↦ (S ∩ U).card = k
  have hAk_eq : Ak = ((Finset.univ : Finset (Fin n)).powersetCard s).filter
      fun S ↦ (S ∩ U).card = k := by
    ext S
    simp only [Ak, A, Finset.mem_filter]
    exact ⟨fun ⟨⟨hS, _⟩, hk'⟩ ↦ ⟨hS, hk'⟩, fun ⟨hS, hk'⟩ ↦ ⟨⟨hS, hk'.symm ▸ hmk⟩, hk'⟩⟩
  have hbadk_sub : badk ⊆ Ak := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSb, hk'⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSb).1, hk'⟩
  have hkch_pos : (0 : ℝ) < (k.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmk
  have hstep1 :
      (badk.card : ℝ) * thresh * (k.choose m : ℝ) ≤
        ∑ S ∈ Ak, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) := by
    have h1 : (badk.card : ℝ) * (thresh * (k.choose m : ℝ)) ≤
        ∑ S ∈ badk, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) := by
      calc
        (badk.card : ℝ) * (thresh * (k.choose m : ℝ))
            = ∑ _S ∈ badk, thresh * (k.choose m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ badk, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hSbad : S ∈ bad := (Finset.mem_filter.mp hS).1
              have hSk : (S ∩ U).card = k := (Finset.mem_filter.mp hS).2
              have hall := (Finset.mem_filter.mp hSbad).2
              calc
                thresh * (k.choose m : ℝ)
                    = ∑ _J ∈ (S ∩ U).powersetCard m, thresh := by
                      rw [Finset.sum_const, Finset.card_powersetCard, hSk, nsmul_eq_mul, mul_comm]
                _ ≤ ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) :=
                      Finset.sum_le_sum fun J hJ ↦ hall J hJ
    have h2 :
        ∑ S ∈ badk, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) ≤
          ∑ S ∈ Ak, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbadk_sub
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    linarith
  have hswap :
      ∑ S ∈ Ak, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) =
        (((U.card - m).choose (k - m) * (n - U.card).choose (s - k) : ℕ) : ℝ) *
          ∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ) := by
    have hcomm :
        ∑ S ∈ Ak, ∑ J ∈ (S ∩ U).powersetCard m, (inducedEdgeCount G J : ℝ) =
          ∑ J ∈ U.powersetCard m,
            ∑ _S ∈ Ak.filter (fun S ↦ J ⊆ S), (inducedEdgeCount G J : ℝ) := by
      refine Finset.sum_comm' (fun S J ↦ ?_)
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
      tauto
    rw [hcomm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rcases Finset.mem_powersetCard.mp hJ with ⟨hJU, hJm⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : Ak.filter (fun S ↦ J ⊆ S) =
        ((Finset.univ : Finset (Fin n)).powersetCard s).filter
          fun S ↦ J ⊆ S ∧ (S ∩ U).card = k := by
      rw [hAk_eq]
      ext S
      simp only [Finset.mem_filter]
      tauto
    rw [hfilt, card_powersetCard_superset_inter_eq hJU hJm hmk hks]
  have hAk_card : Ak.card = U.card.choose k * (n - U.card).choose (s - k) := by
    rw [hAk_eq]
    have hcnt := Finset.card_filter_powersetCard_card_inter
      (Finset.univ : Finset (Fin n)) U hks
    simpa only [Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin] using hcnt
  by_cases hkU : k ≤ U.card
  · have htrinom : U.card.choose k * k.choose m = U.card.choose m * (U.card - m).choose (k - m) :=
      Nat.choose_mul hmk
    have hmul := mul_le_mul_of_nonneg_right (hswap ▸ hstep1)
      (Nat.cast_nonneg (α := ℝ) (U.card.choose m))
    have htrinom_real :
        (((U.card - m).choose (k - m) * (n - U.card).choose (s - k) : ℕ) : ℝ) *
            (U.card.choose m : ℝ) =
          (Ak.card : ℝ) * (k.choose m : ℝ) := by
      rw [hAk_card]
      have hnat : (U.card - m).choose (k - m) * (n - U.card).choose (s - k) * U.card.choose m =
          U.card.choose k * (n - U.card).choose (s - k) * k.choose m := by
        calc
          (U.card - m).choose (k - m) * (n - U.card).choose (s - k) * U.card.choose m
              = (U.card.choose m * (U.card - m).choose (k - m)) * (n - U.card).choose (s - k) := by
                ring
          _ = (U.card.choose k * k.choose m) * (n - U.card).choose (s - k) := by rw [htrinom]
          _ = U.card.choose k * (n - U.card).choose (s - k) * k.choose m := by ring
      exact_mod_cast hnat
    have hlhs : badk.card * thresh * (k.choose m : ℝ) * (U.card.choose m : ℝ) =
        ((badk.card : ℝ) * thresh * (U.card.choose m : ℝ)) * (k.choose m : ℝ) := by ring
    have hrhs :
        (((U.card - m).choose (k - m) * (n - U.card).choose (s - k) : ℕ) : ℝ) *
            (∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) * (U.card.choose m : ℝ) =
          ((Ak.card : ℝ) * ∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) *
            (k.choose m : ℝ) := by
      calc
        (((U.card - m).choose (k - m) * (n - U.card).choose (s - k) : ℕ) : ℝ) *
            (∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) * (U.card.choose m : ℝ)
            = ((((U.card - m).choose (k - m) * (n - U.card).choose (s - k) : ℕ) : ℝ) *
                (U.card.choose m : ℝ)) *
              (∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) := by ring
        _ = ((Ak.card : ℝ) * (k.choose m : ℝ)) *
              (∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) := by rw [htrinom_real]
        _ = ((Ak.card : ℝ) * ∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)) *
              (k.choose m : ℝ) := by ring
    rw [hlhs, hrhs] at hmul
    exact le_of_mul_le_mul_right hmul hkch_pos
  · push Not at hkU
    have hAk0 : Ak.card = 0 := by rw [hAk_card, Nat.choose_eq_zero_of_lt hkU, zero_mul]
    have hbadk0 : badk.card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_le_card hbadk_sub).trans hAk0.le)
    change (badk.card : ℝ) * thresh * (U.card.choose m : ℝ) ≤
      (Ak.card : ℝ) * ∑ J ∈ U.powersetCard m, (inducedEdgeCount G J : ℝ)
    rw [hbadk0, hAk0]
    simp

/-- Counting fingerprints on `Fin n` with `f` distinct vertices and sequence length `k`
(`main.tex:380`): at most `n.choose f * (2 f)^k * (k f + 1)`. -/
theorem card_filter_fingerprints_le {n f k : ℕ}
    (ℱ : Finset (Fingerprint (Fin n)))
    (hℱ : ∀ fp ∈ ℱ, fp.IsOn Finset.univ) :
    #(ℱ.filter fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k) ≤
      n.choose f * ((2 * f) ^ k * (k * f + 1)) := by
  classical
  let filt := ℱ.filter fun fp ↦ fp.verts.card = f ∧ fp.seq.length = k
  have hfib : filt.card =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard f,
        #(filt.filter fun fp ↦ fp.verts = U) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun fp : Fingerprint (Fin n) ↦ fp.verts)
      (t := (Finset.univ : Finset (Fin n)).powersetCard f)]
    · refine Finset.sum_congr rfl fun U _ ↦ (Finset.card_eq_sum_ones _).symm
    · intro fp hfp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hfp).2.1⟩
  rw [hfib]
  have hbound : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard f,
      #(filt.filter fun fp ↦ fp.verts = U) ≤ (2 * f) ^ k * (k * f + 1) := by
    intro U hU
    have hUcard : U.card = f := (Finset.mem_powersetCard.mp hU).2
    let fiber := filt.filter fun fp ↦ fp.verts = U
    let T := (Fin k → {v : Fin n // v ∈ U} × StepOp) × Option (Fin k × {v : Fin n // v ∈ U})
    let encode : {fp : Fingerprint (Fin n) // fp ∈ fiber} → T := fun ⟨fp, hfp⟩ ↦
      have hfp' := Finset.mem_filter.mp hfp
      have hfilt' := Finset.mem_filter.mp hfp'.1
      have hUeq : fp.verts = U := hfp'.2
      have hlen : fp.seq.length = k := hfilt'.2.2
      have hon : fp.IsOn Finset.univ := hℱ fp hfilt'.1
      have hseq : Fin k → {v : Fin n // v ∈ U} × StepOp := fun i ↦
        let p := fp.seq[i.val]'(hlen ▸ i.2)
        have hp_mem : p ∈ fp.seq := List.getElem_mem (hlen ▸ i.2)
        have hp_vert : p.1 ∈ U := by
          rw [← hUeq, Fingerprint.mem_verts_iff]
          exact Or.inl ⟨p.2, hp_mem⟩
        (⟨p.1, hp_vert⟩, p.2)
      have hrev : Option (Fin k × {v : Fin n // v ∈ U}) :=
        match hr : fp.rev with
        | none => none
        | some (idx, v) =>
          have hmem_rev : (idx, v) ∈ fp.rev := Option.mem_def.mpr hr
          have hidx_lt : idx < k := hlen ▸ hon.rev_lt_length hmem_rev
          have hv_vert : v ∈ U := by
            rw [← hUeq, Fingerprint.mem_verts_iff]
            exact Or.inr ⟨idx, hmem_rev⟩
          some (⟨idx, hidx_lt⟩, ⟨v, hv_vert⟩)
      (hseq, hrev)
    have hinj : Function.Injective encode := by
      rintro ⟨fp₁, hfp₁⟩ ⟨fp₂, hfp₂⟩ heq
      apply Subtype.ext
      have hlen₁ : fp₁.seq.length = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hfp₁).1).2.2
      have hlen₂ : fp₂.seq.length = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hfp₂).1).2.2
      have h1 : (encode ⟨fp₁, hfp₁⟩).1 = (encode ⟨fp₂, hfp₂⟩).1 := congrArg Prod.fst heq
      have h2 : (encode ⟨fp₁, hfp₁⟩).2 = (encode ⟨fp₂, hfp₂⟩).2 := congrArg Prod.snd heq
      apply Fingerprint.ext
      · apply List.ext_getElem (hlen₁.trans hlen₂.symm)
        intro i hi₁ hi₂
        have hi := congrFun h1 ⟨i, hlen₁ ▸ hi₁⟩
        dsimp only [encode] at hi
        apply Prod.ext
        · exact congrArg (fun p ↦ p.1.1) hi
        · exact congrArg (fun p ↦ p.2) hi
      · dsimp only [encode] at h2
        split at h2 <;> rename_i hr₁ <;> split at h2 <;> rename_i hr₂
        · rw [hr₁, hr₂]
        · exact nomatch h2
        · exact nomatch h2
        · injection h2 with hpair
          have hidx := congrArg (fun p ↦ p.1.1) hpair
          have hv := congrArg (fun p ↦ p.2.1) hpair
          dsimp only at hidx hv
          rw [hr₁, hr₂, hidx, hv]
    have hle := Fintype.card_le_of_injective encode hinj
    rw [Fintype.card_coe fiber] at hle
    have hcardT : Fintype.card T = (2 * f) ^ k * (k * f + 1) := by
      simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
        Fintype.card_coe, hUcard, card_stepOp]
      ring
    rwa [hcardT] at hle
  calc
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard f, #(filt.filter fun fp ↦ fp.verts = U)
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard f, ((2 * f) ^ k * (k * f + 1)) :=
          Finset.sum_le_sum hbound
    _ = n.choose f * ((2 * f) ^ k * (k * f + 1)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-- Conditioning a uniform `s`-subset `S ⊆ Fin n` on containing `F_vert` (`|F_vert| = f`) reduces
`|S ∩ C| ≥ ϑ + f` to a hypergeometric upper tail on `Finset.univ \ F_vert` with sample size
`s - f` and marked set `C \ F_vert`. -/
theorem card_powersetCard_superset_inter_ge_le {n s : ℕ} (hs : s ≤ n)
    (Fvert C : Finset (Fin n)) (hf : Fvert.card ≤ s) {ϑ : ℝ}
    (hϑ : ((s - Fvert.card : ℕ) : ℝ) * (((Finset.univ \ Fvert) ∩ (C \ Fvert)).card : ℝ) /
        ((Finset.univ \ Fvert).card : ℝ) ≤ ϑ) :
    (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter
        fun S ↦ Fvert ⊆ S ∧ ϑ + (Fvert.card : ℝ) ≤ ((S ∩ C).card : ℝ)) : ℝ) /
        (n.choose s : ℝ) ≤
      ((s.choose Fvert.card : ℝ) / (n.choose Fvert.card : ℝ)) *
        Real.exp (-((ϑ - ((s - Fvert.card : ℕ) : ℝ) *
            (((Finset.univ \ Fvert) ∩ (C \ Fvert)).card : ℝ) /
              ((Finset.univ \ Fvert).card : ℝ)) ^ 2 /
          (ϑ + ((s - Fvert.card : ℕ) : ℝ) *
            (((Finset.univ \ Fvert) ∩ (C \ Fvert)).card : ℝ) /
              ((Finset.univ \ Fvert).card : ℝ)))) := by
  classical
  let f := Fvert.card
  let lhs := ((Finset.univ : Finset (Fin n)).powersetCard s).filter
    fun S ↦ Fvert ⊆ S ∧ ϑ + (f : ℝ) ≤ ((S ∩ C).card : ℝ)
  let rhs := ((Finset.univ \ Fvert).powersetCard (s - f)).filter
    fun W ↦ ϑ ≤ ((W ∩ (C \ Fvert)).card : ℝ)
  have hle_card : lhs.card ≤ rhs.card := by
    refine Finset.card_le_card_of_injOn (fun S ↦ S \ Fvert) ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hS) with ⟨hSpow, hFS, hge⟩
      rcases Finset.mem_powersetCard.mp hSpow with ⟨_, hScard⟩
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hFS, hScard]
      · have hsub : S ∩ C ⊆ ((S \ Fvert) ∩ (C \ Fvert)) ∪ Fvert := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxS, hxC⟩
          by_cases h : x ∈ Fvert
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, h⟩,
                Finset.mem_sdiff.mpr ⟨hxC, h⟩⟩)
        have hnat : (S ∩ C).card ≤ ((S \ Fvert) ∩ (C \ Fvert)).card + f :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcast : ((S ∩ C).card : ℝ) ≤ (((S \ Fvert) ∩ (C \ Fvert)).card : ℝ) + (f : ℝ) := by
          exact_mod_cast hnat
        linarith
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have hFS₁ : Fvert ⊆ S₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2.1
      have hFS₂ : Fvert ⊆ S₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2.1
      rw [← Finset.sdiff_union_of_subset hFS₁, ← Finset.sdiff_union_of_subset hFS₂, heq]
  have hVcard : (Finset.univ \ Fvert).card = n - f := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Fvert), Finset.card_univ, Fintype.card_fin]
  have hsf_le : s - f ≤ (Finset.univ \ Fvert).card := by omega
  have hchern := card_filter_powersetCard_ge_le_exp (Finset.univ \ Fvert) (C \ Fvert) hsf_le hϑ
  have htrinom : n.choose s * s.choose f = n.choose f * (n - f).choose (s - f) :=
    Nat.choose_mul hf
  have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hnf_pos : (0 : ℝ) < (n.choose f : ℝ) := by exact_mod_cast Nat.choose_pos (hf.trans hs)
  have hn_f_pos : (0 : ℝ) < ((n - f).choose (s - f) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s - f ≤ n - f)
  have hratio_eq :
      (((n - f).choose (s - f) : ℕ) : ℝ) / (n.choose s : ℝ) =
        (s.choose f : ℝ) / (n.choose f : ℝ) := by
    rw [div_eq_div_iff hns_pos.ne' hnf_pos.ne']
    have : (((n - f).choose (s - f) * n.choose f : ℕ) : ℝ) =
        ((s.choose f * n.choose s : ℕ) : ℝ) := by
      exact_mod_cast (by linarith [htrinom] :
        (n - f).choose (s - f) * n.choose f = s.choose f * n.choose s)
    push_cast at this
    exact this
  calc
    (lhs.card : ℝ) / (n.choose s : ℝ)
        ≤ (rhs.card : ℝ) / (n.choose s : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_card) hns_pos.le
    _ = (((n - f).choose (s - f) : ℕ) : ℝ) / (n.choose s : ℝ) *
          ((rhs.card : ℝ) / ((Finset.univ \ Fvert).card.choose (s - f) : ℝ)) := by
          rw [hVcard]
          field_simp [hns_pos.ne', hn_f_pos.ne']
    _ = (s.choose f : ℝ) / (n.choose f : ℝ) *
          ((rhs.card : ℝ) / ((Finset.univ \ Fvert).card.choose (s - f) : ℝ)) := by rw [hratio_eq]
    _ ≤ (s.choose f : ℝ) / (n.choose f : ℝ) *
          Real.exp (-((ϑ - ((s - f : ℕ) : ℝ) *
              (((Finset.univ \ Fvert) ∩ (C \ Fvert)).card : ℝ) /
                ((Finset.univ \ Fvert).card : ℝ)) ^ 2 /
            (ϑ + ((s - f : ℕ) : ℝ) *
              (((Finset.univ \ Fvert) ∩ (C \ Fvert)).card : ℝ) /
                ((Finset.univ \ Fvert).card : ℝ)))) :=
          mul_le_mul_of_nonneg_left hchern (by positivity)

/-- Log bound `Real.log s ≤ 34 * L₁` when `s ≤ 2^36 * (ρ³ / ε²) * L₁⁵` and
`L₁ = log₂(1 / ε) > 1`, `0 < ρ ≤ 1`. -/
theorem log_sample_bound {ρ ε : ℝ} {s : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hL1 : 1 < Real.logb 2 (1 / ε))
    (hs_pos : 0 < s)
    (hs_le : (s : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * (Real.logb 2 (1 / ε)) ^ 5) :
    Real.log (s : ℝ) ≤ 34 * Real.logb 2 (1 / ε) := by
  set L₁ : ℝ := Real.logb 2 (1 / ε)
  have hL1_pos : 0 < L₁ := by linarith
  have hρ3_le1 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hs_le' : (s : ℝ) ≤ (2 : ℝ) ^ (36 : ℕ) * (1 / ε) ^ 2 * L₁ ^ 5 := by
    refine hs_le.trans ?_
    have hrew : (2 : ℝ) ^ (36 : ℕ) * (ρ ^ 3 / ε ^ 2) * L₁ ^ 5 =
        ρ ^ 3 * ((2 : ℝ) ^ (36 : ℕ) * (1 / ε) ^ 2 * L₁ ^ 5) := by ring
    rw [hrew]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (36 : ℕ) * (1 / ε) ^ 2 * L₁ ^ 5 by positivity]
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hlog := Real.log_le_log hs_pos_r hs_le'
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hlog2 := log_two_lt_three_fourths
  have hlog_inv_eps : Real.log (1 / ε) ≤ L₁ := by
    simp only [L₁, Real.logb]
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have hnn : 0 ≤ Real.log (1 / ε) := by
      have h1 : 1 ≤ 1 / ε := by
        by_contra h
        push Not at h
        have hle0 : Real.log (1 / ε) ≤ 0 := Real.log_nonpos (by positivity) h.le
        have hle0' : Real.logb 2 (1 / ε) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle0 (Real.log_pos (by norm_num)).le
        linarith
      exact Real.log_nonneg h1
    nlinarith
  have hlog_L1 : Real.log L₁ ≤ L₁ := by
    have := Real.log_le_sub_one_of_pos hL1_pos
    linarith
  push_cast at hlog
  nlinarith

end CombinatorialHelpers

end Papers.arxiv_2503_21441
