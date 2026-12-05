module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
import Papers.arxiv_2507_06896.ReversibilityCopies

/-!
# 1D Garden-of-Eden Surjectivity for Spatially Recurrent NUCA

This module formalizes `Papers.arxiv_2507_06896.surjective_of_recurrent_of_injective`
(1D Garden-of-Eden surjectivity for spatially recurrent injective NUCA), used in Section 3 of
`samplepaper.tex` (`arXiv:2507.06896`), strictly under standard
Lean axioms.

## Source correspondence

Supports Section 3 of `samplepaper.tex` (`arXiv:2507.06896`).
-/

public section

namespace Papers.arxiv_2507_06896

open Topology
open scoped Papers.arxiv_2507_06896

private lemma globalTransition_apply_of_rule_eq {S : Type*}
    {θ₁ θ₂ : ℤ → GradedLocalRule S} {x : ℤ} (hθ : θ₁ x = θ₂ x) (c : ℤ → S) :
    globalTransition θ₁ c x = globalTransition θ₂ c x := by
  rw [globalTransition_apply, globalTransition_apply]
  exact congrArg (fun f : GradedLocalRule S ↦ f.rule (Dynamics.twoSidedWindow f.radius c x)) hθ

/-- Any spatially recurrent, injective 1D NUCA over a finite alphabet and finite rule set is
surjective. -/
theorem surjective_of_recurrent_of_injective {S : Type*} [Finite S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hrec : IsSpatiallyRecurrent θ) (hinj : Function.Injective (globalTransition θ)) :
    Function.Surjective (globalTransition θ) := by
  by_cases hsub : Subsingleton S
  · have : Subsingleton (ℤ → S) := Pi.instSubsingleton
    intro y
    by_cases hne : Nonempty S
    · obtain ⟨s₀⟩ := hne
      exact ⟨fun _ ↦ s₀, Subsingleton.elim _ _⟩
    · exact False.elim (hne ⟨y 0⟩)
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have : Nontrivial S := hsub
    let _ : Fintype S := Fintype.ofFinite S
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have : CompactSpace S := Finite.compactSpace
    let s : ℕ := Fintype.card S
    have hs2 : 2 ≤ s := Fintype.one_lt_card
    by_contra hnsurj
    obtain ⟨y₀, hy₀⟩ := not_forall.1 hnsurj
    have hclosed : IsClosed (Set.range (globalTransition θ)) :=
      (isCompact_range (continuous_globalTransition θ)).isClosed
    have hopen : IsOpen (Set.range (globalTransition θ))ᶜ := hclosed.isOpen_compl
    obtain ⟨D₀, hD₀sub⟩ : ∃ D₀ : Finset ℤ,
        cylinder y₀ D₀ ⊆ (Set.range (globalTransition θ))ᶜ := by
      have hnhds : (Set.range (globalTransition θ))ᶜ ∈ 𝓝 y₀ := hopen.mem_nhds hy₀
      rw [nhds_pi, Filter.mem_pi] at hnhds
      obtain ⟨I, hIfin, t, ht, hsubI⟩ := hnhds
      refine ⟨hIfin.toFinset, fun c hc ↦ hsubI fun i hi ↦ ?_⟩
      have hiD : i ∈ hIfin.toFinset := hIfin.mem_toFinset.2 hi
      have hci : c i = y₀ i := hc i hiD
      rw [hci]
      exact mem_of_mem_nhds (ht i)
    let a : ℤ := if h : D₀.Nonempty then D₀.min' h else 0
    let b : ℤ := if h : D₀.Nonempty then D₀.max' h else 0
    have hab : a ≤ b := by
      dsimp only [a, b]
      split_ifs with h
      · exact Finset.min'_le D₀ (D₀.max' h) (Finset.max'_mem D₀ h)
      · exact le_refl 0
    let I₀ : Finset ℤ := Finset.Icc a b
    have hD₀I₀ : D₀ ⊆ I₀ := by
      intro x hx
      have hne : D₀.Nonempty := ⟨x, hx⟩
      rw [Finset.mem_Icc]
      dsimp only [a, b]
      split_ifs
      exact ⟨Finset.min'_le D₀ x hx, Finset.le_max' D₀ x hx⟩
    have hcyl_avoid : ∀ c : ℤ → S, ∃ x ∈ I₀, globalTransition θ c x ≠ y₀ x := by
      intro c
      by_contra hall
      push Not at hall
      have hmem : globalTransition θ c ∈ cylinder y₀ D₀ := fun x hx ↦ hall x (hD₀I₀ hx)
      exact hD₀sub hmem ⟨c, rfl⟩
    let L : ℕ := (b - a + 1).toNat
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    let r : ℕ := maxRadius ℛ
    have hθr : ∀ z : ℤ, (θ z).radius ≤ r := fun z ↦ radius_le_maxRadius (hθ z)
    obtain ⟨m, hmpos, hmbound⟩ := nat_pow_sub_one_bound (r := r) hs2 hL1
    obtain ⟨ks, hcopy_ks, hdisj_ks⟩ := exists_disjoint_rule_copies θ hrec a b r m
    let D : Fin m → Finset ℤ := fun i ↦ Finset.Icc (a + ks i) (b + ks i)
    have hD_card : ∀ i : Fin m, (D i).card = L := by
      intro i
      dsimp only [D, L]
      rw [Int.card_Icc]
      congr 1
      omega
    have hD_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) D := by
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun z hzi hzj ↦ ?_
      rw [Finset.mem_Icc] at hzi hzj
      have h1 : z ∈ Finset.Icc (a + ks i - (r : ℤ)) (b + ks i + (r : ℤ)) :=
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h2 : z ∈ Finset.Icc (a + ks j - (r : ℤ)) (b + ks j + (r : ℤ)) :=
        Finset.mem_Icc.2 ⟨by omega, by omega⟩
      exact Finset.disjoint_left.1 (hdisj_ks i j hij) h1 h2
    let M : ℤ := Finset.univ.inf' ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩ fun i ↦ a + ks i
    let N : ℤ := Finset.univ.sup' ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩ fun i ↦ b + ks i
    have hMN : M ≤ N := by
      let i₀ : Fin m := ⟨0, hmpos⟩
      have h1 : M ≤ a + ks i₀ := Finset.inf'_le (fun i ↦ a + ks i) (Finset.mem_univ i₀)
      have h2 : b + ks i₀ ≤ N := Finset.le_sup' (fun i ↦ b + ks i) (Finset.mem_univ i₀)
      omega
    let I : Finset ℤ := Finset.Icc M N
    let J : Finset ℤ := Finset.Icc (M - (r : ℤ)) (N + (r : ℤ))
    have hDI : ∀ i : Fin m, D i ⊆ I := by
      intro i z hz
      rw [Finset.mem_Icc] at hz ⊢
      have h1 : M ≤ a + ks i := Finset.inf'_le (fun j ↦ a + ks j) (Finset.mem_univ i)
      have h2 : b + ks i ≤ N := Finset.le_sup' (fun j ↦ b + ks j) (Finset.mem_univ i)
      omega
    have hIJ : I ⊆ J := by
      intro z hz
      rw [Finset.mem_Icc] at hz ⊢
      omega
    let W : ℕ := I.card
    have hW_eq : W = (N - M + 1).toNat := by
      dsimp only [W, I]
      rw [Int.card_Icc]
      congr 1
      omega
    have hJ_card : J.card = W + 2 * r := by
      dsimp only [J]
      rw [Int.card_Icc, hW_eq]
      omega
    let U : Finset ℤ := Finset.univ.biUnion D
    have hUJ : U ⊆ J := Finset.biUnion_subset.2 fun i _ ↦ Finset.Subset.trans (hDI i) hIJ
    have hU_card : U.card = m * L := by
      rw [Finset.card_biUnion hD_disj]
      simp [hD_card]
    have hmLW : m * L ≤ W := by
      calc m * L = U.card := hU_card.symm
        _ ≤ I.card := Finset.card_le_card (Finset.biUnion_subset.2 fun i _ ↦ hDI i)
        _ = W := rfl
    let R_rem : Finset ℤ := J \ U
    have hR_card : R_rem.card = W + 2 * r - m * L := by
      dsimp only [R_rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hUJ, hJ_card, hU_card]
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    let extPat : (I → S) → ℤ → S := fun p z ↦ if hz : z ∈ I then p ⟨z, hz⟩ else s₀
    let Φ : (I → S) → (J → S) := fun p z ↦ globalTransition θ (extPat p) z.1
    have hΦ_inj : Function.Injective Φ := by
      intro p₁ p₂ hp
      have hglob : globalTransition θ (extPat p₁) = globalTransition θ (extPat p₂) := by
        funext z
        by_cases hzJ : z ∈ J
        · exact congrFun hp ⟨z, hzJ⟩
        · refine globalTransition_apply_congr θ fun w hw ↦ ?_
          rw [mem_cellNeighborhood_iff] at hw
          rw [Finset.mem_Icc] at hzJ
          have hwI : w ∉ I := by
            rw [Finset.mem_Icc]
            have := hθr z
            omega
          dsimp only [extPat]
          rw [dite_eq_right hwI, dite_eq_right hwI]
      have hext := hinj hglob
      funext ⟨z, hzI⟩
      have h1 := congrFun hext z
      dsimp only [extPat] at h1
      rwa [dite_eq_left hzI, dite_eq_left hzI] at h1
    let badPat : (i : Fin m) → (D i → S) := fun i x ↦ y₀ (x.1 - ks i)
    have hΦ_avoid : ∀ (p : I → S) (i : Fin m),
        (fun x : D i ↦ Φ p ⟨x.1, hIJ (hDI i x.2)⟩) ≠ badPat i := by
      intro p i hbad
      obtain ⟨y, hyI₀, hy_ne⟩ := hcyl_avoid (intShift (ks i) (extPat p))
      have hyD : y + ks i ∈ D i := by
        rw [Finset.mem_Icc] at hyI₀ ⊢
        omega
      have h1 := congrFun hbad ⟨y + ks i, hyD⟩
      dsimp only [Φ, badPat] at h1
      have hrule : θ y = intShift (ks i) θ y := by
        simp only [intShift_apply]
        exact (hcopy_ks i y hyI₀).symm
      have h2 : globalTransition θ (intShift (ks i) (extPat p)) y =
          globalTransition θ (extPat p) (y + ks i) := by
        rw [globalTransition_apply_of_rule_eq hrule, ← intShift_globalTransition, intShift_apply]
      have hsub : y + ks i - ks i = y := by omega
      rw [hsub] at h1
      exact hy_ne (h2.trans h1)
    let splitPat : (J → S) → ((i : Fin m) → (D i → S)) × (R_rem → S) := fun q ↦
      (fun i x ↦ q ⟨x.1, hIJ (hDI i x.2)⟩, fun z ↦ q ⟨z.1, (Finset.mem_sdiff.1 z.2).1⟩)
    have hsplit_inj : Function.Injective splitPat := by
      intro q₁ q₂ hq
      funext ⟨z, hzJ⟩
      by_cases hzU : z ∈ U
      · obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.1 hzU
        exact congrFun (congrFun (congrArg Prod.fst hq) i) ⟨z, hzi⟩
      · have hzR : z ∈ R_rem := Finset.mem_sdiff.2 ⟨hzJ, hzU⟩
        exact congrFun (congrArg Prod.snd hq) ⟨z, hzR⟩
    classical
    let Allowed : (i : Fin m) → Finset (D i → S) := fun i ↦ Finset.univ.erase (badPat i)
    let Target : Finset (((i : Fin m) → (D i → S)) × (R_rem → S)) :=
      (Fintype.piFinset Allowed) ×ˢ (Finset.univ : Finset (R_rem → S))
    have hmaps : Set.MapsTo (splitPat ∘ Φ) (Finset.univ : Finset (I → S)) Target := by
      intro p _
      refine Finset.mem_coe.2 ?_
      simp only [Function.comp_apply, Target, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_univ, and_true, Allowed, Finset.mem_erase]
      exact hΦ_avoid p
    have hcard_le : Fintype.card (I → S) ≤ Target.card :=
      Finset.card_le_card_of_injOn (splitPat ∘ Φ) hmaps
        (fun p₁ _ p₂ _ h ↦ hΦ_inj (hsplit_inj h))
    have hTarget_card : Target.card = (s ^ L - 1) ^ m * s ^ (W + 2 * r - m * L) := by
      dsimp only [Target, Allowed]
      rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe R_rem, hR_card]
      have hAllowed : ∀ i : Fin m, (Finset.univ.erase (badPat i)).card = s ^ L - 1 := by
        intro i
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe (D i), hD_card i]
      simp [hAllowed, s]
    rw [Fintype.card_fun, Fintype.card_coe I, hTarget_card] at hcard_le
    have hcontra : (s ^ L - 1) ^ m * s ^ (W + 2 * r - m * L) < s ^ W := by
      have hsplit1 : W + 2 * r - m * L = (W - m * L) + 2 * r := by omega
      have hsplit2 : W = m * L + (W - m * L) := by omega
      rw [hsplit1, pow_add, ← mul_assoc]
      calc (s ^ L - 1) ^ m * s ^ (W - m * L) * s ^ (2 * r)
          = ((s ^ L - 1) ^ m * s ^ (2 * r)) * s ^ (W - m * L) := by ring
        _ < (s ^ L) ^ m * s ^ (W - m * L) :=
            Nat.mul_lt_mul_of_pos_right hmbound (pow_pos (by omega) _)
        _ = s ^ (m * L) * s ^ (W - m * L) := by rw [← pow_mul, Nat.mul_comm L m]
        _ = s ^ (m * L + (W - m * L)) := (pow_add s (m * L) (W - m * L)).symm
        _ = s ^ W := by rw [← hsplit2]
    dsimp only [s, W] at hcard_le hcontra
    omega

end Papers.arxiv_2507_06896
