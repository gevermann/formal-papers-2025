module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.ForbesKelley
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.ViolaPoly
public import Papers.arxiv_2506_01832.PGroupsPoly
public import Papers.arxiv_2506_01832.PGroupsHash
public import Papers.arxiv_2506_01832.PGroupsSpill
public import Mathlib.Data.ZMod.Basic
import Cslib.Probability.StatisticalDistance
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudorandom generators for finite `p`-groups (`cor:prg-p-groups`)

This module re-exports `lem_p_group_word_polynomial`, `hashReduceVars`, and `thm_fooling_p_groups`
and proves `cor_prg_p_groups` (`cor:prg-p-groups`, Section 8.1): an explicit PRG for
`(ℓ, 1, q)`-block products with spill over any finite `p`-group `G`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

private lemma uniformBits_map_restrict_comp_eq {n n' : ℕ} (S : Finset (Fin n))
    (h : Fin n → Fin n') (hinj : Set.InjOn h (S : Set (Fin n))) :
    (uniformBits n').map (fun x => S.restrict (x ∘ h)) = (uniformBits n).map S.restrict := by
  have h1 : (uniformBits n).map S.restrict = PMF.uniformOfFintype (S → Bool) := by
    ext v
    simp only [PMF.map_apply, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
      tsum_fintype]
    have hcnt : (Finset.univ.filter fun x : BitString n => v = S.restrict x).card *
        2 ^ S.card = 2 ^ n := by
      let eSplit : BitString n ≃ (S → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
        { toFun := fun x => (S.restrict x, fun i => x i.1)
          invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
          left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [hi]
          right_inv := fun ⟨a, b⟩ => by
            apply Prod.ext
            · funext ⟨i, hi⟩; simp [hi]
            · funext ⟨i, hi⟩; simp [hi] }
      have hbij : (Finset.univ.filter fun x : BitString n => v = S.restrict x).card =
          Fintype.card ({i : Fin n // i ∉ S} → Bool) := by
        refine Finset.card_bij (fun x _ i => x i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          funext i
          by_cases hi : i ∈ S
          · have h1 := congrFun (Finset.mem_filter.mp hx₁).2 ⟨i, hi⟩
            have h2 := congrFun (Finset.mem_filter.mp hx₂).2 ⟨i, hi⟩
            simp only [Finset.restrict] at h1 h2; rw [← h1, ← h2]
          · exact congrFun heq ⟨i, hi⟩
        · intro b _
          refine ⟨fun i => if hi : i ∈ S then v ⟨i, hi⟩ else b ⟨i, hi⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            funext ⟨i, hi⟩; simp [hi]
          · funext ⟨i, hi⟩; simp [hi]
      rw [hbij]
      have hc := Fintype.card_congr eSplit
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe] at hc
      linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hne : (2 ^ n : ENNReal) ≠ 0 := by positivity
    have htop : (2 ^ n : ENNReal) ≠ ⊤ := by simp
    have hne2 : (2 ^ S.card : ENNReal) ≠ 0 := by positivity
    have htop2 : (2 ^ S.card : ENNReal) ≠ ⊤ := by simp
    have hcast : ((Finset.univ.filter fun x : BitString n => v = S.restrict x).card : ENNReal) *
        (2 ^ S.card : ENNReal) = (2 ^ n : ENNReal) := by exact_mod_cast hcnt
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_ofNat]
    refine (ENNReal.mul_left_inj hne2 htop2).mp ?_
    rw [mul_assoc, mul_comm ((2 : ENNReal) ^ n)⁻¹ _, ← mul_assoc, hcast,
      ENNReal.mul_inv_cancel hne htop, ENNReal.inv_mul_cancel hne2 htop2]
  have h2 : (uniformBits n').map (fun x => S.restrict (x ∘ h)) =
      PMF.uniformOfFintype (S → Bool) := by
    let imgS : Finset (Fin n') := S.image h
    have hcard_img : imgS.card = S.card := Finset.card_image_of_injOn hinj
    have h_inv : ∀ y : imgS, ∃ a : S, h a.1 = y.1 := fun y => by
      rcases Finset.mem_image.mp y.2 with ⟨a, ha, hay⟩
      exact ⟨⟨a, ha⟩, hay⟩
    choose invA hinvA_apply using h_inv
    have hinvA_left : ∀ y : S, invA ⟨h y.1, Finset.mem_image_of_mem h y.2⟩ = y := fun y => by
      apply Subtype.ext
      exact hinj (invA ⟨h y.1, Finset.mem_image_of_mem h y.2⟩).2 y.2
        (hinvA_apply ⟨h y.1, Finset.mem_image_of_mem h y.2⟩)
    ext v
    simp only [PMF.map_apply, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
      tsum_fintype]
    have hcnt : (Finset.univ.filter fun x : BitString n' =>
        v = S.restrict (x ∘ h)).card * 2 ^ S.card = 2 ^ n' := by
      have hbij : (Finset.univ.filter fun x : BitString n' =>
          v = S.restrict (x ∘ h)).card =
          Fintype.card ({j : Fin n' // j ∉ imgS} → Bool) := by
        refine Finset.card_bij (fun x _ j => x j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          funext j
          by_cases hj : j ∈ imgS
          · rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
            have h1 := congrFun (Finset.mem_filter.mp hx₁).2 ⟨i, hi⟩
            have h2 := congrFun (Finset.mem_filter.mp hx₂).2 ⟨i, hi⟩
            simp only [Finset.restrict, Function.comp_apply] at h1 h2
            rw [← h1, ← h2]
          · exact congrFun heq ⟨j, hj⟩
        · intro b _
          refine ⟨fun j => if hj : j ∈ imgS then v (invA ⟨j, hj⟩) else b ⟨j, hj⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            funext ⟨i, hi⟩
            have hmem : h i ∈ imgS := Finset.mem_image_of_mem h hi
            simp only [Finset.restrict, Function.comp_apply, hmem, ↓reduceDIte]
            rw [hinvA_left ⟨i, hi⟩]
          · funext ⟨j, hj⟩; simp [hj]
      rw [hbij]
      let eSplit' : BitString n' ≃ (imgS → Bool) × ({j : Fin n' // j ∉ imgS} → Bool) :=
        { toFun := fun x => (imgS.restrict x, fun j => x j.1)
          invFun := fun p j => if hj : j ∈ imgS then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
          left_inv := fun x => by funext j; by_cases hj : j ∈ imgS <;> simp [hj]
          right_inv := fun ⟨a, b⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp [hj]
            · funext ⟨j, hj⟩; simp [hj] }
      have hc := Fintype.card_congr eSplit'
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe, hcard_img] at hc
      linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hne : (2 ^ n' : ENNReal) ≠ 0 := by positivity
    have htop : (2 ^ n' : ENNReal) ≠ ⊤ := by simp
    have hne2 : (2 ^ S.card : ENNReal) ≠ 0 := by positivity
    have htop2 : (2 ^ S.card : ENNReal) ≠ ⊤ := by simp
    have hcast : ((Finset.univ.filter fun x : BitString n' =>
        v = S.restrict (x ∘ h)).card : ENNReal) *
        (2 ^ S.card : ENNReal) = (2 ^ n' : ENNReal) := by exact_mod_cast hcnt
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_ofNat]
    refine (ENNReal.mul_left_inj hne2 htop2).mp ?_
    rw [mul_assoc, mul_comm ((2 : ENNReal) ^ n')⁻¹ _, ← mul_assoc, hcast,
      ENNReal.mul_inv_cancel hne htop, ENNReal.inv_mul_cancel hne2 htop2]
  rw [h1, h2]

private lemma hash_compose_avg_dist {n n' sH s0 : ℕ} {G : Type*} [Fintype G]
    (H : BitString sH → Fin n → Fin n') (P0 : BitString s0 → BitString n') (f : BitString n → G) :
    let P : BitString (sH + s0) → BitString n := fun u i =>
      let uH : BitString sH := fun j => u ⟨j.1, by omega⟩
      let u0 : BitString s0 := fun j => u ⟨sH + j.1, by omega⟩
      P0 u0 (H uH i)
    dist ((genDist P).map f) ((uniformBits n).map f) ≤
      ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
        dist ((genDist P0).map fun x => f (x ∘ H uH)) ((uniformBits n).map f) := by
  classical
  intro P
  let eSplitH : BitString (sH + s0) ≃ BitString sH × BitString s0 :=
    { toFun := fun u => (fun j => u ⟨j.1, by omega⟩, fun j => u ⟨sH + j.1, by omega⟩)
      invFun := fun p idx =>
        if h : idx.1 < sH then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - sH, by omega⟩
      left_inv := fun u => by
        funext idx; by_cases h : idx.1 < sH
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨uH, u0⟩ => by
        apply Prod.ext
        · funext j; simp [j.2]
        · funext j
          have hnot : ¬ (sH + j.1 < sH) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega }
  have hP_prob : ∀ g : G,
      (((genDist P).map f) g).toReal =
      ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
        (((genDist P0).map fun x => f (x ∘ H uH)) g).toReal := by
    intro g
    simp only [genDist_eq_map, PMF.map_comp, PMF.map_apply, uniformBits_eq_uniformOfFintype,
      PMF.uniformOfFintype_apply,
      tsum_fintype]
    have hcard_s : (Fintype.card (BitString (sH + s0)) : ENNReal) =
        (Fintype.card (BitString sH) : ENNReal) * (Fintype.card (BitString s0) : ENNReal) := by
      have := Fintype.card_congr eSplitH
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    have hne_top_H : ((Fintype.card (BitString sH) : ENNReal))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (by positivity)
    have hne_top_0 : ((Fintype.card (BitString s0) : ENNReal))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (by positivity)
    rw [hcard_s, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact ENNReal.mul_ne_top hne_top_H hne_top_0; exact ENNReal.zero_ne_top])]
    trans ∑ p : BitString sH × BitString s0,
        (if g = (f ∘ P) (eSplitH.symm p) then
          ((Fintype.card (BitString sH) : ENNReal))⁻¹ *
            ((Fintype.card (BitString s0) : ENNReal))⁻¹
        else 0).toReal
    · exact (Fintype.sum_equiv eSplitH.symm _ _ fun _ => rfl).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun uH _ => ?_
    rw [ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact hne_top_0; exact ENNReal.zero_ne_top]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    have heq : f (P (eSplitH.symm (uH, u0))) = f (P0 u0 ∘ H uH) := by
      congr 1; funext i
      dsimp [P, eSplitH]
      have h1 : (fun j : Fin sH => if h : j.1 < sH then uH ⟨j.1, h⟩ else u0 ⟨j.1 -
        sH, by omega⟩) = uH := by
        funext j; simp [j.2]
      have h2 : (fun j : Fin s0 => if h : sH + j.1 < sH then uH ⟨sH + j.1, h⟩ else u0 ⟨sH +
        j.1 - sH, by omega⟩) = u0 := by
        funext j
        have hnot : ¬ (sH + j.1 < sH) := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      rw [h1, h2]
    simp only [Function.comp_apply, heq]
    split_ifs
    · rw [ENNReal.toReal_mul]
    · simp
  rw [Cslib.Probability.PMF.dist_eq]
  calc (∑ g : G, |(((genDist P).map f) g).toReal - (((uniformBits n).map f) g).toReal|) / 2
      = (∑ g : G, |∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
          ((((genDist P0).map fun x => f (x ∘ H uH)) g).toReal -
           (((uniformBits n).map f) g).toReal)|) / 2 := by
          congr 1; refine Finset.sum_congr rfl fun g _ => ?_
          congr 1
          rw [hP_prob g]
          have h1 : (((uniformBits n).map f) g).toReal =
              ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
                (((uniformBits n).map f) g).toReal := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          conv_lhs => arg 2; rw [h1]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun uH _ => by ring
    _ ≤ (∑ g : G, ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
          |(((genDist P0).map fun x => f (x ∘ H uH)) g).toReal -
           (((uniformBits n).map f) g).toReal|) / 2 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun uH _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
          dist ((genDist P0).map fun x => f (x ∘ H uH)) ((uniformBits n).map f) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun uH _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]

private lemma pmf_dist_le_one_pg {G : Type*} [Fintype G] (P₁ P₂ : PMF G) : dist P₁ P₂ ≤ 1 := by
  rw [Cslib.Probability.PMF.dist_eq]
  have h1 : ∑ g : G, |(P₁ g).toReal - (P₂ g).toReal| ≤ 2 := by
    calc ∑ g : G, |(P₁ g).toReal - (P₂ g).toReal|
        ≤ ∑ g : G, ((P₁ g).toReal + (P₂ g).toReal) :=
          Finset.sum_le_sum fun g _ => by
            have := abs_sub (P₁ g).toReal (P₂ g).toReal
            rw [abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg ENNReal.toReal_nonneg] at this
            exact this
      _ = 2 := by
            rw [Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal,
              Cslib.Probability.PMF.sum_toReal]
            norm_num
  linarith

private lemma hash_compose_fools {n n' sH s0 : ℕ} {G : Type*} [Fintype G]
    (H : BitString sH → Fin n → Fin n') (P0 : BitString s0 → BitString n') (f : BitString n → G)
    (good : BitString sH → Prop) [DecidablePred good] {ε2 : ℝ} (hε2 : 0 ≤ ε2)
    (hgood : ∀ uH : BitString sH, good uH →
      dist ((genDist P0).map fun x => f (x ∘ H uH)) ((uniformBits n).map f) ≤ ε2)
    (hbad : (∑ uH : BitString sH with ¬ good uH, ((uniformBits sH) uH).toReal) ≤ ε2) :
    let P : BitString (sH + s0) → BitString n := fun u i =>
      let uH : BitString sH := fun j => u ⟨j.1, by omega⟩
      let u0 : BitString s0 := fun j => u ⟨sH + j.1, by omega⟩
      P0 u0 (H uH i)
    dist ((genDist P).map f) ((uniformBits n).map f) ≤ ε2 + ε2 := by
  intro P
  refine (hash_compose_avg_dist H P0 f).trans ?_
  have hterm : ∀ uH : BitString sH,
      ((uniformBits sH) uH).toReal *
        dist ((genDist P0).map fun x => f (x ∘ H uH)) ((uniformBits n).map f) ≤
      ((uniformBits sH) uH).toReal * ε2 +
        if ¬ good uH then ((uniformBits sH) uH).toReal else 0 := by
    intro uH
    by_cases hg : good uH
    · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (hgood uH hg) ENNReal.toReal_nonneg
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      have h1 : ((uniformBits sH) uH).toReal *
          dist ((genDist P0).map fun x => f (x ∘ H uH)) ((uniformBits n).map f) ≤
          ((uniformBits sH) uH).toReal * 1 :=
        mul_le_mul_of_nonneg_left (pmf_dist_le_one_pg _ _) ENNReal.toReal_nonneg
      have h2 : 0 ≤ ((uniformBits sH) uH).toReal * ε2 :=
        mul_nonneg ENNReal.toReal_nonneg hε2
      linarith
  calc _ ≤ ∑ uH : BitString sH, (((uniformBits sH) uH).toReal * ε2 +
          if ¬ good uH then ((uniformBits sH) uH).toReal else 0) :=
        Finset.sum_le_sum fun uH _ => hterm uH
    _ = ε2 + ∑ uH : BitString sH with ¬ good uH, ((uniformBits sH) uH).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
          Finset.sum_filter]
    _ ≤ ε2 + ε2 := add_le_add (le_refl ε2) hbad

private lemma pGroup_hash_push_block {n n' ℓ q : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ 1 q G) (h : Fin n → Fin n')
    (hinj : Set.InjOn h ((B.spill ∪ Finset.univ.biUnion B.blocks : Finset (Fin n)) : Set (Fin n))) :
    ∃ B' : BlockProduct n' ℓ 1 q G,
      (∀ x : BitString n', B'.eval x = B.eval (x ∘ h)) ∧
      (uniformBits n').map B'.eval = (uniformBits n).map B.eval := by
  classical
  let activeSet : Finset (Fin n) := B.spill ∪ Finset.univ.biUnion B.blocks
  have hblock_sub : ∀ j : Fin ℓ, B.blocks j ⊆ activeSet := fun j =>
    (Finset.subset_biUnion_of_mem B.blocks (Finset.mem_univ j)).trans Finset.subset_union_right
  let B' : BlockProduct n' ℓ 1 q G :=
    { blocks := fun j => (B.blocks j).image h
      card_blocks := fun j => Finset.card_image_le.trans (B.card_blocks j)
      pairwise_disjoint := fun j₁ j₂ hne => by
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂, heq⟩
        have haeq : a₁ = a₂ := hinj (hblock_sub j₁ ha₁) (hblock_sub j₂ ha₂) heq.symm
        exact Finset.disjoint_left.mp (B.pairwise_disjoint hne) ha₁ (haeq ▸ ha₂)
      spill := B.spill.image h
      card_spill := Finset.card_image_le.trans B.card_spill
      disjoint_spill := fun j => by
        rw [Finset.disjoint_left]
        intro y hyS hyB
        rcases Finset.mem_image.mp hyS with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hyB with ⟨a₂, ha₂, heq⟩
        have haeq : a₁ = a₂ := hinj (Finset.subset_union_left ha₁) (hblock_sub j ha₂) heq.symm
        exact Finset.disjoint_left.mp (B.disjoint_spill j) ha₁ (haeq ▸ ha₂)
      spillPrefix := fun a => B.spillPrefix fun y => a ⟨h y.1, Finset.mem_image_of_mem h y.2⟩
      spillAfter := fun j a => B.spillAfter j fun y => a ⟨h y.1, Finset.mem_image_of_mem h y.2⟩
      blockFn := fun j a => B.blockFn j fun y => a ⟨h y.1, Finset.mem_image_of_mem h y.2⟩ }
  refine ⟨B', fun _ => rfl, ?_⟩
  let fAct (v : activeSet → Bool) : G :=
    B.eval fun i => if hi : i ∈ activeSet then v ⟨i, hi⟩ else false
  have hB_fac : ∀ x : BitString n, B.eval x = fAct (activeSet.restrict x) := by
    intro x
    dsimp [fAct]
    simp only [BlockProduct.eval_eq_prod]
    congr 1
    · congr 1; funext ⟨i, hi⟩
      have hmem : i ∈ activeSet := Finset.subset_union_left hi
      simp [hmem]
    · congr 1; refine List.map_congr_left fun j _ => ?_
      congr 1
      · congr 1; funext ⟨i, hi⟩
        have hmem : i ∈ activeSet := hblock_sub j hi
        simp [hmem]
      · congr 1; funext ⟨i, hi⟩
        have hmem : i ∈ activeSet := Finset.subset_union_left hi
        simp [hmem]
  have hB'_fac : ∀ x : BitString n', B'.eval x = fAct (activeSet.restrict (x ∘ h)) :=
    fun x => hB_fac (x ∘ h)
  have hrest_unif : (uniformBits n').map (fun x => activeSet.restrict (x ∘ h)) =
      (uniformBits n).map activeSet.restrict :=
    uniformBits_map_restrict_comp_eq activeSet h hinj
  have hcomp1 : B'.eval = fAct ∘ (fun x => activeSet.restrict (x ∘ h)) := funext hB'_fac
  have hcomp2 : B.eval = fAct ∘ activeSet.restrict := funext hB_fac
  rw [hcomp1, hcomp2, ← PMF.map_comp, ← PMF.map_comp, hrest_unif]

private lemma pGroup_delta_rpow_le {p k dG : ℕ} {ε2 : ℝ} (hp : 0 < (p : ℝ)) (hε2 : 0 < ε2) :
    2 * Real.sqrt ((p : ℝ) ^ k) *
      (min (1 : ℝ) ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1)))) ^
        ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) ≤ ε2 / 4 := by
  have hsq_pos : 0 < Real.sqrt ((p : ℝ) ^ k) := Real.sqrt_pos.mpr (pow_pos hp k)
  have h8sq_pos : 0 < 8 * Real.sqrt ((p : ℝ) ^ k) := mul_pos (by norm_num) hsq_pos
  have hbase_nn : 0 ≤ ε2 / (8 * Real.sqrt ((p : ℝ) ^ k)) := div_nonneg hε2.le h8sq_pos.le
  have h1 : min (1 : ℝ) ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1))) ≤
      (ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1)) := min_le_right _ _
  have hpow_le :
      (min (1 : ℝ) ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1)))) ^
        ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) ≤
      ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1))) ^
        ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) :=
    Real.rpow_le_rpow (le_min zero_le_one (pow_nonneg hbase_nn _)) h1
      (zpow_nonneg (by norm_num) _)
  have hcancel :
      ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1))) ^
        ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) =
      ε2 / (8 * Real.sqrt ((p : ℝ) ^ k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    have hmul : ((2 ^ ((p - 1) * dG - 1) : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ)) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
    rw [hmul, Real.rpow_one]
  rw [hcancel] at hpow_le
  calc 2 * Real.sqrt ((p : ℝ) ^ k) * _
      ≤ 2 * Real.sqrt ((p : ℝ) ^ k) * (ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) hsq_pos.le)
    _ = ε2 / 4 := by
        have hsq : Real.sqrt ((p : ℝ) ^ k) ≠ 0 := hsq_pos.ne'
        field_simp; ring

/-- **Corollary `cor:prg-p-groups`** (Section 8.1, general `(ℓ, 1, q)`-products on `n` bits):
for every finite `p`-group `G`, there is a constant `c_G : ℕ` such that for every `n, ℓ, q : ℕ`
and every `ε > 0`, there is an explicit PRG `P : BitString s → BitString n` with seed length
`s ≤ c_G * (Nat.clog 2 (ℓ + q + 2) + q + Nat.ceil (Real.log (1 / min ε 1)) +`
`  Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1)`
that `ε`-fools every `(ℓ, 1, q)`-block product with spill over `G`. In particular, for
`q ≤ 3 * ⌈log₂(1/ε)⌉` and `ℓ ≤ n`, the seed length is `O_G(log(ℓ / ε) + log log n) ≤
  O_G(log(n / ε))`. -/
theorem cor_prg_p_groups {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G] (hG : IsPGroup p G) :
    ∃ c_G : ℕ, ∀ (n ℓ q : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ c_G * (Nat.clog 2 (ℓ + q + 2) + q + Nat.ceil (Real.log (1 / min ε 1)) +
          Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1) ∧
        FoolsBlockProducts ℓ 1 q G (genDist P) ε := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨k, hcard_nat⟩ := hG.exists_card_eq
  have hcard : Fintype.card G = p ^ k := by rw [← Nat.card_eq_fintype_card]; exact hcard_nat
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let dG : ℕ := pGroupPolyDeg p k
  let Ddeg : ℕ := (p - 1) * dG
  have hDdeg_pos : 1 ≤ Ddeg := Nat.mul_pos (by have := hp.two_le; omega) (pGroupPolyDeg_pos p k)
  let logCFK : ℕ := Nat.clog 2 (4 * m ^ 2 + 2) + 1
  let logM : ℕ := Nat.clog 2 (m + 2) + 1
  let logP : ℕ := Nat.clog 2 (p + 2) + 1
  let cX : ℕ := 80 * (p * logCFK + 1) * (logM + 10)
  let cY : ℕ := 80 * (logP + 1) * (2 ^ Ddeg * (k * logP + logP + 10) + 10)
  let c_G : ℕ := 2 * cX + Ddeg * cY + 400
  refine ⟨c_G, fun n ℓ q ε hε => ?_⟩
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let ε2 : ℝ := ε' / 2
  have hε2_pos : 0 < ε2 := half_pos hε'_pos
  -- Step 1: Hash `n` variables down to `n' = 2 ^ b` variables using `hashReduceVars`!
  let M : ℕ := ℓ + q
  let b : ℕ := Nat.clog 2 (Nat.ceil ((2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε2 1) + 2)
  obtain ⟨sH, H, hsH_le, hH_inj⟩ := hashReduceVars n M hε2_pos
  let n' : ℕ := 2 ^ b
  -- Step 2: Build the `p`-group PRG on `n'` variables satisfying `pGroup_xor_poly_fools_with_spill`
  -- with error `ε2 = ε' / 2`!
  let kFK : ℕ := p * Nat.ceil (Real.log (4 * (m : ℝ) * ((ℓ : ℝ) + 1) / (ε2 / 4)) + 1)
  let γ1 : ℝ := (ε2 / 4 / (16 * (m : ℝ) ^ 3 * ((ℓ : ℝ) + 1) *
      (2 * (2 * (m : ℝ) ^ 2)) ^ kFK)) ^ 2 / (2 : ℝ) ^ (q + 1)
  let γ2 : ℝ := (ε2 / 2) / Real.sqrt ((2 : ℝ) ^ q)
  let γ_target : ℝ := min γ1 γ2
  have hγt_pos : 0 < γ_target := lt_min (by positivity) (by positivity)
  let rX : ℕ := Nat.clog 2 (Nat.ceil ((n' : ℝ) / γ_target) + 2)
  have hrX_pos : 1 ≤ rX := Nat.clog_pos (by decide : 1 < 2) (by omega)
  obtain ⟨genX, hgenX_bias⟩ :=
    Cslib.BitString.exists_isSmallBias_uniformOfFintype_map (m := rX) n' (by omega : rX ≠ 0)
  have hγX_le : (n' : ℝ) / (2 : ℝ) ^ rX ≤ γ_target := by
    have h1 : Nat.ceil ((n' : ℝ) / γ_target) + 2 ≤ 2 ^ rX :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : (n' : ℝ) / γ_target ≤ (Nat.ceil ((n' : ℝ) / γ_target) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil ((n' : ℝ) / γ_target) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ rX := by exact_mod_cast h1
    push_cast at h3
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hγt_pos).mp (h2.trans (by linarith))
    linarith
  let δ_target : ℝ := min 1 ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1))) /
      (p : ℝ) ^ (q + 1)
  have hδt_pos : 0 < δ_target := by
    have : 0 < min (1 : ℝ) ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1))) :=
      lt_min zero_lt_one (by positivity)
    positivity
  have hδt_le1 : δ_target ≤ 1 := by
    dsimp [δ_target]
    have hnum : min (1 : ℝ) ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1))) ≤ 1 :=
      min_le_left _ _
    have hden : (1 : ℝ) ≤ (p : ℝ) ^ (q + 1) := one_le_pow₀ (by exact_mod_cast hp.one_le)
    exact (div_le_one (by positivity)).mpr (hnum.trans hden)
  let rY : ℕ := Nat.clog p (Nat.ceil (2 * (n' : ℝ) / δ_target) + 2)
  have hrY_pos : 1 ≤ rY := Nat.clog_pos hp.one_lt (by omega)
  let sY : ℕ := Nat.clog 2 (Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2)
  have hsY_pos : 1 ≤ sY := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hp_le_sY : p ^ (2 * rY) ≤ 2 ^ sY := by
    have h1 : Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2 ≤ 2 ^ sY :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : ((p ^ (2 * rY) : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ (2 * rY) / δ_target := by
      rw [Nat.cast_pow, le_div_iff₀ hδt_pos]
      have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (2 * rY) := by positivity
      nlinarith
    have h3 : p ^ (2 * rY) ≤ Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) := by
      have := Nat.le_ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target)
      exact_mod_cast h2.trans this
    omega
  obtain ⟨genY, hgenY_bias⟩ :=
    exists_smallBiasModP_generator (p := p) n' rY sY hrY_pos hp_le_sY
  have hδY_le : (n' : ℝ) / (p : ℝ) ^ rY + (p : ℝ) ^ (2 * rY) / (2 : ℝ) ^ sY ≤ δ_target := by
    have h1 : (n' : ℝ) / (p : ℝ) ^ rY ≤ δ_target / 2 := by
      have ha : Nat.ceil (2 * (n' : ℝ) / δ_target) + 2 ≤ p ^ rY := Nat.le_pow_clog hp.one_lt _
      have hb : 2 * (n' : ℝ) / δ_target ≤ (Nat.ceil (2 * (n' : ℝ) / δ_target) : ℝ) := Nat.le_ceil _
      have hc : ((Nat.ceil (2 * (n' : ℝ) / δ_target) + 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ rY := by
        exact_mod_cast ha
      push_cast at hc
      rw [div_le_iff₀ (by positivity)]
      have hd := (div_le_iff₀ hδt_pos).mp (hb.trans (by linarith))
      linarith
    have h2 : (p : ℝ) ^ (2 * rY) / (2 : ℝ) ^ sY ≤ δ_target / 2 := by
      have ha : Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2 ≤ 2 ^ sY :=
        Nat.le_pow_clog (by decide : 1 < 2) _
      have hb : 2 * (p : ℝ) ^ (2 * rY) / δ_target ≤
          (Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) : ℝ) := Nat.le_ceil _
      have hc : ((Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ sY := by
        exact_mod_cast ha
      push_cast at hc
      rw [div_le_iff₀ (by positivity)]
      have hd := (div_le_iff₀ hδt_pos).mp (hb.trans (by linarith))
      linarith
    linarith
  -- Combine `H` (seed `sH`) with `P0` (seed `s0 = 2 * rX + Ddeg * sY`)!
  let s0 : ℕ := 2 * rX + Ddeg * sY
  let splitS0 (u0 : BitString s0) : BitString (2 * rX) × (Fin Ddeg → BitString sY) :=
    (fun i => u0 ⟨i.1, by omega⟩,
     fun t i => u0 ⟨2 * rX + t.1 * sY + i.1, by
       have h1 : t.1 * sY + i.1 < (t.1 + 1) * sY := by nlinarith [i.2]
       have h2 : (t.1 + 1) * sY ≤ Ddeg * sY := Nat.mul_le_mul_right sY (Nat.succ_le_of_lt t.2)
       omega⟩)
  let P0 : BitString s0 → BitString n' := fun u0 =>
    let (uX, uYs) := splitS0 u0
    bitXor (genX uX) (projModPToBits (∑ t : Fin Ddeg, genY (uYs t)))
  let s : ℕ := sH + s0
  let P : BitString s → BitString n := fun u i =>
    let uH : BitString sH := fun j => u ⟨j.1, by omega⟩
    let u0 : BitString s0 := fun j => u ⟨sH + j.1, by omega⟩
    P0 u0 (H uH i)
  -- Express `genDist P0` as `pmfXor X0 Z0`.
  have hP0_dist : genDist P0 =
      pmfXor ((uniformBits (2 * rX)).map genX)
        ((pmfSumModP Ddeg ((uniformBits sY).map genY)).map projModPToBits) := by
    let eSplit : BitString s0 ≃ BitString (2 * rX) × (Fin Ddeg → BitString sY) :=
      { toFun := splitS0
        invFun := fun ⟨uX, uYs⟩ idx =>
          if h : idx.1 < 2 * rX then uX ⟨idx.1, h⟩
          else
            let rem := idx.1 - 2 * rX
            uYs ⟨rem / sY, by rw [Nat.div_lt_iff_lt_mul hsY_pos]; omega⟩
              ⟨rem % sY, Nat.mod_lt _ hsY_pos⟩
        left_inv := fun u => by
          funext idx
          by_cases h : idx.1 < 2 * rX
          · simp [splitS0, h]
          · simp only [splitS0, h, ↓reduceDIte]
            congr 1; ext; dsimp only
            have hdm := Nat.div_add_mod (idx.1 - 2 * rX) sY
            have hge : 2 * rX ≤ idx.1 := by omega
            have hmul_comm : (idx.1 - 2 * rX) / sY * sY = sY * ((idx.1 - 2 * rX) / sY) :=
              Nat.mul_comm _ _
            omega
        right_inv := fun ⟨uX, uYs⟩ => by
          apply Prod.ext
          · funext i; simp [splitS0, i.2]
          · funext t i
            have hnot : ¬ (2 * rX + t.1 * sY + i.1 < 2 * rX) := by omega
            simp only [splitS0, hnot, ↓reduceDIte]
            have hrem : 2 * rX + t.1 * sY + i.1 - 2 * rX = t.1 * sY + i.1 := by omega
            have hdiv : (t.1 * sY + i.1) / sY = t.1 := by
              rw [mul_comm, Nat.mul_add_div hsY_pos, Nat.div_eq_of_lt i.2, add_zero]
            have hmod : (t.1 * sY + i.1) % sY = i.1 := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
            congr 1 <;> ext <;> simp [hrem, hdiv, hmod] }
    rw [pmfSumModP_map_uniform]
    ext z
    simp only [genDist_eq_map, pmfXor_eq_bind, PMF.map_apply, PMF.bind_apply,
      uniformBits_eq_uniformOfFintype,
      PMF.uniformOfFintype_apply, tsum_fintype]
    have hcard_s0 : (Fintype.card (BitString s0) : ENNReal) =
        (Fintype.card (BitString (2 * rX)) : ENNReal) *
          (Fintype.card (Fin Ddeg → BitString sY) : ENNReal) := by
      have := Fintype.card_congr eSplit
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    rw [hcard_s0, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    trans ∑ p' : BitString (2 * rX) × (Fin Ddeg → BitString sY),
        if z = bitXor (genX p'.1) (projModPToBits (∑ t, genY (p'.2 t))) then
          (Fintype.card (BitString (2 * rX)) : ENNReal)⁻¹ *
            (Fintype.card (Fin Ddeg → BitString sY) : ENNReal)⁻¹
        else 0
    · exact Fintype.sum_equiv eSplit _ _ fun _ => rfl
    · rw [Fintype.sum_prod_type]
      symm
      set cX_w : ENNReal := (Fintype.card (BitString (2 * rX)) : ENNReal)⁻¹
      set cY_w : ENNReal := (Fintype.card (Fin Ddeg → BitString sY) : ENNReal)⁻¹
      -- Collapse outer `x` against `genX uX`, then `y` against `projModPToBits a`, then `a` against
      -- `∑ t, genY (uYs t)`.
      have hinner_y : ∀ x : BitString n',
          (∑ y : BitString n',
            if z = bitXor x y then
              ∑ a : Fin n' → ZMod p,
                if y = projModPToBits a then
                  ∑ uYs : Fin Ddeg → BitString sY, if a = ∑ t, genY (uYs t) then cY_w else 0
                else 0
            else 0) =
          ∑ uYs : Fin Ddeg → BitString sY,
            if z = bitXor x (projModPToBits (∑ t, genY (uYs t))) then cY_w else 0 := by
        intro x
        have hstep1 : ∀ y : BitString n',
            (if z = bitXor x y then
              ∑ a : Fin n' → ZMod p,
                if y = projModPToBits a then
                  ∑ uYs : Fin Ddeg → BitString sY, if a = ∑ t, genY (uYs t) then cY_w else 0
                else 0
            else 0) =
            ∑ a : Fin n' → ZMod p, ∑ uYs : Fin Ddeg → BitString sY,
              if z = bitXor x y then
                if y = projModPToBits a then
                  if a = ∑ t, genY (uYs t) then cY_w else 0
                else 0
              else 0 := by
          intro y
          split_ifs with hz
          · refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> simp
          · simp
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        trans ∑ a : Fin n' → ZMod p, ∑ uYs : Fin Ddeg → BitString sY,
            if a = ∑ t, genY (uYs t) then
              if z = bitXor x (projModPToBits a) then cY_w else 0
            else 0
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun uYs _ => ?_
          rw [Finset.sum_eq_single (projModPToBits a)]
          · simp only [↓reduceIte]
            split_ifs <;> rfl
          · intro y _ hy; split_ifs <;> simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun uYs _ => ?_
          rw [Finset.sum_eq_single (∑ t, genY (uYs t))]
          · simp
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner_y, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uX _ => ?_
      rw [Finset.sum_eq_single (genX uX)]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uYs _ => by split_ifs <;> simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Seed length bound!
  let L_M : ℕ := Nat.clog 2 (ℓ + q + 2)
  let L_ε : ℕ := Nat.ceil (Real.log (1 / ε'))
  let LL_n : ℕ := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)
  have hM_le_pow : (M : ℝ) + 1 ≤ (2 : ℝ) ^ L_M := by
    have h1 : ℓ + q + 2 ≤ 2 ^ L_M := Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : ((ℓ + q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L_M := by exact_mod_cast h1
    dsimp only [M]; push_cast at h2 ⊢; linarith
  have hinv_ε_le : 1 / ε' ≤ (2 : ℝ) ^ (2 * L_ε) := by
    have hge1 : 1 ≤ 1 / ε' := (one_le_div hε'_pos).mpr hε'_le1
    have h := le_two_pow_two_mul_ceil_log (y := 1 / ε')
    rw [max_eq_left hge1] at h
    exact h
  have hb_le : b ≤ 2 * L_M + 2 * L_ε + 4 := by
    have hmin_eq : min ε2 1 = ε2 := min_eq_left (by dsimp [ε2]; linarith)
    have harg : (2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε2 1 ≤ (2 : ℝ) ^ (2 * L_M + 2 * L_ε + 2) := by
      rw [hmin_eq]
      have hrew : (2 : ℝ) * ((M : ℝ) + 1) ^ 2 / ε2 = 4 * ((M : ℝ) + 1) ^ 2 * (1 / ε') := by
        dsimp [ε2]; field_simp; ring
      rw [hrew]
      have hpow : (2 : ℝ) ^ (2 * L_M + 2 * L_ε + 2) =
          4 * ((2 : ℝ) ^ L_M) ^ 2 * (2 : ℝ) ^ (2 * L_ε) := by
        simp only [pow_add, pow_mul, mul_comm 2 L_M]; norm_num; ring
      rw [hpow]
      gcongr
    exact (clog_two_ceil_add_two_le harg).trans (by omega)
  refine ⟨s, P, ?_, ?_⟩
  · have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ logM := by
      have h1 : m + 2 ≤ 2 ^ (Nat.clog 2 (m + 2)) := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (m + 2)) ≤ 2 ^ logM :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logM := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hCFK_le : 2 * (2 * (m : ℝ) ^ 2) ≤ (2 : ℝ) ^ logCFK := by
      have h1 : 4 * m ^ 2 + 2 ≤ 2 ^ (Nat.clog 2 (4 * m ^ 2 + 2)) :=
        Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (4 * m ^ 2 + 2)) ≤ 2 ^ logCFK :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((4 * m ^ 2 + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logCFK := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ logP := by
      have h1 : p + 2 ≤ 2 ^ (Nat.clog 2 (p + 2)) := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (p + 2)) ≤ 2 ^ logP :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((p + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logP := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hℓ_le_pow : (ℓ : ℝ) + 1 ≤ (2 : ℝ) ^ L_M := by
      have : (ℓ : ℝ) + 1 ≤ (M : ℝ) + 1 := by
        dsimp only [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
      linarith
    have hkFK_le : kFK ≤ p * (logM + L_M + L_ε + 6) := by
      dsimp [kFK]
      gcongr
      rw [Nat.ceil_le]
      have harg_le : 4 * (m : ℝ) * ((ℓ : ℝ) + 1) / (ε2 / 4) ≤
          (2 : ℝ) ^ (logM + L_M + 5) * (1 / ε') := by
        have h32 : 4 * (m : ℝ) * ((ℓ : ℝ) + 1) / (ε2 / 4) =
            32 * (m : ℝ) * ((ℓ : ℝ) + 1) * (1 / ε') := by dsimp [ε2]; field_simp; ring
        rw [h32]
        have hpow : (2 : ℝ) ^ (logM + L_M + 5) = 32 * (2 : ℝ) ^ logM * (2 : ℝ) ^ L_M := by
          rw [pow_add, pow_add]; norm_num; ring
        rw [hpow]
        gcongr
      have hlog2_le : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
          _ = 1 := Real.log_exp 1
      have hlog_bound : Real.log (4 * (m : ℝ) * ((ℓ : ℝ) + 1) / (ε2 / 4)) ≤
          ((logM + L_M + 5 : ℕ) : ℝ) + Real.log (1 / ε') := by
        calc Real.log (4 * (m : ℝ) * ((ℓ : ℝ) + 1) / (ε2 / 4))
            ≤ Real.log ((2 : ℝ) ^ (logM + L_M + 5) * (1 / ε')) :=
              Real.log_le_log (by positivity) harg_le
          _ = ((logM + L_M + 5 : ℕ) : ℝ) * Real.log 2 + Real.log (1 / ε') := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          _ ≤ ((logM + L_M + 5 : ℕ) : ℝ) * 1 + Real.log (1 / ε') := by gcongr
          _ = ((logM + L_M + 5 : ℕ) : ℝ) + Real.log (1 / ε') := by rw [mul_one]
      have hLε : Real.log (1 / ε') ≤ (L_ε : ℝ) := Nat.le_ceil _
      push_cast at hlog_bound ⊢
      linarith
    have hrX_le : rX ≤ cX * (L_M + q + L_ε + 1) := by
      let B1 : ℕ := b + q + 1 + 2 * (7 + 3 * logM + L_M + kFK * logCFK + 2 * L_ε)
      have hdiv_le : (n' : ℝ) / γ_target ≤ (2 : ℝ) ^ B1 := by
        have h1 : (n' : ℝ) / γ1 ≤ (2 : ℝ) ^ B1 := by
          have hinv : 1 / γ1 =
              (2 : ℝ) ^ (q + 1) *
                (128 * (m : ℝ) ^ 3 * ((ℓ : ℝ) +
                  1) * (2 * (2 * (m : ℝ) ^ 2)) ^ kFK * (1 / ε')) ^ 2 := by
            dsimp [γ1, ε2]; field_simp; ring
          have hbase :
              128 * (m : ℝ) ^ 3 * ((ℓ : ℝ) + 1) * (2 * (2 * (m : ℝ) ^ 2)) ^ kFK * (1 / ε') ≤
              (2 : ℝ) ^ (7 + 3 * logM + L_M + kFK * logCFK + 2 * L_ε) := by
            have hpow : (2 : ℝ) ^ (7 + 3 * logM + L_M + kFK * logCFK + 2 * L_ε) =
                128 * ((2 : ℝ) ^ logM) ^ 3 * (2 : ℝ) ^ L_M * ((2 : ℝ) ^ logCFK) ^ kFK *
                  (2 : ℝ) ^ (2 * L_ε) := by
              rw [pow_add, pow_add, pow_add, pow_add,
                show (2 : ℝ) ^ (3 * logM) = ((2 : ℝ) ^ logM) ^ 3 by rw [← pow_mul, mul_comm],
                show (2 : ℝ) ^ (kFK * logCFK) = ((2 : ℝ) ^ logCFK) ^ kFK by
                  rw [← pow_mul, mul_comm]]
              norm_num
            rw [hpow]; gcongr
          calc (n' : ℝ) / γ1 = (2 : ℝ) ^ b * (1 / γ1) := by dsimp [n']; push_cast; ring
            _ ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ (q + 1) *
                  ((2 : ℝ) ^ (7 + 3 * logM + L_M + kFK * logCFK + 2 * L_ε)) ^ 2) := by
                rw [hinv]; gcongr
            _ = (2 : ℝ) ^ B1 := by
                rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; dsimp [B1]; ring
        have h2 : (n' : ℝ) / γ2 ≤ (2 : ℝ) ^ B1 := by
          have hsq_le : Real.sqrt ((2 : ℝ) ^ q) ≤ (2 : ℝ) ^ q :=
            Real.sqrt_le_iff.mpr ⟨by positivity, by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
              nlinarith⟩
          have hrew : (n' : ℝ) / γ2 = 4 * (2 : ℝ) ^ b * Real.sqrt ((2 : ℝ) ^ q) * (1 / ε') := by
            dsimp [γ2, ε2, n']; push_cast; field_simp; ring
          rw [hrew]
          have hsub_pow : 2 + b + q + 2 * L_ε ≤ B1 := by dsimp [B1]; omega
          calc 4 * (2 : ℝ) ^ b * Real.sqrt ((2 : ℝ) ^ q) * (1 / ε')
              ≤ 4 * (2 : ℝ) ^ b * (2 : ℝ) ^ q * (2 : ℝ) ^ (2 * L_ε) := by gcongr
            _ = (2 : ℝ) ^ (2 + b + q + 2 * L_ε) := by
                rw [pow_add, pow_add, pow_add]; norm_num
            _ ≤ (2 : ℝ) ^ B1 := pow_le_pow_right₀ (by norm_num) hsub_pow
        dsimp [γ_target]
        rw [div_eq_mul_inv]
        rcases min_cases γ1 γ2 with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin, ← div_eq_mul_inv]
        · exact h1
        · exact h2
      have hclog := clog_two_ceil_add_two_le hdiv_le
      have hprod : kFK * logCFK ≤ p * logCFK * (logM + L_M + L_ε + 6) := by
        calc kFK * logCFK ≤ p * (logM + L_M + L_ε + 6) * logCFK := Nat.mul_le_mul_right _ hkFK_le
          _ = p * logCFK * (logM + L_M + L_ε + 6) := by ring
      set T : ℕ := L_M + q + L_ε + 1
      have hT1 : 1 ≤ T := by omega
      have hlogM_le : logM + L_M + L_ε + 6 ≤ (logM + 10) * T := by
        have h1 : logM + 6 ≤ (logM + 10) * 1 := by omega
        have h2 : L_M + L_ε ≤ (logM + 10) * (L_M + q + L_ε) := by
          have : 1 ≤ logM + 10 := by omega
          calc L_M + L_ε ≤ 1 * (L_M + q + L_ε) := by omega
            _ ≤ (logM + 10) * (L_M + q + L_ε) := Nat.mul_le_mul_right _ this
        have hdist : (logM + 10) * T = (logM + 10) * 1 + (logM + 10) * (L_M + q + L_ε) := by
          dsimp [T]; ring
        omega
      have hprod2 : kFK * logCFK ≤ p * logCFK * (logM + 10) * T := by
        calc kFK * logCFK ≤ p * logCFK * (logM + L_M + L_ε + 6) := hprod
          _ ≤ p * logCFK * ((logM + 10) * T) := Nat.mul_le_mul_left _ hlogM_le
          _ = p * logCFK * (logM + 10) * T := by ring
      have hB1_le : B1 + 2 ≤ 2 * (p * logCFK + 1) * (logM + 10) * T + 20 * (logM + 10) * T := by
        have hbT : b ≤ 4 * T := by omega
        have h6M : 6 * logM + 17 ≤ 6 * (logM + 10) * T := by
          have : 6 * logM + 17 ≤ 6 * (logM + 10) * 1 := by omega
          exact this.trans (Nat.mul_le_mul_left _ hT1)
        have hlin : b + q + 2 * L_M + 4 * L_ε ≤ 8 * T := by omega
        have h8T : 8 * T ≤ 8 * (logM + 10) * T := by
          have : 8 ≤ 8 * (logM + 10) := by omega
          exact Nat.mul_le_mul_right T this
        have h2p : 2 * (kFK * logCFK) ≤ 2 * (p * logCFK + 1) * (logM + 10) * T := by
          have hle1 : p * logCFK ≤ p * logCFK + 1 := by omega
          have hle2 : p * logCFK * (logM + 10) * T ≤ (p * logCFK + 1) * (logM + 10) * T := by
            have := Nat.mul_le_mul_right ((logM + 10) * T) hle1
            simpa only [mul_assoc] using this
          have := Nat.mul_le_mul_left 2 (hprod2.trans hle2)
          simpa only [mul_assoc] using this
        have hB1_eq : B1 + 2 = (b + q + 2 * L_M + 4 * L_ε) + (6 * logM + 17) +
            2 * (kFK * logCFK) := by dsimp [B1]; ring
        have h14 : 8 * (logM + 10) * T + 6 * (logM + 10) * T ≤ 20 * (logM + 10) * T := by
          have : 8 * (logM + 10) * T + 6 * (logM + 10) * T = 14 * ((logM + 10) * T) := by ring
          have : 20 * (logM + 10) * T = 20 * ((logM + 10) * T) := by ring
          omega
        omega
      have hcX_ge : 2 * (p * logCFK + 1) * (logM + 10) + 20 * (logM + 10) ≤ cX := by
        dsimp [cX]
        have h1 : 20 ≤ 20 * (p * logCFK + 1) := Nat.le_mul_of_pos_right 20 (by omega)
        have h2 : 2 * (p * logCFK + 1) + 20 ≤ 80 * (p * logCFK + 1) := by omega
        have h3 := Nat.mul_le_mul_right (logM + 10) h2
        simpa only [add_mul, mul_assoc] using h3
      exact hclog.trans (hB1_le.trans (by
        have hfact : 2 * (p * logCFK + 1) * (logM + 10) * T + 20 * (logM + 10) * T =
            (2 * (p * logCFK + 1) * (logM + 10) + 20 * (logM + 10)) * T := by ring
        rw [hfact]
        exact Nat.mul_le_mul_right T hcX_ge))
    have hsY_le : sY ≤ cY * (L_M + q + L_ε + 1) := by
      let Bδ : ℕ := (q + 1) * logP + 2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε)
      have hinv_δ : 1 / δ_target ≤ (2 : ℝ) ^ Bδ := by
        have hsqrt_le : Real.sqrt ((p : ℝ) ^ k) ≤ (2 : ℝ) ^ (k * logP) := by
          have hsq1 : Real.sqrt ((p : ℝ) ^ k) ≤ (p : ℝ) ^ k :=
            Real.sqrt_le_iff.mpr ⟨by positivity, by
              have h1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp.one_le)
              nlinarith⟩
          calc Real.sqrt ((p : ℝ) ^ k) ≤ (p : ℝ) ^ k := hsq1
            _ ≤ ((2 : ℝ) ^ logP) ^ k := pow_le_pow_left₀ hp_r_pos.le hp_le k
            _ = (2 : ℝ) ^ (k * logP) := by rw [← pow_mul, mul_comm]
        have hratio : 8 * Real.sqrt ((p : ℝ) ^ k) / ε2 ≤ (2 : ℝ) ^ (4 + k * logP + 2 * L_ε) := by
          have hrew : 8 * Real.sqrt ((p : ℝ) ^ k) / ε2 =
              16 * Real.sqrt ((p : ℝ) ^ k) * (1 / ε') := by dsimp [ε2]; field_simp; ring
          rw [hrew]
          have hpow : (2 : ℝ) ^ (4 + k * logP + 2 * L_ε) =
              16 * (2 : ℝ) ^ (k * logP) * (2 : ℝ) ^ (2 * L_ε) := by
            rw [pow_add, pow_add]; norm_num
          rw [hpow]; gcongr
        have hterm2 : (8 * Real.sqrt ((p : ℝ) ^ k) / ε2) ^ (2 ^ (Ddeg - 1)) ≤
            (2 : ℝ) ^ (2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε)) := by
          calc (8 * Real.sqrt ((p : ℝ) ^ k) / ε2) ^ (2 ^ (Ddeg - 1))
              ≤ ((2 : ℝ) ^ (4 + k * logP + 2 * L_ε)) ^ (2 ^ (Ddeg - 1)) :=
                pow_le_pow_left₀ (by positivity) hratio _
            _ = (2 : ℝ) ^ (2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε)) := by
                rw [← pow_mul, mul_comm]
        have hmin_inv : 1 / min (1 : ℝ) ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1))) ≤
            (2 : ℝ) ^ (2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε)) := by
          rw [one_div, inv_le_comm₀ (lt_min zero_lt_one (by positivity)) (by positivity),
            le_min_iff]
          refine ⟨inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)), ?_⟩
          have hrew : (ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1)) =
              ((8 * Real.sqrt ((p : ℝ) ^ k) / ε2) ^ (2 ^ (Ddeg - 1)))⁻¹ := by
            rw [← inv_pow, inv_div]
          rw [hrew]
          exact inv_anti₀ (by positivity) hterm2
        have hpq_le : (p : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ ((q + 1) * logP) := by
          calc (p : ℝ) ^ (q + 1) ≤ ((2 : ℝ) ^ logP) ^ (q + 1) :=
                pow_le_pow_left₀ hp_r_pos.le hp_le _
            _ = (2 : ℝ) ^ ((q + 1) * logP) := by rw [← pow_mul, mul_comm]
        dsimp [δ_target, Bδ]
        rw [one_div_div, div_eq_mul_one_div, pow_add (2 : ℝ)]
        exact mul_le_mul hpq_le hmin_inv (by positivity) (by positivity)
      have hrY_le : rY ≤ b + Bδ + 3 := by
        have hclog_le : rY ≤ Nat.clog 2 (Nat.ceil (2 * (n' : ℝ) / δ_target) + 2) :=
          Nat.clog_anti_left (by decide) hp.two_le
        have harg : 2 * (n' : ℝ) / δ_target ≤ (2 : ℝ) ^ (1 + b + Bδ) := by
          rw [pow_add, pow_add, pow_one]
          have hrew : 2 * (n' : ℝ) / δ_target = 2 * (2 : ℝ) ^ b * (1 / δ_target) := by
            dsimp [n']; push_cast; ring
          rw [hrew]; gcongr
        exact hclog_le.trans ((clog_two_ceil_add_two_le harg).trans (by omega))
      have hsY_bound : sY ≤ 1 + 2 * rY * logP + Bδ + 2 := by
        have harg : 2 * (p : ℝ) ^ (2 * rY) / δ_target ≤ (2 : ℝ) ^ (1 + 2 * rY * logP + Bδ) := by
          have hrew : 2 * (p : ℝ) ^ (2 * rY) / δ_target =
              2 * (p : ℝ) ^ (2 * rY) * (1 / δ_target) := by ring
          rw [hrew]
          have hp2 : (p : ℝ) ^ (2 * rY) ≤ (2 : ℝ) ^ (2 * rY * logP) := by
            calc (p : ℝ) ^ (2 * rY) ≤ ((2 : ℝ) ^ logP) ^ (2 * rY) :=
                  pow_le_pow_left₀ hp_r_pos.le hp_le _
              _ = (2 : ℝ) ^ (2 * rY * logP) := by rw [← pow_mul, mul_comm]
          have hpow : (2 : ℝ) ^ (1 + 2 * rY * logP + Bδ) =
              2 * (2 : ℝ) ^ (2 * rY * logP) * (2 : ℝ) ^ Bδ := by
            rw [pow_add, pow_add, pow_one]
          rw [hpow]; gcongr
        exact clog_two_ceil_add_two_le harg
      have hpow_le : 2 ^ (Ddeg - 1) ≤ 2 ^ Ddeg := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      set T : ℕ := L_M + q + L_ε + 1
      have hBδ_le : Bδ ≤ (2 ^ Ddeg * (k * logP + logP + 10) + 10) * T := by
        have h1 : (q + 1) * logP ≤ logP * T := by
          rw [mul_comm]; exact Nat.mul_le_mul_left logP (by omega)
        have h2 : 4 + k * logP + 2 * L_ε ≤ (k * logP + 4) * T := by
          have : 4 + k * logP ≤ (k * logP + 4) * 1 := by omega
          have : 2 * L_ε ≤ 4 * L_ε := by omega
          have : 1 ≤ T := by omega
          have : k * logP + 4 ≥ 4 := by omega
          calc 4 + k * logP + 2 * L_ε ≤ (k * logP + 4) + (k * logP + 4) * (L_M + q + L_ε) := by
                have h4L : 2 * L_ε ≤ (k * logP + 4) * (L_M + q + L_ε) := by
                  calc 2 * L_ε ≤ 4 * (L_M + q + L_ε) := by omega
                    _ ≤ (k * logP + 4) * (L_M + q + L_ε) := Nat.mul_le_mul_right _ (by omega)
                omega
            _ = (k * logP + 4) * T := by dsimp [T]; ring
        have h3 : 2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε) ≤
            2 ^ Ddeg * (k * logP + 4) * T := by
          calc 2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε)
              ≤ 2 ^ Ddeg * ((k * logP + 4) * T) := Nat.mul_le_mul hpow_le h2
            _ = 2 ^ Ddeg * (k * logP + 4) * T := by ring
        have h4 : logP ≤ 2 ^ Ddeg * logP :=
          Nat.le_mul_of_pos_left logP (Nat.two_pow_pos Ddeg)
        have h5 : logP + 2 ^ Ddeg * (k * logP + 4) ≤ 2 ^ Ddeg * (k * logP + logP + 10) + 10 := by
          have hsum : 2 ^ Ddeg * logP + 2 ^ Ddeg * (k * logP + 4) =
              2 ^ Ddeg * (k * logP + logP + 4) := by ring
          have hle6 : 2 ^ Ddeg * (k * logP + logP + 4) ≤ 2 ^ Ddeg * (k * logP + logP + 10) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        calc Bδ = (q + 1) * logP + 2 ^ (Ddeg - 1) * (4 + k * logP + 2 * L_ε) := rfl
          _ ≤ logP * T + 2 ^ Ddeg * (k * logP + 4) * T := add_le_add h1 h3
          _ = (logP + 2 ^ Ddeg * (k * logP + 4)) * T := by ring
          _ ≤ (2 ^ Ddeg * (k * logP + logP + 10) + 10) * T := Nat.mul_le_mul_right T h5
      set K_Y : ℕ := 2 ^ Ddeg * (k * logP + logP + 10) + 10
      have hK_ge : 10 ≤ K_Y := by omega
      have hb_le_KY : b + 3 ≤ K_Y * T := by
        have : b + 3 ≤ 7 * T := by omega
        exact this.trans (Nat.mul_le_mul_right T (by omega))
      have hrY_KY : rY ≤ 2 * K_Y * T := by
        calc rY ≤ (b + 3) + Bδ := by omega
          _ ≤ K_Y * T + K_Y * T := add_le_add hb_le_KY hBδ_le
          _ = 2 * K_Y * T := by ring
      have hsY_KY : sY ≤ (4 * logP + 2) * K_Y * T := by
        have h3T : 3 ≤ K_Y * T := by
          have : 3 ≤ 10 * T := by omega
          exact this.trans (Nat.mul_le_mul_right T hK_ge)
        calc sY ≤ 3 + 2 * rY * logP + Bδ := by omega
          _ ≤ K_Y * T + 2 * (2 * K_Y * T) * logP + K_Y * T := by
              have hmul : 2 * rY * logP ≤ 2 * (2 * K_Y * T) * logP :=
                Nat.mul_le_mul_right logP (Nat.mul_le_mul_left 2 hrY_KY)
              omega
          _ = (4 * logP + 2) * K_Y * T := by ring
      have hcY_ge : (4 * logP + 2) * K_Y ≤ cY := by
        dsimp [cY]
        have : 4 * logP + 2 ≤ 80 * (logP + 1) := by omega
        exact Nat.mul_le_mul_right K_Y this
      exact hsY_KY.trans (Nat.mul_le_mul_right T hcY_ge)
    have hsH_bound : sH ≤ 12 * b + 4 * LL_n + 24 := hsH_le
    set T : ℕ := L_M + q + L_ε + 1
    have hsH_le_T : sH ≤ 400 * (T + LL_n) := by omega
    have hrX_le_T : 2 * rX ≤ 2 * cX * (T + LL_n) := by
      have : rX ≤ cX * (T + LL_n) := hrX_le.trans (Nat.mul_le_mul_left cX (by omega))
      calc 2 * rX ≤ 2 * (cX * (T + LL_n)) := Nat.mul_le_mul_left 2 this
        _ = 2 * cX * (T + LL_n) := by ring
    have hsY_le_T : Ddeg * sY ≤ Ddeg * cY * (T + LL_n) := by
      have : sY ≤ cY * (T + LL_n) := hsY_le.trans (Nat.mul_le_mul_left cY (by omega))
      calc Ddeg * sY ≤ Ddeg * (cY * (T + LL_n)) := Nat.mul_le_mul_left Ddeg this
        _ = Ddeg * cY * (T + LL_n) := by ring
    calc s = sH + (2 * rX + Ddeg * sY) := rfl
      _ ≤ 400 * (T + LL_n) + (2 * cX * (T + LL_n) + Ddeg * cY * (T + LL_n)) := by omega
      _ = c_G * (L_M + q + L_ε + LL_n + 1) := by dsimp [c_G, T]; ring
  · -- Prove `FoolsBlockProducts ℓ 1 q G (genDist P) ε`!
    intro B
    simp only [foolsFn_iff]
    -- Collect the active variables `activeSet B = B.spill ∪ ⋃ j, B.blocks j` (size `≤ ℓ + q = M`).
    let activeSet : Finset (Fin n) := B.spill ∪ Finset.univ.biUnion B.blocks
    have hactive_card : activeSet.card ≤ M := by
      calc activeSet.card ≤ B.spill.card + (Finset.univ.biUnion B.blocks).card :=
            Finset.card_union_le _ _
        _ ≤ q + ∑ j : Fin ℓ, (B.blocks j).card :=
            add_le_add B.card_spill Finset.card_biUnion_le
        _ ≤ q + ∑ _j : Fin ℓ, 1 :=
            add_le_add (le_refl q) (Finset.sum_le_sum fun j _ => B.card_blocks j)
        _ = ℓ + q := by simp; omega
    -- Whenever `H uH` is injective on `activeSet`, `x ↦ B.eval (x ∘ H uH)` is an `(ℓ, 1, q)`-block
    -- product `B_uH` on `n'` variables, AND `(uniformBits n').map (· ∘ H uH)` matches `uniformBits
    -- n`
    -- on `B.eval`!
    have hgood_uH : ∀ uH : BitString sH, Set.InjOn (H uH) (activeSet : Set (Fin n)) →
        dist ((genDist P0).map fun x => B.eval (x ∘ H uH)) ((uniformBits n).map B.eval) ≤ ε2 := by
      intro uH hinj
      obtain ⟨B', hB'_eval, hunif_eq⟩ := pGroup_hash_push_block B (H uH) hinj
      rw [← funext hB'_eval, ← hunif_eq, hP0_dist]
      have hγ_spill : Real.sqrt ((2 : ℝ) ^ q) * γ_target ≤ ε2 / 2 := by
        have hle : γ_target ≤ γ2 := min_le_right _ _
        have hsq_ne : Real.sqrt ((2 : ℝ) ^ q) ≠ 0 :=
          (Real.sqrt_pos.mpr (pow_pos (by norm_num) q)).ne'
        calc Real.sqrt ((2 : ℝ) ^ q) * γ_target ≤ Real.sqrt ((2 : ℝ) ^ q) * γ2 :=
              mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
          _ = ε2 / 2 := by
              change Real.sqrt ((2 : ℝ) ^ q) * (ε2 / 2 / Real.sqrt ((2 : ℝ) ^ q)) = ε2 / 2
              rw [mul_comm, div_mul_cancel₀ _ hsq_ne]
      have hγ_cond : (2 : ℝ) ^ (q + 1) * γ_target ≤
          (ε2 / 4 / (16 * (Fintype.card G : ℝ) ^ 3 * ((ℓ : ℝ) + 1) *
            (2 * (2 * (Fintype.card G : ℝ) ^ 2)) ^
              (p * Nat.ceil (Real.log (4 * (Fintype.card G : ℝ) * ((ℓ : ℝ) + 1) / (ε2 / 4)) +
                1)))) ^ 2 := by
        have hle : γ_target ≤ γ1 := min_le_left _ _
        have h2ne : ((2 : ℝ) ^ (q + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        calc (2 : ℝ) ^ (q + 1) * γ_target ≤ (2 : ℝ) ^ (q + 1) * γ1 :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)
          _ = _ := by
              dsimp only [γ1, kFK, m]
              rw [mul_comm, div_mul_cancel₀ _ h2ne]
      have hpq_ne : ((p : ℝ) ^ (q + 1)) ≠ 0 := pow_ne_zero _ hp_r_pos.ne'
      have hrew_δ : (p : ℝ) ^ (q + 1) * δ_target =
          min 1 ((ε2 / (8 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ ((p - 1) * dG - 1))) := by
        dsimp only [δ_target, Ddeg]
        rw [mul_comm, div_mul_cancel₀ _ hpq_ne]
      have hδ_cond1 : (p : ℝ) ^ (q + 1) * δ_target ≤ 1 := by
        rw [hrew_δ]; exact min_le_left _ _
      have hδ_cond : 2 * Real.sqrt ((p : ℝ) ^ k) *
          ((p : ℝ) ^ (q + 1) * δ_target) ^
            ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) ≤ ε2 / 4 := by
        rw [hrew_δ]; exact pGroup_delta_rpow_le hp_r_pos hε2_pos
      have hgenX_t : IsSmallBias γ_target
          (PMF.map genX (PMF.uniformOfFintype (BitString (2 * rX)))) :=
        hgenX_bias.mono (le_trans (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.sub_le n' 1) (pow_nonneg (by norm_num) _)) hγX_le)
      have hgenY_t : IsSmallBiasModP δ_target (PMF.map genY (uniformBits sY)) :=
        fun a ha => (hgenY_bias a ha).trans hδY_le
      exact pGroup_xor_poly_fools_with_spill (p := p) (G := G) hcard n' ℓ q hε2_pos
        hγt_pos.le hδt_pos.le hgenX_t hgenY_t hγ_spill hγ_cond hδ_cond1 hδ_cond B'
    have hfin := hash_compose_fools H P0 B.eval
      (fun uH => Set.InjOn (H uH) (activeSet : Set (Fin n))) hε2_pos.le hgood_uH
      (hH_inj activeSet hactive_card)
    exact hfin.trans (by dsimp only [ε2]; linarith [hε'_le])

end Papers.arxiv_2506_01832


