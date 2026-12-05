module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23121.DTSPGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed TSP Lower Bound and Counterexample (Section 5.1 of `arXiv:2512.23121`)

This module proves Claim 5.2 (`dtsp_rect_bound`), Lemma 5.1 (`lem_main_dtsp`, `lem_main_dtsp_min`),
and the counterexample `literal_dtsp_rect_bound_false` to the literal support-balanced statement of
`lem:dtsp_rect_bound` (`tsp.tex:49–54`), building on `Papers.arxiv_2512_23121.DTSPGraph`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat

/-! ### Degree-Balanced Rectangle Bound (`lem:dtsp_rect_bound`) and Lemma 5.1 (`lem:main_dtsp`) -/

/-- Edges in layer `i` of $G_{n, k}$: all arcs from column `i` to column `(i + 1) % n`. -/
def layerEdges (n k : ℕ) (i : Fin n) : Finset (DTSPVertex n k × DTSPVertex n k) :=
  (Finset.univ : Finset (Fin k × Fin k)).image fun p =>
    ((i, p.1), (⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩, p.2))

private lemma mem_layerEdges_iff {n k : ℕ} (_hn : 1 ≤ n) (i : Fin n)
    (e : DTSPVertex n k × DTSPVertex n k) :
    e ∈ layerEdges n k i ↔ e.1.1 = i ∧ e.2.1.val = (i.val + 1) % n := by
  simp only [layerEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r₁, r₂⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(e.1.2, e.2.2), ?_⟩
    exact Prod.ext (Prod.ext h1.symm rfl) (Prod.ext (Fin.ext h2.symm) rfl)

private lemma permEdgeSet_inter_layerEdges {n k : ℕ} (hn : 1 ≤ n)
    (ρ : Fin n → Perm (Fin k)) (i : Fin n) :
    permEdgeSet (tupleToPerm hn ρ) ∩ layerEdges n k i =
      (Finset.univ : Finset (Fin k)).image fun r =>
        ((i, r), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ i r)) := by
  classical
  ext ⟨⟨c₁, r₁⟩, ⟨c₂, r₂⟩⟩
  simp only [Finset.mem_inter, mem_permEdgeSet, mem_layerEdges_iff hn, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨heq, rfl, _⟩
    refine ⟨r₁, ?_⟩
    exact Prod.ext rfl (by simpa [tupleToPerm_apply] using heq)
  · rintro ⟨r, h⟩
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    have hc1 : c₁ = i := (Prod.mk.inj h1).1.symm
    have hr1 : r₁ = r := (Prod.mk.inj h1).2.symm
    subst hc1; subst hr1
    exact ⟨by simpa [tupleToPerm_apply] using h2, rfl, (congrArg Fin.val (Prod.mk.inj h2).1).symm⟩

private lemma card_permEdgeSet_inter_layerEdges {n k : ℕ} (hn : 1 ≤ n)
    (ρ : Fin n → Perm (Fin k)) (i : Fin n) :
    (permEdgeSet (tupleToPerm hn ρ) ∩ layerEdges n k i).card = k := by
  rw [permEdgeSet_inter_layerEdges, Finset.card_image_of_injective _ (fun a b h =>
    (Prod.mk.inj (Prod.mk.inj h).1).2), Finset.card_univ, Fintype.card_fin]

private lemma disjoint_layerEdges {n k : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (layerEdges n k i) (layerEdges n k j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  exact hij (((mem_layerEdges_iff hn i e).mp hi).1.symm.trans ((mem_layerEdges_iff hn j e).mp hj).1)

private lemma mul_subset_dtspPoly_disjoint_support {n k : ℕ}
    {g h : TropicalPoly (DTSPVertex n k × DTSPVertex n k)}
    (hgh : TropicalPoly.mul g h ⊆ dtspPoly (dtspGraph n k)) :
    Disjoint g.support h.support := by
  rw [Finset.disjoint_left]
  intro e hg hh
  obtain ⟨a, ha, hea⟩ := TropicalPoly.mem_support.mp hg
  obtain ⟨b, hb, heb⟩ := TropicalPoly.mem_support.mp hh
  have hab : a + b ∈ dtspPoly (dtspGraph n k) := hgh (TropicalPoly.add_mem_mul ha hb)
  have hml := isMultilinearMonomial_iff.mp
    (TropicalPoly.isMultilinear_iff.mp (dtspPoly_isMultilinear _) (a + b) hab) e
  have h1 : 1 ≤ a e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hea)
  have h2 : 1 ≤ b e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp heb)
  simp only [Finsupp.add_apply] at hml
  omega

/-- Key auxiliary bound for the non-monochromatic case: if `A, B ⊆ Fin k` are nonempty proper
subsets with `|A| = |B|`, at most `(k - 1)!` permutations map `A` into `B`. -/
private lemma card_perm_mapsTo_le_pred_factorial {k : ℕ} (hk : 2 ≤ k)
    (A B : Finset (Fin k)) (hA : A.Nonempty) (hAc : A.card < k) (hAB : A.card = B.card) :
    (Finset.univ.filter fun σ : Perm (Fin k) => ∀ r ∈ A, σ r ∈ B).card ≤ (k - 1)! := by
  classical
  set a := A.card
  have ha1 : 1 ≤ a := Finset.card_pos.mpr hA
  have hak : a < k := hAc
  -- Count permutations mapping `A` into `B`: equals `a! * (k - a)!`.
  let eA : A ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a])
  let eB : B ≃ Fin a := Fintype.equivFinOfCardEq (by simp [a, hAB])
  let eAc : {x : Fin k // x ∉ A} ≃ Fin (k - a) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp [a])
  let eBc : {x : Fin k // x ∉ B} ≃ Fin (k - a) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp [a, ← hAB])
  let S := Finset.univ.filter fun σ : Perm (Fin k) => ∀ r ∈ A, σ r ∈ B
  have hS_card : S.card ≤ a ! * (k - a)! := by
    -- Inject `S` into `Perm (Fin a) × Perm (Fin (k - a))` directly.
    have hbij : ∀ σ ∈ S, (∀ r, σ r ∈ B ↔ r ∈ A) := by
      intro σ hσ r
      have hmap : ∀ x ∈ A, σ x ∈ B := (Finset.mem_filter.mp hσ).2
      have himg : A.image σ = B :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap)
          (by rw [Finset.card_image_of_injective _ σ.injective]; exact hAB.symm.le)
      constructor
      · intro hB
        rw [← himg, Finset.mem_image] at hB
        obtain ⟨x, hx, hxe⟩ := hB
        rwa [← σ.injective hxe]
      · exact hmap r
    let ψ : {σ // σ ∈ S} → Perm (Fin a) × Perm (Fin (k - a)) := fun ⟨σ, hσ⟩ =>
      let p1 : Perm (Fin a) :=
        { toFun := fun i => eB ⟨σ (eA.symm i).1, (hbij σ hσ _).mpr (eA.symm i).2⟩
          invFun := fun j => eA ⟨σ⁻¹ (eB.symm j).1, by
            have := (hbij σ hσ (σ⁻¹ (eB.symm j).1)).mp
            rw [perm_apply_inv] at this; exact this (eB.symm j).2⟩
          left_inv := fun i => by simp
          right_inv := fun j => by simp }
      let p2 : Perm (Fin (k - a)) :=
        { toFun := fun i => eBc ⟨σ (eAc.symm i).1, fun h => (eAc.symm i).2 ((hbij σ hσ _).mp h)⟩
          invFun := fun j => eAc ⟨σ⁻¹ (eBc.symm j).1, fun h => by
            have := (hbij σ hσ _).mpr h
            rw [perm_apply_inv] at this; exact (eBc.symm j).2 this⟩
          left_inv := fun i => by simp
          right_inv := fun j => by simp }
      (p1, p2)
    have hψ_inj : Function.Injective ψ := by
      intro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ heq
      apply Subtype.ext; apply Equiv.ext; intro r
      by_cases hr : r ∈ A
      · have hp1 := congrArg (fun p => p.1 (eA ⟨r, hr⟩)) heq
        have hval := congrArg Subtype.val (eB.injective hp1)
        simpa [ψ] using hval
      · have hp2 := congrArg (fun p => p.2 (eAc ⟨r, hr⟩)) heq
        have hval := congrArg Subtype.val (eBc.injective hp2)
        simpa [ψ] using hval
    have hcard_le : Fintype.card {σ // σ ∈ S} ≤ Fintype.card (Perm (Fin a) × Perm (Fin (k - a))) :=
      Fintype.card_le_of_injective ψ hψ_inj
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using hcard_le
  -- Now `a! * (k - a)! ≤ (k - 1)!` because `k ≤ Nat.choose k a`!
  have hchoose : k ≤ Nat.choose k a := by
    have hgen : ∀ n m : ℕ, 1 ≤ m → m < n → n ≤ Nat.choose n m := by
      intro n
      induction n with
      | zero => intro _ _ hm; omega
      | succ n ih =>
        intro m hm1 hmn
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · simp
        · by_cases htop : m = n
          · subst htop; rw [Nat.choose_succ_self_right]
          · have h1 := ih (m - 1) (by omega) (by omega)
            have h2 := ih m (by omega) (by omega)
            have hstep : (n + 1).choose m = n.choose (m - 1) + n.choose m := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.choose_succ_succ]
              simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
            omega
    exact hgen k a ha1 hak
  have hfact : k * (k - 1)! = k ! := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    congr 1; omega
  have hmul : Nat.choose k a * (a ! * (k - a)!) = k ! := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (le_of_lt hak)
  have hle_prod : k * (a ! * (k - a)!) ≤ k * (k - 1)! := by
    calc k * (a ! * (k - a)!) ≤ Nat.choose k a * (a ! * (k - a)!) := Nat.mul_le_mul_right _ hchoose
      _ = k ! := hmul
      _ = k * (k - 1)! := hfact.symm
  exact hS_card.trans (Nat.le_of_mul_le_mul_left hle_prod (by omega))

/-- Repaired Claim 5.2 (`lem:dtsp_rect_bound`): for every $k \ge 2$ and $n > 3k$, any
degree-balanced rectangle $g \cdot h \subseteq DTSP_{G_{n, k}}$ satisfies
$|g \cdot h| \le (k - 1)! \cdot (k!)^{n - 1} \cdot C_k^{-1} \cdot 2 k \ln k$. -/
theorem dtsp_rect_bound {n k dg dh : ℕ} (hk : 2 ≤ k) (hn : 3 * k < n)
    {g h : TropicalPoly (DTSPVertex n k × DTSPVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dtspPoly (dtspGraph n k))
    (hdg : 3 * dg ≤ 2 * (n * k)) (hdh : 3 * dh ≤ 2 * (n * k))
    (hghom : g.IsHomogeneous dg) (hhhom : h.IsHomogeneous dh) :
    ((TropicalPoly.mul g h).card : ℝ) ≤
      ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
        (2 * (k : ℝ) * Real.log k) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hC_pos : 0 < (matchingCoverNumberNat k : ℝ) :=
    Nat.cast_pos.mpr (matchingCoverNumberNat_pos hk1)
  -- If `g` or `h` is empty, `g * h = ∅`, trivial!
  by_cases hne : g.Nonempty ∧ h.Nonempty
  · obtain ⟨⟨g₀, hg₀⟩, ⟨h₀, hh₀⟩⟩ := hne
    have hdisj_supp : Disjoint g.support h.support := mul_subset_dtspPoly_disjoint_support hsub
    -- Every `m ∈ g * h` comes from a unique permutation tuple `ρ : Fin n → Perm (Fin k)`.
    have hmem_tuple : ∀ m ∈ TropicalPoly.mul g h,
        ∃ ρ : Fin n → Perm (Fin k), layerProd ρ ∈ singleCyclePerms k ∧
          m = finsetMonomial (permEdgeSet (tupleToPerm hn1 ρ)) := by
      intro m hm
      obtain ⟨π, hπ, rfl⟩ := mem_dtspPoly.mp (hsub hm)
      obtain ⟨ρ, rfl⟩ := exists_tupleToPerm_of_adj hn1 hπ.2
      exact ⟨ρ, (isDirHamCycle_tupleToPerm_iff hn1 hk1 ρ).mp hπ, rfl⟩
    let Tuples : Finset (Fin n → Perm (Fin k)) :=
      Finset.univ.filter fun ρ =>
        finsetMonomial (permEdgeSet (tupleToPerm hn1 ρ)) ∈ TropicalPoly.mul g h
    have hcard_gh_eq : (TropicalPoly.mul g h).card = Tuples.card := by
      refine Finset.card_bij (fun m hm => (hmem_tuple m hm).choose) ?_ ?_ ?_
      · intro m hm
        simp only [Tuples, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← (hmem_tuple m hm).choose_spec.2]
        exact hm
      · intro m₁ h₁ m₂ h₂ heq
        rw [(hmem_tuple m₁ h₁).choose_spec.2, (hmem_tuple m₂ h₂).choose_spec.2, heq]
      · intro ρ hρ
        have hm : finsetMonomial (permEdgeSet (tupleToPerm hn1 ρ)) ∈ TropicalPoly.mul g h :=
          (Finset.mem_filter.mp hρ).2
        refine ⟨_, hm, ?_⟩
        exact tupleToPerm_injective hn1 (permEdgeSet_injective (finsetMonomial_injective
          (hmem_tuple _ hm).choose_spec.2.symm))
    rw [hcard_gh_eq]
    -- Partition layers into `M_g` (disjoint from `h.support`), `M_h` (disjoint from `g.support`),
    -- and `NonMono` (intersects both `g.support` and `h.support`).
    let Mg : Finset (Fin n) := Finset.univ.filter fun i => Disjoint (layerEdges n k i) h.support
    let Mh : Finset (Fin n) := Finset.univ.filter fun i => Disjoint (layerEdges n k i) g.support
    let NonMono : Finset (Fin n) := Finset.univ.filter fun i =>
      ¬ Disjoint (layerEdges n k i) g.support ∧ ¬ Disjoint (layerEdges n k i) h.support
    -- For any `a ∈ g, b ∈ h`, `a.support ∪ b.support = (a + b).support` is a Hamiltonian cycle!
    have hpair_supp : ∀ a ∈ g, ∀ b ∈ h,
        Disjoint a.support b.support ∧
        (a + b).support = a.support ∪ b.support ∧
        ∃ ρ : Fin n → Perm (Fin k),
          layerProd ρ ∈ singleCyclePerms k ∧
          (a + b).support = permEdgeSet (tupleToPerm hn1 ρ) := by
      intro a ha b hb
      have hab := TropicalPoly.add_mem_mul ha hb
      obtain ⟨ρ, hρc, hρeq⟩ := hmem_tuple (a + b) hab
      have hds : Disjoint a.support b.support :=
        _root_.Disjoint.mono (TropicalPoly.support_subset_support ha)
          (TropicalPoly.support_subset_support hb) hdisj_supp
      have hun : (a + b).support = a.support ∪ b.support := by
        ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
      exact ⟨hds, hun, ρ, hρc, by rw [hρeq, support_finsetMonomial]⟩
    -- No layer is disjoint from BOTH `g.support` and `h.support`!
    have hMg_Mh_disj : Disjoint Mg Mh := by
      rw [Finset.disjoint_left]
      intro i hig hih
      obtain ⟨_, hun, ρ, _, hsupp⟩ := hpair_supp g₀ hg₀ h₀ hh₀
      have hcard_i := card_permEdgeSet_inter_layerEdges hn1 ρ i
      have hempty : permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_inter, ← hsupp, hun, Finset.mem_union] at he
        rcases he.1 with ha | hb
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hih).2 he.2
            (TropicalPoly.support_subset_support hg₀ ha)
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hig).2 he.2
            (TropicalPoly.support_subset_support hh₀ hb)
      rw [hempty, Finset.card_empty] at hcard_i
      omega
    -- Every layer is in `Mg`, `Mh`, or `NonMono`, so `Mg.card + Mh.card + NonMono.card = n`.
    have hlayer_sum : Mg.card + Mh.card + NonMono.card = n := by
      have hun : Mg ∪ Mh ∪ NonMono = Finset.univ := by
        ext i
        simp only [Mg, Mh, NonMono, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        tauto
      have hdisj2 : Disjoint (Mg ∪ Mh) NonMono := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Mg, Mh, NonMono, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h | h
        · exact h2.2.2 h.2
        · exact h2.2.1 h.2
      rw [← Finset.card_union_of_disjoint hMg_Mh_disj, ← Finset.card_union_of_disjoint hdisj2,
        hun, Finset.card_univ, Fintype.card_fin]
    -- Degree bounds: `Mg.card * k ≤ dg` and `Mh.card * k ≤ dh`!
    have hMg_deg : Mg.card * k ≤ dg := by
      obtain ⟨_, hun, ρ, _, hsupp⟩ := hpair_supp g₀ hg₀ h₀ hh₀
      have hsub_g0 : Mg.biUnion (fun i => permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i) ⊆
          g₀.support := by
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨i, hi, he_i⟩ := he
        rw [Finset.mem_inter] at he_i
        have hmem_un : e ∈ g₀.support ∪ h₀.support := by rw [← hun, hsupp]; exact he_i.1
        rcases Finset.mem_union.mp hmem_un with hg' | hh'
        · exact hg'
        · exfalso
          exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 he_i.2
            (TropicalPoly.support_subset_support hh₀ hh')
      have hpw : Set.PairwiseDisjoint (Mg : Set (Fin n))
          (fun i => permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i) := by
        intro i _ j _ hij
        exact (disjoint_layerEdges hn1 hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard_bi : (Mg.biUnion fun i =>
          permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i).card = Mg.card * k := by
        rw [Finset.card_biUnion hpw]
        simp [card_permEdgeSet_inter_layerEdges hn1 ρ]
      have hml_g0 : IsMultilinearMonomial g₀ := by
        rw [isMultilinearMonomial_iff]
        intro e
        have hml := isMultilinearMonomial_iff.mp
          (TropicalPoly.isMultilinear_iff.mp (dtspPoly_isMultilinear _) _
            (hsub (TropicalPoly.add_mem_mul hg₀ hh₀))) e
        simp only [Finsupp.add_apply] at hml; omega
      have hdeg_g0 : g₀.support.card = dg := by
        rw [← monomialDeg_finsetMonomial, ← eq_finsetMonomial_support hml_g0]
        exact TropicalPoly.isHomogeneous_iff.mp hghom g₀ hg₀
      rw [← hdeg_g0, ← hcard_bi]
      exact Finset.card_le_card hsub_g0
    have hMh_deg : Mh.card * k ≤ dh := by
      obtain ⟨_, hun, ρ, _, hsupp⟩ := hpair_supp g₀ hg₀ h₀ hh₀
      have hsub_h0 : Mh.biUnion (fun i => permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i) ⊆
          h₀.support := by
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨i, hi, he_i⟩ := he
        rw [Finset.mem_inter] at he_i
        have hmem_un : e ∈ g₀.support ∪ h₀.support := by rw [← hun, hsupp]; exact he_i.1
        rcases Finset.mem_union.mp hmem_un with hg' | hh'
        · exfalso
          exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 he_i.2
            (TropicalPoly.support_subset_support hg₀ hg')
        · exact hh'
      have hpw : Set.PairwiseDisjoint (Mh : Set (Fin n))
          (fun i => permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i) := by
        intro i _ j _ hij
        exact (disjoint_layerEdges hn1 hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard_bi : (Mh.biUnion fun i =>
          permEdgeSet (tupleToPerm hn1 ρ) ∩ layerEdges n k i).card = Mh.card * k := by
        rw [Finset.card_biUnion hpw]
        simp [card_permEdgeSet_inter_layerEdges hn1 ρ]
      have hml_h0 : IsMultilinearMonomial h₀ := by
        rw [isMultilinearMonomial_iff]
        intro e
        have hml := isMultilinearMonomial_iff.mp
          (TropicalPoly.isMultilinear_iff.mp (dtspPoly_isMultilinear _) _
            (hsub (TropicalPoly.add_mem_mul hg₀ hh₀))) e
        simp only [Finsupp.add_apply] at hml; omega
      have hdeg_h0 : h₀.support.card = dh := by
        rw [← monomialDeg_finsetMonomial, ← eq_finsetMonomial_support hml_h0]
        exact TropicalPoly.isHomogeneous_iff.mp hhhom h₀ hh₀
      rw [← hdeg_h0, ← hcard_bi]
      exact Finset.card_le_card hsub_h0
    -- Split into Case 1 (`k < NonMono.card`) and Case 2 (`NonMono.card ≤ k`).
    by_cases hcase : k < NonMono.card
    · -- Case 1: `ℓ = NonMono.card ≥ k + 1`. Each non-monochromatic layer has `≤ (k - 1)!` choices!
      have hlayer_bound : ∀ i ∈ NonMono,
          (Tuples.image fun ρ => ρ i).card ≤ (k - 1)! := by
        intro i hi
        let Vgt : Finset (Fin k) := Finset.univ.filter fun r₁ =>
          ∃ r₂ : Fin k, ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈ g.support
        let Vgh : Finset (Fin k) := Finset.univ.filter fun r₂ =>
          ∃ r₁ : Fin k, ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈ g.support
        let Vht : Finset (Fin k) := Finset.univ.filter fun r₁ =>
          ∃ r₂ : Fin k, ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈ h.support
        have hVgt_ne : Vgt.Nonempty := by
          have hnd := (Finset.mem_filter.mp hi).2.1
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨e, heL, heg⟩ := hnd
          obtain ⟨h1, h2⟩ := (mem_layerEdges_iff hn1 i e).mp heL
          refine ⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2, ?_⟩⟩
          have heq : ((i, e.1.2), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, e.2.2)) = e :=
            Prod.ext (Prod.ext h1.symm rfl) (Prod.ext (Fin.ext h2.symm) rfl)
          rwa [heq]
        have hVht_ne : Vht.Nonempty := by
          have hnd := (Finset.mem_filter.mp hi).2.2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨e, heL, heh⟩ := hnd
          obtain ⟨h1, h2⟩ := (mem_layerEdges_iff hn1 i e).mp heL
          refine ⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2, ?_⟩⟩
          have heq : ((i, e.1.2), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, e.2.2)) = e :=
            Prod.ext (Prod.ext h1.symm rfl) (Prod.ext (Fin.ext h2.symm) rfl)
          rwa [heq]
        have hdisj_t : Disjoint Vgt Vht := by
          rw [Finset.disjoint_left]
          intro r₁ h1 h2
          obtain ⟨r₂, hr2⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨r₂', hr2'⟩ := (Finset.mem_filter.mp h2).2
          obtain ⟨a, ha, hea⟩ := TropicalPoly.mem_support.mp hr2
          obtain ⟨b, hb, heb⟩ := TropicalPoly.mem_support.mp hr2'
          obtain ⟨hds, hun, ρ, _, hsupp⟩ := hpair_supp a ha b hb
          have hm1 : ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈
              permEdgeSet (tupleToPerm hn1 ρ) := by
            rw [← hsupp, hun]; exact Finset.mem_union_left _ hea
          have hm2 : ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂')) ∈
              permEdgeSet (tupleToPerm hn1 ρ) := by
            rw [← hsupp, hun]; exact Finset.mem_union_right _ heb
          have heq1 := mem_permEdgeSet.mp hm1
          have heq2 := mem_permEdgeSet.mp hm2
          have hr_eq : r₂ = r₂' := (Prod.mk.inj (heq1.symm.trans heq2)).2
          subst hr_eq
          exact Finset.disjoint_left.mp hds hea heb
        have hVgt_lt : Vgt.card < k := by
          have hle : Vgt.card + Vht.card ≤ k := by
            rw [← Finset.card_union_of_disjoint hdisj_t]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
          have hpos : 0 < Vht.card := Finset.card_pos.mpr hVht_ne
          omega
        have hmap_all : ∀ ρ ∈ Tuples, ∀ r₁ ∈ Vgt, ρ i r₁ ∈ Vgh := by
          intro ρ hρ r₁ hr₁
          have hm := (Finset.mem_filter.mp hρ).2
          obtain ⟨a, ha, b, hb, hab⟩ := TropicalPoly.mem_mul.mp hm
          have he_in : ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ i r₁)) ∈
              a.support ∪ b.support := by
            have hsup : (a + b).support = a.support ∪ b.support := (hpair_supp a ha b hb).2.1
            rw [← hsup, hab, support_finsetMonomial, mem_permEdgeSet]; rfl
          rcases Finset.mem_union.mp he_in with hea | heb
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₁,
              TropicalPoly.support_subset_support ha hea⟩
          · exfalso
            have hr1_h : r₁ ∈ Vht := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ρ i r₁, TropicalPoly.support_subset_support hb heb⟩
            exact Finset.disjoint_left.mp hdisj_t hr₁ hr1_h
        -- Wait: we also need `Vgt.card = Vgh.card`! Check via any `ρ₀ ∈ Tuples` (from `g₀ + h₀`)!
        have hTuples_ne : Tuples.Nonempty := by
          obtain ⟨_, _, ρ₀, _, hsupp₀⟩ := hpair_supp g₀ hg₀ h₀ hh₀
          have hml₀ := TropicalPoly.isMultilinear_iff.mp (dtspPoly_isMultilinear _) (g₀ + h₀)
            (hsub (TropicalPoly.add_mem_mul hg₀ hh₀))
          refine ⟨ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← hsupp₀, ← eq_finsetMonomial_support hml₀]
          exact TropicalPoly.add_mem_mul hg₀ hh₀
        obtain ⟨ρ₀, hρ₀⟩ := hTuples_ne
        have hVgt_le_Vgh : Vgt.card ≤ Vgh.card := by
          calc Vgt.card = (Vgt.image (ρ₀ i)).card :=
                (Finset.card_image_of_injective _ (ρ₀ i).injective).symm
            _ ≤ Vgh.card := Finset.card_le_card (Finset.image_subset_iff.mpr (hmap_all ρ₀ hρ₀))
        have hVgh_le_Vgt : Vgh.card ≤ Vgt.card := by
          -- Similarly, `Vgh` maps into `Vgt` under `(ρ₀ i)⁻¹` because `Vgh` is disjoint from `Vhh`!
          let Vhh : Finset (Fin k) := Finset.univ.filter fun r₂ =>
            ∃ r₁ : Fin k, ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈ h.support
          have hdisj_h : Disjoint Vgh Vhh := by
            rw [Finset.disjoint_left]
            intro r₂ h1 h2
            obtain ⟨r₁, hr1⟩ := (Finset.mem_filter.mp h1).2
            obtain ⟨r₁', hr1'⟩ := (Finset.mem_filter.mp h2).2
            obtain ⟨a, ha, hea⟩ := TropicalPoly.mem_support.mp hr1
            obtain ⟨b, hb, heb⟩ := TropicalPoly.mem_support.mp hr1'
            obtain ⟨hds, hun, ρ, _, hsupp⟩ := hpair_supp a ha b hb
            have hm1 : ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈
                permEdgeSet (tupleToPerm hn1 ρ) := by
              rw [← hsupp, hun]; exact Finset.mem_union_left _ hea
            have hm2 : ((i, r₁'), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈
                permEdgeSet (tupleToPerm hn1 ρ) := by
              rw [← hsupp, hun]; exact Finset.mem_union_right _ heb
            have hr_eq : r₁ = r₁' := (ρ i).injective
              ((Prod.mk.inj (mem_permEdgeSet.mp hm1)).2.trans
                (Prod.mk.inj (mem_permEdgeSet.mp hm2)).2.symm)
            subst hr_eq
            exact Finset.disjoint_left.mp hds hea heb
          have hinv_map : ∀ r₂ ∈ Vgh, (ρ₀ i)⁻¹ r₂ ∈ Vgt := by
            intro r₂ hr₂
            have hm := (Finset.mem_filter.mp hρ₀).2
            obtain ⟨a, ha, b, hb, hab⟩ := TropicalPoly.mem_mul.mp hm
            set r₁ := (ρ₀ i)⁻¹ r₂
            have he_in : ((i, r₁), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r₂)) ∈
                a.support ∪ b.support := by
              have hsup : (a + b).support = a.support ∪ b.support := (hpair_supp a ha b hb).2.1
              rw [← hsup, hab, support_finsetMonomial, mem_permEdgeSet]
              simp [tupleToPerm_apply, r₁]
            rcases Finset.mem_union.mp he_in with hea | heb
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₂,
                TropicalPoly.support_subset_support ha hea⟩
            · exfalso
              have hr2_h : r₂ ∈ Vhh := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, r₁, TropicalPoly.support_subset_support hb heb⟩
              exact Finset.disjoint_left.mp hdisj_h hr₂ hr2_h
          calc Vgh.card = (Vgh.image fun r => (ρ₀ i)⁻¹ r).card :=
                (Finset.card_image_of_injective _ (ρ₀ i)⁻¹.injective).symm
            _ ≤ Vgt.card := Finset.card_le_card (Finset.image_subset_iff.mpr hinv_map)
        have hsub_filt : Tuples.image (fun ρ => ρ i) ⊆
            Finset.univ.filter fun σ : Perm (Fin k) => ∀ r ∈ Vgt, σ r ∈ Vgh := by
          intro σ hσ
          rw [Finset.mem_image] at hσ
          obtain ⟨ρ, hρ, rfl⟩ := hσ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_all ρ hρ⟩
        exact (Finset.card_le_card hsub_filt).trans
          (card_perm_mapsTo_le_pred_factorial hk Vgt Vgh hVgt_ne hVgt_lt
            (le_antisymm hVgt_le_Vgh hVgh_le_Vgt))
      -- Bound `Tuples.card ≤ ∏ i, |(Tuples.image (· i))| ≤ ((k-1)!)^ℓ * (k!)^{n-ℓ}`!
      have hTuples_le : Tuples.card ≤ (k - 1)! ^ NonMono.card * (k !) ^ (n - NonMono.card) := by
        have hsub_pi : Tuples ⊆ Fintype.piFinset fun i : Fin n => Tuples.image (fun ρ => ρ i) := by
          intro ρ hρ
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem _ hρ
        calc Tuples.card ≤ (Fintype.piFinset fun i : Fin n => Tuples.image (fun ρ => ρ i)).card :=
              Finset.card_le_card hsub_pi
          _ = ∏ i : Fin n, (Tuples.image fun ρ => ρ i).card := Fintype.card_piFinset _
          _ ≤ ∏ i : Fin n, (if i ∈ NonMono then (k - 1)! else k !) := by
              refine Finset.prod_le_prod fun i _ => ?_
              split_ifs with hi
              · exact hlayer_bound i hi
              · exact (Finset.card_le_univ _).trans_eq
                  (by rw [Fintype.card_perm, Fintype.card_fin])
          _ = (∏ i ∈ NonMono, (k - 1)!) * (∏ i ∈ NonMonoᶜ, k !) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ NonMono)]
              congr 1
              · refine Finset.prod_congr (by ext i; simp) fun i hi => by simp [hi]
              · refine Finset.prod_congr (by ext i; simp) fun i hi => by
                  simp [Finset.mem_compl.mp hi]
          _ = (k - 1)! ^ NonMono.card * (k !) ^ (n - NonMono.card) := by
              rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
      -- Now algebra: `((k-1)!)^ℓ * (k!)^{n-ℓ} * k^k ≤ (k-1)! * (k!)^{n-1}` and `C_k ≤ k! ≤ k^k`!
      have hCk_le_kk : matchingCoverNumberNat k ≤ k ^ k :=
        (matchingCoverNumberNat_le_factorial k).trans (Nat.factorial_le_pow k)
      have hnat_bound : (k - 1)! ^ NonMono.card * (k !) ^ (n - NonMono.card) * k ^ k ≤
          (k - 1)! * (k !) ^ (n - 1) := by
        have hℓ_le : NonMono.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hfact : k * (k - 1)! = k ! := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
          congr 1; omega
        have h1 : (k - 1)! ^ NonMono.card * k ^ (NonMono.card - 1) =
            (k - 1)! * (k !) ^ (NonMono.card - 1) := by
          set m := NonMono.card - 1
          have hexp : NonMono.card = 1 + m := by omega
          rw [hexp, pow_add, pow_one, mul_assoc, mul_comm ((k - 1)! ^ m), ← mul_pow, hfact]
        have h2 : k ^ k ≤ k ^ (NonMono.card - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        calc (k - 1)! ^ NonMono.card * (k !) ^ (n - NonMono.card) * k ^ k
            = (k - 1)! ^ NonMono.card * k ^ k * (k !) ^ (n - NonMono.card) := by ring
          _ ≤ (k - 1)! ^ NonMono.card * k ^ (NonMono.card - 1) * (k !) ^ (n - NonMono.card) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
          _ = (k - 1)! * ((k !) ^ (NonMono.card - 1) * (k !) ^ (n - NonMono.card)) := by
              rw [h1]; ring
          _ = (k - 1)! * (k !) ^ (n - 1) := by
              rw [← pow_add, show NonMono.card - 1 + (n - NonMono.card) = n - 1 by omega]
      have h2klog : (1 : ℝ) ≤ 2 * (k : ℝ) * Real.log k := by
        have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlogk : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) h2
        nlinarith
      have hTuples_mul : (Tuples.card : ℝ) * (matchingCoverNumberNat k : ℝ) ≤
          ((k - 1)! * (k !) ^ (n - 1) : ℝ) := by
        have hnat : Tuples.card * matchingCoverNumberNat k ≤ (k - 1)! * (k !) ^ (n - 1) :=
          (Nat.mul_le_mul hTuples_le hCk_le_kk).trans hnat_bound
        exact_mod_cast hnat
      calc (Tuples.card : ℝ)
          = ((Tuples.card : ℝ) * (matchingCoverNumberNat k : ℝ)) *
              (matchingCoverNumberNat k : ℝ)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hC_pos.ne', mul_one]
        _ ≤ ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hTuples_mul (inv_nonneg.mpr hC_pos.le)
        _ ≤ ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k) :=
            le_mul_of_one_le_right (by positivity) h2klog
    · -- Case 2: `NonMono.card ≤ k`. Then `Mg.Nonempty` and `Mh.Nonempty`!
      have hMg_pos : 0 < Mg.card := by
        have h2 : 3 * Mh.card * k ≤ 2 * n * k := by nlinarith
        have h3 : 3 * Mh.card ≤ 2 * n := Nat.le_of_mul_le_mul_right h2 (by omega)
        omega
      have hMh_pos : 0 < Mh.card := by
        have h1 : 3 * Mg.card * k ≤ 2 * n * k := by nlinarith
        have h2 : 3 * Mg.card ≤ 2 * n := Nat.le_of_mul_le_mul_right h1 (by omega)
        omega
      obtain ⟨ig₀, hig₀⟩ := Finset.card_pos.mp hMg_pos
      obtain ⟨ih₀, hih₀⟩ := Finset.card_pos.mp hMh_pos
      have hne_gh : ig₀ ≠ ih₀ := fun heq => Finset.disjoint_left.mp hMg_Mh_disj hig₀ (heq ▸ hih₀)
      -- WLOG `ig < ih` by swapping `(g, h)` if `ih₀ < ig₀`!
      suffices hordered : ∀ (g' h' : TropicalPoly (DTSPVertex n k × DTSPVertex n k))
          (ig ih : Fin n), ig < ih →
          TropicalPoly.mul g' h' ⊆ dtspPoly (dtspGraph n k) →
          Disjoint (layerEdges n k ig) h'.support →
          Disjoint (layerEdges n k ih) g'.support →
          ((Finset.univ.filter fun ρ : Fin n → Perm (Fin k) =>
              finsetMonomial (permEdgeSet (tupleToPerm hn1 ρ)) ∈ TropicalPoly.mul g' h').card : ℝ) ≤
            ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k) by
        rcases lt_or_gt_of_ne hne_gh with hlt | hgt
        · exact hordered g h ig₀ ih₀ hlt hsub (Finset.mem_filter.mp hig₀).2
            (Finset.mem_filter.mp hih₀).2
        · have hcomm : TropicalPoly.mul h g = TropicalPoly.mul g h := TropicalPoly.mul_comm h g
          have hsub' : TropicalPoly.mul h g ⊆ dtspPoly (dtspGraph n k) := hcomm.symm ▸ hsub
          simpa [Tuples, hcomm] using hordered h g ih₀ ig₀ hgt hsub'
            (Finset.mem_filter.mp hih₀).2 (Finset.mem_filter.mp hig₀).2
      intro g' h' ig ih hlt hsub' hig_disj hih_disj
      have hdisj' : Disjoint g'.support h'.support := mul_subset_dtspPoly_disjoint_support hsub'
      let Tuples' : Finset (Fin n → Perm (Fin k)) :=
        Finset.univ.filter fun ρ =>
          finsetMonomial (permEdgeSet (tupleToPerm hn1 ρ)) ∈ TropicalPoly.mul g' h'
      -- Group `Tuples'` by `ρ_other` on `{i : Fin n // i ≠ ig ∧ i ≠ ih}`!
      let OtherIdx := {i : Fin n // i ≠ ig ∧ i ≠ ih}
      let OtherTuple := OtherIdx → Perm (Fin k)
      let proj (ρ : Fin n → Perm (Fin k)) : OtherTuple := fun i => ρ i.1
      have hOther_card : Fintype.card OtherTuple = (k !) ^ (n - 2) := by
        simp only [OtherTuple, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
        congr 1
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Fin n => i ≠ ig ∧ i ≠ ih) =
            (Finset.univ.erase ig).erase ih := by
          ext i; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(_root_.ne_of_lt hlt).symm,
          Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      -- For each `τ : OtherTuple`, bound `{ρ ∈ Tuples' | proj ρ = τ}` via `mm_size_bound`.
      have hfiber : ∀ τ : OtherTuple,
          ((Tuples'.filter fun ρ => proj ρ = τ).card : ℝ) ≤
            (k ! * (k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k) := by
        intro τ
        let F := Tuples'.filter fun ρ => proj ρ = τ
        let Pg : Finset (Perm (Fin k)) := F.image fun ρ => ρ ig
        let Ph : Finset (Perm (Fin k)) := F.image fun ρ => ρ ih
        have hF_le : F.card ≤ Pg.card * Ph.card := by
          rw [← Finset.card_product]
          have hsub_prod : F.image (fun ρ => (ρ ig, ρ ih)) ⊆ Pg ×ˢ Ph := by
            intro p hp
            rw [Finset.mem_image] at hp
            obtain ⟨ρ, hρ, rfl⟩ := hp
            exact Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem _ hρ, Finset.mem_image_of_mem _ hρ⟩
          have hinj : Set.InjOn (fun ρ : Fin n → Perm (Fin k) => (ρ ig, ρ ih)) F := by
            intro ρ₁ h₁ ρ₂ h₂ heq
            have hp1 := (Finset.mem_filter.mp h₁).2
            have hp2 := (Finset.mem_filter.mp h₂).2
            funext i
            by_cases hig' : i = ig
            · subst hig'; exact (Prod.mk.inj heq).1
            · by_cases hih' : i = ih
              · subst hih'; exact (Prod.mk.inj heq).2
              · exact (congrFun hp1 ⟨i, hig', hih'⟩).trans (congrFun hp2 ⟨i, hig', hih'⟩).symm
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub_prod
        -- Define fixed `mid` and `outer` from `τ`!
        let ρ_base : Fin n → Perm (Fin k) := fun i =>
          if hi : i ≠ ig ∧ i ≠ ih then τ ⟨i, hi⟩ else 1
        let mid := segProd ρ_base (ig.val + 1) ih.val (le_of_lt ih.isLt)
        let outer := prefixProd ρ_base ig.val (le_of_lt ig.isLt) *
          segProd ρ_base (ih.val + 1) n le_rfl
        let Pg' : Finset (Perm (Fin k)) := Pg.image fun σ => mid * σ * outer
        have hPg'_card : Pg'.card = Pg.card := by
          refine Finset.card_image_of_injective _ fun σ₁ σ₂ h => ?_
          exact mul_left_cancel (mul_right_cancel h)
        -- Key rectangle claim: `IsMatchingRect Pg' Ph`!
        have hrect : IsMatchingRect Pg' Ph := by
          intro σ' hσ' τh hτh
          rw [Finset.mem_image] at hσ'
          obtain ⟨σg, hσg, rfl⟩ := hσ'
          rw [Finset.mem_image] at hσg hτh
          obtain ⟨ρ₁, hρ₁, rfl⟩ := hσg
          obtain ⟨ρ₂, hρ₂, rfl⟩ := hτh
          have hρ₁T := (Finset.mem_filter.mp hρ₁).1
          have hρ₁P : proj ρ₁ = τ := (Finset.mem_filter.mp hρ₁).2
          have hρ₂T := (Finset.mem_filter.mp hρ₂).1
          have hρ₂P : proj ρ₂ = τ := (Finset.mem_filter.mp hρ₂).2
          obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := TropicalPoly.mem_mul.mp (Finset.mem_filter.mp hρ₁T).2
          obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := TropicalPoly.mem_mul.mp (Finset.mem_filter.mp hρ₂T).2
          -- Now consider `a₁ + b₂ ∈ TropicalPoly.mul g' h' ⊆ dtspPoly`!
          have ha₁b₂ : a₁ + b₂ ∈ dtspPoly (dtspGraph n k) :=
            hsub' (TropicalPoly.add_mem_mul ha₁ hb₂)
          obtain ⟨π, hπ, hπeq⟩ := mem_dtspPoly.mp ha₁b₂
          obtain ⟨ρ₃, rfl⟩ := exists_tupleToPerm_of_adj hn1 hπ.2
          have hρ₃_cyc : layerProd ρ₃ ∈ singleCyclePerms k :=
            (isDirHamCycle_tupleToPerm_iff hn1 hk1 ρ₃).mp hπ
          -- Show `ρ₃ i = ρ₁ i` on `i = ig`, `ρ₃ i = ρ₂ i` on `i = ih`, and `proj ρ₃ = τ`!
          have hsupp_ab : ∀ {a b : Monomial (DTSPVertex n k × DTSPVertex n k)}
              {ρ : Fin n → Perm (Fin k)}, a ∈ g' → b ∈ h' →
              a + b = finsetMonomial (permEdgeSet (tupleToPerm hn1 ρ)) →
              a.support ∪ b.support = permEdgeSet (tupleToPerm hn1 ρ) := by
            intro a b ρ _ _ heq
            have h1 : (a + b).support = a.support ∪ b.support := by
              ext e; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
            rw [← h1, heq, support_finsetMonomial]
          have hs1 := hsupp_ab ha₁ hb₁ hab₁
          have hs2 := hsupp_ab ha₂ hb₂ hab₂
          have hs3 := hsupp_ab ha₁ hb₂ hπeq
          have hρ₃_ig : ρ₃ ig = ρ₁ ig := by
            apply Equiv.ext; intro r
            have he : ((ig, r), (⟨(ig.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ ig r)) ∈
                permEdgeSet (tupleToPerm hn1 ρ₁) := mem_permEdgeSet.mpr rfl
            rw [← hs1, Finset.mem_union] at he
            have hea : ((ig, r), (⟨(ig.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ ig r)) ∈
                a₁.support :=
              he.resolve_right fun heb => Finset.disjoint_left.mp hig_disj
                ((mem_layerEdges_iff hn1 ig _).mpr ⟨rfl, rfl⟩)
                (TropicalPoly.support_subset_support hb₁ heb)
            have he3 : ((ig, r), (⟨(ig.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ ig r)) ∈
                permEdgeSet (tupleToPerm hn1 ρ₃) := by
              rw [← hs3]; exact Finset.mem_union_left _ hea
            exact (Prod.mk.inj (mem_permEdgeSet.mp he3)).2
          have hρ₃_ih : ρ₃ ih = ρ₂ ih := by
            apply Equiv.ext; intro r
            have he : ((ih, r), (⟨(ih.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₂ ih r)) ∈
                permEdgeSet (tupleToPerm hn1 ρ₂) := mem_permEdgeSet.mpr rfl
            rw [← hs2, Finset.mem_union] at he
            have heb : ((ih, r), (⟨(ih.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₂ ih r)) ∈
                b₂.support :=
              he.resolve_left fun hea => Finset.disjoint_left.mp hih_disj
                ((mem_layerEdges_iff hn1 ih _).mpr ⟨rfl, rfl⟩)
                (TropicalPoly.support_subset_support ha₂ hea)
            have he3 : ((ih, r), (⟨(ih.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₂ ih r)) ∈
                permEdgeSet (tupleToPerm hn1 ρ₃) := by
              rw [← hs3]; exact Finset.mem_union_right _ heb
            exact (Prod.mk.inj (mem_permEdgeSet.mp he3)).2
          have hρ₃_other : ∀ (i : Fin n) (hi1 : i ≠ ig) (hi2 : i ≠ ih),
              ρ₃ i = τ ⟨i, hi1, hi2⟩ := by
            intro i hi1 hi2
            have h12 : ρ₁ i = ρ₂ i :=
              (congrFun hρ₁P ⟨i, hi1, hi2⟩).trans (congrFun hρ₂P ⟨i, hi1, hi2⟩).symm
            have h1τ : ρ₁ i = τ ⟨i, hi1, hi2⟩ := congrFun hρ₁P ⟨i, hi1, hi2⟩
            rw [← h1τ]
            apply Equiv.ext; intro r
            have he : ((i, r), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ i r)) ∈
                permEdgeSet (tupleToPerm hn1 ρ₁) := mem_permEdgeSet.mpr rfl
            rw [← hs1, Finset.mem_union] at he
            rcases he with hea₁ | heb₁
            · have he3 : ((i, r), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ i r)) ∈
                  permEdgeSet (tupleToPerm hn1 ρ₃) := by
                rw [← hs3]; exact Finset.mem_union_left _ hea₁
              exact (Prod.mk.inj (mem_permEdgeSet.mp he3)).2
            · -- `e ∈ b₁.support ⊆ h'.support` so `e ∉ a₂.support`, hence `e ∈ b₂.support`.
              have he2 : ((i, r), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ i r)) ∈
                  permEdgeSet (tupleToPerm hn1 ρ₂) := by
                rw [mem_permEdgeSet, h12]; rfl
              rw [← hs2, Finset.mem_union] at he2
              have heb₂ : ((i, r), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ i r)) ∈
                  b₂.support :=
                he2.resolve_left fun hea₂ => Finset.disjoint_left.mp hdisj'
                  (TropicalPoly.support_subset_support ha₂ hea₂)
                  (TropicalPoly.support_subset_support hb₁ heb₁)
              have he3 : ((i, r), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ₁ i r)) ∈
                  permEdgeSet (tupleToPerm hn1 ρ₃) := by
                rw [← hs3]; exact Finset.mem_union_right _ heb₂
              exact (Prod.mk.inj (mem_permEdgeSet.mp he3)).2
          -- Apply `layerProd_split_conj` to `ρ₃`!
          obtain ⟨mid₃, outer₃, hmid₃, houter₃, hiff⟩ := layerProd_split_conj ρ₃ hlt
          have hmid_eq : mid₃ = mid := by
            rw [hmid₃]
            exact segProd_congr (le_of_lt ih.isLt) fun i hi1 hi2 => by
              have hne1 : i ≠ ig := fun heq => by rw [heq] at hi1; omega
              have hne2 : i ≠ ih := fun heq => by rw [heq] at hi2; omega
              rw [hρ₃_other i hne1 hne2]; simp [ρ_base, hne1, hne2]
          have houter_eq : outer₃ = outer := by
            rw [houter₃]; congr 1
            · rw [← segProd_zero_eq_prefixProd, ← segProd_zero_eq_prefixProd]
              exact segProd_congr (le_of_lt ig.isLt) fun i _ hi2 => by
                have hne1 : i ≠ ig := fun heq => by rw [heq] at hi2; omega
                have hne2 : i ≠ ih := fun heq => by
                  rw [heq] at hi2; have : ig.val < ih.val := hlt; omega
                rw [hρ₃_other i hne1 hne2]; simp [ρ_base, hne1, hne2]
            · exact segProd_congr le_rfl fun i hi1 _ => by
                have hne2 : i ≠ ih := fun heq => by rw [heq] at hi1; omega
                have hne1 : i ≠ ig := fun heq => by
                  rw [heq] at hi1; have : ig.val < ih.val := hlt; omega
                rw [hρ₃_other i hne1 hne2]; simp [ρ_base, hne1, hne2]
          have hgoal := hiff.mp hρ₃_cyc
          rwa [hρ₃_ig, hρ₃_ih, hmid_eq, houter_eq] at hgoal
        have hmm := mm_size_bound hk hrect
        rw [hPg'_card] at hmm
        exact (Nat.cast_le.mpr hF_le).trans (by simpa [Nat.cast_mul] using hmm)
      -- Sum fiber bounds over all `τ : OtherTuple` (`(k!)^{n-2}` choices)!
      have hpart : Tuples'.card = ∑ τ : OtherTuple, (Tuples'.filter fun ρ => proj ρ = τ).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ρ; simp
        · intro τ₁ _ τ₂ _ hne
          change _root_.Disjoint _ _
          rw [Finset.disjoint_left]
          intro ρ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hpow_id : ((k !) ^ (n - 2) : ℝ) * (k ! : ℝ) = ((k !) ^ (n - 1) : ℝ) := by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
      calc (Tuples'.card : ℝ)
          = ∑ τ : OtherTuple, ((Tuples'.filter fun ρ => proj ρ = τ).card : ℝ) := by
            rw [hpart]; push_cast; rfl
        _ ≤ ∑ _τ : OtherTuple, ((k ! * (k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k)) := Finset.sum_le_sum fun τ _ => hfiber τ
        _ = (Fintype.card OtherTuple : ℝ) * ((k ! * (k - 1)! : ℝ) *
              (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k) := by
            rw [hOther_card]; push_cast
            calc ((k ! : ℝ) ^ (n - 2)) * ((k ! : ℝ) * ((k - 1)! : ℝ) *
                    (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k))
                = ((k - 1)! : ℝ) * (((k ! : ℝ) ^ (n - 2)) * (k ! : ℝ)) *
                    (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by ring
              _ = ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
                    (2 * (k : ℝ) * Real.log k) := by rw [hpow_id]
  · -- Either `g = ∅` or `h = ∅`, so `g * h = ∅`.
    have hempty : TropicalPoly.mul g h = ∅ := by
      rcases not_and_or.mp hne with hg | hh
      · rw [Finset.not_nonempty_iff_eq_empty.mp hg]; ext m; simp [TropicalPoly.mem_mul]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hh]; ext m; simp [TropicalPoly.mem_mul]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Lemma 5.1 (`lem:main_dtsp`): for every $k \ge 2$ and $n > 3k$, any `(max, +)` tropical circuit
calculating $DTSP_{G_{n, k}}$ satisfies $C_k \le \tau \cdot 2 k \ln k$. -/
theorem lem_main_dtsp {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k < n)
    (Γ : TropicalCircuit (DTSPVertex n k × DTSPVertex n k))
    (hcalc : Γ.Calculates (dtspPoly (dtspGraph n k))
      (dtspPoly_nonempty (by omega) (by omega))) :
    (matchingCoverNumberNat k : ℝ) ≤ (Γ.size : ℝ) * (2 * (k : ℝ) * Real.log k) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hd : 2 ≤ Fintype.card (DTSPVertex n k) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith
  obtain ⟨W, g, h, hWcard, hsub, hbal, hcov⟩ :=
    Γ.balanced_decomposition hd (dtspPoly_isMultilinear _) (dtspPoly_isHomogeneous _) hcalc
  have hdtsp_sub : dtspPoly (dtspGraph n k) ⊆ W.biUnion fun w => TropicalPoly.mul (g w) (h w) := by
    intro m hm
    rw [Finset.mem_biUnion]
    exact hcov m hm
  have hcard_le : (dtspPoly (dtspGraph n k)).card ≤ ∑ w ∈ W, (TropicalPoly.mul (g w) (h w)).card :=
    (Finset.card_le_card hdtsp_sub).trans Finset.card_biUnion_le
  have hcard_eq := card_dtspPoly hn1 hk1
  have hsum_le : ((dtspPoly (dtspGraph n k)).card : ℝ) ≤
      (W.card : ℝ) * (((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
        (2 * (k : ℝ) * Real.log k)) := by
    calc ((dtspPoly (dtspGraph n k)).card : ℝ)
        ≤ ∑ w ∈ W, ((TropicalPoly.mul (g w) (h w)).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _w ∈ W, (((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
            (2 * (k : ℝ) * Real.log k)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨dg, dh, hdg, hdh, hgh, hhh⟩ := hbal w hw
          have hcardV : Fintype.card (DTSPVertex n k) = n * k := by simp
          rw [hcardV] at hdg hdh
          exact dtsp_rect_bound hk hn (hsub w hw) hdg hdh hgh hhh
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < ((k - 1)! * (k !) ^ (n - 1) : ℝ) := by positivity
  have hC_pos : (0 : ℝ) < (matchingCoverNumberNat k : ℝ) :=
    Nat.cast_pos.mpr (matchingCoverNumberNat_pos hk1)
  have hlog_pos : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hW_le_Γ : (W.card : ℝ) ≤ (Γ.size : ℝ) := by exact_mod_cast hWcard
  rw [hcard_eq] at hsum_le
  push_cast at hsum_le
  have h1 : (1 : ℝ) ≤ (Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ *
      (2 * (k : ℝ) * Real.log k)) := by
    have hle1 : ((k - 1)! : ℝ) * ((k ! : ℝ) ^ (n - 1)) ≤
        ((k - 1)! : ℝ) * ((k ! : ℝ) ^ (n - 1)) *
          ((Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k))) := by
      calc ((k - 1)! : ℝ) * ((k ! : ℝ) ^ (n - 1))
          ≤ (W.card : ℝ) * (((k - 1)! : ℝ) * ((k ! : ℝ) ^ (n - 1)) *
              (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k)) := hsum_le
        _ ≤ (Γ.size : ℝ) * (((k - 1)! : ℝ) * ((k ! : ℝ) ^ (n - 1)) *
              (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k)) :=
            mul_le_mul_of_nonneg_right hW_le_Γ (by positivity)
        _ = _ := by ring
    nlinarith
  calc (matchingCoverNumberNat k : ℝ)
      = (matchingCoverNumberNat k : ℝ) * 1 := (mul_one _).symm
    _ ≤ (matchingCoverNumberNat k : ℝ) * ((Γ.size : ℝ) * ((matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) * Real.log k))) := mul_le_mul_of_nonneg_left h1 hC_pos.le
    _ = (Γ.size : ℝ) * (2 * (k : ℝ) * Real.log k) := by
        field_simp [hC_pos.ne']

/-- Lemma 5.1 (`lem:main_dtsp`) for `(min, +)` tropical circuits calculating $DTSP_{G_{n, k}}$. -/
theorem lem_main_dtsp_min {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k < n)
    (Γ : MinTropicalCircuit (DTSPVertex n k × DTSPVertex n k))
    (hcalc : Γ.Calculates (dtspPoly (dtspGraph n k))
      (dtspPoly_nonempty (by omega) (by omega))) :
    (matchingCoverNumberNat k : ℝ) ≤ (Γ.size : ℝ) * (2 * (k : ℝ) * Real.log k) :=
  lem_main_dtsp hk hn Γ.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)

/-! ### Counterexample to Literal Support-Balanced Claim 5.2 (`tsp.tex:49–54`) -/

private lemma literal_dtsp_rect_bound_false_aux {k n : ℕ} (hk : k = 10) (hn : n = 33) :
    let Xbar : Finset (DTSPVertex n k × DTSPVertex n k) :=
      Finset.univ.image fun i : Fin n =>
        ((i, (⟨0, by omega⟩ : Fin k)),
         (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, (⟨0, by omega⟩ : Fin k)))
    ∃ g h : TropicalPoly (DTSPVertex n k × DTSPVertex n k),
      TropicalPoly.mul g h ⊆ dtspPoly (dtspGraph n k) ∧
      (g.support ∩ Xbar).card * 3 ≤ 2 * Xbar.card ∧
      (h.support ∩ Xbar).card * 3 ≤ 2 * Xbar.card ∧
      ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
        (2 * (k : ℝ) * Real.log k) < ((TropicalPoly.mul g h).card : ℝ) := by
  classical
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by omega
  let z0 : Fin k := ⟨0, hk_pos⟩
  let z1 : Fin k := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  let Xbar : Finset (DTSPVertex n k × DTSPVertex n k) :=
    Finset.univ.image fun i : Fin n =>
      ((i, z0), (⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩, z0))
  let g : TropicalPoly (DTSPVertex n k × DTSPVertex n k) :=
    (dtspPoly (dtspGraph n k)).filter fun m => _root_.Disjoint m.support Xbar
  let h : TropicalPoly (DTSPVertex n k × DTSPVertex n k) := TropicalPoly.one
  refine ⟨g, h, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := TropicalPoly.mem_mul.mp hm
    rw [TropicalPoly.mem_one.mp hb, add_zero]
    exact (Finset.mem_filter.mp ha).1
  · have hempty : g.support ∩ Xbar = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_inter] at he
      obtain ⟨m, hm, hem⟩ := TropicalPoly.mem_support.mp he.1
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hm).2 hem he.2
    rw [hempty]; simp
  · have hempty : h.support ∩ Xbar = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨m, hm, hem⟩ := TropicalPoly.mem_support.mp (Finset.mem_inter.mp he).1
      rw [TropicalPoly.mem_one.mp hm] at hem
      simp at hem
    rw [hempty]; simp
  · -- First, `TropicalPoly.mul g h = g`.
    have hmul_eq : TropicalPoly.mul g h = g := by
      ext m
      simp only [TropicalPoly.mem_mul, h, TropicalPoly.mem_one]
      constructor
      · rintro ⟨a, ha, b, rfl, rfl⟩; simpa using ha
      · intro hm; exact ⟨m, hm, 0, rfl, add_zero m⟩
    rw [hmul_eq]
    -- Count `g.card`: lower bound by `(k - 2) * (k - 2)! * ((k - 1) * (k - 1)!) ^ (n - 1)`.
    let GoodPerm : Finset (Perm (Fin k)) := Finset.univ.filter fun σ => σ z0 ≠ z0
    have hGoodPerm_card : GoodPerm.card = (k - 1) * (k - 1)! := by
      have hcompl : (Finset.univ.filter fun σ : Perm (Fin k) => σ z0 = z0).card = (k - 1)! := by
        let eFin : {i : Fin k // i ≠ z0} ≃ Fin (k - 1) :=
          Fintype.equivFinOfCardEq (by
            rw [Fintype.card_subtype_compl, Fintype.card_fin]
            have : Fintype.card {i : Fin k // i = z0} = 1 := by
              rw [Fintype.card_subtype_eq]
            omega)
        let φ : {σ : Perm (Fin k) // σ z0 = z0} ≃ Perm (Fin (k - 1)) :=
          { toFun := fun ⟨σ, hσ⟩ =>
              { toFun := fun i => eFin ⟨σ (eFin.symm i).1, fun h => (eFin.symm i).2
                  (σ.injective (h.trans hσ.symm))⟩
                invFun := fun j => eFin ⟨σ⁻¹ (eFin.symm j).1, fun h => (eFin.symm j).2
                  (σ⁻¹.injective (h.trans ((Equiv.Perm.inv_eq_iff_eq).mpr hσ.symm).symm))⟩
                left_inv := fun i => by simp
                right_inv := fun j => by simp }
            invFun := fun τ =>
              ⟨{ toFun := fun i => if hi : i = z0 then z0 else (eFin.symm (τ (eFin ⟨i, hi⟩))).1
                 invFun := fun j => if hj : j = z0 then z0 else (eFin.symm (τ⁻¹ (eFin ⟨j, hj⟩))).1
                 left_inv := fun i => by
                   by_cases hi : i = z0
                   · simp [hi]
                   · simp [hi, (eFin.symm _).2]
                 right_inv := fun j => by
                   by_cases hj : j = z0
                   · simp [hj]
                   · simp [hj, (eFin.symm _).2] }, by simp⟩
            left_inv := fun ⟨σ, hσ⟩ => by
              apply Subtype.ext; apply Equiv.ext; intro i
              by_cases hi : i = z0
              · subst hi; simp [hσ]
              · simp [hi]
            right_inv := fun τ => by
              apply Equiv.ext; intro i
              simp [(eFin.symm _).2] }
        have hsub_eq : (Finset.univ.filter fun σ : Perm (Fin k) => σ z0 = z0).card =
            Fintype.card {σ : Perm (Fin k) // σ z0 = z0} := (Fintype.card_subtype _).symm
        rw [hsub_eq, Fintype.card_congr φ, Fintype.card_perm, Fintype.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Perm (Fin k)))) (p := fun σ => σ z0 = z0)
      rw [hcompl, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
      have hfact : k ! = k * (k - 1)! := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      have hgp : GoodPerm = Finset.univ.filter fun σ : Perm (Fin k) => ¬ σ z0 = z0 := rfl
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hgp]
      nlinarith
    -- For every `P : Perm (Fin k)`, at least `(k - 2) * (k - 2)!` cycles `τ` avoid `τ z0 = P z0`.
    have hlast_lb : ∀ P : Perm (Fin k),
        (k - 2) * (k - 2)! ≤ ((singleCyclePerms k).filter fun τ => τ z0 ≠ P z0).card := by
      intro P
      have hno_fix : ∀ τ ∈ singleCyclePerms k, τ z0 ≠ z0 := by
        intro τ hτ h0
        obtain ⟨z, hz⟩ := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp hτ z0 z1
        have hfix : ∀ z : ℤ, (τ ^ z) z0 = z0 := by
          intro z
          induction z using Int.induction_on with
          | zero => rfl
          | succ m ih =>
            rw [add_comm (m : ℤ) 1, zpow_one_add]
            change τ ((τ ^ (m : ℤ)) z0) = z0; rw [ih, h0]
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
            change τ⁻¹ ((τ ^ (-(m : ℤ))) z0) = z0
            rw [ih]; apply τ.injective; rw [perm_apply_inv, h0]
        rw [hfix z] at hz
        exact hz01 hz
      have hle_eq : ((singleCyclePerms k).filter fun τ => τ z0 = P z0).card ≤ (k - 2)! := by
        by_cases hP0 : P z0 = z0
        · have hempty : (singleCyclePerms k).filter (fun τ => τ z0 = P z0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro τ hτ
            exact hno_fix τ (Finset.mem_filter.mp hτ).1 ((Finset.mem_filter.mp hτ).2.trans hP0)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · have heq_fib : ∀ x : Fin k, x ≠ z0 →
              ((singleCyclePerms k).filter fun τ => τ z0 = P z0).card =
              ((singleCyclePerms k).filter fun τ => τ z0 = x).card := by
            intro x hx
            let sw := Equiv.swap (P z0) x
            have hsw0 : sw z0 = z0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hP0) (Ne.symm hx)
            refine Finset.card_bij (fun τ _ => sw * τ * sw⁻¹) ?_ ?_ ?_
            · intro τ hτ
              simp only [Finset.mem_filter] at hτ ⊢
              refine ⟨singleCyclePerms_conj sw hτ.1, ?_⟩
              simp [sw, hsw0, hτ.2]
            · intro τ₁ _ τ₂ _ h
              exact mul_left_cancel (mul_right_cancel h)
            · intro τ hτ
              simp only [Finset.mem_filter] at hτ
              refine ⟨sw⁻¹ * τ * sw, Finset.mem_filter.mpr
                ⟨singleCyclePerms_conj sw⁻¹ hτ.1, ?_⟩, by group⟩
              simp [sw, hsw0, hτ.2]
          have hsum_all : (k - 1) * ((singleCyclePerms k).filter fun τ => τ z0 = P z0).card =
              (singleCyclePerms k).card := by
            have hpart : (singleCyclePerms k).card =
                ∑ x ∈ (Finset.univ.erase z0),
                  ((singleCyclePerms k).filter fun τ => τ z0 = x).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext τ
                simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
                  Finset.mem_filter]
                exact ⟨fun hτ => ⟨τ z0, hno_fix τ hτ, hτ, rfl⟩, fun ⟨_, _, hτ, _⟩ => hτ⟩
              · intro x₁ _ x₂ _ hne
                change _root_.Disjoint _ _; rw [Finset.disjoint_left]
                intro τ h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hpart, Finset.sum_congr rfl fun x hx =>
              (heq_fib x (Finset.mem_erase.mp hx).1).symm, Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [card_singleCyclePerms (by omega)] at hsum_all
          have hf : (k - 1)! = (k - 1) * (k - 2)! := by
            conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
            congr 1; omega
          rw [hf] at hsum_all
          exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k - 1) hsum_all).le
      have htot := Finset.card_filter_add_card_filter_not (s := singleCyclePerms k)
        (p := fun τ => τ z0 = P z0)
      rw [card_singleCyclePerms (by omega)] at htot
      have hf : (k - 1)! = (k - 1) * (k - 2)! := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      have hne_eq : (singleCyclePerms k).filter (fun τ => τ z0 ≠ P z0) =
          (singleCyclePerms k).filter (fun τ => ¬ τ z0 = P z0) := rfl
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      rw [hne_eq]
      nlinarith
    -- Construct `(k - 2) * (k - 2)! * ((k - 1) * (k - 1)!) ^ (n - 1)` distinct elements of `g`!
    let Rest := {i : Fin n // i.val ≠ 0} → Perm (Fin k)
    let GoodRest : Finset Rest := Fintype.piFinset fun _ => GoodPerm
    let tailProd (τ : Rest) : Perm (Fin k) :=
      segProd (fun i => if h : i.val ≠ 0 then τ ⟨i, h⟩ else 1) 1 n le_rfl
    let Pairs : Finset (Rest × Perm (Fin k)) :=
      GoodRest.sigma (fun τ => (singleCyclePerms k).filter fun σ => σ z0 ≠ tailProd τ z0)
      |>.map ⟨fun p => (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩
    have hPairs_card : (k - 2) * (k - 2)! * ((k - 1) * (k - 1)!) ^ (n - 1) ≤ Pairs.card := by
      rw [Finset.card_map, Finset.card_sigma]
      have hGR_card : GoodRest.card = ((k - 1) * (k - 1)!) ^ (n - 1) := by
        dsimp only [GoodRest]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hGoodPerm_card]
        congr 1
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Fin n => i.val ≠ 0) =
            Finset.univ.erase ⟨0, by omega⟩ := by ext i; simp [Fin.ext_iff]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      calc (k - 2) * (k - 2)! * ((k - 1) * (k - 1)!) ^ (n - 1)
          = ∑ _τ ∈ GoodRest, ((k - 2) * (k - 2)!) := by
            rw [Finset.sum_const, smul_eq_mul, hGR_card, mul_comm]
        _ ≤ ∑ τ ∈ GoodRest, ((singleCyclePerms k).filter fun σ => σ z0 ≠ tailProd τ z0).card :=
            Finset.sum_le_sum fun τ _ => hlast_lb (tailProd τ)
    -- Map `Pairs` injectively into `g`!
    have hPairs_le_g : Pairs.card ≤ g.card := by
      let toMon : Rest × Perm (Fin k) → Monomial (DTSPVertex n k × DTSPVertex n k) := fun p =>
        let ρ : Fin n → Perm (Fin k) := fun i =>
          if h : i.val ≠ 0 then p.1 ⟨i, h⟩ else (tailProd p.1)⁻¹ * p.2
        finsetMonomial (permEdgeSet (tupleToPerm (by omega : 1 ≤ n) ρ))
      have hmem_g : ∀ p ∈ Pairs, toMon p ∈ g := by
        intro ⟨τ, σ⟩ hp
        rw [Finset.mem_map] at hp
        obtain ⟨⟨τ', σ'⟩, hmem, heq⟩ := hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter] at hmem
        obtain ⟨hτ, hσc, hσne⟩ := hmem
        let ρ : Fin n → Perm (Fin k) := fun i =>
          if h : i.val ≠ 0 then τ' ⟨i, h⟩ else (tailProd τ')⁻¹ * σ'
        have hlp : layerProd ρ = σ' := by
          rw [layerProd_eq_segProd]
          have h1 := (segProd_mul_segProd ρ (Nat.zero_le 1) (by omega : 1 ≤ n) le_rfl).symm
          rw [h1, segProd_succ_eq]
          have htp : segProd ρ 1 n le_rfl = tailProd τ' :=
            segProd_congr le_rfl fun i hi1 _ => by
              have hne : i.val ≠ 0 := by omega
              simp [ρ, hne]
          rw [htp]; simp [ρ]
        have hcyc : IsDirHamCycle (dtspGraph n k) (tupleToPerm (by omega : 1 ≤ n) ρ) :=
          (isDirHamCycle_tupleToPerm_iff (by omega) (by omega) ρ).mpr (hlp ▸ hσc)
        refine Finset.mem_filter.mpr ⟨mem_dtspPoly.mpr ⟨_, hcyc, rfl⟩, ?_⟩
        rw [support_finsetMonomial, Finset.disjoint_left]
        intro e he1 he2
        rw [Finset.mem_image] at he2
        obtain ⟨i, _, rfl⟩ := he2
        have he1' := mem_permEdgeSet.mp he1
        rw [tupleToPerm_apply] at he1'
        have hval := (Prod.mk.inj he1').2
        dsimp only [ρ] at hval
        by_cases hi0 : i.val = 0
        · simp only [hi0, ne_eq, not_true_eq_false, ↓reduceDIte, Equiv.Perm.mul_apply] at hval
          have hσ0 : σ' z0 = tailProd τ' z0 := by
            have := congrArg (tailProd τ') hval
            simpa [perm_apply_inv] using this
          exact hσne hσ0
        · have hgood := (Finset.mem_filter.mp (hτ ⟨i, hi0⟩)).2
          simp only [hi0, ne_eq, not_false_eq_true, ↓reduceDIte] at hval
          exact hgood hval
      have hinj : Set.InjOn toMon Pairs := by
        intro ⟨τ₁, σ₁⟩ _ ⟨τ₂, σ₂⟩ _ heq
        have hρ := tupleToPerm_injective (by omega : 1 ≤ n)
          (permEdgeSet_injective (finsetMonomial_injective heq))
        have hτ : τ₁ = τ₂ := by
          funext i
          have := congrFun hρ i.1
          simpa [i.2] using this
        subst hτ
        have h0 := congrFun hρ ⟨0, by omega⟩
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte] at h0
        exact Prod.ext rfl (mul_left_cancel h0)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hmem_g)
    -- Combine `four_pow_le_mul_matchingCoverNumber`, `Real.log 10 < 3`, and exact arithmetic.
    have h4pow := four_pow_le_mul_matchingCoverNumber (k := k) (by omega)
    have hC_lb : (4 ^ 9 : ℝ) / 10 ≤ (matchingCoverNumberNat k : ℝ) := by
      have h4R : ((4 ^ (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) * (matchingCoverNumberNat k : ℝ) := by
        exact_mod_cast h4pow
      have hk_sub : k - 1 = 9 := by omega
      have hkR' : (k : ℝ) = 10 := by exact_mod_cast hk
      rw [hk_sub, hkR'] at h4R
      push_cast at h4R
      linarith
    have hC_pos : (0 : ℝ) < (matchingCoverNumberNat k : ℝ) :=
      Nat.cast_pos.mpr (matchingCoverNumberNat_pos (by omega))
    have hlog10 : Real.log (10 : ℝ) < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      linarith
    have hinv_le : (matchingCoverNumberNat k : ℝ)⁻¹ ≤ 10 / (4 ^ 9 : ℝ) := by
      rw [inv_le_comm₀ hC_pos (by norm_num)]
      simpa [inv_div] using hC_lb
    have hg_lb : (((k - 2 : ℕ) : ℝ) * ((k - 2)! : ℝ) *
        (((k - 1 : ℕ) : ℝ) * ((k - 1)! : ℝ)) ^ (n - 1)) ≤ (g.card : ℝ) := by
      have hnat : (k - 2) * (k - 2)! * ((k - 1) * (k - 1)!) ^ (n - 1) ≤ g.card :=
        hPairs_card.trans hPairs_le_g
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hkR : (k : ℝ) = 10 := by exact_mod_cast hk
    have hRHS_lt : ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
        (2 * (k : ℝ) * Real.log k) <
        ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3) := by
      have hA : (0 : ℝ) < ((k - 1)! * (k !) ^ (n - 1) : ℝ) := by positivity
      have hB : (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) <
          (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3) := by
        have h1 : (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) ≤
            (10 / (4 ^ 9 : ℝ)) * (2 * (k : ℝ) * Real.log k) :=
          mul_le_mul_of_nonneg_right hinv_le (by
            have : (0 : ℝ) < Real.log (k : ℝ) := by rw [hkR]; exact Real.log_pos (by norm_num)
            positivity)
        have h2 : (10 / (4 ^ 9 : ℝ)) * (2 * (k : ℝ) * Real.log k) <
            (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3) := by
          apply mul_lt_mul_of_pos_left _ (by norm_num)
          rw [hkR]; linarith
        exact h1.trans_lt h2
      calc ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
              (2 * (k : ℝ) * Real.log k)
          = ((k - 1)! * (k !) ^ (n - 1) : ℝ) *
              ((matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k)) := by ring
        _ < ((k - 1)! * (k !) ^ (n - 1) : ℝ) * ((10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3)) :=
            mul_lt_mul_of_pos_left hB hA
        _ = ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3) := by ring
    have hnum : ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3) <
        (((k - 2 : ℕ) : ℝ) * ((k - 2)! : ℝ) *
          (((k - 1 : ℕ) : ℝ) * ((k - 1)! : ℝ)) ^ (n - 1)) := by
      have hfac1 : ((k - 1)! : ℝ) = 9 * ((k - 2)! : ℝ) := by
        have : (k - 1)! = 9 * (k - 2)! := by rw [hk]; exact Nat.factorial_succ 8
        exact_mod_cast this
      have hfac2 : (k ! : ℝ) = 10 * ((k - 1)! : ℝ) := by
        have : k ! = 10 * (k - 1)! := by rw [hk]; exact Nat.factorial_succ 9
        exact_mod_cast this
      have hpos : (0 : ℝ) < ((k - 2)! : ℝ) * (((k - 1)! : ℝ) ^ (n - 1)) := by positivity
      have hcore : (9 * 10 ^ 32 : ℝ) * (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3) < (8 * 9 ^ 32 : ℝ) := by
        norm_num
      have hn1_eq : n - 1 = 32 := by omega
      have hk2R : ((k - 2 : ℕ) : ℝ) = 8 := by rw [hk]; norm_num
      have hk1R : ((k - 1 : ℕ) : ℝ) = 9 := by rw [hk]; norm_num
      calc ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3)
          = (((k - 2)! : ℝ) * (((k - 1)! : ℝ) ^ (n - 1))) *
              ((9 * 10 ^ 32 : ℝ) * (10 / (4 ^ 9 : ℝ)) * (2 * 10 * 3)) := by
            rw [hfac2, mul_pow, hfac1, hn1_eq]; ring
        _ < (((k - 2)! : ℝ) * (((k - 1)! : ℝ) ^ (n - 1))) * (8 * 9 ^ 32 : ℝ) :=
            mul_lt_mul_of_pos_left hcore hpos
        _ = (((k - 2 : ℕ) : ℝ) * ((k - 2)! : ℝ) *
              (((k - 1 : ℕ) : ℝ) * ((k - 1)! : ℝ)) ^ (n - 1)) := by
            rw [hk2R, hk1R, hn1_eq, mul_pow]; ring
    exact hRHS_lt.trans (hnum.trans_le hg_lb)

/-- Counterexample showing that the literal support-balanced condition
`|(sup(g) ∩ X̄)|, |(sup(h) ∩ X̄)| ≤ (2/3)|X̄|` in Claim 5.2 (`lem:dtsp_rect_bound`, `tsp.tex:49–54`)
does NOT imply the claimed size bound: at `k = 10`, `n = 33` (`n ≥ 3k + 3`), setting `h = {0}`
and `g` to all Hamiltonian cycles avoiding `X̄ = {((i, 0), ((i + 1) % n, 0))}` gives
`|(sup(g) ∩ X̄)| = |(sup(h) ∩ X̄)| = 0 ≤ (2/3)|X̄|` while `|g · h|` strictly exceeds
`(k - 1)! * (k!)^{n-1} * C_k⁻¹ * (2 * k * ln k)`. -/
theorem literal_dtsp_rect_bound_false :
    let k := 10
    let n := 33
    let Xbar : Finset (DTSPVertex n k × DTSPVertex n k) :=
      Finset.univ.image fun i : Fin n =>
        ((i, (0 : Fin k)), (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, (0 : Fin k)))
    ∃ g h : TropicalPoly (DTSPVertex n k × DTSPVertex n k),
      TropicalPoly.mul g h ⊆ dtspPoly (dtspGraph n k) ∧
      (g.support ∩ Xbar).card * 3 ≤ 2 * Xbar.card ∧
      (h.support ∩ Xbar).card * 3 ≤ 2 * Xbar.card ∧
      ((k - 1)! * (k !) ^ (n - 1) : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
        (2 * (k : ℝ) * Real.log k) < ((TropicalPoly.mul g h).card : ℝ) :=
  literal_dtsp_rect_bound_false_aux rfl rfl

end Papers.arxiv_2512_23121
