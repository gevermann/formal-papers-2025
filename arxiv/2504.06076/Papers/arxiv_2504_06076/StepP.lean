module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.StepPR

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One-Step High-Probability Bound for $\mathcal{P}_{i+1}$

This module formalizes, in Lean with standard axioms, the Section 7.2 one-step conditional
high-probability bound on $\neg \mathcal{P}_{i+1}$ (`¬ eventP`) by combining the $T_{i+1}$ and
$R_{i+1}$ bounds from `StepPR.lean` with the $S_{i+1}$ decomposition and concentration bound for
Dhruv Mubayi and Nicholas Spanier, *"$K_4^-$-free triple systems without large stars in the
complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Section 7.2 (`¬ eventP` step and trajectory conditional bounds)**:
  `stepCoin_not_eventP_le_rpow`, `cond_real_not_eventP_le_rpow`.

## Source correspondence

- Section 7.2, `S_{i+1}(x, uv)` (`main.tex` lines 798–946) and union bound (`main.tex`
  lines 725–947): `stepCoin_not_eventP_le_rpow`, `cond_real_not_eventP_le_rpow`.

## Formalization Notes

None affecting `eventP` truth:
- In `main.tex` line 844 (Subcase 1b), $z \in U_i(x, u, v, w_3)$ assumed $xuv \in O_i$ whereas
  $\mathcal{P}_i$ quantifies over all triples $(x, u, v)$; the unrooted pair-codegree event
  `eventPPair` bounds all distinct-pair intersections uniformly without requiring $xuv \in O_i$.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076
/-! ### 1. Section 7.2: Decomposition, Intersection Bound, and Uniform Concentration for `setS` -/

section BoundSetS

private noncomputable def survSetS1 {N : ℕ} (st : NibbleState N) (x u v : Fin N)
    (z : StepCoin st) : ℝ :=
  (#((setSHat st x u v).filter fun f ↦
    f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) : ℝ)

private noncomputable def newSetS2 {N : ℕ} (st : NibbleState N) (x u v : Fin N)
    (z : StepCoin st) : ℝ :=
  (#((setR st x u v).filter fun w ↦
    tripleEdge x u w ∈ gammaFromCoin st z ∨ tripleEdge x v w ∈ gammaFromCoin st z) : ℝ)

private noncomputable def newSetS2Side {N : ℕ} (st : NibbleState N) (x u v a : Fin N)
    (z : StepCoin st) : ℝ :=
  (#((setR st x u v).filter fun w ↦ tripleEdge x a w ∈ gammaFromCoin st z) : ℝ)

private lemma newSetS2_le_add_sides {N : ℕ} (st : NibbleState N) (x u v : Fin N)
    (z : StepCoin st) :
    newSetS2 st x u v z ≤ newSetS2Side st x u v u z + newSetS2Side st x u v v z := by
  dsimp only [newSetS2, newSetS2Side]
  have hsub : (setR st x u v).filter (fun w ↦
        tripleEdge x u w ∈ gammaFromCoin st z ∨ tripleEdge x v w ∈ gammaFromCoin st z) ⊆
      ((setR st x u v).filter fun w ↦ tripleEdge x u w ∈ gammaFromCoin st z) ∪
      ((setR st x u v).filter fun w ↦ tripleEdge x v w ∈ gammaFromCoin st z) := fun w hw ↦ by
    rcases mem_filter.mp hw with ⟨hwR, hu | hv⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hwR, hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hwR, hv⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

private lemma card_setS_coinToNextState_le {N : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (z : StepCoin st) (x u v : Fin N) :
    (#(setS (coinToNextState st z) x u v) : ℝ) ≤ survSetS1 st x u v z + newSetS2 st x u v z := by
  classical
  set st' := coinToNextState st z
  have hst' : IsValidState N st' := isValidState_coinToNextState hst z
  have hpart : setS st' x u v ⊆
      (setS st' x u v ∩ setS st x u v) ∪ (setS st' x u v \ setS st x u v) := fun w hw ↦
    if h : w ∈ setS st x u v then mem_union_left _ (mem_inter.mpr ⟨hw, h⟩)
    else mem_union_right _ (mem_sdiff.mpr ⟨hw, h⟩)
  let φ : Fin N → Finset (Fin N) := fun w ↦
    if tripleEdge x u w ∈ st.openEdges then tripleEdge x u w else tripleEdge x v w
  have hmaps1 : ∀ w ∈ setS st' x u v ∩ setS st x u v,
      φ w ∈ (setSHat st x u v).filter fun f ↦
        f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z := by
    intro w hw
    rcases mem_inter.mp hw with ⟨hw_next, hw_old⟩
    rcases mem_setS_iff.mp hw_old with ⟨hw_not, ⟨huO, hvP⟩ | ⟨huP, hvO⟩⟩
    · have hvP' : tripleEdge x v w ∈ st'.picked := by
        dsimp [st']; rw [coinToNextState_picked]; exact mem_union_left _ hvP
      have hv_notO' : tripleEdge x v w ∉ st'.openEdges :=
        disjoint_left.mp hst'.disjoint_picked_openEdges hvP'
      have huO' : tripleEdge x u w ∈ st'.openEdges := by
        rcases (mem_setS_iff.mp hw_next).2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2 hv_notO'
      dsimp [st'] at huO'; rw [coinToNextState_openEdges, mem_sdiff] at huO'
      dsimp [φ]; rw [ite_eq_left huO]
      refine mem_filter.mpr ⟨mem_setSHat_iff.mpr ⟨w, hw_old, Or.inl rfl, huO⟩, fun hmem ↦ huO'.2 ?_⟩
      rcases mem_union.mp hmem with h1 | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
      · exact mem_union_right _ h2
    · have hu_notO : tripleEdge x u w ∉ st.openEdges :=
        disjoint_left.mp hst.disjoint_picked_openEdges huP
      have huP' : tripleEdge x u w ∈ st'.picked := by
        dsimp [st']; rw [coinToNextState_picked]; exact mem_union_left _ huP
      have hu_notO' : tripleEdge x u w ∉ st'.openEdges :=
        disjoint_left.mp hst'.disjoint_picked_openEdges huP'
      have hvO' : tripleEdge x v w ∈ st'.openEdges := by
        rcases (mem_setS_iff.mp hw_next).2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hu_notO'
        · exact h2
      dsimp [st'] at hvO'; rw [coinToNextState_openEdges, mem_sdiff] at hvO'
      dsimp [φ]; rw [ite_eq_right hu_notO]
      refine mem_filter.mpr ⟨mem_setSHat_iff.mpr ⟨w, hw_old, Or.inr rfl, hvO⟩, fun hmem ↦ hvO'.2 ?_⟩
      rcases mem_union.mp hmem with h1 | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
      · exact mem_union_right _ h2
  have hinj1 : Set.InjOn φ ↑(setS st' x u v ∩ setS st x u v) := by
    intro w₁ hw₁ w₂ _ hEq
    have hw₁_mem : w₁ ∈ φ w₁ := by dsimp [φ]; split_ifs <;> simp [tripleEdge_def]
    have hw₁_sub : w₁ ∈ ({x, u, v, w₂} : Finset (Fin N)) := by
      rw [hEq] at hw₁_mem; dsimp [φ] at hw₁_mem
      split_ifs at hw₁_mem <;> (rcases mem_tripleEdge_iff.mp hw₁_mem with rfl | rfl | rfl <;> simp)
    have hnot := (mem_setS_iff.mp (mem_inter.mp (mem_coe.mp hw₁)).2).1
    simp only [mem_insert, mem_singleton, not_or] at hnot hw₁_sub
    rcases hw₁_sub with rfl | rfl | rfl | hw_eq
    exacts [absurd rfl hnot.2.2, absurd rfl hnot.1, absurd rfl hnot.2.1, hw_eq]
  have hsub2 : setS st' x u v \ setS st x u v ⊆
      (setR st x u v).filter fun w ↦
        tripleEdge x u w ∈ gammaFromCoin st z ∨ tripleEdge x v w ∈ gammaFromCoin st z := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hw_next, hw_not_old⟩
    rcases mem_setS_iff.mp hw_next with ⟨hw_not, ⟨huO', hvP'⟩ | ⟨huP', hvO'⟩⟩
    · dsimp [st'] at huO' hvP'
      rw [coinToNextState_openEdges, mem_sdiff] at huO'
      rw [coinToNextState_picked, mem_union] at hvP'
      rcases hvP' with hvP | hvG
      · exact absurd (mem_setS_iff.mpr ⟨hw_not, Or.inl ⟨huO'.1, hvP⟩⟩) hw_not_old
      · exact mem_filter.mpr
          ⟨mem_setR_iff.mpr ⟨hw_not, huO'.1, gammaFromCoin_subset st z hvG⟩, Or.inr hvG⟩
    · dsimp [st'] at huP' hvO'
      rw [coinToNextState_picked, mem_union] at huP'
      rw [coinToNextState_openEdges, mem_sdiff] at hvO'
      rcases huP' with huP | huG
      · exact absurd (mem_setS_iff.mpr ⟨hw_not, Or.inr ⟨huP, hvO'.1⟩⟩) hw_not_old
      · exact mem_filter.mpr
          ⟨mem_setR_iff.mpr ⟨hw_not, gammaFromCoin_subset st z huG, hvO'.1⟩, Or.inl huG⟩
  have hnat : #(setS st' x u v) ≤
      #((setSHat st x u v).filter fun f ↦
          f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) +
      #((setR st x u v).filter fun w ↦
          tripleEdge x u w ∈ gammaFromCoin st z ∨ tripleEdge x v w ∈ gammaFromCoin st z) :=
    ((card_le_card hpart).trans (card_union_le _ _)).trans
      (Nat.add_le_add (card_le_card_of_injOn φ hmaps1 hinj1) (card_le_card hsub2))
  dsimp only [survSetS1, newSetS2]
  exact_mod_cast hnat

private lemma setS_comm23 {N : ℕ} (st : NibbleState N) (x u v : Fin N) :
    setS st x u v = setS st x v u := by
  ext w; simp only [mem_setS_iff, mem_insert, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ?_, Or.symm (h2.imp And.symm And.symm)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ?_, Or.symm (h2.imp And.symm And.symm)⟩⟩
  · rcases h with rfl | rfl | rfl <;> simp
  · rcases h with rfl | rfl | rfl <;> simp

private lemma setSHat_comm23 {N : ℕ} (st : NibbleState N) (x u v : Fin N) :
    setSHat st x u v = setSHat st x v u := by
  ext f; simp only [mem_setSHat_iff, setS_comm23 st x u v, or_comm]

private lemma card_sHat_inter_setSHat_of_pair_subset {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hPPair : eventPPair N i st)
    {x u v : Fin N} (hc : #(tripleEdge x u v) = 3)
    {e : Finset (Fin N)} (he : e ∈ st.openEdges) (he_ne : e ≠ tripleEdge x u v)
    (hxu_sub : ({x, u} : Finset (Fin N)) ⊆ e) :
    (#(sHat st.picked st.openEdges e ∩ setSHat st x u v) : ℝ) ≤
      4 + 4 * (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
  classical
  rcases card_tripleEdge_eq_three_iff.mp hc with ⟨hxu, hxv, huv⟩
  have he3 : #e = 3 := mem_allTriples_iff.mp (hst.openEdges_subset he)
  obtain ⟨w₃, hw₃_e, hw₃_not_xu⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := {x, u}) (t := e)
      (by rw [card_pair hxu, he3]; omega)
  have hw₃x : w₃ ≠ x := fun h ↦ hw₃_not_xu (h ▸ mem_insert_self x {u})
  have hw₃u : w₃ ≠ u := fun h ↦ by
    apply hw₃_not_xu
    rw [h]
    exact mem_insert_of_mem (mem_singleton_self u)
  have he_eq : e = tripleEdge x u w₃ := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · rcases mem_tripleEdge_iff.mp hy with hyx | hyu | hyw₃
      · exact hyx ▸ hxu_sub (mem_insert_self x {u})
      · exact hyu ▸ hxu_sub (mem_insert_of_mem (mem_singleton_self u))
      · exact hyw₃ ▸ hw₃_e
    · rw [he3, card_tripleEdge_eq_three_iff.mpr ⟨hxu, hw₃x.symm, hw₃u.symm⟩]
  have hw₃v : w₃ ≠ v := fun h ↦ he_ne (he_eq.trans (h ▸ rfl))
  set I_S := sHat st.picked st.openEdges e ∩ setSHat st x u v
  set P₁ := pairNeighbors st.picked x v ∩ pairNeighbors st.picked x w₃
  set P₂ := pairNeighbors st.picked x v ∩ pairNeighbors st.picked u w₃
  let φ_S : Fin N → Finset (Fin N) := fun z ↦
    if tripleEdge x u z ∈ st.openEdges then tripleEdge x u z else tripleEdge x v z
  have hsub : I_S ⊆ e.image φ_S ∪ (P₁ ∪ P₂).image (fun z ↦ tripleEdge x u z) := by
    intro f hf
    rcases mem_inter.mp hf with ⟨hf_sHat, hf_SHat⟩
    rcases mem_setSHat_iff.mp hf_SHat with ⟨z_f, hz_S, hf_or, hfO⟩
    have hf_φ : f = φ_S z_f := by
      rcases mem_setS_iff.mp hz_S with ⟨_, ⟨huO, hvP⟩ | ⟨huP, _⟩⟩
      · have hv_notO := disjoint_left.mp hst.disjoint_picked_openEdges hvP
        dsimp [φ_S]; rw [ite_eq_left huO]
        exact hf_or.resolve_right fun h ↦ hv_notO (h ▸ hfO)
      · have hu_notO := disjoint_left.mp hst.disjoint_picked_openEdges huP
        dsimp [φ_S]; rw [ite_eq_right hu_notO]
        exact hf_or.resolve_left fun h ↦ hu_notO (h ▸ hfO)
    by_cases hsub_eT : f ⊆ e ∪ tripleEdge x u v
    · refine mem_union_left _ (mem_image.mpr ⟨z_f, ?_, hf_φ.symm⟩)
      have hz_mem : z_f ∈ f := by rcases hf_or with rfl | rfl <;> simp [tripleEdge_def]
      rcases mem_union.mp (hsub_eT hz_mem) with hze | hzT
      · exact hze
      · have hz_not := (mem_setS_iff.mp hz_S).1
        rcases mem_tripleEdge_iff.mp hzT with rfl | rfl | rfl <;>
          exact absurd (by simp) hz_not
    · refine mem_union_right _ ?_
      have hz_not_T := (mem_setS_iff.mp hz_S).1
      simp only [mem_insert, mem_singleton, not_or] at hz_not_T
      rcases hz_not_T with ⟨hzu, hzv, hzx⟩
      have hz_not_e : z_f ∉ e := fun hze ↦ hsub_eT fun y hy ↦ by
        rcases hf_or with rfl | rfl <;>
          (rcases mem_tripleEdge_iff.mp hy with rfl | rfl | rfl
           · exact mem_union_right _ (by simp [tripleEdge_def])
           · exact mem_union_right _ (by simp [tripleEdge_def])
           · exact mem_union_left _ hze)
      have hzw₃ : z_f ≠ w₃ := fun h ↦ hz_not_e (h ▸ hw₃_e)
      rcases mem_sHat_iff.mp hf_sHat with ⟨_, h, hh_P, htr⟩
      obtain ⟨a, b, c, d, _, _, had, _, hbd, _, he_abc, hf_abd, hh_acd⟩ :=
        isK4MinusTriple_iff_exists_vertices.mp htr
      have hd_eq : d = z_f := by
        have hz_mem : z_f ∈ ({a, b, d} : Finset (Fin N)) := hf_abd ▸ by
          rcases hf_or with rfl | rfl <;> simp [tripleEdge_def]
        rcases mem_insert.mp hz_mem with rfl | hrest
        · exact absurd (he_abc ▸ by simp) hz_not_e
        · rcases mem_insert.mp hrest with rfl | hd
          · exact absurd (he_abc ▸ by simp) hz_not_e
          · exact (mem_singleton.mp hd).symm
      have her_ab : f.erase z_f = {a, b} := by
        rw [hf_abd, ← hd_eq]; exact erase_third_of_triple had hbd
      have hab_sub_e : ({a, b} : Finset (Fin N)) ⊆ e := fun y hy ↦ by
        rw [he_abc]; rcases mem_insert.mp hy with rfl | hb <;> [simp; simp [mem_singleton.mp hb]]
      have hf_xu : f = tripleEdge x u z_f := by
        rcases hf_or with h | h
        · exact h
        · exfalso
          have hv_ab : v ∈ ({a, b} : Finset (Fin N)) := by
            rw [← her_ab, h, tripleEdge_def, erase_third_of_triple (Ne.symm hzx) (Ne.symm hzv)]
            simp
          have hv_e := he_eq ▸ hab_sub_e hv_ab
          rcases mem_tripleEdge_iff.mp hv_e with hvx | hvu | hvw₃
          exacts [hxv hvx.symm, huv hvu.symm, hw₃v hvw₃.symm]
      have hxvz_P : tripleEdge x v z_f ∈ st.picked := by
        rcases (mem_setS_iff.mp hz_S).2 with ⟨_, hvP⟩ | ⟨huP, _⟩
        · exact hvP
        · exact absurd (hf_xu ▸ hfO) (disjoint_left.mp hst.disjoint_picked_openEdges huP)
      have hab_xu : ({a, b} : Finset (Fin N)) = {x, u} := by
        rw [← her_ab, hf_xu, tripleEdge_def]
        exact erase_third_of_triple (Ne.symm hzx) (Ne.symm hzu)
      have hc_eq : c = w₃ := by
        have hw_mem : w₃ ∈ ({a, b, c} : Finset (Fin N)) :=
          he_abc ▸ he_eq ▸ by simp [tripleEdge_def]
        have hw_or : w₃ ∈ ({a, b} : Finset (Fin N)) ∨ w₃ = c := by simpa [or_assoc] using hw_mem
        rw [hab_xu] at hw_or
        rcases hw_or with hxu' | hwc
        · exact absurd hxu' hw₃_not_xu
        · exact hwc.symm
      have ha_xu : a = x ∨ a = u := by
        simpa using (hab_xu ▸ mem_insert_self a {b} : a ∈ ({x, u} : Finset (Fin N)))
      have hz_pn_xv : z_f ∈ pairNeighbors st.picked x v :=
        mem_pairNeighbors_iff.mpr ⟨hxv, hzx, hzv, by simpa [tripleEdge_def] using hxvz_P⟩
      refine mem_image.mpr ⟨z_f, ?_, hf_xu.symm⟩
      rcases ha_xu with rfl | rfl
      · exact mem_union_left _ (mem_inter.mpr ⟨hz_pn_xv,
          mem_pairNeighbors_iff.mpr ⟨hw₃x.symm, hzx, hzw₃,
            by rw [← hc_eq, ← hd_eq, ← hh_acd]; exact hh_P⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hz_pn_xv,
          mem_pairNeighbors_iff.mpr ⟨hw₃u.symm, hzu, hzw₃,
            by rw [← hc_eq, ← hd_eq, ← hh_acd]; exact hh_P⟩⟩)
  have hP1_le : (#P₁ : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
    refine hPPair x v x w₃ hxv hw₃x.symm fun heq ↦ ?_
    have hv_mem : v ∈ ({x, w₃} : Finset (Fin N)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self v)
    rcases mem_insert.mp hv_mem with hvx | hvw₃
    exacts [hxv hvx.symm, hw₃v (mem_singleton.mp hvw₃).symm]
  have hP2_le : (#P₂ : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
    refine hPPair x v u w₃ hxv hw₃u.symm fun heq ↦ ?_
    have hu_mem : u ∈ ({x, v} : Finset (Fin N)) := heq.symm ▸ mem_insert_self u {w₃}
    rcases mem_insert.mp hu_mem with hux | huv'
    exacts [hxu hux.symm, huv (mem_singleton.mp huv')]
  have hnat : #I_S ≤ 3 + (#P₁ + #P₂) := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : #(e.image φ_S) ≤ 3 := card_image_le.trans_eq he3
    have h3 : #((P₁ ∪ P₂).image (tripleEdge x u)) ≤ #P₁ + #P₂ :=
      card_image_le.trans (card_union_le P₁ P₂)
    exact h1.trans (Nat.add_le_add h2 h3)
  have hreal : (#I_S : ℝ) ≤ 3 + ((#P₁ : ℝ) + (#P₂ : ℝ)) := by exact_mod_cast hnat
  have hlog_nn : 0 ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp
    · exact mul_nonneg (Nat.cast_nonneg i)
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN_pos)) 9)
  linarith

private lemma card_sHat_inter_setSHat_le {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hPPair : eventPPair N i st)
    {x u v : Fin N} (hc : #(tripleEdge x u v) = 3)
    {e : Finset (Fin N)} (he : e ∈ st.openEdges) (he_ne : e ≠ tripleEdge x u v) :
    (#(sHat st.picked st.openEdges e ∩ setSHat st x u v) : ℝ) ≤
      4 + 4 * (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
  classical
  by_cases hxu_sub : ({x, u} : Finset (Fin N)) ⊆ e
  · exact card_sHat_inter_setSHat_of_pair_subset hst hPPair hc he he_ne hxu_sub
  · by_cases hxv_sub : ({x, v} : Finset (Fin N)) ⊆ e
    · rw [setSHat_comm23 st x u v]
      have hc' : #(tripleEdge x v u) = 3 := by rwa [tripleEdge_comm23]
      have he_ne' : e ≠ tripleEdge x v u := by rwa [tripleEdge_comm23]
      exact card_sHat_inter_setSHat_of_pair_subset hst hPPair hc' he he_ne' hxv_sub
    · let φ_S : Fin N → Finset (Fin N) := fun z ↦
        if tripleEdge x u z ∈ st.openEdges then tripleEdge x u z else tripleEdge x v z
      have hsub_img : sHat st.picked st.openEdges e ∩ setSHat st x u v ⊆ e.image φ_S := by
        intro f hf
        rcases mem_inter.mp hf with ⟨hf_sHat, hf_SHat⟩
        rcases mem_setSHat_iff.mp hf_SHat with ⟨z_f, hz_S, hf_or, hfO⟩
        have hf_φ : f = φ_S z_f := by
          rcases mem_setS_iff.mp hz_S with ⟨_, ⟨huO, hvP⟩ | ⟨huP, _⟩⟩
          · dsimp [φ_S]; rw [ite_eq_left huO]
            exact hf_or.resolve_right fun h ↦
              disjoint_left.mp hst.disjoint_picked_openEdges hvP (h ▸ hfO)
          · have hu_notO := disjoint_left.mp hst.disjoint_picked_openEdges huP
            dsimp [φ_S]; rw [ite_eq_right hu_notO]
            exact hf_or.resolve_left fun h ↦ hu_notO (h ▸ hfO)
        refine mem_image.mpr ⟨z_f, ?_, hf_φ.symm⟩
        by_contra hz_not_e
        have hz_not_T := (mem_setS_iff.mp hz_S).1
        simp only [mem_insert, mem_singleton, not_or] at hz_not_T
        rcases mem_sHat_iff.mp hf_sHat with ⟨_, _, _, htr⟩
        obtain ⟨a, b, _, d, _, _, had, _, hbd, _, he_abc, hf_abd, _⟩ :=
          isK4MinusTriple_iff_exists_vertices.mp htr
        have hd_eq : d = z_f := by
          have hz_mem : z_f ∈ ({a, b, d} : Finset (Fin N)) := hf_abd ▸ by
            rcases hf_or with rfl | rfl <;> simp [tripleEdge_def]
          rcases mem_insert.mp hz_mem with rfl | hrest
          · exact absurd (he_abc ▸ by simp) hz_not_e
          · rcases mem_insert.mp hrest with rfl | hd
            · exact absurd (he_abc ▸ by simp) hz_not_e
            · exact (mem_singleton.mp hd).symm
        have her_sub : f.erase z_f ⊆ e := by
          rw [hf_abd, ← hd_eq, erase_third_of_triple had hbd]
          intro y hy; rw [he_abc]
          rcases mem_insert.mp hy with rfl | hb <;> [simp; simp [mem_singleton.mp hb]]
        rcases hf_or with rfl | rfl
        · rw [tripleEdge_def,
            erase_third_of_triple (Ne.symm hz_not_T.2.2) (Ne.symm hz_not_T.1)] at her_sub
          exact hxu_sub her_sub
        · rw [tripleEdge_def,
            erase_third_of_triple (Ne.symm hz_not_T.2.2) (Ne.symm hz_not_T.2.1)] at her_sub
          exact hxv_sub her_sub
      have he3 : #e = 3 := mem_allTriples_iff.mp (hst.openEdges_subset he)
      have hnat : #(sHat st.picked st.openEdges e ∩ setSHat st x u v) ≤ 3 :=
        (card_le_card hsub_img).trans (card_image_le.trans_eq he3)
      have hreal : (#(sHat st.picked st.openEdges e ∩ setSHat st x u v) : ℝ) ≤ 3 := by
        exact_mod_cast hnat
      have hlog_nn : 0 ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · simp
        · exact mul_nonneg (Nat.cast_nonneg i)
            (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN_pos)) 9)
      linarith

private lemma stepCoin_setR_filter_mem_gamma_le {N i : ℕ} (hN : 3 ≤ N)
    {st : NibbleState N} {x u v : Fin N}
    (hR_le : (#(setR st x u v) : ℝ) ≤ (qTraj N i) ^ 2 * (N : ℝ))
    (a : Fin N)
    (ha_open : ∀ w ∈ setR st x u v, w ≠ x ∧ w ≠ a ∧ tripleEdge x a w ∈ st.openEdges)
    {t : ℝ} (ht : 0 ≤ t) :
    (stepCoinMeasure N i st).real
        {z | sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) + t ≤
          newSetS2Side st x u v a z} ≤
      Real.exp (-t ^ 2 / (2 * (sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) + t))) := by
  classical
  let s_R : Finset (Fin N) := setR st x u v
  let coord : Fin N → StepCoin st → ℝ := fun w z ↦
    if hw : w ∈ s_R then
      bernoulliCoord (Sum.inl ⟨tripleEdge x a w, (ha_open w hw).2.2⟩) z
    else 0
  have hcard_eq : ∀ z : StepCoin st, newSetS2Side st x u v a z = ∑ w ∈ s_R, coord w z :=
    fun z ↦ by
      dsimp only [newSetS2Side, s_R]
      rw [card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have he := (ha_open w hw).2.2
      dsimp only [coord]
      rw [dite_eq_left hw]
      simp only [bernoulliCoord_apply]
      by_cases hz : z (Sum.inl ⟨tripleEdge x a w, he⟩) = true <;>
        simp [mem_gammaFromCoin_iff, he, hz]
  let blk : Fin N → Finset (↥st.openEdges ⊕ ↥st.openEdges) := fun w ↦
    if hw : w ∈ s_R then {Sum.inl ⟨tripleEdge x a w, (ha_open w hw).2.2⟩} else ∅
  have hdisj_blk : (s_R : Set (Fin N)).PairwiseDisjoint blk := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (blk w₁) (blk w₂)
    rw [disjoint_left]
    intro j hj1 hj2
    have hw₁' : w₁ ∈ s_R := hw₁; have hw₂' : w₂ ∈ s_R := hw₂
    have hj1' : j = Sum.inl ⟨tripleEdge x a w₁, (ha_open w₁ hw₁').2.2⟩ := by
      simpa only [blk, hw₁', ↓reduceDIte, mem_singleton] using hj1
    have hj2' : j = Sum.inl ⟨tripleEdge x a w₂, (ha_open w₂ hw₂').2.2⟩ := by
      simpa only [blk, hw₂', ↓reduceDIte, mem_singleton] using hj2
    have hteq : tripleEdge x a w₁ = tripleEdge x a w₂ :=
      congrArg Subtype.val (Sum.inl.inj (hj1'.symm.trans hj2'))
    have hmem : w₁ ∈ tripleEdge x a w₂ := hteq ▸ by simp [tripleEdge_def]
    rcases mem_tripleEdge_iff.mp hmem with rfl | rfl | rfl
    exacts [(ha_open w₁ hw₁').1 rfl, (ha_open w₁ hw₁').2.1 rfl, hne rfl]
  have hindep : iIndepFun (fun (w : ↥s_R) z ↦ coord w.1 z) (stepCoinMeasure N i st) := by
    rw [stepCoinMeasure_def]
    exact iIndepFun_comp_disjoint_coords_bernoulli (stepCoinParam N i st) blk hdisj_blk coord
      fun w hw z z' hzz ↦ by
        simp only [coord, hw, ↓reduceDIte, bernoulliCoord_apply]
        rw [hzz _ (by simp [blk, hw])]
  have hmean : ∑ w : ↥s_R, (stepCoinMeasure N i st)[coord w.1] ≤
      sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
    have hpt : ∀ w : ↥s_R, (stepCoinMeasure N i st)[coord w.1] = probParam N := fun w ↦ by
      have hw : w.1 ∈ s_R := w.2
      simp only [coord, hw, ↓reduceDIte, stepCoinMeasure_def, integral_bernoulliCoord,
        coe_stepCoinParam_inl hN]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    calc
      (#s_R : ℝ) * probParam N ≤ (qTraj N i) ^ 2 * (N : ℝ) * probParam N :=
        mul_le_mul_of_nonneg_right hR_le (probParam_nonneg N)
      _ = (qTraj N i) ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * probParam N := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)]
      _ = (probParam N * Real.sqrt (N : ℝ)) * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by ring
      _ = sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
        rw [probParam_mul_sqrt (by omega)]
  have hcher := (chernoff_bernoulli_upper_of_mean_le hindep (s := Finset.univ)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun w _ ↦ Filter.Eventually.of_forall fun z ↦ by
      have hw : w.1 ∈ s_R := w.2
      simp only [coord, dite_eq_left hw]
      exact bernoulliCoord_eq_zero_or_one _ z)
    hmean ht).2
  refine (measureReal_mono fun z hz ↦ ?_).trans hcher
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [Finset.sum_coe_sort s_R fun w ↦ coord w z, ← hcard_eq z]
  exact hz

private lemma stepCoin_survSetS1_ge_add_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      ∀ {x u v : Fin N}, #(tripleEdge x u v) = 3 →
        (stepCoinMeasure N i st).real
            {z | (∫ u_z, survSetS1 st x u v u_z ∂(stepCoinMeasure N i st)) +
                4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i *
                  Real.sqrt (N : ℝ) ≤
              survSetS1 st x u v z} ≤
          Real.exp (-(4 / 91 : ℝ) * (sigmaParam N) ^ 3 * (N : ℝ) ^ (-1 / 50 : ℝ) *
            (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := pHatParam_le_qTraj hβ0
    (hβ1.trans_lt (by rw [betaZero_def]; norm_num))
  obtain ⟨N₂, hN₂⟩ := eventually_log_rpow_le_rpow
    (a := (9 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 100) 1
  refine ⟨max (max N₁ N₂) 6, fun N hN i hi st hst hP_i hPPair_i x u v hc ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN6 : 6 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let J_S : Finset (Finset (Fin N)) := setSHat st x u v
  have hJS_sub : J_S ⊆ st.openEdges := fun g hg ↦ (mem_setSHat_iff.mp hg).choose_spec.2.2
  have hJS_card : (#J_S : ℝ) ≤ 2 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) := by
    dsimp [J_S]
    rw [card_setSHat_eq_card_setS hst.disjoint_picked_openEdges x u v]
    exact (hP_i x u v hc).2.1
  let f : StepCoin st → ℝ := survSetS1 st x u v
  have hf_anti : Antitone f := fun z₁ z₂ hzz ↦ by
    dsimp only [f, survSetS1]
    obtain ⟨_, hsub_y, hsub_c1⟩ := gamma_y_closedOne_mono st hzz
    exact_mod_cast card_le_card fun g hg ↦ by
      rcases mem_filter.mp hg with ⟨hgJ, hng⟩
      exact mem_filter.mpr ⟨hgJ, fun hm ↦ hng (Finset.union_subset_union hsub_c1 hsub_y hm)⟩
  let c : (↥st.openEdges ⊕ ↥st.openEdges) → ℝ := fun α ↦ match α with
    | Sum.inl e => (#(sHat st.picked st.openEdges e.1 ∩ J_S) : ℝ)
    | Sum.inr e => if e.1 ∈ J_S then 1 else 0
  have hcoord_diff : ∀ (α : ↥st.openEdges ⊕ ↥st.openEdges) (z z' : StepCoin st),
      (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α := by
    intro α z z' hzz
    let F : StepCoin st → Finset (Finset (Fin N)) := fun w ↦
      J_S.filter fun g ↦ g ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪ yFromCoin st w
    cases α with
    | inl e =>
      have hsdiff : ∀ w w' : StepCoin st, (∀ β, β ≠ Sum.inl e → w β = w' β) →
          (#(F w \ F w') : ℝ) ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_S) : ℝ) := by
        intro w w' hww'
        refine Nat.cast_le.mpr (card_le_card fun g hg ↦ ?_)
        rcases mem_sdiff.mp hg with ⟨hg1, hg2⟩
        rcases mem_filter.mp hg1 with ⟨hgJ, hng1⟩
        have hg_in2 : g ∈ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪
            yFromCoin st w' := by
          by_contra hn; exact hg2 (mem_filter.mpr ⟨hgJ, hn⟩)
        exact mem_inter.mpr ⟨mem_sHat_of_closedOne_flip hww' (hJS_sub hgJ) hng1 hg_in2, hgJ⟩
      exact abs_card_sub_le_of_sdiff_le (F z) (F z') (hsdiff z z' hzz)
        (hsdiff z' z fun β hβ ↦ (hzz β hβ).symm)
    | inr e =>
      have hsdiff : ∀ w w' : StepCoin st, (∀ β, β ≠ Sum.inr e → w β = w' β) →
          (#(F w \ F w') : ℝ) ≤ if e.1 ∈ J_S then 1 else 0 := by
        intro w w' hww'
        have hsub_if : F w \ F w' ⊆ if e.1 ∈ J_S then {e.1} else ∅ := fun g hg ↦ by
          rcases mem_sdiff.mp hg with ⟨hg1, hg2⟩
          rcases mem_filter.mp hg1 with ⟨hgJ, hng1⟩
          have hg_in2 : g ∈ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪
              yFromCoin st w' := by
            by_contra hn; exact hg2 (mem_filter.mpr ⟨hgJ, hn⟩)
          have hg_eq := eq_of_y_flip hww' hng1 hg_in2
          rw [hg_eq] at hgJ ⊢; simp [hgJ]
        have hcard_if : (#(if e.1 ∈ J_S then ({e.1} : Finset (Finset (Fin N))) else ∅) : ℝ) =
            if e.1 ∈ J_S then 1 else 0 := by split_ifs <;> simp
        exact hcard_if ▸ (by exact_mod_cast card_le_card hsub_if)
      exact abs_card_sub_le_of_sdiff_le (F z) (F z') (hsdiff z z' hzz)
        (hsdiff z' z fun β hβ ↦ (hzz β hβ).symm)
  set M_i : ℝ := 4 + 4 * (i : ℝ) * (Real.log (N : ℝ)) ^ 9
  have hlog9 : (Real.log (N : ℝ)) ^ 9 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    simpa [one_mul, Real.rpow_natCast] using hN₂ hN2
  have hi_le : (i : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (i : ℝ) ≤ (stepCount β N : ℝ) := by exact_mod_cast hi.le
    have h2 := stepCount_le_two_mul_rpow hβ0 (by omega : 1 ≤ N)
    have h3 : (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [betaZero_def ▸ hβ1])
    linarith
  have hMi_le : M_i ≤ 12 * (N : ℝ) ^ (1 / 50 : ℝ) := by
    have hN01 : 1 ≤ (N : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
    have hprod : (i : ℝ) * (Real.log (N : ℝ)) ^ 9 ≤ 2 * (N : ℝ) ^ (1 / 50 : ℝ) := by
      have hm := mul_le_mul hi_le hlog9 (pow_nonneg (Real.log_nonneg hN_ge1) 9) (by positivity)
      exact hm.trans_eq (by rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num)
    dsimp [M_i]; linarith
  let lam : ℝ :=
    182 * (N : ℝ) ^ (1 / 50 : ℝ) * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * Real.sqrt (N : ℝ)
  have hlam_bound : ∑ α : ↥st.openEdges ⊕ ↥st.openEdges,
      c α ^ 2 * (stepCoinParam N i st α : ℝ) ≤ lam := by
    rw [Fintype.sum_sum_type]
    set B₀ : ℝ := 36 * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * (N : ℝ)
    have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hsum_inl : ∑ e : ↥st.openEdges,
          c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
        (36 + 12 * M_i) * sigmaParam N * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
          Real.sqrt (N : ℝ) := by
      have hpt : ∀ e : ↥st.openEdges,
          c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
            ((if e.1 = tripleEdge x u v then B₀ else 0) +
              M_i * (#(sHat st.picked st.openEdges e.1 ∩ J_S) : ℝ)) * probParam N := fun e ↦ by
        rw [coe_stepCoinParam_inl hN3]
        refine mul_le_mul_of_nonneg_right ?_ (probParam_nonneg N)
        by_cases he_eq : e.1 = tripleEdge x u v
        · rw [ite_eq_left he_eq]
          have hc_le : c (Sum.inl e) ≤ 6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) :=
            (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (card_sHat_le hst hP_i e.2)
          have hsq : c (Sum.inl e) ^ 2 ≤ B₀ :=
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hc_le 2).trans_eq
              (by dsimp [B₀]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]; ring)
          have hMi_nn : 0 ≤ M_i * (#(sHat st.picked st.openEdges e.1 ∩ J_S) : ℝ) := by
            dsimp [M_i]
            exact mul_nonneg (by positivity [Real.log_nonneg hN_ge1]) (Nat.cast_nonneg _)
          linarith
        · rw [ite_eq_right he_eq, zero_add, sq]
          exact mul_le_mul_of_nonneg_right
            (card_sHat_inter_setSHat_le hst hPPair_i hc e.2 he_eq) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum fun e _ ↦ hpt e).trans ?_
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_coe_sort st.openEdges
          (fun g ↦ if g = tripleEdge x u v then B₀ else 0),
        Finset.sum_coe_sort st.openEdges
          (fun g ↦ (#(sHat st.picked st.openEdges g ∩ J_S) : ℝ)),
        Finset.sum_ite_eq']
      have hite_le : (if tripleEdge x u v ∈ st.openEdges then B₀ else 0) ≤ B₀ := by
        split_ifs <;> linarith
      have hc0 : 0 ≤ 6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (qTraj_nonneg N i))
          (piTraj_nonneg N i)) (Real.sqrt_nonneg _)
      have hsum_sHat : (∑ g ∈ st.openEdges, (#(sHat st.picked st.openEdges g ∩ J_S) : ℝ)) ≤
          12 * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * (N : ℝ) :=
        ((sum_card_sHat_inter_le hst hP_i J_S).trans
          (mul_le_mul_of_nonneg_left hJS_card hc0)).trans_eq
          (by
            calc
              6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
                  (2 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ))
                = 12 * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
                    (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
              _ = 12 * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * (N : ℝ) := by
                  rw [Real.mul_self_sqrt hNpos.le])
      have hMi_nn : 0 ≤ M_i := by dsimp [M_i]; positivity [Real.log_nonneg hN_ge1]
      have hcomb := add_le_add hite_le (mul_le_mul_of_nonneg_left hsum_sHat hMi_nn)
      refine (mul_le_mul_of_nonneg_right hcomb (probParam_nonneg N)).trans_eq ?_
      dsimp [B₀]
      calc
        (36 * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * (N : ℝ) +
            M_i * (12 * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * (N : ℝ))) * probParam N
          = (36 + 12 * M_i) * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * (N : ℝ) *
              probParam N := by ring
        _ = (36 + 12 * M_i) * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * probParam N := by
            rw [Real.mul_self_sqrt hNpos.le]
        _ = (36 + 12 * M_i) * (probParam N * Real.sqrt (N : ℝ)) *
              (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by ring
        _ = (36 + 12 * M_i) * sigmaParam N * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
              Real.sqrt (N : ℝ) := by rw [probParam_mul_sqrt (by omega)]
    have hsum_inr : ∑ e : ↥st.openEdges,
          c (Sum.inr e) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ) ≤
        2 * (N : ℝ) ^ (1 / 50 : ℝ) * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
      refine (sum_inr_indicator_stepCoinParam_le hN3 hJS_sub (hN₁ hN1 hi.le)).trans ?_
      have h1 : (#J_S : ℝ) * qTraj N i ≤ 2 * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ) :=
        (mul_le_mul_of_nonneg_right hJS_card (qTraj_nonneg N i)).trans_eq (by ring)
      have hpi_log : 1 ≤ piTraj N i * (Real.log (N : ℝ)) ^ 2 := by
        have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
        have hσ_le := sigmaParam_le_piTraj N i
        rw [sigmaParam_def] at hσ_le
        exact (div_le_iff₀ (pow_pos hlog_pos 2)).mp hσ_le
      have hlog2_le : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
        have hlog1 : 1 ≤ Real.log (N : ℝ) := by
          have := Real.exp_one_lt_d9
          exact (Real.log_le_log (Real.exp_pos 1)
            (by linarith [show (6 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN6])).trans_eq'
              (Real.log_exp 1)
        exact (pow_le_pow_right₀ hlog1 (by omega : 2 ≤ 9)).trans
          (hlog9.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)))
      have hpi_rpow : piTraj N i ≤ (N : ℝ) ^ (1 / 50 : ℝ) * (piTraj N i) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left
          (hpi_log.trans (mul_le_mul_of_nonneg_left hlog2_le (piTraj_nonneg N i)))
          (piTraj_nonneg N i)
        linarith [show piTraj N i * (piTraj N i * (N : ℝ) ^ (1 / 50 : ℝ)) =
          (N : ℝ) ^ (1 / 50 : ℝ) * (piTraj N i) ^ 2 by ring]
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpi_rpow (by positivity : 0 ≤ 2 * (qTraj N i) ^ 2))
        (Real.sqrt_nonneg _)).trans_eq (by ring))
    have hinl_le : (36 + 12 * M_i) * sigmaParam N ≤ 180 * (N : ℝ) ^ (1 / 50 : ℝ) := by
      have hσ1 : sigmaParam N ≤ 1 := (sigmaParam_lt_one hN3).le
      have hMi_nn : 0 ≤ M_i := by dsimp [M_i]; positivity [Real.log_nonneg hN_ge1]
      have h1 : (36 + 12 * M_i) * sigmaParam N ≤ 36 + 12 * M_i :=
        mul_le_of_le_one_right (by positivity) hσ1
      have hN01 : 1 ≤ (N : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
      linarith
    have hqpi_nn : 0 ≤ (qTraj N i) ^ 2 * (piTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by positivity
    have hsum_inl' :
        ∑ e : ↥st.openEdges, c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
          180 * (N : ℝ) ^ (1 / 50 : ℝ) * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
            Real.sqrt (N : ℝ) := by
      calc
        ∑ e : ↥st.openEdges, c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ)
          ≤ (36 + 12 * M_i) * sigmaParam N * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
              Real.sqrt (N : ℝ) := hsum_inl
        _ = (36 + 12 * M_i) * sigmaParam N *
              ((qTraj N i) ^ 2 * (piTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by ring
        _ ≤ 180 * (N : ℝ) ^ (1 / 50 : ℝ) *
              ((qTraj N i) ^ 2 * (piTraj N i) ^ 2 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hinl_le hqpi_nn
        _ = 180 * (N : ℝ) ^ (1 / 50 : ℝ) * (qTraj N i) ^ 2 * (piTraj N i) ^ 2 *
              Real.sqrt (N : ℝ) := by ring
    refine (add_le_add hsum_inl' hsum_inr).trans_eq ?_
    dsimp [lam]; ring
  let t₁ : ℝ :=
    4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ)
  have ht₁_nn : 0 ≤ t₁ := by
    have := sigmaParam_nonneg N; have := qTraj_nonneg N i; have := piTraj_nonneg N i; positivity
  have hmc := measureReal_ge_add_le_of_antitone_bernoulliPiMeasure (stepCoinParam N i st)
    hf_anti hcoord_diff hlam_bound ht₁_nn
  rw [← stepCoinMeasure_def] at hmc
  refine hmc.trans (Real.exp_le_exp.mpr ?_)
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hpi_pos : 0 < piTraj N i := piTraj_pos (by omega) i
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hσ3 : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
    rw [← Real.rpow_natCast ((sigmaParam N) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hσ_pos.le]; norm_num
  have ht1_sq : t₁ ^ 2 =
      16 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (piTraj N i) ^ 2 *
        (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
    dsimp [t₁]; rw [← hσ3]; ring
  have hrpow_inv : ((N : ℝ) ^ (1 / 50 : ℝ))⁻¹ = (N : ℝ) ^ (-1 / 50 : ℝ) := by
    rw [show (-1 / 50 : ℝ) = -(1 / 50 : ℝ) by norm_num, Real.rpow_neg hNpos.le]
  have hrpow_pos : 0 < (N : ℝ) ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have heq : -t₁ ^ 2 / (2 * lam) =
      -(4 / 91 : ℝ) * (sigmaParam N) ^ 3 * (N : ℝ) ^ (-1 / 50 : ℝ) *
        (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
    dsimp [lam]
    rw [ht1_sq, ← hrpow_inv]
    field_simp [hrpow_pos.ne', hq_pos.ne', hpi_pos.ne', hsqrt_pos.ne']
    ring
  exact heq.le

private lemma stepCoin_setS_gt_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      ∀ {x u v : Fin N}, #(tripleEdge x u v) = 3 →
        (stepCoinMeasure N i st).real
            {z | 2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
              (#(setS (coinToNextState st z) x u v) : ℝ)} ≤
          Real.exp (-(4 / 91 : ℝ) * (sigmaParam N) ^ 3 * (N : ℝ) ^ (-1 / 50 : ℝ) *
              (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) +
            2 * Real.exp (-(1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 *
              Real.sqrt (N : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := prob_notMem_closedOne_union_y_sub_div_mem_Icc hβ0
    (hβ1.trans_lt (by rw [betaZero_def]; norm_num))
  obtain ⟨N₂, hN₂⟩ := stepCoin_survSetS1_ge_add_le hβ0 hβ1
  refine ⟨max (max N₁ N₂) (Nat.ceil (Real.exp 20) + 33),
    fun N hN i hi st hst hP_i hPPair_i x u v hc ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_ceil : Nat.ceil (Real.exp 20) + 33 ≤ N := (le_max_right _ _).trans hN
  have hN27 : 27 ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  rcases card_tripleEdge_eq_three_iff.mp hc with ⟨hxu, hxv, _⟩
  have hlog20 : 20 ≤ Real.log (N : ℝ) := log_ge_of_ceil_exp_le (by omega)
  have hR_le := (hP_i x u v hc).1
  have hs0_le := (hP_i x u v hc).2.1
  have hu_open : ∀ w ∈ setR st x u v, w ≠ x ∧ w ≠ u ∧ tripleEdge x u w ∈ st.openEdges := by
    intro w hw; rcases mem_setR_iff.mp hw with ⟨hw_not, huO, _⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    exact ⟨hw_not.2.2, hw_not.1, huO⟩
  have hv_open : ∀ w ∈ setR st x u v, w ≠ x ∧ w ≠ v ∧ tripleEdge x v w ∈ st.openEdges := by
    intro w hw; rcases mem_setR_iff.mp hw with ⟨hw_not, _, hvO⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    exact ⟨hw_not.2.2, hw_not.2.1, hvO⟩
  set s₀ : ℝ := (#(setS st x u v) : ℝ)
  set μ_up : ℝ := sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)
  have hμ_pos_or_zero : 0 ≤ μ_up :=
    mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (sq_nonneg _)) (Real.sqrt_nonneg _)
  by_cases hcase : s₀ ≤ (15 / 8 : ℝ) * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)
  · -- Case A: `s₀ ≤ (15/8) q_i π_i √N`, deterministic bound on `survSetS1` + Chernoff on `S^2`.
    have h6σ : 6 * sigmaParam N ≤ 1 / 64 := by
      rw [sigmaParam_def, mul_one_div]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hq_succ_ge : (63 / 64 : ℝ) * qTraj N i ≤ qTraj N (i + 1) := by
      have h6 := (qTraj_sub_succ_le_six_mul N i).2
      have hqpi := qTraj_mul_piTraj_le_one hN6 i
      have h1 : qTraj N i - qTraj N (i + 1) ≤ (6 * sigmaParam N) * qTraj N i := by
        have hm := mul_le_mul_of_nonneg_left hqpi
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sigmaParam_nonneg N))
            (qTraj_nonneg N i))
        linarith
      have h2 := mul_le_mul_of_nonneg_right h6σ (qTraj_nonneg N i)
      linarith
    have hgap : 2 * (μ_up + (1 / 32 : ℝ) * μ_up) ≤
        2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) - s₀ := by
      have hpi_nn : 0 ≤ piTraj N (i + 1) := piTraj_nonneg N (i + 1)
      have hm1 : 2 * ((63 / 64 : ℝ) * qTraj N i) * piTraj N (i + 1) ≤
          2 * qTraj N (i + 1) * piTraj N (i + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hpi_nn
      rw [piTraj_succ] at hm1
      have hσq_le_pi : sigmaParam N * qTraj N i ≤ piTraj N i :=
        (mul_le_of_le_one_right (sigmaParam_nonneg N) (qTraj_le_one N i)).trans
          (sigmaParam_le_piTraj N i)
      have hlin : (33 / 16 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 ≤
          2 * qTraj N (i + 1) * piTraj N (i + 1) - (15 / 8 : ℝ) * qTraj N i * piTraj N i := by
        have hm2 := mul_le_mul_of_nonneg_left hσq_le_pi
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 32) (qTraj_nonneg N i))
        rw [piTraj_succ]
        linarith
      have hmul_sqrt := mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg (N : ℝ))
      dsimp [μ_up]
      linarith
    set t_A : ℝ := (1 / 32 : ℝ) * μ_up
    have ht_A_nn : 0 ≤ t_A := by dsimp [t_A]; positivity
    have hsub_A : ({z : StepCoin st |
          2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
            (#(setS (coinToNextState st z) x u v) : ℝ)} : Set _) ⊆
        {z | μ_up + t_A ≤ newSetS2Side st x u v u z} ∪
        {z | μ_up + t_A ≤ newSetS2Side st x u v v z} := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      have hS1_det : survSetS1 st x u v z ≤ s₀ := by
        dsimp [survSetS1, s₀]
        rw [← card_setSHat_eq_card_setS hst.disjoint_picked_openEdges x u v]
        exact_mod_cast card_le_card (filter_subset _ _)
      have htot := (card_setS_coinToNextState_le hst z x u v).trans
        (add_le_add le_rfl (newSetS2_le_add_sides st x u v z))
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      dsimp [t_A] at hnot hgap
      linarith
    have hb_u := stepCoin_setR_filter_mem_gamma_le hN3 hR_le u hu_open ht_A_nn
    have hb_v := stepCoin_setR_filter_mem_gamma_le hN3 hR_le v hv_open ht_A_nn
    have hexp_A : Real.exp (-t_A ^ 2 / (2 * (μ_up + t_A))) ≤
        Real.exp (-(1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv_A : -t_A ^ 2 / (2 * (μ_up + t_A)) = -(1 / 2112 : ℝ) * μ_up := by
        dsimp [t_A]
        rcases hμ_pos_or_zero.eq_or_lt with h0 | hpos
        · rw [← h0]; norm_num
        · field_simp [hpos.ne']; ring
      rw [hdiv_A]
      have hσ4_le : (sigmaParam N) ^ 4 ≤ sigmaParam N := by
        have hσ1 : sigmaParam N ≤ 1 := (sigmaParam_lt_one hN3).le
        have h1 : (sigmaParam N) ^ 4 ≤ (sigmaParam N) ^ 1 :=
          pow_le_pow_of_le_one (sigmaParam_nonneg N) hσ1 (by omega)
        simpa using h1
      have hmul := mul_le_mul_of_nonneg_right hσ4_le
        (mul_nonneg (sq_nonneg (qTraj N i)) (Real.sqrt_nonneg (N : ℝ)))
      dsimp [μ_up]; linarith
    have hprob_A := (measureReal_mono hsub_A).trans
      ((measureReal_union_le _ _).trans (add_le_add (hb_u.trans hexp_A) (hb_v.trans hexp_A)))
    linarith [Real.exp_pos (-(4 / 91 : ℝ) * (sigmaParam N) ^ 3 * (N : ℝ) ^ (-1 / 50 : ℝ) *
      (qTraj N i) ^ 2 * Real.sqrt (N : ℝ))]
  · -- Case B: `(15/8) q_i π_i √N < s₀`, expectation decay on `survSetS1` + concentration on both.
    push Not at hcase
    have hexp_S1 : ∫ z, survSetS1 st x u v z ∂(stepCoinMeasure N i st) ≤
        2 * qTraj N (i + 1) * piTraj N i * Real.sqrt (N : ℝ) -
          (75 / 8 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i *
            Real.sqrt (N : ℝ) := by
      have hf_sum : ∀ z : StepCoin st, survSetS1 st x u v z =
          ∑ g ∈ setSHat st x u v,
            if g ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
            then (1 : ℝ) else 0 := fun z ↦ by
        dsimp [survSetS1]; rw [card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      simp_rw [hf_sum]
      rw [integral_finsetSum (setSHat st x u v) fun _ _ ↦ Integrable.of_finite]
      have hterm_g : ∀ g ∈ setSHat st x u v,
          (∫ z, (if g ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
              then (1 : ℝ) else 0) ∂(stepCoinMeasure N i st)) ≤
            qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
        intro g hg
        rw [integral_ite_one_zero_eq_measureReal]
        linarith [(hN₁ hN1 hi.le hst hP_i (mem_setSHat_iff.mp hg).choose_spec.2.2).2]
      have hsum_le : (∑ g ∈ setSHat st x u v,
            ∫ z, (if g ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
                then (1 : ℝ) else 0) ∂(stepCoinMeasure N i st)) ≤
          s₀ * (qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
        refine (Finset.sum_le_sum hterm_g).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul,
          card_setSHat_eq_card_setS hst.disjoint_picked_openEdges x u v]
      have hqi_pos : 0 < qTraj N i := qTraj_pos N i
      have hp1 : s₀ * (qTraj N (i + 1) / qTraj N i) ≤
          2 * qTraj N (i + 1) * piTraj N i * Real.sqrt (N : ℝ) :=
        (mul_le_mul_of_nonneg_right hs0_le (div_nonneg (qTraj_nonneg N _) hqi_pos.le)).trans_eq
          (by field_simp [hqi_pos.ne'])
      have hp2 : (75 / 8 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i *
            Real.sqrt (N : ℝ) ≤
          s₀ * (5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
        have hnn : 0 ≤ 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
          have := sigmaParam_nonneg N; positivity
        exact (mul_le_mul_of_nonneg_right hcase.le hnn).trans_eq' (by ring)
      linarith
    have hdrift : 2 * qTraj N (i + 1) * piTraj N i * Real.sqrt (N : ℝ) + 2 * μ_up ≤
        2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) +
          (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ) := by
      have hid : 2 * qTraj N (i + 1) * piTraj N i * Real.sqrt (N : ℝ) + 2 * μ_up =
          2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) +
            2 * sigmaParam N * qTraj N i * (qTraj N i - qTraj N (i + 1)) * Real.sqrt (N : ℝ) := by
        dsimp [μ_up]; rw [piTraj_succ]; ring
      rw [hid]
      have hdiff : qTraj N i - qTraj N (i + 1) ≤ 6 * sigmaParam N * qTraj N i * piTraj N i := by
        have h6 := (qTraj_sub_succ_le_six_mul N i).2
        have hq2_le : (qTraj N i) ^ 2 ≤ qTraj N i := by
          simpa [sq] using mul_le_of_le_one_right (qTraj_nonneg N i) (qTraj_le_one N i)
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq2_le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sigmaParam_nonneg N)))
          (piTraj_nonneg N i)
        linarith
      have h12_sqrt : 12 * Real.sqrt (sigmaParam N) ≤ 1 := by
        rw [sqrt_sigmaParam (by omega), mul_one_div]
        exact (div_le_one (by linarith)).mpr (by linarith)
      have h12_σ2 : 12 * (sigmaParam N) ^ 2 ≤ (sigmaParam N) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_sigmaParam (by omega)]
        have hself := Real.mul_self_sqrt (sigmaParam_nonneg N)
        have hrew : 12 * (sigmaParam N) ^ 2 =
            (12 * Real.sqrt (sigmaParam N)) * (sigmaParam N * Real.sqrt (sigmaParam N)) := by
          calc
            12 * (sigmaParam N) ^ 2
              = 12 * sigmaParam N * (Real.sqrt (sigmaParam N) * Real.sqrt (sigmaParam N)) := by
                  rw [hself]; ring
            _ = (12 * Real.sqrt (sigmaParam N)) * (sigmaParam N * Real.sqrt (sigmaParam N)) := by
                  ring
        rw [hrew]
        exact mul_le_of_le_one_left
          (mul_nonneg (sigmaParam_nonneg N) (Real.sqrt_nonneg _)) h12_sqrt
      have hterm_le : 2 * sigmaParam N * qTraj N i * (qTraj N i - qTraj N (i + 1)) *
            Real.sqrt (N : ℝ) ≤
          (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff
            (mul_nonneg (mul_nonneg zero_le_two (sigmaParam_nonneg N)) (qTraj_nonneg N i)))
          (Real.sqrt_nonneg (N : ℝ))
        have hm2 := mul_le_mul_of_nonneg_right h12_σ2
          (mul_nonneg (mul_nonneg (sq_nonneg (qTraj N i)) (piTraj_nonneg N i))
            (Real.sqrt_nonneg (N : ℝ)))
        linarith [show 2 * sigmaParam N * qTraj N i *
              (6 * sigmaParam N * qTraj N i * piTraj N i) * Real.sqrt (N : ℝ) =
            12 * (sigmaParam N) ^ 2 *
              ((qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ)) by ring,
          show (sigmaParam N) ^ (3 / 2 : ℝ) *
              ((qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ)) =
            (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ) by
            ring]
      linarith
    set t₁ : ℝ :=
      4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ)
    set t₂ : ℝ :=
      2 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i * Real.sqrt (N : ℝ)
    have ht₂_nn : 0 ≤ t₂ := by
      dsimp [t₂]; have := sigmaParam_nonneg N; have := piTraj_nonneg N i; positivity
    have hslack_nn : 0 ≤ (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i *
        Real.sqrt (N : ℝ) := by
      have := sigmaParam_nonneg N; have := piTraj_nonneg N i; positivity
    have hsub_B : ({z : StepCoin st |
          2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
            (#(setS (coinToNextState st z) x u v) : ℝ)} : Set _) ⊆
        {z | (∫ u_z, survSetS1 st x u v u_z ∂(stepCoinMeasure N i st)) + t₁ ≤
            survSetS1 st x u v z} ∪
        ({z | μ_up + t₂ ≤ newSetS2Side st x u v u z} ∪
         {z | μ_up + t₂ ≤ newSetS2Side st x u v v z}) := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      have htot := (card_setS_coinToNextState_le hst z x u v).trans
        (add_le_add le_rfl (newSetS2_le_add_sides st x u v z))
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      dsimp [t₁, t₂] at hnot
      linarith [hexp_S1, hdrift, hslack_nn, hnot.1, hnot.2.1, hnot.2.2]
    have hb_S1 := hN₂ hN2 hi hst hP_i hPPair_i hc
    have hb_u := stepCoin_setR_filter_mem_gamma_le hN3 hR_le u hu_open ht₂_nn
    have hb_v := stepCoin_setR_filter_mem_gamma_le hN3 hR_le v hv_open ht₂_nn
    have hexp_B : Real.exp (-t₂ ^ 2 / (2 * (μ_up + t₂))) ≤
        Real.exp (-(1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have ht2_le : t₂ ≤ 2 * μ_up := by
        have hsqrt_pi := sqrt_sigmaParam_mul_piTraj_le_one (hβ1.trans betaZero_lt_one.le)
          hN27 hi.le
        dsimp [t₂, μ_up]
        rw [rpow_three_halves_sigmaParam (by omega)]
        have hm := mul_le_mul_of_nonneg_right hsqrt_pi
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sigmaParam_nonneg N))
            (sq_nonneg (qTraj N i))) (Real.sqrt_nonneg (N : ℝ)))
        linarith [show (Real.sqrt (sigmaParam N) * piTraj N i) *
              (2 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) =
            2 * (sigmaParam N * Real.sqrt (sigmaParam N)) * (qTraj N i) ^ 2 * piTraj N i *
              Real.sqrt (N : ℝ) by ring]
      rcases (qTraj_pos N i) with hq_pos
      have hNpos : 0 < (N : ℝ) := by positivity
      have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
      have hμ_pos : 0 < μ_up := by dsimp [μ_up]; positivity
      have hdiv_le : t₂ ^ 2 / (6 * μ_up) ≤ t₂ ^ 2 / (2 * (μ_up + t₂)) :=
        div_le_div_of_nonneg_left (sq_nonneg t₂) (by positivity) (by linarith)
      have hσ3 : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
        rw [← Real.rpow_natCast ((sigmaParam N) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hσ_pos.le]
        norm_num
      have hsimp : t₂ ^ 2 / (6 * μ_up) =
          (2 / 3 : ℝ) * (sigmaParam N) ^ 2 * (piTraj N i) ^ 2 * (qTraj N i) ^ 2 *
            Real.sqrt (N : ℝ) := by
        dsimp [t₂, μ_up]
        have ht2_sq : (2 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * piTraj N i *
              Real.sqrt (N : ℝ)) ^ 2 =
            4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (piTraj N i) ^ 2 *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [← hσ3]; ring
        have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        rw [ht2_sq]
        field_simp [hσ_pos.ne', hq_pos.ne', hsqrt_ne]
        ring
      have hpi2_ge : (sigmaParam N) ^ 2 ≤ (piTraj N i) ^ 2 :=
        pow_le_pow_left₀ hσ_pos.le (sigmaParam_le_piTraj N i) 2
      have hlow : (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) ≤
          (2 / 3 : ℝ) * (sigmaParam N) ^ 2 * (piTraj N i) ^ 2 * (qTraj N i) ^ 2 *
            Real.sqrt (N : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpi2_ge (by positivity : 0 ≤ (2 / 3 : ℝ) * (sigmaParam N) ^ 2))
          (mul_nonneg (sq_nonneg (qTraj N i)) (Real.sqrt_nonneg (N : ℝ)))
        have hnn : 0 ≤ (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by positivity
        linarith [show (2 / 3 : ℝ) * (sigmaParam N) ^ 2 * (sigmaParam N) ^ 2 *
              ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) =
            (2 / 3 : ℝ) * ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) by ring,
          show (2 / 3 : ℝ) * (sigmaParam N) ^ 2 * (piTraj N i) ^ 2 *
              ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) =
            (2 / 3 : ℝ) * (sigmaParam N) ^ 2 * (piTraj N i) ^ 2 * (qTraj N i) ^ 2 *
              Real.sqrt (N : ℝ) by ring]
      linarith [hdiv_le, hsimp, hlow,
        show -t₂ ^ 2 / (2 * (μ_up + t₂)) = -(t₂ ^ 2 / (2 * (μ_up + t₂))) by ring]
    refine (measureReal_mono hsub_B).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add hb_S1 ((measureReal_union_le _ _).trans
      (add_le_add (hb_u.trans hexp_B) (hb_v.trans hexp_B)))).trans_eq (by ring)

end BoundSetS

/-! ### 2. Section 7.2: Union Bound and Exported Step / Conditional Theorems for `¬ eventP` -/

section BoundEventP

/-- One-step polynomial tail bound on `stepCoinMeasure N i st` for `¬ eventP N (i + 1)` given
`0 < β ≤ betaZero` and `K : ℕ` under `StepGoodState δ β n N i st`. -/
theorem stepCoin_not_eventP_le_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventP N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventPPair_le_rpow hβ1 (K + 1)
  obtain ⟨N₂, hN₂⟩ := stepCoin_setR_gt_le hβ0.le hβ1
  obtain ⟨N₃, hN₃⟩ := stepCoin_setS_gt_le hβ0.le hβ1
  obtain ⟨N₄, hN₄⟩ := qTraj_pow_mul_sqrt_ge
  obtain ⟨N₅, hN₅⟩ := eventually_log_rpow_le_rpow
    (a := (8 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 100) 2112
  obtain ⟨N₆, hN₆⟩ := eventually_exp_neg_rpow_le_rpow_neg
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3 / 25) (K + 5)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ (max N₆ 8)),
    fun N hN δ hδ n i hi st hgood ↦ ?_⟩
  have hN1 : N₁ ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hN4 : N₄ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hN5 : N₅ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN6 : N₆ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN8 : 8 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNpos : 0 < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  rcases hgood.1 with ⟨hst, _, hP_i, hPPair_i, _⟩
  have hsub : ({z : StepCoin st | ¬ eventP N (i + 1) (coinToNextState st z)} : Set _) ⊆
      {z | ¬ eventPPair N (i + 1) (coinToNextState st z)} ∪
      ⋃ t : Fin N × Fin N × Fin N,
        if #(tripleEdge t.1 t.2.1 t.2.2) = 3 then
          ({z | (qTraj N (i + 1)) ^ 2 * (N : ℝ) <
              (#(setR (coinToNextState st z) t.1 t.2.1 t.2.2) : ℝ)} ∪
           {z | 2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
              (#(setS (coinToNextState st z) t.1 t.2.1 t.2.2) : ℝ)})
        else ∅ := by
    intro z hz
    by_cases hPP_next : eventPPair N (i + 1) (coinToNextState st z)
    · refine Set.mem_union_right _ ?_
      simp only [Set.mem_ofPred_eq, eventP_def, not_forall, not_and, not_le] at hz
      rcases hz with ⟨x, u, v, hc, hbad⟩
      refine Set.mem_iUnion.mpr ⟨(x, u, v), ?_⟩
      rw [ite_eq_left hc]
      by_cases hR : (qTraj N (i + 1)) ^ 2 * (N : ℝ) <
          (#(setR (coinToNextState st z) x u v) : ℝ)
      · exact Set.mem_union_left _ hR
      · by_cases hS : 2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
            (#(setS (coinToNextState st z) x u v) : ℝ)
        · exact Set.mem_union_right _ hS
        · exfalso
          have hT_ok := card_setT_le_of_eventPPair (isValidState_coinToNextState hst z) hPP_next hc
          linarith [hbad (not_lt.mp hR) (not_lt.mp hS)]
    · exact Set.mem_union_left _ hPP_next
  have h2112_log8 : 2112 * (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    simpa [Real.rpow_natCast] using hN₅ hN5
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have := Real.exp_one_lt_d9
    exact (Real.log_le_log (Real.exp_pos 1)
      (by linarith [show (8 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN8])).trans_eq' (Real.log_exp 1)
  have hq3_sqrt : (N : ℝ) ^ (3 / 20 : ℝ) ≤ (qTraj N i) ^ 3 * Real.sqrt (N : ℝ) :=
    (hN₄ hN4 ⟨hβ0.le, hβ1⟩ hi.le (j := 3) (by decide)).1.trans
      (hN₄ hN4 ⟨hβ0.le, hβ1⟩ hi.le (j := 3) (by decide)).2
  have hq2_sqrt : (N : ℝ) ^ (3 / 20 : ℝ) ≤ (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) :=
    (hN₄ hN4 ⟨hβ0.le, hβ1⟩ hi.le (j := 2) (by decide)).1.trans
      (hN₄ hN4 ⟨hβ0.le, hβ1⟩ hi.le (j := 2) (by decide)).2
  have hinv_σ4 : (N : ℝ) ^ (-1 / 100 : ℝ) ≤ (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 := by
    rw [show (-1 / 100 : ℝ) = -(1 / 100 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hNpos _)]
    have hlog8_eq : (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (2112 * (Real.log (N : ℝ)) ^ 8) = 1 := by
      rw [sigmaParam_def]; field_simp [hlog_pos.ne']
    have hm := mul_le_mul_of_nonneg_left h2112_log8
      (by positivity : 0 ≤ (1 / 2112 : ℝ) * (sigmaParam N) ^ 4)
    linarith [show (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) =
      (N : ℝ) ^ (1 / 100 : ℝ) * ((1 / 2112 : ℝ) * (sigmaParam N) ^ 4) by ring]
  have hσ4_le_σ3 : (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 ≤ (4 / 91 : ℝ) * (sigmaParam N) ^ 3 := by
    have hσ1 : sigmaParam N ≤ 1 := (sigmaParam_lt_one (by omega)).le
    have hp : (sigmaParam N) ^ 4 ≤ (sigmaParam N) ^ 3 :=
      pow_le_pow_of_le_one (sigmaParam_nonneg N) hσ1 (by omega)
    have hnn : 0 ≤ (sigmaParam N) ^ 3 := pow_nonneg (sigmaParam_nonneg N) 3
    linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2112)]
  have hσ4_le_σ2 : (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 ≤ (2 / 25 : ℝ) * (sigmaParam N) ^ 2 := by
    have hσ1 : sigmaParam N ≤ 1 := (sigmaParam_lt_one (by omega)).le
    have hp : (sigmaParam N) ^ 4 ≤ (sigmaParam N) ^ 2 :=
      pow_le_pow_of_le_one (sigmaParam_nonneg N) hσ1 (by omega)
    have hnn : 0 ≤ (sigmaParam N) ^ 2 := sq_nonneg _
    linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2112)]
  have hexp_R :
      Real.exp (-(2 / 25 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 3 * Real.sqrt (N : ℝ)) ≤
      (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ)) := by
    have h1 := mul_le_mul (hinv_σ4.trans hσ4_le_σ2) hq3_sqrt
      (Real.rpow_nonneg hNpos.le _) (by positivity)
    have h2 : (N : ℝ) ^ (3 / 25 : ℝ) ≤ (N : ℝ) ^ (-1 / 100 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h3 : (N : ℝ) ^ (3 / 25 : ℝ) ≤
        (2 / 25 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 3 * Real.sqrt (N : ℝ) :=
      (h2.trans h1).trans_eq (by ring)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (hN₆ hN6)
  have hexp_S1 : Real.exp (-(4 / 91 : ℝ) * (sigmaParam N) ^ 3 * (N : ℝ) ^ (-1 / 50 : ℝ) *
        (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) ≤
      (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ)) := by
    have hσ3_nn : 0 ≤ (4 / 91 : ℝ) * (sigmaParam N) ^ 3 :=
      mul_nonneg (by norm_num) (pow_nonneg (sigmaParam_nonneg N) 3)
    have hrpow50_nn : 0 ≤ (N : ℝ) ^ (-1 / 50 : ℝ) := Real.rpow_nonneg hNpos.le _
    have h1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (hinv_σ4.trans hσ4_le_σ3) hrpow50_nn)
      hq2_sqrt (Real.rpow_nonneg hNpos.le _)
      (mul_nonneg hσ3_nn hrpow50_nn)
    have h2 : (N : ℝ) ^ (3 / 25 : ℝ) =
        (N : ℝ) ^ (-1 / 100 : ℝ) * (N : ℝ) ^ (-1 / 50 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
    have h3 : (N : ℝ) ^ (3 / 25 : ℝ) ≤
        (4 / 91 : ℝ) * (sigmaParam N) ^ 3 * (N : ℝ) ^ (-1 / 50 : ℝ) *
          (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) :=
      (h2.symm ▸ h1).trans_eq (by ring)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (hN₆ hN6)
  have hexp_S2 : Real.exp (-(1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 *
        Real.sqrt (N : ℝ)) ≤
      (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ)) := by
    have h1 := mul_le_mul hinv_σ4 hq2_sqrt (Real.rpow_nonneg hNpos.le _) (by positivity)
    have h2 : (N : ℝ) ^ (3 / 25 : ℝ) ≤ (N : ℝ) ^ (-1 / 100 : ℝ) * (N : ℝ) ^ (3 / 20 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h3 : (N : ℝ) ^ (3 / 25 : ℝ) ≤
        (1 / 2112 : ℝ) * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) :=
      (h2.trans h1).trans_eq (by ring)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (hN₆ hN6)
  have hterm_t : ∀ t : Fin N × Fin N × Fin N,
      (stepCoinMeasure N i st).real
        (if #(tripleEdge t.1 t.2.1 t.2.2) = 3 then
          ({z | (qTraj N (i + 1)) ^ 2 * (N : ℝ) <
              (#(setR (coinToNextState st z) t.1 t.2.1 t.2.2) : ℝ)} ∪
           {z | 2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
              (#(setS (coinToNextState st z) t.1 t.2.1 t.2.2) : ℝ)})
        else ∅) ≤
      4 * (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ)) := by
    rintro ⟨x, u, v⟩
    split_ifs with hc
    · refine (measureReal_union_le _ _).trans ?_
      have hbR := (hN₂ hN2 hi hst hP_i hPPair_i hc).trans hexp_R
      have hbS := (hN₃ hN3 hi hst hP_i hPPair_i hc).trans
        (add_le_add hexp_S1 (mul_le_mul_of_nonneg_left hexp_S2 zero_le_two))
      linarith
    · rw [measureReal_empty]; positivity
  have hunion_le : (stepCoinMeasure N i st).real
        (⋃ t : Fin N × Fin N × Fin N,
          if #(tripleEdge t.1 t.2.1 t.2.2) = 3 then
            ({z | (qTraj N (i + 1)) ^ 2 * (N : ℝ) <
                (#(setR (coinToNextState st z) t.1 t.2.1 t.2.2) : ℝ)} ∪
             {z | 2 * qTraj N (i + 1) * piTraj N (i + 1) * Real.sqrt (N : ℝ) <
                (#(setS (coinToNextState st z) t.1 t.2.1 t.2.2) : ℝ)})
          else ∅) ≤
      4 * (N : ℝ) ^ (-(K : ℝ) - 2) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun t _ ↦ hterm_t t).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    have hpow3 : ((N * (N * N) : ℕ) : ℝ) = (N : ℝ) ^ (3 : ℝ) := by
      push_cast; rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [hpow3, show (N : ℝ) ^ (3 : ℝ) * (4 * (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ))) =
      4 * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ))) by ring, ← Real.rpow_add hNpos]
    congr 2; push_cast; ring
  have hPP_le := hN₁ hN1 hδ hi hgood
  have h1_half : (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(K : ℝ)) := by
    have hrew : (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) = (N : ℝ) ^ (-(K : ℝ)) * (N : ℝ)⁻¹ := by
      rw [show -((K + 1 : ℕ) : ℝ) = -(K : ℝ) + (-1 : ℝ) by push_cast; ring,
        Real.rpow_add hNpos, Real.rpow_neg_one]
    have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast (by omega : 2 ≤ N))
    rw [hrew, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hNpos.le _)
  have h2_half : 4 * (N : ℝ) ^ (-(K : ℝ) - 2) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(K : ℝ)) := by
    have hrpow_m2 : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
        Real.rpow_natCast]
    have hrew : 4 * (N : ℝ) ^ (-(K : ℝ) - 2) =
        (4 / (N : ℝ) ^ 2) * (N : ℝ) ^ (-(K : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hNpos, hrpow_m2]
      ring
    have hdiv : 4 / (N : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      nlinarith
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hNpos.le _)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hPP_le, hunion_le, h1_half, h2_half]

/-- Conditional polynomial tail probability bound on `nibbleMeasure` for `¬ eventP N (i + 1)` given
`goodUpTo δ β n N i` for any `0 < β ≤ betaZero` and `K : ℕ`. -/
theorem cond_real_not_eventP_le_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventP N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventP_le_rpow hβ0 hβ1 K
  refine ⟨N₁, fun N hN δ hδ n i hi ↦ ?_⟩
  exact (cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := {traj | goodUpTo δ β n N i traj})
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ ¬ eventP N (i + 1) st')
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (fun st _ hgood ↦ hN₁ hN hδ hi hgood)).2

end BoundEventP

end Papers.arxiv_2504_06076
