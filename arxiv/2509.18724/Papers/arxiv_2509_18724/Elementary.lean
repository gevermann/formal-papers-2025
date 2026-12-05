module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups", arXiv:2509.18724 (v1), https://arxiv.org/abs/2509.18724v1. Original
paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18724/README.md. -/

public import Papers.arxiv_2509_18724.SpecialClasses

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite Commutative Elementary Semigroups

Section 3 characterization of finite commutative elementary semigroups and the counterexample to
the unadjusted $\psi(a) + 1$ formula in Guoqing Wang, "Semigroup rings and algebraically independent
sequences with respect to idempotents in commutative semigroups" (`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.elementary_algZeroSumConst_eq`: sharp equality
  $d(S, K) = \max_{a \in S} (\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)) =
  \max_{a \in S} (\varepsilon_a \psi(a) + d(\Gamma(H_a), K))$ for finite commutative elementary
  semigroups.
* `Papers.arxiv_2509_18724.ElemThree`, `Papers.arxiv_2509_18724.elemThreeAdd`,
  `Papers.arxiv_2509_18724.isElementarySemigroup_elemThree`,
  `Papers.arxiv_2509_18724.elemThree_counterexample`: 3-element elementary semigroup over
  $\mathbb{C}$ satisfying $d(\mathrm{ElemThree}, \mathbb{C}) = 1$ while
  $\max_{a \in S} (\varepsilon_a (\psi(a) + 1) + d(\Gamma(H_a), \mathbb{C})) = 2$.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
.

## Formalization Notes

* : the source asserts
  $d(S, K) = \max_{a \in S} \{\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)\} =
  \max_{a \in S} \{\varepsilon_a (\psi(a) + 1) + d(\Gamma(H_a), K)\}$. The first equality holds,
  while in every elementary semigroup $S = G \sqcup N$ the top $\mathcal{H}$-class $G$ acts as
  identity on $S / \mathcal{H}$, yielding $D_{\bar{s}}(S/\mathcal{H}) = \psi(s)$ rather than
  $\psi(s) + 1$ for $s \in N \setminus \{z\}$. `elemThree_counterexample` refutes the $\psi(a)+1$
  equality on a 3-element elementary semigroup over $\mathbb{C}$, and
  `elementary_algZeroSumConst_eq` proves the sharp repaired equality with $\psi(a)$.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

private lemma finsetSum_const_idemp {ι S : Type*} [AddCommSemigroup S] (I : Finset ι)
    (hI : I.Nonempty) {e : S} (he : IsIdempotentElem (Multiplicative.ofAdd e)) :
    finsetSum I hI (fun _ ↦ e) = e := by
  rw [finsetSum_const]; exact AddSemigroup.posNsmul_eq_of_isIdempotentElem he _

section ElementarySemigroups
attribute [local instance] schutzenbergerGroupCommGroup

private lemma sdiff_nonempty_of_ne_univ'' {m : ℕ} {I : Finset (Fin m)} (h : I ≠ Finset.univ) :
    (Finset.univ \ I).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hJe ↦
    h (Finset.eq_univ_of_forall fun i ↦
      (Finset.sdiff_eq_empty_iff_subset.mp hJe) (Finset.mem_univ i))

private lemma finsetSum_univ_sdiff'' {S : Type*} [AddCommSemigroup S] {m : ℕ} (hm : 0 < m)
    {I : Finset (Fin m)} (hI : I.Nonempty) (hJ : (Finset.univ \ I).Nonempty) (f : Fin m → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos hm) f =
      finsetSum I hI f + finsetSum (Finset.univ \ I) hJ f := by
  have hunion : I ∪ (Finset.univ \ I) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ I)
  exact (finsetSum_congr (univ_nonempty_of_pos hm) _ hunion.symm fun _ _ ↦ rfl).trans
    (finsetSum_union_of_disjoint hI hJ disjoint_sdiff_self_right f)

private lemma elem_eG_greenH {S : Type*} [AddCommSemigroup S] {G N : AddSubsemigroup S}
    (hdisj : Disjoint (G : Set S) (N : Set S)) (hpart : ∀ x : S, x ∈ G ∨ x ∈ N)
    {eG : S} (heG : eG ∈ G) (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hN_ideal : ∀ s : S, ∀ x ∈ N, s + x ∈ N)
    {x : S} :
    Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd eG) ↔ x ∈ G := by
  refine ⟨fun hH ↦ ?_, fun hxG ↦ ?_⟩
  · by_contra hxG
    have hxN : x ∈ N := (hpart x).resolve_left hxG
    rcases greenJLE_iff_eq_or_exists_add.mp (greenJ_ofAdd_iff_greenH.mpr hH).2 with
      hEq | ⟨c, hc⟩
    · exact Set.disjoint_left.mp hdisj heG (hEq ▸ hxN)
    · exact Set.disjoint_left.mp hdisj heG (hc ▸ add_comm c x ▸ hN_ideal c x hxN)
  · obtain ⟨h, _, hgh⟩ := hG_inv x hxG
    exact greenJ_ofAdd_iff_greenH.mp
      ⟨by have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd eG)
            (Multiplicative.ofAdd x)
          rwa [← ofAdd_add, heG_id] at hle,
       by have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd x)
            (Multiplicative.ofAdd h)
          rwa [← ofAdd_add, hgh] at hle⟩

private lemma elem_z_greenH {S : Type*} [AddCommSemigroup S] {z : S}
    (hz_zero : ∀ s : S, s + z = z) {x : S} :
    Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd z) ↔ x = z := by
  refine ⟨fun hH ↦ ?_, fun h ↦ h ▸ Semigroup.GreenH.refl _⟩
  rcases greenJLE_iff_eq_or_exists_add.mp (greenJ_ofAdd_iff_greenH.mpr hH).1 with
    rfl | ⟨c, hc⟩
  · rfl
  · rw [add_comm, hz_zero c] at hc; exact hc.symm

private lemma elem_N_idemp {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {N : AddSubsemigroup S}
    {z : S} (hz_zero : ∀ s : S, s + z = z)
    (hN_nil : ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z) {x : S} (hxN : x ∈ N) :
    AddSemigroup.idemp hP x = z := by
  obtain ⟨k, hkx⟩ := hN_nil x hxN
  exact (AddSemigroup.idemp_unique hP hkx (show z + z = z from hz_zero z)).symm

private lemma elem_epsilon_eq_zero_of_G {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {G : AddSubsemigroup S} {eG : S}
    (heG_id : ∀ x : S, eG + x = x) (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG)
    {x : S} (hxG : x ∈ G) : epsilon hP x = 0 := by
  obtain ⟨h, _, hxh⟩ := hG_inv x hxG
  have hH : Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd eG) :=
    greenJ_ofAdd_iff_greenH.mp
      ⟨by have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd eG)
            (Multiplicative.ofAdd x)
          rwa [← ofAdd_add, heG_id] at hle,
       by have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd x)
            (Multiplicative.ofAdd h)
          rwa [← ofAdd_add, hxh] at hle⟩
  rw [epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP, Semigroup.greenHClass_eq_of_greenH hH]
  exact Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem (show eG + eG = eG from heG_id eG)

private lemma elem_epsilon_one_of_N_ne_z {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {G N : AddSubsemigroup S}
    (hdisj : Disjoint (G : Set S) (N : Set S)) (hpart : ∀ x : S, x ∈ G ∨ x ∈ N)
    {eG z : S} (heG : eG ∈ G) (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hN_ideal : ∀ s : S, ∀ x ∈ N, s + x ∈ N)
    (hz_zero : ∀ s : S, s + z = z) (hN_nil : ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z)
    {x : S} (hxN : x ∈ N) (hne : x ≠ z) : epsilon hP x = 1 := by
  have heps0 : epsilon hP x ≠ 0 := fun h0 ↦ by
    rw [epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP] at h0
    obtain ⟨f, hf_mem, hf_idem⟩ := ((Semigroup.isSubgroupSet_greenHClass_tfae _).out 4 1).mp h0
    have hf_H : Semigroup.GreenH (Multiplicative.ofAdd (Multiplicative.toAdd f))
        (Multiplicative.ofAdd x) := hf_mem
    by_cases hfG : Multiplicative.toAdd f ∈ G
    · have hHeG := (elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mpr hfG
      have hxG := (elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mp
        (hf_H.symm.trans hHeG)
      exact Set.disjoint_left.mp hdisj hxG hxN
    · have hfN := (hpart (Multiplicative.toAdd f)).resolve_left hfG
      obtain ⟨k, hkf⟩ := hN_nil _ hfN
      have hid : AddSemigroup.posNsmul k (Multiplicative.toAdd f) = Multiplicative.toAdd f :=
        AddSemigroup.posNsmul_eq_of_isIdempotentElem (e := Multiplicative.toAdd f) hf_idem k
      rw [hid] at hkf
      exact hne ((elem_z_greenH hz_zero).mp (hf_H.symm.trans (hkf ▸ Semigroup.GreenH.refl _)))
  have := epsilon_le_one hP x; omega

private lemma elem_stabIn_eq_G_of_N_ne_z {S : Type*} [AddCommSemigroup S] {G N : AddSubsemigroup S}
    (hpart : ∀ x : S, x ∈ G ∨ x ∈ N) {eG z : S} (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hz_zero : ∀ s : S, s + z = z)
    (hN_nil : ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z) {s : S} (hne : s ≠ z) :
    stabIn S (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s)) =
      (G : Set S) := by
  ext c; simp only [mem_stabIn_iff, SetLike.mem_coe]
  refine ⟨fun hc ↦ ?_, fun hcG _ ⟨y, hy, hyx⟩ ↦ ?_⟩
  · by_contra hcG
    have hcN : c ∈ N := (hpart c).resolve_left hcG
    let W := stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s))
    have hpns : ∀ k : ℕ+, AddSemigroup.posNsmul k c ∈ W := fun k ↦ by
      induction k using PNat.recOn with
      | one => exact hc
      | succ k ih => rw [AddSemigroup.posNsmul_succ]; exact W.add_mem ih hc
    obtain ⟨k, hkc⟩ := hN_nil c hcN
    have hzW : z ∈ W := hkc ▸ hpns k
    obtain ⟨y, hy, hyz⟩ := hzW s ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _, rfl⟩
    rw [add_comm, hz_zero s] at hyz
    have hzH : Semigroup.GreenH (Multiplicative.ofAdd z) (Multiplicative.ofAdd s) := by
      have := Multiplicative.toAdd.injective hyz.symm; exact this ▸ hy
    exact hne ((elem_z_greenH hz_zero).mp hzH.symm)
  · subst hyx
    obtain ⟨h, _, hch⟩ := hG_inv c hcG
    have hH : Semigroup.GreenH (Multiplicative.ofAdd (c + Multiplicative.toAdd y))
        (Multiplicative.ofAdd (Multiplicative.toAdd y)) :=
      greenJ_ofAdd_iff_greenH.mp
        ⟨Semigroup.greenJLE_mul_left _ _, by
          have hle := Semigroup.greenJLE_mul_left (Multiplicative.ofAdd h)
            (Multiplicative.ofAdd (c + Multiplicative.toAdd y))
          rwa [← ofAdd_add, ← add_assoc, add_comm h c, hch, heG_id] at hle⟩
    exact ⟨Multiplicative.ofAdd (c + Multiplicative.toAdd y), hH.trans hy, rfl⟩

private lemma elem_isId_greenHAddConMk {S : Type*} [AddCommSemigroup S]
    {eG : S} (heG_id : ∀ x : S, eG + x = x) :
    IsId (greenHAddConMk S eG) := fun q ↦ by
  obtain ⟨x, rfl⟩ := greenHAddConMk_surjective S q
  rw [← map_add, heG_id, ← map_add, add_comm x eG, heG_id]; exact ⟨rfl, rfl⟩

private lemma elem_one_le_idealChainDepth_of_not_G {S : Type*} [AddCommSemigroup S]
    {G N : AddSubsemigroup S} (hdisj : Disjoint (G : Set S) (N : Set S))
    (hpart : ∀ x : S, x ∈ G ∨ x ∈ N) {eG : S} (heG : eG ∈ G) (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hN_ideal : ∀ s : S, ∀ x ∈ N, s + x ∈ N)
    {s : S} (hsN : s ∈ N) : (1 : ℕ∞) ≤ idealChainDepth S s := by
  let f : Fin 2 → S := Fin.cases s (fun _ ↦ eG)
  refine le_idealChainDepth_of_chain f rfl fun i ↦ ?_
  rw [Fin.eq_zero i]
  refine ⟨by
    have hle := Semigroup.greenJLE_mul_left (Multiplicative.ofAdd s) (Multiplicative.ofAdd eG)
    rwa [← ofAdd_add, add_comm, heG_id] at hle, fun hH ↦ ?_⟩
  have hsG := (elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mp hH
  exact Set.disjoint_left.mp hdisj hsG hsN

private lemma elem_relDavenport_le_idealChainDepth {S : Type*} [AddCommSemigroup S]
    {G N : AddSubsemigroup S} (hdisj : Disjoint (G : Set S) (N : Set S))
    (hpart : ∀ x : S, x ∈ G ∨ x ∈ N) {eG : S} (heG : eG ∈ G) (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hN_ideal : ∀ s : S, ∀ x ∈ N, s + x ∈ N)
    {s : S} (hsN : s ∈ N) :
    relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S s) ≤
      idealChainDepth S s := by
  classical
  rw [relDavenportConstant_def]; refine sSup_le ?_
  rintro n ⟨m, rfl, rfl | ⟨hm_pos, T, hT_irred, hT_sum⟩⟩
  · exact zero_le
  · have : NeZero m := ⟨hm_pos.ne'⟩
    by_cases hm1 : m = 1
    · subst hm1
      exact elem_one_le_idealChainDepth_of_not_G hdisj hpart heG heG_id hG_inv hN_ideal hsN
    · have hm2 : 2 ≤ m := by omega
      choose b hb using fun i : Fin m ↦ greenHAddConMk_surjective S (T i)
      have hb_notG : ∀ i : Fin m, b i ∉ G := fun i hiG ↦ by
        have hTi_id : T i = greenHAddConMk S eG := by
          rw [← hb i, greenHAddConMk_eq_iff]
          exact (elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mpr hiG
        let I := Finset.univ.erase i
        have hI : I.Nonempty := by
          have : 1 < (Finset.univ : Finset (Fin m)).card := by rw [Finset.card_fin]; omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; omega)
          exact ⟨j, hj⟩
        apply hT_irred
        refine ⟨hm_pos, Or.inl ⟨I, hI, fun hu ↦ Finset.notMem_erase i Finset.univ
          ((Finset.ext_iff.mp hu i).mpr (Finset.mem_univ i)), ?_⟩⟩
        have hunion := Finset.insert_erase (Finset.mem_univ i)
        rw [finsetSum_congr _ (Finset.insert_nonempty i I) hunion.symm fun _ _ ↦ rfl,
          finsetSum_insert hI (Finset.notMem_erase i Finset.univ), hTi_id,
          (elem_isId_greenHAddConMk heG_id _).1]
      have hsum_b : greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b) =
          greenHAddConMk S s := by
        rw [AddCommSemigroup.map_finsetSum, ← hT_sum]; exact finsetSum_congr _ _ rfl fun i _ ↦ hb i
      have hHs : Semigroup.GreenH (Multiplicative.ofAdd s)
          (Multiplicative.ofAdd (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b)) :=
        (greenHAddConMk_eq_iff.mp hsum_b).symm
      let pref : ℕ → Finset (Fin m) := fun k ↦ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k)
      have hpref_ne : ∀ k ≤ m - 1, (pref k).Nonempty := fun k hk ↦
        ⟨⟨0, hm_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < m - k; omega⟩⟩
      let g : ℕ → S := fun k ↦ if hk : k = 0 then s else
        if hkl : k ≤ m - 1 then finsetSum (pref k) (hpref_ne k hkl) b else eG
      let f : Fin (m + 1) → S := fun k ↦ g k.1
      have hg_pos : ∀ {k : ℕ}, 0 < k → (hkl : k ≤ m - 1) →
          g k = finsetSum (pref k) (hpref_ne k hkl) b := fun {k} hk0 hkl ↦ by
        dsimp only [g]; split_ifs <;> [omega; rfl]
      refine le_idealChainDepth_of_chain f (by simp [f, g]) fun i ↦ ?_
      by_cases hilast : i.1 = m - 1
      · have hcast : f i.castSucc = b 0 := by
          change g i.1 = b 0; rw [hg_pos (by omega) hilast.le]
          have hpm1 : pref i.1 = {0} := by
            ext j; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff, hilast, Fin.val_zero]; omega
          rw [finsetSum_congr _ (Finset.singleton_nonempty 0) hpm1 fun _ _ ↦ rfl,
            finsetSum_singleton]
        have hsucc : f i.succ = eG := by
          change g (i.1 + 1) = eG
          by_cases h0 : i.1 + 1 = 0
          · omega
          · have hle : ¬ (i.1 + 1 ≤ m - 1) := by omega
            simp only [g, h0, hle, ↓reduceDIte]
        rw [hcast, hsucc]
        refine ⟨by
          have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd eG)
            (Multiplicative.ofAdd (b 0))
          rwa [← ofAdd_add, heG_id] at hle, fun hH ↦ ?_⟩
        exact hb_notG 0 ((elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mp hH)
      · have hk_lt : i.1 < m - 1 := by have := i.isLt; omega
        let idx : Fin m := ⟨m - (i.1 + 1), by omega⟩
        have hidx_not : idx ∉ pref (i.1 + 1) := by
          simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
        have hpref_eq : pref i.1 = insert idx (pref (i.1 + 1)) := by
          ext j; simp only [pref, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, idx]; omega
        have hstep : finsetSum (pref i.1) (hpref_ne i.1 hk_lt.le) b = b idx + f i.succ := by
          change _ = b idx + g (i.1 + 1); rw [hg_pos (Nat.succ_pos i.1) hk_lt,
            finsetSum_congr _ (Finset.insert_nonempty idx (pref (i.1 + 1))) hpref_eq
              fun _ _ ↦ rfl, finsetSum_insert (hpref_ne (i.1 + 1) hk_lt) hidx_not b]
        have hJ : Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
            (Multiplicative.ofAdd (f i.succ)) := by
          by_cases hk0 : i.1 = 0
          · have hcast : f i.castSucc = s := by change g i.1 = s; simp [g, hk0]
            have hpref0 : pref 0 = Finset.univ := by ext j; simp [pref]
            have h0 : finsetSum (pref i.1) (hpref_ne i.1 hk_lt.le) b =
                finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b :=
              finsetSum_congr _ _ (hk0 ▸ hpref0) fun _ _ ↦ rfl
            rw [hcast]; exact (greenJ_ofAdd_iff_greenH.mpr hHs).1.trans (by
              rw [← h0, hstep]; exact Semigroup.greenJLE_mul_left (Multiplicative.ofAdd (b idx)) _)
          · rw [show f i.castSucc = finsetSum (pref i.1) (hpref_ne i.1 hk_lt.le) b from
              hg_pos (Nat.pos_of_ne_zero hk0) hk_lt.le, hstep]
            exact Semigroup.greenJLE_mul_left (Multiplicative.ofAdd (b idx)) _
        refine ⟨hJ, fun hH ↦ ?_⟩
        have hmk_eq : greenHAddConMk S (f i.castSucc) = greenHAddConMk S (f i.succ) :=
          greenHAddConMk_eq_iff.mpr hH
        let I : Finset (Fin m) := Finset.univ.erase idx
        have hI_ne : I.Nonempty := by
          have : 1 < (Finset.univ : Finset (Fin m)).card := by rw [Finset.card_fin]; omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ idx)]; omega)
          exact ⟨j, hj⟩
        apply hT_irred
        refine ⟨hm_pos, Or.inl ⟨I, hI_ne,
          fun hu ↦ Finset.notMem_erase idx Finset.univ
            ((Finset.ext_iff.mp hu idx).mpr (Finset.mem_univ idx)), ?_⟩⟩
        have hLHS : finsetSum I hI_ne T = greenHAddConMk S (finsetSum I hI_ne b) := by
          rw [AddCommSemigroup.map_finsetSum]; exact finsetSum_congr _ _ rfl fun j _ ↦ (hb j).symm
        rw [hLHS, hT_sum]
        by_cases hk0 : i.1 = 0
        · have hI_eq : I = pref (i.1 + 1) := by
            ext j; dsimp only [I, pref, idx]
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
              ne_eq, Fin.ext_iff, hk0]; have hj := j.isLt; omega
          have hI_sum : finsetSum I hI_ne b = f i.succ := by
            change _ = g (i.1 + 1); rw [hg_pos (Nat.succ_pos i.1) hk_lt]
            exact finsetSum_congr _ _ hI_eq fun _ _ ↦ rfl
          have hcast : f i.castSucc = s := by change g i.1 = s; simp [g, hk0]
          rw [hI_sum, ← hmk_eq, hcast]
        · let suff : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ m - i.1 ≤ j.1)
          have hsuff_ne : suff.Nonempty :=
            ⟨⟨m - i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          have hdisj1 : Disjoint (pref i.1) suff := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
            simp only [pref, suff, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
          have hdisj2 : Disjoint (pref (i.1 + 1)) suff :=
            Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
              simp only [pref, suff, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
              omega
          have hunion1 : pref i.1 ∪ suff = Finset.univ := by
            ext j; simp only [pref, suff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]; omega
          have hunion2 : pref (i.1 + 1) ∪ suff = I := by
            ext j; dsimp only [pref, suff, I, idx]
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
              Finset.mem_erase, ne_eq, Fin.ext_iff]; have hj := j.isLt; omega
          have h1 : finsetSum I hI_ne b = f i.succ + finsetSum suff hsuff_ne b := by
            change _ = g (i.1 + 1) + _; rw [hg_pos (Nat.succ_pos i.1) hk_lt]
            exact (finsetSum_congr _ _ hunion2.symm fun _ _ ↦ rfl).trans
              (finsetSum_union_of_disjoint (hpref_ne (i.1 + 1) hk_lt) hsuff_ne hdisj2 b)
          have h2 : finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b =
              f i.castSucc + finsetSum suff hsuff_ne b := by
            change _ = g i.1 + _; rw [hg_pos (Nat.pos_of_ne_zero hk0) hk_lt.le]
            exact (finsetSum_congr _ _ hunion1.symm fun _ _ ↦ rfl).trans
              (finsetSum_union_of_disjoint (hpref_ne i.1 hk_lt.le) hsuff_ne hdisj1 b)
          rw [h1, ← hsum_b, h2, map_add, map_add, hmk_eq]

private lemma elem_exists_chain_top_G {S : Type*} [AddCommSemigroup S] [Finite S]
    {G N : AddSubsemigroup S} (hdisj : Disjoint (G : Set S) (N : Set S))
    (hpart : ∀ x : S, x ∈ G ∨ x ∈ N) {eG : S} (heG : eG ∈ G) (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hN_ideal : ∀ s : S, ∀ x ∈ N, s + x ∈ N)
    {s : S} (hsN : s ∈ N) :
    let ℓ := finIdealChainDepth S s
    0 < ℓ ∧ (ℓ : ℕ∞) = idealChainDepth S s ∧
      ∃ b : Fin ℓ → S, (∀ i : Fin ℓ, b i ∈ N) ∧
        finsetSum Finset.univ (univ_nonempty_of_pos (by
          have h1 : (1 : ℕ∞) ≤ idealChainDepth S s :=
            elem_one_le_idealChainDepth_of_not_G hdisj hpart heG heG_id hG_inv hN_ideal hsN
          rw [← ENat.natCast_toNat (idealChainDepth_lt_top_of_finite s).ne,
            ← finIdealChainDepth_def] at h1
          exact_mod_cast h1)) b = s := by
  classical
  let ℓ := finIdealChainDepth S s
  have hℓ_eq : (ℓ : ℕ∞) = idealChainDepth S s := by
    dsimp only [ℓ]
    rw [finIdealChainDepth_def, ENat.natCast_toNat (idealChainDepth_lt_top_of_finite s).ne]
  have h1 : 1 ≤ ℓ := by
    have h' := elem_one_le_idealChainDepth_of_not_G hdisj hpart heG heG_id hG_inv hN_ideal hsN
    rw [← hℓ_eq] at h'; exact_mod_cast h'
  have hℓ_pos : 0 < ℓ := h1
  have hex_chain : ∃ f : Fin (ℓ + 1) → S, f 0 = s ∧ ∀ i : Fin ℓ,
      Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)) := by
    by_contra hno
    have hle : idealChainDepth S s ≤ ((ℓ - 1 : ℕ) : ℕ∞) := by
      rw [idealChainDepth_def]; refine iSup₂_le fun k ⟨f', hf0', hf'⟩ ↦ ?_
      rw [ENat.natCast_le_natCast]
      have hk_le : k ≤ ℓ := by
        have h' := le_idealChainDepth_of_chain f' hf0' hf'
        rw [← hℓ_eq] at h'; exact_mod_cast h'
      by_cases hke : k = ℓ
      · subst hke; exact absurd ⟨f', hf0', hf'⟩ hno
      · omega
    rw [← hℓ_eq, Nat.cast_le] at hle; omega
  obtain ⟨f, hf0, hf⟩ := hex_chain
  have hf_top : f ⟨ℓ, Nat.lt_succ_self ℓ⟩ ∈ G := by
    by_contra hnotG
    let f' : Fin (ℓ + 2) → S := fun k ↦ if hk : k.1 < ℓ + 1 then f ⟨k.1, hk⟩ else eG
    have hf0' : f' 0 = s := by
      have h0 : (0 : Fin (ℓ + 2)).1 < ℓ + 1 := by simp
      have h0eq : (⟨(0 : Fin (ℓ + 2)).1, h0⟩ : Fin (ℓ + 1)) = 0 := Fin.ext (by simp)
      simp only [f', h0, ↓reduceDIte, h0eq, hf0]
    have hf'_le : ((ℓ + 1 : ℕ) : ℕ∞) ≤ idealChainDepth S s := by
      refine le_idealChainDepth_of_chain f' hf0' fun i ↦ ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
      · have h1 : f' i.castSucc = f (⟨i.1, hi⟩ : Fin ℓ).castSucc := by
          have hlt : i.castSucc.1 < ℓ + 1 := by simp; omega
          simp only [f', hlt, ↓reduceDIte]; exact congrArg f (Fin.ext rfl)
        have h2 : f' i.succ = f (⟨i.1, hi⟩ : Fin ℓ).succ := by
          have hlt : i.succ.1 < ℓ + 1 := by simp; omega
          simp only [f', hlt, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp))
        rw [h1, h2]; exact hf ⟨i.1, hi⟩
      · have hcast : f' i.castSucc = f ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
          have hlt : i.castSucc.1 < ℓ + 1 := by simp; omega
          simp only [f', hlt, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp [hi]))
        have hsucc : f' i.succ = eG := by
          have hlt : ¬ i.succ.1 < ℓ + 1 := by simp [hi]
          simp only [f', hlt, ↓reduceDIte]
        rw [hcast, hsucc]
        refine ⟨by
          have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd eG)
            (Multiplicative.ofAdd (f ⟨ℓ, Nat.lt_succ_self ℓ⟩))
          rwa [← ofAdd_add, heG_id] at hle,
          fun hH ↦ hnotG ((elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mp hH)⟩
    rw [← hℓ_eq, Nat.cast_le] at hf'_le; omega
  have hstep_ex : ∀ j : Fin (ℓ - 1), ∃ d : S, d ∈ N ∧
      f ⟨ℓ - 1 - j.1, by omega⟩ + d = f ⟨ℓ - 2 - j.1, by omega⟩ := fun j ↦ by
    obtain ⟨hJ, hnH⟩ := hf ⟨ℓ - 2 - j.1, by omega⟩
    have hi1 : (⟨ℓ - 2 - j.1, by omega⟩ : Fin ℓ).castSucc = ⟨ℓ - 2 - j.1, by omega⟩ :=
      Fin.ext rfl
    have hi2 : (⟨ℓ - 2 - j.1, by omega⟩ : Fin ℓ).succ = ⟨ℓ - 1 - j.1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hi1, hi2] at hJ hnH
    rcases greenJLE_iff_eq_or_exists_add.mp hJ with heq | ⟨d, hd⟩
    · exact absurd (heq ▸ Semigroup.GreenH.refl _) hnH
    · refine ⟨d, (hpart d).resolve_left fun hdG ↦ hnH ?_, hd⟩
      obtain ⟨h, _, hdh⟩ := hG_inv d hdG
      exact greenJ_ofAdd_iff_greenH.mp ⟨hJ, by
        have hle : Multiplicative.ofAdd (f ⟨ℓ - 1 - j.1, by omega⟩) =
            Multiplicative.ofAdd (f ⟨ℓ - 2 - j.1, by omega⟩) * Multiplicative.ofAdd h := by
          rw [← ofAdd_add, ← hd, add_assoc, hdh, add_comm _ eG, heG_id]
        rw [hle]; exact Semigroup.greenJLE_mul_right _ _⟩
  let b : Fin ℓ → S := fun i ↦
    if hi : i.1 = 0 then f ⟨ℓ - 1, by omega⟩ else (hstep_ex ⟨i.1 - 1, by omega⟩).choose
  have hbN : ∀ i : Fin ℓ, b i ∈ N := fun i ↦ by
    dsimp only [b]; split_ifs with h0
    · refine (hpart _).resolve_left fun hfG ↦ (hf ⟨ℓ - 1, by omega⟩).2 ?_
      have h1H := (elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mpr hfG
      have h2H := (elem_eG_greenH hdisj hpart heG heG_id hG_inv hN_ideal).mpr hf_top
      have hH := h1H.trans h2H.symm
      convert hH using 2 <;> apply congrArg Multiplicative.ofAdd <;> apply congrArg f <;>
        exact Fin.ext (by simp [Nat.sub_add_cancel h1])
    · exact (hstep_ex ⟨i.1 - 1, by omega⟩).choose_spec.1
  have hsum_pref : ∀ k : ℕ, (hk : k < ℓ) →
      finsetSum (Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ k))
          ⟨⟨0, hℓ_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩⟩ b =
        f ⟨ℓ - 1 - k, by omega⟩ := fun k hk ↦ by
    induction k with
    | zero =>
      have hI : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ 0) = {⟨0, hℓ_pos⟩} := by
        ext i; simp [Fin.ext_iff]
      refine (finsetSum_congr _ (Finset.singleton_nonempty _) hI fun _ _ ↦ rfl).trans ?_
      rw [finsetSum_singleton]; simp [b]
    | succ k ih =>
      let idx : Fin ℓ := ⟨k + 1, hk⟩
      let prev := Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ k)
      have hprev : prev.Nonempty :=
        ⟨⟨0, hℓ_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩⟩
      have hidx_not : idx ∉ prev := by
        simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
      have hEq : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ k + 1) = insert idx prev := by
        ext i; simp only [prev, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, idx]; omega
      refine (finsetSum_congr _ (Finset.insert_nonempty idx prev) hEq fun _ _ ↦ rfl).trans ?_
      rw [finsetSum_insert hprev hidx_not, ih (by omega), add_comm]
      have hb_idx : b idx = (hstep_ex ⟨k, by omega⟩).choose := by
        by_cases h0 : idx.1 = 0
        · exfalso; dsimp only [idx] at h0; omega
        · simp only [b, h0, ↓reduceDIte]
      rw [hb_idx]
      convert (hstep_ex ⟨k, by omega⟩).choose_spec.2 using 2
      exact Fin.ext (by dsimp only; omega)
  refine ⟨hℓ_pos, hℓ_eq, b, hbN, ?_⟩
  have hEq : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ ℓ - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  refine (finsetSum_congr (univ_nonempty_of_pos hℓ_pos)
    ⟨⟨0, hℓ_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le (ℓ - 1)⟩⟩
    hEq.symm fun _ _ ↦ rfl).trans ?_
  rw [hsum_pref (ℓ - 1) (by omega)]
  exact (congrArg f (Fin.ext (by simp only [Fin.val_zero]; omega))).trans hf0

private lemma elem_G_idemp_eq {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {G : AddSubsemigroup S}
    {eG : S} (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) {g : S} (hgG : g ∈ G) :
    AddSemigroup.idemp hP g = eG := by
  have hid_mem : AddSemigroup.idemp hP g ∈ G := by
    rw [AddSemigroup.idemp_def]
    induction AddSemigroup.idempExp hP g using PNat.recOn with
    | one => simpa using hgG
    | succ k ih => rw [AddSemigroup.posNsmul_succ]; exact G.add_mem ih hgG
  obtain ⟨h, _, heh⟩ := hG_inv _ hid_mem
  have hid := AddSemigroup.idemp_add_self hP g
  calc AddSemigroup.idemp hP g
      = eG + AddSemigroup.idemp hP g := (heG_id _).symm
    _ = (AddSemigroup.idemp hP g + h) + AddSemigroup.idemp hP g := by rw [heh]
    _ = (AddSemigroup.idemp hP g + AddSemigroup.idemp hP g) + h := by ac_rfl
    _ = AddSemigroup.idemp hP g + h := by rw [hid]
    _ = eG := heh

private lemma elem_idealChainDepth_add_schutzenbergerInv_le {S R : Type*} [AddCommSemigroup S]
    [Finite S] (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] [Nontrivial R]
    {G N : AddSubsemigroup S} (hdisj : Disjoint (G : Set S) (N : Set S))
    (hpart : ∀ x : S, x ∈ G ∨ x ∈ N) {eG z : S} (heG : eG ∈ G) (heG_id : ∀ x : S, eG + x = x)
    (hG_inv : ∀ g ∈ G, ∃ h ∈ G, g + h = eG) (hN_ideal : ∀ s : S, ∀ x ∈ N, s + x ∈ N)
    (hz_zero : ∀ s : S, s + z = z) (hN_nil : ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z)
    {s : S} (hsN : s ∈ N) (hne : s ≠ z) :
    idealChainDepth S s + schutzenbergerInv S R hP s ≤ enatAlgZeroSumConst S R hP := by
  classical
  obtain ⟨hℓ_pos, hℓ_eq, b, hbN, hb_sum⟩ :=
    elem_exists_chain_top_G hdisj hpart heG heG_id hG_inv hN_ideal hsN
  let ℓ := finIdealChainDepth S s
  have heG_stab : eG ∈ stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd s)) := by
    rw [elem_stabIn_eq_G_of_N_ne_z hpart heG_id hG_inv hz_zero hN_nil hne]
    exact heG
  have hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd s))).Nonempty := ⟨eG, heG_stab⟩
  rw [← hℓ_eq, schutzenbergerInv_of_stabIn_nonempty S R hP hSt,
    AddCommGroup.enatAlgZeroSumConst_def]
  have hiSup_add : (ℓ : ℕ∞) +
      ⨆ (n : ℕ) (_ : n = 0 ∨ ∃ γ : Fin n →
          Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)),
        AddCommMonoid.IsAlgZeroSumFree R γ), (n : ℕ∞) =
      ⨆ (n : ℕ) (_ : n = 0 ∨ ∃ γ : Fin n →
          Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)),
        AddCommMonoid.IsAlgZeroSumFree R γ), ((ℓ + n : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ (iSup₂_le fun n hn ↦ by
      rw [Nat.cast_add]; exact add_le_add le_rfl (le_iSup_of_le n (le_iSup_of_le hn le_rfl)))
    by_cases htop : (⨆ (n : ℕ) (_ : n = 0 ∨ ∃ γ : Fin n →
        Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)),
        AddCommMonoid.IsAlgZeroSumFree R γ), (n : ℕ∞)) = ⊤
    · rw [htop, add_top, top_le_iff, ENat.eq_top_iff_forall_ge]; intro k
      have hge : ((k : ℕ∞)) < ⊤ := ENat.natCast_lt_top k
      rw [← htop, lt_iSup_iff] at hge; obtain ⟨n, hge⟩ := hge
      rw [lt_iSup_iff] at hge; obtain ⟨hn, hkn⟩ := hge
      rw [Nat.cast_lt] at hkn
      exact (Nat.cast_le.mpr (by omega : k ≤ ℓ + n)).trans
        (le_iSup_of_le n (le_iSup_of_le hn le_rfl))
    · obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hM]
      have hex0 : ∃ n : ℕ, (n = 0 ∨ ∃ γ : Fin n →
          Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)),
          AddCommMonoid.IsAlgZeroSumFree R γ) ∧ M ≤ n := by
        by_cases hM0 : M = 0
        · exact ⟨0, Or.inl rfl, hM0.le⟩
        · have hlt : ((M - 1 : ℕ) : ℕ∞) < (M : ℕ∞) := Nat.cast_lt.mpr (by omega)
          rw [hM, lt_iSup_iff] at hlt; obtain ⟨n, hlt⟩ := hlt
          rw [lt_iSup_iff] at hlt; obtain ⟨hn, hmn⟩ := hlt
          exact ⟨n, hn, by rw [Nat.cast_lt] at hmn; omega⟩
      obtain ⟨n, hn, _⟩ := hex0
      exact (Nat.cast_le.mpr (by omega : ℓ + M ≤ ℓ + n)).trans
        (le_iSup_of_le n (le_iSup_of_le hn le_rfl))
  rw [hiSup_add]; refine iSup₂_le fun m hm ↦ ?_
  have hz_sum : ∀ I : Finset (Fin ℓ), I.Nonempty →
      finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos)
        (fun i ↦ if i ∈ I then z else b i) = z := fun I ⟨i₀, hi₀⟩ ↦ by
    by_cases hIu : I = Finset.univ
    · subst hIu
      refine (finsetSum_congr (univ_nonempty_of_pos hℓ_pos) (univ_nonempty_of_pos hℓ_pos) rfl
          fun i hi ↦ ?_).trans
        (finsetSum_const_idemp Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (show z + z = z from hz_zero z))
      simp [hi]
    · have hJ := sdiff_nonempty_of_ne_univ'' hIu
      rw [finsetSum_univ_sdiff'' hℓ_pos ⟨i₀, hi₀⟩ hJ]
      have h1 : finsetSum I ⟨i₀, hi₀⟩ (fun i ↦ if i ∈ I then z else b i) = z := by
        refine (finsetSum_congr ⟨i₀, hi₀⟩ ⟨i₀, hi₀⟩ rfl fun i hi ↦ ?_).trans
          (finsetSum_const_idemp I ⟨i₀, hi₀⟩ (show z + z = z from hz_zero z))
        simp [hi]
      rw [h1, add_comm, hz_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [add_zero]
    refine le_enatAlgZeroSumConst_of_isAlgZeroSumFree (g := b) (hn := hℓ_pos) fun c hc ↦ ?_
    have hid_b : ∀ i : Fin ℓ, AddSemigroup.idemp hP (b i) = z :=
      fun i ↦ elem_N_idemp hP hz_zero hN_nil (hbN i)
    have hrew : finsetProd Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (fun i ↦ AddMonoidAlgebra.single (b i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (b i)) (c i).1) =
        finsetProd Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (fun i ↦ AddMonoidAlgebra.single (b i) (1 : R) - AddMonoidAlgebra.single z (c i).1) :=
      finsetProd_congr _ _ rfl fun i _ ↦ by rw [hid_b i]
    rw [hrew, finsetProd_single_sub_single hℓ_pos b (fun _ ↦ z) (fun i ↦ (c i).1)] at hc
    have hcoeff := congrArg (fun p : AddMonoidAlgebra R S ↦ p.coeff s) hc
    simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    rw [Finset.sum_eq_single ∅] at hcoeff
    · have h0 : finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (fun i ↦ if i ∈ (∅ : Finset (Fin ℓ)) then z else b i) = s :=
        (finsetSum_congr _ _ rfl fun _ _ ↦ by simp).trans hb_sum
      rw [h0, Finsupp.single_eq_same, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
        at hcoeff
      exact one_ne_zero hcoeff
    · exact fun I _ hIne ↦ Finsupp.single_eq_of_ne'
        (by rw [hz_sum I (Finset.nonempty_iff_ne_empty.mpr hIne)]; exact hne.symm)
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · obtain ⟨γ, hγ⟩ := hm.resolve_left (Nat.ne_of_gt hm_pos)
    choose g_stab hg_stab using fun j : Fin m ↦ stabInSchutzenbergerAddHom_surjective hSt (γ j)
    let g : Fin m → S := fun j ↦ (g_stab j).1
    have hgG : ∀ j : Fin m, g j ∈ G := fun j ↦ by
      have hm' := (g_stab j).2
      rw [mem_stabInAddSubsemigroup_iff,
        elem_stabIn_eq_G_of_N_ne_z hpart heG_id hG_inv hz_zero hN_nil hne] at hm'
      exact hm'
    let T : Fin (ℓ + m) → S := Fin.append b g
    have hTm_pos : 0 < ℓ + m := Nat.add_pos_left hℓ_pos m
    refine le_enatAlgZeroSumConst_of_isAlgZeroSumFree (g := T) (hn := hTm_pos) fun c hc ↦ ?_
    let c₁ : Fin ℓ → {r : R // r ≠ 0} := fun i ↦ c (Fin.castAdd m i)
    let c₂ : Fin m → {r : R // r ≠ 0} := fun j ↦ c (Fin.natAdd ℓ j)
    let P₁ : AddMonoidAlgebra R S := finsetProd Finset.univ (univ_nonempty_of_pos hℓ_pos)
      (fun i ↦ AddMonoidAlgebra.single (b i) (1 : R) - AddMonoidAlgebra.single z (c₁ i).1)
    let P₂ : AddMonoidAlgebra R S := finsetProd Finset.univ (univ_nonempty_of_pos hm_pos)
      (fun j ↦ AddMonoidAlgebra.single (g j) (1 : R) - AddMonoidAlgebra.single eG (c₂ j).1)
    have hc_split : finsetProd Finset.univ (univ_nonempty_of_pos hTm_pos)
        (fun k ↦ AddMonoidAlgebra.single (T k) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (T k)) (c k).1) = P₁ * P₂ := by
      let f : Fin (ℓ + m) → AddMonoidAlgebra R S := fun k ↦
        AddMonoidAlgebra.single (T k) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (T k)) (c k).1
      let L : Finset (Fin (ℓ + m)) := Finset.univ.map (Fin.castAddEmb m)
      let R₀ : Finset (Fin (ℓ + m)) := Finset.univ.map (Fin.natAddEmb ℓ)
      have hL_ne : L.Nonempty := Finset.map_nonempty.mpr (univ_nonempty_of_pos hℓ_pos)
      have hR_ne : R₀.Nonempty := Finset.map_nonempty.mpr (univ_nonempty_of_pos hm_pos)
      have hLR_disj : Disjoint L R₀ := Finset.disjoint_left.mpr fun k hkL hkR ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hkL
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hkR
        have hval := congrArg Fin.val hj
        rw [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
        have hi := i.isLt
        omega
      have hLR_u : L ∪ R₀ = Finset.univ := by
        ext k; simp only [L, R₀, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
          iff_true]
        have hk_lt := k.isLt
        rcases lt_or_ge k.1 ℓ with hk | hk
        · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext (by
            simp only [Fin.castAddEmb_apply, Fin.val_castAdd])⟩
        · exact Or.inr ⟨⟨k.1 - ℓ, by omega⟩, Fin.ext (by
            simp only [Fin.natAddEmb_apply, Fin.val_natAdd]; omega)⟩
      rw [finsetProd_congr (univ_nonempty_of_pos hTm_pos) (hL_ne.mono Finset.subset_union_left)
          hLR_u.symm fun _ _ ↦ rfl, finsetProd_union_of_disjoint hL_ne hR_ne hLR_disj f]
      congr 1
      · rw [finsetProd_map]
        refine finsetProd_congr (univ_nonempty_of_pos hℓ_pos) (univ_nonempty_of_pos hℓ_pos) rfl
          fun i _ ↦ ?_
        dsimp only [Function.comp_apply, f, T, c₁]
        rw [Fin.castAddEmb_apply, Fin.append_left, elem_N_idemp hP hz_zero hN_nil (hbN i)]
      · rw [finsetProd_map]
        refine finsetProd_congr (univ_nonempty_of_pos hm_pos) (univ_nonempty_of_pos hm_pos) rfl
          fun j _ ↦ ?_
        dsimp only [Function.comp_apply, f, T, c₂]
        rw [Fin.natAddEmb_apply, Fin.append_right, elem_G_idemp_eq hP heG_id hG_inv (hgG j)]
    rw [hc_split] at hc
    have hQΓ_ne : (∏ j : Fin m, (AddMonoidAlgebra.single (γ j) (1 : R) -
        AddMonoidAlgebra.single 0 (c₂ j).1)) ≠ 0 := hγ c₂
    have hex_η : ∃ η : Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)),
        (∏ j : Fin m, (AddMonoidAlgebra.single (γ j) (1 : R) -
          AddMonoidAlgebra.single 0 (c₂ j).1)).coeff η ≠ 0 := by
      by_contra! hall; apply hQΓ_ne; ext η; exact hall η
    obtain ⟨η, hη_ne⟩ := hex_η
    let wSub := η.toMul.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩
    have hw_ne_z : Multiplicative.toAdd wSub.1 ≠ z := fun hwz ↦ by
      have hw_eq : wSub.1 = Multiplicative.ofAdd z :=
        Multiplicative.toAdd.injective (by simpa using hwz)
      exact hne ((elem_z_greenH hz_zero).mp (hw_eq ▸ wSub.2).symm)
    have hP1_exp : P₁ = AddMonoidAlgebra.single s 1 +
        ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin ℓ)),
          AddMonoidAlgebra.single z ((-1 : R) ^ I.card * ∏ i ∈ I, (c₁ i).1) := by
      dsimp only [P₁]; rw [finsetProd_single_sub_single hℓ_pos b (fun _ ↦ z) (fun i ↦ (c₁ i).1),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin ℓ)))]
      congr 1
      · have h0 : finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos)
            (fun i ↦ if i ∈ (∅ : Finset (Fin ℓ)) then z else b i) = s :=
          (finsetSum_congr _ _ rfl fun _ _ ↦ by simp).trans hb_sum
        rw [h0, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
      · refine Finset.sum_congr rfl fun I hI ↦ ?_
        rw [hz_sum I (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1)]
    have hP2_exp : P₂ = ∑ J : Finset (Fin m), AddMonoidAlgebra.single
        (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) (fun j ↦ if j ∈ J then eG else g j))
        ((-1 : R) ^ J.card * ∏ j ∈ J, (c₂ j).1) :=
      finsetProd_single_sub_single hm_pos g (fun _ ↦ eG) (fun j ↦ (c₂ j).1)
    have hP2_z : ∀ r : R, (AddMonoidAlgebra.single z r * P₂).coeff (Multiplicative.toAdd wSub.1) =
        0 := fun r ↦ by
      rw [hP2_exp, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      rw [AddMonoidAlgebra.single_mul_single, add_comm z _, hz_zero, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne hw_ne_z
    have hcoeff_w := congrArg
      (fun p : AddMonoidAlgebra R S ↦ p.coeff (Multiplicative.toAdd wSub.1)) hc
    rw [hP1_exp, add_mul, Finset.sum_mul, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_sum, Finsupp.add_apply, Finset.sum_apply',
      Finset.sum_eq_zero (fun I _ ↦ hP2_z _), add_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hP2_exp, Finset.mul_sum,
      AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hcoeff_w
    have hQΓ_exp : (∏ j : Fin m, (AddMonoidAlgebra.single (γ j) (1 : R) -
          AddMonoidAlgebra.single 0 (c₂ j).1)).coeff η =
        ∑ J : Finset (Fin m),
          (AddMonoidAlgebra.single (∑ j : Fin m, if j ∈ J then 0 else γ j)
            ((-1 : R) ^ J.card * ∏ j ∈ J, (c₂ j).1)).coeff η := by
      rw [← finsetProd_eq_prod _ (univ_nonempty_of_pos hm_pos),
        finsetProd_single_sub_single hm_pos γ (fun _ ↦ 0) (fun j ↦ (c₂ j).1),
        AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun J _ ↦ by rw [finsetSum_eq_sum]
    apply hη_ne; rw [hQΓ_exp]
    refine (Finset.sum_congr rfl fun J _ ↦ ?_).trans hcoeff_w
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    congr 1; apply propext
    let W := stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s))
    let ySub : Fin m → ↥W := fun j ↦ if j ∈ J then ⟨eG, heG_stab⟩ else g_stab j
    let yJ : ↥W := finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) ySub
    have hyJ_val : yJ.1 = finsetSum Finset.univ (univ_nonempty_of_pos hm_pos)
        (fun j ↦ if j ∈ J then eG else g j) := by
      let ι : ↥W →ₙ+ S := ⟨Subtype.val, fun _ _ ↦ rfl⟩
      change ι yJ = _
      rw [AddCommSemigroup.map_finsetSum]; refine finsetSum_congr _ _ rfl fun j _ ↦ ?_
      dsimp only [ι, ySub]; split_ifs <;> rfl
    have hpi_eG : stabInSchutzenbergerAddHom S s ⟨eG, heG_stab⟩ = 0 := by
      have hadd : stabInSchutzenbergerAddHom S s ⟨eG, heG_stab⟩ +
          stabInSchutzenbergerAddHom S s ⟨eG, heG_stab⟩ =
          stabInSchutzenbergerAddHom S s ⟨eG, heG_stab⟩ := by
        rw [← map_add]; congr 1; exact Subtype.ext (heG_id eG)
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hpi_yJ : stabInSchutzenbergerAddHom S s yJ = ∑ j : Fin m, if j ∈ J then 0 else γ j := by
      dsimp only [yJ]; rw [AddCommSemigroup.map_finsetSum, finsetSum_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ySub]; split_ifs with hj
      · exact hpi_eG
      · exact hg_stab j
    have hact_mem : Multiplicative.ofAdd (yJ.1 + s) ∈
        Semigroup.greenHClass (Multiplicative.ofAdd s) := by
      have := yJ.2 s ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _, rfl⟩
      obtain ⟨u, hu, hus⟩ := this
      have hu_eq : Multiplicative.ofAdd (yJ.1 + s) = u := by rw [← hus, ofAdd_toAdd]
      exact hu_eq ▸ hu
    have hact_yJ : (stabInSchutzenbergerAddHom S s yJ).toMul.1.unop
          ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩ =
        ⟨Multiplicative.ofAdd (yJ.1 + s), hact_mem⟩ := by
      apply Subtype.ext
      change ((Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd s)
          ⟨WithOne.coe (Multiplicative.ofAdd yJ.1),
            coe_ofAdd_mem_schutzenbergerStab_iff.mpr yJ.2⟩ :
          (Equiv.Perm (Semigroup.greenHClass (Multiplicative.ofAdd s)))ᵐᵒᵖ).unop
          ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩ : Multiplicative S) =
        Multiplicative.ofAdd (yJ.1 + s)
      rw [Semigroup.coe_schutzenbergerPermOpHom, MulOpposite.unop_op,
        Semigroup.coe_schutzenbergerPerm_apply]
      apply WithOne.coe_inj.mp
      rw [Semigroup.coe_mulWithOneRight, ← WithOne.coe_mul, ← ofAdd_add, add_comm s yJ.1]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have heq' : (stabInSchutzenbergerAddHom S s yJ).toMul.1.unop
          ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩ = wSub := by
        rw [hpi_yJ, heq]
      rw [hact_yJ] at heq'
      have hval := congrArg (fun x : Semigroup.greenHClass (Multiplicative.ofAdd s) ↦
        Multiplicative.toAdd x.1) heq'
      dsimp only at hval
      rw [hyJ_val, add_comm] at hval
      exact hval
    · have heq' : (stabInSchutzenbergerAddHom S s yJ).toMul.1.unop
          ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩ = wSub := by
        rw [hact_yJ]; apply Subtype.ext
        change Multiplicative.ofAdd (yJ.1 + s) = wSub.1
        rw [hyJ_val, add_comm]
        exact congrArg Multiplicative.ofAdd heq
      rw [← hpi_yJ]
      exact Additive.toMul.injective (Semigroup.schutzenbergerGroup_apply_injective
        ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩ heq')

/-- **Elementary semigroup characterization**:
for a finite commutative elementary semigroup $S = G \sqcup N$ with nilsemigroup zero $z$ and
field $K$ satisfying either the splitting-field or $p$-power characteristic condition,
$d(S, K) = \max_{a \in S} (\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)) =
\max_{a \in S} (\varepsilon_a \psi(a) + d(\Gamma(H_a), K))$ in both $\mathbb{N}\infty$ and
$\mathbb{N}$. -/
theorem elementary_algZeroSumConst_eq {S K : Type*} [AddCommSemigroup S] [Fintype S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} [Field K]
    (hElem : IsElementarySemigroup S)
    (hcond : IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) :
    enatAlgZeroSumConst S K hP < ⊤ ∧
      enatAlgZeroSumConst S K hP =
        (⨆ a : S, (epsilon hP a : ℕ∞) *
          relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
          schutzenbergerInv S K hP a) ∧
      enatAlgZeroSumConst S K hP =
        (⨆ a : S, (epsilon hP a : ℕ∞) * idealChainDepth S a + schutzenbergerInv S K hP a) ∧
      algZeroSumConst S K hP =
        Finset.univ.sup (fun a : S ↦ epsilon hP a *
          ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
          finSchutzenbergerInv S K hP a) ∧
      algZeroSumConst S K hP =
        Finset.univ.sup (fun a : S ↦
          epsilon hP a * finIdealChainDepth S a + finSchutzenbergerInv S K hP a) := by
  obtain ⟨G, N, hdisj, hpart, ⟨eG, heG, heG_id, hG_inv⟩, hN_ideal, ⟨z, hzN, hz_zero, hN_nil⟩⟩ :=
    hElem
  obtain ⟨hfin, ⟨_, hup_e, _⟩, ⟨_, hup_n, _⟩⟩ := finite_enatAlgZeroSumConst_lt_top_and_bounds hcond
  have hmid_e : (⨆ a : S, (epsilon hP a : ℕ∞) *
        relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
        schutzenbergerInv S K hP a) ≤
      (⨆ a : S, (epsilon hP a : ℕ∞) * idealChainDepth S a + schutzenbergerInv S K hP a) := by
    refine iSup_le fun a ↦ le_iSup_of_le a ?_
    rcases hpart a with haG | haN
    · have h0 := elem_epsilon_eq_zero_of_G hP heG_id hG_inv haG
      simp [h0]
    · by_cases haz : a = z
      · rw [haz]
        have h0 : epsilon hP z = 0 :=
          epsilon_eq_zero_of_isIdempotentElem hP (show z + z = z from hz_zero z)
        simp [h0]
      · have h1 := elem_epsilon_one_of_N_ne_z hP hdisj hpart heG heG_id hG_inv hN_ideal hz_zero
          hN_nil haN haz
        rw [h1, Nat.cast_one, one_mul, one_mul]
        exact add_le_add (elem_relDavenport_le_idealChainDepth hdisj hpart heG heG_id hG_inv
          hN_ideal haN) le_rfl
  have hlow_e : (⨆ a : S, (epsilon hP a : ℕ∞) * idealChainDepth S a +
        schutzenbergerInv S K hP a) ≤ enatAlgZeroSumConst S K hP := by
    refine iSup_le fun a ↦ ?_
    rcases hpart a with haG | haN
    · rw [elem_epsilon_eq_zero_of_G hP heG_id hG_inv haG, Nat.cast_zero, zero_mul, zero_add]
      exact schutzenbergerInv_le_enatAlgZeroSumConst hP K a
    · by_cases haz : a = z
      · rw [haz]
        have h0 : epsilon hP z = 0 :=
          epsilon_eq_zero_of_isIdempotentElem hP (show z + z = z from hz_zero z)
        rw [h0, Nat.cast_zero, zero_mul, zero_add]
        exact schutzenbergerInv_le_enatAlgZeroSumConst hP K z
      · rw [elem_epsilon_one_of_N_ne_z hP hdisj hpart heG heG_id hG_inv hN_ideal hz_zero hN_nil
          haN haz, Nat.cast_one, one_mul]
        exact elem_idealChainDepth_add_schutzenbergerInv_le hP hdisj hpart heG heG_id hG_inv
          hN_ideal hz_zero hN_nil haN haz
  have he1 : enatAlgZeroSumConst S K hP =
      ⨆ a : S, (epsilon hP a : ℕ∞) *
        relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
        schutzenbergerInv S K hP a :=
    le_antisymm hup_e (hmid_e.trans hlow_e)
  have he2 : enatAlgZeroSumConst S K hP =
      ⨆ a : S, (epsilon hP a : ℕ∞) * idealChainDepth S a + schutzenbergerInv S K hP a :=
    le_antisymm (hup_e.trans hmid_e) hlow_e
  have hmid_n : Finset.univ.sup (fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S K hP a) ≤
      Finset.univ.sup (fun a : S ↦
        epsilon hP a * finIdealChainDepth S a + finSchutzenbergerInv S K hP a) := by
    refine Finset.sup_le fun a _ ↦ le_trans ?_ (Finset.le_sup (Finset.mem_univ a))
    rcases hpart a with haG | haN
    · simp [elem_epsilon_eq_zero_of_G hP heG_id hG_inv haG]
    · by_cases haz : a = z
      · rw [haz]
        simp [epsilon_eq_zero_of_isIdempotentElem hP (show z + z = z from hz_zero z)]
      · have h1 := elem_epsilon_one_of_N_ne_z hP hdisj hpart heG heG_id hG_inv hN_ideal hz_zero
          hN_nil haN haz
        rw [h1, one_mul, one_mul]
        have hrel := elem_relDavenport_le_idealChainDepth hdisj hpart heG heG_id hG_inv hN_ideal haN
        rw [← ENat.natCast_toNat (idealChainDepth_lt_top_of_finite a).ne, ← finIdealChainDepth_def]
          at hrel
        exact Nat.add_le_add_right (ENat.toNat_le_of_le_natCast hrel) _
  have hlow_n : Finset.univ.sup (fun a : S ↦
        epsilon hP a * finIdealChainDepth S a + finSchutzenbergerInv S K hP a) ≤
      algZeroSumConst S K hP := by
    refine Finset.sup_le fun a _ ↦ ?_
    have hle_e : (epsilon hP a : ℕ∞) * idealChainDepth S a + schutzenbergerInv S K hP a ≤
        enatAlgZeroSumConst S K hP :=
      (le_iSup (fun x : S ↦ (epsilon hP x : ℕ∞) * idealChainDepth S x +
        schutzenbergerInv S K hP x) a).trans he2.symm.le
    have hsch_fin : schutzenbergerInv S K hP a ≠ ⊤ :=
      (lt_of_le_of_lt ((le_iSup (schutzenbergerInv S K hP) a).trans
        (iSup_schutzenbergerInv_le_enatAlgZeroSumConst hP K)) hfin).ne
    have hpsi_fin := (idealChainDepth_lt_top_of_finite a).ne
    have hLHS : ((epsilon hP a * finIdealChainDepth S a + finSchutzenbergerInv S K hP a : ℕ) :
        ℕ∞) = (epsilon hP a : ℕ∞) * idealChainDepth S a + schutzenbergerInv S K hP a := by
      rw [finIdealChainDepth_def, finSchutzenbergerInv_def]; push_cast
      rw [ENat.natCast_toNat hpsi_fin, ENat.natCast_toNat hsch_fin]
    rw [algZeroSumConst_def]
    exact ENat.toNat_le_of_le_natCast (hLHS ▸ hle_e.trans_eq (ENat.natCast_toNat hfin.ne).symm)
  exact ⟨hfin, he1, he2, le_antisymm hup_n (hmid_n.trans hlow_n),
    le_antisymm (hup_n.trans hmid_n) hlow_n⟩

/-- Minimal 3-element commutative elementary semigroup `{eG, x, z}` with `x + x = z`, witnessing
that $d(S, \mathbb{C}) = 1$ while the unadjusted formula
$\max_a (\varepsilon_a(\psi(a) + 1) + d(\Gamma(H_a), \mathbb{C}))$ evaluates to $2$. -/
inductive ElemThree : Type
  /-- Identity element of the group part `G = {eG}`. -/
  | eG
  /-- Non-idempotent nilsemigroup generator with `x + x = z`. -/
  | x
  /-- Absorbing zero element of `N = {x, z}`. -/
  | z
  deriving DecidableEq

/-- Addition on `ElemThree`: `eG` is identity, `z` is absorbing zero, and `x + x = z`. -/
def elemThreeAdd : ElemThree → ElemThree → ElemThree
  | .eG, a => a
  | a, .eG => a
  | .x, .x => .z
  | .z, _ => .z
  | _, .z => .z

/-- Commutative additive semigroup structure on `ElemThree`. -/
instance : AddCommSemigroup ElemThree where
  add := elemThreeAdd
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Finite enumeration of `ElemThree`. -/
instance : Fintype ElemThree :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ if i.1 = 0 then .eG else if i.1 = 1 then .x else .z
      invFun := fun a ↦ match a with | .eG => 0 | .x => 1 | .z => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }

/-- `ElemThree` is a finite commutative elementary semigroup. -/
theorem isElementarySemigroup_elemThree : IsElementarySemigroup ElemThree := by
  let G : AddSubsemigroup ElemThree :=
    { carrier := {ElemThree.eG}
      add_mem' := by rintro _ _ rfl rfl; rfl }
  let N : AddSubsemigroup ElemThree :=
    { carrier := {ElemThree.x, ElemThree.z}
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;>
          change elemThreeAdd _ _ ∈ ({ElemThree.x, ElemThree.z} : Set ElemThree) <;>
          simp [elemThreeAdd] }
  refine ⟨G, N, ?_, fun a ↦ by cases a <;> simp [G, N],
    ⟨.eG, rfl, fun a ↦ by cases a <;> rfl, ?_⟩, fun s a ha ↦ ?_,
    ⟨.z, by simp [N], fun s ↦ by cases s <;> rfl, ?_⟩⟩
  · rw [Set.disjoint_left]; rintro a ha (rfl | rfl) <;> simp_all [G]
  · rintro g rfl; exact ⟨.eG, rfl, rfl⟩
  · rcases ha with rfl | rfl <;> cases s <;>
      first | exact Or.inl rfl | exact Or.inr rfl
  · rintro a (rfl | rfl)
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- Counterexample refuting the unadjusted $\psi(a) + 1$ formula on finite commutative elementary
semigroups: `ElemThree` over $\mathbb{C}$ satisfies
$d(\mathrm{ElemThree}, \mathbb{C}) = 1 =
\max_a (\varepsilon_a \psi(a) + d(\Gamma(H_a), \mathbb{C}))$
whereas $\max_a (\varepsilon_a (\psi(a) + 1) + d(\Gamma(H_a), \mathbb{C})) = 2$. -/
theorem elemThree_counterexample :
    let hP : Semigroup.IsPeriodic (Multiplicative ElemThree) := Semigroup.IsPeriodic.of_finite _
    IsElementarySemigroup ElemThree ∧ IsSplittingField ElemThree hP ℂ ∧
      algZeroSumConst ElemThree ℂ hP = 1 ∧
      Finset.univ.sup (fun a : ElemThree ↦
        epsilon hP a * finIdealChainDepth ElemThree a + finSchutzenbergerInv ElemThree ℂ hP a) = 1 ∧
      Finset.univ.sup (fun a : ElemThree ↦
        epsilon hP a * (finIdealChainDepth ElemThree a + 1) +
          finSchutzenbergerInv ElemThree ℂ hP a) = 2 := by
  let hP : Semigroup.IsPeriodic (Multiplicative ElemThree) := Semigroup.IsPeriodic.of_finite _
  have hElem := isElementarySemigroup_elemThree
  have hSplit : IsSplittingField ElemThree hP ℂ := by
    rw [isSplittingField_iff_hasEnoughRootsOfUnity]
    have : NeZero (AddSemigroup.exponent ElemThree hP : ℕ) :=
      ⟨(AddSemigroup.exponent ElemThree hP).pos.ne'⟩
    exact HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  have hmain := elementary_algZeroSumConst_eq hElem (Or.inl hSplit)
  have hsubH : ∀ a : ElemThree, Subsingleton (Semigroup.greenHClass (Multiplicative.ofAdd a)) := by
    intro a; refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    have hEq : ∀ p q : ElemThree,
        Semigroup.GreenH (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) → p = q := by
      intro p q hpq
      rcases greenJLE_iff_eq_or_exists_add.mp (greenJ_ofAdd_iff_greenH.mpr hpq).1 with
        rfl | ⟨c, hc⟩
      · rfl
      · rcases greenJLE_iff_eq_or_exists_add.mp (greenJ_ofAdd_iff_greenH.mpr hpq).2 with
          hqp | ⟨d, hd⟩
        · exact hqp.symm
        · cases p <;> cases q <;> cases c <;> cases d <;>
            first | rfl | exact absurd hc (by decide) | exact absurd hd (by decide)
    exact Multiplicative.toAdd.injective (hEq _ _ (hu.trans hv.symm))
  have hsch0 : ∀ a : ElemThree, finSchutzenbergerInv ElemThree ℂ hP a = 0 := fun a ↦ by
    by_cases hSt : (stabIn ElemThree (Multiplicative.toAdd ''
        Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
    · rw [finSchutzenbergerInv_of_stabIn_nonempty ElemThree ℂ hP hSt]
      have : Subsingleton (Semigroup.greenHClass (Multiplicative.ofAdd a)) := hsubH a
      have : Subsingleton (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
        ⟨fun g₁ g₂ ↦ Additive.toMul.injective (Semigroup.schutzenbergerGroup_apply_injective
          ⟨Multiplicative.ofAdd a, Semigroup.mem_greenHClass_self _⟩ (Subsingleton.elim _ _))⟩
      rw [AddCommGroup.algZeroSumConst_def,
        le_antisymm (AddCommGroup.enatAlgZeroSumConst_le_iff.mpr fun g hg ↦
          hg.ne_zero 0 (Subsingleton.elim _ 0)) zero_le]
      rfl
    · exact finSchutzenbergerInv_of_not_stabIn_nonempty ElemThree ℂ hP hSt
  have heps_eG : epsilon hP .eG = 0 :=
    epsilon_eq_zero_of_isIdempotentElem hP (show ElemThree.eG + .eG = .eG from rfl)
  have heps_z : epsilon hP .z = 0 :=
    epsilon_eq_zero_of_isIdempotentElem hP (show ElemThree.z + .z = .z from rfl)
  have heps_x : epsilon hP .x = 1 := by
    have h0 : epsilon hP .x ≠ 0 := fun h ↦ by
      rw [epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP] at h
      obtain ⟨e, he_mem, he_idem⟩ := ((Semigroup.isSubgroupSet_greenHClass_tfae _).out 4 1).mp h
      have : Subsingleton (Semigroup.greenHClass (Multiplicative.ofAdd ElemThree.x)) := hsubH .x
      have hex : e = Multiplicative.ofAdd .x :=
        congrArg Subtype.val (Subsingleton.elim ⟨e, he_mem⟩
          ⟨Multiplicative.ofAdd .x, Semigroup.mem_greenHClass_self _⟩)
      rw [hex] at he_idem; exact absurd he_idem.eq (by decide)
    have := epsilon_le_one hP .x; omega
  have hpsi_x : finIdealChainDepth ElemThree .x = 1 := by
    have h1 : idealChainDepth ElemThree .x = 1 := by
      refine le_antisymm ?_ ?_
      · rw [idealChainDepth_def]; refine iSup₂_le fun ℓ ⟨f, hf0, hf⟩ ↦ ?_
        rw [← Nat.cast_one, Nat.cast_le]
        by_contra hgt; have h2 : 2 ≤ ℓ := by omega
        have h12 := hf ⟨1, h2⟩; have h01 := hf ⟨0, by omega⟩
        have h0c : (⟨0, by omega⟩ : Fin ℓ).castSucc = 0 := Fin.ext rfl
        have h0s : (⟨0, by omega⟩ : Fin ℓ).succ = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ + 1)])
        have h1c : (⟨1, h2⟩ : Fin ℓ).castSucc = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ + 1)])
        have h1s : (⟨1, h2⟩ : Fin ℓ).succ = 2 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < ℓ + 1)])
        rw [h0c, h0s, hf0] at h01
        rw [h1c, h1s] at h12
        have hf1_eq : f 1 = .eG := by
          rcases greenJLE_iff_eq_or_exists_add.mp h01.1 with hx | ⟨c, hc⟩
          · rw [← hx] at h01
            exact absurd (Semigroup.GreenH.refl _) h01.2
          · cases h1f : f 1 with
            | eG => rfl
            | x =>
              rw [h1f] at h01
              exact absurd (Semigroup.GreenH.refl _) h01.2
            | z =>
              rw [h1f] at hc
              cases c <;> cases hc
        rw [hf1_eq] at h12
        rcases greenJLE_iff_eq_or_exists_add.mp h12.1 with heq | ⟨c, hc⟩
        · rw [← heq] at h12
          exact h12.2 (Semigroup.GreenH.refl _)
        · cases hf2 : f 2 with
          | eG =>
            rw [hf2] at h12
            exact h12.2 (Semigroup.GreenH.refl _)
          | x =>
            rw [hf2] at hc
            cases c <;> cases hc
          | z =>
            rw [hf2] at hc
            cases c <;> cases hc
      · refine le_idealChainDepth_of_chain (Fin.cases ElemThree.x (fun _ ↦ .eG)) rfl fun i ↦ ?_
        rw [Fin.eq_zero i]
        exact ⟨Semigroup.greenJLE_mul_right
            (Multiplicative.ofAdd ElemThree.eG) (Multiplicative.ofAdd ElemThree.x),
          fun hH ↦ by
            have hEq := Multiplicative.ofAdd.injective (congrArg Subtype.val
              (Subsingleton.elim (α := Semigroup.greenHClass (Multiplicative.ofAdd ElemThree.x))
                ⟨Multiplicative.ofAdd ElemThree.eG, hH.symm⟩
                ⟨Multiplicative.ofAdd ElemThree.x, Semigroup.mem_greenHClass_self _⟩))
            cases hEq⟩
    rw [finIdealChainDepth_def, h1]; rfl
  have hsup1 : Finset.univ.sup (fun a : ElemThree ↦
      epsilon hP a * finIdealChainDepth ElemThree a +
        finSchutzenbergerInv ElemThree ℂ hP a) = 1 := by
    refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) ?_
    · cases a <;> simp [heps_eG, heps_x, heps_z, hpsi_x, hsch0]
    · exact le_trans (by simp [heps_x, hpsi_x, hsch0])
        (Finset.le_sup (Finset.mem_univ ElemThree.x))
  have hsup2 : Finset.univ.sup (fun a : ElemThree ↦
      epsilon hP a * (finIdealChainDepth ElemThree a + 1) +
        finSchutzenbergerInv ElemThree ℂ hP a) = 2 := by
    refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) ?_
    · cases a <;> simp [heps_eG, heps_x, heps_z, hpsi_x, hsch0]
    · exact le_trans (by simp [heps_x, hpsi_x, hsch0])
        (Finset.le_sup (Finset.mem_univ ElemThree.x))
  exact ⟨hElem, hSplit, hmain.2.2.2.2.trans hsup1, hsup1, hsup2⟩

end ElementarySemigroups

end Papers.arxiv_2509_18724

end
