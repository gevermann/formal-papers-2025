module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPEO
import Papers.arxiv_2512_08554.ChordalPathPrelims
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Elimination-Forest Decomposition of Induced Trees and Induced Paths

This module develops the elimination-forest structural theory for finite graphs on `Fin n` whose
identity ordering `0 < 1 < ... < n - 1` is a perfect elimination ordering (`IsIdentityPEO G`),
shared by both the induced-tree DP (`ChordalTreeDP.lean`) and the induced-path DP
(`ChordalPathDP.lean`).

## Main definitions

* `rightN`, `elimParent`, `elimChildren`, `elimRoots`, `elimSub`: right neighborhood `R(i)`,
  elimination parent, children, roots, and descendant subtree `elimSub G j`.

## Main results

* `rightN_subset_insert_parent`, `rightN_isClique`: running-intersection and clique properties.
* `elimSub_disjoint_children`, `elimSub_disjoint_roots`, `exists_root_mem_elimSub`: forest
  partition structure.
* `adj_mem_rightN_of_mem_elimSub`, `not_adj_of_mem_elimSub_children`,
  `not_adj_of_mem_elimSub_roots`: elimination-tree separator property.
* `exists_unique_root_subset_elimSub`, `exists_child_subset_elimSub`: localization of connected
  subgraphs.
* `isInducedTree_union_children_iff`: exact decomposition of induced trees across children bags.
* `isInducedPath_iff_isInducedTree_and_deg_le_two`: degree-at-most-2 tree characterization of
  induced paths.
* `netWeight_biUnion_children`: additivity of `netWeight` across children subtrees.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph

section ElimForest

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Right neighborhood `R(i) = {j > i : G.Adj i j}` in an identity-PEO graph. -/
noncomputable def rightN (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ i < j ∧ G.Adj i j

theorem mem_rightN_iff {i j : Fin n} : j ∈ rightN G i ↔ i < j ∧ G.Adj i j := by
  classical
  simp [rightN]

/-- Parent in the elimination forest: smallest right neighbor of `i`, or `none` if `R(i) = ∅`. -/
noncomputable def elimParent (i : Fin n) : Option (Fin n) := by
  classical
  exact if h : (rightN G i).Nonempty then some ((rightN G i).min' h) else none

/-- Children of `j` in the elimination forest: `{c : elimParent c = some j}`. -/
noncomputable def elimChildren (j : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun c ↦ elimParent G c = some j

/-- Roots of the elimination forest: `{r : elimParent r = none}`. -/
noncomputable def elimRoots : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun r ↦ elimParent G r = none

theorem elimParent_some_iff {i p : Fin n} :
    elimParent G i = some p ↔ p ∈ rightN G i ∧ ∀ u ∈ rightN G i, p ≤ u := by
  classical
  unfold elimParent
  by_cases h : (rightN G i).Nonempty
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Finset.min'_mem _ h, fun u hu ↦ Finset.min'_le _ u hu⟩
    · rintro ⟨hp, hmin⟩
      exact le_antisymm (Finset.min'_le _ p hp) (hmin _ (Finset.min'_mem _ h))
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff, not_and]
    intro hp; exact absurd ⟨p, hp⟩ h

theorem elimParent_none_iff {i : Fin n} : elimParent G i = none ↔ rightN G i = ∅ := by
  classical
  unfold elimParent
  by_cases h : (rightN G i).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc ↦ Option.some_ne_none _ hc |>.elim, fun he ↦ absurd he h.ne_empty⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp h, fun _ ↦ rfl⟩

theorem mem_elimChildren_iff {c j : Fin n} : c ∈ elimChildren G j ↔ elimParent G c = some j := by
  classical
  simp [elimChildren]

theorem mem_elimRoots_iff {r : Fin n} : r ∈ elimRoots G ↔ elimParent G r = none := by
  classical
  simp [elimRoots]

theorem elimParent_lt {i p : Fin n} (hp : elimParent G i = some p) : i < p :=
  (mem_rightN_iff G).mp ((elimParent_some_iff G).mp hp).1 |>.1

theorem mem_elimChildren_lt {c j : Fin n} (hc : c ∈ elimChildren G j) : c < j :=
  elimParent_lt G ((mem_elimChildren_iff G).mp hc)

/-- **Running-intersection / bag-inclusion property**: if `elimParent i = some p`, then
`R(i) ⊆ insert p (R p)`. -/
theorem rightN_subset_insert_parent (hpeo : IsIdentityPEO G) {i p : Fin n}
    (hp : elimParent G i = some p) : rightN G i ⊆ insert p (rightN G p) := by
  obtain ⟨hpR, hmin⟩ := (elimParent_some_iff G).mp hp
  obtain ⟨hip, hadjip⟩ := (mem_rightN_iff G).mp hpR
  intro u hu
  obtain ⟨hiu, hadjiu⟩ := (mem_rightN_iff G).mp hu
  have hpu : p ≤ u := hmin u hu
  rcases eq_or_lt_of_le hpu with rfl | hlt
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((mem_rightN_iff G).mpr
      ⟨hlt, hpeo i p u hip hiu (ne_of_lt hlt) hadjip hadjiu⟩)

/-- Every `R(i)` is a clique in an identity-PEO graph. -/
theorem rightN_isClique (hpeo : IsIdentityPEO G) (i : Fin n) :
    G.IsClique (rightN G i : Set (Fin n)) := by
  intro a ha b hb hab
  obtain ⟨hia, hadja⟩ := (mem_rightN_iff G).mp ha
  obtain ⟨hib, hadjb⟩ := (mem_rightN_iff G).mp hb
  exact hpeo i a b hia hib hab hadja hadjb

/-- Strict subtree `elimSub G j`: `j` together with all its descendants in the elimination forest,
defined by strong recursion on `j.val`. -/
noncomputable def elimSub : (j : Fin n) → Finset (Fin n)
  | j => insert j ((elimChildren G j).attach.biUnion fun c ↦ elimSub c.1)
termination_by j => j.val
decreasing_by
  exact mem_elimChildren_lt G c.2

theorem elimSub_eq (j : Fin n) :
    elimSub G j = insert j ((elimChildren G j).biUnion (elimSub G)) := by
  rw [elimSub]
  congr 1
  ext x
  simp

theorem mem_elimSub_self (j : Fin n) : j ∈ elimSub G j := by
  rw [elimSub_eq]; exact Finset.mem_insert_self _ _

theorem mem_elimSub_le {j u : Fin n} (hu : u ∈ elimSub G j) : u ≤ j := by
  have hstep : ∀ k (hk : k < n), ∀ u ∈ elimSub G ⟨k, hk⟩, u ≤ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk u hu
      rw [elimSub_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · exact le_rfl
      · have hcj : c < ⟨k, hk⟩ := mem_elimChildren_lt G hc
        exact le_trans (ih c.val hcj c.isLt u huc) (le_of_lt hcj)
  exact hstep j.val j.isLt u hu

theorem mem_elimSub_of_mem_child {c j u : Fin n} (hc : c ∈ elimChildren G j)
    (hu : u ∈ elimSub G c) : u ∈ elimSub G j := by
  rw [elimSub_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hu⟩)

theorem elimSub_subset_of_mem {p k : Fin n} (hpk : p ∈ elimSub G k) :
    elimSub G p ⊆ elimSub G k := by
  have hstep : ∀ t (ht : t < n), p ∈ elimSub G ⟨t, ht⟩ → elimSub G p ⊆ elimSub G ⟨t, ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht hpt x hx
      rw [elimSub_eq, Finset.mem_insert, Finset.mem_biUnion] at hpt
      rcases hpt with rfl | ⟨c, hc, hpc⟩
      · exact hx
      · exact mem_elimSub_of_mem_child G hc (ih c.val (mem_elimChildren_lt G hc) c.isLt hpc hx)
  exact hstep k.val k.isLt hpk

theorem elimSub_disjoint_rightN (j : Fin n) : Disjoint (elimSub G j) (rightN G j) := by
  rw [Finset.disjoint_left]
  intro u hu huR
  exact not_lt_of_ge (mem_elimSub_le G hu) ((mem_rightN_iff G).mp huR).1

theorem self_notMem_biUnion_children (j : Fin n) :
    j ∉ (elimChildren G j).biUnion (elimSub G) := by
  intro h
  obtain ⟨c, hc, hjc⟩ := Finset.mem_biUnion.mp h
  exact not_le_of_gt (mem_elimChildren_lt G hc) (mem_elimSub_le G hjc)

/-- If `u ∈ elimSub G j` and `u ≠ j`, then `elimParent G u = some p` with `p ∈ elimSub G j`. -/
private theorem elimParent_mem_elimSub {j u : Fin n} (hu : u ∈ elimSub G j) (hne : u ≠ j) :
    ∃ p ∈ elimSub G j, elimParent G u = some p := by
  have hstep : ∀ k (hk : k < n), ∀ u ∈ elimSub G ⟨k, hk⟩, u ≠ ⟨k, hk⟩ →
      ∃ p ∈ elimSub G ⟨k, hk⟩, elimParent G u = some p := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk u hu hne
      rw [elimSub_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · exact absurd rfl hne
      · by_cases huc_eq : u = c
        · subst huc_eq
          exact ⟨⟨k, hk⟩, mem_elimSub_self G ⟨k, hk⟩, (mem_elimChildren_iff G).mp hc⟩
        · obtain ⟨p, hp, hpar⟩ := ih c.val (mem_elimChildren_lt G hc) c.isLt u huc huc_eq
          exact ⟨p, mem_elimSub_of_mem_child G hc hp, hpar⟩
  exact hstep j.val j.isLt u hu hne

/-- If `u ∈ elimSub G j` and `u ∈ elimSub G k` with `j ≤ k`, then `j ∈ elimSub G k`. -/
private theorem mem_elimSub_of_mem_both {u j k : Fin n} (hj : u ∈ elimSub G j)
    (hk : u ∈ elimSub G k) (hjk : j ≤ k) : j ∈ elimSub G k := by
  have hstep : ∀ d : ℕ, ∀ u : Fin n, j.val - u.val = d →
      u ∈ elimSub G j → u ∈ elimSub G k → j ∈ elimSub G k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd huj huk
      by_cases huj_eq : u = j
      · subst huj_eq; exact huk
      · obtain ⟨p, hpj, hpar⟩ := elimParent_mem_elimSub G huj huj_eq
        have hup : u < p := elimParent_lt G hpar
        have hp_le : p ≤ j := mem_elimSub_le G hpj
        have huk_ne : u ≠ k := ne_of_lt (lt_of_lt_of_le (lt_of_le_of_ne (mem_elimSub_le G huj)
          huj_eq) hjk)
        obtain ⟨p', hpk, hpar'⟩ := elimParent_mem_elimSub G huk huk_ne
        rw [hpar] at hpar'
        have hpp' : p = p' := Option.some.inj hpar'
        subst hpp'
        exact ih (j.val - p.val) (by omega) p rfl hpj hpk
  exact hstep (j.val - u.val) u rfl hj hk

/-- Distinct children of `j` have pairwise disjoint subtrees. -/
theorem elimSub_disjoint_children {j c₁ c₂ : Fin n} (hc₁ : c₁ ∈ elimChildren G j)
    (hc₂ : c₂ ∈ elimChildren G j) (hne : c₁ ≠ c₂) : Disjoint (elimSub G c₁) (elimSub G c₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rcases le_total c₁ c₂ with hle | hle
  · have hc1_in : c₁ ∈ elimSub G c₂ := mem_elimSub_of_mem_both G h1 h2 hle
    obtain ⟨p, hp, hpar⟩ := elimParent_mem_elimSub G hc1_in hne
    have hpar_j : elimParent G c₁ = some j := (mem_elimChildren_iff G).mp hc₁
    rw [hpar_j] at hpar
    have hpj : p = j := (Option.some.inj hpar).symm
    subst hpj
    exact not_le_of_gt (mem_elimChildren_lt G hc₂) (mem_elimSub_le G hp)
  · have hc2_in : c₂ ∈ elimSub G c₁ := mem_elimSub_of_mem_both G h2 h1 hle
    obtain ⟨p, hp, hpar⟩ := elimParent_mem_elimSub G hc2_in hne.symm
    have hpar_j : elimParent G c₂ = some j := (mem_elimChildren_iff G).mp hc₂
    rw [hpar_j] at hpar
    have hpj : p = j := (Option.some.inj hpar).symm
    subst hpj
    exact not_le_of_gt (mem_elimChildren_lt G hc₁) (mem_elimSub_le G hp)

/-- Distinct roots have pairwise disjoint subtrees. -/
theorem elimSub_disjoint_roots {r₁ r₂ : Fin n} (hr₁ : r₁ ∈ elimRoots G)
    (hr₂ : r₂ ∈ elimRoots G) (hne : r₁ ≠ r₂) : Disjoint (elimSub G r₁) (elimSub G r₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rcases le_total r₁ r₂ with hle | hle
  · have hr1_in : r₁ ∈ elimSub G r₂ := mem_elimSub_of_mem_both G h1 h2 hle
    obtain ⟨p, _, hpar⟩ := elimParent_mem_elimSub G hr1_in hne
    have hnone : elimParent G r₁ = none := (mem_elimRoots_iff G).mp hr₁
    cases hnone.symm.trans hpar
  · have hr2_in : r₂ ∈ elimSub G r₁ := mem_elimSub_of_mem_both G h2 h1 hle
    obtain ⟨p, _, hpar⟩ := elimParent_mem_elimSub G hr2_in hne.symm
    have hnone : elimParent G r₂ = none := (mem_elimRoots_iff G).mp hr₂
    cases hnone.symm.trans hpar

/-- Every vertex belongs to `elimSub G r` for some root `r ∈ elimRoots G`. -/
theorem exists_root_mem_elimSub (u : Fin n) : ∃ r ∈ elimRoots G, u ∈ elimSub G r := by
  have hstep : ∀ d : ℕ, ∀ u : Fin n, n - u.val = d → ∃ r ∈ elimRoots G, u ∈ elimSub G r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd
      cases hpar : elimParent G u with
      | none => exact ⟨u, (mem_elimRoots_iff G).mpr hpar, mem_elimSub_self G u⟩
      | some p =>
        have hup : u < p := elimParent_lt G hpar
        obtain ⟨r, hr, hpr⟩ := ih (n - p.val) (by omega) p rfl
        have huc : u ∈ elimChildren G p := (mem_elimChildren_iff G).mpr hpar
        exact ⟨r, hr, elimSub_subset_of_mem G hpr
          (mem_elimSub_of_mem_child G huc (mem_elimSub_self G u))⟩
  exact hstep (n - u.val) u rfl

/-- If `u < j` and `G.Adj u j`, then `u ∈ elimSub G j`. -/
private theorem mem_elimSub_of_lt_adj (hpeo : IsIdentityPEO G) {u j : Fin n}
    (hlt : u < j) (hadj : G.Adj u j) : u ∈ elimSub G j := by
  have hstep : ∀ d : ℕ, ∀ u : Fin n, j.val - u.val = d → u < j → G.Adj u j → u ∈ elimSub G j := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd hlt hadj
      have hjR : j ∈ rightN G u := (mem_rightN_iff G).mpr ⟨hlt, hadj⟩
      have hne : (rightN G u).Nonempty := ⟨j, hjR⟩
      set p := (rightN G u).min' hne
      have hpar : elimParent G u = some p := by
        classical
        unfold elimParent; rw [dite_eq_left hne]
      have hup : u < p := elimParent_lt G hpar
      have hpj : p ≤ j := Finset.min'_le _ j hjR
      have huc : u ∈ elimChildren G p := (mem_elimChildren_iff G).mpr hpar
      rcases eq_or_lt_of_le hpj with rfl | hlt_pj
      · exact mem_elimSub_of_mem_child G huc (mem_elimSub_self G u)
      · have hpR : p ∈ rightN G u := Finset.min'_mem _ hne
        have hadj_pj : G.Adj p j :=
          hpeo u p j hup hlt (ne_of_lt hlt_pj) ((mem_rightN_iff G).mp hpR).2 hadj
        have hp_in : p ∈ elimSub G j := ih (j.val - p.val) (by omega) p rfl hlt_pj hadj_pj
        exact elimSub_subset_of_mem G hp_in
          (mem_elimSub_of_mem_child G huc (mem_elimSub_self G u))
  exact hstep (j.val - u.val) u rfl hlt hadj

/-- **The Elimination-Tree Separator Theorem**: every edge leaving `elimSub G j` lands in
`rightN G j`. -/
theorem adj_mem_rightN_of_mem_elimSub (hpeo : IsIdentityPEO G) {j u v : Fin n}
    (hu : u ∈ elimSub G j) (hv : v ∉ elimSub G j) (hadj : G.Adj u v) : v ∈ rightN G j := by
  have hstep : ∀ k (hk : k < n), ∀ u v : Fin n,
      u ∈ elimSub G ⟨k, hk⟩ → v ∉ elimSub G ⟨k, hk⟩ → G.Adj u v → v ∈ rightN G ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk u v hu hv hadj
      rw [elimSub_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · rcases lt_trichotomy ⟨k, hk⟩ v with hlt | heq | hgt
        · exact (mem_rightN_iff G).mpr ⟨hlt, hadj⟩
        · exact absurd (heq ▸ mem_elimSub_self G ⟨k, hk⟩) hv
        · exact absurd (mem_elimSub_of_lt_adj G hpeo hgt hadj.symm) hv
      · have hv_notc : v ∉ elimSub G c := fun h ↦ hv (mem_elimSub_of_mem_child G hc h)
        have hvRc : v ∈ rightN G c :=
          ih c.val (mem_elimChildren_lt G hc) c.isLt u v huc hv_notc hadj
        have hsub := rightN_subset_insert_parent G hpeo ((mem_elimChildren_iff G).mp hc) hvRc
        rcases Finset.mem_insert.mp hsub with rfl | hvRj
        · exact absurd (mem_elimSub_self G ⟨k, hk⟩) hv
        · exact hvRj
  exact hstep j.val j.isLt u v hu hv hadj

/-- No edges exist between subtrees of distinct children of `j`. -/
theorem not_adj_of_mem_elimSub_children (hpeo : IsIdentityPEO G) {j c₁ c₂ u v : Fin n}
    (hc₁ : c₁ ∈ elimChildren G j) (hc₂ : c₂ ∈ elimChildren G j) (hne : c₁ ≠ c₂)
    (hu : u ∈ elimSub G c₁) (hv : v ∈ elimSub G c₂) : ¬ G.Adj u v := by
  intro hadj
  have hv_not1 : v ∉ elimSub G c₁ :=
    Finset.disjoint_left.mp (elimSub_disjoint_children G hc₁ hc₂ hne).symm hv
  have hvR := adj_mem_rightN_of_mem_elimSub G hpeo hu hv_not1 hadj
  have hsub := rightN_subset_insert_parent G hpeo ((mem_elimChildren_iff G).mp hc₁) hvR
  have hv_lt_j : v < j := lt_of_le_of_lt (mem_elimSub_le G hv) (mem_elimChildren_lt G hc₂)
  rcases Finset.mem_insert.mp hsub with rfl | hvRj
  · exact lt_irrefl _ hv_lt_j
  · exact lt_asymm hv_lt_j ((mem_rightN_iff G).mp hvRj).1

/-- No edges exist between subtrees of distinct roots. -/
theorem not_adj_of_mem_elimSub_roots (hpeo : IsIdentityPEO G) {r₁ r₂ u v : Fin n}
    (hr₁ : r₁ ∈ elimRoots G) (hr₂ : r₂ ∈ elimRoots G) (hne : r₁ ≠ r₂)
    (hu : u ∈ elimSub G r₁) (hv : v ∈ elimSub G r₂) : ¬ G.Adj u v := by
  intro hadj
  have hv_not1 : v ∉ elimSub G r₁ :=
    Finset.disjoint_left.mp (elimSub_disjoint_roots G hr₁ hr₂ hne).symm hv
  have hvR := adj_mem_rightN_of_mem_elimSub G hpeo hu hv_not1 hadj
  have hemp := (elimParent_none_iff G).mp ((mem_elimRoots_iff G).mp hr₁)
  rw [hemp] at hvR
  exact Finset.notMem_empty _ hvR

/-- Every connected nonempty vertex subset `W` lies inside `elimSub G r` for a unique root `r`. -/
theorem exists_unique_root_subset_elimSub (hpeo : IsIdentityPEO G) {W : Finset (Fin n)}
    (hconn : (G.induce (W : Set (Fin n))).Connected) :
    ∃ r ∈ elimRoots G, W ⊆ elimSub G r := by
  obtain ⟨⟨u₀, hu₀⟩⟩ := hconn.nonempty
  obtain ⟨r, hr, hu₀r⟩ := exists_root_mem_elimSub G u₀
  refine ⟨r, hr, fun v hv ↦ ?_⟩
  obtain ⟨p⟩ := hconn ⟨u₀, hu₀⟩ ⟨v, hv⟩
  have hwalk : ∀ {a b : (W : Set (Fin n))} (q : (G.induce (W : Set (Fin n))).Walk a b),
      a.1 ∈ elimSub G r → b.1 ∈ elimSub G r := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxr
      apply ih
      by_contra hyr
      have hyR := adj_mem_rightN_of_mem_elimSub G hpeo hxr hyr hxy
      rw [(elimParent_none_iff G).mp ((mem_elimRoots_iff G).mp hr)] at hyR
      exact Finset.notMem_empty _ hyR
  exact hwalk p hu₀r

/-- A connected nonempty subset `W ⊆ elimSub G j` with `j ∉ W` lies inside `elimSub G c` for some
child `c ∈ elimChildren G j`. -/
theorem exists_child_subset_elimSub (hpeo : IsIdentityPEO G) {j : Fin n} {W : Finset (Fin n)}
    (hconn : (G.induce (W : Set (Fin n))).Connected) (hsub : W ⊆ elimSub G j) (hj : j ∉ W) :
    ∃ c ∈ elimChildren G j, W ⊆ elimSub G c := by
  obtain ⟨⟨u₀, hu₀⟩⟩ := hconn.nonempty
  have hu₀_in := hsub hu₀
  rw [elimSub_eq, Finset.mem_insert, Finset.mem_biUnion] at hu₀_in
  rcases hu₀_in with rfl | ⟨c, hc, hu₀c⟩
  · exact absurd hu₀ hj
  · refine ⟨c, hc, fun v hv ↦ ?_⟩
    obtain ⟨p⟩ := hconn ⟨u₀, hu₀⟩ ⟨v, hv⟩
    have hwalk : ∀ {a b : (W : Set (Fin n))} (q : (G.induce (W : Set (Fin n))).Walk a b),
        a.1 ∈ elimSub G c → b.1 ∈ elimSub G c := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hxc
        apply ih
        by_contra hyc
        have hyRc := adj_mem_rightN_of_mem_elimSub G hpeo hxc hyc hxy
        have hsubR := rightN_subset_insert_parent G hpeo ((mem_elimChildren_iff G).mp hc) hyRc
        rcases Finset.mem_insert.mp hsubR with heq | hyRj
        · exact hj (heq ▸ y.2)
        · exact Finset.disjoint_left.mp (elimSub_disjoint_rightN G j) (hsub y.2) hyRj
    exact hwalk p hu₀c

/-- **Elimination-tree decomposition of induced trees across children bags**. -/
theorem isInducedTree_union_children_iff (hpeo : IsIdentityPEO G) (j : Fin n)
    {J S : Finset (Fin n)} (hJsub : J ⊆ insert j (rightN G j))
    (hJ1 : 1 ≤ J.card) (hJ2 : J.card ≤ 2)
    (hSsub : S ⊆ (elimChildren G j).biUnion (elimSub G)) :
    IsInducedTree G (J ∪ S) ↔
      ∀ c ∈ elimChildren G j,
        if (J ∩ rightN G c).Nonempty then
          IsInducedTree G ((J ∩ rightN G c) ∪ (S ∩ elimSub G c))
        else
          S ∩ elimSub G c = ∅ := by
  classical
  have hJcl : G.IsClique (J : Set (Fin n)) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp (hJsub ha) with rfl | haR <;>
    rcases Finset.mem_insert.mp (hJsub hb) with rfl | hbR
    · exact absurd rfl hab
    · exact ((mem_rightN_iff G).mp hbR).2
    · exact ((mem_rightN_iff G).mp haR).2.symm
    · exact rightN_isClique G hpeo j haR hbR hab
  have hJtree : ∀ I : Finset (Fin n), I ⊆ J → I.Nonempty → IsInducedTree G I := by
    intro I hIJ hIne
    have hI2 : I.card ≤ 2 := le_trans (Finset.card_le_card hIJ) hJ2
    have hI1 : 1 ≤ I.card := Finset.card_pos.mpr hIne
    have h12 : I.card = 1 ∨ I.card = 2 := by omega
    rcases h12 with hc | hc
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      exact isInducedTree_singleton G a
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      exact isInducedTree_pair (hJcl (hIJ (by simp)) (hIJ (by simp)) hab)
  have hdisjJS : Disjoint J S := by
    rw [Finset.disjoint_left]
    intro x hxJ hxS
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hSsub hxS)
    have hxj : x < j := lt_of_le_of_lt (mem_elimSub_le G hxc) (mem_elimChildren_lt G hc)
    rcases Finset.mem_insert.mp (hJsub hxJ) with rfl | hxR
    · exact lt_irrefl _ hxj
    · exact lt_asymm hxj ((mem_rightN_iff G).mp hxR).1
  have hS_eq : S = (elimChildren G j).biUnion (fun c ↦ S ∩ elimSub G c) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hSsub hx)
      exact ⟨c, hc, hx, hxc⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  have hmem_S_of_child : ∀ {c : Fin n}, c ∈ elimChildren G j →
      ∀ {x : Fin n}, x ∈ J ∪ S → x ∈ elimSub G c → x ∈ S := by
    intro c hc x hxJS hxc
    rcases Finset.mem_union.mp hxJS with hxJ | hxS
    · exfalso
      have hlt : x < j := lt_of_le_of_lt (mem_elimSub_le G hxc) (mem_elimChildren_lt G hc)
      rcases Finset.mem_insert.mp (hJsub hxJ) with rfl | hR
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt ((mem_rightN_iff G).mp hR).1
    · exact hxS
  have hexit : ∀ c (hc : c ∈ elimChildren G j),
      ∀ {a b : ((J ∪ S : Finset (Fin n)) : Set (Fin n))} (ha : a.1 ∈ elimSub G c),
      b.1 ∉ elimSub G c →
      (G.induce ((J ∪ S : Finset (Fin n)) : Set (Fin n))).Walk a b →
      ∃ r : Fin n, ∃ hr : r ∈ J ∩ rightN G c,
        (G.induce (((J ∩ rightN G c) ∪ (S ∩ elimSub G c) : Finset (Fin n)) : Set (Fin n))).Reachable
          ⟨a.1, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hmem_S_of_child hc a.2 ha, ha⟩)⟩
          ⟨r, Finset.mem_union_left _ hr⟩ := by
    intro c hc a b ha hb q
    induction q with
    | nil => exact absurd ha hb
    | @cons x y z hxy q' ih =>
      by_cases hy : y.1 ∈ elimSub G c
      · obtain ⟨r, hr, hreach⟩ := ih hy hb
        have hxS := hmem_S_of_child hc x.2 ha
        have hyS := hmem_S_of_child hc y.2 hy
        have hstep : (G.induce (((J ∩ rightN G c) ∪ (S ∩ elimSub G c) : Finset (Fin n)) :
            Set (Fin n))).Adj
            ⟨x.1, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxS, ha⟩)⟩
            ⟨y.1, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyS, hy⟩)⟩ := hxy
        exact ⟨r, hr, hstep.reachable.trans hreach⟩
      · have hyRc : y.1 ∈ rightN G c := adj_mem_rightN_of_mem_elimSub G hpeo ha hy hxy
        have hyJ : y.1 ∈ J := by
          rcases Finset.mem_union.mp y.2 with hyJ | hyS
          · exact hyJ
          · exfalso
            obtain ⟨c', hc', hyc'⟩ := Finset.mem_biUnion.mp (hSsub hyS)
            have hne : c ≠ c' := fun h ↦ hy (h ▸ hyc')
            exact not_adj_of_mem_elimSub_children G hpeo hc hc' hne ha hyc' hxy
        have hyIR : y.1 ∈ J ∩ rightN G c := Finset.mem_inter.mpr ⟨hyJ, hyRc⟩
        have hxS := hmem_S_of_child hc x.2 ha
        have hstep : (G.induce (((J ∩ rightN G c) ∪ (S ∩ elimSub G c) : Finset (Fin n)) :
            Set (Fin n))).Adj
            ⟨x.1, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxS, ha⟩)⟩
            ⟨y.1, Finset.mem_union_left _ hyIR⟩ := hxy
        exact ⟨y.1, hyIR, hstep.reachable⟩
  let induceEmb : ∀ {A B : Finset (Fin n)}, A ⊆ B →
      G.induce (A : Set (Fin n)) ↪g G.induce (B : Set (Fin n)) :=
    fun {_ B} h ↦ ⟨⟨fun x ↦ ⟨x.1, h x.2⟩,
      fun _ _ hx ↦ Subtype.ext (congrArg (fun z : (B : Set (Fin n)) ↦ z.1) hx)⟩, Iff.rfl⟩
  constructor
  · intro htree c hc
    have htree' := isInducedTree_iff.mp htree
    split_ifs with hne
    · refine isInducedTree_iff.mpr ⟨?_, ?_⟩
      · have hconnI := (isInducedTree_iff.mp
          (hJtree (J ∩ rightN G c) Finset.inter_subset_left hne)).connected
        obtain ⟨r₀, hr₀⟩ := hne
        have : Nonempty (((J ∩ rightN G c) ∪ (S ∩ elimSub G c) : Finset (Fin n)) : Set (Fin n)) :=
          ⟨⟨r₀, Finset.mem_union_left _ hr₀⟩⟩
        have hreach_r0 : ∀ x : (((J ∩ rightN G c) ∪ (S ∩ elimSub G c) : Finset (Fin n)) :
            Set (Fin n)),
            (G.induce (((J ∩ rightN G c) ∪ (S ∩ elimSub G c) : Finset (Fin n)) :
              Set (Fin n))).Reachable x ⟨r₀, Finset.mem_union_left _ hr₀⟩ := by
          rintro ⟨x, hx⟩
          rcases Finset.mem_union.mp hx with hxI | hxSc
          · exact (hconnI ⟨x, hxI⟩ ⟨r₀, hr₀⟩).map (induceEmb Finset.subset_union_left).toHom
          · obtain ⟨hxS, hxc⟩ := Finset.mem_inter.mp hxSc
            have hr0_notc : r₀ ∉ elimSub G c :=
              Finset.disjoint_right.mp (elimSub_disjoint_rightN G c) (Finset.mem_inter.mp hr₀).2
            obtain ⟨q⟩ := htree'.connected ⟨x, Finset.mem_union_right _ hxS⟩
              ⟨r₀, Finset.mem_union_left _ (Finset.mem_inter.mp hr₀).1⟩
            obtain ⟨r, hr, hxr⟩ := hexit c hc hxc hr0_notc q
            have hrr0 := (hconnI ⟨r, hr⟩ ⟨r₀, hr₀⟩).map
              (induceEmb (B := (J ∩ rightN G c) ∪ (S ∩ elimSub G c)) Finset.subset_union_left).toHom
            exact hxr.trans hrr0
        exact SimpleGraph.Connected.mk fun a b ↦ (hreach_r0 a).trans (hreach_r0 b).symm
      · intro u p hp
        let emb := induceEmb (Finset.union_subset_union Finset.inter_subset_left
          Finset.inter_subset_left : (J ∩ rightN G c) ∪ (S ∩ elimSub G c) ⊆ J ∪ S)
        exact htree'.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨huS, huc⟩ := Finset.mem_inter.mp hu
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      have hj₀_notc : j₀ ∉ elimSub G c := by
        intro h
        have hlt : j₀ < j := lt_of_le_of_lt (mem_elimSub_le G h) (mem_elimChildren_lt G hc)
        rcases Finset.mem_insert.mp (hJsub hj₀) with rfl | hR
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt ((mem_rightN_iff G).mp hR).1
      obtain ⟨q⟩ := htree'.connected ⟨u, Finset.mem_union_right _ huS⟩
        ⟨j₀, Finset.mem_union_left _ hj₀⟩
      obtain ⟨r, hr, _⟩ := hexit c hc huc hj₀_notc q
      exact hne ⟨r, hr⟩
  · intro hall
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    have hJconn := (isInducedTree_iff.mp (hJtree J Subset.rfl hJne)).connected
    obtain ⟨j₀, hj₀⟩ := hJne
    have : Nonempty ((J ∪ S : Finset (Fin n)) : Set (Fin n)) :=
      ⟨⟨j₀, Finset.mem_union_left _ hj₀⟩⟩
    have hconn : (G.induce ((J ∪ S : Finset (Fin n)) : Set (Fin n))).Connected := by
      have hreach_j0 : ∀ x : ((J ∪ S : Finset (Fin n)) : Set (Fin n)),
          (G.induce ((J ∪ S : Finset (Fin n)) : Set (Fin n))).Reachable x
            ⟨j₀, Finset.mem_union_left _ hj₀⟩ := by
        rintro ⟨x, hx⟩
        rcases Finset.mem_union.mp hx with hxJ | hxS
        · exact (hJconn ⟨x, hxJ⟩ ⟨j₀, hj₀⟩).map (induceEmb Finset.subset_union_left).toHom
        · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hSsub hxS)
          have hSpec := hall c hc
          by_cases hne : (J ∩ rightN G c).Nonempty
          · rw [ite_eq_left hne] at hSpec
            obtain ⟨r, hr⟩ := hne
            let emb := induceEmb (Finset.union_subset_union Finset.inter_subset_left
              Finset.inter_subset_left : (J ∩ rightN G c) ∪ (S ∩ elimSub G c) ⊆ J ∪ S)
            have hxr := ((isInducedTree_iff.mp hSpec).connected ⟨x, Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hxS, hxc⟩)⟩ ⟨r, Finset.mem_union_left _ hr⟩).map emb.toHom
            have hrj := (hJconn ⟨r, (Finset.mem_inter.mp hr).1⟩ ⟨j₀, hj₀⟩).map
              (induceEmb (B := J ∪ S) Finset.subset_union_left).toHom
            exact hxr.trans hrj
          · rw [ite_eq_right hne] at hSpec
            have : x ∈ S ∩ elimSub G c := Finset.mem_inter.mpr ⟨hxS, hxc⟩
            rw [hSpec] at this; exact absurd this (Finset.notMem_empty _)
      exact SimpleGraph.Connected.mk fun a b ↦ (hreach_j0 a).trans (hreach_j0 b).symm
    rw [isInducedTree_iff, SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hcard_set : ∀ T : Finset (Fin n), Nat.card (T : Set (Fin n)) = T.card := by
      intro T; rw [Nat.card_eq_fintype_card]; simp
    have hcard_ind : ∀ T : Finset (Fin n),
        Nat.card (G.induce (T : Set (Fin n))).edgeSet =
          (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T).card := by
      intro T
      rw [Nat.card_eq_fintype_card]
      let f : (G.induce (T : Set (Fin n))).edgeSet ↪
          {e : Sym2 (Fin n) // e ∈ G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T} :=
        ⟨fun e ↦ ⟨Sym2.map Subtype.val e.1, by
            refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, fun v hv ↦ ?_⟩
            · rcases e with ⟨e, he⟩
              induction e using Sym2.ind with
              | _ a b => exact he
            · obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hv; exact a.2⟩,
          fun e₁ e₂ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective
            (congrArg Subtype.val h))⟩
      have hsurj : Function.Surjective f := by
        rintro ⟨e, he⟩
        obtain ⟨heG, heT⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∈ T := heT a (Sym2.mem_mk_left a b)
          have hb : b ∈ T := heT b (Sym2.mem_mk_right a b)
          have hab : G.Adj a b := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG)
          exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩, Subtype.ext rfl⟩
      have hcard_eq := Fintype.card_of_bijective ⟨f.injective, hsurj⟩
      rw [hcard_eq, Fintype.card_coe]
    have htree_edge : ∀ T : Finset (Fin n), IsInducedTree G T →
        (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T).card + 1 = T.card := by
      intro T hT
      have h := (SimpleGraph.isTree_iff_connected_and_card.mp (isInducedTree_iff.mp hT)).2
      rw [hcard_ind T, hcard_set T] at h
      exact h
    let Eset (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
      G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
    let Ec (c : Fin n) : Finset (Sym2 (Fin n)) :=
      Eset ((J ∩ rightN G c) ∪ (S ∩ elimSub G c)) \ Eset (J ∩ rightN G c)
    have hEc_card : ∀ c ∈ elimChildren G j, (Ec c).card = (S ∩ elimSub G c).card := by
      intro c hc
      have hSpec := hall c hc
      by_cases hne : (J ∩ rightN G c).Nonempty
      · rw [ite_eq_left hne] at hSpec
        have hsubE : Eset (J ∩ rightN G c) ⊆ Eset ((J ∩ rightN G c) ∪ (S ∩ elimSub G c)) := by
          intro e he
          obtain ⟨heG, heT⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨heG, fun v hv ↦ Finset.mem_union_left _ (heT v hv)⟩
        have h1 : (Eset ((J ∩ rightN G c) ∪ (S ∩ elimSub G c))).card + 1 =
            ((J ∩ rightN G c) ∪ (S ∩ elimSub G c)).card := htree_edge _ hSpec
        have h2 : (Eset (J ∩ rightN G c)).card + 1 = (J ∩ rightN G c).card :=
          htree_edge _ (hJtree (J ∩ rightN G c) Finset.inter_subset_left hne)
        have hdisj_c : Disjoint (J ∩ rightN G c) (S ∩ elimSub G c) :=
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisjJS
        have hcard_u := Finset.card_union_of_disjoint hdisj_c
        have hcard_sdiff : (Ec c).card + (Eset (J ∩ rightN G c)).card =
            (Eset ((J ∩ rightN G c) ∪ (S ∩ elimSub G c))).card :=
          Finset.card_sdiff_add_card_eq_card hsubE
        omega
      · rw [ite_eq_right hne] at hSpec
        have hcard0 : (S ∩ elimSub G c).card = 0 := by rw [hSpec]; rfl
        have hE0 : Ec c = ∅ := by simp [Ec, hSpec]
        rw [hE0, Finset.card_empty, hcard0]
    have hE_part : Eset (J ∪ S) = Eset J ∪ (elimChildren G j).biUnion Ec := by
      ext e
      simp only [Eset, Ec, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff,
        Finset.mem_filter]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨heG, hab⟩
          have ha := hab a (Sym2.mem_mk_left a b)
          have hb := hab b (Sym2.mem_mk_right a b)
          have hadj_ab : G.Adj a b := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG)
          by_cases haJ : a ∈ J <;> by_cases hbJ : b ∈ J
          · left; refine ⟨heG, fun v hv ↦ ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
          · right
            have hbS : b ∈ S := hb.resolve_left hbJ
            obtain ⟨c, hc, hbc⟩ := Finset.mem_biUnion.mp (hSsub hbS)
            have ha_notc : a ∉ elimSub G c := by
              intro hac
              have hlt : a < j := lt_of_le_of_lt (mem_elimSub_le G hac) (mem_elimChildren_lt G hc)
              rcases Finset.mem_insert.mp (hJsub haJ) with rfl | haR
              · exact lt_irrefl _ hlt
              · exact lt_asymm hlt ((mem_rightN_iff G).mp haR).1
            have haRc := adj_mem_rightN_of_mem_elimSub G hpeo hbc ha_notc hadj_ab.symm
            refine ⟨c, hc, ⟨heG, fun v hv ↦ ?_⟩, fun ⟨_, hall'⟩ ↦
              hbJ (Finset.mem_inter.mp (hall' b (Sym2.mem_mk_right a b))).1⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Or.inl (Finset.mem_inter.mpr ⟨haJ, haRc⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨hbS, hbc⟩)
          · right
            have haS : a ∈ S := ha.resolve_left haJ
            obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp (hSsub haS)
            have hb_notc : b ∉ elimSub G c := by
              intro hbc
              have hlt : b < j := lt_of_le_of_lt (mem_elimSub_le G hbc) (mem_elimChildren_lt G hc)
              rcases Finset.mem_insert.mp (hJsub hbJ) with rfl | hbR
              · exact lt_irrefl _ hlt
              · exact lt_asymm hlt ((mem_rightN_iff G).mp hbR).1
            have hbRc := adj_mem_rightN_of_mem_elimSub G hpeo hac hb_notc hadj_ab
            refine ⟨c, hc, ⟨heG, fun v hv ↦ ?_⟩, fun ⟨_, hall'⟩ ↦
              haJ (Finset.mem_inter.mp (hall' a (Sym2.mem_mk_left a b))).1⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Or.inr (Finset.mem_inter.mpr ⟨haS, hac⟩)
            · exact Or.inl (Finset.mem_inter.mpr ⟨hbJ, hbRc⟩)
          · right
            have haS : a ∈ S := ha.resolve_left haJ
            have hbS : b ∈ S := hb.resolve_left hbJ
            obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp (hSsub haS)
            obtain ⟨c', hc', hbc'⟩ := Finset.mem_biUnion.mp (hSsub hbS)
            have hcc' : c = c' := by
              by_contra hne
              exact not_adj_of_mem_elimSub_children G hpeo hc hc' hne hac hbc' hadj_ab
            subst hcc'
            refine ⟨c, hc, ⟨heG, fun v hv ↦ ?_⟩, fun ⟨_, hall'⟩ ↦
              haJ (Finset.mem_inter.mp (hall' a (Sym2.mem_mk_left a b))).1⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Or.inr (Finset.mem_inter.mpr ⟨haS, hac⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨hbS, hbc'⟩)
        · rintro (⟨heG, h⟩ | ⟨c, _, ⟨heG, h⟩, _⟩)
          · exact ⟨heG, fun v hv ↦ Or.inl (h v hv)⟩
          · refine ⟨heG, fun v hv ↦ ?_⟩
            rcases h v hv with h1 | h2
            · exact Or.inl (Finset.mem_inter.mp h1).1
            · exact Or.inr (Finset.mem_inter.mp h2).1
    have hE_disj_J : Disjoint (Eset J) ((elimChildren G j).biUnion Ec) := by
      rw [Finset.disjoint_left]
      intro e heJ heC
      obtain ⟨heG, hallJ⟩ := Finset.mem_filter.mp heJ
      obtain ⟨c, _, hce⟩ := Finset.mem_biUnion.mp heC
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp hce
      obtain ⟨_, hall1⟩ := Finset.mem_filter.mp he1
      refine he2 (Finset.mem_filter.mpr ⟨heG, fun v hv ↦ ?_⟩)
      rcases Finset.mem_union.mp (hall1 v hv) with hv1 | hv2
      · exact hv1
      · exact absurd (Finset.mem_inter.mp hv2).1
          (Finset.disjoint_left.mp hdisjJS (hallJ v hv))
    have hEc_disj : Set.PairwiseDisjoint (elimChildren G j : Set (Fin n)) Ec := by
      intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨hf1, hnot1⟩ := Finset.mem_sdiff.mp he1
      obtain ⟨heG, hall1⟩ := Finset.mem_filter.mp hf1
      obtain ⟨hf2, _⟩ := Finset.mem_sdiff.mp he2
      obtain ⟨_, hall2⟩ := Finset.mem_filter.mp hf2
      have hex : ∃ v ∈ e, v ∈ S ∩ elimSub G c₁ := by
        by_contra hno
        push Not at hno
        refine hnot1 (Finset.mem_filter.mpr ⟨heG, fun v hv ↦ ?_⟩)
        exact (Finset.mem_union.mp (hall1 v hv)).resolve_right (hno v hv)
      obtain ⟨v, hve, hv1⟩ := hex
      rcases Finset.mem_union.mp (hall2 v hve) with hvJ | hv2
      · exact Finset.disjoint_left.mp hdisjJS (Finset.mem_inter.mp hvJ).1
          (Finset.mem_inter.mp hv1).1
      · exact Finset.disjoint_left.mp (elimSub_disjoint_children G hc₁ hc₂ hne)
          (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
    have hS_disj : Set.PairwiseDisjoint (elimChildren G j : Set (Fin n))
        (fun c ↦ S ∩ elimSub G c) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (elimSub_disjoint_children G hc₁ hc₂ hne)
    rw [hcard_ind (J ∪ S), hcard_set (J ∪ S)]
    change (Eset (J ∪ S)).card + 1 = (J ∪ S).card
    rw [hE_part, Finset.card_union_of_disjoint hE_disj_J, Finset.card_biUnion hEc_disj,
      Finset.sum_congr rfl hEc_card, Finset.card_union_of_disjoint hdisjJS]
    have hScard : S.card = ∑ c ∈ elimChildren G j, (S ∩ elimSub G c).card := by
      conv_lhs => rw [hS_eq]
      exact Finset.card_biUnion hS_disj
    have hEJ : (Eset J).card + 1 = J.card :=
      htree_edge J (hJtree J Subset.rfl (Finset.card_pos.mp (by omega)))
    omega

/-- **Degree characterization of induced paths**: a finite vertex subset `W` is an induced path
iff it is an induced tree in which every vertex has at most `2` neighbors in `W`. -/
theorem isInducedPath_iff_isInducedTree_and_deg_le_two {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} :
    IsInducedPath G W ↔ IsInducedTree G W ∧ ∀ v ∈ W, (W.filter (G.Adj v)).card ≤ 2 := by
  classical
  constructor
  · intro hP
    refine ⟨hP.isInducedTree, fun v hv ↦ ?_⟩
    obtain ⟨m, hm, ⟨e⟩⟩ := isInducedPath_iff.mp hP
    let i : Fin m := e.symm ⟨v, hv⟩
    let Snb : Finset ℕ := ({i.val - 1, i.val + 1} : Finset ℕ).filter (· < m)
    have hk_lt : ∀ k : {x // x ∈ Snb}, k.1 < m := fun k ↦ (Finset.mem_filter.mp k.2).2
    have hsub : W.filter (G.Adj v) ⊆
        Snb.attach.image (fun k ↦ (e ⟨k.1, hk_lt k⟩).1) := by
      intro u hu
      obtain ⟨huW, hvu⟩ := Finset.mem_filter.mp hu
      let j : Fin m := e.symm ⟨u, huW⟩
      have hij : (pathGraph m).Adj i j := by
        rw [← e.map_rel_iff]
        simpa [i, j] using hvu
      rw [SimpleGraph.pathGraph_adj] at hij
      have hj_mem : j.val ∈ Snb := by
        refine Finset.mem_filter.mpr ⟨?_, j.isLt⟩
        rcases hij with h1 | h2
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))
        · exact Finset.mem_insert.mpr (Or.inl (by omega))
      exact Finset.mem_image.mpr ⟨⟨j.val, hj_mem⟩, Finset.mem_attach _ _, by simp [j]⟩
    calc (W.filter (G.Adj v)).card
        ≤ (Snb.attach.image (fun k ↦ (e ⟨k.1, hk_lt k⟩).1)).card :=
          Finset.card_le_card hsub
      _ ≤ Snb.attach.card := Finset.card_image_le
      _ = Snb.card := Finset.card_attach
      _ ≤ ({i.val - 1, i.val + 1} : Finset ℕ).card := Finset.card_filter_le _ _
      _ ≤ 2 := Finset.card_le_two
  · rintro ⟨htree, hdeg⟩
    have hstep : ∀ k : ℕ, ∀ W : Finset V, W.card = k →
        IsInducedTree G W → (∀ v ∈ W, (W.filter (G.Adj v)).card ≤ 2) → IsInducedPath G W := by
      intro k
      induction k with
      | zero =>
        intro W h0 ht _
        exact absurd (Finset.card_eq_zero.mp h0) ht.nonempty.ne_empty
      | succ k ih =>
        intro W hcard ht hdeg
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
          exact isInducedPath_singleton G v
        · have ht' := isInducedTree_iff.mp ht
          have : Nontrivial (W : Set V) := by
            rw [← Fintype.one_lt_card_iff_nontrivial]
            have hcw : Fintype.card (W : Set V) = W.card := by simp
            omega
          obtain ⟨⟨v, hvW⟩, hdeg1⟩ := ht'.exists_vert_degree_one_of_nontrivial
          have hcard_nb : (W.filter (G.Adj v)).card = 1 := by
            have hbij : (W.filter (G.Adj v)).card =
                ((G.induce (W : Set V)).neighborFinset ⟨v, hvW⟩).card := by
              refine Finset.card_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
              · intro u hu
                exact ((G.induce (W : Set V)).mem_neighborFinset _ _).mpr
                  (Finset.mem_filter.mp hu).2
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · rintro ⟨u, huW⟩ huN
                exact ⟨u, Finset.mem_filter.mpr
                  ⟨huW, ((G.induce (W : Set V)).mem_neighborFinset _ _).mp huN⟩, rfl⟩
            rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hdeg1]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_nb
          have hu_mem : u ∈ W.filter (G.Adj v) := by rw [hu_eq]; simp
          obtain ⟨huW, hvu⟩ := Finset.mem_filter.mp hu_mem
          have hne_uv : u ≠ v := hvu.ne.symm
          let W' : Finset V := W.erase v
          have huW' : u ∈ W' := Finset.mem_erase.mpr ⟨hne_uv, huW⟩
          have hW'card : W'.card = k := by rw [Finset.card_erase_of_mem hvW, hcard]; omega
          have hW'tree : IsInducedTree G W' := by
            rw [isInducedTree_iff, SimpleGraph.isTree_iff_connected_and_card]
            have : Nonempty (W' : Set V) := ⟨⟨u, huW'⟩⟩
            constructor
            · refine SimpleGraph.Connected.mk fun a b ↦ ?_
              obtain ⟨p⟩ := ht'.connected ⟨a.1, Finset.mem_of_mem_erase a.2⟩
                ⟨b.1, Finset.mem_of_mem_erase b.2⟩
              let q := p.toPath
              have hv_not_q : (⟨v, hvW⟩ : (W : Set V)) ∉ q.1.support := by
                intro hmem
                have hne_a : (⟨v, hvW⟩ : (W : Set V)) ≠ ⟨a.1, Finset.mem_of_mem_erase a.2⟩ :=
                  fun h ↦ (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
                have hne_b : (⟨v, hvW⟩ : (W : Set V)) ≠ ⟨b.1, Finset.mem_of_mem_erase b.2⟩ :=
                  fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
                have htwo : ∀ {x y : (W : Set V)} (w : (G.induce (W : Set V)).Walk x y),
                    w.IsPath → (⟨v, hvW⟩ : (W : Set V)) ∈ w.support →
                    (⟨v, hvW⟩ : (W : Set V)) ≠ x → (⟨v, hvW⟩ : (W : Set V)) ≠ y →
                    ∃ z₁ z₂ : (W : Set V), z₁ ≠ z₂ ∧
                      (G.induce (W : Set V)).Adj ⟨v, hvW⟩ z₁ ∧
                      (G.induce (W : Set V)).Adj ⟨v, hvW⟩ z₂ := by
                  intro x y w
                  induction w with
                  | nil => intro _ hm hnx _; exact absurd (List.mem_singleton.mp hm) hnx
                  | @cons x y z hxy w' ih =>
                    intro hpath hm hnx hnz
                    have hm' : (⟨v, hvW⟩ : (W : Set V)) ∈ w'.support := by
                      rcases List.mem_cons.mp hm with h | h
                      · exact absurd h hnx
                      · exact h
                    by_cases hvy : (⟨v, hvW⟩ : (W : Set V)) = y
                    · cases w' with
                      | nil => exact absurd hvy hnz
                      | @cons _ t _ hyt w'' =>
                        refine ⟨x, t, ?_, hvy ▸ hxy.symm, hvy ▸ hyt⟩
                        intro hxt
                        subst hxt
                        have hx_not := (List.nodup_cons.mp hpath.support_nodup).1
                        exact hx_not (List.mem_cons_of_mem _
                          (SimpleGraph.Walk.start_mem_support w''))
                    · exact ih hpath.of_cons hm' hvy hnz
                obtain ⟨z₁, z₂, hz12, ha1, ha2⟩ := htwo q.1 q.2 hmem hne_a hne_b
                have hz1 : z₁.1 ∈ W.filter (G.Adj v) := Finset.mem_filter.mpr ⟨z₁.2, ha1⟩
                have hz2 : z₂.1 ∈ W.filter (G.Adj v) := Finset.mem_filter.mpr ⟨z₂.2, ha2⟩
                rw [hu_eq, Finset.mem_singleton] at hz1 hz2
                exact hz12 (Subtype.ext (hz1.trans hz2.symm))
              have hlift : ∀ {x y : (W : Set V)} (w : (G.induce (W : Set V)).Walk x y),
                  (⟨v, hvW⟩ : (W : Set V)) ∉ w.support →
                  ∀ (hx : x.1 ∈ W') (hy : y.1 ∈ W'),
                    (G.induce (W' : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
                intro x y w
                induction w with
                | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
                | @cons x y z hxy w' ih =>
                  intro hnot hx hz
                  have hy_ne : y.1 ≠ v := fun h ↦ hnot (List.mem_cons_of_mem _
                    (by rw [show (⟨v, hvW⟩ : (W : Set V)) = y from Subtype.ext h.symm];
                        exact SimpleGraph.Walk.start_mem_support _))
                  have hy' : y.1 ∈ W' := Finset.mem_erase.mpr ⟨hy_ne, y.2⟩
                  have hstep : (G.induce (W' : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy'⟩ := hxy
                  exact hstep.reachable.trans
                    (ih (fun h ↦ hnot (List.mem_cons_of_mem _ h)) hy' hz)
              exact hlift q.1 hv_not_q a.2 b.2
            · have htot := (SimpleGraph.isTree_iff_connected_and_card.mp ht').2
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at htot ⊢
              have hcw : Fintype.card (W : Set V) = W.card := by simp
              have hcw' : Fintype.card (W' : Set V) = W'.card := by simp
              rw [hcw] at htot; rw [hcw']
              let e0 : (G.induce (W : Set V)).edgeSet := ⟨s(⟨v, hvW⟩, ⟨u, huW⟩), hvu⟩
              let embV : ↥(W' : Set V) → ↥(W : Set V) :=
                fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
              have hembV : Function.Injective embV :=
                fun _ _ h' ↦ Subtype.ext (congrArg (fun z : ↥(W : Set V) ↦ z.1) h')
              let f : (G.induce (W' : Set V)).edgeSet ↪
                  {e : (G.induce (W : Set V)).edgeSet // e ≠ e0} :=
                ⟨fun e ↦ ⟨⟨Sym2.map embV e.1, by
                    rcases e with ⟨e, he⟩
                    induction e using Sym2.ind with | _ a b => exact he⟩, by
                    intro heq
                    have hval : Sym2.map embV e.1 = s(⟨v, hvW⟩, ⟨u, huW⟩) :=
                      congrArg Subtype.val heq
                    have hmem : (⟨v, hvW⟩ : (W : Set V)) ∈ s(⟨v, hvW⟩, ⟨u, huW⟩) :=
                      Sym2.mem_mk_left _ _
                    rw [← hval] at hmem
                    obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hmem
                    exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hx)⟩,
                  fun e₁ e₂ h ↦ Subtype.ext (Sym2.map.injective hembV
                    (congrArg (fun x ↦ x.1.1) h))⟩
              have hsurj : Function.Surjective f := by
                rintro ⟨⟨e, he⟩, hne0⟩
                induction e using Sym2.ind with
                | _ a b =>
                  have ha_ne : a.1 ≠ v := by
                    intro hav
                    have hbu : b.1 ∈ W.filter (G.Adj v) :=
                      Finset.mem_filter.mpr ⟨b.2, hav ▸ he⟩
                    rw [hu_eq, Finset.mem_singleton] at hbu
                    exact hne0 (Subtype.ext (by
                      have hae : a = ⟨v, hvW⟩ := Subtype.ext hav
                      have hbe : b = ⟨u, huW⟩ := Subtype.ext hbu
                      simp [e0, hae, hbe]))
                  have hb_ne : b.1 ≠ v := by
                    intro hbv
                    have hau : a.1 ∈ W.filter (G.Adj v) :=
                      Finset.mem_filter.mpr ⟨a.2, hbv ▸ he.symm⟩
                    rw [hu_eq, Finset.mem_singleton] at hau
                    exact hne0 (Subtype.ext (by
                      have hae : a = ⟨u, huW⟩ := Subtype.ext hau
                      have hbe : b = ⟨v, hvW⟩ := Subtype.ext hbv
                      simp [e0, hae, hbe, Sym2.eq_swap]))
                  refine ⟨⟨s(⟨a.1, Finset.mem_erase.mpr ⟨ha_ne, a.2⟩⟩,
                    ⟨b.1, Finset.mem_erase.mpr ⟨hb_ne, b.2⟩⟩), he⟩, ?_⟩
                  ext; rfl
              have hcard_e := Fintype.card_of_bijective ⟨f.injective, hsurj⟩
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard_e
              omega
          have hW'deg : ∀ x ∈ W', (W'.filter (G.Adj x)).card ≤ 2 := by
            intro x hx
            exact le_trans (Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.erase_subset v W)))
              (hdeg x (Finset.mem_of_mem_erase hx))
          have hP' : IsInducedPath G W' := ih W' hW'card hW'tree hW'deg
          have hudeg' : (W'.filter (G.Adj u)).card ≤ 1 := by
            have hv_in : v ∈ W.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvW, hvu.symm⟩
            have hfilt : W'.filter (G.Adj u) = (W.filter (G.Adj u)).erase v := by
              ext x; simp [W', and_assoc]
            rw [hfilt, Finset.card_erase_of_mem hv_in]
            have := hdeg u huW
            omega
          have hu_ext : IsPathExtremity G W' u := by
            rw [isPathExtremity_iff]
            refine ⟨huW', fun a ha b hb hua hub ↦ Finset.card_le_one.mp hudeg'
              a (Finset.mem_filter.mpr ⟨ha, hua⟩) b (Finset.mem_filter.mpr ⟨hb, hub⟩)⟩
          have hW_eq : W = insert v W' := (Finset.insert_erase hvW).symm
          rw [hW_eq]
          refine isInducedPath_insert_of_unique_neighbor_extremity hP'
            (Finset.notMem_erase v W) hu_ext hvu ?_
          intro x hxW' hxv
          have hx_in : x ∈ W.filter (G.Adj v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hxW', hxv⟩
          rw [hu_eq, Finset.mem_singleton] at hx_in
          exact hx_in
    exact hstep W.card W rfl htree hdeg

end ElimForest

/-! ### Net-Weight Additivity Across Elimination-Tree Children -/

theorem netWeight_biUnion_children (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) (j : Fin inst.g.n)
    {J S : Finset (Fin inst.g.n)} (hJsub : J ⊆ insert j (rightN inst.g.graph j))
    (hSsub : S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph)) :
    netWeight inst S J =
      ∑ c ∈ elimChildren inst.g.graph j,
        netWeight inst (S ∩ elimSub inst.g.graph c) (J ∩ rightN inst.g.graph c) := by
  have hS_eq : S = (elimChildren inst.g.graph j).biUnion (fun c ↦ S ∩ elimSub inst.g.graph c) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hx ↦ let ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hSsub hx); ⟨c, hc, hx, hxc⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hS_disj : Set.PairwiseDisjoint (elimChildren inst.g.graph j : Set (Fin inst.g.n))
      (fun c ↦ S ∩ elimSub inst.g.graph c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (elimSub_disjoint_children inst.g.graph hc₁ hc₂ hne)
  rw [netWeight_eq, inducedSubgraphWeight_eq]
  simp_rw [netWeight_eq, inducedSubgraphWeight_eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · conv_lhs => rw [hS_eq]
      exact Finset.sum_biUnion hS_disj
    · conv_lhs => rw [hS_eq]
      rw [Finset.sum_biUnion hS_disj]
      refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun u hu ↦ ?_
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hvS, huv, hadj⟩
        have hvS' : v ∈ S := hS_eq.symm ▸ hvS
        obtain ⟨c', hc', hvc'⟩ := Finset.mem_biUnion.mp (hSsub hvS')
        have hcc' : c = c' := by
          by_contra hne
          exact not_adj_of_mem_elimSub_children inst.g.graph hpeo hc hc' hne
            (Finset.mem_inter.mp hu).2 hvc' hadj
        subst hcc'
        exact ⟨⟨hvS', hvc'⟩, huv, hadj⟩
      · rintro ⟨⟨hvS, _⟩, huv, hadj⟩
        exact ⟨hS_eq ▸ hvS, huv, hadj⟩
  · conv_lhs => rw [hS_eq]
    rw [Finset.sum_biUnion hS_disj]
    refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨haJ, hadj⟩
      have ha_notc : a ∉ elimSub inst.g.graph c := by
        intro hac
        have hlt : a < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph hac)
          (mem_elimChildren_lt inst.g.graph hc)
        rcases Finset.mem_insert.mp (hJsub haJ) with rfl | haR
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt ((mem_rightN_iff inst.g.graph).mp haR).1
      exact ⟨⟨haJ, adj_mem_rightN_of_mem_elimSub inst.g.graph hpeo (Finset.mem_inter.mp hu).2
        ha_notc hadj⟩, hadj⟩
    · rintro ⟨⟨haJ, _⟩, hadj⟩
      exact ⟨haJ, hadj⟩

end Papers.arxiv_2512_08554
