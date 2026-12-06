module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.RootedDefs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2508_21749.RootedTreeEquiv
import Papers.arxiv_2508_21749.Bounds

/-!
# Counting Rooted Binary Phylogenetic Networks (`prop:num-networks`)

Formalizes the rooted network enumeration in Section 3 of Weller and Zeh, *When Many Trees
Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure* (`arXiv:2508.21749v3`):
`reticFinset`, `CutChoice`, `canonCut`, `RetLabTuple`, `RetLabIso`, `cl_phi_injective`,
`RetLabNet`, `tauMap`, `tauMap_injective`, `card_rootedNetwork_le`, and `prop_num_networks`.

## Source correspondence (`main.tex`, `arXiv:2508.21749v3`)

- Claim 1 (`cl:phi-injective`, `main.tex:806-841`): `cl_phi_injective`.
- Proposition 6 (`prop:num-networks`, `main.tex:585-855`): `prop_num_networks`, `tauMap`,
  `tauMap_injective`, `card_rootedNetwork_mul_factorial_le`.
-/

public section

open Finset Function Relation
open scoped Nat

namespace Papers.arxiv_2508_21749

/-! ### 1. Reticulation-Labelled Networks and Tree Injection -/
section ReticLabelling

/-- Finite set of reticulation vertices (`inDegree = 2`) in a concrete rooted network. -/
noncomputable def reticFinset {n : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork n V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ R.adj.inDegree v = 2

@[simp] theorem mem_reticFinset {n : ℕ} {V : Type*} [Fintype V]
    {R : RawRootedNetwork n V} {v : V} : v ∈ reticFinset R ↔ R.adj.inDegree v = 2 := by
  classical simp [reticFinset]

@[simp] theorem card_reticFinset {n : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork n V) : (reticFinset R).card = R.reticCount := by
  classical rw [R.reticCount_def, reticFinset]

/-- Choice of one incoming parent (`cut` arc) at every reticulation vertex of `R`. -/
@[ext]
structure CutChoice {n : ℕ} {V : Type*} [Fintype V] (R : RawRootedNetwork n V) where
  /-- Selected incoming parent of a reticulation `v`. -/
  cut : (v : V) → R.adj.inDegree v = 2 → V
  /-- The selected parent indeed has an arc into `v`. -/
  cut_adj : ∀ v (hv : R.adj.inDegree v = 2), R.adj.Adj (cut v hv) v

noncomputable instance CutChoice.instNonempty {n : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork n V) : Nonempty (CutChoice R) := by
  classical
  have hex : ∀ v, R.adj.inDegree v = 2 → ∃ u, R.adj.Adj u v :=
    fun _ hv ↦ Digraph.inDegree_pos_iff.mp (by omega)
  exact ⟨⟨fun v hv ↦ (hex v hv).choose, fun v hv ↦ (hex v hv).choose_spec⟩⟩

/-- Canonical switching (choice of cut parents) fixed on the representative of each `N`. -/
noncomputable def canonCut {n r : ℕ} (N : RootedNetwork n r) : CutChoice N.rep.1 :=
  Classical.choice (CutChoice.instNonempty N.rep.1)

/-- Pair of a rooted network class `N` and a bijection from its reticulations to `Fin r`. -/
abbrev RetLabTuple (n r : ℕ) : Type := (N : RootedNetwork n r) × (reticFinset N.rep.1 ≃ Fin r)

theorem card_retLabTuple (n r : ℕ) :
    Fintype.card (RetLabTuple n r) = Fintype.card (RootedNetwork n r) * r ! := by
  classical
  rw [Fintype.card_sigma, Finset.sum_congr rfl fun N _ ↦ ?_, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  have hc : Fintype.card (reticFinset N.rep.1) = Fintype.card (Fin r) := by
    rw [Fintype.card_coe, card_reticFinset, N.rep.2, Fintype.card_fin]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hc) (.refl _)),
    Fintype.card_perm, Fintype.card_fin]

/-- Isomorphism of reticulation-labelled tuples preserving graph structure, leaf labels,
canonical cut edges, and reticulation permutations. -/
@[ext]
structure RetLabIso {n r : ℕ} (t₁ t₂ : RetLabTuple n r) where
  /-- Underlying digraph isomorphism between representatives. -/
  toDigraphIso : t₁.1.rep.1.adj.Iso t₂.1.rep.1.adj
  /-- Preservation of leaf labels. -/
  leafLab_map : ∀ v, t₂.1.rep.1.leafLab (toDigraphIso v) = t₁.1.rep.1.leafLab v
  /-- Preservation of the fixed cut parent at every reticulation. -/
  cut_map : ∀ v (hv : t₁.1.rep.1.adj.inDegree v = 2),
    toDigraphIso ((canonCut t₁.1).cut v hv) =
      (canonCut t₂.1).cut (toDigraphIso v) (by rw [toDigraphIso.inDegree_eq, hv])
  /-- Preservation of the reticulation-labelling bijection. -/
  perm_map : ∀ v : reticFinset t₁.1.rep.1,
    t₂.2 ⟨toDigraphIso v.1, mem_reticFinset.mpr
      (by rw [toDigraphIso.inDegree_eq, mem_reticFinset.mp v.2])⟩ = t₁.2 v

namespace RetLabIso

/-- Reflexive reticulation-labelled isomorphism. -/
def refl {n r : ℕ} (t : RetLabTuple n r) : RetLabIso t t where
  toDigraphIso := RelIso.refl _; leafLab_map _ := rfl; cut_map _ _ := rfl; perm_map _ := rfl

/-- Symmetric reticulation-labelled isomorphism. -/
def symm {n r : ℕ} {t₁ t₂ : RetLabTuple n r} (iso : RetLabIso t₁ t₂) : RetLabIso t₂ t₁ where
  toDigraphIso := iso.toDigraphIso.symm
  leafLab_map w := by
    have h := iso.leafLab_map (iso.toDigraphIso.symm w)
    rwa [iso.toDigraphIso.apply_symm_apply, eq_comm] at h
  cut_map w hw := by
    have hv : t₁.1.rep.1.adj.inDegree (iso.toDigraphIso.symm w) = 2 := by
      rw [← iso.toDigraphIso.inDegree_eq, iso.toDigraphIso.apply_symm_apply]; exact hw
    have hc := congrArg iso.toDigraphIso.symm (iso.cut_map _ hv)
    simp only [iso.toDigraphIso.symm_apply_apply, iso.toDigraphIso.apply_symm_apply] at hc
    exact hc.symm
  perm_map w := by
    have hv : t₁.1.rep.1.adj.inDegree (iso.toDigraphIso.symm w.1) = 2 := by
      rw [← iso.toDigraphIso.inDegree_eq, iso.toDigraphIso.apply_symm_apply]
      exact mem_reticFinset.mp w.2
    exact (iso.perm_map ⟨_, mem_reticFinset.mpr hv⟩).symm.trans <|
      congrArg t₂.2 (Subtype.ext (iso.toDigraphIso.apply_symm_apply w.1))

/-- Transitive composition of reticulation-labelled isomorphisms. -/
def trans {n r : ℕ} {t₁ t₂ t₃ : RetLabTuple n r}
    (iso₁ : RetLabIso t₁ t₂) (iso₂ : RetLabIso t₂ t₃) : RetLabIso t₁ t₃ where
  toDigraphIso := iso₁.toDigraphIso.trans iso₂.toDigraphIso
  leafLab_map v := (iso₂.leafLab_map _).trans (iso₁.leafLab_map v)
  cut_map v hv := by
    change iso₂.toDigraphIso (iso₁.toDigraphIso ((canonCut t₁.1).cut v hv)) = _
    rw [iso₁.cut_map v hv, iso₂.cut_map _ (by rw [iso₁.toDigraphIso.inDegree_eq, hv])]; rfl
  perm_map v := (iso₂.perm_map ⟨iso₁.toDigraphIso v.1, mem_reticFinset.mpr
    (by rw [iso₁.toDigraphIso.inDegree_eq, mem_reticFinset.mp v.2])⟩).trans (iso₁.perm_map v)

end RetLabIso

private lemma dag_induction {V : Type*} [Fintype V] (D : Digraph V)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (P : V → Prop) (hstep : ∀ v, (∀ w, D.Adj v w → P w) → P v) (v : V) : P v :=
  (Nat.strong_induction_on
    (motive := fun k ↦ ∀ w, Fintype.card V - (σ w).1 = k → P w) _ fun _ ih w _ ↦
      hstep w fun u hwu ↦ ih _ (by have := hσ hwu; have := (σ u).isLt; omega) u rfl) v rfl

private lemma existsUnique_other_parent {n : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork n V) {v u₀ : V} (hv : R.adj.inDegree v = 2)
    (hu₀ : R.adj.Adj u₀ v) : ∃! u₁ : V, u₁ ≠ u₀ ∧ R.adj.Adj u₁ v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_two] at hv; obtain ⟨a, b, hab, hset⟩ := hv
  have hmem : ∀ x, R.adj.Adj x v ↔ x = a ∨ x = b := fun x ↦ by simpa using Finset.ext_iff.mp hset x
  rcases (hmem u₀).mp hu₀ with rfl | rfl
  · exact ⟨b, ⟨hab.symm, (hmem b).mpr (.inr rfl)⟩, fun u ⟨h, hu⟩ ↦ ((hmem u).mp hu).resolve_left h⟩
  · exact ⟨a, ⟨hab, (hmem a).mpr (.inl rfl)⟩, fun u ⟨h, hu⟩ ↦ ((hmem u).mp hu).resolve_right h⟩

/-- Claim 1 (`cl:phi-injective`, `main.tex:806-841`): any isomorphism of reticulation-labelled
tuples between `t₁` and `t₂` forces `t₁ = t₂` via reverse topological induction. -/
theorem cl_phi_injective {n r : ℕ} {t₁ t₂ : RetLabTuple n r} (iso : RetLabIso t₁ t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨N₁, π₁⟩; rcases t₂ with ⟨N₂, π₂⟩
  have hN : N₁ = N₂ := by
    rw [← RootedNetwork.mk_rep N₁, ← RootedNetwork.mk_rep N₂]
    exact (RootedNetwork.mk_eq_mk_iff N₁.rep.2 N₂.rep.2).mpr ⟨⟨iso.toDigraphIso, iso.leafLab_map⟩⟩
  subst hN; let R := N₁.rep.1; let c := canonCut N₁
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp R.acyclic
  have hfix : ∀ v, iso.toDigraphIso v = v :=
    dag_induction R.adj σ hσ (fun v ↦ iso.toDigraphIso v = v) fun v ih ↦ by
      by_cases hleaf : R.adj.outDegree v = 0
      · exact (R.leaf_eq_of_leafLab_eq ((R.leaf_iff_outDegree_zero v).mpr hleaf)
          (iso.leafLab_map v).symm).symm
      · obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp (Nat.pos_of_ne_zero hleaf)
        have hw := ih w hvw
        have hvw_img : R.adj.Adj (iso.toDigraphIso v) w := by
          have := iso.toDigraphIso.map_rel_iff.mpr hvw; rwa [hw] at this
        have hpos : 0 < R.adj.inDegree w := Digraph.inDegree_pos_iff.mpr ⟨v, hvw⟩
        have := R.binary_in w
        rcases (by omega : R.adj.inDegree w = 1 ∨ R.adj.inDegree w = 2) with hw1 | hw2
        · rw [Digraph.inDegree_def, Set.ncard_eq_one] at hw1; obtain ⟨u, hu⟩ := hw1
          exact (Set.mem_singleton_iff.mp (hu ▸ hvw_img : _ ∈ ({u} : Set _))).trans
            (Set.mem_singleton_iff.mp (hu ▸ hvw : _ ∈ ({u} : Set _))).symm
        · have hc_fix : iso.toDigraphIso (c.cut w hw2) = c.cut w hw2 := by
            have hcm := iso.cut_map w hw2; convert hcm using 2; exact hw.symm
          by_cases hvc : v = c.cut w hw2
          · rw [hvc, hc_fix]
          · obtain ⟨u₁, _, hu₁⟩ := existsUnique_other_parent R hw2 (c.cut_adj w hw2)
            exact (hu₁ _ ⟨fun h ↦ hvc (iso.toDigraphIso.injective (h.trans hc_fix.symm)),
              hvw_img⟩).trans (hu₁ v ⟨hvc, hvw⟩).symm
  have hpi : π₁ = π₂ := by
    ext v; have hp := iso.perm_map v
    rw [show (⟨iso.toDigraphIso v.1, _⟩ : reticFinset R) = v from Subtype.ext (hfix v.1)] at hp
    exact congrArg Fin.val hp.symm
  subst hpi; rfl

/-- Setoid of reticulation-labelled tuples modulo reticulation-labelled isomorphism. -/
def retLabSetoid (n r : ℕ) : Setoid (RetLabTuple n r) where
  r t₁ t₂ := Nonempty (RetLabIso t₁ t₂)
  iseqv := ⟨fun t ↦ ⟨RetLabIso.refl t⟩, fun ⟨i⟩ ↦ ⟨i.symm⟩, fun ⟨i₁⟩ ⟨i₂⟩ ↦ ⟨i₁.trans i₂⟩⟩

/-- Isomorphism classes of reticulation-labelled networks (`\Lambda_{n,r}`). -/
def RetLabNet (n r : ℕ) : Type := Quotient (retLabSetoid n r)

noncomputable instance instFiniteRetLabNet (n r : ℕ) : Finite (RetLabNet n r) :=
  Quotient.finite (retLabSetoid n r)

noncomputable instance instFintypeRetLabNet (n r : ℕ) : Fintype (RetLabNet n r) :=
  Fintype.ofFinite _

/-- Bijection between reticulation-labelled tuples and isomorphism classes (`cl:phi-injective`). -/
noncomputable def retLabTupleEquivRetLabNet (n r : ℕ) : RetLabTuple n r ≃ RetLabNet n r :=
  Equiv.ofBijective (Quotient.mk (retLabSetoid n r))
    ⟨fun _ _ h ↦ let ⟨iso⟩ := Quotient.exact h; cl_phi_injective iso, Quotient.exists_rep⟩

/-- Exact cardinality `|Λ_{n,r}| = |N_{n,r}| * r!` (`main.tex:623`, part (a)). -/
theorem card_retLabNet (n r : ℕ) :
    Fintype.card (RetLabNet n r) = Fintype.card (RootedNetwork n r) * r ! := by
  rw [← Fintype.card_congr (retLabTupleEquivRetLabNet n r), card_retLabTuple]

private abbrev TauVert (n r : ℕ) : Type := Fin (2 * n + 2 * r - 1) ⊕ Fin r ⊕ Fin r

private def cutTarget {n r : ℕ} (t : RetLabTuple n r) (u v : Fin (2 * n + 2 * r - 1)) : Prop :=
  ∃ hv : t.1.rep.1.adj.inDegree v = 2, u = (canonCut t.1).cut v hv

private def tauAdj {n r : ℕ} (t : RetLabTuple n r) : Digraph (TauVert n r) where
  Adj x y := match x, y with
    | .inl u, .inl v => t.1.rep.1.adj.Adj u v ∧ ¬ cutTarget t u v
    | .inl u, .inr (.inl k) =>
        u = (canonCut t.1).cut (t.2.symm k).1 (mem_reticFinset.mp (t.2.symm k).2)
    | .inl u, .inr (.inr k) => u = (t.2.symm k).1
    | _, _ => False

private noncomputable def tauLeafLab {n r : ℕ} (t : RetLabTuple n r) : TauVert n r → ℕ
  | .inl v => t.1.rep.1.leafLab v
  | .inr (.inl k) => n + 2 * k.1 + 1
  | .inr (.inr k) => n + 2 * k.1 + 2

private lemma inDegree_eq_one_of {α : Type*} [Fintype α] (D : Digraph α) (v a : α)
    (h : ∀ u, D.Adj u v ↔ u = a) : D.inDegree v = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter,
    show Finset.univ.filter (fun u ↦ D.Adj u v) = {a} from by ext u; simp [h],
    Finset.card_singleton]

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] : (Finset.univ.filter P).card =
      (Finset.univ.filter (fun a ↦ P (.inl a))).card +
        (Finset.univ.filter (fun b ↦ P (.inr b))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

private lemma isAcyclic_of_rank {α : Type*} (D : Digraph α) (rank : α → ℕ)
    (hr : ∀ ⦃u v : α⦄, D.Adj u v → rank u < rank v) : D.IsAcyclic := fun v hv ↦ by
  have hlt : ∀ ⦃x y : α⦄, TransGen D.Adj x y → rank x < rank y := fun {x y} h ↦
    by induction h with | single h => exact hr h | tail _ h ih => exact ih.trans (hr h)
  exact lt_irrefl (rank v) (hlt hv)

private lemma tauAdj_inDegree_inl {n r : ℕ} (t : RetLabTuple n r) (w : Fin (2 * n + 2 * r - 1)) :
    (tauAdj t).inDegree (.inl w) = if w = t.1.rep.1.root then 0 else 1 := by
  let R := t.1.rep.1; split_ifs with hroot
  · subst hroot; exact Digraph.inDegree_eq_zero_iff.mpr fun
      | .inl u, hx => R.root_isSource u hx.1
      | .inr (.inl _), hx | .inr (.inr _), hx => False.elim hx
  · have huniq : ∃ u₁, ∀ u, (tauAdj t).Adj (.inl u) (.inl w) ↔ u = u₁ := by
      by_cases hw2 : R.adj.inDegree w = 2
      · obtain ⟨u₁, ⟨hne, hadj⟩, h⟩ :=
          existsUnique_other_parent R hw2 ((canonCut t.1).cut_adj w hw2)
        exact ⟨u₁, fun u ↦ ⟨fun hu ↦ h u ⟨fun hc ↦ hu.2 ⟨hw2, hc⟩, hu.1⟩,
          fun he ↦ he ▸ ⟨hadj, fun ⟨_, hc⟩ ↦ hne hc⟩⟩⟩
      · have h0 : R.adj.inDegree w ≠ 0 :=
          fun h ↦ hroot ((R.isSource_iff_eq_root).mp ((R.isSource_iff_inDegree_zero).mpr h))
        have hw1 : R.adj.inDegree w = 1 := by have := R.binary_in w; omega
        obtain ⟨u₁, hu₁⟩ := Set.ncard_eq_one.mp ((Digraph.inDegree_def _ _).symm.trans hw1)
        have hmem : ∀ u, R.adj.Adj u w ↔ u = u₁ := fun u ↦ by
          change u ∈ R.adj.inNeighborSet w ↔ u = u₁; rw [hu₁, Set.mem_singleton_iff]
        exact ⟨u₁, fun u ↦
          ⟨fun hu ↦ (hmem u).mp hu.1, fun he ↦ ⟨(hmem u).mpr he, fun ⟨h2, _⟩ ↦ hw2 h2⟩⟩⟩
    obtain ⟨u₁, hu₁⟩ := huniq
    refine inDegree_eq_one_of (tauAdj t) (.inl w) (.inl u₁) fun
      | .inl u => (hu₁ u).trans ⟨congrArg Sum.inl, Sum.inl.inj⟩
      | .inr (.inl _) | .inr (.inr _) => by simp [tauAdj]

private lemma tauAdj_inDegree_inr_inl {n r : ℕ} (t : RetLabTuple n r) (k : Fin r) :
    (tauAdj t).inDegree (.inr (.inl k)) = 1 :=
  inDegree_eq_one_of (tauAdj t) _
    (.inl ((canonCut t.1).cut (t.2.symm k).1 (mem_reticFinset.mp (t.2.symm k).2))) fun
    | .inl _ => ⟨congrArg Sum.inl, Sum.inl.inj⟩ | .inr (.inl _) | .inr (.inr _) => by simp [tauAdj]

private lemma tauAdj_inDegree_inr_inr {n r : ℕ} (t : RetLabTuple n r) (k : Fin r) :
    (tauAdj t).inDegree (.inr (.inr k)) = 1 :=
  inDegree_eq_one_of (tauAdj t) _ (.inl (t.2.symm k).1) fun
    | .inl _ => ⟨congrArg Sum.inl, Sum.inl.inj⟩ | .inr (.inl _) | .inr (.inr _) => by simp [tauAdj]

private lemma tauAdj_isSource_iff {n r : ℕ} (t : RetLabTuple n r) (x : TauVert n r) :
    (tauAdj t).IsSource x ↔ x = .inl t.1.rep.1.root := by
  rw [Digraph.isSource_iff_inDegree_eq_zero]; rcases x with w | k | k
  · rw [tauAdj_inDegree_inl]; split_ifs with h <;> simp [h]
  · simp [tauAdj_inDegree_inr_inl]
  · simp [tauAdj_inDegree_inr_inr]

private lemma tauAdj_outDegree_inl {n r : ℕ} (t : RetLabTuple n r) (u : Fin (2 * n + 2 * r - 1)) :
    (tauAdj t).outDegree (.inl u) =
      t.1.rep.1.adj.outDegree u + if t.1.rep.1.adj.inDegree u = 2 then 1 else 0 := by
  classical
  let R := t.1.rep.1; let c := canonCut t.1
  rw [Digraph.outDegree_eq_card_filter, card_filter_sum, card_filter_sum]
  have hcut : (Finset.univ.filter fun k : Fin r ↦ (tauAdj t).Adj (.inl u) (.inr (.inl k))).card =
      (Finset.univ.filter fun w ↦ R.adj.Adj u w ∧ cutTarget t u w).card :=
    Finset.card_bij (fun k _ ↦ (t.2.symm k).1)
      (fun k hk ↦ let hk' : u = c.cut _ (mem_reticFinset.mp (t.2.symm k).2) :=
        (Finset.mem_filter.mp hk).2
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk' ▸ c.cut_adj _ _,
          ⟨mem_reticFinset.mp (t.2.symm k).2, hk'⟩⟩)
      (fun _ _ _ _ h ↦ t.2.symm.injective (Subtype.ext h))
      (fun w hw ↦ by
        obtain ⟨_, hw2, hu⟩ := (Finset.mem_filter.mp hw).2
        let k := t.2 ⟨w, mem_reticFinset.mpr hw2⟩
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          congrArg Subtype.val (t.2.symm_apply_apply _)⟩
        change u = c.cut (t.2.symm k).1 (mem_reticFinset.mp (t.2.symm k).2)
        convert hu using 2; exact congrArg Subtype.val (t.2.symm_apply_apply _))
  have hret : (Finset.univ.filter fun k : Fin r ↦ (tauAdj t).Adj (.inl u) (.inr (.inr k))).card =
      if R.adj.inDegree u = 2 then 1 else 0 := by
    split_ifs with hu2
    · refine Finset.card_eq_one.mpr ⟨t.2 ⟨u, mem_reticFinset.mpr hu2⟩, ?_⟩
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun (h : u = (t.2.symm k).1) ↦ t.2.symm_apply_eq.mp (Subtype.ext h.symm),
        fun h ↦ by change u = (t.2.symm k).1; rw [h, t.2.symm_apply_apply]⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun k _ (h : u = (t.2.symm k).1) ↦ hu2 (h ▸ mem_reticFinset.mp (t.2.symm k).2)
  have hsum : (Finset.univ.filter fun w ↦ (tauAdj t).Adj (.inl u) (.inl w)).card +
      (Finset.univ.filter fun w ↦ R.adj.Adj u w ∧ cutTarget t u w).card = R.adj.outDegree u := by
    rw [show (Finset.univ.filter fun w ↦ (tauAdj t).Adj (.inl u) (.inl w)) =
        (Finset.univ.filter fun w ↦ R.adj.Adj u w).filter (fun w ↦ ¬ cutTarget t u w) from by
        ext w; simp [R, tauAdj, and_comm],
      show (Finset.univ.filter fun w ↦ R.adj.Adj u w ∧ cutTarget t u w) =
        (Finset.univ.filter fun w ↦ R.adj.Adj u w).filter (fun w ↦ cutTarget t u w) from by
        ext w; simp, add_comm, Finset.card_filter_add_card_filter_not,
      ← Digraph.outDegree_eq_card_filter]
  rw [← add_assoc, hcut, hsum, hret]

private lemma tauAdj_outDegree_inr {n r : ℕ} (t : RetLabTuple n r) (y : Fin r ⊕ Fin r) :
    (tauAdj t).outDegree (.inr y) = 0 := Digraph.outDegree_eq_zero_iff.mpr fun z hz ↦ by
  rcases y with k | k <;> rcases z with w | k' | k' <;> exact False.elim hz

private lemma tauLeafLab_unique_gt {n r : ℕ} {t₁ t₂ : RetLabTuple n r} {x y : TauVert n r}
    {m : ℕ} (h1 : n < m) (hx : tauLeafLab t₁ x = m) (hy : tauLeafLab t₂ y = m) : x = y := by
  rcases x with w | k₁ | k₁ <;> rcases y with w' | k₂ | k₂ <;> dsimp [tauLeafLab] at hx hy <;>
    first | (have := t₁.1.rep.1.leafLab_le w; omega) | (have := t₂.1.rep.1.leafLab_le w'; omega) |
      omega | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega)) |
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

private noncomputable def tauRaw {n r : ℕ} (t : RetLabTuple n r) :
    RawRootedNetwork (n + 2 * r) (TauVert n r) :=
  let R := t.1.rep.1; have hn1 : 1 ≤ n := R.one_le_n_of_nonempty
  have hcard_lt : 1 < Fintype.card (TauVert n r) →
      1 < Fintype.card (Fin (2 * n + 2 * r - 1)) := fun h ↦ by
    simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢; by_contra; omega
  have hout_int : ∀ {u}, u ≠ R.root → R.adj.outDegree u ≠ 0 →
      R.adj.outDegree u + (if R.adj.inDegree u = 2 then 1 else 0) = 2 := fun hu huo ↦ by
    rcases R.degree_dichotomy_internal (fun hs ↦ hu ((R.isSource_iff_eq_root).mp hs)) huo with
      ⟨_, ho2⟩ | ⟨hi2, ho1⟩
    · rw [ho2, ite_eq_right (by omega)]
    · rw [ho1, ite_eq_left hi2]
  { adj := tauAdj t, leafLab := tauLeafLab t
    acyclic := by
      classical
      obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp R.acyclic
      refine isAcyclic_of_rank (tauAdj t)
        (fun | .inl v => (σ v).1 | .inr _ => 2 * n + 2 * r - 1) fun
        | .inl _, .inl _, hab => hσ hab.1
        | .inl u, .inr _, _ => Nat.lt_of_lt_of_eq (σ u).isLt (Fintype.card_fin _)
        | .inr (.inl _), _, hab | .inr (.inr _), _, hab => False.elim hab
    existsUnique_source :=
      ⟨.inl R.root, (tauAdj_isSource_iff t _).mpr rfl, fun _ ↦ (tauAdj_isSource_iff t _).mp⟩
    source_outDegree ρ hρ hcard := by
      obtain rfl := (tauAdj_isSource_iff t ρ).mp hρ
      rw [tauAdj_outDegree_inl, R.inDegree_root, ite_eq_right (by omega), add_zero]
      exact R.source_outDegree R.root R.root_isSource (hcard_lt hcard)
    leaf_iff_outDegree_zero
      | .inl u => by
        change R.leafLab u ≠ 0 ↔ (tauAdj t).outDegree (.inl u) = 0
        rw [tauAdj_outDegree_inl, R.leaf_iff_outDegree_zero u]
        change _ ↔ R.adj.outDegree u + (if R.adj.inDegree u = 2 then 1 else 0) = 0
        exact ⟨fun ho ↦ by rw [ho, ite_eq_right fun h2 ↦ ((R.mem_retic_iff u).mp h2).2.1 ho],
          fun ho ↦ by omega⟩
      | .inr (.inl _) | .inr (.inr _) => by simp [tauLeafLab, tauAdj_outDegree_inr]
    leaf_inDegree
      | .inl u, ho, hcard => by
        rw [tauAdj_outDegree_inl] at ho; change R.adj.outDegree u + _ = 0 at ho
        have hne : u ≠ R.root := fun hr ↦ by
          have := R.source_outDegree R.root R.root_isSource (hcard_lt hcard); rw [hr] at ho; omega
        rw [tauAdj_inDegree_inl, ite_eq_right hne]
      | .inr (.inl k), _, _ => tauAdj_inDegree_inr_inl t k
      | .inr (.inr k), _, _ => tauAdj_inDegree_inr_inr t k
    leafLab_le
      | .inl u => (R.leafLab_le u).trans (Nat.le_add_right n (2 * r))
      | .inr (.inl k) | .inr (.inr k) => by dsimp [tauLeafLab]; have := k.isLt; omega
    existsUnique_leafLab m hm1 hmn := by
      by_cases hle : m ≤ n
      · obtain ⟨v, hv, huniq⟩ := R.existsUnique_leafLab m hm1 hle
        refine ⟨.inl v, hv, fun x hx ↦ ?_⟩
        rcases x with w | k | k
        · exact congrArg Sum.inl (huniq w hx)
        all_goals dsimp [tauLeafLab] at hx; omega
      · let k : Fin r := ⟨(m - (n + 1)) / 2, by omega⟩
        by_cases he : (m - (n + 1)) % 2 = 0
        · refine ⟨.inr (.inl k), ?_, fun _ h ↦ tauLeafLab_unique_gt (t₂ := t) (by omega) h ?_⟩ <;>
            (dsimp [tauLeafLab, k]; omega)
        · refine ⟨.inr (.inr k), ?_, fun _ h ↦ tauLeafLab_unique_gt (t₂ := t) (by omega) h ?_⟩ <;>
            (dsimp [tauLeafLab, k]; omega)
    internal_deg
      | .inl u, hns, ho => by
        rw [tauAdj_isSource_iff] at hns
        have hu : u ≠ R.root := fun h ↦ hns (congrArg Sum.inl h)
        rw [tauAdj_inDegree_inl, ite_eq_right hu]
        change (tauAdj t).outDegree (.inl u) ≠ 0 at ho
        rw [tauAdj_outDegree_inl] at ho ⊢; change R.adj.outDegree u + _ ≠ 0 at ho
        by_cases huo : R.adj.outDegree u = 0
        · rw [huo, ite_eq_right fun h2 ↦ ((R.mem_retic_iff u).mp h2).2.1 huo, add_zero] at ho
          exact (ho rfl).elim
        · exact Or.inl ⟨rfl, le_of_eq (hout_int hu huo).symm⟩
      | .inr (.inl _), _, ho | .inr (.inr _), _, ho => by
        rw [tauAdj_outDegree_inr] at ho; exact (ho rfl).elim
    binary_in
      | .inl _ => by rw [tauAdj_inDegree_inl]; split_ifs <;> omega
      | .inr (.inl _) => by rw [tauAdj_inDegree_inr_inl]; omega
      | .inr (.inr _) => by rw [tauAdj_inDegree_inr_inr]; omega
    binary_out
      | .inl u => by
        rw [tauAdj_outDegree_inl]; change R.adj.outDegree u + _ ≤ 2
        by_cases hu : u = R.root
        · subst hu; rw [R.inDegree_root, ite_eq_right (by omega), add_zero]; exact R.binary_out _
        · by_cases huo : R.adj.outDegree u = 0
          · rw [huo, ite_eq_right fun h2 ↦ ((R.mem_retic_iff u).mp h2).2.1 huo]; omega
          · exact le_of_eq (hout_int hu huo)
      | .inr (.inl _) | .inr (.inr _) => by rw [tauAdj_outDegree_inr]; omega }

private lemma tauRaw_reticCount {n r : ℕ} (t : RetLabTuple n r) : (tauRaw t).reticCount = 0 := by
  classical
  rw [RawRootedNetwork.reticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro (w | k | k) _ (hx : (tauAdj t).inDegree _ = 2)
  · rw [tauAdj_inDegree_inl] at hx; split_ifs at hx; omega
  · rw [tauAdj_inDegree_inr_inl] at hx; omega
  · rw [tauAdj_inDegree_inr_inr] at hx; omega

/-- Injects reticulation-labelled networks `Λ_{n,r}` into `RootedTree (n + 2 * r)`
(`main.tex:746-770`). -/
noncomputable def tauMap {n r : ℕ} : RetLabNet n r → RootedTree (n + 2 * r) :=
  Quotient.lift (fun t ↦ RootedNetwork.mk (tauRaw t) (tauRaw_reticCount t))
    (fun _ _ ⟨iso⟩ ↦ by rw [cl_phi_injective iso])

/-- Injectivity of `tauMap` (`main.tex:760-770`): `t` is uniquely reconstructed from the leaf
pairs `{n + 2*k + 1, n + 2*k + 2}`. -/
theorem tauMap_injective (n r : ℕ) : Function.Injective (tauMap (n := n) (r := r)) := by
  refine Quotient.ind fun t₁ ↦ Quotient.ind fun t₂ heq ↦ ?_
  change RootedNetwork.mk (tauRaw t₁) _ = RootedNetwork.mk (tauRaw t₂) _ at heq
  obtain ⟨ψ⟩ := (RootedNetwork.mk_eq_mk_iff _ _).mp heq
  have hfix_inl : ∀ k : Fin r, ψ.toDigraphIso (.inr (.inl k)) = .inr (.inl k) := fun k ↦
    tauLeafLab_unique_gt (t₂ := t₁) (m := n + 2 * k.1 + 1) (by omega) (ψ.leafLab_map _) rfl
  have hfix_inr : ∀ k : Fin r, ψ.toDigraphIso (.inr (.inr k)) = .inr (.inr k) := fun k ↦
    tauLeafLab_unique_gt (t₂ := t₁) (m := n + 2 * k.1 + 2) (by omega) (ψ.leafLab_map _) rfl
  have hinl_map : ∀ v : Fin (2 * n + 2 * r - 1),
      ∃ w : Fin (2 * n + 2 * r - 1), ψ.toDigraphIso (.inl v) = .inl w := fun v ↦ by
    rcases hx : ψ.toDigraphIso (.inl v) with w | k | k
    · exact ⟨w, rfl⟩
    · exact absurd (ψ.toDigraphIso.injective (hx.trans (hfix_inl k).symm)) (by simp)
    · exact absurd (ψ.toDigraphIso.injective (hx.trans (hfix_inr k).symm)) (by simp)
  let e₀ : Fin (2 * n + 2 * r - 1) ≃ Fin (2 * n + 2 * r - 1) :=
    Equiv.ofBijective (fun v ↦ (hinl_map v).choose) (Finite.injective_iff_bijective.mp fun v₁ v₂ h ↦
      Sum.inl.inj (ψ.toDigraphIso.injective
        ((hinl_map v₁).choose_spec.trans (by rw [h, ← (hinl_map v₂).choose_spec]))))
  have he_eq : ∀ v, ψ.toDigraphIso (.inl v) = .inl (e₀ v) := fun v ↦ (hinl_map v).choose_spec
  have hpsi_adj : ∀ x y, (tauAdj t₁).Adj x y ↔
      (tauAdj t₂).Adj (ψ.toDigraphIso x) (ψ.toDigraphIso y) :=
    fun x y ↦ (ψ.toDigraphIso.map_rel_iff (a := x) (b := y)).symm
  have hret_k : ∀ k : Fin r, e₀ (t₁.2.symm k).1 = (t₂.2.symm k).1 := fun k ↦ by
    have h := (hpsi_adj (.inl (t₁.2.symm k).1) (.inr (.inr k))).mp rfl
    rwa [he_eq, hfix_inr] at h
  have hcut_k : ∀ k : Fin r,
      e₀ ((canonCut t₁.1).cut (t₁.2.symm k).1 (mem_reticFinset.mp (t₁.2.symm k).2)) =
        (canonCut t₂.1).cut (t₂.2.symm k).1 (mem_reticFinset.mp (t₂.2.symm k).2) := fun k ↦ by
    have h := (hpsi_adj (.inl ((canonCut t₁.1).cut (t₁.2.symm k).1
      (mem_reticFinset.mp (t₁.2.symm k).2))) (.inr (.inl k))).mp rfl
    rwa [he_eq, hfix_inl] at h
  have hcut_v : ∀ v hv₁ hv₂, e₀ ((canonCut t₁.1).cut v hv₁) = (canonCut t₂.1).cut (e₀ v) hv₂ :=
    fun v hv₁ hv₂ ↦ by
      let k := t₁.2 ⟨v, mem_reticFinset.mpr hv₁⟩
      have hvk : (t₁.2.symm k).1 = v := congrArg Subtype.val (t₁.2.symm_apply_apply _)
      have he1 : ⟨v, mem_reticFinset.mpr hv₁⟩ = t₁.2.symm k := Subtype.ext hvk.symm
      have he2 : t₂.2.symm k = ⟨e₀ v, mem_reticFinset.mpr hv₂⟩ := Subtype.ext (hvk ▸ hret_k k).symm
      refine (congrArg (fun x : reticFinset _ ↦ e₀ ((canonCut t₁.1).cut x.1
        (mem_reticFinset.mp x.2))) he1).trans ((hcut_k k).trans (congrArg
        (fun x : reticFinset _ ↦ (canonCut t₂.1).cut x.1 (mem_reticFinset.mp x.2)) he2))
  have hcut_iff : ∀ u v, cutTarget t₁ u v ↔ cutTarget t₂ (e₀ u) (e₀ v) := fun u v ↦
    ⟨fun ⟨hv₁, hu⟩ ↦ let k := t₁.2 ⟨v, mem_reticFinset.mpr hv₁⟩
       have hvk : (t₁.2.symm k).1 = v := congrArg Subtype.val (t₁.2.symm_apply_apply _)
       have hv₂ : _ := (hvk ▸ hret_k k).symm ▸ mem_reticFinset.mp (t₂.2.symm k).2
       ⟨hv₂, hu ▸ hcut_v v hv₁ hv₂⟩,
     fun ⟨hv₂, hu₂⟩ ↦ let k := t₂.2 ⟨e₀ v, mem_reticFinset.mpr hv₂⟩
       have hvk : (t₂.2.symm k).1 = e₀ v := congrArg Subtype.val (t₂.2.symm_apply_apply _)
       have hv₁ : _ :=
         (e₀.injective ((hret_k k).trans hvk)).symm ▸ mem_reticFinset.mp (t₁.2.symm k).2
       ⟨hv₁, e₀.injective (hu₂.trans (hcut_v v hv₁ hv₂).symm)⟩⟩
  have hadj_iff : ∀ u v, t₁.1.rep.1.adj.Adj u v ↔ t₂.1.rep.1.adj.Adj (e₀ u) (e₀ v) := fun u v ↦ by
    by_cases hcut : cutTarget t₁ u v
    · obtain ⟨hv₁, rfl⟩ := hcut; obtain ⟨hv₂, h⟩ := (hcut_iff _ v).mp ⟨hv₁, rfl⟩
      exact ⟨fun _ ↦ h ▸ (canonCut t₂.1).cut_adj (e₀ v) hv₂, fun _ ↦ (canonCut t₁.1).cut_adj v hv₁⟩
    · have hτ := hpsi_adj (.inl u) (.inl v); rw [he_eq, he_eq] at hτ
      exact ⟨fun h ↦ (hτ.mp ⟨h, hcut⟩).1, fun h ↦ (hτ.mpr ⟨h, mt (hcut_iff u v).mpr hcut⟩).1⟩
  let isoD : t₁.1.rep.1.adj.Iso t₂.1.rep.1.adj := ⟨e₀, fun {a b} ↦ (hadj_iff a b).symm⟩
  refine Quotient.sound ⟨{
    toDigraphIso := isoD
    leafLab_map := fun v ↦ by
      have h := ψ.leafLab_map (.inl v); change tauLeafLab t₂ _ = tauLeafLab t₁ (.inl v) at h
      rwa [he_eq] at h
    cut_map := fun v hv ↦ hcut_v v hv ((Digraph.Iso.inDegree_eq isoD v).trans hv)
    perm_map := fun v ↦ by
      let k := t₁.2 v
      have hret₂ : e₀ v.1 = (t₂.2.symm k).1 :=
        (congrArg Subtype.val (t₁.2.symm_apply_apply v) : (t₁.2.symm k).1 = v.1) ▸ hret_k k
      exact (congrArg t₂.2 (Subtype.ext hret₂ :
        (⟨isoD v.1, _⟩ : reticFinset t₂.1.rep.1) = t₂.2.symm k)).trans (t₂.2.apply_symm_apply k) }⟩

/-- Counting inequality `|N_{n,r}| * r! ≤ (2n + 4r - 3)!!` (`main.tex:623`). -/
theorem card_rootedNetwork_mul_factorial_le (n r : ℕ) :
    Fintype.card (RootedNetwork n r) * r ! ≤ (2 * n + 4 * r - 3)‼ := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (RootedNetwork 0 r) := ⟨fun N ↦ by have := N.rep.1.one_le_n_of_nonempty; omega⟩
    simp
  · rw [← card_retLabNet n r]
    calc Fintype.card (RetLabNet n r) ≤ Fintype.card (RootedTree (n + 2 * r)) :=
          Fintype.card_le_of_injective tauMap (tauMap_injective n r)
      _ = (2 * (n + 2 * r) - 3)‼ := card_rootedTree (by omega)
      _ = (2 * n + 4 * r - 3)‼ := by ring_nf

private lemma doubleFactorial_le_binom_mul_factorial {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (2 * n + 4 * r - 3)‼ ≤ n ! * (r - 1)! * 2 ^ (2 * n + 6 * r - 3) * r ! := by
  let k := n + 2 * r - 1
  have hdb : (2 * n + 4 * r - 3)‼ * (2 ^ k * k !) = (2 * k)! := by
    rw [show 2 * n + 4 * r - 3 = 2 * k - 1 by omega, Nat.factorial_two_mul, mul_assoc]
  have hb1 := obs_binom_bound k k; rw [← two_mul] at hb1
  have hb2 := obs_binom_bound n (2 * r - 1); rw [show n + (2 * r - 1) = k by omega] at hb2
  have hb3 := obs_binom_bound r (r - 1); rw [show r + (r - 1) = 2 * r - 1 by omega] at hb3
  have hstep1 : (2 * n + 4 * r - 3)‼ ≤ 2 ^ k * k ! := Nat.le_of_mul_le_mul_right
    (calc (2 * n + 4 * r - 3)‼ * (2 ^ k * k !) = (2 * k)! := hdb
      _ ≤ 2 ^ (2 * k) * k ! * k ! := hb1
      _ = (2 ^ k * k !) * (2 ^ k * k !) := by rw [two_mul, pow_add]; ring) (by positivity)
  have hpow : 2 ^ k * (2 ^ k * 2 ^ (2 * r - 1)) = 2 ^ (2 * n + 6 * r - 3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (2 * n + 4 * r - 3)‼ ≤ 2 ^ k * k ! := hstep1
    _ ≤ 2 ^ k * (2 ^ k * n ! * (2 * r - 1)!) := by gcongr
    _ ≤ 2 ^ k * (2 ^ k * n ! * (2 ^ (2 * r - 1) * r ! * (r - 1)!)) := by gcongr
    _ = n ! * (r - 1)! * (2 ^ k * (2 ^ k * 2 ^ (2 * r - 1))) * r ! := by ring
    _ = n ! * (r - 1)! * 2 ^ (2 * n + 6 * r - 3) * r ! := by rw [hpow]

/-- Upper bound `|N_{n,r}| ≤ n! * (r - 1)! * 2^(2n + 6r - 3)` in `ℕ` (`main.tex:591, 853`). -/
theorem card_rootedNetwork_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Fintype.card (RootedNetwork n r) ≤ n ! * (r - 1)! * 2 ^ (2 * n + 6 * r - 3) :=
  Nat.le_of_mul_le_mul_right
    ((card_rootedNetwork_mul_factorial_le n r).trans (doubleFactorial_le_binom_mul_factorial hn hr))
    (Nat.factorial_pos r)

/-- Proposition `prop:num-networks` (`main.tex:585-592`): for `n, r ≥ 1`,
`|N_{n,r}| ≤ (2n + 4r - 3)!! / r! ≤ n! * (r - 1)! * 2^(2n + 6r - 3)`. -/
theorem prop_num_networks {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (Fintype.card (RootedNetwork n r) : ℝ) ≤ ((2 * n + 4 * r - 3)‼ : ℝ) / (r ! : ℝ) ∧
      ((2 * n + 4 * r - 3)‼ : ℝ) / (r ! : ℝ) ≤
        (n ! : ℝ) * ((r - 1)! : ℝ) * (2 : ℝ) ^ (2 * n + 6 * r - 3) := by
  have hr_pos : (0 : ℝ) < (r ! : ℝ) := by positivity
  refine ⟨(le_div_iff₀ hr_pos).mpr ?_, (div_le_iff₀ hr_pos).mpr ?_⟩
  · exact_mod_cast card_rootedNetwork_mul_factorial_le n r
  · exact_mod_cast doubleFactorial_le_binom_mul_factorial hn hr

end ReticLabelling


end Papers.arxiv_2508_21749
