module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Papers.arxiv_2507_07503.RerootLabels

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Multiset.Replicate

/-!
# Circular vs. Non-Circular Strongly Connected Rooted Quivers and Actual Labellings

Final part of Section 3A (`main.tex` lines 861–1058, Custom Theorem 1.1) of Roman Gorazd's
*Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean axioms:

1. `IsCircularRootedGraph`, `subsingleton_rerootLabel_of_not_circular`,
   `map_rerootLabel_outTargetMultiset_root_eq`.
2. `hasActualLabelling_of_nonCircular`, `hasActualLabelling_of_circular`.
3. `hasActualLabelling_of_stronglyConnected_complRoot`,
   `hasActualLabelling_of_stronglyConnected_complRoot_any`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2507_07503
universe u v

/-! ### 5. Circular vs. Non-Circular Dichotomy and Actual Labellings -/

section CircularAndMain
variable {V : Type u} [Quiver.{v} V]
/-- A rooted quiver `(V, R)` is *circular* if `V \ {R}` admits an enumeration
`cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V)` (`1 ≤ N`) along which arrows only go from
`cyc i` to `cyc (i + 1)`. -/
@[expose] def IsCircularRootedGraph (V : Type u) [Quiver.{v} V] (R : V) : Prop :=
  ∃ (N : ℕ) (hN : 1 ≤ N) (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V)),
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    ∀ (i j : Fin N), Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1
/-- Definitional unfolding of `IsCircularRootedGraph`. -/
lemma isCircularRootedGraph_def (V : Type u) [Quiver.{v} V] (R : V) :
    IsCircularRootedGraph V R =
      ∃ (N : ℕ) (hN : 1 ≤ N) (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V)),
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        ∀ (i j : Fin N), Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1 := rfl
/-- Characterization of `IsCircularRootedGraph`. -/
@[simp, grind =] theorem isCircularRootedGraph_iff (V : Type u) [Quiver.{v} V] (R : V) :
    IsCircularRootedGraph V R ↔
      ∃ (N : ℕ) (hN : 1 ≤ N) (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V)),
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        ∀ (i j : Fin N), Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1 := Iff.rfl
private def finMod {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : Fin N := ⟨m % N, Nat.mod_lt m hN⟩
private lemma finMod_succ {N : ℕ} (hN : 1 ≤ N) [NeZero N] (m : ℕ) :
    finMod hN (m + 1) = finMod hN m + 1 := by
  by_cases h1 : N = 1
  · subst h1; exact Subsingleton.elim _ _
  · have h1v : (1 : Fin N).val = 1 := (Fin.val_one' N).trans (Nat.mod_eq_of_lt (by omega))
    ext; rw [Fin.val_add_eq_ite, h1v]
    change (m + 1) % N = if N ≤ m % N + 1 then m % N + 1 - N else m % N + 1
    have hlt := Nat.mod_lt m hN; have hdiv := Nat.div_add_mod m N
    split_ifs with hge
    · rw [show m + 1 = N * (m / N + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
      omega
    · rw [show m + 1 = (m % N + 1) + N * (m / N) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
private lemma subsingleton_rerootLabel_of_complPath [∀ a : V, Finite (Quiver.Star a)] {R : V}
    (hNoIn : ∀ a : V, IsEmpty (a ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {u w : Quiver.ComplSubquiver ({R} : Set V)} (p : Quiver.Path u w)
    (hu : (rerootLabel R u.1).Subsingleton) : (rerootLabel R w.1).Subsingleton := by
  induction p with
  | nil => exact hu
  | @cons b _ _ e ih =>
    exact subsingleton_rerootLabel_of_hom hNoIn hsc hcoc (Set.mem_singleton_iff.not.mp b.2) e ih
/-- Non-circular singleton dichotomy: if `(V, R)` is not circular, then `rerootLabel R x` is a
subsingleton for every `x : V`. -/
theorem subsingleton_rerootLabel_of_not_circular
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hnc : ¬ IsCircularRootedGraph V R) (x : V) : (rerootLabel R x).Subsingleton := by
  classical
  by_cases hxR : x = R
  · subst hxR; rw [rerootLabel_root_eq_singleton hNoIn]; exact Set.subsingleton_singleton
  · let C := Quiver.ComplSubquiver ({R} : Set V)
    let x₀ : C := ⟨x, Set.mem_singleton_iff.not.mpr hxR⟩
    by_cases hex : ∃ u : C, (rerootLabel R u.1).Subsingleton
    · obtain ⟨u, hu⟩ := hex
      exact subsingleton_rerootLabel_of_complPath hNoIn hsc hcoc (hsc u x₀).some hu
    · exfalso; let _ : Fintype C := Fintype.ofFinite C
      let pred : C → C := fun y ↦ (nonempty_costar_complRoot hNS hNoIn hsc y).some.1
      have hpred_uniq (u y : C) : Nonempty (u.1 ⟶ y.1) → u = pred y := fun ⟨e⟩ ↦
        not_not.mp fun hne ↦ hex ⟨u, subsingleton_rerootLabel_of_eq_of_ne hRoot hNoIn hNR
          (fun h ↦ hne (Subtype.ext h)) (rerootLabel_eq_of_common_target hNoIn hsc hcoc
            (Set.mem_singleton_iff.not.mp u.2) (Set.mem_singleton_iff.not.mp (pred y).2) e
            (nonempty_costar_complRoot hNS hNoIn hsc y).some.2)⟩
      have hpred_surj : Function.Surjective pred := fun u ↦ by
        obtain ⟨⟨z, e⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS u.1
        exact ⟨⟨z, Set.mem_singleton_iff.not.mpr (star_target_ne_root hNoIn ⟨z, e⟩)⟩,
          (hpred_uniq u _ ⟨e⟩).symm⟩
      let succ : C ≃ C :=
        (Equiv.ofBijective pred ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩).symm
      have hsucc_hom (a b : C) : Nonempty (a.1 ⟶ b.1) → b = succ a := fun ⟨e⟩ ↦
        ((congrArg succ (hpred_uniq a b ⟨e⟩)).trans (succ.apply_symm_apply b)).symm
      have hreach {a b : C} (p : Quiver.Path a b) : ∃ m : ℕ, b = (succ^[m]) a := by
        induction p with
        | nil => exact ⟨0, rfl⟩
        | @cons u w _ e ih =>
          obtain ⟨m, hm⟩ := ih
          exact ⟨m + 1,
            (hsucc_hom u w ⟨e⟩).trans (hm ▸ (Function.iterate_succ_apply' succ m a).symm)⟩
      have hN : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨x₀⟩
      obtain ⟨i, j, hij, heq_ij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card C + 1) ↦ (succ^[k.val]) x₀) (by simp)
      obtain ⟨k₀, d, hd_pos, hd_le, hkd⟩ :
          ∃ k₀ d : ℕ, 1 ≤ d ∧ d ≤ Fintype.card C ∧ (succ^[k₀ + d]) x₀ = (succ^[k₀]) x₀ := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact ⟨i.val, j.val - i.val, by omega, by omega,
            by rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]; exact heq_ij.symm⟩
        · exact ⟨j.val, i.val - j.val, by omega, by omega,
            by rw [Nat.add_sub_of_le (Nat.le_of_lt hgt)]; exact heq_ij⟩
      have hd_per : (succ^[d]) x₀ = x₀ :=
        succ.injective.iterate k₀ (by rwa [← Function.iterate_add_apply])
      have hmul (q : ℕ) : (succ^[d * q]) x₀ = x₀ := by
        induction q with
        | zero => rfl | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hd_per, ih]
      let f : Fin (Fintype.card C) → C := fun r ↦ (succ^[r.val]) x₀
      have hf_surj : Function.Surjective f := fun z ↦ by
        obtain ⟨m, rfl⟩ := hreach (hsc x₀ z).some
        refine ⟨⟨m % d, lt_of_lt_of_le (Nat.mod_lt m hd_pos) hd_le⟩, ?_⟩
        conv_rhs => rw [(Nat.mod_add_div m d).symm]
        rw [Function.iterate_add_apply, hmul]
      let eFin := Fintype.equivFin C
      let cyc : Fin (Fintype.card C) ≃ C := Equiv.ofBijective f
        ⟨fun _ _ hr ↦ Finite.injective_iff_surjective.mpr (eFin.surjective.comp hf_surj)
          (congrArg eFin hr), hf_surj⟩
      have hd_eq : d = Fintype.card C := by
        by_contra hne; have hd_lt : d < Fintype.card C := lt_of_le_of_ne hd_le hne
        have : d = 0 := congrArg Fin.val (cyc.injective hd_per : (⟨d, hd_lt⟩ : Fin _) = ⟨0, hN⟩)
        omega
      rw [hd_eq] at hd_per; refine hnc ⟨Fintype.card C, hN, cyc, ?_⟩
      let _ : NeZero (Fintype.card C) := ⟨Nat.ne_of_gt hN⟩; dsimp only; intro a b hab
      by_cases hd1 : Fintype.card C = 1
      · have hbv : b.val = 0 := Nat.lt_one_iff.mp (hd1 ▸ b.isLt)
        have ha1v : (a + 1).val = 0 := Nat.lt_one_iff.mp (hd1 ▸ (a + 1).isLt)
        exact Fin.ext (hbv.trans ha1v.symm)
      · have h1v : (1 : Fin (Fintype.card C)).val = 1 :=
          (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
        refine cyc.injective (((hsucc_hom (cyc a) (cyc b) hab).trans
          (Function.iterate_succ_apply' succ a.val x₀).symm).trans ?_)
        change _ = (succ^[(a + 1).val]) x₀; rw [Fin.val_add_eq_ite, h1v]; split_ifs with hge
        · have ha_last : a.val + 1 = Fintype.card C := by have := a.isLt; omega
          rw [show a.val + 1 - Fintype.card C = 0 by omega]
          exact congrArg (fun k ↦ (succ^[k]) x₀) ha_last |>.trans hd_per
        · rfl
private lemma set_eq_of_subsingleton_mem {α : Type*} {s t : Set α}
    (hs : s.Subsingleton) (ht : t.Subsingleton) {a : α} (has : a ∈ s) (hat : a ∈ t) : s = t := by
  ext z; exact ⟨fun hz ↦ hs hz has ▸ hat, fun hz ↦ ht hz hat ▸ has⟩
private lemma rerootLabel_eq_root_of_shared_child
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hnc : ¬ IsCircularRootedGraph V R)
    {v : Quiver.ComplSubquiver ({R} : Set V)} {u : V} (e₁ : R ⟶ u) (e₂ : v.1 ⟶ u) :
    rerootLabel R v.1 = rerootLabel R R := by
  obtain ⟨p, hp, ⟨φ⟩⟩ := exists_path_reroot_iso_of_shared_root_child hNoIn hsc hcoc e₁ e₂
  have horb := (rerootOrbit_mk_eq_iff (Quiver.unfoldingRoot R) p).mpr
    ⟨(treeRerootRootEquiv (isDirectedTree_unfoldingVertex R)).symm.trans φ⟩
  exact set_eq_of_subsingleton_mem
    (subsingleton_rerootLabel_of_not_circular hRoot hNS hNoIn hsc hNR hcoc hnc v.1)
    (subsingleton_rerootLabel_of_not_circular hRoot hNS hNoIn hsc hNR hcoc hnc R)
    (mem_rerootLabel_iff.mpr ⟨p, hp, horb.symm⟩)
    (mem_rerootLabel_iff.mpr ⟨Quiver.unfoldingRoot R, rfl, rfl⟩)
/-- Root outgoing-label multiset identity for non-circular graphs: if `R` and `v ∈ V \ {R}` share
an outgoing target `u`, `(outTargetMultiset R).map (rerootLabel R) = vertexLabelMultiset R v`. -/
theorem map_rerootLabel_outTargetMultiset_root_eq
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hnc : ¬ IsCircularRootedGraph V R)
    {v : Quiver.ComplSubquiver ({R} : Set V)} {u : V} (e₁ : R ⟶ u) (e₂ : v.1 ⟶ u) :
    (outTargetMultiset R).map (rerootLabel R) = vertexLabelMultiset R v := by
  classical
  have hsub := subsingleton_rerootLabel_of_not_circular hRoot hNS hNoIn hsc hNR hcoc hnc
  obtain ⟨⟨tv, pv_raw⟩, htv, ⟨φ⟩⟩ :=
    exists_path_reroot_iso_of_shared_root_child hNoIn hsc hcoc e₁ e₂
  dsimp at htv; cases htv
  obtain ⟨p₀, ⟨ep, rfl⟩⟩ := pathSplitLast pv_raw (Set.mem_singleton_iff.not.mp v.2)
  let p : Quiver.UnfoldingVertex R := ⟨v.1, p₀.path.cons ep⟩
  obtain ⟨g, hg⟩ := unfoldingAutOfRerootIso
    ((treeRerootRootEquiv (isDirectedTree_unfoldingVertex R)).symm.trans φ)
  let eqNR := Quiver.unfoldingNeighborSetRootEquiv R
  let eqNp := Quiver.unfoldingNeighborSetConsEquiv p₀ ep
  let σ : Quiver.Star R ≃ Unit ⊕ Quiver.Star v.1 :=
    eqNR.symm.trans ((autNeighborEquiv g hg).trans eqNp)
  let fSum : Unit ⊕ Quiver.Star v.1 → Set (RerootOrbit R) :=
    fun | .inl _ => predRerootLabel R v | .inr t => rerootLabel R t.1
  have hσ_lbl (s : Quiver.Star R) : rerootLabel R s.1 = fSum (σ s) := by
    let yR : Quiver.UnfoldingVertex R := ⟨s.1, (Quiver.unfoldingRoot R).path.cons s.2⟩
    have horb := (rerootOrbit_mk_eq_iff_aut yR (eqNp.symm (σ s)).1).mpr ⟨g,
      congrArg Subtype.val (eqNp.symm_apply_apply (autNeighborEquiv g hg (eqNR.symm s))).symm⟩
    rcases hcs : σ s with ⟨⟩ | t <;> dsimp [fSum] <;> rw [hcs] at horb
    · have hs_eq := set_eq_of_subsingleton_mem (hsub s.1) (hsub p₀.target)
        ⟨yR, rfl, rfl⟩ ⟨p₀, rfl, horb.symm⟩
      by_cases hp0 : p₀.target = R
      · rcases p₀ with ⟨tp₀, pp₀⟩; dsimp at hp0 ep hs_eq; cases hp0
        obtain ⟨⟨_, f_p⟩⟩ := nonempty_costar_complRoot hNS hNoIn hsc v
        rw [hs_eq, predRerootLabel_eq_of_hom hNoIn hsc hcoc f_p,
          rerootLabel_eq_root_of_shared_child hRoot hNS hNoIn hsc hNR hcoc hnc ep f_p]
      · exact hs_eq.trans (predRerootLabel_eq_of_hom hNoIn hsc hcoc
          (u := ⟨p₀.target, Set.mem_singleton_iff.not.mpr hp0⟩) ep).symm
    · exact set_eq_of_subsingleton_mem (hsub s.1) (hsub t.1)
        (mem_rerootLabel_iff.mpr ⟨yR, rfl, rfl⟩)
        (mem_rerootLabel_iff.mpr ⟨⟨t.1, p.path.cons t.2⟩, rfl, horb.symm⟩)
  let _ : Fintype (Quiver.Star R) := Fintype.ofFinite _
  let _ : Fintype (Quiver.Star v.1) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (Unit ⊕ Quiver.Star v.1)) =
      (Finset.univ : Finset (Quiver.Star R)).map σ.toEmbedding := by ext; simp
  have hsum : (Finset.univ : Finset (Unit ⊕ Quiver.Star v.1)).val.map fSum =
      {predRerootLabel R v} + (outTargetMultiset v.1).map (rerootLabel R) := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum,
      outTargetMultiset_eq_univ_map v.1, Multiset.map_map]; rfl
  rw [vertexLabelMultiset_def, add_comm, ← hsum, huniv, Finset.map_val,
    outTargetMultiset_eq_univ_map R, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun s _ ↦ hσ_lbl s
/-- Non-circular actual labelling theorem: every finite sink-free non-circular rooted quiver
`(V, R)` with `t⁻¹(R) = ∅`, strongly connected non-redundant `V \ {R}`, and cocompact unfolding
tree admits an actual labelling. -/
theorem hasActualLabelling_of_nonCircular
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hnc : ¬ IsCircularRootedGraph V R) : HasActualLabelling V R := by
  classical
  let C := Quiver.ComplSubquiver ({R} : Set V)
  have _ : Finite (RerootOrbit R) := finite_rerootOrbit_of_isCocompact hcoc
  let M : Set (RerootOrbit R) → Multiset (Set (RerootOrbit R)) := fun s ↦
    if hs : ∃ w : C, rerootLabel R w.1 = s then vertexLabelMultiset R hs.choose
    else (outTargetMultiset R).map (rerootLabel R)
  refine hasActualLabelling_of_nonempty (X := Set (RerootOrbit R))
    { no_incoming_root := hNoIn, label := rerootLabel R
      prevLabel := fun v ↦ predRerootLabel R ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩
      multiset := M
      out_add_prev := fun v ↦ by
        have hs : ∃ w : C, rerootLabel R w.1 = rerootLabel R v.1 :=
          ⟨⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩, rfl⟩
        dsimp [M]; rw [dite_eq_left_of_eq_true (eq_true hs)]
        exact vertexLabelMultiset_eq_of_rerootLabel_eq
          hRoot hNS hNoIn hsc hNR hcoc hs.choose_spec.symm
      incoming_eq := fun {u} v e ↦ by
        let vC : C := ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩
        by_cases hu : u = R
        · subst hu; obtain ⟨⟨_, f_p⟩⟩ := nonempty_costar_complRoot hNS hNoIn hsc vC
          exact (rerootLabel_eq_root_of_shared_child
            hRoot hNS hNoIn hsc hNR hcoc hnc e f_p).symm.trans
            (predRerootLabel_eq_of_hom hNoIn hsc hcoc f_p).symm
        · exact (predRerootLabel_eq_of_hom hNoIn hsc hcoc
            (u := ⟨u, Set.mem_singleton_iff.not.mpr hu⟩) (v := vC) e).symm
      root_multiset := by
        obtain ⟨⟨u₀, eR⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS R
        let uC : C := ⟨u₀, Set.mem_singleton_iff.not.mpr (star_target_ne_root hNoIn ⟨u₀, eR⟩)⟩
        obtain ⟨⟨v₀, ev₀⟩⟩ := nonempty_costar_complRoot hNS hNoIn hsc uC
        have hv0_lbl := rerootLabel_eq_root_of_shared_child hRoot hNS hNoIn hsc hNR hcoc hnc eR ev₀
        have hs : ∃ w : C, rerootLabel R w.1 = rerootLabel R R := ⟨v₀, hv0_lbl⟩
        dsimp [M]; rw [dite_eq_left_of_eq_true (eq_true hs)]
        exact (map_rerootLabel_outTargetMultiset_root_eq
            hRoot hNS hNoIn hsc hNR hcoc hnc eR ev₀).trans
          (vertexLabelMultiset_eq_of_rerootLabel_eq hRoot hNS hNoIn hsc hNR hcoc
            (hv0_lbl.trans hs.choose_spec.symm)) }
private lemma outTargetMultiset_eq_replicate_of_all_eq {u w : V} [Finite (Quiver.Star u)]
    (hs : ∀ s : Quiver.Star u, s.1 = w) :
    outTargetMultiset u = Multiset.replicate (Nat.card (Quiver.Star u)) w :=
  Multiset.eq_replicate.mpr ⟨card_outTargetMultiset u,
    fun z hz ↦ let ⟨e⟩ := mem_outTargetMultiset_iff.mp hz; hs ⟨z, e⟩⟩
/-- A circular sink-free rooted quiver `(V, R)` with `t⁻¹(R) = ∅` has all outgoing edges from
`cyc i` targeting `cyc (i + 1)` and has strongly connected complement `V \ {R}`. -/
theorem isStronglyConnected_of_circular {R : V} (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) {N : ℕ} (hN : 1 ≤ N)
    (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V))
    (hcirc : have : NeZero N := ⟨Nat.ne_of_gt hN⟩
      ∀ i j : Fin N, Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1) :
    (let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
      ∀ i : Fin N, ∀ s : Quiver.Star (cyc i).1, s.1 = (cyc (i + 1)).1) ∧
      Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)) := by
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩; dsimp only at hcirc
  have htar (i : Fin N) (s : Quiver.Star (cyc i).1) : s.1 = (cyc (i + 1)).1 := by
    have hs : s.1 ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr (star_target_ne_root hNoIn s)
    have heq : (cyc (cyc.symm ⟨s.1, hs⟩)).1 = s.1 :=
      congrArg Subtype.val (cyc.apply_symm_apply ⟨s.1, hs⟩)
    exact heq.symm.trans (congrArg (fun k ↦ (cyc k).1)
      (hcirc i _ (by rw [heq]; exact ⟨s.2⟩)))
  refine ⟨htar, fun x y ↦ ?_⟩
  have hwalk (m : ℕ) (i : Fin N) : Nonempty (Quiver.Path (cyc i) (cyc (i + finMod hN m))) := by
    induction m with
    | zero => rw [show finMod hN 0 = 0 from Fin.ext (Nat.zero_mod N), add_zero]; exact ⟨.nil⟩
    | succ m ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨s⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS (cyc (i + finMod hN m)).1
      rw [finMod_succ, ← add_assoc]
      exact ⟨p.cons (Quiver.ComplSubquiver.ofHom _ _ (htar _ s ▸ s.2))⟩
  let d := cyc.symm y - cyc.symm x
  obtain ⟨p⟩ := hwalk d.val (cyc.symm x)
  rw [show finMod hN d.val = d from Fin.ext (Nat.mod_eq_of_lt d.isLt), add_sub_cancel,
    cyc.apply_symm_apply, cyc.apply_symm_apply] at p
  exact ⟨p⟩
private lemma palin_add_one {N : ℕ} (hN2 : 2 ≤ N) [NeZero N] (i : Fin N) :
    min (i + 1).val (N - (i + 1).val) =
      if i.val + 1 = N then 0 else min (i.val + 1) (N - (i.val + 1)) := by
  rw [Fin.val_add_eq_ite, (Fin.val_one' N).trans (Nat.mod_eq_of_lt hN2)]; split_ifs <;> omega
private lemma palin_sub_one {N : ℕ} (hN2 : 2 ≤ N) [NeZero N] (i : Fin N) :
    min (i - 1).val (N - (i - 1).val) =
      if i.val = 0 then 1 else min (i.val - 1) (N - (i.val - 1)) := by
  have h1v : (1 : Fin N).val = 1 := (Fin.val_one' N).trans (Nat.mod_eq_of_lt hN2)
  by_cases hi : i.val = 0
  · have hisub : i - 1 = ⟨N - 1, by omega⟩ := sub_eq_iff_eq_add.mpr
      (Fin.ext (by rw [Fin.val_add_eq_ite, h1v]; dsimp; split_ifs <;> omega))
    rw [hisub, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]; dsimp; omega
  · rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hi), ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
private noncomputable def actualLabellingOfPalindromicCycle [∀ u : V, Finite (Quiver.Star u)]
    {R : V} (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) {N : ℕ} (hN2 : 2 ≤ N)
    (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V))
    (htar : let _ : NeZero N := ⟨by omega⟩
      ∀ i : Fin N, ∀ s : Quiver.Star (cyc i).1, s.1 = (cyc (i + 1)).1)
    (hR_tar : let _ : NeZero N := ⟨by omega⟩; ∀ s : Quiver.Star R, s.1 = (cyc 1).1)
    (hR_card : let _ : NeZero N := ⟨by omega⟩
      Nat.card (Quiver.Star R) = Nat.card (Quiver.Star (cyc 0).1) + 1)
    (hdeg1 : ∀ i : Fin N, i.val ≠ 0 → 2 * i.val ≠ N → Nat.card (Quiver.Star (cyc i).1) = 1) :
    ActualLabelling V R (Fin (N / 2 + 1)) := by
  classical
  let _ : NeZero N := ⟨by omega⟩; let m := N / 2
  let palin : Fin N → Fin (m + 1) := fun i ↦ ⟨min i.val (N - i.val), by omega⟩
  let lbl : V → Fin (m + 1) := fun x ↦
    if hx : x = R then ⟨0, by omega⟩ else palin (cyc.symm ⟨x, Set.mem_singleton_iff.not.mpr hx⟩)
  have hlbl_R : lbl R = ⟨0, by omega⟩ := by simp [lbl]
  have hlbl_cyc (i : Fin N) : lbl (cyc i).1 = palin i := by
    have hi : (cyc i).1 ≠ R := Set.mem_singleton_iff.not.mp (cyc i).2; simp [lbl, hi]
  let k : Fin N → ℕ := fun i ↦ Nat.card (Quiver.Star (cyc i).1)
  let M : Fin (m + 1) → Multiset (Fin (m + 1)) := fun r ↦
    if r.val = 0 then Multiset.replicate (k 0 + 1) ⟨1, by omega⟩
    else if r.val < m then {⟨min (r.val + 1) m, by omega⟩} + {⟨r.val - 1, by omega⟩}
    else if N % 2 = 0 then Multiset.replicate (k ⟨m, by omega⟩ + 1) ⟨m - 1, by omega⟩
    else {⟨m, by omega⟩} + {⟨m - 1, by omega⟩}
  refine { no_incoming_root := hNoIn, label := lbl, multiset := M
           prevLabel := fun v ↦ palin (cyc.symm ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩ - 1)
           out_add_prev := fun v ↦ ?_, incoming_eq := fun {u} v e ↦ ?_, root_multiset := ?_ }
  · let i := cyc.symm ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩; have hi_lt := i.isLt
    have hv_eq : v.1 = (cyc i).1 :=
      (congrArg Subtype.val (cyc.apply_symm_apply ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩)).symm
    change (outTargetMultiset v.1).map lbl + {palin (i - 1)} = M (lbl v.1)
    rw [hv_eq, outTargetMultiset_eq_replicate_of_all_eq (htar i), Multiset.map_replicate,
      hlbl_cyc (i + 1), hlbl_cyc i]
    by_cases hi0 : i.val = 0
    · rw [show i = 0 from Fin.ext (hi0.trans (Fin.val_zero N).symm)]
      have hp0 : (palin 0).val = 0 := by dsimp [palin]; omega
      dsimp only [M]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp0).elim,
        show palin (0 + 1) = ⟨1, by omega⟩ from Fin.ext (by
          dsimp [palin]; rw [palin_add_one hN2, Fin.val_zero]; split_ifs <;> omega),
        show palin (0 - 1) = ⟨1, by omega⟩ from Fin.ext (by
          dsimp [palin]; rw [palin_sub_one hN2, Fin.val_zero]; split_ifs <;> omega),
        Multiset.replicate_add, Multiset.replicate_one]
    · have hp_pos : (palin i).val ≠ 0 := by dsimp [palin]; omega
      by_cases hlt : (palin i).val < m
      · rw [show Nat.card (Quiver.Star (cyc i).1) = 1 from
          hdeg1 i hi0 (by dsimp [palin, m] at hlt; omega), Multiset.replicate_one]
        dsimp only [M]
        rw [ite_eq_right_iff.mpr fun h ↦ (hp_pos h).elim, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
        by_cases hle : i.val ≤ N - i.val
        · rw [show palin (i + 1) = ⟨min ((palin i).val + 1) m, by omega⟩ from Fin.ext (by
              dsimp [palin, m] at hlt ⊢; rw [palin_add_one hN2]; split_ifs <;> omega),
            show palin (i - 1) = ⟨(palin i).val - 1, by omega⟩ from Fin.ext (by
              dsimp [palin]; rw [palin_sub_one hN2]; split_ifs; omega)]
        · rw [show palin (i + 1) = ⟨(palin i).val - 1, by omega⟩ from Fin.ext (by
              dsimp [palin]; rw [palin_add_one hN2]; split_ifs <;> omega),
            show palin (i - 1) = ⟨min ((palin i).val + 1) m, by omega⟩ from Fin.ext (by
              dsimp [palin, m] at hlt ⊢; rw [palin_sub_one hN2]; split_ifs; omega)]
          exact add_comm _ _
      · have hp_top : (palin i).val = m := by dsimp [palin, m] at hlt ⊢; omega
        by_cases heven : N % 2 = 0
        · have hi_m : i = ⟨m, by omega⟩ := Fin.ext (by dsimp [palin, m] at hp_top ⊢; omega)
          dsimp only [M]; rw [ite_eq_right_iff.mpr fun h ↦ (hp_pos h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hlt h).elim, ite_eq_left_iff.mpr fun h ↦ (h heven).elim,
            hi_m, show palin (⟨m, by omega⟩ + 1) = ⟨m - 1, by omega⟩ from Fin.ext (by
              dsimp [palin]; rw [palin_add_one hN2]; dsimp; split_ifs <;> omega),
            show palin (⟨m, by omega⟩ - 1) = ⟨m - 1, by omega⟩ from Fin.ext (by
              dsimp [palin]; rw [palin_sub_one hN2]; dsimp; split_ifs <;> omega),
            Multiset.replicate_add, Multiset.replicate_one]
        · rw [show Nat.card (Quiver.Star (cyc i).1) = 1 from
              hdeg1 i hi0 (by dsimp [palin, m] at hp_top; omega), Multiset.replicate_one]
          dsimp only [M]; rw [ite_eq_right_iff.mpr fun h ↦ (hp_pos h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hlt h).elim, ite_eq_right_iff.mpr fun h ↦ (heven h).elim]
          by_cases him : i.val = m
          · rw [show palin (i + 1) = ⟨m, by omega⟩ from Fin.ext (by
                dsimp [palin, m] at ⊢; rw [palin_add_one hN2]; split_ifs <;> omega),
              show palin (i - 1) = ⟨m - 1, by omega⟩ from Fin.ext (by
                dsimp [palin, m] at ⊢; rw [palin_sub_one hN2]; split_ifs; omega)]
          · have him1 : i.val = m + 1 := by dsimp [palin, m] at hp_top ⊢; omega
            rw [show palin (i + 1) = ⟨m - 1, by omega⟩ from Fin.ext (by
                dsimp [palin, m] at ⊢; rw [palin_add_one hN2]; split_ifs <;> omega),
              show palin (i - 1) = ⟨m, by omega⟩ from Fin.ext (by
                dsimp [palin, m] at ⊢; rw [palin_sub_one hN2]; split_ifs; omega)]
            exact add_comm _ _
  · let j := cyc.symm ⟨v.1, Set.mem_singleton_iff.not.mpr v.2⟩
    change lbl u = palin (j - 1)
    by_cases hu : u = R
    · subst hu; rw [hlbl_R]
      have hj1 : j = 1 := cyc.symm_apply_eq.mpr (Subtype.ext (hR_tar ⟨v.1, e⟩))
      rw [hj1, sub_self]; exact Fin.ext (by dsimp [palin]; omega)
    · let i := cyc.symm ⟨u, Set.mem_singleton_iff.not.mpr hu⟩
      have hu_eq : u = (cyc i).1 :=
        (congrArg Subtype.val (cyc.apply_symm_apply ⟨u, Set.mem_singleton_iff.not.mpr hu⟩)).symm
      have hj : j = i + 1 := cyc.symm_apply_eq.mpr (Subtype.ext (htar i ⟨v.1, hu_eq ▸ e⟩))
      rw [hu_eq, hlbl_cyc, hj, add_sub_cancel_right]
  · rw [outTargetMultiset_eq_replicate_of_all_eq hR_tar, Multiset.map_replicate, hlbl_cyc 1,
      hlbl_R, hR_card, show palin 1 = ⟨1, by omega⟩ from Fin.ext (by
        change min (1 : Fin N).val (N - (1 : Fin N).val) = 1
        rw [(Fin.val_one' N).trans (Nat.mod_eq_of_lt hN2)]; omega)]
    rfl
private def unfoldingPred {R : V} : Quiver.UnfoldingVertex R → Quiver.UnfoldingVertex R
  | ⟨_, .nil⟩ => Quiver.unfoldingRoot R
  | ⟨_, @Quiver.Path.cons _ _ _ u _ q _⟩ => ⟨u, q⟩
private def unfoldingAnc {R : V} (p : Quiver.UnfoldingVertex R) : ℕ → Quiver.UnfoldingVertex R
  | 0 => p | d + 1 => unfoldingPred (unfoldingAnc p d)
private lemma unfoldingPred_spec {R : V} {q : Quiver.UnfoldingVertex R} (hq : 1 ≤ q.path.length) :
    ∃ e : (unfoldingPred q).target ⟶ q.target,
      q = ⟨q.target, (unfoldingPred q).path.cons e⟩ ∧
        (unfoldingPred q).path.length = q.path.length - 1 := by
  rcases q with ⟨tq, _ | @⟨u, _, q₀, e⟩⟩; · simp at hq
  · exact ⟨e, rfl, by simp [unfoldingPred]⟩
private lemma unfoldingAnc_len {R : V} (p : Quiver.UnfoldingVertex R) :
    ∀ d ≤ p.path.length, (unfoldingAnc p d).path.length = p.path.length - d := by
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd; have hlen := ih (by omega)
    obtain ⟨_, _, hpred⟩ := unfoldingPred_spec (q := unfoldingAnc p d) (by omega)
    change (unfoldingPred (unfoldingAnc p d)).path.length = _; omega
private lemma unfoldingAnc_step {R : V} (p : Quiver.UnfoldingVertex R) {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d ≤ p.path.length) :
    ∃ e : (unfoldingAnc p d).target ⟶ (unfoldingAnc p (d - 1)).target,
      unfoldingAnc p (d - 1) =
        ⟨(unfoldingAnc p (d - 1)).target, (unfoldingAnc p d).path.cons e⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hlen := unfoldingAnc_len p m (by omega)
  obtain ⟨e, he, _⟩ := unfoldingPred_spec (q := unfoldingAnc p m) (by omega); exact ⟨e, he⟩
private lemma circular_path_target {R : V} {N : ℕ} (hN : 1 ≤ N) [NeZero N]
    (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V))
    (htar : ∀ i : Fin N, ∀ s : Quiver.Star (cyc i).1, s.1 = (cyc (i + 1)).1)
    (hR_tar : ∀ s : Quiver.Star R, s.1 = (cyc 1).1) :
    ∀ {x : V} (π : Quiver.Path R x), 1 ≤ π.length → x = (cyc (finMod hN π.length)).1 := by
  intro x π; induction π with
  | nil => intro h; simp at h
  | @cons _ c π₀ f ih =>
    intro _; by_cases h0 : π₀.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero π₀ h0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero π₀ h0
      rw [Quiver.Path.length_cons, Quiver.Path.length_nil,
        show finMod hN 1 = 1 from Fin.ext (Fin.val_one' N).symm]; exact hR_tar ⟨c, f⟩
    · rw [Quiver.Path.length_cons, finMod_succ]; exact htar _ ⟨c, ih (Nat.pos_of_ne_zero h0) ▸ f⟩
private lemma circular_deg_one_away_from_half [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hNS : Quiver.HasNoSinks V) (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    {N : ℕ} (hN2 : 2 ≤ N) [NeZero N] (cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V))
    (htar : ∀ i : Fin N, ∀ s : Quiver.Star (cyc i).1, s.1 = (cyc (i + 1)).1)
    (hR_tar : ∀ s : Quiver.Star R, s.1 = (cyc 1).1)
    (p₀ : Quiver.UnfoldingVertex R) (ep : p₀.target ⟶ (cyc 0).1) (s₀ : Quiver.Star R)
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    (hg_p : g ⟨(cyc 0).1, p₀.path.cons ep⟩ = Quiver.unfoldingRoot R)
    (hg_p0 : g p₀ = ⟨s₀.1, (Quiver.unfoldingRoot R).path.cons s₀.2⟩)
    (i : Fin N) (hi0 : i.val ≠ 0) (h2i : 2 * i.val ≠ N) :
    Nat.card (Quiver.Star (cyc i).1) = 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  let k : Fin N → ℕ := fun r ↦ Nat.card (Quiver.Star (cyc r).1)
  have hk_pos (r : Fin N) : 1 ≤ k r := by
    let _ : Fintype (Quiver.Star (cyc r).1) := Fintype.ofFinite _
    dsimp only [k]; rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ((Quiver.hasNoSinks_iff_nonempty_star V).mp hNS (cyc r).1)
  by_cases hbranch : ∃ j : Fin N, j.val ≠ 0 ∧ 1 < k j
  · let B : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val ≠ 0 ∧ 1 < k j
    obtain ⟨j₀, hj₀⟩ := hbranch
    have hB_ne : B.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨j, hj_def⟩ : ∃ j : Fin N, j = B.max' hB_ne := ⟨_, rfl⟩
    have hj_lt := j.isLt
    obtain ⟨_, hj_ne0, hj_gt1⟩ := Finset.mem_filter.mp (hj_def ▸ Finset.max'_mem B hB_ne)
    have hj_max (r : Fin N) (hjr : j.val < r.val) : k r = 1 := by
      by_contra hkr; have hgt : 1 < k r := by have := hk_pos r; omega
      have hle : r ≤ j := hj_def ▸ Finset.le_max' B r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hgt⟩)
      exact absurd (Fin.le_iff_val_le_val.mp hle) (by omega)
    let p : Quiver.UnfoldingVertex R := ⟨(cyc 0).1, p₀.path.cons ep⟩
    let T := Quiver.unfoldingUnderlyingGraph R
    have hpath_tar {x : V} (π : Quiver.Path R x) (h : 1 ≤ π.length) :
        x = (cyc (finMod hN1 π.length)).1 := circular_path_target hN1 cyc htar hR_tar π h
    have hp_pos : 1 ≤ p.path.length := by simp [p, Quiver.Path.length_cons]
    have hp_dvd : N ∣ p.path.length := Nat.dvd_iff_mod_eq_zero.mpr (by
      have h := cyc.injective (Subtype.ext (hpath_tar p.path hp_pos))
      simpa [finMod] using (congrArg Fin.val h).symm)
    have hp_ge : N ≤ p.path.length := Nat.le_of_dvd hp_pos hp_dvd
    have hanc_tar (d : ℕ) (hd1 : 1 ≤ d) (hdN : d < N) :
        (unfoldingAnc p d).target = (cyc ⟨N - d, by omega⟩).1 := by
      have hanc_l := unfoldingAnc_len p d (by omega)
      have htar_d := hpath_tar (unfoldingAnc p d).path (by omega)
      obtain ⟨q, hq⟩ := hp_dvd
      have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq; omega
      obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne; rw [hq', Nat.mul_succ] at hq
      have hmod : finMod hN1 (p.path.length - d) = ⟨N - d, by omega⟩ := Fin.ext (by
        dsimp [finMod]; rw [show p.path.length - d = (N - d) + N * q' by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)])
      rwa [hanc_l, hmod] at htar_d
    let s := N - j.val; have hs_pos : 1 ≤ s := by dsimp [s]; omega
    have hs_lt : s < N := by dsimp [s]; omega
    have hfwd_step {a b : Quiver.UnfoldingVertex R} (hadj : T.Adj (g a) (g b))
        (hnot : ∀ f : g b ⟶ g a, False) : Nonempty (g a ⟶ g b) := by
      rcases Quiver.unfoldingUnderlyingGraph_adj.mp hadj with h | h₂
      exacts [h, False.elim (h₂.elim hnot)]
    have hg_ind : ∀ d ≤ s, (g (unfoldingAnc p d)).path.length = d ∧
        (1 ≤ d → Nonempty (g (unfoldingAnc p (d - 1)) ⟶ g (unfoldingAnc p d))) ∧
        (∀ d' : Fin N, 1 ≤ d'.val → d'.val < d → k d' = 1) := by
      intro d; induction d with
      | zero =>
        exact fun _ ↦ ⟨by change (g p).path.length = 0; rw [hg_p]; rfl,
          fun h ↦ False.elim (Nat.not_succ_le_zero 0 h),
          fun _ h1 hlt ↦ (Nat.not_lt_zero _ (lt_of_le_of_lt h1 hlt)).elim⟩
      | succ d ih =>
        intro hds; by_cases hd0 : d = 0
        · subst hd0
          exact ⟨by change (g p₀).path.length = 1; rw [hg_p0]; rfl,
            fun _ ↦ by change Nonempty (g p ⟶ g p₀); rw [hg_p, hg_p0]; exact ⟨ULift.up ⟨s₀.2, rfl⟩⟩,
            fun _ h1 hlt ↦ by exfalso; omega⟩
        · obtain ⟨hlen_d, hpar_d, hk_prev⟩ := ih (by omega)
          have hd_ltN : d < N := by omega
          have hstar_sub : Subsingleton (Quiver.Star (unfoldingAnc p d).target) := by
            rw [hanc_tar d (by omega) hd_ltN]
            let _ : Fintype (Quiver.Star (cyc ⟨N - d, by omega⟩).1) := Fintype.ofFinite _
            exact Fintype.card_le_one_iff_subsingleton.mp (by
              rw [← Nat.card_eq_fintype_card]; exact Nat.le_of_eq (hj_max ⟨N - d, by omega⟩ (by
                dsimp; omega)))
          obtain ⟨e_next, he_next⟩ := unfoldingAnc_step p (d := d + 1) (by omega) (by omega)
          obtain ⟨e_prev, he_prev⟩ := unfoldingAnc_step p (d := d) (by omega) (by omega)
          have hanc_nei (z : Quiver.UnfoldingVertex R) (hz : T.Adj (unfoldingAnc p d) z) :
              z = unfoldingAnc p (d - 1) ∨ z = unfoldingAnc p (d + 1) := by
            rcases Quiver.unfoldingUnderlyingGraph_adj.mp hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
            · left
              have hs12 : (⟨z.target, f.down.arrow⟩ : Quiver.Star (unfoldingAnc p d).target) =
                  ⟨(unfoldingAnc p (d - 1)).target, e_prev⟩ := hstar_sub.elim _ _
              rcases z with ⟨tz, pz⟩; cases congrArg Sigma.fst hs12
              have hpz : pz = (unfoldingAnc p d).path.cons e_prev :=
                f.down.eq_cons.trans (congrArg _ (eq_of_heq (Sigma.ext_iff.mp hs12).2))
              exact (congrArg (Quiver.UnfoldingVertex.mk _) hpz).trans he_prev.symm
            · right
              have heq := (eq_of_heq
                ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp he_next).2).symm.trans f.down.eq_cons
              exact (Quiver.UnfoldingVertex.ext (Quiver.Path.obj_eq_of_cons_eq_cons heq)
                (Quiver.Path.heq_of_cons_eq_cons heq)).symm
          obtain ⟨f_step⟩ := hfwd_step (g.map_adj_iff.mpr (by
              have h := (unfoldingUnderlyingGraph_adj_cons (unfoldingAnc p (d + 1)) e_next).symm
              change T.Adj ⟨(unfoldingAnc p (d + 1 - 1)).target, _⟩ _ at h; rwa [← he_next] at h))
            fun f ↦ by
              obtain ⟨f_prev⟩ := hpar_d (by omega)
              have hg_eq : g (unfoldingAnc p (d + 1)) = g (unfoldingAnc p (d - 1)) :=
                congrArg Sigma.fst ((isDirectedTree_unfoldingVertex R).subsingleton_costar
                  (g (unfoldingAnc p d)) |>.elim ⟨_, f⟩ ⟨_, f_prev⟩)
              have hl1 := unfoldingAnc_len p (d + 1) (by omega)
              have hl2 := unfoldingAnc_len p (d - 1) (by omega)
              rw [g.injective hg_eq] at hl1; omega
          have hkd_eq1 : k ⟨d, hd_ltN⟩ = 1 := by
            let gd := g (unfoldingAnc p d)
            have hgdtar : gd.target = (cyc ⟨d, hd_ltN⟩).1 := by
              have ht := hpath_tar gd.path (by dsimp [gd]; omega)
              rwa [show finMod hN1 gd.path.length = ⟨d, hd_ltN⟩ from
                Fin.ext (by dsimp [finMod]; rw [hlen_d]; exact Nat.mod_eq_of_lt hd_ltN)] at ht
            have hsub_gd : Subsingleton (Quiver.Star gd.target) := ⟨fun s₁ s₂ ↦ by
              have hnot_prev (s : Quiver.Star gd.target) :
                  g.symm ⟨s.1, gd.path.cons s.2⟩ ≠ unfoldingAnc p (d - 1) := fun hxeq ↦ by
                obtain ⟨f_p⟩ := hpar_d (by omega)
                have hlp := congrArg Quiver.Path.length f_p.down.eq_cons
                have hl_prev := congrArg (fun x : Quiver.UnfoldingVertex R ↦ x.path.length)
                  (g.symm_apply_eq.mp hxeq)
                dsimp [gd] at hlp hl_prev; omega
              have hadj (s : Quiver.Star gd.target) :
                  T.Adj (unfoldingAnc p d) (g.symm ⟨s.1, gd.path.cons s.2⟩) := by
                rw [← g.map_adj_iff, g.apply_symm_apply]
                exact unfoldingUnderlyingGraph_adj_cons gd s.2
              have hw12 : (⟨s₁.1, gd.path.cons s₁.2⟩ : Quiver.UnfoldingVertex R) =
                  ⟨s₂.1, gd.path.cons s₂.2⟩ := g.symm.injective
                (((hanc_nei _ (hadj s₁)).resolve_left (hnot_prev s₁)).trans
                 ((hanc_nei _ (hadj s₂)).resolve_left (hnot_prev s₂)).symm)
              rcases s₁ with ⟨_, _⟩; rcases s₂ with ⟨_, _⟩
              cases congrArg Quiver.UnfoldingVertex.target hw12
              exact Sigma.ext rfl (Quiver.Path.hom_heq_of_cons_eq_cons
                (eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp hw12).2))⟩
            rw [hgdtar] at hsub_gd
            let _ : Fintype (Quiver.Star (cyc ⟨d, hd_ltN⟩).1) := Fintype.ofFinite _
            have hle1 : k ⟨d, hd_ltN⟩ ≤ 1 := by
              dsimp only [k]; rw [Nat.card_eq_fintype_card]
              exact Fintype.card_le_one_iff_subsingleton.mpr hsub_gd
            have := hk_pos ⟨d, hd_ltN⟩; omega
          exact ⟨by
              have hl := congrArg Quiver.Path.length f_step.down.eq_cons
              change (g (unfoldingAnc p (d + 1))).path.length =
                ((g (unfoldingAnc p d)).path.cons _).length at hl
              rw [hl, Quiver.Path.length_cons, hlen_d],
            fun _ ↦ ⟨f_step⟩,
            fun d' hd'1 hd'lt ↦ if hd' : d'.val = d then by
              rw [show d' = ⟨d, hd_ltN⟩ from Fin.ext hd']; exact hkd_eq1
            else hk_prev d' hd'1 (by omega)⟩
    obtain ⟨hlen_s, hpar_s, hk_lt_s⟩ := hg_ind s (le_refl s)
    have has_tar : (unfoldingAnc p s).target = (cyc j).1 := by
      rw [hanc_tar s hs_pos hs_lt]
      exact congrArg (fun k ↦ (cyc k).1) (Fin.ext (by dsimp [s]; omega))
    let gs := g (unfoldingAnc p s)
    have hgs_tar : gs.target = (cyc ⟨s, hs_lt⟩).1 := by
      have ht := hpath_tar gs.path (by dsimp [gs]; omega)
      rwa [show finMod hN1 gs.path.length = ⟨s, hs_lt⟩ from
        Fin.ext (by dsimp [finMod]; rw [hlen_s]; exact Nat.mod_eq_of_lt hs_lt)] at ht
    obtain ⟨e_prev_s, he_prev_s⟩ := unfoldingAnc_step p (d := s) hs_pos (by omega)
    let _ : Fintype (Quiver.Star (unfoldingAnc p s).target) := Fintype.ofFinite _
    have _ : Nontrivial (Quiver.Star (unfoldingAnc p s).target) :=
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← Nat.card_eq_fintype_card, has_tar]; exact hj_gt1)
    obtain ⟨e_alt, he_alt_ne⟩ := exists_ne (⟨(unfoldingAnc p (s - 1)).target, e_prev_s⟩ :
      Quiver.Star (unfoldingAnc p s).target)
    let c_alt : Quiver.UnfoldingVertex R := ⟨e_alt.1, (unfoldingAnc p s).path.cons e_alt.2⟩
    have hc_alt_ne : c_alt ≠ unfoldingAnc p (s - 1) := fun h ↦ by
      rw [he_prev_s] at h; rcases e_alt with ⟨_, _⟩
      cases congrArg Quiver.UnfoldingVertex.target h
      exact he_alt_ne (Sigma.ext rfl (Quiver.Path.hom_heq_of_cons_eq_cons
        (eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp h).2)))
    obtain ⟨f_alt⟩ := hfwd_step
        (g.map_adj_iff.mpr (unfoldingUnderlyingGraph_adj_cons (unfoldingAnc p s) e_alt.2))
      fun f ↦ by
        obtain ⟨f_prev⟩ := hpar_s hs_pos
        exact hc_alt_ne (g.injective (congrArg Sigma.fst
          ((isDirectedTree_unfoldingVertex R).subsingleton_costar gs |>.elim ⟨_, f⟩ ⟨_, f_prev⟩)))
    let t_alt : Quiver.Star gs.target := ⟨(g c_alt).target, f_alt.down.arrow⟩
    have het_eq := target_eq_of_halfTree_aut hNoIn hNR g rfl e_alt t_alt
      (Quiver.UnfoldingVertex.ext rfl (heq_of_eq f_alt.down.eq_cons))
    have hjs : j = ⟨s, hs_lt⟩ := add_right_cancel (cyc.injective (Subtype.ext
      ((htar j ⟨e_alt.1, has_tar ▸ e_alt.2⟩).symm.trans
        (het_eq.trans (htar ⟨s, hs_lt⟩ ⟨t_alt.1, hgs_tar ▸ t_alt.2⟩)))))
    have h2j : 2 * j.val = N := by have h := congrArg Fin.val hjs; dsimp [s] at h; omega
    rcases lt_or_gt_of_ne (by omega : i.val ≠ j.val) with hlt | hgt
    · exact hk_lt_s i (by omega) (by omega)
    · exact hj_max i hgt
  · have hle : k i ≤ 1 := by by_contra hgt; exact hbranch ⟨i, hi0, by omega⟩
    have hge := hk_pos i; change k i = 1; omega
/-- Circular actual labelling lemma: every finite sink-free circular rooted quiver `(V, R)` with
`t⁻¹(R) = ∅`, non-redundant `V \ {R}`, `2 < Nat.card (Quiver.Star R)`, and cocompact unfolding tree
admits an actual labelling. -/
theorem hasActualLabelling_of_circular
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hcirc : IsCircularRootedGraph V R)
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcardR : 2 < Nat.card (Quiver.Star R))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    HasActualLabelling V R := by
  classical
  have _ := hRoot; obtain ⟨N, hN, cyc₀, hcirc₀⟩ := hcirc; let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨htar₀, hsc⟩ := isStronglyConnected_of_circular hNS hNoIn hN cyc₀ hcirc₀
  by_cases hN1 : N = 1
  · subst hN1; let v₀ := cyc₀ 0
    have hall_v0 (x : V) (hx : x ≠ R) : x = v₀.1 := by
      let xC : Quiver.ComplSubquiver ({R} : Set V) := ⟨x, Set.mem_singleton_iff.not.mpr hx⟩
      exact (congrArg Subtype.val (cyc₀.apply_symm_apply xC)).symm.trans
        (congrArg (fun k ↦ (cyc₀ k).1) (Subsingleton.elim (cyc₀.symm xC) 0))
    obtain ⟨⟨zR, eR⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS R
    obtain ⟨⟨zv, ev⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS v₀.1
    obtain ⟨⟨tv, pv_raw⟩, htv, ⟨φ⟩⟩ := exists_path_reroot_iso_of_shared_root_child hNoIn hsc hcoc
      (hall_v0 zR (star_target_ne_root hNoIn ⟨zR, eR⟩) ▸ eR)
      (hall_v0 zv (star_target_ne_root hNoIn ⟨zv, ev⟩) ▸ ev)
    dsimp at htv; cases htv
    obtain ⟨p₀, ⟨ep, rfl⟩⟩ := pathSplitLast pv_raw (Set.mem_singleton_iff.not.mp v₀.2)
    obtain ⟨g, hg⟩ := unfoldingAutOfRerootIso
      ((treeRerootRootEquiv (isDirectedTree_unfoldingVertex R)).symm.trans φ)
    let _ : Fintype (Quiver.Star R) := Fintype.ofFinite _
    let _ : Fintype (Quiver.Star v₀.1) := Fintype.ofFinite _
    have hcard_eq : Nat.card (Quiver.Star R) = Nat.card (Quiver.Star v₀.1) + 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr
        ((Quiver.unfoldingNeighborSetRootEquiv R).symm.trans
          ((autNeighborEquiv g hg).trans (Quiver.unfoldingNeighborSetConsEquiv p₀ ep))),
        Fintype.card_sum, Fintype.card_unit, Nat.add_comm]
    have hunit (a b : Multiset Unit) (h : a.card = b.card) : a = b := by
      ext ⟨⟩; rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]; simpa using h
    exact hasActualLabelling_of_nonempty (X := Unit)
      { no_incoming_root := hNoIn, label := fun _ ↦ (), prevLabel := fun _ ↦ ()
        multiset := fun _ ↦ Multiset.replicate (Nat.card (Quiver.Star R)) ()
        out_add_prev := fun v ↦ hunit _ _ (by
          rw [hall_v0 v.1 v.2, Multiset.card_add, Multiset.card_map, card_outTargetMultiset,
            Multiset.card_singleton, Multiset.card_replicate, hcard_eq])
        incoming_eq := fun _ _ ↦ rfl
        root_multiset := hunit _ _ (by
          rw [Multiset.card_map, card_outTargetMultiset, Multiset.card_replicate]) }
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨⟨uR₀, eR₀⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS R
    let uRC : Quiver.ComplSubquiver ({R} : Set V) :=
      ⟨uR₀, Set.mem_singleton_iff.not.mpr (star_target_ne_root hNoIn ⟨uR₀, eR₀⟩)⟩
    let sh : Fin N := cyc₀.symm uRC - 1
    let cyc : Fin N ≃ Quiver.ComplSubquiver ({R} : Set V) := (Equiv.addRight sh).trans cyc₀
    obtain ⟨htar, _⟩ := isStronglyConnected_of_circular hNS hNoIn hN cyc fun i j hij ↦
      add_right_cancel ((hcirc₀ (i + sh) (j + sh) hij).trans (add_right_comm i sh 1))
    have hcyc1 : (cyc 1).1 = uR₀ := by
      change (cyc₀ (1 + sh)).1 = uR₀; dsimp [sh]; rw [add_sub_cancel, cyc₀.apply_symm_apply]
    have hstep_root (i : Fin N) (fR : R ⟶ (cyc i).1) :
        ∃ (p₀ : Quiver.UnfoldingVertex R) (ep : p₀.target ⟶ (cyc (i - 1)).1) (s₀ : Quiver.Star R)
          (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R),
          g ⟨(cyc (i - 1)).1, p₀.path.cons ep⟩ = Quiver.unfoldingRoot R ∧
          g p₀ = ⟨s₀.1, (Quiver.unfoldingRoot R).path.cons s₀.2⟩ ∧
          (∀ s : Quiver.Star R, s ≠ s₀ → s.1 = (cyc i).1) ∧
          Nat.card (Quiver.Star R) = Nat.card (Quiver.Star (cyc (i - 1)).1) + 1 := by
      obtain ⟨s_prev⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS (cyc (i - 1)).1
      obtain ⟨⟨tw, pw_raw⟩, htw, ⟨φ⟩⟩ := exists_path_reroot_iso_of_shared_root_child hNoIn hsc hcoc
        fR ((by rw [sub_add_cancel] : (cyc (i - 1 + 1)).1 = (cyc i).1) ▸
          (htar (i - 1) s_prev ▸ s_prev.2))
      dsimp at htw; cases htw
      obtain ⟨p₀, ⟨ep, rfl⟩⟩ := pathSplitLast pw_raw (Set.mem_singleton_iff.not.mp (cyc (i - 1)).2)
      let p : Quiver.UnfoldingVertex R := ⟨(cyc (i - 1)).1, p₀.path.cons ep⟩
      obtain ⟨g, hg⟩ := unfoldingAutOfRerootIso
        (φ.symm.trans (treeRerootRootEquiv (isDirectedTree_unfoldingVertex R)))
      let eqNp := Quiver.unfoldingNeighborSetConsEquiv p₀ ep
      let eqNR := Quiver.unfoldingNeighborSetRootEquiv R
      let σ : Unit ⊕ Quiver.Star (cyc (i - 1)).1 ≃ Quiver.Star R :=
        eqNp.symm.trans ((autNeighborEquiv g hg).trans eqNR)
      let s₀ : Quiver.Star R := σ (.inl ())
      let _ : Fintype (Quiver.Star R) := Fintype.ofFinite _
      let _ : Fintype (Quiver.Star (cyc (i - 1)).1) := Fintype.ofFinite _
      refine ⟨p₀, ep, s₀, g, hg, congrArg Subtype.val
          (eqNR.symm_apply_apply (autNeighborEquiv g hg (eqNp.symm (.inl ())))).symm,
        fun s hs ↦ ?_, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← Fintype.card_congr σ, Fintype.card_sum, Fintype.card_unit, Nat.add_comm]⟩
      rcases hsym : σ.symm s with ⟨⟩ | t
      · exact (hs ((congrArg σ hsym).symm.trans (σ.apply_symm_apply s)).symm).elim
      · have hgt : g ⟨t.1, p.path.cons t.2⟩ = ⟨s.1, (Quiver.unfoldingRoot R).path.cons s.2⟩ :=
          (congrArg Subtype.val (eqNR.symm_apply_apply
            (autNeighborEquiv g hg (eqNp.symm (.inr t))))).symm.trans (congrArg
              (fun z : Quiver.Star R ↦ (⟨z.1, (Quiver.unfoldingRoot R).path.cons z.2⟩ :
                Quiver.UnfoldingVertex R)) ((congrArg σ hsym).symm.trans (σ.apply_symm_apply s)))
        exact (target_eq_of_halfTree_aut hNoIn hNR g hg t s hgt).symm.trans
          ((htar (i - 1) t).trans (by rw [sub_add_cancel]))
    have hstep1 := hstep_root 1 (hcyc1.symm ▸ eR₀); rw [sub_self] at hstep1
    obtain ⟨p₀, ep, s₀, g, hg_p, hg_p0, hs₀_other, hcard_1⟩ := hstep1
    let i₁ := cyc.symm ⟨s₀.1, Set.mem_singleton_iff.not.mpr (star_target_ne_root hNoIn s₀)⟩
    have hs0_i1 : (cyc i₁).1 = s₀.1 := congrArg Subtype.val (cyc.apply_symm_apply _)
    obtain ⟨_, _, s₁, _, _, _, hs₁_other, _⟩ := hstep_root i₁ (hs0_i1 ▸ s₀.2)
    let _ : Fintype (Quiver.Star R) := Fintype.ofFinite _
    let eFin := Fintype.equivFin (Quiver.Star R)
    obtain ⟨idx, hidx0, hidx1⟩ := Fin.exists_ne_and_ne_of_two_lt (eFin s₀) (eFin s₁)
      (by rwa [← Nat.card_eq_fintype_card])
    let s₂ := eFin.symm idx
    have hs0_eq_cyc1 : s₀.1 = (cyc 1).1 := hs0_i1.symm.trans
      ((hs₁_other s₂ fun h ↦ hidx1 (by rw [← h, eFin.apply_symm_apply])).symm.trans
       (hs₀_other s₂ fun h ↦ hidx0 (by rw [← h, eFin.apply_symm_apply])))
    have hR_tar (s : Quiver.Star R) : s.1 = (cyc 1).1 :=
      if hs : s = s₀ then hs ▸ hs0_eq_cyc1 else hs₀_other s hs
    exact hasActualLabelling_of_nonempty (actualLabellingOfPalindromicCycle hNoIn hN2 cyc htar
      hR_tar hcard_1 (circular_deg_one_away_from_half hNS hNoIn hNR hN2 cyc htar hR_tar p₀ ep s₀ g
        hg_p hg_p0))
/-- Main strongly-connected complement theorem (non-redundant case): every finite sink-free rooted
quiver `(V, R)` with `t⁻¹(R) = ∅`, `2 < Nat.card (Quiver.Star R)`, strongly connected non-redundant
complement `Quiver.ComplSubquiver ({R} : Set V)`, and cocompact unfolding tree admits an actual
labelling. -/
theorem hasActualLabelling_of_stronglyConnected_complRoot
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcardR : 2 < Nat.card (Quiver.Star R))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    HasActualLabelling V R := by
  by_cases hcirc : IsCircularRootedGraph V R
  · exact hasActualLabelling_of_circular hRoot hNS hNoIn hcirc hNR hcardR hcoc
  · exact hasActualLabelling_of_nonCircular hRoot hNS hNoIn hsc hNR hcoc hcirc
private def mapComplPathNec {R : V} (rel : Quiver.NonEdgeCollapsingRel V)
    (hmk : ∀ u : V, Quiver.NecQuotient.mk rel u = Quiver.NecQuotient.mk rel R ↔ u = R) :
    ∀ {a b : Quiver.ComplSubquiver ({R} : Set V)}, Quiver.Path a b →
      Quiver.Path
        (⟨Quiver.NecQuotient.mk rel a.1,
          Set.mem_singleton_iff.not.mpr fun h ↦ Set.mem_singleton_iff.not.mp a.2 ((hmk a.1).mp h)⟩ :
          Quiver.ComplSubquiver ({Quiver.NecQuotient.mk rel R} : Set (Quiver.NecQuotient rel)))
        ⟨Quiver.NecQuotient.mk rel b.1,
          Set.mem_singleton_iff.not.mpr fun h ↦ Set.mem_singleton_iff.not.mp b.2 ((hmk b.1).mp h)⟩
  | _, _, .nil => .nil
  | _, _, @Quiver.Path.cons _ _ _ u w p e =>
    (mapComplPathNec rel hmk p).cons (Quiver.ComplSubquiver.ofHom
      (Set.mem_singleton_iff.not.mpr fun h ↦ Set.mem_singleton_iff.not.mp u.2 ((hmk u.1).mp h))
      (Set.mem_singleton_iff.not.mpr fun h ↦ Set.mem_singleton_iff.not.mp w.2 ((hmk w.1).mp h))
      ((Quiver.NecQuotient.proj rel).map e))
/-- Quotient corollary removing `Quiver.IsNonRedundant`: every finite sink-free rooted quiver
`(V, R)` with `t⁻¹(R) = ∅`, `2 < Nat.card (Quiver.Star R)`, strongly connected complement
`Quiver.ComplSubquiver ({R} : Set V)`, and cocompact unfolding tree admits an actual labelling. -/
theorem hasActualLabelling_of_stronglyConnected_complRoot_any
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcardR : 2 < Nat.card (Quiver.Star R))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    HasActualLabelling V R := by
  obtain ⟨rel, hmk_root, hNoInQ, ⟨eStarR⟩, hNR_raw⟩ :=
    Quiver.exists_rootPreserving_nonRedundant_necQuotient R hNoIn
  let RQ := Quiver.NecQuotient.mk rel R
  have hscQ : Quiver.IsStronglyConnected
      (Quiver.ComplSubquiver ({RQ} : Set (Quiver.NecQuotient rel))) := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    obtain ⟨u, rfl⟩ := Quiver.NecQuotient.mk_surjective rel x
    obtain ⟨w, rfl⟩ := Quiver.NecQuotient.mk_surjective rel y
    obtain ⟨p⟩ := hsc ⟨u, Set.mem_singleton_iff.not.mpr fun h ↦
        Set.mem_singleton_iff.not.mp hx ((hmk_root u).mpr h)⟩
      ⟨w, Set.mem_singleton_iff.not.mpr fun h ↦
        Set.mem_singleton_iff.not.mp hy ((hmk_root w).mpr h)⟩
    exact ⟨mapComplPathNec rel hmk_root p⟩
  have hNRQ : Quiver.IsNonRedundant
      (Quiver.ComplSubquiver ({RQ} : Set (Quiver.NecQuotient rel))) := by
    rw [Quiver.isNonRedundant_iff_unfolding_injective]; intro a b ⟨e⟩
    let ea := Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoInQ) a
    let eb := Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoInQ) b
    exact Subtype.ext (hNR_raw a.1 b.1 (Set.mem_singleton_iff.not.mp a.2)
      (Set.mem_singleton_iff.not.mp b.2) ⟨(ea.symm.trans e).trans eb⟩)
  have hcocQ : IsCocompactRootedTree (Quiver.UnfoldingVertex RQ)
      (isDirectedTree_unfoldingVertex RQ) := by
    rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
    exact (Quiver.unfoldingEquivOfNecQuotient rel R).toEquiv.underlyingGraphIso.isCocompact_iff.mp
      hcoc
  exact hasActualLabelling_of_necQuotient hRoot rel
    (hasActualLabelling_of_stronglyConnected_complRoot (Quiver.NecQuotient.isRootedGraph rel hRoot)
      (Quiver.NecQuotient.hasNoSinks rel hNS) hNoInQ hscQ hNRQ (by rwa [Nat.card_congr eStarR])
      hcocQ)
end CircularAndMain

end Papers.arxiv_2507_07503
