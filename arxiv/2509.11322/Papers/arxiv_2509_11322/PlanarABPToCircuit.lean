module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarFanInReduce
public import Papers.arxiv_2509_11322.PlanarTriangulation

import Mathlib.Tactic.Linarith

/-!
# Planar Algebraic Branching Programs to Planar Circuits

This module formalizes `Lemma lemma:abptockt` (`planar-abps.tex:7-22`): every (not necessarily
layered) planar Algebraic Branching Program of size `v` computing a polynomial `f` can be
converted into a fan-in-2 planar arithmetic circuit of size `≤ 10 * v` computing `f`.

## Main results

* `planar_abp_to_circuit`: `Lemma lemma:abptockt` (`planar-abps.tex:7-22`) — every planar ABP `P`
  admits a fan-in-2 planar arithmetic circuit `Φ` of size `≤ 10 * P.size` computing `P.evalPoly`.
* `planarCircuitSize_le_ten_mul_planarAbpSize`: complexity-measure corollary
  `C_p(f) ≤ 10 * A_p(f)` whenever `f` is computed by a planar ABP.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Finset

section PlanarABPToCircuit

variable {F ι : Type*} [CommSemiring F]

/-- Directed reachability in an `ABP`. -/
private def abpReach (P : ABP F ι) : Fin P.size → Fin P.size → Prop :=
  Relation.ReflTransGen fun a b => b ∈ P.outEdges a

omit [CommSemiring F] in
private lemma abpReach_le {P : ABP F ι} {u v : Fin P.size} (h : abpReach P u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt (P.acyclic _ _ hstep))

private lemma pathPoly_eq_zero_of_not_reach (P : ABP F ι) :
    ∀ k : ℕ, ∀ v : Fin P.size, v.val < k → ¬ abpReach P P.source v → P.pathPoly v = 0 := by
  intro k
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv hnr
    rw [P.pathPoly_eq]
    have hne : v ≠ P.source := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
    rw [ite_eq_right hne, zero_add]
    refine Finset.sum_eq_zero fun u hu => ?_
    have huv : v ∈ P.outEdges u := (P.mem_inEdges_iff).mp hu
    have hlt : u.val < k := by have := Fin.lt_def.mp (P.acyclic u v huv); omega
    have hnru : ¬ abpReach P P.source u := fun h => hnr (h.tail huv)
    rw [ih u hlt hnru, zero_mul]

/-- Step 1: Trim an ABP `P` (with `P.source` reaching `P.sink`) to the `s`-`t`-reachable subgraph,
preserving planarity, size (`≤ P.size`), and `evalPoly`, while guaranteeing every vertex lies on a
directed `source`-to-`sink` path. -/
private lemma trim_abp (P : ABP F ι) (hP : P.IsPlanar) (hreach : abpReach P P.source P.sink) :
    ∃ Q : ABP F ι,
      Q.size ≤ P.size ∧ Q.IsPlanar ∧ Q.evalPoly = P.evalPoly ∧
      (∀ v : Fin Q.size, abpReach Q Q.source v ∧ abpReach Q v Q.sink) := by
  classical
  let Good : Finset (Fin P.size) :=
    Finset.univ.filter fun v => abpReach P P.source v ∧ abpReach P v P.sink
  have hs_mem : P.source ∈ Good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, hreach⟩
  have ht_mem : P.sink ∈ Good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach, Relation.ReflTransGen.refl⟩
  let iso : Fin Good.card ≃o Good := Good.orderIsoOfFin rfl
  let emb : Fin Good.card ↪ Fin P.size :=
    ⟨fun i => (iso i).val, fun a b hab => iso.injective (Subtype.ext hab)⟩
  have hemb_lt : ∀ a b : Fin Good.card, emb a < emb b ↔ a < b := fun a b => by
    change (iso a : Fin P.size) < (iso b : Fin P.size) ↔ a < b
    exact iso.lt_iff_lt
  let sQ : Fin Good.card := iso.symm ⟨P.source, hs_mem⟩
  let tQ : Fin Good.card := iso.symm ⟨P.sink, ht_mem⟩
  have hsQ_val : emb sQ = P.source := congrArg Subtype.val (iso.apply_symm_apply ⟨P.source, hs_mem⟩)
  have htQ_val : emb tQ = P.sink := congrArg Subtype.val (iso.apply_symm_apply ⟨P.sink, ht_mem⟩)
  let Q : ABP F ι :=
    { size := Good.card
      source := sQ
      sink := tQ
      outEdges := fun u => Finset.univ.filter fun v => emb v ∈ P.outEdges (emb u)
      edgeLabel := fun u v => P.edgeLabel (emb u) (emb v)
      acyclic := fun u v hv => (hemb_lt u v).mp (P.acyclic (emb u) (emb v)
        (Finset.mem_filter.mp hv).2)
      source_indeg_zero := fun u hu =>
        P.source_indeg_zero (emb u) (hsQ_val ▸ (Finset.mem_filter.mp hu).2)
      sink_outdeg_zero := by
        ext v; simp [htQ_val, P.sink_outdeg_zero] }
  have hQsize : Q.size ≤ P.size := (Finset.card_le_univ Good).trans (by simp)
  have hQplanar : Q.IsPlanar := by
    rw [Q.isPlanar_iff]
    refine isPlanarGraph_of_emb emb (fun u v huv => ?_) (P.isPlanar_iff.mp hP)
    rw [Q.underlyingGraph_adj_iff] at huv
    rw [P.underlyingGraph_adj_iff]
    rcases huv with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr (Finset.mem_filter.mp h).2
  have hQreach_lift : ∀ a b : Fin Good.card, abpReach P (emb a) (emb b) → abpReach Q a b := by
    intro a b hab
    have hrec : ∀ x y : Fin P.size, abpReach P x y →
        ∀ (hx : x ∈ Good) (hy : y ∈ Good),
          abpReach Q (iso.symm ⟨x, hx⟩) (iso.symm ⟨y, hy⟩) := by
      intro x y hxy
      induction hxy with
      | refl => intro hx hy; exact Relation.ReflTransGen.refl
      | @tail z w hxz hzw ih =>
        intro hx hw
        have hz : z ∈ Good :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2.1.trans hxz,
            Relation.ReflTransGen.head hzw (Finset.mem_filter.mp hw).2.2⟩
        refine (ih hx hz).tail ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have he1 : emb (iso.symm ⟨z, hz⟩) = z := congrArg Subtype.val (iso.apply_symm_apply ⟨z, hz⟩)
        have he2 : emb (iso.symm ⟨w, hw⟩) = w := congrArg Subtype.val (iso.apply_symm_apply ⟨w, hw⟩)
        rwa [he1, he2]
    have ha : emb a ∈ Good := (iso a).property
    have hb : emb b ∈ Good := (iso b).property
    have h1 := hrec (emb a) (emb b) hab ha hb
    have ha_eq : iso.symm ⟨emb a, ha⟩ = a := iso.symm_apply_apply a
    have hb_eq : iso.symm ⟨emb b, hb⟩ = b := iso.symm_apply_apply b
    rwa [ha_eq, hb_eq] at h1
  have hQreach : ∀ v : Fin Q.size, abpReach Q Q.source v ∧ abpReach Q v Q.sink := fun v => by
    have hv := (Finset.mem_filter.mp (iso v).property).2
    exact ⟨hQreach_lift sQ v (hsQ_val.symm ▸ hv.1), hQreach_lift v tQ (htQ_val.symm ▸ hv.2)⟩
  have hQpoly : ∀ k : ℕ, ∀ v : Fin Q.size, v.val < k → Q.pathPoly v = P.pathPoly (emb v) := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      rw [Q.pathPoly_eq, P.pathPoly_eq]
      have hite : (if v = Q.source then (1 : MvPolynomial ι F) else 0) =
          if emb v = P.source then 1 else 0 := by
        by_cases hvs : v = Q.source
        · rw [ite_eq_left hvs, ite_eq_left (by rw [hvs]; exact hsQ_val)]
        · rw [ite_eq_right hvs, ite_eq_right (fun h => hvs (emb.injective (h.trans hsQ_val.symm)))]
      rw [hite]
      congr 1
      -- Partition `P.inEdges (emb v)` into vertices in `Good` (image of `Q.inEdges v`) and outside
      -- `Good` (whose `P.pathPoly = 0` because they are not reachable from `P.source`!).
      have hsub : (Q.inEdges v).image emb ⊆ P.inEdges (emb v) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact P.mem_inEdges_iff.mpr (Finset.mem_filter.mp (Q.mem_inEdges_iff.mp hu)).2
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huv := Q.acyclic u v (Q.mem_inEdges_iff.mp hu)
        rw [ih u (by have := Fin.lt_def.mp huv; omega)]
      · intro x hxP hxnot
        have hxv : emb v ∈ P.outEdges x := P.mem_inEdges_iff.mp hxP
        have hnr : ¬ abpReach P P.source x := by
          intro hrx
          have hxG : x ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx,
            Relation.ReflTransGen.head hxv (Finset.mem_filter.mp (iso v).property).2.2⟩
          apply hxnot
          refine Finset.mem_image.mpr ⟨iso.symm ⟨x, hxG⟩, ?_,
            congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxG⟩)⟩
          rw [Q.mem_inEdges_iff]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have he1 : emb (iso.symm ⟨x, hxG⟩) = x :=
            congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxG⟩)
          rwa [he1]
        rw [pathPoly_eq_zero_of_not_reach P P.size x x.isLt hnr, zero_mul]
  refine ⟨Q, hQsize, hQplanar, ?_, hQreach⟩
  rw [Q.evalPoly_eq, P.evalPoly_eq, hQpoly Q.size Q.sink Q.sink.isLt, htQ_val]

/-- **Lemma `lemma:abptockt`** (`planar-abps.tex:7-22`): every planar Algebraic Branching Program
`P` of size `v` can be converted into a fan-in-2 planar arithmetic circuit `Φ` of size
`≤ 10 * v` computing `P.evalPoly`. -/
theorem planar_abp_to_circuit (P : ABP F ι) (hP : P.IsPlanar) :
    ∃ Φ : ArithCircuit F ι,
      Φ.size ≤ 10 * P.size ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.Computes P.evalPoly := by
  classical
  have hPpos : 1 ≤ P.size := Nat.pos_of_ne_zero (Fin.pos P.source).ne'
  by_cases hreach : abpReach P P.source P.sink
  · -- Trim `P` to `s`-`t`-reachable planar ABP `Q`!
    obtain ⟨Q, hQsz, hQplanar, hQeval, hQreach⟩ := trim_abp P hP hreach
    -- Build the edge-subdivided circuit `Φ₀` with `Q.size + 2 * |E(Q)|` gates!
    -- List all directed edges of `Q` as `edges : Fin E → Fin Q.size × Fin Q.size` with `u < v`.
    let edgeFinset : Finset (Fin Q.size × Fin Q.size) :=
      Finset.univ.filter fun p => p.2 ∈ Q.outEdges p.1
    let E := edgeFinset.card
    let edgeEquiv : Fin E ≃ edgeFinset := (edgeFinset.equivFin).symm
    -- Vertex layout of `Φ₀` (`size = E + (Q.size + E)`? Wait: keep topological order!):
    -- Place ALL `E` leaves `l_e` FIRST (`0 .. E - 1`), then interleave `(m_e, v)` OR better:
    -- `Q.size + 2 * E`: sort all vertices by `(tier, idx)`!
    -- Even simpler: index `Fin (E + Q.size + E)`? NO — `u` must come BEFORE `m_{(u,v)}` which
    -- must come BEFORE `v`!
    -- Solution: encode vertex `(u, 0)` for original `u`, `(v, 1 + rank)`? No, `u < v` so placing
    -- `m_{(u, v)}` at `(v, rank)` BEFORE `(v, last)` makes `u < m_{(u,v)} < v` AUTOMATICALLY!
    -- Count: `Fin (Q.size + 2 * E)` via explicit bijection sorting `Fin (Q.size + 2 * E)`!
    -- Use `Slot`: `leaf e` (key `0`), `mul e` (key `2*e.2+1`), `orig v` (key `2*v+2`).
    -- Wait: `orig u` has key `2 * u + 2`, `mul (u, v)` has key `2 * v + 1`: since `u < v`,
    -- `2 * u + 2 ≤ 2 * v < 2 * v + 1 < 2 * v + 2`! STRICTLY INCREASING ALONG EVERY WIRE!!
    let Slot := Fin E ⊕ Fin E ⊕ Fin Q.size
    let B := E + 1
    let key : Slot → ℕ
      | .inl e => e.val
      | .inr (.inl e) => B * (2 * (edgeEquiv e).val.2.val + 1) + e.val
      | .inr (.inr v) => B * (2 * v.val + 2)
    have hkey_inj : Function.Injective key := by
      have hBpos : 0 < B := Nat.succ_pos E
      rintro (e1 | e1 | v1) (e2 | e2 | v2) h
      · simp only [key] at h; exact congrArg Sum.inl (Fin.ext h)
      · simp only [key, B] at h; nlinarith [e1.isLt, e2.isLt]
      · simp only [key, B] at h; nlinarith [e1.isLt]
      · simp only [key, B] at h; nlinarith [e1.isLt, e2.isLt]
      · simp only [key] at h
        have hmod := congrArg (· % B) h
        simp only [Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : e1.val < B),
          Nat.mod_eq_of_lt (by omega : e2.val < B)] at hmod
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hmod)
      · simp only [key] at h
        have hdiv := congrArg (· / B) h
        rw [Nat.mul_add_div hBpos, Nat.mul_div_right _ hBpos,
          Nat.div_eq_of_lt (by omega : e1.val < B), add_zero] at hdiv
        omega
      · simp only [key, B] at h; nlinarith [e2.isLt]
      · simp only [key] at h
        have hdiv := congrArg (· / B) h
        rw [Nat.mul_add_div hBpos, Nat.mul_div_right _ hBpos,
          Nat.div_eq_of_lt (by omega : e2.val < B), add_zero] at hdiv
        omega
      · simp only [key] at h
        have hdiv := congrArg (· / B) h
        rw [Nat.mul_div_right _ hBpos, Nat.mul_div_right _ hBpos] at hdiv
        exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
    let ord : LinearOrder Slot := LinearOrder.lift' key hkey_inj
    let iso_ord := @Fintype.orderIsoFinOfCardEq Slot ord _ _ rfl
    let iso : Fin (Fintype.card Slot) ≃ Slot := iso_ord.toEquiv
    have hlt_iso : ∀ a b : Fin (Fintype.card Slot), a < b ↔ key (iso a) < key (iso b) :=
      fun a b => (@OrderIso.lt_iff_lt _ _ _ ord.toPreorder iso_ord a b).symm
    have hcardSlot : Fintype.card Slot = Q.size + 2 * E := by
      simp only [Slot, Fintype.card_sum, Fintype.card_fin]; omega
    let leafV (e : Fin E) : Fin (Fintype.card Slot) := iso.symm (.inl e)
    let mulV (e : Fin E) : Fin (Fintype.card Slot) := iso.symm (.inr (.inl e))
    let origV (v : Fin Q.size) : Fin (Fintype.card Slot) := iso.symm (.inr (.inr v))
    have hleaf_lt_mul : ∀ e : Fin E, leafV e < mulV e := fun e => by
      rw [hlt_iso, iso.apply_symm_apply, iso.apply_symm_apply]
      dsimp only [key, B]; nlinarith [e.isLt]
    have horig_lt_mul : ∀ e : Fin E, origV (edgeEquiv e).val.1 < mulV e := fun e => by
      have hlt := Fin.lt_def.mp (Q.acyclic _ _ (Finset.mem_filter.mp (edgeEquiv e).property).2)
      rw [hlt_iso, iso.apply_symm_apply, iso.apply_symm_apply]
      dsimp only [key, B]; nlinarith [e.isLt]
    have hmul_lt_orig : ∀ e : Fin E, mulV e < origV (edgeEquiv e).val.2 := fun e => by
      rw [hlt_iso, iso.apply_symm_apply, iso.apply_symm_apply]
      dsimp only [key, B]; nlinarith [e.isLt]
    let Φ₀ : ArithCircuit F ι :=
      { size := Fintype.card Slot
        gate := fun z => match iso z with
          | .inl e => match Q.edgeLabel (edgeEquiv e).val.1 (edgeEquiv e).val.2 with
            | .inl x => .var x
            | .inr c => .const c
          | .inr (.inl _) => .mul
          | .inr (.inr v) => if v = Q.source then .const 1 else .add
        inEdges := fun z => match iso z with
          | .inl _ => ∅
          | .inr (.inl e) => {leafV e, origV (edgeEquiv e).val.1}
          | .inr (.inr v) =>
              (Finset.univ.filter fun e : Fin E => (edgeEquiv e).val.2 = v).image mulV
        wireWeight := fun _ _ => 1
        acyclic := fun z a ha => by
          cases hz : iso z with
          | inl e => simp [hz] at ha
          | inr r =>
            cases r with
            | inl e =>
              have hzeq : z = mulV e := iso.injective (hz.trans (iso.apply_symm_apply _).symm)
              rw [hz] at ha; dsimp only at ha; rw [hzeq]
              rcases Finset.mem_insert.mp ha with rfl | h2
              · exact hleaf_lt_mul e
              · rw [Finset.mem_singleton.mp h2]; exact horig_lt_mul e
            | inr v =>
              have hzeq : z = origV v := iso.injective (hz.trans (iso.apply_symm_apply _).symm)
              rw [hz] at ha; dsimp only at ha; rw [hzeq]
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
              have hev := (Finset.mem_filter.mp he).2
              exact hev ▸ hmul_lt_orig e
        input_inEdges_empty := fun z hz => by
          cases hz' : iso z with
          | inl e => rfl
          | inr r =>
            cases r with
            | inl e => rw [hz'] at hz; dsimp only at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            | inr v =>
              rw [hz'] at hz; dsimp only at hz ⊢
              by_cases hvs : v = Q.source
              · subst hvs
                ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_exists, not_and]
                intro e he _
                exact Q.source_indeg_zero (edgeEquiv e).val.1
                  (he ▸ (Finset.mem_filter.mp (edgeEquiv e).property).2)
              · rw [ite_eq_right hvs] at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
    -- Prove `Φ₀.IsPlanar` by inducting on `k ≤ E`: subdivide edges `0 .. k-1` and add pendants!
    have hΦ₀_planar : Φ₀.IsPlanar := by
      -- Build graph `H_k` on `Fin (Q.size + 2 * k)` where edges `i < k` are subdivided (`m_i`) with
      -- pendant (`l_i`) and edges `i ≥ k` remain original edges!
      have hsub_ind : ∀ (k : ℕ) (hk : k ≤ E),
          IsPlanarGraph (SimpleGraph.fromRel fun a b : Fin (Q.size + 2 * k) =>
            (∃ (ha : a.val < Q.size) (hb : b.val < Q.size),
              ∃ e : Fin E, k ≤ e.val ∧
                (edgeEquiv e).val = (⟨a.val, ha⟩, ⟨b.val, hb⟩)) ∨
            (∃ j : Fin k,
              a.val = Q.size + 2 * j.val ∧
              (b.val = (edgeEquiv ⟨j.val, by omega⟩).val.1.val ∨
               b.val = (edgeEquiv ⟨j.val, by omega⟩).val.2.val ∨
               b.val = Q.size + 2 * j.val + 1))) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine isPlanarGraph_mono (G := Q.underlyingGraph) ?_ (Q.isPlanar_iff.mp hQplanar)
          intro a b hab
          rw [SimpleGraph.fromRel_adj] at hab
          rcases hab.2 with (⟨_, _, e, _, he⟩ | ⟨j, _⟩) | (⟨_, _, e, _, he⟩ | ⟨j, _⟩)
          · have hmem := (Finset.mem_filter.mp (edgeEquiv e).property).2
            rw [he] at hmem; exact Q.underlyingGraph_adj_iff.mpr (Or.inl hmem)
          · exact j.elim0
          · have hmem := (Finset.mem_filter.mp (edgeEquiv e).property).2
            rw [he] at hmem; exact Q.underlyingGraph_adj_iff.mpr (Or.inr hmem)
          · exact j.elim0
        | succ k ihk =>
          intro hk
          let ek : Fin E := ⟨k, hk⟩
          let uk : Fin Q.size := (edgeEquiv ek).val.1
          let vk : Fin Q.size := (edgeEquiv ek).val.2
          let Gk := SimpleGraph.fromRel fun a b : Fin (Q.size + 2 * k) =>
            (∃ (ha : a.val < Q.size) (hb : b.val < Q.size),
              ∃ e : Fin E, k ≤ e.val ∧
                (edgeEquiv e).val = (⟨a.val, ha⟩, ⟨b.val, hb⟩)) ∨
            (∃ j : Fin k,
              a.val = Q.size + 2 * j.val ∧
              (b.val = (edgeEquiv ⟨j.val, by omega⟩).val.1.val ∨
               b.val = (edgeEquiv ⟨j.val, by omega⟩).val.2.val ∨
               b.val = Q.size + 2 * j.val + 1))
          have hGk : IsPlanarGraph Gk := ihk (by omega)
          let uk' : Fin (Q.size + 2 * k) := ⟨uk.val, by omega⟩
          let vk' : Fin (Q.size + 2 * k) := ⟨vk.val, by omega⟩
          have huk_ne_vk : uk' ≠ vk' := fun h => by
            have hv := congrArg Fin.val h
            have h' : uk = vk := Fin.ext hv
            exact lt_irrefl uk (h' ▸
              Q.acyclic uk vk (Finset.mem_filter.mp (edgeEquiv ek).property).2)
          have hadj_k : Gk.Adj uk' vk' := by
            rw [SimpleGraph.fromRel_adj]
            exact ⟨huk_ne_vk, Or.inl (Or.inl ⟨uk.isLt, vk.isLt, ek, le_rfl, rfl⟩)⟩
          have hsub1 := isPlanarGraph_subdivideEdge Gk uk' vk' hadj_k hGk
          have hsub2 := isPlanarGraph_addPendant _ (Fin.last (Q.size + 2 * k)) hsub1
          -- Map `Fin (Q.size + 2 * (k + 1))` identically onto `Fin ((Q.size + 2 * k + 1) + 1)`!
          let castE : Fin (Q.size + 2 * (k + 1)) ↪ Fin (Q.size + 2 * k + 1 + 1) :=
            ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (congrArg Fin.val h)⟩
          have hcast : ∀ z : Fin (Q.size + 2 * (k + 1)), (castE z).val = z.val := fun _ => rfl
          refine isPlanarGraph_of_emb castE (fun a b hab => ?_) hsub2
          have hne_ab : a ≠ b := by rw [SimpleGraph.fromRel_adj] at hab; exact hab.1
          have hne_c : castE a ≠ castE b := fun h => hne_ab (castE.injective h)
          rw [SimpleGraph.fromRel_adj] at hab ⊢
          refine ⟨hne_c, ?_⟩
          have hdir : ∀ x y : Fin (Q.size + 2 * (k + 1)), x ≠ y →
              ((∃ (hx : x.val < Q.size) (hy : y.val < Q.size),
                ∃ e : Fin E, k + 1 ≤ e.val ∧ (edgeEquiv e).val = (⟨x.val, hx⟩, ⟨y.val, hy⟩)) ∨
               (∃ j : Fin (k + 1), x.val = Q.size + 2 * j.val ∧
                 (y.val = (edgeEquiv ⟨j.val, by omega⟩).val.1.val ∨
                  y.val = (edgeEquiv ⟨j.val, by omega⟩).val.2.val ∨
                  y.val = Q.size + 2 * j.val + 1))) →
              ((∃ (ha' : (castE x).val < Q.size + 2 * k + 1)
                  (hb' : (castE y).val < Q.size + 2 * k + 1),
                (SimpleGraph.fromRel fun p q : Fin (Q.size + 2 * k + 1) =>
                  (∃ (hp : p.val < Q.size + 2 * k) (hq : q.val < Q.size + 2 * k),
                    Gk.Adj ⟨p.val, hp⟩ ⟨q.val, hq⟩ ∧
                      s(⟨p.val, hp⟩, ⟨q.val, hq⟩) ≠ s(uk', vk')) ∨
                  (p = Fin.last (Q.size + 2 * k) ∧ (q = uk'.castSucc ∨ q = vk'.castSucc))).Adj
                  ⟨(castE x).val, ha'⟩ ⟨(castE y).val, hb'⟩) ∨
               (castE x = Fin.last (Q.size + 2 * k + 1) ∧
                 castE y = (Fin.last (Q.size + 2 * k)).castSucc)) ∨
              ((∃ (ha' : (castE y).val < Q.size + 2 * k + 1)
                  (hb' : (castE x).val < Q.size + 2 * k + 1),
                (SimpleGraph.fromRel fun p q : Fin (Q.size + 2 * k + 1) =>
                  (∃ (hp : p.val < Q.size + 2 * k) (hq : q.val < Q.size + 2 * k),
                    Gk.Adj ⟨p.val, hp⟩ ⟨q.val, hq⟩ ∧
                      s(⟨p.val, hp⟩, ⟨q.val, hq⟩) ≠ s(uk', vk')) ∨
                  (p = Fin.last (Q.size + 2 * k) ∧ (q = uk'.castSucc ∨ q = vk'.castSucc))).Adj
                  ⟨(castE y).val, ha'⟩ ⟨(castE x).val, hb'⟩) ∨
               (castE y = Fin.last (Q.size + 2 * k + 1) ∧
                 castE x = (Fin.last (Q.size + 2 * k)).castSucc)) := by
            intro x y hxy h
            rcases h with ⟨hx, hy, e, he, heq⟩ | ⟨j, hjx, hjy⟩
            · left; left
              refine ⟨by rw [hcast]; omega, by rw [hcast]; omega, ?_⟩
              rw [SimpleGraph.fromRel_adj]
              refine ⟨fun h => hxy (Fin.ext (by simpa [hcast] using congrArg Fin.val h)),
                Or.inl (Or.inl ?_)⟩
              refine ⟨by rw [hcast]; omega, by rw [hcast]; omega, ?_, ?_⟩
              · rw [SimpleGraph.fromRel_adj]
                exact ⟨fun h => hxy (Fin.ext (by simpa [hcast] using congrArg Fin.val h)),
                  Or.inl (Or.inl ⟨hx, hy, e, by omega, heq⟩)⟩
              · intro hsym
                rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hx' : (⟨x.val, hx⟩ : Fin Q.size) = uk :=
                    Fin.ext (by simpa [hcast, uk'] using congrArg Fin.val h1)
                  have hy' : (⟨y.val, hy⟩ : Fin Q.size) = vk :=
                    Fin.ext (by simpa [hcast, vk'] using congrArg Fin.val h2)
                  have : e = ek := edgeEquiv.injective (Subtype.ext (heq.trans (Prod.ext hx' hy')))
                  have := congrArg Fin.val this; dsimp [ek] at this; omega
                · have hx' : (⟨x.val, hx⟩ : Fin Q.size) = vk :=
                    Fin.ext (by simpa [hcast, vk'] using congrArg Fin.val h1)
                  have hy' : (⟨y.val, hy⟩ : Fin Q.size) = uk :=
                    Fin.ext (by simpa [hcast, uk'] using congrArg Fin.val h2)
                  have hlt1 := Q.acyclic _ _ (Finset.mem_filter.mp (edgeEquiv e).property).2
                  have hlt2 := Q.acyclic _ _ (Finset.mem_filter.mp (edgeEquiv ek).property).2
                  rw [heq, hx', hy'] at hlt1
                  exact lt_asymm hlt1 hlt2
            · by_cases hjk : j.val < k
              · left; left
                refine ⟨by rw [hcast]; omega, by
                  rcases hjy with h1 | h2 | h3 <;> (rw [hcast]; omega), ?_⟩
                rw [SimpleGraph.fromRel_adj]
                refine ⟨fun h => hxy (Fin.ext (by simpa [hcast] using congrArg Fin.val h)),
                  Or.inl (Or.inl ?_)⟩
                refine ⟨by rw [hcast]; omega, by
                  rcases hjy with h1 | h2 | h3 <;> (rw [hcast]; omega), ?_, ?_⟩
                · rw [SimpleGraph.fromRel_adj]
                  exact ⟨fun h => hxy (Fin.ext (by simpa [hcast] using congrArg Fin.val h)),
                    Or.inl (Or.inr ⟨⟨j.val, hjk⟩, hjx, hjy⟩)⟩
                · intro hsym
                  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; rw [hcast] at this; dsimp [uk'] at this; omega
                  · have := congrArg Fin.val h1; rw [hcast] at this; dsimp [vk'] at this; omega
              · have hjeq : j.val = k := by omega
                rcases hjy with h1 | h2 | h3
                · left; left
                  refine ⟨by rw [hcast]; omega, by rw [hcast]; omega, ?_⟩
                  rw [SimpleGraph.fromRel_adj]
                  refine ⟨fun h => hxy (Fin.ext (by simpa [hcast] using congrArg Fin.val h)),
                    Or.inl (Or.inr ?_)⟩
                  refine ⟨Fin.ext (by simp only [hcast, Fin.val_last]; omega), Or.inl (Fin.ext ?_)⟩
                  have hje : (⟨j.val, by omega⟩ : Fin E) = ek := Fin.ext hjeq
                  rw [hcast]; dsimp [uk', uk]; rw [h1, hje]
                · left; left
                  refine ⟨by rw [hcast]; omega, by rw [hcast]; omega, ?_⟩
                  rw [SimpleGraph.fromRel_adj]
                  refine ⟨fun h => hxy (Fin.ext (by simpa [hcast] using congrArg Fin.val h)),
                    Or.inl (Or.inr ?_)⟩
                  refine ⟨Fin.ext (by simp only [hcast, Fin.val_last]; omega), Or.inr (Fin.ext ?_)⟩
                  have hje : (⟨j.val, by omega⟩ : Fin E) = ek := Fin.ext hjeq
                  rw [hcast]; dsimp [vk', vk]; rw [h2, hje]
                · right; right
                  exact ⟨Fin.ext (by simp only [hcast, Fin.val_last]; omega),
                    Fin.ext (by simp only [hcast, Fin.val_castSucc, Fin.val_last]; omega)⟩
          rcases hab.2 with h | h
          · exact hdir a b hne_ab h
          · exact (hdir b a hne_ab.symm h).symm
      -- Embed `Φ₀.underlyingGraph` into `H_E`!
      let embG : Fin Φ₀.size ↪ Fin (Q.size + 2 * E) :=
        ⟨fun z => match iso z with
          | .inl e => ⟨Q.size + 2 * e.val + 1, by omega⟩
          | .inr (.inl e) => ⟨Q.size + 2 * e.val, by omega⟩
          | .inr (.inr v) => ⟨v.val, by omega⟩,
          fun a b hab => by
            apply iso.injective
            cases ha : iso a with
            | inl e1 =>
              cases hb : iso b with
              | inl e2 =>
                simp [ha, hb] at hab; exact congrArg Sum.inl (Fin.ext (by omega))
              | inr r => cases r <;> (simp [ha, hb] at hab; omega)
            | inr r1 =>
              cases r1 with
              | inl e1 =>
                cases hb : iso b with
                | inl e2 => simp [ha, hb] at hab; omega
                | inr r2 =>
                  cases r2 with
                  | inl e2 =>
                    simp [ha, hb] at hab
                    exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
                  | inr v2 => simp [ha, hb] at hab; omega
              | inr v1 =>
                cases hb : iso b with
                | inl e2 => simp [ha, hb] at hab; omega
                | inr r2 =>
                  cases r2 with
                  | inl e2 => simp [ha, hb] at hab; omega
                  | inr v2 =>
                    have hab' : v1.val = v2.val := by simpa [ha, hb] using hab
                    exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext hab')⟩
      refine Φ₀.isPlanar_iff.mpr (isPlanarGraph_of_emb embG (fun a b hab => ?_) (hsub_ind E le_rfl))
      have hne_ab : a ≠ b := Φ₀.underlyingGraph.ne_of_adj hab
      rw [SimpleGraph.fromRel_adj]
      refine ⟨fun h => hne_ab (embG.injective h), ?_⟩
      have hembG : ∀ z : Fin Φ₀.size, (embG z).val = match iso z with
          | .inl e => Q.size + 2 * e.val + 1
          | .inr (.inl e) => Q.size + 2 * e.val
          | .inr (.inr v) => v.val := fun z => by
        change (match iso z with
          | .inl e => (⟨Q.size + 2 * e.val + 1, by omega⟩ : Fin (Q.size + 2 * E))
          | .inr (.inl e) => ⟨Q.size + 2 * e.val, by omega⟩
          | .inr (.inr v) => ⟨v.val, by omega⟩).val = _
        cases iso z with | inl _ => rfl | inr r => cases r <;> rfl
      have hdir : ∀ x y : Fin Φ₀.size, x ∈ Φ₀.inEdges y →
          (∃ j : Fin E, (embG y).val = Q.size + 2 * j.val ∧
            ((embG x).val = (edgeEquiv j).val.1.val ∨ (embG x).val = (edgeEquiv j).val.2.val ∨
             (embG x).val = Q.size + 2 * j.val + 1)) ∨
          (∃ j : Fin E, (embG x).val = Q.size + 2 * j.val ∧
            ((embG y).val = (edgeEquiv j).val.1.val ∨ (embG y).val = (edgeEquiv j).val.2.val ∨
             (embG y).val = Q.size + 2 * j.val + 1)) := by
        intro x y hxy
        cases hy : iso y with
        | inl e => simp [Φ₀, hy] at hxy
        | inr r =>
          cases r with
          | inl e =>
            simp only [Φ₀, hy, Finset.mem_insert, Finset.mem_singleton] at hxy
            left; refine ⟨e, by rw [hembG, hy], ?_⟩
            rcases hxy with rfl | rfl
            · right; right; rw [hembG]; simp [leafV]
            · left; rw [hembG]; simp [origV]
          | inr v =>
            simp only [Φ₀, hy, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and] at hxy
            obtain ⟨e, hev, rfl⟩ := hxy
            right; refine ⟨e, by rw [hembG]; simp [mulV], Or.inr (Or.inl ?_)⟩
            rw [hembG, hy, hev]
      rw [Φ₀.underlyingGraph_adj_iff] at hab
      rcases hab with h | h
      · rcases hdir a b h with h1 | h2
        · exact Or.inr (Or.inr h1)
        · exact Or.inl (Or.inr h2)
      · rcases hdir b a h with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)
    -- Prove `Φ₀.gatePoly (origV v) = Q.pathPoly v` by strong induction on `v`!
    have hΦ₀_poly : ∀ k : ℕ, ∀ v : Fin Q.size, v.val < k →
        Φ₀.gatePoly (origV v) = Q.pathPoly v := by
      intro k
      induction k with
      | zero => intro v hv; omega
      | succ k ih =>
        intro v hv
        rw [Q.pathPoly_eq]
        by_cases hvs : v = Q.source
        · subst hvs
          have hgv : Φ₀.gate (origV Q.source) = .const 1 := by simp [Φ₀, origV]
          rw [Φ₀.gatePoly_const hgv, ite_eq_left rfl]
          have hemp : Q.inEdges Q.source = ∅ := by
            ext u; simp [Q.mem_inEdges_iff, Q.source_indeg_zero u]
          simp [hemp]
        · have hgv : Φ₀.gate (origV v) = .add := by simp [Φ₀, origV, hvs]
          rw [Φ₀.gatePoly_add hgv, ite_eq_right hvs, zero_add]
          have hin : Φ₀.inEdges (origV v) =
              (Finset.univ.filter fun e : Fin E => (edgeEquiv e).val.2 = v).image mulV := by
            simp [Φ₀, origV]
          rw [hin, Finset.sum_image (fun _ _ _ _ h => by
            have := congrArg iso h; simp only [mulV, iso.apply_symm_apply] at this
            exact Sum.inl.inj (Sum.inr.inj this))]
          refine Finset.sum_bij (fun e _ => (edgeEquiv e).val.1)
            (fun e he => by
              rw [Q.mem_inEdges_iff]
              have h1 := (Finset.mem_filter.mp he).2
              have h2 := (Finset.mem_filter.mp (edgeEquiv e).property).2
              rwa [h1] at h2)
            (fun e₁ he₁ e₂ he₂ h => by
              have h1 := (Finset.mem_filter.mp he₁).2
              have h2 := (Finset.mem_filter.mp he₂).2
              exact edgeEquiv.injective (Subtype.ext (Prod.ext h (h1.trans h2.symm))))
            (fun u hu => by
              have huv : v ∈ Q.outEdges u := Q.mem_inEdges_iff.mp hu
              let p : edgeFinset := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
              refine ⟨edgeEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp [p]
              · simp [p])
            (fun e he => by
              have hev : (edgeEquiv e).val.2 = v := (Finset.mem_filter.mp he).2
              have huv : v ∈ Q.outEdges (edgeEquiv e).val.1 :=
                hev ▸ (Finset.mem_filter.mp (edgeEquiv e).property).2
              have hlt : (edgeEquiv e).val.1.val < k := by
                have := Fin.lt_def.mp (Q.acyclic _ v huv); omega
              have hmul_g : Φ₀.gate (mulV e) = .mul := by simp [Φ₀, mulV]
              have hmul_in : Φ₀.inEdges (mulV e) = {leafV e, origV (edgeEquiv e).val.1} := by
                simp [Φ₀, mulV]
              have hne_lo : leafV e ≠ origV (edgeEquiv e).val.1 := fun h => by
                have := congrArg iso h; simp [leafV, origV] at this
              have hleaf_poly : Φ₀.gatePoly (leafV e) =
                  ABP.labelPoly (Q.edgeLabel (edgeEquiv e).val.1 v) := by
                rw [← hev]
                cases hlbl : Q.edgeLabel (edgeEquiv e).val.1 (edgeEquiv e).val.2 with
                | inl x =>
                  rw [Φ₀.gatePoly_var (x := x) (by simp [Φ₀, leafV, hlbl]), ABP.labelPoly_inl]
                | inr c =>
                  rw [Φ₀.gatePoly_const (c := c) (by simp [Φ₀, leafV, hlbl]), ABP.labelPoly_inr]
              rw [show Φ₀.wireWeight (mulV e) (origV v) = 1 from rfl, map_one, one_mul,
                Φ₀.gatePoly_mul hmul_g, hmul_in, Finset.prod_pair hne_lo]
              simp only [Φ₀, map_one, one_mul, hleaf_poly, ih _ hlt, mul_comm])
    -- Prove `s`-`t` reachability invariant `hAll` for `Φ₀`!
    have hreach_Q_to_Φ₀ : ∀ a b : Fin Q.size, abpReach Q a b →
        circuitReach Φ₀ (origV a) (origV b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y hax hxy ih =>
        let p : edgeFinset := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
        let e : Fin E := edgeEquiv.symm p
        have hstep1 : origV x ∈ Φ₀.inEdges (mulV e) := by
          simp [Φ₀, mulV, e, p]
        have hstep2 : mulV e ∈ Φ₀.inEdges (origV y) := by
          simp only [Φ₀, origV, iso.apply_symm_apply, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨e, by simp [e, p], rfl⟩
        exact (ih.tail hstep1).tail hstep2
    have hAll_Φ₀ : ∀ z : Fin Φ₀.size, 3 ≤ (Φ₀.inEdges z).card →
        Φ₀.gate z = .add ∧ (∀ u ∈ Φ₀.inEdges z, Φ₀.wireWeight u z = 1) ∧
        (∀ u ∈ Φ₀.inEdges z, circuitReach Φ₀ (origV Q.source) u) ∧
        (∀ w ∈ Φ₀.outEdges z, circuitReach Φ₀ w (origV Q.sink)) := by
      intro z hz3
      cases hz : iso z with
      | inl e => simp [Φ₀, hz] at hz3
      | inr r =>
        cases r with
        | inl e =>
          have hle : (Φ₀.inEdges z).card ≤ 2 := by
            have : Φ₀.inEdges z = {leafV e, origV (edgeEquiv e).val.1} := by simp [Φ₀, hz]
            rw [this]; exact Finset.card_le_two
          omega
        | inr v =>
          have hzeq : z = origV v := iso.injective (hz.trans (iso.apply_symm_apply _).symm)
          have hvs : v ≠ Q.source := by
            intro hs; subst hs
            have h0 : Φ₀.inEdges z = ∅ := Φ₀.input_inEdges_empty z (Or.inr ⟨1, by simp [Φ₀, hz]⟩)
            rw [h0] at hz3; simp at hz3
          refine ⟨by simp [Φ₀, hz, hvs], fun _ _ => rfl, fun u hu => ?_, fun w hw => ?_⟩
          · rw [hzeq] at hu
            simp only [Φ₀, origV, iso.apply_symm_apply, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hu
            obtain ⟨e, _, rfl⟩ := hu
            exact (hreach_Q_to_Φ₀ Q.source (edgeEquiv e).val.1 (hQreach _).1).tail
              (by simp [Φ₀, mulV])
          · rw [Φ₀.mem_outEdges_iff, hzeq] at hw
            cases hw' : iso w with
            | inl e => simp [Φ₀, hw'] at hw
            | inr r' =>
              cases r' with
              | inl e =>
                have hweq : w = mulV e := iso.injective (hw'.trans (iso.apply_symm_apply _).symm)
                have hmem : origV v ∈ ({leafV e, origV (edgeEquiv e).val.1} : Finset _) := by
                  simpa [Φ₀, hw'] using hw
                have hv_eq : v = (edgeEquiv e).val.1 := by
                  rcases Finset.mem_insert.mp hmem with h1 | h2
                  · exfalso; have := congrArg iso h1; simp [origV, leafV] at this
                  · have := congrArg iso (Finset.mem_singleton.mp h2)
                    simp only [origV, iso.apply_symm_apply] at this
                    exact Sum.inr.inj (Sum.inr.inj this)
                have hstep : mulV e ∈ Φ₀.inEdges (origV (edgeEquiv e).val.2) := by
                  simp only [Φ₀, origV, iso.apply_symm_apply, Finset.mem_image, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨e, rfl, rfl⟩
                rw [hweq]
                exact Relation.ReflTransGen.head hstep
                  (hreach_Q_to_Φ₀ (edgeEquiv e).val.2 Q.sink (hQreach _).2)
              | inr v' =>
                simp only [Φ₀, hw', Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hw
                obtain ⟨e, _, he⟩ := hw
                exfalso; have := congrArg iso he
                simp only [mulV, origV, iso.apply_symm_apply] at this
                cases this
    -- Bound the fan-in excess `M ≤ E` and `E ≤ 3 * Q.size`!
    have hM_le : ∑ z : Fin Φ₀.size, ((Φ₀.inEdges z).card - 2) ≤ E := by
      have hsplit : ∑ z : Fin Φ₀.size, ((Φ₀.inEdges z).card - 2) ≤
          ∑ v : Fin Q.size, (Finset.univ.filter fun e : Fin E => (edgeEquiv e).val.2 = v).card := by
        calc ∑ z : Fin Φ₀.size, ((Φ₀.inEdges z).card - 2)
            = ∑ s : Slot, ((Φ₀.inEdges (iso.symm s)).card - 2) :=
                Fintype.sum_equiv iso _ _ (fun z => by simp)
          _ = (∑ e : Fin E, ((Φ₀.inEdges (leafV e)).card - 2)) +
              ((∑ e : Fin E, ((Φ₀.inEdges (mulV e)).card - 2)) +
                ∑ v : Fin Q.size, ((Φ₀.inEdges (origV v)).card - 2)) := by
                simp only [Slot, Fintype.sum_sum_type, leafV, mulV, origV]
          _ ≤ 0 + (0 + ∑ v : Fin Q.size,
                (Finset.univ.filter fun e : Fin E => (edgeEquiv e).val.2 = v).card) := by
                have h01 : ∑ e : Fin E, ((Φ₀.inEdges (leafV e)).card - 2) = 0 :=
                  Finset.sum_eq_zero fun e _ => by simp [Φ₀, leafV]
                have h02 : ∑ e : Fin E, ((Φ₀.inEdges (mulV e)).card - 2) = 0 :=
                  Finset.sum_eq_zero fun e _ => by
                    have : (Φ₀.inEdges (mulV e)).card ≤ 2 := by
                      simpa [Φ₀, mulV] using
                        (Finset.card_le_two :
                          ({leafV e, origV (edgeEquiv e).val.1} : Finset _).card ≤ 2)
                    omega
                rw [h01, h02]; simp only [zero_add]
                refine Finset.sum_le_sum fun v _ => ?_
                have hin : (Φ₀.inEdges (origV v)).card ≤
                    (Finset.univ.filter fun e : Fin E => (edgeEquiv e).val.2 = v).card := by
                  simpa [Φ₀, origV] using Finset.card_image_le
                omega
          _ = _ := by omega
      have hsumE : (∑ v : Fin Q.size,
          (Finset.univ.filter fun e : Fin E => (edgeEquiv e).val.2 = v).card) = E := by
        have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin E)))
          (t := (Finset.univ : Finset (Fin Q.size)))
          (f := fun e => (edgeEquiv e).val.2) (fun _ _ => Finset.mem_univ _)
        simpa using h.symm
      exact hsplit.trans (le_of_eq hsumE)
    have hE_le : E ≤ 3 * Q.size := by
      have hE_eq : E = Q.underlyingGraph.edgeFinset.card := by
        refine Finset.card_bij (fun p _ => s(p.1, p.2))
          (fun p hp => by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact Q.underlyingGraph_adj_iff.mpr (Or.inl (Finset.mem_filter.mp hp).2))
          (fun p₁ hp₁ p₂ hp₂ h => by
            have h1 := Q.acyclic p₁.1 p₁.2 (Finset.mem_filter.mp hp₁).2
            have h2 := Q.acyclic p₂.1 p₂.2 (Finset.mem_filter.mp hp₂).2
            rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Prod.ext ha hb
            · exfalso; rw [ha, hb] at h1; exact lt_asymm h1 h2)
          (fun e he => by
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                Q.underlyingGraph_adj_iff] at he
              rcases he with hab | hba
              · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
              · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Sym2.eq_swap⟩)
      rw [hE_eq]
      by_cases h3 : 3 ≤ Q.size
      · exact (card_edgeFinset_le_of_isPlanarGraph Q.underlyingGraph
          (Q.isPlanar_iff.mp hQplanar) h3).trans (by omega)
      · have hle : Q.underlyingGraph.edgeFinset.card ≤
            (⊤ : SimpleGraph (Fin Q.size)).edgeFinset.card :=
          Finset.card_le_card fun e he => by
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with | _ a b => exact Q.underlyingGraph.ne_of_adj he
        have htop : (⊤ : SimpleGraph (Fin Q.size)).edgeFinset.card = Q.size.choose 2 := by
          simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin Q.size)
        have hch : Q.size.choose 2 ≤ 3 * Q.size := by
          have hsmall : ∀ m < 3, m.choose 2 ≤ 3 * m := by decide
          exact hsmall Q.size (by omega)
        exact hle.trans (htop ▸ hch)
    obtain ⟨Ψ, eΨ, hΨsz, hΨfi, hΨP, hΨpoly⟩ :=
      reduce_fanin_to_two _ Φ₀ rfl hΦ₀_planar (origV Q.source) (origV Q.sink) hAll_Φ₀
    refine ⟨Ψ, ?_, hΨfi, hΨP, (Ψ.computes_iff _).mpr ⟨eΨ (origV Q.sink), ?_⟩⟩
    · have : Φ₀.size = Q.size + 2 * E := hcardSlot
      omega
    · rw [hΨpoly (origV Q.sink), hΦ₀_poly Q.size Q.sink Q.sink.isLt, ← Q.evalPoly_eq, hQeval]
  · -- `P.sink` not reachable from `P.source`: `P.evalPoly = 0`!
    have hzero : P.evalPoly = 0 := by
      rw [P.evalPoly_eq]
      exact pathPoly_eq_zero_of_not_reach P P.size P.sink P.sink.isLt hreach
    let Φ0 : ArithCircuit F ι :=
      { size := 1
        gate := fun _ => .const 0
        inEdges := fun _ => ∅
        wireWeight := fun _ _ => 0
        acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
        input_inEdges_empty := fun _ _ => rfl }
    refine ⟨Φ0, by change 1 ≤ 10 * P.size; omega, (Φ0.isFanInTwo_iff).mpr fun _ => by simp [Φ0],
      ?_, ?_⟩
    · rw [Φ0.isPlanar_iff]
      refine isPlanarGraph_mono (G := ⊥) (fun u v huv => ?_) (isPlanarGraph_bot 1)
      rw [Φ0.underlyingGraph_adj_iff] at huv
      rcases huv with h | h <;> exact (Finset.notMem_empty _ h).elim
    · rw [Φ0.computes_iff]
      exact ⟨0, by rw [Φ0.gatePoly_const (c := 0) rfl, map_zero, hzero]⟩

/-- Complexity-measure corollary of `Lemma lemma:abptockt`: `C_p(f) ≤ 10 * A_p(f)` for every
polynomial `f` computable by a planar ABP. -/
theorem planarCircuitSize_le_ten_mul_planarAbpSize {f : MvPolynomial ι F}
    (hex : ∃ P : ABP F ι, P.IsPlanar ∧ P.evalPoly = f) :
    planarCircuitSize f ≤ 10 * planarAbpSize f := by
  let S : Set ℕ := {s : ℕ | ∃ P : ABP F ι, P.size = s ∧ P.IsPlanar ∧ P.evalPoly = f}
  have hne : S.Nonempty := by obtain ⟨P, hP, hf⟩ := hex; exact ⟨P.size, P, rfl, hP, hf⟩
  obtain ⟨P, hPsz, hPplan, hPeq⟩ := Nat.sInf_mem hne
  obtain ⟨Φ, hΦsz, hΦfi, hΦplan, hΦcomp⟩ := planar_abp_to_circuit P hPplan
  rw [hPeq] at hΦcomp
  have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F ι,
      Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsPlanar ∧ Ψ.Computes f} :=
    ⟨Φ, rfl, hΦfi, hΦplan, hΦcomp⟩
  exact (Nat.sInf_le hmem).trans (hΦsz.trans (by exact Nat.mul_le_mul_left 10 (le_of_eq hPsz)))

end PlanarABPToCircuit

end Papers.arxiv_2509_11322
