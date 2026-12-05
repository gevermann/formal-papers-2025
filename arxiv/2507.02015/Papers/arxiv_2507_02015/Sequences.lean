module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02015.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Lattice

/-!
# Marcello Sequences, Marcello Number, Termination, and Isomorphism Invariance

This module develops multi-step Marcello reachability (`MarcelloReachable`), Marcello sequences
(`IsMarcelloSequence`), the extended-natural Marcello number `marcelloNumber` (`\varpi(G)`),
spanning-subgraph monotonicity, termination for all non-null finite graphs, and graph
isomorphism invariance.

## Main declarations

* `MarcelloReachable`: multi-step Marcello completion in `k` global iterations.
* `IsMarcelloSequence`: explicit sequence `G_0 = G, G_1, ..., G_k = ⊤` of global iterations.
* `marcelloNumber`: the Marcello number `\varpi(G) : ℕ∞`.
* `marcelloNumber_ne_top_of_ne_bot`: termination for all finite non-null graphs (`Note`, L166--168).
* `marcelloNumber_mono`: spanning-subgraph monotonicity.
* `Iso.marcelloNumber_eq`: graph isomorphism invariance (`G ≃g H → \varpi(G) = \varpi(H)`).

## Source correspondence

* L46, L68, L80: `MarcelloReachable`, `IsMarcelloSequence`, `marcelloNumber`,
  `marcelloNumber_top`, `marcelloNumber_bot`.
* Note (L166--168): `marcelloNumber_ne_top_of_ne_bot` (termination).
* `clm2` (L249--252): `marcelloNumber_mono`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph

section ReachableGeneral

variable {V : Type*}

/-- Zero-step reachability characterizes equality. -/
@[simp]
theorem marcelloReachable_zero_iff {G H : SimpleGraph V} :
    MarcelloReachable G 0 H ↔ H = G := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact MarcelloReachable.zero

/-- Any graph reached in `k` Marcello steps is a spanning supergraph of `G`. -/
theorem MarcelloReachable.le {G H : SimpleGraph V} {k : ℕ}
    (h : MarcelloReachable G k H) : G ≤ H := by
  induction h with
  | zero => exact le_rfl
  | succ hstep _ ih => exact hstep.le.trans ih

/-- Reachability from `⊤` stays at `⊤`. -/
@[simp]
theorem marcelloReachable_top_iff {k : ℕ} {H : SimpleGraph V} :
    MarcelloReachable (⊤ : SimpleGraph V) k H ↔ H = ⊤ := by
  constructor
  · intro h; exact top_le_iff.mp h.le
  · rintro rfl
    induction k with
    | zero => exact MarcelloReachable.zero
    | succ _ ih => exact MarcelloReachable.succ (marcelloGlobalStep_top_iff.mpr rfl) ih

/-- Concatenating two `MarcelloReachable` segments. -/
theorem MarcelloReachable.trans {G₁ G₂ G₃ : SimpleGraph V} {j k : ℕ}
    (h₁ : MarcelloReachable G₁ j G₂) (h₂ : MarcelloReachable G₂ k G₃) :
    MarcelloReachable G₁ (j + k) G₃ := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hstep _ ih =>
    rw [Nat.add_right_comm]
    exact MarcelloReachable.succ hstep (ih h₂)

/-- Reachability from `G` to `⊤` is monotone in the number of steps `k`. -/
theorem MarcelloReachable.mono_steps {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (h : MarcelloReachable G j ⊤) : MarcelloReachable G k ⊤ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact h.trans (marcelloReachable_top_iff.mpr rfl)

/-- Existence of a Marcello sequence of length `k` is equivalent to `MarcelloReachable G k ⊤`. -/
theorem exists_isMarcelloSequence_iff_reachable {G : SimpleGraph V} {k : ℕ} :
    (∃ seq : Fin (k + 1) → SimpleGraph V, IsMarcelloSequence G seq) ↔
      MarcelloReachable G k ⊤ := by
  constructor
  · rintro ⟨seq, h0, hstep, hlast⟩
    suffices ∀ j (hj : j ≤ k), MarcelloReachable G j (seq ⟨j, Nat.lt_succ_of_le hj⟩) by
      have hk := this k le_rfl
      have hlast' : seq ⟨k, Nat.lt_succ_self k⟩ = ⊤ := hlast
      rwa [hlast'] at hk
    intro j hj
    induction j with
    | zero =>
      have hseq0 : seq ⟨0, Nat.lt_succ_of_le hj⟩ = G := by simpa [Fin.zero_eta] using h0
      rw [hseq0]; exact MarcelloReachable.zero
    | succ j ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      have hst := hstep ⟨j, hj⟩
      exact prev.trans (MarcelloReachable.succ hst MarcelloReachable.zero)
  · intro hreach
    suffices ∀ {G₀ G₁ : SimpleGraph V} {m : ℕ}, MarcelloReachable G₀ m G₁ →
        ∃ seq : Fin (m + 1) → SimpleGraph V,
          seq 0 = G₀ ∧ (∀ i : Fin m, MarcelloGlobalStep (seq i.castSucc) (seq i.succ)) ∧
          seq (Fin.last m) = G₁ from
      this hreach
    intro G₀ G₁ m hr
    induction hr with
    | @zero G₀ => exact ⟨fun _ ↦ G₀, rfl, fun i ↦ i.elim0, rfl⟩
    | @succ m G₀ G' G'' hstep _ ih =>
      obtain ⟨seq, hs0, hsstep, hslast⟩ := ih
      refine ⟨Fin.cons G₀ seq, rfl, fun i ↦ ?_, ?_⟩
      · exact Fin.cases (by simpa [hs0] using hstep) (fun j ↦ by simpa using hsstep j) i
      · change seq (Fin.last m) = G''
        exact hslast

/-- Upper bound on `marcelloNumber` from a `k`-step completion. -/
theorem marcelloNumber_le_natCast {G : SimpleGraph V} {k : ℕ}
    (h : MarcelloReachable G k ⊤) : marcelloNumber G ≤ (k : ℕ∞) := by
  rw [marcelloNumber_eq_iInf]
  exact iInf_le (fun n : {n : ℕ // MarcelloReachable G n ⊤} ↦ (n.1 : ℕ∞)) ⟨k, h⟩

/-- Characterization of `marcelloNumber G = ⊤`. -/
@[simp]
theorem marcelloNumber_eq_top_iff {G : SimpleGraph V} :
    marcelloNumber G = ⊤ ↔ ∀ n : ℕ, ¬MarcelloReachable G n ⊤ := by
  rw [marcelloNumber_eq_iInf, ENat.iInf_natCast_eq_top, isEmpty_subtype]

/-- Characterization of `marcelloNumber G < ⊤`. -/
theorem marcelloNumber_lt_top_iff {G : SimpleGraph V} :
    marcelloNumber G < ⊤ ↔ ∃ n : ℕ, MarcelloReachable G n ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, marcelloNumber_eq_top_iff]
  push Not
  rfl

/-- Characterization of `marcelloNumber G = (k : ℕ∞)`. -/
theorem marcelloNumber_eq_natCast_iff {G : SimpleGraph V} {k : ℕ} :
    marcelloNumber G = (k : ℕ∞) ↔
      MarcelloReachable G k ⊤ ∧ ∀ j < k, ¬MarcelloReachable G j ⊤ := by
  rw [marcelloNumber_eq_iInf, ENat.iInf_eq_natCast_iff]
  simp only [Subtype.exists, Nat.cast_inj, exists_prop, exists_eq_right, Subtype.forall,
    Nat.cast_le]
  constructor
  · rintro ⟨hk, hmin⟩
    exact ⟨hk, fun j hj hr ↦ absurd (hmin j hr) (not_le_of_gt hj)⟩
  · rintro ⟨hk, hmin⟩
    refine ⟨hk, fun j hj ↦ ?_⟩
    by_contra hlt
    exact hmin j (not_le.mp hlt) hj

/-- Characterization of `marcelloNumber G ≤ (k : ℕ∞)`. -/
theorem marcelloNumber_le_natCast_iff {G : SimpleGraph V} {k : ℕ} :
    marcelloNumber G ≤ (k : ℕ∞) ↔ MarcelloReachable G k ⊤ := by
  constructor
  · intro hle
    have hlt : marcelloNumber G < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top k)
    have heq : marcelloNumber G = (marcelloNumber G).toNat := (ENat.natCast_toNat hlt.ne).symm
    obtain ⟨hreach, _⟩ := marcelloNumber_eq_natCast_iff.mp heq
    have hle_nat : (marcelloNumber G).toNat ≤ k := by
      rw [← Nat.cast_le (α := ℕ∞), ← heq]; exact hle
    exact hreach.mono_steps hle_nat
  · exact marcelloNumber_le_natCast

/-- Characterization of `(k : ℕ∞) ≤ marcelloNumber G`. -/
theorem natCast_le_marcelloNumber_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ marcelloNumber G ↔ ∀ j < k, ¬MarcelloReachable G j ⊤ := by
  constructor
  · intro hle j hj hr
    exact absurd ((marcelloNumber_le_natCast hr).trans' hle) (not_le_of_gt (Nat.cast_lt.mpr hj))
  · intro h
    rw [marcelloNumber_eq_iInf]
    refine le_iInf fun ⟨j, hj⟩ ↦ ?_
    rw [Nat.cast_le]
    by_contra hlt
    exact h j (not_le.mp hlt) hj

/-- The complete graph has Marcello number `0` (`\varpi(K_n) = 0`). -/
@[simp]
theorem marcelloNumber_top : marcelloNumber (⊤ : SimpleGraph V) = 0 :=
  marcelloNumber_eq_natCast_iff.mpr ⟨MarcelloReachable.zero, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

/-- `marcelloNumber G = 0` iff `G = ⊤`. -/
@[simp]
theorem marcelloNumber_eq_zero_iff {G : SimpleGraph V} :
    marcelloNumber G = 0 ↔ G = ⊤ := by
  rw [← Nat.cast_zero, marcelloNumber_eq_natCast_iff]
  simp [eq_comm]

/-- A non-complete graph has Marcello number at least `1`. -/
theorem one_le_marcelloNumber_of_ne_top {G : SimpleGraph V} (h : G ≠ ⊤) :
    1 ≤ marcelloNumber G := by
  rw [← Nat.cast_one, natCast_le_marcelloNumber_iff]
  intro j hj
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  simp [Ne.symm h]

/-- Stepping bound: if `MarcelloGlobalStep G G₁` then `\varpi(G) ≤ \varpi(G₁) + 1`. -/
theorem marcelloNumber_le_of_globalStep {G G₁ : SimpleGraph V}
    (hstep : MarcelloGlobalStep G G₁) : marcelloNumber G ≤ marcelloNumber G₁ + 1 := by
  by_cases htop : marcelloNumber G₁ = ⊤
  · simp [htop]
  · have hG₁_eq : marcelloNumber G₁ = (marcelloNumber G₁).toNat := (ENat.natCast_toNat htop).symm
    obtain ⟨hreach, _⟩ := marcelloNumber_eq_natCast_iff.mp hG₁_eq
    have hle : marcelloNumber G ≤ ((marcelloNumber G₁).toNat + 1 : ℕ) :=
      marcelloNumber_le_natCast (MarcelloReachable.succ hstep hreach)
    simpa [← hG₁_eq] using hle

/-- Exact step decomposition: if `marcelloNumber G = k + 1` then there exists `G₁` with
`MarcelloGlobalStep G G₁` and `marcelloNumber G₁ = k`. -/
theorem exists_globalStep_of_marcelloNumber_eq_succ {G : SimpleGraph V} {k : ℕ}
    (hk : marcelloNumber G = (k + 1 : ℕ)) :
    ∃ G₁, MarcelloGlobalStep G G₁ ∧ marcelloNumber G₁ = (k : ℕ∞) := by
  obtain ⟨hreach, hmin⟩ := marcelloNumber_eq_natCast_iff.mp hk
  cases hreach with
  | @succ _ _ G₁ _ hstep hrest =>
    refine ⟨G₁, hstep, marcelloNumber_eq_natCast_iff.mpr ⟨hrest, fun j hj hr ↦ ?_⟩⟩
    exact hmin (j + 1) (Nat.add_lt_add_right hj 1) (MarcelloReachable.succ hstep hr)

end ReachableGeneral

section ReachableFinite

variable {V : Type*} [Finite V]

/-- Reachability from `⊥` stays at `⊥`. -/
@[simp]
theorem marcelloReachable_bot_iff {k : ℕ} {H : SimpleGraph V} :
    MarcelloReachable (⊥ : SimpleGraph V) k H ↔ H = ⊥ := by
  constructor
  · intro h
    induction k generalizing H with
    | zero => exact marcelloReachable_zero_iff.mp h
    | succ _ ih =>
      cases h with
      | succ hstep hrest =>
        rw [marcelloGlobalStep_bot_iff] at hstep
        subst hstep
        exact ih hrest
  · rintro rfl
    induction k with
    | zero => exact MarcelloReachable.zero
    | succ _ ih => exact MarcelloReachable.succ (marcelloGlobalStep_bot_iff.mpr rfl) ih

/-- Multi-step spanning-subgraph monotonicity for `MarcelloReachable`. -/
theorem exists_marcelloReachable_of_le {H G H' : SimpleGraph V} {k : ℕ}
    (hle : H ≤ G) (hreach : MarcelloReachable H k H') :
    ∃ G', MarcelloReachable G k G' ∧ H' ≤ G' := by
  induction hreach generalizing G with
  | zero => exact ⟨G, MarcelloReachable.zero, hle⟩
  | succ hstep _ ih =>
    obtain ⟨G₁, hG₁, hle₁⟩ := exists_marcelloGlobalStep_of_le hle hstep
    obtain ⟨G₂, hG₂, hle₂⟩ := ih hle₁
    exact ⟨G₂, MarcelloReachable.succ hG₁ hG₂, hle₂⟩

/-- The null graph on `n ≥ 2` vertices (`Nontrivial V`) has infinite Marcello number `⊤`. -/
@[simp]
theorem marcelloNumber_bot [Nontrivial V] : marcelloNumber (⊥ : SimpleGraph V) = ⊤ := by
  rw [marcelloNumber_eq_top_iff]
  intro n hr
  rw [marcelloReachable_bot_iff] at hr
  exact bot_ne_top hr.symm

/-- Every non-null graph terminates in finitely many global iterations (`\varpi(G) < ⊤`). -/
theorem marcelloNumber_ne_top_of_ne_bot {G : SimpleGraph V} (hbot : G ≠ ⊥) :
    marcelloNumber G ≠ ⊤ := by
  classical
  suffices ∀ m : ℕ, ∀ (G : SimpleGraph V), G ≠ ⊥ →
      (Nat.card V).choose 2 - (G.edgeSet).ncard = m → ∃ k : ℕ, MarcelloReachable G k ⊤ by
    rw [ne_eq, marcelloNumber_eq_top_iff]
    push Not
    exact this ((Nat.card V).choose 2 - (G.edgeSet).ncard) G hbot rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hbot hm
    by_cases htop : G = ⊤
    · subst htop; exact ⟨0, MarcelloReachable.zero⟩
    · obtain ⟨G₁, hstep, _⟩ := exists_marcelloGlobalStep_of_edgeMap G (fun _ ↦ ∅)
        (fun _ ⟨_, hw⟩ ↦ by simp at hw) (fun _ ↦ by simp)
      have hlt : G < G₁ := hstep.lt_of_ne_top_of_ne_bot htop hbot
      have hne_bot₁ : G₁ ≠ ⊥ := fun h ↦ hbot (le_bot_iff.mp (h ▸ hstep.le))
      have hf : Fintype V := Fintype.ofFinite V
      have hcard_lt : (G.edgeSet).ncard < (G₁.edgeSet).ncard := by
        rw [← SimpleGraph.coe_edgeFinset G, ← SimpleGraph.coe_edgeFinset G₁,
          Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hlt)
      have hcard_le_top : (G₁.edgeSet).ncard ≤ (Nat.card V).choose 2 := by
        rw [← SimpleGraph.coe_edgeFinset G₁, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
          ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
        exact Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr (le_top : G₁ ≤ ⊤))
      have hm₁ : (Nat.card V).choose 2 - (G₁.edgeSet).ncard < m := by omega
      obtain ⟨k, hk⟩ := ih _ hm₁ G₁ hne_bot₁ rfl
      exact ⟨k + 1, MarcelloReachable.succ hstep hk⟩

/-- Spanning-subgraph monotonicity: if `H ≤ G` then `\varpi(G) ≤ \varpi(H)`. -/
theorem marcelloNumber_mono {H G : SimpleGraph V} (hle : H ≤ G) :
    marcelloNumber G ≤ marcelloNumber H := by
  rw [marcelloNumber_eq_iInf, marcelloNumber_eq_iInf]
  refine le_iInf fun ⟨k, hk⟩ ↦ ?_
  obtain ⟨G', hG', htop⟩ := exists_marcelloReachable_of_le hle hk
  rw [top_le_iff] at htop
  subst htop
  exact iInf_le (fun n : {n : ℕ // MarcelloReachable G n ⊤} ↦ (n.1 : ℕ∞)) ⟨k, hG'⟩

end ReachableFinite

section IsoInvariance

variable {V : Type*} {W : Type*}

private theorem comap_iso_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.comap e.symm = G' := by
  ext x y
  simp [← e.map_adj_iff]

private theorem ncard_neighborSet_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) : (G'.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have himg : e '' G.neighborSet v = G'.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu
    · intro hw; exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Transporting `MarcelloGlobalFrom` across a graph isomorphism `e : G ≃g G'`. -/
theorem MarcelloGlobalFrom.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {X : Set V} {H₁ H₂ : SimpleGraph V}
    (h : MarcelloGlobalFrom G X H₁ H₂) :
    MarcelloGlobalFrom G' (e '' X) (H₁.comap e.symm) (H₂.comap e.symm) := by
  classical
  induction h with
  | @done X H hexit =>
    refine MarcelloGlobalFrom.done ?_
    rcases hexit with rfl | rfl | huniv
    · exact Or.inl (by ext x y; simp)
    · right; left; simp
    · right; right
      rintro q ⟨v, hv, rfl⟩ w hqw
      have hne : v ≠ e.symm w := fun heq ↦ hqw (by rw [heq, e.apply_symm_apply w])
      simpa [SimpleGraph.comap_adj, e.symm_apply_apply v] using huniv v hv hne
  | @step X H H' v hv hnot S hS_sub hS_card _ ih =>
    have hnot' : ∃ q ∈ e '' X, ¬(H.comap e.symm).IsUniversal q := by
      obtain ⟨q, hq, hnq⟩ := hnot
      refine ⟨e q, Set.mem_image_of_mem e hq, fun huniv ↦ hnq fun w hqw ↦ ?_⟩
      simpa using huniv (e.injective.ne hqw)
    have hnon_eq : e '' nonNeighbors H v = nonNeighbors (H.comap e.symm) (e v) := by
      ext w
      simp only [Set.mem_image, mem_nonNeighbors_iff, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨u, ⟨hne, hna⟩, rfl⟩
        exact ⟨e.injective.ne hne, by simpa [e.symm_apply_apply] using hna⟩
      · rintro ⟨hne, hna⟩
        rw [e.symm_apply_apply] at hna
        have hne' : e.symm w ≠ v := fun heq ↦ hne (by rw [← e.apply_symm_apply w, heq])
        exact ⟨e.symm w, ⟨hne', hna⟩, e.apply_symm_apply w⟩
    have himg_star : (addStarEdges H v S).comap e.symm =
        addStarEdges (H.comap e.symm) (e v) (e '' S) := by
      ext x y
      simp only [SimpleGraph.comap_adj, addStarEdges_adj, Set.mem_image]
      have hsymm_eq : ∀ z, e.symm z = v ↔ z = e v := fun z ↦
        ⟨fun h ↦ by rw [← e.apply_symm_apply z, h], fun h ↦ by rw [h, e.symm_apply_apply]⟩
      have hmem_img : ∀ z, e.symm z ∈ S ↔ ∃ u ∈ S, e u = z := fun z ↦
        ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩, fun ⟨u, hu, heu⟩ ↦ by
          rw [← heu, e.symm_apply_apply]; exact hu⟩
      simp only [e.symm.injective.ne_iff, hsymm_eq, hmem_img]
    refine MarcelloGlobalFrom.step (e v) (Set.mem_image_of_mem e hv) hnot' (e '' S) ?_ ?_ ?_
    · rw [← hnon_eq]; exact Set.image_mono hS_sub
    · rw [Set.ncard_image_of_injective _ e.injective, hS_card, ncard_neighborSet_iso e,
        ← hnon_eq, Set.ncard_image_of_injective _ e.injective]
    · rw [← Set.image_singleton (f := e), ← Set.image_sdiff e.injective X {v}, ← himg_star]
      exact ih

/-- Transporting `MarcelloGlobalStep` across a graph isomorphism `e : G ≃g G'`. -/
theorem MarcelloGlobalStep.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {H : SimpleGraph V} (h : MarcelloGlobalStep G H) :
    MarcelloGlobalStep G' (H.comap e.symm) := by
  have hact : e '' activeVertices G = activeVertices G' := by
    ext w
    simp only [Set.mem_image, mem_activeVertices_iff]
    have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
    constructor
    · rintro ⟨v, hv, rfl⟩; rwa [ncard_neighborSet_iso e, ← hcard]
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      have heq := ncard_neighborSet_iso e (e.symm w)
      simp only [RelIso.apply_symm_apply] at heq
      rwa [← heq, hcard]
  have hres := MarcelloGlobalFrom.map_iso e h
  rwa [hact, comap_iso_eq e] at hres

/-- Transporting `MarcelloReachable` across a graph isomorphism `e : G ≃g G'`. -/
theorem MarcelloReachable.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} {H : SimpleGraph V} (h : MarcelloReachable G k H) :
    MarcelloReachable G' k (H.comap e.symm) := by
  induction h generalizing G' with
  | zero => rw [comap_iso_eq e]; exact MarcelloReachable.zero
  | @succ k _ G₁ G₂ hstep _ ih =>
    let e₁ : G₁ ≃g G₁.comap e.symm := ⟨e.toEquiv, by simp⟩
    have hsymm : ∀ w : W, e₁.symm w = e.symm w := fun w ↦ by
      apply e₁.injective
      have he₁ : ∀ v, e₁ v = e v := fun _ ↦ rfl
      rw [e₁.apply_symm_apply, he₁, e.apply_symm_apply]
    have hcomap : G₂.comap e₁.symm = G₂.comap e.symm := by
      ext x y
      simp [hsymm]
    rw [← hcomap]
    exact MarcelloReachable.succ (hstep.map_iso e) (ih e₁)

/-- Isomorphic graphs have the same Marcello number (`G ≃g H → \varpi(G) = \varpi(H)`). -/
theorem Iso.marcelloNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    marcelloNumber G = marcelloNumber H := by
  refine le_antisymm ?_ ?_
  · rw [marcelloNumber_eq_iInf, marcelloNumber_eq_iInf]
    refine le_iInf fun ⟨k, hk⟩ ↦ ?_
    have hr := hk.map_iso e.symm
    have htop : (⊤ : SimpleGraph W).comap (e.symm.symm : V → W) = ⊤ := by ext x y; simp
    rw [htop] at hr
    exact iInf_le (fun n : {n : ℕ // MarcelloReachable G n ⊤} ↦ (n.1 : ℕ∞)) ⟨k, hr⟩
  · rw [marcelloNumber_eq_iInf, marcelloNumber_eq_iInf]
    refine le_iInf fun ⟨k, hk⟩ ↦ ?_
    have hr := hk.map_iso e
    have htop : (⊤ : SimpleGraph V).comap (e.symm : W → V) = ⊤ := by ext x y; simp
    rw [htop] at hr
    exact iInf_le (fun n : {n : ℕ // MarcelloReachable H n ⊤} ↦ (n.1 : ℕ∞)) ⟨k, hr⟩

end IsoInvariance

end Papers.arxiv_2507_02015
