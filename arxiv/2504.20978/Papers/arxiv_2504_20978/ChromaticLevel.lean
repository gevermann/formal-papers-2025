module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin

/-!
# Uniqueness of the `3`-Coloring Graph of `C_5`

This module formalizes the chromatic-level uniqueness theorem (`thm:C3(C5)`) from Section 3 of
Shamil Asgarli, Sara Krehbiel, and Howard W. Levinson, "Coloring graphs as complete graph
invariants" (`arXiv:2504.20978`):

- `recoloringGraph_cycleFive_iso`: `(cycleGraph 5).recoloringGraph (Fin 3)` is isomorphic to the
  disjoint union of two `15`-cycles `disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)`.
- `iso_cycleFive_of_recoloringGraph_chromaticNumber`: any finite simple graph `G` with
  `G.chromaticNumber = (k : ℕ∞)` whose `k`-recoloring graph is isomorphic to
  `(cycleGraph 5).recoloringGraph (Fin 3)` is itself isomorphic to `cycleGraph 5`.
- `iso_cycleFive_of_recoloringGraph_toNat_chromaticNumber`: corollary phrased directly with
  `G.chromaticNumber.toNat`.

All results are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 1: Structure of `(cycleGraph 5).recoloringGraph (Fin 3)` -/

section CycleFiveRecoloring

private def cycleFiveBase : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 2

private def cycleFiveRaw (p : Σ _ : Fin 2, Fin 15) (v : Fin 5) : Fin 3 :=
  let s5 : Fin 5 := ⟨p.2.1 % 5, Nat.mod_lt _ (by decide)⟩
  let s3 : Fin 3 := ⟨p.2.1 % 3, Nat.mod_lt _ (by decide)⟩
  if p.1 = 0 then s3 + cycleFiveBase (v - s5)
  else -(s3 + cycleFiveBase (v - s5))

private def cycleFiveSingleton (f : Fin 5 → Fin 3) : Fin 5 :=
  if f 1 = f 3 ∧ f 2 = f 4 then 0
  else if f 2 = f 4 ∧ f 3 = f 0 then 1
  else if f 3 = f 0 ∧ f 4 = f 1 then 2
  else if f 4 = f 1 ∧ f 0 = f 2 then 3
  else 4

private def cycleFiveInvRaw (f : Fin 5 → Fin 3) : Σ _ : Fin 2, Fin 15 :=
  let x := cycleFiveSingleton f
  let a := f x
  let s : Fin 2 := if f (x + 1) = a + 1 then 0 else 1
  let b : Fin 3 := if s = 0 then a else -a
  ⟨s, ⟨(6 * x.1 + 10 * b.1) % 15, Nat.mod_lt _ (by decide)⟩⟩

private lemma cycleFiveRaw_valid (p : Σ _ : Fin 2, Fin 15) {u v : Fin 5}
    (h : (cycleGraph 5).Adj u v) : cycleFiveRaw p u ≠ cycleFiveRaw p v := by
  have hall : ∀ (q : Σ _ : Fin 2, Fin 15) (x y : Fin 5),
      (cycleGraph 5).Adj x y → cycleFiveRaw q x ≠ cycleFiveRaw q y := by
    decide
  exact hall p u v h

private lemma cycleFiveInv_left_inv (p : Σ _ : Fin 2, Fin 15) :
    cycleFiveInvRaw (cycleFiveRaw p) = p := by
  have hall : ∀ q : Σ _ : Fin 2, Fin 15, cycleFiveInvRaw (cycleFiveRaw q) = q := by decide
  exact hall p

private lemma cycleFiveInv_right_inv_tuple (c0 c1 c2 c3 c4 : Fin 3)
    (h01 : c0 ≠ c1) (h12 : c1 ≠ c2) (h23 : c2 ≠ c3) (h34 : c3 ≠ c4) (h40 : c4 ≠ c0) :
    let f : Fin 5 → Fin 3 := fun v ↦ match v with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3
      | 4 => c4
    ∀ v : Fin 5, cycleFiveRaw (cycleFiveInvRaw f) v = f v := by
  have hall : ∀ a0 a1 a2 a3 a4 : Fin 3,
      a0 ≠ a1 → a1 ≠ a2 → a2 ≠ a3 → a3 ≠ a4 → a4 ≠ a0 →
      let f : Fin 5 → Fin 3 := fun v ↦ match v with
        | 0 => a0
        | 1 => a1
        | 2 => a2
        | 3 => a3
        | 4 => a4
      ∀ v : Fin 5, cycleFiveRaw (cycleFiveInvRaw f) v = f v := by
    decide
  exact hall c0 c1 c2 c3 c4 h01 h12 h23 h34 h40

private lemma cycleFiveRaw_adj_iff (p q : Σ _ : Fin 2, Fin 15) :
    ((∃ u : Fin 5, cycleFiveRaw p u ≠ cycleFiveRaw q u) ∧
      ∃ v : Fin 5, ∀ w : Fin 5, w ≠ v → cycleFiveRaw p w = cycleFiveRaw q w) ↔
      (disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)).Adj p q := by
  have hall : ∀ p q : Σ _ : Fin 2, Fin 15,
      ((∃ u : Fin 5, cycleFiveRaw p u ≠ cycleFiveRaw q u) ∧
        ∃ v : Fin 5, ∀ w : Fin 5, w ≠ v → cycleFiveRaw p w = cycleFiveRaw q w) ↔
        (p.1 = q.1 ∧ (cycleGraph 15).Adj p.2 q.2) := by
    decide
  rcases p with ⟨sp, ip⟩
  rcases q with ⟨sq, iq⟩
  rw [hall ⟨sp, ip⟩ ⟨sq, iq⟩, disjointUnion_adj]
  dsimp only
  constructor
  · rintro ⟨rfl, hadj⟩
    exact ⟨rfl, hadj⟩
  · rintro ⟨rfl, hadj⟩
    exact ⟨rfl, hadj⟩

private def cycleFiveColoring (p : Σ _ : Fin 2, Fin 15) : (cycleGraph 5).Coloring (Fin 3) :=
  Coloring.mk (cycleFiveRaw p) fun h ↦ cycleFiveRaw_valid p h

private def cycleFiveEquiv :
    (Σ _ : Fin 2, Fin 15) ≃ (cycleGraph 5).Coloring (Fin 3) where
  toFun := cycleFiveColoring
  invFun c := cycleFiveInvRaw c
  left_inv p := cycleFiveInv_left_inv p
  right_inv c := by
    let f : Fin 5 → Fin 3 := fun v ↦ match v with
      | 0 => c 0
      | 1 => c 1
      | 2 => c 2
      | 3 => c 3
      | 4 => c 4
    have hf : (c : Fin 5 → Fin 3) = f := by
      funext v
      fin_cases v <;> rfl
    apply DFunLike.ext
    intro v
    have hv := cycleFiveInv_right_inv_tuple (c 0) (c 1) (c 2) (c 3) (c 4)
      (c.valid (by decide)) (c.valid (by decide)) (c.valid (by decide))
      (c.valid (by decide)) (c.valid (by decide)) v
    change cycleFiveRaw (cycleFiveInvRaw c) v = c v
    rw [hf]
    exact hv

/-- The `3`-recoloring graph of `cycleGraph 5` is isomorphic to the disjoint union of two
`15`-cycles. -/
theorem recoloringGraph_cycleFive_iso :
    Nonempty ((cycleGraph 5).recoloringGraph (Fin 3) ≃g
      disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)) := by
  refine ⟨RelIso.symm
    { toEquiv := cycleFiveEquiv
      map_rel_iff' := ?_ }⟩
  intro p q
  change (cycleFiveColoring p ≠ cycleFiveColoring q ∧
      ∃ v : Fin 5, ∀ w : Fin 5, w ≠ v → cycleFiveRaw p w = cycleFiveRaw q w) ↔
    (disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)).Adj p q
  rw [← cycleFiveRaw_adj_iff p q]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hne
    exact DFunLike.ne_iff.mp hne
  · rintro ⟨u, hu⟩ heq
    exact hu (DFunLike.congr_fun heq u)

end CycleFiveRecoloring

/-! ### Part 2: Uniqueness Theorem `thm:C3(C5)` -/

section ChromaticLevelUniqueness

private lemma factorial_dvd_card_coloring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hχ : G.chromaticNumber = (k : ℕ∞)) : k.factorial ∣ Nat.card (G.Coloring (Fin k)) := by
  let instAct : MulAction (Equiv.Perm (Fin k)) (G.Coloring (Fin k)) :=
    { smul := fun σ α ↦ G.recolorOfEquiv σ α
      one_smul := fun α ↦ by ext v; rfl
      mul_smul := fun σ τ α ↦ by ext v; rfl }
  have hcol : G.Colorable k := chromaticNumber_le_iff_colorable.mp hχ.le
  have hsurj : ∀ α : G.Coloring (Fin k), Function.Surjective α :=
    (chromaticNumber_eq_iff_forall_surjective hcol).mp hχ
  have hstab : ∀ α : G.Coloring (Fin k), MulAction.stabilizer (Equiv.Perm (Fin k)) α = ⊥ := by
    intro α
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    apply Equiv.ext
    intro a
    obtain ⟨v, hv⟩ := hsurj α a
    have hv' := DFunLike.congr_fun hσ v
    change σ (α v) = α v at hv'
    simpa [hv] using hv'
  have heq := MulAction.selfEquivOrbitsQuotientProd (G := Equiv.Perm (Fin k))
    (X := G.Coloring (Fin k)) hstab
  have hcard := Nat.card_congr heq
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin] at hcard
  exact ⟨Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin k)) (G.Coloring (Fin k)))),
    by rw [hcard, mul_comm]⟩

private lemma card_coloring_two_eq_pow {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcol : G.Colorable 2) :
    ∃ d : ℕ, Nat.card (G.Coloring (Fin 2)) = 2 ^ d := by
  classical
  let α₀ : G.Coloring (Fin 2) := hcol.some
  have hadj_eq : ∀ (α : G.Coloring (Fin 2)) {u v : V},
      G.Adj u v → (α u = α₀ u ↔ α v = α₀ v) := by
    intro α u v hadj
    have hfin2 : ∀ x y z w : Fin 2, x ≠ y → z ≠ w → (x = z ↔ y = w) := by decide
    exact hfin2 _ _ _ _ (α.valid hadj) (α₀.valid hadj)
  have hreach_eq : ∀ (α : G.Coloring (Fin 2)) {u v : V},
      G.Reachable u v → (α u = α₀ u ↔ α v = α₀ v) := by
    intro α u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq α hadj).trans ih
  let e : G.Coloring (Fin 2) ≃ (G.ConnectedComponent → Bool) :=
    { toFun := fun α c ↦ decide (α c.out = α₀ c.out)
      invFun := fun g ↦ Coloring.mk
        (fun v ↦ if g (G.connectedComponentMk v) then α₀ v else 1 - α₀ v)
        fun {u v} hadj ↦ by
          have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
            ConnectedComponent.sound hadj.reachable
          rw [hcomp]
          split_ifs with hb
          · exact α₀.valid hadj
          · have hneq : α₀ u ≠ α₀ v := α₀.valid hadj
            have hfin2 : ∀ x y : Fin 2, x ≠ y → 1 - x ≠ 1 - y := by decide
            exact hfin2 _ _ hneq
      left_inv := fun α ↦ by
        apply DFunLike.ext
        intro v
        have hr : G.Reachable (G.connectedComponentMk v).out v :=
          ConnectedComponent.exact (G.connectedComponentMk v).out_eq
        have heq := (hreach_eq α hr).symm
        change (if decide (α (G.connectedComponentMk v).out = α₀ (G.connectedComponentMk v).out)
            then α₀ v else 1 - α₀ v) = α v
        by_cases h : α v = α₀ v
        · have h' : α (G.connectedComponentMk v).out = α₀ (G.connectedComponentMk v).out :=
            heq.mp h
          simp [h, h']
        · have h' : α (G.connectedComponentMk v).out ≠ α₀ (G.connectedComponentMk v).out := by
            intro heq'
            exact h (heq.mpr heq')
          simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfin2 : ∀ x y : Fin 2, x ≠ y → 1 - y = x := by decide
          exact hfin2 _ _ h
      right_inv := fun g ↦ by
        funext c
        have hmk : G.connectedComponentMk c.out = c := c.out_eq
        have hneq : 1 - α₀ c.out ≠ α₀ c.out := by
          have hfin2 : ∀ x : Fin 2, 1 - x ≠ x := by decide
          exact hfin2 _
        change decide ((if g (G.connectedComponentMk c.out) then α₀ c.out else 1 - α₀ c.out) =
          α₀ c.out) = g c
        rw [hmk]
        cases g c <;> simp [hneq] }
  refine ⟨Nat.card G.ConnectedComponent, ?_⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma chromaticNumber_eq_three_of_recoloringGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hχ : G.chromaticNumber = (k : ℕ∞))
    (hiso : Nonempty (G.recoloringGraph (Fin k) ≃g (cycleGraph 5).recoloringGraph (Fin 3))) :
    k = 3 := by
  obtain ⟨e₁⟩ := hiso
  obtain ⟨e₂⟩ := recoloringGraph_cycleFive_iso
  have hcard : Nat.card (G.Coloring (Fin k)) = 30 := by
    have he := Nat.card_congr (e₁.trans e₂).toEquiv
    rw [Nat.card_sigma] at he
    simpa [Nat.card_eq_fintype_card] using he
  have hdvd : k.factorial ∣ 30 := hcard ▸ factorial_dvd_card_coloring hχ
  have hle3 : k ≤ 3 := by
    by_contra! hgt
    have h24 : 24 ∣ k.factorial := Nat.factorial_dvd_factorial hgt
    have h24' : 24 ∣ 30 := h24.trans hdvd
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hle1 : Nat.card (G.Coloring (Fin 0)) ≤ 1 := by
      have h := Nat.card_le_card_of_injective (fun _ : G.Coloring (Fin 0) ↦ ())
        fun α β _ ↦ DFunLike.ext _ _ fun v ↦ (α v).elim0
      simpa using h
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hle1 : Nat.card (G.Coloring (Fin 1)) ≤ 1 := by
      have h := Nat.card_le_card_of_injective (fun _ : G.Coloring (Fin 1) ↦ ())
        fun α β _ ↦ DFunLike.ext _ _ fun v ↦ Subsingleton.elim _ _
      simpa using h
    omega
  have hk2 : k ≠ 2 := by
    rintro rfl
    have hcol2 : G.Colorable 2 := chromaticNumber_le_iff_colorable.mp hχ.le
    obtain ⟨d, hd⟩ := card_coloring_two_eq_pow hcol2
    rw [hcard] at hd
    have h3 : 3 ∣ 2 ^ d := ⟨10, by omega⟩
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3
    omega
  omega

private lemma card_connectedComponent_disjointUnion_cycleFifteen :
    Nat.card (disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)).ConnectedComponent ≤ 2 := by
  let D := disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)
  let f : Fin 2 → D.ConnectedComponent := fun s ↦ D.connectedComponentMk ⟨s, 0⟩
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨⟨s, i⟩, rfl⟩ := c.exists_rep
    refine ⟨s, ?_⟩
    obtain ⟨w⟩ := (preconnected_cycleGraph (n := 15)) 0 i
    let hom : cycleGraph 15 →g D :=
      { toFun := fun j ↦ (⟨s, j⟩ : Σ _ : Fin 2, Fin 15)
        map_rel' := by
          intro a b hadj
          exact (disjointUnion_adj_mk_mk (fun _ : Fin 2 ↦ cycleGraph 15) s a b).mpr hadj }
    exact ConnectedComponent.sound ⟨w.map hom⟩
  simpa using Nat.card_le_card_of_surjective f hsurj

private lemma cliqueFree_three_of_recoloringGraph {V : Type*} {G : SimpleGraph V}
    [Finite (G.recoloringGraph (Fin 3)).ConnectedComponent] (hcol : G.Colorable 3)
    (hcomp : Nat.card (G.recoloringGraph (Fin 3)).ConnectedComponent ≤ 2) :
    G.CliqueFree 3 := by
  have hfin3 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ y → w ≠ z → x = w := by
    intro x y z w hxy hxz hyz hwy hwz
    apply Fin.ext
    have h1 : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
    have h2 : x.1 ≠ z.1 := Fin.val_ne_of_ne hxz
    have h3 : y.1 ≠ z.1 := Fin.val_ne_of_ne hyz
    have h4 : w.1 ≠ y.1 := Fin.val_ne_of_ne hwy
    have h5 : w.1 ≠ z.1 := Fin.val_ne_of_ne hwz
    omega
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  let f : Fin 3 → V := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
  have hfadj : Pairwise fun i j ↦ G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, adj_comm]
  have hadj_lock : ∀ {α β : G.Coloring (Fin 3)},
      (G.recoloringGraph (Fin 3)).Adj α β → α ∘ f = β ∘ f := by
    intro α β ⟨_, u, hu⟩
    funext i
    by_cases h0 : a = u
    · have h1 : α b = β b := hu _ fun h ↦ hab.ne (h0.trans h.symm)
      have h2 : α c = β c := hu _ fun h ↦ hac.ne (h0.trans h.symm)
      fin_cases i
      · exact hfin3 _ _ _ _ (α.valid hab) (α.valid hac) (α.valid hbc)
          (fun h ↦ β.valid hab (h.trans h1)) (fun h ↦ β.valid hac (h.trans h2))
      · exact h1
      · exact h2
    · by_cases h1 : b = u
      · have h0' : α a = β a := hu _ h0
        have h2 : α c = β c := hu _ fun h ↦ hbc.ne (h1.trans h.symm)
        fin_cases i
        · exact h0'
        · exact hfin3 _ _ _ _ (α.valid hab).symm (α.valid hbc) (α.valid hac)
            (fun h ↦ (β.valid hab).symm (h.trans h0'))
            (fun h ↦ β.valid hbc (h.trans h2))
        · exact h2
      · by_cases h2 : c = u
        · have h0' : α a = β a := hu _ h0
          have h1' : α b = β b := hu _ h1
          fin_cases i
          · exact h0'
          · exact h1'
          · exact hfin3 _ _ _ _ (α.valid hac).symm (α.valid hbc).symm (α.valid hab)
              (fun h ↦ (β.valid hac).symm (h.trans h0'))
              (fun h ↦ (β.valid hbc).symm (h.trans h1'))
        · fin_cases i
          · exact hu _ h0
          · exact hu _ h1
          · exact hu _ h2
  have hreach_lock : ∀ {α β : G.Coloring (Fin 3)},
      (G.recoloringGraph (Fin 3)).Reachable α β → α ∘ f = β ∘ f := by
    intro α β ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj_lock h).trans ih
  let toPerm (α : G.Coloring (Fin 3)) : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (α ∘ f)
      ((Finite.injective_iff_bijective).mp (α.injective_comp_of_pairwise_adj f hfadj))
  let compMap : (G.recoloringGraph (Fin 3)).ConnectedComponent → Equiv.Perm (Fin 3) :=
    ConnectedComponent.lift toPerm fun α β h _ ↦ by
      apply Equiv.ext
      intro i
      exact congrFun (hreach_lock ⟨h⟩) i
  have hsurj : Function.Surjective compMap := by
    intro σ
    obtain ⟨α₀⟩ := hcol
    let τ := toPerm α₀
    refine ⟨(G.recoloringGraph (Fin 3)).connectedComponentMk
      (G.recolorOfEquiv (σ * τ⁻¹) α₀), ?_⟩
    apply Equiv.ext
    intro i
    change (σ * τ⁻¹) (α₀ (f i)) = σ i
    have hτ : τ i = α₀ (f i) := rfl
    rw [← hτ]
    simp
  have h6 : 6 ≤ Nat.card (G.recoloringGraph (Fin 3)).ConnectedComponent := by
    have hle := Nat.card_le_card_of_surjective compMap hsurj
    rw [Nat.card_perm, Nat.card_fin] at hle
    exact hle
  omega

private lemma cycleFifteen_color_surjective {V : Type*} {G : SimpleGraph V}
    (ψ : disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15) ≃g G.recoloringGraph (Fin 3))
    (v : V) : ∀ a : Fin 3, ∃ i : Fin 15, ψ ⟨0, i⟩ v = a := by
  have hfin3_ex : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide
  have hfin3_mem : ∀ x y z w : Fin 3,
      x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z := by
    decide
  classical
  let c : Fin 15 → G.Coloring (Fin 3) := fun i ↦ ψ ⟨0, i⟩
  by_contra! hmiss
  obtain ⟨d, hd⟩ := hmiss
  let S : Finset (Fin 3) := Finset.univ.image fun i : Fin 15 ↦ c i v
  have hdS : d ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hd
  have hcReach : ∀ α : G.Coloring (Fin 3),
      (G.recoloringGraph (Fin 3)).Reachable (c 0) α → ∃ i : Fin 15, α = c i := by
    intro α hreach
    have hD : (disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)).Reachable
        ⟨0, 0⟩ (ψ.symm α) := by
      have hr := hreach.map ψ.symm.toHom
      simpa [c] using hr
    obtain ⟨w⟩ := hD
    have hfst : ∀ {x y : Σ _ : Fin 2, Fin 15},
        (disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)).Walk x y → x.1 = y.1 := by
      intro x y w'
      induction w' with
      | nil => rfl
      | cons hadj _ ih => exact ((disjointUnion_adj _ _ _).mp hadj).1.trans ih
    have h0 := hfst w
    rcases hψ : ψ.symm α with ⟨s, i⟩
    rw [hψ] at h0
    dsimp at h0
    subst h0
    refine ⟨i, ?_⟩
    change α = ψ ⟨0, i⟩
    rw [← hψ, ψ.apply_symm_apply]
  let K : Equiv.Perm (Fin 3) → (G.recoloringGraph (Fin 3)).ConnectedComponent :=
    fun σ ↦ (G.recoloringGraph (Fin 3)).connectedComponentMk (G.recolorOfEquiv σ (c 0))
  have himage_eq : ∀ σ₁ σ₂ : Equiv.Perm (Fin 3), K σ₁ = K σ₂ → S.image σ₁ = S.image σ₂ := by
    intro σ₁ σ₂ hK
    have hreach0 : (G.recoloringGraph (Fin 3)).Reachable
        (G.recolorOfEquiv σ₁ (c 0)) (G.recolorOfEquiv σ₂ (c 0)) := ConnectedComponent.exact hK
    have hsub : ∀ τ₁ τ₂ : Equiv.Perm (Fin 3),
        (G.recoloringGraph (Fin 3)).Reachable
          (G.recolorOfEquiv τ₁ (c 0)) (G.recolorOfEquiv τ₂ (c 0)) →
        S.image τ₁ ⊆ S.image τ₂ := by
      intro τ₁ τ₂ hr x hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Finset.mem_image] at hy
      obtain ⟨i, -, rfl⟩ := hy
      obtain ⟨wi⟩ := (preconnected_cycleGraph (n := 15)) 0 i
      let hom0 : cycleGraph 15 →g disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15) :=
        { toFun := fun j ↦ (⟨0, j⟩ : Σ _ : Fin 2, Fin 15)
          map_rel' := by
            intro a b hadj
            exact (disjointUnion_adj_mk_mk (fun _ : Fin 2 ↦ cycleGraph 15) 0 a b).mpr hadj }
      have hrci : (G.recoloringGraph (Fin 3)).Reachable (c 0) (c i) :=
        ⟨(wi.map hom0).map ψ.toHom⟩
      have hrt₁ : (G.recoloringGraph (Fin 3)).Reachable
          (G.recolorOfEquiv τ₁ (c i)) (G.recolorOfEquiv τ₁ (c 0)) :=
        (hrci.map (recoloringGraphIso Iso.refl τ₁).toHom).symm
      have hcomb : (G.recoloringGraph (Fin 3)).Reachable
          (G.recolorOfEquiv τ₁ (c i)) (G.recolorOfEquiv τ₂ (c 0)) := hrt₁.trans hr
      have hback := hcomb.map (recoloringGraphIso Iso.refl τ₂⁻¹).toHom
      have hL : recoloringGraphIso Iso.refl τ₂⁻¹ (G.recolorOfEquiv τ₁ (c i)) =
          G.recolorOfEquiv (τ₂⁻¹ * τ₁) (c i) := by
        apply DFunLike.ext
        intro w
        rw [recoloringGraphIso_apply]
        rfl
      have hR : recoloringGraphIso Iso.refl τ₂⁻¹ (G.recolorOfEquiv τ₂ (c 0)) = c 0 := by
        apply DFunLike.ext
        intro w
        rw [recoloringGraphIso_apply]
        change τ₂⁻¹ (τ₂ (c 0 w)) = c 0 w
        simp
      have hback' : (G.recoloringGraph (Fin 3)).Reachable
          (G.recolorOfEquiv (τ₂⁻¹ * τ₁) (c i)) (c 0) := by
        rw [← hL, ← hR]
        exact hback
      obtain ⟨j, hj⟩ := hcReach _ hback'.symm
      have hjv := DFunLike.congr_fun hj v
      change τ₂⁻¹ (τ₁ (c i v)) = c j v at hjv
      rw [Finset.mem_image]
      refine ⟨c j v, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      exact ((Equiv.symm_apply_eq τ₂).mp hjv).symm
    exact Finset.Subset.antisymm (hsub σ₁ σ₂ hreach0) (hsub σ₂ σ₁ hreach0.symm)
  have hex : ∃ σ₀ σ₁ σ₂ : Equiv.Perm (Fin 3),
      S.image σ₀ ≠ S.image σ₁ ∧ S.image σ₀ ≠ S.image σ₂ ∧ S.image σ₁ ≠ S.image σ₂ := by
    let a := c 0 v
    have haS : a ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have had : a ≠ d := fun h ↦ hdS (h ▸ haS)
    obtain ⟨b, hba, hbd⟩ := hfin3_ex a d had
    by_cases hbS : b ∈ S
    · refine ⟨1, Equiv.swap b d, Equiv.swap a d, ?_, ?_, ?_⟩
      · intro h
        have hd_mem : d ∈ S.image (Equiv.swap b d) :=
          Finset.mem_image.mpr ⟨b, hbS, Equiv.swap_apply_left b d⟩
        rw [← h] at hd_mem
        exact hdS (by simpa using hd_mem)
      · intro h
        have hd_mem : d ∈ S.image (Equiv.swap a d) :=
          Finset.mem_image.mpr ⟨a, haS, Equiv.swap_apply_left a d⟩
        rw [← h] at hd_mem
        exact hdS (by simpa using hd_mem)
      · intro h
        have ha_mem : a ∈ S.image (Equiv.swap b d) :=
          Finset.mem_image.mpr ⟨a, haS, Equiv.swap_apply_of_ne_of_ne hba.symm had⟩
        rw [h] at ha_mem
        rcases Finset.mem_image.mp ha_mem with ⟨z, hzS, hz⟩
        have hzd : z ≠ d := fun h' ↦ hdS (h' ▸ hzS)
        rcases hfin3_mem a b d z hba.symm had hbd with rfl | rfl | rfl
        · exact had ((Equiv.swap_apply_left a d).symm.trans hz).symm
        · exact hba ((Equiv.swap_apply_of_ne_of_ne hba hbd).symm.trans hz)
        · exact hzd rfl
    · refine ⟨1, Equiv.swap a b, Equiv.swap a d, ?_, ?_, ?_⟩
      · intro h
        have hb_mem : b ∈ S.image (Equiv.swap a b) :=
          Finset.mem_image.mpr ⟨a, haS, Equiv.swap_apply_left a b⟩
        rw [← h] at hb_mem
        exact hbS (by simpa using hb_mem)
      · intro h
        have hd_mem : d ∈ S.image (Equiv.swap a d) :=
          Finset.mem_image.mpr ⟨a, haS, Equiv.swap_apply_left a d⟩
        rw [← h] at hd_mem
        exact hdS (by simpa using hd_mem)
      · intro h
        have hb_mem : b ∈ S.image (Equiv.swap a b) :=
          Finset.mem_image.mpr ⟨a, haS, Equiv.swap_apply_left a b⟩
        rw [h] at hb_mem
        rcases Finset.mem_image.mp hb_mem with ⟨z, hzS, hz⟩
        have hzb : z ≠ b := fun h' ↦ hbS (h' ▸ hzS)
        have hzd : z ≠ d := fun h' ↦ hdS (h' ▸ hzS)
        rcases hfin3_mem a b d z hba.symm had hbd with rfl | rfl | rfl
        · exact hbd ((Equiv.swap_apply_left a d).symm.trans hz).symm
        · exact hzb rfl
        · exact hzd rfl
  obtain ⟨σ₀, σ₁, σ₂, h01, h02, h12⟩ := hex
  have hK01 : K σ₀ ≠ K σ₁ := fun h ↦ h01 (himage_eq _ _ h)
  have hK02 : K σ₀ ≠ K σ₂ := fun h ↦ h02 (himage_eq _ _ h)
  have hK12 : K σ₁ ≠ K σ₂ := fun h ↦ h12 (himage_eq _ _ h)
  let emb : Fin 3 ↪ (G.recoloringGraph (Fin 3)).ConnectedComponent :=
    ⟨fun i ↦ match i with | 0 => K σ₀ | 1 => K σ₁ | 2 => K σ₂, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  have hcomp : Nat.card (G.recoloringGraph (Fin 3)).ConnectedComponent ≤ 2 := by
    rw [Nat.card_congr ψ.symm.connectedComponentEquiv]
    exact card_connectedComponent_disjointUnion_cycleFifteen
  let _ : Finite (G.recoloringGraph (Fin 3)).ConnectedComponent :=
    (Equiv.finite_iff ψ.symm.connectedComponentEquiv).mpr inferInstance
  have hle : 3 ≤ Nat.card (G.recoloringGraph (Fin 3)).ConnectedComponent := by
    simpa using Nat.card_le_card_of_injective emb emb.injective
  omega

private lemma three_le_card_changes_of_surjective (g : Fin 15 → Fin 3)
    (hsurj : Function.Surjective g) :
    3 ≤ (Finset.univ.filter fun i : Fin 15 ↦ g i ≠ g (i + 1)).card := by
  have hsub_zero : ∀ x y : Fin 15, (x - y).1 = 0 → x = y := by decide
  have hsub_self : ∀ y : Fin 15, (y - y).1 = 0 := by decide
  have hsub_val : ∀ x y : Fin 15, x ≠ y → (x - 1 - y).1 = (x - y).1 - 1 := by decide
  have hsub_add : ∀ x : Fin 15, (x - 1) + 1 = x := by decide
  classical
  let S : Finset (Fin 15) := Finset.univ.filter fun i : Fin 15 ↦ g i ≠ g (i + 1)
  have hSne : S.Nonempty := by
    by_contra hSempty
    rw [Finset.not_nonempty_iff_eq_empty] at hSempty
    have hstep : ∀ i : Fin 15, g i = g (i + 1) := by
      intro i
      by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      simp [hSempty] at hi
    have hconst : ∀ m : ℕ, g ⟨m % 15, Nat.mod_lt _ (by decide)⟩ = g 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hadd : (⟨m % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) + 1 =
            ⟨(m + 1) % 15, Nat.mod_lt _ (by decide)⟩ := by
          ext
          simp [Fin.val_add, Nat.add_mod]
        rw [← hadd, ← hstep, ih]
    obtain ⟨i0, hi0⟩ := hsurj 0
    obtain ⟨i1, hi1⟩ := hsurj 1
    have hc0 : g i0 = g 0 := by simpa [Nat.mod_eq_of_lt i0.2] using hconst i0.1
    have hc1 : g i1 = g 0 := by simpa [Nat.mod_eq_of_lt i1.2] using hconst i1.1
    have h01 : (0 : Fin 3) = 1 := hi0.symm.trans (hc0.trans (hc1.symm.trans hi1))
    exact absurd h01 (by decide)
  have hcov : Finset.univ.image g ⊆ S.image fun j : Fin 15 ↦ g (j + 1) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j₀, hj₀⟩ := hSne
    have hwalk : ∀ d : ℕ, ∀ x : Fin 15,
        (x - (j₀ + 1)).1 = d → ∃ j ∈ S, g (j + 1) = g x := by
      intro d
      induction d with
      | zero =>
        intro x hx
        have heq : x = j₀ + 1 := hsub_zero x (j₀ + 1) hx
        exact ⟨j₀, hj₀, congrArg g heq.symm⟩
      | succ d ih =>
        intro x hx
        have hne : x ≠ j₀ + 1 := by
          intro heq
          subst heq
          rw [hsub_self] at hx
          cases hx
        by_cases hmem : x - 1 ∈ S
        · exact ⟨x - 1, hmem, congrArg g (hsub_add x)⟩
        · have hsame : g (x - 1) = g x := by
            by_contra hdiff
            have hmem' : x - 1 ∈ S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hsub_add]
              exact hdiff
            exact hmem hmem'
          have hdx : (x - 1 - (j₀ + 1)).1 = d := by
            rw [hsub_val x (j₀ + 1) hne, hx]
            omega
          obtain ⟨j, hjS, hj⟩ := ih (x - 1) hdx
          exact ⟨j, hjS, hj.trans hsame⟩
    exact Finset.mem_image.mpr (hwalk (i - (j₀ + 1)).1 i rfl)
  have himg : (Finset.univ.image g).card = 3 := by
    have : Finset.univ.image g = Finset.univ := by
      ext a
      simpa using hsurj a
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hcov
  rw [himg] at hle
  exact hle.trans Finset.card_image_le

private lemma card_le_five_of_cycleFifteen {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ψ : disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15) ≃g G.recoloringGraph (Fin 3)) :
    Fintype.card V ≤ 5 := by
  have hcyc : ∀ x : Fin 15, x + 1 - x = 1 := by decide
  classical
  let c : Fin 15 → G.Coloring (Fin 3) := fun i ↦ ψ ⟨0, i⟩
  let S : V → Finset (Fin 15) :=
    fun v ↦ Finset.univ.filter fun i : Fin 15 ↦ c i v ≠ c (i + 1) v
  have h3 : ∀ v : V, 3 ≤ (S v).card := fun v ↦
    three_le_card_changes_of_surjective (fun i ↦ c i v) (cycleFifteen_color_surjective ψ v)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) S := by
    intro v _ w _ hvw
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hiv hiw
    have hiv' := (Finset.mem_filter.mp hiv).2
    have hiw' := (Finset.mem_filter.mp hiw).2
    have hadjD : (disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15)).Adj ⟨0, i⟩ ⟨0, i + 1⟩ := by
      refine ⟨rfl, ?_⟩
      rw [cycleGraph_adj]
      exact Or.inr (hcyc i)
    have hadjC : (G.recoloringGraph (Fin 3)).Adj (c i) (c (i + 1)) := ψ.map_adj_iff.mpr hadjD
    obtain ⟨u, -, huniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadjC
    exact hvw ((huniq v hiv').trans (huniq w hiw').symm)
  have hsum : 3 * Fintype.card V ≤ ∑ v : V, (S v).card := by
    calc
      3 * Fintype.card V = ∑ _v : V, 3 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, (S v).card := Finset.sum_le_sum fun v _ ↦ h3 v
  have hbi : ∑ v : V, (S v).card ≤ 15 := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 15)
  omega

private lemma iso_cycleFive_of_cliqueFree_of_not_isBipartite_of_card_le_five
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) (hcard : Fintype.card V ≤ 5) :
    Nonempty (G ≃g cycleGraph 5) := by
  have he5 : 5 ≤ G.eoddGirth := cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  have hg5 : 5 ≤ G.oddGirth := by
    have hnat := natCast_oddGirth_eq_eoddGirth hnb
    exact ENat.natCast_le_natCast.mp (hnat.symm ▸ he5)
  have hgle : G.oddGirth ≤ Fintype.card V := oddGirth_le_card hnb
  have hg_eq : G.oddGirth = 5 := by omega
  have hcard_eq : Fintype.card V = 5 := by omega
  obtain ⟨a, p, hp, _, hlen⟩ := exists_oddGirth_eq_length hnb
  have hcont : cycleGraph 5 ⊑ G :=
    (cycleGraph_isContained_iff (n := 5) (by decide)).mpr ⟨a, p, hp, hlen.symm.trans hg_eq⟩
  obtain ⟨f⟩ := hcont
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hcard_eq]⟩
  let e : Fin 5 ≃ V := Equiv.ofBijective f hbij
  have htri : ∀ i j : Fin 5, i ≠ j → ¬ (cycleGraph 5).Adj i j →
      ∃ k : Fin 5, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj j k := by
    decide
  refine ⟨RelIso.symm
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ ?_ }⟩
  change G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_rel hadj⟩
  by_contra hnot
  have hij : i ≠ j := fun h ↦ hadj.ne (congrArg f h)
  obtain ⟨k, hik, hjk⟩ := htri i j hij hnot
  have hfk_adj_i : G.Adj (f i) (f k) := f.toHom.map_rel hik
  have hfk_adj_j : G.Adj (f j) (f k) := f.toHom.map_rel hjk
  classical
  have hclique : G.IsNClique 3 {f i, f j, f k} :=
    is3Clique_triple_iff.mpr ⟨hadj, hfk_adj_i, hfk_adj_j⟩
  exact hcf _ hclique

/-- Uniqueness of `(cycleGraph 5).recoloringGraph (Fin 3)` (`thm:C3(C5)`): any finite simple graph
`G` with `G.chromaticNumber = (k : ℕ∞)` whose `k`-recoloring graph is isomorphic to
`(cycleGraph 5).recoloringGraph (Fin 3)` is isomorphic to `cycleGraph 5`. -/
theorem iso_cycleFive_of_recoloringGraph_chromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) (hχ : G.chromaticNumber = (k : ℕ∞))
    (hiso : Nonempty (G.recoloringGraph (Fin k) ≃g (cycleGraph 5).recoloringGraph (Fin 3))) :
    Nonempty (G ≃g cycleGraph 5) := by
  let _ := Fintype.ofFinite V
  obtain rfl : k = 3 := chromaticNumber_eq_three_of_recoloringGraph hχ hiso
  obtain ⟨e₁⟩ := hiso
  obtain ⟨e₂⟩ := recoloringGraph_cycleFive_iso
  let ψ : disjointUnion (fun _ : Fin 2 ↦ cycleGraph 15) ≃g G.recoloringGraph (Fin 3) :=
    (e₁.trans e₂).symm
  have hcol3 : G.Colorable 3 := chromaticNumber_le_iff_colorable.mp hχ.le
  have hcomp : Nat.card (G.recoloringGraph (Fin 3)).ConnectedComponent ≤ 2 := by
    rw [Nat.card_congr ψ.symm.connectedComponentEquiv]
    exact card_connectedComponent_disjointUnion_cycleFifteen
  let _ : Finite (G.recoloringGraph (Fin 3)).ConnectedComponent :=
    (Equiv.finite_iff ψ.symm.connectedComponentEquiv).mpr inferInstance
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_recoloringGraph hcol3 hcomp
  have hnb : ¬ G.IsBipartite := by
    rw [← chromaticNumber_le_two_iff_isBipartite, hχ]
    decide
  have hcard : Fintype.card V ≤ 5 := card_le_five_of_cycleFifteen ψ
  exact iso_cycleFive_of_cliqueFree_of_not_isBipartite_of_card_le_five hcf hnb hcard

/-- Corollary of `iso_cycleFive_of_recoloringGraph_chromaticNumber` phrased directly in terms of
`G.chromaticNumber.toNat` for finite simple graphs. -/
theorem iso_cycleFive_of_recoloringGraph_toNat_chromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hiso : Nonempty (G.recoloringGraph (Fin G.chromaticNumber.toNat) ≃g
      (cycleGraph 5).recoloringGraph (Fin 3))) :
    Nonempty (G ≃g cycleGraph 5) := by
  let _ := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  exact iso_cycleFive_of_recoloringGraph_chromaticNumber G G.chromaticNumber.toNat
    (ENat.natCast_toNat hne).symm hiso

end ChromaticLevelUniqueness

end Papers.arxiv_2504_20978
