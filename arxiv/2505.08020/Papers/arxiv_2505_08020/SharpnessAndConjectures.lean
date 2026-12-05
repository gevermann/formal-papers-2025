module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08020.Defs
public import PaperLib.Combinatorics.SimpleGraph.Kempe.ReconfigurationConjectures
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sharpness Constructions, Connectivity Question, and Open Conjecture Bridges

Formalizes Lemma `basic-shatter-lem`, Main Theorem item 3 (`itm:shatter`), Question `que:conn`
and its supporting observation, and bridges for `conj:rapid`, `conj:diameter`, and
`corr-open-probs` of `arXiv:2505.08020`, under standard Lean axioms only.

## Main declarations

- **Shattering (`basic-shatter-lem`, `itm:shatter`)**: `shatterGraph`, `shatterList`,
  `shatterGraph_connected`, `shatterList_card_eq_degree`, `shatterList_isPlusListAt_ne`,
  `shatterList_unfrozen`, `unfrozenShatterComponentEquiv`,
  `natCard_unfrozenShatter_connectedComponent`, `natCard_unfrozenShatter_component_mem`,
  `basic_shatter_lemma`, `exists_exponential_shattering_components`.
- **Vertex connectivity (`que:conn`)**: `kConnected_delete_finset_connected_plusOne`,
  `kConnected_delete_small_lists_connected_plusOne`, `KConnectedPartialPlusListExtension`.
- **Isomorphisms & bridges (`conj:rapid`, `conj:diameter`, `corr-open-probs`)**:
  `listRecoloringGraph_iso_listColoringGraph`,
  `unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph`,
  `listColoringRapidMixingConjecture_iff_isPlusList`,
  `mixingTime_le_of_listColoringRapidMixingConjecture`,
  `keyLemmaLinearDiamConjecture_iff_listRecoloringGraph`, `keyLemma_linearDiam_of_conjecture`,
  `unfrozenLinearDiamConjecture_iff_unfrozenListRecoloringGraph`,
  `unfrozen_linearDiam_of_conjecture`,
  `boundedDegTwoLinearDiamConjecture_iff_unfrozenListRecoloringGraph`,
  `boundedDegTwo_linearDiam_of_conjecture`, `IsBadCliqueCover`,
  `isBadCliqueCover_iff_two_le_card_components`, `dpKeyLemma_linearDiam_of_conjecture`,
  `CorrMainTheoremExtensionProp`.

## Source correspondence

`arXiv-version.tex`:
- `itm:shatter` (L181-185), `conj:rapid` (L273-277), `basic-shatter-lem` (L1452-1462),
  `que:conn` (L1471-1478), `conj:diameter` (L1485-1500), `corr-open-probs` (L1656-1677).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section ShatteringExample

/-- Connected graph on `Option (Fin (n + 1))` formed by a complete graph `K_{n+1}` on `some _`
and a pendant vertex `none` adjacent only to `some 0` (Lemma `basic-shatter-lem`). -/
@[expose] def shatterGraph (n : ℕ) : SimpleGraph (Option (Fin (n + 1))) where
  Adj u v := match u, v with
    | some i, some j => i ≠ j
    | none, some j => j = 0
    | some i, none => i = 0
    | none, none => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

/-- Definitional expansion of `shatterGraph`. -/
lemma shatterGraph_def (n : ℕ) :
    shatterGraph n =
      { Adj := fun u v ↦ match u, v with
          | some i, some j => i ≠ j
          | none, some j => j = 0
          | some i, none => i = 0
          | none, none => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
        loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩ } := rfl

@[simp, grind =] theorem shatterGraph_adj_some_some {n : ℕ} {i j : Fin (n + 1)} :
    (shatterGraph n).Adj (some i) (some j) ↔ i ≠ j := Iff.rfl
@[simp, grind =] theorem shatterGraph_adj_none_some {n : ℕ} {j : Fin (n + 1)} :
    (shatterGraph n).Adj none (some j) ↔ j = 0 := Iff.rfl
@[simp, grind =] theorem shatterGraph_adj_some_none {n : ℕ} {i : Fin (n + 1)} :
    (shatterGraph n).Adj (some i) none ↔ i = 0 := Iff.rfl
@[grind =] theorem shatterGraph_adj_none_none {n : ℕ} :
    (shatterGraph n).Adj none none ↔ False := Iff.rfl

/-- `shatterGraph n` is connected for every `n : ℕ`. -/
theorem shatterGraph_connected (n : ℕ) : (shatterGraph n).Connected := by
  have h0 : ∀ x : Option (Fin (n + 1)), (shatterGraph n).Reachable (some 0) x := fun x ↦ by
    cases x with
    | none => exact Adj.reachable (shatterGraph_adj_some_none.mpr rfl)
    | some i =>
      by_cases hi : i = 0
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (shatterGraph_adj_some_some.mpr (Ne.symm hi))
  exact { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨none⟩ }

@[simp] theorem shatterGraph_degree_none (n : ℕ) [DecidableRel (shatterGraph n).Adj] :
    (shatterGraph n).degree none = 1 := by
  classical
  rw [← (shatterGraph n).card_neighborFinset_eq_degree]
  have hnb : (shatterGraph n).neighborFinset none = {some 0} := by ext x; cases x <;> simp
  rw [hnb, Finset.card_singleton]

@[simp] theorem shatterGraph_degree_some_zero (n : ℕ) [DecidableRel (shatterGraph n).Adj] :
    (shatterGraph n).degree (some 0) = n + 1 := by
  classical
  rw [← (shatterGraph n).card_neighborFinset_eq_degree]
  let f : Fin (n + 1) ↪ Option (Fin (n + 1)) := ⟨some, Option.some_injective _⟩
  have hnb : (shatterGraph n).neighborFinset (some 0) =
      insert none ((Finset.univ.erase (0 : Fin (n + 1))).map f) := by
    ext x
    cases x with
    | none => simp
    | some j =>
      simp only [mem_neighborFinset, shatterGraph_adj_some_some, Finset.mem_insert,
        Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, reduceCtorEq, false_or, f]
      exact ⟨fun h ↦ ⟨j, h.symm, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ (Option.some.inj hkj ▸ hk).symm⟩
  have hnot : none ∉ (Finset.univ.erase (0 : Fin (n + 1))).map f := by simp [f]
  rw [hnb, Finset.card_insert_of_notMem hnot, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

theorem shatterGraph_degree_some_ne (n : ℕ) [DecidableRel (shatterGraph n).Adj]
    {i : Fin (n + 1)} (hi : i ≠ 0) : (shatterGraph n).degree (some i) = n := by
  classical
  rw [← (shatterGraph n).card_neighborFinset_eq_degree]
  let f : Fin (n + 1) ↪ Option (Fin (n + 1)) := ⟨some, Option.some_injective _⟩
  have hnb : (shatterGraph n).neighborFinset (some i) = (Finset.univ.erase i).map f := by
    ext x
    cases x with
    | none => simp [hi]
    | some j =>
      simp only [mem_neighborFinset, shatterGraph_adj_some_some, Finset.mem_map,
        Finset.mem_erase, Finset.mem_univ, and_true, f]
      exact ⟨fun h ↦ ⟨j, h.symm, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ (Option.some.inj hkj ▸ hk).symm⟩
  rw [hnb, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

/-- List assignment on `shatterGraph n` assigning `{0, ..., n}` on `some _` and
`{n + 1, ..., n + p}` on `none` (Lemma `basic-shatter-lem`). -/
@[expose] def shatterList (n p : ℕ) : Option (Fin (n + 1)) → Finset ℕ
  | some _ => Finset.range (n + 1)
  | none => (Finset.range p).image (· + (n + 1))

lemma shatterList_def (n p : ℕ) :
    shatterList n p = fun v ↦ match v with
      | some _ => Finset.range (n + 1)
      | none => (Finset.range p).image (· + (n + 1)) := rfl

@[simp, grind =] theorem shatterList_some (n p : ℕ) (i : Fin (n + 1)) :
    shatterList n p (some i) = Finset.range (n + 1) := rfl
@[simp, grind =] theorem shatterList_none (n p : ℕ) :
    shatterList n p none = (Finset.range p).image (· + (n + 1)) := rfl
theorem shatterList_card_some (n p : ℕ) (i : Fin (n + 1)) :
    (shatterList n p (some i)).card = n + 1 := by simp
theorem shatterList_card_none (n p : ℕ) : (shatterList n p none).card = p := by
  rw [shatterList_none, Finset.card_image_of_injective _ (add_left_injective (n + 1)),
    Finset.card_range]

/-- At `some 0`, `shatterList n p` has cardinality equal to `deg(some 0)`. -/
theorem shatterList_card_eq_degree (n p : ℕ) [DecidableRel (shatterGraph n).Adj] :
    (shatterList n p (some 0)).card = (shatterGraph n).degree (some 0) := by
  rw [shatterList_card_some, shatterGraph_degree_some_zero]

/-- At every vertex other than `some 0`, `shatterList n p` has a `+1`-list whenever `2 ≤ p`. -/
theorem shatterList_isPlusListAt_ne (n p : ℕ) [DecidableRel (shatterGraph n).Adj]
    (hp : 2 ≤ p) {v : Option (Fin (n + 1))} (hv : v ≠ some 0) :
    IsPlusListAt (shatterGraph n) (shatterList n p) 1 v := by
  rw [isPlusListAt_iff]
  cases v with
  | none => rw [shatterGraph_degree_none, shatterList_card_none]; omega
  | some i =>
    have hi : i ≠ 0 := fun h ↦ hv (congrArg some h)
    rw [shatterGraph_degree_some_ne n hi, shatterList_card_some]

/-- Every proper `(shatterList n p)`-colouring of `shatterGraph n` is unfrozen when `2 ≤ p`. -/
theorem shatterList_unfrozen {n p : ℕ} (hp : 2 ≤ p) {c : (shatterGraph n).Coloring ℕ}
    (hc : c.RespectsList (shatterList n p)) :
    IsColoringUnfrozen (shatterGraph n) (shatterList n p) c := by
  classical
  refine ⟨none, ?_⟩
  have hcard : 1 ≤ ((shatterList n p none).erase (c none)).card := by
    rw [Finset.card_erase_of_mem (hc none), shatterList_card_none]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_erase] at ha
  refine ⟨a, ha.2, ha.1, fun u hu hcu ↦ ?_⟩
  cases u with
  | none => exact absurd hu shatterGraph_adj_none_none.mp
  | some j =>
    have hcj : c (some j) ∈ Finset.range (n + 1) := by
      simpa only [shatterList_some] using hc (some j)
    have ha_mem : a ∈ (Finset.range p).image (· + (n + 1)) := by
      simpa only [shatterList_none] using ha.2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha_mem
    have hlt := Finset.mem_range.mp hcj
    omega

private noncomputable def shatterPerm (n p : ℕ) {c : (shatterGraph n).Coloring ℕ}
    (hc : c.RespectsList (shatterList n p)) : Equiv.Perm (Fin (n + 1)) :=
  let f : Fin (n + 1) → Fin (n + 1) :=
    fun i ↦ ⟨c (some i), Finset.mem_range.mp (by simpa only [shatterList_some] using hc (some i))⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    exact c.valid (shatterGraph_adj_some_some.mpr hne) (congrArg Fin.val hij)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

@[simp] private lemma shatterPerm_apply_val (n p : ℕ) {c : (shatterGraph n).Coloring ℕ}
    (hc : c.RespectsList (shatterList n p)) (i : Fin (n + 1)) :
    (shatterPerm n p hc i).val = c (some i) := rfl

private def shatterColoring (n p : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (k : Fin p) :
    (shatterGraph n).Coloring ℕ :=
  Coloring.mk (fun v ↦ match v with | some i => (σ i).val | none => k.val + (n + 1)) (by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact absurd huv shatterGraph_adj_none_none.mp
      | some j => dsimp only; have := (σ j).isLt; omega
    | some i =>
      cases v with
      | none => dsimp only; have := (σ i).isLt; omega
      | some j =>
        dsimp only; rw [shatterGraph_adj_some_some] at huv
        exact fun h ↦ huv (σ.injective (Fin.ext h)))

@[simp] private lemma shatterColoring_apply_some (n p : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin p) (i : Fin (n + 1)) : shatterColoring n p σ k (some i) = (σ i).val := rfl

@[simp] private lemma shatterColoring_apply_none (n p : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin p) : shatterColoring n p σ k none = k.val + (n + 1) := rfl

private lemma shatterColoring_respectsList (n p : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin p) : (shatterColoring n p σ k).RespectsList (shatterList n p) := fun v ↦ by
  cases v with
  | none =>
    simp only [shatterColoring_apply_none, shatterList_none, Finset.mem_image, Finset.mem_range]
    exact ⟨k.val, k.isLt, rfl⟩
  | some i =>
    simp only [shatterColoring_apply_some, shatterList_some, Finset.mem_range]
    exact (σ i).isLt

private lemma shatterPerm_shatterColoring (n p : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (k : Fin p) :
    shatterPerm n p (shatterColoring_respectsList n p σ k) = σ := by
  ext i; rfl

private lemma shatterPerm_eq_of_adj {n p : ℕ}
    {c₁ c₂ : {c : (shatterGraph n).Coloring ℕ // c.RespectsList (shatterList n p)}}
    (hadj : (listRecoloringGraph (shatterGraph n) (shatterList n p)).Adj c₁ c₂) :
    shatterPerm n p c₁.2 = shatterPerm n p c₂.2 := by
  obtain ⟨_, v, hv⟩ := listRecoloringGraph_adj.mp hadj
  cases v with
  | none =>
    ext i : 1; apply Fin.ext
    simpa only [shatterPerm_apply_val] using hv (some i) (by simp)
  | some i =>
    have hother : ∀ j : Fin (n + 1), j ≠ i →
        shatterPerm n p c₁.2 j = shatterPerm n p c₂.2 j := fun j hj ↦
      Fin.ext (by
        simpa only [shatterPerm_apply_val] using hv (some j) (fun h ↦ hj (Option.some.inj h)))
    have hi_eq : shatterPerm n p c₁.2 i = shatterPerm n p c₂.2 i := by
      let σ₁ := shatterPerm n p c₁.2
      let σ₂ := shatterPerm n p c₂.2
      have hk : σ₁.symm (σ₂ i) = i := by
        by_contra hne
        have h1 : σ₁ (σ₁.symm (σ₂ i)) = σ₂ (σ₁.symm (σ₂ i)) := hother _ hne
        rw [Equiv.apply_symm_apply] at h1
        exact hne (σ₂.injective h1).symm
      simpa [σ₁, σ₂] using congrArg σ₁ hk.symm
    ext j : 1; by_cases hj : j = i
    · subst hj; exact hi_eq
    · exact hother j hj

private lemma shatterPerm_eq_of_unfrozen_reachable {n p : ℕ}
    {c₁ c₂ : {c : (shatterGraph n).Coloring ℕ //
      c.RespectsList (shatterList n p) ∧ IsColoringUnfrozen (shatterGraph n) (shatterList n p) c}}
    (hreach : (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).Reachable c₁ c₂) :
    shatterPerm n p c₁.2.1 = shatterPerm n p c₂.2.1 := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hadj : (listRecoloringGraph (shatterGraph n) (shatterList n p)).Adj
        ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := hxy
    exact (shatterPerm_eq_of_adj hadj).trans ih

private lemma unfrozen_reachable_of_shatterPerm_eq {n p : ℕ}
    {c₁ c₂ : {c : (shatterGraph n).Coloring ℕ //
      c.RespectsList (shatterList n p) ∧ IsColoringUnfrozen (shatterGraph n) (shatterList n p) c}}
    (hperm : shatterPerm n p c₁.2.1 = shatterPerm n p c₂.2.1) :
    (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).Reachable c₁ c₂ := by
  classical
  by_cases heq : c₁.1 = c₂.1
  · have : c₁ = c₂ := Subtype.ext heq; subst this; exact Reachable.refl _
  · refine Adj.reachable (unfrozenListRecoloringGraph_adj.mpr ⟨heq, none, fun w hw ↦ ?_⟩)
    cases w with
    | none => exact absurd rfl hw
    | some i => exact congrArg (fun σ ↦ (σ i).val) hperm

/-- Explicit equivalence between connected components of
`unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)` and permutations of `Fin (n + 1)`
when `2 ≤ p`. -/
noncomputable def unfrozenShatterComponentEquiv (n p : ℕ) (hp : 2 ≤ p) :
    (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).ConnectedComponent ≃
      Equiv.Perm (Fin (n + 1)) where
  toFun := ConnectedComponent.lift (fun c ↦ shatterPerm n p c.2.1)
    fun _ _ P _ ↦ shatterPerm_eq_of_unfrozen_reachable ⟨P⟩
  invFun σ :=
    let c := shatterColoring n p σ ⟨0, by omega⟩
    let hc := shatterColoring_respectsList n p σ ⟨0, by omega⟩
    (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).connectedComponentMk
      ⟨c, hc, shatterList_unfrozen hp hc⟩
  left_inv comp := by
    induction comp using ConnectedComponent.ind with
    | h c =>
      simp only [ConnectedComponent.lift_mk]; rw [ConnectedComponent.eq]
      exact unfrozen_reachable_of_shatterPerm_eq
        (shatterPerm_shatterColoring n p (shatterPerm n p c.2.1) ⟨0, by omega⟩)
  right_inv σ := by
    simp only [ConnectedComponent.lift_mk]; exact shatterPerm_shatterColoring n p σ ⟨0, by omega⟩

/-- The number of connected components of
`unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)` equals `(n + 1)!` when `2 ≤ p`
(Lemma `basic-shatter-lem`). -/
theorem natCard_unfrozenShatter_connectedComponent (n p : ℕ) (hp : 2 ≤ p) :
    Nat.card (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).ConnectedComponent =
      (n + 1).factorial := by
  rw [Nat.card_congr (unfrozenShatterComponentEquiv n p hp), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Every connected component of `unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)`
has cardinality `p` when `2 ≤ p` (Lemma `basic-shatter-lem`). -/
theorem natCard_unfrozenShatter_component_mem (n p : ℕ) (hp : 2 ≤ p)
    (comp : (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).ConnectedComponent) :
    Nat.card {c //
      (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).connectedComponentMk c =
        comp} = p := by
  let σ : Equiv.Perm (Fin (n + 1)) := unfrozenShatterComponentEquiv n p hp comp
  have hcomp_eq : ∀ d,
      (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).connectedComponentMk d =
        comp ↔ shatterPerm n p d.2.1 = σ := fun d ↦
    ⟨fun h ↦ by simpa [unfrozenShatterComponentEquiv, σ] using
        congrArg (unfrozenShatterComponentEquiv n p hp) h,
      fun h ↦ (unfrozenShatterComponentEquiv n p hp).injective (by
        simpa [unfrozenShatterComponentEquiv, σ] using h)⟩
  have hnone_mem : ∀ c : {c : (shatterGraph n).Coloring ℕ //
      c.RespectsList (shatterList n p) ∧ IsColoringUnfrozen (shatterGraph n) (shatterList n p) c},
      n + 1 ≤ c.1 none ∧ c.1 none - (n + 1) < p := fun c ↦ by
    have hcnone : c.1 none ∈ (Finset.range p).image (· + (n + 1)) := by
      simpa only [shatterList_none] using c.2.1 none
    obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hcnone
    have hkr : k < p := Finset.mem_range.mp hk
    omega
  let e : {c //
      (unfrozenListRecoloringGraph (shatterGraph n) (shatterList n p)).connectedComponentMk c =
        comp} ≃ Fin p :=
    { toFun := fun c ↦ ⟨c.1.1 none - (n + 1), (hnone_mem c.1).2⟩
      invFun := fun k ↦
        let col := shatterColoring n p σ k
        let hcol := shatterColoring_respectsList n p σ k
        ⟨⟨col, hcol, shatterList_unfrozen hp hcol⟩,
          (hcomp_eq _).mpr (shatterPerm_shatterColoring n p σ k)⟩
      left_inv := fun c ↦ by
        apply Subtype.ext; apply Subtype.ext; ext v
        cases v with
        | none =>
          rw [shatterColoring_apply_none]; dsimp only
          have := (hnone_mem c.1).1; omega
        | some i =>
          have hi := congrArg (fun τ ↦ (τ i).val) ((hcomp_eq c.1).mp c.2)
          simpa only [shatterColoring_apply_some, shatterPerm_apply_val] using hi.symm
      right_inv := fun k ↦ Fin.ext (by dsimp only; rw [shatterColoring_apply_none]; omega) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma two_pow_le_succ_factorial : ∀ n : ℕ, 2 ^ n ≤ (n + 1).factorial
  | 0 => by simp
  | n + 1 => by
    have ih := two_pow_le_succ_factorial n
    rw [pow_succ, Nat.factorial_succ]; nlinarith

/-- **Lemma `basic-shatter-lem`** (`arXiv:2505.08020`, lines 1452-1462): for every `m : ℕ` and
`p ≥ 2`, there exist a connected finite graph `G` with `m + 3 ≤ |V(G)|` and a list assignment `L`
having `|L(w)| = deg(w)` at one vertex `w` and `+1`-lists at all other vertices such that
`unfrozenListRecoloringGraph G L` has at least `2 ^ (|V(G)| - 2)` connected components, each of
cardinality `p`. -/
theorem basic_shatter_lemma (m p : ℕ) (hp : 2 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (w : V) (L : V → Finset ℕ),
      G.Connected ∧ m + 3 ≤ Fintype.card V ∧ (L w).card = G.degree w ∧
      (∀ v : V, v ≠ w → G.degree v + 1 ≤ (L v).card) ∧
      2 ^ (Fintype.card V - 2) ≤ Nat.card (unfrozenListRecoloringGraph G L).ConnectedComponent ∧
      (∀ comp : (unfrozenListRecoloringGraph G L).ConnectedComponent,
        Nat.card {c //
          (unfrozenListRecoloringGraph G L).connectedComponentMk c = comp} = p) := by
  classical
  let n : ℕ := m + 1
  refine ⟨Option (Fin (n + 1)), inferInstance, shatterGraph n, inferInstance, some 0,
    shatterList n p, shatterGraph_connected n, by simp [n], shatterList_card_eq_degree n p,
    fun v hv ↦ shatterList_isPlusListAt_ne n p hp hv, ?_,
    natCard_unfrozenShatter_component_mem n p hp⟩
  rw [natCard_unfrozenShatter_connectedComponent n p hp]
  simpa [n] using two_pow_le_succ_factorial n

/-- **Main Theorem item 3 (`itm:shatter`)** (`arXiv:2505.08020`, lines 181-185): for arbitrarily
large graphs (`m + 3 ≤ |V(G)|`), having `|L(w)| = deg(w)` at a single vertex `w` and `+1`-lists
everywhere else allows exponentially many (`≥ 2 ^ (|V(G)| - 2)`) connected components in
`unfrozenListRecoloringGraph G L`. -/
theorem exists_exponential_shattering_components (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (w : V) (L : V → Finset ℕ),
      G.Connected ∧ m + 3 ≤ Fintype.card V ∧ (L w).card = G.degree w ∧
      (∀ v : V, v ≠ w → G.degree v + 1 ≤ (L v).card) ∧
      2 ^ (Fintype.card V - 2) ≤
        Nat.card (unfrozenListRecoloringGraph G L).ConnectedComponent := by
  obtain ⟨V, hfin, G, hdec, w, L, hconn, hcard, hw, hplus, hexp, _⟩ :=
    basic_shatter_lemma m 2 le_rfl
  exact ⟨V, hfin, G, hdec, w, L, hconn, hcard, hw, hplus, hexp⟩

end ShatteringExample

section VertexConnectivityObservation

variable {V α : Type*}

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (W : Set V) [Fintype W] [DecidableRel (G.induce W).Adj] (v : W) :
    (G.induce W).degree v ≤ G.degree v.1 := by
  rw [← (G.induce W).card_neighborFinset_eq_degree v, ← G.card_neighborFinset_eq_degree v.1]
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map emb]
  refine Finset.card_le_card fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
  exact (G.mem_neighborFinset v.1 w.1).mpr ((mem_neighborFinset (G.induce W) v w).mp hw)

/-- General vertex-deletion version of the observation supporting Question `que:conn`
(lines 1476-1478): deleting a set `S` of fewer than `k` vertices from a `k`-vertex-connected graph
yields a connected induced subgraph on which any `+1`-list outside `S` induces a `+1`-list. -/
theorem kConnected_delete_finset_connected_plusOne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {k : ℕ} (hconn : G.IsVertexConnected k)
    (S : Finset V) (hS : S.card < k) (hplus : ∀ v : V, v ∉ S → G.degree v + 1 ≤ (L v).card) :
    (G.induce (Sᶜ : Set V)).Connected ∧
      ∀ [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj],
        IsPlusList (G.induce (Sᶜ : Set V)) (fun v : (Sᶜ : Set V) ↦ L v.1) 1 := by
  have hpre : (G.induce (Sᶜ : Set V)).Preconnected := by
    have hiff := (SimpleGraph.isVertexConnected_iff (G := G) (k := (k : ℕ∞))).mp hconn
    refine hiff.2 ?_
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_lt.mpr hS
  have hne : Nonempty (Sᶜ : Set V) := by
    have hcard : k + 1 ≤ Nat.card V := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at hcard
    have hlt : S.card < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    obtain ⟨v, _, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.subset_univ S |>.ssubset_of_ne fun heq ↦ by
        rw [heq] at hlt; exact lt_irrefl _ hlt))
    exact ⟨⟨v, hvS⟩⟩
  refine ⟨{ preconnected := hpre, nonempty := hne }, fun v ↦ ?_⟩
  rw [isPlusListAt_iff]
  have hdeg := degree_induce_le (G := G) (Sᶜ : Set V) v
  have hvplus := hplus v.1 v.2
  omega

/-- Observation supporting **Question `que:conn`** (`arXiv:2505.08020`, lines 1476-1478): if `G`
is `k`-vertex-connected and fewer than `k` vertices have list size at most `deg(v)`, deleting the
small-list set `S` leaves a connected induced subgraph with a `+1`-list assignment. -/
theorem kConnected_delete_small_lists_connected_plusOne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {k : ℕ} (hconn : G.IsVertexConnected k)
    (hsmall : (Finset.univ.filter fun w ↦ (L w).card ≤ G.degree w).card < k) :
    let S : Finset V := Finset.univ.filter fun w ↦ (L w).card ≤ G.degree w
    (G.induce (Sᶜ : Set V)).Connected ∧
      ∀ [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj],
        IsPlusList (G.induce (Sᶜ : Set V)) (fun v : (Sᶜ : Set V) ↦ L v.1) 1 := by
  intro S
  refine kConnected_delete_finset_connected_plusOne hconn S hsmall fun v hv ↦ ?_
  by_contra hnot; apply hv; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ v, by omega⟩

/-- **Question `que:conn`** (`arXiv:2505.08020`, lines 1471-1474): asks whether the Main Theorem
extends to `k`-vertex-connected graphs with `Δ(G) ≥ 3` in which at most `k - 1` vertices have
list sizes smaller than `deg(v) + 1`, yielding preconnectedness and `O(n^2)` diameter of
`unfrozenListRecoloringGraph G L`. -/
@[expose] def KConnectedPartialPlusListExtension (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ), G.IsVertexConnected k → (∃ v : V, 3 ≤ G.degree v) →
    (Finset.univ.filter fun w ↦ (L w).card ≤ G.degree w).card < k →
    (unfrozenListRecoloringGraph G L).Preconnected ∧
      (unfrozenListRecoloringGraph G L).diam ≤ C * Fintype.card V ^ 2

lemma kConnectedPartialPlusListExtension_def (k : ℕ) :
    KConnectedPartialPlusListExtension k =
      ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (L : V → Finset ℕ), G.IsVertexConnected k → (∃ v : V, 3 ≤ G.degree v) →
        (Finset.univ.filter fun w ↦ (L w).card ≤ G.degree w).card < k →
        (unfrozenListRecoloringGraph G L).Preconnected ∧
          (unfrozenListRecoloringGraph G L).diam ≤ C * Fintype.card V ^ 2 := rfl

@[simp, grind =] theorem kConnectedPartialPlusListExtension_iff {k : ℕ} :
    KConnectedPartialPlusListExtension k ↔
      ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (L : V → Finset ℕ), G.IsVertexConnected k → (∃ v : V, 3 ≤ G.degree v) →
        (Finset.univ.filter fun w ↦ (L w).card ≤ G.degree w).card < k →
        (unfrozenListRecoloringGraph G L).Preconnected ∧
          (unfrozenListRecoloringGraph G L).diam ≤ C * Fintype.card V ^ 2 := Iff.rfl

end VertexConnectivityObservation

section ConjectureBridges

variable {V α : Type*}

private lemma iso_ediam_eq {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) : G₁.ediam = G₂.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) (ediam_le_of_edist_le fun x y ↦ ?_)
  · simpa using (e.symm.toHom.edist_le (e x) (e y)).trans edist_le_ediam
  · simpa using (e.toHom.edist_le (e.symm x) (e.symm y)).trans edist_le_ediam

private lemma iso_diam_eq {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) : G₁.diam = G₂.diam := by simp only [SimpleGraph.diam, iso_ediam_eq e]

/-- Canonical graph isomorphism between `Papers.arxiv_2505_08020.listRecoloringGraph G L` and
`SimpleGraph.listColoringGraph G L`. -/
@[expose] def listRecoloringGraph_iso_listColoringGraph (G : SimpleGraph V) (L : V → Finset α) :
    listRecoloringGraph G L ≃g G.listColoringGraph L where
  toEquiv := Equiv.refl _
  map_rel_iff' := Iff.rfl

@[simp] theorem listRecoloringGraph_iso_listColoringGraph_apply (G : SimpleGraph V)
    (L : V → Finset α) (c : {c : G.Coloring α // c.RespectsList L}) :
    listRecoloringGraph_iso_listColoringGraph G L c = c := rfl

theorem listRecoloringGraph_connected_iff (G : SimpleGraph V) (L : V → Finset α) :
    (listRecoloringGraph G L).Connected ↔ (G.listColoringGraph L).Connected :=
  (listRecoloringGraph_iso_listColoringGraph G L).connected_iff

theorem listRecoloringGraph_diam_eq (G : SimpleGraph V) (L : V → Finset α) :
    (listRecoloringGraph G L).diam = (G.listColoringGraph L).diam :=
  iso_diam_eq (listRecoloringGraph_iso_listColoringGraph G L)

/-- Canonical graph isomorphism between `unfrozenListRecoloringGraph G L` and
`SimpleGraph.unfrozenListColoringGraph G L`. -/
@[expose] def unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph (G : SimpleGraph V)
    (L : V → Finset α) :
    unfrozenListRecoloringGraph G L ≃g G.unfrozenListColoringGraph L where
  toFun c :=
    ⟨⟨c.1, c.2.1⟩, fun hiso ↦ (isColoringFrozen_iff_isIsolated ⟨c.1, c.2.1⟩).mpr hiso c.2.2⟩
  invFun c :=
    ⟨c.1.1, c.1.2, by_contra fun hfr ↦ c.2 ((isColoringFrozen_iff_isIsolated c.1).mp hfr)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph_apply
    (G : SimpleGraph V) (L : V → Finset α)
    (c : {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c}) :
    (unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph G L c).1 = ⟨c.1, c.2.1⟩ := rfl

theorem unfrozenListRecoloringGraph_preconnected_iff (G : SimpleGraph V) (L : V → Finset α) :
    (unfrozenListRecoloringGraph G L).Preconnected ↔
      (G.unfrozenListColoringGraph L).Preconnected :=
  (unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph G L).preconnected_iff

theorem unfrozenListRecoloringGraph_connected_iff (G : SimpleGraph V) (L : V → Finset α) :
    (unfrozenListRecoloringGraph G L).Connected ↔ (G.unfrozenListColoringGraph L).Connected :=
  (unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph G L).connected_iff

theorem unfrozenListRecoloringGraph_diam_eq (G : SimpleGraph V) (L : V → Finset α) :
    (unfrozenListRecoloringGraph G L).diam = (G.unfrozenListColoringGraph L).diam :=
  iso_diam_eq (unfrozenListRecoloringGraph_iso_unfrozenListColoringGraph G L)

private lemma mixingTime_fintype_congr {U : Type} [Fintype U] {G : SimpleGraph U}
    {L : U → Finset ℕ} (i₁ i₂ : Fintype {c : G.Coloring ℕ // c.RespectsList L})
    (d₁ d₂ : DecidableEq {c : G.Coloring ℕ // c.RespectsList L}) (ε : ℝ) :
    @Matrix.mixingTime _ i₁ d₁ (G.listGlauberMatrix L)
      (fun _ ↦ (1 : ℝ) / (Nat.card {c : G.Coloring ℕ // c.RespectsList L} : ℝ)) ε =
    @Matrix.mixingTime _ i₂ d₂ (G.listGlauberMatrix L)
      (fun _ ↦ (1 : ℝ) / (@Fintype.card _ i₂ : ℝ)) ε := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rw [@Nat.card_eq_fintype_card _ i₁]

/-- Equivalence between `SimpleGraph.ListColoringRapidMixingConjecture` and its `IsPlusList`
formulation (**Conjecture `conj:rapid`**, lines 273-277). -/
theorem listColoringRapidMixingConjecture_iff_isPlusList :
    SimpleGraph.ListColoringRapidMixingConjecture ↔
      ∃ C k : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ) [Fintype {c : G.Coloring ℕ // c.RespectsList L}],
        G.Connected → IsPlusList G L 2 → ∀ ε : ℝ, 0 < ε →
          (G.listGlauberMatrix L).mixingTime
            (fun _ ↦ (1 : ℝ) / (Nat.card {c : G.Coloring ℕ // c.RespectsList L} : ℝ)) ε ≤
            C * (Fintype.card U ^ k + 1) * (Nat.ceil (Real.log (1 / ε)) + 1) := by
  rw [SimpleGraph.listColoringRapidMixingConjecture_iff]
  constructor
  · rintro ⟨C, k, h⟩
    refine ⟨C, k, fun U _ G _ L inst₁ hconn hplus ε hε ↦ ?_⟩
    have h' := h U G L hconn (isPlusList_iff.mp hplus) ε hε
    rwa [mixingTime_fintype_congr inst₁ _ _ _ ε]
  · rintro ⟨C, k, h⟩
    refine ⟨C, k, fun U _ G _ L hconn hplus ε hε ↦ ?_⟩
    classical
    let inst₁ : Fintype {c : G.Coloring ℕ // c.RespectsList L} :=
      Fintype.ofInjective (fun c (v : U) ↦ (⟨c.1 v, c.2 v⟩ : ↥(L v)))
        fun _ _ heq ↦ Subtype.ext (DFunLike.ext _ _ fun v ↦ congrArg Subtype.val (congrFun heq v))
    have h' := @h U _ G _ L inst₁ hconn (isPlusList_iff.mpr hplus) ε hε
    rwa [← mixingTime_fintype_congr inst₁ _ _ _ ε]

/-- Direct bridge from `SimpleGraph.ListColoringRapidMixingConjecture` to `IsPlusList G L 2`. -/
theorem mixingTime_le_of_listColoringRapidMixingConjecture
    (hconj : SimpleGraph.ListColoringRapidMixingConjecture) :
    ∃ C k : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
      (L : U → Finset ℕ) [Fintype {c : G.Coloring ℕ // c.RespectsList L}],
      G.Connected → IsPlusList G L 2 → ∀ ε : ℝ, 0 < ε →
        (G.listGlauberMatrix L).mixingTime
          (fun _ ↦ (1 : ℝ) / (Nat.card {c : G.Coloring ℕ // c.RespectsList L} : ℝ)) ε ≤
          C * (Fintype.card U ^ k + 1) * (Nat.ceil (Real.log (1 / ε)) + 1) :=
  listColoringRapidMixingConjecture_iff_isPlusList.mp hconj

/-- Equivalence between `SimpleGraph.KeyLemmaLinearDiamConjecture` and its formulation on
`Papers.arxiv_2505_08020.listRecoloringGraph` (**Conjecture `conj:diameter` (a)**,
line 1496). -/
theorem keyLemmaLinearDiamConjecture_iff_listRecoloringGraph :
    SimpleGraph.KeyLemmaLinearDiamConjecture ↔
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
        IsPlusList G L 1 → (∃ w : U, IsPlusListAt G L 2 w) →
        (listRecoloringGraph G L).Connected ∧
          (listRecoloringGraph G L).diam ≤ C * Fintype.card U := by
  simp only [SimpleGraph.keyLemmaLinearDiamConjecture_iff, isPlusList_iff, isPlusListAt_iff,
    listRecoloringGraph_connected_iff, listRecoloringGraph_diam_eq]

/-- Direct bridge from `SimpleGraph.KeyLemmaLinearDiamConjecture` to
`Papers.arxiv_2505_08020.listRecoloringGraph`. -/
theorem keyLemma_linearDiam_of_conjecture (hconj : SimpleGraph.KeyLemmaLinearDiamConjecture) :
    ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
      (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
      IsPlusList G L 1 → (∃ w : U, IsPlusListAt G L 2 w) →
      (listRecoloringGraph G L).Connected ∧ (listRecoloringGraph G L).diam ≤ C * Fintype.card U :=
  keyLemmaLinearDiamConjecture_iff_listRecoloringGraph.mp hconj

/-- Equivalence between `SimpleGraph.UnfrozenLinearDiamConjecture` and its formulation on
`Papers.arxiv_2505_08020.unfrozenListRecoloringGraph` (**Conjecture `conj:diameter` (b)**,
line 1497). -/
theorem unfrozenLinearDiamConjecture_iff_unfrozenListRecoloringGraph :
    SimpleGraph.UnfrozenLinearDiamConjecture ↔
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) → IsPlusList G L 1 →
        (unfrozenListRecoloringGraph G L).Preconnected ∧
          (unfrozenListRecoloringGraph G L).diam ≤ C * Fintype.card U := by
  simp only [SimpleGraph.unfrozenLinearDiamConjecture_iff, isPlusList_iff,
    unfrozenListRecoloringGraph_preconnected_iff, unfrozenListRecoloringGraph_diam_eq]

/-- Direct bridge from `SimpleGraph.UnfrozenLinearDiamConjecture` to
`Papers.arxiv_2505_08020.unfrozenListRecoloringGraph`. -/
theorem unfrozen_linearDiam_of_conjecture (hconj : SimpleGraph.UnfrozenLinearDiamConjecture) :
    ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
      (L : U → Finset ℕ), G.Connected → (∀ v : U, 3 ≤ G.degree v) → IsPlusList G L 1 →
      (unfrozenListRecoloringGraph G L).Preconnected ∧
        (unfrozenListRecoloringGraph G L).diam ≤ C * Fintype.card U :=
  unfrozenLinearDiamConjecture_iff_unfrozenListRecoloringGraph.mp hconj

/-- Equivalence between `SimpleGraph.BoundedDegTwoLinearDiamConjecture` and its formulation on
`Papers.arxiv_2505_08020.unfrozenListRecoloringGraph` (**Conjecture `conj:diameter` (c)**,
lines 1498-1499). -/
theorem boundedDegTwoLinearDiamConjecture_iff_unfrozenListRecoloringGraph :
    SimpleGraph.BoundedDegTwoLinearDiamConjecture ↔
      ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (L : U → Finset ℕ) (t : ℕ), G.Connected → (∃ v : U, 3 ≤ G.degree v) →
        IsPlusList G L 1 →
        (∀ u w : U, ∀ p : G.Walk u w, p.IsPath →
          (∀ z ∈ p.support, G.degree z = 2) → p.length ≤ t) →
        (unfrozenListRecoloringGraph G L).Preconnected ∧
          (unfrozenListRecoloringGraph G L).diam ≤ C * (t + 1) * Fintype.card U := by
  simp only [SimpleGraph.boundedDegTwoLinearDiamConjecture_iff, isPlusList_iff,
    unfrozenListRecoloringGraph_preconnected_iff, unfrozenListRecoloringGraph_diam_eq]

/-- Direct bridge from `SimpleGraph.BoundedDegTwoLinearDiamConjecture` to
`Papers.arxiv_2505_08020.unfrozenListRecoloringGraph`. -/
theorem boundedDegTwo_linearDiam_of_conjecture
    (hconj : SimpleGraph.BoundedDegTwoLinearDiamConjecture) :
    ∃ C : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
      (L : U → Finset ℕ) (t : ℕ), G.Connected → (∃ v : U, 3 ≤ G.degree v) →
      IsPlusList G L 1 →
      (∀ u w : U, ∀ p : G.Walk u w, p.IsPath →
        (∀ z ∈ p.support, G.degree z = 2) → p.length ≤ t) →
      (unfrozenListRecoloringGraph G L).Preconnected ∧
        (unfrozenListRecoloringGraph G L).diam ≤ C * (t + 1) * Fintype.card U :=
  boundedDegTwoLinearDiamConjecture_iff_unfrozenListRecoloringGraph.mp hconj

/-- A correspondence cover `C` of `K_n` with `n`-element fibers is *bad* (**Question
`corr-open-probs` (a)**, lines 1593-1603, 1666) if `C.unfrozenRecoloringGraph` is not
preconnected. -/
@[expose] def IsBadCliqueCover (n : ℕ) (C : (⊤ : SimpleGraph (Fin n)).DPCover (fun _ ↦ n)) :
    Prop := ¬ C.unfrozenRecoloringGraph.Preconnected

lemma isBadCliqueCover_def (n : ℕ) (C : (⊤ : SimpleGraph (Fin n)).DPCover (fun _ ↦ n)) :
    IsBadCliqueCover n C = ¬ C.unfrozenRecoloringGraph.Preconnected := rfl

@[simp, grind =] theorem isBadCliqueCover_iff {n : ℕ}
    {C : (⊤ : SimpleGraph (Fin n)).DPCover (fun _ ↦ n)} :
    IsBadCliqueCover n C ↔ ¬ C.unfrozenRecoloringGraph.Preconnected := Iff.rfl

/-- A correspondence cover of `K_n` is bad iff its unfrozen reconfiguration graph has at least two
connected components (**Question `corr-open-probs` (a)**). -/
theorem isBadCliqueCover_iff_two_le_card_components (n : ℕ)
    (C : (⊤ : SimpleGraph (Fin n)).DPCover (fun _ ↦ n)) :
    IsBadCliqueCover n C ↔ 2 ≤ Nat.card C.unfrozenRecoloringGraph.ConnectedComponent := by
  classical
  have hsurj : Function.Surjective C.unfrozenRecoloringGraph.connectedComponentMk :=
    fun comp ↦ ConnectedComponent.ind (fun x ↦ ⟨x, rfl⟩) comp
  have hfin : Finite C.unfrozenRecoloringGraph.ConnectedComponent :=
    Finite.of_surjective C.unfrozenRecoloringGraph.connectedComponentMk hsurj
  constructor
  · intro hnot
    change ¬ C.unfrozenRecoloringGraph.Preconnected at hnot
    rw [SimpleGraph.Preconnected] at hnot; push Not at hnot
    obtain ⟨x, y, hxy⟩ := hnot
    have hne : C.unfrozenRecoloringGraph.connectedComponentMk x ≠
        C.unfrozenRecoloringGraph.connectedComponentMk y :=
      fun h ↦ hxy (ConnectedComponent.eq.mp h)
    have hle := Finset.card_le_card (Finset.subset_univ
      ({C.unfrozenRecoloringGraph.connectedComponentMk x,
        C.unfrozenRecoloringGraph.connectedComponentMk y} :
        Finset C.unfrozenRecoloringGraph.ConnectedComponent))
    rw [Finset.card_pair hne, Finset.card_univ] at hle
    simpa [Nat.card_eq_fintype_card] using hle
  · intro h2 hpre
    change C.unfrozenRecoloringGraph.Preconnected at hpre
    by_cases hne : Nonempty {c : C.Coloring // ¬ C.recoloringGraph.IsIsolated c}
    · have hnonempty : Nonempty C.unfrozenRecoloringGraph.ConnectedComponent :=
        ⟨C.unfrozenRecoloringGraph.connectedComponentMk hne.some⟩
      have hsub : Subsingleton C.unfrozenRecoloringGraph.ConnectedComponent :=
        ⟨fun a b ↦ by
          induction a using ConnectedComponent.ind with
          | h x =>
            induction b using ConnectedComponent.ind with
            | h y => exact ConnectedComponent.eq.mpr (hpre x y)⟩
      have h1 : Nat.card C.unfrozenRecoloringGraph.ConnectedComponent = 1 := Nat.card_unique
      omega
    · have hemp : IsEmpty C.unfrozenRecoloringGraph.ConnectedComponent :=
        ⟨fun comp ↦ ConnectedComponent.ind (fun x ↦ hne ⟨x⟩) comp⟩
      have h0 : Nat.card C.unfrozenRecoloringGraph.ConnectedComponent = 0 :=
        Nat.card_eq_zero.mpr (Or.inl hemp)
      omega

/-- Direct bridge for **Question `corr-open-probs` (b)** (`arXiv:2505.08020`, lines 1673-1674)
from `SimpleGraph.DPKeyLemmaLinearDiamConjecture`. -/
theorem dpKeyLemma_linearDiam_of_conjecture (hconj : SimpleGraph.DPKeyLemmaLinearDiamConjecture) :
    ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
      (g : U → ℕ) (C : G.DPCover g), G.Connected → (∀ v : U, 3 ≤ G.degree v) →
      (∀ v : U, G.degree v + 1 ≤ g v) → (∃ w : U, G.degree w + 2 ≤ g w) →
      C.recoloringGraph.Connected ∧ C.recoloringGraph.diam ≤ K * Fintype.card U :=
  SimpleGraph.dpKeyLemmaLinearDiamConjecture_iff.mp hconj

/-- Non-complete formulation of **Question `corr-open-probs` (c)** (`arXiv:2505.08020`,
lines 1675-1676): asks whether the Main Theorem extends to `(deg(v) + 1)`-fold DP-covers of
connected non-complete graphs `G ≠ ⊤` with `Δ(G) ≥ 3`. -/
@[expose] def CorrMainTheoremExtensionProp : Prop :=
  ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (g : U → ℕ) (C : G.DPCover g), G.Connected → G ≠ ⊤ →
    (∃ v : U, 3 ≤ G.degree v) → (∀ v : U, G.degree v + 1 ≤ g v) →
    C.unfrozenRecoloringGraph.Preconnected ∧
      C.unfrozenRecoloringGraph.diam ≤ K * Fintype.card U ^ 2

lemma corrMainTheoremExtensionProp_def :
    CorrMainTheoremExtensionProp =
      ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (g : U → ℕ) (C : G.DPCover g), G.Connected → G ≠ ⊤ →
        (∃ v : U, 3 ≤ G.degree v) → (∀ v : U, G.degree v + 1 ≤ g v) →
        C.unfrozenRecoloringGraph.Preconnected ∧
          C.unfrozenRecoloringGraph.diam ≤ K * Fintype.card U ^ 2 := rfl

@[simp, grind =] theorem corrMainTheoremExtensionProp_iff :
    CorrMainTheoremExtensionProp ↔
      ∃ K : ℕ, ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (g : U → ℕ) (C : G.DPCover g), G.Connected → G ≠ ⊤ →
        (∃ v : U, 3 ≤ G.degree v) → (∀ v : U, G.degree v + 1 ≤ g v) →
        C.unfrozenRecoloringGraph.Preconnected ∧
          C.unfrozenRecoloringGraph.diam ≤ K * Fintype.card U ^ 2 := Iff.rfl

end ConjectureBridges

end Papers.arxiv_2505_08020
