module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.Order.Filter.Ultrafilter.Cardinality
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Papers.arxiv_2502_09451.NeighborhoodTypes

import Mathlib.Tactic.FinCases

/-!
# Regular Ultrafilters, $\aleph_1$-Incompleteness, and Bounded-Degree Ultrapowers

Formalization of Section 2.3 (regular and $\aleph_1$-incomplete ultrafilters, countable type
realization, ultraproduct cardinality lower bounds, and bounded-degree preservation in ultrapowers)
of Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`):
1. $\kappa$-regular ultrafilters (`IsRegularUltrafilter`), $\aleph_1$-incomplete ultrafilters
   (`IsAlephOneIncomplete`), existence of $\kappa$-regular ultrafilters
   (`exists_isRegularUltrafilter`), countable type realization
   (`IsAlephOneIncomplete.exists_realize_of_countable`), and ultraproduct cardinality lower
   bounds (`IsRegularUltrafilter.card_ultraproduct_ge`).
2. Bounded-degree preservation in ultrapowers (`IsBoundedWith.ultrapowerRel_isBoundedWith`).
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language

/-! ### Regular and $\aleph_1$-Incomplete Ultrafilters -/

section RegularUltrafilters

/-- An ultrafilter `D` on `I` is `κ`-regular if there is a family of `κ`-many sets in `D`
such that every index `i : I` belongs to only finitely many of them. -/
def IsRegularUltrafilter {I : Type*} (D : Ultrafilter I) (κ : Cardinal) : Prop :=
  ∃ F : κ.out → Set I, (∀ α : κ.out, F α ∈ D) ∧ ∀ i : I, {α : κ.out | i ∈ F α}.Finite

/-- An ultrafilter `D` on `I` is $\aleph_1$-incomplete (countably incomplete) if there is a
decreasing sequence `I' : ℕ → Set I` of sets in `D` with empty intersection. -/
def IsAlephOneIncomplete {I : Type*} (D : Ultrafilter I) : Prop :=
  ∃ I' : ℕ → Set I, (∀ n : ℕ, I' (n + 1) ⊆ I' n) ∧ (∀ n : ℕ, I' n ∈ D) ∧
    (⋂ n : ℕ, I' n) = ∅

lemma IsRegularUltrafilter.mono {I : Type*} {D : Ultrafilter I} {κ₁ κ₂ : Cardinal.{u}}
    (hκ : κ₁ ≤ κ₂) (hD : IsRegularUltrafilter D κ₂) : IsRegularUltrafilter D κ₁ := by
  obtain ⟨F, hFD, hFfin⟩ := hD
  have hcard : Cardinal.lift.{u} #(κ₁.out) ≤ Cardinal.lift.{u} #(κ₂.out) := by simpa using hκ
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hcard
  refine ⟨fun α ↦ F (e α), fun α ↦ hFD (e α), fun i ↦ ?_⟩
  exact (hFfin i).preimage e.injective.injOn

/-- Every `κ`-regular ultrafilter with `ℵ₀ ≤ κ` is $\aleph_1$-incomplete. -/
theorem IsRegularUltrafilter.isAlephOneIncomplete {I : Type*} {D : Ultrafilter I} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hD : IsRegularUltrafilter D κ) : IsAlephOneIncomplete D := by
  obtain ⟨F, hFD, hFfin⟩ := hD
  have hcard : Cardinal.lift.{u} #(ℕ) ≤ Cardinal.lift.{0} #(κ.out) := by simpa using hκ
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hcard
  let I' : ℕ → Set I := Nat.rec (F (e 0)) fun n prev ↦ prev ∩ F (e (n + 1))
  refine ⟨I', fun n ↦ Set.inter_subset_left, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hFD (e 0)
    | succ n ih => exact Filter.inter_mem ih (hFD (e (n + 1)))
  · ext i
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hmem : ∀ n : ℕ, i ∈ I' n → i ∈ F (e n) := by
      intro n
      cases n with
      | zero => exact id
      | succ n => exact fun h ↦ h.2
    have hfin_pre : (e ⁻¹' {α : κ.out | i ∈ F α}).Finite := (hFfin i).preimage e.injective.injOn
    by_contra hall
    push Not at hall
    exact Set.infinite_univ (hfin_pre.subset fun n _ ↦ hmem n (hall n))

/-- For every cardinal `κ`, there exists an index type `I` (`Finset κ.out`) and a `κ`-regular
ultrafilter `D` on `I`. -/
theorem exists_isRegularUltrafilter (κ : Cardinal.{u}) :
    ∃ (I : Type u) (D : Ultrafilter I), IsRegularUltrafilter D κ := by
  classical
  let I := Finset κ.out
  let F : κ.out → Set I := fun α ↦ {s : I | α ∈ s}
  have hfip : Ultrafilter.HasFiniteIntersectionProperty (Set.range F) := by
    intro G hG_sub
    choose g hg using fun x : G ↦ hG_sub x.2
    let s₀ : I := Finset.univ.image g
    refine ⟨s₀, Set.mem_iInter₂.mpr fun Y hY ↦ ?_⟩
    have hmem_s₀ : s₀ ∈ F (g ⟨Y, hY⟩) := Finset.mem_image_of_mem g (Finset.mem_univ _)
    rwa [hg ⟨Y, hY⟩] at hmem_s₀
  obtain ⟨D, hD⟩ := hfip.exists_ultrafilter
  exact ⟨I, D, F, fun α ↦ hD (A := F α) ⟨α, rfl⟩, fun s ↦ s.finite_toSet⟩

/-- Every countable finitely satisfiable 1-type over `M` is realized in any ultrapower of `M` over
an $\aleph_1$-incomplete ultrafilter. -/
theorem IsAlephOneIncomplete.exists_realize_of_countable {I : Type*} {D : Ultrafilter I}
    (hD : IsAlephOneIncomplete D) {L : Language} {M : Type*} [L.Structure M] [Nonempty M]
    (p : Set (L.Formula (Fin 1))) (hp_count : p.Countable)
    (hp_fin : ∀ s : Finset (L.Formula (Fin 1)),
      (↑s : Set (L.Formula (Fin 1))) ⊆ p → ∃ m : M, ∀ φ ∈ s, Formula.Realize φ ![m]) :
    ∃ x : Language.Ultrapower D M, ∀ φ ∈ p, Formula.Realize φ ![x] := by
  classical
  rcases p.eq_empty_or_nonempty with rfl | hp_ne
  · exact ⟨Classical.arbitrary _, fun _ h ↦ False.elim h⟩
  obtain ⟨φ, hφ_surj⟩ := hp_count.exists_eq_range hp_ne
  obtain ⟨I', hI'_anti, hI'_mem, hI'_inter⟩ := hD
  have hI'_anti_le : ∀ {a b : ℕ}, a ≤ b → I' b ⊆ I' a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hI'_anti k).trans ih
  have hex_m : ∀ n : ℕ, ∃ m : M, ∀ k ≤ n, Formula.Realize (φ k) ![m] := by
    intro n
    let s : Finset (L.Formula (Fin 1)) := (Finset.range (n + 1)).image φ
    have hs_sub : (↑s : Set (L.Formula (Fin 1))) ⊆ p := by
      rw [hφ_surj]
      intro ψ hψ
      rw [Finset.mem_coe, Finset.mem_image] at hψ
      obtain ⟨k, _, rfl⟩ := hψ
      exact ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := hp_fin s hs_sub
    refine ⟨m, fun k hk ↦ hm (φ k) ?_⟩
    exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  let mOf : ℕ → M := fun n ↦ Classical.choose (hex_m n)
  have hmOf_spec : ∀ (n k : ℕ), k ≤ n → Formula.Realize (φ k) ![mOf n] :=
    fun n k hk ↦ Classical.choose_spec (hex_m n) k hk
  have hex_max : ∀ i : I, i ∈ I' 0 → ∃ n : ℕ, i ∈ I' n ∧ i ∉ I' (n + 1) := by
    intro i hi0
    by_contra hnot
    push Not at hnot
    have hall : ∀ n : ℕ, i ∈ I' n := by
      intro n
      induction n with
      | zero => exact hi0
      | succ n ih => exact hnot n ih
    have hi_inter : i ∈ ⋂ n : ℕ, I' n := Set.mem_iInter.mpr hall
    rw [hI'_inter] at hi_inter
    exact hi_inter
  let a : I → M := fun i ↦
    if h0 : i ∈ I' 0 then mOf (Classical.choose (hex_max i h0)) else Classical.arbitrary M
  refine ⟨(a : Language.Ultrapower D M), fun ψ hψ ↦ ?_⟩
  rw [hφ_surj] at hψ
  obtain ⟨k, rfl⟩ := hψ
  have hev : ∀ᶠ i : I in D, Formula.Realize (φ k) ![a i] := by
    refine Filter.mem_of_superset (f := (D : Filter I)) (hI'_mem k) fun i hik ↦ ?_
    have hi0 : i ∈ I' 0 := hI'_anti_le (Nat.zero_le k) hik
    have hspec := Classical.choose_spec (hex_max i hi0)
    have hkne : k ≤ Classical.choose (hex_max i hi0) := by
      by_contra hlt
      push Not at hlt
      exact hspec.2 (hI'_anti_le hlt hik)
    have hai : a i = mOf (Classical.choose (hex_max i hi0)) := dite_eq_left hi0
    change Formula.Realize (φ k) ![a i]
    rw [hai]
    exact hmOf_spec _ k hkne
  have hvec : (fun _ : Fin 1 ↦ (a : Language.Ultrapower D M)) =
      ![(a : Language.Ultrapower D M)] := by
    ext j; fin_cases j; rfl
  have hcast := (Ultraproduct.realize_formula_cast (φ k) (fun _ : Fin 1 ↦ a)).mpr
    (hev.mono fun i hi ↦ by
      have hveci : (fun _ : Fin 1 ↦ a i) = ![a i] := by ext j; fin_cases j; rfl
      rwa [hveci])
  rwa [hvec] at hcast

/-- In an ultrapower over a `κ`-regular ultrafilter (`ℵ₀ ≤ κ`), any product of infinite sets
`B : I → Set A` has ultraproduct cardinality at least `2 ^ κ`. -/
theorem IsRegularUltrafilter.card_ultraproduct_ge {I : Type u} {A : Type v}
    {D : Ultrafilter I} {κ : Cardinal.{u}}
    (hD : IsRegularUltrafilter D κ) (B : I → Set A) (hB : ∀ i : I, ℵ₀ ≤ #(B i)) :
    Cardinal.lift.{v} ((2 : Cardinal.{u}) ^ κ) ≤
      Cardinal.lift.{u} #({x : Language.Ultrapower D A |
        ∃ b : I → A, (∀ i : I, b i ∈ B i) ∧ (b : Language.Ultrapower D A) = x}) := by
  classical
  obtain ⟨F, hFD, hFfin⟩ := hD
  let S : I → Set κ.out := fun i ↦ {α : κ.out | i ∈ F α}
  have hex_inj : ∀ i : I, ∃ g : (S i → Bool) → B i, Function.Injective g := by
    intro i
    have _ : Finite (S i) := (hFfin i).to_subtype
    have hlt_fin : #(S i → Bool) < (ℵ₀ : Cardinal.{u}) := Cardinal.lt_aleph0_of_finite _
    have hlt : Cardinal.lift.{v} #(S i → Bool) < Cardinal.lift.{u} #(B i) :=
      lt_of_lt_of_le (by simpa using Cardinal.lift_lt.{u, v}.mpr hlt_fin)
        (Cardinal.lift_le.{u}.mpr (hB i))
    obtain ⟨emb⟩ := Cardinal.lift_mk_le'.mp (le_of_lt hlt)
    exact ⟨emb, emb.injective⟩
  let g : ∀ i : I, (S i → Bool) → B i := fun i ↦ Classical.choose (hex_inj i)
  have hg_inj : ∀ i : I, Function.Injective (g i) := fun i ↦ Classical.choose_spec (hex_inj i)
  let Φ : (κ.out → Bool) →
      {x : Language.Ultrapower D A |
        ∃ b : I → A, (∀ i : I, b i ∈ B i) ∧ (b : Language.Ultrapower D A) = x} := fun f ↦
    ⟨((fun i : I ↦ (g i (fun α : S i ↦ f α.1)).1 : I → A) : Language.Ultrapower D A),
      ⟨fun i ↦ (g i (fun α : S i ↦ f α.1)).1, fun i ↦ (g i _).2, rfl⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ hfeq
    by_contra hne
    have hex_α : ∃ α : κ.out, f₁ α ≠ f₂ α := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨α, hα⟩ := hex_α
    have hval : (((fun i : I ↦ (g i (fun β : S i ↦ f₁ β.1)).1 : I → A) :
        Language.Ultrapower D A)) =
        (((fun i : I ↦ (g i (fun β : S i ↦ f₂ β.1)).1 : I → A) :
        Language.Ultrapower D A)) := congrArg Subtype.val hfeq
    have hev : {i : I | (g i (fun β : S i ↦ f₁ β.1)).1 = (g i (fun β : S i ↦ f₂ β.1)).1} ∈ D :=
      Quotient.exact' hval
    obtain ⟨i, hi_eq, hiF⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hev (hFD α))
    have hsub_eq : g i (fun β : S i ↦ f₁ β.1) = g i (fun β : S i ↦ f₂ β.1) := Subtype.ext hi_eq
    have hfun_eq := hg_inj i hsub_eq
    exact hα (congrFun hfun_eq ⟨α, hiF⟩)
  have hcard := Cardinal.lift_mk_le'.mpr ⟨⟨Φ, hΦ_inj⟩⟩
  have hpow : #(κ.out → Bool) = (2 : Cardinal.{u}) ^ κ := by
    simp [Cardinal.mk_out]
  rw [hpow, Cardinal.lift_umax] at hcard
  exact hcard

end RegularUltrafilters

/-! ### Bounded Degrees in Ultrapowers -/

section UltrapowerBalls

/-- If `S` has out-degree and in-degree bounded by `d`, then `ultrapowerRel S D` also has
out-degree and in-degree bounded by `d`. -/
theorem IsBoundedWith.ultrapowerRel_isBoundedWith {A I : Type*} {S : SetRel A A} {d : ℕ}
    (hS : IsBoundedWith S d) (D : Ultrafilter I) :
    IsBoundedWith (ultrapowerRel S D) d := by
  classical
  intro x
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  let x₀ : Language.Ultrapower D A := (a : Language.Ultrapower D A)
  have hpred : ((ultrapowerRel S D).pred {x₀}).Finite ∧
      ((ultrapowerRel S D).pred {x₀}).ncard ≤ d := by
    by_contra hinf
    have hex_sub : ∃ t : Finset (Language.Ultrapower D A),
        (↑t : Set (Language.Ultrapower D A)) ⊆ (ultrapowerRel S D).pred {x₀} ∧
        t.card = d + 1 := by
      by_cases hfin : ((ultrapowerRel S D).pred {x₀}).Finite
      · have hgt : d < ((ultrapowerRel S D).pred {x₀}).ncard :=
          Nat.lt_of_not_ge fun hle ↦ hinf ⟨hfin, hle⟩
        obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_card_eq hgt
        have hTfin : T.Finite := hfin.subset hTsub
        refine ⟨hTfin.toFinset, ?_, ?_⟩
        · simpa using hTsub
        · rw [Set.ncard_eq_toFinset_card T hTfin] at hTcard
          exact hTcard
      · have hinf' : ((ultrapowerRel S D).pred {x₀}).Infinite := hfin
        exact hinf'.exists_subset_card_eq (d + 1)
    obtain ⟨t, ht_sub, ht_card⟩ := hex_sub
    have ht_card' : Fintype.card t = d + 1 := (Fintype.card_coe t).trans ht_card
    let e : Fin (d + 1) ≃ t := (Fintype.equivFinOfCardEq ht_card').symm
    choose rep hrep using fun k : Fin (d + 1) ↦ Quotient.exists_rep (e k).1
    have hrep' : ∀ k : Fin (d + 1), (rep k : Language.Ultrapower D A) = (e k).1 := hrep
    have hedge : ∀ k : Fin (d + 1), {i : I | (rep k i, a i) ∈ S} ∈ D := by
      intro k
      obtain ⟨y, hy, hrel⟩ := ht_sub (e k).2
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact (mem_ultrapowerRel_iff S D (rep k) a).mp (by rw [hrep' k]; exact hrel)
    have hne : ∀ (k₁ k₂ : Fin (d + 1)), k₁ ≠ k₂ → {i : I | rep k₁ i ≠ rep k₂ i} ∈ D := by
      intro k₁ k₂ hne_k
      by_contra hnot
      have heq_mem : {i : I | rep k₁ i = rep k₂ i} ∈ D := by
        simpa [Set.compl_ofPred] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have hq : (rep k₁ : Language.Ultrapower D A) = (rep k₂ : Language.Ultrapower D A) :=
        Quotient.sound' heq_mem
      rw [hrep' k₁, hrep' k₂] at hq
      exact hne_k (e.injective (Subtype.ext hq))
    have hall : (⋂ k : Fin (d + 1), {i : I | (rep k i, a i) ∈ S}) ∩
        (⋂ p : {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2},
          {i : I | rep p.1.1 i ≠ rep p.1.2 i}) ∈ D :=
      Filter.inter_mem (Filter.iInter_mem.2 hedge)
        (Filter.iInter_mem.2 fun p ↦ hne p.1.1 p.1.2 p.2)
    obtain ⟨i, hi_edge, hi_ne⟩ := Ultrafilter.nonempty_of_mem hall
    let vals : Finset A := Finset.univ.image fun k : Fin (d + 1) ↦ rep k i
    have hvals_card : vals.card = d + 1 := by
      rw [Finset.card_image_of_injective _ fun k₁ k₂ hk ↦ ?_, Finset.card_fin]
      by_contra hne_k
      exact (Set.mem_iInter.1 hi_ne ⟨(k₁, k₂), hne_k⟩) hk
    have hvals_sub : (↑vals : Set A) ⊆ S.pred {a i} := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨k, _, rfl⟩ := hy
      exact ⟨a i, rfl, Set.mem_iInter.1 hi_edge k⟩
    have hle := Set.ncard_le_ncard hvals_sub (hS (a i)).1
    rw [Set.ncard_coe_finset, hvals_card] at hle
    have := (hS (a i)).2.1
    omega
  have hsucc : ((ultrapowerRel S D).succ x₀).Finite ∧
      ((ultrapowerRel S D).succ x₀).ncard ≤ d := by
    by_contra hinf
    have hex_sub : ∃ t : Finset (Language.Ultrapower D A),
        (↑t : Set (Language.Ultrapower D A)) ⊆ (ultrapowerRel S D).succ x₀ ∧
        t.card = d + 1 := by
      by_cases hfin : ((ultrapowerRel S D).succ x₀).Finite
      · have hgt : d < ((ultrapowerRel S D).succ x₀).ncard :=
          Nat.lt_of_not_ge fun hle ↦ hinf ⟨hfin, hle⟩
        obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_card_eq hgt
        have hTfin : T.Finite := hfin.subset hTsub
        refine ⟨hTfin.toFinset, ?_, ?_⟩
        · simpa using hTsub
        · rw [Set.ncard_eq_toFinset_card T hTfin] at hTcard
          exact hTcard
      · have hinf' : ((ultrapowerRel S D).succ x₀).Infinite := hfin
        exact hinf'.exists_subset_card_eq (d + 1)
    obtain ⟨t, ht_sub, ht_card⟩ := hex_sub
    have ht_card' : Fintype.card t = d + 1 := (Fintype.card_coe t).trans ht_card
    let e : Fin (d + 1) ≃ t := (Fintype.equivFinOfCardEq ht_card').symm
    choose rep hrep using fun k : Fin (d + 1) ↦ Quotient.exists_rep (e k).1
    have hrep' : ∀ k : Fin (d + 1), (rep k : Language.Ultrapower D A) = (e k).1 := hrep
    have hedge : ∀ k : Fin (d + 1), {i : I | (a i, rep k i) ∈ S} ∈ D := by
      intro k
      have hk := ht_sub (e k).2
      change (x₀, (e k).1) ∈ ultrapowerRel S D at hk
      exact (mem_ultrapowerRel_iff S D a (rep k)).mp (by rw [hrep' k]; exact hk)
    have hne : ∀ (k₁ k₂ : Fin (d + 1)), k₁ ≠ k₂ → {i : I | rep k₁ i ≠ rep k₂ i} ∈ D := by
      intro k₁ k₂ hne_k
      by_contra hnot
      have heq_mem : {i : I | rep k₁ i = rep k₂ i} ∈ D := by
        simpa [Set.compl_ofPred] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have hq : (rep k₁ : Language.Ultrapower D A) = (rep k₂ : Language.Ultrapower D A) :=
        Quotient.sound' heq_mem
      rw [hrep' k₁, hrep' k₂] at hq
      exact hne_k (e.injective (Subtype.ext hq))
    have hall : (⋂ k : Fin (d + 1), {i : I | (a i, rep k i) ∈ S}) ∩
        (⋂ p : {p : Fin (d + 1) × Fin (d + 1) // p.1 ≠ p.2},
          {i : I | rep p.1.1 i ≠ rep p.1.2 i}) ∈ D :=
      Filter.inter_mem (Filter.iInter_mem.2 hedge)
        (Filter.iInter_mem.2 fun p ↦ hne p.1.1 p.1.2 p.2)
    obtain ⟨i, hi_edge, hi_ne⟩ := Ultrafilter.nonempty_of_mem hall
    let vals : Finset A := Finset.univ.image fun k : Fin (d + 1) ↦ rep k i
    have hvals_card : vals.card = d + 1 := by
      rw [Finset.card_image_of_injective _ fun k₁ k₂ hk ↦ ?_, Finset.card_fin]
      by_contra hne_k
      exact (Set.mem_iInter.1 hi_ne ⟨(k₁, k₂), hne_k⟩) hk
    have hvals_sub : (↑vals : Set A) ⊆ S.succ (a i) := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨k, _, rfl⟩ := hy
      exact Set.mem_iInter.1 hi_edge k
    have hle := Set.ncard_le_ncard hvals_sub (hS (a i)).2.2.1
    rw [Set.ncard_coe_finset, hvals_card] at hle
    have := (hS (a i)).2.2.2
    omega
  exact ⟨hpred.1, hpred.2, hsucc.1, hsucc.2⟩

end UltrapowerBalls

end Papers.arxiv_2502_09451
