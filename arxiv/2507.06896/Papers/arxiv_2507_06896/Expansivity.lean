module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
import Papers.arxiv_2507_06896.ExpansivityRecurrence

/-!
# Expansivity Implies Sensitivity for 1D NUCA

This module formalizes Theorem 7 of Section 6 ("Expansivity") of
`samplepaper.tex` (`arXiv:2507.06896`) strictly under standard
Lean axioms (building on `Papers.arxiv_2507_06896.ExpansivityMeasure`):

* `Papers.arxiv_2507_06896.isSensitive_of_isPositivelyExpansive`,
  `Papers.arxiv_2507_06896.isSensitive_of_isExpansive`, and
  `Papers.arxiv_2507_06896.isSensitive_of_isExpansive_or_isPositivelyExpansive`: every
  positively expansive or expansive 1D NUCA over a nontrivial finite alphabet is sensitive.

## Implementation notes

The sensitivity theorems assume a nontrivial state alphabet (`[Nontrivial S]`), matching
standard Cantor-space cellular-automaton conventions (`|Σ| ≥ 2`).

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 6,
Theorem 7).
-/

public section

namespace Papers.arxiv_2507_06896

open Topology

/-! ### Theorem 7: Positively expansive and expansive NUCA are sensitive -/

private lemma exists_cylinder_subset_of_isOpen {S : Type*} [TopologicalSpace S]
    {U : Set (ℤ → S)} (hU : IsOpen U) {c : ℤ → S} (hc : c ∈ U) :
    ∃ D : Finset ℤ, cylinder c D ⊆ U := by
  obtain ⟨D, t, ht, hsub⟩ := (isOpen_pi_iff.mp hU) c hc
  refine ⟨D, fun e he ↦ hsub fun i hi ↦ ?_⟩
  rw [he i (Finset.mem_coe.mp hi)]
  exact (ht i hi).2

private lemma exists_ne_in_cylinder {S : Type*} [Nontrivial S] (c : ℤ → S) (D : Finset ℤ) :
    ∃ e ∈ cylinder c D, e ≠ c := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset D
  obtain ⟨a, ha⟩ := exists_ne (c z)
  refine ⟨Function.update c z a, ?_, ?_⟩
  · intro x hx
    exact Function.update_of_ne (ne_of_mem_of_not_mem hx hz) a c
  · intro h
    exact ha (by simpa using congrFun h z)

/-- Every positively expansive 1D NUCA over a nontrivial alphabet is sensitive. -/
theorem isSensitive_of_isPositivelyExpansive {S : Type*} [Nontrivial S]
    {θ : ℤ → GradedLocalRule S} (hpos : IsPositivelyExpansive θ) :
    IsSensitive θ := by
  obtain ⟨E, hE⟩ := hpos
  refine ⟨E, fun c D ↦ ?_⟩
  obtain ⟨e, heDE, hene⟩ := exists_ne_in_cylinder c (D ∪ E)
  have heD : e ∈ cylinder c D := fun x hx ↦ heDE x (Finset.mem_union_left E hx)
  have heE : e ∈ cylinder c E := fun x hx ↦ heDE x (Finset.mem_union_right D hx)
  obtain ⟨n, hsep⟩ := hE c e hene.symm
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun hn0 ↦ ?_
    rw [hn0] at hsep
    exact hsep heE
  exact ⟨e, heD, n, hn, hsep⟩

private def prodRule {S : Type*} (f : GradedLocalRule S) : GradedLocalRule (S × S) where
  radius := f.radius
  rule w := (f.rule (fun k ↦ (w k).1), f.rule (fun k ↦ (w k).2))

private lemma globalTransition_prodRule {S : Type*} (θ : ℤ → GradedLocalRule S)
    (e : ℤ → S × S) (y : ℤ) :
    globalTransition (fun x ↦ prodRule (θ x)) e y =
      (globalTransition θ (fun z ↦ (e z).1) y, globalTransition θ (fun z ↦ (e z).2) y) := rfl

private lemma globalTransition_prodRule_iterate {S : Type*} (θ : ℤ → GradedLocalRule S)
    (n : ℕ) (e : ℤ → S × S) (y : ℤ) :
    (globalTransition (fun x ↦ prodRule (θ x)))^[n] e y =
      ((globalTransition θ)^[n] (fun z ↦ (e z).1) y,
        (globalTransition θ)^[n] (fun z ↦ (e z).2) y) := by
  induction n generalizing e y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      globalTransition_prodRule]
    have h1 : (fun z ↦ ((globalTransition (fun x ↦ prodRule (θ x)))^[n] e z).1) =
        (globalTransition θ)^[n] (fun z ↦ (e z).1) := funext fun z ↦ by rw [ih]
    have h2 : (fun z ↦ ((globalTransition (fun x ↦ prodRule (θ x)))^[n] e z).2) =
        (globalTransition θ)^[n] (fun z ↦ (e z).2) := funext fun z ↦ by rw [ih]
    rw [h1, h2]

private lemma isTemporallyRecurrent_exists_gt {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {θ : ℤ → GradedLocalRule S} {c : ℤ → S} (hrec : IsTemporallyRecurrent θ c)
    (D : Finset ℤ) (N : ℕ) :
    ∃ t : ℕ, N < t ∧ (globalTransition θ)^[t] c ∈ cylinder c D := by
  induction N with
  | zero => exact hrec D
  | succ N ih =>
    obtain ⟨t₁, ht₁, hmem₁⟩ := ih
    let U : Set (ℤ → S) := ((globalTransition θ)^[t₁]) ⁻¹' cylinder c D
    have hUopen : IsOpen U :=
      (isOpen_cylinder c D).preimage ((continuous_globalTransition θ).iterate t₁)
    obtain ⟨D', hD'sub⟩ := exists_cylinder_subset_of_isOpen hUopen hmem₁
    obtain ⟨t₂, ht₂, hmem₂⟩ := hrec D'
    refine ⟨t₁ + t₂, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    exact hD'sub hmem₂

/-- Every expansive 1D NUCA over a nontrivial finite alphabet and finite rule set is sensitive. -/
theorem isSensitive_of_isExpansive {S : Type*} [Finite S] [Nontrivial S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hexp : IsExpansive θ) :
    IsSensitive θ := by
  classical
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  have _ : CompactSpace S := Finite.compactSpace
  obtain ⟨hbij, E, hsep⟩ := hexp
  let H : Equiv.Perm (ℤ → S) := Equiv.ofBijective (globalTransition θ) hbij
  let Hhomeo : (ℤ → S) ≃ₜ (ℤ → S) :=
    (continuous_globalTransition θ).homeoOfEquivCompactToT2 (f := H)
  have hH_nat_cont : ∀ m : ℕ, Continuous (⇑(H ^ m)) := by
    intro m
    induction m with
    | zero => simpa using continuous_id
    | succ m ih =>
      rw [pow_succ, Equiv.Perm.coe_mul]
      exact ih.comp Hhomeo.continuous
  have hH_inv_nat_cont : ∀ m : ℕ, Continuous (⇑(H⁻¹ ^ m)) := by
    intro m
    induction m with
    | zero => simpa using continuous_id
    | succ m ih =>
      rw [pow_succ, Equiv.Perm.coe_mul]
      exact ih.comp Hhomeo.continuous_symm
  have hH_zpow_cont : ∀ n : ℤ, Continuous (⇑(H ^ n)) := fun n ↦ by
    cases n with
    | ofNat m => simpa using hH_nat_cont m
    | negSucc m =>
      rw [zpow_negSucc, ← inv_pow]
      exact hH_inv_nat_cont (m + 1)
  have hH_nat : ∀ (m : ℕ) (u : ℤ → S), (H ^ (m : ℤ)) u = (globalTransition θ)^[m] u := by
    intro m u
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
      rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply]
      have h1 := ih (H u)
      rw [zpow_natCast] at h1
      rw [h1]
      rfl
  refine ⟨E, fun c₁ D ↦ ?_⟩
  obtain ⟨c₂, hc₂D, hc₂ne⟩ := exists_ne_in_cylinder c₁ D
  obtain ⟨n, hnsep⟩ := hsep c₁ c₂ hc₂ne.symm
  have hex_x : ∃ x ∈ E, (H ^ n) c₁ x ≠ (H ^ n) c₂ x := by
    by_contra! hall
    exact hnsep (fun x hx ↦ (hall x hx).symm)
  obtain ⟨x, hxE, hne_x⟩ := hex_x
  rcases lt_or_ge 0 n with hn_pos | hn_nonpos
  · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hn_pos.le
    have hm_pos : 0 < m := by omega
    rw [hm_eq, hH_nat, hH_nat] at hne_x
    exact ⟨c₂, hc₂D, m, hm_pos, fun hmem ↦ hne_x (hmem x hxE).symm⟩
  · let k : ℕ := (-n).toNat
    have hn_eq : n = -(k : ℤ) := by omega
    let U₁ : Set (ℤ → S) :=
      cylinder c₁ D ∩ (⇑(H ^ n)) ⁻¹' ((fun u : ℤ → S ↦ u x) ⁻¹' {(H ^ n) c₁ x})
    let U₂ : Set (ℤ → S) :=
      cylinder c₁ D ∩ (⇑(H ^ n)) ⁻¹' ((fun u : ℤ → S ↦ u x) ⁻¹' {(H ^ n) c₂ x})
    have hU₁_open : IsOpen U₁ :=
      (isOpen_cylinder c₁ D).inter
        (((isOpen_discrete _).preimage (continuous_apply x)).preimage (hH_zpow_cont n))
    have hU₂_open : IsOpen U₂ :=
      (isOpen_cylinder c₁ D).inter
        (((isOpen_discrete _).preimage (continuous_apply x)).preimage (hH_zpow_cont n))
    have hc₁U₁ : c₁ ∈ U₁ := ⟨self_mem_cylinder c₁ D, rfl⟩
    have hc₂U₂ : c₂ ∈ U₂ := ⟨hc₂D, rfl⟩
    obtain ⟨D₁, hD₁⟩ := exists_cylinder_subset_of_isOpen hU₁_open hc₁U₁
    obtain ⟨D₂, hD₂⟩ := exists_cylinder_subset_of_isOpen hU₂_open hc₂U₂
    let D₀ : Finset ℤ := D₁ ∪ D₂
    let c₀ : ℤ → S × S := fun y ↦ (c₁ y, c₂ y)
    let φ : ℤ → GradedLocalRule (S × S) := fun y ↦ prodRule (θ y)
    let ℛprod : RuleSet (S × S) := ℛ.image prodRule
    have hφ_mem : ∀ y : ℤ, φ y ∈ ℛprod := fun y ↦ Finset.mem_image_of_mem _ (hθ y)
    have hφ_bij : Function.Bijective (globalTransition φ) := by
      constructor
      · intro a b hab
        have h1 : globalTransition θ (fun z ↦ (a z).1) = globalTransition θ (fun z ↦ (b z).1) :=
          funext fun y ↦ congrArg Prod.fst (congrFun hab y)
        have h2 : globalTransition θ (fun z ↦ (a z).2) = globalTransition θ (fun z ↦ (b z).2) :=
          funext fun y ↦ congrArg Prod.snd (congrFun hab y)
        have ha1 := hbij.1 h1
        have ha2 := hbij.1 h2
        funext y
        exact Prod.ext (congrFun ha1 y) (congrFun ha2 y)
      · intro b
        obtain ⟨a₁, ha₁⟩ := hbij.2 (fun y ↦ (b y).1)
        obtain ⟨a₂, ha₂⟩ := hbij.2 (fun y ↦ (b y).2)
        refine ⟨fun y ↦ (a₁ y, a₂ y), funext fun y ↦ ?_⟩
        exact Prod.ext (congrFun ha₁ y) (congrFun ha₂ y)
    obtain ⟨e, he_cyl, he_rec⟩ := poincare ℛprod φ hφ_mem hφ_bij c₀ D₀
    obtain ⟨t, ht_gt, ht_mem⟩ := isTemporallyRecurrent_exists_gt he_rec D₀ k
    let m : ℕ := t - k
    have hm_pos : 0 < m := Nat.sub_pos_of_lt ht_gt
    have hm_eq_z : (m : ℤ) = n + (t : ℤ) := by omega
    let e₁ : ℤ → S := fun y ↦ (e y).1
    let e₂ : ℤ → S := fun y ↦ (e y).2
    have he₁D : e₁ ∈ cylinder c₁ D := (hD₁ fun y hy ↦
      congrArg Prod.fst (he_cyl y (Finset.mem_union_left _ hy))).1
    have he₂D : e₂ ∈ cylinder c₁ D := (hD₂ fun y hy ↦
      congrArg Prod.snd (he_cyl y (Finset.mem_union_right _ hy))).1
    have ht_cyl₀ : (globalTransition φ)^[t] e ∈ cylinder c₀ D₀ := fun y hy ↦
      (ht_mem y hy).trans (he_cyl y hy)
    have ht_e₁ : (globalTransition θ)^[t] e₁ ∈ cylinder c₁ D₁ := fun y hy ↦ by
      have h1 := congrArg Prod.fst (ht_cyl₀ y (Finset.mem_union_left _ hy))
      rwa [globalTransition_prodRule_iterate] at h1
    have ht_e₂ : (globalTransition θ)^[t] e₂ ∈ cylinder c₂ D₂ := fun y hy ↦ by
      have h2 := congrArg Prod.snd (ht_cyl₀ y (Finset.mem_union_right _ hy))
      rwa [globalTransition_prodRule_iterate] at h2
    have hval₁ : (H ^ n) ((globalTransition θ)^[t] e₁) x = (H ^ n) c₁ x :=
      (hD₁ ht_e₁).2
    have hval₂ : (H ^ n) ((globalTransition θ)^[t] e₂) x = (H ^ n) c₂ x :=
      (hD₂ ht_e₂).2
    have hm_e₁ : (globalTransition θ)^[m] e₁ x = (H ^ n) c₁ x := by
      rw [← hH_nat, hm_eq_z, zpow_add, Equiv.Perm.mul_apply, hH_nat]
      exact hval₁
    have hm_e₂ : (globalTransition θ)^[m] e₂ x = (H ^ n) c₂ x := by
      rw [← hH_nat, hm_eq_z, zpow_add, Equiv.Perm.mul_apply, hH_nat]
      exact hval₂
    by_cases hdiff₁ : (globalTransition θ)^[m] e₁ x = (globalTransition θ)^[m] c₁ x
    · refine ⟨e₂, he₂D, m, hm_pos, fun hmem ↦ ?_⟩
      have hdiff₂ := hmem x hxE
      rw [hm_e₂, ← hdiff₁, hm_e₁] at hdiff₂
      exact hne_x hdiff₂.symm
    · exact ⟨e₁, he₁D, m, hm_pos, fun hmem ↦ hdiff₁ (hmem x hxE)⟩

/-- Every expansive or positively expansive 1D NUCA over a nontrivial finite alphabet and finite
rule set is sensitive. -/
theorem isSensitive_of_isExpansive_or_isPositivelyExpansive {S : Type*}
    [Finite S] [Nontrivial S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (h : IsExpansive θ ∨ IsPositivelyExpansive θ) :
    IsSensitive θ :=
  h.elim (isSensitive_of_isExpansive ℛ θ hθ) isSensitive_of_isPositivelyExpansive

end Papers.arxiv_2507_06896
