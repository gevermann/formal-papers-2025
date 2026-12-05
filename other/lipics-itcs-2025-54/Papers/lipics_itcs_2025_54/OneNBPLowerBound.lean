module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.OneNBPReductions
import CslibFrontier.Foundations.Data.List.Filter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-!
# Unconditional `1-NBP` Lower Bounds for Total `𝒞-MCSP` (Corollaries 4 & 27)

This module completes the unconditional read-once nondeterministic branching program (`1-NBP`,
`Cslib.BranchingPrograms.NBP.IsReadOnce`) lower bounds for total branching-program minimization
problems from Section 1.2.2 and Section 6 (`Corollary 4` and `Corollary 27`) of
`lipics-itcs-2025-54`:

* `bpis_oneNBP_lower_bound` (`[6, Theorem 3]`): unconditionally, any `1-NBP` deciding `(n × n)`-BPIS
  (`n ≥ 3`) satisfies `(n / 2)! ≤ 2 * min nNodes P.size`.
* **Corollaries 27 & 4** (`corollary27_collapsesToOaBP_oneNBP`,
  `corollary27_collapsesToOaBP_oneNBP_exp`, `corollary4_mbpsp_oneNBP`, `corollary4_obdd_oneNBP`,
  `corollary4_readK_oneNBP`): unconditionally, any `1-NBP` computing `MBPSP`, `OBDD-MCSP`, or
  `(k-BP)-MCSP` (`1 ≤ k`) on truth tables of length `N = 2^m` (`m = 6 * n`, `n ≥ 3`) satisfies
  `(n / 2)! ≤ 2 * min nNodes (2 * P.size)`, hence size at least
  `2^{\Omega(m \log m)} = N^{\Omega(\log \log N)}`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Complexity Cslib.PartialMCSP
open scoped Nat

public section

/-! ### `[6, Theorem 3]`: Unconditional `1-NBP` Lower Bound for `(n × n)`-BPIS -/

/-- Conflict set `S(π₁, π₂) = {(j, π₁ j, j', π₂ j') | j, j' : Fin n}` of pairs avoided by
`(π₁, π₂)`. -/
private def permEdgeSet {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : Finset (BPISEdge n) :=
  Finset.univ.filter fun e => π₁ e.1.1 = e.1.2 ∧ π₂ e.2.1 = e.2.2

private theorem card_permEdgeSet {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    (permEdgeSet π₁ π₂).card = n * n := by
  have heq : permEdgeSet π₁ π₂ =
      Finset.univ.image (fun p : Fin n × Fin n => ((p.1, π₁ p.1), (p.2, π₂ p.2))) := by
    ext ⟨⟨j, k⟩, ⟨j', k'⟩⟩
    simp only [permEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨j, j', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨a, b, ⟨rfl, hk⟩, ⟨rfl, hk'⟩⟩; exact ⟨hk, hk'⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2.1

/-- Characteristic edge-set `E_{π₁, π₂}` containing every edge outside `permEdgeSet π₁ π₂`. -/
private def permGraphFn {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (e : BPISEdge n) : Bool :=
  !decide (π₁ e.1.1 = e.1.2 ∧ π₂ e.2.1 = e.2.2)

private theorem permGraphFn_satisfies {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    (n, (Finset.univ.filter fun e => permGraphFn π₁ π₂ e = true).toList.map
      fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))) ∈
        BipartitePermutationIndependentSet := by
  refine ⟨π₁, π₂, fun ed hed hu₁ hu₂ hv₁ hv₂ h1 h2 => ?_⟩
  rw [List.mem_map] at hed
  obtain ⟨e, he, heq⟩ := hed
  rw [Finset.mem_toList, Finset.mem_filter] at he
  have h1' : π₁ e.1.1 = e.1.2 := by
    have : e.1.1 = ⟨ed.1.1, hu₁⟩ := Fin.ext (congrArg (·.1.1) heq)
    have : e.1.2 = ⟨ed.1.2, hu₂⟩ := Fin.ext (congrArg (·.1.2) heq)
    subst_vars; exact h1
  have h2' : π₂ e.2.1 = e.2.2 := by
    have : e.2.1 = ⟨ed.2.1, hv₁⟩ := Fin.ext (congrArg (·.2.1) heq)
    have : e.2.2 = ⟨ed.2.2, hv₂⟩ := Fin.ext (congrArg (·.2.2) heq)
    subst_vars; exact h2
  simp [permGraphFn, h1', h2'] at he

private theorem permGraphFn_unique_sat {n : ℕ} {π₁ π₂ σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hsat : ∀ e : BPISEdge n, permGraphFn π₁ π₂ e = true →
      ¬ (σ₁ e.1.1 = e.1.2 ∧ σ₂ e.2.1 = e.2.2)) :
    σ₁ = π₁ ∧ σ₂ = π₂ := by
  by_cases hn : 0 < n
  · constructor
    · refine Equiv.ext fun j => ?_
      have j₀ : Fin n := ⟨0, hn⟩
      by_contra hne
      exact hsat ((j, σ₁ j), (j₀, σ₂ j₀)) (by simp [permGraphFn, Ne.symm hne]) ⟨rfl, rfl⟩
    · refine Equiv.ext fun j' => ?_
      have j₀ : Fin n := ⟨0, hn⟩
      by_contra hne
      exact hsat ((j₀, σ₁ j₀), (j', σ₂ j')) (by simp [permGraphFn, Ne.symm hne]) ⟨rfl, rfl⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨Equiv.ext fun x => x.elim0, Equiv.ext fun x => x.elim0⟩

private theorem route_contains_permEdgeSet {n k : ℕ} {P : NBP (BPISEdge n) Bool k}
    (hP : ∀ E : BPISEdge n → Bool,
      P.Accepts E ↔
        (n, (Finset.univ.filter fun e => E e = true).toList.map
          fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))) ∈
            BipartitePermutationIndependentSet)
    {π₁ π₂ : Equiv.Perm (Fin n)} {l : List (BPISEdge n × Bool)}
    (hl : l ∈ P.routes) (hpass : (l.all fun p => permGraphFn π₁ π₂ p.1 = p.2) = true) :
    ∀ e ∈ permEdgeSet π₁ π₂, e ∈ l.map Prod.fst := by
  intro e he
  by_contra hne
  let E' : BPISEdge n → Bool := Function.update (permGraphFn π₁ π₂) e true
  have hpass' : (l.all fun p => E' p.1 = p.2) = true := by
    rw [List.all_eq_true] at hpass ⊢
    intro p hp
    have hne_p : p.1 ≠ e := fun heq => hne (List.mem_map.2 ⟨p, hp, heq⟩)
    simp only [E', Function.update_of_ne hne_p]
    exact hpass p hp
  have hacc' : P.Accepts E' := by
    rw [NBP.Accepts, NBP.pathCount_eq_countP, ne_eq, List.countP_eq_zero]
    push Not
    exact ⟨l, hl, by simpa only [List.all_eq_true, decide_eq_true_eq] using hpass'⟩
  obtain ⟨σ₁, σ₂, hSat⟩ := (hP E').mp hacc'
  have he_sat : ∀ ed : BPISEdge n, permGraphFn π₁ π₂ ed = true →
      ¬ (σ₁ ed.1.1 = ed.1.2 ∧ σ₂ ed.2.1 = ed.2.2) := by
    intro ed hed ⟨h1, h2⟩
    have hE' : E' ed = true := by
      by_cases hed_e : ed = e <;> simp [E', hed_e, hed]
    refine hSat ((ed.1.1.1, ed.1.2.1), (ed.2.1.1, ed.2.2.1)) ?_
      ed.1.1.2 ed.1.2.2 ed.2.1.2 ed.2.2.2 h1 h2
    rw [List.mem_map]
    exact ⟨ed, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE'⟩), rfl⟩
  obtain ⟨hσ₁, hσ₂⟩ := permGraphFn_unique_sat he_sat
  rw [hσ₁, hσ₂] at hSat
  rw [permEdgeSet, Finset.mem_filter] at he
  refine hSat ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1)) ?_
    e.1.1.2 e.1.2.2 e.2.1.2 e.2.2.2 he.2.1 he.2.2
  rw [List.mem_map]
  exact ⟨e, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [E']⟩), rfl⟩

/-- At most `(n - S.card)!` permutations fix every `(i, j) ∈ S`. -/
private theorem card_perm_fixing_graph {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      ∀ p ∈ S, π p.1 = p.2).card ≤ (n - S.card)! := by
  classical
  let proj1 : Finset (Fin n) := S.image Prod.fst
  let Fset := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ p ∈ S, π p.1 = p.2)
  change Fset.card ≤ (n - S.card)!
  by_cases hinj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2
  · have hcard1 : proj1.card = S.card := by
      dsimp only [proj1]
      rw [Finset.card_image_iff]
      intro p hp q hq heq
      exact Prod.ext heq (hinj p hp q hq heq)
    by_cases hnonempty : Fset.Nonempty
    · obtain ⟨π₀, hπ₀⟩ := hnonempty
      rw [Finset.mem_filter] at hπ₀
      let G := {i : Fin n // i ∉ proj1}
      have hfix (π : Equiv.Perm (Fin n)) (hπ : π ∈ Fset) :
          ∀ x : Fin n, x ∈ proj1 → (π₀.symm * π) x = x := by
        intro x hx
        dsimp only [proj1] at hx
        rw [Finset.mem_image] at hx
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
        rw [Finset.mem_filter] at hπ
        simp only [Equiv.Perm.mul_apply, hπ.2 (a, b) hab]
        exact (Equiv.symm_apply_eq π₀).2 (hπ₀.2 (a, b) hab).symm
      have hperm (π : Equiv.Perm (Fin n)) (hπ : π ∈ Fset) :
          ∀ x : Fin n, (π₀.symm * π) x ∉ proj1 ↔ x ∉ proj1 := by
        intro x
        constructor
        · intro hx hx_in
          exact hx ((hfix π hπ x hx_in).symm ▸ hx_in)
        · intro hx hx_in
          have hxy := (π₀.symm * π).injective (hfix π hπ ((π₀.symm * π) x) hx_in)
          exact hx (hxy ▸ hx_in)
      let f : Fset → Equiv.Perm G := fun ⟨π, hπ⟩ =>
        Equiv.Perm.subtypePerm (π₀.symm * π) (hperm π hπ)
      have hf_inj : Function.Injective f := by
        rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
        refine Subtype.ext (Equiv.Perm.ext fun x => ?_)
        by_cases hx : x ∈ proj1
        · exact π₀.symm.injective ((hfix π₁ hπ₁ x hx).trans (hfix π₂ hπ₂ x hx).symm)
        · have hx_eq := Equiv.Perm.ext_iff.1 heq ⟨x, hx⟩
          have hmul : (π₀.symm * π₁) x = (π₀.symm * π₂) x := congrArg Subtype.val hx_eq
          exact π₀.symm.injective hmul
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Fintype.card_perm] at hle
      have hcardG : Fintype.card G = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard1]
      rwa [hcardG] at hle
    · rw [Finset.not_nonempty_iff_eq_empty.1 hnonempty, Finset.card_empty]
      exact Nat.zero_le _
  · push Not at hinj
    obtain ⟨p, hp, q, hq, h1, h2⟩ := hinj
    have hempty : Fset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      rw [Finset.mem_filter] at hπ
      exact h2 ((hπ.2 p hp).symm.trans (by rw [h1]; exact hπ.2 q hq))
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private theorem card_perm_agree_ge_mul_factorial {n a : ℕ} (ha : a ≤ n)
    (τ : Equiv.Perm (Fin n)) :
    a ! * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      a ≤ (Finset.univ.filter fun j => π j = τ j).card).card ≤ n ! := by
  classical
  set A := Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
    a ≤ (Finset.univ.filter fun j => π j = τ j).card
  have hsub : A ⊆ (Finset.powersetCard a Finset.univ).biUnion fun T =>
      Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j ∈ T, π j = τ j := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hπ.2
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hTcard⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => (Finset.mem_filter.1 (hTsub hj)).2⟩⟩
  have hcardA : A.card ≤ Nat.choose n a * (n - a)! := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have hterm : ∀ T ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j ∈ T, π j = τ j).card ≤
          (n - a)! := by
      intro T hT
      have hTc := (Finset.mem_powersetCard.1 hT).2
      let S := T.image fun j => (j, τ j)
      have hSc : S.card = a := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).1), hTc]
      have hfilter : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ j ∈ T, π j = τ j) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ p ∈ S, π p.1 = p.2) := by
        ext π
        simp [S]
      rw [hfilter, ← hSc]
      exact card_perm_fixing_graph S
    refine (Finset.sum_le_sum hterm).trans ?_
    simp [Finset.card_powersetCard, Fintype.card_fin]
  calc a ! * A.card ≤ a ! * (Nat.choose n a * (n - a)!) := Nat.mul_le_mul_left _ hcardA
    _ = Nat.choose n a * a ! * (n - a)! := by ring
    _ = n ! := Nat.choose_mul_factorial_mul_factorial ha

private theorem xy_le_two_thirds {n p₁ p₂ : ℕ} (hn : 4 ≤ n)
    (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n) (hp_prod : n * n / 2 ≤ p₁ * p₂) :
    3 * ((n - p₁) + (n - p₂)) ≤ 2 * n - 1 := by
  by_contra hlt
  push Not at hlt
  have hxy : 2 * n ≤ 3 * ((n - p₁) + (n - p₂)) := by omega
  have h1 : 2 * n - ((n - p₁) + (n - p₂)) = p₁ + p₂ := by omega
  have ham : 4 * (p₁ * p₂) ≤ (p₁ + p₂) * (p₁ + p₂) := by
    have hsq : 0 ≤ ((p₁ : ℤ) - p₂) ^ 2 := sq_nonneg _
    nlinarith
  have h9 : 9 * ((p₁ + p₂) * (p₁ + p₂)) ≤ 16 * (n * n) := by
    have h3p : 3 * (p₁ + p₂) ≤ 4 * n := by omega
    nlinarith
  have hp2_mul : n * n ≤ 2 * (p₁ * p₂) + 1 := by omega
  have h36 : 18 * (n * n) ≤ 36 * (p₁ * p₂) + 18 := by omega
  nlinarith

private theorem xy_max_bounds {n p₁ p₂ a₁ a₂ : ℕ} (hn : 4 ≤ n)
    (hp1 : p₁ ≤ n) (hp2 : p₂ ≤ n) (hp_prod : n * n / 2 ≤ p₁ * p₂)
    (ha1 : a₁ ≤ n) (ha2 : a₂ ≤ n) (ha_prod : (n * n + 1) / 2 ≤ a₁ * a₂) :
    (n - p₁) + (n - p₂) ≤ max a₁ a₂ ∧ n / 2 ≤ min a₁ a₂ := by
  have hxy_bound := xy_le_two_thirds hn hp1 hp2 hp_prod
  have ham_a : 4 * (a₁ * a₂) ≤ (a₁ + a₂) * (a₁ + a₂) := by
    have hsq : 0 ≤ ((a₁ : ℤ) - a₂) ^ 2 := sq_nonneg _
    nlinarith
  have ha_sq : 2 * (n * n) ≤ (a₁ + a₂) * (a₁ + a₂) := by omega
  have hmax_a : (7 * n) / 10 + 1 ≤ max a₁ a₂ := by
    have h5 : 49 * (n * n) < 25 * ((a₁ + a₂) * (a₁ + a₂)) := by nlinarith
    have hlin : 7 * n < 5 * (a₁ + a₂) := by
      by_contra hle
      push Not at hle
      have : (5 * (a₁ + a₂)) * (5 * (a₁ + a₂)) ≤ (7 * n) * (7 * n) := Nat.mul_le_mul hle hle
      nlinarith
    have hmax2 : a₁ + a₂ ≤ 2 * max a₁ a₂ := by omega
    have h10 : 7 * n + 1 ≤ 10 * max a₁ a₂ := by omega
    omega
  have hxy_le_max : (n - p₁) + (n - p₂) ≤ max a₁ a₂ := by omega
  have hmin_a : n / 2 ≤ min a₁ a₂ := by
    have ha1' : a₁ * a₂ ≤ n * a₁ := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right a₁ ha2
    have ha2' : a₁ * a₂ ≤ n * a₂ := Nat.mul_le_mul_right a₂ ha1
    have h21 : n / 2 ≤ a₁ := by
      by_contra hlt
      push Not at hlt
      have hle2 : 2 * a₁ ≤ n - 2 := by omega
      have hmul : 2 * (n * a₁) + 2 * n ≤ n * n := by
        calc 2 * (n * a₁) + 2 * n = n * (2 * a₁ + 2) := by ring
          _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
      omega
    have h22 : n / 2 ≤ a₂ := by
      by_contra hlt
      push Not at hlt
      have hle2 : 2 * a₂ ≤ n - 2 := by omega
      have hmul : 2 * (n * a₂) + 2 * n ≤ n * n := by
        calc 2 * (n * a₂) + 2 * n = n * (2 * a₂ + 2) := by ring
          _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
      omega
    exact le_min h21 h22
  exact ⟨hxy_le_max, hmin_a⟩

/-- **`[6, Theorem 3]`**: Any `1-NBP` deciding `(n × n)`-BPIS (`n ≥ 3`) satisfies
`(n / 2)! ≤ 2 * min nNodes P.size`. -/
theorem bpis_oneNBP_lower_bound {n k : ℕ} (hn : 3 ≤ n) {P : NBP (BPISEdge n) Bool k}
    (hro : P.IsReadOnce)
    (hP : ∀ E : BPISEdge n → Bool,
      P.Accepts E ↔
        (n, (Finset.univ.filter fun e => E e = true).toList.map
          fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))) ∈
            BipartitePermutationIndependentSet) :
    (n / 2)! ≤ 2 * min k P.size := by
  classical
  cases P with
  | target =>
    exfalso
    have h0 : ¬ (n, (Finset.univ.filter fun e : BPISEdge n => true = true).toList.map
        fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))) ∈
        BipartitePermutationIndependentSet := by
      rintro ⟨π₁, π₂, hSat⟩
      let j₀ : Fin n := ⟨0, by omega⟩
      refine hSat ((0, (π₁ j₀).1), (0, (π₂ j₀).1)) ?_
        j₀.2 (π₁ j₀).2 j₀.2 (π₂ j₀).2 (Fin.ext rfl) (Fin.ext rfl)
      rw [List.mem_map]
      exact ⟨((j₀, π₁ j₀), (j₀, π₂ j₀)),
        Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩), rfl⟩
    exact h0 ((hP (fun _ => true)).mp (by simp [NBP.Accepts, NBP.pathCount]))
  | @node k' P wires =>
    set Q := P.node wires
    set m := n * n / 2
    have hm1 : 1 ≤ m + 1 := by omega
    have hmm : m + 1 ≤ n * n := by
      have hnn : 9 ≤ n * n := by nlinarith
      dsimp only [m]
      omega
    have hsplit_all : ∀ π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ∃ (u : Fin (k' + 1)) (l₁ l₂ : List (BPISEdge n × Bool)),
          NBPMidWalk Q (Fin.last _) u l₁ ∧ NBPPath Q u l₂ ∧
          hasContactOut Q u = true ∧
          ((l₁ ++ l₂).map Prod.fst).Nodup ∧
          (∀ p ∈ l₁ ++ l₂, permGraphFn π.1 π.2 p.1 = p.2) ∧
          l₁.countP (fun p => decide (p.1 ∈ permEdgeSet π.1 π.2)) = m ∧
          l₂.countP (fun p => decide (p.1 ∈ permEdgeSet π.1 π.2)) = n * n - m := by
      intro ⟨π₁, π₂⟩
      have hacc : Q.Accepts (permGraphFn π₁ π₂) := (hP _).mpr (permGraphFn_satisfies π₁ π₂)
      rw [NBP.Accepts, NBP.pathCount_eq_countP, ne_eq, List.countP_eq_zero] at hacc
      push Not at hacc
      obtain ⟨l, hl, hpass⟩ := hacc
      have hpass' : ∀ p ∈ l, permGraphFn π₁ π₂ p.1 = p.2 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using hpass
      have hnodup := hro l hl
      have hsub : permEdgeSet π₁ π₂ ⊆ (l.map Prod.fst).toFinset := fun e he =>
        List.mem_toFinset.2 (route_contains_permEdgeSet hP hl (List.all_eq_true.2 fun p hp =>
          decide_eq_true (hpass' p hp)) e he)
      have hcount_eq : l.countP (fun p => decide (p.1 ∈ permEdgeSet π₁ π₂)) = n * n := by
        have hnodup_f : ((l.filter fun p => decide (p.1 ∈ permEdgeSet π₁ π₂)).map Prod.fst).Nodup :=
          hnodup.sublist (List.filter_sublist.map _)
        have heq_f : ((l.filter fun p => decide (p.1 ∈ permEdgeSet π₁ π₂)).map Prod.fst).toFinset =
            permEdgeSet π₁ π₂ := by
          ext e
          simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨p, ⟨_, hpS⟩, rfl⟩; exact hpS
          · intro heS
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hsub heS))
            exact ⟨p, ⟨hp, heS⟩, rfl⟩
        rw [List.countP_eq_length_filter, ← List.length_map Prod.fst,
          ← List.toFinset_card_of_nodup hnodup_f, heq_f, card_permEdgeSet]
      have hp_path : NBPPath Q (Fin.last _) l :=
        nbpPath_of_mem_tests Q (Fin.last _) (by rw [show Q =
          P.node wires from rfl, ← NBP.routes_node]; exact hl)
      obtain ⟨u, l₁, l₂, heq, hmw, hpu, hco, hc1, hc2⟩ :=
        split_nbpPath hp_path (permEdgeSet π₁ π₂) (m + 1) hm1 (hcount_eq ▸ hmm)
      refine ⟨u, l₁, l₂, hmw, hpu, hco, heq ▸ hnodup, fun p hp => hpass' p (heq ▸ hp), ?_, ?_⟩
      · simpa using hc1
      · rw [hc2, hcount_eq]; simp
    let uOf (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : Fin (k' + 1) :=
      Classical.choose (hsplit_all π)
    let l₁Of (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : List (BPISEdge n × Bool) :=
      Classical.choose (Classical.choose_spec (hsplit_all π))
    let l₂Of (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : List (BPISEdge n × Bool) :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hsplit_all π)))
    have hsplit_spec (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
        NBPMidWalk Q (Fin.last _) (uOf π) (l₁Of π) ∧ NBPPath Q (uOf π) (l₂Of π) ∧
        hasContactOut Q (uOf π) = true ∧ ((l₁Of π ++ l₂Of π).map Prod.fst).Nodup ∧
        (∀ p ∈ l₁Of π ++ l₂Of π, permGraphFn π.1 π.2 p.1 = p.2) ∧
        (l₁Of π).countP (fun p => decide (p.1 ∈ permEdgeSet π.1 π.2)) = m ∧
        (l₂Of π).countP (fun p => decide (p.1 ∈ permEdgeSet π.1 π.2)) = n * n - m :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsplit_all π)))
    let activeU := Finset.univ.filter (fun u : Fin (k' + 1) => hasContactOut Q u = true)
    have hact_le_size : activeU.card ≤ Q.size := card_hasContactOut_le_size Q
    have hact_le_k : activeU.card ≤ k' + 1 := (Finset.card_filter_le _ _).trans (by simp)
    by_cases hn4 : 4 ≤ n
    swap
    · have hn3 : n = 3 := by omega
      subst hn3
      have hne : activeU.Nonempty := ⟨uOf (1, 1), Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hsplit_spec (1, 1)).2.2.1⟩⟩
      have h1 : 1 ≤ activeU.card := hne.card_pos
      have hmin : 1 ≤ min (k' + 1) Q.size := le_min (h1.trans hact_le_k) (h1.trans hact_le_size)
      calc (3 / 2)! = 1 := by decide
        _ ≤ 2 * min (k' + 1) Q.size := by omega
    have hn : 4 ≤ n := hn4
    have hfiber : ∀ u ∈ activeU,
        (n / 2)! * (Finset.univ.filter fun π => uOf π = u).card ≤ 2 * (n ! * n !) := by
      intro u _
      set C := Finset.univ.filter fun π => uOf π = u
      by_cases hCne : C.Nonempty
      · obtain ⟨π₀, hπ₀⟩ := hCne
        have hu₀ : uOf π₀ = u := (Finset.mem_filter.1 hπ₀).2
        have hs₀ := hsplit_spec π₀
        let A : Finset (BPISEdge n) := (l₁Of π₀).toFinset.image Prod.fst ∩ permEdgeSet π₀.1 π₀.2
        have hA_card : A.card = m := by
          have hnodup1 : ((l₁Of π₀).map Prod.fst).Nodup :=
            (List.map_append ▸ hs₀.2.2.2.1).of_append_left
          have hfilter_eq :
              ((l₁Of π₀).filter fun p => decide (p.1 ∈ permEdgeSet π₀.1 π₀.2)).map Prod.fst =
                ((l₁Of π₀).map Prod.fst).filter fun e => decide (e ∈ permEdgeSet π₀.1 π₀.2) := by
            induction l₁Of π₀ with
            | nil => rfl
            | cons p ps ih => by_cases hp : p.1 ∈ permEdgeSet π₀.1 π₀.2 <;> simp [hp, ih]
          have hA_eq : A =
              (((l₁Of π₀).filter fun p =>
                decide (p.1 ∈ permEdgeSet π₀.1 π₀.2)).map Prod.fst).toFinset := by
            ext e
            simp only [A, Finset.mem_inter, Finset.mem_image, List.mem_toFinset,
              List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun ⟨⟨p, hp, hpeq⟩, hS⟩ => ⟨p, ⟨hp, hpeq ▸ hS⟩, hpeq⟩,
              fun ⟨p, ⟨hp, hS⟩, hpeq⟩ => ⟨⟨p, hp, hpeq⟩, hpeq ▸ hS⟩⟩
          rw [hA_eq, List.toFinset_card_of_nodup (by rw [hfilter_eq]; exact hnodup1.filter _),
            List.length_map, ← List.countP_eq_length_filter]
          exact hs₀.2.2.2.2.2.1
        let P₁ : Finset (Fin n × Fin n) := A.image Prod.fst
        let P₂ : Finset (Fin n × Fin n) := A.image Prod.snd
        have hA_sub_prod : A ⊆ P₁ ×ˢ P₂ := fun e he =>
          Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨e, he, rfl⟩,
            Finset.mem_image.2 ⟨e, he, rfl⟩⟩
        have hP_prod : m ≤ P₁.card * P₂.card := by
          rw [← hA_card, ← Finset.card_product]
          exact Finset.card_le_card hA_sub_prod
        have hP₁_sub : P₁ ⊆ Finset.univ.image (fun j => (j, π₀.1 j)) := by
          rintro ⟨j, k⟩ hjk
          obtain ⟨e, he, heq⟩ := Finset.mem_image.1 hjk
          have heS := (Finset.mem_inter.1 he).2
          rw [permEdgeSet, Finset.mem_filter] at heS
          have hk : k = π₀.1 e.1.1 := (congrArg Prod.snd heq).symm.trans heS.2.1.symm
          have hj : j = e.1.1 := (congrArg Prod.fst heq).symm
          subst hj hk
          exact Finset.mem_image.2 ⟨e.1.1, Finset.mem_univ _, rfl⟩
        have hP₂_sub : P₂ ⊆ Finset.univ.image (fun j' => (j', π₀.2 j')) := by
          rintro ⟨j', k'⟩ hjk
          obtain ⟨e, he, heq⟩ := Finset.mem_image.1 hjk
          have heS := (Finset.mem_inter.1 he).2
          rw [permEdgeSet, Finset.mem_filter] at heS
          have hk : k' = π₀.2 e.2.1 := (congrArg Prod.snd heq).symm.trans heS.2.2.symm
          have hj : j' = e.2.1 := (congrArg Prod.fst heq).symm
          subst hj hk
          exact Finset.mem_image.2 ⟨e.2.1, Finset.mem_univ _, rfl⟩
        have hp1_le : P₁.card ≤ n := (Finset.card_le_card hP₁_sub).trans (by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]; simp)
        have hp2_le : P₂.card ≤ n := (Finset.card_le_card hP₂_sub).trans (by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]; simp)
        let T := Finset.univ.filter fun τ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          A ⊆ permEdgeSet τ.1 τ.2
        have hT_sub : T ⊆
            (Finset.univ.filter fun τ₁ : Equiv.Perm (Fin n) => ∀ p ∈ P₁, τ₁ p.1 = p.2) ×ˢ
            (Finset.univ.filter fun τ₂ : Equiv.Perm (Fin n) => ∀ q ∈ P₂, τ₂ q.1 = q.2) := by
          intro ⟨τ₁, τ₂⟩ hτ
          rw [Finset.mem_filter] at hτ
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p hp => ?_⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q hq => ?_⟩⟩
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
            exact (Finset.mem_filter.1 (hτ.2 he)).2.1
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
            exact (Finset.mem_filter.1 (hτ.2 he)).2.2
        have hT_card : T.card ≤ (n - P₁.card)! * (n - P₂.card)! :=
          (Finset.card_le_card hT_sub).trans (by
            rw [Finset.card_product]
            exact Nat.mul_le_mul (card_perm_fixing_graph P₁) (card_perm_fixing_graph P₂))
        have hC_witness : ∀ σ ∈ C, ∃ τ ∈ T,
            n * n - m ≤ (permEdgeSet σ.1 σ.2 ∩ permEdgeSet τ.1 τ.2).card := by
          intro σ hσ
          have huσ : uOf σ = u := (Finset.mem_filter.1 hσ).2
          have hsσ := hsplit_spec σ
          have hpath : NBPPath Q (Fin.last _) (l₁Of π₀ ++ l₂Of σ) :=
            nbpPath_append_of_midWalk (hu₀ ▸ hs₀.1) (huσ ▸ hsσ.2.1)
          have hl_mem : l₁Of π₀ ++ l₂Of σ ∈ Q.routes := by
            rw [NBP.routes_node]; exact mem_tests_of_nbpPath hpath
          have hnodup_comb : ((l₁Of π₀ ++ l₂Of σ).map Prod.fst).Nodup := hro _ hl_mem
          let Bσ : Finset (BPISEdge n) := (l₂Of σ).toFinset.image Prod.fst ∩ permEdgeSet σ.1 σ.2
          have hBσ_card : Bσ.card = n * n - m := by
            have hnodup2 : ((l₂Of σ).map Prod.fst).Nodup :=
              (List.map_append ▸ hsσ.2.2.2.1).of_append_right
            have hfilter_eq :
                ((l₂Of σ).filter fun p => decide (p.1 ∈ permEdgeSet σ.1 σ.2)).map Prod.fst =
                  ((l₂Of σ).map Prod.fst).filter fun e => decide (e ∈ permEdgeSet σ.1 σ.2) := by
              induction l₂Of σ with
              | nil => rfl
              | cons p ps ih => by_cases hp : p.1 ∈ permEdgeSet σ.1 σ.2 <;> simp [hp, ih]
            have hB_eq : Bσ =
                (((l₂Of σ).filter fun p =>
                  decide (p.1 ∈ permEdgeSet σ.1 σ.2)).map Prod.fst).toFinset := by
              ext e
              simp only [Bσ, Finset.mem_inter, Finset.mem_image, List.mem_toFinset,
                List.mem_map, List.mem_filter, decide_eq_true_eq]
              exact ⟨fun ⟨⟨p, hp, hpeq⟩, hS⟩ => ⟨p, ⟨hp, hpeq ▸ hS⟩, hpeq⟩,
                fun ⟨p, ⟨hp, hS⟩, hpeq⟩ => ⟨⟨p, hp, hpeq⟩, hpeq ▸ hS⟩⟩
            rw [hB_eq, List.toFinset_card_of_nodup (by rw [hfilter_eq]; exact hnodup2.filter _),
              List.length_map, ← List.countP_eq_length_filter]
            exact hsσ.2.2.2.2.2.2
          let Y : BPISEdge n → Bool := fun e => !decide (e ∈ A ∪ Bσ)
          have hY_pass : ((l₁Of π₀ ++ l₂Of σ).all fun p => Y p.1 = p.2) = true := by
            rw [List.all_eq_true]
            intro p hp
            rw [List.mem_append] at hp
            rcases hp with hp1 | hp2
            · have hp_not2 : p.1 ∉ (l₂Of σ).map Prod.fst := by
                intro h2
                rw [List.map_append, List.nodup_append] at hnodup_comb
                exact hnodup_comb.2.2 p.1 (List.mem_map.2 ⟨p, hp1, rfl⟩) p.1 h2 rfl
              have hp_pass := hs₀.2.2.2.2.1 p (List.mem_append_left _ hp1)
              have hp_notB : p.1 ∉ Bσ := fun hB => hp_not2 (by
                obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hB).1
                exact List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, hqeq⟩)
              by_cases hpA : p.1 ∈ A
              · have hpS := (Finset.mem_inter.1 hpA).2
                rw [permEdgeSet, Finset.mem_filter] at hpS
                simp [Y, hpA, ← hp_pass, permGraphFn, hpS.2]
              · have hp_notS : p.1 ∉ permEdgeSet π₀.1 π₀.2 := fun hS => hpA (Finset.mem_inter.2
                  ⟨Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp1, rfl⟩, hS⟩)
                rw [permEdgeSet, Finset.mem_filter] at hp_notS
                have hp_notS' : ¬(π₀.1 p.1.1.1 = p.1.1.2 ∧ π₀.2 p.1.2.1 = p.1.2.2) :=
                  fun h => hp_notS ⟨Finset.mem_univ _, h⟩
                simp [Y, hpA, hp_notB, ← hp_pass, permGraphFn, hp_notS']
            · have hp_not1 : p.1 ∉ (l₁Of π₀).map Prod.fst := by
                intro h1
                rw [List.map_append, List.nodup_append] at hnodup_comb
                exact hnodup_comb.2.2 p.1 h1 p.1 (List.mem_map.2 ⟨p, hp2, rfl⟩) rfl
              have hp_pass := hsσ.2.2.2.2.1 p (List.mem_append_right _ hp2)
              have hp_notA : p.1 ∉ A := fun hA => hp_not1 (by
                obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hA).1
                exact List.mem_map.2 ⟨q, List.mem_toFinset.1 hq, hqeq⟩)
              by_cases hpB : p.1 ∈ Bσ
              · have hpS := (Finset.mem_inter.1 hpB).2
                rw [permEdgeSet, Finset.mem_filter] at hpS
                simp [Y, hpB, ← hp_pass, permGraphFn, hpS.2]
              · have hp_notS : p.1 ∉ permEdgeSet σ.1 σ.2 := fun hS => hpB (Finset.mem_inter.2
                  ⟨Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp2, rfl⟩, hS⟩)
                rw [permEdgeSet, Finset.mem_filter] at hp_notS
                have hp_notS' : ¬(σ.1 p.1.1.1 = p.1.1.2 ∧ σ.2 p.1.2.1 = p.1.2.2) :=
                  fun h => hp_notS ⟨Finset.mem_univ _, h⟩
                simp [Y, hp_notA, hpB, ← hp_pass, permGraphFn, hp_notS']
          have hY_acc : Q.Accepts Y := by
            rw [NBP.Accepts, NBP.pathCount_eq_countP, ne_eq, List.countP_eq_zero]
            intro hall
            apply hall _ hl_mem
            rw [List.all_eq_true] at hY_pass ⊢
            intro p hp
            exact beq_iff_eq.mpr (by simpa only [decide_eq_true_eq] using hY_pass p hp)
          obtain ⟨τ₁, τ₂, hSat⟩ := (hP Y).mp hY_acc
          have hSτ_sub : permEdgeSet τ₁ τ₂ ⊆ A ∪ Bσ := by
            intro e he
            by_contra he_not
            rw [permEdgeSet, Finset.mem_filter] at he
            refine hSat ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1)) ?_
              e.1.1.2 e.1.2.2 e.2.1.2 e.2.2.2 he.2.1 he.2.2
            rw [List.mem_map]
            exact ⟨e, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by simp only [Y, he_not, decide_false, Bool.not_false]⟩), rfl⟩
          have hcard_eq : (permEdgeSet τ₁ τ₂).card = (A ∪ Bσ).card := by
            have h1 := Finset.card_le_card hSτ_sub
            have h2 : (A ∪ Bσ).card ≤ n * n :=
              (Finset.card_union_le A Bσ).trans
                (show A.card + Bσ.card ≤ n * n by rw [hA_card, hBσ_card]; omega)
            rw [card_permEdgeSet] at h1 ⊢
            dsimp only at h1 ⊢
            omega
          have hSτ_eq : permEdgeSet τ₁ τ₂ = A ∪ Bσ :=
            Finset.eq_of_subset_of_card_le hSτ_sub (by rw [hcard_eq])
          refine ⟨(τ₁, τ₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hSτ_eq]; exact Finset.subset_union_left
          · have hB_sub : Bσ ⊆ permEdgeSet σ.1 σ.2 ∩ permEdgeSet τ₁ τ₂ := by
              refine Finset.subset_inter Finset.inter_subset_right ?_
              rw [hSτ_eq]; exact Finset.subset_union_right
            rw [← hBσ_card]
            exact Finset.card_le_card hB_sub
        let xy := (n - P₁.card) + (n - P₂.card)
        have hxy_le_n : xy ≤ n := by
          have := xy_le_two_thirds hn hp1_le hp2_le hP_prod
          omega
        have hC_sub_union : C ⊆ T.biUnion fun τ =>
            (Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
              xy ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card) ×ˢ
            (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
              n / 2 ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card) ∪
            (Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
              n / 2 ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card) ×ˢ
            (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
              xy ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card) := by
          intro σ hσ
          obtain ⟨τ, hτ, hBcard⟩ := hC_witness σ hσ
          let a₁ := (Finset.univ.filter fun j : Fin n => σ.1 j = τ.1 j).card
          let a₂ := (Finset.univ.filter fun j' : Fin n => σ.2 j' = τ.2 j').card
          have hinter : (permEdgeSet σ.1 σ.2 ∩ permEdgeSet τ.1 τ.2).card = a₁ * a₂ := by
            have heq : permEdgeSet σ.1 σ.2 ∩ permEdgeSet τ.1 τ.2 =
                ((Finset.univ.filter fun j : Fin n => σ.1 j = τ.1 j) ×ˢ
                  (Finset.univ.filter fun j' : Fin n => σ.2 j' = τ.2 j')).image
                  fun p => ((p.1, σ.1 p.1), (p.2, σ.2 p.2)) := by
              ext ⟨⟨j, k⟩, ⟨j', k'⟩⟩
              simp only [permEdgeSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                refine ⟨j, j', ⟨h1.trans h3.symm, h2.trans h4.symm⟩, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
              · rintro ⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
                exact ⟨⟨rfl, rfl⟩, ⟨ha.symm, hb.symm⟩⟩
            rw [heq, Finset.card_image_of_injective, Finset.card_product]
            rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1.1 h.2.1
          rw [hinter] at hBcard
          have ha1_le : a₁ ≤ n := (Finset.card_filter_le _ _).trans (by simp)
          have ha2_le : a₂ ≤ n := (Finset.card_filter_le _ _).trans (by simp)
          have hbounds := xy_max_bounds hn hp1_le hp2_le hP_prod ha1_le ha2_le (by omega)
          rw [Finset.mem_biUnion]
          refine ⟨τ, hτ, Finset.mem_union.2 ?_⟩
          rcases le_total a₁ a₂ with h12 | h21
          · right
            refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            · exact hbounds.2.trans (min_le_left _ _)
            · exact hbounds.1.trans_eq (max_eq_right h12)
          · left
            refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            · exact hbounds.1.trans_eq (max_eq_left h21)
            · exact hbounds.2.trans (min_le_right _ _)
        have hn2_le : n / 2 ≤ n := by omega
        have hterm : ∀ τ ∈ T,
            (n / 2)! * xy ! *
              ((Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
                xy ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card) ×ˢ
               (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
                n / 2 ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card) ∪
               (Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
                n / 2 ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card) ×ˢ
               (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
                xy ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card)).card ≤
              2 * (n ! * n !) := by
          intro τ _
          rw [Nat.mul_assoc]
          have h1 := card_perm_agree_ge_mul_factorial hxy_le_n τ.1
          have h2 := card_perm_agree_ge_mul_factorial hn2_le τ.2
          have h3 := card_perm_agree_ge_mul_factorial hn2_le τ.1
          have h4 := card_perm_agree_ge_mul_factorial hxy_le_n τ.2
          set g1 := (Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
            xy ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card).card
          set g2 := (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
            n / 2 ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card).card
          set h1c := (Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
            n / 2 ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card).card
          set h2c := (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
            xy ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card).card
          have hun := Finset.card_union_le
            ((Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
              xy ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card) ×ˢ
             (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
              n / 2 ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card))
            ((Finset.univ.filter fun σ₁ : Equiv.Perm (Fin n) =>
              n / 2 ≤ (Finset.univ.filter fun j => σ₁ j = τ.1 j).card) ×ˢ
             (Finset.univ.filter fun σ₂ : Equiv.Perm (Fin n) =>
              xy ≤ (Finset.univ.filter fun j => σ₂ j = τ.2 j).card))
          rw [Finset.card_product, Finset.card_product] at hun
          calc (n / 2)! * (xy ! * _) ≤ (n / 2)! * (xy ! * (g1 * g2 + h1c * h2c)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hun)
            _ = (xy ! * g1) * ((n / 2)! * g2) + ((n / 2)! * h1c) * (xy ! * h2c) := by ring
            _ ≤ n ! * n ! + n ! * n ! :=
                Nat.add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4)
            _ = 2 * (n ! * n !) := by ring
        have hfac_xy : (n - P₁.card)! * (n - P₂.card)! ≤ xy ! := by
          have hch : 1 ≤ Nat.choose xy (n - P₁.card) := Nat.choose_pos (Nat.le_add_right _ _)
          have hmul := Nat.choose_mul_factorial_mul_factorial
            (Nat.le_add_right (n - P₁.card) (n - P₂.card))
          rw [show xy - (n - P₁.card) = n - P₂.card from Nat.add_sub_cancel_left _ _] at hmul
          calc (n - P₁.card)! * (n - P₂.card)!
              ≤ Nat.choose xy (n - P₁.card) * ((n - P₁.card)! * (n - P₂.card)!) :=
                Nat.le_mul_of_pos_left _ hch
            _ = xy ! := by rw [← Nat.mul_assoc]; exact hmul
        have hC_le : C.card ≤ _ := (Finset.card_le_card hC_sub_union).trans Finset.card_biUnion_le
        have hmul_xy : ((n / 2)! * C.card) * xy ! ≤ (2 * (n ! * n !)) * xy ! := by
          calc ((n / 2)! * C.card) * xy !
              = (n / 2)! * xy ! * C.card := by ring
            _ ≤ (n / 2)! * xy ! * ∑ τ ∈ T, _ := Nat.mul_le_mul_left _ hC_le
            _ = ∑ τ ∈ T, (n / 2)! * xy ! * _ := Finset.mul_sum ..
            _ ≤ ∑ _τ ∈ T, 2 * (n ! * n !) := Finset.sum_le_sum fun τ hτ => hterm τ hτ
            _ = T.card * (2 * (n ! * n !)) := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ((n - P₁.card)! * (n - P₂.card)!) * (2 * (n ! * n !)) :=
                Nat.mul_le_mul_right _ hT_card
            _ ≤ xy ! * (2 * (n ! * n !)) := Nat.mul_le_mul_right _ hfac_xy
            _ = (2 * (n ! * n !)) * xy ! := by ring
        exact Nat.le_of_mul_le_mul_right hmul_xy (Nat.factorial_pos xy)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hCne, Finset.card_empty]
        simp
    have htotal : (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).card =
        n ! * n ! := by
      simp [Fintype.card_perm]
    have hpart :
        (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).card =
          ∑ u ∈ activeU, (Finset.univ.filter fun π => uOf π = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext π
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, activeU]
        exact ⟨fun _ => ⟨uOf π, (hsplit_spec π).2.2.1, rfl⟩, fun _ => trivial⟩
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hmul_tot : (n / 2)! * (n ! * n !) ≤ (2 * activeU.card) * (n ! * n !) := by
      calc (n / 2)! * (n ! * n !)
          = ∑ u ∈ activeU, (n / 2)! * (Finset.univ.filter fun π => uOf π = u).card := by
              rw [← htotal, hpart, Finset.mul_sum]
        _ ≤ ∑ _u ∈ activeU, 2 * (n ! * n !) := Finset.sum_le_sum hfiber
        _ = activeU.card * (2 * (n ! * n !)) := by simp [Finset.sum_const, smul_eq_mul]
        _ = (2 * activeU.card) * (n ! * n !) := by ring
    have hfac_pos : 0 < n ! * n ! := Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n)
    exact (Nat.le_of_mul_le_mul_right hmul_tot hfac_pos).trans
      (Nat.mul_le_mul_left 2 (le_min hact_le_k hact_le_size))

/-! ### Exponential Lower Bound `(n / 2)! ≥ 2^{\Omega(n \log n)}` and Corollaries 27 & 4 -/

private theorem prod_Ico_id_eq_fac : ∀ k : ℕ, ∏ i ∈ Finset.Ico 1 (k + 1), i = k !
  | 0 => by simp
  | k + 1 => by
      rw [Finset.prod_Ico_succ_top (by omega), prod_Ico_id_eq_fac k, Nat.factorial_succ, mul_comm]

theorem two_pow_quarter_log_le_factorial (k : ℕ) :
    2 ^ ((k / 2) * Nat.log 2 (k / 2)) ≤ k ! := by
  have h1 : (k / 2) ^ (k - k / 2) ≤ k ! := by
    have hprod : ∏ i ∈ Finset.Ico (k / 2 + 1) (k + 1), (k / 2) ≤
        ∏ i ∈ Finset.Ico (k / 2 + 1) (k + 1), i :=
      Finset.prod_le_prod fun i hi => by
        rw [Finset.mem_Ico] at hi; omega
    have hsub : Finset.Ico (k / 2 + 1) (k + 1) ⊆ Finset.Ico 1 (k + 1) :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    have hle_fac : ∏ i ∈ Finset.Ico (k / 2 + 1) (k + 1), i ≤ k ! := by
      rw [← prod_Ico_id_eq_fac k]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun i hi _ => by
        rw [Finset.mem_Ico] at hi; exact hi.1
    calc (k / 2) ^ (k - k / 2)
        = (k / 2) ^ (k + 1 - (k / 2 + 1)) := by congr 1; omega
      _ = ∏ _i ∈ Finset.Ico (k / 2 + 1) (k + 1), (k / 2) := by
            rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ i ∈ Finset.Ico (k / 2 + 1) (k + 1), i := hprod
      _ ≤ k ! := hle_fac
  have h2 : 2 ^ Nat.log 2 (k / 2) ≤ k / 2 ∨ k / 2 = 0 := by
    by_cases hk : k / 2 = 0
    · exact Or.inr hk
    · exact Or.inl (Nat.pow_log_le_self 2 hk)
  rcases h2 with hpow | hk0
  · have h3 : 2 ^ ((k / 2) * Nat.log 2 (k / 2)) ≤ (k / 2) ^ (k / 2) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hpow (k / 2)
    have hk_le : k / 2 ≤ k - k / 2 := by omega
    have hpos : 0 < k / 2 := Nat.one_le_two_pow.trans hpow
    have h4 : (k / 2) ^ (k / 2) ≤ (k / 2) ^ (k - k / 2) :=
      Nat.pow_le_pow_right hpos hk_le
    exact (h3.trans h4).trans h1
  · simp [hk0, Nat.one_le_of_lt (Nat.factorial_pos k)]

/-- **Corollary 27 (factorial form)**: For any size-bounded class `hasSize` collapsing to oaBPs on
all-essential functions (`CollapsesToOaBP hasSize`), any `1-NBP` deciding `TotalClassMCSP hasSize`
at arity `m = 6 * n` (`n ≥ 3`) and threshold `6 * n` satisfies
`(n / 2)! ≤ 2 * min nNodes (2 * P.size)`
(so `(n / 2)! / 4 ≤ P.size` and `(n / 2)! / 2 ≤ nNodes`). -/
theorem corollary27_collapsesToOaBP_oneNBP
    {hasSize : ∀ k, ℕ → BooleanFunction k → Prop} (hcol : CollapsesToOaBP hasSize)
    {n nNodes : ℕ} (hn : 3 ≤ n) {P : NBP (Fin (2 ^ (6 * n))) Bool nNodes}
    (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ (6 * n)) → Bool,
      P.Accepts T ↔ ⟨6 * n, T, 6 * n⟩ ∈ TotalClassMCSP hasSize) :
    (n / 2)! ≤ 2 * min nNodes (2 * P.size) := by
  have h1 := totalToPartialNBP_computes_partialClassMCSP hro hP
  have h2 := ilangoNBP_computes_bpis hcol (by omega : 2 ≤ n) h1.1 h1.2.2
  have h3 := bpis_oneNBP_lower_bound hn h2.1 h2.2.2
  exact h3.trans (Nat.mul_le_mul_left 2 (min_le_min_left _ (h2.2.1.trans h1.2.1.le)))

/-- **Corollary 27 (exponential `2^{\Omega(n \log n)} = N^{\Omega(\log \log N)}` form)**:
for `n ≥ 3`, `(n / 4) * log₂(n / 4)` gives `2^{(n / 4) * log₂(n / 4)} ≤ 2 * min nNodes (2 * P.size)`
for any `1-NBP` computing `TotalClassMCSP hasSize` at `m = 6 * n`, `N = 2 ^ m`. -/
theorem corollary27_collapsesToOaBP_oneNBP_exp
    {hasSize : ∀ k, ℕ → BooleanFunction k → Prop} (hcol : CollapsesToOaBP hasSize)
    {n nNodes : ℕ} (hn : 3 ≤ n) {P : NBP (Fin (2 ^ (6 * n))) Bool nNodes}
    (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ (6 * n)) → Bool,
      P.Accepts T ↔ ⟨6 * n, T, 6 * n⟩ ∈ TotalClassMCSP hasSize) :
    2 ^ ((n / 2 / 2) * Nat.log 2 (n / 2 / 2)) ≤ 2 * min nNodes (2 * P.size) :=
  (two_pow_quarter_log_le_factorial (n / 2)).trans
    (corollary27_collapsesToOaBP_oneNBP hcol hn hro hP)

/-- **Corollary 4 (`MBPSP`)**: Unconditional `1-NBP` lower bound `N^{\Omega(\log \log N)}` for
total minimum branching program size problem. -/
theorem corollary4_mbpsp_oneNBP {n nNodes : ℕ} (hn : 3 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) Bool nNodes} (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ (6 * n)) → Bool, P.Accepts T ↔ ⟨6 * n, T, 6 * n⟩ ∈ MBPSP) :
    2 ^ ((n / 2 / 2) * Nat.log 2 (n / 2 / 2)) ≤ 2 * min nNodes (2 * P.size) :=
  corollary27_collapsesToOaBP_oneNBP_exp collapsesToOaBP_bp hn hro hP

/-- **Corollary 4 (`OBDD-MCSP`)**: Unconditional `1-NBP` lower bound `N^{\Omega(\log \log N)}` for
total OBDD minimization. -/
theorem corollary4_obdd_oneNBP {n nNodes : ℕ} (hn : 3 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) Bool nNodes} (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ (6 * n)) → Bool, P.Accepts T ↔ ⟨6 * n, T, 6 * n⟩ ∈ OBDDMCSP) :
    2 ^ ((n / 2 / 2) * Nat.log 2 (n / 2 / 2)) ≤ 2 * min nNodes (2 * P.size) :=
  corollary27_collapsesToOaBP_oneNBP_exp collapsesToOaBP_obdd hn hro hP

/-- **Corollary 4 (`(k-BP)-MCSP`, `k ≥ 1`)**: Unconditional `1-NBP` lower bound
`N^{\Omega(\log \log N)}` for total read-`k` branching program minimization. -/
theorem corollary4_readK_oneNBP {k n nNodes : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) Bool nNodes} (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ (6 * n)) → Bool, P.Accepts T ↔ ⟨6 * n, T, 6 * n⟩ ∈ ReadKMCSP k) :
    2 ^ ((n / 2 / 2) * Nat.log 2 (n / 2 / 2)) ≤ 2 * min nNodes (2 * P.size) :=
  corollary27_collapsesToOaBP_oneNBP_exp (collapsesToOaBP_readK hk) hn hro hP

end

end Papers.lipics_itcs_2025_54
