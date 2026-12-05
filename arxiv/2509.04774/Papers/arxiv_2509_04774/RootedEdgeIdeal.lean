module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04774.EdgeIdealBase

/-!
# Rooted Weighted Edge Ideals, Associated Prime Persistence, and Star Graphs

This module defines the maximum incident edge weight `muWeight` ($\mu(x)$) and the rooted weighted
edge ideal `rootedWeightedEdgeIdeal K G ω v m` ($(v^m, I(G_\omega))$), proves the minimal monomial
generating set and leaf-deletion invariance for `sRoot` and `(v^m, I(G_\omega))^t`, establishes
persistence of associated primes `\label{inc-r-assoc}`, and proves the star-graph base case
`\label{star}` of Section 2 of Jiaxin Li, Tran Nam Trung, and Guangjun Zhu, *Associated primes of
powers of edge ideals of edge-weighted trees* (`arXiv:2509.04774v1`).

## Main declarations

- `Papers.arxiv_2509_04774.muWeight`,
  `Papers.arxiv_2509_04774.le_muWeight_of_adj`,
  `Papers.arxiv_2509_04774.muWeight_induce_compl_singleton_le`:
  maximum incident edge weight $\mu(x) = \max\{\omega(xy) \mid y \in N_G(x)\}$.
- `Papers.arxiv_2509_04774.rootedWeightedEdgeIdeal`,
  `Papers.arxiv_2509_04774.isMonomialIdeal_rootedWeightedEdgeIdeal`,
  `Papers.arxiv_2509_04774.minimalMonomialExponents_rootedWeightedEdgeIdeal`,
  `Papers.arxiv_2509_04774.mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff`:
  the rooted weighted edge ideal $(v^m, I(G_\omega))$, its minimal generators, and deletion bridge.
- `Papers.arxiv_2509_04774.sRoot_eq_zero_of_isStarAt`,
  `Papers.arxiv_2509_04774.sRoot_induce_compl_singleton_eq_of_eq_root`,
  `Papers.arxiv_2509_04774.sRoot_induce_compl_singleton_eq_of_lt`,
  `Papers.arxiv_2509_04774.sRoot_induce_compl_singleton_eq_of_other_adj`,
  `Papers.arxiv_2509_04774.sRoot_induce_compl_singleton_add_one`:
  behavior of $s(v, G_\omega)$ on star graphs and under deletion of a non-root leaf.
- `Papers.arxiv_2509_04774.associatedPrimes_rootedWeightedEdgeIdeal_pow_mono`,
  `Papers.arxiv_2509_04774.associatedPrimes_rootedWeightedEdgeIdeal_pow_le`:
  persistence $\mathrm{Ass}((v^m, I(G_\omega))^t) \subseteq \mathrm{Ass}((v^m, I(G_\omega))^{t+1})$
  for $m \ge \mu(v)$ and $t \ge 1$.
- `Papers.arxiv_2509_04774.isRootedIncreasingWeightedTree_of_isStarAt`,
  `Papers.arxiv_2509_04774.idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_of_isStarAt`:
  star-graph base case $\mathfrak{m} \in \mathrm{Ass}(v^m, I(G_\omega))$ for $m > \mu(v)$.

## Source correspondence

- Section 2 (`\label{inc-r-assoc}`, `main.tex`,
  lines 377–393): `muWeight`, `rootedWeightedEdgeIdeal`,
  `associatedPrimes_rootedWeightedEdgeIdeal_pow_mono`,
  `idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_of_isStarAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04774

section MuWeightAndRootedIdeal

variable {V : Type*}

/-- Maximum incident edge weight `\mu(x) = \max\{\omega(xy) \mid y \in N_G(x)\}` at vertex `x`
(returning `0` when `x` is isolated). -/
noncomputable def muWeight (G : SimpleGraph V) (ω : Sym2 V → ℕ) (x : V) : ℕ :=
  sSup ((fun y ↦ ω s(x, y)) '' G.neighborSet x)

/-- Definitional unfolding of `muWeight`. -/
theorem muWeight_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (x : V) :
    muWeight G ω x = sSup ((fun y ↦ ω s(x, y)) '' G.neighborSet x) := by
  rfl

/-- Every edge incident to `x` has weight at most `muWeight G ω x` when `V` is finite. -/
theorem le_muWeight_of_adj [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} {x y : V}
    (hxy : G.Adj x y) : ω s(x, y) ≤ muWeight G ω x :=
  le_csSup ((G.neighborSet x).toFinite.image _).bddAbove ⟨y, hxy, rfl⟩

/-- `muWeight G ω x ≤ m` iff every neighbor `y` of `x` satisfies `ω s(x, y) ≤ m` when `V` is
finite. -/
theorem muWeight_le_iff [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} {x : V} {m : ℕ} :
    muWeight G ω x ≤ m ↔ ∀ y : V, G.Adj x y → ω s(x, y) ≤ m := by
  refine ⟨fun h y hy ↦ (le_muWeight_of_adj hy).trans h, fun h ↦ ?_⟩
  rw [muWeight_def]
  exact csSup_le' (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

/-- Deleting a vertex `y` does not increase `muWeight` at any remaining vertex `v`. -/
theorem muWeight_induce_compl_singleton_le [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {y v : V} (hv : v ∈ ({y}ᶜ : Set V)) :
    muWeight (G.induce {y}ᶜ) (restrictWeight Subtype.val ω) ⟨v, hv⟩ ≤ muWeight G ω v := by
  rw [muWeight_le_iff]
  rintro ⟨z, hz⟩ hAdj
  rw [restrictWeight_mk]
  exact le_muWeight_of_adj hAdj

/-- When `x` has at least one neighbor and `ω` is positive on edges, `0 < muWeight G ω x`. -/
theorem muWeight_pos [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hpos : IsPosEdgeWeight G ω) {x y : V} (hxy : G.Adj x y) :
    0 < muWeight G ω x :=
  (hpos.pos hxy).trans_le (le_muWeight_of_adj hxy)

/-- The rooted weighted edge ideal `(v^m, I(G_ω))` in `MvPolynomial V K`. -/
noncomputable def rootedWeightedEdgeIdeal (K : Type*) [CommSemiring K] (G : SimpleGraph V)
    (ω : Sym2 V → ℕ) (v : V) (m : ℕ) : Ideal (MvPolynomial V K) :=
  Ideal.span {(MvPolynomial.X v : MvPolynomial V K) ^ m} ⊔ weightedGraphEdgeIdeal K G ω

/-- Definitional unfolding of `rootedWeightedEdgeIdeal`. -/
theorem rootedWeightedEdgeIdeal_def (K : Type*) [CommSemiring K] (G : SimpleGraph V)
    (ω : Sym2 V → ℕ) (v : V) (m : ℕ) :
    rootedWeightedEdgeIdeal K G ω v m =
      Ideal.span {(MvPolynomial.X v : MvPolynomial V K) ^ m} ⊔ weightedGraphEdgeIdeal K G ω := by
  rfl

/-- `Ideal.span {X v ^ m}` is a monomial ideal. -/
private lemma isMonomialIdeal_span_X_pow (K : Type*) [CommSemiring K] (v : V) (m : ℕ) :
    MvPolynomial.IsMonomialIdeal
      (Ideal.span {(MvPolynomial.X v : MvPolynomial V K) ^ m}) := by
  rw [MvPolynomial.X_pow_eq_monomial]
  have him : Ideal.span {(MvPolynomial.monomial (Finsupp.single v m) (1 : K))} =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        {Finsupp.single v m}) := by
    rw [Set.image_singleton]
  rw [him]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- `rootedWeightedEdgeIdeal K G ω v m` is always a monomial ideal. -/
theorem isMonomialIdeal_rootedWeightedEdgeIdeal (K : Type*) [CommSemiring K]
    (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v : V) (m : ℕ) :
    MvPolynomial.IsMonomialIdeal (rootedWeightedEdgeIdeal K G ω v m) :=
  (isMonomialIdeal_span_X_pow K v m).sup (isMonomialIdeal_weightedGraphEdgeIdeal K G ω)

/-- Monomial-generator description of `rootedWeightedEdgeIdeal K G ω v m`. -/
theorem rootedWeightedEdgeIdeal_eq_span_monomial (K : Type*) [CommSemiring K]
    (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v : V) (m : ℕ) :
    rootedWeightedEdgeIdeal K G ω v m =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        (insert (Finsupp.single v m)
          {α : V →₀ ℕ | ∃ a b : V, G.Adj a b ∧ α = weightedSymEdgeExponent ω a b})) := by
  rw [rootedWeightedEdgeIdeal_def, weightedGraphEdgeIdeal_eq_span_monomial,
    MvPolynomial.X_pow_eq_monomial,
    show Ideal.span {(MvPolynomial.monomial (Finsupp.single v m) (1 : K))} =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        {Finsupp.single v m}) by rw [Set.image_singleton],
    ← Ideal.span_union, ← Set.image_union, Set.singleton_union]

/-- Exact minimal monomial generating set of `rootedWeightedEdgeIdeal K G ω v m` when
`1 ≤ m` and `ω` is positive on edges. -/
theorem minimalMonomialExponents_rootedWeightedEdgeIdeal (K : Type*) [CommSemiring K]
    [Nontrivial K] {G : SimpleGraph V} {ω : Sym2 V → ℕ} (hpos : IsPosEdgeWeight G ω)
    (v : V) {m : ℕ} (hm : 1 ≤ m) :
    MvPolynomial.minimalMonomialExponents (rootedWeightedEdgeIdeal K G ω v m) =
      insert (Finsupp.single v m)
        {α : V →₀ ℕ | ∃ a b : V, G.Adj a b ∧
          ((a ≠ v ∧ b ≠ v) ∨ ω s(a, b) < m) ∧ α = weightedSymEdgeExponent ω a b} := by
  classical
  symm
  let B : Set (V →₀ ℕ) := insert (Finsupp.single v m)
    {α : V →₀ ℕ | ∃ a b : V, G.Adj a b ∧
      ((a ≠ v ∧ b ≠ v) ∨ ω s(a, b) < m) ∧ α = weightedSymEdgeExponent ω a b}
  change B = MvPolynomial.minimalMonomialExponents (rootedWeightedEdgeIdeal K G ω v m)
  refine (isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m).eq_minimalMonomialExponents_iff.mpr
    ⟨?_, ?_⟩
  · rintro α hα β hβ hne hle
    rcases hα with rfl | ⟨a₁, b₁, hab₁, _, rfl⟩
    · rcases hβ with h_eq | ⟨a₂, b₂, hab₂, hc₂, rfl⟩
      · exact hne h_eq.symm
      · have hle_v := hle v
        rw [Finsupp.single_eq_same] at hle_v
        rcases hc₂ with ⟨ha₂v, hb₂v⟩ | hlt
        · rw [weightedSymEdgeExponent_apply_of_ne ω ha₂v.symm hb₂v.symm] at hle_v
          omega
        · by_cases ha₂v : a₂ = v
          · subst ha₂v
            rw [weightedSymEdgeExponent_apply_left hab₂.ne] at hle_v
            omega
          · by_cases hb₂v : b₂ = v
            · subst hb₂v
              rw [weightedSymEdgeExponent_apply_right hab₂.ne] at hle_v
              omega
            · rw [weightedSymEdgeExponent_apply_of_ne ω (Ne.symm ha₂v) (Ne.symm hb₂v)] at hle_v
              omega
    · have ha₁_pos : 0 < ω s(a₁, b₁) := hpos.pos hab₁
      have ha₁_supp : a₁ ∈ (weightedSymEdgeExponent ω a₁ b₁).support := by
        rw [Finsupp.mem_support_iff, weightedSymEdgeExponent_apply_left hab₁.ne]
        omega
      have hb₁_supp : b₁ ∈ (weightedSymEdgeExponent ω a₁ b₁).support := by
        rw [Finsupp.mem_support_iff, weightedSymEdgeExponent_apply_right hab₁.ne]
        omega
      rcases hβ with rfl | ⟨a₂, b₂, hab₂, _, rfl⟩
      · have hsub : (weightedSymEdgeExponent ω a₁ b₁).support ⊆ ({v} : Finset V) := by
          intro x hx
          rw [Finset.mem_singleton]
          by_contra hxv
          have hx0 := hle x
          rw [Finsupp.single_eq_of_ne hxv] at hx0
          rw [Finsupp.mem_support_iff] at hx
          omega
        have ha₁v : a₁ = v := Finset.mem_singleton.mp (hsub ha₁_supp)
        have hb₁v : b₁ = v := Finset.mem_singleton.mp (hsub hb₁_supp)
        exact hab₁.ne (ha₁v.trans hb₁v.symm)
      · have hsupp : (weightedSymEdgeExponent ω a₁ b₁).support ⊆
            (weightedSymEdgeExponent ω a₂ b₂).support := fun x hx ↦ by
          rw [Finsupp.mem_support_iff] at hx ⊢
          have := hle x
          omega
        have in_pair : ∀ x ∈ (weightedSymEdgeExponent ω a₂ b₂).support, x = a₂ ∨ x = b₂ := by
          intro x hx
          rw [Finsupp.mem_support_iff] at hx
          by_contra! hnot
          exact hx (weightedSymEdgeExponent_apply_of_ne ω hnot.1 hnot.2)
        rcases in_pair a₁ (hsupp ha₁_supp) with rfl | rfl <;>
          rcases in_pair b₁ (hsupp hb₁_supp) with hveq | hveq
        · exact hab₁.ne hveq.symm
        · rw [hveq] at hne; exact hne rfl
        · rw [hveq, weightedSymEdgeExponent_symm] at hne; exact hne rfl
        · exact hab₁.ne hveq.symm
  · refine le_antisymm ?_ ?_
    · rw [rootedWeightedEdgeIdeal_eq_span_monomial, Ideal.span_le]
      rintro m_el ⟨α, hα, rfl⟩
      rcases hα with rfl | ⟨a, b, hab, rfl⟩
      · exact Ideal.subset_span ⟨Finsupp.single v m, Or.inl rfl, rfl⟩
      · by_cases hdom : ((a ≠ v ∧ b ≠ v) ∨ ω s(a, b) < m)
        · exact Ideal.subset_span ⟨weightedSymEdgeExponent ω a b,
            Or.inr ⟨a, b, hab, hdom, rfl⟩, rfl⟩
        · push Not at hdom
          rcases hdom with ⟨h_or, hm_le⟩
          have hle_v : Finsupp.single v m ≤ weightedSymEdgeExponent ω a b := fun z ↦ by
            by_cases hzv : z = v
            · subst hzv
              rw [Finsupp.single_eq_same]
              rcases eq_or_ne a z with rfl | haz
              · rwa [weightedSymEdgeExponent_apply_left hab.ne]
              · have hbz : b = z := h_or haz
                subst hbz
                rw [weightedSymEdgeExponent_apply_right hab.ne]
                exact hm_le
            · rw [Finsupp.single_eq_of_ne hzv]
              exact Nat.zero_le _
          have hmem_v : MvPolynomial.monomial (Finsupp.single v m) (1 : K) ∈
              Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' B) :=
            Ideal.subset_span ⟨Finsupp.single v m, Or.inl rfl, rfl⟩
          exact MvPolynomial.monomial_one_mem_of_le hle_v hmem_v
    · rw [Ideal.span_le]
      rintro m_el ⟨α, hα, rfl⟩
      rw [rootedWeightedEdgeIdeal_eq_span_monomial]
      rcases hα with rfl | ⟨a, b, hab, _, rfl⟩
      · exact Ideal.subset_span ⟨Finsupp.single v m, Or.inl rfl, rfl⟩
      · exact Ideal.subset_span ⟨weightedSymEdgeExponent ω a b, Or.inr ⟨a, b, hab, rfl⟩, rfl⟩

/-- When `muWeight G ω v < m`, every edge exponent is minimal in
`rootedWeightedEdgeIdeal K G ω v m`. -/
theorem minimalMonomialExponents_rootedWeightedEdgeIdeal_of_lt [Finite V] (K : Type*)
    [CommSemiring K] [Nontrivial K] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hpos : IsPosEdgeWeight G ω) {v : V} {m : ℕ} (hm : muWeight G ω v < m) :
    MvPolynomial.minimalMonomialExponents (rootedWeightedEdgeIdeal K G ω v m) =
      insert (Finsupp.single v m)
        {α : V →₀ ℕ | ∃ a b : V, G.Adj a b ∧ α = weightedSymEdgeExponent ω a b} := by
  have hm1 : 1 ≤ m := by omega
  rw [minimalMonomialExponents_rootedWeightedEdgeIdeal K hpos v hm1]
  congr 1; ext α
  constructor
  · rintro ⟨a, b, hab, _, rfl⟩; exact ⟨a, b, hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, hab, ?_, rfl⟩
    by_cases hav : a = v
    · subst hav; exact Or.inr ((le_muWeight_of_adj hab).trans_lt hm)
    · by_cases hbv : b = v
      · subst hbv
        rw [Sym2.eq_swap (a := a)]
        exact Or.inr ((le_muWeight_of_adj hab.symm).trans_lt hm)
      · exact Or.inl ⟨hav, hbv⟩

/-- Membership of a monomial avoiding `y ≠ v` in `(rootedWeightedEdgeIdeal K G ω v m) ^ t`
reduces to the induced subgraph `G.induce {y}ᶜ`. -/
theorem mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff (K : Type*) [CommSemiring K]
    [Nontrivial K] {G : SimpleGraph V} {ω : Sym2 V → ℕ} (hpos : IsPosEdgeWeight G ω) {y v : V}
    (hyv : y ≠ v) (m : ℕ) {β : V →₀ ℕ} (hβy : β y = 0) (t : ℕ) :
    MvPolynomial.monomial β (1 : K) ∈ rootedWeightedEdgeIdeal K G ω v m ^ t ↔
      MvPolynomial.monomial (β.subtypeDomain (· ∈ ({y}ᶜ : Set V))) (1 : K) ∈
        rootedWeightedEdgeIdeal K (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
          ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ m ^ t := by
  classical
  set U : Set V := {y}ᶜ
  set v' : U := ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩
  set J := rootedWeightedEdgeIdeal K G ω v m
  set J' := rootedWeightedEdgeIdeal K (G.induce U) (restrictWeight Subtype.val ω) v' m
  have hJ : MvPolynomial.IsMonomialIdeal J := isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m
  have hJ' : MvPolynomial.IsMonomialIdeal J' :=
    isMonomialIdeal_rootedWeightedEdgeIdeal K (G.induce U) (restrictWeight Subtype.val ω) v' m
  have hmap_le : J'.map (MvPolynomial.rename (Subtype.val : U → V)) ≤ J := by
    dsimp only [J, J']
    rw [rootedWeightedEdgeIdeal_def, rootedWeightedEdgeIdeal_def, Ideal.map_sup, Ideal.map_span,
      Set.image_singleton, map_pow, MvPolynomial.rename_X, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · rw [weightedGraphEdgeIdeal_induce_map, Ideal.span_le]
      rintro _ ⟨a, _, b, _, hab, rfl⟩
      exact Ideal.mem_sup_right (weightedSymEdgeMonomial_mem K hab)
  constructor
  · intro hβ_mem
    have hβ_pow := hJ.mem_monomialUpperSet_pow_iff.mp
      (MvPolynomial.mem_monomialUpperSet_iff.mpr hβ_mem)
    obtain ⟨f, hf, hfle⟩ := hβ_pow
    rw [← MvPolynomial.mem_monomialUpperSet_iff, hJ'.mem_monomialUpperSet_pow_iff]
    refine ⟨fun j ↦ (f j).subtypeDomain (· ∈ U), fun j ↦ ?_, fun u ↦ ?_⟩
    · have hfj := hf j
      change f j ∈ MvPolynomial.monomialUpperSet (rootedWeightedEdgeIdeal K G ω v m) at hfj
      rw [MvPolynomial.mem_monomialUpperSet_iff, rootedWeightedEdgeIdeal_eq_span_monomial,
        MvPolynomial.mem_ideal_span_monomial_image] at hfj
      have hsupp : f j ∈ (MvPolynomial.monomial (f j) (1 : K)).support := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
      obtain ⟨α, hα, hαle⟩ := hfj (f j) hsupp
      rcases hα with rfl | ⟨a, b, hab, rfl⟩
      · have hle_sub : Finsupp.single v' m ≤ (f j).subtypeDomain (· ∈ U) := fun w ↦ by
          simp only [Finsupp.subtypeDomain_apply]
          by_cases hwv : w = v'
          · subst hwv
            rw [Finsupp.single_eq_same]
            have := hαle v
            rwa [Finsupp.single_eq_same] at this
          · rw [Finsupp.single_eq_of_ne hwv]
            exact Nat.zero_le _
        rw [MvPolynomial.mem_monomialUpperSet_iff]
        refine MvPolynomial.monomial_one_mem_of_le hle_sub ?_
        rw [← MvPolynomial.X_pow_eq_monomial]
        exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · have hf_le_β : f j ≤ β := fun x ↦ by
          have hsum_apply : ∀ (s : Finset (Fin t)) (g : Fin t → V →₀ ℕ) (x : V),
              (∑ k ∈ s, g k) x = ∑ k ∈ s, g k x := fun s g x ↦
            map_sum (Finsupp.lapply x : (V →₀ ℕ) →ₗ[ℕ] ℕ) g s
          have h1 : f j x ≤ (∑ k : Fin t, f k) x := by
            rw [hsum_apply]
            exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (f k x)) (Finset.mem_univ j)
          exact h1.trans (hfle x)
        have hαy : weightedSymEdgeExponent ω a b y ≤ 0 := hβy ▸ (hαle y).trans (hf_le_β y)
        have hau : a ∈ U := by
          intro hya; subst hya
          have := hpos.pos hab
          have := weightedSymEdgeExponent_apply_left hab.ne (ω := ω)
          omega
        have hbu : b ∈ U := by
          intro hyb; subst hyb
          have := hpos.pos hab
          have := weightedSymEdgeExponent_apply_right hab.ne (ω := ω)
          omega
        have hle_sub : weightedSymEdgeExponent (restrictWeight Subtype.val ω) ⟨a, hau⟩ ⟨b, hbu⟩ ≤
            (f j).subtypeDomain (· ∈ U) := fun w ↦ by
          simp only [Finsupp.subtypeDomain_apply, weightedSymEdgeExponent_def, Finsupp.add_apply,
            restrictWeight_mk]
          by_cases hwa : w = ⟨a, hau⟩
          · subst hwa
            have hwb : (⟨a, hau⟩ : U) ≠ ⟨b, hbu⟩ := fun h ↦ hab.ne (congr_arg Subtype.val h)
            rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwb, add_zero]
            have hle_a := hαle a
            rwa [weightedSymEdgeExponent_apply_left hab.ne] at hle_a
          · by_cases hwb : w = ⟨b, hbu⟩
            · subst hwb
              rw [Finsupp.single_eq_of_ne hwa, Finsupp.single_eq_same, zero_add]
              have hle_b := hαle b
              rwa [weightedSymEdgeExponent_apply_right hab.ne] at hle_b
            · rw [Finsupp.single_eq_of_ne hwa, Finsupp.single_eq_of_ne hwb]
              exact Nat.zero_le _
        rw [MvPolynomial.mem_monomialUpperSet_iff]
        refine MvPolynomial.monomial_one_mem_of_le hle_sub ?_
        rw [← weightedSymEdgeMonomial_eq_monomial]
        exact Ideal.mem_sup_right
          (weightedSymEdgeMonomial_mem K (show (G.induce U).Adj ⟨a, hau⟩ ⟨b, hbu⟩ from hab))
    · have hsum_apply : ∀ (s : Finset (Fin t)) (g : Fin t → U →₀ ℕ) (w : U),
          (∑ k ∈ s, g k) w = ∑ k ∈ s, g k w := fun s g w ↦
        map_sum (Finsupp.lapply w : (U →₀ ℕ) →ₗ[ℕ] ℕ) g s
      have hsum_apply' : ∀ (s : Finset (Fin t)) (g : Fin t → V →₀ ℕ) (x : V),
          (∑ k ∈ s, g k) x = ∑ k ∈ s, g k x := fun s g x ↦
        map_sum (Finsupp.lapply x : (V →₀ ℕ) →ₗ[ℕ] ℕ) g s
      rw [hsum_apply]
      simpa only [Finsupp.subtypeDomain_apply, ← hsum_apply'] using hfle u.1
  · intro hsub_mem
    have hmap_mem : MvPolynomial.monomial β (1 : K) ∈
        (J' ^ t).map (MvPolynomial.rename (Subtype.val : U → V)) := by
      rw [← MvPolynomial.mem_monomialUpperSet_iff,
        mem_monomialUpperSet_map_rename_val_iff (hJ'.pow t), MvPolynomial.mem_monomialUpperSet_iff]
      exact hsub_mem
    have hpow_le : (J' ^ t).map (MvPolynomial.rename (Subtype.val : U → V)) ≤ J ^ t := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hmap_le t
    exact hpow_le hmap_mem

end MuWeightAndRootedIdeal

section SRootLeafDeletion

variable {V : Type*}

/-- Every star graph centered at `v` has `sRoot G ω v = 0`. -/
theorem sRoot_eq_zero_of_isStarAt [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V}
    (hstar : IsStarAt G v) : sRoot G ω v = 0 := by
  rw [sRoot_def, Set.ncard_eq_zero (s := {w : V | IsSpecialVertexOfRoot G ω v w})
    (Set.toFinite _)]
  ext w
  simp only [Set.mem_ofPred_eq, isSpecialVertexOfRoot_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨u, p, hp, hp_len, -, -⟩
  have hadj01 := p.adj_getVert_succ (i := 0) (by omega)
  have h0_ne_v : p.getVert 0 ≠ v := by
    intro h0v
    have hinj := hp.getVert_injOn (by simp) (by simp) (h0v.trans p.getVert_length.symm)
    omega
  have h1_ne_v : p.getVert 1 ≠ v := by
    intro h1v
    have hinj := hp.getVert_injOn (by simp; omega) (by simp) (h1v.trans p.getVert_length.symm)
    omega
  rcases isStarAt_iff.mp hstar hadj01 with h0 | h1
  · exact h0_ne_v h0
  · exact h1_ne_v h1

/-- A leaf `y` is never a special vertex of `(G, ω, v)`. -/
theorem not_isSpecialVertexOfRoot_of_isLeaf {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v y : V}
    (hy : G.IsLeaf y) : ¬ IsSpecialVertexOfRoot G ω v y := by
  intro h
  rcases isSpecialVertexOfRoot_iff.mp h with ⟨u, p, hp, hp_len, rfl, -⟩
  have hadj01 := p.adj_getVert_succ (i := 0) (by omega)
  have hadj12 := p.adj_getVert_succ (i := 1) (by omega)
  have h02 : p.getVert 0 = p.getVert 2 := hy.eq_of_adj hadj01.symm hadj12
  have hinj := hp.getVert_injOn (by simp) (by simp; omega) h02
  omega

/-- Deleting a non-root leaf `y ≠ v` preserves `IsSpecialVertexOfRoot` at every vertex other than
the unique neighbor `x` of `y`, and characterizes it at `x`. -/
theorem isSpecialVertexOfRoot_induce_compl_singleton_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {v y x : V} (hy : G.IsLeaf y) (hyx : G.Adj y x) (hyv : y ≠ v) (z : ({y}ᶜ : Set V)) :
    IsSpecialVertexOfRoot G ω v z.1 ↔
      IsSpecialVertexOfRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ z ∨
      (z.1 = x ∧ x ≠ v ∧ ∃ q : G.Walk x v, q.IsPath ∧ 1 ≤ q.length ∧
        ω s(y, x) = ω s(x, q.snd)) := by
  classical
  let U : Set V := {y}ᶜ
  let v' : U := ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩
  let φ : G.induce U →g G := (SimpleGraph.Embedding.induce U).toHom
  have h_fwd : IsSpecialVertexOfRoot (G.induce U) (restrictWeight Subtype.val ω) v' z →
      IsSpecialVertexOfRoot G ω v z.1 := by
    intro h
    rcases isSpecialVertexOfRoot_iff.mp h with ⟨u, q, hq, hq_len, hq1, hq_eq⟩
    let p : G.Walk u.1 v := (q.map φ).copy rfl rfl
    refine isSpecialVertexOfRoot_iff.mpr ⟨u.1, p, ?_, ?_, ?_, ?_⟩
    · have hq_map : (q.map φ).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact hq.support_nodup.map Subtype.val_injective
      exact (SimpleGraph.Walk.isPath_copy (q.map φ) rfl rfl).mpr hq_map
    · change 2 ≤ ((q.map φ).copy rfl rfl).length
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
      exact hq_len
    · change ((q.map φ).copy rfl rfl).getVert 1 = z.1
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
      exact congr_arg Subtype.val hq1
    · change ω s(((q.map φ).copy rfl rfl).getVert 0, ((q.map φ).copy rfl rfl).getVert 1) =
        ω s(((q.map φ).copy rfl rfl).getVert 1, ((q.map φ).copy rfl rfl).getVert 2)
      have hφ_val (w : U) : φ w = w.1 := rfl
      simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map, hφ_val]
      simpa only [restrictWeight_mk] using hq_eq
  constructor
  · intro h
    rcases isSpecialVertexOfRoot_iff.mp h with ⟨u, p, hp, hp_len, hp1, hp_eq⟩
    by_cases hy_mem : y ∈ p.support
    · obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_mem
      have hi0 : i = 0 := by
        by_contra hi_ne
        have hi_lt : i < p.length := by
          by_contra hi_end
          have hie : i = p.length := by omega
          subst hie
          exact hyv (hi_eq.symm.trans p.getVert_length)
        have hprev := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at hprev
        have hnext := p.adj_getVert_succ (i := i) hi_lt
        have heq_nb := hy.eq_of_adj (hi_eq ▸ hprev.symm) (hi_eq ▸ hnext)
        have hinj := hp.getVert_injOn (by simp; omega) (by simp; omega) heq_nb
        omega
      subst hi0
      have huy : u = y := p.getVert_zero.symm.trans hi_eq
      rcases huy with rfl
      cases p with
      | nil => simp at hp_len
      | cons h0 q0 =>
        rename_i w
        have hwx : w = x := hy.eq_of_adj h0 hyx
        rcases hwx with rfl
        have h1_eq : (SimpleGraph.Walk.cons h0 q0).getVert 1 = w := q0.getVert_zero
        have hz_eq_x : z.1 = w := hp1.symm.trans h1_eq
        have hxv : w ≠ v := by
          intro heq
          have hp_path := hp
          have hlen1 : (SimpleGraph.Walk.cons h0 q0).getVert 1 =
              (SimpleGraph.Walk.cons h0 q0).getVert (SimpleGraph.Walk.cons h0 q0).length :=
            h1_eq.trans (heq.trans (SimpleGraph.Walk.cons h0 q0).getVert_length.symm)
          have hinj := hp_path.getVert_injOn (by simp) (by simp) hlen1
          change 1 = q0.length + 1 at hinj
          simp at hp_len
          omega
        refine Or.inr ⟨hz_eq_x, hxv, q0, hp.of_cons, ?_, ?_⟩
        · simp only [SimpleGraph.Walk.length_cons] at hp_len
          omega
        · have h0' : (SimpleGraph.Walk.cons h0 q0).getVert 0 = u := rfl
          have h2' : (SimpleGraph.Walk.cons h0 q0).getVert 2 = q0.snd := by
            cases q0 with
            | nil => simp at hp_len
            | cons _ _ => rfl
          rwa [h0', h1_eq, h2'] at hp_eq
    · have hp_in_U : ∀ w ∈ p.support, w ∈ U := fun w hw hwy ↦ hy_mem (hwy ▸ hw)
      let p' : (G.induce U).Walk ⟨u, hp_in_U u p.start_mem_support⟩ v' := p.induce U hp_in_U
      have hmap_eq : p'.map φ = p := p.map_induce hp_in_U
      have hp'_path : p'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hnodup : (p'.map φ).support.Nodup := by rw [hmap_eq]; exact hp.support_nodup
        rw [SimpleGraph.Walk.support_map] at hnodup
        exact hnodup.of_map
      have hp'_len : p'.length = p.length :=
        (SimpleGraph.Walk.length_map φ p').symm.trans (congr_arg SimpleGraph.Walk.length hmap_eq)
      have hp'_get (k : ℕ) : (p'.getVert k).1 = p.getVert k := by
        change φ (p'.getVert k) = p.getVert k
        rw [← SimpleGraph.Walk.getVert_map (f := φ) (p := p') k, hmap_eq]
        rfl
      refine Or.inl (isSpecialVertexOfRoot_iff.mpr ⟨⟨u, hp_in_U u p.start_mem_support⟩, p',
        hp'_path, hp'_len ▸ hp_len, Subtype.ext ((hp'_get 1).trans hp1), ?_⟩)
      simpa only [restrictWeight_mk, hp'_get 0, hp'_get 1, hp'_get 2] using hp_eq
  · rintro (h | ⟨hzx, hxv, q, hq, hq_len, hq_eq⟩)
    · exact h_fwd h
    · have hy_not_q : y ∉ q.support := by
        intro hyq
        obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hyq
        by_cases hi0 : i = 0
        · subst hi0; exact hyx.ne (q.getVert_zero.symm.trans hi_eq).symm
        · have hi_lt : i < q.length := by
            by_contra hi_end
            have hie : i = q.length := by omega
            subst hie
            exact hyv (hi_eq.symm.trans q.getVert_length)
          have hprev := q.adj_getVert_succ (i := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at hprev
          have hnext := q.adj_getVert_succ (i := i) hi_lt
          have heq_nb := hy.eq_of_adj (hi_eq ▸ hprev.symm) (hi_eq ▸ hnext)
          have hinj := hq.getVert_injOn (by simp; omega) (by simp; omega) heq_nb
          omega
      let p : G.Walk y v := SimpleGraph.Walk.cons hyx q
      have h0 : p.getVert 0 = y := rfl
      have h1 : p.getVert 1 = x := q.getVert_zero
      have h2 : p.getVert 2 = q.snd := by
        cases q with
        | nil => simp at hq_len
        | cons _ _ => rfl
      refine isSpecialVertexOfRoot_iff.mpr
        ⟨y, p, SimpleGraph.Walk.IsPath.cons hq hy_not_q, ?_, h1.trans hzx.symm, ?_⟩
      · change q.length + 1 ≥ 2; omega
      · rw [h0, h1, h2]
        exact hq_eq

private lemma sRoot_induce_compl_singleton_eq_of_iff {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} {v y : V} (hy : G.IsLeaf y) (hyv : y ≠ v)
    (hiff : ∀ z : ({y}ᶜ : Set V), IsSpecialVertexOfRoot G ω v z.1 ↔
      IsSpecialVertexOfRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ z) :
    sRoot G ω v =
      sRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ := by
  rw [sRoot_def, sRoot_def]
  refine (Set.ncard_congr (fun z _ ↦ z.1) ?_ ?_ ?_).symm
  · intro z hz
    exact (hiff z).mpr hz
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    have hwy : w ≠ y := fun heq ↦ not_isSpecialVertexOfRoot_of_isLeaf hy (heq ▸ hw)
    exact ⟨⟨w, hwy⟩, (hiff ⟨w, hwy⟩).mp hw, rfl⟩

/-- Deleting a leaf `y` adjacent to the root `v` never changes `sRoot`. -/
theorem sRoot_induce_compl_singleton_eq_of_eq_root {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {v y : V} (hy : G.IsLeaf y) (hyv : G.Adj y v) :
    sRoot G ω v =
      sRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.ne.symm⟩ := by
  refine sRoot_induce_compl_singleton_eq_of_iff hy hyv.ne fun z ↦ ?_
  rw [isSpecialVertexOfRoot_induce_compl_singleton_iff hy hyv hyv.ne z]
  simp

/-- Deleting a non-root leaf `y ≠ v` with unique neighbor `x ≠ v` preserves `sRoot` when `ω(y, x)`
is strictly less than the first edge weight on the simple path `x → v`. -/
theorem sRoot_induce_compl_singleton_eq_of_lt {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hacyc : G.IsAcyclic) {v y x : V} (hy : G.IsLeaf y) (hyx : G.Adj y x) (hyv : y ≠ v)
    {q : G.Walk x v} (hq : q.IsPath) (hlt : ω s(y, x) < ω s(x, q.snd)) :
    sRoot G ω v =
      sRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ := by
  refine sRoot_induce_compl_singleton_eq_of_iff hy hyv fun z ↦ ?_
  rw [isSpecialVertexOfRoot_induce_compl_singleton_iff hy hyx hyv z]
  refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
  rintro ⟨_, _, q', hq', -, hq'eq⟩
  have heq : q' = q := Subtype.mk.inj <|
    hacyc.subsingleton_path x v |>.elim ⟨q', hq'⟩ ⟨q, hq⟩
  subst heq
  omega

/-- Deleting a non-root leaf `y ≠ v` preserves `sRoot` when `x` already has another neighbor
`r ≠ y, q.snd` with `ω(r, x) = ω(x, q.snd)`. -/
theorem sRoot_induce_compl_singleton_eq_of_other_adj {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hacyc : G.IsAcyclic) {v y x r : V} (hy : G.IsLeaf y) (hyx : G.Adj y x)
    (hyv : y ≠ v) (hxv : x ≠ v) (hrx : G.Adj r x) (hry : r ≠ y) {q : G.Walk x v} (hq : q.IsPath)
    (hr_snd : r ≠ q.snd) (heq_w : ω s(r, x) = ω s(x, q.snd)) :
    sRoot G ω v =
      sRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ := by
  let U : Set V := {y}ᶜ
  let v' : U := ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩
  have h_spec_x : IsSpecialVertexOfRoot (G.induce U) (restrictWeight Subtype.val ω) v'
      ⟨x, hyx.ne.symm⟩ := by
    have hr_not_q : r ∉ q.support := fun hm ↦ hr_snd (hacyc.eq_snd_of_adj_start hq hrx.symm hm)
    let p : G.Walk r v := SimpleGraph.Walk.cons hrx q
    have hp : p.IsPath := SimpleGraph.Walk.IsPath.cons hq hr_not_q
    have hp_in_U : ∀ w ∈ p.support, w ∈ U := by
      intro w hw hwy
      rw [hwy] at hw
      rcases List.mem_cons.mp hw with hwy' | hwq
      · exact hry hwy'.symm
      · have hqy : y ∉ q.support := by
          intro hm
          obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
          by_cases hi0 : i = 0
          · subst hi0; exact hyx.ne (q.getVert_zero.symm.trans hi_eq).symm
          · have hi_lt : i < q.length := by
              by_contra hi_end
              have hie : i = q.length := by omega
              subst hie
              exact hyv (hi_eq.symm.trans q.getVert_length)
            have hprev := q.adj_getVert_succ (i := i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at hprev
            have hnext := q.adj_getVert_succ (i := i) hi_lt
            have heq_nb := hy.eq_of_adj (hi_eq ▸ hprev.symm) (hi_eq ▸ hnext)
            have hinj := hq.getVert_injOn (by simp; omega) (by simp; omega) heq_nb
            omega
        exact hqy hwq
    let φ : G.induce U →g G := (SimpleGraph.Embedding.induce U).toHom
    let p' : (G.induce U).Walk ⟨r, hry⟩ v' := p.induce U hp_in_U
    have hmap_eq : p'.map φ = p := p.map_induce hp_in_U
    have hp'_path : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnodup : (p'.map φ).support.Nodup := by rw [hmap_eq]; exact hp.support_nodup
      rw [SimpleGraph.Walk.support_map] at hnodup
      exact hnodup.of_map
    have hq_ne : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hxv
    have hq_pos : 1 ≤ q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_ne
    have hp'_len : 2 ≤ p'.length := by
      have hp_len : p'.length = p.length :=
        (SimpleGraph.Walk.length_map φ p').symm.trans (congr_arg SimpleGraph.Walk.length hmap_eq)
      have hp_q : p.length = q.length + 1 := rfl
      omega
    have hp'_get (k : ℕ) : (p'.getVert k).1 = p.getVert k := by
      change φ (p'.getVert k) = p.getVert k
      rw [← SimpleGraph.Walk.getVert_map (f := φ) (p := p') k, hmap_eq]
      rfl
    have hp0 : p.getVert 0 = r := rfl
    have hp1 : p.getVert 1 = x := q.getVert_zero
    have hp2 : p.getVert 2 = q.snd := by
      cases q with
      | nil => simp at hq_pos
      | cons _ _ => rfl
    refine isSpecialVertexOfRoot_iff.mpr
      ⟨⟨r, hry⟩, p', hp'_path, hp'_len, Subtype.ext ((hp'_get 1).trans hp1), ?_⟩
    simpa only [restrictWeight_mk, hp'_get 0, hp'_get 1, hp'_get 2, hp0, hp1, hp2] using heq_w
  refine sRoot_induce_compl_singleton_eq_of_iff hy hyv fun z ↦ ?_
  rw [isSpecialVertexOfRoot_induce_compl_singleton_iff hy hyx hyv z]
  refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
  rintro ⟨hzx, -⟩
  have hzx' : z = ⟨x, hyx.ne.symm⟩ := Subtype.ext hzx
  exact hzx' ▸ h_spec_x

/-- Deleting a non-root leaf `y ≠ v` with `N_G(x) = {q.snd, y}` and `ω(y, x) = ω(x, q.snd)`
decreases `sRoot` by exactly `1`. -/
theorem sRoot_induce_compl_singleton_add_one [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hacyc : G.IsAcyclic) {v y x : V} (hy : G.IsLeaf y) (hyx : G.Adj y x) (hyv : y ≠ v)
    (hxv : x ≠ v) {q : G.Walk x v} (hq : q.IsPath)
    (hnb : ∀ r : V, G.Adj x r → r = q.snd ∨ r = y) (heq_w : ω s(y, x) = ω s(x, q.snd)) :
    sRoot G ω v =
      sRoot (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ + 1 := by
  classical
  let U : Set V := {y}ᶜ
  let v' : U := ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩
  let x' : U := ⟨x, hyx.ne.symm⟩
  let φ : G.induce U →g G := (SimpleGraph.Embedding.induce U).toHom
  have hx_not_in_U : ¬ IsSpecialVertexOfRoot (G.induce U) (restrictWeight Subtype.val ω) v' x' := by
    intro h
    rcases isSpecialVertexOfRoot_iff.mp h with ⟨u, p', hp', hp'_len, hp'1, -⟩
    let p : G.Walk u.1 v := (p'.map φ).copy rfl rfl
    have hp_path : p.IsPath := by
      have hp_map : (p'.map φ).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact hp'.support_nodup.map Subtype.val_injective
      exact (SimpleGraph.Walk.isPath_copy (p'.map φ) rfl rfl).mpr hp_map
    have hp_len : 2 ≤ p.length := by
      change 2 ≤ ((p'.map φ).copy rfl rfl).length
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
      exact hp'_len
    have hp1 : p.getVert 1 = x := by
      change ((p'.map φ).copy rfl rfl).getVert 1 = x
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
      exact congr_arg Subtype.val hp'1
    have hadj01 : G.Adj x (p.getVert 0) := by
      have h := p.adj_getVert_succ (i := 0) (by omega)
      rw [hp1] at h
      exact h.symm
    have h0_ne_y : p.getVert 0 ≠ y := by
      have hu : p.getVert 0 = u.1 := p.getVert_zero
      rw [hu]; exact u.2
    have h0_eq : p.getVert 0 = q.snd := (hnb (p.getVert 0) hadj01).resolve_right h0_ne_y
    have hxt : x ∈ p.support := by
      rw [← hp1]
      exact p.getVert_mem_support 1
    let ptail : G.Walk x v := p.dropUntil x hxt
    have hptail_path : ptail.IsPath := hp_path.dropUntil hxt
    have hptail_eq : ptail = q := Subtype.mk.inj <|
      hacyc.subsingleton_path x v |>.elim ⟨ptail, hptail_path⟩ ⟨q, hq⟩
    have hidx1 : p.support.idxOf x = 1 := by
      have hlt : 1 < p.support.length := by rw [p.length_support]; omega
      have hget : p.support[1] = x := by rw [p.support_getElem_eq_getVert hlt, hp1]
      exact hget ▸ hp_path.support_nodup.idxOf_getElem 1 hlt
    have hq_snd_eq : q.snd = p.getVert 2 := by
      rw [← hptail_eq]
      change ptail.getVert 1 = p.getVert 2
      have hdrop := SimpleGraph.Walk.dropUntil_eq_drop p hxt
      have hcon := congr_arg (fun w ↦ w.getVert 1) hdrop
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert, hidx1] at hcon
      simpa [ptail] using hcon
    have h02 : p.getVert 0 = p.getVert 2 := h0_eq.trans hq_snd_eq
    have hinj := hp_path.getVert_injOn (by simp) (by simp; omega) h02
    omega
  have hx_in_G : IsSpecialVertexOfRoot G ω v x := by
    rw [isSpecialVertexOfRoot_induce_compl_singleton_iff hy hyx hyv x']
    have hq_ne : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hxv
    exact Or.inr ⟨rfl, hxv, q, hq, SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_ne, heq_w⟩
  let S : Set V := {w : V | IsSpecialVertexOfRoot G ω v w}
  let S' : Set U := {w : U | IsSpecialVertexOfRoot (G.induce U) (restrictWeight Subtype.val ω) v' w}
  have hS_eq : S = insert x (Subtype.val '' S') := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, S, S']
    constructor
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · have hwy : w ≠ y := fun heq ↦ not_isSpecialVertexOfRoot_of_isLeaf hy (heq ▸ hw)
        have hiff := (isSpecialVertexOfRoot_induce_compl_singleton_iff hy hyx hyv ⟨w, hwy⟩).mp hw
        rcases hiff with hw' | ⟨hwx', -⟩
        · exact Or.inr ⟨⟨w, hwy⟩, hw', rfl⟩
        · exact False.elim (hwx hwx')
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact hx_in_G
      · exact (isSpecialVertexOfRoot_induce_compl_singleton_iff hy hyx hyv u).mpr (Or.inl hu)
  have hx_not_im : x ∉ Subtype.val '' S' := by
    rintro ⟨u, hu, hu_eq⟩
    have hu_eq' : u = x' := Subtype.ext hu_eq
    exact hx_not_in_U (hu_eq' ▸ hu)
  rw [sRoot_def, sRoot_def]
  change S.ncard = S'.ncard + 1
  rw [hS_eq, Set.ncard_insert_of_notMem hx_not_im (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective]

end SRootLeafDeletion

section AssociatedPrimePersistenceAndStar

variable {V : Type*} (K : Type*)

/-- Persistence of associated primes for rooted increasing weighted trees:
for `m ≥ muWeight G ω v` and `1 ≤ t`,
`Ass((v^m, I(G_ω))^t) ⊆ Ass((v^m, I(G_ω))^{t+1})`. -/
theorem associatedPrimes_rootedWeightedEdgeIdeal_pow_mono [Field K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V} (hG : IsRootedIncreasingWeightedTree G ω v)
    {m : ℕ} (hm : muWeight G ω v ≤ m) {t : ℕ} (ht : 1 ≤ t) :
    (rootedWeightedEdgeIdeal K G ω v m ^ t).associatedPrimes ⊆
      (rootedWeightedEdgeIdeal K G ω v m ^ (t + 1)).associatedPrimes := by
  classical
  have hF := Fintype.ofFinite V
  by_cases hcard : 2 ≤ Nat.card V
  · obtain ⟨y, x, hyv, hy_leaf, hyx, hmin_all⟩ := exists_minWeight_nonRoot_leaf hG hcard
    have hm1 : 1 ≤ m := by
      have hv_ne : (G.neighborSet v).Nonempty := by
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
          (by rw [← Nat.card_eq_fintype_card]; omega)
        obtain ⟨w, hw⟩ := exists_ne v
        obtain ⟨p, _⟩ := hG.isTree.connected.exists_isPath v w
        cases p with
        | nil => exact absurd rfl hw
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨w, hw⟩ := hv_ne
      exact (muWeight_pos hG.isPosEdgeWeight hw).trans_le hm
    set J := rootedWeightedEdgeIdeal K G ω v m
    have hJ : MvPolynomial.IsMonomialIdeal J :=
      isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m
    have hminJ := minimalMonomialExponents_rootedWeightedEdgeIdeal K hG.isPosEdgeWeight v hm1
    by_cases hcol_root : x = v ∧ m ≤ ω s(y, x)
    · rcases hcol_root with ⟨hxv_eq, hmy⟩
      have hm_eq : m = ω s(y, x) := by
        have hle_mu := (le_muWeight_of_adj (hxv_eq ▸ hyx.symm)).trans hm
        rw [← hxv_eq, Sym2.eq_swap] at hle_mu
        exact le_antisymm hmy hle_mu
      have hcolon : (J ^ (t + 1)).colon
          ({MvPolynomial.X x ^ m * MvPolynomial.X y ^ 0} : Set (MvPolynomial V K)) = J ^ t := by
        have hsub := colon_pow_monomial_pair_eq_pow_sub_one hJ (x := x) (y := y) (p := m) (q := 0)
          ?_ ?_ ?_ (by omega : 2 ≤ t + 1)
        · simpa only [Nat.add_sub_cancel] using hsub
        · rw [hminJ, Finsupp.single_zero, add_zero, hxv_eq]
          exact Or.inl rfl
        · intro α hα hne
          rw [Finsupp.single_zero, add_zero] at hne
          rw [hminJ] at hα
          rcases hα with rfl | ⟨a, b, hab, hcond, rfl⟩
          · exact False.elim (hne (by rw [hxv_eq]))
          · by_cases hay : a = y
            · have hbx : b = x := hy_leaf.eq_of_adj (hay ▸ hab) hyx
              rw [hay, hbx, hxv_eq] at hcond
              have heq_m : ω s(y, x) = m := hm_eq.symm
              rw [hxv_eq] at heq_m
              simp [heq_m] at hcond
            · by_cases hby : b = y
              · have hax : a = x := hy_leaf.eq_of_adj (hby ▸ hab.symm) hyx
                rw [hax, hby, hxv_eq, Sym2.eq_swap (a := v)] at hcond
                have heq_m : ω s(y, x) = m := hm_eq.symm
                rw [hxv_eq] at heq_m
                simp [heq_m] at hcond
              · exact weightedSymEdgeExponent_apply_of_ne ω (Ne.symm hay) (Ne.symm hby)
        · intro α hα hαx
          rw [hminJ] at hα
          rcases hα with rfl | ⟨a, b, hab, hcond, rfl⟩
          · rw [hxv_eq, Finsupp.single_eq_same]
          · exfalso
            have hm_x : muWeight G ω x ≤ m := hxv_eq.symm ▸ hm
            have hx_or : a = x ∨ b = x := by
              by_contra! hnot
              exact hαx (weightedSymEdgeExponent_apply_of_ne ω hnot.1.symm hnot.2.symm)
            rcases hx_or with rfl | rfl
            · have hle1 : m ≤ ω s(a, b) := hm_eq.symm ▸ hmin_all a b hab
              have hle2 : ω s(a, b) ≤ m := (le_muWeight_of_adj hab).trans hm_x
              rw [← hxv_eq] at hcond
              rcases hcond with ⟨ha_ne, _⟩ | hlt
              · exact ha_ne rfl
              · omega
            · have hle1 : m ≤ ω s(a, b) := hm_eq.symm ▸ hmin_all a b hab
              have hle2 : ω s(a, b) ≤ m := by
                have h := (le_muWeight_of_adj hab.symm).trans hm_x
                rwa [Sym2.eq_swap] at h
              rw [← hxv_eq] at hcond
              rcases hcond with ⟨_, hb_ne⟩ | hlt
              · exact hb_ne rfl
              · omega
      exact associatedPrimes_subset_of_colon_singleton_eq hcolon
    · push Not at hcol_root
      set p := ω s(y, x)
      have hmin_xy : weightedSymEdgeExponent ω x y ∈ MvPolynomial.minimalMonomialExponents J := by
        rw [hminJ]
        refine Or.inr ⟨x, y, hyx.symm, ?_, rfl⟩
        by_cases hxv : x = v
        · subst hxv
          rw [Sym2.eq_swap]
          exact Or.inr (hcol_root rfl)
        · exact Or.inl ⟨hxv, hyv⟩
      have hcolon : (J ^ (t + 1)).colon
          ({MvPolynomial.X x ^ p * MvPolynomial.X y ^ p} : Set (MvPolynomial V K)) = J ^ t := by
        have hsub := colon_pow_monomial_pair_eq_pow_sub_one hJ (x := x) (y := y) (p := p) (q := p)
          ?_ ?_ ?_ (by omega : 2 ≤ t + 1)
        · simpa only [Nat.add_sub_cancel] using hsub
        · convert hmin_xy using 1
          simp only [weightedSymEdgeExponent_def, Sym2.eq_swap (a := x), p]
        · intro α hα hne
          rw [hminJ] at hα
          rcases hα with rfl | ⟨a, b, hab, _, rfl⟩
          · exact Finsupp.single_eq_of_ne hyv
          · by_contra hαy
            have hy_in : y = a ∨ y = b := by
              by_contra! hnot
              exact hαy (weightedSymEdgeExponent_apply_of_ne ω hnot.1 hnot.2)
            rcases hy_in with hay | hby
            · have hbx : b = x := hy_leaf.eq_of_adj (hay ▸ hab) hyx
              exact hne (by
                rw [← hay, hbx, weightedSymEdgeExponent_def, add_comm])
            · have hax : a = x := hy_leaf.eq_of_adj (hby ▸ hab.symm) hyx
              exact hne (by rw [hax, ← hby, weightedSymEdgeExponent_def, Sym2.eq_swap (a := x)])
        · intro α hα hαx
          rw [hminJ] at hα
          rcases hα with rfl | ⟨a, b, hab, _, rfl⟩
          · by_cases hxv : x = v
            · subst hxv
              rw [Finsupp.single_eq_same]
              change ω s(y, x) ≤ m
              rw [Sym2.eq_swap]
              exact (le_muWeight_of_adj hyx.symm).trans hm
            · exact False.elim (hαx (Finsupp.single_eq_of_ne hxv))
          · have hx_in : x = a ∨ x = b := by
              by_contra! hnot
              exact hαx (weightedSymEdgeExponent_apply_of_ne ω hnot.1 hnot.2)
            rcases hx_in with rfl | rfl
            · rw [weightedSymEdgeExponent_apply_left hab.ne]
              exact hmin_all x b hab
            · rw [weightedSymEdgeExponent_apply_right hab.ne]
              exact hmin_all a x hab
      exact associatedPrimes_subset_of_colon_singleton_eq hcolon
  · have hsub : Subsingleton V :=
      (Fintype.card_le_one_iff_subsingleton).mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hG_bot : G = ⊥ := by
      ext a b
      simp [Subsingleton.elim a b]
    have hJ_eq : rootedWeightedEdgeIdeal K G ω v m =
        Ideal.span {(MvPolynomial.X v : MvPolynomial V K) ^ m} := by
      rw [rootedWeightedEdgeIdeal_def, hG_bot, weightedGraphEdgeIdeal_bot, sup_bot_eq]
    rcases eq_or_ne m 0 with rfl | hm0
    · have htop : rootedWeightedEdgeIdeal K G ω v 0 = ⊤ := by
        rw [hJ_eq, pow_zero, Ideal.span_singleton_one]
      rw [htop, Ideal.top_pow, Ideal.top_pow]
    · have hcol : (rootedWeightedEdgeIdeal K G ω v m ^ (t + 1)).colon
          ({(MvPolynomial.X v : MvPolynomial V K) ^ m} : Set (MvPolynomial V K)) =
          rootedWeightedEdgeIdeal K G ω v m ^ t := by
        rw [hJ_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
        have hnz : (MvPolynomial.X v : MvPolynomial V K) ^ m ≠ 0 :=
          pow_ne_zero m (MvPolynomial.X_ne_zero v)
        ext q
        simp only [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have hr' : (q - ((MvPolynomial.X v : MvPolynomial V K) ^ m) ^ t * r) *
              (MvPolynomial.X v : MvPolynomial V K) ^ m = 0 := by
            rw [sub_mul, hr, pow_succ]
            ring
          rcases mul_eq_zero.mp hr' with hsub0 | hxm0
          · exact sub_eq_zero.mp hsub0
          · exact False.elim (hnz hxm0)
        · rintro ⟨r, rfl⟩
          exact ⟨r, by rw [pow_succ]; ring⟩
      exact associatedPrimes_subset_of_colon_singleton_eq hcol

/-- Monotonicity of associated primes across arbitrary powers `1 ≤ t₁ ≤ t₂` for rooted
increasing weighted trees. -/
theorem associatedPrimes_rootedWeightedEdgeIdeal_pow_le [Field K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V} (hG : IsRootedIncreasingWeightedTree G ω v)
    {m : ℕ} (hm : muWeight G ω v ≤ m) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    (rootedWeightedEdgeIdeal K G ω v m ^ t₁).associatedPrimes ⊆
      (rootedWeightedEdgeIdeal K G ω v m ^ t₂).associatedPrimes := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    exact (ih (by omega)).trans
      (associatedPrimes_rootedWeightedEdgeIdeal_pow_mono K hG hm (by omega))

/-- Every star graph `(G, ω, v)` with positive edge weights is a rooted increasing weighted tree
with root `v`. -/
theorem isRootedIncreasingWeightedTree_of_isStarAt {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (htree : G.IsTree) (hpos : IsPosEdgeWeight G ω) {v : V} (hstar : IsStarAt G v) :
    IsRootedIncreasingWeightedTree G ω v := by
  refine isRootedIncreasingWeightedTree_iff.mpr ⟨htree, hpos, fun u _ p hp ↦ ?_⟩
  rw [isIncreasingWalk_iff_getVert]
  intro i hi
  exfalso
  have hadj01 := p.adj_getVert_succ (i := i) (by omega)
  have hi0_ne_v : p.getVert i ≠ v := by
    intro heq
    have hinj := hp.getVert_injOn (by simp; omega) (by simp) (heq.trans p.getVert_length.symm)
    omega
  have hi1_ne_v : p.getVert (i + 1) ≠ v := by
    intro heq
    have hinj := hp.getVert_injOn (by simp; omega) (by simp) (heq.trans p.getVert_length.symm)
    omega
  rcases isStarAt_iff.mp hstar hadj01 with h0 | h1
  · exact hi0_ne_v h0
  · exact hi1_ne_v h1

/-- Star-graph base case: if `G` is a star graph centered at `v` with positive
edge weights `ω` and `m > μ(v)`, then `idealOfVars V K ∈ Ass(v^m, I(G_ω))`. -/
theorem idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_of_isStarAt [Field K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} (htree : G.IsTree) (hpos : IsPosEdgeWeight G ω) {v : V}
    (hstar : IsStarAt G v) {m : ℕ} (hm : muWeight G ω v < m) :
    MvPolynomial.idealOfVars V K ∈
      (rootedWeightedEdgeIdeal K G ω v m).associatedPrimes := by
  classical
  have hF := Fintype.ofFinite V
  have hJ := isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m
  rw [← MvPolynomial.coordVarIdeal_univ, hJ.mem_associatedPrimes_iff_exists_monomial_colon]
  let α : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u : V ↦
    if u = v then m - 1 else ω s(u, v) - 1
  have hα_v : α v = m - 1 := by simp [α]
  have hα_ne {u : V} (hu : u ≠ v) : α u = ω s(u, v) - 1 := by simp [α, hu]
  refine ⟨α, ?_⟩
  have hL := hJ.isMonomialIdeal_colon_singleton_monomial α
  have hR := MvPolynomial.isMonomialIdeal_coordVarIdeal K (Set.univ : Set V)
  refine (hL.ext_iff hR).mpr fun δ ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
    ← MvPolynomial.mem_monomialUpperSet_iff]
  simp only [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq, Set.mem_univ, true_and, ne_eq]
  have hmin := minimalMonomialExponents_rootedWeightedEdgeIdeal_of_lt K hpos hm
  constructor
  · intro hmem
    by_contra! hδ_zero
    have hδ0 : δ = 0 := Finsupp.ext hδ_zero
    rw [hδ0, zero_add] at hmem
    obtain ⟨γ, hγmin, hγα⟩ := MvPolynomial.exists_minimalMonomialExponents_le hmem
    rw [hmin] at hγmin
    rcases hγmin with rfl | ⟨a, b, hab, rfl⟩
    · have h1 := hγα v
      rw [Finsupp.single_eq_same, hα_v] at h1
      omega
    · rcases isStarAt_iff.mp hstar hab with hav | hbv
      · have h1 := hγα b
        rw [weightedSymEdgeExponent_apply_right hab.ne,
          hα_ne (hav ▸ hab.ne.symm), hav, Sym2.eq_swap (a := b)] at h1
        have hpos_ab := hpos.pos hab
        rw [hav] at hpos_ab
        omega
      · have h1 := hγα a
        rw [weightedSymEdgeExponent_apply_left hab.ne,
          hα_ne (hbv ▸ hab.ne), hbv] at h1
        have hpos_ab := hpos.pos hab
        rw [hbv] at hpos_ab
        omega
  · rintro ⟨u, hu_ne⟩
    have hδu : 1 ≤ δ u := Nat.one_le_iff_ne_zero.mpr hu_ne
    rw [MvPolynomial.mem_monomialUpperSet_iff]
    by_cases huv : u = v
    · subst huv
      have hv_mem : MvPolynomial.monomial (Finsupp.single u m) (1 : K) ∈
          rootedWeightedEdgeIdeal K G ω u m := by
        rw [← MvPolynomial.X_pow_eq_monomial]
        exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hv_mem
      by_cases hwu : w = u
      · subst hwu
        rw [Finsupp.single_eq_same, Finsupp.add_apply, hα_v]
        omega
      · rw [Finsupp.single_eq_of_ne hwu]
        exact Nat.zero_le _
    · have hadj : G.Adj u v :=
        (isStarAt_iff_eq_star htree.connected).mp hstar u v |>.mpr (Or.inr ⟨rfl, huv⟩)
      have he_mem : MvPolynomial.monomial (weightedSymEdgeExponent ω u v) (1 : K) ∈
          rootedWeightedEdgeIdeal K G ω v m := by
        rw [← weightedSymEdgeMonomial_eq_monomial]
        exact Ideal.mem_sup_right (weightedSymEdgeMonomial_mem K hadj)
      refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) he_mem
      by_cases hwu : w = u
      · subst hwu
        rw [weightedSymEdgeExponent_apply_left huv, Finsupp.add_apply, hα_ne huv]
        omega
      · by_cases hwv : w = v
        · subst hwv
          rw [weightedSymEdgeExponent_apply_right huv, Finsupp.add_apply, hα_v, Sym2.eq_swap]
          have hle_mu := le_muWeight_of_adj (ω := ω) hadj.symm
          omega
        · rw [weightedSymEdgeExponent_apply_of_ne ω hwu hwv]
          exact Nat.zero_le _

end AssociatedPrimePersistenceAndStar

end Papers.arxiv_2509_04774

end
