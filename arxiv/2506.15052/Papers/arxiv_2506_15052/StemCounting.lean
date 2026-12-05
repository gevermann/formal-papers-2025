module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "MIMO Systems
   Aided by Microwave Linear Analog Computers: Capacity-Achieving Architectures with Reduced
   Circuit Complexity", arXiv:2506.15052 (v2), https://arxiv.org/abs/2506.15052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15052.GraphModel
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Counting Stem-Connected MiLAC Architectures

This module formalizes the combinatorial counting statements added in Section IV-B of
`arXiv:2506.15052v2` showing that there are `Nat.choose N_T (N_S - 1)` transmitter-side
stem-connected port configurations (and `1` when `N_S = 1`), and `Nat.choose N_R (N_S - 1)`
receiver-side stem-connected port configurations (and `1` when `N_S = 1`), inducing distinct
simple graphs whenever `N_S < N_T` (resp. `N_S < N_R`) or `N_S = 1`, while collapsing to the
complete graph `⊤` as an unlabeled simple graph when `2 ≤ N_S` and `N_S = N_T` (resp. `N_S = N_R`).

## Main declarations

* `txStemGraphOfCenterPorts`, `rxStemGraphOfCenterPorts`: Stem-connected simple graphs induced by
  a choice of central output or input ports.
* `card_txStemCenterPortSets`, `card_rxStemCenterPortSets`: Exact binomial counts
  `Nat.choose N_T (N_S - 1)` and `Nat.choose N_R (N_S - 1)` of valid central port subsets (and `1`
  when `N_S = 1`).
* `txStemGraphOfCenterPorts_injOn`, `rxStemGraphOfCenterPorts_injOn`: Injectivity on
  `(N_S - 1)`-element central port subsets when `N_S < N_T ∨ N_S = 1` (resp. `N_S < N_R ∨ N_S = 1`).
* `natCard_isTxStemGraph`, `natCard_isRxStemGraph`, `natCard_isTxStemGraph_one`,
  `natCard_isRxStemGraph_one`: Exact `Nat.card` counts of distinct stem-connected MiLAC graphs.
* `eq_top_of_isTxStemGraph_of_eq`, `eq_top_of_isRxStemGraph_of_eq`: Complete-graph collapse when
  `2 ≤ N_S` and `N_S = N_T` (resp. `N_S = N_R`), leaving a single non-central port.

## Source correspondence

* Section IV-B (`arXiv:2506.15052v2`, lines 420–421 & 483–484):
  `card_txStemCenterPortSets`, `natCard_isTxStemGraph`, `natCard_isTxStemGraph_one`,
  `card_rxStemCenterPortSets`, `natCard_isRxStemGraph`, `natCard_isRxStemGraph_one`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2506_15052

section StemArchitectureCounting

/-- Canonical transmitter-side stem-connected simple graph associated with a subset `S_out` of
central output ports. -/
@[expose]
def txStemGraphOfCenterPorts {N_S N_T : ℕ} (S_out : Finset (Fin N_T)) :
    SimpleGraph (Fin N_S ⊕ Fin N_T) :=
  centerGraph (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr)

theorem txStemGraphOfCenterPorts_def {N_S N_T : ℕ} (S_out : Finset (Fin N_T)) :
    txStemGraphOfCenterPorts (N_S := N_S) S_out =
      centerGraph (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr) :=
  rfl

/-- Canonical receiver-side stem-connected simple graph associated with a subset `S_in` of
central input ports. -/
@[expose]
def rxStemGraphOfCenterPorts {N_R N_S : ℕ} (S_in : Finset (Fin N_R)) :
    SimpleGraph (Fin N_R ⊕ Fin N_S) :=
  centerGraph (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr)

theorem rxStemGraphOfCenterPorts_def {N_R N_S : ℕ} (S_in : Finset (Fin N_R)) :
    rxStemGraphOfCenterPorts (N_S := N_S) S_in =
      centerGraph (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr) :=
  rfl

/-- `txStemGraphOfCenterPorts S_out` satisfies `IsTxStemGraph` whenever `S_out.card = N_S - 1`. -/
theorem isTxStemGraph_txStemGraphOfCenterPorts {N_S N_T : ℕ} {S_out : Finset (Fin N_T)}
    (hcard : S_out.card = N_S - 1) :
    IsTxStemGraph (txStemGraphOfCenterPorts (N_S := N_S) S_out) :=
  ⟨S_out, hcard, isCenterGraphWith_centerGraph _⟩

/-- `rxStemGraphOfCenterPorts S_in` satisfies `IsRxStemGraph` whenever `S_in.card = N_S - 1`. -/
theorem isRxStemGraph_rxStemGraphOfCenterPorts {N_R N_S : ℕ} {S_in : Finset (Fin N_R)}
    (hcard : S_in.card = N_S - 1) :
    IsRxStemGraph (rxStemGraphOfCenterPorts (N_S := N_S) S_in) :=
  ⟨S_in, hcard, isCenterGraphWith_centerGraph _⟩

/-- Every transmitter-side stem-connected graph arises from some `(N_S - 1)`-element subset of
central output ports. -/
theorem exists_txStemGraphOfCenterPorts_eq_of_isTxStemGraph {N_S N_T : ℕ}
    {G : SimpleGraph (Fin N_S ⊕ Fin N_T)} (hG : IsTxStemGraph G) :
    ∃ S_out : Finset (Fin N_T), S_out.card = N_S - 1 ∧ txStemGraphOfCenterPorts S_out = G := by
  obtain ⟨S_out, hcard, hwith⟩ := hG
  exact ⟨S_out, hcard, (eq_centerGraph_of_isCenterGraphWith hwith).symm⟩

/-- Every receiver-side stem-connected graph arises from some `(N_S - 1)`-element subset of
central input ports. -/
theorem exists_rxStemGraphOfCenterPorts_eq_of_isRxStemGraph {N_R N_S : ℕ}
    {G : SimpleGraph (Fin N_R ⊕ Fin N_S)} (hG : IsRxStemGraph G) :
    ∃ S_in : Finset (Fin N_R), S_in.card = N_S - 1 ∧ rxStemGraphOfCenterPorts S_in = G := by
  obtain ⟨S_in, hcard, hwith⟩ := hG
  exact ⟨S_in, hcard, (eq_centerGraph_of_isCenterGraphWith hwith).symm⟩

/-- Number of `(N_S - 1)`-element central output-port subsets for a transmitter-side stem-connected
MiLAC: `Nat.choose N_T (N_S - 1)`. -/
theorem card_txStemCenterPortSets (N_S N_T : ℕ) :
    ((Finset.univ : Finset (Fin N_T)).powersetCard (N_S - 1)).card = Nat.choose N_T (N_S - 1) := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- When `N_S = 1`, there is a unique central output-port subset (`Nat.choose N_T 0 = 1`). -/
theorem card_txStemCenterPortSets_one (N_T : ℕ) :
    ((Finset.univ : Finset (Fin N_T)).powersetCard (1 - 1)).card = 1 := by
  rw [card_txStemCenterPortSets]
  simp

/-- Number of `(N_S - 1)`-element central input-port subsets for a receiver-side stem-connected
MiLAC: `Nat.choose N_R (N_S - 1)`. -/
theorem card_rxStemCenterPortSets (N_R N_S : ℕ) :
    ((Finset.univ : Finset (Fin N_R)).powersetCard (N_S - 1)).card = Nat.choose N_R (N_S - 1) := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- When `N_S = 1`, there is a unique central input-port subset (`Nat.choose N_R 0 = 1`). -/
theorem card_rxStemCenterPortSets_one (N_R : ℕ) :
    ((Finset.univ : Finset (Fin N_R)).powersetCard (1 - 1)).card = 1 := by
  rw [card_rxStemCenterPortSets]
  simp

private lemma finset_card_compl_ge_two {n k : ℕ} {S : Finset (Fin n)}
    (hS : S.card = k) (hk : k + 2 ≤ n) : 2 ≤ (Sᶜ : Finset (Fin n)).card := by
  rw [Finset.card_compl, Fintype.card_fin, hS]
  omega

/-- Different `(N_S - 1)`-element central output-port subsets induce distinct simple graphs
whenever `N_S < N_T` or `N_S = 1`. -/
theorem txStemGraphOfCenterPorts_injOn {N_S N_T : ℕ} (h : N_S < N_T ∨ N_S = 1) :
    Set.InjOn (txStemGraphOfCenterPorts (N_S := N_S) (N_T := N_T))
      {S_out : Finset (Fin N_T) | S_out.card = N_S - 1} := by
  intro S₁ hS₁ S₂ hS₂ heq
  rcases h with hlt | rfl
  · by_contra hne
    have hmem : (∃ j ∈ S₁, j ∉ S₂) ∨ (∃ j ∈ S₂, j ∉ S₁) := by
      by_contra hnone
      push Not at hnone
      exact hne (Finset.Subset.antisymm hnone.1 hnone.2)
    suffices key : ∀ {A B : Finset (Fin N_T)}, A.card = N_S - 1 → B.card = N_S - 1 →
        txStemGraphOfCenterPorts (N_S := N_S) A = txStemGraphOfCenterPorts (N_S := N_S) B →
        ∀ j ∈ A, j ∈ B by
      rcases hmem with ⟨j, hj1, hj2⟩ | ⟨j, hj2, hj1⟩
      · exact hj2 (key hS₁ hS₂ heq j hj1)
      · exact hj1 (key hS₂ hS₁ heq.symm j hj2)
    intro A B hA hB hAB j hjA
    by_cases hNS2 : 2 ≤ N_S
    · by_contra hjB
      have hcompl : 2 ≤ (Bᶜ : Finset (Fin N_T)).card :=
        finset_card_compl_ge_two hB (by omega)
      obtain ⟨k, hk_mem, hkj⟩ := Finset.exists_mem_ne
        (by omega : 1 < (Bᶜ : Finset (Fin N_T)).card) j
      have hkB : k ∉ B := Finset.mem_compl.mp hk_mem
      have hAdjA : (txStemGraphOfCenterPorts (N_S := N_S) A).Adj (Sum.inr j) (Sum.inr k) := by
        rw [txStemGraphOfCenterPorts_def, centerGraph_adj]
        refine ⟨Sum.inr_injective.ne hkj.symm, Or.inl ?_⟩
        simp [hjA]
      have hNotAdjB :
          ¬ (txStemGraphOfCenterPorts (N_S := N_S) B).Adj (Sum.inr j) (Sum.inr k) := by
        rw [txStemGraphOfCenterPorts_def, centerGraph_adj]
        rintro ⟨_, hor⟩
        simp [hjB, hkB] at hor
      exact hNotAdjB (hAB ▸ hAdjA)
    · have hA0 : A.card = 0 := by rw [hA]; omega
      simp [Finset.card_eq_zero.mp hA0] at hjA
  · simp only [Set.mem_ofPred_eq, Nat.sub_self, Finset.card_eq_zero] at hS₁ hS₂
    exact hS₁.trans hS₂.symm

/-- Different `(N_S - 1)`-element central input-port subsets induce distinct simple graphs
whenever `N_S < N_R` or `N_S = 1`. -/
theorem rxStemGraphOfCenterPorts_injOn {N_R N_S : ℕ} (h : N_S < N_R ∨ N_S = 1) :
    Set.InjOn (rxStemGraphOfCenterPorts (N_R := N_R) (N_S := N_S))
      {S_in : Finset (Fin N_R) | S_in.card = N_S - 1} := by
  intro S₁ hS₁ S₂ hS₂ heq
  rcases h with hlt | rfl
  · by_contra hne
    have hmem : (∃ i ∈ S₁, i ∉ S₂) ∨ (∃ i ∈ S₂, i ∉ S₁) := by
      by_contra hnone
      push Not at hnone
      exact hne (Finset.Subset.antisymm hnone.1 hnone.2)
    suffices key : ∀ {A B : Finset (Fin N_R)}, A.card = N_S - 1 → B.card = N_S - 1 →
        rxStemGraphOfCenterPorts (N_S := N_S) A = rxStemGraphOfCenterPorts (N_S := N_S) B →
        ∀ i ∈ A, i ∈ B by
      rcases hmem with ⟨i, hi1, hi2⟩ | ⟨i, hi2, hi1⟩
      · exact hi2 (key hS₁ hS₂ heq i hi1)
      · exact hi1 (key hS₂ hS₁ heq.symm i hi2)
    intro A B hA hB hAB i hiA
    by_cases hNS2 : 2 ≤ N_S
    · by_contra hiB
      have hcompl : 2 ≤ (Bᶜ : Finset (Fin N_R)).card :=
        finset_card_compl_ge_two hB (by omega)
      obtain ⟨k, hk_mem, hki⟩ := Finset.exists_mem_ne
        (by omega : 1 < (Bᶜ : Finset (Fin N_R)).card) i
      have hkB : k ∉ B := Finset.mem_compl.mp hk_mem
      have hAdjA : (rxStemGraphOfCenterPorts (N_S := N_S) A).Adj (Sum.inl i) (Sum.inl k) := by
        rw [rxStemGraphOfCenterPorts_def, centerGraph_adj]
        refine ⟨Sum.inl_injective.ne hki.symm, Or.inl ?_⟩
        simp [hiA]
      have hNotAdjB :
          ¬ (rxStemGraphOfCenterPorts (N_S := N_S) B).Adj (Sum.inl i) (Sum.inl k) := by
        rw [rxStemGraphOfCenterPorts_def, centerGraph_adj]
        rintro ⟨_, hor⟩
        simp [hiB, hkB] at hor
      exact hNotAdjB (hAB ▸ hAdjA)
    · have hA0 : A.card = 0 := by rw [hA]; omega
      simp [Finset.card_eq_zero.mp hA0] at hiA
  · simp only [Set.mem_ofPred_eq, Nat.sub_self, Finset.card_eq_zero] at hS₁ hS₂
    exact hS₁.trans hS₂.symm

/-- Exact count of distinct transmitter-side stem-connected MiLAC graphs when `N_S < N_T` or
`N_S = 1`: `Nat.choose N_T (N_S - 1)`. -/
theorem natCard_isTxStemGraph {N_S N_T : ℕ} (h : N_S < N_T ∨ N_S = 1) :
    Nat.card {G : SimpleGraph (Fin N_S ⊕ Fin N_T) // IsTxStemGraph G} =
      Nat.choose N_T (N_S - 1) := by
  classical
  let A := {S_out : Finset (Fin N_T) // S_out.card = N_S - 1}
  let B := {G : SimpleGraph (Fin N_S ⊕ Fin N_T) // IsTxStemGraph G}
  let f : A → B :=
    fun S ↦ ⟨txStemGraphOfCenterPorts S.1, isTxStemGraph_txStemGraphOfCenterPorts S.2⟩
  have hf_inj : Function.Injective f := by
    intro S₁ S₂ h12
    exact Subtype.ext (txStemGraphOfCenterPorts_injOn h S₁.2 S₂.2 (congrArg Subtype.val h12))
  have hf_surj : Function.Surjective f := by
    rintro ⟨G, hG⟩
    obtain ⟨S_out, hcard, hEq⟩ := exists_txStemGraphOfCenterPorts_eq_of_isTxStemGraph hG
    exact ⟨⟨S_out, hcard⟩, Subtype.ext hEq⟩
  let e : A ≃ B := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let p := (Finset.univ : Finset (Fin N_T)).powersetCard (N_S - 1)
  let e' : A ≃ p :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hA : Nat.card A = p.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e', Fintype.card_coe]
  rw [← Nat.card_congr e, hA, card_txStemCenterPortSets]

/-- When `N_S = 1`, there is exactly one transmitter-side stem-connected MiLAC graph
(`Nat.choose N_T 0 = 1`). -/
theorem natCard_isTxStemGraph_one (N_T : ℕ) :
    Nat.card {G : SimpleGraph (Fin 1 ⊕ Fin N_T) // IsTxStemGraph G} = 1 := by
  simpa using natCard_isTxStemGraph (N_S := 1) (N_T := N_T) (Or.inr rfl)

/-- Exact count of distinct receiver-side stem-connected MiLAC graphs when `N_S < N_R` or
`N_S = 1`: `Nat.choose N_R (N_S - 1)`. -/
theorem natCard_isRxStemGraph {N_R N_S : ℕ} (h : N_S < N_R ∨ N_S = 1) :
    Nat.card {G : SimpleGraph (Fin N_R ⊕ Fin N_S) // IsRxStemGraph G} =
      Nat.choose N_R (N_S - 1) := by
  classical
  let A := {S_in : Finset (Fin N_R) // S_in.card = N_S - 1}
  let B := {G : SimpleGraph (Fin N_R ⊕ Fin N_S) // IsRxStemGraph G}
  let f : A → B :=
    fun S ↦ ⟨rxStemGraphOfCenterPorts S.1, isRxStemGraph_rxStemGraphOfCenterPorts S.2⟩
  have hf_inj : Function.Injective f := by
    intro S₁ S₂ h12
    exact Subtype.ext (rxStemGraphOfCenterPorts_injOn h S₁.2 S₂.2 (congrArg Subtype.val h12))
  have hf_surj : Function.Surjective f := by
    rintro ⟨G, hG⟩
    obtain ⟨S_in, hcard, hEq⟩ := exists_rxStemGraphOfCenterPorts_eq_of_isRxStemGraph hG
    exact ⟨⟨S_in, hcard⟩, Subtype.ext hEq⟩
  let e : A ≃ B := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let p := (Finset.univ : Finset (Fin N_R)).powersetCard (N_S - 1)
  let e' : A ≃ p :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hA : Nat.card A = p.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e', Fintype.card_coe]
  rw [← Nat.card_congr e, hA, card_rxStemCenterPortSets]

/-- When `N_S = 1`, there is exactly one receiver-side stem-connected MiLAC graph
(`Nat.choose N_R 0 = 1`). -/
theorem natCard_isRxStemGraph_one (N_R : ℕ) :
    Nat.card {G : SimpleGraph (Fin N_R ⊕ Fin 1) // IsRxStemGraph G} = 1 := by
  simpa using natCard_isRxStemGraph (N_R := N_R) (N_S := 1) (Or.inr rfl)

/-- When `N_S = N_T`, only one output port lies outside `S_out`, so every transmitter-side
stem-connected simple graph equals the complete graph `⊤`. -/
theorem eq_top_of_isTxStemGraph_of_eq {N : ℕ}
    {G : SimpleGraph (Fin N ⊕ Fin N)} (hG : IsTxStemGraph G) :
    G = ⊤ := by
  obtain ⟨S_out, hcard, hwith⟩ := hG
  rw [eq_centerGraph_of_isCenterGraphWith hwith]
  ext u v
  simp only [centerGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro huv
  rcases u with i | j <;> rcases v with i' | j'
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · by_cases hj : j ∈ S_out
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
    · by_cases hj' : j' ∈ S_out
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj'))
      · exfalso
        have hsub : ({j, j'} : Finset (Fin N)) ⊆ S_outᶜ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
        have hcard2 : ({j, j'} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (Sum.inr_injective.ne_iff.mp huv)
        have hcompl : (S_outᶜ : Finset (Fin N)).card = N - (N - 1) := by
          rw [Finset.card_compl, Fintype.card_fin, hcard]
        have hle := Finset.card_le_card hsub
        omega

/-- When `N_S = N_R`, only one input port lies outside `S_in`, so every receiver-side
stem-connected simple graph equals the complete graph `⊤`. -/
theorem eq_top_of_isRxStemGraph_of_eq {N : ℕ}
    {G : SimpleGraph (Fin N ⊕ Fin N)} (hG : IsRxStemGraph G) :
    G = ⊤ := by
  obtain ⟨S_in, hcard, hwith⟩ := hG
  rw [eq_centerGraph_of_isCenterGraphWith hwith]
  ext u v
  simp only [centerGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro huv
  rcases u with i | j <;> rcases v with i' | j'
  · by_cases hi : i ∈ S_in
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    · by_cases hi' : i' ∈ S_in
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi'))
      · exfalso
        have hsub : ({i, i'} : Finset (Fin N)) ⊆ S_inᶜ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
        have hcard2 : ({i, i'} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (Sum.inl_injective.ne_iff.mp huv)
        have hcompl : (S_inᶜ : Finset (Fin N)).card = N - (N - 1) := by
          rw [Finset.card_compl, Fintype.card_fin, hcard]
        have hle := Finset.card_le_card hsub
        omega
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

end StemArchitectureCounting

end Papers.arxiv_2506_15052

end
