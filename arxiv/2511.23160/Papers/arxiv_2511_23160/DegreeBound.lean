module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saumya Shah, Patrick Rebentrost, "Efficient
   Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory",
   arXiv:2511.23160, https://arxiv.org/abs/2511.23160. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23160.Isomorphism
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Degree Bound for Local Hamiltonians with Bounded Interaction Degree

Formalizes Section III.1 (locality and interaction graph) and Section IV.3 (**Proposition 3**,
degree bound) of Saumya Shah and Patrick Rebentrost, *Efficient Identification of Permutation
Symmetries in Many-Body Hamiltonians via Graph Theory* (`arXiv:2511.23160`,
`main.tex:168–176, 503–537`).

## Main definitions

- `IsKLocal`: a Pauli Hamiltonian `H` is `k`-local iff every term in `H.support` acts
  non-trivially on at most `k` qubits (`main.tex:168–171`).
- `interactionGraph`: the simple graph on qubits with an edge `(u, v)` iff `u ≠ v` jointly appear
  in the support of some term of `H` (`main.tex:172–173`).
- `HasBoundedInteractionDegree`: every qubit has degree at most `d` in `interactionGraph H`
  (`main.tex:173–176`).
- `qubitDegreeBound k d`: the sharp uniform bound `∑ r < k, Nat.choose d r * 3 ^ (r + 1)`.

## Main results

- `termVertex_degree_le_of_isKLocal` (Eq. `eq:lim_degvt`, `main.tex:516–518`):
  `deg(v_T) ≤ k` for every term vertex `v_T`.
- `qubitVertex_degree_le_exactWeight`: for a homogeneous `k`-body Hamiltonian (`1 ≤ k`, every term
  of exact weight `k`), `deg(v_Q) ≤ Nat.choose d (k - 1) * 3 ^ k` (the exact scope of Eq.
  `eq:lim_degvq`).
- `qubitVertex_degree_le`: sharp repaired bound `deg(v_Q) ≤ qubitDegreeBound k d` for arbitrary
  `k`-local Hamiltonians of bounded interaction degree `d`.
- `hamiltonianGraph_degree_le`, `hamiltonianGraph_maxDegree_le`, `hamiltonianGraph_maxDegree_O1`
  (**Proposition 3**, `main.tex:507–511`): `maxDegree(G) ≤ qubitDegreeBound k d`, independent of
  the number of qubits `n`.
- `counterexample_eq_lim_degvq_zero`, `counterexample_eq_lim_degvq_pos`,
  `counterexample_max_term_le_max_qubit`: explicit counterexamples to the intermediate inequalities
  at `main.tex:525–527` (Eq. `eq:lim_degvq`) and `main.tex:533`, documented in `README.md`
  `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2511_23160

section LocalityAndInteractionGraph

variable {ι : Type*}

/-- A Pauli Hamiltonian `H` is `k`-local if every Pauli string in its support acts non-trivially
on at most `k` qubits (Sec. III.1, `main.tex:168–171`). -/
def IsKLocal [Fintype ι] (H : PauliHamiltonian ι) (k : ℕ) : Prop :=
  ∀ p ∈ H.support, pauliWeight p ≤ k

/-- Characterization of `k`-locality. -/
theorem isKLocal_iff [Fintype ι] (H : PauliHamiltonian ι) (k : ℕ) :
    IsKLocal H k ↔ ∀ p ∈ H.support, pauliWeight p ≤ k := Iff.rfl

/-- The interaction graph `G = (V, E)` of a Pauli Hamiltonian `H`: distinct sites `u, v` are
adjacent iff they jointly appear in the support of some term of `H`
(Sec. III.1, `main.tex:172–173`). -/
@[expose] def interactionGraph (H : PauliHamiltonian ι) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ∃ p ∈ H.support, p u ≠ .I ∧ p v ≠ .I
  symm := ⟨fun _ _ ⟨hne, p, hp, hu, hv⟩ ↦ ⟨hne.symm, p, hp, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance [DecidableEq ι] (H : PauliHamiltonian ι) : DecidableRel (interactionGraph H).Adj := by
  intro u v
  change Decidable (u ≠ v ∧ ∃ p ∈ H.support, p u ≠ .I ∧ p v ≠ .I)
  infer_instance

/-- Adjacency characterization for the interaction graph. -/
theorem interactionGraph_adj_iff (H : PauliHamiltonian ι) (u v : ι) :
    (interactionGraph H).Adj u v ↔ u ≠ v ∧ ∃ p ∈ H.support, p u ≠ .I ∧ p v ≠ .I := Iff.rfl

/-- A Hamiltonian has bounded interaction degree `d` if every site interacts with at most `d`
other sites in its interaction graph (Sec. III.1, Eq. `main.tex:174`). -/
def HasBoundedInteractionDegree [Fintype ι] [DecidableEq ι]
    (H : PauliHamiltonian ι) (d : ℕ) : Prop :=
  ∀ v : ι, (interactionGraph H).degree v ≤ d

/-- Characterization of bounded interaction degree. -/
theorem hasBoundedInteractionDegree_iff [Fintype ι] [DecidableEq ι]
    (H : PauliHamiltonian ι) (d : ℕ) :
    HasBoundedInteractionDegree H d ↔ ∀ v : ι, (interactionGraph H).degree v ≤ d := Iff.rfl

end LocalityAndInteractionGraph

/-! ### Sharp degree bounds and Proposition 3 -/

section DegreeBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sharp upper bound `∑_{r=0}^{k-1} C(d, r) * 3^{r+1}` on the degree of any vertex in the
constructed bipartite graph of a `k`-local Hamiltonian with interaction degree at most `d`. -/
def qubitDegreeBound (k d : ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, Nat.choose d r * 3 ^ (r + 1)

/-- Explicit formula for `qubitDegreeBound`. -/
theorem qubitDegreeBound_eq_sum (k d : ℕ) :
    qubitDegreeBound k d = ∑ r ∈ Finset.range k, Nat.choose d r * 3 ^ (r + 1) := by rfl

omit [DecidableEq ι] in
/-- **Eq. `eq:lim_degvt`** (`main.tex:516–518`): every term vertex of a `k`-local Hamiltonian
has degree at most `k`. -/
theorem termVertex_degree_le_of_isKLocal {H : PauliHamiltonian ι} {k : ℕ}
    (hk : IsKLocal H k) (t : H.support) :
    (hamiltonianSimpleGraph H).degree (Sum.inr t) ≤ k := by
  rw [termVertex_degree_eq_pauliWeight]
  exact (isKLocal_iff H k).1 hk t.1 t.2

/-- Exact count of Pauli strings having a prescribed support `S`: there are `3^{|S|}` such
strings (`main.tex:524`). -/
theorem card_pauliStrings_with_support (S : Finset ι) :
    (Finset.univ.filter (fun p : PauliString ι ↦ pauliSupport p = S)).card = 3 ^ S.card := by
  have hbij : (Finset.univ.filter (fun p : PauliString ι ↦ pauliSupport p = S)).card =
      Fintype.card (S → NonTrivialPauli) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun p hp ↦ fun x : S ↦
        NonTrivialPauli.ofNeI (p x.1) (by
          have hS : pauliSupport p = S := (Finset.mem_filter.1 hp).2
          have hx : x.1 ∈ pauliSupport p := hS ▸ x.2
          exact mem_pauliSupport.1 hx))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have hS₁ : pauliSupport p₁ = S := (Finset.mem_filter.1 hp₁).2
      have hS₂ : pauliSupport p₂ = S := (Finset.mem_filter.1 hp₂).2
      funext i
      by_cases hi : i ∈ S
      · have hi' := congrFun h ⟨i, hi⟩
        exact (NonTrivialPauli.ofNeI_eq_iff _ _).1 hi'
      · have h1 : p₁ i = .I := by
          by_contra hne
          exact hi (hS₁ ▸ mem_pauliSupport.2 hne)
        have h2 : p₂ i = .I := by
          by_contra hne
          exact hi (hS₂ ▸ mem_pauliSupport.2 hne)
        rw [h1, h2]
    · intro f _
      refine ⟨fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).toPauliOp else .I, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext i
        simp only [mem_pauliSupport]
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi]
      · funext ⟨i, hi⟩
        simp [hi]
  rw [hbij, Fintype.card_fun, card_nonTrivialPauli, Fintype.card_coe]

/-- Any other site in the support of a term acting on `i` is adjacent to `i` in the interaction
graph (`main.tex:521`). -/
private theorem pauliSupport_erase_subset_interactionNeighbors {H : PauliHamiltonian ι}
    {p : PauliString ι} (hp : p ∈ H.support) {i : ι} (hi : p i ≠ .I) :
    (pauliSupport p).erase i ⊆ (interactionGraph H).neighborFinset i := by
  intro j hj
  rw [Finset.mem_erase, mem_pauliSupport] at hj
  rw [SimpleGraph.mem_neighborFinset, interactionGraph_adj_iff]
  exact ⟨hj.1.symm, p, hp, hi, hj.2⟩

/-- For any fixed `r : ℕ`, the number of terms in `H.support` of weight `r + 1` acting
non-trivially on qubit `i` is at most `C(deg_G(i), r) * 3^{r+1}`. -/
private theorem card_terms_of_weight_succ_le (H : PauliHamiltonian ι) (i : ι) (r : ℕ) :
    (H.support.filter (fun p ↦ p i ≠ .I ∧ pauliWeight p = r + 1)).card ≤
      Nat.choose ((interactionGraph H).degree i) r * 3 ^ (r + 1) := by
  set A := H.support.filter (fun p ↦ p i ≠ .I ∧ pauliWeight p = r + 1)
  set N := (interactionGraph H).neighborFinset i
  have hmaps : ∀ p ∈ A, (pauliSupport p).erase i ∈ Finset.powersetCard r N := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpH, hpi, hpw⟩
    rw [Finset.mem_powersetCard]
    refine ⟨pauliSupport_erase_subset_interactionNeighbors hpH hpi, ?_⟩
    have hi_mem : i ∈ pauliSupport p := mem_pauliSupport.2 hpi
    rw [Finset.card_erase_of_mem hi_mem, ← pauliWeight_eq_card, hpw]
    omega
  have hfiber : ∀ S ∈ Finset.powersetCard r N,
      (A.filter (fun p ↦ (pauliSupport p).erase i = S)).card ≤ 3 ^ (r + 1) := by
    intro S hS
    have hSsub : S ⊆ N := (Finset.mem_powersetCard.1 hS).1
    have hScard : S.card = r := (Finset.mem_powersetCard.1 hS).2
    have hi_notMem : i ∉ S :=
      fun hiS ↦ (SimpleGraph.notMem_neighborFinset_self (G := interactionGraph H) (v := i))
        (hSsub hiS)
    have hsub : A.filter (fun p ↦ (pauliSupport p).erase i = S) ⊆
        Finset.univ.filter (fun p : PauliString ι ↦ pauliSupport p = insert i S) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpA, hpS⟩
      rcases Finset.mem_filter.1 hpA with ⟨_, hpi, _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hpS, Finset.insert_erase (mem_pauliSupport.2 hpi)]
    calc (A.filter (fun p ↦ (pauliSupport p).erase i = S)).card
        ≤ (Finset.univ.filter (fun p : PauliString ι ↦ pauliSupport p = insert i S)).card :=
          Finset.card_le_card hsub
      _ = 3 ^ (insert i S).card := card_pauliStrings_with_support (insert i S)
      _ = 3 ^ (r + 1) := by rw [Finset.card_insert_of_notMem hi_notMem, hScard]
  calc A.card
      = ∑ S ∈ Finset.powersetCard r N,
          (A.filter (fun p ↦ (pauliSupport p).erase i = S)).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _S ∈ Finset.powersetCard r N, 3 ^ (r + 1) :=
        Finset.sum_le_sum hfiber
    _ = (Finset.powersetCard r N).card * 3 ^ (r + 1) := by simp
    _ = Nat.choose ((interactionGraph H).degree i) r * 3 ^ (r + 1) := by
        rw [Finset.card_powersetCard, SimpleGraph.degree]

/-- Exact-weight specialization of Eq. `eq:lim_degvq` (`main.tex:525–527`): if every term in
`H.support` has exact weight `k` (`1 ≤ k`) and `H` has bounded interaction degree `d`, then
`deg(v_Q) ≤ C(d, k - 1) * 3^k`. -/
theorem qubitVertex_degree_le_exactWeight {H : PauliHamiltonian ι} {k d : ℕ}
    (hk1 : 1 ≤ k) (hweight : ∀ p ∈ H.support, pauliWeight p = k)
    (hd : HasBoundedInteractionDegree H d) (i : ι) :
    (hamiltonianSimpleGraph H).degree (Sum.inl i) ≤ Nat.choose d (k - 1) * 3 ^ k := by
  rw [qubitVertex_degree_eq_card]
  have hfilt : H.support.filter (fun p ↦ p i ≠ .I) =
      H.support.filter (fun p ↦ p i ≠ .I ∧ pauliWeight p = (k - 1) + 1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpH, hpi⟩
      exact ⟨hpH, hpi, by rw [hweight p hpH]; omega⟩
    · rintro ⟨hpH, hpi, _⟩
      exact ⟨hpH, hpi⟩
  rw [hfilt]
  have h1 := card_terms_of_weight_succ_le H i (k - 1)
  have h2 : Nat.choose ((interactionGraph H).degree i) (k - 1) ≤ Nat.choose d (k - 1) :=
    Nat.choose_le_choose (k - 1) ((hasBoundedInteractionDegree_iff H d).1 hd i)
  have h3 : k - 1 + 1 = k := by omega
  calc (H.support.filter (fun p ↦ p i ≠ .I ∧ pauliWeight p = k - 1 + 1)).card
      ≤ Nat.choose ((interactionGraph H).degree i) (k - 1) * 3 ^ (k - 1 + 1) := h1
    _ ≤ Nat.choose d (k - 1) * 3 ^ (k - 1 + 1) := Nat.mul_le_mul_right _ h2
    _ = Nat.choose d (k - 1) * 3 ^ k := by rw [h3]

/-- Repaired sharp bound on qubit vertex degrees (repairing Eq. `eq:lim_degvq`,
`main.tex:525–527`): for any `k`-local Hamiltonian with bounded interaction degree `d`,
every qubit vertex satisfies `deg(v_Q) ≤ ∑_{r=0}^{k-1} C(d, r) * 3^{r+1}`. -/
theorem qubitVertex_degree_le {H : PauliHamiltonian ι} {k d : ℕ}
    (hk : IsKLocal H k) (hd : HasBoundedInteractionDegree H d) (i : ι) :
    (hamiltonianSimpleGraph H).degree (Sum.inl i) ≤ qubitDegreeBound k d := by
  rw [qubitVertex_degree_eq_card, qubitDegreeBound_eq_sum]
  set B := H.support.filter (fun p ↦ p i ≠ .I)
  have hmaps : ∀ p ∈ B, pauliWeight p - 1 ∈ Finset.range k := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpH, hpi⟩
    have hpos : 0 < pauliWeight p := by
      rw [pauliWeight_eq_card]
      exact Finset.card_pos.2 ⟨i, mem_pauliSupport.2 hpi⟩
    have hle : pauliWeight p ≤ k := (isKLocal_iff H k).1 hk p hpH
    rw [Finset.mem_range]
    omega
  calc B.card
      = ∑ r ∈ Finset.range k, (B.filter (fun p ↦ pauliWeight p - 1 = r)).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ r ∈ Finset.range k, Nat.choose d r * 3 ^ (r + 1) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hsub : B.filter (fun p ↦ pauliWeight p - 1 = r) ⊆
            H.support.filter (fun p ↦ p i ≠ .I ∧ pauliWeight p = r + 1) := by
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpB, hpr⟩
          rcases Finset.mem_filter.1 hpB with ⟨hpH, hpi⟩
          have hpos : 0 < pauliWeight p := by
            rw [pauliWeight_eq_card]
            exact Finset.card_pos.2 ⟨i, mem_pauliSupport.2 hpi⟩
          exact Finset.mem_filter.2 ⟨hpH, hpi, by omega⟩
        calc (B.filter (fun p ↦ pauliWeight p - 1 = r)).card
            ≤ (H.support.filter (fun p ↦ p i ≠ .I ∧ pauliWeight p = r + 1)).card :=
              Finset.card_le_card hsub
          _ ≤ Nat.choose ((interactionGraph H).degree i) r * 3 ^ (r + 1) :=
              card_terms_of_weight_succ_le H i r
          _ ≤ Nat.choose d r * 3 ^ (r + 1) :=
              Nat.mul_le_mul_right _
                (Nat.choose_le_choose r ((hasBoundedInteractionDegree_iff H d).1 hd i))

/-- Every term vertex also satisfies `deg(v_T) ≤ qubitDegreeBound k d`: if a term has weight
`s ≥ 1`, every site in its support interacts with `s - 1` other sites, forcing `s - 1 ≤ d`. -/
theorem termVertex_degree_le_qubitDegreeBound {H : PauliHamiltonian ι} {k d : ℕ}
    (hk : IsKLocal H k) (hd : HasBoundedInteractionDegree H d) (t : H.support) :
    (hamiltonianSimpleGraph H).degree (Sum.inr t) ≤ qubitDegreeBound k d := by
  rw [termVertex_degree_eq_pauliWeight, qubitDegreeBound_eq_sum]
  set s := pauliWeight t.1
  by_cases hs : s = 0
  · rw [hs]
    exact Nat.zero_le _
  · have hpos : 0 < (pauliSupport t.1).card := by
      rw [← pauliWeight_eq_card]
      omega
    rcases Finset.card_pos.1 hpos with ⟨i, hi⟩
    have hpi : t.1 i ≠ .I := mem_pauliSupport.1 hi
    have hsd : s - 1 ≤ d := by
      have hsub := pauliSupport_erase_subset_interactionNeighbors t.2 hpi
      have hcard : ((pauliSupport t.1).erase i).card ≤ (interactionGraph H).degree i := by
        rw [SimpleGraph.degree]
        exact Finset.card_le_card hsub
      have herase : ((pauliSupport t.1).erase i).card = s - 1 := by
        rw [Finset.card_erase_of_mem hi, ← pauliWeight_eq_card]
      exact le_trans (herase ▸ hcard) ((hasBoundedInteractionDegree_iff H d).1 hd i)
    have hsk : s ≤ k := (isKLocal_iff H k).1 hk t.1 t.2
    calc s = ∑ _r ∈ Finset.range s, 1 := by simp
      _ ≤ ∑ r ∈ Finset.range s, Nat.choose d r * 3 ^ (r + 1) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hrd : r ≤ d := by omega
          have hch : 1 ≤ Nat.choose d r := Nat.choose_pos hrd
          have hpow : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
          exact Nat.mul_le_mul hch hpow
      _ ≤ ∑ r ∈ Finset.range k, Nat.choose d r * 3 ^ (r + 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hsk)

/-- **Proposition 3 (pointwise vertex bound, `main.tex:507–511`)**: every vertex of the
constructed coloured bipartite graph `G` has degree at most `qubitDegreeBound k d`. -/
theorem hamiltonianGraph_degree_le {H : PauliHamiltonian ι} {k d : ℕ}
    (hk : IsKLocal H k) (hd : HasBoundedInteractionDegree H d) (v : HamVertex H) :
    (hamiltonianSimpleGraph H).degree v ≤ qubitDegreeBound k d := by
  cases v with
  | inl i => exact qubitVertex_degree_le hk hd i
  | inr t => exact termVertex_degree_le_qubitDegreeBound hk hd t

/-- **Proposition 3 (maximum degree bound, `main.tex:507–511`)**: the maximum vertex degree
`maxDegree(G)` of the constructed coloured bipartite graph is bounded by `qubitDegreeBound k d`,
depending only on `k` and `d` and independent of the number of qubits `n`. -/
theorem hamiltonianGraph_maxDegree_le {H : PauliHamiltonian ι} {k d : ℕ}
    (hk : IsKLocal H k) (hd : HasBoundedInteractionDegree H d) :
    (hamiltonianSimpleGraph H).maxDegree ≤ qubitDegreeBound k d :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (hamiltonianGraph_degree_le hk hd)

/-- **Proposition 3 (`deg(G) ∈ O(1)`, `main.tex:507–511`)**: for fixed locality `k` and
interaction degree `d`, there exists a constant `C` independent of the system size `|ι|` such
that every `k`-local Hamiltonian with interaction degree at most `d` has
`maxDegree(G) ≤ C`. -/
theorem hamiltonianGraph_maxDegree_O1 (k d : ℕ) :
    ∃ C : ℕ, ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (H : PauliHamiltonian κ),
      IsKLocal H k → HasBoundedInteractionDegree H d →
      (hamiltonianSimpleGraph H).maxDegree ≤ C :=
  ⟨qubitDegreeBound k d, fun _ hk hd ↦ hamiltonianGraph_maxDegree_le hk hd⟩

end DegreeBounds

/-! ### Counterexamples to intermediate proof steps in Section IV.3 -/

section DegreeBoundCounterexamples

/-- Helper 1-qubit Hamiltonian `H = X₀ + Y₀ + Z₀` (`k = 2, d = 0`). -/
private noncomputable def oneQubitAllSingleTerms : PauliHamiltonian (Fin 1) :=
  Finsupp.single (fun _ ↦ .X) 1 + Finsupp.single (fun _ ↦ .Y) 1 + Finsupp.single (fun _ ↦ .Z) 1

private theorem oneQubitAllSingleTerms_apply (p : PauliString (Fin 1)) :
    oneQubitAllSingleTerms p =
      if p 0 = .I then 0 else 1 := by
  have hfun : ∀ op : PauliOp, ((fun _ : Fin 1 ↦ op) = p) ↔ p 0 = op := by
    intro op
    constructor
    · rintro rfl; rfl
    · intro h; funext i; fin_cases i; exact h.symm
  simp only [oneQubitAllSingleTerms, Finsupp.add_apply, Finsupp.single_apply, hfun]
  cases p 0 <;> norm_num

/-- Counterexample 1 to Eq. `eq:lim_degvq` (`main.tex:525–527`): the 1-qubit Hamiltonian
`H = X₁ + Y₁ + Z₁` is `2`-local with interaction degree `0`, yet `deg(q₁) = 3 > C(0, 1) * 3² = 0`.
(Documented in `README.md` `## Formalization Notes`.) -/
theorem counterexample_eq_lim_degvq_zero :
    ∃ H : PauliHamiltonian (Fin 1),
      IsKLocal H 2 ∧
      HasBoundedInteractionDegree H 0 ∧
      (hamiltonianSimpleGraph H).degree (Sum.inl 0) = 3 ∧
      Nat.choose 0 (2 - 1) * 3 ^ 2 = 0 ∧
      ¬ ((hamiltonianSimpleGraph H).degree (Sum.inl 0) ≤ Nat.choose 0 (2 - 1) * 3 ^ 2) := by
  have hdeg0 : (hamiltonianSimpleGraph oneQubitAllSingleTerms).degree (Sum.inl 0) = 3 := by
    rw [qubitVertex_degree_eq_card]
    have hfilt : oneQubitAllSingleTerms.support.filter (fun p ↦ p 0 ≠ .I) =
        Finset.univ.filter (fun p : PauliString (Fin 1) ↦ pauliSupport p = {0}) := by
      ext p
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, oneQubitAllSingleTerms_apply,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hne⟩
        ext i
        fin_cases i
        simp [hne]
      · intro hS
        have h0 : p 0 ≠ .I := by
          have : (0 : Fin 1) ∈ pauliSupport p := by rw [hS]; simp
          exact mem_pauliSupport.1 this
        simp [h0]
    rw [hfilt, card_pauliStrings_with_support]
    norm_num
  have hzero : Nat.choose 0 (2 - 1) * 3 ^ 2 = 0 := by decide
  refine ⟨oneQubitAllSingleTerms, ?_, ?_, hdeg0, hzero, by omega⟩
  · intro p _
    rw [pauliWeight_eq_card]
    have hcard : (pauliSupport p).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    simp at hcard
    omega
  · intro v
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    have hdeg : (interactionGraph oneQubitAllSingleTerms).degree (0 : Fin 1) = 0 := by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, interactionGraph_adj_iff] at hw
      have hw0 : w = 0 := Subsingleton.elim w 0
      exact hw.1 hw0.symm
    omega

/-- Helper 2-qubit Hamiltonian containing all `12` Pauli strings acting non-trivially on qubit `0`
(3 weight-1 strings `X₀, Y₀, Z₀` and 9 weight-2 strings `{X,Y,Z} ⊗ {X,Y,Z}`). -/
private noncomputable def twoQubitFullOnZero : PauliHamiltonian (Fin 2) :=
  Finsupp.equivFunOnFinite.symm (fun p : PauliString (Fin 2) ↦ if p 0 ≠ .I then 1 else 0)

private theorem twoQubitFullOnZero_apply (p : PauliString (Fin 2)) :
    twoQubitFullOnZero p = if p 0 ≠ .I then 1 else 0 := by
  simp [twoQubitFullOnZero]

/-- Counterexample 2 to Eq. `eq:lim_degvq` (`main.tex:525–527`) with `d ≥ k - 1`, also witnessing
tightness of `qubitDegreeBound 2 1 = 12`: the 2-qubit Hamiltonian with all 3 single-qubit terms on
qubit 0 and all 9 two-qubit terms on `{0, 1}` is `2`-local with interaction degree `1`, yet
`deg(q₀) = 12 = qubitDegreeBound 2 1 > C(1, 1) * 3² = 9`. -/
theorem counterexample_eq_lim_degvq_pos :
    ∃ H : PauliHamiltonian (Fin 2),
      IsKLocal H 2 ∧
      HasBoundedInteractionDegree H 1 ∧
      (hamiltonianSimpleGraph H).degree (Sum.inl 0) = 12 ∧
      qubitDegreeBound 2 1 = 12 ∧
      Nat.choose 1 (2 - 1) * 3 ^ 2 = 9 ∧
      ¬ ((hamiltonianSimpleGraph H).degree (Sum.inl 0) ≤ Nat.choose 1 (2 - 1) * 3 ^ 2) := by
  have hdeg0 : (hamiltonianSimpleGraph twoQubitFullOnZero).degree (Sum.inl 0) = 12 := by
    rw [qubitVertex_degree_eq_card]
    have hfilt : twoQubitFullOnZero.support.filter (fun p ↦ p 0 ≠ .I) =
        Finset.univ.filter (fun p : PauliString (Fin 2) ↦ p 0 ≠ .I) := by
      ext p
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, twoQubitFullOnZero_apply,
        Finset.mem_univ, true_and]
      by_cases h0 : p 0 ≠ .I <;> simp [h0]
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun p : PauliString (Fin 2) ↦ p 0 ≠ .I)).card =
        Fintype.card (NonTrivialPauli × PauliOp) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun p hp ↦ (NonTrivialPauli.ofNeI (p 0) (Finset.mem_filter.1 hp).2, p 1))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁ 0 = p₂ 0 :=
          (NonTrivialPauli.ofNeI_eq_iff _ _).1 (congrArg Prod.fst h)
        have h2 : p₁ 1 = p₂ 1 := congrArg Prod.snd h
        funext i
        fin_cases i
        · exact h1
        · exact h2
      · rintro ⟨a, b⟩ _
        refine ⟨fun i ↦ if i = 0 then a.toPauliOp else b, ?_, ?_⟩
        · simp
        · ext <;> simp
    rw [hcard, Fintype.card_prod, card_nonTrivialPauli, card_pauliOp]
  have hbound : qubitDegreeBound 2 1 = 12 := by
    rw [qubitDegreeBound_eq_sum]
    decide
  have hnine : Nat.choose 1 (2 - 1) * 3 ^ 2 = 9 := by decide
  refine ⟨twoQubitFullOnZero, ?_, ?_, hdeg0, hbound, hnine, by omega⟩
  · intro p _
    rw [pauliWeight_eq_card]
    have hle : (pauliSupport p).card ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
    simpa using hle
  · intro v
    have hle : (interactionGraph twoQubitFullOnZero).degree v ≤ Fintype.card (Fin 2) - 1 :=
      SimpleGraph.degree_lt_card_verts (G := interactionGraph twoQubitFullOnZero) v
        |> Nat.le_pred_of_lt
    simpa using hle

/-- Helper 3-qubit single-term Hamiltonian `H = Z₀ Z₁ Z₂`. -/
private noncomputable def singleThreeBodyZ : PauliHamiltonian (Fin 3) :=
  Finsupp.single (fun _ ↦ .Z) 1

/-- Counterexample to the intermediate step `max_{v_T} deg(v_T) ≤ max_{v_Q} deg(v_Q)` at
`main.tex:533`: the 3-qubit Hamiltonian `H = Z₁ Z₂ Z₃` is `3`-local with interaction degree `2`,
has `deg(v_T) = 3`, and `deg(v_Q) = 1 < 3` for every qubit vertex `v_Q`.
(Documented in `README.md` `## Formalization Notes`.) -/
theorem counterexample_max_term_le_max_qubit :
    ∃ H : PauliHamiltonian (Fin 3),
      IsKLocal H 3 ∧
      HasBoundedInteractionDegree H 2 ∧
      ∃ t : H.support,
        (hamiltonianSimpleGraph H).degree (Sum.inr t) = 3 ∧
        ∀ i : Fin 3, (hamiltonianSimpleGraph H).degree (Sum.inl i) = 1 ∧
          (hamiltonianSimpleGraph H).degree (Sum.inl i) <
            (hamiltonianSimpleGraph H).degree (Sum.inr t) := by
  have hsupp : singleThreeBodyZ.support = {fun _ : Fin 3 ↦ .Z} := by
    simp [singleThreeBodyZ]
  have hmem : (fun _ : Fin 3 ↦ .Z) ∈ singleThreeBodyZ.support := by
    rw [hsupp]
    simp
  have hdeg_t : (hamiltonianSimpleGraph singleThreeBodyZ).degree
      (Sum.inr ⟨fun _ ↦ .Z, hmem⟩) = 3 := by
    rw [termVertex_degree_eq_pauliWeight, pauliWeight_eq_card]
    have hs : pauliSupport (fun _ : Fin 3 ↦ PauliOp.Z) = Finset.univ := by
      ext j; simp
    rw [hs]
    decide
  refine ⟨singleThreeBodyZ, ?_, ?_, ⟨fun _ ↦ .Z, hmem⟩, hdeg_t, ?_⟩
  · intro p _
    rw [pauliWeight_eq_card]
    have hle : (pauliSupport p).card ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
    simpa using hle
  · intro v
    have hle : (interactionGraph singleThreeBodyZ).degree v ≤ Fintype.card (Fin 3) - 1 :=
      SimpleGraph.degree_lt_card_verts (G := interactionGraph singleThreeBodyZ) v
        |> Nat.le_pred_of_lt
    simpa using hle
  · intro i
    have hdeg_q : (hamiltonianSimpleGraph singleThreeBodyZ).degree (Sum.inl i) = 1 := by
      rw [qubitVertex_degree_eq_card, hsupp, Finset.filter_singleton]
      simp
    exact ⟨hdeg_q, by omega⟩

end DegreeBoundCounterexamples

end Papers.arxiv_2511_23160

end
