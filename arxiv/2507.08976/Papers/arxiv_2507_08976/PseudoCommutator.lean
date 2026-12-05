module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08976.Defs

/-!
# Pseudocommutators, Derived Series, and Commutativization of BCK-Algebras

This module formalizes Section 3 (`\label{commutators}`, lines 260–460) of C. Matthew Evans,
*Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3, `Nilpotent_BCK-algebras__draft_2_.tex`), building
on the core definitions in `Papers.arxiv_2507_08976.Defs`: elementary properties of the
pseudocommutator $[x, y] := (x \wedge y) \cdot (y \wedge x)$ (where $x \wedge y :=
x \cdot (x \cdot y)$), commutator subalgebras $[S, T]$, inclusion and product laws, the derived
series $\mathbf{A}^{(k)}$, characterizations of commutativity via $\mathbf{A}' = \{0\}$ and
$\mathbf{A}/I$, properties of the derived ideal $\mathrm{DI}(\mathbf{A}) := (\mathbf{A}']$, the
universal property of the commutativization $\mathbf{A}^{\mathrm{comm}} :=
\mathbf{A}/\mathrm{DI}(\mathbf{A})$, functoriality, the adjunction hom-set equivalence
$(-)^{\mathrm{comm}} \dashv \mathsf{U}$, and reflectivity of commutative BCK-algebras.

## Main declarations

- `pseudoComm_le_of_eq_zero`, `pseudoComm_eq_zero_of_comm`,
  `paperMeet_comm_of_pseudoComm_eq_zero`, `bckMeet_comm_of_pseudoComm_eq_zero`,
  `pseudoComm_eq_zero_of_le`, `pseudoComm_bckSub_left`, `pseudoComm_bckSub_right`,
  `pseudoComm_zero`, `zero_pseudoComm`, `pseudoComm_self`, `map_pseudoComm`,
  `Prod.pseudoComm_eq`, `Pi.pseudoComm_apply`: elementary properties of the pseudocommutator.
- `commSubalgebra_prod_le`, `commSubalgebra_prod_eq`, `commSubalgebra_subalgebra_prod`:
  behavior of commutator subalgebras on direct products.
- `commSubalgebra_mono_left`, `commSubalgebra_mono`: monotonicity of commutator subalgebras.
- `derivedSeries_succ_le`, `derivedSeries_antitone`,
  `isCommutative_iff_derivedSubalgebra_eq_bot`, `IsCommutative.isSolvable`,
  `isCommutative_quotient_iff`: derived series monotonicity and commutativity criteria.
- `derivedIdeal_eq_sInf`, `derivedSubalgebra_le_derivedIdeal`: properties of the derived ideal
  $\mathrm{DI}(\mathbf{A})$.
- `isCommutative_commutativization`, `derivedIdeal_le_ker_of_isCommutative`,
  `commutativization_universal`, `commutativization_universal_comp`, `map_derivedIdeal_le`,
  `commutativizationMap`, `commutativizationMap_mk`, `commutativizationMap_id`,
  `commutativizationMap_comp`: commutativization, universal property, and functoriality.
- `commutativizationHomEquiv`, `commutativizationHomEquiv_apply`,
  `commutativizationHomEquiv_symm_comp`, `commutativizationHomEquiv_natural_left`,
  `commutativizationHomEquiv_natural_right`, `commutativization_bijective_of_isCommutative`:
  adjunction hom-set equivalence $(-)^{\mathrm{comm}} \dashv \mathsf{U}$ and reflectivity unit
  isomorphism.

## Source correspondence

Corresponds to `Nilpotent_BCK-algebras__draft_2_.tex` (v3,
Section 3, lines 260–460):

- Lemma `\ref{simple properties}` (`Nilpotent_BCK-algebras__draft_2_.tex:280-289`):
  `pseudoComm_le_of_eq_zero`, `pseudoComm_eq_zero_of_comm`,
  `paperMeet_comm_of_pseudoComm_eq_zero`, `bckMeet_comm_of_pseudoComm_eq_zero`,
  `pseudoComm_eq_zero_of_le`, `pseudoComm_bckSub_left`, `pseudoComm_bckSub_right`,
  `pseudoComm_zero`, `zero_pseudoComm`, `pseudoComm_self`.
- Lemma `\ref{derived products and inclusions}` (`Nilpotent_BCK-algebras__draft_2_.tex:317-325`):
  `commSubalgebra_mono_left`, `commSubalgebra_mono`, `commSubalgebra_prod_le`,
  `commSubalgebra_prod_eq`, `commSubalgebra_subalgebra_prod`.
- Derived series and commutativity (`Nilpotent_BCK-algebras__draft_2_.tex:341-348`):
  `derivedSeries_succ_le`, `derivedSeries_antitone`,
  `isCommutative_iff_derivedSubalgebra_eq_bot`, `IsCommutative.isSolvable`,
  `isCommutative_quotient_iff`.
- Derived ideal (`Nilpotent_BCK-algebras__draft_2_.tex:350-354`):
  `derivedIdeal_eq_sInf`, `derivedSubalgebra_le_derivedIdeal`,
  `isCommutative_commutativization`.
- Theorem `\ref{universal prop}` (`Nilpotent_BCK-algebras__draft_2_.tex:410-427`):
  `derivedIdeal_le_ker_of_isCommutative`, `commutativization_universal`,
  `commutativization_universal_comp`.
- Theorem `\ref{hom props of derived ideal}` (`Nilpotent_BCK-algebras__draft_2_.tex:429-459`):
  `map_derivedIdeal_le`, `commutativizationMap`, `commutativizationMap_mk`,
  `commutativizationMap_id`, `commutativizationMap_comp`, `commutativizationHomEquiv`,
  `commutativizationHomEquiv_apply`, `commutativizationHomEquiv_symm_comp`,
  `commutativizationHomEquiv_natural_left`, `commutativizationHomEquiv_natural_right`,
  `commutativization_bijective_of_isCommutative`.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section PseudoComm

variable {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]

/-- Lemma `\ref{simple properties}`(1) (`Nilpotent_BCK-algebras__draft_2_.tex:283`):
If $[x, y] = 0$, then $x \wedge y \le y \wedge x$. -/
theorem pseudoComm_le_of_eq_zero {x y : A} (h : pseudoComm x y = 0) :
    paperMeet x y ≤ paperMeet y x := by
  rw [pseudoComm_def] at h
  exact (le_iff_bckSub_eq_zero _ _).2 h

/-- Lemma `\ref{simple properties}`(2) (`Nilpotent_BCK-algebras__draft_2_.tex:284`):
If $x \wedge y = y \wedge x$, then $[x, y] = 0$. -/
theorem pseudoComm_eq_zero_of_comm {x y : A} (h : paperMeet x y = paperMeet y x) :
    pseudoComm x y = 0 := by
  rw [pseudoComm_def, h, bckSub_self]

/-- From Lemma `\ref{simple properties}`(1): if $[x, y] = 0$ and $[y, x] = 0$, then
$x \wedge y = y \wedge x$. -/
theorem paperMeet_comm_of_pseudoComm_eq_zero {x y : A}
    (hxy : pseudoComm x y = 0) (hyx : pseudoComm y x = 0) :
    paperMeet x y = paperMeet y x :=
  SubtractiveBCKAlgebra.le_antisymm
    (pseudoComm_le_of_eq_zero hxy) (pseudoComm_le_of_eq_zero hyx)

/-- Equivalent `bckMeet` form of `paperMeet_comm_of_pseudoComm_eq_zero`: if $[x, y] = 0$ and
$[y, x] = 0$, then `bckMeet x y = bckMeet y x`. -/
theorem bckMeet_comm_of_pseudoComm_eq_zero {x y : A}
    (hxy : pseudoComm x y = 0) (hyx : pseudoComm y x = 0) :
    bckMeet x y = bckMeet y x := by
  rw [← paperMeet_eq_bckMeet_swap y x, ← paperMeet_eq_bckMeet_swap x y]
  exact paperMeet_comm_of_pseudoComm_eq_zero hyx hxy

/-- Lemma `\ref{simple properties}`(3) (`Nilpotent_BCK-algebras__draft_2_.tex:285`):
If $y \le x$, then $[x, y] = 0$. -/
theorem pseudoComm_eq_zero_of_le {x y : A} (h : y ≤ x) : pseudoComm x y = 0 := by
  have hyx : paperMeet y x = y := by
    rw [paperMeet_def, (le_iff_bckSub_eq_zero y x).1 h, bckSub_zero]
  rw [pseudoComm_def, hyx, ← le_iff_bckSub_eq_zero, paperMeet_def]
  exact bckSub_bckSub_le x y

/-- Lemma `\ref{simple properties}`(4a) (`Nilpotent_BCK-algebras__draft_2_.tex:286`):
$[x, y] \cdot x = 0$ (i.e. $[x, y] \le x$). -/
@[simp, grind =]
theorem pseudoComm_bckSub_left (x y : A) : bckSub (pseudoComm x y) x = 0 := by
  rw [pseudoComm_def, ← le_iff_bckSub_eq_zero]
  exact SubtractiveBCKAlgebra.le_trans (bckSub_le_self _ _)
    (by rw [paperMeet_def]; exact bckSub_le_self _ _)

/-- Lemma `\ref{simple properties}`(4b) (`Nilpotent_BCK-algebras__draft_2_.tex:286`):
$[x, y] \cdot y = 0$ (i.e. $[x, y] \le y$). -/
@[simp, grind =]
theorem pseudoComm_bckSub_right (x y : A) : bckSub (pseudoComm x y) y = 0 := by
  rw [pseudoComm_def, ← le_iff_bckSub_eq_zero]
  exact SubtractiveBCKAlgebra.le_trans (bckSub_le_self _ _)
    (by rw [paperMeet_def]; exact bckSub_bckSub_le _ _)

/-- Lemma `\ref{simple properties}`(5a) (`Nilpotent_BCK-algebras__draft_2_.tex:287`):
$[x, 0] = 0$. -/
@[simp, grind =]
theorem pseudoComm_zero (x : A) : pseudoComm x 0 = 0 := by
  simp only [pseudoComm_def, paperMeet_eq_bckMeet_swap, zero_bckMeet, bckMeet_zero, bckSub_self]

/-- Lemma `\ref{simple properties}`(5b) (`Nilpotent_BCK-algebras__draft_2_.tex:287`):
$[0, x] = 0$. -/
@[simp, grind =]
theorem zero_pseudoComm (x : A) : pseudoComm 0 x = 0 := by
  simp only [pseudoComm_def, paperMeet_eq_bckMeet_swap, bckMeet_zero, zero_bckMeet, bckSub_self]

/-- Lemma `\ref{simple properties}`(5c) (`Nilpotent_BCK-algebras__draft_2_.tex:287`):
$[x, x] = 0$. -/
@[simp, grind =]
theorem pseudoComm_self (x : A) : pseudoComm x x = 0 := by
  rw [pseudoComm_def, bckSub_self]

/-- Homomorphisms preserve `pseudoComm`. -/
@[simp, grind =]
theorem map_pseudoComm (φ : BCKHom A B) (x y : A) :
    φ (pseudoComm x y) = pseudoComm (φ x) (φ y) := by
  simp only [pseudoComm_def, paperMeet_eq_bckMeet_swap, φ.map_bckSub, φ.map_bckMeet]

/-- Pseudo-commutator in a binary product `A × B`. -/
@[simp]
theorem Prod.pseudoComm_eq (p q : A × B) :
    pseudoComm p q = (pseudoComm p.1 q.1, pseudoComm p.2 q.2) := rfl

/-- Pseudo-commutator in an indexed product `∀ i, C i`. -/
@[simp]
theorem Pi.pseudoComm_apply {ι : Type*} {C : ι → Type*} [∀ i, SubtractiveBCKAlgebra (C i)]
    (f g : ∀ i, C i) (i : ι) : pseudoComm f g i = pseudoComm (f i) (g i) := rfl

/-- Lemma `\ref{derived products and inclusions}`(2)
(`Nilpotent_BCK-algebras__draft_2_.tex:322-323`):
$[S \times T, U \times V]_{\mathbf{A} \times \mathbf{B}} \le [S, U]_{\mathbf{A}} \times
[T, V]_{\mathbf{B}}$ (unconditionally in Lean, and in particular for nonempty subsets). -/
theorem commSubalgebra_prod_le (S U : Set A) (T V : Set B) :
    commSubalgebra (S ×ˢ T) (U ×ˢ V) ≤
      prodSubalgebra (commSubalgebra S U) (commSubalgebra T V) := by
  simp only [commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact ⟨BCKSubalgebra.subset_closure ⟨s, hs, u, hu, rfl⟩,
    BCKSubalgebra.subset_closure ⟨t, ht, v, hv, rfl⟩⟩

/-- Equality refinement of Lemma `\ref{derived products and inclusions}`(2):
$[S \times T, U \times V] = [S, U] \times [T, V]$ whenever $S, U, T, V$ are nonempty with
$0 \in S \cup U$ and $0 \in T \cup V$. -/
theorem commSubalgebra_prod_eq {S U : Set A} {T V : Set B}
    (hS_ne : S.Nonempty) (hU_ne : U.Nonempty) (hT_ne : T.Nonempty) (hV_ne : V.Nonempty)
    (hA : (0 : A) ∈ S ∨ (0 : A) ∈ U) (hB : (0 : B) ∈ T ∨ (0 : B) ∈ V) :
    commSubalgebra (S ×ˢ T) (U ×ˢ V) =
      prodSubalgebra (commSubalgebra S U) (commSubalgebra T V) := by
  apply _root_.le_antisymm (commSubalgebra_prod_le S U T V)
  have h0A : (0 : A) ∈ {z : A | ∃ s ∈ S, ∃ u ∈ U, z = pseudoComm s u} := by
    rcases hA with hS | hU
    · rcases hU_ne with ⟨u, hu⟩
      exact ⟨0, hS, u, hu, (zero_pseudoComm u).symm⟩
    · rcases hS_ne with ⟨s, hs⟩
      exact ⟨s, hs, 0, hU, (pseudoComm_zero s).symm⟩
  have h0B : (0 : B) ∈ {z : B | ∃ t ∈ T, ∃ v ∈ V, z = pseudoComm t v} := by
    rcases hB with hT | hV
    · rcases hV_ne with ⟨v, hv⟩
      exact ⟨0, hT, v, hv, (zero_pseudoComm v).symm⟩
    · rcases hT_ne with ⟨t, ht⟩
      exact ⟨t, ht, 0, hV, (pseudoComm_zero t).symm⟩
  have left_pair : ∀ a ∈ commSubalgebra S U,
      ∀ b ∈ {z : B | ∃ t ∈ T, ∃ v ∈ V, z = pseudoComm t v},
      (a, b) ∈ commSubalgebra (S ×ˢ T) (U ×ˢ V) := by
    intro a ha
    rw [commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at ha
    induction ha with
    | basic ha =>
      intro b hb
      rcases ha with ⟨s, hs, u, hu, rfl⟩
      rcases hb with ⟨t, ht, v, hv, rfl⟩
      rw [commSubalgebra_def]
      exact BCKSubalgebra.subset_closure ⟨(s, t), ⟨hs, ht⟩, (u, v), ⟨hu, hv⟩, rfl⟩
    | zero =>
      intro b hb
      rcases hb with ⟨t, ht, v, hv, rfl⟩
      rw [commSubalgebra_def]
      rcases hA with hS | hU
      · rcases hU_ne with ⟨u, hu⟩
        exact BCKSubalgebra.subset_closure
          ⟨(0, t), ⟨hS, ht⟩, (u, v), ⟨hu, hv⟩, by simp only [Prod.pseudoComm_eq, zero_pseudoComm]⟩
      · rcases hS_ne with ⟨s, hs⟩
        exact BCKSubalgebra.subset_closure
          ⟨(s, t), ⟨hs, ht⟩, (0, v), ⟨hU, hv⟩, by simp only [Prod.pseudoComm_eq, pseudoComm_zero]⟩
    | bckSub _ _ iha₁ iha₂ =>
      intro b hb
      have h1 := iha₁ b hb
      have h2 := iha₂ 0 h0B
      have hsub := (commSubalgebra (S ×ˢ T) (U ×ˢ V)).bckSub_mem h1 h2
      change (bckSub _ _, bckSub _ _) ∈ commSubalgebra (S ×ˢ T) (U ×ˢ V) at hsub
      rwa [bckSub_zero] at hsub
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  change b ∈ commSubalgebra T V at hb
  rw [commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hb
  induction hb generalizing a with
  | basic hb => exact left_pair a ha _ hb
  | zero => exact left_pair a ha 0 h0B
  | bckSub _ _ ihb₁ ihb₂ =>
    have h1 := ihb₁ a ha
    have h2 := ihb₂ 0 (commSubalgebra S U).zero_mem
    have hsub := (commSubalgebra (S ×ˢ T) (U ×ˢ V)).bckSub_mem h1 h2
    change (bckSub a 0, bckSub _ _) ∈ commSubalgebra (S ×ˢ T) (U ×ˢ V) at hsub
    rwa [bckSub_zero] at hsub

/-- Subalgebra corollary of Lemma `\ref{derived products and inclusions}`(2):
$[S \times T, U \times V] = [S, U] \times [T, V]$ for all subalgebras $S, U \le \mathbf{A}$ and
$T, V \le \mathbf{B}$. -/
theorem commSubalgebra_subalgebra_prod (S U : BCKSubalgebra A) (T V : BCKSubalgebra B) :
    commSubalgebra ((S : Set A) ×ˢ (T : Set B)) ((U : Set A) ×ˢ (V : Set B)) =
      prodSubalgebra (commSubalgebra S U) (commSubalgebra T V) :=
  commSubalgebra_prod_eq ⟨0, S.zero_mem⟩ ⟨0, U.zero_mem⟩ ⟨0, T.zero_mem⟩ ⟨0, V.zero_mem⟩
    (Or.inl S.zero_mem) (Or.inl T.zero_mem)

/-- Specialization of Lemma `\ref{derived products and inclusions}`(1)
(`Nilpotent_BCK-algebras__draft_2_.tex:320`): if $S \subseteq T \subseteq \mathbf{A}$, then
$[S, \mathbf{A}] \le [T, \mathbf{A}]$. -/
theorem commSubalgebra_mono_left {S T : Set A} (h : S ⊆ T) :
    commSubalgebra S Set.univ ≤ commSubalgebra T Set.univ := by
  rw [commSubalgebra_def, commSubalgebra_def]
  apply BCKSubalgebra.closure_mono
  rintro _ ⟨s, hs, a, ha, rfl⟩
  exact ⟨s, h hs, a, ha, rfl⟩

/-- Lemma `\ref{derived products and inclusions}`(1) (`Nilpotent_BCK-algebras__draft_2_.tex:320`):
monotonicity of `commSubalgebra` in both arguments (holding unconditionally in Lean, and in
particular for nonempty subsets). -/
theorem commSubalgebra_mono {S₁ S₂ T₁ T₂ : Set A} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    commSubalgebra S₁ T₁ ≤ commSubalgebra S₂ T₂ := by
  rw [commSubalgebra_def, commSubalgebra_def]
  apply BCKSubalgebra.closure_mono
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact ⟨s, hS hs, t, hT ht, rfl⟩

end PseudoComm

section DerivedSeries

/-- The derived series is descending: $\mathbf{A}^{(k+1)} \le \mathbf{A}^{(k)}$
(`Nilpotent_BCK-algebras__draft_2_.tex:343-344`). -/
theorem derivedSeries_succ_le (A : Type*) [SubtractiveBCKAlgebra A] (k : ℕ) :
    derivedSeries A (k + 1) ≤ derivedSeries A k := by
  rw [derivedSeries_succ, commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [pseudoComm_def, paperMeet_def, paperMeet_def]
  exact (derivedSeries A k).bckSub_mem
    ((derivedSeries A k).bckSub_mem hs ((derivedSeries A k).bckSub_mem hs ht))
    ((derivedSeries A k).bckSub_mem ht ((derivedSeries A k).bckSub_mem ht hs))

/-- Antitonicity of the derived series (`Nilpotent_BCK-algebras__draft_2_.tex:344`). -/
theorem derivedSeries_antitone (A : Type*) [SubtractiveBCKAlgebra A] :
    Antitone (derivedSeries A) :=
  antitone_nat_of_succ_le (derivedSeries_succ_le A)

/-- Najafi (2013) (`Nilpotent_BCK-algebras__draft_2_.tex:347`): $\mathbf{A}$ is commutative if and
only if $\mathbf{A}' = \{0\}$. -/
theorem isCommutative_iff_derivedSubalgebra_eq_bot (A : Type*) [SubtractiveBCKAlgebra A] :
    IsCommutative A ↔ derivedSubalgebra A = ⊥ := by
  constructor
  · intro hcomm
    apply _root_.le_antisymm _ bot_le
    rw [derivedSubalgebra_def, commSubalgebra_def]
    apply BCKSubalgebra.closure_le
    rintro _ ⟨s, _, t, _, rfl⟩
    change pseudoComm s t ∈ (⊥ : BCKSubalgebra A)
    rw [BCKSubalgebra.mem_bot]
    exact pseudoComm_eq_zero_of_comm (hcomm t s)
  · intro hbot x y
    have hmem : pseudoComm x y ∈ derivedSubalgebra A := by
      rw [derivedSubalgebra_def, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure ⟨x, Set.mem_univ x, y, Set.mem_univ y, rfl⟩
    rw [hbot, BCKSubalgebra.mem_bot] at hmem
    have hmem' : pseudoComm y x ∈ derivedSubalgebra A := by
      rw [derivedSubalgebra_def, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure ⟨y, Set.mem_univ y, x, Set.mem_univ x, rfl⟩
    rw [hbot, BCKSubalgebra.mem_bot] at hmem'
    exact bckMeet_comm_of_pseudoComm_eq_zero hmem hmem'

/-- Najafi (2013) (`Nilpotent_BCK-algebras__draft_2_.tex:347`): any commutative BCK-algebra is
solvable. -/
theorem IsCommutative.isSolvable {A : Type*} [SubtractiveBCKAlgebra A] (h : IsCommutative A) :
    IsSolvable A :=
  (isSolvable_iff A).2
    ⟨1, by rw [derivedSeries_one]; exact (isCommutative_iff_derivedSubalgebra_eq_bot A).1 h⟩

/-- Najafi–Saied (2014) (`Nilpotent_BCK-algebras__draft_2_.tex:347-348`): for an ideal
$I \trianglelefteq \mathbf{A}$, the quotient $\mathbf{A}/I$ is commutative if and only if
$\mathbf{A}' \le I$. -/
theorem isCommutative_quotient_iff {A : Type*} [SubtractiveBCKAlgebra A] (I : BCKIdeal A) :
    IsCommutative (BCKIdeal.Quotient I) ↔ derivedSubalgebra A ≤ I.toBCKSubalgebra := by
  constructor
  · intro hcomm
    rw [derivedSubalgebra_def, commSubalgebra_def]
    apply BCKSubalgebra.closure_le
    rintro _ ⟨x, _, y, _, rfl⟩
    rw [SetLike.mem_coe, BCKIdeal.mem_toBCKSubalgebra,
      ← BCKIdeal.Quotient.mk_eq_zero_iff, map_pseudoComm]
    exact pseudoComm_eq_zero_of_comm
      (hcomm (BCKIdeal.Quotient.mk I y) (BCKIdeal.Quotient.mk I x))
  · intro hle
    rw [isCommutative_iff_derivedSubalgebra_eq_bot]
    apply _root_.le_antisymm _ bot_le
    rw [derivedSubalgebra_def, commSubalgebra_def]
    apply BCKSubalgebra.closure_le
    rintro _ ⟨qx, _, qy, _, rfl⟩
    rcases BCKIdeal.Quotient.mk_surjective I qx with ⟨x, rfl⟩
    rcases BCKIdeal.Quotient.mk_surjective I qy with ⟨y, rfl⟩
    change pseudoComm (BCKIdeal.Quotient.mk I x) (BCKIdeal.Quotient.mk I y) ∈ (⊥ : BCKSubalgebra _)
    rw [BCKSubalgebra.mem_bot, ← map_pseudoComm, BCKIdeal.Quotient.mk_eq_zero_iff]
    refine BCKIdeal.mem_toBCKSubalgebra.1 (hle ?_)
    rw [derivedSubalgebra_def, commSubalgebra_def]
    exact BCKSubalgebra.subset_closure ⟨x, Set.mem_univ x, y, Set.mem_univ y, rfl⟩

/-- Characterization of $\mathrm{DI}(\mathbf{A})$ as the intersection of all ideals containing
$\mathbf{A}'$ (`Nilpotent_BCK-algebras__draft_2_.tex:352`). -/
theorem derivedIdeal_eq_sInf (A : Type*) [SubtractiveBCKAlgebra A] :
    derivedIdeal A = sInf {I : BCKIdeal A | (derivedSubalgebra A : Set A) ⊆ I} := by
  rw [derivedIdeal_def]
  apply _root_.le_antisymm
  · rw [le_sInf_iff]
    intro I hI
    exact BCKIdeal.closure_le hI
  · exact sInf_le BCKIdeal.subset_closure

/-- $\mathbf{A}' \le \mathrm{DI}(\mathbf{A})$ (`Nilpotent_BCK-algebras__draft_2_.tex:354`). -/
theorem derivedSubalgebra_le_derivedIdeal (A : Type*) [SubtractiveBCKAlgebra A] :
    derivedSubalgebra A ≤ (derivedIdeal A).toBCKSubalgebra := by
  intro _ hx
  rw [SetLike.mem_coe, BCKIdeal.mem_toBCKSubalgebra, derivedIdeal_def]
  exact BCKIdeal.subset_closure hx

/-- The commutativization $\mathbf{A}^{\mathrm{comm}}$ is always commutative
(`Nilpotent_BCK-algebras__draft_2_.tex:354`). -/
theorem isCommutative_commutativization (A : Type*) [SubtractiveBCKAlgebra A] :
    IsCommutative (Commutativization A) :=
  (isCommutative_quotient_iff (derivedIdeal A)).2 (derivedSubalgebra_le_derivedIdeal A)

/-- For any homomorphism $\varphi : \mathbf{A} \to \mathbf{C}$ with $\mathbf{C}$ commutative,
$\mathrm{DI}(\mathbf{A}) \le \ker(\varphi)$ (`Nilpotent_BCK-algebras__draft_2_.tex:425`). -/
theorem derivedIdeal_le_ker_of_isCommutative {A C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra C] (hC : IsCommutative C) (φ : BCKHom A C) :
    derivedIdeal A ≤ BCKIdeal.ker φ := by
  rw [derivedIdeal_def]
  apply BCKIdeal.closure_le
  intro z hz
  change z ∈ derivedSubalgebra A at hz
  rw [derivedSubalgebra_def, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hz
  induction hz with
  | basic hz =>
    rcases hz with ⟨x, _, y, _, rfl⟩
    change pseudoComm x y ∈ BCKIdeal.ker φ
    rw [BCKIdeal.mem_ker, map_pseudoComm]
    exact pseudoComm_eq_zero_of_comm (hC (φ y) (φ x))
  | zero => exact (BCKIdeal.ker φ).zero_mem
  | bckSub _ _ ih₁ ih₂ => exact (BCKIdeal.ker φ).bckSub_mem ih₁ ih₂

/-- Theorem `\ref{universal prop}` (`Nilpotent_BCK-algebras__draft_2_.tex:410-412`): Universal
property of commutativization: for any BCK homomorphism $\varphi : \mathbf{A} \to \mathbf{C}$ with
$\mathbf{C}$ commutative, there exists a unique homomorphism
$\psi : \mathbf{A}^{\mathrm{comm}} \to \mathbf{C}$ with $\varphi = \psi \circ \pi$. -/
theorem commutativization_universal {A C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra C] (hC : IsCommutative C) (φ : BCKHom A C) :
    ∃! ψ : BCKHom (Commutativization A) C, ∀ x : A, ψ (commutativizationMk A x) = φ x := by
  have hker := derivedIdeal_le_ker_of_isCommutative hC φ
  refine ⟨BCKIdeal.Quotient.lift (derivedIdeal A) φ hker, fun _ ↦ rfl, fun ψ hψ ↦ ?_⟩
  exact BCKIdeal.Quotient.lift_unique (derivedIdeal A) φ hker ψ hψ

/-- Theorem `\ref{universal prop}` (`Nilpotent_BCK-algebras__draft_2_.tex:410-412`) in
homomorphism composition form $\psi \circ \pi = \varphi$. -/
theorem commutativization_universal_comp {A C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra C] (hC : IsCommutative C) (φ : BCKHom A C) :
    ∃! ψ : BCKHom (Commutativization A) C, ψ.comp (commutativizationMk A) = φ := by
  rcases commutativization_universal hC φ with ⟨ψ, hψ, huniq⟩
  exact ⟨ψ, BCKHom.ext hψ, fun ψ' hψ' ↦ huniq ψ' (fun x ↦ DFunLike.congr_fun hψ' x)⟩

/-- Theorem `\ref{hom props of derived ideal}`(1) (`Nilpotent_BCK-algebras__draft_2_.tex:432`):
For any homomorphism $\varphi : \mathbf{A} \to \mathbf{B}$, $\varphi(\mathrm{DI}(\mathbf{A}))
\subseteq \mathrm{DI}(\mathbf{B})$. -/
theorem map_derivedIdeal_le {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (φ : BCKHom A B) :
    φ '' (derivedIdeal A : Set A) ⊆ (derivedIdeal B : Set B) := by
  have hsub : φ '' (derivedSubalgebra A : Set A) ⊆ (derivedSubalgebra B : Set B) := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ derivedSubalgebra A at hx
    rw [derivedSubalgebra_def, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
    induction hx with
    | basic hx =>
      rcases hx with ⟨a, _, c, _, rfl⟩
      rw [map_pseudoComm, derivedSubalgebra_def, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure ⟨φ a, Set.mem_univ _, φ c, Set.mem_univ _, rfl⟩
    | zero =>
      rw [φ.map_zero]
      exact (derivedSubalgebra B).zero_mem
    | bckSub _ _ iha ihb =>
      rw [φ.map_bckSub]
      exact (derivedSubalgebra B).bckSub_mem iha ihb
  have hmap : ∀ (l : List A) (x : A),
      (l.map φ).foldl bckSub (φ x) = φ (l.foldl bckSub x) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro x
      simp only [List.map_cons, List.foldl_cons, ← φ.map_bckSub]
      exact ih (bckSub x a)
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ derivedIdeal A at hx
  rw [derivedIdeal_def, BCKIdeal.mem_closure_iff] at hx
  rcases hx with ⟨l, hl, hfold⟩
  change φ x ∈ derivedIdeal B
  rw [derivedIdeal_def, BCKIdeal.mem_closure_iff]
  refine ⟨l.map φ, ?_, ?_⟩
  · intro b hb
    rcases List.mem_map.1 hb with ⟨a, ha, rfl⟩
    exact hsub ⟨a, hl a ha, rfl⟩
  · rw [hmap, hfold, φ.map_zero]

/-- Theorem `\ref{hom props of derived ideal}`(2) (`Nilpotent_BCK-algebras__draft_2_.tex:433-434`):
Induced homomorphism $\Phi : \mathbf{A}^{\mathrm{comm}} \to \mathbf{B}^{\mathrm{comm}}$ sending
$C_x \mapsto C_{\varphi(x)}$. -/
@[expose]
def commutativizationMap {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (φ : BCKHom A B) :
    BCKHom (Commutativization A) (Commutativization B) :=
  BCKIdeal.Quotient.lift (derivedIdeal A) ((commutativizationMk B).comp φ) fun x hx ↦ by
    change x ∈ derivedIdeal A at hx
    change x ∈ BCKIdeal.ker ((commutativizationMk B).comp φ)
    rw [BCKIdeal.mem_ker, BCKHom.comp_apply, commutativizationMk_def,
      BCKIdeal.Quotient.mk_eq_zero_iff]
    exact map_derivedIdeal_le φ ⟨x, hx, rfl⟩

@[simp]
theorem commutativizationMap_mk {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (φ : BCKHom A B) (x : A) :
    commutativizationMap φ (commutativizationMk A x) = commutativizationMk B (φ x) := rfl

/-- Functoriality on identity: $\mathrm{id}_{\mathbf{A}}^{\mathrm{comm}} =
\mathrm{id}_{\mathbf{A}^{\mathrm{comm}}}$. -/
theorem commutativizationMap_id (A : Type*) [SubtractiveBCKAlgebra A] :
    commutativizationMap (BCKHom.id A) = BCKHom.id (Commutativization A) := by
  ext q
  rcases BCKIdeal.Quotient.mk_surjective (derivedIdeal A) q with ⟨x, rfl⟩
  rfl

/-- Functoriality on composition: $(\psi \circ \varphi)^{\mathrm{comm}} =
\psi^{\mathrm{comm}} \circ \varphi^{\mathrm{comm}}$. -/
theorem commutativizationMap_comp {A B C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra B] [SubtractiveBCKAlgebra C]
    (ψ : BCKHom B C) (φ : BCKHom A B) :
    commutativizationMap (ψ.comp φ) =
      (commutativizationMap ψ).comp (commutativizationMap φ) := by
  ext q
  rcases BCKIdeal.Quotient.mk_surjective (derivedIdeal A) q with ⟨x, rfl⟩
  rfl

/-- Theorem `\ref{hom props of derived ideal}`(3) (`Nilpotent_BCK-algebras__draft_2_.tex:435-458`):
Hom-set equivalence $\mathrm{Hom}_{\mathbf{cBCK}}(\mathbf{A}^{\mathrm{comm}}, \mathbf{C}) \simeq
\mathrm{Hom}_{\mathbf{BCK}}(\mathbf{A}, \mathbf{C})$ witnessing the adjunction
$(-)^{\mathrm{comm}} \dashv \mathsf{U}$. -/
@[expose]
def commutativizationHomEquiv {A C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra C] (hC : IsCommutative C) :
    BCKHom (Commutativization A) C ≃ BCKHom A C where
  toFun ψ := ψ.comp (commutativizationMk A)
  invFun φ :=
    BCKIdeal.Quotient.lift (derivedIdeal A) φ (derivedIdeal_le_ker_of_isCommutative hC φ)
  left_inv ψ := by
    ext q
    rcases BCKIdeal.Quotient.mk_surjective (derivedIdeal A) q with ⟨x, rfl⟩
    rfl
  right_inv φ := BCKHom.ext fun _ ↦ rfl

@[simp]
theorem commutativizationHomEquiv_apply {A C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra C] (hC : IsCommutative C)
    (ψ : BCKHom (Commutativization A) C) :
    commutativizationHomEquiv hC ψ = ψ.comp (commutativizationMk A) := rfl

@[simp]
theorem commutativizationHomEquiv_symm_comp {A C : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra C] (hC : IsCommutative C) (φ : BCKHom A C) :
    ((commutativizationHomEquiv hC).symm φ).comp (commutativizationMk A) = φ :=
  (commutativizationHomEquiv hC).apply_symm_apply φ

/-- Naturality of `commutativizationHomEquiv` in the source BCK-algebra. -/
theorem commutativizationHomEquiv_natural_left {A' A C : Type*}
    [SubtractiveBCKAlgebra A'] [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra C]
    (hC : IsCommutative C) (f : BCKHom A' A) (ψ : BCKHom (Commutativization A) C) :
    commutativizationHomEquiv hC (ψ.comp (commutativizationMap f)) =
      (commutativizationHomEquiv hC ψ).comp f :=
  BCKHom.ext fun _ ↦ rfl

/-- Naturality of `commutativizationHomEquiv` in the commutative target BCK-algebra. -/
theorem commutativizationHomEquiv_natural_right {A C C' : Type*}
    [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra C] [SubtractiveBCKAlgebra C']
    (hC : IsCommutative C) (hC' : IsCommutative C')
    (g : BCKHom C C') (ψ : BCKHom (Commutativization A) C) :
    commutativizationHomEquiv hC' (g.comp ψ) =
      g.comp (commutativizationHomEquiv hC ψ) :=
  BCKHom.ext fun _ ↦ rfl

/-- Reflectivity unit isomorphism: when $\mathbf{A}$ is already commutative, the natural
projection $\pi : \mathbf{A} \to \mathbf{A}^{\mathrm{comm}}$ is bijective. -/
theorem commutativization_bijective_of_isCommutative {A : Type*} [SubtractiveBCKAlgebra A]
    (hA : IsCommutative A) :
    Function.Bijective (commutativizationMk A) := by
  have hdi : derivedIdeal A = ⊥ := by
    apply _root_.le_antisymm _ bot_le
    rw [derivedIdeal_def]
    apply BCKIdeal.closure_le
    rw [(isCommutative_iff_derivedSubalgebra_eq_bot A).1 hA]
    rintro _ hx
    rw [SetLike.mem_coe, BCKSubalgebra.mem_bot] at hx
    rw [hx]
    exact (⊥ : BCKIdeal A).zero_mem
  constructor
  · intro x y hxy
    rcases (BCKIdeal.Quotient.mk_eq_mk_iff (derivedIdeal A) x y).1 hxy with ⟨h1, h2⟩
    rw [hdi, BCKIdeal.mem_bot] at h1 h2
    exact SubtractiveBCKAlgebra.le_antisymm
      ((le_iff_bckSub_eq_zero _ _).2 h1) ((le_iff_bckSub_eq_zero _ _).2 h2)
  · exact BCKIdeal.Quotient.mk_surjective (derivedIdeal A)

end DerivedSeries

end

end Papers.arxiv_2507_08976
