module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10246.GenericSequences

import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Init

/-!
# The LGB Algorithm (Section 3)

This module formalizes Section 3 of Sakata–Takagi (`arXiv:2505.10246`,
`main.tex` lines 346–460):

* `maxDegRevLex`, `topN`: selection of the `N` largest monomials under graded reverse
  lexicographic order (`degRevLex`).
* `nonDivisibleMonomials`, `lgbStep`, `lgbState`, `lgb`: **Algorithm 2 (`LGB`)**
  (`main.tex:356-376`), iteratively constructing the set `L_G` of minimal leading monomials by
  degree until `HPS(⟨L_G⟩)` equals the target Hilbert series.
* `lgbState_eq_minGenerators_lt`: exact degree-by-degree loop invariant for any weakly
  reverse-lexicographic monomial ideal.
* `lgb_terminates_of_isWeaklyRevLex`, `lgb_terminates_generic` (**Theorem 3**,
  `main.tex:407-427`): finite termination via Dickson's lemma.
* `lgb_correct_of_isWeaklyRevLex`, `lgb_eq_leadingMonomials_of_isMinimalGroebnerBasis`,
  `lgb_correct_generic` (**Theorem 2**, `main.tex:380-405`): exact recovery of the minimal
  Gröbner basis leading monomials.
* `toyExample_*` (**Section 3.1 Toy Example**, `main.tex:430-460`): complete formal verification
  of `n = 3, m = 4, d = (2, 2, 3, 4)` and all five loop iterations.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

section TopN

/-- The maximum element of a nonempty finite set of monomials in `n` variables under `degRevLex`. -/
noncomputable def maxDegRevLex {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    Fin n →₀ ℕ :=
  (degRevLex (σ := Fin n)).toSyn.symm
    ((S.image (degRevLex (σ := Fin n)).toSyn).max' (hS.image _))

/-- `maxDegRevLex S hS` belongs to `S`. -/
theorem maxDegRevLex_mem {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    maxDegRevLex S hS ∈ S := by
  have hmem := Finset.max'_mem (S.image (degRevLex (σ := Fin n)).toSyn) (hS.image _)
  rw [Finset.mem_image] at hmem
  obtain ⟨a, haS, ha⟩ := hmem
  rw [maxDegRevLex, ← ha, AddEquiv.symm_apply_apply]
  exact haS

/-- Every element of `S` is `≤ maxDegRevLex S hS` under `degRevLex`. -/
theorem le_maxDegRevLex {n : ℕ} {S : Finset (Fin n →₀ ℕ)} (hS : S.Nonempty)
    {a : Fin n →₀ ℕ} (ha : a ∈ S) :
    (degRevLex (σ := Fin n)).toSyn a ≤ (degRevLex (σ := Fin n)).toSyn (maxDegRevLex S hS) := by
  rw [maxDegRevLex, AddEquiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ ha)

/-- Select the `N` largest elements of a finite set `B` of monomials under `degRevLex`
(or all of `B` if `B.card ≤ N`). -/
noncomputable def topN {n : ℕ} : Finset (Fin n →₀ ℕ) → ℕ → Finset (Fin n →₀ ℕ)
  | _, 0 => ∅
  | B, N + 1 =>
    if hB : B.Nonempty then
      insert (maxDegRevLex B hB) (topN (B.erase (maxDegRevLex B hB)) N)
    else ∅

/-- `topN B 0 = ∅`. -/
@[simp]
theorem topN_zero {n : ℕ} (B : Finset (Fin n →₀ ℕ)) : topN B 0 = ∅ := by rfl

/-- `topN B N` is always a subset of `B`. -/
theorem topN_subset {n : ℕ} (B : Finset (Fin n →₀ ℕ)) (N : ℕ) : topN B N ⊆ B := by
  induction N generalizing B with
  | zero => simp [topN]
  | succ N ih =>
    rw [topN]
    split_ifs with hB
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact maxDegRevLex_mem B hB
      · exact Finset.mem_of_mem_erase (ih (B.erase _) hx')
    · exact Finset.empty_subset B

/-- If `N ≤ B.card`, then `topN B N` has cardinality `N`. -/
theorem card_topN {n : ℕ} (B : Finset (Fin n →₀ ℕ)) {N : ℕ} (hN : N ≤ B.card) :
    (topN B N).card = N := by
  induction N generalizing B with
  | zero => simp [topN]
  | succ N ih =>
    have hB : B.Nonempty := Finset.card_pos.1 (by omega)
    rw [topN]
    split_ifs
    set m := maxDegRevLex B hB
    have hm_mem : m ∈ B := maxDegRevLex_mem B hB
    have hm_not : m ∉ topN (B.erase m) N := fun hm ↦
      (Finset.notMem_erase m B) (topN_subset (B.erase m) N hm)
    have hcard_erase : (B.erase m).card = B.card - 1 := Finset.card_erase_of_mem hm_mem
    rw [Finset.card_insert_of_notMem hm_not, ih (B.erase m) (by omega)]

/-- If `B.card ≤ N`, then `topN B N = B`. -/
theorem topN_of_card_le {n : ℕ} (B : Finset (Fin n →₀ ℕ)) {N : ℕ} (hN : B.card ≤ N) :
    topN B N = B := by
  induction N generalizing B with
  | zero =>
    have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hN)
    simp [topN, hB0]
  | succ N ih =>
    rw [topN]
    split_ifs with hB
    · set m := maxDegRevLex B hB
      have hm_mem : m ∈ B := maxDegRevLex_mem B hB
      have hcard_erase : (B.erase m).card = B.card - 1 := Finset.card_erase_of_mem hm_mem
      have hB_pos : 0 < B.card := Finset.card_pos.2 hB
      rw [ih (B.erase m) (by omega), Finset.insert_erase hm_mem]
    · exact (Finset.not_nonempty_iff_eq_empty.1 hB).symm

/-- Every element chosen in `topN B N` strictly exceeds every unchosen element of `B` in
`degRevLex`. -/
theorem topN_upper {n : ℕ} {B : Finset (Fin n →₀ ℕ)} {N : ℕ} {a b : Fin n →₀ ℕ}
    (ha : a ∈ topN B N) (hb : b ∈ B) (hb' : b ∉ topN B N) :
    (degRevLex (σ := Fin n)).toSyn b < (degRevLex (σ := Fin n)).toSyn a := by
  induction N generalizing B with
  | zero => simp [topN] at ha
  | succ N ih =>
    rw [topN] at ha hb'
    split_ifs at ha hb' with hB
    · set m := maxDegRevLex B hB
      have hbm : b ≠ m := fun h ↦ hb' (by subst h; exact Finset.mem_insert_self m _)
      have hb_erase : b ∈ B.erase m := Finset.mem_erase.2 ⟨hbm, hb⟩
      have hb'_erase : b ∉ topN (B.erase m) N := fun h ↦ hb' (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact lt_of_le_of_ne (le_maxDegRevLex hB hb)
          (fun h ↦ hbm ((degRevLex (σ := Fin n)).toSyn.injective h))
      · exact ih ha' hb_erase hb'_erase
    · simp at ha

/-- Uniqueness characterization of `topN B N`: any subset `T ⊆ B` of cardinality `N` whose elements
all strictly exceed `B \ T` in `degRevLex` equals `topN B N`. -/
theorem eq_topN_of_upper {n : ℕ} {B T : Finset (Fin n →₀ ℕ)} {N : ℕ}
    (hTB : T ⊆ B) (hcard : T.card = N)
    (hup : ∀ a ∈ T, ∀ b ∈ B, b ∉ T →
      (degRevLex (σ := Fin n)).toSyn b < (degRevLex (σ := Fin n)).toSyn a) :
    T = topN B N := by
  have hN_le : N ≤ B.card := hcard ▸ Finset.card_le_card hTB
  have hcard_top : (topN B N).card = N := card_topN B hN_le
  by_contra hne
  have hnot_sub : ¬ T ⊆ topN B N := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hnot_sub' : ¬ topN B N ⊆ T := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨a, haT, ha_not⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨b, hb_top, hb_not⟩ := Finset.not_subset.1 hnot_sub'
  have h1 : (degRevLex (σ := Fin n)).toSyn b < (degRevLex (σ := Fin n)).toSyn a :=
    hup a haT b (topN_subset B N hb_top) hb_not
  have h2 : (degRevLex (σ := Fin n)).toSyn a < (degRevLex (σ := Fin n)).toSyn b :=
    topN_upper hb_top (hTB haT) ha_not
  exact lt_asymm h1 h2

end TopN

section LGBAlgorithm

/-- The set `B_d = { m ∈ M_d | m ∉ ⟨L⟩ }` of degree-`d` monomials not divisible by any element of
`L` (`main.tex:368`). -/
def nonDivisibleMonomials (n : ℕ) (L : Finset (Fin n →₀ ℕ)) (d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (monomialsOfDegree (Fin n) d).filter fun a ↦ ∀ l ∈ L, ¬ l ≤ a

/-- Membership characterization of `nonDivisibleMonomials`. -/
theorem mem_nonDivisibleMonomials {n d : ℕ} {L : Finset (Fin n →₀ ℕ)} {a : Fin n →₀ ℕ} :
    a ∈ nonDivisibleMonomials n L d ↔ a.degree = d ∧ ∀ l ∈ L, ¬ l ≤ a := by
  simp [nonDivisibleMonomials, mem_monomialsOfDegree]

/-- Connection between `nonDivisibleMonomials` and non-membership in `monomialIdeal k L`. -/
theorem mem_nonDivisibleMonomials_iff_notMem_monomialIdeal {k : Type*} [CommSemiring k]
    [Nontrivial k] {n d : ℕ} {L : Finset (Fin n →₀ ℕ)} {a : Fin n →₀ ℕ} :
    a ∈ nonDivisibleMonomials n L d ↔
      a.degree = d ∧ MvPolynomial.monomial a (1 : k) ∉ monomialIdeal k (L : Set (Fin n →₀ ℕ)) := by
  rw [mem_nonDivisibleMonomials, monomial_mem_monomialIdeal_iff]
  simp

/-- The cardinality of `nonDivisibleMonomials n L d` equals the degree-`d` Hilbert function of
`monomialIdeal k L`. -/
theorem card_nonDivisibleMonomials_eq_hilbertFunction (k : Type*) [Field k] (n : ℕ)
    (L : Finset (Fin n →₀ ℕ)) (d : ℕ) :
    (nonDivisibleMonomials n L d).card =
      hilbertFunction (monomialIdeal k (L : Set (Fin n →₀ ℕ))) d := by
  rw [hilbertFunction_monomialIdeal_finset_eq_card, nonDivisibleMonomials]

/-- One iteration of the LGB loop at degree `d` (`main.tex:368-370`):
computes `B_d`, `N_d = #B_d - h(d)`, and adjoins `topN B_d N_d` to `L`. -/
noncomputable def lgbStep (n : ℕ) (H : PowerSeries ℤ) (L : Finset (Fin n →₀ ℕ)) (d : ℕ) :
    Finset (Fin n →₀ ℕ) :=
  let B := nonDivisibleMonomials n L d
  let N := B.card - (PowerSeries.coeff d H).toNat
  L ∪ topN B N

/-- The state `L_G` of Algorithm 2 (`LGB`) after processing degrees `0, 1, …, d - 1`
(i.e. at the start of the iteration for degree `d`). -/
noncomputable def lgbState (n : ℕ) (H : PowerSeries ℤ) : ℕ → Finset (Fin n →₀ ℕ)
  | 0 => ∅
  | d + 1 => lgbStep n H (lgbState n H d) d

/-- `lgbState n H 0 = ∅`. -/
@[simp]
theorem lgbState_zero (n : ℕ) (H : PowerSeries ℤ) : lgbState n H 0 = ∅ := by rfl

/-- Step equation for `lgbState`. -/
theorem lgbState_succ (n : ℕ) (H : PowerSeries ℤ) (d : ℕ) :
    lgbState n H (d + 1) = lgbStep n H (lgbState n H d) d := by rfl

/-- Expanded step equation for `lgbState`. -/
theorem lgbState_succ_eq (n : ℕ) (H : PowerSeries ℤ) (d : ℕ) :
    lgbState n H (d + 1) =
      lgbState n H d ∪
        topN (nonDivisibleMonomials n (lgbState n H d) d)
          ((nonDivisibleMonomials n (lgbState n H d) d).card - (PowerSeries.coeff d H).toNat) := by
  rfl

/-- `lgbState` is monotone in the iteration counter `d`. -/
theorem lgbState_mono (n : ℕ) (H : PowerSeries ℤ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    lgbState n H d₁ ⊆ lgbState n H d₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    exact ih.trans Finset.subset_union_left

/-- **Algorithm 2 (`LGB`)** (`main.tex:356-376`): starting from `L_G = ∅` and `d = 0`, iterate
`lgbStep` while `hps L_G ≠ H`, returning `L_G` at the first `d` where `hps (lgbState n H d) = H`. -/
noncomputable def lgb (n : ℕ) (H : PowerSeries ℤ)
    (hterm : ∃ d, hps (lgbState n H d) = H) : Finset (Fin n →₀ ℕ) := by
  classical
  exact lgbState n H (Nat.find hterm)

/-- **Core Loop Invariant** (`main.tex:385-402`): for any weakly reverse-lexicographic monomial
ideal `J ⊆ k[x_1, …, x_n]`, after processing degrees `< d`, `lgbState n (hilbertSeries J) d`
equals the set of minimal generators of `J` of degree `< d`. -/
theorem lgbState_eq_minGenerators_lt {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (d : ℕ) :
    lgbState n (hilbertSeries J) d =
      (minGeneratorsFinset (monomialExponents J)).filter fun a ↦ a.degree < d := by
  classical
  have hJ_mon : IsMonomialIdeal J := (isWeaklyRevLex_iff.1 hJ).1
  have hJ_wrl := (isWeaklyRevLex_iff.1 hJ).2
  induction d with
  | zero =>
    simp [lgbState]
  | succ d ih =>
    rw [lgbState_succ, lgbStep, ih]
    set L := (minGeneratorsFinset (monomialExponents J)).filter fun a ↦ a.degree < d
    set L_d := (minGeneratorsFinset (monomialExponents J)).filter fun a ↦ a.degree = d
    set B := nonDivisibleMonomials n L d
    have hLd_sub_B : L_d ⊆ B := by
      intro a ha
      rw [Finset.mem_filter, mem_minGeneratorsFinset] at ha
      rw [mem_nonDivisibleMonomials]
      refine ⟨ha.2, fun l hl hla ↦ ?_⟩
      rw [Finset.mem_filter, mem_minGeneratorsFinset] at hl
      have hne : l ≠ a := fun h ↦ by subst h; omega
      exact minGenerators_antichain hl.1 ha.1 hne hla
    have hsdiff : B \ L_d =
        (monomialsOfDegree (Fin n) d).filter fun a ↦ a ∉ monomialExponents J := by
      ext a
      simp only [Finset.mem_sdiff, B, L_d, mem_nonDivisibleMonomials, Finset.mem_filter,
        mem_minGeneratorsFinset, mem_monomialsOfDegree]
      constructor
      · rintro ⟨⟨hadeg, hnotdiv⟩, hnotLd⟩
        refine ⟨hadeg, fun haJ ↦ ?_⟩
        obtain ⟨g, hgmin, hga⟩ := exists_mem_minGenerators_le haJ
        have hg_lt_or_eq : g < a ∨ g = a := hga.lt_or_eq
        rcases hg_lt_or_eq with hlt | rfl
        · have hgdeg : g.degree < d := hadeg ▸ degree_lt_of_lt hlt
          exact hnotdiv g (Finset.mem_filter.2 ⟨mem_minGeneratorsFinset.2 hgmin, hgdeg⟩) hga
        · exact hnotLd ⟨hgmin, hadeg⟩
      · rintro ⟨hadeg, haNotJ⟩
        refine ⟨⟨hadeg, fun l hl hla ↦ ?_⟩, fun ⟨hmin, _⟩ ↦ haNotJ (mem_minGenerators_iff.1 hmin).1⟩
        rw [Finset.mem_filter, mem_minGeneratorsFinset] at hl
        exact haNotJ (monomialExponents_upward_closed (mem_minGenerators_iff.1 hl.1).1 hla)
    have hcard_sdiff : (B \ L_d).card = hilbertFunction J d := by
      rw [hsdiff, hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon d]
      have hset : {a : Fin n →₀ ℕ | a.degree = d ∧ a ∉ monomialExponents J} =
          (((monomialsOfDegree (Fin n) d).filter fun a ↦ a ∉ monomialExponents J) :
            Set (Fin n →₀ ℕ)) := by
        ext a
        simp [mem_monomialsOfDegree]
      rw [hset, Set.ncard_coe_finset]
    have hcoeff : (PowerSeries.coeff d (hilbertSeries J)).toNat = (B \ L_d).card := by
      rw [coeff_hilbertSeries, Int.toNat_natCast, hcard_sdiff]
    have hN_eq : B.card - (PowerSeries.coeff d (hilbertSeries J)).toNat = L_d.card := by
      rw [hcoeff, Finset.card_sdiff_of_subset hLd_sub_B]
      have := Finset.card_le_card hLd_sub_B
      omega
    have htop : L_d = topN B (B.card - (PowerSeries.coeff d (hilbertSeries J)).toNat) := by
      rw [hN_eq]
      refine eq_topN_of_upper hLd_sub_B rfl fun a ha b hb hb' ↦ ?_
      have ha_min : a ∈ minGenerators (monomialExponents J) ∧ a.degree = d := by
        simpa [L_d, mem_minGeneratorsFinset] using ha
      have hb_sdiff : b ∈ B \ L_d := Finset.mem_sdiff.2 ⟨hb, hb'⟩
      rw [hsdiff, Finset.mem_filter, mem_monomialsOfDegree] at hb_sdiff
      have hne : a ≠ b := fun h ↦ hb_sdiff.2 (h ▸ (mem_minGenerators_iff.1 ha_min.1).1)
      have hnot_lt : ¬ (degRevLex (σ := Fin n)).toSyn a < (degRevLex (σ := Fin n)).toSyn b :=
        fun hlt ↦ hb_sdiff.2 (hJ_wrl a ha_min.1 b (hb_sdiff.1.trans ha_min.2.symm) hlt)
      exact lt_of_le_of_ne (not_lt.1 hnot_lt)
        (fun h ↦ hne ((degRevLex (σ := Fin n)).toSyn.injective h.symm))
    rw [← htop]
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, L, L_d]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : a.degree < d
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨h1, by omega⟩

/-- **Theorem 3 (ideal form)** (`main.tex:407-427`): for any weakly reverse-lexicographic monomial
ideal `J`, `LGB` terminates in finitely many iterations (specifically, by `d = maxdeg(G(J)) + 1`).
-/
theorem lgb_terminates_of_isWeaklyRevLex {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) :
    ∃ d, hps (lgbState n (hilbertSeries J) d) = hilbertSeries J := by
  have hJ_mon : IsMonomialIdeal J := (isWeaklyRevLex_iff.1 hJ).1
  let G := minGeneratorsFinset (monomialExponents J)
  let D := G.sup Finsupp.degree + 1
  refine ⟨D, ?_⟩
  have hstate : lgbState n (hilbertSeries J) D = G := by
    rw [lgbState_eq_minGenerators_lt hJ D]
    refine Finset.filter_true_of_mem fun a ha ↦ ?_
    have hle : a.degree ≤ G.sup Finsupp.degree := Finset.le_sup (f := Finsupp.degree) ha
    omega
  rw [hstate]
  exact hps_minGenerators_eq_hilbertSeries hJ_mon

/-- **Theorem 2 (ideal form)** (`main.tex:380-405`): for any weakly reverse-lexicographic monomial
ideal `J`, `lgb` returns the exact set of minimal monomial generators of `J`. -/
theorem lgb_correct_of_isWeaklyRevLex {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J)
    (hterm : ∃ d, hps (lgbState n (hilbertSeries J) d) = hilbertSeries J :=
      lgb_terminates_of_isWeaklyRevLex hJ) :
    lgb n (hilbertSeries J) hterm = minGeneratorsFinset (monomialExponents J) := by
  classical
  have hJ_mon : IsMonomialIdeal J := (isWeaklyRevLex_iff.1 hJ).1
  rw [lgb]
  set d₀ := Nat.find hterm
  have hd₀_eq : hps (lgbState n (hilbertSeries J) d₀) = hilbertSeries J := Nat.find_spec hterm
  rw [lgbState_eq_minGenerators_lt hJ d₀] at hd₀_eq ⊢
  set L := (minGeneratorsFinset (monomialExponents J)).filter fun a ↦ a.degree < d₀
  refine Finset.filter_true_of_mem fun a ha ↦ ?_
  by_contra hge
  push Not at hge
  have hL_sub : (L : Set (Fin n →₀ ℕ)) ⊆ monomialExponents J := by
    intro l hl
    rw [Finset.mem_coe, Finset.mem_filter, mem_minGeneratorsFinset] at hl
    exact (mem_minGenerators_iff.1 hl.1).1
  have hI_le : monomialIdeal k (L : Set (Fin n →₀ ℕ)) ≤ J := by
    rw [hJ_mon.eq_monomialIdeal_exponents]
    exact monomialIdeal_mono hL_sub
  have ha_not_L : a ∉ monomialExponents (monomialIdeal k (L : Set (Fin n →₀ ℕ))) := by
    rw [mem_monomialExponents_monomialIdeal]
    rintro ⟨l, hl, hla⟩
    rw [Finset.mem_coe, Finset.mem_filter, mem_minGeneratorsFinset] at hl
    rw [mem_minGeneratorsFinset] at ha
    have hne : l ≠ a := fun h ↦ by subst h; omega
    exact minGenerators_antichain hl.1 ha hne hla
  have hhilb_eq : hilbertFunction (monomialIdeal k (L : Set (Fin n →₀ ℕ))) a.degree =
      hilbertFunction J a.degree := by
    have hser : hilbertSeries (monomialIdeal k (L : Set (Fin n →₀ ℕ))) = hilbertSeries J := by
      rw [← hps_eq_hilbertSeries k L, hd₀_eq]
    have hc := congrArg (PowerSeries.coeff a.degree) hser
    rw [coeff_hilbertSeries, coeff_hilbertSeries] at hc
    exact Int.ofNat.inj hc
  rw [hilbertFunction_isMonomialIdeal_eq_ncard (isMonomialIdeal_monomialIdeal _) a.degree,
    hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon a.degree] at hhilb_eq
  set S_L := (monomialsOfDegree (Fin n) a.degree).filter
    fun b ↦ b ∉ monomialExponents (monomialIdeal k (L : Set (Fin n →₀ ℕ)))
  set S_J := (monomialsOfDegree (Fin n) a.degree).filter fun b ↦ b ∉ monomialExponents J
  have hS_L : {b : Fin n →₀ ℕ | b.degree = a.degree ∧
      b ∉ monomialExponents (monomialIdeal k (L : Set (Fin n →₀ ℕ)))} =
      (S_L : Set (Fin n →₀ ℕ)) := by
    ext b; simp [S_L, mem_monomialsOfDegree]
  have hS_J : {b : Fin n →₀ ℕ | b.degree = a.degree ∧ b ∉ monomialExponents J} =
      (S_J : Set (Fin n →₀ ℕ)) := by
    ext b; simp [S_J, mem_monomialsOfDegree]
  rw [hS_L, hS_J, Set.ncard_coe_finset, Set.ncard_coe_finset] at hhilb_eq
  have hsub : S_J ⊂ S_L := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, Finset.mem_filter.2 ⟨mem_monomialsOfDegree.2 rfl, ha_not_L⟩, ?_⟩
      rw [Finset.mem_filter]
      intro h
      rw [mem_minGeneratorsFinset] at ha
      exact h.2 (mem_minGenerators_iff.1 ha).1
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨hb.1, fun hbL ↦ hb.2 ?_⟩
      rw [mem_monomialExponents_iff] at hbL ⊢
      exact hI_le hbL
  have hlt := Finset.card_lt_card hsub
  omega

/-- **Theorem 2 (minimal Gröbner basis form)**: for any homogeneous ideal `I ⊆ k[x_1, …, x_n]`
whose `degRevLex` leading-term ideal is weakly reverse-lexicographic, and any minimal Gröbner
basis `G` of `I` under `degRevLex`, `lgb` applied to `hilbertSeries I` returns precisely the set
of leading monomials of `G`. -/
theorem lgb_eq_leadingMonomials_of_isMinimalGroebnerBasis {k : Type*} [Field k] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (hWRL : IsWeaklyRevLex
      (Ideal.span ((degRevLex (σ := Fin n)).leadingTerm '' (I : Set (MvPolynomial (Fin n) k)))))
    {G : Set (MvPolynomial (Fin n) k)}
    (hG : IsMinimalGroebnerBasis (degRevLex (σ := Fin n)) G I)
    (hterm : ∃ d, hps (lgbState n (hilbertSeries I) d) = hilbertSeries I := by
      have hser : hilbertSeries
          (Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
            (I : Set (MvPolynomial (Fin n) k)))) = hilbertSeries I := by
        ext t
        rw [coeff_hilbertSeries, coeff_hilbertSeries,
          hilbertFunction_span_leadingTerm (degRevLex (σ := Fin n)) hI t]
      rw [← hser]
      exact lgb_terminates_of_isWeaklyRevLex hWRL) :
    (lgb n (hilbertSeries I) hterm : Set (Fin n →₀ ℕ)) =
      leadingMonomials (degRevLex (σ := Fin n)) G := by
  set J := Ideal.span ((degRevLex (σ := Fin n)).leadingTerm '' (I : Set (MvPolynomial (Fin n) k)))
  have hser : hilbertSeries J = hilbertSeries I := by
    ext t
    rw [coeff_hilbertSeries, coeff_hilbertSeries,
      hilbertFunction_span_leadingTerm (degRevLex (σ := Fin n)) hI t]
  have hcorr : lgb n (hilbertSeries I) hterm = minGeneratorsFinset (monomialExponents J) := by
    have h := lgb_correct_of_isWeaklyRevLex hWRL (hser.symm ▸ hterm)
    simpa [hser] using h
  rw [hcorr, hG.leadingMonomials_eq_minGenerators]
  ext a
  simp [mem_minGeneratorsFinset, J]

/-- **Theorem 3 (generic sequence form)** (`main.tex:407-427`): assuming the Moreno–Socías
conjecture over an infinite field `k`, for every `n, m` and positive degrees `d_1, …, d_m`,
Algorithm 2 (`LGB`) on `frobergSeries n d` terminates in finitely many iterations. -/
theorem lgb_terminates_generic {k : Type*} [Field k] [Infinite k]
    (hMS : MorenoSociasConjecture k) (n m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ k₀, hps (lgbState n (frobergSeries n d) k₀) = frobergSeries n d := by
  have hFrob := frobergConjecture_of_morenoSociasConjecture hMS
  obtain ⟨F, hWRL, hHilb⟩ := ((morenoSociasConjecture_iff k).1 hMS n m d hd).and
    ((frobergConjecture_iff k).1 hFrob n m d hd) |>.exists
  have hser : hilbertSeries (Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
      (seqIdeal F : Set (MvPolynomial (Fin n) k)))) = frobergSeries n d := by
    rw [← hHilb]
    ext t
    rw [coeff_hilbertSeries, coeff_hilbertSeries,
      hilbertFunction_span_leadingTerm (degRevLex (σ := Fin n)) (isHomogeneous_seqIdeal F) t]
  rw [← hser]
  exact lgb_terminates_of_isWeaklyRevLex hWRL

/-- **Theorem 2 (generic sequence form)** (`main.tex:380-405`): assuming the Moreno–Socías
conjecture over an infinite field `k`, for a generic sequence `F` of degrees `d_1, …, d_m` in `n`
variables, the set returned by Algorithm 2 (`LGB`) on `frobergSeries n d` equals the set of
leading monomials of every minimal `degRevLex` Gröbner basis of `⟨F⟩`. -/
theorem lgb_correct_generic {k : Type*} [Field k] [Infinite k]
    (hMS : MorenoSociasConjecture k) (n m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (hterm : ∃ k₀, hps (lgbState n (frobergSeries n d) k₀) = frobergSeries n d :=
      lgb_terminates_generic hMS n m d hd) :
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
      ∀ G : Set (MvPolynomial (Fin n) k),
        IsMinimalGroebnerBasis (degRevLex (σ := Fin n)) G (seqIdeal F) →
          (lgb n (frobergSeries n d) hterm : Set (Fin n →₀ ℕ)) =
            leadingMonomials (degRevLex (σ := Fin n)) G := by
  have hFrob := frobergConjecture_of_morenoSociasConjecture hMS
  refine (((morenoSociasConjecture_iff k).1 hMS n m d hd).and
    ((frobergConjecture_iff k).1 hFrob n m d hd)).mono fun F ⟨hWRL, hHilb⟩ G hG ↦ ?_
  have h := lgb_eq_leadingMonomials_of_isMinimalGroebnerBasis
    (isHomogeneous_seqIdeal F) hWRL hG (hHilb.symm ▸ hterm)
  simpa [hHilb] using h

end LGBAlgorithm

section ToyExample

/-- The degree tuple `d = (2, 2, 3, 4)` from the Section 3.1 Toy Example (`main.tex:432`). -/
def toyDegrees : Fin 4 → ℕ := ![2, 2, 3, 4]

/-- The expected set of 7 minimal leading monomials `{x_1^2, x_1 x_2, x_2^3, x_2^2 x_3,
x_1 x_3^3, x_2 x_3^3, x_3^4}` in the Section 3.1 Toy Example (`main.tex:455`). -/
noncomputable def toyExpectedLG : Finset (Fin 3 →₀ ℕ) :=
  { Finsupp.single 0 2,
    Finsupp.single 0 1 + Finsupp.single 1 1,
    Finsupp.single 1 3,
    Finsupp.single 1 2 + Finsupp.single 2 1,
    Finsupp.single 0 1 + Finsupp.single 2 3,
    Finsupp.single 1 1 + Finsupp.single 2 3,
    Finsupp.single 2 4 }

private theorem coeff_three_mul_X (t : ℕ) :
    PowerSeries.coeff t ((3 : PowerSeries ℤ) * PowerSeries.X) = if t = 1 then 3 else 0 := by
  have h3 : (3 : PowerSeries ℤ) = PowerSeries.C 3 := by simp
  rw [h3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp

private theorem coeff_three_mul_X_pow (k t : ℕ) :
    PowerSeries.coeff t ((3 : PowerSeries ℤ) * PowerSeries.X ^ k) = if t = k then 3 else 0 := by
  have h3 : (3 : PowerSeries ℤ) = PowerSeries.C 3 := by simp
  rw [h3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private theorem coeff_four_mul_X_pow (k t : ℕ) :
    PowerSeries.coeff t ((4 : PowerSeries ℤ) * PowerSeries.X ^ k) = if t = k then 4 else 0 := by
  have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := by simp
  rw [h4, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

/-- Exact Hilbert series of the Toy Example (`main.tex:436`):
`[(1 - z^2)^2 (1 - z^3)(1 - z^4) / (1 - z)^3] = 1 + 3z + 4z^2 + 3z^3`. -/
theorem toyExample_hilbertSeries :
    frobergSeries 3 toyDegrees =
      1 + 3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 := by
  let d3 : Fin 3 → ℕ := fun i ↦ toyDegrees i.castSucc
  have hd3 : ∀ i, 0 < d3 i := by intro i; fin_cases i <;> decide
  have h3 : frobergSeries 3 d3 =
      1 + 3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 +
        PowerSeries.X ^ 4 := by
    rw [frobergSeries_eq_raw_of_le le_rfl d3 hd3,
      frobergRawSeries_eq_prod_geomSum_mul_invOneSubX le_rfl d3, Nat.sub_self, pow_zero, mul_one]
    have hprod : (∏ i : Fin 3, ∑ j ∈ Finset.range (d3 i), (PowerSeries.X : PowerSeries ℤ) ^ j) =
        (1 + PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
      simp [Fin.prod_univ_three, d3, toyDegrees, Finset.sum_range_succ]
    rw [hprod]
    ring
  have hstep : frobergSeries 3 toyDegrees =
      posPart ((1 - PowerSeries.X ^ 4) * frobergSeries 3 d3) := by
    have h := frobergSeries_succ_m 3 3 toyDegrees (by decide)
    simpa [d3, toyDegrees] using h
  have hmul : (1 - PowerSeries.X ^ 4) * frobergSeries 3 d3 =
      1 + 3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 -
      3 * PowerSeries.X ^ 5 - 4 * PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 7 -
      PowerSeries.X ^ 8 := by
    rw [h3]
    ring
  have hcoeff_mul : ∀ t, PowerSeries.coeff t ((1 - PowerSeries.X ^ 4) * frobergSeries 3 d3) =
      if t = 0 then 1 else if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 3
      else if t = 5 then -3 else if t = 6 then -4 else if t = 7 then -3
      else if t = 8 then -1 else 0 := by
    intro t
    rw [hmul]
    simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    rw [coeff_three_mul_X t, coeff_four_mul_X_pow 2 t, coeff_three_mul_X_pow 3 t,
      coeff_three_mul_X_pow 5 t, coeff_four_mul_X_pow 6 t, coeff_three_mul_X_pow 7 t]
    split_ifs <;> omega
  ext t
  have htarget : PowerSeries.coeff t
      (1 + 3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 : PowerSeries ℤ) =
      if t = 0 then 1 else if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 3 else 0 := by
    simp only [map_add, PowerSeries.coeff_one]
    rw [coeff_three_mul_X t, coeff_four_mul_X_pow 2 t, coeff_three_mul_X_pow 3 t]
    split_ifs <;> omega
  rw [htarget, hstep]
  by_cases ht : t ≤ 3
  · rw [coeff_posPart_of_forall_pos]
    · rw [hcoeff_mul t]; split_ifs <;> omega
    · intro j hj; rw [hcoeff_mul j]; split_ifs <;> omega
  · have h4 : PowerSeries.coeff 4 ((1 - PowerSeries.X ^ 4) * frobergSeries 3 d3) ≤ 0 := by
      rw [hcoeff_mul 4]; decide
    rw [coeff_posPart_of_exists_le_zero (k := 4) (by omega) h4]
    split_ifs <;> omega

private theorem toyExpectedLG_mem_monomialIdeal_iff {k : Type*} [CommSemiring k] [Nontrivial k]
    (a : Fin 3 →₀ ℕ) :
    a ∈ monomialExponents (monomialIdeal k (toyExpectedLG : Set (Fin 3 →₀ ℕ))) ↔
      2 ≤ a 0 ∨ (1 ≤ a 0 ∧ 1 ≤ a 1) ∨ 3 ≤ a 1 ∨ (2 ≤ a 1 ∧ 1 ≤ a 2) ∨
      (1 ≤ a 0 ∧ 3 ≤ a 2) ∨ (1 ≤ a 1 ∧ 3 ≤ a 2) ∨ 4 ≤ a 2 := by
  rw [mem_monomialExponents_monomialIdeal]
  simp only [Finset.mem_coe, toyExpectedLG, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  have hle_iff : ∀ g : Fin 3 →₀ ℕ, g ≤ a ↔ g 0 ≤ a 0 ∧ g 1 ≤ a 1 ∧ g 2 ≤ a 2 := fun g ↦ by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
  simp only [hle_iff, Finsupp.add_apply, Finsupp.single_apply]
  norm_num

/-- All four degrees in `toyDegrees = (2, 2, 3, 4)` are strictly positive. -/
theorem toyDegrees_pos (i : Fin 4) : 0 < toyDegrees i := by
  fin_cases i <;> decide

/-- `x_3^4` belongs to `toyExpectedLG`. -/
theorem single_two_four_mem_toyExpectedLG :
    Finsupp.single (2 : Fin 3) 4 ∈ toyExpectedLG := by
  simp [toyExpectedLG]

/-- `1` (`0 : Fin 3 →₀ ℕ`) does not belong to `monomialIdeal ℚ toyExpectedLG`. -/
theorem zero_notMem_toyExpectedLG :
    (0 : Fin 3 →₀ ℕ) ∉ monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ))) := by
  rw [toyExpectedLG_mem_monomialIdeal_iff]
  simp

/-- The seven monomials in `toyExpectedLG` form an antichain under divisibility. -/
theorem toyExpectedLG_antichain :
    ∀ a ∈ (toyExpectedLG : Set (Fin 3 →₀ ℕ)), ∀ b ∈ (toyExpectedLG : Set (Fin 3 →₀ ℕ)),
      b ≤ a → b = a := by
  intro a ha b hb hba
  have hle : b 0 ≤ a 0 ∧ b 1 ≤ a 1 ∧ b 2 ≤ a 2 := ⟨hba 0, hba 1, hba 2⟩
  by_contra hne
  have hne' : b 0 ≠ a 0 ∨ b 1 ≠ a 1 ∨ b 2 ≠ a 2 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    fin_cases i <;> tauto
  simp only [Finset.mem_coe, toyExpectedLG, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.add_apply] at hle hne'

/-- The monomial ideal generated by `toyExpectedLG` is weakly reverse-lexicographic under
`degRevLex`. -/
theorem toyExpectedLG_isWeaklyRevLex :
    IsWeaklyRevLex (monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ))) := by
  rw [isWeaklyRevLex_iff]
  refine ⟨isMonomialIdeal_monomialIdeal _, ?_⟩
  have hmin : minGenerators (monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set _))) =
      (toyExpectedLG : Set (Fin 3 →₀ ℕ)) :=
    minGenerators_monomialIdeal_of_antichain toyExpectedLG_antichain
  rw [hmin]
  intro r hr s hdeg hlt
  rw [toyExpectedLG_mem_monomialIdeal_iff]
  have hs_sum : s 0 + s 1 + s 2 = s.degree := by
    rw [degree_eq_sum_univ, Fin.sum_univ_three]
  have hr_sum : r 0 + r 1 + r 2 = r.degree := by
    rw [degree_eq_sum_univ, Fin.sum_univ_three]
  have hsum_eq : s 0 + s 1 + s 2 = r 0 + r 1 + r 2 := by omega
  have hcmp : s 2 < r 2 ∨ (s 2 = r 2 ∧ s 1 < r 1) := by
    have hnot : ¬ (r 2 < s 2) := fun h ↦
      not_lt.2 (degRevLex_lt_of_last_lt (σ := Fin 3) hdeg
        (fun j ↦ Fin.le_last j) h).le hlt
    by_cases h2 : s 2 < r 2
    · exact Or.inl h2
    · right
      have heq2 : s 2 = r 2 := by omega
      refine ⟨heq2, ?_⟩
      by_contra h1
      push Not at h1
      have h1' : r 1 < s 1 := by
        by_contra h1eq
        have heq1 : s 1 = r 1 := by omega
        have heq0 : s 0 = r 0 := by omega
        have hrs : s = r := by
          ext i
          fin_cases i <;> assumption
        exact hlt.ne (congrArg _ hrs.symm)
      have hgt : (degRevLex (σ := Fin 3)).toSyn s < (degRevLex (σ := Fin 3)).toSyn r := by
        rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
        refine Or.inr ⟨by simpa using hdeg, (1 : Fin 3), fun j hj ↦ ?_, by simpa using h1'⟩
        have hj2 : j = 2 := by omega
        subst hj2
        exact heq2
      exact lt_asymm hlt hgt
  simp only [Finset.mem_coe, toyExpectedLG, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.add_apply] at hcmp hsum_eq <;> omega

/-- The monomial ideal generated by `toyExpectedLG` has Hilbert series equal to
`frobergSeries 3 toyDegrees`. -/
theorem toyExpectedLG_hilbertSeries :
    hilbertSeries (monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ))) =
      frobergSeries 3 toyDegrees := by
  rw [toyExample_hilbertSeries]
  ext t
  rw [coeff_hilbertSeries,
    hilbertFunction_isMonomialIdeal_eq_ncard (isMonomialIdeal_monomialIdeal _) t]
  have htarget : PowerSeries.coeff t
      (1 + 3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 : PowerSeries ℤ) =
      if t = 0 then 1 else if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 3 else 0 := by
    simp only [map_add, PowerSeries.coeff_one]
    rw [coeff_three_mul_X t, coeff_four_mul_X_pow 2 t, coeff_three_mul_X_pow 3 t]
    split_ifs <;> omega
  rw [htarget]
  have hsum : ∀ a : Fin 3 →₀ ℕ, a.degree = a 0 + a 1 + a 2 := fun a ↦ by
    rw [degree_eq_sum_univ, Fin.sum_univ_three]
  by_cases ht0 : t = 0
  · subst ht0
    have hset : {a : Fin 3 →₀ ℕ | a.degree = 0 ∧
        a ∉ monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set _))} = {0} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, toyExpectedLG_mem_monomialIdeal_iff,
        hsum]
      constructor
      · rintro ⟨h0, _⟩
        ext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp
    rw [hset, Set.ncard_singleton]; simp
  · by_cases ht1 : t = 1
    · subst ht1
      have hset : {a : Fin 3 →₀ ℕ | a.degree = 1 ∧
          a ∉ monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set _))} =
          ({Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1} :
            Finset (Fin 3 →₀ ℕ)) := by
        ext a
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          toyExpectedLG_mem_monomialIdeal_iff, hsum]
        constructor
        · rintro ⟨h1, _⟩
          have : (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0) ∨ (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 0) ∨
              (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1) := by omega
          rcases this with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
          · left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
          · right; right; ext i; fin_cases i <;> simp [c0, c1, c2]
        · rintro (rfl | rfl | rfl) <;> simp
      rw [hset, Set.ncard_coe_finset]
      have hcard : ({Finsupp.single (0 : Fin 3) 1, Finsupp.single 1 1, Finsupp.single 2 1} :
          Finset (Fin 3 →₀ ℕ)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; simp only [Finset.mem_singleton] at h
          have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;>
            (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this)
      rw [hcard]; simp
    · by_cases ht2 : t = 2
      · subst ht2
        let S₂ : Finset (Fin 3 →₀ ℕ) :=
          { Finsupp.single 1 2,
            Finsupp.single 0 1 + Finsupp.single 2 1,
            Finsupp.single 1 1 + Finsupp.single 2 1,
            Finsupp.single 2 2 }
        have hset : {a : Fin 3 →₀ ℕ | a.degree = 2 ∧
            a ∉ monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set _))} =
            (S₂ : Set (Fin 3 →₀ ℕ)) := by
          ext a
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, S₂, Finset.mem_insert,
            Finset.mem_singleton, toyExpectedLG_mem_monomialIdeal_iff, hsum]
          constructor
          · rintro ⟨h2, hnot⟩
            have : (a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 0) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 1) ∨
                (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1) ∨ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 2) := by omega
            rcases this with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
            · left; ext i; fin_cases i <;> simp [c0, c1, c2]
            · right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
            · right; right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
            · right; right; right; ext i; fin_cases i <;> simp [c0, c1, c2]
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        rw [hset, Set.ncard_coe_finset]
        have hcard : S₂.card = 4 := by
          dsimp only [S₂]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · intro h; simp only [Finset.mem_singleton] at h
            have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;>
              (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this)
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h <;>
              (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this)
        rw [hcard]; simp
      · by_cases ht3 : t = 3
        · subst ht3
          let S₃ : Finset (Fin 3 →₀ ℕ) :=
            { Finsupp.single 0 1 + Finsupp.single 2 2,
              Finsupp.single 1 1 + Finsupp.single 2 2,
              Finsupp.single 2 3 }
          have hset : {a : Fin 3 →₀ ℕ | a.degree = 3 ∧
              a ∉ monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set _))} =
              (S₃ : Set (Fin 3 →₀ ℕ)) := by
            ext a
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, S₃, Finset.mem_insert,
              Finset.mem_singleton, toyExpectedLG_mem_monomialIdeal_iff, hsum]
            constructor
            · rintro ⟨h3, hnot⟩
              have : (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 2) ∨ (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2) ∨
                  (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 3) := by omega
              rcases this with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
              · left; ext i; fin_cases i <;> simp [c0, c1, c2]
              · right; left; ext i; fin_cases i <;> simp [c0, c1, c2]
              · right; right; ext i; fin_cases i <;> simp [c0, c1, c2]
            · rintro (rfl | rfl | rfl) <;> simp
          rw [hset, Set.ncard_coe_finset]
          have hcard : S₃.card = 3 := by
            dsimp only [S₃]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · intro h; simp only [Finset.mem_singleton] at h
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
            · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h <;>
                (have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this)
          rw [hcard]; simp
        · have ht4 : 4 ≤ t := by omega
          have hempty : {a : Fin 3 →₀ ℕ | a.degree = t ∧
              a ∉ monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set _))} = ∅ := by
            ext a
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not,
              toyExpectedLG_mem_monomialIdeal_iff, hsum]
            intro hdeg
            omega
          rw [hempty, Set.ncard_empty]
          simp [ht0, ht1, ht2, ht3]

/-- **Section 3.1 Toy Example (`main.tex:430-460`)**: for `n = 3, m = 4, d = (2, 2, 3, 4)`, the
LGB algorithm terminates and outputs `{x_1^2, x_1 x_2, x_2^3, x_2^2 x_3, x_1 x_3^3, x_2 x_3^3,
x_3^4}` after 5 iterations (degrees `0, 1, 2, 3, 4`), matching every intermediate state in the
paper. -/
theorem toyExample_lgb :
    ∃ hterm : ∃ d, hps (lgbState 3 (frobergSeries 3 toyDegrees) d) = frobergSeries 3 toyDegrees,
      lgb 3 (frobergSeries 3 toyDegrees) hterm = toyExpectedLG ∧
      lgbState 3 (frobergSeries 3 toyDegrees) 3 =
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1} ∧
      lgbState 3 (frobergSeries 3 toyDegrees) 4 =
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
         Finsupp.single 1 3, Finsupp.single 1 2 + Finsupp.single 2 1} ∧
      lgbState 3 (frobergSeries 3 toyDegrees) 5 = toyExpectedLG := by
  have hmin : minGeneratorsFinset
      (monomialExponents (monomialIdeal ℚ (toyExpectedLG : Set (Fin 3 →₀ ℕ)))) =
      toyExpectedLG := by
    ext a
    rw [mem_minGeneratorsFinset, minGenerators_monomialIdeal_of_antichain toyExpectedLG_antichain,
      Finset.mem_coe]
  have hterm : ∃ d,
      hps (lgbState 3 (frobergSeries 3 toyDegrees) d) = frobergSeries 3 toyDegrees := by
    rw [← toyExpectedLG_hilbertSeries]
    exact lgb_terminates_of_isWeaklyRevLex toyExpectedLG_isWeaklyRevLex
  refine ⟨hterm, ?_, ?_, ?_, ?_⟩
  · have h := lgb_correct_of_isWeaklyRevLex toyExpectedLG_isWeaklyRevLex
      (toyExpectedLG_hilbertSeries.symm ▸ hterm)
    simpa [toyExpectedLG_hilbertSeries, hmin] using h
  · rw [← toyExpectedLG_hilbertSeries, lgbState_eq_minGenerators_lt toyExpectedLG_isWeaklyRevLex 3,
      hmin]
    ext a
    simp only [Finset.mem_filter, toyExpectedLG, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hdeg⟩ <;> simp at hdeg ⊢
    · rintro (rfl | rfl) <;> simp
  · rw [← toyExpectedLG_hilbertSeries, lgbState_eq_minGenerators_lt toyExpectedLG_isWeaklyRevLex 4,
      hmin]
    ext a
    simp only [Finset.mem_filter, toyExpectedLG, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hdeg⟩ <;> simp at hdeg ⊢
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rw [← toyExpectedLG_hilbertSeries, lgbState_eq_minGenerators_lt toyExpectedLG_isWeaklyRevLex 5,
      hmin]
    refine Finset.filter_true_of_mem fun a ha ↦ ?_
    simp only [toyExpectedLG, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end ToyExample

end Papers.arxiv_2505_10246
