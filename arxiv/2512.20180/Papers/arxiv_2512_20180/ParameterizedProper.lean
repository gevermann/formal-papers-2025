module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.ApplicationsSteiner
public import Papers.arxiv_2512_20180.NederlofSteiner
import Mathlib.Tactic.Linarith

/-!
# Parameterized Algorithms for Proper Set Families (Section 5, Theorem `t:fpt` Part 1)

Formalization of the proper-family part of Section 5 (`main.tex:950-1068`) and Theorem `t:fpt`
Part 1 (`main.tex:371-376`) of `arXiv:2512.20180`:

* **Lemma `l:decomp`** (`proper_decomp_of_notMem`, `main.tex:989-998`):
  `S ∉ ℱ → ℱ = ℱ_S ∪ ℱ_{T \ S}`.
* **Lemma `l:J'`** (`proper_component_decomp`, `main.tex:1012-1044`): component decomposition of
  minimal covers of proper families, with repaired witness `A' = A \ compVerts J c` in part (ii).
* **Unnamed Lemma (`main.tex:1054-1068`)** (`proper_opt_recurrence`): optimality recurrence
  `opt(T) = min {smt(S) + opt(T \ S) : 2 ≤ |S| ≤ |T| - 2, S ∉ ℱ}` when an optimal solution has
  a proper nontrivial connected component.
* **Theorem `t:fpt` Part 1** (`theorem_fpt_proper`): subset DP `properDP` computing an exact
  minimum-cost `ℱ`-cover in `O*(3^τ)` DP transitions (`properDP_ops_bound`).

## Main definitions

* `properSubFamily`: `dividingFamily ℱ U \ dividingFamily ℱ (terminals ℱ \ U)` (`main.tex:1005`).
* `properDP`, `properDPOps`: exact subset DP over `U ⊆ T` for proper families.

## Main results

* `proper_decomp_of_notMem` (Lemma `l:decomp`), `proper_component_decomp` (Lemma `l:J'`),
  `proper_opt_recurrence` (Unnamed Lemma `main.tex:1054-1068`).
* `theorem_fpt_proper`, `properDP_ops_bound` (Theorem `t:fpt` Part 1).
-/

namespace Papers.arxiv_2512_20180

public section

section ProperFPT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subproblem family `ℱ_U \ ℱ_{T \ U}` (`main.tex:1005`) for a terminal subset `U ⊆ T`. -/
noncomputable def properSubFamily (ℱ : Set (Finset V)) (U : Finset V) : Set (Finset V) :=
  dividingFamily ℱ U \ dividingFamily ℱ (terminals ℱ \ U)

theorem mem_properSubFamily_iff {ℱ : Set (Finset V)} {U A : Finset V} :
    A ∈ properSubFamily ℱ U ↔
      A ∈ ℱ ∧ Divides A U ∧ ¬ Divides A (terminals ℱ \ U) := by
  simp only [properSubFamily, Set.mem_sdiff, mem_dividingFamily_iff]
  tauto

theorem properSubFamily_terminals_eq {ℱ : Set (Finset V)} (hℱ : IsProper ℱ)
    (hempty : (∅ : Finset V) ∉ ℱ) :
    properSubFamily ℱ (terminals ℱ) = ℱ := by
  ext A
  rw [mem_properSubFamily_iff, Finset.sdiff_self]
  have hnot_emp : ¬ Divides A ∅ := by simp [divides_iff]
  refine ⟨And.left, fun hA => ⟨hA, divides_iff.mpr ⟨?_, ?_⟩, hnot_emp⟩⟩
  · obtain ⟨t, htT, htA⟩ := exists_terminal_mem hℱ.isDisjointnessCompliable hempty hA
    exact ⟨t, Finset.mem_inter.mpr ⟨htT, htA⟩⟩
  · obtain ⟨t, htT, htAc⟩ := exists_terminal_mem hℱ.isDisjointnessCompliable hempty
      ((isSymmetric_iff.mp hℱ.isSymmetric) hA)
    exact ⟨t, Finset.mem_sdiff.mpr ⟨htT, Finset.mem_compl.mp htAc⟩⟩

/-- For any proper family `ℱ`, if `U ∉ ℱ` and `S ⊆ U` with `S ∉ ℱ`, then `U \ S ∉ ℱ`. -/
theorem proper_sdiff_notMem {ℱ : Set (Finset V)} (hℱ : IsProper ℱ)
    {U S : Finset V} (hU : U ∉ ℱ) (hSU : S ⊆ U) (hS : S ∉ ℱ) : U \ S ∉ ℱ := by
  intro hUS
  have hsym := isSymmetric_iff.mp hℱ.isSymmetric
  have hcomp : (U \ S)ᶜ ∈ ℱ := hsym hUS
  have hSsub : S ⊆ (U \ S)ᶜ :=
    fun x hx => Finset.mem_compl.mpr fun h => (Finset.mem_sdiff.mp h).2 hx
  rcases (isDisjointnessCompliable_iff.mp hℱ.isDisjointnessCompliable) hcomp hSsub with h1 | h2
  · exact hS h1
  · have hEq : (U \ S)ᶜ \ S = Uᶜ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]
      by_cases hxS : x ∈ S
      · simp [hxS, hSU hxS]
      · simp [hxS]
    rw [hEq] at h2
    have hUmem : U ∈ ℱ := by simpa using hsym h2
    exact hU hUmem

/-- **Lemma `l:decomp`** (`main.tex:989-998`): if `ℱ` is proper (`∅ ∉ ℱ`) and `S ⊆ T` satisfies
`S ∉ ℱ`, then `ℱ = ℱ_S ∪ ℱ_{T \ S}`. -/
theorem proper_decomp_of_notMem {ℱ : Set (Finset V)} (hℱ : IsProper ℱ)
    (hempty : (∅ : Finset V) ∉ ℱ) {S : Finset V} (hST : S ⊆ terminals ℱ) (hSn : S ∉ ℱ) :
    ℱ = dividingFamily ℱ S ∪ dividingFamily ℱ (terminals ℱ \ S) := by
  ext A
  simp only [Set.mem_union, mem_dividingFamily_iff]
  refine ⟨fun hA => ?_, fun h => h.elim And.left And.left⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotS, hnotTS⟩ := hnot
  have hnotS' := hnotS hA
  have hnotTS' := hnotTS hA
  simp only [divides_iff, not_and_or, Finset.not_nonempty_iff_eq_empty] at hnotS' hnotTS'
  have hsym := isSymmetric_iff.mp hℱ.isSymmetric
  have hdc := hℱ.isDisjointnessCompliable
  rcases hnotS' with hSA_emp | hSA_sub
  · -- `S ∩ A = ∅`
    rcases hnotTS' with hTSA_emp | hTSA_sub
    · -- `(T \ S) ∩ A = ∅`, so `Disjoint A T`
      obtain ⟨t, htT, htA⟩ := exists_terminal_mem hdc hempty hA
      by_cases htS : t ∈ S
      · exact Finset.notMem_empty t (hSA_emp ▸ Finset.mem_inter.mpr ⟨htS, htA⟩)
      · exact Finset.notMem_empty t
          (hTSA_emp ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨htT, htS⟩, htA⟩)
    · -- `(T \ S) \ A = ∅`, so `T \ S ⊆ A`, hence `Aᶜ ∩ T = S`
      have hAc_mem : Aᶜ ∈ ℱ := hsym hA
      have hAc_T : Aᶜ \ (terminals ℱ)ᶜ = S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_compl, not_not]
        constructor
        · rintro ⟨hxA, hxT⟩
          by_contra hxS
          exact Finset.notMem_empty x
            (hTSA_sub ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxT, hxS⟩, hxA⟩)
        · intro hxS
          refine ⟨fun hxA => Finset.notMem_empty x
            (hSA_emp ▸ Finset.mem_inter.mpr ⟨hxS, hxA⟩), hST hxS⟩
      have hSm : S ∈ ℱ := hAc_T ▸ sdiff_mem_of_disjoint_terminals hdc hempty hAc_mem
        disjoint_compl_left
      exact hSn hSm
  · -- `S \ A = ∅`, so `S ⊆ A`
    rcases hnotTS' with hTSA_emp | hTSA_sub
    · -- `(T \ S) ∩ A = ∅`, so `A ∩ T = S`
      have hA_T : A \ (terminals ℱ)ᶜ = S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_compl, not_not]
        constructor
        · rintro ⟨hxA, hxT⟩
          by_contra hxS
          exact Finset.notMem_empty x
            (hTSA_emp ▸ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxT, hxS⟩, hxA⟩)
        · intro hxS
          refine ⟨?_, hST hxS⟩
          by_contra hxA
          exact Finset.notMem_empty x (hSA_sub ▸ Finset.mem_sdiff.mpr ⟨hxS, hxA⟩)
      have hSm : S ∈ ℱ := hA_T ▸ sdiff_mem_of_disjoint_terminals hdc hempty hA
        disjoint_compl_left
      exact hSn hSm
    · -- `(T \ S) \ A = ∅`, so `T ⊆ A`, contradicting `exists_terminal_mem` on `Aᶜ ∈ ℱ`
      obtain ⟨t, htT, htAc⟩ := exists_terminal_mem hdc hempty (hsym hA)
      have htA : t ∉ A := Finset.mem_compl.mp htAc
      by_cases htS : t ∈ S
      · exact Finset.notMem_empty t (hSA_sub ▸ Finset.mem_sdiff.mpr ⟨htS, htA⟩)
      · exact Finset.notMem_empty t
          (hTSA_sub ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨htT, htS⟩, htA⟩)

/-- **Lemma `l:J'`** (`main.tex:1012-1044`): let `c` be a non-trivial connected component of an
inclusion-minimal cover `J` of a proper family `ℱ` (`∅ ∉ ℱ`), with `S = compVerts J c ∩ T` and
`H = compEdges J c`. Then:
1. `S ∉ ℱ` and `ℱ = ℱ_S ∪ ℱ_{T \ S}`;
2. `J \ H` is a feasible cover of `properSubFamily ℱ (T \ S)` in `deleteVertsGraph G S`;
3. `S = T` or `2 ≤ S.card ∧ S.card ≤ T.card - 2`;
4. `H` is a Steiner spanning subgraph of `S` in `deleteVertsGraph G (T \ S)`. -/
theorem proper_component_decomp {G : SimpleGraph V} {ℱ : Set (Finset V)} (hℱ : IsProper ℱ)
    (hempty : (∅ : Finset V) ∉ ℱ) {J : Finset (Sym2 V)} (hJ : IsMinimalCover G ℱ J)
    (c : (edgeGraph J).ConnectedComponent) (hnt : 2 ≤ (compVerts J c).card) :
    let T := terminals ℱ
    let S := compVerts J c ∩ T
    let H := compEdges J c
    S ∉ ℱ ∧
    ℱ = dividingFamily ℱ S ∪ dividingFamily ℱ (T \ S) ∧
    IsFeasibleCover (deleteVertsGraph G S) (properSubFamily ℱ (T \ S)) (J \ H) ∧
    (S = T ∨ (2 ≤ S.card ∧ S.card ≤ T.card - 2)) ∧
    IsSteinerSpanning (deleteVertsGraph G (T \ S)) S H := by
  dsimp only
  classical
  let T := terminals ℱ
  let S := compVerts J c ∩ T
  let H := compEdges J c
  have hST : S ⊆ T := Finset.inter_subset_right
  -- Part (i): `S ∉ ℱ`
  have hSn : S ∉ ℱ := by
    intro hSmem
    have hdisj : Disjoint (compVerts J c \ T) T := Finset.sdiff_disjoint
    have hEq : S ∪ (compVerts J c \ T) = compVerts J c := by
      ext x; simp only [S, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hcompF : compVerts J c ∈ ℱ :=
      hEq ▸ union_mem_of_proper_disjoint_terminals hℱ hempty hSmem hdisj
    have hcov := (coversFamily_iff.mp hJ.isFeasibleCover.coversFamily) (compVerts J c) hcompF
    rw [compVerts_eq_uncontract] at hcov
    exact not_edgeSetCoversSet_uncontract J {c} hcov
  have hdecomp := proper_decomp_of_notMem hℱ hempty hST hSn
  -- Part (ii): `J \ H` covers `properSubFamily ℱ (T \ S)` in `deleteVertsGraph G S`
  have hJdiff_G : ∀ e ∈ J \ H, e ∈ (deleteVertsGraph G S).edgeSet := by
    intro e he
    obtain ⟨heJ, heH⟩ := Finset.mem_sdiff.mp he
    rw [mem_deleteVertsGraph_edgeSet_iff]
    refine ⟨hJ.isFeasibleCover.subset_edgeSet e heJ, fun v hv hve => ?_⟩
    have hvC : v ∈ compVerts J c := (Finset.mem_inter.mp hv).1
    refine heH (mem_compEdges_iff.mpr ⟨heJ, fun w hwe => ?_⟩)
    induction e using Sym2.ind with
    | _ a b =>
      have hab_ne : a ≠ b := G.ne_of_adj (hJ.isFeasibleCover.subset_edgeSet s(a, b) heJ)
      have hadj : (edgeGraph J).Adj a b := edgeGraph_adj_iff.mpr ⟨heJ, hab_ne⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact hvC
      · exact mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
            (mem_compVerts_iff.mp hvC))
      · exact mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).symm.trans
            (mem_compVerts_iff.mp hvC))
      · exact hvC
  have hJdiff_cov : CoversFamily (properSubFamily ℱ (T \ S)) (J \ H) := by
    rw [coversFamily_iff]
    intro A hA
    obtain ⟨hAF, _, hA_notS⟩ := mem_properSubFamily_iff.mp hA
    have hTT_eq : T \ (T \ S) = S := by
      ext x; simp only [Finset.mem_sdiff]; constructor
      · rintro ⟨hxT, hnot⟩; by_contra hxS; exact hnot ⟨hxT, hxS⟩
      · intro hxS; exact ⟨hST hxS, fun h => h.2 hxS⟩
    rw [hTT_eq] at hA_notS
    -- Witness `B ∈ ℱ` with `Disjoint B S` and `EdgeSetCoversSet (J \ H) B ↔ EdgeSetCoversSet (J \
    -- H) A`
    have hsym := isSymmetric_iff.mp hℱ.isSymmetric
    have hpick : ∃ B ∈ ℱ, Disjoint B S ∧ (EdgeSetCoversSet (J \ H) B →
      EdgeSetCoversSet (J \ H) A) := by
      simp only [divides_iff, not_and_or, Finset.not_nonempty_iff_eq_empty] at hA_notS
      rcases hA_notS with hSA_emp | hSA_sub
      · exact ⟨A, hAF, Finset.disjoint_iff_inter_eq_empty.mpr (by rwa [Finset.inter_comm]), id⟩
      · refine ⟨Aᶜ, hsym hAF, Finset.disjoint_left.mpr fun x hxAc hxS => ?_,
          fun h => edgeSetCoversSet_compl_iff.mp h⟩
        exact Finset.notMem_empty x (hSA_sub ▸ Finset.mem_sdiff.mpr ⟨hxS, Finset.mem_compl.mp hxAc⟩)
    obtain ⟨B, hBF, hBdisjS, hBtoA⟩ := hpick
    apply hBtoA
    -- Repaired witness `B' = B \ compVerts J c`: `B ∩ compVerts J c` is disjoint from `T`!
    have hdisjT : Disjoint (B ∩ compVerts J c) T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      obtain ⟨hxB, hxC⟩ := Finset.mem_inter.mp hx
      exact Finset.disjoint_left.mp hBdisjS hxB (Finset.mem_inter.mpr ⟨hxC, hxT⟩)
    have hB'_mem : B \ compVerts J c ∈ ℱ := by
      have h := sdiff_mem_of_disjoint_terminals hℱ.isDisjointnessCompliable hempty hBF hdisjT
      simpa [Finset.sdiff_inter_self_left] using h
    obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp
      ((coversFamily_iff.mp hJ.isFeasibleCover.coversFamily) (B \ compVerts J c) hB'_mem)
    obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hecov
    have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
    have huNotC : u ∉ compVerts J c := (Finset.mem_sdiff.mp hu).2
    have heNotH : s(u, w) ∉ H := fun heH =>
      huNotC ((mem_compEdges_iff.mp heH).2 u (Sym2.mem_mk_left u w))
    have hwNotC : w ∉ compVerts J c := by
      intro hwC
      have hadj : (edgeGraph J).Adj u w :=
        edgeGraph_adj_iff.mpr ⟨heJ, G.ne_of_adj (hJ.isFeasibleCover.subset_edgeSet s(u, w) heJ)⟩
      exact huNotC (mem_compVerts_iff.mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans (mem_compVerts_iff.mp hwC)))
    have hwNotB : w ∉ B := fun hwB => hw (Finset.mem_sdiff.mpr ⟨hwB, hwNotC⟩)
    exact edgeSetCoversSet_iff.mpr ⟨s(u, w), Finset.mem_sdiff.mpr ⟨heJ, heNotH⟩,
      edgeCoversSet_mk_iff.mpr (Or.inl ⟨huB, hwNotB⟩)⟩
  -- Part (iii): `S = T ∨ (2 ≤ S.card ∧ S.card ≤ T.card - 2)`
  have hScard : S = T ∨ (2 ≤ S.card ∧ S.card ≤ T.card - 2) := by
    by_cases hEq : S = T
    · exact Or.inl hEq
    · right
      have h2S : 2 ≤ S.card := component_two_terminals_of_proper hℱ hJ c hnt
      have hTS_ne : (T \ S).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hEq (Finset.Subset.antisymm hST hemp)
      have hTS_notMem : T \ S ∉ ℱ :=
        mt (terminals_sdiff_mem_iff_of_proper hℱ hempty hST).mpr hSn
      have h2TS : 2 ≤ (T \ S).card := by
        by_contra hlt; push Not at hlt
        have h1 : (T \ S).card = 1 := by have := hTS_ne.card_pos; omega
        obtain ⟨t, htEq⟩ := Finset.card_eq_one.mp h1
        have htT : t ∈ T := Finset.sdiff_subset (htEq ▸ Finset.mem_singleton_self t)
        exact hTS_notMem (htEq ▸ mem_terminals_iff.mp htT)
      have hcard_sdiff : (T \ S).card = T.card - S.card := Finset.card_sdiff_of_subset hST
      omega
  -- Part (iv): `H` is a Steiner spanning subgraph of `S` in `deleteVertsGraph G (T \ S)`
  have hH_sp : IsSteinerSpanning (deleteVertsGraph G (T \ S)) S H := by
    refine isSteinerSpanning_iff.mpr ⟨fun e he => ?_, fun u hu v hv => ?_⟩
    · obtain ⟨heJ, heC⟩ := mem_compEdges_iff.mp he
      rw [mem_deleteVertsGraph_edgeSet_iff]
      refine ⟨hJ.isFeasibleCover.subset_edgeSet e heJ, fun z hz hze => ?_⟩
      obtain ⟨hzT, hznS⟩ := Finset.mem_sdiff.mp hz
      exact hznS (Finset.mem_inter.mpr ⟨heC z hze, hzT⟩)
    · have hr : (edgeGraph J).Reachable u v :=
        SimpleGraph.ConnectedComponent.exact
          ((mem_compVerts_iff.mp (Finset.mem_inter.mp hu).1).trans
            (mem_compVerts_iff.mp (Finset.mem_inter.mp hv).1).symm)
      obtain ⟨p⟩ := hr
      have hwalk : ∀ {a b : V} (q : (edgeGraph J).Walk a b), a ∈ compVerts J c →
          (edgeGraph H).Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro hxC
          have hyC : y ∈ compVerts J c := mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans
              (mem_compVerts_iff.mp hxC))
          have hmem : s(x, y) ∈ H := mem_compEdges_iff.mpr
            ⟨(edgeGraph_adj_iff.mp hxy).1, fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          exact (edgeGraph_adj_iff.mpr ⟨hmem, hxy.ne⟩).reachable.trans (ih hyC)
      exact hwalk p (Finset.mem_inter.mp hu).1
  exact ⟨hSn, hdecomp, isFeasibleCover_iff.mpr ⟨hJdiff_G, hJdiff_cov⟩, hScard, hH_sp⟩

private noncomputable def properCands (ℱ : Set (Finset V)) (U : Finset V) : Finset (Finset V) := by
  classical
  exact U.powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ U.card - 2 ∧ S ∉ ℱ)

omit [Fintype V] [DecidableEq V] in
private theorem mem_properCands_iff {ℱ : Set (Finset V)} {U S : Finset V} :
    S ∈ properCands ℱ U ↔ S ⊆ U ∧ 2 ≤ S.card ∧ S.card ≤ U.card - 2 ∧ S ∉ ℱ := by
  classical
  simp [properCands, Finset.mem_filter, Finset.mem_powerset]

/-- Exact subset DP `properDP G c ℱ U` (`main.tex:1046-1068`) computing the minimum cost of a
feasible `properSubFamily ℱ U`-cover in `deleteVertsGraph G (terminals ℱ \ U)` for all `U ⊆ T`
with `U ∉ ℱ`. -/
noncomputable def properDP (G : SimpleGraph V) (c : Sym2 V → ℝ) (ℱ : Set (Finset V))
    (U : Finset V) : Option ℝ :=
  if U = ∅ then some 0
  else
    let splitMin := optMinFinset (properCands ℱ U).attach (fun S =>
      have hlt : (U \ S.1).card < U.card := by
        obtain ⟨hsub, h2, _⟩ := mem_properCands_iff.mp S.2
        rw [Finset.card_sdiff_of_subset hsub]
        have hle := Finset.card_le_card hsub
        omega
      optAdd (dwSteinerCost G c (terminals ℱ) S.1) (properDP G c ℱ (U \ S.1)))
    optMin (dwSteinerCost G c (terminals ℱ) U) splitMin
termination_by U.card

/-- Soundness of `properDP`: for every `U ⊆ T` with `U ∉ ℱ`, if `properDP G c ℱ U = some d`, there
exists a feasible `properSubFamily ℱ U`-cover in `deleteVertsGraph G (T \ U)` of cost `≤ d`. -/
theorem properDP_sound {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ) :
    ∀ {n : ℕ} {U : Finset V} {d : ℝ}, U.card = n → U ⊆ terminals ℱ → U ∉ ℱ →
      properDP G c ℱ U = some d →
      ∃ J : Finset (Sym2 V),
        IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ U)) (properSubFamily ℱ U) J ∧
        edgeSetCost c J ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U d hcard hUT hUn hd
    classical
    rw [properDP] at hd
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, Option.some.injEq] at hd
      refine ⟨∅, isFeasibleCover_iff.mpr ⟨fun _ h => (Finset.notMem_empty _ h).elim,
        coversFamily_iff.mpr fun A hA => by
          have := (mem_properSubFamily_iff.mp hA).2.1
          simp [divides_iff] at this⟩, by rw [edgeSetCost_empty, hd]⟩
    · simp only [hU0, ↓reduceIte] at hd
      have hcases := optMin_eq_some_or hd
      rcases hcases with hsingle | hsplit
      · obtain ⟨H, hHsp, hHcost⟩ := (dwSteinerCost_spec hc hUT).1 d hsingle
        have hHsp' := isSteinerSpanning_iff.mp hHsp
        refine ⟨H, isFeasibleCover_iff.mpr ⟨hHsp'.1, coversFamily_iff.mpr fun A hA => ?_⟩, hHcost⟩
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp (mem_properSubFamily_iff.mp hA).2.1
        obtain ⟨p⟩ := hHsp'.2 u (Finset.mem_inter.mp hu).1 v (Finset.mem_sdiff.mp hv).1
        obtain ⟨e, he, hcov⟩ := exists_edge_covers_of_walk p
          (Finset.mem_inter.mp hu).2 (Finset.mem_sdiff.mp hv).2
        exact edgeSetCoversSet_iff.mpr ⟨e, mem_of_mem_walk_edges he, hcov⟩
      · obtain ⟨S, _, hSeq⟩ := exists_mem_of_optMinFinset_eq_some hsplit
        obtain ⟨hSU, hS2, _, hSn⟩ := mem_properCands_iff.mp S.2
        cases h1 : dwSteinerCost G c (terminals ℱ) S.1 with
        | none => rw [h1, optAdd_none_left] at hSeq; cases hSeq
        | some d₁ =>
          cases h2 : properDP G c ℱ (U \ S.1) with
          | none => rw [h1, h2, optAdd_none_right] at hSeq; cases hSeq
          | some d₂ =>
            rw [h1, h2, optAdd_some_some] at hSeq
            injection hSeq with hSeq
            obtain ⟨H₁, hH₁sp, hH₁cost⟩ := (dwSteinerCost_spec hc (hSU.trans hUT)).1 d₁ h1
            have hH₁sp' := isSteinerSpanning_iff.mp hH₁sp
            have hlt : (U \ S.1).card < n := by
              rw [Finset.card_sdiff_of_subset hSU]
              have := Finset.card_le_card hSU; omega
            have hUS_n : U \ S.1 ∉ ℱ := proper_sdiff_notMem hℱ hUn hSU hSn
            obtain ⟨H₂, hH₂feas, hH₂cost⟩ :=
              ih (U \ S.1).card hlt rfl (Finset.sdiff_subset.trans hUT) hUS_n h2
            let T := terminals ℱ
            have hH₁_G : ∀ e ∈ H₁, e ∈ (deleteVertsGraph G (T \ U)).edgeSet := fun e he => by
              have h := mem_deleteVertsGraph_edgeSet_iff.mp (hH₁sp'.1 e he)
              rw [mem_deleteVertsGraph_edgeSet_iff]
              exact ⟨h.1, fun z hz => h.2 z (Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp hz).1, fun hzS => (Finset.mem_sdiff.mp hz).2 (hSU hzS)⟩)⟩
            have hH₂_G : ∀ e ∈ H₂, e ∈ (deleteVertsGraph G (T \ U)).edgeSet := fun e he => by
              have h := mem_deleteVertsGraph_edgeSet_iff.mp (hH₂feas.subset_edgeSet e he)
              rw [mem_deleteVertsGraph_edgeSet_iff]
              exact ⟨h.1, fun z hz => h.2 z (Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp hz).1,
                  fun hzUS => (Finset.mem_sdiff.mp hz).2 (Finset.sdiff_subset hzUS)⟩)⟩
            have hH₂_avoid_S : ∀ e ∈ H₂, ∀ v ∈ S.1, v ∉ e := fun e he v hv =>
              (mem_deleteVertsGraph_edgeSet_iff.mp (hH₂feas.subset_edgeSet e he)).2 v
                (Finset.mem_sdiff.mpr ⟨hUT (hSU hv), fun h => (Finset.mem_sdiff.mp h).2 hv⟩)
            have hcov_U : CoversFamily (properSubFamily ℱ U) (H₁ ∪ H₂) := by
              rw [coversFamily_iff]
              intro A hA
              obtain ⟨hAF, hAdivU, hA_notTU⟩ := mem_properSubFamily_iff.mp hA
              by_cases hAdivS : Divides A S.1
              · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hAdivS
                obtain ⟨p⟩ := hH₁sp'.2 u (Finset.mem_inter.mp hu).1 v (Finset.mem_sdiff.mp hv).1
                obtain ⟨e, he, hcov⟩ := exists_edge_covers_of_walk p
                  (Finset.mem_inter.mp hu).2 (Finset.mem_sdiff.mp hv).2
                exact edgeSetCoversSet_iff.mpr
                  ⟨e, Finset.mem_union_left H₂ (mem_of_mem_walk_edges he), hcov⟩
              · -- `A` divides neither `S.1` nor `T \ U`; orient `B ∈ {A, Aᶜ}` disjoint from `T \ U`
                have hsym := isSymmetric_iff.mp hℱ.isSymmetric
                have hdc := hℱ.isDisjointnessCompliable
                have hpick : ∃ B ∈ ℱ, Divides B U ∧ ¬ Divides B S.1 ∧ Disjoint B (T \ U) ∧
                    (EdgeSetCoversSet H₂ B → EdgeSetCoversSet H₂ A) := by
                  simp only [divides_iff, not_and_or, Finset.not_nonempty_iff_eq_empty] at hA_notTU
                  rcases hA_notTU with hTUA | hTU_sub
                  · exact ⟨A, hAF, hAdivU, hAdivS,
                      Finset.disjoint_iff_inter_eq_empty.mpr (by rwa [Finset.inter_comm]), id⟩
                  · refine ⟨Aᶜ, hsym hAF, ?_, ?_, ?_, fun h => edgeSetCoversSet_compl_iff.mp h⟩
                    · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hAdivU
                      exact divides_iff.mpr ⟨⟨v, Finset.mem_inter.mpr
                          ⟨(Finset.mem_sdiff.mp hv).1,
                            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2⟩⟩,
                        ⟨u, Finset.mem_sdiff.mpr
                          ⟨(Finset.mem_inter.mp hu).1,
                            fun h => Finset.mem_compl.mp h (Finset.mem_inter.mp hu).2⟩⟩⟩
                    · intro hdiv
                      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hdiv
                      exact hAdivS (divides_iff.mpr ⟨⟨v, Finset.mem_inter.mpr
                          ⟨(Finset.mem_sdiff.mp hv).1,
                            not_not.mp (by simpa using (Finset.mem_sdiff.mp hv).2)⟩⟩,
                        ⟨u, Finset.mem_sdiff.mpr
                          ⟨(Finset.mem_inter.mp hu).1,
                            Finset.mem_compl.mp (Finset.mem_inter.mp hu).2⟩⟩⟩)
                    · exact Finset.disjoint_left.mpr fun x hxAc hxTU =>
                        Finset.notMem_empty x
                          (hTU_sub ▸ Finset.mem_sdiff.mpr ⟨hxTU, Finset.mem_compl.mp hxAc⟩)
                obtain ⟨B, hBF, hBdivU, hBnotS, hBdisjTU, hBtoA⟩ := hpick
                refine edgeSetCoversSet_mono Finset.subset_union_right (hBtoA ?_)
                simp only [divides_iff, not_and_or, Finset.not_nonempty_iff_eq_empty] at hBnotS
                rcases hBnotS with hSB_emp | hSB_sub
                · -- `Disjoint B S.1` and `Disjoint B (T \ U)` => `B ∈ properSubFamily ℱ (U \ S.1)`
                  have hB_div_US : Divides B (U \ S.1) := by
                    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hBdivU
                    obtain ⟨huU, huB⟩ := Finset.mem_inter.mp hu
                    obtain ⟨hvU, hvB⟩ := Finset.mem_sdiff.mp hv
                    have hu_nS : u ∉ S.1 := fun h =>
                      Finset.notMem_empty u (hSB_emp ▸ Finset.mem_inter.mpr ⟨h, huB⟩)
                    refine divides_iff.mpr ⟨⟨u, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huU,
                      hu_nS⟩, huB⟩⟩, ?_⟩
                    by_cases hvS : v ∈ S.1
                    · -- Could `U \ S.1 ⊆ B`? Then `B ∩ T = U \ S.1`, contradicting `U \ S.1 ∉ ℱ`!
                      by_contra hno
                      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hno
                      have hBT : B \ Tᶜ = U \ S.1 := by
                        ext x; simp only [Finset.mem_sdiff, Finset.mem_compl, not_not]
                        constructor
                        · rintro ⟨hxB, hxT⟩
                          have hxU : x ∈ U := by
                            by_contra hxnU
                            exact Finset.disjoint_left.mp hBdisjTU hxB (Finset.mem_sdiff.mpr ⟨hxT,
                              hxnU⟩)
                          have hx_nS : x ∉ S.1 := fun h =>
                            Finset.notMem_empty x (hSB_emp ▸ Finset.mem_inter.mpr ⟨h, hxB⟩)
                          exact ⟨hxU, hx_nS⟩
                        · rintro ⟨hxU, hx_nS⟩
                          exact ⟨hno (Finset.mem_sdiff.mpr ⟨hxU, hx_nS⟩), hUT hxU⟩
                      exact hUS_n (hBT ▸ sdiff_mem_of_disjoint_terminals hdc hempty hBF
                        disjoint_compl_left)
                    · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hvS⟩, hvB⟩⟩
                  have hB_not_rest : ¬ Divides B (T \ (U \ S.1)) := by
                    intro hdiv
                    obtain ⟨⟨x, hx⟩, _⟩ := divides_iff.mp hdiv
                    obtain ⟨hx_rest, hxB⟩ := Finset.mem_inter.mp hx
                    obtain ⟨hxT, hx_nUS⟩ := Finset.mem_sdiff.mp hx_rest
                    by_cases hxU : x ∈ U
                    · have hxS : x ∈ S.1 := by
                        by_contra hxn; exact hx_nUS (Finset.mem_sdiff.mpr ⟨hxU, hxn⟩)
                      exact Finset.notMem_empty x (hSB_emp ▸ Finset.mem_inter.mpr ⟨hxS, hxB⟩)
                    · exact Finset.disjoint_left.mp hBdisjTU hxB (Finset.mem_sdiff.mpr ⟨hxT, hxU⟩)
                  exact (coversFamily_iff.mp hH₂feas.coversFamily) B
                    (mem_properSubFamily_iff.mpr ⟨hBF, hB_div_US, hB_not_rest⟩)
                · -- `S.1 ⊆ B`, `Disjoint B (T \ U)`: use `B' = B \ S.1 ∈ ℱ` (by DC since `S.1 ∉ ℱ`)
                  have hSsubB : S.1 ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hSB_sub
                  have hB'_mem : B \ S.1 ∈ ℱ := by
                    rcases (isDisjointnessCompliable_iff.mp hdc) hBF hSsubB with h | h
                    · exact (hSn h).elim
                    · exact h
                  have hB'_div_US : Divides (B \ S.1) (U \ S.1) := by
                    obtain ⟨t, htT, htB'⟩ := exists_terminal_mem hdc hempty hB'_mem
                    obtain ⟨htB, ht_nS⟩ := Finset.mem_sdiff.mp htB'
                    have htU : t ∈ U := by
                      by_contra htnU
                      exact Finset.disjoint_left.mp hBdisjTU htB (Finset.mem_sdiff.mpr ⟨htT, htnU⟩)
                    obtain ⟨_, ⟨v, hv⟩⟩ := divides_iff.mp hBdivU
                    obtain ⟨hvU, hvB⟩ := Finset.mem_sdiff.mp hv
                    have hv_nS : v ∉ S.1 := fun h => hvB (hSsubB h)
                    exact divides_iff.mpr ⟨⟨t, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨htU,
                      ht_nS⟩, htB'⟩⟩,
                      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hv_nS⟩,
                        fun h => hvB (Finset.mem_sdiff.mp h).1⟩⟩⟩
                  have hB'_not_rest : ¬ Divides (B \ S.1) (T \ (U \ S.1)) := by
                    intro hdiv
                    obtain ⟨⟨x, hx⟩, _⟩ := divides_iff.mp hdiv
                    obtain ⟨hx_rest, hxB'⟩ := Finset.mem_inter.mp hx
                    obtain ⟨hxT, hx_nUS⟩ := Finset.mem_sdiff.mp hx_rest
                    obtain ⟨hxB, hx_nS⟩ := Finset.mem_sdiff.mp hxB'
                    by_cases hxU : x ∈ U
                    · exact hx_nUS (Finset.mem_sdiff.mpr ⟨hxU, hx_nS⟩)
                    · exact Finset.disjoint_left.mp hBdisjTU hxB (Finset.mem_sdiff.mpr ⟨hxT, hxU⟩)
                  obtain ⟨e, heH₂, hecov⟩ := edgeSetCoversSet_iff.mp
                    ((coversFamily_iff.mp hH₂feas.coversFamily) (B \ S.1)
                      (mem_properSubFamily_iff.mpr ⟨hB'_mem, hB'_div_US, hB'_not_rest⟩))
                  obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hecov
                  have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
                  have hw_nS : w ∉ S.1 :=
                    fun h => hH₂_avoid_S s(u, w) heH₂ w h (Sym2.mem_mk_right u w)
                  have hw_nB : w ∉ B := fun h => hw (Finset.mem_sdiff.mpr ⟨h, hw_nS⟩)
                  exact edgeSetCoversSet_iff.mpr ⟨s(u, w), heH₂,
                    edgeCoversSet_mk_iff.mpr (Or.inl ⟨huB, hw_nB⟩)⟩
            refine ⟨H₁ ∪ H₂, isFeasibleCover_iff.mpr ⟨fun e he =>
              (Finset.mem_union.mp he).elim (hH₁_G e) (hH₂_G e), hcov_U⟩, ?_⟩
            have := edgeSetCost_union_le hc H₁ H₂
            linarith

/-- Completeness (exact optimality) of `properDP`: for every `U ⊆ T` with `U ∉ ℱ` and every
feasible `properSubFamily ℱ U`-cover `J` in `deleteVertsGraph G (T \ U)`,
`properDP G c ℱ U ≤ some (edgeSetCost c J)`. -/
theorem properDP_complete {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ) :
    ∀ {n : ℕ} {U : Finset V} {J : Finset (Sym2 V)}, U.card = n → U ⊆ terminals ℱ → U ∉ ℱ →
      IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ U)) (properSubFamily ℱ U) J →
      optLE (properDP G c ℱ U) (some (edgeSetCost c J)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U J hcard hUT hUn hJfeas
    classical
    -- Pass to an inclusion-minimal subset `J₀ ⊆ J`
    obtain ⟨J₀, hJ₀⟩ := exists_isMinimalOptimalCover hc (G := deleteVertsGraph G
      (terminals ℱ \ U)) (ℱ := properSubFamily ℱ U) ⟨J, hJfeas⟩
    have hJ₀_opt := hJ₀.isOptimalCover
    have hJ₀_min := hJ₀.isMinimalCover
    suffices hmain : optLE (properDP G c ℱ U) (some (edgeSetCost c J₀)) by
      exact optLE_trans hmain (optLE_some_some.mpr (hJ₀_opt.le_cost hJfeas))
    rw [properDP]
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, optLE_some_some]
      exact edgeSetCost_nonneg hc J₀
    · simp only [hU0, ↓reduceIte]
      have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
      obtain ⟨u₀, hu₀U⟩ := hUne
      let T := terminals ℱ
      let c₀ := (edgeGraph J₀).connectedComponentMk u₀
      let S := compVerts J₀ c₀ ∩ U
      let H := compEdges J₀ c₀
      have hSU : S ⊆ U := Finset.inter_subset_right
      have hSne : S.Nonempty := ⟨u₀, Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, hu₀U⟩⟩
      -- Every vertex in `T \ U` is isolated in `J₀` (so `compVerts J₀ c₀` is disjoint from `T \ U`)
      have hC_disj_TU : Disjoint (compVerts J₀ c₀) (T \ U) := by
        rw [Finset.disjoint_left]
        intro v hvC hvTU
        have hvu : v ≠ u₀ := fun h => (Finset.mem_sdiff.mp hvTU).2 (h ▸ hu₀U)
        obtain ⟨e, heJ₀, hve⟩ := exists_edge_inc_of_reachable_ne
          (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hvC)).symm hvu
        exact (mem_deleteVertsGraph_edgeSet_iff.mp
          (hJ₀_min.isFeasibleCover.subset_edgeSet e heJ₀)).2 v hvTU hve
      have hC_inter_T : compVerts J₀ c₀ ∩ T = S := by
        ext x; simp only [S, Finset.mem_inter]
        refine ⟨fun ⟨hxC, hxT⟩ => ⟨hxC, by
          by_contra hxnU
          exact Finset.disjoint_left.mp hC_disj_TU hxC (Finset.mem_sdiff.mpr ⟨hxT, hxnU⟩)⟩,
          fun ⟨hxC, hxU⟩ => ⟨hxC, hUT hxU⟩⟩
      -- Show `S ∉ ℱ`
      have hSn : S ∉ ℱ := by
        intro hSm
        by_cases hEq : S = U
        · exact hUn (hEq ▸ hSm)
        · have hdisj : Disjoint (compVerts J₀ c₀ \ T) T := Finset.sdiff_disjoint
          have hEqC : S ∪ (compVerts J₀ c₀ \ T) = compVerts J₀ c₀ := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
            by_cases hxT : x ∈ T
            · rw [← hC_inter_T]; simp [hxT]
            · simp only [hxT, not_false_eq_true, and_true, or_iff_right_iff_imp]
              exact fun h => (Finset.mem_inter.mp h).1
          have hCF : compVerts J₀ c₀ ∈ ℱ :=
            hEqC ▸ union_mem_of_proper_disjoint_terminals hℱ hempty hSm hdisj
          have hC_divU : Divides (compVerts J₀ c₀) U := by
            refine divides_iff.mpr ⟨⟨u₀, Finset.mem_inter.mpr ⟨hu₀U, mem_compVerts_iff.mpr rfl⟩⟩,
              ?_⟩
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hEq (Finset.Subset.antisymm hSU (fun x hx => Finset.mem_inter.mpr ⟨hemp hx, hx⟩))
          have hC_notTU : ¬ Divides (compVerts J₀ c₀) (T \ U) := by
            intro hdiv
            obtain ⟨⟨x, hx⟩, _⟩ := divides_iff.mp hdiv
            exact Finset.disjoint_left.mp hC_disj_TU
              (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
          have hcov := (coversFamily_iff.mp hJ₀_min.isFeasibleCover.coversFamily) (compVerts J₀ c₀)
            (mem_properSubFamily_iff.mpr ⟨hCF, hC_divU, hC_notTU⟩)
          rw [compVerts_eq_uncontract] at hcov
          exact not_edgeSetCoversSet_uncontract J₀ {c₀} hcov
      -- `H = compEdges J₀ c₀` is a Steiner spanning subgraph of `S` in `deleteVertsGraph G (T \ S)`
      have hH_sp : IsSteinerSpanning (deleteVertsGraph G (T \ S)) S H := by
        refine isSteinerSpanning_iff.mpr ⟨fun e he => ?_, fun a ha b hb => ?_⟩
        · obtain ⟨heJ₀, heC⟩ := mem_compEdges_iff.mp he
          have heG := (mem_deleteVertsGraph_edgeSet_iff.mp
            (hJ₀_min.isFeasibleCover.subset_edgeSet e heJ₀)).1
          rw [mem_deleteVertsGraph_edgeSet_iff]
          refine ⟨heG, fun z hz hze => ?_⟩
          obtain ⟨hzT, hznS⟩ := Finset.mem_sdiff.mp hz
          have hzC := heC z hze
          exact hznS (hC_inter_T ▸ Finset.mem_inter.mpr ⟨hzC, hzT⟩)
        · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
            ((mem_compVerts_iff.mp (Finset.mem_inter.mp ha).1).trans
              (mem_compVerts_iff.mp (Finset.mem_inter.mp hb).1).symm)
          have hwalk : ∀ {x y : V} (q : (edgeGraph J₀).Walk x y), x ∈ compVerts J₀ c₀ →
              (edgeGraph H).Reachable x y := by
            intro x y q
            induction q with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons x₁ y₁ z₁ hxy _ ihq =>
              intro hx₁
              have hy₁ : y₁ ∈ compVerts J₀ c₀ := mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans
                  (mem_compVerts_iff.mp hx₁))
              have hmem : s(x₁, y₁) ∈ H := mem_compEdges_iff.mpr
                ⟨(edgeGraph_adj_iff.mp hxy).1, fun w hw => by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
              exact (edgeGraph_adj_iff.mpr ⟨hmem, hxy.ne⟩).reachable.trans (ihq hy₁)
          exact hwalk p (Finset.mem_inter.mp ha).1
      -- Case A: `S = U` (single component spans all of `U`)
      by_cases hSU_eq : S = U
      · rw [hSU_eq] at hH_sp
        have hdw := (dwSteinerCost_spec hc hUT).2 H hH_sp
        have hcost_H : edgeSetCost c H ≤ edgeSetCost c J₀ :=
          edgeSetCost_mono hc (fun e he => (mem_compEdges_iff.mp he).1)
        exact optLE_trans (optMin_le_left _ _) (optLE_trans hdw (optLE_some_some.mpr hcost_H))
      -- Case B: `S ⊂ U`
      · have hS2 : 2 ≤ S.card := by
          by_contra hlt; push Not at hlt
          have h1 : S.card = 1 := by have := hSne.card_pos; omega
          obtain ⟨t, htEq⟩ := Finset.card_eq_one.mp h1
          exact hSn (htEq ▸ mem_terminals_iff.mp (hUT (hSU (htEq ▸ Finset.mem_singleton_self t))))
        have hUS_n : U \ S ∉ ℱ := proper_sdiff_notMem hℱ hUn hSU hSn
        have hUS_ne : (U \ S).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hSU_eq (Finset.Subset.antisymm hSU hemp)
        have hUS2 : 2 ≤ (U \ S).card := by
          by_contra hlt; push Not at hlt
          have h1 : (U \ S).card = 1 := by have := hUS_ne.card_pos; omega
          obtain ⟨t, htEq⟩ := Finset.card_eq_one.mp h1
          exact hUS_n (htEq ▸ mem_terminals_iff.mp
            (hUT (Finset.sdiff_subset (htEq ▸ Finset.mem_singleton_self t))))
        have hScard_le : S.card ≤ U.card - 2 := by
          rw [Finset.card_sdiff_of_subset hSU] at hUS2
          have := Finset.card_le_card hSU; omega
        -- Show `J₀ \ H` is a feasible cover of `properSubFamily ℱ (U \ S)` in `G \ (T \ (U \ S))`
        have hJdiff_G : ∀ e ∈ J₀ \ H, e ∈ (deleteVertsGraph G (T \ (U \ S))).edgeSet := by
          intro e he
          obtain ⟨heJ₀, heH⟩ := Finset.mem_sdiff.mp he
          have hdel := mem_deleteVertsGraph_edgeSet_iff.mp
            (hJ₀_min.isFeasibleCover.subset_edgeSet e heJ₀)
          rw [mem_deleteVertsGraph_edgeSet_iff]
          refine ⟨hdel.1, fun v hv hve => ?_⟩
          obtain ⟨hvT, hvnUS⟩ := Finset.mem_sdiff.mp hv
          by_cases hvU : v ∈ U
          · have hvS : v ∈ S := by
              by_contra hxn; exact hvnUS (Finset.mem_sdiff.mpr ⟨hvU, hxn⟩)
            have hvC : v ∈ compVerts J₀ c₀ := (Finset.mem_inter.mp hvS).1
            refine heH (mem_compEdges_iff.mpr ⟨heJ₀, fun w hwe => ?_⟩)
            induction e using Sym2.ind with
            | _ a b =>
              have hadj : (edgeGraph J₀).Adj a b :=
                edgeGraph_adj_iff.mpr ⟨heJ₀, G.ne_of_adj hdel.1⟩
              rcases Sym2.mem_iff.mp hve with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
              · exact hvC
              · exact mem_compVerts_iff.mpr
                  ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
                    (mem_compVerts_iff.mp hvC))
              · exact mem_compVerts_iff.mpr
                  ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).symm.trans
                    (mem_compVerts_iff.mp hvC))
              · exact hvC
          · exact hdel.2 v (Finset.mem_sdiff.mpr ⟨hvT, hvU⟩) hve
        have hJdiff_cov : CoversFamily (properSubFamily ℱ (U \ S)) (J₀ \ H) := by
          rw [coversFamily_iff]
          intro A hA
          obtain ⟨hAF, hAdivUS, hA_notRest⟩ := mem_properSubFamily_iff.mp hA
          have hsym := isSymmetric_iff.mp hℱ.isSymmetric
          have hdc := hℱ.isDisjointnessCompliable
          have hpick : ∃ B ∈ ℱ, Divides B (U \ S) ∧ Disjoint B (T \ (U \ S)) ∧
              (EdgeSetCoversSet (J₀ \ H) B → EdgeSetCoversSet (J₀ \ H) A) := by
            simp only [divides_iff, not_and_or, Finset.not_nonempty_iff_eq_empty] at hA_notRest
            rcases hA_notRest with hR_emp | hR_sub
            · exact ⟨A, hAF, hAdivUS,
                Finset.disjoint_iff_inter_eq_empty.mpr (by rwa [Finset.inter_comm]), id⟩
            · refine ⟨Aᶜ, hsym hAF, ?_, ?_, fun h => edgeSetCoversSet_compl_iff.mp h⟩
              · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hAdivUS
                exact divides_iff.mpr ⟨⟨v, Finset.mem_inter.mpr
                    ⟨(Finset.mem_sdiff.mp hv).1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2⟩⟩,
                  ⟨u, Finset.mem_sdiff.mpr
                    ⟨(Finset.mem_inter.mp hu).1,
                      fun h => Finset.mem_compl.mp h (Finset.mem_inter.mp hu).2⟩⟩⟩
              · exact Finset.disjoint_left.mpr fun x hxAc hxR =>
                  Finset.notMem_empty x
                    (hR_sub ▸ Finset.mem_sdiff.mpr ⟨hxR, Finset.mem_compl.mp hxAc⟩)
          obtain ⟨B, hBF, hBdivUS, hBdisjR, hBtoA⟩ := hpick
          apply hBtoA
          have hdisjT : Disjoint (B ∩ compVerts J₀ c₀) T := by
            rw [Finset.disjoint_left]
            intro x hx hxT
            obtain ⟨hxB, hxC⟩ := Finset.mem_inter.mp hx
            have hxS : x ∈ S := hC_inter_T ▸ Finset.mem_inter.mpr ⟨hxC, hxT⟩
            exact Finset.disjoint_left.mp hBdisjR hxB
              (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_sdiff.mp h).2 hxS⟩)
          have hB'_mem : B \ compVerts J₀ c₀ ∈ ℱ := by
            have h := sdiff_mem_of_disjoint_terminals hdc hempty hBF hdisjT
            simpa [Finset.sdiff_inter_self_left] using h
          have hB'_divU : Divides (B \ compVerts J₀ c₀) U := by
            obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hBdivUS
            obtain ⟨huUS, huB⟩ := Finset.mem_inter.mp hu
            obtain ⟨hvUS, hvB⟩ := Finset.mem_sdiff.mp hv
            have huNotC : u ∉ compVerts J₀ c₀ := fun huC =>
              (Finset.mem_sdiff.mp huUS).2 (Finset.mem_inter.mpr ⟨huC,
                (Finset.mem_sdiff.mp huUS).1⟩)
            exact divides_iff.mpr ⟨⟨u, Finset.mem_inter.mpr ⟨Finset.sdiff_subset huUS,
                Finset.mem_sdiff.mpr ⟨huB, huNotC⟩⟩⟩,
              ⟨v, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hvUS,
                fun h => hvB (Finset.mem_sdiff.mp h).1⟩⟩⟩
          have hB'_notTU : ¬ Divides (B \ compVerts J₀ c₀) (T \ U) := by
            intro hdiv
            obtain ⟨⟨x, hx⟩, _⟩ := divides_iff.mp hdiv
            obtain ⟨hxTU, hxB'⟩ := Finset.mem_inter.mp hx
            exact Finset.disjoint_left.mp hBdisjR (Finset.mem_sdiff.mp hxB').1
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxTU).1,
                fun h => (Finset.mem_sdiff.mp hxTU).2 (Finset.sdiff_subset h)⟩)
          obtain ⟨e, heJ₀, hecov⟩ := edgeSetCoversSet_iff.mp
            ((coversFamily_iff.mp hJ₀_min.isFeasibleCover.coversFamily) (B \ compVerts J₀ c₀)
              (mem_properSubFamily_iff.mpr ⟨hB'_mem, hB'_divU, hB'_notTU⟩))
          obtain ⟨u, w, rfl, hu, hw⟩ := edgeCoversSet_iff.mp hecov
          have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
          have huNotC : u ∉ compVerts J₀ c₀ := (Finset.mem_sdiff.mp hu).2
          have heNotH : s(u, w) ∉ H := fun heH =>
            huNotC ((mem_compEdges_iff.mp heH).2 u (Sym2.mem_mk_left u w))
          have hwNotC : w ∉ compVerts J₀ c₀ := by
            intro hwC
            have heG := (mem_deleteVertsGraph_edgeSet_iff.mp
              (hJ₀_min.isFeasibleCover.subset_edgeSet s(u, w) heJ₀)).1
            have hadj : (edgeGraph J₀).Adj u w := edgeGraph_adj_iff.mpr ⟨heJ₀, G.ne_of_adj heG⟩
            exact huNotC (mem_compVerts_iff.mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
                (mem_compVerts_iff.mp hwC)))
          have hwNotB : w ∉ B := fun hwB => hw (Finset.mem_sdiff.mpr ⟨hwB, hwNotC⟩)
          exact edgeSetCoversSet_iff.mpr ⟨s(u, w), Finset.mem_sdiff.mpr ⟨heJ₀, heNotH⟩,
            edgeCoversSet_mk_iff.mpr (Or.inl ⟨huB, hwNotB⟩)⟩
        have hdw_S := (dwSteinerCost_spec hc (hSU.trans hUT)).2 H hH_sp
        have hlt : (U \ S).card < n := by
          rw [Finset.card_sdiff_of_subset hSU]
          have := Finset.card_le_card hSU; omega
        have hdp_rest := ih (U \ S).card hlt rfl (Finset.sdiff_subset.trans hUT) hUS_n
          (isFeasibleCover_iff.mpr ⟨hJdiff_G, hJdiff_cov⟩)
        have hHsub : H ⊆ J₀ := fun e he => (mem_compEdges_iff.mp he).1
        have hcost_split : edgeSetCost c H + edgeSetCost c (J₀ \ H) = edgeSetCost c J₀ := by
          rw [← edgeSetCost_union_of_disjoint c Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hHsub]
        have hSmem : S ∈ properCands ℱ U := mem_properCands_iff.mpr ⟨hSU, hS2, hScard_le, hSn⟩
        have h1_le : optLE (optMinFinset (properCands ℱ U).attach (fun S' =>
            optAdd (dwSteinerCost G c T S'.1) (properDP G c ℱ (U \ S'.1))))
            (optAdd (dwSteinerCost G c T S) (properDP G c ℱ (U \ S))) :=
          optMinFinset_le (a := ⟨S, hSmem⟩) (Finset.mem_attach _ _)
        have h2_le := optAdd_mono hdw_S hdp_rest
        have hfinal := optLE_trans (optMin_le_right (dwSteinerCost G c T U) _)
          (optLE_trans h1_le h2_le)
        rw [optAdd_some_some, hcost_split] at hfinal
        exact hfinal

/-- **Unnamed Lemma (`main.tex:1054-1068`)**: if an inclusion-minimal optimal cover `J_opt` of a
proper family `ℱ` (`∅ ∉ ℱ`) has a nontrivial connected component `c` whose terminal intersection
`S = compVerts J_opt c ∩ T` is a proper subset of `T`, then `2 ≤ |S| ≤ |T| - 2`, `S ∉ ℱ`, and
`edgeSetCost c J_opt = d_S + d_rest` where `dwSteinerCost G c T S = some d_S` and
`properDP G c ℱ (T \ S) = some d_rest`. -/
theorem proper_opt_recurrence {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {J_opt : Finset (Sym2 V)} (hopt : IsMinimalOptimalCover G c ℱ J_opt)
    (comp : (edgeGraph J_opt).ConnectedComponent)
    (hnt : 2 ≤ (compVerts J_opt comp).card)
    (hneT : compVerts J_opt comp ∩ terminals ℱ ≠ terminals ℱ) :
    let T := terminals ℱ
    let S := compVerts J_opt comp ∩ T
    2 ≤ S.card ∧ S.card ≤ T.card - 2 ∧ S ∉ ℱ ∧
    ∃ d_S d_rest : ℝ,
      dwSteinerCost G c T S = some d_S ∧
      properDP G c ℱ (T \ S) = some d_rest ∧
      edgeSetCost c J_opt = d_S + d_rest := by
  dsimp only
  classical
  let T := terminals ℱ
  let S := compVerts J_opt comp ∩ T
  let H := compEdges J_opt comp
  obtain ⟨hSn, _, hJdiff_feas, hScard, hH_sp⟩ :=
    proper_component_decomp hℱ hempty hopt.isMinimalCover comp hnt
  have h2_le : 2 ≤ S.card ∧ S.card ≤ T.card - 2 := hScard.resolve_left hneT
  have hST : S ⊆ T := Finset.inter_subset_right
  have hTS_n : T \ S ∉ ℱ :=
    proper_sdiff_notMem hℱ (terminals_notMem_of_proper hℱ hempty) hST hSn
  have hdw_le := (dwSteinerCost_spec hc hST).2 H hH_sp
  have hG_S : deleteVertsGraph G (T \ (T \ S)) = deleteVertsGraph G S := by
    have hEq : T \ (T \ S) = S := by
      ext x; simp only [Finset.mem_sdiff]; constructor
      · rintro ⟨hxT, hn⟩; by_contra hxS; exact hn ⟨hxT, hxS⟩
      · intro hxS; exact ⟨hST hxS, fun h => h.2 hxS⟩
    rw [hEq]
  have hdp_le := properDP_complete hc hℱ hempty rfl Finset.sdiff_subset hTS_n
    (hG_S ▸ hJdiff_feas)
  cases hdS : dwSteinerCost G c T S with
  | none => rw [hdS] at hdw_le; exact (optLE_none_some.mp hdw_le).elim
  | some d_S =>
    cases hdR : properDP G c ℱ (T \ S) with
    | none => rw [hdR] at hdp_le; exact (optLE_none_some.mp hdp_le).elim
    | some d_rest =>
      rw [hdS, optLE_some_some] at hdw_le
      rw [hdR, optLE_some_some] at hdp_le
      have hHsub : H ⊆ J_opt := fun e he => (mem_compEdges_iff.mp he).1
      have hsplit : edgeSetCost c H + edgeSetCost c (J_opt \ H) = edgeSetCost c J_opt := by
        rw [← edgeSetCost_union_of_disjoint c Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hHsub]
      -- Upper bound: `properDP G c ℱ T ≤ some (d_S + d_rest)`, and `c(J_opt) ≤ properDP G c ℱ T`
      have hT_n : T ∉ ℱ := terminals_notMem_of_proper hℱ hempty
      have hdpT_le : optLE (properDP G c ℱ T) (some (d_S + d_rest)) := by
        have hTne : T ≠ ∅ := by
          intro h0; have := h2_le.1; have hcard0 : S.card ≤ T.card := Finset.card_le_card hST
          rw [h0, Finset.card_empty] at hcard0; omega
        rw [properDP]
        simp only [hTne, ↓reduceIte]
        have hSmem : S ∈ properCands ℱ T :=
          mem_properCands_iff.mpr ⟨hST, h2_le.1, h2_le.2, hSn⟩
        have h1 := optMinFinset_le (a := ⟨S, hSmem⟩) (f := fun S' =>
          optAdd (dwSteinerCost G c T S'.1) (properDP G c ℱ (T \ S'.1))) (Finset.mem_attach _ _)
        rw [hdS, hdR, optAdd_some_some] at h1
        exact optLE_trans (optMin_le_right _ _) h1
      cases hdT : properDP G c ℱ T with
      | none => rw [hdT] at hdpT_le; exact (optLE_none_some.mp hdpT_le).elim
      | some dT =>
        rw [hdT, optLE_some_some] at hdpT_le
        obtain ⟨J_out, hOut_feas, hOut_cost⟩ :=
          properDP_sound hc hℱ hempty rfl Finset.Subset.rfl hT_n hdT
        have hG_eq : deleteVertsGraph G (T \ T) = G := by
          ext u v
          have h1 := mem_deleteVertsGraph_edgeSet_iff (G := G) (D := T \ T) (e := s(u, v))
          rw [Finset.sdiff_self] at h1
          simpa [SimpleGraph.mem_edgeSet] using h1
        rw [hG_eq, properSubFamily_terminals_eq hℱ hempty] at hOut_feas
        have hopt_le := hopt.isOptimalCover.le_cost hOut_feas
        exact ⟨h2_le.1, h2_le.2, hSn, d_S, d_rest, rfl, rfl, by linarith⟩

/-- **Theorem `t:fpt` Part 1 (`main.tex:371-376`, proper families)**: for every proper set family
`ℱ` (`∅ ∉ ℱ`) on a finite graph `(G, c)` with nonnegative edge costs, `properDP G c ℱ (terminals ℱ)`
equals the exact optimal cover cost, and whenever a feasible cover exists, there is an exact
optimal `ℱ`-cover matching `properDP`. -/
theorem theorem_fpt_proper {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover G ℱ J) :
    ∃ d : ℝ, properDP G c ℱ (terminals ℱ) = some d ∧
      ∃ J_opt : Finset (Sym2 V),
        IsOptimalCover G c ℱ J_opt ∧ edgeSetCost c J_opt = d := by
  have hT_notMem : terminals ℱ ∉ ℱ := terminals_notMem_of_proper hℱ hempty
  have hG_eq : deleteVertsGraph G (terminals ℱ \ terminals ℱ) = G := by
    ext u v
    have h1 := mem_deleteVertsGraph_edgeSet_iff (G := G) (D := terminals ℱ \ terminals ℱ)
      (e := s(u, v))
    rw [Finset.sdiff_self] at h1
    simpa [SimpleGraph.mem_edgeSet] using h1
  have hF_eq : properSubFamily ℱ (terminals ℱ) = ℱ := properSubFamily_terminals_eq hℱ hempty
  obtain ⟨J₀, hJ₀⟩ := hfeas
  have hJ₀' : IsFeasibleCover (deleteVertsGraph G (terminals ℱ \ terminals ℱ))
      (properSubFamily ℱ (terminals ℱ)) J₀ := by rwa [hG_eq, hF_eq]
  have hle0 := properDP_complete hc hℱ hempty rfl Finset.Subset.rfl hT_notMem hJ₀'
  cases hd : properDP G c ℱ (terminals ℱ) with
  | none => rw [hd] at hle0; exact (optLE_none_some.mp hle0).elim
  | some d =>
    obtain ⟨J_out, hOut_feas', hOut_cost⟩ :=
      properDP_sound hc hℱ hempty rfl Finset.Subset.rfl hT_notMem hd
    rw [hG_eq, hF_eq] at hOut_feas'
    have hge_d : d ≤ edgeSetCost c J_out := by
      have h := properDP_complete hc hℱ hempty rfl Finset.Subset.rfl hT_notMem
        (by rwa [hG_eq, hF_eq])
      rw [hd, optLE_some_some] at h; exact h
    refine ⟨d, rfl, J_out, isOptimalCover_iff.mpr ⟨hOut_feas', fun J' hJ' => ?_⟩,
      le_antisymm hOut_cost hge_d⟩
    have h := properDP_complete hc hℱ hempty rfl Finset.Subset.rfl hT_notMem
      (by rwa [hG_eq, hF_eq])
    rw [hd, optLE_some_some] at h
    exact hOut_cost.trans h

/-- Total DP transitions of `properDP` across all `U ⊆ T` and candidate subsets `S ⊆ U`
(plus the all-subsets Dreyfus–Wagner table `dwTotalTransitions T`). -/
def properDPOps (T : Finset V) : ℕ :=
  dwTotalTransitions T + ∑ U ∈ T.powerset, U.powerset.card

/-- **Running-time bound for Theorem `t:fpt` Part 1 (`main.tex:963-965`)**:
`properDPOps T ≤ (|V| + 1) * 3^|T| + |V|^2 * 2^|T|` (`O*(3^τ)`). -/
theorem properDP_ops_bound (T : Finset V) :
    properDPOps T ≤ (Fintype.card V + 1) * 3 ^ T.card + (Fintype.card V) ^ 2 * 2 ^ T.card := by
  unfold properDPOps
  have h1 := dw_ops_bound T
  have h2 : ∑ U ∈ T.powerset, U.powerset.card = 3 ^ T.card := by
    rw [← sum_powerset_two_pow T]
    exact Finset.sum_congr rfl fun U _ => Finset.card_powerset U
  have h3 : Fintype.card V * 3 ^ T.card + 3 ^ T.card = (Fintype.card V + 1) * 3 ^ T.card := by
    rw [add_mul, one_mul]
  omega

end ProperFPT

end

end Papers.arxiv_2512_20180
