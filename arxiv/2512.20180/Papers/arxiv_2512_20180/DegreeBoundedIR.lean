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

public import Papers.arxiv_2512_20180.DegreeBoundedLP
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-Bounded Proper Set-Family Edge-Cover via Iterative Rounding

Second half of our self-contained unconditional proof of the `(2, +2)` (and hence `(2, +3)`)
iterative rounding theorem for covering a proper set family with a single degree-bounded vertex
`s`, discharging the Lau–Zhou subroutine used in Algorithm `alg:ptp` and Lemma `l:GP2P`
(`main.tex:736-780`) under standard Lean axioms.

## Main results

* `exists_degreeBounded_proper_cover`: for any finite graph `(G, c)` with `c ≥ 0`, proper set
  family `ℱ` with `∅ ∉ ℱ`, vertex `s`, and degree bound `d_s`, if a feasible cover of `ℱ` in `G`
  with `edgeDeg J s ≤ d_s` exists, then there exists a feasible cover `J'` of `ℱ` in `G` with
  `edgeDeg J' s ≤ d_s + 2` (hence `≤ d_s + 3`) and `c(J') ≤ 2 * c(J_opt)` for every feasible
  cover `J_opt` satisfying `edgeDeg J_opt s ≤ d_s`.
-/

namespace Papers.arxiv_2512_20180

public section

section TokenCounting

variable {V : Type*}

private noncomputable def insideEdges (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact E.filter (fun e => ∀ v ∈ e, v ∈ S)

private theorem mem_insideEdges_iff {E : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V} :
    e ∈ insideEdges E S ↔ e ∈ E ∧ ∀ v ∈ e, v ∈ S := by
  classical
  simp [insideEdges]

private theorem cutVec_empty_dotE {E : Finset (Sym2 V)} (x : E → ℝ) :
    dotE E (cutVec E ∅) x = 0 := by
  rw [dotE_eq_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hnc : ¬ EdgeCoversSet e.1 ∅ := by
    intro h; obtain ⟨_, _, _, hu, _⟩ := edgeCoversSet_iff.mp h; simp at hu
  rw [cutVec_eq_zero hnc, zero_mul]

variable [DecidableEq V]

private def laminarSubtree (ℒ : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  ℒ.filter (fun C => C ⊆ S)

private def laminarChildren (ℒ : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  ℒ.filter (fun C => C ⊂ S ∧ ∀ D ∈ ℒ, C ⊂ D → ¬ D ⊂ S)

private def laminarMaximal (ℒ : Finset (Finset V)) : Finset (Finset V) :=
  ℒ.filter (fun S => ∀ D ∈ ℒ, ¬ S ⊂ D)

private theorem exists_child_superset {ℒ : Finset (Finset V)} {S C : Finset V}
    (hC : C ∈ ℒ) (hCS : C ⊂ S) :
    ∃ M ∈ laminarChildren ℒ S, C ⊆ M := by
  let cands := ℒ.filter (fun D => C ⊆ D ∧ D ⊂ S)
  have hne : cands.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl, hCS⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨hMℒ, hCM, hMS⟩ := Finset.mem_filter.mp hM_mem
  refine ⟨M, Finset.mem_filter.mpr ⟨hMℒ, hMS, fun D hDℒ hMD hDS => ?_⟩, hCM⟩
  have hD_cand : D ∈ cands := Finset.mem_filter.mpr ⟨hDℒ, hCM.trans hMD.subset, hDS⟩
  have hle := hM_max D hD_cand
  have hlt := Finset.card_lt_card hMD
  omega

private theorem exists_maximal_superset {ℒ : Finset (Finset V)} {C : Finset V} (hC : C ∈ ℒ) :
    ∃ M ∈ laminarMaximal ℒ, C ⊆ M := by
  let cands := ℒ.filter (fun D => C ⊆ D)
  have hne : cands.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨hMℒ, hCM⟩ := Finset.mem_filter.mp hM_mem
  refine ⟨M, Finset.mem_filter.mpr ⟨hMℒ, fun D hDℒ hMD => ?_⟩, hCM⟩
  have hD_cand : D ∈ cands := Finset.mem_filter.mpr ⟨hDℒ, hCM.trans hMD.subset⟩
  have hle := hM_max D hD_cand
  have hlt := Finset.card_lt_card hMD
  omega

private theorem laminarChildren_disjoint {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    {S C₁ C₂ : Finset V} (h₁ : C₁ ∈ laminarChildren ℒ S) (h₂ : C₂ ∈ laminarChildren ℒ S)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨hC₁ℒ, hC₁S, hC₁max⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hC₂ℒ, hC₂S, hC₂max⟩ := Finset.mem_filter.mp h₂
  by_contra hnd
  have hnc := (isLaminar_iff.mp hlam) C₁ hC₁ℒ C₂ hC₂ℒ
  have h12 : ¬ C₁ ⊆ C₂ := fun h =>
    hC₁max C₂ hC₂ℒ (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩) hC₂S
  have h21 : ¬ C₂ ⊆ C₁ := fun h =>
    hC₂max C₁ hC₁ℒ (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩) hC₁S
  exact hnc (crosses_iff.mpr ⟨h12, h21, hnd⟩)

private theorem laminarMaximal_disjoint {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    {S₁ S₂ : Finset V} (h₁ : S₁ ∈ laminarMaximal ℒ) (h₂ : S₂ ∈ laminarMaximal ℒ)
    (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  obtain ⟨hS₁ℒ, hS₁max⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hS₂ℒ, hS₂max⟩ := Finset.mem_filter.mp h₂
  by_contra hnd
  have hnc := (isLaminar_iff.mp hlam) S₁ hS₁ℒ S₂ hS₂ℒ
  have h12 : ¬ S₁ ⊆ S₂ := fun h =>
    hS₁max S₂ hS₂ℒ (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
  have h21 : ¬ S₂ ⊆ S₁ := fun h =>
    hS₂max S₁ hS₁ℒ (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)
  exact hnc (crosses_iff.mpr ⟨h12, h21, hnd⟩)

/-- Subtree counting bound: for every `S ∈ ℒ`,
`(laminarSubtree ℒ S).card ≤ (insideEdges E S).card + 1`. -/
private theorem laminar_subtree_edge_bound {E : Finset (Sym2 V)} {s : V}
    {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    (hs_not : ∀ A ∈ ℒ, s ∉ A)
    (hli : LinearIndependent ℝ (fun A : ℒ => cutVec E A.1))
    {x : E → ℝ} (hx_pos : ∀ e : E, 0 < x e)
    (hx_half : ∀ e : E, s ∉ e.1 → x e < 1 / 2)
    (htight : ∀ A ∈ ℒ, dotE E (cutVec E A) x = 1) :
    ∀ S ∈ ℒ, (laminarSubtree ℒ S).card ≤ (insideEdges E S).card + 1 := by
  classical
  intro S hS
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    let Ch := laminarChildren ℒ S
    have hsub_eq : laminarSubtree ℒ S = insert S (Ch.biUnion (laminarSubtree ℒ)) := by
      ext C
      simp only [laminarSubtree, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro ⟨hCℒ, hCS⟩
        by_cases hEq : C = S
        · exact Or.inl hEq
        · right
          obtain ⟨M, hMCh, hCM⟩ := exists_child_superset hCℒ
            (Finset.ssubset_iff_subset_ne.mpr ⟨hCS, hEq⟩)
          exact ⟨M, hMCh, hCℒ, hCM⟩
      · rintro (rfl | ⟨M, hMCh, hCℒ, hCM⟩)
        · exact ⟨hS, Finset.Subset.rfl⟩
        · exact ⟨hCℒ, hCM.trans (Finset.mem_filter.mp hMCh).2.1.subset⟩
    have hS_not_bi : S ∉ Ch.biUnion (laminarSubtree ℒ) := by
      rw [Finset.mem_biUnion]
      rintro ⟨M, hMCh, hSM⟩
      exact (Finset.mem_filter.mp hMCh).2.1.not_subset (Finset.mem_filter.mp hSM).2
    have hsub_disj : (Ch : Set (Finset V)).PairwiseDisjoint (laminarSubtree ℒ) := by
      intro C₁ h₁ C₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro D hD₁ hD₂
      have hDne : D.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        have h0 := htight ∅ (Finset.mem_filter.mp hD₁).1
        rw [cutVec_empty_dotE] at h0; norm_num at h0
      obtain ⟨v, hv⟩ := hDne
      exact Finset.disjoint_left.mp (laminarChildren_disjoint hlam h₁ h₂ hne)
        ((Finset.mem_filter.mp hD₁).2 hv) ((Finset.mem_filter.mp hD₂).2 hv)
    have hsub_card : (laminarSubtree ℒ S).card =
        1 + ∑ C ∈ Ch, (laminarSubtree ℒ C).card := by
      rw [hsub_eq, Finset.card_insert_of_notMem hS_not_bi, Finset.card_biUnion hsub_disj]
      omega
    let E_ch := Ch.biUnion (insideEdges E)
    let E_new := insideEdges E S \ E_ch
    have hE_ch_sub : E_ch ⊆ insideEdges E S := by
      intro e he
      obtain ⟨C, hCCh, heC⟩ := Finset.mem_biUnion.mp he
      obtain ⟨heE, hvC⟩ := mem_insideEdges_iff.mp heC
      exact mem_insideEdges_iff.mpr ⟨heE, fun v hv =>
        (Finset.mem_filter.mp hCCh).2.1.subset (hvC v hv)⟩
    have hE_ch_disj : (Ch : Set (Finset V)).PairwiseDisjoint (insideEdges E) := by
      intro C₁ h₁ C₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨_, hv₁⟩ := mem_insideEdges_iff.mp he₁
      obtain ⟨_, hv₂⟩ := mem_insideEdges_iff.mp he₂
      induction e using Sym2.ind with
      | _ u w =>
        exact Finset.disjoint_left.mp (laminarChildren_disjoint hlam h₁ h₂ hne)
          (hv₁ u (Sym2.mem_mk_left u w)) (hv₂ u (Sym2.mem_mk_left u w))
    have hE_in_card : (insideEdges E S).card =
        E_new.card + ∑ C ∈ Ch, (insideEdges E C).card := by
      have h1 : E_new ∪ E_ch = insideEdges E S := Finset.sdiff_union_of_subset hE_ch_sub
      rw [← h1, Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.card_biUnion hE_ch_disj]
    have hih_sum : ∑ C ∈ Ch, (laminarSubtree ℒ C).card ≤
        ∑ C ∈ Ch, ((insideEdges E C).card + 1) := by
      refine Finset.sum_le_sum fun C hC => ?_
      have hCℒ := (Finset.mem_filter.mp hC).1
      have hCS := (Finset.mem_filter.mp hC).2.1
      exact ih C.card (hn ▸ Finset.card_lt_card hCS) C hCℒ rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hih_sum
    suffices hnew : Ch.card ≤ E_new.card by omega
    by_cases hCh0 : Ch.card = 0
    · omega
    let v : E → ℝ := (∑ C ∈ Ch, cutVec E C) - cutVec E S
    have hv_ne : v ≠ 0 := by
      intro hv0
      let g : ℒ → ℝ := fun A =>
        if A.1 = S then -1 else if A.1 ∈ Ch then 1 else 0
      have hsum_g : ∑ A : ℒ, g A • cutVec E A.1 = 0 := by
        have hEq : ∑ A : ℒ, g A • cutVec E A.1 = v := by
          ext e
          simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : ∑ A : ℒ, g A * cutVec E A.1 e =
              ∑ A ∈ ℒ, (if A = S then -1 else if A ∈ Ch then 1 else 0) * cutVec E A e := by
            rw [← Finset.sum_coe_sort ℒ (fun A => (if A = S then -1 else if A ∈ Ch then 1 else 0) *
              cutVec E A e)]
          rw [h1]
          have h2 : ∑ A ∈ ℒ, (if A = S then -1 else if A ∈ Ch then 1 else 0) * cutVec E A e =
              -cutVec E S e + ∑ A ∈ Ch, cutVec E A e := by
            rw [← Finset.add_sum_erase ℒ _ hS]
            simp only [ite_true, neg_one_mul]
            congr 1
            have hCh_sub : Ch ⊆ ℒ.erase S := fun C hC =>
              Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hC).2.1.ne, (Finset.mem_filter.mp hC).1⟩
            rw [← Finset.sum_subset hCh_sub]
            · refine Finset.sum_congr rfl fun C hC => ?_
              have hne : C ≠ S := (Finset.mem_filter.mp hC).2.1.ne
              simp [hne, hC]
            · intro A hA hAnCh
              have hne : A ≠ S := (Finset.mem_erase.mp hA).1
              simp [hne, hAnCh]
          rw [h2]; ring
        rw [hEq]; exact hv0
      have h0 := (Fintype.linearIndependent_iff.mp hli) g hsum_g ⟨S, hS⟩
      simp [g] at h0
    have hv_cases : ∀ e : E,
        (e.1 ∈ E_new → 0 ≤ v e ∧ v e ≤ 2) ∧
        (e.1 ∉ E_new → v e ≤ 0) := by
      intro e
      obtain ⟨a, b, he_eq⟩ : ∃ a b : V, e.1 = s(a, b) := ⟨e.1.out.1, e.1.out.2, e.1.out_eq.symm⟩
      have hcut_val : ∀ A : Finset V, cutVec E A e =
          if (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) then 1 else 0 := by
        intro A
        by_cases hcov : EdgeCoversSet e.1 A
        · rw [cutVec_eq_one hcov]
          have h' : (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := edgeCoversSet_mk_iff.mp (he_eq ▸ hcov)
          simp [h']
        · rw [cutVec_eq_zero hcov]
          have h' : ¬ ((a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A)) := fun h =>
            hcov (he_eq.symm ▸ edgeCoversSet_mk_iff.mpr h)
          simp [h']
      have hsum_Ch_le2 : ∑ C ∈ Ch, cutVec E C e ≤ 2 := by
        let fa : Finset (Finset V) := Ch.filter (fun C => a ∈ C)
        let fb : Finset (Finset V) := Ch.filter (fun C => b ∈ C)
        have hfa_le : fa.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
          by_contra hne
          exact Finset.disjoint_left.mp
            (laminarChildren_disjoint hlam (Finset.mem_filter.mp h₁).1
              (Finset.mem_filter.mp h₂).1 hne)
            (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
        have hfb_le : fb.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
          by_contra hne
          exact Finset.disjoint_left.mp
            (laminarChildren_disjoint hlam (Finset.mem_filter.mp h₁).1
              (Finset.mem_filter.mp h₂).1 hne)
            (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
        have hsum_le : ∑ C ∈ Ch, cutVec E C e ≤ ((fa ∪ fb).card : ℝ) := by
          have hsub_u : fa ∪ fb ⊆ Ch := Finset.union_subset
            (Finset.filter_subset (fun C => a ∈ C) Ch) (Finset.filter_subset (fun C => b ∈ C) Ch)
          calc ∑ C ∈ Ch, cutVec E C e
              ≤ ∑ C ∈ fa ∪ fb, (1 : ℝ) := by
                rw [← Finset.sum_subset hsub_u]
                · refine Finset.sum_le_sum fun C _ => ?_
                  rw [hcut_val C]; split_ifs <;> norm_num
                · intro C hC hnot
                  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot
                  push Not at hnot
                  rw [hcut_val C]; simp [hnot.1 hC, hnot.2 hC]
            _ = ((fa ∪ fb).card : ℝ) := by simp
        have hcard2 : (fa ∪ fb).card ≤ 2 := (Finset.card_union_le fa fb).trans (by omega)
        exact hsum_le.trans (Nat.cast_le.mpr hcard2)
      have hv_apply : v e = (∑ C ∈ Ch, cutVec E C e) - cutVec E S e := by
        simp [v, Finset.sum_apply]
      constructor
      · intro he_new
        have he_in : e.1 ∈ insideEdges E S := (Finset.mem_sdiff.mp he_new).1
        have haS : a ∈ S := (mem_insideEdges_iff.mp he_in).2 a (he_eq ▸ Sym2.mem_mk_left a b)
        have hbS : b ∈ S := (mem_insideEdges_iff.mp he_in).2 b (he_eq ▸ Sym2.mem_mk_right a b)
        have hcutS : cutVec E S e = 0 := by rw [hcut_val S]; simp [haS, hbS]
        rw [hv_apply, hcutS, sub_zero]
        refine ⟨Finset.sum_nonneg fun C _ => ?_, hsum_Ch_le2⟩
        rw [hcut_val C]; split_ifs <;> norm_num
      · intro he_not_new
        by_cases he_in : e.1 ∈ insideEdges E S
        · have he_ch : e.1 ∈ E_ch := by
            by_contra hn; exact he_not_new (Finset.mem_sdiff.mpr ⟨he_in, hn⟩)
          obtain ⟨C₀, hC₀Ch, heC₀⟩ := Finset.mem_biUnion.mp he_ch
          have haC₀ : a ∈ C₀ := (mem_insideEdges_iff.mp heC₀).2 a (he_eq ▸ Sym2.mem_mk_left a b)
          have hbC₀ : b ∈ C₀ := (mem_insideEdges_iff.mp heC₀).2 b (he_eq ▸ Sym2.mem_mk_right a b)
          have hsum0 : ∑ C ∈ Ch, cutVec E C e = 0 := by
            refine Finset.sum_eq_zero fun C hC => ?_
            by_cases hEq : C = C₀
            · subst hEq; rw [hcut_val C]; simp [haC₀, hbC₀]
            · have hd := laminarChildren_disjoint hlam hC hC₀Ch hEq
              rw [hcut_val C]
              simp [Finset.disjoint_right.mp hd haC₀, Finset.disjoint_right.mp hd hbC₀]
          have hcutS_nn : 0 ≤ cutVec E S e := by rw [hcut_val S]; split_ifs <;> norm_num
          rw [hv_apply, hsum0]; linarith
        · have hnot_both : ¬ (a ∈ S ∧ b ∈ S) := by
            rintro ⟨haS, hbS⟩
            apply he_in
            refine mem_insideEdges_iff.mpr ⟨e.2, fun w hw => ?_⟩
            rw [he_eq, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact haS
            · exact hbS
          by_cases haS : a ∈ S
          · have hbS : b ∉ S := fun h => hnot_both ⟨haS, h⟩
            have hcutS : cutVec E S e = 1 := by rw [hcut_val S]; simp [haS, hbS]
            have hsum_le1 : ∑ C ∈ Ch, cutVec E C e ≤ 1 := by
              let fa : Finset (Finset V) := Ch.filter (fun C => a ∈ C)
              have hfa_le : fa.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (laminarChildren_disjoint hlam (Finset.mem_filter.mp h₁).1
                    (Finset.mem_filter.mp h₂).1 hne)
                  (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
              calc ∑ C ∈ Ch, cutVec E C e
                  ≤ ∑ C ∈ fa, (1 : ℝ) := by
                    rw [← Finset.sum_subset (Finset.filter_subset (fun C => a ∈ C) Ch)]
                    · refine Finset.sum_le_sum fun C _ => ?_
                      rw [hcut_val C]; split_ifs <;> norm_num
                    · intro C hC hnot
                      have haC : a ∉ C := fun h => hnot (Finset.mem_filter.mpr ⟨hC, h⟩)
                      have hbC : b ∉ C := fun h => hbS ((Finset.mem_filter.mp hC).2.1.subset h)
                      rw [hcut_val C]; simp [haC, hbC]
                _ = (fa.card : ℝ) := by simp
                _ ≤ 1 := by exact_mod_cast hfa_le
            rw [hv_apply, hcutS]; linarith
          · by_cases hbS : b ∈ S
            · have hcutS : cutVec E S e = 1 := by rw [hcut_val S]; simp [haS, hbS]
              have hsum_le1 : ∑ C ∈ Ch, cutVec E C e ≤ 1 := by
                let fb : Finset (Finset V) := Ch.filter (fun C => b ∈ C)
                have hfb_le : fb.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h₁ C₂ h₂ => by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (laminarChildren_disjoint hlam (Finset.mem_filter.mp h₁).1
                      (Finset.mem_filter.mp h₂).1 hne)
                    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
                calc ∑ C ∈ Ch, cutVec E C e
                    ≤ ∑ C ∈ fb, (1 : ℝ) := by
                      rw [← Finset.sum_subset (Finset.filter_subset (fun C => b ∈ C) Ch)]
                      · refine Finset.sum_le_sum fun C _ => ?_
                        rw [hcut_val C]; split_ifs <;> norm_num
                      · intro C hC hnot
                        have hbC : b ∉ C := fun h => hnot (Finset.mem_filter.mpr ⟨hC, h⟩)
                        have haC : a ∉ C := fun h => haS ((Finset.mem_filter.mp hC).2.1.subset h)
                        rw [hcut_val C]; simp [haC, hbC]
                  _ = (fb.card : ℝ) := by simp
                  _ ≤ 1 := by exact_mod_cast hfb_le
              rw [hv_apply, hcutS]; linarith
            · have hsum0 : ∑ C ∈ Ch, cutVec E C e = 0 := by
                refine Finset.sum_eq_zero fun C hC => ?_
                have haC : a ∉ C := fun h => haS ((Finset.mem_filter.mp hC).2.1.subset h)
                have hbC : b ∉ C := fun h => hbS ((Finset.mem_filter.mp hC).2.1.subset h)
                rw [hcut_val C]; simp [haC, hbC]
              have hcutS : cutVec E S e = 0 := by rw [hcut_val S]; simp [haS, hbS]
              rw [hv_apply, hsum0, hcutS]; norm_num
    have hdot_v : dotE E v x = (Ch.card : ℝ) - 1 := by
      have h1 : dotE E v x = (∑ C ∈ Ch, dotE E (cutVec E C) x) - dotE E (cutVec E S) x := by
        simp only [dotE_eq_sum, v, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_mul]
        congr 1; exact Finset.sum_comm
      rw [h1, htight S hS]
      have h2 : ∑ C ∈ Ch, dotE E (cutVec E C) x = ∑ _C ∈ Ch, (1 : ℝ) :=
        Finset.sum_congr rfl fun C hC => htight C (Finset.mem_filter.mp hC).1
      rw [h2]; simp
    let Enew_sub : Finset E := Finset.univ.filter (fun e => e.1 ∈ E_new)
    have hEnew_card : Enew_sub.card = E_new.card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
      · intro e he
        have heE : e ∈ E := (mem_insideEdges_iff.mp (Finset.mem_sdiff.mp he).1).1
        exact ⟨⟨e, heE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hsplit : dotE E v x =
        ∑ e ∈ Enew_sub, v e * x e + ∑ e ∈ Finset.univ \ Enew_sub, v e * x e := by
      rw [dotE_eq_sum, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
        (Finset.subset_univ _)]
    have hrest_le0 : ∑ e ∈ Finset.univ \ Enew_sub, v e * x e ≤ 0 := by
      refine Finset.sum_nonpos fun e he => ?_
      have hnot : e.1 ∉ E_new := fun h => (Finset.mem_sdiff.mp he).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact mul_nonpos_of_nonpos_of_nonneg ((hv_cases e).2 hnot) (le_of_lt (hx_pos e))
    have hnew_lt : ∀ e ∈ Enew_sub, v e * x e < 1 := by
      intro e he
      have he_new : e.1 ∈ E_new := (Finset.mem_filter.mp he).2
      have he_in : e.1 ∈ insideEdges E S := (Finset.mem_sdiff.mp he_new).1
      have hs_not_e : s ∉ e.1 := fun hs => hs_not S hS ((mem_insideEdges_iff.mp he_in).2 s hs)
      have hlt_half := hx_half e hs_not_e
      have hle2 := (hv_cases e).1 he_new
      nlinarith [hx_pos e]
    have hstrict : (Ch.card : ℝ) - 1 < (E_new.card : ℝ) := by
      by_cases hEnew_ne : Enew_sub.Nonempty
      · have hsum_lt : ∑ e ∈ Enew_sub, v e * x e < ∑ _e ∈ Enew_sub, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hEnew_ne hnew_lt
        have h1 : ∑ _e ∈ Enew_sub, (1 : ℝ) = (E_new.card : ℝ) := by simp [hEnew_card]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hEnew_ne
        have hCh_ge1 : (0 : ℝ) ≤ (Ch.card : ℝ) - 1 := by
          have : 1 ≤ Ch.card := by omega
          have : (1 : ℝ) ≤ (Ch.card : ℝ) := Nat.one_le_cast.mpr this
          linarith
        have hsum_all0 : ∑ e ∈ Finset.univ \ Enew_sub, v e * x e = 0 := by
          rw [hEnew_ne] at hsplit hrest_le0 ⊢
          rw [Finset.sum_empty, zero_add] at hsplit
          linarith
        have hv0 : v = 0 := by
          ext e
          have he_in : e ∈ Finset.univ \ Enew_sub := by simp [hEnew_ne]
          have hnonpos : ∀ e' ∈ Finset.univ \ Enew_sub, 0 ≤ -(v e' * x e') := by
            intro e' he'
            have hnot : e'.1 ∉ E_new := fun h => (Finset.mem_sdiff.mp he').2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have := mul_nonpos_of_nonpos_of_nonneg ((hv_cases e').2 hnot) (le_of_lt (hx_pos e'))
            linarith
          have hsum_neg0 : ∑ e' ∈ Finset.univ \ Enew_sub, -(v e' * x e') = 0 := by
            rw [Finset.sum_neg_distrib, hsum_all0, neg_zero]
          have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnonpos).mp hsum_neg0 e he_in
          have hmul0 : v e * x e = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt (hx_pos e))
        exact (hv_ne hv0).elim
    have hlt_nat : Ch.card - 1 < E_new.card := by
      have h1 : 1 ≤ Ch.card := by omega
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub h1, Nat.cast_one]
      exact hstrict
    omega

/-- Global token-counting bound for strictly fractional basic solutions. -/
private theorem token_counting_deg_bound {E : Finset (Sym2 V)}
    {s : V} {active : Bool} {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    (hs_not : ∀ A ∈ ℒ, s ∉ A)
    (hli : LinearIndependent ℝ (fun A : ℒ => cutVec E A.1))
    {x : E → ℝ} (hx_pos : ∀ e : E, 0 < x e)
    (hx_half : ∀ e : E, s ∉ e.1 → x e < 1 / 2)
    (hx_lt1 : ∀ e : E, x e < 1)
    (hx_inact : active = false → ∀ e : E, x e < 1 / 2)
    (htight : ∀ A ∈ ℒ, dotE E (cutVec E A) x = 1)
    (hrank : E.card ≤ ℒ.card + if active then 1 else 0) :
    (active = false → E = ∅) ∧ (active = true → edgeDeg E s ≤ 2) := by
  classical
  let M := laminarMaximal ℒ
  have hM_disj : (M : Set (Finset V)).PairwiseDisjoint (laminarSubtree ℒ) := by
    intro S₁ h₁ S₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    have hDne : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h0 := htight ∅ (Finset.mem_filter.mp hD₁).1
      rw [cutVec_empty_dotE] at h0; norm_num at h0
    obtain ⟨v, hv⟩ := hDne
    exact Finset.disjoint_left.mp (laminarMaximal_disjoint hlam h₁ h₂ hne)
      ((Finset.mem_filter.mp hD₁).2 hv) ((Finset.mem_filter.mp hD₂).2 hv)
  have hℒ_eq : ℒ = M.biUnion (laminarSubtree ℒ) := by
    ext C
    simp only [Finset.mem_biUnion, laminarSubtree, Finset.mem_filter]
    constructor
    · intro hC
      obtain ⟨S, hSM, hCS⟩ := exists_maximal_superset hC
      exact ⟨S, hSM, hC, hCS⟩
    · rintro ⟨_, _, hC, _⟩; exact hC
  have hℒ_card : ℒ.card = ∑ S ∈ M, (laminarSubtree ℒ S).card := by
    conv_lhs => rw [hℒ_eq]
    exact Finset.card_biUnion hM_disj
  let E_in := M.biUnion (insideEdges E)
  let E_out := E \ E_in
  have hE_in_sub : E_in ⊆ E := by
    intro e he
    obtain ⟨S, _, heS⟩ := Finset.mem_biUnion.mp he
    exact (mem_insideEdges_iff.mp heS).1
  have hE_in_disj : (M : Set (Finset V)).PairwiseDisjoint (insideEdges E) := by
    intro S₁ h₁ S₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, hv₁⟩ := mem_insideEdges_iff.mp he₁
    obtain ⟨_, hv₂⟩ := mem_insideEdges_iff.mp he₂
    induction e using Sym2.ind with
    | _ u w =>
      exact Finset.disjoint_left.mp (laminarMaximal_disjoint hlam h₁ h₂ hne)
        (hv₁ u (Sym2.mem_mk_left u w)) (hv₂ u (Sym2.mem_mk_left u w))
  have hE_card : E.card = E_in.card + E_out.card := by
    have hEq : E_in ∪ E_out = E := Finset.union_sdiff_of_subset hE_in_sub
    rw [← hEq, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hE_in_bound : ℒ.card ≤ E_in.card + M.card := by
    rw [hℒ_card, Finset.card_biUnion hE_in_disj]
    have h1 : ∑ S ∈ M, (laminarSubtree ℒ S).card ≤ ∑ S ∈ M, ((insideEdges E S).card + 1) :=
      Finset.sum_le_sum fun S hS =>
        laminar_subtree_edge_bound hlam hs_not hli hx_pos hx_half htight S
          (Finset.mem_filter.mp hS).1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  let cutSet (S : Finset V) : Finset (Sym2 V) := E.filter (fun e => EdgeCoversSet e S)
  have hstar_sub : E.filter (fun e => s ∈ e) ⊆ E_out := by
    intro e he
    obtain ⟨heE, hse⟩ := Finset.mem_filter.mp he
    refine Finset.mem_sdiff.mpr ⟨heE, fun he_in => ?_⟩
    obtain ⟨S, hSM, heS⟩ := Finset.mem_biUnion.mp he_in
    exact hs_not S (Finset.mem_filter.mp hSM).1 ((mem_insideEdges_iff.mp heS).2 s hse)
  have hcut_sub : ∀ S ∈ M, cutSet S ⊆ E_out := by
    intro S hSM e he
    obtain ⟨heE, hcov⟩ := Finset.mem_filter.mp he
    refine Finset.mem_sdiff.mpr ⟨heE, fun he_in => ?_⟩
    obtain ⟨S', hS'M, heS'⟩ := Finset.mem_biUnion.mp he_in
    obtain ⟨u, w, rfl, huS, hwS⟩ := edgeCoversSet_iff.mp hcov
    have huS' : u ∈ S' := (mem_insideEdges_iff.mp heS').2 u (Sym2.mem_mk_left u w)
    have hwS' : w ∈ S' := (mem_insideEdges_iff.mp heS').2 w (Sym2.mem_mk_right u w)
    by_cases hEq : S = S'
    · subst hEq; exact hwS hwS'
    · exact Finset.disjoint_left.mp (laminarMaximal_disjoint hlam hSM hS'M hEq) huS huS'
  have hdouble : edgeDeg E s + ∑ S ∈ M, (cutSet S).card ≤ 2 * E_out.card := by
    have h1 : edgeDeg E s = ∑ e ∈ E_out, if s ∈ e then 1 else 0 := by
      rw [edgeDeg_eq_card, ← Finset.card_filter]
      congr 1; ext e; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hstar_sub (Finset.mem_filter.mpr h), h.2⟩,
        fun h => ⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩⟩
    have h2 : ∑ S ∈ M, (cutSet S).card =
        ∑ e ∈ E_out, ∑ S ∈ M, if EdgeCoversSet e S then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hSM => ?_
      rw [← Finset.card_filter]
      congr 1; ext e; simp only [cutSet, Finset.mem_filter]
      exact ⟨fun h => ⟨hcut_sub S hSM (Finset.mem_filter.mpr h), h.2⟩,
        fun h => ⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩⟩
    rw [h1, h2, ← Finset.sum_add_distrib]
    calc ∑ e ∈ E_out, ((if s ∈ e then 1 else 0) + ∑ S ∈ M, if EdgeCoversSet e S then 1 else 0)
        ≤ ∑ _e ∈ E_out, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          obtain ⟨a, b, he_eq⟩ : ∃ a b : V, e = s(a, b) := ⟨e.out.1, e.out.2, e.out_eq.symm⟩
          have hpoint : ∀ w : V, (if s = w then 1 else 0) +
              (M.filter (fun S => w ∈ S)).card ≤ 1 := by
            intro w
            by_cases hsw : s = w
            · subst hsw
              have hemp : M.filter (fun S => s ∈ S) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro S hSM; exact hs_not S (Finset.mem_filter.mp hSM).1
              simp [hemp]
            · simp only [hsw, ↓reduceIte, zero_add]
              exact Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ => by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (laminarMaximal_disjoint hlam (Finset.mem_filter.mp h₁).1
                    (Finset.mem_filter.mp h₂).1 hne)
                  (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
          have hse_le : (if s ∈ e then 1 else 0) ≤
              (if s = a then 1 else 0) + (if s = b then 1 else 0) := by
            by_cases hsa : s = a <;> by_cases hsb : s = b <;> simp [he_eq, Sym2.mem_iff, hsa, hsb]
          have hM_le : (∑ S ∈ M, if EdgeCoversSet e S then 1 else 0) ≤
              (M.filter (fun S => a ∈ S)).card + (M.filter (fun S => b ∈ S)).card := by
            rw [← Finset.card_filter, ← Finset.card_union_add_card_inter]
            have hsub : M.filter (fun S => EdgeCoversSet e S) ⊆
                M.filter (fun S => a ∈ S) ∪ M.filter (fun S => b ∈ S) := by
              intro S hS
              obtain ⟨hSM, hcov⟩ := Finset.mem_filter.mp hS
              rw [he_eq, edgeCoversSet_mk_iff] at hcov
              rcases hcov with ⟨ha, _⟩ | ⟨hb, _⟩
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSM, ha⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSM, hb⟩)
            exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
          have ha1 := hpoint a
          have hb1 := hpoint b
          omega
      _ = 2 * E_out.card := by simp [mul_comm]
  have hcut_ge : ∀ S ∈ M, ∀ c_ub : ℝ, (∀ e : E, x e < c_ub) →
      1 < c_ub * ((cutSet S).card : ℝ) := by
    intro S hSM c_ub hub
    have h1 := htight S (Finset.mem_filter.mp hSM).1
    let Csub : Finset E := Finset.univ.filter (fun e => EdgeCoversSet e.1 S)
    have hCsub_card : Csub.card = (cutSet S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
      · intro e he
        obtain ⟨heE, hcov⟩ := Finset.mem_filter.mp he
        exact ⟨⟨e, heE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩, rfl⟩
    have hsum_eq : dotE E (cutVec E S) x = ∑ e ∈ Csub, x e := by
      rw [dotE_eq_sum, ← Finset.sum_subset (Finset.subset_univ Csub)]
      · refine Finset.sum_congr rfl fun e he => by
          rw [cutVec_eq_one (Finset.mem_filter.mp he).2, one_mul]
      · intro e _ hnot
        have hncov : ¬ EdgeCoversSet e.1 S := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [cutVec_eq_zero hncov, zero_mul]
    have hCsub_ne : Csub.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_eq; linarith
    have hlt : ∑ e ∈ Csub, x e < ∑ _e ∈ Csub, c_ub :=
      Finset.sum_lt_sum_of_nonempty hCsub_ne (fun e _ => hub e)
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    rw [← hCsub_card]; linarith
  constructor
  · intro hact
    have hcut_ge3 : ∀ S ∈ M, 3 ≤ (cutSet S).card := by
      intro S hSM
      have hgt := hcut_ge S hSM (1 / 2) (hx_inact hact)
      have hgt2 : (2 : ℝ) < ((cutSet S).card : ℝ) := by linarith
      have hgt2_nat : 2 < (cutSet S).card := by exact_mod_cast hgt2
      omega
    have hsum3 : 3 * M.card ≤ ∑ S ∈ M, (cutSet S).card := by
      calc 3 * M.card = ∑ _S ∈ M, 3 := by simp [mul_comm]
        _ ≤ ∑ S ∈ M, (cutSet S).card := Finset.sum_le_sum hcut_ge3
    simp only [hact, Bool.false_eq_true, ↓reduceIte, add_zero] at hrank
    have hM0 : M.card = 0 := by omega
    have hM_emp : M = ∅ := Finset.card_eq_zero.mp hM0
    have hℒ0 : ℒ.card = 0 := by rw [hℒ_card, hM_emp, Finset.sum_empty]
    exact Finset.card_eq_zero.mp (by omega)
  · intro hact
    have hcut_ge2 : ∀ S ∈ M, 2 ≤ (cutSet S).card := by
      intro S hSM
      have hgt := hcut_ge S hSM 1 hx_lt1
      have hgt1 : (1 : ℝ) < ((cutSet S).card : ℝ) := by linarith
      have hgt1_nat : 1 < (cutSet S).card := by exact_mod_cast hgt1
      omega
    have hsum2 : 2 * M.card ≤ ∑ S ∈ M, (cutSet S).card := by
      calc 2 * M.card = ∑ _S ∈ M, 2 := by simp [mul_comm]
        _ ≤ ∑ S ∈ M, (cutSet S).card := Finset.sum_le_sum hcut_ge2
    simp only [hact, ↓reduceIte] at hrank
    omega

end TokenCounting

section IterativeRounding

variable {V : Type*} [DecidableEq V]

private theorem sum_erase_split {E : Finset (Sym2 V)} (e₀ : E) (x : E → ℝ) (f : Sym2 V → ℝ) :
    f e₀.1 * x e₀ + ∑ e : E.erase e₀.1, f e.1 * x ⟨e.1, (Finset.mem_erase.mp e.2).2⟩ =
      ∑ e : E, f e.1 * x e := by
  have h1 := Finset.add_sum_erase Finset.univ (fun e : E => f e.1 * x e) (Finset.mem_univ e₀)
  rw [← h1]; congr 1
  refine Finset.sum_bij (fun e _ => (⟨e.1, (Finset.mem_erase.mp e.2).2⟩ : E)) ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h),
      Finset.mem_univ _⟩
  · intro e₁ _ e₂ _ hEq; exact Subtype.ext (by simpa using congrArg Subtype.val hEq)
  · intro e he
    have hne : e.1 ≠ e₀.1 := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
    exact ⟨⟨e.1, Finset.mem_erase.mpr ⟨hne, e.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro _ _; rfl

private theorem cutVec_sum_erase {E : Finset (Sym2 V)} (e₀ : E) (x : E → ℝ) (A : Finset V) :
    cutVec E A e₀ * x e₀ +
      ∑ e : E.erase e₀.1, cutVec (E.erase e₀.1) A e * x ⟨e.1, (Finset.mem_erase.mp e.2).2⟩ =
      ∑ e : E, cutVec E A e * x e := by
  classical
  have hsp := sum_erase_split e₀ x (fun e => if EdgeCoversSet e A then 1 else 0)
  have h1 : cutVec E A e₀ = if EdgeCoversSet e₀.1 A then 1 else 0 := by
    by_cases h : EdgeCoversSet e₀.1 A
    · rw [cutVec_eq_one h]; simp [h]
    · rw [cutVec_eq_zero h]; simp [h]
  have h2 : ∀ e : E.erase e₀.1,
      cutVec (E.erase e₀.1) A e = if EdgeCoversSet e.1 A then 1 else 0 := by
    intro e
    by_cases h : EdgeCoversSet e.1 A
    · rw [cutVec_eq_one h]; simp [h]
    · rw [cutVec_eq_zero h]; simp [h]
  have h3 : ∀ e : E, cutVec E A e = if EdgeCoversSet e.1 A then 1 else 0 := by
    intro e
    by_cases h : EdgeCoversSet e.1 A
    · rw [cutVec_eq_one h]; simp [h]
    · rw [cutVec_eq_zero h]; simp [h]
  simpa [h1, h2, h3] using hsp

private theorem starVec_sum_erase {E : Finset (Sym2 V)} (e₀ : E) (x : E → ℝ) (s : V) :
    starVec E s e₀ * x e₀ +
      ∑ e : E.erase e₀.1, starVec (E.erase e₀.1) s e * x ⟨e.1, (Finset.mem_erase.mp e.2).2⟩ =
      ∑ e : E, starVec E s e * x e := by
  classical
  have hsp := sum_erase_split e₀ x (fun e => if s ∈ e then 1 else 0)
  have h1 : starVec E s e₀ = if s ∈ e₀.1 then 1 else 0 := by
    by_cases h : s ∈ e₀.1
    · rw [starVec_eq_one h]; simp [h]
    · rw [starVec_eq_zero h]; simp [h]
  have h2 : ∀ e : E.erase e₀.1, starVec (E.erase e₀.1) s e = if s ∈ e.1 then 1 else 0 := by
    intro e
    by_cases h : s ∈ e.1
    · rw [starVec_eq_one h]; simp [h]
    · rw [starVec_eq_zero h]; simp [h]
  have h3 : ∀ e : E, starVec E s e = if s ∈ e.1 then 1 else 0 := by
    intro e
    by_cases h : s ∈ e.1
    · rw [starVec_eq_one h]; simp [h]
    · rw [starVec_eq_zero h]; simp [h]
  simpa [h1, h2, h3] using hsp

variable [Fintype V]

private theorem residual_uncovered_props {ℱ : Set (Finset V)} (hunc : IsUncrossable ℱ)
    (hsym : IsSymmetric ℱ) (hempty : (∅ : Finset V) ∉ ℱ) (e₀ : Sym2 V) :
    let ℱ' : Set (Finset V) := {A ∈ ℱ | ¬ EdgeCoversSet e₀ A}
    IsUncrossable ℱ' ∧ IsSymmetric ℱ' ∧ (∅ : Finset V) ∉ ℱ' := by
  intro ℱ'
  refine ⟨?_, ?_, fun h => hempty h.1⟩
  · rw [isUncrossable_iff]
    intro A B hA hB
    have hsame : ∀ {X : Finset V}, ¬ EdgeCoversSet e₀ X →
        ∀ a b : V, e₀ = s(a, b) → (a ∈ X ↔ b ∈ X) := by
      intro X hnc a b heq
      constructor
      · intro ha; by_contra hb; exact hnc (edgeCoversSet_iff.mpr ⟨a, b, heq, ha, hb⟩)
      · intro hb; by_contra ha
        exact hnc (edgeCoversSet_iff.mpr ⟨b, a, heq.trans Sym2.eq_swap, hb, ha⟩)
    have hnotcov_comb : ∀ {Y : Finset V},
        (∀ a b, e₀ = s(a, b) → (a ∈ Y ↔ b ∈ Y)) → ¬ EdgeCoversSet e₀ Y := by
      intro Y hiff hcov
      obtain ⟨a, b, heq, ha, hb⟩ := edgeCoversSet_iff.mp hcov
      exact hb ((hiff a b heq).mp ha)
    rcases (isUncrossable_iff.mp hunc) hA.1 hB.1 with ⟨hI, hU⟩ | ⟨hD1, hD2⟩
    · left
      refine ⟨⟨hI, hnotcov_comb fun a b heq => by
        simp [hsame hA.2 a b heq, hsame hB.2 a b heq]⟩,
        ⟨hU, hnotcov_comb fun a b heq => by
          simp [hsame hA.2 a b heq, hsame hB.2 a b heq]⟩⟩
    · right
      refine ⟨⟨hD1, hnotcov_comb fun a b heq => by
        simp [hsame hA.2 a b heq, hsame hB.2 a b heq]⟩,
        ⟨hD2, hnotcov_comb fun a b heq => by
          simp [hsame hA.2 a b heq, hsame hB.2 a b heq]⟩⟩
  · rw [isSymmetric_iff]
    intro A hA
    exact ⟨(isSymmetric_iff.mp hsym) hA.1, fun h => hA.2 (edgeCoversSet_compl_iff.mp h)⟩

private theorem iterative_rounding_aux {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) (s : V) :
    ∀ (m : ℕ) (E : Finset (Sym2 V)) (active : Bool) (b : ℕ) (ℱ : Set (Finset V)),
      2 * E.card + (if active then 1 else 0) = m →
      IsUncrossable ℱ → IsSymmetric ℱ → (∅ : Finset V) ∉ ℱ →
      ∀ x ∈ LPFeas ℱ E s active b,
        ∃ F : Finset (Sym2 V), F ⊆ E ∧ CoversFamily ℱ F ∧
          edgeSetCost c F ≤ 2 * lpObj c E x ∧
          (active = true → edgeDeg F s ≤ b + 2) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E active b ℱ hm hunc hsym hempty x hx
    obtain ⟨xstar, hxstar_feas, hxstar_opt, hxstar_span⟩ :=
      exists_basic_optimal c ℱ E s active b ⟨x, hx⟩
    have hopt_le : lpObj c E xstar ≤ lpObj c E x := hxstar_opt x hx
    obtain ⟨hx_box, hx_cut, hx_deg⟩ := mem_lpFeas_iff.mp hx
    obtain ⟨hxs_box, hxs_cut, hxs_deg⟩ := mem_lpFeas_iff.mp hxstar_feas
    by_cases hE0 : E = ∅
    · refine ⟨∅, Finset.empty_subset E, ?_, ?_, ?_⟩
      · rw [coversFamily_iff]
        intro A hA
        have h1 := hxs_cut A hA
        have h0 : ∑ e : E, cutVec E A e * xstar e = 0 := by subst hE0; simp
        linarith
      · rw [edgeSetCost_empty, lpObj_eq_sum]
        have hnn : 0 ≤ ∑ e : E, c e.1 * x e :=
          Finset.sum_nonneg fun e _ => mul_nonneg (hc e.1) (hx_box e).1
        linarith
      · intro _; rw [edgeDeg_eq_card]; simp
    by_cases hzero : ∃ e₀ : E, xstar e₀ = 0
    · obtain ⟨e₀, he₀0⟩ := hzero
      let E' := E.erase e₀.1
      have hE'_card : E'.card + 1 = E.card := Finset.card_erase_add_one e₀.2
      let x' : E' → ℝ := fun e => xstar ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      have hx'_feas : x' ∈ LPFeas ℱ E' s active b := by
        rw [mem_lpFeas_iff]
        refine ⟨fun e => hxs_box _, fun A hA => ?_, fun hact => ?_⟩
        · have hsp := cutVec_sum_erase e₀ xstar A
          have hge := hxs_cut A hA
          rw [he₀0, mul_zero, zero_add] at hsp; linarith
        · have hsp := starVec_sum_erase e₀ xstar s
          have hle := hxs_deg hact
          rw [he₀0, mul_zero, zero_add] at hsp; linarith
      obtain ⟨F, hFE', hFcov, hFcost, hFdeg⟩ := ih (2 * E'.card + if active then 1 else 0)
        (by omega) E' active b ℱ rfl hunc hsym hempty x' hx'_feas
      have hobj_eq : lpObj c E' x' = lpObj c E xstar := by
        rw [lpObj_eq_sum, lpObj_eq_sum]
        have hsp := sum_erase_split e₀ xstar c
        rw [he₀0, mul_zero, zero_add] at hsp; exact hsp
      exact ⟨F, hFE'.trans (Finset.erase_subset _ _), hFcov, by linarith, hFdeg⟩
    push Not at hzero
    by_cases hone : active = true ∧ ∃ e₀ : E, s ∈ e₀.1 ∧ xstar e₀ = 1
    · obtain ⟨hact, e₀, hse₀, he₀1⟩ := hone
      have hb_pos : 1 ≤ b := by
        have hle := hxs_deg hact
        have hge : starVec E s e₀ * xstar e₀ ≤ ∑ e : E, starVec E s e * xstar e :=
          Finset.single_le_sum (fun e _ => mul_nonneg (by
            by_cases hs : s ∈ e.1
            · rw [starVec_eq_one hs]; norm_num
            · rw [starVec_eq_zero hs]) (hxs_box e).1) (Finset.mem_univ e₀)
        have h1 : starVec E s e₀ * xstar e₀ = 1 := by rw [starVec_eq_one hse₀, he₀1, mul_one]
        have hbr : (1 : ℝ) ≤ (b : ℝ) := by linarith
        exact_mod_cast hbr
      let E' := E.erase e₀.1
      have hE'_card : E'.card + 1 = E.card := Finset.card_erase_add_one e₀.2
      let ℱ' : Set (Finset V) := {A ∈ ℱ | ¬ EdgeCoversSet e₀.1 A}
      obtain ⟨hunc', hsym', hemp'⟩ := residual_uncovered_props hunc hsym hempty e₀.1
      let x' : E' → ℝ := fun e => xstar ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      have hx'_feas : x' ∈ LPFeas ℱ' E' s true (b - 1) := by
        rw [mem_lpFeas_iff]
        refine ⟨fun e => hxs_box _, fun A hA => ?_, fun _ => ?_⟩
        · have hsp := cutVec_sum_erase e₀ xstar A
          rw [cutVec_eq_zero hA.2, zero_mul, zero_add] at hsp
          have hge := hxs_cut A hA.1; linarith
        · have hsp := starVec_sum_erase e₀ xstar s
          rw [starVec_eq_one hse₀, he₀1, mul_one] at hsp
          have hle := hxs_deg hact
          rw [Nat.cast_sub hb_pos, Nat.cast_one]; linarith
      obtain ⟨F', hF'E', hF'cov, hF'cost, hF'deg⟩ := ih (2 * E'.card + 1) (by omega)
        E' true (b - 1) ℱ' rfl hunc' hsym' hemp' x' hx'_feas
      have he₀_notF' : e₀.1 ∉ F' := fun h => (Finset.mem_erase.mp (hF'E' h)).1 rfl
      refine ⟨insert e₀.1 F', Finset.insert_subset_iff.mpr
        ⟨e₀.2, hF'E'.trans (Finset.erase_subset _ _)⟩, ?_, ?_, ?_⟩
      · rw [coversFamily_iff]
        intro A hA
        by_cases hcov : EdgeCoversSet e₀.1 A
        · exact edgeSetCoversSet_iff.mpr ⟨e₀.1, Finset.mem_insert_self _ _, hcov⟩
        · obtain ⟨e, heF', hce⟩ := edgeSetCoversSet_iff.mp
            ((coversFamily_iff.mp hF'cov) A ⟨hA, hcov⟩)
          exact edgeSetCoversSet_iff.mpr ⟨e, Finset.mem_insert_of_mem heF', hce⟩
      · have hobj_sp := sum_erase_split e₀ xstar c
        have hcost_ins : edgeSetCost c (insert e₀.1 F') = c e₀.1 + edgeSetCost c F' := by
          rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, Finset.sum_insert he₀_notF']
        have hce0 : 0 ≤ c e₀.1 := hc e₀.1
        rw [lpObj_eq_sum] at hF'cost
        dsimp only [x'] at hF'cost
        rw [lpObj_eq_sum, lpObj_eq_sum] at hopt_le
        rw [lpObj_eq_sum, hcost_ins]
        rw [he₀1, mul_one] at hobj_sp
        linarith
      · intro _
        have hdeg_ins : edgeDeg (insert e₀.1 F') s = edgeDeg F' s + 1 := by
          rw [edgeDeg_eq_card, edgeDeg_eq_card, Finset.filter_insert]
          simp only [hse₀, ↓reduceIte,
            Finset.card_insert_of_notMem (fun h => he₀_notF' (Finset.mem_filter.mp h).1)]
        have h1 := hF'deg rfl
        omega
    by_cases hhalf : ∃ e₀ : E, (active = false ∨ s ∉ e₀.1) ∧ 1 / 2 ≤ xstar e₀
    · obtain ⟨e₀, hcond, he₀_ge⟩ := hhalf
      let E' := E.erase e₀.1
      have hE'_card : E'.card + 1 = E.card := Finset.card_erase_add_one e₀.2
      let ℱ' : Set (Finset V) := {A ∈ ℱ | ¬ EdgeCoversSet e₀.1 A}
      obtain ⟨hunc', hsym', hemp'⟩ := residual_uncovered_props hunc hsym hempty e₀.1
      let x' : E' → ℝ := fun e => xstar ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      have hx'_feas : x' ∈ LPFeas ℱ' E' s active b := by
        rw [mem_lpFeas_iff]
        refine ⟨fun e => hxs_box _, fun A hA => ?_, fun hact => ?_⟩
        · have hsp := cutVec_sum_erase e₀ xstar A
          rw [cutVec_eq_zero hA.2, zero_mul, zero_add] at hsp
          have hge := hxs_cut A hA.1; linarith
        · have hsp := starVec_sum_erase e₀ xstar s
          have hnn : 0 ≤ starVec E s e₀ * xstar e₀ := by
            refine mul_nonneg ?_ (hxs_box e₀).1
            by_cases hs : s ∈ e₀.1
            · rw [starVec_eq_one hs]; norm_num
            · rw [starVec_eq_zero hs]
          have hle := hxs_deg hact; linarith
      obtain ⟨F', hF'E', hF'cov, hF'cost, hF'deg⟩ :=
        ih (2 * E'.card + if active then 1 else 0) (by omega)
          E' active b ℱ' rfl hunc' hsym' hemp' x' hx'_feas
      have he₀_notF' : e₀.1 ∉ F' := fun h => (Finset.mem_erase.mp (hF'E' h)).1 rfl
      refine ⟨insert e₀.1 F', Finset.insert_subset_iff.mpr
        ⟨e₀.2, hF'E'.trans (Finset.erase_subset _ _)⟩, ?_, ?_, ?_⟩
      · rw [coversFamily_iff]
        intro A hA
        by_cases hcov : EdgeCoversSet e₀.1 A
        · exact edgeSetCoversSet_iff.mpr ⟨e₀.1, Finset.mem_insert_self _ _, hcov⟩
        · obtain ⟨e, heF', hce⟩ := edgeSetCoversSet_iff.mp
            ((coversFamily_iff.mp hF'cov) A ⟨hA, hcov⟩)
          exact edgeSetCoversSet_iff.mpr ⟨e, Finset.mem_insert_of_mem heF', hce⟩
      · have hobj_sp := sum_erase_split e₀ xstar c
        have hcost_ins : edgeSetCost c (insert e₀.1 F') = c e₀.1 + edgeSetCost c F' := by
          rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, Finset.sum_insert he₀_notF']
        have hce0 : 0 ≤ c e₀.1 := hc e₀.1
        rw [lpObj_eq_sum] at hF'cost
        dsimp only [x'] at hF'cost
        rw [lpObj_eq_sum, lpObj_eq_sum] at hopt_le
        rw [lpObj_eq_sum, hcost_ins]
        nlinarith
      · intro hact
        have hsne₀ : s ∉ e₀.1 := hcond.resolve_left (by simp [hact])
        have hdeg_ins : edgeDeg (insert e₀.1 F') s = edgeDeg F' s := by
          rw [edgeDeg_eq_card, edgeDeg_eq_card, Finset.filter_insert]
          simp [hsne₀]
        rw [hdeg_ins]; exact hF'deg hact
    push Not at hhalf
    have hx_pos : ∀ e : E, 0 < xstar e := fun e =>
      lt_of_le_of_ne (hxs_box e).1 (Ne.symm (hzero e))
    have hx_half : ∀ e : E, s ∉ e.1 → xstar e < 1 / 2 := fun e hs => hhalf e (Or.inr hs)
    have hx_inact : active = false → ∀ e : E, xstar e < 1 / 2 := fun hf e => hhalf e (Or.inl hf)
    have hx_lt1 : ∀ e : E, xstar e < 1 := by
      intro e
      by_cases hact : active = true
      · by_cases hse : s ∈ e.1
        · exact lt_of_le_of_ne (hxs_box e).2 (fun h1 => hone ⟨hact, e, hse, h1⟩)
        · linarith [hx_half e hse]
      · have hf : active = false := by cases active <;> simp_all
        linarith [hx_inact hf e]
    obtain ⟨ℒ, hℒ_lam, hℒ_props, hℒ_li, hℒ_span⟩ :=
      exists_laminar_tight_basis hunc hsym hxstar_feas hx_pos
    have hrank : E.card ≤ ℒ.card + if active then 1 else 0 := by
      let S_gen : Finset (E → ℝ) :=
        ℒ.image (cutVec E) ∪ (if active then {starVec E s} else ∅)
      have htight_in_span : tightVecs ℱ E s active b xstar ⊆
          (Submodule.span ℝ (S_gen : Set (E → ℝ)) : Set (E → ℝ)) := by
        intro v hv
        rcases mem_tightVecs_iff.mp hv with ⟨e, h01, rfl⟩ | ⟨A, hAF, hAtight, rfl⟩ | ⟨hact, _, rfl⟩
        · rcases h01 with h0 | h1
          · exact (hzero e h0).elim
          · exact (ne_of_lt (hx_lt1 e) h1).elim
        · have hmem := hℒ_span A hAF hAtight
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨B, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ B.2))
        · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
          simp [hact]
      have hspan_top : Submodule.span ℝ (S_gen : Set (E → ℝ)) = ⊤ :=
        top_unique (hxstar_span ▸ Submodule.span_le.mpr htight_in_span)
      have hcard_le : Fintype.card E ≤ S_gen.card := by
        have h1 : Fintype.card E = Module.finrank ℝ (E → ℝ) := by simp
        rw [h1, ← finrank_top ℝ (E → ℝ), ← hspan_top]
        simpa using finrank_span_le_card (S_gen : Set (E → ℝ))
      have hS_gen_card : S_gen.card ≤ ℒ.card + if active then 1 else 0 := by
        refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
        cases active <;> simp
      simpa using hcard_le.trans hS_gen_card
    obtain ⟨h_inact_emp, h_act_deg⟩ :=
      token_counting_deg_bound hℒ_lam (fun A hA => (hℒ_props A hA).2.1) hℒ_li
        hx_pos hx_half hx_lt1 hx_inact (fun A hA => (hℒ_props A hA).2.2) hrank
    cases active with
    | false => exact (hE0 (h_inact_emp rfl)).elim
    | true =>
      have hdeg2 : edgeDeg E s ≤ 2 := h_act_deg rfl
      have hxstar_drop : xstar ∈ LPFeas ℱ E s false b :=
        mem_lpFeas_iff.mpr ⟨hxs_box, hxs_cut, by simp⟩
      simp only [↓reduceIte] at hm
      obtain ⟨F, hFE, hFcov, hFcost, _⟩ :=
        ih (2 * E.card + 0) (by omega) E false b ℱ rfl hunc hsym hempty xstar hxstar_drop
      refine ⟨F, hFE, hFcov, by linarith, fun _ => ?_⟩
      have hdeg_le : edgeDeg F s ≤ edgeDeg E s := by
        rw [edgeDeg_eq_card, edgeDeg_eq_card]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hFE)
      omega

/-- **Unconditional `(2, +2)` degree-bounded proper set-family edge-cover theorem**:
given a finite graph `(G, c)` with `c ≥ 0`, a proper set family `ℱ` with `∅ ∉ ℱ`, a distinguished
vertex `s`, and a degree bound `d_s`, whenever a feasible `ℱ`-cover of `G` with `edgeDeg J s ≤ d_s`
exists, there exists a feasible `ℱ`-cover `J'` of `G` with `edgeDeg J' s ≤ d_s + 2` (and hence
`≤ d_s + 3`) whose cost is at most `2 * edgeSetCost c J_opt` for every feasible `ℱ`-cover `J_opt`
satisfying `edgeDeg J_opt s ≤ d_s`. -/
theorem exists_degreeBounded_proper_cover {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {ℱ : Set (Finset V)} (hℱ : IsProper ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    (s : V) (d_s : ℕ)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover G ℱ J ∧ edgeDeg J s ≤ d_s) :
    ∃ J' : Finset (Sym2 V),
      IsFeasibleCover G ℱ J' ∧
      edgeDeg J' s ≤ d_s + 2 ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover G ℱ J_opt → edgeDeg J_opt s ≤ d_s →
        edgeSetCost c J' ≤ 2 * edgeSetCost c J_opt := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset
  have hchar_feas : ∀ J : Finset (Sym2 V), IsFeasibleCover G ℱ J → edgeDeg J s ≤ d_s →
      (fun e : E => if e.1 ∈ J then (1 : ℝ) else 0) ∈ LPFeas ℱ E s true d_s ∧
      lpObj c E (fun e : E => if e.1 ∈ J then (1 : ℝ) else 0) = edgeSetCost c J := by
    intro J hJ hdeg
    obtain ⟨hJG, hJcov⟩ := isFeasibleCover_iff.mp hJ
    have hJE : J ⊆ E := fun e he => SimpleGraph.mem_edgeFinset.mpr (hJG e he)
    constructor
    · rw [mem_lpFeas_iff]
      refine ⟨fun e => by split_ifs <;> norm_num, fun A hA => ?_, fun _ => ?_⟩
      · obtain ⟨e₀, he₀J, he₀cov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hJcov) A hA)
        let e₀E : E := ⟨e₀, hJE he₀J⟩
        have h1 : (1 : ℝ) ≤ cutVec E A e₀E * (if e₀E.1 ∈ J then (1 : ℝ) else 0) := by
          rw [cutVec_eq_one he₀cov]; simp [e₀E, he₀J]
        refine h1.trans (Finset.single_le_sum
          (f := fun e : E => cutVec E A e * if e.1 ∈ J then (1 : ℝ) else 0)
          (fun e _ => ?_) (Finset.mem_univ e₀E))
        by_cases hcov : EdgeCoversSet e.1 A
        · rw [cutVec_eq_one hcov]; split_ifs <;> norm_num
        · rw [cutVec_eq_zero hcov, zero_mul]
      · have hEq : ∑ e : E, starVec E s e * (if e.1 ∈ J then (1 : ℝ) else 0) =
            ((J.filter (fun e => s ∈ e)).card : ℝ) := by
          have h1 : ∑ e : E, starVec E s e * (if e.1 ∈ J then (1 : ℝ) else 0) =
              ∑ e ∈ E, if (s ∈ e ∧ e ∈ J) then (1 : ℝ) else 0 := by
            rw [← Finset.sum_coe_sort E (fun e => if (s ∈ e ∧ e ∈ J) then (1 : ℝ) else 0)]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h1 : s ∈ e.1
            · rw [starVec_eq_one h1]; by_cases h2 : e.1 ∈ J <;> simp [h1, h2]
            · rw [starVec_eq_zero h1]; simp [h1]
          rw [h1, Finset.sum_boole]
          congr 2
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨hJE h2, h1, h2⟩⟩
        rw [hEq, ← edgeDeg_eq_card]
        exact_mod_cast hdeg
    · rw [lpObj_eq_sum, edgeSetCost_eq_sum]
      have h1 : ∑ e : E, c e.1 * (if e.1 ∈ J then (1 : ℝ) else 0) =
          ∑ e ∈ E, if e ∈ J then c e else 0 := by
        rw [← Finset.sum_coe_sort E (fun e => if e ∈ J then c e else 0)]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      rw [h1, ← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hJE h, h⟩⟩
  obtain ⟨J₀, hJ₀_feas, hJ₀_deg⟩ := hfeas
  have hLP_ne : (LPFeas ℱ E s true d_s).Nonempty :=
    ⟨_, (hchar_feas J₀ hJ₀_feas hJ₀_deg).1⟩
  obtain ⟨x_opt, hx_opt_feas, hx_opt_min, _⟩ :=
    exists_basic_optimal c ℱ E s true d_s hLP_ne
  obtain ⟨J', hJ'E, hJ'cov, hJ'cost, hJ'deg⟩ :=
    iterative_rounding_aux hc s (2 * E.card + 1) E true d_s ℱ rfl
      (isProper_isUncrossable hℱ) hℱ.isSymmetric hempty x_opt hx_opt_feas
  refine ⟨J', isFeasibleCover_iff.mpr ⟨fun e he => SimpleGraph.mem_edgeFinset.mp (hJ'E he), hJ'cov⟩,
    hJ'deg rfl, fun J_opt hJ_opt hdeg_opt => ?_⟩
  obtain ⟨hLP_opt, hObj_opt⟩ := hchar_feas J_opt hJ_opt hdeg_opt
  have hle := hx_opt_min _ hLP_opt
  rw [hObj_opt] at hle
  linarith

end IterativeRounding

end

end Papers.arxiv_2512_20180
