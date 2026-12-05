module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22590.StageConstruction

import PaperLib.SetTheory.Cardinal.Characteristics
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2509_22590.ExampleBEqualsC

/-!
# Example Under $\mathfrak{p} = \mathfrak{b}$ and Corollary Under $\mathfrak{c} \le \aleph_2$

Formalization of Theorem ($\mathfrak{p} = \mathfrak{b}$), all five Claims in its proof, and
Corollary ($\mathfrak{c} \le \omega_2$) from Section 3 of Dow and Pecoraro (`arXiv:2509.22590`):
assuming $\mathfrak{p} = \mathfrak{b}$ (or $\mathfrak{c} \le \aleph_2$), there exists a countable,
Hausdorff, zero-dimensional Fréchet–Urysohn space that is not $H$-separable and has $\pi$-weight
$\mathfrak{b}$.

## Main declarations

In `Papers.arxiv_2509_22590`:
- `exists_countable_frechetUrysohn_not_isHSeparable_piWeight_boundingNumber`
- `exists_countable_frechetUrysohn_not_isHSeparable_piWeight_b_of_c_le_alephTwo`

## Source correspondence

`Hseparable.tex`: Corollary ($\mathfrak{c} \le \omega_2$)
(lines 99–101), Theorem ($\mathfrak{p} = \mathfrak{b}$) statement (lines 95–97, 900–903), and
proof with Claims 1–5 (lines 905–1182).

## Formalization Notes

None.
-/

open scoped Papers.arxiv_2509_22590

namespace Papers.arxiv_2509_22590

open Filter Topology Cardinal PaperLib

public section

/-! ### Claims 1–5 and Fréchet–Urysohn property of $(\mathbb{Q}, \tau_{\mathfrak{b}})$ -/

private lemma finite_inter_badBranch_of_antichain {I : Set ℚ}
    (hach : IsPrefixAntiChain (phiMap '' I)) (ξ : BIdx) :
    (I ∩ badBranch_stage ξ).Finite := by
  let S_pref : Set (List Bool) := (phiMap '' I) ∩ Set.range (branchPrefix (rho_stage ξ))
  have hsub1 : S_pref.Subsingleton := by
    rintro _ ⟨h1, n₁, rfl⟩ _ ⟨h2, n₂, rfl⟩
    by_contra hne
    rcases le_total n₁ n₂ with h12 | h21
    · exact (isPrefixAntiChain_iff.mp hach) _ h1 _ h2 hne
        (branchPrefix_isPrefix_of_le (rho_stage ξ) h12)
    · exact (isPrefixAntiChain_iff.mp hach) _ h2 _ h1 (Ne.symm hne)
        (branchPrefix_isPrefix_of_le (rho_stage ξ) h21)
  by_cases hemp : S_pref.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hemp
    refine (finite_Q_part_inter_badBranch_stage t₀ ξ).subset fun x ⟨hxI, hxB⟩ ↦ ?_
    have hxB' := hxB
    rw [badBranch_stage_eq] at hxB'
    obtain ⟨n, hxQ, _⟩ := mem_badBranchSet_iff.mp hxB'
    change x ∈ Q_part (branchPrefix (rho_stage ξ) n) at hxQ
    have hbp : branchPrefix (rho_stage ξ) n ∈ S_pref :=
      ⟨⟨x, hxI, mem_Q_part_iff_phiMap_eq.mp hxQ⟩, n, rfl⟩
    rw [hsub1 hbp ht₀] at hxQ
    exact ⟨hxQ, hxB⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hemp' : I ∩ badBranch_stage ξ = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxI, hxB⟩
      rw [badBranch_stage_eq] at hxB
      obtain ⟨n, hxQ, _⟩ := mem_badBranchSet_iff.mp hxB
      have hbp : branchPrefix (rho_stage ξ) n ∈ S_pref :=
        ⟨⟨x, hxI, mem_Q_part_iff_phiMap_eq.mp hxQ⟩, n, rfl⟩
      rw [hemp] at hbp; exact hbp
    rw [hemp']; exact Set.finite_empty

private lemma finite_inter_badBranch_of_chain {I : Set ℚ} {ψ : ℕ → Bool} {ξ : BIdx}
    (hch : phiMap '' I ⊆ Set.range (branchPrefix ψ)) (hne : rho_stage ξ ≠ ψ) :
    (I ∩ badBranch_stage ξ).Finite := by
  have hex : ∃ m₀ : ℕ, rho_stage ξ m₀ ≠ ψ m₀ := by by_contra! hall; exact hne (funext hall)
  obtain ⟨m₀, hm₀⟩ := hex
  have hsub : I ∩ badBranch_stage ξ ⊆
      ⋃ n ∈ Finset.range (m₀ + 1),
        (Q_part (branchPrefix (rho_stage ξ) n) ∩ badBranch_stage ξ) := by
    intro x ⟨hxI, hxB⟩
    have hxB' := hxB
    rw [badBranch_stage_eq] at hxB'
    obtain ⟨n, hxQ, _⟩ := mem_badBranchSet_iff.mp hxB'
    obtain ⟨k, hk⟩ := hch ⟨x, hxI, rfl⟩
    have heq : branchPrefix ψ k = branchPrefix (rho_stage ξ) n :=
      hk.trans (mem_Q_part_iff_phiMap_eq.mp hxQ)
    have hkn : k = n := by
      have hlen := congr_arg List.length heq
      rwa [branchPrefix_length, branchPrefix_length] at hlen
    subst hkn
    have hle : k ≤ m₀ := by
      by_contra! hlt
      have hl1 : m₀ < (branchPrefix ψ k).length := by rw [branchPrefix_length]; exact hlt
      have hl2 : m₀ < (branchPrefix (rho_stage ξ) k).length := by
        rw [branchPrefix_length]; exact hlt
      have hget : (branchPrefix ψ k)[m₀]'hl1 = (branchPrefix (rho_stage ξ) k)[m₀]'hl2 := by
        simp only [heq]
      rw [branchPrefix_getElem, branchPrefix_getElem] at hget
      exact hm₀ hget.symm
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)),
      hxQ, hxB⟩
  exact ((Finset.finite_toSet (Finset.range (m₀ + 1))).biUnion
    fun _ _ ↦ finite_Q_part_inter_badBranch_stage _ ξ).subset hsub

private lemma seqConvergesIn_tau_b_of_tau_stage {μ : BIdx} {I : Set ℚ} {q : ℚ}
    (hI_sub : I ⊆ I_set q (fHat_stage μ)) (hconv : SeqConvergesIn (tau_stage μ) I q)
    (hB_fin : ∀ ξ : BIdx, μ.1 ≤ ξ.1 → (I ∩ badBranch_stage ξ).Finite) :
    SeqConvergesIn tau_b I q := by
  refine seqConvergesIn_iff.mpr ⟨(seqConvergesIn_iff.mp hconv).1, fun W hW hqW ↦ ?_⟩
  obtain ⟨γ, hWγ⟩ := mem_tau_b_iff.mp hW
  let γ' : BIdx := ⟨max (μ.1 + 1) γ.1,
    max_lt ((Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le).add_one_lt μ.2) γ.2⟩
  have hμγ' : μ.1 < γ'.1 := (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_left _ _)
  obtain ⟨U, hU, hqU, F, hF_bounds, hring⟩ :=
    ringRule_inductive γ' hμγ' (tau_stage_sub (le_max_right _ _) hWγ) hqW
  have hsub : I \ W ⊆ (I \ U) ∪ ⋃ ξ ∈ F, (I ∩ badBranch_stage ξ) := by
    intro x ⟨hxI, hxW⟩
    by_cases hxU : x ∈ U
    · obtain ⟨ξ, hξF, hxB⟩ := Set.mem_iUnion₂.mp (hring ⟨⟨hxU, hI_sub hxI⟩, hxW⟩)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨ξ, hξF, hxI, hxB⟩)
    · exact Or.inl ⟨hxI, hxU⟩
  exact (((seqConvergesIn_iff.mp hconv).2 U hU hqU).union
    ((Finset.finite_toSet F).biUnion fun ξ hξF ↦ hB_fin ξ (hF_bounds ξ hξF).1)).subset hsub

private lemma exists_strictMono_injective_of_infinite_range {α : Type*} (f : ℕ → α)
    (hf : (Set.range f).Infinite) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ Function.Injective (f ∘ r) := by
  classical
  have hex : ∀ N : ℕ, ∃ k > N, f k ∉ f '' (Finset.range (N + 1) : Set ℕ) := by
    intro N
    obtain ⟨_, ⟨k, rfl⟩, hnot⟩ :=
      (hf.sdiff ((Finset.finite_toSet (Finset.range (N + 1))).image f)).nonempty
    refine ⟨k, ?_, hnot⟩
    by_contra! hle
    exact hnot ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), rfl⟩
  let r : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hex prev)
  have hr_gt : ∀ m : ℕ, r m < r (m + 1) := fun m ↦ (Classical.choose_spec (hex (r m))).1
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ hr_gt
  refine ⟨r, hr_mono, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hnot := (Classical.choose_spec (hex (r (i + m)))).2
    have hle : r i ≤ r (i + m) := hr_mono.monotone (Nat.le_add_right i m)
    exact absurd ⟨r i, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), hij⟩ hnot
  · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hnot := (Classical.choose_spec (hex (r (j + m)))).2
    have hle : r j ≤ r (j + m) := hr_mono.monotone (Nat.le_add_right j m)
    exact absurd
      ⟨r j, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), hij.symm⟩ hnot

private lemma frechetUrysohnSpace_tau_b
    (hpb : Cardinal.pseudointersectionNumber = Cardinal.boundingNumber) :
    @FrechetUrysohnSpace ℚ (basisTopology tau_b) := by
  classical
  let _ : TopologicalSpace ℚ := basisTopology tau_b
  refine ⟨fun A q hq_cl ↦ ?_⟩
  by_cases hqA : q ∈ A
  · exact ⟨fun _ ↦ q, fun _ ↦ hqA, tendsto_const_nhds⟩
  have hFU_stage : ∀ α : BIdx, @FrechetUrysohnSpace ℚ (basisTopology (tau_stage α)) := fun α ↦ by
    have hw : @TopologicalSpace.topologicalWeight ℚ (basisTopology (tau_stage α)) <
        Cardinal.pseudointersectionNumber := by
      rw [hpb]
      exact (@TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis
        ℚ (basisTopology (tau_stage α)) (tau_stage α)
        (isClopenBasis_tau_stage α).isTopologicalBasis).trans_lt (card_tau_stage_lt α)
    exact @FrechetUrysohnSpace.of_countable_topologicalWeight_lt_pseudointersectionNumber
      ℚ (basisTopology (tau_stage α)) inferInstance (by simpa using hw)
  have hcl_stage : ∀ α : BIdx, q ∈ @closure ℚ (basisTopology (tau_stage α)) A := fun α ↦
    (@mem_closure_iff ℚ (basisTopology (tau_stage α)) q A).mpr fun U hU hqU ↦
      (@mem_closure_iff ℚ (basisTopology tau_b) q A).mp hq_cl U
        (TopologicalSpace.generateFrom_anti (fun _ h ↦ mem_tau_b_iff.mpr ⟨α, h⟩) _ hU) hqU
  have hex_seq : ∀ {α : BIdx} {S : Set ℚ},
      q ∈ @closure ℚ (basisTopology (tau_stage α)) S → q ∉ S →
      ∃ J : Set ℚ, J ⊆ S ∧ SeqConvergesIn (tau_stage α) J q := by
    intro α S hqS hqnot
    let _ : TopologicalSpace ℚ := basisTopology (tau_stage α)
    obtain ⟨u, huS, hu_conv⟩ := (hFU_stage α).closure_subset_seqClosure S hqS
    have ht2 : T2Space ℚ :=
      (isClopenBasis_tau_stage α).t2Space_of_tau0_subset (tau0_sub_tau_stage α)
    have hinf : (Set.range u).Infinite := by
      intro hfin
      let _ : Finite (Set.range u) := hfin.to_subtype
      obtain ⟨z, hz_inf⟩ := Finite.exists_infinite_fiber
        (fun n ↦ (⟨u n, Set.mem_range_self n⟩ : Set.range u))
      have hzq : z.1 = q := by
        by_contra hne
        obtain ⟨O₁, O₂, _, hO₂, hzO₁, hqO₂, hdisj⟩ := t2_separation hne
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_conv.eventually (hO₂.mem_nhds hqO₂))
        have hpre_inf : {n : ℕ | u n = z.1}.Infinite := by
          have : (fun n ↦ (⟨u n, Set.mem_range_self n⟩ : Set.range u)) ⁻¹' {z} =
              {n : ℕ | u n = z.1} := by ext n; simp [Subtype.ext_iff]
          exact this ▸ Set.infinite_coe_iff.mp hz_inf
        obtain ⟨n, hnz, hnN⟩ := (hpre_inf.sdiff (Set.finite_lt_nat N)).nonempty
        exact Set.disjoint_left.mp hdisj (hnz ▸ hzO₁) (hN n (Nat.not_lt.mp hnN))
      obtain ⟨n, hn⟩ := hz_inf.nonempty
      exact hqnot (hzq ▸ (congr_arg Subtype.val hn : u n = z.1) ▸ huS n)
    refine ⟨Set.range u, Set.range_subset_iff.mpr huS,
      seqConvergesIn_iff.mpr ⟨hinf, fun W hW hqW ↦ ?_⟩⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hu_conv.eventually (((isClopenBasis_tau_stage α).isOpen hW).mem_nhds hqW))
    refine ((Finset.finite_toSet (Finset.range N)).image u).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hxW⟩
    by_cases hnN : n < N
    · exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hnN), rfl⟩
    · exact (hxW (hN n (Nat.not_lt.mp hnN))).elim
  choose seqAt hseqAt_sub hseqAt_conv using fun α : BIdx ↦ hex_seq (hcl_stage α) hqA
  let gFromSeq : Set ℚ → ℕ → ℕ := fun J m ↦
    let L : Set ℕ := {n : ℕ | (J ∩ annulus q n).Nonempty}
    let h0 : ℕ → ℕ := fun n ↦ sInf (enumRat.symm '' (J ∩ annulus q n)) + 1
    h0 (sInf {n ∈ L | m ≤ n})
  have hnn_cont : #(Shrink.{0} (ℕ → ℕ)) ≤ Cardinal.continuum := by
    refine le_of_eq ?_
    rw [Cardinal.mk_congr (equivShrink (ℕ → ℕ)).symm, Cardinal.mk_pi, Cardinal.prod_const,
      Cardinal.mk_denumerable ℕ, Cardinal.lift_id, Cardinal.aleph0_power_aleph0]
  have hsq_cont : #(Shrink.{0} (Set ℚ)) ≤ Cardinal.continuum := by
    refine le_of_eq ?_
    rw [Cardinal.mk_congr (equivShrink (Set ℚ)).symm, Cardinal.mk_set, Cardinal.mk_denumerable ℚ,
      Cardinal.two_power_aleph0]
  let gammaRho : ZFSet.{0} := zfRangeSmall fun ξ : BIdx ↦
    ZFSet.pair (branchToZF (rho_stage ξ)) ξ.1.toZFSet
  let gammaDom : ZFSet.{0} := zfRangeSmall fun g : ℕ → ℕ ↦
    if h : ∃ ξ : BIdx, ∃ᶠ n in atTop, g n < unboundedFam ξ n then
      ZFSet.pair (seqToZF g) (Classical.choose h).1.toZFSet
    else ZFSet.empty
  let gammaGood : ZFSet.{0} := zfRangeSmall fun β : BIdx ↦
    if h : ∃ (μ' : BIdx) (I' : Set ℚ), β.1 < μ'.1 ∧ I' ⊆ A ∧
        I' ⊆ I_set q (fHat_stage μ') ∧ SeqConvergesIn (tau_stage μ') I' q then
      ZFSet.pair β.1.toZFSet (ZFSet.pair (Classical.choose h).1.toZFSet
        (setRatToZF (Classical.choose (Classical.choose_spec h))))
    else ZFSet.empty
  let gammaSubseq : ZFSet.{0} := zfRangeSmall fun I : Set ℚ ↦
    if h : I.Infinite then
      let hsub := exists_chain_or_antichain_subseq h
      ZFSet.pair (setRatToZF I) (ZFSet.pair (setRatToZF (Classical.choose hsub))
        (branchToZF (Classical.choose (Classical.choose_spec hsub))))
    else ZFSet.empty
  have hgammaRho_H : gammaRho ∈ ZFSet.hereditarilyLt thetaCard :=
    zfRangeSmall_mem_hereditarilyLt mk_shrink_BIdx_le_continuum fun ξ ↦
      pair_mem_hereditarilyLt (branchToZF_mem_hereditarilyLt _) (ord_toZFSet_mem_hereditarilyLt ξ.2)
  have hgammaDom_H : gammaDom ∈ ZFSet.hereditarilyLt thetaCard :=
    zfRangeSmall_mem_hereditarilyLt hnn_cont fun g ↦ by
      split_ifs with h
      · exact pair_mem_hereditarilyLt (seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard g)
          (ord_toZFSet_mem_hereditarilyLt (Classical.choose h).2)
      · exact ZFSet.empty_mem_hereditarilyLt aleph0_lt_thetaCard.le
  have hgammaGood_H : gammaGood ∈ ZFSet.hereditarilyLt thetaCard :=
    zfRangeSmall_mem_hereditarilyLt mk_shrink_BIdx_le_continuum fun β ↦ by
      split_ifs with h
      · exact pair_mem_hereditarilyLt (ord_toZFSet_mem_hereditarilyLt β.2)
          (pair_mem_hereditarilyLt (ord_toZFSet_mem_hereditarilyLt (Classical.choose h).2)
            (setRatToZF_mem_hereditarilyLt aleph0_lt_thetaCard _))
      · exact ZFSet.empty_mem_hereditarilyLt aleph0_lt_thetaCard.le
  have hgammaSubseq_H : gammaSubseq ∈ ZFSet.hereditarilyLt thetaCard :=
    zfRangeSmall_mem_hereditarilyLt hsq_cont fun I ↦ by
      dsimp only; split_ifs with h
      · exact pair_mem_hereditarilyLt (setRatToZF_mem_hereditarilyLt aleph0_lt_thetaCard I)
          (pair_mem_hereditarilyLt (setRatToZF_mem_hereditarilyLt aleph0_lt_thetaCard _)
            (branchToZF_mem_hereditarilyLt _))
      · exact ZFSet.empty_mem_hereditarilyLt aleph0_lt_thetaCard.le
  let seed0 : ZFSet.{0} := insert gammaRho (insert gammaDom (insert gammaGood {gammaSubseq}))
  have hseed0_sub : seed0 ⊆ ZFSet.hereditarilyLt thetaCard := fun z hz ↦ by
    simp only [seed0, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hgammaRho_H
    · exact hgammaDom_H
    · exact hgammaGood_H
    · exact hgammaSubseq_H
  have hseed0_card : seed0.card < Cardinal.boundingNumber := by
    have hle : seed0.card ≤ (((1 : Cardinal.{0}) + 1) + 1) + 1 := by
      have c1 : seed0.card ≤
          (insert gammaDom (insert gammaGood ({gammaSubseq} : ZFSet.{0}))).card + 1 :=
        ZFSet.card_insert_le
      have c2 : (insert gammaDom (insert gammaGood ({gammaSubseq} : ZFSet.{0}))).card ≤
          (insert gammaGood ({gammaSubseq} : ZFSet.{0})).card + 1 := ZFSet.card_insert_le
      have c3 : (insert gammaGood ({gammaSubseq} : ZFSet.{0})).card ≤
          ({gammaSubseq} : ZFSet.{0}).card + 1 := ZFSet.card_insert_le
      rw [ZFSet.card_singleton] at c3
      have c2' : (insert gammaDom (insert gammaGood ({gammaSubseq} : ZFSet.{0}))).card ≤
          ((1 : Cardinal.{0}) + 1) + 1 :=
        c2.trans (by gcongr)
      exact c1.trans (by gcongr)
    exact hle.trans_lt
      ((by norm_num : (((1 : Cardinal.{0}) + 1) + 1) + 1 < Cardinal.aleph0).trans
        Cardinal.aleph0_lt_boundingNumber)
  have h0_ex := exists_elementarySubmodel_hereditarilyLt_continuum_succ
    isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber Cardinal.boundingNumber_le_continuum
    hseed0_sub hseed0_card
  let N0 := Classical.choose h0_ex
  have hN0 := Classical.choose_spec h0_ex
  let ζ0 : BIdx := ⟨Classical.choose hN0.2.2.2, (Classical.choose_spec hN0.2.2.2).1⟩
  have hstep_ex : ∀ prev : {p : ZFSet.{0} × BIdx //
      ZFSet.IsElementarySubmodel p.1 (ZFSet.hereditarilyLt thetaCard) ∧
      p.1.card < Cardinal.boundingNumber},
      ∃ next : {p : ZFSet.{0} × BIdx //
        ZFSet.IsElementarySubmodel p.1 (ZFSet.hereditarilyLt thetaCard) ∧
        p.1.card < Cardinal.boundingNumber},
        prev.1.1 ⊆ next.1.1 ∧
        (prev.1.2.1 + 1).toZFSet ∈ next.1.1 ∧
        seqToZF (gFromSeq (seqAt prev.1.2)) ∈ next.1.1 ∧
        ∀ ξ < Cardinal.boundingNumber.ord, ξ.toZFSet ∈ next.1.1 ↔ ξ < next.1.2.1 := by
    rintro ⟨⟨M, ζ⟩, hM_elem, hM_card⟩
    have hζ1 : ζ.1 + 1 < Cardinal.boundingNumber.ord :=
      (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le).add_one_lt ζ.2
    let S' : ZFSet.{0} := M ∪ insert (ζ.1 + 1).toZFSet {seqToZF (gFromSeq (seqAt ζ))}
    have hS'_sub : S' ⊆ ZFSet.hereditarilyLt thetaCard := fun z hz ↦ by
      rcases ZFSet.mem_union.mp hz with hzM | hzE
      · exact hM_elem.subset hzM
      · simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hzE
        rcases hzE with rfl | rfl
        · exact ord_toZFSet_mem_hereditarilyLt hζ1
        · exact seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard _
    have hS'_card : S'.card < Cardinal.boundingNumber := by
      have c2 :
          (insert (ζ.1 + 1).toZFSet ({seqToZF (gFromSeq (seqAt ζ))} : ZFSet.{0})).card ≤
            (1 : Cardinal.{0}) + 1 := by
        refine ZFSet.card_insert_le.trans ?_
        rw [ZFSet.card_singleton]
      exact ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le
        hM_card (c2.trans_lt ((by norm_num : (1 : Cardinal.{0}) + 1 < Cardinal.aleph0).trans
          Cardinal.aleph0_lt_boundingNumber)))
    obtain ⟨M', hM'_elem, hS'_M, hM'_card, hM'_ord⟩ :=
      exists_elementarySubmodel_hereditarilyLt_continuum_succ
        isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber
        Cardinal.boundingNumber_le_continuum hS'_sub hS'_card
    obtain ⟨ζ', hζ'_lt, hζ'_iff⟩ := hM'_ord
    exact ⟨⟨⟨M', ⟨ζ', hζ'_lt⟩⟩, hM'_elem, hM'_card⟩,
      fun z hz ↦ hS'_M (ZFSet.mem_union.mpr (Or.inl hz)),
      hS'_M (by simp [S']), hS'_M (by simp [S']), hζ'_iff⟩
  let chainRec : ℕ → {p : ZFSet.{0} × BIdx //
      ZFSet.IsElementarySubmodel p.1 (ZFSet.hereditarilyLt thetaCard) ∧
      p.1.card < Cardinal.boundingNumber} :=
    Nat.rec ⟨⟨N0, ζ0⟩, hN0.1, hN0.2.2.1⟩ fun _ prev ↦ Classical.choose (hstep_ex prev)
  let N_step : ℕ → ZFSet.{0} := fun k ↦ (chainRec k).1.1
  let ζ_step : ℕ → BIdx := fun k ↦ (chainRec k).1.2
  have hN_mono : ∀ j k : ℕ, j ≤ k → N_step j ⊆ N_step k := by
    intro j k hjk; induction hjk with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (Classical.choose_spec (hstep_ex (chainRec m))).1
  have hζ_succ : ∀ k : ℕ, (ζ_step k).1 + 1 ≤ (ζ_step (k + 1)).1 := fun k ↦ by
    have hs := Classical.choose_spec (hstep_ex (chainRec k))
    have hζ1 : (ζ_step k).1 + 1 < Cardinal.boundingNumber.ord :=
      (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le).add_one_lt (ζ_step k).2
    exact ((hs.2.2.2 _ hζ1).mp hs.2.1).le
  have hζ_mono : StrictMono (fun k ↦ (ζ_step k).1) :=
    strictMono_nat_of_lt_succ fun k ↦ (Order.lt_add_one_iff.mpr le_rfl).trans_le (hζ_succ k)
  let μ : BIdx := ⟨⨆ k : ℕ, (ζ_step k).1, by
    refine Ordinal.iSup_lt_of_lt_cof ?_ (fun k ↦ (ζ_step k).2)
    rw [isRegular_boundingNumber.cof_ord]; simpa using Cardinal.aleph0_lt_boundingNumber⟩
  let M_q_lim : ZFSet.{0} := ZFSet.sUnion (ZFSet.range N_step)
  have hMq_elem : ZFSet.IsElementarySubmodel M_q_lim (ZFSet.hereditarilyLt thetaCard) := by
    let idxNat : Ordinal.{0} → ℕ := fun β ↦ sInf {n : ℕ | β ≤ (n : Ordinal.{0})}
    have hidx_nat : ∀ k : ℕ, idxNat (k : Ordinal.{0}) = k := fun k ↦ by
      have h1 : idxNat (k : Ordinal.{0}) ≤ k :=
        Nat.sInf_le (Set.mem_ofPred_eq.mpr le_rfl)
      have hmem : idxNat (k : Ordinal.{0}) ∈
          {n : ℕ | (k : Ordinal.{0}) ≤ (n : Ordinal.{0})} :=
        Nat.sInf_mem ⟨k, Set.mem_ofPred_eq.mpr le_rfl⟩
      have h2 : k ≤ idxNat (k : Ordinal.{0}) :=
        Nat.cast_le.mp (Set.mem_ofPred_eq.mp hmem)
      exact le_antisymm h1 h2
    have hidx_mono : ∀ β₁ β₂ : Ordinal.{0},
        β₁ ≤ β₂ → β₂ < Ordinal.omega0 → idxNat β₁ ≤ idxNat β₂ := by
      intro β₁ β₂ h12 h2ω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp h2ω
      rw [hidx_nat n]
      exact Nat.sInf_le (Set.mem_ofPred_eq.mpr h12)
    have heq : M_q_lim =
        ZFSet.sUnion (ZFSet.range fun i : Set.Iio (Ordinal.omega0 : Ordinal.{0}) ↦
          N_step (idxNat i.1)) := by
      apply ZFSet.ext; intro z
      simp only [M_q_lim, ZFSet.mem_sUnion, ZFSet.mem_range]
      constructor
      · rintro ⟨t, ⟨k, rfl⟩, hzt⟩
        refine ⟨N_step k, ⟨⟨(k : Ordinal.{0}), Ordinal.natCast_lt_omega0 k⟩, ?_⟩, hzt⟩
        dsimp only; rw [hidx_nat k]
      · rintro ⟨t, ⟨⟨β, _⟩, rfl⟩, hzt⟩
        exact ⟨N_step (idxNat β), ⟨idxNat β, rfl⟩, hzt⟩
    rw [heq]
    exact isElementarySubmodel_sUnion_Iio Ordinal.isSuccLimit_omega0
      (fun β _ ↦ (chainRec (idxNat β)).2.1)
      (fun β₁ β₂ h12 h2ω ↦ hN_mono _ _ (hidx_mono β₁ β₂ h12 h2ω))
  have hseed_Mq : ∀ z ∈ seed0, z ∈ M_q_lim := fun z hz ↦
    ZFSet.mem_sUnion.mpr ⟨N0, ZFSet.mem_range.mpr ⟨0, rfl⟩, hN0.2.1 hz⟩
  have hMq_ord : ∀ ξ < Cardinal.boundingNumber.ord, ξ.toZFSet ∈ M_q_lim ↔ ξ < μ.1 := by
    intro ξ hξ
    have hb : BddAbove (Set.range fun k : ℕ ↦ (ζ_step k).1) :=
      ⟨Cardinal.boundingNumber.ord, fun _ ⟨k, hk⟩ ↦ hk ▸ (ζ_step k).2.le⟩
    simp only [M_q_lim, ZFSet.mem_sUnion, ZFSet.mem_range, exists_exists_eq_and, μ, lt_ciSup_iff hb]
    constructor
    · rintro ⟨k, hmem⟩; rcases k with _ | k'
      · exact ⟨0, ((Classical.choose_spec hN0.2.2.2).2 ξ hξ).mp hmem⟩
      · exact ⟨k' + 1, ((Classical.choose_spec (hstep_ex (chainRec k'))).2.2.2 ξ hξ).mp hmem⟩
    · rintro ⟨k, hlt⟩; rcases k with _ | k'
      · exact ⟨0, ((Classical.choose_spec hN0.2.2.2).2 ξ hξ).mpr hlt⟩
      · exact ⟨k' + 1, ((Classical.choose_spec (hstep_ex (chainRec k'))).2.2.2 ξ hξ).mpr hlt⟩
  have hζ_lt_μ : ∀ k : ℕ, (ζ_step k).1 < μ.1 := fun k ↦
    (hζ_mono (Nat.lt_succ_self k)).trans_le (le_ciSup
      ⟨Cardinal.boundingNumber.ord, fun _ ⟨j, hj⟩ ↦ hj ▸ (ζ_step j).2.le⟩ (k + 1))
  have hμ_lim : Order.IsSuccLimit μ.1 := by
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨?_, fun β hβμ ↦ ?_⟩
    · have hpos := (hζ_mono zero_lt_one).trans (hζ_lt_μ 1)
      exact ne_of_gt (bot_le.trans_lt hpos)
    · obtain ⟨k, hβk⟩ := (lt_ciSup_iff ⟨Cardinal.boundingNumber.ord,
        fun _ ⟨j, hj⟩ ↦ hj ▸ (ζ_step j).2.le⟩).mp hβμ
      rw [Order.succ_eq_add_one]
      exact (Order.add_one_le_iff.mpr hβk).trans_lt (hζ_lt_μ k)
  -- Claim 1: $q$ is in the $\tau_\mu$-closure of $A \cap I(q, \hat{f}_\mu)$.
  have hClaim1 : q ∈ @closure ℚ (basisTopology (tau_stage μ)) (A ∩ I_set q (fHat_stage μ)) := by
    have hJk_inf : ∀ k : ℕ, (I_set q (fHat_stage μ) ∩ seqAt (ζ_step k)).Infinite := by
      intro k
      let J := seqAt (ζ_step k)
      have hJ_conv := hseqAt_conv (ζ_step k)
      let L : Set ℕ := {n : ℕ | (J ∩ annulus q n).Nonempty}
      have hL_inf : L.Infinite := by
        intro hL_fin
        obtain ⟨N, hN⟩ := hL_fin.bddAbove
        have hfinU : (J \ basicNbhd q (N + 1)).Finite :=
          (seqConvergesIn_iff.mp hJ_conv).2 (basicNbhd q (N + 1))
            (tau0_sub_tau_stage (ζ_step k) (basicNbhd_mem_tau0 q (N + 1)))
            (mem_basicNbhd_self q (N + 1))
        have hsubJ : J ⊆ (J \ basicNbhd q (N + 1)) ∪ {q} := by
          intro x hxJ
          by_cases hxU : x ∈ basicNbhd q (N + 1)
          · refine Or.inr (Set.mem_singleton_iff.mpr ?_)
            by_contra hxq
            have hex_n : ∃ n : ℕ, x ∈ annulus q n := by
              by_contra! hall
              have hall_in : ∀ n : ℕ, x ∈ basicNbhd q n := fun n ↦ by
                induction n with
                | zero => exact basicNbhd_anti q (Nat.zero_le _) hxU
                | succ m ih => by_contra hm; exact hall m (mem_annulus_iff.mpr ⟨ih, hm⟩)
              exact hxq (Set.mem_singleton_iff.mp (iInter_basicNbhd q ▸ Set.mem_iInter.mpr hall_in))
            obtain ⟨n, hx_ann⟩ := hex_n
            exact (mem_annulus_iff.mp hx_ann).2
              (basicNbhd_anti q (Nat.succ_le_succ (hN ⟨x, hxJ, hx_ann⟩)) hxU)
          · exact Or.inl ⟨hxJ, hxU⟩
        exact (seqConvergesIn_iff.mp hJ_conv).1
          ((hfinU.union (Set.finite_singleton q)).subset hsubJ)
      have hs1 := Classical.choose_spec (hstep_ex (chainRec k))
      have hdom_mem : gammaDom ∈ N_step (k + 1) :=
        hN_mono 0 (k + 1) (Nat.zero_le _) (hN0.2.1 (by simp [seed0]))
      have hex_dom : ∃ ξ : BIdx, ∃ᶠ n in atTop, gFromSeq J n < unboundedFam ξ n :=
        not_isEventuallyBounded_unboundedFam (gFromSeq J)
      let ξw := Classical.choose hex_dom
      obtain ⟨z, hzN, hz_rel⟩ := exists_snd_of_pair_mem (chainRec (k + 1)).2.1 hdom_mem hs1.2.2.1
        ⟨ξw.1.toZFSet, ord_toZFSet_mem_hereditarilyLt ξw.2,
          mem_zfRangeSmall_iff.mpr ⟨gFromSeq J, by simp only [dite_eq_left hex_dom]; rfl⟩⟩
      obtain ⟨g, hg_eq⟩ := mem_zfRangeSmall_iff.mp hz_rel
      split_ifs at hg_eq with hdom'
      · have hg_eq' : g = gFromSeq J := seqToZF_injective (ZFSet.pair_inj.mp hg_eq).1
        let ξp := Classical.choose hdom'
        have hp_lt : ξp.1 < (ζ_step (k + 1)).1 :=
          (hs1.2.2.2 ξp.1 ξp.2).mp ((ZFSet.pair_inj.mp hg_eq).2 ▸ hzN)
        have hfreq_g : ∃ᶠ n in atTop, gFromSeq J n < unboundedFam ξp n :=
          hg_eq' ▸ Classical.choose_spec hdom'
        have hfreq_f : ∃ᶠ n in atTop, gFromSeq J n < fHat_stage (ζ_step (k + 1)) n :=
          (hfreq_g.and_eventually (unboundedFam_eventually_le_fHat_stage hp_lt)).mono
            fun _ ⟨h1, h2⟩ ↦ h1.trans_le h2
        obtain ⟨Nμ, hNμ⟩ := Filter.eventually_atTop.mp (fHat_stage_eventually_le (hζ_lt_μ (k + 1)))
        have hinf_m : {m ∈ L | Nμ ≤ m ∧ ∃ x ∈ J ∩ annulus q m,
            enumRat.symm x < fHat_stage μ m}.Infinite := by
          intro hfin_m
          obtain ⟨M_top, hM_top⟩ := (hfin_m.union (Set.finite_lt_nat Nμ)).bddAbove
          obtain ⟨n, hn_gt, hn_lt⟩ := (hfreq_f.and_eventually
            (Filter.eventually_ge_atTop (max Nμ (M_top + 1)))).exists
          have hSn_ne : {r ∈ L | n ≤ r}.Nonempty := by
            obtain ⟨r, hrL, hr_not⟩ := (hL_inf.sdiff (Set.finite_lt_nat n)).nonempty
            exact ⟨r, hrL, Nat.not_lt.mp hr_not⟩
          let m := sInf {r ∈ L | n ≤ r}
          have hm_mem : m ∈ {r ∈ L | n ≤ r} := Nat.sInf_mem hSn_ne
          have hNμ_le_m : Nμ ≤ m := (le_max_left Nμ (M_top + 1)).trans (hn_lt.trans hm_mem.2)
          have hM_le_m : M_top + 1 ≤ m := (le_max_right Nμ (M_top + 1)).trans (hn_lt.trans hm_mem.2)
          obtain ⟨y, hy_mem, hy_eq⟩ := Nat.sInf_mem (hm_mem.1.image enumRat.symm)
          have hlt_f : enumRat.symm y < fHat_stage μ m := by
            have h1 : enumRat.symm y < gFromSeq J n := by
              change enumRat.symm y < sInf (enumRat.symm '' (J ∩ annulus q m)) + 1
              rw [hy_eq]; exact Nat.lt_succ_self _
            exact h1.trans (hn_gt.trans_le
              (((fHat_stage_strictMono (ζ_step (k + 1))).monotone hm_mem.2).trans
                (hNμ m hNμ_le_m)))
          have hm_le : m ≤ M_top := hM_top (Or.inl ⟨hm_mem.1, hNμ_le_m, y, hy_mem, hlt_f⟩)
          omega
        choose xOf hxOf_mem hxOf_lt using fun m : {m ∈ L | Nμ ≤ m ∧
          ∃ x ∈ J ∩ annulus q m, enumRat.symm x < fHat_stage μ m} ↦ m.2.2.2
        have hxOf_inj : Function.Injective xOf := by
          intro a b hab
          have ha := mem_annulus_iff.mp (hxOf_mem a).2
          have hb := mem_annulus_iff.mp (hxOf_mem b).2
          rw [hab] at ha
          exact Subtype.ext (le_antisymm
            (by
              by_contra! hlt
              exact hb.2 (basicNbhd_anti q (Order.add_one_le_iff.mpr hlt) ha.1))
            (by
              by_contra! hlt
              exact ha.2 (basicNbhd_anti q (Order.add_one_le_iff.mpr hlt) hb.1)))
        have := Set.infinite_coe_iff.mpr hinf_m
        refine (Set.infinite_range_of_injective hxOf_inj).mono ?_
        rintro _ ⟨m, rfl⟩
        exact ⟨mem_I_set_iff.mpr ⟨m.1, mem_I_slice_iff.mpr
          ⟨⟨enumRat.symm (xOf m), hxOf_lt m, enumRat.apply_symm_apply _⟩, (hxOf_mem m).2⟩⟩,
          (hxOf_mem m).1⟩
      · exact (ZFSet.notMem_empty ({_} : ZFSet.{0})
          (by rw [show (∅ : ZFSet.{0}) = ZFSet.empty from rfl, hg_eq, ZFSet.pair]
              exact ZFSet.mem_pair.mpr (Or.inl rfl))).elim
    let _ : TopologicalSpace ℚ := basisTopology (tau_stage μ)
    rw [(isClopenBasis_tau_stage μ).isTopologicalBasis.mem_closure_iff]
    intro U hU hqU
    obtain ⟨⟨β, hβμ⟩, hUβ⟩ := (mem_tau_stage_limit hμ_lim).mp hU
    obtain ⟨k, hβk⟩ := (lt_ciSup_iff ⟨Cardinal.boundingNumber.ord,
      fun _ ⟨j, hj⟩ ↦ hj ▸ (ζ_step j).2.le⟩).mp hβμ
    have hfinU : (seqAt (ζ_step k) \ U).Finite :=
      (seqConvergesIn_iff.mp (hseqAt_conv (ζ_step k))).2 U (tau_stage_sub hβk.le hUβ) hqU
    obtain ⟨x, hxI, hxnotU⟩ := ((hJk_inf k).sdiff hfinU).nonempty
    refine ⟨x, ?_, hseqAt_sub (ζ_step k) hxI.2, hxI.1⟩
    by_contra hnot
    exact hxnotU ⟨hxI.2, hnot⟩
  obtain ⟨I_star, hI_star_sub, hI_star_conv⟩ := hex_seq hClaim1 (fun hmem ↦ hqA hmem.1)
  have hex_good_k : ∀ k : ℕ, ∃ (μ_k : BIdx) (I_k : Set ℚ) (ψ_k : ℕ → Bool),
      (ζ_step k).1 < μ_k.1 ∧ μ_k.1 < μ.1 ∧
      I_k ⊆ A ∧ I_k ⊆ I_set q (fHat_stage μ_k) ∧
      SeqConvergesIn (tau_stage μ_k) I_k q ∧ branchToZF ψ_k ∈ M_q_lim ∧
      ((∃ t : List Bool, phiMap '' I_k = {t}) ∨
       IsPrefixAntiChain (phiMap '' I_k) ∨
       (phiMap '' I_k ⊆ Set.range (branchPrefix ψ_k) ∧ Set.InjOn phiMap I_k)) := by
    intro k
    have hζk_mem : (ζ_step k).1.toZFSet ∈ M_q_lim :=
      (hMq_ord (ζ_step k).1 (ζ_step k).2).mpr (hζ_lt_μ k)
    have hex_gt : ∃ (μ' : BIdx) (I' : Set ℚ), (ζ_step k).1 < μ'.1 ∧ I' ⊆ A ∧
        I' ⊆ I_set q (fHat_stage μ') ∧ SeqConvergesIn (tau_stage μ') I' q :=
      ⟨μ, I_star, hζ_lt_μ k, fun _ h ↦ (hI_star_sub h).1,
        fun _ h ↦ (hI_star_sub h).2, hI_star_conv⟩
    let μw := Classical.choose hex_gt
    let Iw := Classical.choose (Classical.choose_spec hex_gt)
    obtain ⟨z1, hz1_M, hz1_rel⟩ := exists_snd_of_pair_mem hMq_elem
      (hseed_Mq gammaGood (by simp [seed0])) hζk_mem
      ⟨ZFSet.pair μw.1.toZFSet (setRatToZF Iw),
        pair_mem_hereditarilyLt (ord_toZFSet_mem_hereditarilyLt μw.2)
          (setRatToZF_mem_hereditarilyLt aleph0_lt_thetaCard Iw),
        mem_zfRangeSmall_iff.mpr ⟨ζ_step k, by simp only [dite_eq_left hex_gt]; rfl⟩⟩
    obtain ⟨β, hβ_eq⟩ := mem_zfRangeSmall_iff.mp hz1_rel
    split_ifs at hβ_eq with hex_gt'
    · have hζ_eq : β = ζ_step k := Subtype.ext
        (Ordinal.toZFSet_injective (ZFSet.pair_inj.mp hβ_eq).1)
      let μ1 := Classical.choose hex_gt'
      let I1 := Classical.choose (Classical.choose_spec hex_gt')
      have hspec1 := Classical.choose_spec (Classical.choose_spec hex_gt')
      have hz1_eq : ZFSet.pair μ1.1.toZFSet (setRatToZF I1) = z1 := (ZFSet.pair_inj.mp hβ_eq).2
      have hz1_M' : ZFSet.pair μ1.1.toZFSet (setRatToZF I1) ∈ M_q_lim := by rwa [hz1_eq]
      have hμk_mem : μ1.1.toZFSet ∈ M_q_lim :=
        hMq_elem.fst_mem_of_kuratowskiPair_mem hz1_M'
      have hIk_mem : setRatToZF I1 ∈ M_q_lim :=
        hMq_elem.snd_mem_of_kuratowskiPair_mem aleph0_lt_thetaCard.le hz1_M'
      have hI1_inf : I1.Infinite := (seqConvergesIn_iff.mp hspec1.2.2.2).1
      let hsub := exists_chain_or_antichain_subseq hI1_inf
      let I2w := Classical.choose hsub
      let ψ2w := Classical.choose (Classical.choose_spec hsub)
      obtain ⟨z2, hz2_M, hz2_rel⟩ := exists_snd_of_pair_mem hMq_elem
        (hseed_Mq gammaSubseq (by simp [seed0])) hIk_mem
        ⟨ZFSet.pair (setRatToZF I2w) (branchToZF ψ2w),
          pair_mem_hereditarilyLt (setRatToZF_mem_hereditarilyLt aleph0_lt_thetaCard I2w)
            (branchToZF_mem_hereditarilyLt ψ2w),
          mem_zfRangeSmall_iff.mpr ⟨I1, by simp only [dite_eq_left hI1_inf]; rfl⟩⟩
      obtain ⟨I', hI'_eq⟩ := mem_zfRangeSmall_iff.mp hz2_rel
      split_ifs at hI'_eq with hI'_inf
      · have hI_eq : I' = I1 := setRatToZF_injective (ZFSet.pair_inj.mp hI'_eq).1
        let hsub' := exists_chain_or_antichain_subseq hI'_inf
        let I2 := Classical.choose hsub'
        let ψ2 := Classical.choose (Classical.choose_spec hsub')
        have hspec2 := Classical.choose_spec (Classical.choose_spec hsub')
        have hz2_eq : ZFSet.pair (setRatToZF I2) (branchToZF ψ2) = z2 :=
          (ZFSet.pair_inj.mp hI'_eq).2
        have hz2_M' : ZFSet.pair (setRatToZF I2) (branchToZF ψ2) ∈ M_q_lim := by rwa [hz2_eq]
        have hI2_sub_I1 : I2 ⊆ I1 := hI_eq ▸ hspec2.1
        refine ⟨μ1, I2, ψ2, hζ_eq ▸ hspec1.1, (hMq_ord μ1.1 μ1.2).mp hμk_mem,
          hI2_sub_I1.trans hspec1.2.1, hI2_sub_I1.trans hspec1.2.2.1,
          seqConvergesIn_iff.mpr ⟨hspec2.2.1, fun W hW hqW ↦
            ((seqConvergesIn_iff.mp hspec1.2.2.2).2 W hW hqW).subset
              fun _ hx ↦ ⟨hI2_sub_I1 hx.1, hx.2⟩⟩,
          hMq_elem.snd_mem_of_kuratowskiPair_mem aleph0_lt_thetaCard.le hz2_M', hspec2.2.2⟩
      · exact (ZFSet.notMem_empty ({_} : ZFSet.{0})
          (by rw [show (∅ : ZFSet.{0}) = ZFSet.empty from rfl, hI'_eq, ZFSet.pair]
              exact ZFSet.mem_pair.mpr (Or.inl rfl))).elim
    · exact (ZFSet.notMem_empty ({_} : ZFSet.{0})
        (by rw [show (∅ : ZFSet.{0}) = ZFSet.empty from rfl, hβ_eq, ZFSet.pair]
            exact ZFSet.mem_pair.mpr (Or.inl rfl))).elim
  choose μ_k I_k ψ_k hζ_lt_μk hμk_lt_μ hIk_A hIk_Iset hIk_conv hψk_mem hIk_tri using hex_good_k
  -- Claim 2: if some $k$ has $\varphi(I_k)$ a singleton or anti-chain,
  -- then $I_k \to q$ in $\tau_{\mathfrak{b}}$.
  by_cases hClaim2 : ∃ k : ℕ, (∃ t : List Bool, phiMap '' (I_k k) = {t}) ∨
      IsPrefixAntiChain (phiMap '' (I_k k))
  · obtain ⟨k, hsing | hach⟩ := hClaim2
    · obtain ⟨t, ht⟩ := hsing
      have hconv_b := seqConvergesIn_tau_b_of_tau_stage (hIk_Iset k) (hIk_conv k) fun ξ _ ↦
        (finite_Q_part_inter_badBranch_stage t ξ).subset fun x ⟨hxI, hxB⟩ ↦
          ⟨mem_Q_part_iff_phiMap_eq.mpr (Set.mem_singleton_iff.mp (ht ▸ ⟨x, hxI, rfl⟩)), hxB⟩
      exact seqConvergesIn_imp_mem_seqClosure isClopenBasis_tau_b hconv_b (hIk_A k)
    · have hconv_b := seqConvergesIn_tau_b_of_tau_stage (hIk_Iset k) (hIk_conv k)
        fun ξ _ ↦ finite_inter_badBranch_of_antichain hach ξ
      exact seqConvergesIn_imp_mem_seqClosure isClopenBasis_tau_b hconv_b (hIk_A k)
  push Not at hClaim2
  have hIk_chain : ∀ k : ℕ, phiMap '' (I_k k) ⊆ Set.range (branchPrefix (ψ_k k)) ∧
      Set.InjOn phiMap (I_k k) := fun k ↦
    ((hIk_tri k).resolve_left fun ⟨t, ht⟩ ↦ (hClaim2 k).1 t ht).resolve_left (hClaim2 k).2
  have hreflect_rho : ∀ ψ : ℕ → Bool, branchToZF ψ ∈ M_q_lim →
      ∃ kbar : ℕ, ∀ ξ : BIdx, (ζ_step kbar).1 ≤ ξ.1 → rho_stage ξ ≠ ψ := by
    intro ψ hψM
    by_cases hex : ∃ ξ : BIdx, rho_stage ξ = ψ
    · obtain ⟨ξ₀, rfl⟩ := hex
      obtain ⟨z, hzM, hz_rel⟩ := exists_snd_of_pair_mem hMq_elem
        (hseed_Mq gammaRho (by simp [seed0])) hψM
        ⟨ξ₀.1.toZFSet, ord_toZFSet_mem_hereditarilyLt ξ₀.2,
          mem_zfRangeSmall_iff.mpr ⟨ξ₀, rfl⟩⟩
      obtain ⟨ξ, hξ_eq⟩ := mem_zfRangeSmall_iff.mp hz_rel
      have hρ_eq : rho_stage ξ = rho_stage ξ₀ :=
        branchToZF_injective (ZFSet.pair_inj.mp hξ_eq).1
      have hξ_lt : ξ.1 < μ.1 := (hMq_ord ξ.1 ξ.2).mp ((ZFSet.pair_inj.mp hξ_eq).2 ▸ hzM)
      obtain ⟨kbar, hkbar⟩ := (lt_ciSup_iff ⟨Cardinal.boundingNumber.ord,
        fun _ ⟨j, hj⟩ ↦ hj ▸ (ζ_step j).2.le⟩).mp hξ_lt
      refine ⟨kbar, fun ξ' hle heq ↦ ?_⟩
      have hne : ξ' ≠ ξ := fun h ↦ by
        subst h
        exact not_lt_of_ge hle hkbar
      exact rho_stage_ne hne (heq.trans hρ_eq.symm)
    · exact ⟨0, fun ξ _ heq ↦ hex ⟨ξ, heq⟩⟩
  -- Claim 3: if $q$ is in the $\tau_\mu$-closure of $I_k$,
  -- then $I_k$ has a $\tau_{\mathfrak{b}}$-convergent subsequence.
  by_cases hClaim3 : ∃ k : ℕ, q ∈ @closure ℚ (basisTopology (tau_stage μ)) (I_k k)
  · obtain ⟨k, hq_Ik⟩ := hClaim3
    obtain ⟨k0, hk0⟩ := hreflect_rho (ψ_k k) (hψk_mem k)
    obtain ⟨k1, hk1⟩ := (lt_ciSup_iff ⟨Cardinal.boundingNumber.ord,
      fun _ ⟨j, hj⟩ ↦ hj ▸ (ζ_step j).2.le⟩).mp (hμk_lt_μ k)
    let kbar := max (max (k + 1) k0) k1
    have hμk_lt_bar : (μ_k k).1 < (μ_k kbar).1 :=
      hk1.trans ((hζ_mono.monotone (le_max_right _ _)).trans_lt (hζ_lt_μk kbar))
    let I_trim : Set ℚ := I_k k ∩ I_set q (fHat_stage (μ_k kbar))
    have hdiff_fin : (I_k k \ I_trim).Finite :=
      (almostSubset_iff.mp (I_set_almostSubset_of_eventually_le
        (fHat_stage_eventually_le hμk_lt_bar))).subset
        fun _ ⟨hxI, hxnot⟩ ↦ ⟨hIk_Iset k hxI, fun hx2 ↦ hxnot ⟨hxI, hx2⟩⟩
    have hq_cl_bar : q ∈ @closure ℚ (basisTopology (tau_stage (μ_k kbar))) I_trim := by
      let _ : TopologicalSpace ℚ := basisTopology (tau_stage (μ_k kbar))
      have ht2 : T2Space ℚ :=
        (isClopenBasis_tau_stage (μ_k kbar)).t2Space_of_tau0_subset (tau0_sub_tau_stage (μ_k kbar))
      rw [(isClopenBasis_tau_stage (μ_k kbar)).isTopologicalBasis.mem_closure_iff]
      intro U hU hqU
      have hU_inf : (I_k k ∩ U).Infinite := by
        intro hfinU
        have hq_not : q ∉ I_k k := fun hqI ↦ not_mem_I_set_self q _ (hIk_Iset k hqI)
        let V : Set ℚ := U \ (I_k k ∩ U)
        have hqV : q ∈ V := ⟨hqU, fun h ↦ hq_not h.1⟩
        have hVo : @IsOpen ℚ (basisTopology (tau_stage (μ_k kbar))) V :=
          ((isClopenBasis_tau_stage (μ_k kbar)).isOpen hU).sdiff hfinU.isClosed
        obtain ⟨W, hW, hqW, hWV⟩ :=
          (isClopenBasis_tau_stage (μ_k kbar)).isTopologicalBasis.exists_subset_of_mem_open
            hqV hVo
        obtain ⟨x, hxW, hxI⟩ :=
          (@mem_closure_iff ℚ (basisTopology (tau_stage μ)) q (I_k k)).mp hq_Ik
            W ((isClopenBasis_tau_stage μ).isOpen (tau_stage_sub (hμk_lt_μ kbar).le hW)) hqW
        exact (hWV hxW).2 ⟨hxI, (hWV hxW).1⟩
      obtain ⟨x, hxIU, hx_not_diff⟩ := (hU_inf.sdiff hdiff_fin).nonempty
      refine ⟨x, hxIU.2, ?_⟩
      by_contra hnot
      exact hx_not_diff ⟨hxIU.1, hnot⟩
    obtain ⟨I', hI'_sub, hI'_conv⟩ :=
      hex_seq hq_cl_bar (fun hmem ↦ not_mem_I_set_self q _ hmem.2)
    have hI'_Ik : I' ⊆ I_k k := fun _ h ↦ (hI'_sub h).1
    have hconv_b := seqConvergesIn_tau_b_of_tau_stage (fun _ h ↦ (hI'_sub h).2) hI'_conv
      fun ξ hξ ↦ finite_inter_badBranch_of_chain
        ((Set.image_mono hI'_Ik).trans (hIk_chain k).1)
        (hk0 ξ (((hζ_mono.monotone ((le_max_right _ _).trans (le_max_left _ _))).trans_lt
          ((hζ_lt_μk kbar).trans_le hξ))).le)
    exact seqConvergesIn_imp_mem_seqClosure isClopenBasis_tau_b hconv_b (hI'_Ik.trans (hIk_A k))
  push Not at hClaim3
  -- Claim 4: $\{\psi_k : k \in \omega\}$ is infinite.
  have hψ_inf : (Set.range ψ_k).Infinite := by
    intro hfin
    let _ : Finite (Set.range ψ_k) := hfin.to_subtype
    obtain ⟨ψ₀, hψ₀_inf⟩ := Finite.exists_infinite_fiber
      (fun k : ℕ ↦ (⟨ψ_k k, Set.mem_range_self k⟩ : Set.range ψ_k))
    have hpre_inf : {k : ℕ | ψ_k k = ψ₀.1}.Infinite := by
      have : (fun k : ℕ ↦ (⟨ψ_k k, Set.mem_range_self k⟩ : Set.range ψ_k)) ⁻¹' {ψ₀} =
          {k : ℕ | ψ_k k = ψ₀.1} := by ext k; simp [Subtype.ext_iff]
      exact this ▸ Set.infinite_coe_iff.mp hψ₀_inf
    obtain ⟨k_wit, hk_wit⟩ := hpre_inf.nonempty
    obtain ⟨kbar, hkbar⟩ := hreflect_rho ψ₀.1 (hk_wit ▸ hψk_mem k_wit)
    obtain ⟨k, hk_eq, hk_not⟩ := (hpre_inf.sdiff (Set.finite_le_nat kbar)).nonempty
    apply hClaim3 k
    let _ : TopologicalSpace ℚ := basisTopology (tau_stage μ)
    rw [(isClopenBasis_tau_stage μ).isTopologicalBasis.mem_closure_iff]
    intro W hW hqW
    obtain ⟨U, hU, hqU, F, hF_bounds, hring⟩ := ringRule_inductive μ (hμk_lt_μ k) hW hqW
    have hfinU : (I_k k \ U).Finite := (seqConvergesIn_iff.mp (hIk_conv k)).2 U hU hqU
    have hfinB : (I_k k ∩ ⋃ ξ ∈ F, badBranch_stage ξ).Finite := by
      rw [Set.inter_iUnion₂]
      exact (Finset.finite_toSet F).biUnion fun ξ hξF ↦ by
        have hne_ρ : rho_stage ξ ≠ ψ_k k := by
          rw [show ψ_k k = ψ₀.1 from hk_eq]
          exact hkbar ξ (((hζ_mono.monotone (Nat.not_le.mp hk_not).le).trans
            (hζ_lt_μk k).le).trans (hF_bounds ξ hξF).1)
        exact finite_inter_badBranch_of_chain (hIk_chain k).1 hne_ρ
    have hsub : I_k k ⊆
        (I_k k \ U) ∪ (I_k k ∩ ⋃ ξ ∈ F, badBranch_stage ξ) ∪ (I_k k ∩ W) := by
      intro x hxI
      by_cases hxU : x ∈ U
      · by_cases hxW : x ∈ W
        · exact Or.inr ⟨hxI, hxW⟩
        · exact Or.inl (Or.inr ⟨hxI, hring ⟨⟨hxU, hIk_Iset k hxI⟩, hxW⟩⟩)
      · exact Or.inl (Or.inl ⟨hxI, hxU⟩)
    have hne : (I_k k ∩ W).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.union_empty] at hsub
      exact (seqConvergesIn_iff.mp (hIk_conv k)).1 ((hfinU.union hfinB).subset hsub)
    obtain ⟨x, hxI, hxW⟩ := hne
    exact ⟨x, hxW, hxI⟩
  -- Extract convergent subsequence of distinct $\psi_k$ with strictly increasing first differences.
  obtain ⟨r1, hr1_mono, hr1_inj⟩ := exists_strictMono_injective_of_infinite_range ψ_k hψ_inf
  obtain ⟨ψ_lim, _, s1, hs1_mono, hs1_conv⟩ :=
    isCompact_univ.tendsto_subseq (x := ψ_k ∘ r1) (fun _ ↦ Set.mem_univ _)
  let idx1 : ℕ → ℕ := r1 ∘ s1
  have hidx1_mono : StrictMono idx1 := hr1_mono.comp hs1_mono
  have hidx1_inj : Function.Injective (ψ_k ∘ idx1) := hr1_inj.comp hs1_mono.injective
  have hex_ne_lim : ∃ m0 : ℕ, ∀ m ≥ m0, ψ_k (idx1 m) ≠ ψ_lim := by
    by_cases hex : ∃ m1 : ℕ, ψ_k (idx1 m1) = ψ_lim
    · obtain ⟨m1, hm1⟩ := hex
      exact ⟨m1 + 1, fun m hm heq ↦ absurd (hidx1_inj (heq.trans hm1.symm)) (by omega)⟩
    · push Not at hex; exact ⟨0, fun m _ ↦ hex m⟩
  obtain ⟨m0, hm0⟩ := hex_ne_lim
  let idx2 : ℕ → ℕ := fun m ↦ idx1 (m + m0)
  have hidx2_mono : StrictMono idx2 :=
    hidx1_mono.comp fun _ _ hab ↦ Nat.add_lt_add_right hab m0
  have hidx2_conv : Tendsto (ψ_k ∘ idx2) atTop (𝓝 ψ_lim) :=
    hs1_conv.comp (tendsto_add_atTop_nat m0)
  have hidx2_ne : ∀ m : ℕ, ψ_k (idx2 m) ≠ ψ_lim :=
    fun m ↦ hm0 (m + m0) (Nat.le_add_left m0 m)
  let firstDiff : ∀ m : ℕ, ℕ := fun m ↦ Nat.find (Function.ne_iff.mp (hidx2_ne m))
  have hex_gt_diff : ∀ M B : ℕ, ∃ m > M, B < firstDiff m := by
    intro M B
    let O : Set (ℕ → Bool) :=
      ⋂ i ∈ Finset.range (B + 1), (fun φ : ℕ → Bool ↦ φ i) ⁻¹' {ψ_lim i}
    have hO_open : IsOpen O := isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete ({ψ_lim i} : Set Bool)).preimage (continuous_apply i)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hidx2_conv.eventually
        (hO_open.mem_nhds (Set.mem_iInter₂.mpr fun _ _ ↦ Set.mem_singleton _)))
    refine ⟨max (M + 1) N, Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _), ?_⟩
    by_contra! hle
    have hmemO := Set.mem_iInter₂.mp (hN (max (M + 1) N) (le_max_right _ _)) (firstDiff _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    exact Nat.find_spec (Function.ne_iff.mp (hidx2_ne _)) (Set.mem_singleton_iff.mp hmemO)
  let s2 : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hex_gt_diff prev (firstDiff prev))
  let idx : ℕ → ℕ := idx2 ∘ s2
  let nSeq : ℕ → ℕ := fun m ↦ firstDiff (s2 m)
  have hidx_mono : StrictMono idx := hidx2_mono.comp (strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hex_gt_diff (s2 m) (firstDiff (s2 m)))).1)
  have hnSeq_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hex_gt_diff (s2 m) (firstDiff (s2 m)))).2
  have hnSeq_eq : ∀ m i : ℕ, i < nSeq m → ψ_k (idx m) i = ψ_lim i := fun m i hi ↦ by
    by_contra hne; exact Nat.find_min (Function.ne_iff.mp (hidx2_ne (s2 m))) hi hne
  have hnSeq_ne : ∀ m : ℕ, ψ_k (idx m) (nSeq m) ≠ ψ_lim (nSeq m) := fun m ↦
    Nat.find_spec (Function.ne_iff.mp (hidx2_ne (s2 m)))
  -- Trim each $I_{\mathrm{idx}(m)}$ so $|t| > n_m$ and $I''_m \subseteq I(q, \hat{f}_\mu)$.
  choose N_dom hN_dom using fun m : ℕ ↦
    Filter.eventually_atTop.mp (fHat_stage_eventually_le (hμk_lt_μ (idx m)))
  let I_good : ℕ → Set ℚ := fun m ↦
    {x ∈ I_k (idx m) | nSeq m < (phiMap x).length ∧ x ∈ basicNbhd q (N_dom m)}
  have hI_good_cofin : ∀ m : ℕ, (I_k (idx m) \ I_good m).Finite := by
    intro m
    have hfin_len : {x ∈ I_k (idx m) | (phiMap x).length ≤ nSeq m}.Finite := by
      have himg_fin :
          (phiMap '' {x ∈ I_k (idx m) | (phiMap x).length ≤ nSeq m}).Finite :=
        ((Finset.finite_toSet (Finset.range (nSeq m + 1))).image
          (branchPrefix (ψ_k (idx m)))).subset fun t ⟨x, ⟨hxI, hlen⟩, hxt⟩ ↦ by
          subst hxt
          obtain ⟨l, hl⟩ := (hIk_chain (idx m)).1 ⟨x, hxI, rfl⟩
          have hl_eq : l = (phiMap x).length := by
            have hlen := congr_arg List.length hl
            rwa [branchPrefix_length] at hlen
          exact ⟨l, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl_eq ▸ hlen))),
            hl⟩
      exact himg_fin.of_finite_image ((hIk_chain (idx m)).2.mono fun _ h ↦ h.1)
    have hfin_nbhd : (I_k (idx m) \ basicNbhd q (N_dom m)).Finite :=
      (seqConvergesIn_iff.mp (hIk_conv (idx m))).2 (basicNbhd q (N_dom m))
        (tau0_sub_tau_stage (μ_k (idx m)) (basicNbhd_mem_tau0 q (N_dom m)))
        (mem_basicNbhd_self q (N_dom m))
    exact (hfin_len.union hfin_nbhd).subset fun x ⟨hxI, hxnot⟩ ↦ by
      by_cases hlen : (phiMap x).length ≤ nSeq m
      · exact Or.inl ⟨hxI, hlen⟩
      · exact Or.inr ⟨hxI, fun hnb ↦ hxnot ⟨hxI, Nat.not_le.mp hlen, hnb⟩⟩
  have hI_good_inf : ∀ m : ℕ, (I_good m).Infinite := fun m hfin ↦
    (seqConvergesIn_iff.mp (hIk_conv (idx m))).1
      ((hfin.union (hI_good_cofin m)).subset fun x hx ↦
        if hg : x ∈ I_good m then Or.inl hg else Or.inr ⟨hx, hg⟩)
  have hI_good_Iset_μ : ∀ m : ℕ, I_good m ⊆ I_set q (fHat_stage μ) := by
    intro m x ⟨hxI, _, hx_nb⟩
    obtain ⟨n, hx_sl⟩ := mem_I_set_iff.mp (hIk_Iset (idx m) hxI)
    obtain ⟨⟨l, hl_lt, hl_eq⟩, hx_ann⟩ := mem_I_slice_iff.mp hx_sl
    have hn_ge : N_dom m ≤ n := by
      by_contra! hlt
      exact (mem_annulus_iff.mp hx_ann).2
        (basicNbhd_anti q (Order.add_one_le_iff.mpr hlt) hx_nb)
    exact mem_I_set_iff.mpr ⟨n, mem_I_slice_iff.mpr
      ⟨⟨l, hl_lt.trans_le (hN_dom m n hn_ge), hl_eq⟩, hx_ann⟩⟩
  -- Claim 5: for every $U \in \tau_\mu$ with $q \in U$,
  -- $I''_m \subset^* U$ for all but finitely many $m$.
  have hClaim5 : ∀ U ∈ tau_stage μ, q ∈ U → ∃ M_U : ℕ, ∀ m ≥ M_U, (I_good m \ U).Finite := by
    intro U hU hqU
    obtain ⟨⟨β, hβμ⟩, hUβ⟩ := (mem_tau_stage_limit hμ_lim).mp hU
    obtain ⟨j₀, hβj⟩ := (lt_ciSup_iff ⟨Cardinal.boundingNumber.ord,
      fun _ ⟨j, hj⟩ ↦ hj ▸ (ζ_step j).2.le⟩).mp hβμ
    have hUj : U ∈ tau_stage (ζ_step j₀) := tau_stage_sub hβj.le hUβ
    refine ⟨j₀, fun m hm ↦ ?_⟩
    have hjm_lt : (ζ_step j₀).1 < (μ_k (idx m)).1 :=
      (hζ_mono.monotone (hm.trans (hidx_mono.id_le m))).trans_lt (hζ_lt_μk (idx m))
    exact ((seqConvergesIn_iff.mp (hIk_conv (idx m))).2 U
      (tau_stage_sub hjm_lt.le hUj) hqU).subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  -- Diagonalize over $\{U \in \tau_\mu : q \in U\}$ using $|\tau_\mu| < \mathfrak{b}$.
  let U_Idx := {U : Set ℚ // U ∈ tau_stage μ ∧ q ∈ U}
  have hU_card : #U_Idx < Cardinal.lift.{0} Cardinal.boundingNumber := by
    rw [Cardinal.lift_id]
    exact (Cardinal.mk_le_of_injective
      (f := fun u : U_Idx ↦ (⟨u.1, u.2.1⟩ : tau_stage μ))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).trans_lt (card_tau_stage_lt μ)
  have hI_good_coe_inf : ∀ m : ℕ, Infinite (I_good m) := fun m ↦
    Set.infinite_coe_iff.mpr (hI_good_inf m)
  let e_m : ∀ m : ℕ, ℕ ↪ I_good m := fun m ↦ Infinite.natEmbedding (I_good m)
  let boundU : U_Idx → ℕ → ℕ := fun u m ↦
    if hfin : (I_good m \ u.1).Finite then
      ((hfin.preimage (Subtype.val_injective.comp (e_m m).injective).injOn).toFinset.sup id) + 1
    else 0
  obtain ⟨g_diag, hg_diag⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber boundU hU_card
  let s_seq : ℕ → ℚ := fun m ↦ (e_m m (g_diag m)).1
  let S : Set ℚ := Set.range s_seq
  have hS_A : S ⊆ A := by rintro _ ⟨m, rfl⟩; exact hIk_A (idx m) (e_m m (g_diag m)).2.1
  have hS_Iset : S ⊆ I_set q (fHat_stage μ) := by
    rintro _ ⟨m, rfl⟩; exact hI_good_Iset_μ m (e_m m (g_diag m)).2
  have hS_mismatch : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
      ∃ i : ℕ, ∃ (h1 : i < (phiMap (s_seq m₁)).length)
        (h2 : i < (phiMap (s_seq m₂)).length),
        (phiMap (s_seq m₁))[i]'h1 ≠ (phiMap (s_seq m₂))[i]'h2 := by
    intro m₁ m₂ hlt
    obtain ⟨l₁, hl₁⟩ := (hIk_chain (idx m₁)).1 ⟨s_seq m₁, (e_m m₁ (g_diag m₁)).2.1, rfl⟩
    obtain ⟨l₂, hl₂⟩ := (hIk_chain (idx m₂)).1 ⟨s_seq m₂, (e_m m₂ (g_diag m₂)).2.1, rfl⟩
    have hl₁_gt : nSeq m₁ < l₁ := by
      have hlen := congr_arg List.length hl₁; simp only [branchPrefix_length] at hlen
      exact hlen ▸ (e_m m₁ (g_diag m₁)).2.2.1
    have hl₂_gt : nSeq m₂ < l₂ := by
      have hlen := congr_arg List.length hl₂; simp only [branchPrefix_length] at hlen
      exact hlen ▸ (e_m m₂ (g_diag m₂)).2.2.1
    have hidx_lt : nSeq m₁ < nSeq m₂ := hnSeq_mono hlt
    have h1 : nSeq m₁ < (phiMap (s_seq m₁)).length := by
      rw [← hl₁, branchPrefix_length]; exact hl₁_gt
    have h2 : nSeq m₁ < (phiMap (s_seq m₂)).length := by
      rw [← hl₂, branchPrefix_length]; exact hidx_lt.trans hl₂_gt
    refine ⟨nSeq m₁, h1, h2, fun heq ↦ ?_⟩
    simp only [← hl₁, ← hl₂, branchPrefix_getElem] at heq
    exact hnSeq_ne m₁ (heq.trans (hnSeq_eq m₂ (nSeq m₁) hidx_lt))
  have hS_ach : IsPrefixAntiChain (phiMap '' S) := by
    rw [isPrefixAntiChain_iff]
    rintro _ ⟨_, ⟨m₁, rfl⟩, rfl⟩ _ ⟨_, ⟨m₂, rfl⟩, rfl⟩ hne hpref
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · obtain ⟨i, h1, _, hneq⟩ := hS_mismatch hlt
      exact hneq (List.IsPrefix.getElem hpref h1)
    · exact hne rfl
    · obtain ⟨i, _, h2, hneq⟩ := hS_mismatch hgt
      exact hneq (List.IsPrefix.getElem hpref h2).symm
  have hs_inj : Function.Injective s_seq := by
    intro m₁ m₂ heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨i, h1, h2, hneq⟩ := hS_mismatch hlt
      exact hneq (by simp only [heq])
    · obtain ⟨i, h1, h2, hneq⟩ := hS_mismatch hgt
      exact hneq (by simp only [heq])
  have hS_conv_μ : SeqConvergesIn (tau_stage μ) S q := by
    refine seqConvergesIn_iff.mpr ⟨Set.infinite_range_of_injective hs_inj, fun U hU hqU ↦ ?_⟩
    obtain ⟨M₁, hM₁⟩ := hClaim5 U hU hqU
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (hg_diag ⟨U, hU, hqU⟩)
    refine ((Finset.finite_toSet (Finset.range (max M₁ M₂))).image s_seq).subset ?_
    rintro _ ⟨⟨m, rfl⟩, hsU⟩
    by_cases hm : m < max M₁ M₂
    · exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), rfl⟩
    · exfalso
      have hfin := hM₁ m ((le_max_left M₁ M₂).trans (Nat.not_lt.mp hm))
      have hle : boundU ⟨U, hU, hqU⟩ m ≤ g_diag m :=
        hM₂ m ((le_max_right M₁ M₂).trans (Nat.not_lt.mp hm))
      dsimp only [boundU] at hle
      rw [dite_eq_left hfin] at hle
      have hnot_mem : g_diag m ∈
          (hfin.preimage (Subtype.val_injective.comp (e_m m).injective).injOn).toFinset := by
        rw [Set.Finite.mem_toFinset]; exact ⟨(e_m m (g_diag m)).2, hsU⟩
      have hsup : g_diag m ≤
          (hfin.preimage (Subtype.val_injective.comp (e_m m).injective).injOn).toFinset.sup id :=
        Finset.le_sup (f := id) hnot_mem
      omega
  have hS_conv_b : SeqConvergesIn tau_b S q :=
    seqConvergesIn_tau_b_of_tau_stage hS_Iset hS_conv_μ fun ξ _ ↦
      finite_inter_badBranch_of_antichain hS_ach ξ
  exact seqConvergesIn_imp_mem_seqClosure isClopenBasis_tau_b hS_conv_b hS_A

/-- **Theorem 3** (`Hseparable.tex:95-97, 900-903`): if $\mathfrak{p} = \mathfrak{b}$, there
exists a countable, Hausdorff, zero-dimensional Fréchet–Urysohn space that is not
$H$-separable and has $\pi$-weight $\mathfrak{b}$. -/
theorem exists_countable_frechetUrysohn_not_isHSeparable_piWeight_boundingNumber
    (hpb : Cardinal.pseudointersectionNumber = Cardinal.boundingNumber) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Countable X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧ FrechetUrysohnSpace X ∧
      ¬ Topology.IsHSeparableSpace X ∧ TopologicalSpace.piWeight X = Cardinal.boundingNumber :=
  ⟨ℚ, basisTopology tau_b, inferInstance,
    isClopenBasis_tau_b.t2Space_of_tau0_subset tau0_sub_tau_b,
    isClopenBasis_tau_b.zeroDimensionalSpace,
    frechetUrysohnSpace_tau_b hpb,
    not_isHSeparableSpace_tau_b,
    piWeight_tau_b_eq⟩

/-- **Corollary 4** (`Hseparable.tex:99-101`): if $\mathfrak{c} \le \aleph_2$,
there exists a countable, Hausdorff, zero-dimensional Fréchet–Urysohn space that is not
$H$-separable and has $\pi$-weight $\mathfrak{b}$. -/
theorem exists_countable_frechetUrysohn_not_isHSeparable_piWeight_b_of_c_le_alephTwo
    (hc : Cardinal.continuum ≤ Cardinal.aleph.{0} 2) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Countable X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧ FrechetUrysohnSpace X ∧
      ¬ Topology.IsHSeparableSpace X ∧ TopologicalSpace.piWeight X = Cardinal.boundingNumber := by
  by_cases hpb : Cardinal.pseudointersectionNumber = Cardinal.boundingNumber
  · exact exists_countable_frechetUrysohn_not_isHSeparable_piWeight_boundingNumber hpb
  · have hlt : Cardinal.pseudointersectionNumber < Cardinal.boundingNumber :=
      lt_of_le_of_ne Topology.pseudointersectionNumber_le_boundingNumber hpb
    have h1 : Cardinal.aleph.{0} 1 ≤ Cardinal.pseudointersectionNumber :=
      Cardinal.succ_aleph0 ▸ Order.succ_le_of_lt Cardinal.aleph0_lt_pseudointersectionNumber
    have h2 : Cardinal.aleph.{0} 2 ≤ Cardinal.boundingNumber := by
      have hs := Order.succ_le_of_lt (h1.trans_lt hlt)
      rwa [Cardinal.succ_aleph, one_add_one_eq_two] at hs
    have hbc : Cardinal.boundingNumber = Cardinal.continuum :=
      le_antisymm Cardinal.boundingNumber_le_continuum (hc.trans h2)
    obtain ⟨X, hX, hcnt, ht2, hzd, hfu, hnh, hpi⟩ :=
      exists_countable_frechetUrysohn_not_isHSeparable_piWeight_continuum hbc
    exact ⟨X, hX, hcnt, ht2, hzd, hfu, hnh, hpi.trans hbc.symm⟩

end

end Papers.arxiv_2509_22590
