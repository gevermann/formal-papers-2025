module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2504_03320.RazborovEncode
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2504_03320

open Finset PMatch

section SwitchingCounting

variable {m : ℕ}

/-- Fixed-`(K, C)` Razborov injection bound in pure `ℕ`. -/
theorem card_bad_KC_le (D : List (PMatch m)) (t ℓ _s K C : ℕ)
    (ht : 1 ≤ t) (hK : K + C ≤ ℓ) (_hℓm : ℓ ≤ m)
    [DecidablePred fun ρ : PMatch m =>
      ∃ (ρ_end : PMatch m) (st : List (PMatch m × PMatch m)),
        StageTrace D t ρ ρ_end st ∧
        (st.map fun sb => sb.1.card).sum = K ∧
        (st.map fun sb => sb.2.card - sb.1.card).sum = C ∧
        st.length ≤ K] :
    let badKC := (matchings m ℓ).filter fun ρ =>
      ∃ (ρ_end : PMatch m) (st : List (PMatch m × PMatch m)),
        StageTrace D t ρ ρ_end st ∧
        (st.map fun sb => sb.1.card).sum = K ∧
        (st.map fun sb => sb.2.card - sb.1.card).sum = C ∧
        st.length ≤ K
    badKC.card ≤ (matchings m (ℓ - (K + C))).card * ((4 * t ^ 2) ^ K * (m + 1) ^ C) := by
  intro badKC
  have hcode : ∀ ρ ∈ badKC,
      ∃ x : { r // r ∈ matchings m (ℓ - (K + C)) } × PackedAux m t K C,
        decodeTrace D K x.1.1 (unpackAux x.2) = some ρ := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    rcases hρ with ⟨hρm, ρ_end, st, htr, hsumK, hsumC, hlenK⟩
    have hρcard : ρ.card + ℓ = m := (Finset.mem_filter.mp hρm).2
    obtain ⟨rem, entries, hdisj, hdom_r, _, hlen_e, hext_e, hdec⟩ :=
      stageTrace_encode_decode htr
    have hsum_b : (st.map fun sb => sb.2.card).sum = K + C := by
      have hgen : ∀ {ρa ρb : PMatch m} {l : List (PMatch m × PMatch m)},
          StageTrace D t ρa ρb l →
          (l.map fun sb => sb.1.card).sum + (l.map fun sb => sb.2.card - sb.1.card).sum =
            (l.map fun sb => sb.2.card).sum := by
        intro ρa ρb l hl
        induction hl with
        | nil _ => simp
        | cons _ _ _ _ _ hsc _ _ ih =>
          have hle := hsc.card_le_left
          simp only [List.map_cons, List.sum_cons]; omega
      rw [← hgen htr, hsumK, hsumC]
    have hrem_card : rem.card = K + C := by
      have hcard_end := htr.card_eq
      have hρend_ext := htr.extends
      have hsd := sdiff_disjoint_of_consistent (Consistent.of_extends hρend_ext (.refl ρ_end))
      have hu := union_sdiff_eq_of_extends hρend_ext
      have hcu := hsd.card_union
      rw [hu, hcard_end, hsum_b] at hcu
      rw [PMatch.card_eq, hdom_r, ← PMatch.card_eq]
      omega
    let ρstar := ρ.union rem hdisj.consistent
    have hρstar_mem : ρstar ∈ matchings m (ℓ - (K + C)) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdisj.card_union, hrem_card]; omega
    obtain ⟨a, ha⟩ := unpackAux_pack ht entries
    have hKe : entries.length = K := by rw [hlen_e, hsumK]
    have hCe : (entries.filter fun e => e.partner.isRight).length = C := by rw [hext_e, hsumC]
    let a' : PackedAux m t K C := hCe ▸ hKe ▸ a
    have ha' : unpackAux a' = entries := by
      cases hKe; cases hCe; exact ha
    refine ⟨(⟨ρstar, hρstar_mem⟩, a'), ?_⟩
    rw [ha']
    exact hdec K hlenK
  choose f hf using fun (ρ : { r // r ∈ badKC }) => hcode ρ.1 ρ.2
  have hinj : Function.Injective f := by
    intro r₁ r₂ hEq
    have h1 := hf r₁
    have h2 := hf r₂
    rw [hEq] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  calc badKC.card = Fintype.card { r // r ∈ badKC } := (Fintype.card_coe badKC).symm
    _ ≤ Fintype.card ({ r // r ∈ matchings m (ℓ - (K + C)) } × PackedAux m t K C) :=
        Fintype.card_le_of_injective f hinj
    _ = (matchings m (ℓ - (K + C))).card * ((4 * t ^ 2) ^ K * (m + 1) ^ C) := by
        rw [Fintype.card_prod, Fintype.card_coe, card_packedAux]

/-- Main PHP Switching Lemma counting inequality in pure `ℕ` (zero division):
for `D` a `t`-DNF (`1 ≤ t`, `1 ≤ ℓ`, `s + 2 * t ≤ ℓ`, `2 * ℓ ≤ m`, `64 * t^2 * ℓ^4 ≤ m`),
`#(bad) * m^(s/2) ≤ #(matchings m ℓ) * (s + 2 * t)^2 * (64 * t^2 * ℓ^4)^(s/2)`. -/
theorem card_bad_canonTree_le (D : List (PMatch m)) (t ℓ s : ℕ)
    (hD : ∀ π ∈ D, π.card ≤ t) (ht : 1 ≤ t) (hℓ1 : 1 ≤ ℓ)
    (hcap : s + 2 * t ≤ ℓ) (h2ℓ : 2 * ℓ ≤ m) (hsmall : 64 * t ^ 2 * ℓ ^ 4 ≤ m) :
    ((matchings m ℓ).filter fun ρ => s ≤ (canonTree D ρ).depth).card * m ^ (s / 2) ≤
      (matchings m ℓ).card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) := by
  classical
  set bad := (matchings m ℓ).filter fun ρ => s ≤ (canonTree D ρ).depth
  let badKC (K C : ℕ) : Finset (PMatch m) :=
    (matchings m ℓ).filter fun ρ =>
      ∃ (ρ_end : PMatch m) (st : List (PMatch m × PMatch m)),
        StageTrace D t ρ ρ_end st ∧
        (st.map fun sb => sb.1.card).sum = K ∧
        (st.map fun sb => sb.2.card - sb.1.card).sum = C ∧
        st.length ≤ K
  let idxSet : Finset (ℕ × ℕ) :=
    ((range (s + 2 * t)) ×ˢ (range (s + 2 * t))).filter fun kc =>
      kc.2 ≤ kc.1 ∧ s / 2 ≤ kc.1 ∧ kc.1 + kc.2 < s + 2 * t
  have hsub : bad ⊆ idxSet.biUnion fun kc => badKC kc.1 kc.2 := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    rcases hρ with ⟨hρm, hdep⟩
    obtain ⟨ρ_end, st, htr, hge, hlt⟩ := exists_deep_trace hD ht hcap (by omega) hρm hdep
    let K := (st.map fun sb => sb.1.card).sum
    let C := (st.map fun sb => sb.2.card - sb.1.card).sum
    have hprops : C ≤ K ∧ K + C = (st.map fun sb => sb.2.card).sum ∧ st.length ≤ K := by
      have hgen : ∀ {ρa ρb : PMatch m} {l : List (PMatch m × PMatch m)},
          StageTrace D t ρa ρb l →
          (l.map fun sb => sb.2.card - sb.1.card).sum ≤ (l.map fun sb => sb.1.card).sum ∧
          (l.map fun sb => sb.1.card).sum + (l.map fun sb => sb.2.card - sb.1.card).sum =
            (l.map fun sb => sb.2.card).sum ∧
          l.length ≤ (l.map fun sb => sb.1.card).sum := by
        intro ρa ρb l hl
        induction hl with
        | nil _ => simp
        | cons _ _ _ hσpos _ hsc _ _ ih =>
          have h1 := hsc.card_le_left
          have h2 := hsc.card_le_two_mul
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact hgen htr
    rw [Finset.mem_biUnion]
    refine ⟨(K, C), ?_, ?_⟩
    · simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, hprops.1, by omega, by omega⟩
    · simp only [badKC, Finset.mem_filter]
      exact ⟨hρm, ρ_end, st, htr, rfl, rfl, hprops.2.2⟩
  -- Bound each `(K, C) ∈ idxSet`
  have hperKC : ∀ kc ∈ idxSet,
      (badKC kc.1 kc.2).card * m ^ (s / 2) ≤
        (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) := by
    intro ⟨K, C⟩ hkc
    simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkc
    rcases hkc with ⟨_, hCK, hsK, hKC_lt⟩
    have hKC_le : K + C ≤ ℓ := by omega
    have hℓm : ℓ ≤ m := by omega
    have h1 := card_bad_KC_le D t ℓ s K C ht hKC_le hℓm
    have h2 := card_matchings_sub_mul_le m ℓ (K + C) hKC_le hℓm
    have hml_pos : 0 < m - ℓ + 1 := by omega
    have hm1_le : m + 1 ≤ 2 * (m - ℓ + 1) := by omega
    have hm_le : m ≤ 2 * (m - ℓ + 1) := by omega
    have hℓp1 : ℓ + 1 ≤ 2 * ℓ := by omega
    have hstep1 : (badKC K C).card * (m - ℓ + 1) ^ (K + C) ≤
        (matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) * ((4 * t ^ 2) ^ K * (m + 1) ^ C) := by
      calc (badKC K C).card * (m - ℓ + 1) ^ (K + C)
          ≤ ((matchings m (ℓ - (K + C))).card * ((4 * t ^ 2) ^ K * (m + 1) ^ C)) *
              (m - ℓ + 1) ^ (K + C) := Nat.mul_le_mul_right _ h1
        _ = ((matchings m (ℓ - (K + C))).card * (m - ℓ + 1) ^ (K + C)) *
              ((4 * t ^ 2) ^ K * (m + 1) ^ C) := by ring
        _ ≤ ((matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C)) *
              ((4 * t ^ 2) ^ K * (m + 1) ^ C) := Nat.mul_le_mul_right _ h2
        _ = (matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) *
              ((4 * t ^ 2) ^ K * (m + 1) ^ C) := by ring
    have hstep2 : (badKC K C).card * (m - ℓ + 1) ^ K ≤
        (matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) * ((4 * t ^ 2) ^ K * 2 ^ C) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hml_pos (n := C))
      calc ((badKC K C).card * (m - ℓ + 1) ^ K) * (m - ℓ + 1) ^ C
          = (badKC K C).card * (m - ℓ + 1) ^ (K + C) := by rw [pow_add]; ring
        _ ≤ (matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) *
              ((4 * t ^ 2) ^ K * (m + 1) ^ C) := hstep1
        _ ≤ (matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) *
              ((4 * t ^ 2) ^ K * (2 * (m - ℓ + 1)) ^ C) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm1_le C))
        _ = ((matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) * ((4 * t ^ 2) ^ K * 2 ^ C)) *
              (m - ℓ + 1) ^ C := by
            have hmp : (2 * (m - ℓ + 1)) ^ C = 2 ^ C * (m - ℓ + 1) ^ C := mul_pow _ _ _
            rw [hmp]; ring
    have hℓ_base : ℓ * (ℓ + 1) ≤ 2 * ℓ ^ 2 := by nlinarith
    have hℓ_pow : (ℓ * (ℓ + 1)) ^ (K + C) ≤ (4 * ℓ ^ 4) ^ K := by
      have hpos : 1 ≤ 2 * ℓ ^ 2 := by nlinarith
      calc (ℓ * (ℓ + 1)) ^ (K + C)
          ≤ (2 * ℓ ^ 2) ^ (K + C) := Nat.pow_le_pow_left hℓ_base _
        _ ≤ (2 * ℓ ^ 2) ^ (2 * K) := Nat.pow_le_pow_right hpos (by omega)
        _ = ((2 * ℓ ^ 2) ^ 2) ^ K := by rw [pow_mul]
        _ = (4 * ℓ ^ 4) ^ K := by congr 1; ring
    have h2C : 2 ^ C ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hCK
    have hstep3 : (badKC K C).card * m ^ K ≤
        (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ K := by
      calc (badKC K C).card * m ^ K
          ≤ (badKC K C).card * (2 * (m - ℓ + 1)) ^ K :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le K)
        _ = ((badKC K C).card * (m - ℓ + 1) ^ K) * 2 ^ K := by rw [mul_pow]; ring
        _ ≤ ((matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ (K + C) * ((4 * t ^ 2) ^ K * 2 ^ C)) *
              2 ^ K := Nat.mul_le_mul_right _ hstep2
        _ ≤ ((matchings m ℓ).card * (4 * ℓ ^ 4) ^ K * ((4 * t ^ 2) ^ K * 2 ^ K)) * 2 ^ K := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ hℓ_pow) (Nat.mul_le_mul_left _ h2C))
        _ = (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ K := by
            have h64 : (4 * ℓ ^ 4) ^ K * ((4 * t ^ 2) ^ K * 2 ^ K) * 2 ^ K =
                (64 * t ^ 2 * ℓ ^ 4) ^ K := by
              rw [← mul_assoc, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
            calc (matchings m ℓ).card * (4 * ℓ ^ 4) ^ K * ((4 * t ^ 2) ^ K * 2 ^ K) * 2 ^ K
                = (matchings m ℓ).card * ((4 * ℓ ^ 4) ^ K * ((4 * t ^ 2) ^ K * 2 ^ K) * 2 ^ K) := by
                  ring
              _ = (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ K := by rw [h64]
    have hm_pos : 0 < m := by omega
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hm_pos (n := K - s / 2))
    have hsplit : s / 2 + (K - s / 2) = K := by omega
    calc ((badKC K C).card * m ^ (s / 2)) * m ^ (K - s / 2)
        = (badKC K C).card * m ^ K := by rw [mul_assoc, ← pow_add, hsplit]
      _ ≤ (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ K := hstep3
      _ = (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) *
            (64 * t ^ 2 * ℓ ^ 4) ^ (K - s / 2) := by
          symm; rw [mul_assoc, ← pow_add, hsplit]
      _ ≤ ((matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) * m ^ (K - s / 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _)
  -- Union bound over `idxSet`
  have hidx_card : idxSet.card ≤ (s + 2 * t) ^ 2 := by
    calc idxSet.card
        ≤ ((range (s + 2 * t)) ×ˢ (range (s + 2 * t))).card := Finset.card_filter_le _ _
      _ = (s + 2 * t) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
  calc bad.card * m ^ (s / 2)
      ≤ (idxSet.biUnion fun kc => badKC kc.1 kc.2).card * m ^ (s / 2) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ kc ∈ idxSet, (badKC kc.1 kc.2).card) * m ^ (s / 2) :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ kc ∈ idxSet, (badKC kc.1 kc.2).card * m ^ (s / 2) := Finset.sum_mul _ _ _
    _ ≤ ∑ _kc ∈ idxSet, (matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) :=
        Finset.sum_le_sum hperKC
    _ = idxSet.card * ((matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ (s + 2 * t) ^ 2 * ((matchings m ℓ).card * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) :=
        Nat.mul_le_mul_right _ hidx_card
    _ = (matchings m ℓ).card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) := by ring

/-- Multi-DNF PHP Switching Lemma: if a family `F` of `t`-DNFs is small enough, there exists
a partial matching `ρ ∈ matchings m ℓ` simultaneously collapsing `canonTree D ρ` to depth `< s`
for all `D ∈ F`. -/
theorem exists_good_matching_family (F : Finset (List (PMatch m))) (t ℓ s : ℕ)
    (hF : ∀ D ∈ F, ∀ π ∈ D, π.card ≤ t) (ht : 1 ≤ t) (hℓ1 : 1 ≤ ℓ)
    (hcap : s + 2 * t ≤ ℓ) (h2ℓ : 2 * ℓ ≤ m) (hsmall : 64 * t ^ 2 * ℓ ^ 4 ≤ m)
    (hunion : F.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) < m ^ (s / 2)) :
    ∃ ρ ∈ matchings m ℓ, ∀ D ∈ F, (canonTree D ρ).depth < s := by
  let badAll := F.biUnion fun D =>
    (matchings m ℓ).filter fun ρ => s ≤ (canonTree D ρ).depth
  have hbad_sub : badAll ⊆ matchings m ℓ := by
    intro ρ hρ
    rw [Finset.mem_biUnion] at hρ
    rcases hρ with ⟨D, _, hD⟩
    exact (Finset.mem_filter.mp hD).1
  have hbad_lt : badAll.card < (matchings m ℓ).card := by
    have hpos_m : 0 < m ^ (s / 2) := Nat.pow_pos (by omega)
    have hpos_card : 0 < (matchings m ℓ).card := card_matchings_pos m ℓ (by omega)
    by_contra hge
    push Not at hge
    have h1 : (matchings m ℓ).card * m ^ (s / 2) ≤ badAll.card * m ^ (s / 2) :=
      Nat.mul_le_mul_right _ hge
    have h2 : badAll.card * m ^ (s / 2) ≤
        F.card * ((matchings m ℓ).card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) := by
      calc badAll.card * m ^ (s / 2)
          ≤ (∑ D ∈ F, ((matchings m ℓ).filter fun ρ => s ≤ (canonTree D ρ).depth).card) *
              m ^ (s / 2) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ D ∈ F, ((matchings m ℓ).filter fun ρ => s ≤ (canonTree D ρ).depth).card *
              m ^ (s / 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ _D ∈ F, (matchings m ℓ).card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) :=
            Finset.sum_le_sum fun D hD =>
              card_bad_canonTree_le D t ℓ s (hF D hD) ht hℓ1 hcap h2ℓ hsmall
        _ = F.card * ((matchings m ℓ).card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) := by
            rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have h3 : (matchings m ℓ).card * m ^ (s / 2) ≤
        (matchings m ℓ).card * (F.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) := by
      calc (matchings m ℓ).card * m ^ (s / 2)
          ≤ F.card * ((matchings m ℓ).card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) :=
            le_trans h1 h2
        _ = (matchings m ℓ).card * (F.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)) := by
            ring
    have h4 := Nat.le_of_mul_le_mul_left h3 hpos_card
    omega
  have hne : ((matchings m ℓ) \ badAll).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hbad_sub]; omega
  rcases hne with ⟨ρ, hρ⟩
  rw [Finset.mem_sdiff] at hρ
  refine ⟨ρ, hρ.1, fun D hD => ?_⟩
  by_contra hge
  push Not at hge
  apply hρ.2
  rw [Finset.mem_biUnion]
  exact ⟨D, hD, Finset.mem_filter.mpr ⟨hρ.1, hge⟩⟩

end SwitchingCounting

/-! ## Relativized Switching Lemma (extending any base matching `ρ₀`) -/

section RelativizedSwitching

variable {m : ℕ}

/-- Lift a partial matching `σ` on the free vertices of `ρ₀` to an extension of `ρ₀`. -/
@[expose] def liftMatch (ρ₀ : PMatch m) {m₀ : ℕ}
    (eP : Fin (m₀ + 1) ≃ { p // p ∈ ρ₀.freePigeons })
    (eH : Fin m₀ ≃ { h // h ∈ ρ₀.freeHoles })
    (σ : PMatch m₀) : PMatch m where
  toFun p :=
    if hp : p ∈ ρ₀.freePigeons then
      (σ.toFun (eP.symm ⟨p, hp⟩)).map fun j => (eH j).1
    else ρ₀.toFun p
  inj p₁ p₂ h h1 h2 := by
    by_cases hp1 : p₁ ∈ ρ₀.freePigeons <;> by_cases hp2 : p₂ ∈ ρ₀.freePigeons
    · simp only [hp1, hp2, ↓reduceDIte] at h1 h2
      cases hv1 : σ.toFun (eP.symm ⟨p₁, hp1⟩) with
      | none => simp [hv1] at h1
      | some j₁ =>
        cases hv2 : σ.toFun (eP.symm ⟨p₂, hp2⟩) with
        | none => simp [hv2] at h2
        | some j₂ =>
          simp only [hv1, hv2, Option.map_some, Option.some.injEq] at h1 h2
          have hj : j₁ = j₂ := eH.injective (Subtype.ext (h1.trans h2.symm))
          subst hj
          have hi := σ.inj _ _ j₁ hv1 hv2
          exact congrArg Subtype.val (eP.symm.injective hi)
    · simp only [hp1, hp2, ↓reduceDIte] at h1 h2
      cases hv1 : σ.toFun (eP.symm ⟨p₁, hp1⟩) with
      | none => simp [hv1] at h1
      | some j₁ =>
        simp only [hv1, Option.map_some, Option.some.injEq] at h1
        have hfree : h ∈ ρ₀.freeHoles := h1 ▸ (eH j₁).2
        rw [PMatch.mem_freeHoles_iff, PMatch.inv_eq_none_iff] at hfree
        exact False.elim (hfree p₂ h2)
    · simp only [hp1, hp2, ↓reduceDIte] at h1 h2
      cases hv2 : σ.toFun (eP.symm ⟨p₂, hp2⟩) with
      | none => simp [hv2] at h2
      | some j₂ =>
        simp only [hv2, Option.map_some, Option.some.injEq] at h2
        have hfree : h ∈ ρ₀.freeHoles := h2 ▸ (eH j₂).2
        rw [PMatch.mem_freeHoles_iff, PMatch.inv_eq_none_iff] at hfree
        exact False.elim (hfree p₁ h1)
    · simp only [hp1, hp2, ↓reduceDIte] at h1 h2
      exact ρ₀.inj p₁ p₂ h h1 h2

/-- Project a partial matching `π` onto the free vertices of `ρ₀`. -/
@[expose] def projMatch (ρ₀ : PMatch m) {m₀ : ℕ}
    (eP : Fin (m₀ + 1) ≃ { p // p ∈ ρ₀.freePigeons })
    (eH : Fin m₀ ≃ { h // h ∈ ρ₀.freeHoles })
    (π : PMatch m) : PMatch m₀ where
  toFun i :=
    match π.toFun (eP i).1 with
    | none => none
    | some h =>
      if hh : h ∈ ρ₀.freeHoles then some (eH.symm ⟨h, hh⟩) else none
  inj i₁ i₂ j h1 h2 := by
    cases hv1 : π.toFun (eP i₁).1 with
    | none => simp [hv1] at h1
    | some h₁ =>
      cases hv2 : π.toFun (eP i₂).1 with
      | none => simp [hv2] at h2
      | some h₂ =>
        simp only [hv1, hv2] at h1 h2
        split_ifs at h1 h2 with hh1 hh2
        have hEq : eH.symm ⟨h₁, hh1⟩ = eH.symm ⟨h₂, hh2⟩ :=
          Option.some.inj (h1.trans h2.symm)
        have hheq : h₁ = h₂ := congrArg Subtype.val (eH.symm.injective hEq)
        subst hheq
        have hpeq := π.inj _ _ h₁ hv1 hv2
        exact eP.injective (Subtype.ext hpeq)

/-- Lift a `PHPTree m₀` on the free vertices of `ρ₀` to a `PHPTree m`. -/
@[expose] def liftTree (ρ₀ : PMatch m) {m₀ : ℕ}
    (eP : Fin (m₀ + 1) ≃ { p // p ∈ ρ₀.freePigeons })
    (eH : Fin m₀ ≃ { h // h ∈ ρ₀.freeHoles }) : PHPTree m₀ → PHPTree m
  | .leaf b => .leaf b
  | .queryPigeon i ch =>
    .queryPigeon (eP i).1 fun h =>
      if hh : h ∈ ρ₀.freeHoles then liftTree ρ₀ eP eH (ch (eH.symm ⟨h, hh⟩))
      else .leaf false
  | .queryHole j ch =>
    .queryHole (eH j).1 fun p =>
      if hp : p ∈ ρ₀.freePigeons then liftTree ρ₀ eP eH (ch (eP.symm ⟨p, hp⟩))
      else .leaf false

theorem depth_liftTree_le (ρ₀ : PMatch m) {m₀ : ℕ}
    (eP : Fin (m₀ + 1) ≃ { p // p ∈ ρ₀.freePigeons })
    (eH : Fin m₀ ≃ { h // h ∈ ρ₀.freeHoles }) (T : PHPTree m₀) :
    (liftTree ρ₀ eP eH T).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | queryPigeon i ch ih =>
    simp only [liftTree, PHPTree.depth]
    refine Nat.add_le_add_left (Finset.sup_le fun h _ => ?_) 1
    split_ifs with hh
    · exact le_trans (ih _) (Finset.le_sup (f := fun j => (ch j).depth) (mem_univ _))
    · simp [PHPTree.depth]
  | queryHole j ch ih =>
    simp only [liftTree, PHPTree.depth]
    refine Nat.add_le_add_left (Finset.sup_le fun p _ => ?_) 1
    split_ifs with hp
    · exact le_trans (ih _) (Finset.le_sup (f := fun i => (ch i).depth) (mem_univ _))
    · simp [PHPTree.depth]

theorem reachesLeaf_liftTree_iff (ρ₀ : PMatch m) {m₀ : ℕ}
    (eP : Fin (m₀ + 1) ≃ { p // p ∈ ρ₀.freePigeons })
    (eH : Fin m₀ ≃ { h // h ∈ ρ₀.freeHoles }) (T : PHPTree m₀)
    {τ : PMatch m} (hext : τ.Extends ρ₀) {b : Bool} :
    (liftTree ρ₀ eP eH T).ReachesLeaf τ b ↔
      T.ReachesLeaf (projMatch ρ₀ eP eH τ) b := by
  induction T with
  | leaf b' =>
    constructor <;> (intro h; cases h; exact .leaf)
  | queryPigeon i ch ih =>
    simp only [liftTree]
    constructor
    · intro hr
      cases hr with
      | @queryPigeon _ _ _ h _ hτp hr' =>
        have hh : h ∈ ρ₀.freeHoles := by
          rw [PMatch.mem_freeHoles_iff, PMatch.inv_eq_none_iff]
          intro p' hp'
          have hpeq := τ.inj p' (eP i).1 h (hext p' h hp') hτp
          subst hpeq
          have hfree := (PMatch.mem_freePigeons_iff ρ₀ _).mp (eP i).2
          rw [hfree] at hp'; exact nomatch hp'
        simp only [hh, ↓reduceDIte] at hr'
        have hproj : (projMatch ρ₀ eP eH τ).toFun i = some (eH.symm ⟨h, hh⟩) := by
          simp only [projMatch, hτp, hh, ↓reduceDIte]
        exact .queryPigeon hproj ((ih _).mp hr')
    · intro hr
      cases hr with
      | @queryPigeon _ _ _ j _ hpj hr' =>
        simp only [projMatch] at hpj
        cases hτp : τ.toFun (eP i).1 with
        | none => simp [hτp] at hpj
        | some h =>
          simp only [hτp] at hpj
          split_ifs at hpj with hh
          rcases Option.some.inj hpj with rfl
          refine .queryPigeon hτp ?_
          simp only [hh, ↓reduceDIte]
          exact (ih _).mpr hr'
  | queryHole j ch ih =>
    simp only [liftTree]
    constructor
    · intro hr
      cases hr with
      | @queryHole _ _ _ p _ hτp hr' =>
        have hp : p ∈ ρ₀.freePigeons := by
          rw [PMatch.mem_freePigeons_iff]
          cases hv : ρ₀.toFun p with
          | none => rfl
          | some h' =>
            have hEq := Option.some.inj ((hext p h' hv).symm.trans hτp)
            subst hEq
            have hfree := (PMatch.mem_freeHoles_iff ρ₀ _).mp (eH j).2
            exact False.elim ((ρ₀.inv_eq_none_iff _).mp hfree p hv)
        simp only [hp, ↓reduceDIte] at hr'
        have hproj : (projMatch ρ₀ eP eH τ).toFun (eP.symm ⟨p, hp⟩) = some j := by
          simp only [projMatch, Equiv.apply_symm_apply, hτp, (eH j).2, ↓reduceDIte,
            Subtype.coe_eta, Equiv.symm_apply_apply]
        exact .queryHole hproj ((ih _).mp hr')
    · intro hr
      cases hr with
      | @queryHole _ _ _ i _ hpi hr' =>
        simp only [projMatch] at hpi
        cases hτp : τ.toFun (eP i).1 with
        | none => simp [hτp] at hpi
        | some h =>
          simp only [hτp] at hpi
          split_ifs at hpi with hh
          have hj : eH.symm ⟨h, hh⟩ = j := Option.some.inj hpi
          have hheq : h = (eH j).1 := by
            have := congrArg (fun x => (eH x).1) hj; simpa using this
          subst hheq
          refine .queryHole hτp ?_
          have hpi_free : (eP i).1 ∈ ρ₀.freePigeons := (eP i).2
          simp only [hpi_free, ↓reduceDIte]
          have heqi : eP.symm ⟨(eP i).1, hpi_free⟩ = i := eP.symm_apply_apply i
          rw [heqi]
          exact (ih _).mpr hr'

/-- Relativized multi-DNF PHP Switching Lemma extending any base partial matching `ρ₀`. -/
theorem exists_good_ext_family (ρ₀ : PMatch m) (F : Finset (List (PMatch m))) (t ℓ s : ℕ)
    (hF : ∀ D ∈ F, ∀ π ∈ D, π.card ≤ t) (ht : 1 ≤ t) (hℓ1 : 1 ≤ ℓ)
    (hcap : s + 2 * t ≤ ℓ) (h2ℓ : 2 * ℓ ≤ m - ρ₀.card)
    (hsmall : 64 * t ^ 2 * ℓ ^ 4 ≤ m - ρ₀.card)
    (hunion : F.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) <
      (m - ρ₀.card) ^ (s / 2)) :
    ∃ ρ : PMatch m,
      ρ.Extends ρ₀ ∧
      ρ.card + ℓ = m ∧
      ∀ D ∈ F, ∃ T : PHPTree m,
        T.depth < s ∧
        (∀ τ, τ.Extends ρ → T.ReachesLeaf τ true → ∃ π ∈ D, τ.Extends π) ∧
        (∀ τ, τ.Extends ρ → T.ReachesLeaf τ false → ∀ π ∈ D, ¬ τ.Consistent π) := by
  let m₀ := m - ρ₀.card
  have hm₀_p : Fintype.card { p // p ∈ ρ₀.freePigeons } = m₀ + 1 := by
    rw [Fintype.card_coe, ρ₀.card_freePigeons]; have := ρ₀.card_le; omega
  have hm₀_h : Fintype.card { h // h ∈ ρ₀.freeHoles } = m₀ := by
    rw [Fintype.card_coe, ρ₀.card_freeHoles]
  let eP : Fin (m₀ + 1) ≃ { p // p ∈ ρ₀.freePigeons } :=
    (Fintype.equivFinOfCardEq hm₀_p).symm
  let eH : Fin m₀ ≃ { h // h ∈ ρ₀.freeHoles } :=
    (Fintype.equivFinOfCardEq hm₀_h).symm
  let projDNF (D : List (PMatch m)) : List (PMatch m₀) :=
    (D.filter fun π => decide (ρ₀.Consistent π)).map (projMatch ρ₀ eP eH)
  let F' : Finset (List (PMatch m₀)) := F.image projDNF
  have hproj_card : ∀ π : PMatch m, (projMatch ρ₀ eP eH π).card ≤ π.card := by
    intro π
    refine Finset.card_le_card_of_injOn (fun i => (eP i).1) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, PMatch.mem_dom_iff] at hi ⊢
      rcases hi with ⟨j, hj⟩
      simp only [projMatch] at hj
      cases hv : π.toFun (eP i).1 with
      | none => simp [hv] at hj
      | some h => exact ⟨h, rfl⟩
    · intro i₁ _ i₂ _ hEq; exact eP.injective (Subtype.ext hEq)
  have hF' : ∀ D' ∈ F', ∀ π' ∈ D', π'.card ≤ t := by
    intro D' hD' π' hπ'
    rw [Finset.mem_image] at hD'
    rcases hD' with ⟨D, hD, rfl⟩
    simp only [projDNF, List.mem_map, List.mem_filter] at hπ'
    rcases hπ' with ⟨π, ⟨hπD, _⟩, rfl⟩
    exact le_trans (hproj_card π) (hF D hD π hπD)
  have hF'_card : F'.card ≤ F.card := Finset.card_image_le
  have hunion' : F'.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) < m₀ ^ (s / 2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF'_card)) hunion
  obtain ⟨σ, hσm, hσgood⟩ :=
    exists_good_matching_family F' t ℓ s hF' ht hℓ1 hcap h2ℓ hsmall hunion'
  let ρ := liftMatch ρ₀ eP eH σ
  have hρ_ext : ρ.Extends ρ₀ := by
    intro p h hp
    have hnot : p ∉ ρ₀.freePigeons := by simp [PMatch.mem_freePigeons_iff, hp]
    simp only [ρ, liftMatch, hnot, ↓reduceDIte, hp]
  have hρ_card : ρ.card + ℓ = m := by
    have hdom : ρ.dom = ρ₀.dom ∪ σ.dom.image (fun i => (eP i).1) := by
      ext p
      simp only [PMatch.mem_dom_iff, Finset.mem_union, Finset.mem_image, ρ, liftMatch]
      by_cases hp : p ∈ ρ₀.freePigeons
      · simp only [hp, ↓reduceDIte]
        have hnot0 : ¬ ∃ h, ρ₀.toFun p = some h := by
          rw [PMatch.mem_freePigeons_iff] at hp; simp [hp]
        simp only [hnot0, false_or]
        constructor
        · rintro ⟨h, hh⟩
          cases hv : σ.toFun (eP.symm ⟨p, hp⟩) with
          | none => simp [hv] at hh
          | some j => exact ⟨eP.symm ⟨p, hp⟩, ⟨j, hv⟩, by simp⟩
        · rintro ⟨i, ⟨j, hj⟩, hi⟩
          have hieq : i = eP.symm ⟨p, hp⟩ := by
            apply eP.injective; exact Subtype.ext (by simpa using hi)
          subst hieq; exact ⟨(eH j).1, by simp [hj]⟩
      · simp only [hp, ↓reduceDIte]
        have hnot1 : ¬ ∃ i, (∃ j, σ.toFun i = some j) ∧ (eP i).1 = p := by
          rintro ⟨i, _, rfl⟩; exact hp (eP i).2
        simp [hnot1]
    have hdisj : _root_.Disjoint ρ₀.dom (σ.dom.image fun i => (eP i).1) := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      rw [Finset.mem_image] at hp1
      rcases hp1 with ⟨i, _, rfl⟩
      rw [PMatch.mem_dom_iff] at hp0
      rcases hp0 with ⟨h, hh⟩
      have hfree := (PMatch.mem_freePigeons_iff ρ₀ _).mp (eP i).2
      rw [hfree] at hh; exact nomatch hh
    have himg : (σ.dom.image fun i => (eP i).1).card = σ.card :=
      Finset.card_image_of_injective _ fun i₁ i₂ h => eP.injective (Subtype.ext h)
    have hσcard : σ.card + ℓ = m₀ := (Finset.mem_filter.mp hσm).2
    have hρc : ρ.card = ρ₀.card + σ.card := by
      rw [PMatch.card_eq, hdom, Finset.card_union_of_disjoint hdisj, himg]; rfl
    have := ρ₀.card_le
    omega
  refine ⟨ρ, hρ_ext, hρ_card, fun D hD => ?_⟩
  let T₀ := canonTree (projDNF D) σ
  let T := liftTree ρ₀ eP eH T₀
  have hT_dep : T.depth < s :=
    lt_of_le_of_lt (depth_liftTree_le ρ₀ eP eH T₀)
      (hσgood (projDNF D) (Finset.mem_image.mpr ⟨D, hD, rfl⟩))
  have hproj_ext_σ : ∀ τ : PMatch m, τ.Extends ρ → (projMatch ρ₀ eP eH τ).Extends σ := by
    intro τ hτ i j hij
    have hρp : ρ.toFun (eP i).1 = some (eH j).1 := by
      simp only [ρ, liftMatch, (eP i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hij,
        Option.map_some]
    have hτp := hτ (eP i).1 (eH j).1 hρp
    simp only [projMatch, hτp, (eH j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  refine ⟨T, hT_dep, ?_, ?_⟩
  · intro τ hτ hr
    have hτ0 : τ.Extends ρ₀ := hτ.trans hρ_ext
    have hr0 := (reachesLeaf_liftTree_iff ρ₀ eP eH T₀ hτ0).mp hr
    obtain ⟨π', hπ'mem, hproj_ext⟩ := canonTree_sound_true (hproj_ext_σ τ hτ) hr0
    simp only [projDNF, List.mem_map, List.mem_filter] at hπ'mem
    rcases hπ'mem with ⟨π, ⟨hπD, hπcon⟩, rfl⟩
    have hcon : ρ₀.Consistent π := of_decide_eq_true hπcon
    refine ⟨π, hπD, fun p h hp => ?_⟩
    by_cases hpf : p ∈ ρ₀.freePigeons
    · have hhf : h ∈ ρ₀.freeHoles := by
        rw [PMatch.mem_freeHoles_iff, PMatch.inv_eq_none_iff]
        intro p' hp'
        have hpeq := hcon.2 p' p h hp' hp
        subst hpeq
        have hfree := (PMatch.mem_freePigeons_iff ρ₀ _).mp hpf
        rw [hfree] at hp'; exact nomatch hp'
      have hpj : (projMatch ρ₀ eP eH π).toFun (eP.symm ⟨p, hpf⟩) = some (eH.symm ⟨h, hhf⟩) := by
        simp only [projMatch, Equiv.apply_symm_apply, hp, hhf, ↓reduceDIte]
      have hτj := hproj_ext _ _ hpj
      simp only [projMatch, Equiv.apply_symm_apply] at hτj
      cases hτp : τ.toFun p with
      | none => simp [hτp] at hτj
      | some h' =>
        simp only [hτp] at hτj
        split_ifs at hτj with hh'
        have hEq : h' = h := congrArg Subtype.val (eH.symm.injective (Option.some.inj hτj))
        subst hEq; rfl
    · rw [PMatch.mem_freePigeons_iff] at hpf
      cases hρ0p : ρ₀.toFun p with
      | none => exact False.elim (hpf hρ0p)
      | some h' =>
        have hEq := hcon.1 p h' h hρ0p hp
        subst hEq
        exact hτ0 p h' hρ0p
  · intro τ hτ hr π hπD hτcon
    have hτ0 : τ.Extends ρ₀ := hτ.trans hρ_ext
    have hr0 := (reachesLeaf_liftTree_iff ρ₀ eP eH T₀ hτ0).mp hr
    have hcon0 : ρ₀.Consistent π := consistent_of_extends_left hτ0 hτcon
    have hmem' : projMatch ρ₀ eP eH π ∈ projDNF D := by
      simp only [projDNF, List.mem_map, List.mem_filter]
      exact ⟨π, ⟨hπD, decide_eq_true hcon0⟩, rfl⟩
    apply canonTree_sound_false (hproj_ext_σ τ hτ) hr0 _ hmem'
    refine ⟨fun i j₁ j₂ h1 h2 => ?_, fun i₁ i₂ j h1 h2 => ?_⟩
    · simp only [projMatch] at h1 h2
      cases hv1 : τ.toFun (eP i).1 with
      | none => simp [hv1] at h1
      | some h₁ =>
        cases hv2 : π.toFun (eP i).1 with
        | none => simp [hv2] at h2
        | some h₂ =>
          simp only [hv1, hv2] at h1 h2
          split_ifs at h1 h2 with hh1 hh2
          have hheq := hτcon.1 _ h₁ h₂ hv1 hv2
          subst hheq
          exact Option.some.inj (h1.symm.trans h2)
    · simp only [projMatch] at h1 h2
      cases hv1 : τ.toFun (eP i₁).1 with
      | none => simp [hv1] at h1
      | some h₁ =>
        cases hv2 : π.toFun (eP i₂).1 with
        | none => simp [hv2] at h2
        | some h₂ =>
          simp only [hv1, hv2] at h1 h2
          split_ifs at h1 h2 with hh1 hh2
          have hEq : eH.symm ⟨h₁, hh1⟩ = eH.symm ⟨h₂, hh2⟩ := Option.some.inj (h1.trans h2.symm)
          have hheq : h₁ = h₂ := congrArg Subtype.val (eH.symm.injective hEq)
          subst hheq
          exact eP.injective (Subtype.ext (hτcon.2 _ _ h₁ hv1 hv2))

end RelativizedSwitching

end Papers.arxiv_2504_03320
