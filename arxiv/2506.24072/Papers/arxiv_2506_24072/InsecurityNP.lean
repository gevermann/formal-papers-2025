module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.InsecurityComplete
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# NP Membership of `K`-Bounded Protocol Insecurity with XOR

This module completes the formalization of Section 3.4 of R Ramanujam, Vaishnavi Sundararajan, and
S P Suresh, *Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`,
`main.tex:755–764`), proving that for every fixed session bound `K : ℕ`, the DAG-encoded `K`-bounded
protocol insecurity problem `dagKBoundedInsecurity K` belongs to `Cslib.Complexity.NP`.

## Main results

* `Papers.arxiv_2506_24072.insecurityCheck_complete`: every `dp ∈ dagKBoundedInsecurity K`
  admits an `AttackWitness` accepted by `insecurityCheck K` whose encoded bit-length is bounded by
  `witnessPoly K` evaluated at `(encDagProtocol dp).length`.
* `Papers.arxiv_2506_24072.thm_kBoundedInsecurity_mem_NP`: Section 3.4 main theorem —
  `dagKBoundedInsecurity K ∈ Cslib.Complexity.NP encDagProtocol`.
* `Papers.arxiv_2506_24072.non_vacuity_dagKBoundedInsecurity`: concrete positive (XOR-oracle
  attack) and negative (unattackable protocol) well-formed `DagProtocol` witnesses.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM
open Cslib.Complexity

private theorem list_getD_eq_np {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem nat_bound_lt_two_pow (K L : ℕ) :
    (K + 1) * L + 2 < 2 ^ (L + K + 4) ∧ 7 < 2 ^ (L + K + 4) := by
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have hK : K < 2 ^ K := Nat.lt_two_pow_self
  have hpowL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hpowK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h2pow : 2 ^ (L + K + 4) = 16 * (2 ^ K * 2 ^ L) := by
    simp only [Nat.pow_add]; ring
  have hprod : (K + 1) * L ≤ 2 * (2 ^ K * 2 ^ L) := by
    have hK1 : K + 1 ≤ 2 * 2 ^ K := by omega
    calc (K + 1) * L ≤ (2 * 2 ^ K) * (2 ^ L) := Nat.mul_le_mul hK1 (le_of_lt hL)
      _ = 2 * (2 ^ K * 2 ^ L) := by ring
  have hpos : 1 ≤ 2 ^ K * 2 ^ L := Nat.mul_pos hpowK hpowL
  omega

private theorem witness_length_poly_bound (K L a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ)
    (ha₁ : a₁ ≤ ((K + 1) * L + 2) *
      (2 * (6 * (L + K + 4) + 3 + ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1))
    (ha₂ : a₂ ≤ ((K + 1) * L + 2) * (2 * (L + K + 4) + 1))
    (ha₃ : a₃ ≤ ((K + 1) * L + 2) * (2 * (L + K + 4) + 1))
    (ha₄ : a₄ ≤ ((K + 1) * L + 2) * (2 * (L + K + 4) + 1))
    (ha₅ : a₅ ≤ K * (2 * (2 * (L + K + 4) + 1 +
      ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1))
    (ha₆ : a₆ ≤ ((K + 1) * L + 2) *
      (2 * (6 * (L + K + 4) + 3 + ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1))
    (ha₇ : a₇ ≤ ((K + 1) * L + 2) * (2 * (L + K + 4) + 1))
    (ha₈ : a₈ ≤ (K * L) * (2 * (3 * (L + K + 4) + 1) + 1))
    (ha₉ : a₉ ≤ L + K + 4) :
    2 * a₁ + 1 + (2 * a₂ + 1 + (2 * a₃ + 1 + (2 * a₄ + 1 +
      (2 * a₅ + 1 + (2 * a₆ + 1 + (2 * a₇ + 1 + (2 * a₈ + 1 + a₉))))))) ≤
    200 * (K + 2) ^ 3 * (L + 1) ^ 3 := by
  set X := (K + 2) * (L + 1)
  have hX2 : 2 ≤ X := by
    have : 2 * 1 ≤ (K + 2) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
    simpa [X] using this
  have hX3_eq : (K + 2) ^ 3 * (L + 1) ^ 3 = X ^ 3 := by
    dsimp only [X]; ring
  rw [mul_assoc, hX3_eq]
  have hX_expand : X = K * L + K + 2 * L + 2 := by dsimp only [X]; ring
  have hK1L : (K + 1) * L = K * L + L := by ring
  have hN : (K + 1) * L + 2 ≤ X := by omega
  have hb : L + K + 4 ≤ 2 * X := by omega
  have hK : K ≤ X := by omega
  have hKL : K * L ≤ X := by omega
  have h2b1 : 2 * (L + K + 4) + 1 ≤ 5 * X := by omega
  have hNb : ((K + 1) * L + 2) * (2 * (L + K + 4) + 1) ≤ 5 * X ^ 2 := by
    calc ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)
        ≤ X * (5 * X) := Nat.mul_le_mul hN h2b1
      _ = 5 * X ^ 2 := by ring
  have h2X : 2 * X ≤ X ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right X hX2
  have hX_le : X ≤ X ^ 2 := by omega
  have h2X2 : 2 * X ^ 2 ≤ X ^ 3 := by
    rw [show X ^ 3 = X * X ^ 2 by ring]; exact Nat.mul_le_mul_right (X ^ 2) hX2
  have hX2_le : X ^ 2 ≤ X ^ 3 := by omega
  have hbNode : 6 * (L + K + 4) + 3 + ((K + 1) * L + 2) * (2 * (L + K + 4) + 1) ≤ 13 * X ^ 2 := by
    omega
  have hNbNode : ((K + 1) * L + 2) *
      (2 * (6 * (L + K + 4) + 3 + ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1) ≤
      27 * X ^ 3 := by
    have h2n1 : 2 * (6 * (L + K + 4) + 3 + ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1 ≤
        27 * X ^ 2 := by omega
    calc ((K + 1) * L + 2) *
          (2 * (6 * (L + K + 4) + 3 + ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1)
        ≤ X * (27 * X ^ 2) := Nat.mul_le_mul hN h2n1
      _ = 27 * X ^ 3 := by ring
  have h5_bound : a₅ ≤ 21 * X ^ 3 := by
    have hinner : 2 * (2 * (L + K + 4) + 1 +
        ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1 ≤ 21 * X ^ 2 := by omega
    calc a₅ ≤ K * (2 * (2 * (L + K + 4) + 1 +
            ((K + 1) * L + 2) * (2 * (L + K + 4) + 1)) + 1) := ha₅
      _ ≤ X * (21 * X ^ 2) := Nat.mul_le_mul hK hinner
      _ = 21 * X ^ 3 := by ring
  have h8_bound : a₈ ≤ 15 * X ^ 2 := by
    have hinner : 2 * (3 * (L + K + 4) + 1) + 1 ≤ 15 * X := by omega
    calc a₈ ≤ (K * L) * (2 * (3 * (L + K + 4) + 1) + 1) := ha₈
      _ ≤ X * (15 * X) := Nat.mul_le_mul hKL hinner
      _ = 15 * X ^ 2 := by ring
  omega

/-! ### Witness size polynomial and completeness of `insecurityCheck` -/

/-- Explicit degree-3 polynomial bounding `(encAttackWitness w).length` in terms of
`(encDagProtocol dp).length` for fixed session bound `K`. -/
noncomputable def witnessPoly (K : ℕ) : Polynomial ℕ :=
  Polynomial.C (200 * (K + 2) ^ 3) * (Polynomial.X + 1) ^ 3

/-- **Completeness of `insecurityCheck`** (`main.tex:755–764`): every `dp ∈ dagKBoundedInsecurity K`
admits a witness `w : AttackWitness` accepted by `insecurityCheck K` with
`(encAttackWitness w).length ≤ (witnessPoly K).eval (encDagProtocol dp).length`. -/
theorem insecurityCheck_complete (K : ℕ) :
    ∀ dp ∈ dagKBoundedInsecurity K,
      ∃ w : AttackWitness,
        insecurityCheck K (dp, w) = true ∧
        (encAttackWitness w).length ≤ (witnessPoly K).eval (encDagProtocol dp).length := by
  intro dp ⟨hwf, hatk⟩
  let M := maxAtomDag dp.nodes + 2
  have hM2 : 2 ≤ M := by omega
  have hM_prot : ∀ t ∈ protSubterms dp.toProtocol,
      Term.AtomsIn (Finset.range M) (Finset.range M) t :=
    protSubterms_toProtocol_atomsIn_maxAtomDag hwf
  rcases exists_bounded_small_attack hwf.2.2.2 hM2 hM_prot hatk with
    ⟨sessions, ξ, σ, hatkS, hT_card, hS_card, hT_atoms, hS_atoms, hStep_atoms⟩
  let B := M + K * (protSubterms dp.toProtocol).card
  let T_p := constSet idKey 1 dp.toProtocol sessions ξ
  have hrun := hatkS.1
  rcases hrun with ⟨hvalid, hcoh, hinter, hσ_norm, hσ_ground, hσ_dom, hsteps_der⟩
  have hsec_der := hatkS.2
  let L := (encDagProtocol dp).length
  have hdp_len : dp.nodes.length ≤ L := nodes_length_le_encDagProtocol dp
  have hprot_card_le : (protSubterms dp.toProtocol).card ≤ L :=
    le_trans (card_protSubterms_toProtocol_le hwf) hdp_len
  -- Step 1: Build `sessNodes = dagOfTermSet S_sess`
  let S_sess : Finset (Term ℕ ℕ ℕ) :=
    (evalDag dp.nodes).toFinset ∪
    Finset.univ.biUnion (fun s : Fin K => stepTerms (sessions s).instSteps)
  have hS_sess_norm : ∀ u ∈ S_sess, Term.IsNormalized 0 u := by
    intro u hu
    rcases Finset.mem_union.mp hu with hdp | hbi
    · rw [List.mem_toFinset, List.mem_iff_getElem] at hdp
      rcases hdp with ⟨i, hi, rfl⟩
      exact isNormalized_evalDag hwf.1 (by simpa [evalDag_length] using hi)
    · rcases Finset.mem_biUnion.mp hbi with ⟨s, _, hus⟩
      rcases mem_stepTerms.mp hus with ⟨p, hp, rfl | rfl⟩
      · exact ((hvalid s).2.2.2 p hp).1
      · exact ((hvalid s).2.2.2 p hp).2
  let sessNodes := dagOfTermSet S_sess
  rcases dagOfTermSet_spec hS_sess_norm with ⟨hwf_sess, hsess_len_eq, hsess_toFinset, hsess_mem⟩
  have hsess_step_sub_eq : ∀ s : Fin K,
      Term.subtermsSet idKey (stepTerms (sessions s).instSteps) =
        (Term.subtermsSet idKey (stepTerms (sessions s).role.steps)).image
          (sessions s).honSubst.apply := by
    intro s
    have hval := hvalid s
    have hr_wf := hwf.2.2.2.2 (sessions s).role hval.1
    ext w
    rw [Term.mem_subtermsSet, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, hwv⟩
      rcases mem_stepTerms.mp hv with ⟨q, hq, hqv⟩
      rw [Session.instSteps_eq, List.mem_map] at hq
      rcases hq with ⟨p, hp, rfl⟩
      have hq_norm := hval.2.2.2 _ (by rw [Session.instSteps_eq]; exact List.mem_map_of_mem hp)
      have hp_norm := hr_wf.2.1 p hp
      have hatom_step : ∀ u ∈ stepTerms (sessions s).role.steps, ∀ x ∈ u.vars,
          (∃ a, (sessions s).honSubst.toFun x = .name a) ∨
          (∃ y, (sessions s).honSubst.toFun x = .var y) := by
        intro u hu x hx
        have hxst : x ∈ Term.varsSet (stepTerms (sessions s).role.steps) :=
          Term.mem_varsSet.mpr ⟨u, hu, hx⟩
        rcases (Role.mem_stepVars_iff_mem_agVars_or_intVars _ x).mp hxst with hag | hint
        · exact Or.inl (hval.2.1 x hag)
        · exact Or.inr (hval.2.2.1 x hint)
      rcases hqv with rfl | rfl
      · have hp1_in : p.1 ∈ stepTerms (sessions s).role.steps :=
          mem_stepTerms.mpr ⟨p, hp, Or.inl rfl⟩
        rw [subterms_apply_of_atomic (hatom_step p.1 hp1_in) hp_norm.1 hq_norm.1,
          Finset.mem_image] at hwv
        rcases hwv with ⟨u, hup, rfl⟩
        exact ⟨u, Term.mem_subtermsSet.mpr ⟨p.1, hp1_in, hup⟩, rfl⟩
      · have hp2_in : p.2 ∈ stepTerms (sessions s).role.steps :=
          mem_stepTerms.mpr ⟨p, hp, Or.inr rfl⟩
        rw [subterms_apply_of_atomic (hatom_step p.2 hp2_in) hp_norm.2 hq_norm.2,
          Finset.mem_image] at hwv
        rcases hwv with ⟨u, hup, rfl⟩
        exact ⟨u, Term.mem_subtermsSet.mpr ⟨p.2, hp2_in, hup⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases Term.mem_subtermsSet.mp hu with ⟨t, ht, hut⟩
      rcases mem_stepTerms.mp ht with ⟨p, hp, htp⟩
      have hq_mem : ((sessions s).honSubst.apply p.1, (sessions s).honSubst.apply p.2) ∈
          (sessions s).instSteps := by
        rw [Session.instSteps_eq]; exact List.mem_map_of_mem hp
      have hq_norm := hval.2.2.2 _ hq_mem
      have hp_norm := hr_wf.2.1 p hp
      have hatom_t : ∀ x ∈ t.vars,
          (∃ a, (sessions s).honSubst.toFun x = .name a) ∨
          (∃ y, (sessions s).honSubst.toFun x = .var y) := by
        intro x hx
        have hxst : x ∈ Term.varsSet (stepTerms (sessions s).role.steps) :=
          Term.mem_varsSet.mpr ⟨t, ht, hx⟩
        rcases (Role.mem_stepVars_iff_mem_agVars_or_intVars _ x).mp hxst with hag | hint
        · exact Or.inl (hval.2.1 x hag)
        · exact Or.inr (hval.2.2.1 x hint)
      rcases htp with rfl | rfl
      · refine ⟨(sessions s).honSubst.apply p.1,
          mem_stepTerms.mpr ⟨_, hq_mem, Or.inl rfl⟩, ?_⟩
        rw [subterms_apply_of_atomic hatom_t hp_norm.1 hq_norm.1]
        exact Finset.mem_image_of_mem _ hut
      · refine ⟨(sessions s).honSubst.apply p.2,
          mem_stepTerms.mpr ⟨_, hq_mem, Or.inr rfl⟩, ?_⟩
        rw [subterms_apply_of_atomic hatom_t hp_norm.2 hq_norm.2]
        exact Finset.mem_image_of_mem _ hut
  have hsess_st_split : Term.subtermsSet idKey S_sess =
      (evalDag dp.nodes).toFinset ∪
      Finset.univ.biUnion (fun s : Fin K =>
        Term.subtermsSet idKey (stepTerms (sessions s).instSteps)) := by
    ext w
    simp only [S_sess, Term.subtermsSet_union, Finset.mem_union, Term.mem_subtermsSet,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨u, hu, hwu⟩ | ⟨u, ⟨s, hus⟩, hwu⟩)
      · left
        rw [List.mem_toFinset, List.mem_iff_getElem] at hu
        rcases hu with ⟨i, hi, rfl⟩
        exact subterms_evalDag_subset hwf.1 (by simpa [evalDag_length] using hi) hwu
      · exact Or.inr ⟨s, u, hus, hwu⟩
    · rintro (hw | ⟨s, u, hus, hwu⟩)
      · exact Or.inl ⟨w, hw, Term.self_mem_subterms _ _⟩
      · exact Or.inr ⟨u, ⟨s, hus⟩, hwu⟩
  have hsess_len_le : sessNodes.length ≤ (K + 1) * L := by
    rw [hsess_len_eq, hsess_st_split]
    have h1 : ((evalDag dp.nodes).toFinset).card ≤ L := by
      rw [List.toFinset_card_of_nodup (evalDag_nodup hwf.1), evalDag_length]
      exact hdp_len
    have h2 : (Finset.univ.biUnion (fun s : Fin K =>
        Term.subtermsSet idKey (stepTerms (sessions s).instSteps))).card ≤ K * L := by
      refine le_trans Finset.card_biUnion_le ?_
      have hbound : ∀ s : Fin K,
          (Term.subtermsSet idKey (stepTerms (sessions s).instSteps)).card ≤ L := by
        intro s
        rw [hsess_step_sub_eq s]
        refine le_trans Finset.card_image_le (le_trans (Finset.card_le_card ?_) hprot_card_le)
        intro u hu
        rcases Term.mem_subtermsSet.mp hu with ⟨t, ht, hut⟩
        exact mem_protSubterms_trans
          (role_terms_subset_protSubterms (hvalid s).1 (Finset.mem_union_right _ ht)) hut
      calc ∑ s : Fin K, (Term.subtermsSet idKey (stepTerms (sessions s).instSteps)).card
          ≤ ∑ _s : Fin K, L := Finset.sum_le_sum (fun s _ => hbound s)
        _ = K * L := by simp
    have h3 := Finset.card_union_le (evalDag dp.nodes).toFinset
      (Finset.univ.biUnion (fun s : Fin K =>
        Term.subtermsSet idKey (stepTerms (sessions s).instSteps)))
    nlinarith
  have hsess_atoms : ∀ i (hi : i < sessNodes.length),
      Term.AtomsIn (Finset.range B) (Finset.range B)
        ((evalDag sessNodes)[i]'(by rw [evalDag_length]; exact hi)) := by
    intro i hi
    have hmem : (evalDag sessNodes)[i]'(by rw [evalDag_length]; exact hi) ∈
        Term.subtermsSet idKey S_sess := by
      rw [← hsess_toFinset, List.mem_toFinset]; exact List.getElem_mem _
    rw [hsess_st_split, Finset.mem_union] at hmem
    rcases hmem with hdp | hbi
    · rw [List.mem_toFinset, List.mem_iff_getElem] at hdp
      rcases hdp with ⟨j, hj, hjeq⟩
      rw [← hjeq]
      have hat := evalDag_atomsIn_maxAtomDag hwf.1 (by simpa [evalDag_length] using hj)
      rw [Term.atomsIn_iff_subterms] at hat ⊢
      exact ⟨fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp (hat.1 x hx); omega),
        fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp (hat.2 a ha); omega)⟩
    · rcases Finset.mem_biUnion.mp hbi with ⟨s, _, hs⟩
      exact hStep_atoms s _ hs
  have hsess_idx_spec : ∀ u ∈ Term.subtermsSet idKey S_sess,
      (evalDag sessNodes).idxOf u < sessNodes.length ∧
      (evalDag sessNodes).getD ((evalDag sessNodes).idxOf u) (.name 0) = u := by
    intro u hu
    rcases hsess_mem u hu with ⟨j, hj, rfl⟩
    have hidx := List.Nodup.idxOf_getElem (evalDag_nodup hwf_sess) j
      (by rw [evalDag_length]; exact hj)
    rw [hidx, evalDag_getD_eq_getElem sessNodes hj]
    exact ⟨hj, rfl⟩
  -- Step 2: Build `dpRank`, `sessRank`, `dpToSess`, and `sessions` witnesses
  let dpRank := canonicalDagRank dp.nodes
  let sessRank := canonicalDagRank sessNodes
  rcases dagRankCheck_canonical hwf.1 with ⟨hdpR_chk, hdpR_len, hdpR_lt⟩
  rcases dagRankCheck_canonical hwf_sess with ⟨hsessR_chk, hsessR_len, hsessR_lt⟩
  let dpToSess : List ℕ := (evalDag dp.nodes).map (fun t => (evalDag sessNodes).idxOf t)
  have hdpToSess_len : dpToSess.length = dp.nodes.length := by simp [dpToSess, evalDag_length]
  have hdpToSess_spec : ∀ i (hi : i < dp.nodes.length),
      dpToSess.getD i 0 < sessNodes.length ∧
      (evalDag sessNodes).getD (dpToSess.getD i 0) (.name 0) =
        (evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi) := by
    intro i hi
    have hmem : (evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi) ∈
        Term.subtermsSet idKey S_sess :=
      Term.subset_subtermsSet _ _ (Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.getElem_mem _)))
    rw [list_getD_eq_np dpToSess 0 (by omega)]
    simpa [dpToSess] using hsess_idx_spec _ hmem
  have hdpToSess_chk : dpToSessCheck dp.nodes sessNodes dpToSess = true :=
    dpToSessCheck_complete hwf.1 hwf_sess hdpToSess_len hdpToSess_spec
  have hroleIdx_ex : ∀ s : Fin K, ∃ idx, ∃ hidx : idx < dp.roles.length,
      (dp.roles[idx]'hidx).toRole dp.nodes = (sessions s).role := by
    intro s
    have hmem := (hvalid s).1
    rw [DagProtocol.toProtocol_roles, List.mem_map] at hmem
    rcases hmem with ⟨r, hr, hreq⟩
    rcases List.mem_iff_getElem.mp hr with ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, hreq⟩
  let mkSessWitness : Fin K → DagSessionWitness := fun s =>
    let idx := (hroleIdx_ex s).choose
    let hidx := (hroleIdx_ex s).choose_spec.1
    let r := dp.roles[idx]'hidx
    let reach := downClosure dp.nodes (initMaskOfIndices dp.nodes.length (roleStepIndices r.steps))
    let tauMap := (List.range dp.nodes.length).map (fun i =>
      if reach.getD i false then
        (evalDag sessNodes).idxOf
          ((sessions s).honSubst.apply ((evalDag dp.nodes).getD i (.name 0)))
      else 0)
    ⟨idx, tauMap⟩
  let sessWits : List DagSessionWitness := (List.finRange K).map mkSessWitness
  have hsessWits_len : sessWits.length = K := by simp [sessWits]
  have hsessWits_get : ∀ s : Fin K,
      sessWits.getD s.val defaultDagSessionWitness = mkSessWitness s := by
    intro s
    rw [list_getD_eq_np sessWits defaultDagSessionWitness (by simp [sessWits])]
    simp [sessWits]
  have hsess_tau_spec : ∀ (s : Fin K) (i : ℕ) (hi : i < dp.nodes.length),
      let r := dp.roles[(hroleIdx_ex s).choose]'(hroleIdx_ex s).choose_spec.1
      let reach :=
        downClosure dp.nodes (initMaskOfIndices dp.nodes.length (roleStepIndices r.steps))
      (mkSessWitness s).tauMap.getD i 0 < sessNodes.length ∧
      (reach.getD i false = true →
        (evalDag sessNodes).getD ((mkSessWitness s).tauMap.getD i 0) (.name 0) =
          (sessions s).honSubst.apply
            ((evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi))) := by
    intro s i hi
    dsimp only
    let idx := (hroleIdx_ex s).choose
    let hidx := (hroleIdx_ex s).choose_spec.1
    let r := dp.roles[idx]'hidx
    let reach := downClosure dp.nodes (initMaskOfIndices dp.nodes.length (roleStepIndices r.steps))
    have hreq : r.toRole dp.nodes = (sessions s).role := (hroleIdx_ex s).choose_spec.2
    have hr_val := hwf.2.2.1 r (List.getElem_mem hidx)
    have hlen_t : (mkSessWitness s).tauMap.length = dp.nodes.length := by simp [mkSessWitness]
    have hget_t : (mkSessWitness s).tauMap.getD i 0 =
        if reach.getD i false then
          (evalDag sessNodes).idxOf
            ((sessions s).honSubst.apply ((evalDag dp.nodes).getD i (.name 0)))
        else 0 := by
      rw [list_getD_eq_np _ 0 (by omega)]
      simp [mkSessWitness, idx, r, reach]
    by_cases hri : reach.getD i false = true
    · have hu_in : (evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi) ∈
          Term.subtermsSet idKey (stepTerms (sessions s).role.steps) := by
        rw [← hreq, DagRole.toRole_steps, ← roleStepIndices_eval dp.nodes r.steps]
        exact (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hi).mp hri
      have himg_in : (sessions s).honSubst.apply
          ((evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi)) ∈
          Term.subtermsSet idKey S_sess := by
        rw [hsess_st_split]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
        rw [hsess_step_sub_eq s]
        exact Finset.mem_image_of_mem _ hu_in
      have hsp := hsess_idx_spec _ himg_in
      rw [hget_t, hri, evalDag_getD_eq_getElem dp.nodes hi]
      exact ⟨hsp.1, fun _ => hsp.2⟩
    · have h0_lt : 0 < sessNodes.length := by
        have hmem : (evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi) ∈
            Term.subtermsSet idKey S_sess :=
          Term.subset_subtermsSet _ _ (Finset.mem_union_left _
            (List.mem_toFinset.mpr (List.getElem_mem _)))
        rcases hsess_mem _ hmem with ⟨j, hj, _⟩
        exact Nat.zero_lt_of_lt hj
      have hri_f : reach.getD i false = false := Bool.eq_false_iff.mpr hri
      rw [hget_t, hri_f]
      exact ⟨h0_lt, fun h => (Bool.false_ne_true h).elim⟩
  have hsess_all_chk :
      sessWits.all (fun sw => sessionCheck dp.nodes sessNodes dpRank sessRank dp.roles sw) =
        true := by
    rw [List.all_eq_true]
    intro sw hsw
    rcases List.mem_map.mp hsw with ⟨s, _, rfl⟩
    exact sessionCheck_complete hwf hwf_sess hdpR_chk hsessR_chk (hvalid s)
      (hroleIdx_ex s).choose_spec.1 (hroleIdx_ex s).choose_spec.2
      (by simp [mkSessWitness]) (hsess_tau_spec s)
  -- Step 3: Check `coherenceCheck`
  have hsess_step_eval : ∀ s : Fin K,
      ∀ j ∈ sessionStepIndices dp.roles (mkSessWitness s), j < sessNodes.length := by
    intro s j hj
    let idx := (hroleIdx_ex s).choose
    let hidx := (hroleIdx_ex s).choose_spec.1
    have hr_val := hwf.2.2.1 _ (List.getElem_mem hidx)
    have hrole_eq : (mkSessWitness s).roleIdx = idx := rfl
    rw [sessionStepIndices_eq, hrole_eq, list_getD_eq_np dp.roles defaultDagRole hidx,
      List.mem_map] at hj
    rcases hj with ⟨k, hk, rfl⟩
    exact (hsess_tau_spec s k (roleStepIndices_subset hr_val.2 k hk)).1
  have hsess_step_set : ∀ s : Fin K,
      ((sessionStepIndices dp.roles (mkSessWitness s)).map
        (fun j => (evalDag sessNodes).getD j (.name 0))).toFinset =
      stepTerms (sessions s).instSteps := by
    intro s
    let idx := (hroleIdx_ex s).choose
    let hidx := (hroleIdx_ex s).choose_spec.1
    let r := dp.roles[idx]'hidx
    have hreq : r.toRole dp.nodes = (sessions s).role := (hroleIdx_ex s).choose_spec.2
    have hr_val := hwf.2.2.1 r (List.getElem_mem hidx)
    have hsp_step : ∀ p ∈ r.steps,
        (evalDag sessNodes).getD ((mkSessWitness s).tauMap.getD p.1 0) (.name 0) =
          (sessions s).honSubst.apply ((evalDag dp.nodes).getD p.1 (.name 0)) ∧
        (evalDag sessNodes).getD ((mkSessWitness s).tauMap.getD p.2 0) (.name 0) =
          (sessions s).honSubst.apply ((evalDag dp.nodes).getD p.2 (.name 0)) := by
      intro p hp
      have hp1 := (hr_val.2 p hp).1; have hp2 := (hr_val.2 p hp).2
      have h1_mem : p.1 ∈ roleStepIndices r.steps := by
        rw [roleStepIndices_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hp)
      have h2_mem : p.2 ∈ roleStepIndices r.steps := by
        rw [roleStepIndices_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hp)
      have h1r : (downClosure dp.nodes (initMaskOfIndices dp.nodes.length
          (roleStepIndices r.steps))).getD p.1 false = true := by
        rw [downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hp1]
        exact Term.subset_subtermsSet _ _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p.1, h1_mem, evalDag_getD_eq_getElem dp.nodes hp1⟩))
      have h2r : (downClosure dp.nodes (initMaskOfIndices dp.nodes.length
          (roleStepIndices r.steps))).getD p.2 false = true := by
        rw [downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hp2]
        exact Term.subset_subtermsSet _ _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p.2, h2_mem, evalDag_getD_eq_getElem dp.nodes hp2⟩))
      rw [evalDag_getD_eq_getElem dp.nodes hp1, evalDag_getD_eq_getElem dp.nodes hp2]
      exact ⟨(hsess_tau_spec s p.1 hp1).2 h1r, (hsess_tau_spec s p.2 hp2).2 h2r⟩
    have hrole_eq : (mkSessWitness s).roleIdx = idx := rfl
    dsimp only [r, idx] at hsp_step hreq
    have hsteps_eq : (sessions s).role.steps =
        (dp.roles[(hroleIdx_ex s).choose]'hidx).steps.map (fun p =>
          ((evalDag dp.nodes).getD p.1 (.name 0), (evalDag dp.nodes).getD p.2 (.name 0))) := by
      have h1 := congrArg Role.steps hreq.symm
      rwa [DagRole.toRole_steps] at h1
    ext t
    rw [sessionStepIndices_eq, hrole_eq, list_getD_eq_np dp.roles defaultDagRole hidx,
      roleStepIndices_eq]
    simp only [List.map_append, List.map_map, List.mem_toFinset, List.mem_append, List.mem_map,
      mem_stepTerms, Session.instSteps_eq, hsteps_eq, Function.comp_apply]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨_, ⟨p, hp, rfl⟩, Or.inl (hsp_step p hp).1⟩
      · exact ⟨_, ⟨p, hp, rfl⟩, Or.inr (hsp_step p hp).2⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩
      · exact Or.inl ⟨p, hp, (hsp_step p hp).1⟩
      · exact Or.inr ⟨p, hp, (hsp_step p hp).2⟩
  have hcoh_chk : coherenceCheck sessNodes dp.roles sessWits = true := by
    rw [coherenceCheck_eq_true_iff, hsessWits_len]
    intro s₁ hs₁ s₂ hs₂
    by_cases heq : s₁ = s₂
    · exact Or.inl heq
    · right
      dsimp only
      intro v hv
      by_cases ht0 : (sessNodes.getD v defaultDagNode).tag = 0
      · rw [list_getD_eq_np sessNodes defaultDagNode hv] at ht0
        by_cases h1 : (downClosure sessNodes (initMaskOfIndices sessNodes.length
            (sessionStepIndices dp.roles
              (sessWits.getD s₁ defaultDagSessionWitness)))).getD v false = true
        · right; right
          by_contra h2
          have h2t : (downClosure sessNodes (initMaskOfIndices sessNodes.length
              (sessionStepIndices dp.roles
                (sessWits.getD s₂ defaultDagSessionWitness)))).getD v false = true :=
            Bool.eq_true_of_not_eq_false h2
          rw [hsessWits_get ⟨s₁, hs₁⟩] at h1
          rw [hsessWits_get ⟨s₂, hs₂⟩] at h2t
          rw [downClosure_initMask_getD_iff hwf_sess (hsess_step_eval ⟨s₁, hs₁⟩) hv,
            hsess_step_set ⟨s₁, hs₁⟩, evalDag_getElem_eq_var hv ht0] at h1
          rw [downClosure_initMask_getD_iff hwf_sess (hsess_step_eval ⟨s₂, hs₂⟩) hv,
            hsess_step_set ⟨s₂, hs₂⟩, evalDag_getElem_eq_var hv ht0] at h2t
          rcases Term.mem_subtermsSet.mp h1 with ⟨u₁, hu₁, hvu₁⟩
          rcases Term.mem_subtermsSet.mp h2t with ⟨u₂, hu₂, hvu₂⟩
          have hx₁ : sessNodes[v].arg1 ∈ Term.varsSet (stepTerms (sessions ⟨s₁, hs₁⟩).instSteps) :=
            Term.mem_varsSet.mpr ⟨u₁, hu₁, Term.vars_subset_of_mem_subterms hvu₁ (by simp)⟩
          have hx₂ : sessNodes[v].arg1 ∈ Term.varsSet (stepTerms (sessions ⟨s₂, hs₂⟩).instSteps) :=
            Term.mem_varsSet.mpr ⟨u₂, hu₂, Term.vars_subset_of_mem_subterms hvu₂ (by simp)⟩
          exact Finset.disjoint_left.mp
            (hcoh ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ (fun h => heq (congrArg Fin.val h))) hx₁ hx₂
        · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr h1))
      · exact Or.inl ht0
  -- Step 4: Build `taggedXi` and verify `interleavingCheck`
  rcases hinter with ⟨tag, htag_snd, htag_pref⟩
  let taggedXi := mkTaggedXi tag
  have htag_len_eq : tag.length = ξ.length := by rw [← htag_snd, List.length_map]
  have htxi_len : taggedXi.length = tag.length := mkTaggedXi_length tag
  have htxi_step_eq : ∀ p (hp : p < tag.length),
      let e := taggedXi[p]'(by omega)
      have hs : e.1 < K := by
        dsimp only [e]; rw [mkTaggedXi_getElem tag hp]; exact (tag[p]'hp).1.isLt
      have hidx := (hroleIdx_ex ⟨e.1, hs⟩).choose_spec.1
      e.2 < (dp.roles[(hroleIdx_ex ⟨e.1, hs⟩).choose]'hidx).steps.length ∧
      ((evalDag sessNodes).getD (xiStepIndex dp.roles sessWits e).1 (.name 0),
       (evalDag sessNodes).getD (xiStepIndex dp.roles sessWits e).2 (.name 0)) =
        (tag[p]'hp).2 := by
    intro p hp e hs hidx
    let s := (tag[p]'hp).1
    have hs_eq : (⟨e.1, hs⟩ : Fin K) = s := by
      apply Fin.ext; dsimp only [e, s]; rw [mkTaggedXi_getElem tag hp]
    have he2 : e.2 = ((tag.take p).filter (fun q => q.1 == s)).length := by
      dsimp only [e, s]; rw [mkTaggedXi_getElem tag hp]
    have hres := filter_getElem_of_take_length tag (fun q => q.1 == s) hp (by simp [s])
    rcases hres with ⟨hm_filt, hfilt_get⟩
    have hpref := htag_pref s
    rcases hpref with ⟨rest, hrest⟩
    dsimp only at hrest
    have hm_inst : e.2 < (sessions s).instSteps.length := by
      have : ((tag.filter (fun q => q.1 == s)).map Prod.snd).length ≤
          (sessions s).instSteps.length := by
        rw [← hrest, List.length_append]; omega
      simp only [List.length_map] at this
      omega
    have hreq := (hroleIdx_ex s).choose_spec.2
    have hm_role : e.2 <
        (dp.roles[(hroleIdx_ex s).choose]'(hroleIdx_ex s).choose_spec.1).steps.length := by
      rw [Session.instSteps_eq, ← hreq, DagRole.toRole_steps, List.length_map,
        List.length_map] at hm_inst
      exact hm_inst
    have hinst_get : (sessions s).instSteps[e.2]'hm_inst = (tag[p]'hp).2 := by
      have h1 : ((tag.filter (fun q => q.1 == s)).map Prod.snd)[e.2]'(by simp [he2, hm_filt]) =
          (tag[p]'hp).2 := by
        simp [he2, hfilt_get]
      rw [← h1]
      have h2 : ((tag.filter (fun q => q.1 == s)).map Prod.snd ++ rest)[e.2]'(by
          rw [hrest]; exact hm_inst) =
          ((tag.filter (fun q => q.1 == s)).map Prod.snd)[e.2]'(by simp [he2, hm_filt]) :=
        List.getElem_append_left (by simp [he2, hm_filt])
      simpa [hrest] using h2
    have hr_val := hwf.2.2.1 _ (List.getElem_mem (hroleIdx_ex s).choose_spec.1)
    let r := dp.roles[(hroleIdx_ex s).choose]'(hroleIdx_ex s).choose_spec.1
    have hstep_m := List.getElem_mem hm_role
    have hp1 := (hr_val.2 _ hstep_m).1
    have hp2 := (hr_val.2 _ hstep_m).2
    have h1_mem : (r.steps[e.2]'hm_role).1 ∈ roleStepIndices r.steps := by
      rw [roleStepIndices_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hstep_m)
    have h2_mem : (r.steps[e.2]'hm_role).2 ∈ roleStepIndices r.steps := by
      rw [roleStepIndices_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hstep_m)
    have h1r : (downClosure dp.nodes (initMaskOfIndices dp.nodes.length
        (roleStepIndices r.steps))).getD (r.steps[e.2]'hm_role).1 false = true := by
      rw [downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hp1]
      exact Term.subset_subtermsSet _ _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_, h1_mem, evalDag_getD_eq_getElem dp.nodes hp1⟩))
    have h2r : (downClosure dp.nodes (initMaskOfIndices dp.nodes.length
        (roleStepIndices r.steps))).getD (r.steps[e.2]'hm_role).2 false = true := by
      rw [downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hp2]
      exact Term.subset_subtermsSet _ _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_, h2_mem, evalDag_getD_eq_getElem dp.nodes hp2⟩))
    refine ⟨by simpa [hs_eq] using hm_role, ?_⟩
    rw [← hinst_get]
    have he1_val : e.1 = s.val := congrArg Fin.val hs_eq
    have hrole_eq : (mkSessWitness s).roleIdx = (hroleIdx_ex s).choose := rfl
    rw [xiStepIndex_eq, he1_val, hsessWits_get s]; dsimp only
    rw [hrole_eq, list_getD_eq_np dp.roles defaultDagRole (hroleIdx_ex s).choose_spec.1,
      list_getD_eq_np r.steps (0, 0) hm_role]
    have ht1 := (hsess_tau_spec s (r.steps[e.2]'hm_role).1 hp1).2 h1r
    have ht2 := (hsess_tau_spec s (r.steps[e.2]'hm_role).2 hp2).2 h2r
    rw [← evalDag_getD_eq_getElem dp.nodes hp1] at ht1
    rw [← evalDag_getD_eq_getElem dp.nodes hp2] at ht2
    rw [ht1, ht2]
    have hsteps_eq : (sessions s).role.steps =
        r.steps.map (fun p =>
          ((evalDag dp.nodes).getD p.1 (.name 0), (evalDag dp.nodes).getD p.2 (.name 0))) := by
      have h1 := congrArg Role.steps hreq.symm
      rwa [DagRole.toRole_steps] at h1
    simp only [Session.instSteps_eq, hsteps_eq, List.getElem_map]
    rfl
  have hinter_chk : interleavingCheck K dp.roles sessWits taggedXi = true := by
    rw [interleavingCheck_eq_true_iff]
    refine ⟨hsessWits_len, ?_⟩
    intro p hp
    have hpl : p < tag.length := by omega
    rw [list_getD_eq_np taggedXi (0, 0) hp]
    have hs : (taggedXi[p]'hp).1 < K := by
      rw [mkTaggedXi_getElem tag hpl]; exact (tag[p]'hpl).1.isLt
    have hidx := (hroleIdx_ex ⟨(taggedXi[p]'hp).1, hs⟩).choose_spec.1
    have hst := (htxi_step_eq p hpl).1
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hsessWits_get ⟨(taggedXi[p]'hp).1, hs⟩]
      dsimp only [mkSessWitness]
      rw [list_getD_eq_np dp.roles defaultDagRole hidx]
      exact hst
    · intro q hqp
      have hql : q < tag.length := lt_trans hqp hpl
      rw [list_getD_eq_np taggedXi (0, 0) (by omega), mkTaggedXi_getElem tag hql,
        mkTaggedXi_getElem tag hpl]
      by_cases hsame : (tag[q]'hql).1.val = (tag[p]'hpl).1.val
      · right
        have hfin : (tag[q]'hql).1 = (tag[p]'hpl).1 := Fin.ext hsame
        rw [hfin]
        exact filter_take_length_lt tag (fun x => x.1 == (tag[p]'hpl).1) hqp (le_of_lt hpl)
          (by simp [hfin])
      · exact Or.inl hsame
    · rw [mkTaggedXi_getElem tag hpl]
      by_cases hz : ((tag.take p).filter (fun x => x.1 == (tag[p]'hpl).1)).length = 0
      · exact Or.inl hz
      · right
        rcases exists_pred_filter_take tag (fun x => x.1 == (tag[p]'hpl).1) (le_of_lt hpl)
          (by omega) with ⟨q, hqp, hPq, hlenq⟩
        have hql : q < tag.length := lt_trans hqp hpl
        have hfin : (tag[q]'hql).1 = (tag[p]'hpl).1 := by simpa using hPq
        refine ⟨q, hqp, ?_, ?_⟩
        · rw [list_getD_eq_np taggedXi (0, 0) (by omega), mkTaggedXi_getElem tag hql]
          exact congrArg Fin.val hfin
        · rw [list_getD_eq_np taggedXi (0, 0) (by omega), mkTaggedXi_getElem tag hql, hfin]
          exact hlenq
  have htxi_len_le : taggedXi.length ≤ K * L := by
    rw [htxi_len, length_eq_sum_filter_fin tag]
    have hbound : ∀ s : Fin K, (tag.filter (fun q => q.1 == s)).length ≤ L := by
      intro s
      rcases htag_pref s with ⟨rest, hrest⟩
      have h1 : (tag.filter (fun q => q.1 == s)).length ≤ (sessions s).instSteps.length := by
        have := congrArg List.length hrest
        simp only [List.length_append, List.length_map] at this
        omega
      have hreq := (hroleIdx_ex s).choose_spec.2
      have hidx := (hroleIdx_ex s).choose_spec.1
      have h2 : (sessions s).instSteps.length =
          (dp.roles[(hroleIdx_ex s).choose]'hidx).steps.length := by
        have hsteps_eq := congrArg Role.steps hreq.symm
        rw [Session.instSteps_eq, hsteps_eq, DagRole.toRole_steps, List.length_map, List.length_map]
      exact le_trans h1 (h2 ▸ role_steps_length_le_encDagProtocol (List.getElem_mem hidx))
    calc ∑ s : Fin K, (tag.filter (fun q => q.1 == s)).length
        ≤ ∑ _s : Fin K, L := Finset.sum_le_sum (fun s _ => hbound s)
      _ = K * L := by simp
  -- Step 5: Build `sigmaNodes = dagOfTermSet (σ.nfApplySet 0 T_p)`, `sigmaMap`, `secretIdx`
  let S_sig : Finset (Term ℕ ℕ ℕ) := σ.nfApplySet 0 T_p
  have hS_sig_norm : ∀ u ∈ S_sig, Term.IsNormalized 0 u := by
    intro u hu
    rcases Subst.mem_nfApplySet.mp hu with ⟨v, _, rfl⟩
    exact Term.isNormalized_nf 0 _
  let sigmaNodes := dagOfTermSet S_sig
  rcases dagOfTermSet_spec hS_sig_norm with ⟨hwf_sig, hsig_len_eq, hsig_toFinset, hsig_mem⟩
  have hsig_len_le : sigmaNodes.length ≤ (K + 1) * L + 1 := by
    rw [hsig_len_eq]
    have h1 := le_trans hS_card hT_card
    nlinarith
  have hsig_idx_spec : ∀ u ∈ Term.subtermsSet idKey S_sig,
      (evalDag sigmaNodes).idxOf u < sigmaNodes.length ∧
      (evalDag sigmaNodes).getD ((evalDag sigmaNodes).idxOf u) (.name 0) = u := by
    intro u hu
    rcases hsig_mem u hu with ⟨j, hj, rfl⟩
    have hidx := List.Nodup.idxOf_getElem (evalDag_nodup hwf_sig) j
      (by rw [evalDag_length]; exact hj)
    rw [hidx, evalDag_getD_eq_getElem sigmaNodes hj]
    exact ⟨hj, rfl⟩
  have hsec_in_sig : Term.name (V := ℕ) (K := ℕ) 1 ∈ Term.subtermsSet idKey S_sig := by
    refine Term.subset_subtermsSet _ _ (Subst.mem_nfApplySet.mpr ⟨.name 1, ?_, by simp⟩)
    exact secret_mem_constSet idKey 1 dp.toProtocol sessions ξ
  let secretIdx := (evalDag sigmaNodes).idxOf (.name 1)
  have hsec_lt : secretIdx < sigmaNodes.length := (hsig_idx_spec _ hsec_in_sig).1
  have hsec_eval : (evalDag sigmaNodes)[secretIdx]'(by rw [evalDag_length]; exact hsec_lt) =
      .name 1 := by
    rw [← evalDag_getD_eq_getElem sigmaNodes hsec_lt]
    exact (hsig_idx_spec _ hsec_in_sig).2
  have hsec_tag : sigmaNodes[secretIdx].tag = 1 := by
    have hct := evalDag_ctorTag hwf_sig hsec_lt; rw [hsec_eval] at hct; exact hct.symm
  have hsec_arg : sigmaNodes[secretIdx].arg1 = 1 := by
    rw [evalDag_getElem_eq_name hsec_lt hsec_tag] at hsec_eval
    exact Term.name.inj hsec_eval
  let xiRoots := xiAllSessIndices dp.initKnowledge dpToSess dp.roles sessWits taggedXi
  let xiReach := downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)
  have hroots_lt : ∀ j ∈ xiRoots, j < sessNodes.length := by
    intro j hj
    simp only [xiRoots, xiAllSessIndices_eq, List.mem_append, List.mem_map] at hj
    rcases hj with (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact (hdpToSess_spec i (hwf.2.1 i hi)).1
    · rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
      have hpl : p < tag.length := by omega
      have hs : (taggedXi[p]'hp).1 < K := by
        rw [mkTaggedXi_getElem tag hpl]; exact (tag[p]'hpl).1.isLt
      have hidx := (hroleIdx_ex ⟨(taggedXi[p]'hp).1, hs⟩).choose_spec.1
      have hr_val := hwf.2.2.1 _ (List.getElem_mem hidx)
      have hm := (htxi_step_eq p hpl).1
      have hrole_eq : (mkSessWitness ⟨(taggedXi[p]'hp).1, hs⟩).roleIdx =
          (hroleIdx_ex ⟨(taggedXi[p]'hp).1, hs⟩).choose := rfl
      rw [xiStepIndex_eq, hsessWits_get ⟨(taggedXi[p]'hp).1, hs⟩]; dsimp only
      rw [hrole_eq, list_getD_eq_np dp.roles defaultDagRole hidx, list_getD_eq_np _ (0, 0) hm]
      exact (hsess_tau_spec ⟨(taggedXi[p]'hp).1, hs⟩ _ (hr_val.2 _ (List.getElem_mem hm)).1).1
    · rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
      have hpl : p < tag.length := by omega
      have hs : (taggedXi[p]'hp).1 < K := by
        rw [mkTaggedXi_getElem tag hpl]; exact (tag[p]'hpl).1.isLt
      have hidx := (hroleIdx_ex ⟨(taggedXi[p]'hp).1, hs⟩).choose_spec.1
      have hr_val := hwf.2.2.1 _ (List.getElem_mem hidx)
      have hm := (htxi_step_eq p hpl).1
      have hrole_eq : (mkSessWitness ⟨(taggedXi[p]'hp).1, hs⟩).roleIdx =
          (hroleIdx_ex ⟨(taggedXi[p]'hp).1, hs⟩).choose := rfl
      rw [xiStepIndex_eq, hsessWits_get ⟨(taggedXi[p]'hp).1, hs⟩]; dsimp only
      rw [hrole_eq, list_getD_eq_np dp.roles defaultDagRole hidx, list_getD_eq_np _ (0, 0) hm]
      exact (hsess_tau_spec ⟨(taggedXi[p]'hp).1, hs⟩ _ (hr_val.2 _ (List.getElem_mem hm)).2).1
  have hroots_sub_Tp : (xiRoots.map (fun j => (evalDag sessNodes).getD j (.name 0))).toFinset ⊆
      dp.toProtocol.initKnowledge ∪ stepTerms ξ := by
    intro w hw
    simp only [xiRoots, xiAllSessIndices_eq, List.map_append, List.map_map, List.mem_toFinset,
      List.mem_append, List.mem_map, Finset.mem_union, DagProtocol.toProtocol_initKnowledge,
      mem_stepTerms, Function.comp_apply] at hw ⊢
    rcases hw with (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · left
      refine ⟨i, hi, ?_⟩
      rw [evalDag_getD_eq_getElem dp.nodes (hwf.2.1 i hi), ← (hdpToSess_spec i (hwf.2.1 i hi)).2]
    · right
      rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
      have hpl : p < tag.length := by omega
      have hstep := (htxi_step_eq p hpl).2
      have hxi_mem : (tag[p]'hpl).2 ∈ ξ := by
        rw [← htag_snd]; exact List.mem_map_of_mem (List.getElem_mem hpl)
      exact ⟨(tag[p]'hpl).2, hxi_mem, Or.inl (congrArg Prod.fst hstep)⟩
    · right
      rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
      have hpl : p < tag.length := by omega
      have hstep := (htxi_step_eq p hpl).2
      have hxi_mem : (tag[p]'hpl).2 ∈ ξ := by
        rw [← htag_snd]; exact List.mem_map_of_mem (List.getElem_mem hpl)
      exact ⟨(tag[p]'hpl).2, hxi_mem, Or.inr (congrArg Prod.snd hstep)⟩
  let sigmaMap : List ℕ := (List.range sessNodes.length).map (fun j =>
    if xiReach.getD j false then
      (evalDag sigmaNodes).idxOf (Term.nf 0 (σ.apply ((evalDag sessNodes).getD j (.name 0))))
    else 0)
  have hsigMap_len : sigmaMap.length = sessNodes.length := by simp [sigmaMap]
  have hsigMap_spec : ∀ j (hj : j < sessNodes.length),
      sigmaMap.getD j 0 < sigmaNodes.length ∧
      (xiReach.getD j false = true →
        (evalDag sigmaNodes).getD (sigmaMap.getD j 0) (.name 0) =
          Term.nf 0 (σ.apply ((evalDag sessNodes)[j]'(by rw [evalDag_length]; exact hj)))) := by
    intro j hj
    have hget : sigmaMap.getD j 0 =
        if xiReach.getD j false then
          (evalDag sigmaNodes).idxOf (Term.nf 0 (σ.apply ((evalDag sessNodes).getD j (.name 0))))
        else 0 := by
      rw [list_getD_eq_np sigmaMap 0 (by omega)]; simp [sigmaMap]
    by_cases hrj : xiReach.getD j false = true
    · have hu_in_Tp : (evalDag sessNodes)[j]'(by rw [evalDag_length]; exact hj) ∈ T_p := by
        have h1 := (downClosure_initMask_getD_iff hwf_sess hroots_lt hj).mp hrj
        have h2 := Term.subtermsSet_mono hroots_sub_Tp h1
        rcases Term.mem_subtermsSet.mp h2 with ⟨u, hu, hju⟩
        rcases Finset.mem_union.mp hu with hu0 | huxi
        · exact mem_constSet_trans
            (initKnowledge_subset_constSet idKey 1 dp.toProtocol sessions ξ hu0) hju
        · exact mem_constSet_trans
            (stepTerms_subset_constSet idKey 1 dp.toProtocol sessions ξ huxi) hju
      have hnf_in : Term.nf 0
          (σ.apply ((evalDag sessNodes)[j]'(by rw [evalDag_length]; exact hj))) ∈
          Term.subtermsSet idKey S_sig :=
        Term.subset_subtermsSet _ _ (Subst.mem_nfApplySet.mpr ⟨_, hu_in_Tp, rfl⟩)
      have hsp := hsig_idx_spec _ hnf_in
      rw [hget, hrj, evalDag_getD_eq_getElem sessNodes hj]
      exact ⟨hsp.1, fun _ => hsp.2⟩
    · have hrj_f : xiReach.getD j false = false := Bool.eq_false_iff.mpr hrj
      rw [hget, hrj_f]
      exact ⟨Nat.zero_lt_of_lt hsec_lt, fun h => (Bool.false_ne_true h).elim⟩
  have hsig_no_var : ∀ k (hk : k < sigmaNodes.length), sigmaNodes[k].tag ≠ 0 := by
    intro k hk ht0
    have hmem : (evalDag sigmaNodes)[k]'(by rw [evalDag_length]; exact hk) ∈
        Term.subtermsSet idKey S_sig := by
      rw [← hsig_toFinset, List.mem_toFinset]; exact List.getElem_mem _
    have hat := hS_atoms _ hmem
    rw [evalDag_getElem_eq_var hk ht0, Term.atomsIn_var] at hat
    exact Finset.notMem_empty _ hat
  have hsigMap_chk : sigmaMapCheck sessNodes sigmaNodes xiReach sigmaMap = true :=
    sigmaMapCheck_complete hwf_sess hwf_sig hroots_lt hsig_no_var hsigMap_len hsigMap_spec
  -- Step 6: Verify `derivStepsCheck`
  have hroot_sigma_eval : ∀ j ∈ xiRoots,
      (evalDag sigmaNodes).getD (sigmaMap.getD j 0) (.name 0) =
        Term.nf 0 (σ.apply ((evalDag sessNodes).getD j (.name 0))) := by
    intro j hj
    have hjl := hroots_lt j hj
    have hrj : xiReach.getD j false = true := by
      rw [downClosure_initMask_getD_iff hwf_sess hroots_lt hjl]
      exact Term.subset_subtermsSet _ _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨j, hj, evalDag_getD_eq_getElem sessNodes hjl⟩))
    rw [evalDag_getD_eq_getElem sessNodes hjl]
    exact (hsigMap_spec j hjl).2 hrj
  have hderiv_chk : derivStepsCheck dp.initKnowledge dpToSess dp.roles sessWits sigmaNodes
      sigmaMap taggedXi secretIdx = true := by
    rw [derivStepsCheck_eq_true_iff]
    let initSigma := dp.initKnowledge.map (fun i => sigmaMap.getD (dpToSess.getD i 0) 0)
    let sendSigma := taggedXi.map (fun e => sigmaMap.getD (xiStepIndex dp.roles sessWits e).2 0)
    let recvSigma := taggedXi.map (fun e => sigmaMap.getD (xiStepIndex dp.roles sessWits e).1 0)
    have hprem_lt : ∀ p ≤ taggedXi.length,
        ∀ k ∈ initSigma ++ (List.range p).map (fun q => sendSigma.getD q 0),
          k < sigmaNodes.length := by
      intro p hp k hk
      rcases List.mem_append.mp hk with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
        exact (hsigMap_spec _ (hdpToSess_spec i (hwf.2.1 i hi)).1).1
      · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩
        have hqp : q < p := List.mem_range.mp hq
        have hql : q < taggedXi.length := lt_of_lt_of_le hqp hp
        rw [list_getD_eq_np sendSigma 0 (by simpa [sendSigma] using hql)]
        simp only [sendSigma, List.getElem_map]
        have hmem : (xiStepIndex dp.roles sessWits (taggedXi[q]'hql)).2 ∈ xiRoots :=
          List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hql))
        exact (hsigMap_spec _ (hroots_lt _ hmem)).1
    have hprem_eq : ∀ p ≤ taggedXi.length,
        ((initSigma ++ (List.range p).map (fun q => sendSigma.getD q 0)).map
          (fun k => (evalDag sigmaNodes).getD k (.name 0))).toFinset =
        σ.nfApplySet 0 (knowledgeAt dp.toProtocol.initKnowledge ξ p) := by
      intro p hp
      ext t
      simp only [initSigma, List.map_append, List.map_map, List.mem_toFinset, List.mem_append,
        List.mem_map, List.mem_range, Subst.mem_nfApplySet, mem_knowledgeAt,
        DagProtocol.toProtocol_initKnowledge, Function.comp_apply]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨q, hqp, rfl⟩)
        · have hmem : dpToSess.getD i 0 ∈ xiRoots :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
          refine ⟨(evalDag dp.nodes).getD i (.name 0), Or.inl ⟨i, hi, rfl⟩, ?_⟩
          rw [hroot_sigma_eval _ hmem, evalDag_getD_eq_getElem dp.nodes (hwf.2.1 i hi),
            (hdpToSess_spec i (hwf.2.1 i hi)).2]
        · have hql : q < taggedXi.length := lt_of_lt_of_le hqp hp
          have hqtag : q < tag.length := by omega
          have hqtake : q < (ξ.take p).length := by rw [List.length_take]; omega
          have hmem : (xiStepIndex dp.roles sessWits (taggedXi[q]'hql)).2 ∈ xiRoots :=
            List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hql))
          refine ⟨(ξ.take p)[q].2, Or.inr ⟨(ξ.take p)[q], List.getElem_mem hqtake, rfl⟩, ?_⟩
          rw [list_getD_eq_np sendSigma 0 (by simpa [sendSigma] using hql)]
          simp only [sendSigma, List.getElem_map, List.getElem_take]
          have hstep2 : (evalDag sessNodes).getD (xiStepIndex dp.roles sessWits (taggedXi[q]'hql)).2
              (.name 0) = (tag[q]'hqtag).2.2 := congrArg Prod.snd (htxi_step_eq q hqtag).2
          rw [hroot_sigma_eval _ hmem, hstep2]
          have hxi_q : ξ[q]'(by omega) = (tag[q]'hqtag).2 := by
            have := congrArg (fun l => l[q]?) htag_snd
            simp only [List.getElem?_map, List.getElem?_eq_getElem hqtag,
              List.getElem?_eq_getElem (show q < ξ.length by omega), Option.map_some] at this
            exact (Option.some.inj this).symm
          rw [hxi_q]
      · rintro ⟨u, ⟨i, hi, rfl⟩ | ⟨step, hstep, rfl⟩, rfl⟩
        · left
          have hmem : dpToSess.getD i 0 ∈ xiRoots :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
          refine ⟨i, hi, ?_⟩
          rw [hroot_sigma_eval _ hmem, evalDag_getD_eq_getElem dp.nodes (hwf.2.1 i hi),
            (hdpToSess_spec i (hwf.2.1 i hi)).2]
        · right
          rcases List.mem_iff_getElem.mp hstep with ⟨q, hq, rfl⟩
          have hqp : q < p := by rw [List.length_take] at hq; omega
          have hql : q < taggedXi.length := lt_of_lt_of_le hqp hp
          have hqtag : q < tag.length := by omega
          have hmem : (xiStepIndex dp.roles sessWits (taggedXi[q]'hql)).2 ∈ xiRoots :=
            List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hql))
          refine ⟨q, hqp, ?_⟩
          rw [list_getD_eq_np sendSigma 0 (by simpa [sendSigma] using hql)]
          simp only [sendSigma, List.getElem_map, List.getElem_take]
          have hstep2 : (evalDag sessNodes).getD (xiStepIndex dp.roles sessWits (taggedXi[q]'hql)).2
              (.name 0) = (tag[q]'hqtag).2.2 := congrArg Prod.snd (htxi_step_eq q hqtag).2
          rw [hroot_sigma_eval _ hmem, hstep2]
          have hxi_q : ξ[q]'(by omega) = (tag[q]'hqtag).2 := by
            have := congrArg (fun l => l[q]?) htag_snd
            simp only [List.getElem?_map, List.getElem?_eq_getElem hqtag,
              List.getElem?_eq_getElem (show q < ξ.length by omega), Option.map_some] at this
            exact (Option.some.inj this).symm
          rw [hxi_q]
    refine ⟨hsec_lt, by rwa [list_getD_eq_np sigmaNodes defaultDagNode hsec_lt],
        by rwa [list_getD_eq_np sigmaNodes defaultDagNode hsec_lt], ?_, ?_⟩
    · intro p hp
      have hptag : p < tag.length := by omega
      have hpxi : p < ξ.length := by omega
      rw [derivCheckCore_eq_true_iff]
      have hmem : (xiStepIndex dp.roles sessWits (taggedXi[p]'hp)).1 ∈ xiRoots :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hp)))
      have hrecv_lt : recvSigma.getD p 0 < sigmaNodes.length := by
        rw [list_getD_eq_np recvSigma 0 (by simpa [recvSigma] using hp)]
        simp only [recvSigma, List.getElem_map]
        exact (hsigMap_spec _ (hroots_lt _ hmem)).1
      refine ⟨hwf_sig, hprem_lt p (le_of_lt hp), hrecv_lt, ?_⟩
      rw [hprem_eq p (le_of_lt hp), list_getD_eq_np recvSigma 0 (by simpa [recvSigma] using hp)]
      simp only [recvSigma, List.getElem_map]
      have hstep1 : (evalDag sessNodes).getD (xiStepIndex dp.roles sessWits (taggedXi[p]'hp)).1
          (.name 0) = (tag[p]'hptag).2.1 := congrArg Prod.fst (htxi_step_eq p hptag).2
      rw [hroot_sigma_eval _ hmem, hstep1]
      have hxi_p : ξ[p]'hpxi = (tag[p]'hptag).2 := by
        have := congrArg (fun l => l[p]?) htag_snd
        simp only [List.getElem?_map, List.getElem?_eq_getElem hptag,
          List.getElem?_eq_getElem hpxi, Option.map_some] at this
        exact (Option.some.inj this).symm
      rw [← hxi_p]
      exact hsteps_der p hpxi
    · rw [derivCheckCore_eq_true_iff]
      have hsend_range : (List.range taggedXi.length).map (fun q => sendSigma.getD q 0) =
          sendSigma := by
        refine List.ext_getElem (by simp [sendSigma]) (fun q hq1 hq2 => ?_)
        simp [hq2]
      refine ⟨hwf_sig, ?_, hsec_lt, ?_⟩
      · change ∀ k ∈ initSigma ++ sendSigma, k < sigmaNodes.length
        rw [← hsend_range]; exact hprem_lt taggedXi.length le_rfl
      · change Derivation.Derives 0 idKey
          ((initSigma ++ sendSigma).map (fun k => (evalDag sigmaNodes).getD k (.name 0))).toFinset
          ((evalDag sigmaNodes).getD secretIdx (.name 0))
        rw [← hsend_range, hprem_eq taggedXi.length le_rfl,
          evalDag_getD_eq_getElem sigmaNodes hsec_lt, hsec_eval]
        have hlen_xi : taggedXi.length = ξ.length := by omega
        rw [hlen_xi]
        exact hsec_der
  -- Step 7: Assemble witness `w` and prove polynomial bit-length bound
  let w : AttackWitness :=
    ⟨sessNodes, dpRank, sessRank, dpToSess, sessWits, sigmaNodes, sigmaMap, taggedXi, secretIdx⟩
  have hw_chk : insecurityCheck K (dp, w) = true := by
    rw [insecurityCheck_eq_true_iff]
    exact ⟨(protWellFormedBool_eq_true_iff dp).mpr hwf, hwf_sess, hdpR_chk, hsessR_chk,
      hdpToSess_chk, List.all_eq_true.mp hsess_all_chk, hcoh_chk, hinter_chk, hsigMap_chk,
      hderiv_chk⟩
  let N := (K + 1) * L + 2
  let bNat := L + K + 4
  have hL_pos : 1 ≤ L := by
    dsimp only [L]; rw [encDagProtocol_apply, encDagProtocolFields, length_encPair]; omega
  have hK_lt_N : K < N := by
    have : K + 1 ≤ (K + 1) * L := Nat.le_mul_of_pos_right _ hL_pos
    dsimp only [N]; omega
  have hL_lt_N : L < N := by
    have : L ≤ (K + 1) * L := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
    dsimp only [N]; omega
  have hsess_lt_N : sessNodes.length < N := by dsimp only [N]; omega
  have hsig_lt_N : sigmaNodes.length < N := by dsimp only [N]; omega
  have hN_le_max : N ≤ max (max B N) 7 := le_trans (le_max_right B N) (le_max_left _ _)
  have hbNat_bound : ∀ x, x < max (max B N) 7 → (encNat x).length ≤ bNat := by
    intro x hx
    by_cases h1 : x < B
    · exact le_trans (length_encNat_of_lt_atomBound K hwf h1) (by omega)
    · have ⟨hNlt, h7lt⟩ := nat_bound_lt_two_pow K L
      have hx_lt : x < 2 ^ bNat := by
        dsimp only [bNat]
        have hx2 : x < max N 7 := by omega
        omega
      exact length_encNat_le_of_lt_two_pow hx_lt
  have hbNat_of_lt_N : ∀ x, x < N → (encNat x).length ≤ bNat :=
    fun x hx => hbNat_bound x (lt_of_lt_of_le hx hN_le_max)
  let bNode := 6 * bNat + 3 + N * (2 * bNat + 1)
  have hb_sessNodes : (encList encDagNode sessNodes).length ≤ N * (2 * bNode + 1) :=
    le_trans (length_encList_le encDagNode sessNodes
        (encDagNode_length_le_of_wellFormed hwf_sess (le_of_lt hsess_lt_N) hsess_atoms hbNat_bound))
      (Nat.mul_le_mul_right _ (le_of_lt hsess_lt_N))
  have hb_dpRank : (encList encNat dpRank).length ≤ N * (2 * bNat + 1) :=
    le_trans (length_encList_le encNat dpRank (fun x hx => hbNat_of_lt_N x (by
        have := hdpR_lt x hx; omega)))
      (Nat.mul_le_mul_right _ (by dsimp only [dpRank]; rw [hdpR_len]; omega))
  have hb_sessRank : (encList encNat sessRank).length ≤ N * (2 * bNat + 1) :=
    le_trans (length_encList_le encNat sessRank (fun x hx =>
        hbNat_of_lt_N x (lt_trans (hsessR_lt x hx) hsess_lt_N)))
      (Nat.mul_le_mul_right _ (by
        dsimp only [sessRank]; rw [hsessR_len]; exact le_of_lt hsess_lt_N))
  have hb_dpToSess : (encList encNat dpToSess).length ≤ N * (2 * bNat + 1) :=
    le_trans (length_encList_le encNat dpToSess (fun j hj => by
        rw [List.mem_iff_getElem] at hj
        rcases hj with ⟨i, hi, rfl⟩
        have hil : i < dp.nodes.length := by simpa [hdpToSess_len] using hi
        have := (hdpToSess_spec i hil).1
        rw [list_getD_eq_np dpToSess 0 hi] at this
        exact hbNat_of_lt_N _ (lt_trans this hsess_lt_N)))
      (Nat.mul_le_mul_right _ (by omega))
  have hb_sessions :
      (encList encDagSessionWitness sessWits).length ≤
        K * (2 * (2 * bNat + 1 + N * (2 * bNat + 1)) + 1) := by
    refine le_trans (length_encList_le encDagSessionWitness sessWits (fun sw hsw => ?_))
      (by rw [hsessWits_len])
    rcases List.mem_map.mp hsw with ⟨s, _, rfl⟩
    have hr_lt : (mkSessWitness s).roleIdx < N := by
      have h1 := (hroleIdx_ex s).choose_spec.1
      have h2 := roles_length_le_encDagProtocol dp
      change (hroleIdx_ex s).choose < N; omega
    have ht_len : (mkSessWitness s).tauMap.length ≤ N := by
      have : (mkSessWitness s).tauMap.length = dp.nodes.length := by simp [mkSessWitness]
      omega
    have ht_enc : (encList encNat (mkSessWitness s).tauMap).length ≤ N * (2 * bNat + 1) :=
      le_trans (length_encList_le encNat (mkSessWitness s).tauMap (fun j hj => by
          rw [List.mem_iff_getElem] at hj
          rcases hj with ⟨i, hi, rfl⟩
          have hil : i < dp.nodes.length := by simpa [mkSessWitness] using hi
          have := (hsess_tau_spec s i hil).1
          rw [list_getD_eq_np _ 0 hi] at this
          exact hbNat_of_lt_N _ (lt_trans this hsess_lt_N)))
        (Nat.mul_le_mul_right _ ht_len)
    have hsw_len : (encDagSessionWitness (mkSessWitness s)).length =
        2 * (encNat (mkSessWitness s).roleIdx).length + 1 +
          (encList encNat (mkSessWitness s).tauMap).length := by
      rw [encDagSessionWitness_apply, encDagSessionWitnessFields, length_encPair]
    have := hbNat_of_lt_N _ hr_lt
    omega
  have hsig_atoms : ∀ i (hi : i < sigmaNodes.length),
      Term.AtomsIn (Finset.range B) (Finset.range B)
        ((evalDag sigmaNodes)[i]'(by rw [evalDag_length]; exact hi)) := by
    intro i hi
    have hmem : (evalDag sigmaNodes)[i]'(by rw [evalDag_length]; exact hi) ∈
        Term.subtermsSet idKey S_sig := by
      rw [← hsig_toFinset, List.mem_toFinset]; exact List.getElem_mem _
    have hat := hS_atoms _ hmem
    rw [Term.atomsIn_iff_subterms] at hat ⊢
    exact ⟨fun x hx => absurd (hat.1 x hx) (Finset.notMem_empty x), hat.2⟩
  have hb_sigmaNodes : (encList encDagNode sigmaNodes).length ≤ N * (2 * bNode + 1) :=
    le_trans (length_encList_le encDagNode sigmaNodes
        (encDagNode_length_le_of_wellFormed hwf_sig (le_of_lt hsig_lt_N) hsig_atoms hbNat_bound))
      (Nat.mul_le_mul_right _ (le_of_lt hsig_lt_N))
  have hb_sigmaMap : (encList encNat sigmaMap).length ≤ N * (2 * bNat + 1) :=
    le_trans (length_encList_le encNat sigmaMap (fun k hk => by
        rw [List.mem_iff_getElem] at hk
        rcases hk with ⟨j, hj, rfl⟩
        have hjl : j < sessNodes.length := by simpa [hsigMap_len] using hj
        have := (hsigMap_spec j hjl).1
        rw [list_getD_eq_np sigmaMap 0 hj] at this
        exact hbNat_of_lt_N _ (lt_trans this hsig_lt_N)))
      (Nat.mul_le_mul_right _ (by omega))
  have hb_taggedXi :
      (encList (encPair encNat encNat) taggedXi).length ≤
        (K * L) * (2 * (3 * bNat + 1) + 1) := by
    refine le_trans (length_encList_le (encPair encNat encNat) taggedXi (fun e he => ?_))
      (Nat.mul_le_mul_right _ htxi_len_le)
    rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
    have hpl : p < tag.length := by omega
    have hs : (taggedXi[p]'hp).1 < K := by
      rw [mkTaggedXi_getElem tag hpl]; exact (tag[p]'hpl).1.isLt
    have hm := (htxi_step_eq p hpl).1
    have hidx := (hroleIdx_ex ⟨(taggedXi[p]'hp).1, hs⟩).choose_spec.1
    have hstep_le := role_steps_length_le_encDagProtocol (List.getElem_mem hidx)
    rw [length_encPair]
    have h1 := hbNat_of_lt_N _ (lt_trans hs hK_lt_N)
    have h2 := hbNat_of_lt_N _ (lt_of_lt_of_le hm (le_trans hstep_le (le_of_lt hL_lt_N)))
    omega
  have hb_sec : (encNat secretIdx).length ≤ bNat := hbNat_of_lt_N _ (lt_trans hsec_lt hsig_lt_N)
  have hw_len_le : (encAttackWitness w).length ≤ (witnessPoly K).eval L := by
    have hlen_w : (encAttackWitness w).length =
        2 * (encList encDagNode sessNodes).length + 1 +
        (2 * (encList encNat dpRank).length + 1 +
          (2 * (encList encNat sessRank).length + 1 +
            (2 * (encList encNat dpToSess).length + 1 +
              (2 * (encList encDagSessionWitness sessWits).length + 1 +
                (2 * (encList encDagNode sigmaNodes).length + 1 +
                  (2 * (encList encNat sigmaMap).length + 1 +
                    (2 * (encList (encPair encNat encNat) taggedXi).length + 1 +
                      (encNat secretIdx).length))))))) := by
      rw [encAttackWitness_apply, encAttackWitnessFields]
      simp only [w, length_encPair]
    rw [hlen_w]
    simp only [witnessPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact witness_length_poly_bound K L _ _ _ _ _ _ _ _ _
      hb_sessNodes hb_dpRank hb_sessRank hb_dpToSess hb_sessions
      hb_sigmaNodes hb_sigmaMap hb_taggedXi hb_sec
  exact ⟨w, hw_chk, hw_len_le⟩

/-! ### Main Theorem (Section 3.4) and Non-Vacuity Witnesses -/

/-- **Section 3.4 Main Theorem** (`main.tex:755–764`): for every fixed number of sessions `K : ℕ`,
the `K`-bounded protocol insecurity problem with XOR (`dagKBoundedInsecurity K`) belongs to
`Cslib.Complexity.NP`. -/
theorem thm_kBoundedInsecurity_mem_NP (K : ℕ) :
    dagKBoundedInsecurity K ∈ Cslib.Complexity.NP encDagProtocol :=
  Cslib.Complexity.mem_NP_of_check decoderAttackWitness
    (computableInPolyTime_insecurityCheck K)
    (insecurityCheck_sound K)
    (insecurityCheck_complete K)

/-- Concrete non-vacuity witness for `dagKBoundedInsecurity 1`: an XOR-oracle protocol is
well-formed and admits a 1-session attack revealing `Term.name 1`, whereas a constant-output
protocol is well-formed and admits no 1-session attack revealing `Term.name 1`. -/
theorem non_vacuity_dagKBoundedInsecurity :
    ∃ pos neg : DagProtocol,
      pos.WellFormed ∧ pos ∈ dagKBoundedInsecurity 1 ∧
      neg.WellFormed ∧ neg ∉ dagKBoundedInsecurity 1 := by
  let x0 : Term ℕ ℕ ℕ := .var 0
  let s1 : Term ℕ ℕ ℕ := .name 1
  let a2 : Term ℕ ℕ ℕ := .name 2
  let x0s1 : Term ℕ ℕ ℕ := Term.nf 0 (.xor [x0, s1])
  have hx0_lt_s1 : x0 < s1 :=
    (Term.lt_iff_ctorTag_lt (by decide : x0.ctorTag ≠ s1.ctorTag)).mpr (by decide)
  have hx0s1_eq : x0s1 = .xor [x0, s1] := by
    have hnorm : Term.IsNormalized 0 (.xor [x0, s1]) :=
      Term.isNormalized_xor_of_pairwise (by simp)
        (by simp [hx0_lt_s1])
        (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨trivial, by simp [x0], Term.isNormalized_var 0 0⟩
          · rw [List.mem_singleton] at hu'; subst hu'
            exact ⟨trivial, by simp [s1], Term.isNormalized_name 0 1⟩)
    exact hnorm.nf_eq
  let rPos : Role ℕ ℕ ℕ := ⟨{s1}, [(x0, x0s1)]⟩
  let pPos : Protocol ℕ ℕ ℕ := ⟨{a2}, [rPos]⟩
  have hpPos_wf : pPos.WellFormed 0 idKey := by
    refine ⟨?_, ?_⟩
    · intro t ht; rw [Finset.mem_singleton] at ht; subst ht
      exact ⟨by simp [a2], Term.isNormalized_name 0 2⟩
    · intro r hr; rw [List.mem_singleton] at hr; subst hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht; rw [Finset.mem_singleton] at ht; subst ht
        exact ⟨trivial, Term.isNormalized_name 0 1⟩
      · intro q hq; rw [List.mem_singleton] at hq; subst hq
        exact ⟨Term.isNormalized_var 0 0, Term.isNormalized_nf 0 _⟩
      · intro x hx
        rcases Term.mem_varsSet.mp hx with ⟨u, hu, hxu⟩
        rw [Finset.mem_singleton] at hu; subst hu; simp [s1] at hxu
      · intro i hi
        have hi0 : i = 0 := by simp [rPos] at hi; omega
        subst hi0
        refine ⟨.xor (.cons (.ax (Term.isNormalized_var 0 0))
            (.cons (.ax (Term.isNormalized_name 0 1)) .nil)) rfl, ?_⟩
        intro t ht
        simp only [Derivation.axioms_xor, Derivation.axiomsList_cons, Derivation.axiomsList_nil,
          Derivation.axioms_ax, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_union_right _ (mem_receivesUpTo.mpr ⟨0, le_rfl, by simp [rPos], rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  rcases exists_dagProtocol_of_wellFormed pPos hpPos_wf with ⟨dpPos, hdpPos_wf, hdpPos_eq, _⟩
  have hdpPos_in : dpPos ∈ dagKBoundedInsecurity 1 := by
    refine ⟨hdpPos_wf, ?_⟩
    rw [hdpPos_eq]
    let idSub : Subst ℕ ℕ ℕ := Subst.ofFun ∅ (fun x => .var x)
    let ses : Session ℕ ℕ ℕ := ⟨rPos, idSub⟩
    let sessions : Fin 1 → Session ℕ ℕ ℕ := fun _ => ses
    let ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ) := [(x0, x0s1)]
    let σ : Subst ℕ ℕ ℕ := Subst.ofFun {0} (fun _ => a2)
    have hid_x0 : idSub.apply x0 = x0 := by
      rw [show x0 = .var 0 from rfl, Subst.apply_var]
      exact idSub.map_notMem 0 (by simp [idSub])
    have hid_x0s1 : idSub.apply x0s1 = x0s1 := by
      rw [hx0s1_eq, Subst.apply_xor]
      simp [hid_x0, s1]
    have hses_steps : ses.instSteps = ξ := by
      simp [ses, Session.instSteps_eq, rPos, ξ, hid_x0, hid_x0s1]
    have hvars_x0s1 : x0s1.vars = {0} := by
      rw [hx0s1_eq, Term.vars_xor_cons, Term.vars_xor_cons, Term.vars_xor_nil]
      simp [x0, s1]
    have hvalid_pos : ∀ i : Fin 1, (sessions i).Valid 0 pPos := by
      intro i
      refine ⟨by simp [sessions, ses, pPos], ?_, ?_, ?_⟩
      · intro x hx
        rcases (Role.mem_agVars_iff rPos x).mp hx with ⟨j, hj, hxs, hxnot⟩
        have hj0 : j = 0 := by simp [rPos] at hj; omega
        subst hj0
        exfalso
        have hx0 : x = 0 := by
          simp only [rPos, List.getElem_cons_zero, hvars_x0s1, Finset.mem_singleton] at hxs
          exact hxs
        subst hx0
        exact hxnot (Term.mem_varsSet.mpr ⟨x0, mem_receivesUpTo.mpr ⟨0, le_rfl, by simp [rPos],
          rfl⟩, by simp [x0]⟩)
      · intro x _
        exact ⟨x, idSub.map_notMem x (by simp [idSub])⟩
      · intro q hq
        rw [show (sessions i).instSteps = ξ from hses_steps] at hq
        rw [List.mem_singleton] at hq; subst hq
        exact ⟨Term.isNormalized_var 0 0, Term.isNormalized_nf 0 _⟩
    have hσ_dom_pos : σ.dom = Term.varsSet (stepTerms ξ) := by
      ext x
      simp only [σ, Subst.ofFun_dom, Finset.mem_singleton, Term.mem_varsSet, mem_stepTerms, ξ,
        List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨x0, ⟨(x0, x0s1), rfl, Or.inl rfl⟩, by simp [x0]⟩
      · rintro ⟨u, ⟨_, rfl, rfl | rfl⟩, hxu⟩
        · simpa [x0] using hxu
        · simpa [hvars_x0s1] using hxu
    have hσ_x0 : Term.nf 0 (σ.apply x0) = a2 := by
      simp [x0, σ, Subst.ofFun_apply_of_mem (Finset.mem_singleton_self 0), a2]
    have hσ_x0s1 : Term.nf 0 (σ.apply x0s1) = Term.nf 0 (.xor [a2, s1]) := by
      rw [hx0s1_eq, Subst.apply_xor]
      simp [x0, s1, σ, Subst.ofFun_apply_of_mem (Finset.mem_singleton_self 0), a2]
    have hnf_cancel : s1 = Term.nf 0 (.xor [a2, Term.nf 0 (.xor [a2, s1])]) := by
      dsimp only [s1, a2]
      rw [← (Term.isNormalized_name 0 1).nf_eq, Term.nf_eq_iff_stdFactors_eq,
        Term.stdFactors_nf_xor, Term.nfXorSet_cons, Term.nfXorSet_cons, Term.nfXorSet_nil,
        (Term.isNormalized_name 0 1).nf_eq, (Term.isNormalized_name 0 2).nf_eq,
        (Term.isNormalized_nf 0 _).nf_eq, Term.stdFactors_nf_xor, Term.nfXorSet_cons,
        Term.nfXorSet_cons, Term.nfXorSet_nil, (Term.isNormalized_name 0 1).nf_eq,
        (Term.isNormalized_name 0 2).nf_eq,
        Term.stdFactors_of_standard_ne_zero (t := .name 1) trivial (by simp),
        Term.stdFactors_of_standard_ne_zero (t := .name 2) trivial (by simp)]
      ext w
      by_cases h1 : w = .name 1 <;> by_cases h2 : w = .name 2 <;>
        simp [Finset.mem_symmDiff, h1, h2]
    refine ⟨ξ, σ, sessions, ⟨⟨hvalid_pos, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_,
        ?_, ?_, hσ_dom_pos, ?_⟩, ?_⟩⟩
    · refine ⟨[(0, (x0, x0s1))], rfl, fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [sessions, hses_steps, ξ]
    · intro x hx
      rw [Subst.ofFun_dom] at hx
      rw [Subst.ofFun_apply_of_mem hx]
      exact Term.isNormalized_name 0 2
    · intro x hx
      rw [Subst.ofFun_dom] at hx
      rw [Subst.ofFun_apply_of_mem hx]
      simp [a2]
    · intro i hi
      have hi0 : i = 0 := by simp [ξ] at hi; omega
      subst hi0
      simp only [ξ, List.getElem_cons_zero, hσ_x0, knowledgeAt_zero]
      refine ⟨.ax (Term.isNormalized_name 0 2), ?_⟩
      intro t ht
      rw [Derivation.axioms_ax, Finset.mem_singleton] at ht; subst ht
      exact Subst.mem_nfApplySet.mpr ⟨a2, Finset.mem_singleton_self _, by simp [a2]⟩
    · refine ⟨.xor (.cons (.ax (Term.isNormalized_name 0 2))
          (.cons (.ax (Term.isNormalized_nf 0 _)) .nil)) hnf_cancel, ?_⟩
      intro t ht
      simp only [Derivation.axioms_xor, Derivation.axiomsList_cons, Derivation.axiomsList_nil,
        Derivation.axioms_ax, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Subst.mem_nfApplySet.mpr ⟨a2,
          mem_knowledgeAt.mpr (Or.inl (Finset.mem_singleton_self _)), by simp [a2]⟩
      · exact Subst.mem_nfApplySet.mpr ⟨x0s1,
          mem_knowledgeAt.mpr (Or.inr ⟨(x0, x0s1), by simp [ξ], rfl⟩), hσ_x0s1⟩
  let rNeg : Role ℕ ℕ ℕ := ⟨{a2}, [(x0, a2)]⟩
  let pNeg : Protocol ℕ ℕ ℕ := ⟨{a2}, [rNeg]⟩
  have hpNeg_wf : pNeg.WellFormed 0 idKey := by
    refine ⟨?_, ?_⟩
    · intro t ht; rw [Finset.mem_singleton] at ht; subst ht
      exact ⟨by simp [a2], Term.isNormalized_name 0 2⟩
    · intro r hr; rw [List.mem_singleton] at hr; subst hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht; rw [Finset.mem_singleton] at ht; subst ht
        exact ⟨trivial, Term.isNormalized_name 0 2⟩
      · intro q hq; rw [List.mem_singleton] at hq; subst hq
        exact ⟨Term.isNormalized_var 0 0, Term.isNormalized_name 0 2⟩
      · intro x hx
        rcases Term.mem_varsSet.mp hx with ⟨u, hu, hxu⟩
        rw [Finset.mem_singleton] at hu; subst hu; simp [a2] at hxu
      · intro i hi
        have hi0 : i = 0 := by simp [rNeg] at hi; omega
        subst hi0
        refine ⟨.ax (Term.isNormalized_name 0 2), ?_⟩
        intro t ht
        rw [Derivation.axioms_ax, Finset.mem_singleton] at ht; subst ht
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  rcases exists_dagProtocol_of_wellFormed pNeg hpNeg_wf with ⟨dpNeg, hdpNeg_wf, hdpNeg_eq, _⟩
  have hdpNeg_not : dpNeg ∉ dagKBoundedInsecurity 1 := by
    rintro ⟨_, ξ, σ, sessions, hatk_neg⟩
    rw [hdpNeg_eq] at hatk_neg
    have hkn_sub : σ.nfApplySet 0 (knowledgeAt pNeg.initKnowledge ξ ξ.length) ⊆ {a2} := by
      intro t ht
      rcases Subst.mem_nfApplySet.mp ht with ⟨u, hu, rfl⟩
      rcases mem_knowledgeAt.mp hu with hu0 | ⟨step, hstep, rfl⟩
      · rw [Finset.mem_singleton] at hu0; subst hu0; simp [a2]
      · rcases hatk_neg.1.2.2.1 with ⟨tag, htag_snd, htag_pref⟩
        have hstep_xi : step ∈ ξ := List.mem_of_mem_take hstep
        rw [← htag_snd, List.mem_map] at hstep_xi
        rcases hstep_xi with ⟨⟨i, q⟩, hq_tag, rfl⟩
        have hq_pref : q ∈ (sessions i).instSteps :=
          (htag_pref i).subset (List.mem_map.mpr
            ⟨(i, q), List.mem_filter.mpr ⟨hq_tag, by simp⟩, rfl⟩)
        have hrole_eq : (sessions i).role = rNeg := by
          have := (hatk_neg.1.1 i).1; simpa [pNeg] using this
        rw [Session.instSteps_eq, hrole_eq] at hq_pref
        simp only [rNeg, List.map_cons, List.map_nil, List.mem_singleton] at hq_pref
        rw [hq_pref]; simp [a2]
    have hder : Derivation.Derives 0 idKey {a2} s1 :=
      Derivation.derives_mono hkn_sub hatk_neg.2
    rcases Derivation.exists_normal_derivation hder with ⟨π, hnorm, hax⟩
    have hdest : π.IsDestructor := by
      intro hcon
      dsimp only [s1] at π
      cases π with
      | ax _ | splitL _ | splitR _ | sdec _ _ | adec _ _ =>
        simp at hcon
      | xor _ _ =>
        rw [Derivation.isConstructor_xor_iff] at hcon
        simp [s1] at hcon
    have hsub := (Derivation.subterm_property π hnorm hax).2 hdest
    have hs1_in : s1 ∈ Term.subtermsSet idKey {a2} := hsub (Derivation.conc_mem_terms π)
    rcases Term.mem_subtermsSet.mp hs1_in with ⟨u, hu, hsu⟩
    rw [Finset.mem_singleton] at hu; subst hu
    simp [s1, a2] at hsu
  exact ⟨dpPos, dpNeg, hdpPos_wf, hdpPos_in, hdpNeg_wf, hdpNeg_not⟩

end Papers.arxiv_2506_24072
