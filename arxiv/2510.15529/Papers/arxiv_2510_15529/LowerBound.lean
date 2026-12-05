module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.ReductionCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-Grained Reduction and Basic QSETH Lower Bound (Section 4.1)

Correctness of the constant-weight block reduction (`mem_validQCNFSat_iff_redValid`),
**Theorem 6 (`thm:reduction`, Abboud et al. 2023, `main.tex:428-431`)**, and the conditional
lower bound for binary-alphabet Hamming CSP under Basic `(q, K)`-CNF SAT QSETH
(Conjecture 1 and Theorem 7, `binary_csp_qseth_lower_bound`, `main.tex:434-442`).

## Main results

* `Papers.arxiv_2510_15529.mem_validQCNFSat_iff_redValid`: exact soundness and completeness of
  the constant-weight block reduction `redValid`.
* `Papers.arxiv_2510_15529.thm_reduction_general`: **Theorem 6 (`thm:reduction`,
  `main.tex:428-431`)** — for every `q ≥ 2`, `K ≥ 1`, and `0 < ε < 1`, an
  `O(2^{(1 - ε) n} poly(k))` algorithm for binary Hamming CSP implies an
  `O(q^{(1 - ε / 2) N} poly(M))` algorithm for `(q, K)`-CNF SAT.
* `Papers.arxiv_2510_15529.thm_reduction_binary`: the `q = 2` specialization matching the literal
  `O(2^{(1 - ε / 2) N} poly(M))` expression in `main.tex:430`.
* `Papers.arxiv_2510_15529.binary_csp_qseth_lower_bound`: **Theorem 7 (`main.tex:440-442`)** —
  assuming `BasicQSETH q K` (`q ≥ 2`, `K ≥ 1`), no uniform quantum circuit family decides binary
  Hamming CSP in time `O(2^{(1 - ε) n / 2} poly(k))` for any `0 < ε < 1`.

## References

* Josh Cudby and Sergii Strelchuk, *Parameterized quantum algorithms for closest string problems*,
  `arXiv:2510.15529`, Section 4.1.
* Amir Abboud, Arturs Backurs, Karl Bringmann, and Marvin Künnemann, *Can we beat the brute-force
  algorithm for Closest String?*, SODA 2023.
* Harry Buhrman, Subhasree Patro, and Florian Speelman, *A framework of quantum strong exponential
  time hypotheses*, STACS 2021.
-/

public section

namespace Papers.arxiv_2510_15529

open Finset Cslib.Complexity Turing.MultiTapeTM

/-! ### Gadget-Pair Distance Analysis and Base-`q` Block Decoding -/

/-- Helper evaluating a single `(T_0, T_1)` gadget pair against a block-decomposed string `blocks`.
-/
private theorem gadget_pair_dist {g K h : ℕ} (hK : 1 ≤ K) (hgK : K ≤ g) (hh : 1 ≤ h)
    {blocks : List (List Bool)} (hblocks_len : blocks.length = g)
    (hblocks_w : ∀ w ∈ blocks, w.length = 2 * h)
    {active : List ℕ} (hact_nd : active.Nodup) (hact_len : active.length = K)
    (hact_lt : ∀ b ∈ active, b < g)
    {rawWs : List (List Bool)} (hraw_len : rawWs.length = K)
    (hraw_w : ∀ w ∈ rawWs, w.length = 2 * h) :
    let L := 2 * h
    let ws := rawWs.map flipWord
    let s := blocks.flatten
    let T0 := buildGadgetStr g active ws (List.replicate L true)
    let T1 := buildGadgetStr g active ws (List.replicate L false)
    let dCsp := g * L - ((g - K) * h + 1)
    ((∀ j : ℕ, (hj : j < K) → blocks[active[j]'(by omega)]'(by
        rw [hblocks_len]; exact hact_lt _ (List.getElem_mem _)) = rawWs[j]'(by omega)) →
      ¬(listHammingDist s T0 ≤ dCsp ∧ listHammingDist s T1 ≤ dCsp)) ∧
    ((∀ w ∈ blocks, w.count true = h) →
      (∃ j : ℕ, ∃ hj : j < K, blocks[active[j]'(by omega)]'(by
          rw [hblocks_len]; exact hact_lt _ (List.getElem_mem _)) ≠ rawWs[j]'(by omega)) →
      listHammingDist s T0 ≤ dCsp ∧ listHammingDist s T1 ≤ dCsp) := by
  intro L ws s T0 T1 dCsp
  have hd_le_n : (g - K) * h + 1 ≤ g * L := by
    have h1 : (g - K) * h ≤ (g - 1) * h := Nat.mul_le_mul_right h (by omega)
    have h2 : (g - 1) * h + 1 ≤ g * h := by
      have : (g - 1) * h + h = g * h := by
        rw [show (g - 1) * h + h = (g - 1 + 1) * h by rw [Nat.add_mul, one_mul],
          Nat.sub_add_cancel (by omega)]
      omega
    have h3 : g * h ≤ g * (2 * h) := Nat.mul_le_mul_left g (by omega)
    dsimp only [L]; omega
  let R0_blocks : List (List Bool) :=
    (List.range g).map fun b =>
      (((active.zip rawWs).find? fun p => p.1 == b).getD (0, List.replicate L false)).2
  let R1_blocks : List (List Bool) :=
    (List.range g).map fun b =>
      (((active.zip rawWs).find? fun p => p.1 == b).getD (0, List.replicate L true)).2
  have hzip_map : active.zip ws = (active.zip rawWs).map fun p => (p.1, flipWord p.2) := by
    dsimp only [ws]
    clear hact_nd hact_len hact_lt hraw_len hraw_w
    induction active generalizing rawWs with
    | nil => simp
    | cons a as ih =>
      cases rawWs with
      | nil => simp
      | cons w ws' => simp [ih]
  have hfind_zip0 : ∀ (b : ℕ),
      (((active.zip ws).find? fun p => p.1 == b).getD (0, List.replicate L true)).2 =
        flipWord ((((active.zip rawWs).find? fun p => p.1 == b).getD
          (0, List.replicate L false)).2) := by
    intro b
    rw [hzip_map, List.find?_map]
    cases hfind : (active.zip rawWs).find? fun p => p.1 == b <;> simp [hfind, flipWord_eq]
  have hfind_zip1 : ∀ (b : ℕ),
      (((active.zip ws).find? fun p => p.1 == b).getD (0, List.replicate L false)).2 =
        flipWord ((((active.zip rawWs).find? fun p => p.1 == b).getD
          (0, List.replicate L true)).2) := by
    intro b
    rw [hzip_map, List.find?_map]
    cases hfind : (active.zip rawWs).find? fun p => p.1 == b <;> simp [hfind, flipWord_eq]
  have hT0_flip : T0 = flipWord R0_blocks.flatten := by
    dsimp only [T0, R0_blocks]
    rw [buildGadgetStr_eq, flipWord_eq, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simpa [flipWord_eq] using hfind_zip0 b
  have hT1_flip : T1 = flipWord R1_blocks.flatten := by
    dsimp only [T1, R1_blocks]
    rw [buildGadgetStr_eq, flipWord_eq, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simpa [flipWord_eq] using hfind_zip1 b
  have hs_len : s.length = g * L := by
    dsimp only [s]; rw [List.length_flatten]
    have hmap : blocks.map List.length = List.replicate g L := by
      refine List.ext_getElem (by simp [hblocks_len]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hblocks_w _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hR0_w : ∀ w ∈ R0_blocks, w.length = L := by
    intro w hw
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
    cases hfind : (active.zip rawWs).find? fun p => p.1 == b with
    | none => simp [L]
    | some p => exact hraw_w p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).2
  have hR1_w : ∀ w ∈ R1_blocks, w.length = L := by
    intro w hw
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
    cases hfind : (active.zip rawWs).find? fun p => p.1 == b with
    | none => simp [L]
    | some p => exact hraw_w p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).2
  have hR0_len : R0_blocks.flatten.length = g * L := by
    rw [List.length_flatten]
    have hmap : R0_blocks.map List.length = List.replicate g L := by
      refine List.ext_getElem (by simp [R0_blocks]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hR0_w _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hR1_len : R1_blocks.flatten.length = g * L := by
    rw [List.length_flatten]
    have hmap : R1_blocks.map List.length = List.replicate g L := by
      refine List.ext_getElem (by simp [R1_blocks]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hR1_w _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hfind_active : ∀ (j : ℕ) (hj : j < K),
      (active.zip rawWs).find? (fun p => p.1 == active[j]'(by omega)) =
        some (active[j]'(by omega), rawWs[j]'(by omega)) := by
    intro j hj
    have hmem : (active[j]'(by omega), rawWs[j]'(by omega)) ∈ active.zip rawWs := by
      rw [List.mem_iff_getElem]
      refine ⟨j, by simp [hact_len, hraw_len, hj], by simp⟩
    have hpred : (active[j]'(by omega), rawWs[j]'(by omega)).1 == active[j]'(by omega) := by simp
    cases hfind : (active.zip rawWs).find? (fun p => p.1 == active[j]'(by omega)) with
    | none =>
      exact absurd hpred (by simpa using List.find?_eq_none.mp hfind _ hmem)
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = active[j]'(by omega) := by
        have := List.find?_some hfind; simpa using this
      obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp_mem
      have hiK : i < K := by rw [List.length_zip, hact_len, hraw_len, min_self] at hi; exact hi
      have hfst_eq : active[i]'(by omega) = active[j]'(by omega) := by
        have := congrArg Prod.fst hpi; simp only [List.getElem_zip] at this; rw [this, hp_eq]
      have hij : i = j := (List.Nodup.getElem_inj_iff hact_nd).mp hfst_eq
      subst hij
      have hp_eq' : p = (active[i]'(by omega), rawWs[i]'(by omega)) := by
        simpa [List.getElem_zip] using hpi.symm
      rw [hp_eq']
  have hfind_inactive : ∀ (b : ℕ), b ∉ active →
      (active.zip rawWs).find? (fun p => p.1 == b) = none := by
    intro b hb
    rw [List.find?_eq_none]
    intro p hp
    have hp1 : p.1 ∈ active := (List.of_mem_zip hp).1
    simp only [beq_iff_eq]
    intro heq; exact hb (heq ▸ hp1)
  have hd_R0 : listHammingDist s R0_blocks.flatten =
      ∑ b : Fin g, listHammingDist (blocks[b.1]'(by omega))
        (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) := by
    rw [listHammingDist_flatten (by simp [R0_blocks, hblocks_len]) hblocks_w hR0_w]
    have hlen_z : (List.zipWith listHammingDist blocks R0_blocks).length = g := by
      simp [R0_blocks, hblocks_len]
    rw [← List.ofFn_getElem (xs := List.zipWith listHammingDist blocks R0_blocks), List.sum_ofFn]
    refine Finset.sum_bij (fun (i : Fin (List.zipWith listHammingDist blocks R0_blocks).length) _ =>
        (⟨i.1, by omega⟩ : Fin g))
      (fun _ _ => mem_univ _) (fun i₁ _ i₂ _ h => Fin.ext (by simpa using h))
      (fun b _ => ⟨⟨b.1, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun i _ => by simp)
  have hd_R1 : listHammingDist s R1_blocks.flatten =
      ∑ b : Fin g, listHammingDist (blocks[b.1]'(by omega))
        (R1_blocks[b.1]'(by simp [R1_blocks, b.2])) := by
    rw [listHammingDist_flatten (by simp [R1_blocks, hblocks_len]) hblocks_w hR1_w]
    have hlen_z : (List.zipWith listHammingDist blocks R1_blocks).length = g := by
      simp [R1_blocks, hblocks_len]
    rw [← List.ofFn_getElem (xs := List.zipWith listHammingDist blocks R1_blocks), List.sum_ofFn]
    refine Finset.sum_bij (fun (i : Fin (List.zipWith listHammingDist blocks R1_blocks).length) _ =>
        (⟨i.1, by omega⟩ : Fin g))
      (fun _ _ => mem_univ _) (fun i₁ _ i₂ _ h => Fin.ext (by simpa using h))
      (fun b _ => ⟨⟨b.1, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun i _ => by simp)
  have hle_R0_le : listHammingDist s R0_blocks.flatten ≤ g * L := by
    rw [listHammingDist_eq]
    calc (List.zipWith (· != ·) s R0_blocks.flatten).count true
        ≤ (List.zipWith (· != ·) s R0_blocks.flatten).length := List.count_le_length
      _ = g * L := by simp [hs_len, hR0_len]
  have hle_R1_le : listHammingDist s R1_blocks.flatten ≤ g * L := by
    rw [listHammingDist_eq]
    calc (List.zipWith (· != ·) s R1_blocks.flatten).count true
        ≤ (List.zipWith (· != ·) s R1_blocks.flatten).length := List.count_le_length
      _ = g * L := by simp [hs_len, hR1_len]
  have hcsp0 : listHammingDist s T0 ≤ dCsp ↔
      (g - K) * h + 1 ≤ listHammingDist s R0_blocks.flatten := by
    rw [hT0_flip, listHammingDist_flipWord (by rw [hs_len, hR0_len]), hs_len]
    dsimp only [dCsp]; omega
  have hcsp1 : listHammingDist s T1 ≤ dCsp ↔
      (g - K) * h + 1 ≤ listHammingDist s R1_blocks.flatten := by
    rw [hT1_flip, listHammingDist_flipWord (by rw [hs_len, hR1_len]), hs_len]
    dsimp only [dCsp]; omega
  let S_act : Finset (Fin g) := univ.filter fun b : Fin g => b.1 ∈ active
  have hS_act_card : S_act.card = K := by
    let e : Fin K → Fin g := fun j => ⟨active[j.1]'(by omega), hact_lt _ (List.getElem_mem _)⟩
    have himg : S_act = univ.image e := by
      ext b
      simp only [S_act, mem_filter, mem_univ, true_and, mem_image, e]
      constructor
      · intro hb
        obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
        exact ⟨⟨j, by omega⟩, Fin.ext hbj⟩
      · rintro ⟨j, rfl⟩
        exact List.getElem_mem _
    have hinj : Function.Injective e := fun j₁ j₂ heq => by
      have hval : active[j₁.1]'(by omega) = active[j₂.1]'(by omega) := congrArg Fin.val heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hact_nd).mp hval)
    rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hS_compl_card : S_actᶜ.card = g - K := by
    have h := card_compl S_act
    rw [Fintype.card_fin, hS_act_card] at h
    exact h
  constructor
  · intro hmatch ⟨h0, h1⟩
    have h0' := hcsp0.mp h0
    have h1' := hcsp1.mp h1
    have hsum_eq : listHammingDist s R0_blocks.flatten + listHammingDist s R1_blocks.flatten =
        2 * (g - K) * h := by
      rw [hd_R0, hd_R1, ← sum_add_distrib, ← sum_add_sum_compl S_act]
      have hact_zero : ∑ b ∈ S_act,
          (listHammingDist (blocks[b.1]'(by omega)) (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) +
           listHammingDist (blocks[b.1]'(by omega)) (R1_blocks[b.1]'(by simp [R1_blocks, b.2]))) =
          0 := by
        refine sum_eq_zero fun b hb => ?_
        have hb_mem : b.1 ∈ active := (mem_filter.mp hb).2
        obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb_mem
        have hjK : j < K := by omega
        have hm := hmatch j hjK
        have hblk : blocks[b.1]'(by omega) = rawWs[j]'(by omega) := by simpa [hbj] using hm
        have hR0_b : R0_blocks[b.1]'(by simp [R0_blocks, b.2]) = rawWs[j]'(by omega) := by
          simp only [R0_blocks, List.getElem_map, List.getElem_range]
          rw [← hbj, hfind_active j hjK]; rfl
        have hR1_b : R1_blocks[b.1]'(by simp [R1_blocks, b.2]) = rawWs[j]'(by omega) := by
          simp only [R1_blocks, List.getElem_map, List.getElem_range]
          rw [← hbj, hfind_active j hjK]; rfl
        rw [hblk, hR0_b, hR1_b]
        have h00 : listHammingDist (rawWs[j]'(by omega)) (rawWs[j]'(by omega)) = 0 :=
          (listHammingDist_eq_zero_iff rfl).mpr rfl
        omega
      have hinact_sum : ∑ b ∈ S_actᶜ,
          (listHammingDist (blocks[b.1]'(by omega)) (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) +
           listHammingDist (blocks[b.1]'(by omega)) (R1_blocks[b.1]'(by simp [R1_blocks, b.2]))) =
          2 * (g - K) * h := by
        have hterm : ∀ b ∈ S_actᶜ,
            listHammingDist (blocks[b.1]'(by omega)) (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) +
            listHammingDist (blocks[b.1]'(by omega)) (R1_blocks[b.1]'(by simp [R1_blocks, b.2])) =
            L := by
          intro b hb
          have hb_not : b.1 ∉ active := by simpa [S_act] using hb
          have hR0_b : R0_blocks[b.1]'(by simp [R0_blocks, b.2]) = List.replicate L false := by
            simp only [R0_blocks, List.getElem_map, List.getElem_range,
              hfind_inactive b.1 hb_not]; rfl
          have hR1_b : R1_blocks[b.1]'(by simp [R1_blocks, b.2]) = List.replicate L true := by
            simp only [R1_blocks, List.getElem_map, List.getElem_range,
              hfind_inactive b.1 hb_not]; rfl
          have hwL : (blocks[b.1]'(by omega)).length = L := hblocks_w _ (List.getElem_mem _)
          rw [hR0_b, hR1_b, ← hwL, listHammingDist_replicate_false, listHammingDist_replicate_true]
          have hcnt_le : (blocks[b.1]'(by omega)).count true ≤
              (blocks[b.1]'(by omega)).length := List.count_le_length
          omega
        rw [sum_congr rfl hterm, sum_const, hS_compl_card, smul_eq_mul]
        dsimp only [L]; ring
      rw [hact_zero, hinact_sum, zero_add]
    have h2 : 2 * (g - K) * h = (g - K) * h + (g - K) * h := by ring
    omega
  · intro hwt ⟨j, hj, hdiff⟩
    rw [hcsp0, hcsp1, hd_R0, hd_R1]
    let bStar : Fin g := ⟨active[j]'(by omega), hact_lt _ (List.getElem_mem _)⟩
    have hbStar_mem : bStar ∈ S_act := mem_filter.mpr ⟨mem_univ _, List.getElem_mem _⟩
    have hdiff_R0 : 1 ≤ listHammingDist (blocks[bStar.1]'(by omega))
        (R0_blocks[bStar.1]'(by simp [R0_blocks, bStar.2])) := by
      have hR0_b : R0_blocks[bStar.1]'(by simp [R0_blocks, bStar.2]) = rawWs[j]'(by omega) := by
        simp only [R0_blocks, List.getElem_map, List.getElem_range, bStar]
        rw [hfind_active j hj]; rfl
      rw [hR0_b]
      have hlen_eq : (blocks[bStar.1]'(by omega)).length = (rawWs[j]'(by omega)).length := by
        rw [hblocks_w _ (List.getElem_mem _), hraw_w _ (List.getElem_mem _)]
      have hne0 : listHammingDist (blocks[bStar.1]'(by omega)) (rawWs[j]'(by omega)) ≠ 0 :=
        fun h0 => hdiff ((listHammingDist_eq_zero_iff hlen_eq).mp h0)
      omega
    have hdiff_R1 : 1 ≤ listHammingDist (blocks[bStar.1]'(by omega))
        (R1_blocks[bStar.1]'(by simp [R1_blocks, bStar.2])) := by
      have hR1_b : R1_blocks[bStar.1]'(by simp [R1_blocks, bStar.2]) = rawWs[j]'(by omega) := by
        simp only [R1_blocks, List.getElem_map, List.getElem_range, bStar]
        rw [hfind_active j hj]; rfl
      rw [hR1_b]
      have hlen_eq : (blocks[bStar.1]'(by omega)).length = (rawWs[j]'(by omega)).length := by
        rw [hblocks_w _ (List.getElem_mem _), hraw_w _ (List.getElem_mem _)]
      have hne0 : listHammingDist (blocks[bStar.1]'(by omega)) (rawWs[j]'(by omega)) ≠ 0 :=
        fun h0 => hdiff ((listHammingDist_eq_zero_iff hlen_eq).mp h0)
      omega
    have hinact_R0 : ∑ b ∈ S_actᶜ,
        listHammingDist (blocks[b.1]'(by omega)) (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) =
        (g - K) * h := by
      have hterm : ∀ b ∈ S_actᶜ,
          listHammingDist (blocks[b.1]'(by omega))
            (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) = h := by
        intro b hb
        have hb_not : b.1 ∉ active := by simpa [S_act] using hb
        have hR0_b : R0_blocks[b.1]'(by simp [R0_blocks, b.2]) = List.replicate L false := by
          simp only [R0_blocks, List.getElem_map, List.getElem_range,
            hfind_inactive b.1 hb_not]; rfl
        have hwL : (blocks[b.1]'(by omega)).length = L := hblocks_w _ (List.getElem_mem _)
        rw [hR0_b, ← hwL, listHammingDist_replicate_false, hwt _ (List.getElem_mem _)]
      rw [sum_congr rfl hterm, sum_const, hS_compl_card, smul_eq_mul]
    have hinact_R1 : ∑ b ∈ S_actᶜ,
        listHammingDist (blocks[b.1]'(by omega)) (R1_blocks[b.1]'(by simp [R1_blocks, b.2])) =
        (g - K) * h := by
      have hterm : ∀ b ∈ S_actᶜ,
          listHammingDist (blocks[b.1]'(by omega))
            (R1_blocks[b.1]'(by simp [R1_blocks, b.2])) = h := by
        intro b hb
        have hb_not : b.1 ∉ active := by simpa [S_act] using hb
        have hR1_b : R1_blocks[b.1]'(by simp [R1_blocks, b.2]) = List.replicate L true := by
          simp only [R1_blocks, List.getElem_map, List.getElem_range,
            hfind_inactive b.1 hb_not]; rfl
        have hwL : (blocks[b.1]'(by omega)).length = L := hblocks_w _ (List.getElem_mem _)
        rw [hR1_b, ← hwL, listHammingDist_replicate_true, hwL, hwt _ (List.getElem_mem _)]
        dsimp only [L]; omega
      rw [sum_congr rfl hterm, sum_const, hS_compl_card, smul_eq_mul]
    constructor
    · rw [← sum_add_sum_compl S_act, hinact_R0]
      have hact_ge1 : 1 ≤ ∑ b ∈ S_act,
          listHammingDist (blocks[b.1]'(by omega)) (R0_blocks[b.1]'(by simp [R0_blocks, b.2])) :=
        hdiff_R0.trans (single_le_sum
          (f := fun b : Fin g =>
            listHammingDist (blocks[b.1]'(by omega)) (R0_blocks[b.1]'(by simp [R0_blocks, b.2])))
          (fun _ _ => Nat.zero_le _) hbStar_mem)
      omega
    · rw [← sum_add_sum_compl S_act, hinact_R1]
      have hact_ge1 : 1 ≤ ∑ b ∈ S_act,
          listHammingDist (blocks[b.1]'(by omega)) (R1_blocks[b.1]'(by simp [R1_blocks, b.2])) :=
        hdiff_R1.trans (single_le_sum
          (f := fun b : Fin g =>
            listHammingDist (blocks[b.1]'(by omega)) (R1_blocks[b.1]'(by simp [R1_blocks, b.2])))
          (fun _ _ => Nat.zero_le _) hbStar_mem)
      omega

/-- Base-`q` encoding of a `B`-digit tuple `d : Fin B → Fin q` into `{0, ..., q^B - 1}`. -/
private def encodeBlockDigits {q B : ℕ} (d : Fin B → Fin q) : ℕ :=
  ∑ j : Fin B, (d j).1 * q ^ j.1

private theorem encodeBlockDigits_lt {q B : ℕ} (d : Fin B → Fin q) :
    encodeBlockDigits d < q ^ B := by
  unfold encodeBlockDigits
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun j : Fin B => d j.castSucc)
    have hd : (d (Fin.last B)).1 + 1 ≤ q := (d (Fin.last B)).2
    have hmul : ((d (Fin.last B)).1 + 1) * q ^ B ≤ q * q ^ B := Nat.mul_le_mul_right _ hd
    rw [pow_succ']
    calc ∑ i : Fin B, (d i.castSucc).1 * q ^ i.1 + (d (Fin.last B)).1 * q ^ B
        < q ^ B + (d (Fin.last B)).1 * q ^ B := Nat.add_lt_add_right hlt _
      _ = ((d (Fin.last B)).1 + 1) * q ^ B := by ring
      _ ≤ q * q ^ B := hmul

private theorem encodeBlockDigits_digit {q B : ℕ} (hq : 0 < q) (d : Fin B → Fin q) (j : Fin B) :
    (encodeBlockDigits d / q ^ j.1) % q = (d j).1 := by
  unfold encodeBlockDigits
  induction B with
  | zero => exact j.elim0
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    cases j using Fin.lastCases with
    | last =>
      have hlt : (∑ i : Fin B, (d i.castSucc).1 * q ^ i.1) < q ^ B :=
        encodeBlockDigits_lt (fun i : Fin B => d i.castSucc)
      have hdiv : (∑ i : Fin B, (d i.castSucc).1 * q ^ i.1 +
            (d (Fin.last B)).1 * q ^ B) / q ^ B = (d (Fin.last B)).1 := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hq), Nat.div_eq_of_lt hlt, zero_add]
      rw [Fin.val_last, hdiv, Nat.mod_eq_of_lt (d (Fin.last B)).2]
    | cast j =>
      have hjB : j.1 < B := j.2
      have hpow : q ^ B = q ^ (B - j.1 - 1) * q * q ^ j.1 := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have hdiv : (∑ i : Fin B, (d i.castSucc).1 * q ^ i.1 +
            (d (Fin.last B)).1 * q ^ B) / q ^ j.1 =
          (∑ i : Fin B, (d i.castSucc).1 * q ^ i.1) / q ^ j.1 +
            (d (Fin.last B)).1 * q ^ (B - j.1 - 1) * q := by
        rw [hpow, show (d (Fin.last B)).1 * (q ^ (B - j.1 - 1) * q * q ^ j.1) =
            ((d (Fin.last B)).1 * q ^ (B - j.1 - 1) * q) * q ^ j.1 by ring,
          Nat.add_mul_div_right _ _ (Nat.pow_pos hq)]
      rw [Fin.val_castSucc, hdiv, Nat.add_mul_mod_self_right]
      exact ih (fun i : Fin B => d i.castSucc) j

/-- Helper: `l.filter p` and `l.filter (!p ·)` partition `l`'s length. -/
private theorem length_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Helper: `v / B < (N + B - 1) / B` whenever `v < N` and `1 ≤ B`. -/
private theorem div_lt_ceil_div {v N B : ℕ} (hB : 1 ≤ B) (hv : v < N) :
    v / B < (N + B - 1) / B := by
  have h1 : (v / B) * B ≤ v := Nat.div_mul_le_self v B
  have h2 : ((N + B - 1) / B) * B + (N + B - 1) % B = N + B - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (N + B - 1) B
  have h3 : (N + B - 1) % B < B := Nat.mod_lt _ (by omega)
  have h4 : (v / B) * B < ((N + B - 1) / B) * B := by omega
  exact Nat.lt_of_mul_lt_mul_right h4

/-- Helper properties of the block-validity active list
`b :: ((range g).filter (· != b)).take (K - 1)`. -/
private theorem validActive_props {g K b : ℕ} (hK : 1 ≤ K) (hgK : K ≤ g) (hb : b < g) :
    let active := b :: ((List.range g).filter (· != b)).take (K - 1)
    K - 1 ≤ ((List.range g).filter (· != b)).length ∧
    active.length = K ∧ active.Nodup ∧ (∀ b' ∈ active, b' < g) := by
  intro active
  have hfilt_len : K - 1 ≤ ((List.range g).filter (· != b)).length := by
    have hnd : (List.range g).Nodup := List.nodup_range
    have hcard : ((List.range g).filter (· != b)).length + 1 = g := by
      have := length_filter_add_filter_not (List.range g) (· != b)
      have h1 : ((List.range g).filter (fun x => !(x != b))).length = 1 := by
        have heq : (List.range g).filter (fun x => !(x != b)) = [b] := by
          have hnd' : ((List.range g).filter (fun x => !(x != b))).Nodup := hnd.filter _
          have hmem' : ∀ x, x ∈ (List.range g).filter (fun x => !(x != b)) ↔ x = b := fun x => by
            simp only [List.mem_filter, List.mem_range, bne, Bool.not_not, beq_iff_eq]
            exact ⟨fun h => h.2, by rintro rfl; exact ⟨hb, rfl⟩⟩
          cases hL : (List.range g).filter (fun x => !(x != b)) with
          | nil => exact absurd ((hmem' b).mpr rfl) (by simp [hL])
          | cons a t =>
            have ha : a = b := (hmem' a).mp (by simp [hL])
            subst ha
            cases t with
            | nil => rfl
            | cons c cs =>
              have hc : c = a := (hmem' c).mp (by simp [hL])
              subst hc; rw [hL] at hnd'
              exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnd').1
        rw [heq]; rfl
      simp only [List.length_range] at this; omega
    omega
  refine ⟨hfilt_len, ?_, ?_, ?_⟩
  · simp only [active, List.length_cons, List.length_take, min_eq_left hfilt_len]; omega
  · refine List.nodup_cons.mpr ⟨?_, ((List.nodup_range.filter _).take)⟩
    intro hb_in
    have := (List.mem_filter.mp (List.mem_of_mem_take hb_in)).2
    simp at this
  · intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb''
    · exact hb
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hb'')).1

/-- Helper properties of the clause active list `(touched ++ untouched).take K`. -/
private theorem clauseActive_props {g K B : ℕ} (hgK : K ≤ g) (C : List (ℕ × ℕ))
    (hCK : C.length ≤ K) :
    let touched := (List.range g).filter fun b => C.any fun lit => lit.1 / B == b
    let untouched := (List.range g).filter fun b => !C.any fun lit => lit.1 / B == b
    let active := (touched ++ untouched).take K
    active.length = K ∧ active.Nodup ∧ (∀ b ∈ active, b < g) ∧ (∀ b ∈ touched, b ∈ active) := by
  intro touched untouched active
  have htu_len : (touched ++ untouched).length = g := by
    rw [List.length_append, length_filter_add_filter_not, List.length_range]
  have hact_len : active.length = K := by
    simp only [active, List.length_take, htu_len, min_eq_left hgK]
  have hact_nd : active.Nodup := by
    have hnd_app : (touched ++ untouched).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_range.filter _, List.nodup_range.filter _, fun a ha b hb hab => ?_⟩
      subst hab
      have h1 := (List.mem_filter.mp ha).2
      have h2 := (List.mem_filter.mp hb).2
      simp [h1] at h2
    exact hnd_app.sublist (List.take_sublist K _)
  have hact_lt : ∀ b ∈ active, b < g := by
    intro b hb
    rcases List.mem_append.mp (List.mem_of_mem_take hb) with h1 | h2
    · exact List.mem_range.mp (List.mem_filter.mp h1).1
    · exact List.mem_range.mp (List.mem_filter.mp h2).1
  have htouched_le : touched.length ≤ K := by
    have hsub : touched.toFinset ⊆ (C.map fun lit => lit.1 / B).toFinset := by
      intro b hb
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hb)).2
      obtain ⟨lit, hlit, heq⟩ := List.any_eq_true.mp h1
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lit, hlit, beq_iff_eq.mp heq⟩)
    have hcard : touched.length ≤ (C.map fun lit => lit.1 / B).length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact (card_le_card hsub).trans (List.toFinset_card_le _)
    rw [List.length_map] at hcard
    exact hcard.trans hCK
  refine ⟨hact_len, hact_nd, hact_lt, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hiK : i < K := lt_of_lt_of_le hi htouched_le
  have hget : active[i]'(by omega) = touched[i] := by
    simp only [active, List.getElem_take, List.getElem_append_left hi]
  rw [← hget]
  exact List.getElem_mem _

/-- Indexing helper relating `List.getD` to `List.getElem` within bounds. -/
private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Exact equivalence: a valid `(q, K)`-CNF formula `φ` is satisfiable iff `redValid hqB φ` is a
solvable binary Hamming CSP instance! -/
theorem mem_validQCNFSat_iff_redValid {q K B h : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hh : 1 ≤ h) (hqB : q ^ B ≤ Nat.choose (2 * h) h) (φ : ValidQCNF q K) :
    φ ∈ ValidQCNFSat q K ↔ redValid hqB φ ∈ ValidBinaryCSPSat := by
  let L := 2 * h
  let cw := (constWeightStrings L h).take (q ^ B)
  let nonCw := (allBitStrings L).filter fun w => !cw.contains w
  let qPows := (List.range B).map (q ^ ·)
  let g := max K ((φ.numVars + B - 1) / B)
  have hgK : K ≤ g := le_max_left _ _
  have hcw_len : cw.length = q ^ B := by
    simp only [cw, List.length_take, length_constWeightStrings]; exact min_eq_left hqB
  have hcw_nd : cw.Nodup := by
    rw [show cw = ((allBitStrings L).filter fun w => w.count true == h).take (q ^ B) by
      simp [cw, constWeightStrings_eq]]
    exact ((nodup_allBitStrings L).filter _).take
  have hcw_props : ∀ w ∈ cw, w.length = L ∧ w.count true = h := fun w hw => by
    have h1 := List.mem_of_mem_take hw
    rw [constWeightStrings_eq] at h1
    simpa only [List.mem_filter, mem_allBitStrings_iff, beq_iff_eq] using h1
  have hqPows_get : ∀ r < B, qPows.getD r 1 = q ^ r := fun r hr => by
    have hlen : r < qPows.length := by simp [qPows, hr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp [qPows]
  rw [mem_validQCNFSat_iff, qcnfHasSat_iff, mem_validBinaryCSPSat_iff]
  constructor
  · rintro ⟨x, hx⟩
    let blockIdx : ℕ → ℕ := fun b =>
      encodeBlockDigits fun j : Fin B =>
        if hlt : b * B + j.1 < φ.numVars then x ⟨b * B + j.1, hlt⟩ else ⟨0, by omega⟩
    have hblockIdx_lt : ∀ b, blockIdx b < q ^ B := fun b => encodeBlockDigits_lt _
    let blocks : List (List Bool) :=
      (List.range g).map fun b => cw.getD (blockIdx b) []
    have hblocks_len : blocks.length = g := by simp [blocks]
    have hblocks_mem_cw : ∀ w ∈ blocks, w ∈ cw := by
      intro w hw
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
      have hlt : blockIdx b < cw.length := by rw [hcw_len]; exact hblockIdx_lt b
      rw [list_getD_eq_getElem _ _ _ hlt]
      exact List.getElem_mem hlt
    have hblocks_w : ∀ w ∈ blocks, w.length = L :=
      fun w hw => (hcw_props w (hblocks_mem_cw w hw)).1
    have hblocks_wt : ∀ w ∈ blocks, w.count true = h :=
      fun w hw => (hcw_props w (hblocks_mem_cw w hw)).2
    have hs_len : blocks.flatten.length = g * L := by
      rw [List.length_flatten]
      have hmap : blocks.map List.length = List.replicate g L := by
        refine List.ext_getElem (by simp [hblocks_len]) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact hblocks_w _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    refine ⟨blocks.flatten, by rw [redValid_strLen, redRaw_eq]; exact hs_len, fun s hs => ?_⟩
    rw [redValid_threshold, redRaw_eq]
    rw [redValid_strings, redRaw_eq] at hs
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hs
    rcases hs with ⟨b, hb, u, hu, rest, hrest, hs2⟩ | ⟨C, hC, idxs, hidxs, hs2⟩
    · let active := b :: ((List.range g).filter (· != b)).take (K - 1)
      obtain ⟨_, hact_len, hact_nd, hact_lt⟩ := validActive_props hK hgK hb
      change active.length = K at hact_len
      change active.Nodup at hact_nd
      change ∀ b' ∈ active, b' < g at hact_lt
      have hraw_len : (u :: rest).length = K := by
        have := ((mem_allWordTuples_iff (K - 1) L rest).mp hrest).1
        simp only [List.length_cons]; omega
      have hraw_w : ∀ w ∈ u :: rest, w.length = L := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact (mem_allBitStrings_iff L w).mp (List.mem_filter.mp hu).1
        · exact ((mem_allWordTuples_iff (K - 1) L rest).mp hrest).2 w hw'
      have hpair := (gadget_pair_dist hK hgK hh hblocks_len hblocks_w hact_nd hact_len hact_lt
        hraw_len hraw_w).2 hblocks_wt ⟨0, hK, by
          intro heq
          have hmem_cw : u ∈ cw := by
            have hu0 : (u :: rest)[0]'(by omega) = u := rfl
            rw [hu0] at heq
            rw [← heq]
            exact hblocks_mem_cw _ (List.getElem_mem _)
          have hnot_cw : !cw.contains u = true := (List.mem_filter.mp hu).2
          simp [hmem_cw] at hnot_cw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    · split_ifs at hs2 with hfals
      · let touched := (List.range g).filter fun b => C.any fun lit => lit.1 / B == b
        let untouched := (List.range g).filter fun b => !C.any fun lit => lit.1 / B == b
        let active := (touched ++ untouched).take K
        obtain ⟨hact_len, hact_nd, hact_lt, htouched_sub_act⟩ :=
          clauseActive_props (B := B) hgK C (isValidQCNF_iff.mp φ.valid C hC).1
        change active.length = K at hact_len
        change active.Nodup at hact_nd
        change ∀ b ∈ active, b < g at hact_lt
        change ∀ b ∈ touched, b ∈ active at htouched_sub_act
        let rawWs := idxs.map fun idx => cw.getD idx []
        have hidxs_props := (mem_allIdxTuples_iff K (q ^ B) idxs).mp hidxs
        have hraw_len : rawWs.length = K := by simp [rawWs, hidxs_props.1]
        have hraw_w : ∀ w ∈ rawWs, w.length = L := by
          intro w hw
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
          have hlt : idx < cw.length := by rw [hcw_len]; exact hidxs_props.2 idx hidx
          rw [list_getD_eq_getElem _ _ _ hlt]
          exact (hcw_props _ (List.getElem_mem hlt)).1
        obtain ⟨lit, hlit, hlit_lt, hx_ne⟩ := hx C hC
        have hblk_lt : lit.1 / B < g :=
          lt_of_lt_of_le (div_lt_ceil_div hB hlit_lt) (le_max_right _ _)
        have hblk_touched : lit.1 / B ∈ touched :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hblk_lt,
            List.any_eq_true.mpr ⟨lit, hlit, by simp⟩⟩
        have hblk_act : lit.1 / B ∈ active := htouched_sub_act _ hblk_touched
        obtain ⟨j, hj, hact_j⟩ := List.mem_iff_getElem.mp hblk_act
        have hjK : j < K := by omega
        have hfals_lit := List.all_eq_true.mp hfals lit hlit
        obtain ⟨pr, hpr_mem, hpr_cond⟩ := List.any_eq_true.mp hfals_lit
        simp only [Bool.and_eq_true, beq_iff_eq] at hpr_cond
        obtain ⟨hpr1, hpr2⟩ := hpr_cond
        obtain ⟨j', hj', hpr_eq⟩ := List.mem_iff_getElem.mp hpr_mem
        have hj'K : j' < K := (Nat.lt_min.mp (by rwa [List.length_zip, hidxs_props.1] at hj')).2
        have hact_j' : active[j']'(by omega) = lit.1 / B := by
          have := congrArg Prod.fst hpr_eq; simp only [List.getElem_zip] at this; rw [this, hpr1]
        have hjj' : j' = j := (List.Nodup.getElem_inj_iff hact_nd).mp (hact_j'.trans hact_j.symm)
        subst hjj'
        have hidx_j : idxs[j']'(by omega) = pr.2 := by
          have := congrArg Prod.snd hpr_eq; simp only [List.getElem_zip] at this; exact this
        have hdigit_eq : (idxs[j']'(by omega) / q ^ (lit.1 % B)) % q = lit.2 := by
          rw [hidx_j, ← hqPows_get (lit.1 % B) (Nat.mod_lt _ (by omega))]; exact hpr2
        have hidx_ne : blockIdx (lit.1 / B) ≠ idxs[j']'(by omega) := by
          intro heq
          have hdig_x := encodeBlockDigits_digit (q := q) (B := B) (by omega)
            (fun r : Fin B =>
              if hlt : (lit.1 / B) * B + r.1 < φ.numVars then x ⟨(lit.1 / B) * B + r.1, hlt⟩
              else ⟨0, by omega⟩) ⟨lit.1 % B, Nat.mod_lt _ (by omega)⟩
          have hdiv_mod : (lit.1 / B) * B + lit.1 % B = lit.1 := by
            rw [mul_comm]; exact Nat.div_add_mod lit.1 B
          have h1 : (blockIdx (lit.1 / B) / q ^ (lit.1 % B)) % q = (x ⟨lit.1, hlit_lt⟩).1 := by
            dsimp only [blockIdx]
            rw [hdig_x]
            simp only [hdiv_mod, hlit_lt, ↓reduceDIte]
          rw [heq, hdigit_eq] at h1
          exact hx_ne h1.symm
        have hblk_ne : blocks[active[j']'(by omega)]'(by
            rw [hblocks_len]; exact hact_lt _ (List.getElem_mem _)) ≠ rawWs[j']'(by omega) := by
          simp only [blocks, rawWs, List.getElem_map, List.getElem_range]
          have hlt1 : blockIdx (active[j']'(by omega)) < cw.length := by
            rw [hcw_len]; exact hblockIdx_lt _
          have hlt2 : idxs[j']'(by omega) < cw.length := by
            rw [hcw_len]; exact hidxs_props.2 _ (List.getElem_mem _)
          rw [list_getD_eq_getElem _ _ _ hlt1, list_getD_eq_getElem _ _ _ hlt2]
          intro heq
          have := (List.Nodup.getElem_inj_iff hcw_nd).mp heq
          rw [hact_j'] at this
          exact hidx_ne this
        have hpair := (gadget_pair_dist hK hgK hh hblocks_len hblocks_w hact_nd hact_len hact_lt
          hraw_len hraw_w).2 hblocks_wt ⟨j', hj'K, hblk_ne⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
        rcases hs2 with rfl | rfl
        · exact hpair.1
        · exact hpair.2
      · simp at hs2
  · rintro ⟨sHat, hsHat_len, hsHat_dist⟩
    rw [redValid_strLen, redRaw_eq] at hsHat_len
    have hsHat_len' : sHat.length = g * L := hsHat_len
    let blocks : List (List Bool) :=
      (List.range g).map fun b => (sHat.drop (b * L)).take L
    have hblocks_len : blocks.length = g := by simp [blocks]
    have hblocks_w : ∀ w ∈ blocks, w.length = L := by
      intro w hw
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
      have hb_lt : b < g := List.mem_range.mp hb
      have hle : L ≤ sHat.length - b * L := by
        rw [hsHat_len']
        have : (b + 1) * L ≤ g * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      simp [List.length_take, List.length_drop, min_eq_left hle]
    have hflat_eq : blocks.flatten = sHat := by
      have hgen : ∀ (m : ℕ) (xs : List Bool), xs.length = m * L →
          ((List.range m).map fun b => (xs.drop (b * L)).take L).flatten = xs := by
        intro m
        induction m with
        | zero =>
          intro xs hxs
          simp only [List.range_zero, List.map_nil, List.flatten_nil]
          exact (List.eq_nil_of_length_eq_zero (by simpa using hxs)).symm
        | succ m ih =>
          intro xs hxs
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
          simp only [zero_mul, List.drop_zero]
          have htail : ((List.range m).map fun b => (xs.drop ((b + 1) * L)).take L).flatten =
              xs.drop L := by
            have h1 : ∀ b, xs.drop ((b + 1) * L) = (xs.drop L).drop (b * L) := fun b => by
              rw [List.drop_drop, Nat.add_mul, one_mul, Nat.add_comm]
            have hmap_eq : ((List.range m).map fun b => (xs.drop ((b + 1) * L)).take L) =
                (List.range m).map fun b => ((xs.drop L).drop (b * L)).take L :=
              List.map_congr_left fun b _ => by rw [h1 b]
            rw [hmap_eq]
            exact ih (xs.drop L) (by rw [List.length_drop, hxs, Nat.add_mul, one_mul]; omega)
          have hcomp : ((List.range m).map ((fun b => (xs.drop (b * L)).take L) ∘ Nat.succ)) =
              (List.range m).map fun b => (xs.drop ((b + 1) * L)).take L := rfl
          rw [hcomp, htail, List.take_append_drop]
      exact hgen g sHat hsHat_len
    have hblocks_in_cw : ∀ (b : ℕ) (hb : b < g), blocks[b]'(by omega) ∈ cw := by
      intro b hb
      by_contra hnot
      let active := b :: ((List.range g).filter (· != b)).take (K - 1)
      obtain ⟨hfilt_len, hact_len, hact_nd, hact_lt⟩ := validActive_props hK hgK hb
      change active.length = K at hact_len
      change active.Nodup at hact_nd
      change ∀ b' ∈ active, b' < g at hact_lt
      let u := blocks[b]'(by omega)
      have hu_nonCw : u ∈ nonCw := by
        refine List.mem_filter.mpr
          ⟨(mem_allBitStrings_iff L u).mpr (hblocks_w _ (List.getElem_mem _)), ?_⟩
        cases hc : cw.contains u with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnot
      let rest : List (List Bool) :=
        (((List.range g).filter (· != b)).take (K - 1)).map fun b' => blocks.getD b' []
      have hrest_mem : rest ∈ allWordTuples (K - 1) L := by
        refine (mem_allWordTuples_iff (K - 1) L rest).mpr
          ⟨by simp [rest, min_eq_left hfilt_len], ?_⟩
        intro w hw
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hw
        have hb'_lt : b' < blocks.length := by
          rw [hblocks_len]
          exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hb')).1
        rw [list_getD_eq_getElem _ _ _ hb'_lt]
        exact hblocks_w _ (List.getElem_mem hb'_lt)
      have hraw_len : (u :: rest).length = K := by
        simp only [List.length_cons, rest, List.length_map, List.length_take,
          min_eq_left hfilt_len]; omega
      have hraw_w : ∀ w ∈ u :: rest, w.length = L := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hblocks_w _ (List.getElem_mem _)
        · exact ((mem_allWordTuples_iff (K - 1) L rest).mp hrest_mem).2 w hw'
      have hmatch : ∀ (j : ℕ) (hj : j < K),
          blocks[active[j]'(by omega)]'(by
              rw [hblocks_len]; exact hact_lt _ (List.getElem_mem _)) =
            (u :: rest)[j]'(by omega) := by
        intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [active, rest, List.getElem_cons_succ, List.getElem_map]
          have hlt' : ((((List.range g).filter (· != b)).take (K - 1))[j']'(by
              simp [min_eq_left hfilt_len]; omega)) < blocks.length := by
            rw [hblocks_len]
            exact List.mem_range.mp
              (List.mem_filter.mp (List.mem_of_mem_take (List.getElem_mem _))).1
          rw [list_getD_eq_getElem _ _ _ hlt']
      have hcontra := (gadget_pair_dist hK hgK hh hblocks_len hblocks_w hact_nd hact_len hact_lt
        hraw_len hraw_w).1 hmatch
      have hmem0 : buildGadgetStr g active ((u :: rest).map flipWord) (List.replicate L true) ∈
          (redValid hqB φ).strings := by
        rw [redValid_strings, redRaw_eq]
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        left; exact ⟨b, hb, u, hu_nonCw, rest, hrest_mem, List.mem_cons_self ..⟩
      have hmem1 : buildGadgetStr g active ((u :: rest).map flipWord) (List.replicate L false) ∈
          (redValid hqB φ).strings := by
        rw [redValid_strings, redRaw_eq]
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        left; exact ⟨b, hb, u, hu_nonCw, rest, hrest_mem,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      have hd0 := hsHat_dist _ hmem0
      have hd1 := hsHat_dist _ hmem1
      rw [redValid_threshold, redRaw_eq] at hd0 hd1
      exact hcontra ⟨by rw [hflat_eq]; exact hd0, by rw [hflat_eq]; exact hd1⟩
    have hex_idx : ∀ b : Fin g, ∃ idx < q ^ B, cw.getD idx [] = blocks[b.1]'(by omega) := by
      intro b
      have hmem := hblocks_in_cw b.1 b.2
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨idx, by omega, ?_⟩
      rw [list_getD_eq_getElem _ _ _ hidx, heq]
    choose decIdx hdec_lt hdec_eq using hex_idx
    let x : Fin φ.numVars → Fin q := fun v =>
      let b : Fin g := ⟨v.1 / B, lt_of_lt_of_le (div_lt_ceil_div hB v.2) (le_max_right _ _)⟩
      ⟨(decIdx b / q ^ (v.1 % B)) % q, Nat.mod_lt _ (by omega)⟩
    refine ⟨x, fun C hC => ?_⟩
    by_contra hunsat
    push Not at hunsat
    let touched := (List.range g).filter fun b => C.any fun lit => lit.1 / B == b
    let untouched := (List.range g).filter fun b => !C.any fun lit => lit.1 / B == b
    let active := (touched ++ untouched).take K
    obtain ⟨hact_len, hact_nd, hact_lt, htouched_sub_act⟩ :=
      clauseActive_props (B := B) hgK C (isValidQCNF_iff.mp φ.valid C hC).1
    change active.length = K at hact_len
    change active.Nodup at hact_nd
    change ∀ b ∈ active, b < g at hact_lt
    change ∀ b ∈ touched, b ∈ active at htouched_sub_act
    let idxs : List ℕ :=
      (List.range K).map fun j =>
        if hj : j < K then decIdx ⟨active[j]'(by omega), hact_lt _ (List.getElem_mem _)⟩ else 0
    have hidxs_mem : idxs ∈ allIdxTuples K (q ^ B) := by
      refine (mem_allIdxTuples_iff K (q ^ B) idxs).mpr ⟨by simp [idxs], ?_⟩
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      have hjK : j < K := List.mem_range.mp hj
      simp only [hjK, ↓reduceDIte]
      exact hdec_lt _
    have hfals : (C.all fun lit =>
        (active.zip idxs).any fun pr =>
          pr.1 == lit.1 / B && ((pr.2 / qPows.getD (lit.1 % B) 1) % q == lit.2)) = true := by
      refine List.all_eq_true.mpr fun lit hlit => ?_
      have hlit_v : lit.1 < φ.numVars := ((isValidQCNF_iff.mp φ.valid C hC).2 lit hlit).1
      have hblk_lt : lit.1 / B < g :=
        lt_of_lt_of_le (div_lt_ceil_div hB hlit_v) (le_max_right _ _)
      have hblk_act : lit.1 / B ∈ active :=
        htouched_sub_act _ (List.mem_filter.mpr ⟨List.mem_range.mpr hblk_lt,
          List.any_eq_true.mpr ⟨lit, hlit, by simp⟩⟩)
      obtain ⟨j, hj, hact_j⟩ := List.mem_iff_getElem.mp hblk_act
      have hjK : j < K := by omega
      refine List.any_eq_true.mpr ⟨(active[j]'(by omega), idxs[j]'(by simp [idxs, hjK])), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hact_len, idxs, hjK], by simp⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, hact_j, true_and]
        have hidx_val : idxs[j]'(by simp [idxs, hjK]) = decIdx ⟨lit.1 / B, hblk_lt⟩ := by
          simp only [idxs, List.getElem_map, List.getElem_range, hjK, ↓reduceDIte]
          congr 1; exact Fin.ext hact_j
        rw [hidx_val, hqPows_get (lit.1 % B) (Nat.mod_lt _ (by omega))]
        exact hunsat lit hlit hlit_v
    let rawWs := idxs.map fun idx => cw.getD idx []
    have hraw_len : rawWs.length = K := by simp [rawWs, idxs]
    have hraw_w : ∀ w ∈ rawWs, w.length = L := by
      intro w hw
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
      have hlt : idx < cw.length := by
        rw [hcw_len]; exact ((mem_allIdxTuples_iff K (q ^ B) idxs).mp hidxs_mem).2 idx hidx
      rw [list_getD_eq_getElem _ _ _ hlt]
      exact (hcw_props _ (List.getElem_mem hlt)).1
    have hmatch : ∀ (j : ℕ) (hj : j < K),
        blocks[active[j]'(by omega)]'(by rw [hblocks_len]; exact hact_lt _ (List.getElem_mem _)) =
          rawWs[j]'(by omega) := by
      intro j hj
      simp only [rawWs, idxs, List.getElem_map, List.getElem_range, hj, ↓reduceDIte]
      exact (hdec_eq ⟨active[j]'(by omega), hact_lt _ (List.getElem_mem _)⟩).symm
    have hcontra := (gadget_pair_dist hK hgK hh hblocks_len hblocks_w hact_nd hact_len hact_lt
      hraw_len hraw_w).1 hmatch
    have hmem0 : buildGadgetStr g active (rawWs.map flipWord) (List.replicate L true) ∈
        (redValid hqB φ).strings := by
      rw [redValid_strings, redRaw_eq]
      simp only [List.mem_append, List.mem_flatMap]
      right; refine ⟨C, hC, idxs, hidxs_mem, ?_⟩
      rw [ite_eq_left hfals]; exact List.mem_cons_self ..
    have hmem1 : buildGadgetStr g active (rawWs.map flipWord) (List.replicate L false) ∈
        (redValid hqB φ).strings := by
      rw [redValid_strings, redRaw_eq]
      simp only [List.mem_append, List.mem_flatMap]
      right; refine ⟨C, hC, idxs, hidxs_mem, ?_⟩
      rw [ite_eq_left hfals]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hd0 := hsHat_dist _ hmem0
    have hd1 := hsHat_dist _ hmem1
    rw [redValid_threshold, redRaw_eq] at hd0 hd1
    exact hcontra ⟨by rw [hflat_eq]; exact hd0, by rw [hflat_eq]; exact hd1⟩

/-! ### Asymptotic Helpers for `thm_reduction_general` and `binary_csp_qseth_lower_bound` -/

/-- Absorb any polynomial `(N + 1)^d` into an exponential `q ^ (α * N)` (`q ≥ 2`, `α > 0`). -/
private theorem poly_le_const_mul_rpow {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (hα : 0 < α) (d : ℕ) :
    ∃ C : ℕ, ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) ^ d ≤ (C : ℝ) * (q : ℝ) ^ (α * (N : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set β := α * Real.log (q : ℝ)
  have hβ : 0 < β := mul_pos hα hlogq
  refine ⟨⌈2 ^ d * (Nat.factorial d : ℝ) / β ^ d + 2 ^ d⌉₊, fun N => ?_⟩
  have hq_exp : (q : ℝ) ^ (α * (N : ℝ)) = Real.exp (β * (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hq_pos]; congr 1; dsimp only [β]; ring
  rw [hq_exp]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (β * (N : ℝ)) := Real.one_le_exp (by positivity)
  have hexp_term : (β * (N : ℝ)) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (β * (N : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ β * (N : ℝ)) (d + 1)
    have hsingle : (β * (N : ℝ)) ^ d / (Nat.factorial d : ℝ) ≤
        ∑ i ∈ range (d + 1), (β * (N : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
      single_le_sum (f := fun i => (β * (N : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self d))
    linarith
  have hNd : (N : ℝ) ^ d ≤ ((Nat.factorial d : ℝ) / β ^ d) * Real.exp (β * (N : ℝ)) := by
    have h1 : (β ^ d * (N : ℝ) ^ d) / (Nat.factorial d : ℝ) ≤ Real.exp (β * (N : ℝ)) := by
      rwa [mul_pow] at hexp_term
    have h2 : β ^ d * (N : ℝ) ^ d ≤ (Nat.factorial d : ℝ) * Real.exp (β * (N : ℝ)) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial d)).mp h1
      linarith
    have h3 : (N : ℝ) ^ d ≤ ((Nat.factorial d : ℝ) * Real.exp (β * (N : ℝ))) / β ^ d :=
      (le_div_iff₀' (pow_pos hβ d)).mpr h2
    linarith [show ((Nat.factorial d : ℝ) * Real.exp (β * (N : ℝ))) / β ^ d =
      ((Nat.factorial d : ℝ) / β ^ d) * Real.exp (β * (N : ℝ)) by ring]
  have hNp1 : ((N + 1 : ℕ) : ℝ) ^ d ≤ 2 ^ d * ((N : ℝ) ^ d + 1) := by
    by_cases hN0 : N = 0
    · subst hN0; simp only [zero_add, Nat.cast_one, one_pow, Nat.cast_zero]
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      have : 0 ≤ (0 : ℝ) ^ d := by positivity
      nlinarith
    · have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : N + 1 ≤ 2 * N := by omega
        exact_mod_cast this
      calc ((N + 1 : ℕ) : ℝ) ^ d ≤ (2 * (N : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
        _ = 2 ^ d * (N : ℝ) ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * ((N : ℝ) ^ d + 1) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  have hC_ge : 2 ^ d * (Nat.factorial d : ℝ) / β ^ d + 2 ^ d ≤
      (⌈2 ^ d * (Nat.factorial d : ℝ) / β ^ d + 2 ^ d⌉₊ : ℝ) := Nat.le_ceil _
  calc ((N + 1 : ℕ) : ℝ) ^ d
      ≤ 2 ^ d * ((N : ℝ) ^ d + 1) := hNp1
    _ ≤ 2 ^ d * (((Nat.factorial d : ℝ) / β ^ d) * Real.exp (β * (N : ℝ)) +
          Real.exp (β * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hNd hexp_ge1) (by positivity)
    _ = (2 ^ d * (Nat.factorial d : ℝ) / β ^ d + 2 ^ d) * Real.exp (β * (N : ℝ)) := by ring
    _ ≤ (⌈2 ^ d * (Nat.factorial d : ℝ) / β ^ d + 2 ^ d⌉₊ : ℝ) * Real.exp (β * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le

/-- Shared encoding-size, string-count, and scaled exponential bounds for `redValid hqB φ`. -/
private theorem redValid_scaled_bounds {q K B h : ℕ} (hq : 2 ≤ q) (hB : 1 ≤ B)
    (hqB : q ^ B ≤ Nat.choose (2 * h) h) {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hrate : (1 - ε) * ((2 * h : ℕ) : ℝ) ≤ (1 - 3 * ε / 4) * (B : ℝ) * Real.logb 2 (q : ℝ))
    (φ : ValidQCNF q K) :
    let L := 2 * h
    let Cenc : ℕ := 2 * K * (4 + 2 * q + 3) + 4
    let Cstr : ℕ := (K + 1) * (2 ^ L * (2 ^ L) ^ (K - 1) * 2) + (q ^ B) ^ K * 2 + 1
    ((encValidQCNF q K φ).length + 1 : ℝ) ≤
      (Cenc : ℝ) * ((φ.numVars + 1 : ℕ) : ℝ) * ((φ.clauses.length + 1 : ℕ) : ℝ) ∧
    (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ≤
      (Cstr : ℝ) * ((φ.numVars + 1 : ℕ) : ℝ) * ((φ.clauses.length + 1 : ℕ) : ℝ) ∧
    (2 : ℝ) ^ ((1 - ε) * (s * ((redValid hqB φ).strLen : ℝ))) ≤
      (2 : ℝ) ^ ((K + 1) * L) * (q : ℝ) ^ (s * (1 - 3 * ε / 4) * (φ.numVars : ℝ)) := by
  intro L Cenc Cstr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 := length_encValidQCNF_le q K φ
    have hnat : (encValidQCNF q K φ).length + 1 ≤
        Cenc * (φ.numVars + 1) * (φ.clauses.length + 1) := by
      dsimp only [Cenc]
      have h2 : 4 * φ.numVars + 2 * q + 3 ≤ (4 + 2 * q + 3) * (φ.numVars + 1) := by nlinarith
      have h3 : 2 * K * (4 * φ.numVars + 2 * q + 3) + 1 ≤
          (2 * K * (4 + 2 * q + 3) + 1) * (φ.numVars + 1) := by nlinarith
      nlinarith
    exact_mod_cast hnat
  · have h1 := redValid_strings_length_le hqB φ
    have hg_le : max K ((φ.numVars + B - 1) / B) ≤ (K + 1) * (φ.numVars + 1) := by
      have hdiv_le : (φ.numVars + B - 1) / B ≤ φ.numVars + 1 := by
        have hlt : φ.numVars + B - 1 < (φ.numVars + 2) * B := by
          have hmul : (φ.numVars + 2) * B = (φ.numVars + 1) * B + B := by ring
          have hge : φ.numVars + 1 ≤ (φ.numVars + 1) * B := Nat.le_mul_of_pos_right _ hB
          omega
        have hle : (φ.numVars + B - 1) / B < φ.numVars + 2 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr hlt
        omega
      exact max_le (by nlinarith) (by nlinarith)
    have hnat : (redValid hqB φ).strings.length + 1 ≤
        Cstr * (φ.numVars + 1) * (φ.clauses.length + 1) := by
      dsimp only [Cstr, L]
      set A := (K + 1) * (2 ^ (2 * h) * (2 ^ (2 * h)) ^ (K - 1) * 2)
      set P := (q ^ B) ^ K * 2
      have h2 : max K ((φ.numVars + B - 1) / B) * (2 ^ (2 * h) * (2 ^ (2 * h)) ^ (K - 1) * 2) ≤
          A * (φ.numVars + 1) := by
        have := Nat.mul_le_mul_right (2 ^ (2 * h) * (2 ^ (2 * h)) ^ (K - 1) * 2) hg_le
        dsimp only [A]; linarith
      have hA_le : A * (φ.numVars + 1) ≤ A * (φ.numVars + 1) * (φ.clauses.length + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hP_le : φ.clauses.length * P ≤ P * (φ.numVars + 1) * (φ.clauses.length + 1) := by
        have h1' : φ.clauses.length * P ≤ (φ.clauses.length + 1) * P :=
          Nat.mul_le_mul_right P (Nat.le_succ _)
        have h2' : (φ.clauses.length + 1) * P ≤ (φ.clauses.length + 1) * (P * (φ.numVars + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right P (Nat.succ_pos _))
        linarith
      have h1_le : 1 ≤ 1 * (φ.numVars + 1) * (φ.clauses.length + 1) := by nlinarith
      have hexp : (A + P + 1) * (φ.numVars + 1) * (φ.clauses.length + 1) =
          A * (φ.numVars + 1) * (φ.clauses.length + 1) +
          P * (φ.numVars + 1) * (φ.clauses.length + 1) +
          1 * (φ.numVars + 1) * (φ.clauses.length + 1) := by ring
      omega
    exact_mod_cast hnat
  · have hg_r : ((max K ((φ.numVars + B - 1) / B) : ℕ) : ℝ) ≤
        ((K + 1 : ℕ) : ℝ) + (φ.numVars : ℝ) / (B : ℝ) := by
      rw [Nat.cast_max]
      refine max_le (by
        push_cast
        linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) φ.numVars) hB_pos.le]) ?_
      have hdiv : (((φ.numVars + B - 1) / B : ℕ) : ℝ) * (B : ℝ) ≤
          ((φ.numVars + B - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (φ.numVars + B - 1) B
      have hle : (((φ.numVars + B - 1) / B : ℕ) : ℝ) ≤
          ((φ.numVars + B - 1 : ℕ) : ℝ) / (B : ℝ) :=
        (le_div_iff₀ hB_pos).mpr hdiv
      have hcast : ((φ.numVars + B - 1 : ℕ) : ℝ) = (φ.numVars : ℝ) + (B : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hsplit : ((φ.numVars : ℝ) + (B : ℝ) - 1) / (B : ℝ) ≤
          (φ.numVars : ℝ) / (B : ℝ) + 1 := by
        rw [div_le_iff₀ hB_pos]
        have : ((φ.numVars : ℝ) / (B : ℝ) + 1) * (B : ℝ) = (φ.numVars : ℝ) + (B : ℝ) := by
          field_simp [hB_pos.ne']
        linarith
      rw [hcast] at hle; push_cast; linarith
    have hstr_eq : ((redValid hqB φ).strLen : ℝ) =
        ((max K ((φ.numVars + B - 1) / B) : ℕ) : ℝ) * (L : ℝ) := by
      rw [redValid_strLen, redRaw_eq]; simp [L]
    have hexp_bound : (1 - ε) * (s * ((redValid hqB φ).strLen : ℝ)) ≤
        (((K + 1) * L : ℕ) : ℝ) +
          s * (1 - 3 * ε / 4) * (φ.numVars : ℝ) * Real.logb 2 (q : ℝ) := by
      rw [hstr_eq]
      have h1 : (1 - ε) * (s * (((max K ((φ.numVars + B - 1) / B) : ℕ) : ℝ) * (L : ℝ))) ≤
          (1 - ε) * (s * ((((K + 1 : ℕ) : ℝ) + (φ.numVars : ℝ) / (B : ℝ)) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hg_r (Nat.cast_nonneg L)) hs0.le) (by linarith)
      have h2 : (1 - ε) * (s * (((K + 1 : ℕ) : ℝ) * (L : ℝ))) ≤ (((K + 1) * L : ℕ) : ℝ) := by
        have hKL_nn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (L : ℝ) := by positivity
        have hs_le : (1 - ε) * s ≤ 1 := by nlinarith
        have hprod := mul_le_mul_of_nonneg_right hs_le hKL_nn
        push_cast at hprod ⊢; linarith
      have h3 : (1 - ε) * (s * ((φ.numVars : ℝ) / (B : ℝ) * (L : ℝ))) ≤
          s * (1 - 3 * ε / 4) * (φ.numVars : ℝ) * Real.logb 2 (q : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hrate
          (show (0 : ℝ) ≤ s * ((φ.numVars : ℝ) / (B : ℝ)) by positivity)
        have hL_eq : ((2 * h : ℕ) : ℝ) = (L : ℝ) := rfl
        rw [hL_eq] at hmul
        have hlhs : s * ((φ.numVars : ℝ) / (B : ℝ)) * ((1 - ε) * (L : ℝ)) =
            (1 - ε) * (s * ((φ.numVars : ℝ) / (B : ℝ) * (L : ℝ))) := by ring
        have hrhs : s * ((φ.numVars : ℝ) / (B : ℝ)) *
            ((1 - 3 * ε / 4) * (B : ℝ) * Real.logb 2 (q : ℝ)) =
            s * (1 - 3 * ε / 4) * (φ.numVars : ℝ) * Real.logb 2 (q : ℝ) := by
          field_simp [hB_pos.ne']
        linarith
      linarith
    calc (2 : ℝ) ^ ((1 - ε) * (s * ((redValid hqB φ).strLen : ℝ)))
        ≤ (2 : ℝ) ^ ((((K + 1) * L : ℕ) : ℝ) +
            s * (1 - 3 * ε / 4) * (φ.numVars : ℝ) * Real.logb 2 (q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound
      _ = (2 : ℝ) ^ ((K + 1) * L) *
          (2 : ℝ) ^ (s * (1 - 3 * ε / 4) * (φ.numVars : ℝ) * Real.logb 2 (q : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((K + 1) * L) * (q : ℝ) ^ (s * (1 - 3 * ε / 4) * (φ.numVars : ℝ)) := by
          congr 1
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hq_pos,
            Real.logb]
          congr 1
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [hlog2]

/-- Shared polynomial-absorption bound for `(encLen + 1)^d` and `2^{(1-ε) s n} (k + 1)^e`. -/
private theorem redValid_combined_bound {q K B h d e : ℕ} (hq : 2 ≤ q) (hB : 1 ≤ B)
    (hqB : q ^ B ≤ Nat.choose (2 * h) h) {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hrate : (1 - ε) * ((2 * h : ℕ) : ℝ) ≤ (1 - 3 * ε / 4) * (B : ℝ) * Real.logb 2 (q : ℝ))
    {Cpoly : ℕ}
    (hCpoly : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) ^ (max d e) ≤
      (Cpoly : ℝ) * (q : ℝ) ^ ((s * ε / 4) * (N : ℝ)))
    (φ : ValidQCNF q K) :
    let L := 2 * h
    let Cenc : ℕ := 2 * K * (4 + 2 * q + 3) + 4
    let Cstr : ℕ := (K + 1) * (2 ^ L * (2 ^ L) ^ (K - 1) * 2) + (q ^ B) ^ K * 2 + 1
    let T := (q : ℝ) ^ (s * (1 - ε / 2) * (φ.numVars : ℝ)) *
      ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e)
    (((encValidQCNF q K φ).length + 1 : ℕ) : ℝ) ^ d ≤ ((Cenc ^ d * Cpoly : ℕ) : ℝ) * T ∧
    (2 : ℝ) ^ ((1 - ε) * (s * ((redValid hqB φ).strLen : ℝ))) *
      (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e ≤
      ((2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly : ℕ) : ℝ) * T ∧
    (1 : ℝ) ≤ T := by
  intro L Cenc Cstr T
  obtain ⟨henc_le, hk_le, hexp_le⟩ := redValid_scaled_bounds hq hB hqB hε0 hε1 hs0 hs1 hrate φ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hM1 : (1 : ℝ) ≤ ((φ.clauses.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hN1 : (1 : ℝ) ≤ ((φ.numVars + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ (s * (1 - ε / 2) * (φ.numVars : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q))
      (mul_nonneg (by nlinarith) (Nat.cast_nonneg (α := ℝ) φ.numVars))
  have hMe_le : ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e ≤
      ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e) :=
    pow_le_pow_right₀ hM1 (le_max_right d e)
  have hMd_le : ((φ.clauses.length + 1 : ℕ) : ℝ) ^ d ≤
      ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e) :=
    pow_le_pow_right₀ hM1 (le_max_left d e)
  have hNe_le : ((φ.numVars + 1 : ℕ) : ℝ) ^ e ≤ ((φ.numVars + 1 : ℕ) : ℝ) ^ (max d e) :=
    pow_le_pow_right₀ hN1 (le_max_right d e)
  have hNd_le : ((φ.numVars + 1 : ℕ) : ℝ) ^ d ≤ ((φ.numVars + 1 : ℕ) : ℝ) ^ (max d e) :=
    pow_le_pow_right₀ hN1 (le_max_left d e)
  have hq_mul : (q : ℝ) ^ (s * (1 - 3 * ε / 4) * (φ.numVars : ℝ)) *
      (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ)) =
      (q : ℝ) ^ (s * (1 - ε / 2) * (φ.numVars : ℝ)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hq_half_le : (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ)) ≤
      (q : ℝ) ^ (s * (1 - ε / 2) * (φ.numVars : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q))
      (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg (α := ℝ) φ.numVars))
  refine ⟨?_, ?_, one_le_mul_of_one_le_of_one_le hq2 (one_le_pow₀ hM1)⟩
  · calc (((encValidQCNF q K φ).length + 1 : ℕ) : ℝ) ^ d
        = ((encValidQCNF q K φ).length + 1 : ℝ) ^ d := by push_cast; rfl
      _ ≤ ((Cenc : ℝ) * ((φ.numVars + 1 : ℕ) : ℝ) * ((φ.clauses.length + 1 : ℕ) : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) henc_le d
      _ = (Cenc : ℝ) ^ d * ((φ.numVars + 1 : ℕ) : ℝ) ^ d *
            ((φ.clauses.length + 1 : ℕ) : ℝ) ^ d := by ring
      _ ≤ (Cenc : ℝ) ^ d * ((Cpoly : ℝ) * (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ))) *
            ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hNd_le.trans (hCpoly φ.numVars)) (by positivity))
            hMd_le (by positivity) (by positivity)
      _ ≤ (Cenc : ℝ) ^ d * ((Cpoly : ℝ) * (q : ℝ) ^ (s * (1 - ε / 2) * (φ.numVars : ℝ))) *
            ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_half_le (Nat.cast_nonneg _)) (by positivity))
            (by positivity)
      _ = ((Cenc ^ d * Cpoly : ℕ) : ℝ) * T := by dsimp only [T]; push_cast; ring
  · have hk_pow : (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e ≤
        (Cstr : ℝ) ^ e * ((Cpoly : ℝ) * (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ))) *
          ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e) := by
      calc (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e
          ≤ ((Cstr : ℝ) * ((φ.numVars + 1 : ℕ) : ℝ) * ((φ.clauses.length + 1 : ℕ) : ℝ)) ^ e :=
            pow_le_pow_left₀ (by positivity) hk_le e
        _ = (Cstr : ℝ) ^ e * ((φ.numVars + 1 : ℕ) : ℝ) ^ e *
              ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e := by ring
        _ ≤ (Cstr : ℝ) ^ e * ((Cpoly : ℝ) * (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ))) *
              ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (hNe_le.trans (hCpoly φ.numVars)) (by positivity))
              hMe_le (by positivity) (by positivity)
    calc (2 : ℝ) ^ ((1 - ε) * (s * ((redValid hqB φ).strLen : ℝ))) *
            (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e
        ≤ ((2 : ℝ) ^ ((K + 1) * L) * (q : ℝ) ^ (s * (1 - 3 * ε / 4) * (φ.numVars : ℝ))) *
            ((Cstr : ℝ) ^ e * ((Cpoly : ℝ) * (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ))) *
              ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e)) :=
          mul_le_mul hexp_le hk_pow (by positivity) (by positivity)
      _ = ((2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly : ℕ) : ℝ) *
            (((q : ℝ) ^ (s * (1 - 3 * ε / 4) * (φ.numVars : ℝ)) *
              (q : ℝ) ^ ((s * ε / 4) * (φ.numVars : ℝ))) *
              ((φ.clauses.length + 1 : ℕ) : ℝ) ^ (max d e)) := by push_cast; ring
      _ = ((2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly : ℕ) : ℝ) * T := by rw [hq_mul]

/-! ### Headline Fine-Grained Reduction and Basic QSETH Lower Bound (`main.tex:428-442`) -/

/-- **Theorem 6 (`thm:reduction`, based on Abboud et al. 2023, `main.tex:428-431`)**:
For every `q ≥ 2`, `K ≥ 1`, `0 < ε < 1`, and polynomial degree `e`, if binary-alphabet Hamming CSP
is decidable in classical time `O(2^{(1 - ε) n} · (k + 1)^e)`, then `(q, K)`-CNF SAT on `N`
variables and `M` clauses is decidable in classical time `O(q^{(1 - ε / 2) N} · (M + 1)^{e'})` for
some polynomial degree `e'`. -/
theorem thm_reduction_general {q K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {e : ℕ}
    (halg : DecidableInTimeO ValidBinaryCSPSat encValidBinaryCSP
      fun I => (2 : ℝ) ^ ((1 - ε) * (I.strLen : ℝ)) * ((I.strings.length + 1 : ℕ) : ℝ) ^ e) :
    ∃ e' : ℕ, DecidableInTimeO (ValidQCNFSat q K) (encValidQCNF q K)
      fun φ => (q : ℝ) ^ ((1 - ε / 2) * (φ.numVars : ℝ)) *
        ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e' := by
  obtain ⟨B, h, hB, hh, hqB, hrate⟩ := exists_cw_params hq hε0 hε1
  obtain ⟨g, t, c, hg, hgB, ht⟩ := halg.exists_computableInO
  have hred := computableInPolyTime_redValid (K := K) hqB
  obtain ⟨d, _, hred_deg⟩ := hred.exists_degree
  have hcomp := hg.comp hred_deg.inO
  set e' := max d e
  obtain ⟨Cpoly, hCpoly⟩ := poly_le_const_mul_rpow hq (α := (1 : ℝ) * ε / 4) (by positivity) e'
  let L := 2 * h
  let Cenc : ℕ := 2 * K * (4 + 2 * q + 3) + 4
  let Cstr : ℕ := (K + 1) * (2 ^ L * (2 ^ L) ^ (K - 1) * 2) + (q ^ B) ^ K * 2 + 1
  let Ctot : ℕ := Cenc ^ d * Cpoly + c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1)
  refine ⟨e', DecidableInTimeO.mono
    (DecidableInTimeO.of_computableInO hcomp
      (fun φ => (mem_validQCNFSat_iff_redValid hq hK hB hh hqB φ).trans (hgB _))
      (T := fun φ => ((((encValidQCNF q K φ).length + 1) ^ d + t (redValid hqB φ) : ℕ) : ℝ))
      (fun _ => le_rfl))
    (Ctot + 1) (fun φ => ?_) (fun _ => by positivity)⟩
  obtain ⟨hterm1, hprod_le, hT1⟩ :=
    redValid_combined_bound (d := d) (e := e) hq hB hqB hε0 hε1 (s := 1) (by norm_num) le_rfl
      hrate hCpoly φ
  simp only [one_mul] at hterm1 hprod_le hT1
  set T := (q : ℝ) ^ ((1 - ε / 2) * (φ.numVars : ℝ)) * ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e'
  have hterm2 : (t (redValid hqB φ) : ℝ) ≤
      ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := by
    calc (t (redValid hqB φ) : ℝ)
        ≤ (c : ℝ) * ((2 : ℝ) ^ ((1 - ε) * ((redValid hqB φ).strLen : ℝ)) *
            (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e) + (c : ℝ) := ht (redValid hqB φ)
      _ ≤ (c : ℝ) * (((2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly : ℕ) : ℝ) * T) + (c : ℝ) * T :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg c))
            (by nlinarith [Nat.cast_nonneg (α := ℝ) c])
      _ = ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := by push_cast; ring
  have hsum : ((((encValidQCNF q K φ).length + 1) ^ d + t (redValid hqB φ) : ℕ) : ℝ) =
      (((encValidQCNF q K φ).length + 1 : ℕ) : ℝ) ^ d + (t (redValid hqB φ) : ℝ) := by
    push_cast; rfl
  rw [hsum]
  have hCtot_eq : ((Ctot : ℕ) : ℝ) = ((Cenc ^ d * Cpoly : ℕ) : ℝ) +
      ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) := by
    dsimp only [Ctot]; push_cast; rfl
  have hterm1' : (((encValidQCNF q K φ).length + 1 : ℕ) : ℝ) ^ d ≤
      ((Cenc ^ d * Cpoly : ℕ) : ℝ) * T := hterm1
  have hCtot1 : ((Ctot + 1 : ℕ) : ℝ) = ((Ctot : ℕ) : ℝ) + 1 := by push_cast; rfl
  rw [hCtot1, hCtot_eq]
  linarith

/-- **Binary-alphabet (`q = 2`) specialization of Theorem 6 (`thm:reduction`, `main.tex:430`)**:
an `O(2^{(1 - ε) n} · poly(k))` classical algorithm for binary Hamming CSP implies an
`O(2^{(1 - ε / 2) N} · poly(M))` classical algorithm for `(2, K)`-CNF SAT. -/
theorem thm_reduction_binary {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {e : ℕ}
    (halg : DecidableInTimeO ValidBinaryCSPSat encValidBinaryCSP
      fun I => (2 : ℝ) ^ ((1 - ε) * (I.strLen : ℝ)) * ((I.strings.length + 1 : ℕ) : ℝ) ^ e) :
    ∃ e' : ℕ, DecidableInTimeO (ValidQCNFSat 2 K) (encValidQCNF 2 K)
      fun φ => (2 : ℝ) ^ ((1 - ε / 2) * (φ.numVars : ℝ)) *
        ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e' :=
  thm_reduction_general (q := 2) (by norm_num) hK hε0 hε1 halg

/-- **Conditional Lower Bound under Basic `(q, K)`-CNF SAT QSETH (`main.tex:440-442`)**:
Assuming `BasicQSETH q K` (with `q ≥ 2`, `K ≥ 1`), no uniform quantum circuit family decides
binary-alphabet Hamming CSP in time `O(2^{(1 - ε) n / 2} · (k + 1)^e)` for any `0 < ε < 1` and
any polynomial degree `e`. -/
theorem binary_csp_qseth_lower_bound {q K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K)
    (hQSETH : BasicQSETH q K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (e : ℕ) :
    ¬DecidableInQuantumTimeO ValidBinaryCSPSat encValidBinaryCSP
      fun I => (2 : ℝ) ^ ((1 - ε) * ((I.strLen : ℝ) / 2)) *
        ((I.strings.length + 1 : ℕ) : ℝ) ^ e := by
  intro halg
  obtain ⟨B, h, hB, hh, hqB, hrate⟩ := exists_cw_params hq hε0 hε1
  obtain ⟨desc, t, c, hcomp_desc, ht, hpos, hwf, hlen, hacc⟩ :=
    decidableInQuantumTimeO_iff.mp halg
  have hred := computableInPolyTime_redValid (K := K) hqB
  obtain ⟨d, _, hred_deg⟩ := hred.exists_degree
  have hcomp := hcomp_desc.comp hred_deg.inO
  set e' := max d e
  obtain ⟨Cpoly, hCpoly⟩ := poly_le_const_mul_rpow hq (α := (1 / 2 : ℝ) * ε / 4) (by positivity) e'
  let L := 2 * h
  let Cenc : ℕ := 2 * K * (4 + 2 * q + 3) + 4
  let Cstr : ℕ := (K + 1) * (2 ^ L * (2 ^ L) ^ (K - 1) * 2) + (q ^ B) ^ K * 2 + 1
  let Ctot : ℕ := Cenc ^ d * Cpoly + c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1)
  have hqsat_alg : DecidableInQuantumTimeO (ValidQCNFSat q K) (encValidQCNF q K)
      fun φ => (q : ℝ) ^ (((φ.numVars : ℝ) / 2) * (1 - ε / 2)) *
        ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e' := by
    refine decidableInQuantumTimeO_iff.mpr ⟨desc ∘ redValid (K := K) hqB,
      fun φ => ((encValidQCNF q K φ).length + 1) ^ d + t (redValid hqB φ), Ctot + 1,
      hcomp, ?_, fun φ => hpos _, fun φ => hwf _, ?_, fun φ => ?_⟩
    · intro φ
      obtain ⟨hterm1, hprod_le, hT1⟩ :=
        redValid_combined_bound (d := d) (e := e) hq hB hqB hε0 hε1 (s := 1 / 2) (by norm_num)
          (by norm_num) hrate hCpoly φ
      have hexp1 : (1 / 2 : ℝ) * (1 - ε / 2) * (φ.numVars : ℝ) =
          ((φ.numVars : ℝ) / 2) * (1 - ε / 2) := by ring
      have hexp2 : (1 / 2 : ℝ) * ((redValid hqB φ).strLen : ℝ) =
          ((redValid hqB φ).strLen : ℝ) / 2 := by ring
      rw [hexp1] at hterm1 hprod_le hT1
      rw [hexp2] at hprod_le
      set T := (q : ℝ) ^ (((φ.numVars : ℝ) / 2) * (1 - ε / 2)) *
        ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e'
      have hterm2 : (t (redValid hqB φ) : ℝ) ≤
          ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := by
        calc (t (redValid hqB φ) : ℝ)
            ≤ (c : ℝ) * ((2 : ℝ) ^ ((1 - ε) * (((redValid hqB φ).strLen : ℝ) / 2)) *
                (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e) + (c : ℝ) :=
              ht (redValid hqB φ)
          _ ≤ (c : ℝ) * (((2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly : ℕ) : ℝ) * T) + (c : ℝ) * T :=
              add_le_add (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg c))
                (by nlinarith [Nat.cast_nonneg (α := ℝ) c])
          _ = ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := by
              push_cast; ring
      have hsum : ((((encValidQCNF q K φ).length + 1) ^ d + t (redValid hqB φ) : ℕ) : ℝ) =
          (((encValidQCNF q K φ).length + 1 : ℕ) : ℝ) ^ d + (t (redValid hqB φ) : ℝ) := by
        push_cast; rfl
      rw [hsum]
      have hCtot_eq : ((Ctot : ℕ) : ℝ) = ((Cenc ^ d * Cpoly : ℕ) : ℝ) +
          ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) := by
        dsimp only [Ctot]; push_cast; rfl
      have hterm1' : (((encValidQCNF q K φ).length + 1 : ℕ) : ℝ) ^ d ≤
          ((Cenc ^ d * Cpoly : ℕ) : ℝ) * T := hterm1
      have hCtot1 : ((Ctot + 1 : ℕ) : ℝ) = ((Ctot : ℕ) : ℝ) + 1 := by push_cast; rfl
      rw [hCtot1, hCtot_eq]
      linarith
    · intro φ
      obtain ⟨_, hprod_le, hT1⟩ :=
        redValid_combined_bound (d := d) (e := e) hq hB hqB hε0 hε1 (s := 1 / 2) (by norm_num)
          (by norm_num) hrate hCpoly φ
      have hexp1 : (1 / 2 : ℝ) * (1 - ε / 2) * (φ.numVars : ℝ) =
          ((φ.numVars : ℝ) / 2) * (1 - ε / 2) := by ring
      have hexp2 : (1 / 2 : ℝ) * ((redValid hqB φ).strLen : ℝ) =
          ((redValid hqB φ).strLen : ℝ) / 2 := by ring
      rw [hexp1] at hprod_le hT1
      rw [hexp2] at hprod_le
      set T := (q : ℝ) ^ (((φ.numVars : ℝ) / 2) * (1 - ε / 2)) *
        ((φ.clauses.length + 1 : ℕ) : ℝ) ^ e'
      have hgl : (((desc (redValid hqB φ)).2.length : ℕ) : ℝ) ≤
          ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := by
        calc (((desc (redValid hqB φ)).2.length : ℕ) : ℝ)
            ≤ (c : ℝ) * ((2 : ℝ) ^ ((1 - ε) * (((redValid hqB φ).strLen : ℝ) / 2)) *
                (((redValid hqB φ).strings.length + 1 : ℕ) : ℝ) ^ e) + (c : ℝ) :=
              hlen (redValid hqB φ)
          _ ≤ (c : ℝ) * (((2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly : ℕ) : ℝ) * T) + (c : ℝ) * T :=
              add_le_add (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg c))
                (by nlinarith [Nat.cast_nonneg (α := ℝ) c])
          _ = ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := by
              push_cast; ring
      have hCge : ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) ≤
          ((Ctot + 1 : ℕ) : ℝ) := by
        dsimp only [Ctot]; exact_mod_cast (by omega : _ ≤ _)
      calc (((desc (redValid hqB φ)).2.length : ℕ) : ℝ)
          ≤ ((c * (2 ^ ((K + 1) * L) * Cstr ^ e * Cpoly + 1) : ℕ) : ℝ) * T := hgl
        _ ≤ ((Ctot + 1 : ℕ) : ℝ) * T := mul_le_mul_of_nonneg_right hCge (by linarith)
        _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    · have hiff := mem_validQCNFSat_iff_redValid hq hK hB hh hqB φ
      exact ⟨fun hmem => (hacc (redValid hqB φ)).1 (hiff.mp hmem),
        fun hnot => (hacc (redValid hqB φ)).2 (fun h => hnot (hiff.mpr h))⟩
  exact basicQSETH_iff.mp hQSETH (ε / 2) (by linarith) e' hqsat_alg

end Papers.arxiv_2510_15529
