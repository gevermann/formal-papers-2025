module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Depth2AvoidPolyTime
public import Papers.arxiv_2503_17114.LinearStretch
public import Papers.arxiv_2503_17114.LooseChiBound
public import Papers.arxiv_2503_17114.MonToMajReduction
public import Papers.arxiv_2503_17114.NC02Avoid
public import Papers.arxiv_2503_17114.PatternAvoidPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate (`n ≥ 2`, `m > n`, non-subsingleton) mathematical
objects inhabiting the joint hypotheses of every headline theorem and structural predicate in
`Papers.arxiv_2503_17114`:

* `sts9Maj3Circuit` (`n = 9`, `m = 12`, Steiner triple system `AG(2, 3)`): jointly inhabits
  `thm_improvedmonavoid`, `thm_monavoid`, `thm_mon_to_maj`, `thm_2_inter`, `cor_majcoloring`,
  and `thm_oneinter_k_of_grid_embed` (`k = 3`).
* `twoInterStrictCircuit` (`n = 5`, `m = 6`): strictly inhabits `IsTwoIntersectMaj 3` outside
  `IsOneIntersectMaj 3`.
* `sts13And3Circuit` (`n = 13`, `m = 25`, cyclic `STS(13)` minus one triple): jointly inhabits
  `prop_warmup2_andOr_avoid`, `prop_crown_bound`, and `prop_crown_bound_nat` (`k = 3`,
  `0 < s = 10 < 13`).
* `nc02WitnessCircuit` (`n = 2`, `m = 5`): jointly inhabits `prop_nc02_alternate_proof`,
  `thm_mon_redn`, and `thm_mon_redn_nc0`.
* `depth1Witness` (`m₁ = 2`, `m = 3`) and `depth2Witness` (`m₂ = 2`, `m = 9`): inhabit
  `prop_special_case1` and `prop_special_case2`.
* `witness_sts9_loose_chi`: inhabits `thm_loose_chi_bound` on `STS(9)`.
* `witness_claim_2_inter`: inhabits `claim_2_inter` on `n = 4` with one active variable and one
  negated alias.
* `witness_oddButterfly_3_3`, `witness_oddKite_3_3`, `witness_chiCycle_3`: linear non-degenerate
  witnesses for `OddButterfly`, `OddKite`, and `ChiCycle`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Steiner Triple System `STS(9)` (`AG(2, 3)`) `Maj₃` Circuit Witness -/

/-- The `12` lines of the affine plane `AG(2, 3)` (`STS(9)`) as `Gate3` entries. -/
private def sts9GateList : List Gate3 :=
  [ ((0, (0, (1, 2))), maj3TT), ((1, (3, (4, 5))), maj3TT), ((2, (6, (7, 8))), maj3TT),
    ((3, (0, (3, 6))), maj3TT), ((4, (1, (4, 7))), maj3TT), ((5, (2, (5, 8))), maj3TT),
    ((6, (0, (4, 8))), maj3TT), ((7, (1, (5, 6))), maj3TT), ((8, (2, (3, 7))), maj3TT),
    ((9, (0, (5, 7))), maj3TT), ((10, (1, (3, 8))), maj3TT), ((11, (2, (4, 6))), maj3TT) ]

/-- Concrete `9`-input, `12`-output monotone `Maj₃` circuit realizing `STS(9)`. -/
def sts9Maj3Circuit : MultiMonotoneCircuit :=
  ⟨9, 12, buildMaj3Circuit (List.range 9) sts9GateList⟩

private theorem sts9_supports_eq :
    outputSupportsCode sts9Maj3Circuit.1 sts9Maj3Circuit.2.2.code =
      [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8],
       [0, 4, 8], [1, 5, 6], [2, 3, 7], [0, 5, 7], [1, 3, 8], [2, 4, 6]] := by
  change outputSupportsCode 9 (buildMaj3Circuit (List.range 9) sts9GateList).code = _
  rw [code_buildMaj3Circuit]
  decide

private theorem sts9_isMajK : IsMajK 3 sts9Maj3Circuit.2.2 := by
  have hspec := buildMaj3Circuit_spec (roots := List.range 9) (active := sts9GateList)
    (by decide) (by
      intro g hg
      simp only [sts9GateList, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide)
  exact hspec.1

private theorem wireSupport_inter_card_eq_filter_length {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) {L : List (List ℕ)}
    (hL : outputSupportsCode n c.code = L) (i₁ i₂ : Fin m) :
    #(c.program.wireSupport (c.outputs i₁) ∩ c.program.wireSupport (c.outputs i₂)) =
      ((L.getD i₁.val []).filter fun v => (L.getD i₂.val []).contains v).length := by
  have hspec := outputSupportsCode_spec c
  rw [hL] at hspec
  have hnd : ((L.getD i₁.val []).filter fun v => (L.getD i₂.val []).contains v).Nodup :=
    (hspec.2.1 i₁).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_)
    (fun _ _ _ _ h => Fin.ext h) (fun v hv => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
    rw [List.mem_toFinset, List.mem_filter, List.contains_iff_mem]
    exact ⟨(hspec.2.2.1 i₁ x.val).mpr ⟨x.isLt, h1⟩, (hspec.2.2.1 i₂ x.val).mpr ⟨x.isLt, h2⟩⟩
  · rw [List.mem_toFinset, List.mem_filter, List.contains_iff_mem] at hv
    obtain ⟨hlt, h1⟩ := (hspec.2.2.1 i₁ v).mp hv.1
    obtain ⟨_, h2⟩ := (hspec.2.2.1 i₂ v).mp hv.2
    exact ⟨⟨v, hlt⟩, Finset.mem_inter.mpr ⟨h1, h2⟩, rfl⟩

private theorem sts9_sharesAtMost1 : SharesAtMostInputs 1 sts9Maj3Circuit.2.2 := by
  intro j₁ j₂ hne
  rw [wireSupport_inter_card_eq_filter_length sts9Maj3Circuit.2.2 sts9_supports_eq j₁ j₂]
  fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide

/-- Joint non-degenerate witness (`n = 9`, `m = 12`) for `thm_improvedmonavoid`, `thm_monavoid`,
`thm_mon_to_maj`, `thm_2_inter`, `cor_majcoloring`, and `thm_oneinter_k_of_grid_embed`. -/
theorem witness_sts9_maj3 :
    let c := sts9Maj3Circuit
    c.1 = 9 ∧ c.2.1 = 12 ∧ c.1 < c.2.1 ∧
      IsMonNC0 3 c.2.2 ∧ IsMajK 3 c.2.2 ∧ IsOneIntersectMaj 3 c.2.2 ∧ IsTwoIntersectMaj 3 c.2.2 ∧
      (1 / 10 : ℝ) * (c.1 : ℝ) ^ 2 < (c.2.1 : ℝ) ∧
      (∃ hm : IsOneIntersectMaj 3 c.2.2,
        (gridHypergraph 3).Embeds (circuitHypergraph c.2.2 fun j => (hm.1 j).1)) := by
  have h1 : IsOneIntersectMaj 3 sts9Maj3Circuit.2.2 := ⟨sts9_isMajK, sts9_sharesAtMost1⟩
  have h2 : IsTwoIntersectMaj 3 sts9Maj3Circuit.2.2 :=
    ⟨sts9_isMajK, fun i j hij => (sts9_sharesAtMost1 i j hij).trans (by decide)⟩
  refine ⟨rfl, rfl, by decide, sts9_isMajK.isMonNC0, sts9_isMajK, h1, h2,
    by change (1 / 10 : ℝ) * (9 : ℝ) ^ 2 < 12; norm_num, h1, ?_⟩
  rw [embeds_iff]
  let φ : Fin 3 × Fin 3 → Fin sts9Maj3Circuit.1 :=
    fun p => ⟨3 * p.1.val + p.2.val, by dsimp only [sts9Maj3Circuit]; omega⟩
  refine ⟨φ, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he => ?_⟩⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hv : 3 * a₁.val + b₁.val = 3 * a₂.val + b₂.val := congrArg Fin.val h
    have := a₁.isLt; have := b₁.isLt; have := a₂.isLt; have := b₂.isLt
    exact Prod.ext (Fin.ext (show a₁.val = a₂.val by omega))
      (Fin.ext (show b₁.val = b₂.val by omega))
  · have hspec := outputSupportsCode_spec sts9Maj3Circuit.2.2
    rw [sts9_supports_eq] at hspec
    have hmem_iff : ∀ (j : Fin sts9Maj3Circuit.2.1) (v : Fin sts9Maj3Circuit.1),
        v ∈ sts9Maj3Circuit.2.2.program.wireSupport (sts9Maj3Circuit.2.2.outputs j) ↔
          v.val ∈ (([[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8],
            [0, 4, 8], [1, 5, 6], [2, 3, 7], [0, 5, 7], [1, 3, 8], [2, 4, 6]] : List (List ℕ)).getD
            j.val []) := fun j v =>
      ⟨fun hv => (hspec.2.2.1 j v.val).mpr ⟨v.isLt, hv⟩,
       fun hv => by obtain ⟨_, hm⟩ := (hspec.2.2.1 j v.val).mp hv; exact hm⟩
    rw [mem_edges_gridHypergraph_iff] at he
    rw [mem_edges_circuitHypergraph_iff]
    rcases he with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨⟨a.val, by dsimp only [sts9Maj3Circuit]; omega⟩, ?_⟩
      ext v
      rw [hmem_iff]
      rcases v with ⟨v, hv⟩
      dsimp only [sts9Maj3Circuit] at hv
      simp only [Finset.mem_image, mem_rowEdge_iff, Fin.ext_iff, φ]
      fin_cases a <;> interval_cases v <;> decide
    · refine ⟨⟨3 + b.val, by dsimp only [sts9Maj3Circuit]; omega⟩, ?_⟩
      ext v
      rw [hmem_iff]
      rcases v with ⟨v, hv⟩
      dsimp only [sts9Maj3Circuit] at hv
      simp only [Finset.mem_image, mem_colEdge_iff, Fin.ext_iff, φ]
      fin_cases b <;> interval_cases v <;> decide

/-! ### 2. Strict `2-Inter₃` Witness Outside `1-Inter₃` -/

private def twoInterGateList : List Gate3 :=
  [ ((0, (0, (1, 2))), maj3TT), ((1, (0, (1, 3))), maj3TT), ((2, (0, (2, 4))), maj3TT),
    ((3, (1, (3, 4))), maj3TT), ((4, (2, (3, 4))), maj3TT), ((5, (0, (3, 4))), maj3TT) ]

/-- Concrete `5`-input, `6`-output `Maj₃` circuit in `2-Inter₃ \ 1-Inter₃`. -/
def twoInterStrictCircuit : MultiMonotoneCircuit :=
  ⟨5, 6, buildMaj3Circuit (List.range 5) twoInterGateList⟩

private theorem twoInter_supports_eq :
    outputSupportsCode twoInterStrictCircuit.1 twoInterStrictCircuit.2.2.code =
      [[0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 4], [2, 3, 4], [0, 3, 4]] := by
  change outputSupportsCode 5 (buildMaj3Circuit (List.range 5) twoInterGateList).code = _
  rw [code_buildMaj3Circuit]
  decide

/-- Witness proving `twoInterStrictCircuit` lies in `2-Inter₃` with `n = 5 < 6 = m` and does not
belong to `1-Inter₃` (outputs `0` and `1` share inputs `{0, 1}`). -/
theorem witness_twoInter_strict :
    twoInterStrictCircuit.1 = 5 ∧ twoInterStrictCircuit.2.1 = 6 ∧
      twoInterStrictCircuit.1 < twoInterStrictCircuit.2.1 ∧
      IsTwoIntersectMaj 3 twoInterStrictCircuit.2.2 ∧
      ¬IsOneIntersectMaj 3 twoInterStrictCircuit.2.2 := by
  have hmaj : IsMajK 3 twoInterStrictCircuit.2.2 := (buildMaj3Circuit_spec
    (roots := List.range 5) (active := twoInterGateList) (by decide) (by
      intro g hg
      simp only [twoInterGateList, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).1
  have hspec := outputSupportsCode_spec twoInterStrictCircuit.2.2
  rw [twoInter_supports_eq] at hspec
  let L : List (List ℕ) :=
    [[0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 4], [2, 3, 4], [0, 3, 4]]
  have hcard : ∀ i₁ i₂ : Fin twoInterStrictCircuit.2.1,
      #(twoInterStrictCircuit.2.2.program.wireSupport (twoInterStrictCircuit.2.2.outputs i₁) ∩
        twoInterStrictCircuit.2.2.program.wireSupport (twoInterStrictCircuit.2.2.outputs i₂)) =
      ((L.getD i₁.val []).filter fun v => (L.getD i₂.val []).contains v).length :=
    wireSupport_inter_card_eq_filter_length twoInterStrictCircuit.2.2 twoInter_supports_eq
  refine ⟨rfl, rfl, by decide, ⟨hmaj, fun i₁ i₂ hne => ?_⟩, fun ⟨_, h1⟩ => ?_⟩
  · rw [hcard i₁ i₂]
    rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩
    dsimp only [twoInterStrictCircuit] at hi₁ hi₂
    dsimp only
    interval_cases i₁ <;> interval_cases i₂ <;> first | exact absurd rfl hne | decide
  · have h0lt : 0 < twoInterStrictCircuit.2.1 := by decide
    have h1lt : 1 < twoInterStrictCircuit.2.1 := by decide
    have hle := h1 ⟨0, h0lt⟩ ⟨1, h1lt⟩ (by simp [Fin.ext_iff])
    rw [hcard ⟨0, h0lt⟩ ⟨1, h1lt⟩] at hle
    dsimp only at hle
    exact absurd hle (by decide)

/-! ### 3. Cyclic `STS(13)` `And₃` Circuit Witness (Warm-up 2 & Crown Bound) -/

/-- `25` triples of the cyclic Steiner triple system `STS(13)` (omitting `{0, 1, 4}`). -/
private def sts13Triples : List (ℕ × ℕ × ℕ) :=
  ((List.range 12).map fun i => ((i + 1) % 13, ((i + 2) % 13, (i + 5) % 13))) ++
  ((List.range 13).map fun i => (i % 13, ((i + 2) % 13, (i + 7) % 13)))

private def and3Code (n : ℕ) (triples : List (ℕ × ℕ × ℕ)) :
    List (Monotone.signature.Op × List ℕ) × List ℕ :=
  let gates := (List.range triples.length).flatMap fun k =>
    let t := triples.getD k (0, (0, 0))
    [(Monotone.Op.and, [t.1, t.2.1]), (Monotone.Op.and, [n + 2 * k, t.2.2])]
  let outs := (List.range triples.length).map fun k => n + 2 * k + 1
  (gates, outs)

private theorem isSome_ofCode_sts13And3 :
    (Circuit.ofCode 13 25 (and3Code 13 sts13Triples) :
      Option (Circuit Monotone.signature 13 25)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  decide

/-- Concrete `13`-input, `25`-output monotone `And₃` circuit realizing `25` triples of `STS(13)`. -/
def sts13And3Circuit : MultiMonotoneCircuit :=
  ⟨13, 25, (Circuit.ofCode 13 25 (and3Code 13 sts13Triples)).get isSome_ofCode_sts13And3⟩

private theorem code_sts13And3Circuit :
    sts13And3Circuit.2.2.code = and3Code 13 sts13Triples :=
  Circuit.code_of_ofCode_eq_some (Option.some_get isSome_ofCode_sts13And3).symm

private theorem evalCode_and3Gates_getD (n : ℕ) (triples : List (ℕ × ℕ × ℕ))
    (init : List Bool) (hinit : init.length = n)
    (ht_lt : ∀ t ∈ triples, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) :
    ∀ (m k : ℕ), k < m → m ≤ triples.length →
      let t := triples.getD k (0, (0, 0))
      (evalCode Monotone.interpretation false init
        ((List.range m).flatMap fun j =>
          let tj := triples.getD j (0, (0, 0))
          [(Monotone.Op.and, [tj.1, tj.2.1]), (Monotone.Op.and, [n + 2 * j, tj.2.2])])).getD
        (n + 2 * k + 1) false =
        ((init.getD t.1 false && init.getD t.2.1 false) && init.getD t.2.2 false) := by
  have hlen : ∀ m : ℕ, ((List.range m).flatMap fun j =>
      let tj := triples.getD j (0, (0, 0))
      [(Monotone.Op.and, [tj.1, tj.2.1]), (Monotone.Op.and, [n + 2 * j, tj.2.2])]).length =
      2 * m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; omega
  intro m; induction m with
  | zero => intro _ hk _; omega
  | succ m ih =>
    intro k hk hm
    set prefG := (List.range m).flatMap fun j =>
      let tj := triples.getD j (0, (0, 0))
      [(Monotone.Op.and, [tj.1, tj.2.1]), (Monotone.Op.and, [n + 2 * j, tj.2.2])]
    set prefV := evalCode Monotone.interpretation false init prefG
    have hplen : prefV.length = n + 2 * m := by
      dsimp only [prefV, prefG]; rw [length_evalCode, hinit, hlen]
    rw [List.range_succ, List.flatMap_append, evalCode_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    set tm := triples.getD m (0, (0, 0))
    have htm_mem : tm ∈ triples := by
      dsimp only [tm]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨h1, h2, h3⟩ := ht_lt tm htm_mem
    have hstep1 : evalCode Monotone.interpretation false prefV [(Monotone.Op.and, [tm.1, tm.2.1])] =
        prefV ++ [prefV.getD tm.1 false && prefV.getD tm.2.1 false] := rfl
    have hstep2 : evalCode Monotone.interpretation false
        (prefV ++ [prefV.getD tm.1 false && prefV.getD tm.2.1 false])
        [(Monotone.Op.and, [n + 2 * m, tm.2.2])] =
        prefV ++ [prefV.getD tm.1 false && prefV.getD tm.2.1 false,
          (prefV.getD tm.1 false && prefV.getD tm.2.1 false) && prefV.getD tm.2.2 false] := by
      change (prefV ++ [_]) ++
          [((prefV ++ [_]).getD (n + 2 * m) false && (prefV ++ [_]).getD tm.2.2 false)] = _
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
        hplen, Nat.sub_self, List.getD_cons_zero, List.append_assoc, List.cons_append,
        List.nil_append]
    change (evalCode Monotone.interpretation false
      (evalCode Monotone.interpretation false prefV [(Monotone.Op.and, [tm.1, tm.2.1])])
      [(Monotone.Op.and, [n + 2 * m, tm.2.2])]).getD (n + 2 * k + 1) false = _
    rw [hstep1, hstep2]
    by_cases hkm : k < m
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih k hkm (by omega)
    · have hkeq : k = m := by omega
      subst hkeq
      rw [List.getD_append_right _ _ _ _ (by omega), hplen,
        show n + 2 * k + 1 - (n + 2 * k) = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
      have hg : ∀ idx < n, prefV.getD idx false = init.getD idx false := fun idx hi =>
        getD_evalCode_of_lt Monotone.interpretation false init prefG (by omega)
      rw [hg _ h1, hg _ h2, hg _ h3]

private theorem sts13_supports_eq :
    outputSupportsCode sts13And3Circuit.1 sts13And3Circuit.2.2.code =
      sts13Triples.map fun t => [t.1, t.2.1, t.2.2] := by
  change outputSupportsCode 13 sts13And3Circuit.2.2.code = _
  rw [code_sts13And3Circuit]
  decide

/-- Joint non-degenerate witness (`k = 3`, `n = 13`, `m = 25`) for `prop_warmup2_andOr_avoid`,
`prop_crown_bound`, and `prop_crown_bound_nat`. -/
theorem witness_warmup2_andOr :
    ∃ ha : IsAndOrK 3 sts13And3Circuit.2.2,
      SharesAtMostInputs 1 sts13And3Circuit.2.2 ∧
      3 * (3 - 2) * (sts13And3Circuit.1 - #(crownHighDegVertices
        (circuitHypergraph sts13And3Circuit.2.2 fun j => (ha j).1))) <
        (3 - 1) * sts13And3Circuit.2.1 := by
  have hspec := outputSupportsCode_spec sts13And3Circuit.2.2
  rw [sts13_supports_eq] at hspec
  have htri_lt : ∀ t ∈ sts13Triples, t.1 < 13 ∧ t.2.1 < 13 ∧ t.2.2 < 13 := by decide
  have hsts_len : sts13Triples.length = 25 := rfl
  have hget_mem : ∀ j : Fin sts13And3Circuit.2.1,
      sts13Triples.getD j.val (0, (0, 0)) ∈ sts13Triples := fun j => by
    rw [List.getD_eq_getElem _ _ (by rw [hsts_len]; exact j.isLt)]
    exact List.getElem_mem _
  have hsup_eq : ∀ j : Fin sts13And3Circuit.2.1,
      let t := sts13Triples.getD j.val (0, (0, 0))
      sts13And3Circuit.2.2.program.wireSupport (sts13And3Circuit.2.2.outputs j) =
        {⟨t.1, (htri_lt t (hget_mem j)).1⟩,
         ⟨t.2.1, (htri_lt t (hget_mem j)).2.1⟩,
         ⟨t.2.2, (htri_lt t (hget_mem j)).2.2⟩} := by
    intro j
    have hj : j.val < sts13Triples.length := by rw [hsts_len]; exact j.isLt
    have hgd : (sts13Triples.map fun t => [t.1, t.2.1, t.2.2]).getD j.val [] =
        [(sts13Triples.getD j.val (0, (0, 0))).1,
         (sts13Triples.getD j.val (0, (0, 0))).2.1,
         (sts13Triples.getD j.val (0, (0, 0))).2.2] := by
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getD_eq_getElem _ _ hj]
    ext v
    have hm := hspec.2.2.1 j v.val
    rw [hgd] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff] at hm ⊢
    exact ⟨fun hv => hm.mpr ⟨v.isLt, hv⟩, fun hv => by obtain ⟨_, h⟩ := hm.mp hv; exact h⟩
  have ha : IsAndOrK 3 sts13And3Circuit.2.2 := by
    intro j
    have hcard :
        #(sts13And3Circuit.2.2.program.wireSupport (sts13And3Circuit.2.2.outputs j)) = 3 := by
      rw [← hspec.2.2.2 j]
      fin_cases j <;> decide
    refine ⟨hcard, Or.inl fun x => ?_⟩
    rw [Circuit.eval_eq_getD _ _ false, code_sts13And3Circuit]
    have hout : (sts13And3Circuit.2.2.outputs j).toNat = 13 + 2 * j.val + 1 := by
      have hc := congrArg (fun p => p.2[j.val]?) code_sts13And3Circuit
      have hjlt : j.val < sts13And3Circuit.2.1 := j.isLt
      have hj25 : j.val < 25 := j.isLt
      simp only [Circuit.code, and3Code, hsts_len, List.getElem?_ofFn, hjlt, hj25, ↓reduceDIte,
        List.getElem?_map, List.getElem?_range, Option.map_some, Option.some.injEq] at hc
      exact hc
    rw [hout]
    dsimp only [and3Code]
    rw [hsts_len, evalCode_and3Gates_getD 13 sts13Triples (List.ofFn x)
      (by rw [List.length_ofFn]; rfl) htri_lt 25 j.val j.isLt (by rw [hsts_len]), hsup_eq j]
    set t := sts13Triples.getD j.val (0, (0, 0))
    obtain ⟨h1, h2, h3⟩ := htri_lt t (hget_mem j)
    have h1l : t.1 < (List.ofFn x).length := by rw [List.length_ofFn]; exact h1
    have h2l : t.2.1 < (List.ofFn x).length := by rw [List.length_ofFn]; exact h2
    have h3l : t.2.2 < (List.ofFn x).length := by rw [List.length_ofFn]; exact h3
    rw [List.getD_eq_getElem _ _ h1l, List.getD_eq_getElem _ _ h2l, List.getD_eq_getElem _ _ h3l,
      List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    cases x ⟨t.1, h1⟩ <;> cases x ⟨t.2.1, h2⟩ <;> cases x ⟨t.2.2, h3⟩ <;> decide
  refine ⟨ha, ?_, by change 3 * (3 - 2) * (13 - _) < (3 - 1) * 25; omega⟩
  intro j₁ j₂ hne
  rw [wireSupport_inter_card_eq_filter_length sts13And3Circuit.2.2 sts13_supports_eq j₁ j₂]
  have hall : ∀ i₁ i₂ : Fin 25, i₁ ≠ i₂ →
      (((sts13Triples.map fun t => [t.1, t.2.1, t.2.2]).getD i₁.val []).filter fun v =>
        ((sts13Triples.map fun t => [t.1, t.2.1, t.2.2]).getD i₂.val []).contains v).length ≤
        1 := by
    decide
  exact hall j₁ j₂ hne

/-! ### 4. Boolean `NC⁰₂`, Depth-1, and Depth-2 Circuit Witnesses -/

private def nc02WitnessCode : List (Boolean.signature.Op × List ℕ) × List ℕ :=
  ([(Boolean.Op.and, [0, 1]), (Boolean.Op.or, [0, 1]), (Boolean.Op.not, [0])], [2, 3, 4, 0, 1])

private theorem isSome_ofCode_nc02Witness :
    (Circuit.ofCode 2 5 nc02WitnessCode : Option (Circuit Boolean.signature 2 5)).isSome := by
  rw [Circuit.isSome_ofCode_iff]; decide

/-- Concrete `2`-input, `5`-output De Morgan `NC⁰₂` circuit witnessing `prop_nc02_alternate_proof`,
`thm_mon_redn`, and `thm_mon_redn_nc0`. -/
def nc02WitnessCircuit : MultiBooleanCircuit :=
  ⟨2, 5, (Circuit.ofCode 2 5 nc02WitnessCode).get isSome_ofCode_nc02Witness⟩

/-- Joint witness for `prop_nc02_alternate_proof`, `thm_mon_redn`, and `thm_mon_redn_nc0`. -/
theorem witness_nc02_and_mon_redn :
    nc02WitnessCircuit.1 = 2 ∧ nc02WitnessCircuit.2.1 = 5 ∧
      nc02WitnessCircuit.1 < nc02WitnessCircuit.2.1 ∧
      2 * nc02WitnessCircuit.1 < nc02WitnessCircuit.2.1 ∧
      IsNC0 2 nc02WitnessCircuit.2.2 := by
  refine ⟨rfl, rfl, by decide, by decide, fun j => ?_⟩
  have hspec := outputSupportsCode_spec nc02WitnessCircuit.2.2
  have hcode : nc02WitnessCircuit.2.2.code = nc02WitnessCode :=
    Circuit.code_of_ofCode_eq_some (Option.some_get isSome_ofCode_nc02Witness).symm
  rw [← hspec.2.2.2 j, hcode]
  fin_cases j <;> decide

/-- Concrete non-degenerate depth-`1` monotone circuit (`m₁ = 2`, `m = 3`) witnessing
`prop_special_case1`. -/
theorem witness_special_case1 :
    ∃ (D₁ : Depth1MonotoneCircuit), D₁.numInputs = 2 ∧ 2 < D₁.gates.length :=
  ⟨⟨2, [(true, [0, 1]), (false, [0, 1]), (true, [0])]⟩, rfl, by decide⟩

/-- Concrete non-degenerate depth-`2` monotone circuit (`m₂ = 2`, `m = 9`) witnessing
`prop_special_case2`. -/
theorem witness_special_case2 :
    ∃ (c : Depth2MonotoneCircuit), c.numInputs = 2 ∧
      2 * ptfMonomialCount c.numInputs
        (cnfPtfDegreeBound c.numInputs (max 1 c.maxFlattenedClauses)) < c.outputs.length := by
  let gA : Bool × List (Bool × List ℕ) := (true, [(false, [0, 1]), (false, [0])])
  let gB : Bool × List (Bool × List ℕ) := (false, [(true, [0, 1]), (true, [1])])
  let c : Depth2MonotoneCircuit := ⟨2, [gA, gB, gA, gB, gA, gB, gA, gB, gA]⟩
  refine ⟨c, rfl, ?_⟩
  have hdeg : cnfPtfDegreeBound 2 (max 1 c.maxFlattenedClauses) ≤ 2 := min_le_left _ _
  have hmono := ptfMonomialCount_mono (n := 2) hdeg
  have h4 : ptfMonomialCount 2 2 = 4 := by decide
  change 2 * ptfMonomialCount 2 (cnfPtfDegreeBound 2 (max 1 c.maxFlattenedClauses)) < 9
  omega

/-! ### 5. Hypergraph & `Claim \ref{claim:2-inter}` Witnesses -/

/-- Non-degenerate `STS(9)` hypergraph witness (`n = 9`, `m = 12 > 9`) for `thm_loose_chi_bound`. -/
theorem witness_sts9_loose_chi :
    ∃ H : UniformHypergraph 3 (Fin 9), H.IsLinear ∧ Fintype.card (Fin 9) < #H.edges := by
  let H : UniformHypergraph 3 (Fin 9) :=
    circuitHypergraph sts9Maj3Circuit.2.2 fun j => (sts9_isMajK j).1
  have ⟨hlin, hcard⟩ :=
    circuitHypergraph_isLinear_and_card sts9Maj3Circuit.2.2 (fun j => (sts9_isMajK j).1)
      (by decide) sts9_sharesAtMost1
  have h9 : 9 < #(circuitHypergraph sts9Maj3Circuit.2.2 fun j => (sts9_isMajK j).1).edges := by
    rw [hcard]; decide
  exact ⟨H, hlin, by rw [Fintype.card_fin]; exact h9⟩

/-- Non-degenerate witness (`n = 4`, one fixed variable, one active variable with a negated alias,
and one fresh variable `y = 3`) for `claim_2_inter`. -/
theorem witness_claim_2_inter :
    let vm : List VarVal :=
      [(false, (true, 0)), (true, (true, 1)), (true, (false, 1)), (true, (true, 3))]
    ValidVarMap 4 vm ∧
      vm.getD 3 (false, (false, 0)) = (true, (true, 3)) ∧
      (∀ r ∈ activeRoots vm, r ≠ 3 → ∀ r' ∈ activeRoots vm, r' ≠ 3 → r = r') ∧
      ((vm.getD 1 (false, (false, 0))).1 = true → (vm.getD 1 (false, (false, 0))).2.2 ≠ 3) ∧
      ((vm.getD 2 (false, (false, 0))).1 = true → (vm.getD 2 (false, (false, 0))).2.2 ≠ 3) := by
  intro vm
  refine ⟨⟨rfl, fun i hi h1 => ?_⟩, rfl, ?_, by decide, by decide⟩
  · interval_cases i <;> first | exact absurd h1 (by decide) | decide
  · intro r hr hne r' hr' hne'
    have har : activeRoots vm = [1, 3] := by decide
    rw [har] at hr hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
    omega

private theorem isLinear_of_fin6 {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (f : Fin 6 → Finset V)
    (hE : H.edges = {f 0, f 1, f 2, f 3, f 4, f 5})
    (h : ∀ i j : Fin 6, i ≠ j → ∀ x ∈ f i, x ∈ f j → ∀ y ∈ f i, y ∈ f j → x = y) :
    H.IsLinear := by
  refine isLinear_iff_card_inter_le_one.mpr fun s₁ hs₁ s₂ hs₂ hne => ?_
  rw [hE] at hs₁ hs₂
  have hmem : ∀ s ∈ ({f 0, f 1, f 2, f 3, f 4, f 5} : Finset (Finset V)),
      ∃ i : Fin 6, s = f i := by
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  obtain ⟨i, rfl⟩ := hmem s₁ hs₁
  obtain ⟨j, rfl⟩ := hmem s₂ hs₂
  exact Finset.card_le_one.mpr fun x hx y hy =>
    h i j (fun hij => hne (hij ▸ rfl)) x (mem_inter.mp hx).1 (mem_inter.mp hx).2
      y (mem_inter.mp hy).1 (mem_inter.mp hy).2

/-- Linear `(3, 3)`-odd butterfly witness on `Fin 11` (`6` edges). -/
theorem witness_oddButterfly_3_3 :
    ∃ H : UniformHypergraph 3 (Fin 11), H.IsLinear ∧ Nonempty (OddButterfly H 3 3) := by
  let e : Fin 3 → Finset (Fin 11) := ![{0, 1, 3}, {1, 2, 4}, {2, 0, 5}]
  let f : Fin 3 → Finset (Fin 11) := ![{0, 6, 8}, {6, 7, 9}, {7, 0, 10}]
  let H : UniformHypergraph 3 (Fin 11) :=
    { edges := {e 0, e 1, e 2, f 0, f 1, f 2}
      edge_card s hs := by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  refine ⟨H, isLinear_of_fin6 H ![e 0, e 1, e 2, f 0, f 1, f 2] rfl (by decide), ⟨{
    hk_odd := ⟨1, rfl⟩
    hℓ_odd := ⟨1, rfl⟩
    hk_pos := by decide
    hℓ_pos := by decide
    u := ![0, 1, 2]
    v := ![0, 6, 7]
    hshared := rfl
    e := e
    f := f
    he_mem := fun i => by fin_cases i <;> simp [H]
    hf_mem := fun j => by fin_cases j <;> simp [H]
    he_inj := by decide
    hf_inj := by decide
    hef_disj := by decide
    he_inc := by decide
    hf_inc := by decide }⟩⟩

/-- Linear `(3, 3)`-odd kite witness on `Fin 9` (`6` edges). -/
theorem witness_oddKite_3_3 :
    ∃ H : UniformHypergraph 3 (Fin 9), H.IsLinear ∧ Nonempty (OddKite H 3 3) := by
  let e : Fin 2 → Finset (Fin 9) := ![{1, 2, 5}, {2, 3, 6}]
  let f : Fin 2 → Finset (Fin 9) := ![{1, 4, 7}, {4, 3, 8}]
  let eSh : Finset (Fin 9) := {0, 1, 3}
  let eCh : Finset (Fin 9) := {0, 2, 4}
  let H : UniformHypergraph 3 (Fin 9) :=
    { edges := {e 0, e 1, f 0, f 1, eSh, eCh}
      edge_card s hs := by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  refine ⟨H, isLinear_of_fin6 H ![e 0, e 1, f 0, f 1, eSh, eCh] rfl (by decide), ⟨{
    hk_odd := ⟨1, rfl⟩
    hℓ_odd := ⟨1, rfl⟩
    hk_ge := le_rfl
    hℓ_ge := le_rfl
    u0 := 0
    u := ![1, 2, 3]
    v := ![1, 4, 3]
    hv0 := rfl
    hvlast := rfl
    e := e
    f := f
    eShared := eSh
    eChord := eCh
    iChord := 1
    jChord := 1
    hparity := rfl
    heShared_eq := rfl
    hu_ends_ne := by decide
    heChord_eq := rfl
    hchord_uv_ne := by decide
    he_mem := fun i => by fin_cases i <;> simp [H]
    hf_mem := fun j => by fin_cases j <;> simp [H]
    heShared_mem := by simp [H]
    heChord_mem := by simp [H]
    he_inj := by decide
    hf_inj := by decide
    hef_disj := by decide
    he_ne_shared := by decide
    hf_ne_shared := by decide
    he_ne_chord := by decide
    hf_ne_chord := by decide
    hshared_ne_chord := by decide
    he_inc := by decide
    hf_inc := by decide }⟩⟩

/-- Linear `χ₆`-cycle witness (`ℓ = 3`) on `Fin 11` (`6` edges). -/
theorem witness_chiCycle_3 :
    ∃ H : UniformHypergraph 3 (Fin 11), H.IsLinear ∧ Nonempty (ChiCycle H 3) := by
  let e : Fin 6 → Finset (Fin 11) :=
    ![{0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 6}, {4, 5, 9}, {5, 0, 10}]
  let H : UniformHypergraph 3 (Fin 11) :=
    { edges := {e 0, e 1, e 2, e 3, e 4, e 5}
      edge_card s hs := by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  refine ⟨H, isLinear_of_fin6 H e rfl (by decide), ⟨{
    hℓ := by decide
    v := ![0, 1, 2, 3, 4, 5]
    e := e
    hv_inj := by decide
    he_inj := by decide
    he_mem := fun r => by fin_cases r <;> simp [H]
    he_inc := by decide
    iEven := 0
    jOdd := 3
    hi_even := rfl
    hj_odd := rfl
    w := 6
    hw_mem_even := by decide
    hw_mem_odd := by decide
    hw_ne_even_left := by decide
    hw_ne_even_right := by decide
    hw_ne_odd_left := by decide
    hw_ne_odd_right := by decide }⟩⟩

end Papers.arxiv_2503_17114
