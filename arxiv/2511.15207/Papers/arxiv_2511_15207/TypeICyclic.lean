module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.TypeICyclicBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Cyclic Type-I Regular GRCs (`\label{Theo_SBDH_lower_bounds}` and Example 3)

SBDH Griesmer lower bound for Type-I regular GRCs from cyclic codes, errata counterexample
for repeated linear parity-check factors, and Example 3 (`[15, 4, 8]_2` Simplex and
`[15, 11, 3]_2` Hamming GRCs) (`arXiv:2511.15207v1`, Section IV.B).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

/-- Lower bound on the sub-block distance hierarchy of a Type-I regular GRC constructed from a
cyclic code with generator polynomial `g` and parity-check polynomial `h` (`g * h = X ^ n - 1`)
satisfying `AtMostOneLinearFactor h` and `HasIrredFactorDegGeTwo h`: for all
`1 ≤ r ≤ m ≤ kappaDeg h`,
`griesmerBound q r d ≤ subBlockMinDist (regularTypeIGRC C (cyclicShiftPerm n) m) r`. -/
theorem subBlockMinDist_regularTypeIGRC_cyclic_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1)
    (hlin : AtMostOneLinearFactor h) (hirr : HasIrredFactorDegGeTwo h)
    {m r : ℕ} (hm : m ≤ kappaDeg h) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    TauCeti.griesmerBound (Fintype.card F) r
        (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
      subBlockMinDist
        (regularTypeIGRC (TauCeti.cyclicCodeOfGenPoly n g) (TauCeti.cyclicShiftPerm n) m) r := by
  let C₀ := TauCeti.cyclicCodeOfGenPoly n g
  obtain ⟨hfin, _, hh0⟩ := finrank_cyclicCode_mul hgh
  obtain ⟨p, _, hph, _, hp_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr
  have hp_le_h := natDegree_le_of_dvd hph hh0
  have hC_ne : C₀ ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank F C₀ = 0 := Submodule.finrank_eq_zero.mpr hbot
    dsimp only [C₀] at h0; omega
  have hcyc : TauCeti.IsCyclicCode C₀ := TauCeti.isCyclicCode_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩
  rw [le_subBlockMinDist_iff hrm]; intro T hT
  have hT_pos : 0 < T.card := by omega
  rw [le_blockMinDist_iff_blockWeight
    (subBlockCodeFinset_ne_bot hC_ne (TauCeti.cyclicShiftPerm n) hT_pos)]
  intro y hy hy0
  rw [mem_subBlockCodeFinset] at hy; obtain ⟨w, hw, hwy⟩ := hy
  rw [mem_regularTypeIGRC] at hw; obtain ⟨c, hc, hwc⟩ := hw
  have hy_eq : ∀ (s : Fin T.card) (i : Fin n),
      y (finProdFinEquiv (s, i)) = (cyclicShiftAct^[(T.orderEmbOfFin rfl s).1]) c i :=
    fun s i ↦ (hwy s i).symm.trans ((congrFun (hwc (T.orderEmbOfFin rfl s)) i).trans
      (congrFun (permAct_cyclicShiftPerm_pow_eq_iterate _ c) i))
  have hc0 : c ≠ 0 := fun hc_zero ↦ hy0 (by
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, i⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      hy_eq, hc_zero, ← permAct_cyclicShiftPerm_pow_eq_iterate]; rfl)
  rcases lt_or_eq_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n) :
      hammingNorm c ≤ n) with hcw_lt | hcw_eq
  · have hli_m := linearIndependent_cyclicShifts_of_mem_cyclicCode hgh hlin hirr hc hc0 hcw_lt hm
    let v : Fin T.card → Fin n → F := fun s ↦ (cyclicShiftAct^[(T.orderEmbOfFin rfl s).1]) c
    have hgb := griesmerBound_le_card_supportUnion_finset C₀ v
      (fun _ ↦ cyclicShiftAct_iterate_mem hcyc _ hc)
      (hli_m.comp (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl).injective)
    rw [← hT]; refine hgb.trans_eq ?_; rw [blockWeight_def]; congr 1; ext i
    simp [v, hy_eq]
  · have hall_ne : ∀ i : Fin n, c i ≠ 0 := fun i ↦ (Finset.card_filter_eq_iff.mp
      (by simpa [hammingNorm] using hcw_eq)) i (Finset.mem_univ i)
    have hbw_eq : blockWeight T.card n y = n := by
      rw [blockWeight_def, Finset.filter_true_of_mem, Finset.card_fin]
      exact fun i _ ↦ ⟨⟨0, hT_pos⟩, by
        rw [hy_eq ⟨0, hT_pos⟩ i, ← permAct_cyclicShiftPerm_pow_eq_iterate, permAct_apply]
        exact hall_ne _⟩
    have hgb_C := TauCeti.griesmerBound_le_card hC_ne
    dsimp only [C₀] at hgb_C; rw [Fintype.card_fin, hfin] at hgb_C
    rw [hbw_eq]; exact (TauCeti.griesmerBound_mono_middle (by omega : r ≤ h.natDegree) _ _).trans
      hgb_C


/-- Genuine-carrier counterexample demonstrating that `subBlockMinDist_regularTypeIGRC_cyclic_ge`
fails without `AtMostOneLinearFactor h`: over `ZMod 2` at length `n = 14`, the cyclic code `C`
with generator `g = X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1` and parity-check polynomial
`h = (X + 1) ^ 2 * (X ^ 3 + X + 1)` (`g * h = X ^ 14 - 1`) satisfies `HasIrredFactorDegGeTwo h`,
`kappaDeg h = 3`, `finrank = 5`, and `6 ≤ hammingMinDist`, yet for `m = 3 ≤ kappaDeg h` and `r = 2`,
`subBlockMinDist (regularTypeIGRC C (cyclicShiftPerm 14) 3) 2 ≤ 7 < 9 ≤ griesmerBound`. -/
theorem counterexample_theorem3_repeated_linear_factor :
    let g : (ZMod 2)[X] := X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1
    let h : (ZMod 2)[X] := (X + 1) ^ 2 * (X ^ 3 + X + 1)
    let C₀ := TauCeti.cyclicCodeOfGenPoly 14 g
    g * h = X ^ 14 - 1 ∧
      ¬ AtMostOneLinearFactor h ∧
      HasIrredFactorDegGeTwo h ∧
      kappaDeg h = 3 ∧
      Module.finrank (ZMod 2) C₀ = 5 ∧
      6 ≤ (C₀ : Set (Fin 14 → ZMod 2)).hammingMinDist ∧
      subBlockMinDist (regularTypeIGRC C₀ (TauCeti.cyclicShiftPerm 14) 3) 2 ≤ 7 ∧
      9 ≤ TauCeti.griesmerBound (Fintype.card (ZMod 2)) 2
        (C₀ : Set (Fin 14 → ZMod 2)).hammingMinDist := by
  obtain ⟨hz2, hz4, hz6, hz8, hz10, _, _⟩ := zmod2_poly_zero_of_even
  let g : (ZMod 2)[X] := X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1
  let p₃ : (ZMod 2)[X] := X ^ 3 + X + 1
  let h : (ZMod 2)[X] := (X + 1) ^ 2 * p₃
  let C₀ := TauCeti.cyclicCodeOfGenPoly 14 g
  have hgh : g * h = X ^ 14 - 1 := sub_eq_zero.mp (by
    dsimp only [g, h, p₃]; ring_nf; simp [hz2, hz4, hz6, hz8, hz10])
  have hp₃_deg : p₃.natDegree = 3 := by dsimp only [p₃]; compute_degree!
  have hp₃_irr : Irreducible p₃ := by
    refine irreducible_of_dvd_X_pow_sub_one_prime (N := 7) (by decide)
      ⟨(X + 1) * (X ^ 3 + X ^ 2 + 1), sub_eq_zero.mp (by dsimp only [p₃]; ring_nf; simp [hz2, hz4])⟩
      ?_ (by omega) ?_
    · dsimp only [p₃]; rw [eval_add, eval_add, eval_pow, eval_X, eval_one]
      exact (show (1 ^ 3 + 1 + 1 : ZMod 2) = 1 from rfl) ▸ one_ne_zero
    · intro d hd1 hd3; rw [ZMod.card 2]; rw [hp₃_deg] at hd3; interval_cases d <;> decide
  have hX1_mon : (X + 1 : (ZMod 2)[X]).Monic := by rw [← C_1]; exact monic_X_add_C 1
  have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_add_C 1
  have hnlin : ¬ AtMostOneLinearFactor h := by
    rw [atMostOneLinearFactor_iff]; push Not
    exact ⟨X + 1, X + 1, hX1_mon, hX1_mon, hX1_deg, hX1_deg,
      ⟨(X + 1) * p₃, by dsimp only [h]; ring⟩,
      ⟨(X + 1) * p₃, by dsimp only [h]; ring⟩, fun _ ↦ ⟨p₃, rfl⟩⟩
  have hirr : HasIrredFactorDegGeTwo h :=
    hasIrredFactorDegGeTwo_iff.mpr ⟨p₃, hp₃_irr, dvd_mul_left p₃ _, by omega⟩
  have hkap : kappaDeg h = 3 := by
    obtain ⟨q, hq_irr, hqh, _, hq_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr
    apply le_antisymm ((kappaDeg_le_of_dvd hp₃_irr (dvd_mul_left p₃ _) (by omega)).trans_eq hp₃_deg)
    have hndvd_sq : ¬ (q ∣ (X + 1) ^ 2) := fun hd ↦ by
      have := natDegree_le_of_dvd (hq_irr.prime.dvd_of_dvd_pow hd) hX1_mon.ne_zero; omega
    rcases hp₃_irr.dvd_iff.mp ((hq_irr.prime.dvd_or_dvd hqh).resolve_left hndvd_sq) with hu | hassoc
    · exact absurd hu hq_irr.not_isUnit
    · rw [← hq_eq, ← hp₃_deg]; exact natDegree_le_of_dvd hassoc.dvd hq_irr.ne_zero
  have hh_deg : h.natDegree = 5 := by
    dsimp only [h]; rw [natDegree_mul (pow_ne_zero 2 hX1_mon.ne_zero) hp₃_irr.ne_zero,
      natDegree_pow, hX1_deg, hp₃_deg]
  have hfin : Module.finrank (ZMod 2) C₀ = 5 := (finrank_cyclicCode_mul hgh).1.trans hh_deg
  have hg_deg : g.natDegree = 9 := by dsimp only [g]; compute_degree!
  have hg_mon : g.Monic := by
    dsimp only [g]; rw [Monic, leadingCoeff, hg_deg]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hgLow : ∀ i : Fin 9, g.coeff i.1 =
      if i.1 ∈ ([0, 1, 3, 4, 5, 6] : List ℕ) then 1 else 0 := by
    intro i; fin_cases i <;> simp [g, coeff_X_pow, coeff_X, coeff_one]
  have hd6 : 6 ≤ (C₀ : Set (Fin 14 → ZMod 2)).hammingMinDist :=
    le_hammingMinDist_of_checkPolySteps (m := 9) (n := 14) (d := 6) (by decide) (by decide)
      hg_mon hg_deg ⟨h, hgh.symm⟩ hgLow (by decide)
  have hgb9 : 9 ≤ TauCeti.griesmerBound (Fintype.card (ZMod 2)) 2
      (C₀ : Set (Fin 14 → ZMod 2)).hammingMinDist := by
    rw [ZMod.card 2]
    exact le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])
      (TauCeti.griesmerBound_mono_right hd6 2 2)
  let cp : (ZMod 2)[X] := 1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12
  let c : Fin 14 → ZMod 2 := TauCeti.polyToCodeword 14 cp
  have hnd : cp.natDegree ≤ 12 := by dsimp only [cp]; compute_degree!
  have hc_mem : c ∈ C₀ := TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hnd (by decide))))
    ⟨p₃, sub_eq_zero.mp (by dsimp only [cp, g, p₃]; ring_nf; simp [hz2])⟩
  have hc_val : ∀ i : Fin 14, c i = if i.1 % 2 = 0 then 1 else 0 := by
    intro i; fin_cases i <;> simp [c, cp, TauCeti.polyToCodeword_apply, coeff_X_pow, coeff_one]
  have hc0 : c ≠ 0 := fun h0 ↦ by have := congrFun h0 0; rw [hc_val] at this; simp at this
  have hsbd : subBlockMinDist (regularTypeIGRC C₀ (TauCeti.cyclicShiftPerm 14) 3) 2 ≤ 7 :=
    (subBlockMinDist_cyclic_le_countP (m := 3) hc_mem hc0 (fun k ↦ decide (k % 2 = 0))
      (fun i ↦ by rw [hc_val]; by_cases hk : i.1 % 2 = 0 <;> simp [hk])
      [0, 2] (by decide) (by decide) rfl (by decide)).trans (by decide)
  exact ⟨hgh, hnlin, hirr, hkap, hfin, hd6, hsbd, hgb9⟩

/-- Binary `[15, 4, 8]_2` cyclic Simplex code and `[15, 11, 3]_2` cyclic Hamming code sub-block
distance hierarchy:
* `g = X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1` and `h = X ^ 4 + X ^ 3 + 1`
  satisfy `g * h = X ^ 15 - 1`, `AtMostOneLinearFactor h`, `HasIrredFactorDegGeTwo h`,
  `kappaDeg h = 4`, and generate a `[(15, 4), 4]_2` Type-I regular GRC with exact SBDH
  `(8, 12, 14, 15)`.
* Conversely, `C₁ = cyclicCodeOfGenPoly 15 h` has `finrank = 11`, `hammingMinDist = 3`, and
  `kappaDeg g = 2`; for `m = 6 > kappaDeg g`, `subBlockMinDist (regularTypeIGRC C₁ π 6) 2 = 3`,
  strictly below `griesmerBound 2 2 3 = 5`. -/
theorem example3_simplex_and_hamming_sbdh :
    let g : (ZMod 2)[X] := X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1
    let h : (ZMod 2)[X] := X ^ 4 + X ^ 3 + 1
    let C₀ := TauCeti.cyclicCodeOfGenPoly 15 g
    let G := regularTypeIGRC C₀ (TauCeti.cyclicShiftPerm 15) 4
    let C₁ := TauCeti.cyclicCodeOfGenPoly 15 h
    let G₁ := regularTypeIGRC C₁ (TauCeti.cyclicShiftPerm 15) 6
    g * h = X ^ 15 - 1 ∧ AtMostOneLinearFactor h ∧ HasIrredFactorDegGeTwo h ∧
      kappaDeg h = 4 ∧ Module.finrank (ZMod 2) C₀ = 4 ∧
      (C₀ : Set (Fin 15 → ZMod 2)).hammingMinDist = 8 ∧
      subBlockMinDist G 1 = 8 ∧ subBlockMinDist G 2 = 12 ∧
      subBlockMinDist G 3 = 14 ∧ subBlockMinDist G 4 = 15 ∧
      Module.finrank (ZMod 2) C₁ = 11 ∧ (C₁ : Set (Fin 15 → ZMod 2)).hammingMinDist = 3 ∧
      HasIrredFactorDegGeTwo g ∧ kappaDeg g = 2 ∧
      subBlockMinDist G₁ 2 = 3 ∧ TauCeti.griesmerBound 2 2 3 = 5 := by
  obtain ⟨hz2, hz4, hz6, hz8, hz10, hz12, hz14⟩ := zmod2_poly_zero_of_even
  let g : (ZMod 2)[X] := X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1
  let h : (ZMod 2)[X] := X ^ 4 + X ^ 3 + 1
  let C₀ := TauCeti.cyclicCodeOfGenPoly 15 g
  let G := regularTypeIGRC C₀ (TauCeti.cyclicShiftPerm 15) 4
  let C₁ := TauCeti.cyclicCodeOfGenPoly 15 h
  let G₁ := regularTypeIGRC C₁ (TauCeti.cyclicShiftPerm 15) 6
  have hgh : g * h = X ^ 15 - 1 := sub_eq_zero.mp (by dsimp only [g, h]; ring_nf; simp [hz2])
  have hh_deg : h.natDegree = 4 := by dsimp only [h]; compute_degree!
  have hg_deg : g.natDegree = 11 := by dsimp only [g]; compute_degree!
  have hh_irr : Irreducible h := by
    have hev1 : h.eval 1 ≠ 0 := by
      dsimp only [h]; rw [eval_add, eval_add, eval_pow, eval_pow, eval_X, eval_one]
      exact (show (1 ^ 4 + 1 ^ 3 + 1 : ZMod 2) = 1 from rfl) ▸ one_ne_zero
    have hcop1 : IsCoprime h (X - 1) := C_1 (R := ZMod 2) ▸
      ((irreducible_X_sub_C (1 : ZMod 2)).coprime_iff_not_dvd.mpr
        (mt dvd_iff_isRoot.mp hev1)).symm
    refine irreducible_of_dvd_X_pow_sub_one (N := 15) (by decide)
      ⟨g, ((mul_comm h g).trans hgh).symm⟩ (by omega) fun d hd1 hd4 ↦ ?_
    rw [hh_deg] at hd4; rw [ZMod.card 2]; interval_cases d
    · rw [show Nat.gcd 15 (2 ^ 1 - 1) = 1 by decide, pow_one]; exact hcop1
    · rw [show Nat.gcd 15 (2 ^ 2 - 1) = 3 by decide]
      exact ⟨-X ^ 2, -X ^ 3 - X ^ 2 - 1, sub_eq_zero.mp (by dsimp only [h]; ring_nf; simp [hz2])⟩
    · rw [show Nat.gcd 15 (2 ^ 3 - 1) = 1 by decide, pow_one]; exact hcop1
  obtain ⟨hlin_h, hirr_h, hkap_h0⟩ :=
    atMostOneLinearFactor_and_kappaDeg_of_irreducible hh_irr (by omega)
  have hkap_h : kappaDeg h = 4 := hkap_h0.trans hh_deg
  have hfin_C : Module.finrank (ZMod 2) C₀ = 4 := (finrank_cyclicCode_mul hgh).1.trans hh_deg
  have hfin_C₁ : Module.finrank (ZMod 2) C₁ = 11 :=
    (finrank_cyclicCode_mul ((mul_comm h g).trans hgh)).1.trans hg_deg
  let gC : ℕ → ZMod 2 := fun m ↦ if m ∈ ([0, 3, 4, 6, 8, 9, 10, 11] : List ℕ) then 1 else 0
  have hgC : ∀ m : ℕ, g.coeff m = gC m := fun m ↦ by
    rcases lt_or_ge m 12 with hm | hm
    · interval_cases m <;> simp [g, gC, coeff_X_pow, coeff_one]
    · rw [coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hm)]
      exact (ite_eq_right_iff.mpr fun hm' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'; omega).symm
  obtain ⟨hg_mon, hc₀_mem, hc₀_ne, hc₀_supp, hc₀_wt, _⟩ :=
    genPoly_codeword_props (n := 15) (by decide) hg_deg gC hgC rfl (by decide)
  have hd_C : (C₀ : Set (Fin 15 → ZMod 2)).hammingMinDist = 8 := le_antisymm
    ((Set.hammingMinDist_le_hammingNorm C₀.zero_mem hc₀_mem hc₀_ne).trans_eq
      (hc₀_wt.trans (by decide)))
    (le_hammingMinDist_of_checkPolySteps (m := 11) (n := 15) (d := 8) (by decide) (by decide)
      hg_mon hg_deg ⟨h, hgh.symm⟩ (fun i ↦ hgC i.1) (by decide))
  have hgb_C : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → TauCeti.griesmerBound 2 r 8 ≤ subBlockMinDist G r := by
    intro r hr1 hr4
    have hb := subBlockMinDist_regularTypeIGRC_cyclic_ge hgh hlin_h hirr_h hkap_h.symm.le hr1 hr4
    rw [ZMod.card 2] at hb; change TauCeti.griesmerBound 2 r
      (C₀ : Set (Fin 15 → ZMod 2)).hammingMinDist ≤ subBlockMinDist G r at hb; rwa [hd_C] at hb
  have hdG1 : subBlockMinDist G 1 = 8 := le_antisymm
    ((subBlockMinDist_cyclic_le_countP (m := 4) hc₀_mem hc₀_ne (fun k ↦ decide (gC k ≠ 0))
      hc₀_supp [0] (by decide) (by decide) rfl (by decide)).trans (by decide))
    (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def]) (hgb_C 1 le_rfl (by decide)))
  have hdG2 : subBlockMinDist G 2 = 12 := le_antisymm
    ((subBlockMinDist_cyclic_le_countP (m := 4) hc₀_mem hc₀_ne (fun k ↦ decide (gC k ≠ 0))
      hc₀_supp [0, 1] (by decide) (by decide) rfl (by decide)).trans (by decide))
    (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])
      (hgb_C 2 (by decide) (by decide)))
  have hdG3 : subBlockMinDist G 3 = 14 := le_antisymm (by
    have hs := subBlockMinDist_le_singleton_of_emb (m := 4) (TauCeti.cyclicShiftPerm 15) id
      Function.injective_id (fun _ ↦ rfl) (C₀ := C₀) (by rw [hfin_C]; decide) (r := 3)
      (by decide) (by decide); rwa [hfin_C] at hs)
    (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])
      (hgb_C 3 (by decide) (by decide)))
  have hdG4 : subBlockMinDist G 4 = 15 := le_antisymm (by
    have hs := subBlockMinDist_le_singleton_of_emb (m := 4) (TauCeti.cyclicShiftPerm 15) id
      Function.injective_id (fun _ ↦ rfl) (C₀ := C₀) (by rw [hfin_C]; decide) (r := 4)
      (by decide) (by decide); rwa [hfin_C] at hs)
    (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])
      (hgb_C 4 (by decide) (by decide)))
  let p₂ : (ZMod 2)[X] := X ^ 2 + X + 1
  have hp₂_deg : p₂.natDegree = 2 := by dsimp only [p₂]; compute_degree!
  have hp₂_irr : Irreducible p₂ := by
    refine irreducible_of_dvd_X_pow_sub_one_prime (N := 3) (by decide)
      ⟨X + 1, sub_eq_zero.mp (by dsimp only [p₂]; ring_nf; simp [hz2])⟩ ?_ (by omega) ?_
    · dsimp only [p₂]; rw [eval_add, eval_add, eval_pow, eval_X, eval_one]
      exact (show (1 ^ 2 + 1 + 1 : ZMod 2) = 1 from rfl) ▸ one_ne_zero
    · intro d hd1 hd2; rw [ZMod.card 2]; rw [hp₂_deg] at hd2; interval_cases d; decide
  have hp₂_dvd_g : p₂ ∣ g := ⟨(X + 1) * (X ^ 4 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1),
    sub_eq_zero.mp (by dsimp only [g, p₂]; ring_nf; simp [hz2, hz4, hz6, hz8, hz10, hz12, hz14])⟩
  have hirr_g := hasIrredFactorDegGeTwo_iff.mpr ⟨p₂, hp₂_irr, hp₂_dvd_g, by omega⟩
  have hkap_g : kappaDeg g = 2 := by
    obtain ⟨q, _, _, hq2, hq_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr_g
    exact le_antisymm ((kappaDeg_le_of_dvd hp₂_irr hp₂_dvd_g (by omega)).trans_eq hp₂_deg)
      (hq_eq ▸ hq2)
  let hC : ℕ → ZMod 2 := fun m ↦ if m ∈ ([0, 3, 4] : List ℕ) then 1 else 0
  have hhC : ∀ m : ℕ, h.coeff m = hC m := fun m ↦ by
    rcases lt_or_ge m 5 with hm | hm
    · interval_cases m <;> simp [h, hC, coeff_X_pow, coeff_one]
    · rw [coeff_eq_zero_of_natDegree_lt (hh_deg ▸ hm)]
      exact (ite_eq_right_iff.mpr fun hm' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'; omega).symm
  obtain ⟨hh_mon, ch_mem, ch_ne, _, ch_wt, _⟩ :=
    genPoly_codeword_props (n := 15) (by decide) hh_deg hC hhC rfl (by decide)
  have hd_C₁ : (C₁ : Set (Fin 15 → ZMod 2)).hammingMinDist = 3 := le_antisymm
    ((Set.hammingMinDist_le_hammingNorm C₁.zero_mem ch_mem ch_ne).trans_eq
      (ch_wt.trans (by decide)))
    (le_hammingMinDist_of_checkPolySteps (m := 4) (n := 15) (d := 3) (by decide) (by decide)
      hh_mon hh_deg ⟨g, ((mul_comm h g).trans hgh).symm⟩ (fun i ↦ hhC i.1) (by decide))
  let c₅ : Fin 15 → ZMod 2 := TauCeti.polyToCodeword 15 (1 + X ^ 5 + X ^ 10)
  have hnd5 : (1 + X ^ 5 + X ^ 10 : (ZMod 2)[X]).natDegree ≤ 10 := by compute_degree!
  have hc₅_mem : c₅ ∈ C₁ := TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hnd5 (by decide))))
    ⟨(X ^ 2 + X + 1) * (X ^ 4 + X + 1),
      sub_eq_zero.mp (by dsimp only [h]; ring_nf; simp [hz2, hz4])⟩
  have hc₅_val : ∀ i : Fin 15, c₅ i = if i.1 % 5 = 0 then 1 else 0 := by
    intro i; fin_cases i <;> simp [c₅, TauCeti.polyToCodeword_apply, coeff_X_pow, coeff_one]
  have hc₅_ne : c₅ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; rw [hc₅_val] at this; simp at this
  have hC₁_ne : C₁ ≠ ⊥ := fun hb ↦ by
    have h0 : Module.finrank (ZMod 2) C₁ = 0 := Submodule.finrank_eq_zero.mpr hb; omega
  have hdG₁2 : subBlockMinDist G₁ 2 = 3 := le_antisymm
    ((subBlockMinDist_cyclic_le_countP (m := 6) hc₅_mem hc₅_ne (fun k ↦ decide (k % 5 = 0))
      (fun i ↦ by rw [hc₅_val]; by_cases h5 : i.1 % 5 = 0 <;> simp [h5])
      [0, 5] (by decide) (by decide) rfl (by decide)).trans (by decide))
    (hd_C₁ ▸ hammingMinDist_le_subBlockMinDist_regularTypeIGRC hC₁_ne _ (by decide) (by decide))
  have hgb5 : TauCeti.griesmerBound 2 2 3 = 5 := by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ]
  exact ⟨hgh, hlin_h, hirr_h, hkap_h, hfin_C, hd_C, hdG1, hdG2, hdG3, hdG4,
    hfin_C₁, hd_C₁, hirr_g, hkap_g, hdG₁2, hgb5⟩

end Papers.arxiv_2511_15207
