module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jéfferson L. R. Bastos, Danilo Caprio,
   Oyran Raizzaro, "Backward Julia sets for a class of p-adic Hénon like maps",
   arXiv:2511.20535 (v1), https://arxiv.org/abs/2511.20535. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20535.LargeParamMeasure

import Papers.arxiv_2511_20535.LargeParam
import Papers.arxiv_2511_20535.SmallParam

/-!
# Summary Corollaries, Counterexamples, and Repaired Witnesses

Boundedness/unboundedness corollaries for `backwardJuliaSet c` together with Lean 4
counterexamples and verified repairs for statement discrepancies in Bastos, Caprio, and Raizzaro
(`arXiv:2511.20535v1`), under standard Lean axioms.

## Main declarations

- **Boundedness & unboundedness**: `backwardJuliaSet_subset_closedBall_one_of_norm_le_one`,
  `isBounded_backwardJuliaSet_of_norm_le_one`,
  `not_isBounded_backwardJuliaSet_of_prime_lt_norm`.
- **Remark 3 (`(1, 1)` for `c = 1/p`)**: `remark2_three_notMem_backwardDomain`,
  `remark2_seven_counterexample`, `remark2_five_witness`, `remark2_general_bounded_repair`.
- **Theorem 3.2(a), `M_2`, and Theorem 3.2(c) proof bounds**:
  `theorem2a_forward_iterate_not_subset_backwardDomain`, `largeParamM_two_not_mapsTo_one`,
  `theorem2c_proof_T1_counterexample`, `padicPlaneHaar_largeParamT_lt_closedBall_prod`.
- **Additional proof-step witnesses**: `paramSphereSet_zero_eq_empty`,
  `smallParamA5_iterate_two_not_subset_A2`, `largeParamG_norm_fst_lt_one_witness`.

## Source correspondence & formalization notes

- `artigo_24_11_2025.tex`: Abstract, Sections 1, 3, 4, 5, and 7
  (Remark 3 lines 294–297, Theorem 3.2(a) / Lemma 5.4 lines 265 and 675, Lemma 5.6 line 750,
  Theorem 3.2(c) line 277 and proof lines 839–856 vs. `|c| > 1` summary at lines 98, 141, 953,
  Section 4 lines 341 and 375, Lemma 5.5 proof line 709).
- All counterexamples respect the standing assumption (`p` odd prime at line 209) and all
  local hypotheses of the paper.
-/

public section

namespace Papers.arxiv_2511_20535

open Filter MeasureTheory Topology

section SummaryCorollaries

variable {p : ℕ} [hp : Fact p.Prime]

/-- Whenever `‖c‖ ≤ 1`, `backwardJuliaSet c` is contained in the unit polydisc
`Metric.closedBall (0 : ℚ_[p] × ℚ_[p]) 1` ($\mathbb{Z}_p^2$). -/
theorem backwardJuliaSet_subset_closedBall_one_of_norm_le_one {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) :
    backwardJuliaSet c ⊆ Metric.closedBall (0 : ℚ_[p] × ℚ_[p]) 1 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  rcases eq_or_lt_of_le hc with hce | hcl
  · have hC0 := (mem_unitParamC0_iff c z).mp (backwardJuliaSet_subset_of_norm_eq_one hce hz)
    exact hC0.2.le
  · rcases (backwardJuliaSet_of_norm_lt_one hcl).2 hz with hR | hZ
    · have hp := (mem_paramSphereSet_iff c z).mp hR
      rw [hp.2.1, hp.2.2, max_self]
      exact hc
    · have hz' := (mem_unitSphereSet_iff c z).mp hZ
      rw [hz'.2.1, hz'.2.2, max_self]

/-- Whenever `‖c‖ ≤ 1`, `backwardJuliaSet c` is bounded. -/
theorem isBounded_backwardJuliaSet_of_norm_le_one {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) :
    Bornology.IsBounded (backwardJuliaSet c) :=
  (Metric.isBounded_closedBall (x := (0 : ℚ_[p] × ℚ_[p])) (r := 1)).subset
    (backwardJuliaSet_subset_closedBall_one_of_norm_le_one hc)

/-- Whenever `(p : ℝ) < ‖c‖`, `backwardJuliaSet c` is unbounded (since bounded subsets of
`ℚ_[p] × ℚ_[p]` have finite `padicPlaneHaar p` measure). -/
theorem not_isBounded_backwardJuliaSet_of_prime_lt_norm {c : ℚ_[p]} (hc : (p : ℝ) < ‖c‖) :
    ¬ Bornology.IsBounded (backwardJuliaSet c) := by
  intro hbdd
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : ℚ_[p] × ℚ_[p])
  have hsub : backwardJuliaSet c ⊆
      Metric.closedBall (0 : ℚ_[p]) r ×ˢ Metric.closedBall (0 : ℚ_[p]) r := by
    intro z hz
    have hmem := hr hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hmem
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2⟩
  have hfin_ball : padicHaar p (Metric.closedBall (0 : ℚ_[p]) r) < ⊤ :=
    (isCompact_closedBall (0 : ℚ_[p]) r).measure_lt_top
  have hfin_prod :
      padicPlaneHaar p
        (Metric.closedBall (0 : ℚ_[p]) r ×ˢ Metric.closedBall (0 : ℚ_[p]) r) < ⊤ := by
    rw [padicPlaneHaar_prod]
    exact ENNReal.mul_lt_top hfin_ball hfin_ball
  have hle : padicPlaneHaar p (backwardJuliaSet c) ≤
      padicPlaneHaar p (Metric.closedBall (0 : ℚ_[p]) r ×ˢ Metric.closedBall (0 : ℚ_[p]) r) :=
    measure_mono hsub
  rw [padicPlaneHaar_backwardJuliaSet_eq_top hc] at hle
  exact not_lt_of_ge hle hfin_prod

end SummaryCorollaries

section RemarkTwoThreeAndSeven

/-- Concrete prime witness `Fact (Nat.Prime 5)` scoped to `Papers.arxiv_2511_20535`. -/
scoped instance instFactPrimeFive : Fact (5 : ℕ).Prime := ⟨by decide⟩

/-- Concrete prime witness `Fact (Nat.Prime 7)` scoped to `Papers.arxiv_2511_20535`. -/
scoped instance instFactPrimeSeven : Fact (7 : ℕ).Prime := ⟨by decide⟩

private lemma mem_backwardDomain_of_large_ST {p : ℕ} [Fact p.Prime] {c : ℚ_[p]} (hc : 1 < ‖c‖)
    {w : ℚ_[p] × ℚ_[p]}
    (hw : (‖w.1‖ < ‖c‖ ∧ ‖c‖ < ‖w.2‖) ∨ (‖c‖ < ‖w.1‖ ∧ 0 < ‖w.2‖ ∧ ‖w.2‖ ≤ 1)) :
    w ∈ backwardDomain c := by
  have hc0 := zero_lt_one.trans hc
  let S : Set (ℚ_[p] × ℚ_[p]) := {u | ‖u.1‖ < ‖c‖ ∧ ‖c‖ < ‖u.2‖}
  let T : Set (ℚ_[p] × ℚ_[p]) := {u | ‖c‖ < ‖u.1‖ ∧ 0 < ‖u.2‖ ∧ ‖u.2‖ ≤ 1}
  have hST : ∀ u ∈ S ∪ T, backwardStep c u ∈ S ∪ T := by
    rintro u (⟨hux, hcu⟩ | ⟨hcu, hu0, hu1⟩)
    · have hnd := norm_backwardStep_snd_of_lt_norm hux
      exact Or.inr ⟨by simpa using hcu, hnd ▸ div_pos hc0 (hc0.trans hcu),
        hnd ▸ (div_le_one (hc0.trans hcu)).mpr hcu.le⟩
    · exact Or.inl ⟨by simpa using hu1.trans_lt hc, by
        rw [norm_backwardStep_snd_of_norm_lt hcu, lt_div_iff₀ hu0]
        exact (mul_le_of_le_one_right hc0.le hu1).trans_lt hcu⟩
  rw [mem_backwardDomain_iff]; intro n
  have hn : (backwardStep c)^[n] w ∈ S ∪ T := by
    induction n with
    | zero => exact hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact hST _ ih
  rcases hn with ⟨_, hcu⟩ | ⟨_, hu0, _⟩ <;> [exact norm_pos_iff.mp (hc0.trans hcu);
    exact norm_pos_iff.mp hu0]

private lemma mem_largeParamF_of_norms {p : ℕ} [Fact p.Prime] {c : ℚ_[p]} (hc : 1 < ‖c‖)
    {w : ℚ_[p] × ℚ_[p]} (hxc : ‖w.1‖ < ‖c‖) (hy0 : 0 < ‖w.2‖) (hy1 : ‖w.2‖ < 1) :
    w ∈ largeParamF c := by
  have hc0 := zero_lt_one.trans hc
  have hwQ : backwardStep c w ∈ backwardDomain c :=
    mem_backwardDomain_of_large_ST hc (Or.inl ⟨by simpa using hy1.trans hc, by
      rw [norm_backwardStep_snd_of_lt_norm hxc, lt_div_iff₀ hy0]
      exact mul_lt_of_lt_one_right hc0 hy1⟩)
  exact ⟨(backwardStep_mem_backwardDomain_iff (norm_pos_iff.mp hy0)).mp hwQ, hxc, hy1⟩

/-- Disproof of the `c = 1/p`, `(1, 1)` claim in Remark 3 at odd prime `p = 3`: the 5th backward
iterate hits `(2, 0)`, so `(1, 1) ∉ backwardDomain (3⁻¹)`, `∉ largeParamC (3⁻¹)`, and
`∉ backwardJuliaSet (3⁻¹)`. -/
theorem remark2_three_notMem_backwardDomain :
    let c : ℚ_[3] := (3 : ℚ_[3])⁻¹
    let z : ℚ_[3] × ℚ_[3] := ((1 : ℚ_[3]), (1 : ℚ_[3]))
    1 < ‖c‖ ∧ (backwardStep c)^[5] z = ((2 : ℚ_[3]), (0 : ℚ_[3])) ∧
      z ∉ backwardDomain c ∧ z ∉ largeParamC c ∧ z ∉ backwardJuliaSet c := by
  intro c z
  have h1 : backwardStep c z = (1, 2 / 3) := by
    simp only [backwardStep_apply, c, z, Prod.ext_iff, true_and]; norm_num
  have h2 : (backwardStep c)^[2] z = (2 / 3, 1) := by
    change backwardStep c (backwardStep c z) = (2 / 3, 1)
    rw [h1]; simp only [backwardStep_apply, c, Prod.ext_iff, true_and]; norm_num
  have h3 : (backwardStep c)^[3] z = (1, 1 / 3) := by
    change backwardStep c ((backwardStep c)^[2] z) = (1, 1 / 3)
    rw [h2]; simp only [backwardStep_apply, c, Prod.ext_iff, true_and]; norm_num
  have h4 : (backwardStep c)^[4] z = (1 / 3, 2) := by
    change backwardStep c ((backwardStep c)^[3] z) = (1 / 3, 2)
    rw [h3]; simp only [backwardStep_apply, c, Prod.ext_iff, true_and]; norm_num
  have h5 : (backwardStep c)^[5] z = (2, 0) := by
    change backwardStep c ((backwardStep c)^[4] z) = (2, 0)
    rw [h4]; simp only [backwardStep_apply, c, Prod.ext_iff, true_and]; norm_num
  have hnotQ : z ∉ backwardDomain c := by
    intro hQ
    have hnd := (mem_backwardDomain_iff c z).mp hQ 5
    rw [h5] at hnd
    exact hnd rfl
  have hnotC : z ∉ largeParamC c := by
    intro hC
    rcases (mem_largeParamC_iff c z).mp hC with ⟨i, hCi | hDi⟩
    · rcases i with _ | k
      · exact hnotQ ((mem_largeParamC0_iff c z).mp (by simpa [largeParamCSeq_zero] using hCi)).1
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact hnotQ ((mem_largeParamCSeq_two_mul_add_one_iff c m z).mp
            (by rwa [show m + m + 1 = 2 * m + 1 by omega] at hCi)).1
        · exact hnotQ ((mem_largeParamCSeq_two_mul_add_two_iff c m z).mp
            (by rwa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hCi)).1
    · rcases i with _ | k
      · exact hnotQ ((mem_largeParamDSeq_two_iff c z).mp hDi).1
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact hnotQ ((mem_largeParamDSeq_two_mul_add_three_iff c m z).mp
            (by rwa [show m + m + 1 + 2 = 2 * m + 3 by omega] at hDi)).1
        · exact hnotQ ((mem_largeParamDSeq_two_mul_add_four_iff c m z).mp
            (by rwa [show 2 * m + 1 + 1 + 2 = 2 * m + 4 by omega] at hDi)).1
  have h3_norm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
  have hnc : 1 < ‖c‖ := by simp only [c, norm_inv, h3_norm]; norm_num
  exact ⟨hnc, h5, hnotQ, hnotC, fun hK ↦ hnotQ (backwardJuliaSet_subset_backwardDomain c hK)⟩

private noncomputable def padicSevenSeq : ℕ → ℚ_[7]
  | 0 => 1
  | 1 => 1
  | n + 2 => (padicSevenSeq n - (7 : ℚ_[7])⁻¹) / padicSevenSeq (n + 1)

private lemma padicSeven_iterate (n : ℕ) :
    (backwardStep (7 : ℚ_[7])⁻¹)^[n] ((1 : ℚ_[7]), (1 : ℚ_[7])) =
      (padicSevenSeq n, padicSevenSeq (n + 1)) := by
  induction n with
  | zero => simp [padicSevenSeq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, backwardStep_apply]
    rfl

private def approx7 (w : ℚ_[7]) (v : ℤ) (a : ℤ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ (7 : ℤ) ∣ a ∧ ‖(7 : ℚ_[7]) ^ (-v) * w - (a : ℚ_[7])‖ ≤ (7 : ℝ) ^ (-(k : ℤ))

private lemma norm_intCast_eq_one_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : ‖(a : ℚ_[p])‖ = 1 := by
  have hnd : ¬ p ∣ a.natAbs := fun hd ↦ ha (Int.natCast_dvd.mpr hd)
  have hcop : Nat.Coprime p a.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hnd
  have hnat : ‖((a.natAbs : ℕ) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  rcases Int.natAbs_eq a with hpos | hneg
  · calc ‖(a : ℚ_[p])‖ = ‖((a.natAbs : ℕ) : ℚ_[p])‖ := by
          conv_lhs => rw [hpos]
          rw [Int.cast_natCast]
      _ = 1 := hnat
  · calc ‖(a : ℚ_[p])‖ = ‖-((a.natAbs : ℕ) : ℚ_[p])‖ := by
          conv_lhs => rw [hneg]
          rw [Int.cast_neg, Int.cast_natCast]
      _ = ‖((a.natAbs : ℕ) : ℚ_[p])‖ := norm_neg _
      _ = 1 := hnat

private lemma approx7_norm {w : ℚ_[7]} {v a : ℤ} {k : ℕ} (hw : approx7 w v a k) :
    ‖w‖ = (7 : ℝ) ^ (-v) ∧ w ≠ 0 := by
  rcases hw with ⟨hk, ha, hle⟩
  have ha1 : ‖(a : ℚ_[7])‖ = 1 := norm_intCast_eq_one_of_not_dvd ha
  have hlt : ‖(7 : ℚ_[7]) ^ (-v) * w - (a : ℚ_[7])‖ < ‖(a : ℚ_[7])‖ := by
    rw [ha1]
    exact hle.trans_lt (by
      rw [← zpow_zero (7 : ℝ)]
      exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  have hmul : ‖(7 : ℚ_[7]) ^ (-v) * w‖ = 1 := by
    have hsplit : (7 : ℚ_[7]) ^ (-v) * w =
        (a : ℚ_[7]) + ((7 : ℚ_[7]) ^ (-v) * w - (a : ℚ_[7])) := by ring
    rw [hsplit, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, ha1]
  have h7_norm : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 7))
  have hpow_norm : ‖(7 : ℚ_[7]) ^ (-v)‖ = (7 : ℝ) ^ v := by
    rw [norm_zpow, h7_norm, inv_zpow, ← zpow_neg, neg_neg]
  rw [norm_mul, hpow_norm] at hmul
  have hw_norm : ‖w‖ = (7 : ℝ) ^ (-v) := by
    have h7pos : (0 : ℝ) < (7 : ℝ) ^ v := zpow_pos (by norm_num) _
    calc ‖w‖ = ((7 : ℝ) ^ v)⁻¹ * ((7 : ℝ) ^ v * ‖w‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ h7pos.ne', one_mul]
      _ = ((7 : ℝ) ^ v)⁻¹ * 1 := by rw [hmul]
      _ = (7 : ℝ) ^ (-v) := by rw [mul_one, zpow_neg]
  exact ⟨hw_norm, norm_pos_iff.mp (by rw [hw_norm]; exact zpow_pos (by norm_num) _)⟩

private def chain7 : List (ℤ × ℤ × ℕ) :=
  [ (0, 1, 5), (0, 1, 5), (-1, 6, 5), (0, 1, 5), (-1, 5, 5), (0, 6724, 5), (-1, 11208, 5),
    (0, 9078, 5), (0, 1024, 4), (-1, 1354, 4), (0, 688, 4), (-1, 1534, 4), (0, 468, 4),
    (0, 117, 3), (-1, 242, 3), (0, 250, 3), (-1, 156, 3), (0, 31, 3), (-1, 5, 3), (0, 249, 3),
    (-1, 197, 3), (0, 223, 3), (1, 3, 1) ]

private def chainAt7 (n : ℕ) : ℤ × ℤ × ℕ := chain7.getD n (0, 0, 0)

private def validStep7 (t0 t1 t2 : ℤ × ℤ × ℕ) : Bool :=
  let (vx, ax, kx) := t0
  let (vy, ay, ky) := t1
  let (vz, az, kz) := t2
  if vx == 0 then
    decide (1 ≤ kz ∧ kz ≤ ky ∧ ¬ (7 : ℤ) ∣ az ∧
      kz ≤ kx + 1 ∧ vz = -1 - vy ∧ ((7 : ℤ) ^ kz) ∣ (az * ay - (7 * ax - 1)))
  else if vx == -1 then
    let b := ax - 1
    if b % 7 != 0 then
      decide (1 ≤ kz ∧ kz ≤ ky ∧ ¬ (7 : ℤ) ∣ az ∧
        1 ≤ kx ∧ kz ≤ kx ∧ vz = -1 - vy ∧ ((7 : ℤ) ^ kz) ∣ (az * ay - b))
    else if (b / 7) % 7 != 0 then
      decide (1 ≤ kz ∧ kz ≤ ky ∧ ¬ (7 : ℤ) ∣ az ∧
        2 ≤ kx ∧ kz ≤ kx - 1 ∧ vz = -vy ∧ ((7 : ℤ) ^ kz) ∣ (az * ay - b / 7))
    else
      decide (1 ≤ kz ∧ kz ≤ ky ∧ ¬ (7 : ℤ) ∣ az ∧
        (ax - 1) % 49 == 0 ∧ ((ax - 1) / 49) % 7 != 0 ∧
        3 ≤ kx ∧ kz ≤ kx - 2 ∧ vz = 1 - vy ∧ ((7 : ℤ) ^ kz) ∣ (az * ay - (ax - 1) / 49))
  else false

private lemma chainAt7_valid :
    ∀ i ∈ Finset.range 21,
      validStep7 (chainAt7 i) (chainAt7 (i + 1)) (chainAt7 (i + 2)) = true := by
  decide

private lemma approx7_step_div {x y : ℚ_[7]} {vy ay : ℤ} {ky : ℕ}
    {d : ℕ} {b : ℤ} {knum : ℕ} {vz az : ℤ} {kz : ℕ}
    (hy : approx7 y vy ay ky) (hkz : 1 ≤ kz) (hkzy : kz ≤ ky) (hknum : kz ≤ knum)
    (haz : ¬ (7 : ℤ) ∣ az) (hvz : vz = (d : ℤ) - 1 - vy)
    (hdvd : ((7 : ℤ) ^ kz) ∣ (az * ay - b))
    (hnum : ∃ en : ℚ_[7], ‖en‖ ≤ (7 : ℝ) ^ (-(knum : ℤ)) ∧
      x - (7 : ℚ_[7])⁻¹ = (7 : ℚ_[7]) ^ ((d : ℤ) - 1) * ((b : ℚ_[7]) + en)) :
    approx7 ((x - (7 : ℚ_[7])⁻¹) / y) vz az kz := by
  obtain ⟨en, hen, hxe⟩ := hnum
  have h7ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
  have h17 : (1 : ℝ) ≤ 7 := by norm_num
  have h7_norm : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 7))
  let ey : ℚ_[7] := (7 : ℚ_[7]) ^ (-vy) * y - (ay : ℚ_[7])
  have hey_norm : ‖ey‖ ≤ (7 : ℝ) ^ (-(ky : ℤ)) := hy.2.2
  let yu : ℚ_[7] := (ay : ℚ_[7]) + ey
  have hy_eq : y = (7 : ℚ_[7]) ^ vy * yu := by
    have h1 : (7 : ℚ_[7]) ^ (-vy) * y = yu := by dsimp [yu, ey]; ring
    calc y = (7 : ℚ_[7]) ^ vy * ((7 : ℚ_[7]) ^ (-vy) * y) := by
          rw [← mul_assoc, ← zpow_add₀ h7ne, add_neg_cancel, zpow_zero, one_mul]
      _ = (7 : ℚ_[7]) ^ vy * yu := by rw [h1]
  have hyu_norm : ‖yu‖ = 1 := by
    have ha1 : ‖(ay : ℚ_[7])‖ = 1 := norm_intCast_eq_one_of_not_dvd hy.2.1
    have hlt : ‖ey‖ < ‖(ay : ℚ_[7])‖ := by
      rw [ha1]
      exact hey_norm.trans_lt (by
        rw [← zpow_zero (7 : ℝ)]
        exact zpow_lt_zpow_right₀ (by norm_num) (by have := hy.1; omega))
    simpa [yu] using (Padic.add_eq_max_of_ne hlt.ne').trans (by rw [max_eq_left hlt.le, ha1])
  have hyu_ne : yu ≠ 0 := norm_pos_iff.mp (by rw [hyu_norm]; exact zero_lt_one)
  have hdiv_eq : (7 : ℚ_[7]) ^ (-vz) * ((x - (7 : ℚ_[7])⁻¹) / y) - (az : ℚ_[7]) =
      (((b - az * ay : ℤ) : ℚ_[7]) + en - (az : ℚ_[7]) * ey) / yu := by
    have hpow : (7 : ℚ_[7]) ^ (-vz) * ((7 : ℚ_[7]) ^ ((d : ℤ) - 1) / (7 : ℚ_[7]) ^ vy) = 1 := by
      rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ h7ne, ← zpow_add₀ h7ne,
        show -vz + (((d : ℤ) - 1) + -vy) = 0 by omega, zpow_zero]
    rw [hxe, hy_eq, mul_div_mul_comm, ← mul_assoc, hpow, one_mul]
    field_simp [hyu_ne]
    dsimp [yu]; push_cast; ring
  refine ⟨hkz, haz, ?_⟩
  rw [hdiv_eq, norm_div, hyu_norm, div_one, sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · obtain ⟨q, hq⟩ := hdvd
      have hq' : (b - az * ay : ℤ) = (7 ^ kz : ℤ) * (-q) := by linarith
      rw [hq']
      push_cast
      rw [norm_mul, norm_pow, h7_norm]
      have hpow_nonneg : (0 : ℝ) ≤ ((7 : ℝ)⁻¹) ^ kz := pow_nonneg (by norm_num) kz
      calc ((7 : ℝ)⁻¹) ^ kz * ‖(-q : ℚ_[7])‖
          ≤ ((7 : ℝ)⁻¹) ^ kz * 1 := mul_le_mul_of_nonneg_left
            (Padic.norm_int_le_one (-q)) hpow_nonneg
        _ = (7 : ℝ) ^ (-(kz : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    · exact hen.trans (zpow_le_zpow_right₀ h17 (by omega))
  · rw [norm_neg, norm_mul]
    calc ‖(az : ℚ_[7])‖ * ‖ey‖ ≤ 1 * (7 : ℝ) ^ (-(ky : ℤ)) :=
          mul_le_mul (Padic.norm_int_le_one az) hey_norm (norm_nonneg _) zero_le_one
      _ ≤ (7 : ℝ) ^ (-(kz : ℤ)) := by
          rw [one_mul]; exact zpow_le_zpow_right₀ h17 (by omega)

private lemma approx7_step {x y : ℚ_[7]} {t0 t1 t2 : ℤ × ℤ × ℕ}
    (hx : approx7 x t0.1 t0.2.1 t0.2.2) (hy : approx7 y t1.1 t1.2.1 t1.2.2)
    (hvalid : validStep7 t0 t1 t2 = true) :
    approx7 ((x - (7 : ℚ_[7])⁻¹) / y) t2.1 t2.2.1 t2.2.2 := by
  rcases t0 with ⟨vx, ax, kx⟩
  rcases t1 with ⟨vy, ay, ky⟩
  rcases t2 with ⟨vz, az, kz⟩
  have h7ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
  have h7_norm : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 7))
  rw [validStep7] at hvalid
  dsimp only at hvalid
  split_ifs at hvalid with hv0 hv1 hm7 hm49
  · have hv0' : vx = 0 := beq_iff_eq.mp hv0
    subst hv0'
    simp only [decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hkz, hkzy, haz, hkzx, hvz, hdvd⟩
    refine approx7_step_div (d := 0) hy hkz hkzy hkzx haz (by simpa using hvz) hdvd ?_
    refine ⟨(7 : ℚ_[7]) * (x - (ax : ℚ_[7])), ?_, ?_⟩
    · have hnorm : ‖x - (ax : ℚ_[7])‖ ≤ (7 : ℝ) ^ (-(kx : ℤ)) := by simpa using hx.2.2
      rw [norm_mul, h7_norm]
      calc (7 : ℝ)⁻¹ * ‖x - (ax : ℚ_[7])‖
          ≤ (7 : ℝ)⁻¹ * (7 : ℝ) ^ (-(kx : ℤ)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (7 : ℝ) ^ (-((kx + 1 : ℕ) : ℤ)) := by
            rw [show -((kx + 1 : ℕ) : ℤ) = -1 + -(kx : ℤ) by omega,
              zpow_add₀ (by norm_num), zpow_neg_one]
    · simp only [Nat.cast_zero, zero_sub, zpow_neg_one]
      push_cast; field_simp [h7ne]; ring
  · have hv1' : vx = -1 := beq_iff_eq.mp hv1
    subst hv1'
    let ex : ℚ_[7] := (7 : ℚ_[7]) ^ (1 : ℤ) * x - (ax : ℚ_[7])
    have hex_norm : ‖ex‖ ≤ (7 : ℝ) ^ (-(kx : ℤ)) := by simpa [ex] using hx.2.2
    have hxeq : x - (7 : ℚ_[7])⁻¹ = (7 : ℚ_[7])⁻¹ * (((ax - 1 : ℤ) : ℚ_[7]) + ex) := by
      dsimp [ex]; rw [zpow_one]; push_cast; field_simp [h7ne]; ring
    simp only [decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hkz, hkzy, haz, _, hkzx, hvz, hdvd⟩
    refine approx7_step_div (d := 0) hy hkz hkzy hkzx haz (by simpa using hvz) hdvd ?_
    exact ⟨ex, hex_norm, by simpa using hxeq⟩
  · have hv1' : vx = -1 := beq_iff_eq.mp hv1
    subst hv1'
    let ex : ℚ_[7] := (7 : ℚ_[7]) ^ (1 : ℤ) * x - (ax : ℚ_[7])
    have hex_norm : ‖ex‖ ≤ (7 : ℝ) ^ (-(kx : ℤ)) := by simpa [ex] using hx.2.2
    have hxeq : x - (7 : ℚ_[7])⁻¹ = (7 : ℚ_[7])⁻¹ * (((ax - 1 : ℤ) : ℚ_[7]) + ex) := by
      dsimp [ex]; rw [zpow_one]; push_cast; field_simp [h7ne]; ring
    have hm7' : (ax - 1) % 7 = 0 := by simpa using hm7
    simp only [decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hkz, hkzy, haz, hkx2, hkzx, hvz, hdvd⟩
    refine approx7_step_div (d := 1) hy hkz hkzy (by omega : kz ≤ kx - 1) haz
      (by simpa using hvz) hdvd ?_
    refine ⟨(7 : ℚ_[7])⁻¹ * ex, ?_, ?_⟩
    · rw [norm_mul, norm_inv, h7_norm, inv_inv]
      calc (7 : ℝ) * ‖ex‖ ≤ (7 : ℝ) * (7 : ℝ) ^ (-(kx : ℤ)) :=
            mul_le_mul_of_nonneg_left hex_norm (by norm_num)
        _ = (7 : ℝ) ^ (-((kx - 1 : ℕ) : ℤ)) := by
            rw [show -((kx - 1 : ℕ) : ℤ) = 1 + -(kx : ℤ) by omega,
              zpow_add₀ (by norm_num), zpow_one]
    · have hax : ax - 1 = 7 * ((ax - 1) / 7) := by omega
      calc x - (7 : ℚ_[7])⁻¹ = (7 : ℚ_[7])⁻¹ * (((ax - 1 : ℤ) : ℚ_[7]) + ex) := hxeq
        _ = (7 : ℚ_[7]) ^ ((1 : ℕ) - 1 : ℤ) * ((((ax - 1) / 7 : ℤ) : ℚ_[7]) +
              (7 : ℚ_[7])⁻¹ * ex) := by
            conv_lhs => rw [hax]
            push_cast
            simp only [zpow_zero, one_mul]
            field_simp [h7ne]
  · have hv1' : vx = -1 := beq_iff_eq.mp hv1
    subst hv1'
    let ex : ℚ_[7] := (7 : ℚ_[7]) ^ (1 : ℤ) * x - (ax : ℚ_[7])
    have hex_norm : ‖ex‖ ≤ (7 : ℝ) ^ (-(kx : ℤ)) := by simpa [ex] using hx.2.2
    have hxeq : x - (7 : ℚ_[7])⁻¹ = (7 : ℚ_[7])⁻¹ * (((ax - 1 : ℤ) : ℚ_[7]) + ex) := by
      dsimp [ex]; rw [zpow_one]; push_cast; field_simp [h7ne]; ring
    simp only [decide_eq_true_eq, beq_iff_eq] at hvalid
    rcases hvalid with ⟨hkz, hkzy, haz, hm49_0, _, hkx3, hkzx, hvz, hdvd⟩
    refine approx7_step_div (d := 2) hy hkz hkzy (by omega : kz ≤ kx - 2) haz
      (by simpa using hvz) hdvd ?_
    refine ⟨(7 : ℚ_[7]) ^ (-2 : ℤ) * ex, ?_, ?_⟩
    · rw [norm_mul, norm_zpow, h7_norm, inv_zpow, ← zpow_neg, neg_neg]
      calc (7 : ℝ) ^ (2 : ℤ) * ‖ex‖ ≤ (7 : ℝ) ^ (2 : ℤ) * (7 : ℝ) ^ (-(kx : ℤ)) :=
            mul_le_mul_of_nonneg_left hex_norm (by positivity)
        _ = (7 : ℝ) ^ (-((kx - 2 : ℕ) : ℤ)) := by
            rw [show -((kx - 2 : ℕ) : ℤ) = 2 + -(kx : ℤ) by omega, zpow_add₀ (by norm_num)]
    · have hax : ax - 1 = 49 * ((ax - 1) / 49) := by omega
      calc x - (7 : ℚ_[7])⁻¹ = (7 : ℚ_[7])⁻¹ * (((ax - 1 : ℤ) : ℚ_[7]) + ex) := hxeq
        _ = (7 : ℚ_[7]) ^ ((2 : ℕ) - 1 : ℤ) * ((((ax - 1) / 49 : ℤ) : ℚ_[7]) +
              (7 : ℚ_[7]) ^ (-2 : ℤ) * ex) := by
            conv_lhs => rw [hax]
            push_cast
            rw [show (49 : ℚ_[7]) = (7 : ℚ_[7]) ^ (2 : ℕ) by norm_num, zpow_one,
              show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
            field_simp [h7ne]

private lemma padicSevenSeq_approx (n : ℕ) (hn : n ≤ 22) :
    approx7 (padicSevenSeq n) (chainAt7 n).1 (chainAt7 n).2.1 (chainAt7 n).2.2 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases n with _ | _ | k
  · simp only [approx7, padicSevenSeq, chainAt7, chain7, List.getD_cons_zero, neg_zero, zpow_zero,
      one_mul, Int.cast_one, sub_self, norm_zero]
    refine ⟨by decide, by decide, by positivity⟩
  · simp only [approx7, padicSevenSeq, chainAt7, chain7, List.getD_cons_succ, List.getD_cons_zero,
      neg_zero, zpow_zero, one_mul, Int.cast_one, sub_self, norm_zero]
    refine ⟨by decide, by decide, by positivity⟩
  · rw [padicSevenSeq]
    exact approx7_step (ih k (by omega) (by omega)) (ih (k + 1) (by omega) (by omega))
      (chainAt7_valid k (Finset.mem_range.mpr (by omega)))

/-- Disproof of the `c = 1/p`, `(1, 1)` claim in Remark 3 at odd prime `p = 7`:
`(1, 1) ∈ largeParamC0 (7⁻¹) ⊂ largeParamC (7⁻¹)`, yet step `21` lands in `largeParamF (7⁻¹)`,
step `22` has norm `7 ^ 2 > 7`, `(1, 1) ∉ backwardJuliaSet (7⁻¹)`, and the backward orbit norms
tend to infinity. -/
theorem remark2_seven_counterexample :
    let c : ℚ_[7] := (7 : ℚ_[7])⁻¹
    let z : ℚ_[7] × ℚ_[7] := ((1 : ℚ_[7]), (1 : ℚ_[7]))
    1 < ‖c‖ ∧ z ∈ largeParamC0 c ∧ z ∈ largeParamC c ∧
      (backwardStep c)^[21] z ∈ largeParamF c ∧
      (7 : ℝ) < ‖(backwardStep c)^[22] z‖ ∧
      ‖(backwardStep c)^[22] z‖ = (7 : ℝ) ^ 2 ∧
      z ∉ backwardJuliaSet c ∧
      Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  intro c z
  have h7_norm : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 7))
  have hnc : ‖c‖ = (7 : ℝ) := by simp only [c, norm_inv, h7_norm, inv_inv]
  have hc1 : 1 < ‖c‖ := by rw [hnc]; norm_num
  have h21 : (backwardStep c)^[21] z = (padicSevenSeq 21, padicSevenSeq 22) :=
    padicSeven_iterate 21
  have ha21 : approx7 (padicSevenSeq 21) 0 223 3 := by
    simpa [chainAt7, chain7] using padicSevenSeq_approx 21 (by omega)
  have ha22 : approx7 (padicSevenSeq 22) 1 3 1 := by
    simpa [chainAt7, chain7] using padicSevenSeq_approx 22 (by omega)
  have hn21 := approx7_norm ha21
  have hn22 := approx7_norm ha22
  have hF21 : (backwardStep c)^[21] z ∈ largeParamF c := by
    rw [h21]
    exact mem_largeParamF_of_norms hc1 (by rw [hn21.1, hnc]; norm_num)
      (by rw [hn22.1]; norm_num) (by rw [hn22.1]; norm_num)
  have hy_ne : ∀ j ≤ 21, ((backwardStep c)^[j] z).2 ≠ 0 := fun j hj ↦ by
    rw [padicSeven_iterate j]
    exact (approx7_norm (padicSevenSeq_approx (j + 1) (by omega))).2
  have hbackQ : ∀ k ≤ 21, (backwardStep c)^[21 - k] z ∈ backwardDomain c := fun k hk ↦ by
    induction k with
    | zero => simpa using hF21.1
    | succ k ih =>
      have hsub : 21 - k = (21 - (k + 1)) + 1 := by omega
      have hQ1 : backwardStep c ((backwardStep c)^[21 - (k + 1)] z) ∈ backwardDomain c := by
        have := ih (by omega)
        rwa [hsub, Function.iterate_succ_apply'] at this
      exact (backwardStep_mem_backwardDomain_iff (hy_ne _ (by omega))).mp hQ1
  have hzQ : z ∈ backwardDomain c := by simpa using hbackQ 21 le_rfl
  have hzC0 : z ∈ largeParamC0 c :=
    (mem_largeParamC0_iff c z).mpr ⟨hzQ, Or.inl ⟨by simp [z, hnc], Or.inl (by simp [z])⟩⟩
  have hzC : z ∈ largeParamC c :=
    (mem_largeParamC_iff c z).mpr ⟨0, Or.inl (by simpa [largeParamCSeq_zero] using hzC0)⟩
  have h22_norm : ‖(backwardStep c)^[22] z‖ = (7 : ℝ) ^ 2 := by
    have h22_def : (backwardStep c)^[22] z = backwardStep c ((backwardStep c)^[21] z) := rfl
    rw [h22_def, Prod.norm_def, backwardStep_fst,
      norm_backwardStep_snd_of_lt_norm (by rw [h21, hn21.1, hnc]; norm_num),
      h21, hn22.1, hnc]
    norm_num
  have htend : Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 22]
    change Tendsto (fun n ↦ ‖(backwardStep c)^[n] (backwardStep c ((backwardStep c)^[21] z))‖)
      atTop atTop
    exact tendsto_norm_largeParamG hc1 (largeParamF_mapsTo_largeParamG hc1 hF21)
  exact ⟨hc1, hzC0, hzC, hF21, by rw [h22_norm]; norm_num, h22_norm,
    notMem_backwardJuliaSet_of_tendsto_norm_atTop htend, htend⟩

end RemarkTwoThreeAndSeven

section RemarkTwoRepairs

private lemma five_adic_ball_step4 :
    let c : ℚ_[5] := (5 : ℚ_[5])⁻¹
    let B : Set (ℚ_[5] × ℚ_[5]) :=
      {w | ‖(5 : ℚ_[5]) * w.1 - 4‖ ≤ (5 : ℝ)⁻¹ ∧ ‖w.2 - 1‖ ≤ (5 : ℝ)⁻¹}
    ∀ w ∈ B, (∀ k : ℕ, ‖((backwardStep c)^[k] w).1‖ ≤ 5 ∧ ‖((backwardStep c)^[k] w).2‖ ≤ 5 ∧
      ((backwardStep c)^[k] w).2 ≠ 0) ∧ (backwardStep c)^[4] w ∈ B := by
  intro c B
  have h5_norm : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := Padic.norm_p
  have h5_ne : (5 : ℚ_[5]) ≠ 0 := by norm_num
  have hiter2 : ∀ u : ℚ_[5] × ℚ_[5], (backwardStep c)^[2] u = backwardStep c (backwardStep c u) :=
    fun _ ↦ rfl
  have hiter3 : ∀ u : ℚ_[5] × ℚ_[5],
      (backwardStep c)^[3] u = backwardStep c ((backwardStep c)^[2] u) := fun _ ↦ rfl
  have hiter4 : ∀ u : ℚ_[5] × ℚ_[5],
      (backwardStep c)^[4] u = backwardStep c ((backwardStep c)^[3] u) := fun _ ↦ rfl
  have hnorm_unit : ∀ (a : ℤ) {e : ℚ_[5]}, ¬ (5 : ℤ) ∣ a → ‖e‖ ≤ (5 : ℝ)⁻¹ →
      ‖(a : ℚ_[5]) + e‖ = 1 := fun a e ha he ↦ by
    have ha1 : ‖(a : ℚ_[5])‖ = 1 := norm_intCast_eq_one_of_not_dvd ha
    have hlt : ‖e‖ < ‖(a : ℚ_[5])‖ := he.trans_lt (by rw [ha1]; norm_num)
    rw [Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, ha1]
  have hstep4 : ∀ w ∈ B,
      (‖w.1‖ = 5 ∧ ‖w.2‖ = 1 ∧ w.2 ≠ 0) ∧
      (‖(backwardStep c w).1‖ = 1 ∧ ‖(backwardStep c w).2‖ = 5 ∧ (backwardStep c w).2 ≠ 0) ∧
      (‖((backwardStep c)^[2] w).1‖ = 5 ∧ ‖((backwardStep c)^[2] w).2‖ = 1 ∧
        ((backwardStep c)^[2] w).2 ≠ 0) ∧
      (‖((backwardStep c)^[3] w).1‖ = 1 ∧ ‖((backwardStep c)^[3] w).2‖ = 5 ∧
        ((backwardStep c)^[3] w).2 ≠ 0) ∧
      (backwardStep c)^[4] w ∈ B := by
    rintro ⟨x, y⟩ ⟨hu, hv⟩
    let u : ℚ_[5] := (5 : ℚ_[5]) * x - 4
    let v : ℚ_[5] := y - 1
    have hx_eq : x = (4 + u) / 5 := by dsimp [u]; field_simp [h5_ne]; ring
    have hy_eq : y = 1 + v := by dsimp [v]; ring
    have hx_norm : ‖x‖ = 5 := by
      have h5x : ‖(5 : ℚ_[5]) * x‖ = 1 := by simpa [u] using hnorm_unit 4 (by decide) hu
      rw [norm_mul, h5_norm] at h5x
      calc ‖x‖ = 5 * ((5 : ℝ)⁻¹ * ‖x‖) := by ring
        _ = 5 * 1 := by rw [h5x]
        _ = 5 := by norm_num
    have hy_norm : ‖y‖ = 1 := by simpa [hy_eq] using hnorm_unit 1 (by decide) hv
    have hy_ne : y ≠ 0 := norm_pos_iff.mp (by rw [hy_norm]; exact zero_lt_one)
    have h1_eq : (backwardStep c (x, y)).2 = (3 + u) / (5 * y) := by
      simp only [backwardStep_snd, c]; rw [hx_eq]; field_simp [h5_ne, hy_ne]; ring
    have h3u_norm : ‖3 + u‖ = 1 := hnorm_unit 3 (by decide) hu
    have hy1_norm : ‖(backwardStep c (x, y)).2‖ = 5 := by
      rw [h1_eq, norm_div, h3u_norm, norm_mul, h5_norm, hy_norm, mul_one]; norm_num
    have hy1_ne : (backwardStep c (x, y)).2 ≠ 0 :=
      norm_pos_iff.mp (by rw [hy1_norm]; norm_num)
    let y1 := (backwardStep c (x, y)).2
    have hy2_sub3 : (backwardStep c (backwardStep c (x, y))).2 - 3 =
        (-5 + 9 * v + 5 * v ^ 2 - 3 * u) / (3 + u) := by
      simp only [backwardStep_apply, c]
      have hy1' : (x - (5 : ℚ_[5])⁻¹) / y = (3 + u) / (5 * y) := by simpa [c] using h1_eq
      have h3u_ne : (3 + u : ℚ_[5]) ≠ 0 := norm_pos_iff.mp (by rw [h3u_norm]; exact zero_lt_one)
      rw [hy1', hy_eq]
      field_simp [h5_ne, hy_ne, h3u_ne]; ring
    have hw_norm : ‖(backwardStep c (backwardStep c (x, y))).2 - 3‖ ≤ (5 : ℝ)⁻¹ := by
      rw [hy2_sub3, norm_div, h3u_norm, div_one, sub_eq_add_neg]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
        · refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
          · rw [norm_neg, h5_norm]
          · rw [norm_mul]
            exact (mul_le_mul (Padic.norm_int_le_one 9) hv (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])
        · rw [norm_mul, norm_pow, h5_norm]
          calc (5 : ℝ)⁻¹ * ‖v‖ ^ 2 ≤ (5 : ℝ)⁻¹ * 1 ^ 2 := by
                gcongr; exact hv.trans (by norm_num)
            _ = (5 : ℝ)⁻¹ := by ring
      · rw [norm_neg, norm_mul]
        exact (mul_le_mul (Padic.norm_int_le_one 3) hu (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
    let w := (backwardStep c (backwardStep c (x, y))).2 - 3
    have hy2_norm : ‖((backwardStep c)^[2] (x, y)).2‖ = 1 := by
      rw [hiter2]
      have hsplit : (backwardStep c (backwardStep c (x, y))).2 = 3 + w := by dsimp [w]; ring
      rw [hsplit]
      exact hnorm_unit 3 (by decide) hw_norm
    have hy2_ne : ((backwardStep c)^[2] (x, y)).2 ≠ 0 :=
      norm_pos_iff.mp (by rw [hy2_norm]; exact zero_lt_one)
    have h3_eq : (backwardStep c ((backwardStep c)^[2] (x, y))).2 =
        (2 + u - v) / (5 * (1 + v) * (3 + w)) := by
      have h2f : ((backwardStep c)^[2] (x, y)).1 = y1 := by rw [hiter2, backwardStep_fst]
      have h2s : ((backwardStep c)^[2] (x, y)).2 = 3 + w := by rw [hiter2]; dsimp [w]; ring
      have hy1_def : y1 = (3 + u) / (5 * (1 + v)) := by
        calc y1 = (backwardStep c (x, y)).2 := rfl
          _ = (3 + u) / (5 * y) := h1_eq
          _ = (3 + u) / (5 * (1 + v)) := by rw [hy_eq]
      have h1v_ne : (1 + v : ℚ_[5]) ≠ 0 := by simpa [hy_eq] using hy_ne
      have h3u_ne : (3 + u : ℚ_[5]) ≠ 0 := norm_pos_iff.mp (by rw [h3u_norm]; exact zero_lt_one)
      have hy2_sub : w = (-5 + 9 * v + 5 * v ^ 2 - 3 * u) / (3 + u) := hy2_sub3
      rw [backwardStep_snd, h2f, h2s, hy1_def, hy2_sub]
      simp only [c]
      field_simp [h5_ne, h1v_ne, h3u_ne]
      ring
    have h5y3_sub4 : 5 * (backwardStep c ((backwardStep c)^[2] (x, y))).2 - 4 =
        (-10 + u - 13 * v - 4 * w - 4 * v * w) / ((1 + v) * (3 + w)) := by
      have h1v_ne : (1 + v : ℚ_[5]) ≠ 0 := by simpa [hy_eq] using hy_ne
      have h3w_ne : (3 + w : ℚ_[5]) ≠ 0 := by
        intro h0
        have h1 : ‖(3 : ℚ_[5]) + w‖ = 1 := by
          simpa only [Int.cast_ofNat] using hnorm_unit 3 (by decide) hw_norm
        rw [h0, norm_zero] at h1; norm_num at h1
      rw [h3_eq]
      field_simp [h5_ne, h1v_ne, h3w_ne]; ring
    have ht_norm : ‖5 * (backwardStep c ((backwardStep c)^[2] (x, y))).2 - 4‖ ≤ (5 : ℝ)⁻¹ := by
      have h1v_norm : ‖(1 : ℚ_[5]) + v‖ = 1 := by simpa [hy_eq] using hy_norm
      have h3w_norm : ‖(3 : ℚ_[5]) + w‖ = 1 := by
        simpa only [Int.cast_ofNat] using hnorm_unit 3 (by decide) hw_norm
      have hden : ‖((1 : ℚ_[5]) + v) * (3 + w)‖ = 1 := by
        rw [norm_mul, h1v_norm, h3w_norm, one_mul]
      rw [h5y3_sub4, norm_div, hden, div_one]
      have h10 : ‖(-10 : ℚ_[5])‖ ≤ (5 : ℝ)⁻¹ := by
        rw [norm_neg, show (10 : ℚ_[5]) = 5 * 2 by norm_num, norm_mul, h5_norm]
        exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one 2)
      have h13v : ‖(13 : ℚ_[5]) * v‖ ≤ (5 : ℝ)⁻¹ := by
        rw [norm_mul]
        exact (mul_le_mul (Padic.norm_int_le_one 13) hv (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      have h4w : ‖(4 : ℚ_[5]) * w‖ ≤ (5 : ℝ)⁻¹ := by
        rw [norm_mul]
        exact (mul_le_mul (Padic.norm_int_le_one 4) hw_norm (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      have h4vw : ‖(4 : ℚ_[5]) * v * w‖ ≤ (5 : ℝ)⁻¹ := by
        rw [mul_assoc, norm_mul, norm_mul]
        have hvw : ‖v‖ * ‖w‖ ≤ (5 : ℝ)⁻¹ :=
          (mul_le_mul (hv.trans (by norm_num)) hw_norm (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
        exact (mul_le_mul (Padic.norm_int_le_one 4) hvw (by positivity) zero_le_one).trans
          (by rw [one_mul])
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by rw [norm_neg]; exact h4vw))
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by rw [norm_neg]; exact h4w))
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by rw [norm_neg]; exact h13v))
      exact (Padic.nonarchimedean _ _).trans (max_le h10 hu)
    let t := 5 * (backwardStep c ((backwardStep c)^[2] (x, y))).2 - 4
    have h5y3_norm : ‖5 * ((backwardStep c)^[3] (x, y)).2‖ = 1 := by
      rw [hiter3]
      simpa [t] using hnorm_unit 4 (by decide) ht_norm
    have hy3_norm : ‖((backwardStep c)^[3] (x, y)).2‖ = 5 := by
      rw [norm_mul, h5_norm] at h5y3_norm
      calc ‖((backwardStep c)^[3] (x, y)).2‖ =
            5 * ((5 : ℝ)⁻¹ * ‖((backwardStep c)^[3] (x, y)).2‖) := by ring
        _ = 5 * 1 := by rw [h5y3_norm]
        _ = 5 := by norm_num
    have hy3_ne : ((backwardStep c)^[3] (x, y)).2 ≠ 0 :=
      norm_pos_iff.mp (by rw [hy3_norm]; norm_num)
    have h4x : ‖5 * ((backwardStep c)^[4] (x, y)).1 - 4‖ ≤ (5 : ℝ)⁻¹ := by
      rw [hiter4, backwardStep_fst, hiter3]
      exact ht_norm
    have h4y_eq : ((backwardStep c)^[4] (x, y)).2 - 1 = (10 + 5 * w - t) / (4 + t) := by
      have h3f : ((backwardStep c)^[3] (x, y)).1 = 3 + w := by
        rw [hiter3, backwardStep_fst, hiter2]; dsimp [w]; ring
      have h3s : 5 * ((backwardStep c)^[3] (x, y)).2 = 4 + t := by
        rw [hiter3]; dsimp [t]; ring
      have h5y3_ne : ((backwardStep c)^[3] (x, y)).2 ≠ 0 := hy3_ne
      have hstep4 : ((backwardStep c)^[4] (x, y)).2 - 1 =
          ((3 + w) - (5 : ℚ_[5])⁻¹) / ((backwardStep c)^[3] (x, y)).2 - 1 := by
        rw [hiter4, backwardStep_snd, h3f]
      have h4t : 4 + t = 5 * ((backwardStep c)^[3] (x, y)).2 := h3s.symm
      rw [hstep4, h4t]
      field_simp [h5_ne, h5y3_ne]
      linear_combination -h3s
    have h4y : ‖((backwardStep c)^[4] (x, y)).2 - 1‖ ≤ (5 : ℝ)⁻¹ := by
      have hden : ‖(4 + t : ℚ_[5])‖ = 1 := hnorm_unit 4 (by decide) ht_norm
      rw [h4y_eq, norm_div, hden, div_one, sub_eq_add_neg]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by rw [norm_neg]; exact ht_norm))
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [show (10 : ℚ_[5]) = 5 * 2 by norm_num, norm_mul, h5_norm]
        exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one 2)
      · rw [norm_mul, h5_norm]
        exact mul_le_of_le_one_right (by positivity) (hw_norm.trans (by norm_num))
    refine ⟨⟨hx_norm, hy_norm, hy_ne⟩, ⟨hy_norm, hy1_norm, hy1_ne⟩, ?_, ?_, ⟨h4x, h4y⟩⟩
    · exact ⟨by rw [hiter2, backwardStep_fst]; exact hy1_norm, hy2_norm, hy2_ne⟩
    · exact ⟨by rw [hiter3, backwardStep_fst]; exact hy2_norm, hy3_norm, hy3_ne⟩
  intro w hw
  have hiter4_mul : ∀ q : ℕ, (backwardStep c)^[4 * q] w ∈ B := fun q ↦ by
    induction q with
    | zero => simpa using hw
    | succ q ih =>
      rw [show 4 * (q + 1) = 4 + 4 * q by omega, Function.iterate_add_apply]
      exact (hstep4 _ ih).2.2.2.2
  refine ⟨fun k ↦ ?_, hstep4 w hw |>.2.2.2.2⟩
  obtain ⟨q, r, hr, hkr⟩ : ∃ q r : ℕ, r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Nat.mod_lt k (by decide), (Nat.div_add_mod k 4).symm⟩
  rw [hkr, add_comm, Function.iterate_add_apply]
  have hq := hstep4 _ (hiter4_mul q)
  interval_cases r
  · simp only [Function.iterate_zero_apply]; exact ⟨hq.1.1.le, by linarith [hq.1.2], hq.1.2.2⟩
  · simp only [Function.iterate_one]; exact ⟨by linarith [hq.2.1.1], hq.2.1.2.1.le, hq.2.1.2.2⟩
  · exact ⟨hq.2.2.1.1.le, by linarith [hq.2.2.1.2.1], hq.2.2.1.2.2⟩
  · exact ⟨by linarith [hq.2.2.2.1.1], hq.2.2.2.1.2.1.le, hq.2.2.2.1.2.2⟩

/-- Positive verification of the `c = 1/p`, `(1, 1)` claim in Remark 3 at odd prime `p = 5`:
`(1, 1) ∈ largeParamC0 (5⁻¹) ∩ backwardJuliaSet (5⁻¹)` and every backward iterate has norm `≤ 5`. -/
theorem remark2_five_witness :
    let c : ℚ_[5] := (5 : ℚ_[5])⁻¹
    let z : ℚ_[5] × ℚ_[5] := ((1 : ℚ_[5]), (1 : ℚ_[5]))
    1 < ‖c‖ ∧ z ∈ largeParamC0 c ∩ backwardJuliaSet c ∧
      ∀ n : ℕ, ‖(backwardStep c)^[n] z‖ ≤ 5 := by
  intro c z
  have h1 : backwardStep c z = (1, 4 / 5) := by
    simp only [backwardStep_apply, c, z, Prod.ext_iff, true_and]; norm_num
  have h2 : (backwardStep c)^[2] z = (4 / 5, 1) := by
    change backwardStep c (backwardStep c z) = (4 / 5, 1)
    rw [h1]; simp only [backwardStep_apply, c, Prod.ext_iff, true_and]; norm_num
  have h2B : (backwardStep c)^[2] z ∈
      {w : ℚ_[5] × ℚ_[5] |
        ‖(5 : ℚ_[5]) * w.1 - 4‖ ≤ (5 : ℝ)⁻¹ ∧ ‖w.2 - 1‖ ≤ (5 : ℝ)⁻¹} := by
    rw [h2]
    refine ⟨?_, by norm_num⟩
    rw [show (5 : ℚ_[5]) * (4 / 5) - 4 = 0 by norm_num, norm_zero]
    positivity
  have hball := (five_adic_ball_step4 _ h2B).1
  have hbound : ∀ n : ℕ, ‖(backwardStep c)^[n] z‖ ≤ 5 := fun n ↦ by
    rcases n with _ | _ | k
    · simp only [Function.iterate_zero_apply, Prod.norm_def, z]; norm_num
    · rw [Function.iterate_one, h1, Prod.norm_def, norm_one, norm_div]
      have h4 : ‖(4 : ℚ_[5])‖ = 1 :=
        (Padic.norm_natCast_eq_one_iff (p := 5)).mpr (by decide)
      have h5 : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := Padic.norm_p
      rw [h4, h5]
      norm_num
    · rw [show k + 1 + 1 = k + 2 by omega, Function.iterate_add_apply, Prod.norm_def]
      exact max_le (hball k).1 (hball k).2.1
  have hzQ : z ∈ backwardDomain c := by
    rw [mem_backwardDomain_iff]; intro n; rcases n with _ | _ | k
    · simp [z]
    · rw [Function.iterate_one, h1]; norm_num
    · rw [show k + 1 + 1 = k + 2 by omega, Function.iterate_add_apply]; exact (hball k).2.2
  have hnc : ‖c‖ = (5 : ℝ) := by
    have h5 : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := Padic.norm_p
    rw [norm_inv, h5, inv_inv]
  have hzC0 : z ∈ largeParamC0 c :=
    (mem_largeParamC0_iff c z).mpr ⟨hzQ, Or.inl ⟨by simp [z, hnc], Or.inl (by simp [z])⟩⟩
  have hzK : z ∈ backwardJuliaSet c := by
    rw [mem_backwardJuliaSet_iff_range]
    refine ⟨hzQ, (Metric.isBounded_closedBall (x := (0 : ℚ_[5] × ℚ_[5])) (r := 5)).subset ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound n
  exact ⟨by rw [hnc]; norm_num, ⟨hzC0, hzK⟩, hbound⟩

/-- Universal boundedness witness in `largeParamC0 c ∩ backwardJuliaSet c` for every prime `p`
and every `c : ℚ_[p]` with `1 < ‖c‖`: the `3`-cycle basepoint `(-1, -1)`. -/
theorem remark2_general_bounded_repair {p : ℕ} [Fact p.Prime] {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈ largeParamC0 c ∩ backwardJuliaSet c ∧
      ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈ largeParamC c ∩ backwardJuliaSet c := by
  have hc_ne : c ≠ -1 := fun h ↦ by rw [h, norm_neg, norm_one] at hc; exact lt_irrefl 1 hc
  have hK : ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈ backwardJuliaSet c := neg_one_mem_backwardJuliaSet hc_ne
  have hC0 : ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈ largeParamC0 c :=
    (mem_largeParamC0_iff c _).mpr ⟨hK.1, Or.inl ⟨by simpa using hc, Or.inl (by simp)⟩⟩
  have hC : ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈ largeParamC c :=
    (mem_largeParamC_iff c _).mpr ⟨0, Or.inl (by simpa [largeParamCSeq_zero] using hC0)⟩
  exact ⟨⟨hC0, hK⟩, ⟨hC, hK⟩⟩

end RemarkTwoRepairs

section TheoremTwoAndProofErrata

variable {p : ℕ} [hp : Fact p.Prime]

/-- Disproof of the unguarded inclusion `⋃ n, f^[n](J_0) ⊂ K⁻` whenever `(p : ℝ) < ‖c‖`:
`(0, p⁻¹) ∈ largeParamJ0 c`, yet `henonLikeMap c (0, p⁻¹) = (c, 0)` lies outside
`backwardDomain c` and `backwardJuliaSet c`. -/
theorem theorem2a_forward_iterate_not_subset_backwardDomain {c : ℚ_[p]} (hc : (p : ℝ) < ‖c‖) :
    let w : ℚ_[p] × ℚ_[p] := (0, (p : ℚ_[p])⁻¹)
    w ∈ largeParamJ0 c ∧ henonLikeMap c w = (c, 0) ∧
      henonLikeMap c w ∉ backwardDomain c ∧ henonLikeMap c w ∉ backwardJuliaSet c := by
  intro w
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hc1 : 1 < ‖c‖ := hp1.trans hc
  have hpinv_norm : ‖(p : ℚ_[p])⁻¹‖ = (p : ℝ) := by simp
  have hQ : w ∈ backwardDomain c := by
    let S : Set (ℚ_[p] × ℚ_[p]) := {u | ‖u.1‖ < ‖c‖ ∧ 1 < ‖u.2‖ ∧ ‖u.2‖ < ‖c‖}
    have hS : Set.MapsTo (backwardStep c) S S := by
      rintro ⟨x, y⟩ ⟨hx, hy1, hyc⟩
      have hxc : ‖x - c‖ = ‖c‖ := by
        rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hx.ne), norm_neg,
          max_eq_right hx.le]
      exact ⟨hyc,
        by
          simp only [backwardStep_snd, norm_div, hxc]
          exact (one_lt_div (zero_lt_one.trans hy1)).mpr hyc,
        by
          simp only [backwardStep_snd, norm_div, hxc]
          exact div_lt_self (zero_lt_one.trans hc1) hy1⟩
    rw [mem_backwardDomain_iff]; intro n
    have hn := hS.iterate n (⟨by simpa [w] using zero_lt_one.trans hc1,
      by simpa [w, hpinv_norm] using hp1,
      by simpa [w, hpinv_norm] using hc⟩ : w ∈ S)
    exact norm_pos_iff.mp (zero_lt_one.trans hn.2.1)
  have hwJ0 : w ∈ largeParamJ0 c :=
    (mem_largeParamJ0_iff c w).mpr ⟨hQ, by simpa [w] using zero_lt_one.trans hc1,
      by simpa [w, hpinv_norm] using hp1,
      by simpa [w, hpinv_norm] using hc⟩
  have hfw : henonLikeMap c w = (c, 0) := by simp [henonLikeMap_apply, w]
  have hnotQ : henonLikeMap c w ∉ backwardDomain c := fun hQ' ↦
    ((mem_backwardDomain_iff c (henonLikeMap c w)).mp hQ' 0) (by simp [hfw])
  exact ⟨hwJ0, hfw, hnotQ, fun hK ↦ hnotQ (backwardJuliaSet_subset_backwardDomain c hK)⟩

/-- Disproof of `f⁻¹(M_2) ⊂ M_1` for every prime `p` and every `c` with `1 < ‖c‖`:
`(c^2, c^2) ∈ largeParamM c 2`, while `backwardStep c (c^2, c^2) = (c^2, 1 - c⁻¹)` lies in
`largeParamH c \ largeParamM c 1`. -/
theorem largeParamM_two_not_mapsTo_one {c : ℚ_[p]} (hc : 1 < ‖c‖) :
    let z : ℚ_[p] × ℚ_[p] := (c ^ 2, c ^ 2)
    z ∈ largeParamM c 2 ∧ backwardStep c z = (c ^ 2, 1 - c⁻¹) ∧
      backwardStep c z ∈ largeParamH c ∧ backwardStep c z ∉ largeParamM c 1 := by
  intro z
  have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  have hc1_norm : ‖(1 : ℚ_[p]) - c⁻¹‖ = 1 := by
    have hlt : ‖c⁻¹‖ < ‖(1 : ℚ_[p])‖ := by rw [norm_inv, norm_one]; exact inv_lt_one_of_one_lt₀ hc
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hlt.ne'), norm_neg,
      max_eq_left hlt.le, norm_one]
  have hbs : backwardStep c z = (c ^ 2, 1 - c⁻¹) := by
    simp only [backwardStep_apply, z, Prod.ext_iff, true_and]; field_simp [hc0]
  have hQ_next : backwardStep c z ∈ backwardDomain c :=
    mem_backwardDomain_of_large_ST hc (Or.inr <| by
      rw [hbs]
      exact ⟨by rw [norm_pow]; exact lt_self_pow₀ hc (by decide),
        by rw [hc1_norm]; exact zero_lt_one, by rw [hc1_norm]⟩)
  have hzQ : z ∈ backwardDomain c :=
    (backwardStep_mem_backwardDomain_iff (by simpa [z] using pow_ne_zero 2 hc0)).mp hQ_next
  have hzM2 : z ∈ largeParamM c 2 := by
    rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, mem_largeParamM_two_mul_add_two_iff]
    simp only [mul_zero, zero_add, paperFib_one, paperFib_two, show paperFib 3 = 3 by decide,
      pow_one, z]
    refine ⟨hzQ, by rw [norm_pow]; exact lt_self_pow₀ hc (by decide),
      by rw [norm_pow]; exact pow_le_pow_right₀ hc.le (by decide), ?_⟩
    rw [Real.rpow_inv_lt_iff_of_pos (by positivity) (norm_nonneg _) (by norm_num),
      Real.rpow_natCast, norm_pow]
    calc ‖c‖ * ‖c‖ ^ 2 = ‖c‖ ^ 3 := by ring
      _ < (‖c‖ ^ 2) ^ 2 := by rw [← pow_mul]; exact pow_lt_pow_right₀ hc (by decide)
  have hH : backwardStep c z ∈ largeParamH c := by
    rw [hbs, mem_largeParamH_iff]
    exact ⟨hbs ▸ hQ_next, by rw [norm_pow]; exact lt_self_pow₀ hc (by decide), by rw [hc1_norm]⟩
  have hnotM1 : backwardStep c z ∉ largeParamM c 1 := fun hM1 ↦ by
    rw [hbs, mem_largeParamM_one_iff] at hM1
    linarith [hM1.2.2.1, hc1_norm]
  exact ⟨hzM2, hbs, hH, hnotM1⟩

/-- Disproof of `f⁻¹(T_1) ⊂ T_0` when `‖c‖ = p^2` (`k = 2`): `(c, p⁻¹) ∈ largeParamT p 2 1`,
yet `‖(c, p⁻¹).1‖ = ‖c‖` (not `> ‖c‖`) and `backwardStep c (c, p⁻¹) = (p⁻¹, 0)` lies outside
`largeParamT p 2 0 ∪ backwardDomain c`. -/
theorem theorem2c_proof_T1_counterexample {c : ℚ_[p]} (hc : ‖c‖ = (p : ℝ) ^ 2) :
    let z : ℚ_[p] × ℚ_[p] := (c, (p : ℚ_[p])⁻¹)
    z ∈ largeParamT p 2 1 ∧ ‖z.1‖ = ‖c‖ ∧
      backwardStep c z = ((p : ℚ_[p])⁻¹, 0) ∧
      backwardStep c z ∉ largeParamT p 2 0 ∧
      backwardStep c z ∉ backwardDomain c ∧ z ∉ backwardJuliaSet c := by
  intro z
  have hzT1 : z ∈ largeParamT p 2 1 := by
    rw [mem_largeParamT_iff]
    simp [z, hc, paperFib_one, paperFib_two]
  have hbs : backwardStep c z = ((p : ℚ_[p])⁻¹, 0) := by simp [backwardStep_apply, z]
  have hnotT0 : backwardStep c z ∉ largeParamT p 2 0 := by
    intro h0
    rw [hbs, mem_largeParamT_iff] at h0
    have hpos : (0 : ℝ) < (p : ℝ) ^ ((2 - 1) * paperFib 0) :=
      pow_pos (mod_cast hp.out.pos) _
    rw [norm_zero] at h0
    linarith [h0.2]
  have hnotQ' : backwardStep c z ∉ backwardDomain c := fun hQ ↦
    ((mem_backwardDomain_iff c (backwardStep c z)).mp hQ 0) (by simp [hbs])
  have hnotQ : z ∉ backwardDomain c := fun hQ ↦
    hnotQ' (backwardStep_mem_backwardDomain hQ)
  exact ⟨hzT1, rfl, hbs, hnotT0, hnotQ',
    fun hK ↦ hnotQ (backwardJuliaSet_subset_backwardDomain c hK)⟩

/-- Strict inequality showing that the exact product Haar measure of `largeParamT p k n` is
strictly smaller than `padicHaar p (B̄(0, p^{(k-1)F_{n+1}})) * padicHaar p (B̄(0, p^{(k-1)F_n}))`
and `ENNReal.ofReal (p ^ ((k - 1) * paperFib (n + 2)))` for every prime `p`, `k ≥ 2`,
and `n : ℕ`. -/
theorem padicPlaneHaar_largeParamT_lt_closedBall_prod {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    padicPlaneHaar p (largeParamT p k n) <
      padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ ((k - 1) * paperFib (n + 1)))) *
        padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ ((k - 1) * paperFib n))) ∧
      padicPlaneHaar p (largeParamT p k n) <
        ENNReal.ofReal ((p : ℝ) ^ ((k - 1) * paperFib (n + 2))) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
  have hexp2 : 2 ≤ (k - 1) * paperFib (n + 2) := by
    have hfib2 : 2 ≤ paperFib (n + 2) := by
      simpa only [paperFib_two] using paperFib_mono (by omega : 2 ≤ n + 2)
    have hk1 : 1 ≤ k - 1 := by omega
    calc 2 = 1 * 2 := by decide
      _ ≤ (k - 1) * paperFib (n + 2) := Nat.mul_le_mul hk1 hfib2
  have hlt_real : ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ ((k - 1) * paperFib (n + 2) - 2) <
      (p : ℝ) ^ ((k - 1) * paperFib (n + 2)) := by
    have hsq : ((p : ℝ) - 1) ^ 2 < (p : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hp1_pos.le (by decide)
    calc ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ ((k - 1) * paperFib (n + 2) - 2)
        < (p : ℝ) ^ 2 * (p : ℝ) ^ ((k - 1) * paperFib (n + 2) - 2) :=
          mul_lt_mul_of_pos_right hsq (pow_pos hp_pos _)
      _ = (p : ℝ) ^ ((k - 1) * paperFib (n + 2)) := by
          rw [← pow_add, show 2 + ((k - 1) * paperFib (n + 2) - 2) =
            (k - 1) * paperFib (n + 2) by omega]
  have hlt_enn : padicPlaneHaar p (largeParamT p k n) <
      ENNReal.ofReal ((p : ℝ) ^ ((k - 1) * paperFib (n + 2))) := by
    rw [padicPlaneHaar_largeParamT p hk n]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hp_pos _)).mpr hlt_real
  have hball_eq :
      padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ ((k - 1) * paperFib (n + 1)))) *
        padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ ((k - 1) * paperFib n))) =
      ENNReal.ofReal ((p : ℝ) ^ ((k - 1) * paperFib (n + 2))) := by
    rw [show (p : ℝ) ^ ((k - 1) * paperFib (n + 1)) =
        (p : ℝ) ^ (((k - 1) * paperFib (n + 1) : ℕ) : ℤ) by rw [zpow_natCast],
      show (p : ℝ) ^ ((k - 1) * paperFib n) =
        (p : ℝ) ^ (((k - 1) * paperFib n : ℕ) : ℤ) by rw [zpow_natCast],
      padicHaar_closedBall_zpow, padicHaar_closedBall_zpow,
      ← ENNReal.ofReal_mul (zpow_nonneg hp_pos.le _), zpow_natCast, zpow_natCast, ← pow_add,
      ← mul_add, ← paperFib_add_two]
  exact ⟨hball_eq.symm ▸ hlt_enn, hlt_enn⟩

/-- At `c = 0`, `paramSphereSet 0` is empty, showing that `c ≠ 0` is necessary for
`paramSphereSet c ∩ backwardJuliaSet c` to be nonempty. -/
theorem paramSphereSet_zero_eq_empty :
    paramSphereSet (0 : ℚ_[p]) = ∅ ∧
      paramSphereSet (0 : ℚ_[p]) ∩ backwardJuliaSet (0 : ℚ_[p]) = ∅ := by
  have hR : paramSphereSet (0 : ℚ_[p]) = ∅ := by
    ext z
    simp only [mem_paramSphereSet_iff, norm_zero, Set.mem_empty_iff_false, iff_false, not_and]
    intro hQ _ hy0
    exact ((mem_backwardDomain_iff (0 : ℚ_[p]) z).mp hQ 0) (norm_eq_zero.mp hy0)
  exact ⟨hR, by rw [hR, Set.empty_inter]⟩

/-- Disproof of the small-parameter inclusion `f^{-2}(A_5) ⊂ A_2`: for any prime `p`,
with `c = p^3` (`‖c‖ < 1`) and `z = (1, p) ∈ A_5`, `(backwardStep c)^[2] z` remains in `A_5`
with `‖((backwardStep c)^[2] z).2‖ = p⁻² > ‖c‖`. -/
theorem smallParamA5_iterate_two_not_subset_A2 :
    let c : ℚ_[p] := (p : ℚ_[p]) ^ 3
    let z : ℚ_[p] × ℚ_[p] := (1, (p : ℚ_[p]))
    ‖c‖ < 1 ∧ z ∈ backwardDomain c ∧ 1 ≤ ‖z.1‖ ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1 ∧
      ‖((backwardStep c)^[2] z).1‖ ≥ 1 ∧
      ‖c‖ < ‖((backwardStep c)^[2] z).2‖ ∧
      ‖((backwardStep c)^[2] z).2‖ < 1 ∧
      ¬ ‖((backwardStep c)^[2] z).2‖ ≤ ‖c‖ := by
  intro c z
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hc_norm : ‖c‖ = (p : ℝ) ^ (-3 : ℤ) := by simp [c]
  have hc_lt1 : ‖c‖ < 1 := by
    rw [hc_norm, ← zpow_zero (p : ℝ)]; exact zpow_lt_zpow_right₀ hp1 (by omega)
  have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) := by simp [Padic.norm_p]
  have hz2_gt : ‖c‖ < ‖z.2‖ := by
    rw [hc_norm, show ‖z.2‖ = (p : ℝ) ^ (-1 : ℤ) by simp [z, hp_norm]]
    exact zpow_lt_zpow_right₀ hp1 (by omega)
  have hz2_lt1 : ‖z.2‖ < 1 := by
    rw [show ‖z.2‖ = (p : ℝ) ^ (-1 : ℤ) by simp [z, hp_norm], ← zpow_zero (p : ℝ)]
    exact zpow_lt_zpow_right₀ hp1 (by omega)
  have h0_1 : ‖z.1‖ = (p : ℝ) ^ (0 : ℤ) := by simp [z]
  have h0_2 : ‖z.2‖ = (p : ℝ) ^ (-1 : ℤ) := by simp [z, hp_norm]
  have h1_1 : ‖(backwardStep c z).1‖ = (p : ℝ) ^ (-1 : ℤ) := by simpa [backwardStep_fst] using h0_2
  have h1_2 : ‖(backwardStep c z).2‖ = (p : ℝ) ^ (1 : ℤ) := by
    rw [norm_backwardStep_snd_of_norm_lt (hc_lt1.trans_le (by simp [z])), h0_1, h0_2,
      ← zpow_sub₀ hp_pos.ne']
    norm_num
  have h2_1 : ‖((backwardStep c)^[2] z).1‖ = (p : ℝ) ^ (1 : ℤ) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one,
      backwardStep_fst, h1_2]
  have h2_2 : ‖((backwardStep c)^[2] z).2‖ = (p : ℝ) ^ (-2 : ℤ) := by
    have hgt : ‖c‖ < ‖(backwardStep c z).1‖ := by
      rw [hc_norm, h1_1]; exact zpow_lt_zpow_right₀ hp1 (by omega)
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one,
      norm_backwardStep_snd_of_norm_lt hgt, h1_1, h1_2, ← zpow_sub₀ hp_pos.ne']
    norm_num
  have h3_1 : ‖((backwardStep c)^[3] z).1‖ = (p : ℝ) ^ (-2 : ℤ) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply', backwardStep_fst, h2_2]
  have h3_2 : ‖((backwardStep c)^[3] z).2‖ = (p : ℝ) ^ (3 : ℤ) := by
    have hgt : ‖c‖ < ‖((backwardStep c)^[2] z).1‖ := by
      rw [hc_norm, h2_1]; exact zpow_lt_zpow_right₀ hp1 (by omega)
    rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply',
      norm_backwardStep_snd_of_norm_lt hgt, h2_1, h2_2, ← zpow_sub₀ hp_pos.ne']
    norm_num
  have h4_1 : ‖((backwardStep c)^[4] z).1‖ = (p : ℝ) ^ (3 : ℤ) := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', backwardStep_fst, h3_2]
  have h4_2 : ‖((backwardStep c)^[4] z).2‖ = (p : ℝ) ^ (-5 : ℤ) := by
    have hgt : ‖c‖ < ‖((backwardStep c)^[3] z).1‖ := by
      rw [hc_norm, h3_1]; exact zpow_lt_zpow_right₀ hp1 (by omega)
    rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply',
      norm_backwardStep_snd_of_norm_lt hgt, h3_1, h3_2, ← zpow_sub₀ hp_pos.ne']
    norm_num
  have h4Q : (backwardStep c)^[4] z ∈ backwardDomain c := by
    let S12 : Set (ℚ_[p] × ℚ_[p]) := {w |
      (1 < ‖w.1‖ ∧ 0 < ‖w.2‖ ∧ ‖w.2‖ < ‖c‖) ∨
      (0 < ‖w.1‖ ∧ ‖w.1‖ < ‖c‖ ∧ 1 < ‖w.2‖)}
    have hS12 : Set.MapsTo (backwardStep c) S12 S12 := by
      rintro ⟨x, y⟩ (⟨hx1, hy0, hyc⟩ | ⟨hx0, hxc, hy1⟩)
      · right
        refine ⟨hy0, hyc, ?_⟩
        rw [norm_backwardStep_snd_of_norm_lt (hc_lt1.trans hx1), lt_div_iff₀ hy0, one_mul]
        exact hyc.trans (hc_lt1.trans hx1)
      · left
        have hy' := norm_backwardStep_snd_of_lt_norm hxc
        refine ⟨by simpa using hy1, ?_, ?_⟩
        · rw [hy']; exact div_pos (norm_pos_iff.mpr (by simp [c, hp.out.ne_zero]))
            (zero_lt_one.trans hy1)
        · rw [hy']; exact div_lt_self ((norm_nonneg x).trans_lt hxc) hy1
    have h4_in : (backwardStep c)^[4] z ∈ S12 := Or.inl
      ⟨by rw [h4_1, ← zpow_zero (p : ℝ)]; exact zpow_lt_zpow_right₀ hp1 (by omega),
       by rw [h4_2]; exact zpow_pos hp_pos _,
       by rw [h4_2, hc_norm]; exact zpow_lt_zpow_right₀ hp1 (by omega)⟩
    rw [mem_backwardDomain_iff]; intro n
    rcases hS12.iterate n h4_in with ⟨_, hy0, _⟩ | ⟨_, _, hy1⟩ <;>
      [exact norm_pos_iff.mp hy0; exact norm_pos_iff.mp (zero_lt_one.trans hy1)]
  have hy_ne : ∀ j < 4, ((backwardStep c)^[j] z).2 ≠ 0 := fun j hj ↦ by
    interval_cases j
    · exact norm_pos_iff.mp (by rw [Function.iterate_zero_apply, h0_2]; exact zpow_pos hp_pos _)
    · exact norm_pos_iff.mp (by rw [Function.iterate_one, h1_2]; exact zpow_pos hp_pos _)
    · exact norm_pos_iff.mp (by rw [h2_2]; exact zpow_pos hp_pos _)
    · exact norm_pos_iff.mp (by rw [h3_2]; exact zpow_pos hp_pos _)
  have hzQ : z ∈ backwardDomain c := by
    have hback : ∀ k ≤ 4, (backwardStep c)^[4 - k] z ∈ backwardDomain c := fun k hk ↦ by
      induction k with
      | zero => simpa using h4Q
      | succ k ih =>
        have hsub : 4 - k = (4 - (k + 1)) + 1 := by omega
        have hQ1 : backwardStep c ((backwardStep c)^[4 - (k + 1)] z) ∈ backwardDomain c := by
          have := ih (by omega)
          rwa [hsub, Function.iterate_succ_apply'] at this
        exact (backwardStep_mem_backwardDomain_iff (hy_ne _ (by omega))).mp hQ1
    simpa using hback 4 le_rfl
  have h2_gt1 : 1 ≤ ‖((backwardStep c)^[2] z).1‖ := by
    rw [h2_1, ← zpow_zero (p : ℝ)]; exact zpow_le_zpow_right₀ hp1.le (by omega)
  have h2_gtc : ‖c‖ < ‖((backwardStep c)^[2] z).2‖ := by
    rw [hc_norm, h2_2]; exact zpow_lt_zpow_right₀ hp1 (by omega)
  have h2_lt1 : ‖((backwardStep c)^[2] z).2‖ < 1 := by
    rw [h2_2, ← zpow_zero (p : ℝ)]; exact zpow_lt_zpow_right₀ hp1 (by omega)
  exact ⟨hc_lt1, hzQ, by simp [z], hz2_gt, hz2_lt1, h2_gt1, h2_gtc, h2_lt1, not_le.mpr h2_gtc⟩

/-- Witness showing that points of `largeParamG c` need not satisfy `‖x‖ = p^a` with
`a ∈ ℤ_+`: for every prime `p` and `c = p⁻¹`, `(p, p⁻²) ∈ largeParamG c` has
`‖p‖ = p^(-1) < 1`, and `(0, p⁻²) ∈ largeParamG c` has `z.1 = 0`. -/
theorem largeParamG_norm_fst_lt_one_witness :
    let c : ℚ_[p] := (p : ℚ_[p])⁻¹
    let z₁ : ℚ_[p] × ℚ_[p] := ((p : ℚ_[p]), (p : ℚ_[p])⁻¹ ^ 2)
    let z₀ : ℚ_[p] × ℚ_[p] := (0, (p : ℚ_[p])⁻¹ ^ 2)
    1 < ‖c‖ ∧ z₁ ∈ largeParamG c ∧ ‖z₁.1‖ = (p : ℝ) ^ (-1 : ℤ) ∧ ‖z₁.1‖ < 1 ∧
      z₀ ∈ largeParamG c ∧ z₀.1 = 0 := by
  intro c z₁ z₀
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hnc : ‖c‖ = (p : ℝ) := by simp [c]
  have hc1 : 1 < ‖c‖ := hnc ▸ hp1
  have hy_norm : ‖(p : ℚ_[p])⁻¹ ^ 2‖ = (p : ℝ) ^ 2 := by simp
  have hlt_sq : (p : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have memG_of_lt : ∀ x : ℚ_[p], ‖x‖ < ‖c‖ → (x, (p : ℚ_[p])⁻¹ ^ 2) ∈ largeParamG c :=
    fun x hx ↦ (mem_largeParamG_iff c _).mpr
      ⟨mem_backwardDomain_of_large_ST hc1 (Or.inl ⟨hx, by simpa [hnc, hy_norm] using hlt_sq⟩),
        hx.le, by simpa [hnc, hy_norm] using hlt_sq⟩
  have hnp : ‖z₁.1‖ = (p : ℝ) ^ (-1 : ℤ) := by simp [z₁, Padic.norm_p]
  have hnp_lt : ‖z₁.1‖ < 1 := by
    rw [hnp, ← zpow_zero (p : ℝ)]; exact zpow_lt_zpow_right₀ hp1 (by omega)
  exact ⟨hc1, memG_of_lt (p : ℚ_[p]) (by rw [hnc]; exact hnp_lt.trans hp1), hnp, hnp_lt,
    memG_of_lt 0 (by simp [hnc, hp.out.pos]), rfl⟩

end TheoremTwoAndProofErrata

end Papers.arxiv_2511_20535
