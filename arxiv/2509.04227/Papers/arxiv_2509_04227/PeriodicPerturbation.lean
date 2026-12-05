module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.Thresholds

/-!
# Periodic Perturbation Neighborhood Stability for Double-Base Expansions

This module proves periodic perturbation neighborhood stability of the open-hole subshift
$\Omega_{\mathbf{a}_{q_0, q_1}, \mathbf{b}_{q_0, q_1}}$ for $(q'_0, q'_1)$ near $(q_0, q_1)$,
used in the proof of continuity of $(q_0, q_1) \mapsto \dim_H \mathcal{U}_{q_0, q_1}$ in
`arXiv:2509.04227`.

## Main declarations

* `eventually_exists_holeShift_quasiGreedy_quasiLazy_eq`: for any `1 < q₀, 1 < q₁` and any
  neighborhood `W₀ ∈ 𝓝 (quasiGreedyBase q₀ q₁, quasiLazyBase q₀ q₁)`, eventually for `p` near
  `(q₀, q₁)`, `holeShift (quasiGreedyBase p.1 p.2) (quasiLazyBase p.1 p.2)` equals
  `holeShift a' b'` for some `(a', b') ∈ W₀` with `a' 0 = 0` and `b' 0 = 1`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  - Proof of  (lines 967--976):
    `eventually_exists_holeShift_quasiGreedy_quasiLazy_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 4. Periodic Perturbation Neighborhood Stability -/

/-- If `quasiGreedyBase q₀ q₁` has period `m ≥ 1`, then
`quasiGreedyOrbit q₀ q₁ (1 / q₁) m = 1 / q₁`. -/
private theorem quasiGreedyOrbit_eq_of_periodic {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hper : ∀ k : ℕ, quasiGreedyBase q₀ q₁ k = quasiGreedyBase q₀ q₁ (k % m)) :
    quasiGreedyOrbit q₀ q₁ (1 / q₁) m = 1 / q₁ := by
  by_contra hne
  let w := List.ofFn fun i : Fin m ↦ quasiGreedyBase q₀ q₁ i
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w]; omega)
  have hw_pos : 0 < wordWeight (baseInv q₀ q₁) w := wordWeight_pos (baseInv_pos hq₀ hq₁) w
  have hw_lt : wordWeight (baseInv q₀ q₁) w < 1 :=
    wordWeight_lt_one_of_ne_nil (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) hw_ne
  have hstep_block : ∀ n : ℕ,
      doubleBaseWordEval q₀ q₁ w +
        wordWeight (baseInv q₀ q₁) w * quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m) =
        quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m) := fun n ↦ by
    have hw_eq : (List.ofFn fun i : Fin m ↦
        quasiGreedy q₀ q₁ (quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m)) i) = w :=
      List.ext_getElem (by simp [w]) fun i hi _ ↦ by
        simp only [List.getElem_ofFn, w]
        rw [← congrFun (shift_quasiGreedy q₀ q₁ (1 / q₁) (n * m)) i, shift_apply,
          ← quasiGreedyBase_def, hper (n * m + i), hper i, Nat.add_mod, Nat.mul_mod_left, zero_add,
          Nat.mod_mod]
    have h := wordEval_add_orbit_quasiGreedy hq₀ hq₁
      (x := quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m)) m
    have horb_add : quasiGreedyOrbit q₀ q₁ (quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m)) m =
        quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m) := by
      rw [quasiGreedyOrbit_def, quasiGreedyOrbit_def, ← Function.iterate_add_apply,
        add_comm m (n * m), ← Nat.succ_mul, ← quasiGreedyOrbit_def]
    rwa [hw_eq, horb_add] at h
  have horb_nn : ∀ s : ℕ, 0 ≤ quasiGreedyOrbit q₀ q₁ (1 / q₁) s := by
    intro s
    induction s with
    | zero => exact div_nonneg zero_le_one (zero_lt_one.trans hq₁).le
    | succ s ih =>
      classical
      rw [quasiGreedyOrbit_succ, quasiGreedy_def]
      by_cases hgt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) s
      · simp only [hgt, ↓reduceIte, expandingBranch_one]
        have h1 : 1 < q₁ * quasiGreedyOrbit q₀ q₁ (1 / q₁) s := by
          rwa [div_lt_iff₀' (zero_lt_one.trans hq₁)] at hgt
        linarith
      · simp only [hgt, ↓reduceIte, expandingBranch_zero]
        exact mul_nonneg (zero_lt_one.trans hq₀).le ih
  have hbd : ∀ n : ℕ, quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m) ∈ Icc 0 (1 / q₁) := fun n ↦ by
    refine ⟨horb_nn (n * m), ?_⟩
    classical
    by_contra! hgt
    have h1 : quasiGreedyBase q₀ q₁ (n * m) = 1 := by
      rw [quasiGreedyBase_def, quasiGreedy_def]; exact ite_eq_left hgt
    have h0 : quasiGreedyBase q₀ q₁ (n * m) = 0 := by
      rw [hper (n * m), Nat.mul_mod_left, quasiGreedyBase_zero]
    rw [h1] at h0; exact absurd h0 (by decide)
  set Δ := |quasiGreedyOrbit q₀ q₁ (1 / q₁) m - 1 / q₁|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgrow : ∀ n : ℕ, Δ / (wordWeight (baseInv q₀ q₁) w) ^ n =
      |quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m) -
        quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m)| := by
    intro n
    induction n with
    | zero => simp [Δ]
    | succ n ih =>
      have hdiff_eq :
          wordWeight (baseInv q₀ q₁) w *
              (quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 2) * m) -
                quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m)) =
            quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m) -
              quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m) := by
        linarith [hstep_block n, hstep_block (n + 1)]
      rw [pow_succ, ← div_div, ih, ← hdiff_eq, abs_mul, abs_of_pos hw_pos,
        mul_div_cancel_left₀ _ hw_pos.ne']
  have htend : Tendsto (fun n : ℕ ↦ Δ * ((wordWeight (baseInv q₀ q₁) w)⁻¹) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop hΔ_pos
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hw_pos).mpr hw_lt))
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (1 / q₁)).exists
  have hb1 := hbd (n + 1)
  have hb2 := hbd n
  have hdiff_le : |quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m) -
      quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m)| ≤ 1 / q₁ :=
    abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
  have hrew : Δ * ((wordWeight (baseInv q₀ q₁) w)⁻¹) ^ n =
      |quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m) -
        quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m)| := by
    rw [inv_pow, ← div_eq_mul_inv, hgrow n]
  exact not_lt_of_ge hdiff_le (hrew ▸ hn)

private theorem eventually_quasiGreedyBase_perturbation {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (N L : ℕ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
      (∀ i < N, quasiGreedyBase p.1 p.2 i = quasiGreedyBase q₀ q₁ i) ∨
        (∃ m ≥ 1,
          periodicWord (prefixList (quasiGreedyBase p.1 p.2) m) = quasiGreedyBase q₀ q₁ ∧
          toLex (quasiGreedyBase p.1 p.2) < toLex (shift m (quasiGreedyBase p.1 p.2)) ∧
          shift m (quasiGreedyBase p.1 p.2) 0 = 1 ∧
          ∀ j < L, shift m (quasiGreedyBase p.1 p.2) (j + 1) = 0) := by
  rcases doubleBase_perturbation_dichotomy hq₀ hq₁ with ⟨_, hcont⟩ | ⟨m, hm1, hper, hmin⟩
  · have hcyl : PiNat.cylinder (quasiGreedyBase q₀ q₁) N ∈ 𝓝 (quasiGreedyBase q₀ q₁) :=
      (PiNat.isOpen_cylinder _ _ N).mem_nhds (PiNat.self_mem_cylinder _ N)
    filter_upwards [hcont.eventually hcyl] with p hp
    exact .inl fun i hi ↦ PiNat.mem_cylinder_iff.mp hp i hi
  · set a := quasiGreedyBase q₀ q₁
    have hm_pos : 0 < m := by omega
    have ha_per : periodicWord (prefixList a m) = a := by
      have hm_ne : prefixList a m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      ext k
      have hk := periodicWord_apply_of_ne_nil hm_ne k
      simp only [length_prefixList, getElem_prefixList] at hk
      rw [hk, ← hper k]
    have hmeq : quasiGreedyOrbit q₀ q₁ (1 / q₁) m = 1 / q₁ :=
      quasiGreedyOrbit_eq_of_periodic hq₀ hq₁ hm1 hper
    have hnot_lt_m : ∀ j ∈ Ico 1 m, quasiGreedyOrbit q₀ q₁ (1 / q₁) j ≠ 1 / q₁ := by
      intro j hj heq_j
      have hstep_j : ∀ k : ℕ, quasiGreedyOrbit q₀ q₁ (1 / q₁) (k + j) =
          quasiGreedyOrbit q₀ q₁ (1 / q₁) k := fun k ↦ by
        rw [quasiGreedyOrbit_def, quasiGreedyOrbit_def, add_comm k j, Function.iterate_add_apply]
        have hsub : (quasiGreedyStep q₀ q₁)^[j] (1 / q₁) = 1 / q₁ := by
          rw [← quasiGreedyOrbit_def]; exact heq_j
        rw [← Function.iterate_add_apply, add_comm j k, Function.iterate_add_apply, hsub]
      refine hmin j hj fun k ↦ ?_
      have hrec : ∀ r : ℕ,
          quasiGreedyBase q₀ q₁ (j * r + k % j) = quasiGreedyBase q₀ q₁ (k % j) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [mul_add, mul_one, add_assoc, add_comm j (k % j), ← add_assoc,
            quasiGreedyBase_def, quasiGreedy_def, hstep_j, ← quasiGreedy_def,
            ← quasiGreedyBase_def, ihr]
      simpa [Nat.div_add_mod k j] using hrec (k / j)
    let B : ℝ × ℝ → ℕ → ℝ → ℝ := fun p j x ↦
      Nat.rec (motive := fun _ ↦ ℝ) x (fun s y ↦ expandingBranch p.1 p.2 (a s) y) j
    have hB_zero : ∀ p x, B p 0 x = x := fun _ _ ↦ rfl
    have hB_succ : ∀ p j x, B p (j + 1) x = expandingBranch p.1 p.2 (a j) (B p j x) :=
      fun _ _ _ ↦ rfl
    have hB_cont : ∀ j : ℕ, Continuous fun px : (ℝ × ℝ) × ℝ ↦ B px.1 j px.2 := fun j ↦ by
      induction j with
      | zero => exact continuous_snd
      | succ j ih =>
        simp only [hB_succ]
        rcases (by omega : a j = 0 ∨ a j = 1) with h0 | h1
        · simp only [h0, expandingBranch_zero]; exact (continuous_fst.comp continuous_fst).mul ih
        · simp only [h1, expandingBranch_one]
          exact ((continuous_snd.comp continuous_fst).mul ih).sub continuous_const
    have hB_mono : ∀ {p : ℝ × ℝ}, 1 < p.1 → 1 < p.2 → ∀ j : ℕ, Monotone (B p j) :=
      fun hp1 hp2 j ↦ by
        induction j with
        | zero => exact monotone_id
        | succ j ih =>
          intro x y hxy; rw [hB_succ, hB_succ]
          rcases (by omega : a j = 0 ∨ a j = 1) with h0 | h1
          · simp only [h0, expandingBranch_zero]
            exact mul_le_mul_of_nonneg_left (ih hxy) (zero_lt_one.trans hp1).le
          · simp only [h1, expandingBranch_one]
            linarith [mul_le_mul_of_nonneg_left (ih hxy) (zero_lt_one.trans hp2).le]
    have hB_base : ∀ j ≤ m, B (q₀, q₁) j (1 / q₁) = quasiGreedyOrbit q₀ q₁ (1 / q₁) j :=
      fun j _ ↦ by
        induction j with
        | zero => rfl
        | succ j ih => rw [hB_succ, quasiGreedyOrbit_succ, ← quasiGreedyBase_def, ih (by omega)]
    let B_iter : ℝ × ℝ → ℕ → ℝ := fun p r ↦
      Nat.rec (motive := fun _ ↦ ℝ) (1 / p.2) (fun _ y ↦ B p m y) r
    have hBi_zero : ∀ p, B_iter p 0 = 1 / p.2 := fun _ ↦ rfl
    have hBi_succ : ∀ p r, B_iter p (r + 1) = B p m (B_iter p r) := fun _ _ ↦ rfl
    have hBi_base : ∀ r : ℕ, B_iter (q₀, q₁) r = 1 / q₁ := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih => rw [hBi_succ, ih, hB_base m le_rfl, hmeq]
    have hBi_cont : ∀ r : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ B_iter p r) (q₀, q₁) := fun r ↦ by
      induction r with
      | zero => exact continuousAt_const.div continuousAt_snd (zero_lt_one.trans hq₁).ne'
      | succ r ih =>
        exact ((hB_cont m).continuousAt.comp (continuousAt_id.prodMk ih) :
          ContinuousAt ((fun px : (ℝ × ℝ) × ℝ ↦ B px.1 m px.2) ∘ fun p ↦ (p, B_iter p r)) (q₀, q₁))
    let R := N + 1
    have hopen1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁), 1 < p.1 ∧ 1 < p.2 :=
      (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀, hq₁⟩
    have hopen2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
        ∀ r ∈ Finset.range R, ∀ j ∈ Finset.Ico 1 m,
          (1 / p.2 < B p j (B_iter p r) ↔ 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) j) := by
      rw [eventually_all_finset]; intro r _; rw [eventually_all_finset]; intro j hj
      have hj_mem : j ∈ Ico 1 m := Finset.mem_Ico.mp hj
      have hcont_lhs : ContinuousAt (fun p : ℝ × ℝ ↦ B p j (B_iter p r) - 1 / p.2) (q₀, q₁) :=
        ((hB_cont j).continuousAt.comp (continuousAt_id.prodMk (hBi_cont r))).sub
          (continuousAt_const.div continuousAt_snd (zero_lt_one.trans hq₁).ne')
      have hval_base : B (q₀, q₁) j (B_iter (q₀, q₁) r) = quasiGreedyOrbit q₀ q₁ (1 / q₁) j := by
        rw [hBi_base r, hB_base j hj_mem.2.le]
      rcases lt_or_gt_of_ne (hnot_lt_m j hj_mem) with hlt_j | hgt_j
      · have hneg : B (q₀, q₁) j (B_iter (q₀, q₁) r) - 1 / (q₀, q₁).2 < 0 :=
          sub_neg.mpr (hval_base.trans_lt hlt_j)
        filter_upwards [hcont_lhs.eventually (gt_mem_nhds hneg)] with p hp
        exact ⟨fun h ↦ absurd h (not_lt.mpr (sub_neg.mp hp).le),
          fun h ↦ absurd h (not_lt.mpr hlt_j.le)⟩
      · have hpos : 0 < B (q₀, q₁) j (B_iter (q₀, q₁) r) - 1 / (q₀, q₁).2 :=
          sub_pos.mpr (hgt_j.trans_eq hval_base.symm)
        filter_upwards [hcont_lhs.eventually (lt_mem_nhds hpos)] with p hp
        exact ⟨fun _ ↦ hgt_j, fun _ ↦ sub_pos.mp hp⟩
    have hopen3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
        ∀ s ∈ Finset.range L, p.1 ^ s * (p.2 * B p m (1 / p.2) - 1) < 1 / p.2 := by
      rw [eventually_all_finset]; intro s _
      have hcB : ContinuousAt (fun p : ℝ × ℝ ↦ B p m (1 / p.2)) (q₀, q₁) :=
        (hB_cont m).continuousAt.comp (continuousAt_id.prodMk
          (continuousAt_const.div continuousAt_snd (zero_lt_one.trans hq₁).ne'))
      have hcont_s : ContinuousAt
          (fun p : ℝ × ℝ ↦ p.1 ^ s * (p.2 * B p m (1 / p.2) - 1) - 1 / p.2) (q₀, q₁) :=
        ((continuousAt_fst.pow s).mul ((continuousAt_snd.mul hcB).sub continuousAt_const)).sub
          (continuousAt_const.div continuousAt_snd (zero_lt_one.trans hq₁).ne')
      have hneg_s : (q₀, q₁).1 ^ s * ((q₀, q₁).2 * B (q₀, q₁) m (1 / (q₀, q₁).2) - 1) -
          1 / (q₀, q₁).2 < 0 := by
        dsimp only
        rw [hB_base m le_rfl, hmeq, mul_one_div_cancel (zero_lt_one.trans hq₁).ne', sub_self,
          mul_zero, zero_sub, Right.neg_neg_iff]
        exact one_div_pos.mpr (zero_lt_one.trans hq₁)
      filter_upwards [hcont_s.eventually (gt_mem_nhds hneg_s)] with p hp
      exact sub_neg.mp hp
    filter_upwards [hopen1, hopen2, hopen3] with p ⟨hp1, hp2⟩ hp_mid hp_zero
    have hstep_period : ∀ {r : ℕ} (hr : r < R),
        quasiGreedyOrbit p.1 p.2 (1 / p.2) (r * m) = B_iter p r →
        B_iter p r ≤ 1 / p.2 →
        ∀ j ≤ m, quasiGreedyOrbit p.1 p.2 (1 / p.2) (r * m + j) = B p j (B_iter p r) ∧
          (j < m → quasiGreedyBase p.1 p.2 (r * m + j) = a j) := by
      intro r hr horb0 hle0 j hj
      induction j with
      | zero =>
        rw [Nat.add_zero, hB_zero]
        refine ⟨horb0, fun _ ↦ ?_⟩
        classical
        have hdig0 : quasiGreedyBase p.1 p.2 (r * m) = 0 := by
          rw [quasiGreedyBase_def, quasiGreedy_def, horb0]; exact ite_eq_right (not_lt.mpr hle0)
        exact hdig0.trans (quasiGreedyBase_zero q₀ q₁).symm
      | succ j ih =>
        obtain ⟨ih_orb, ih_dig⟩ := ih (Nat.le_of_succ_le hj)
        have horb_succ : quasiGreedyOrbit p.1 p.2 (1 / p.2) (r * m + (j + 1)) =
            B p (j + 1) (B_iter p r) := by
          rw [← Nat.add_assoc, quasiGreedyOrbit_succ, ← quasiGreedyBase_def,
            ih_dig (Nat.lt_of_succ_le hj), hB_succ, ih_orb]
        refine ⟨horb_succ, fun hjs_lt ↦ ?_⟩
        classical
        have hiff := hp_mid r (Finset.mem_range.mpr hr) (j + 1)
          (Finset.mem_Ico.mpr ⟨by omega, hjs_lt⟩)
        rw [← horb_succ] at hiff
        rw [quasiGreedyBase_def, quasiGreedy_def,
          show a (j + 1) = quasiGreedy q₀ q₁ (1 / q₁) (j + 1) from rfl, quasiGreedy_def]
        by_cases hgt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1)
        · rw [ite_eq_left (hiff.mpr hgt), ite_eq_left hgt]
        · rw [ite_eq_right (mt hiff.mp hgt), ite_eq_right hgt]
    have hfirst_block : ∀ j ≤ m,
        quasiGreedyOrbit p.1 p.2 (1 / p.2) j = B p j (1 / p.2) ∧
          (j < m → quasiGreedyBase p.1 p.2 j = a j) := fun j hj ↦ by
      simpa [hBi_zero] using hstep_period (r := 0) (by omega)
        (by rw [Nat.zero_mul, quasiGreedyOrbit_zero, hBi_zero]) le_rfl j hj
    by_cases hy1 : B p m (1 / p.2) ≤ 1 / p.2
    · left
      have hBi_le : ∀ r : ℕ, B_iter p (r + 1) ≤ B_iter p r := fun r ↦ by
        induction r with
        | zero => simpa [hBi_succ, hBi_zero] using hy1
        | succ r ihr => rw [hBi_succ p (r + 1), hBi_succ p r]; exact hB_mono hp1 hp2 m ihr
      have hBi_le_top : ∀ r : ℕ, B_iter p r ≤ 1 / p.2 := fun r ↦ by
        induction r with
        | zero => exact le_rfl
        | succ r ihr => exact (hBi_le r).trans ihr
      have hblocks : ∀ r < R, ∀ j ≤ m,
          quasiGreedyOrbit p.1 p.2 (1 / p.2) (r * m + j) = B p j (B_iter p r) ∧
            (j < m → quasiGreedyBase p.1 p.2 (r * m + j) = a j) := by
        intro r hr
        induction r with
        | zero =>
          exact hstep_period hr (by rw [Nat.zero_mul, quasiGreedyOrbit_zero, hBi_zero]) le_rfl
        | succ r ihr =>
          have hprev := (ihr (Nat.lt_of_succ_lt hr) m le_rfl).1
          exact hstep_period hr (by rw [Nat.succ_mul, hprev, hBi_succ]) (hBi_le_top (r + 1))
      intro i hi
      have hdiv_lt : i / m < R := by have := Nat.div_le_self i m; omega
      have hmod_lt : i % m < m := Nat.mod_lt i hm_pos
      have hdig := (hblocks (i / m) hdiv_lt (i % m) hmod_lt.le).2 hmod_lt
      rw [Nat.div_add_mod' i m] at hdig
      rw [hdig, ← hper i]
    · right
      have hy1_gt : 1 / p.2 < quasiGreedyOrbit p.1 p.2 (1 / p.2) m :=
        (hfirst_block m le_rfl).1 ▸ not_le.mp hy1
      have hpref_eq : prefixList (quasiGreedyBase p.1 p.2) m = prefixList a m :=
        List.ext_getElem (by simp) fun j hj1 _ ↦ by
          simp only [getElem_prefixList]
          exact (hfirst_block j (by simpa using hj1.le)).2 (by simpa using hj1)
      have hdig_m1 : quasiGreedyBase p.1 p.2 m = 1 := by
        classical rw [quasiGreedyBase_def, quasiGreedy_def]; exact ite_eq_left hy1_gt
      have hlt_sh : toLex (quasiGreedyBase p.1 p.2) <
          toLex (shift m (quasiGreedyBase p.1 p.2)) :=
        toLex_lt_of_prefix_eq (k := 0) (fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim)
          (by rw [quasiGreedyBase_zero, shift_apply, Nat.add_zero, hdig_m1]; decide)
      have horb_zeros : ∀ s ≤ L,
          quasiGreedyOrbit p.1 p.2 (1 / p.2) (m + 1 + s) =
            p.1 ^ s * (p.2 * B p m (1 / p.2) - 1) ∧
          (s < L → quasiGreedyBase p.1 p.2 (m + 1 + s) = 0) := by
        intro s hs
        induction s with
        | zero =>
          have horb_m1 : quasiGreedyOrbit p.1 p.2 (1 / p.2) (m + 1) =
              p.2 * B p m (1 / p.2) - 1 := by
            rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, hdig_m1, expandingBranch_one,
              (hfirst_block m le_rfl).1]
          refine ⟨by simpa using horb_m1, fun hs_lt ↦ ?_⟩
          classical
          have hlt0 := hp_zero 0 (Finset.mem_range.mpr hs_lt)
          rw [pow_zero, one_mul, ← horb_m1] at hlt0
          rw [quasiGreedyBase_def, quasiGreedy_def, Nat.add_zero]
          exact ite_eq_right (not_lt.mpr hlt0.le)
        | succ s ih =>
          obtain ⟨ih_orb, ih_dig⟩ := ih (Nat.le_of_succ_le hs)
          have horb_next : quasiGreedyOrbit p.1 p.2 (1 / p.2) (m + 1 + (s + 1)) =
              p.1 ^ (s + 1) * (p.2 * B p m (1 / p.2) - 1) := by
            rw [← Nat.add_assoc, quasiGreedyOrbit_succ, ← quasiGreedyBase_def,
              ih_dig (Nat.lt_of_succ_le hs), expandingBranch_zero, ih_orb, pow_succ', mul_assoc]
          refine ⟨horb_next, fun hss_lt ↦ ?_⟩
          classical
          have hlt_s := hp_zero (s + 1) (Finset.mem_range.mpr hss_lt)
          rw [← horb_next] at hlt_s
          rw [quasiGreedyBase_def, quasiGreedy_def]; exact ite_eq_right (not_lt.mpr hlt_s.le)
      refine ⟨m, hm1, by rw [hpref_eq, ha_per], hlt_sh,
        by simpa [shift_apply] using hdig_m1, fun j hj ↦ ?_⟩
      simpa [shift_apply, add_assoc, add_comm 1 j] using (horb_zeros j hj.le).2 hj

private theorem exists_one_of_periodic_quasiGreedyBase {r₀ r₁ : ℝ} (hr₀ : 1 < r₀) (hr₁ : 1 < r₁)
    (hper : ∃ m ≥ 1, periodicWord (prefixList (quasiGreedyBase r₀ r₁) m) = quasiGreedyBase r₀ r₁) :
    ∃ rb ≥ 2, quasiLazyBase r₀ r₁ rb = 1 ∧
      ∀ k, 1 ≤ k → quasiLazyBase r₀ r₁ k = 1 → rb ≤ k := by
  have hex : ∃ rb ≥ 2, quasiLazyBase r₀ r₁ rb = 1 := by
    rcases hper with ⟨m, hm1, haper⟩
    have hq_lt : r₁ < r₀ / (r₀ - 1) := by
      by_contra! hge
      have hm_ne : prefixList (quasiGreedyBase r₀ r₁) m ≠ [] :=
        List.ne_nil_of_length_pos (by simp; omega)
      have hm_app := periodicWord_apply_of_ne_nil hm_ne m
      rw [haper] at hm_app
      simp only [length_prefixList, Nat.mod_self, getElem_prefixList] at hm_app
      have h0 : quasiGreedyBase r₀ r₁ m = 0 := hm_app.trans (quasiGreedyBase_zero r₀ r₁)
      have h1 : quasiGreedyBase r₀ r₁ m = 1 := by
        rw [quasiGreedyBase_of_ge hr₀ hr₁ hge, prependWord_apply_of_le (by simpa using hm1),
          oneSeq_apply]
      rw [h0] at h1; exact absurd h1 (by decide)
    by_contra! hall0
    have hb_10 : quasiLazyBase r₀ r₁ = prependWord [1] zeroSeq := by
      ext k; rcases k with _ | _ | k
      · rw [quasiLazyBase_zero hr₀ hr₁, prependWord_apply_of_lt (by simp)]; rfl
      · rw [quasiLazyBase_one hr₀ hr₁, prependWord_apply_of_le (by simp), zeroSeq_apply]
      · have hne1 : quasiLazyBase r₀ r₁ (k + 2) ≠ 1 := hall0 (k + 2) (by omega)
        have h0 : quasiLazyBase r₀ r₁ (k + 2) = 0 := by omega
        rw [h0, prependWord_apply_of_le (by simp), zeroSeq_apply]
    have hev_b := doubleBaseEval_quasiLazyBase hr₀ hr₁ hq_lt.le
    rw [hb_10, zeroSeq_def, doubleBaseEval_prependWord_one_zero] at hev_b
    have hlt_ev := doubleBaseEval_quasiGreedyBase_lt_doubleBaseEval_quasiLazyBase hr₀ hr₁ hq_lt
    rw [doubleBaseEval_quasiGreedyBase hr₀ hr₁ hq_lt.le,
      doubleBaseEval_quasiLazyBase hr₀ hr₁ hq_lt.le] at hlt_ev
    linarith
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk1 hbk1 ↦ ?_⟩
  have hk2 : 2 ≤ k := by
    rcases eq_or_ne k 1 with rfl | _
    · rw [quasiLazyBase_one hr₀ hr₁] at hbk1; exact absurd hbk1 (by decide)
    · omega
  exact Nat.find_min' hex ⟨hk2, hbk1⟩

private theorem eventually_greedy_perturbation_bound {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (N : ℕ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
      (∀ i < N, quasiGreedyBase p.1 p.2 i = quasiGreedyBase q₀ q₁ i) ∨
        (∃ m ≥ 1,
          periodicWord (prefixList (quasiGreedyBase p.1 p.2) m) = quasiGreedyBase q₀ q₁ ∧
          toLex (quasiGreedyBase p.1 p.2) < toLex (shift m (quasiGreedyBase p.1 p.2)) ∧
          toLex (shift m (quasiGreedyBase p.1 p.2)) < toLex (quasiLazyBase p.1 p.2) ∧
          toLex (shift m (quasiGreedyBase p.1 p.2)) < toLex (quasiLazyBase q₀ q₁)) := by
  classical
  let rb : ℕ :=
    if h : ∃ m ≥ 1, periodicWord (prefixList (quasiGreedyBase q₀ q₁) m) = quasiGreedyBase q₀ q₁ then
      (exists_one_of_periodic_quasiGreedyBase hq₀ hq₁ h).choose
    else 2
  let M := max N (rb + 2)
  have hopen1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁), 1 < p.1 ∧ 1 < p.2 :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀, hq₁⟩
  filter_upwards [hopen1, eventually_quasiGreedyBase_perturbation hq₀ hq₁ M M,
    (continuous_swap.tendsto (q₀, q₁)).eventually
      (eventually_quasiGreedyBase_perturbation hq₁ hq₀ M M)] with p ⟨hp1, hp2⟩ hpa hpb
  dsimp only [Prod.fst_swap, Prod.snd_swap] at hpb
  rcases hpa with ha_pre | ⟨m, hm1, ha_per, ha_lt_sh, ham1, ham_zeros⟩
  · exact .inl fun i hi ↦ ha_pre i (by dsimp [M]; omega)
  · right
    have ha_per0 : ∃ m' ≥ 1,
        periodicWord (prefixList (quasiGreedyBase q₀ q₁) m') = quasiGreedyBase q₀ q₁ := ⟨m, hm1, by
      have hpref : prefixList (quasiGreedyBase q₀ q₁) m = prefixList (quasiGreedyBase p.1 p.2) m :=
        List.ext_getElem (by simp) fun i hi1 _ ↦ by
          have hi : i < m := by simpa using hi1
          simp only [getElem_prefixList]
          rw [← ha_per, periodicWord_apply_of_lt (by simpa using hi), getElem_prefixList]
      rw [hpref, ha_per]⟩
    have hrb_eq : rb = (exists_one_of_periodic_quasiGreedyBase hq₀ hq₁ ha_per0).choose :=
      dite_eq_left ha_per0
    obtain ⟨hrb2, hbrb1, hrb_min⟩ :=
      hrb_eq ▸ (exists_one_of_periodic_quasiGreedyBase hq₀ hq₁ ha_per0).choose_spec
    have hrb_add_le_M : rb + 2 ≤ M := le_max_right N (rb + 2)
    have hlt_of_10M : ∀ {y : ℕ → Fin 2} (hy0 : y 0 = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
        (hyk1 : y k = 1), toLex (shift m (quasiGreedyBase p.1 p.2)) < toLex y := by
      intro y hy0 k hk1 hkM hyk1
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ M ∧ y s = 1
      have hP : ∃ s, P s := ⟨k, hk1, hkM, hyk1⟩
      let k₁ := Nat.find hP
      have hk₁ : 1 ≤ k₁ ∧ k₁ ≤ M ∧ y k₁ = 1 := Nat.find_spec hP
      refine toLex_lt_of_prefix_eq (k := k₁) (fun j hj ↦ ?_) ?_
      · rcases eq_or_ne j 0 with rfl | hj0
        · exact ham1.trans hy0.symm
        · have hyj0 : y j = 0 := by
            by_contra hyj1
            exact Nat.find_min hP hj ⟨Nat.one_le_iff_ne_zero.mpr hj0, hj.le.trans hk₁.2.1, by omega⟩
          have hzj0 : shift m (quasiGreedyBase p.1 p.2) j = 0 := by
            simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)] using
              ham_zeros (j - 1) (by omega)
          rw [hzj0, hyj0]
      · have hzk₁0 : shift m (quasiGreedyBase p.1 p.2) k₁ = 0 := by
          simpa [Nat.sub_add_cancel hk₁.1] using ham_zeros (k₁ - 1) (by omega)
        rw [hzk₁0, hk₁.2.2]; decide
    refine ⟨m, hm1, ha_per, ha_lt_sh, ?_,
      hlt_of_10M (quasiLazyBase_zero hq₀ hq₁) (by omega) (by omega) hbrb1⟩
    rcases hpb with hb_pre | ⟨n, hn1, hb_per, _, _, hbn_zeros⟩
    · have hb_rb : quasiLazyBase p.1 p.2 rb = 1 := by
        rw [quasiLazyBase_eq_sub_quasiGreedyBase hp1 hp2, hb_pre rb (by omega),
          ← quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁, hbrb1]
      exact hlt_of_10M (quasiLazyBase_zero hp1 hp2) (by omega) (by omega) hb_rb
    · have hb0_rb0 : quasiGreedyBase q₁ q₀ rb = 0 := by
        have := quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ rb; rw [hbrb1] at this; omega
      by_cases hex_lt : ∃ k ∈ Ico 1 n, quasiGreedyBase p.2 p.1 k = 0
      · obtain ⟨k, ⟨hk1, hkn⟩, hgk0⟩ := hex_lt
        have hbk1_0 : quasiLazyBase q₀ q₁ k = 1 := by
          rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁, ← hb_per,
            periodicWord_apply_of_lt (by simpa using hkn), getElem_prefixList, hgk0]; rfl
        have hrb_lt_n : rb < n := (hrb_min k hk1 hbk1_0).trans_lt hkn
        have hbprb1 : quasiLazyBase p.1 p.2 rb = 1 := by
          have h := hb0_rb0
          rw [← hb_per, periodicWord_apply_of_lt (by simpa using hrb_lt_n), getElem_prefixList] at h
          rw [quasiLazyBase_eq_sub_quasiGreedyBase hp1 hp2, h]; rfl
        exact hlt_of_10M (quasiLazyBase_zero hp1 hp2) (by omega) (by omega) hbprb1
      · push Not at hex_lt
        have hn_le_rb : n ≤ rb := by
          by_contra! hrb_lt_n
          have h := hb0_rb0
          rw [← hb_per, periodicWord_apply_of_lt (by simpa using hrb_lt_n), getElem_prefixList] at h
          exact hex_lt rb ⟨by omega, hrb_lt_n⟩ h
        have hbp_n1 : quasiLazyBase p.1 p.2 (n + 1) = 1 := by
          have h0 : quasiGreedyBase p.2 p.1 (n + 1) = 0 := by
            simpa [shift_apply] using hbn_zeros 0 (by omega)
          rw [quasiLazyBase_eq_sub_quasiGreedyBase hp1 hp2, h0]; rfl
        exact hlt_of_10M (quasiLazyBase_zero hp1 hp2) (by omega) (by omega) hbp_n1

/-- Dual one-sided periodic reduction for `quasiLazyBase` via `flipSeq` symmetry. -/
private theorem eventually_lazy_perturbation_bound {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (N : ℕ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
      (∀ i < N, quasiLazyBase p.1 p.2 i = quasiLazyBase q₀ q₁ i) ∨
        (∃ n ≥ 1,
          periodicWord (prefixList (quasiLazyBase p.1 p.2) n) = quasiLazyBase q₀ q₁ ∧
          toLex (quasiGreedyBase p.1 p.2) < toLex (shift n (quasiLazyBase p.1 p.2)) ∧
          toLex (quasiGreedyBase q₀ q₁) < toLex (shift n (quasiLazyBase p.1 p.2)) ∧
          toLex (shift n (quasiLazyBase p.1 p.2)) < toLex (quasiLazyBase p.1 p.2)) := by
  have hev_swap :=
    (continuous_swap.tendsto (q₀, q₁)).eventually (eventually_greedy_perturbation_bound hq₁ hq₀ N)
  have hopen1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁), 1 < p.1 ∧ 1 < p.2 :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀, hq₁⟩
  filter_upwards [hopen1, hev_swap] with p ⟨hp1, hp2⟩ hp
  dsimp only [Prod.fst_swap, Prod.snd_swap] at hp
  rcases hp with hpre | ⟨n, hn1, hper, hlt1, hlt2, hlt3⟩
  · left; intro i hi
    rw [quasiLazyBase_eq_sub_quasiGreedyBase hp1 hp2 i,
      quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ i, hpre i hi]
  · right
    have hn_ne : prefixList (quasiGreedyBase p.2 p.1) n ≠ [] :=
      List.ne_nil_of_length_pos (by simp; omega)
    refine ⟨n, hn1, ?_, ?_, ?_, ?_⟩
    · have h1 : flipSeq (periodicWord (prefixList (quasiGreedyBase p.2 p.1) n)) =
          quasiLazyBase q₀ q₁ := by rw [hper, flipSeq_quasiGreedyBase hq₁ hq₀]
      rwa [flipSeq_periodicWord hn_ne, prefixList_map_flipBit, flipSeq_quasiGreedyBase hp2 hp1]
        at h1
    · rw [← flipSeq_quasiLazyBase hp2 hp1, ← flipSeq_quasiGreedyBase hp2 hp1, shift_flipSeq,
        toLex_flipSeq_lt_iff]; exact hlt2
    · rw [← flipSeq_quasiLazyBase hq₁ hq₀, ← flipSeq_quasiGreedyBase hp2 hp1, shift_flipSeq,
        toLex_flipSeq_lt_iff]; exact hlt3
    · rw [← flipSeq_quasiGreedyBase hp2 hp1, shift_flipSeq, toLex_flipSeq_lt_iff]; exact hlt1

/-- **Periodic perturbation neighborhood stability**: for any `1 < q₀, 1 < q₁` and any neighborhood
`W₀ ∈ 𝓝 (quasiGreedyBase q₀ q₁, quasiLazyBase q₀ q₁)`, eventually for `p : ℝ × ℝ` in `𝓝 (q₀, q₁)`,
there exist `a' b' : ℕ → Fin 2` such that `(a', b') ∈ W₀`, `a' 0 = 0`, `b' 0 = 1`, and
`holeShift (quasiGreedyBase p.1 p.2) (quasiLazyBase p.1 p.2) = holeShift a' b'`. -/
theorem eventually_exists_holeShift_quasiGreedy_quasiLazy_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {W₀ : Set ((ℕ → Fin 2) × (ℕ → Fin 2))}
    (hW₀ : W₀ ∈ 𝓝 (quasiGreedyBase q₀ q₁, quasiLazyBase q₀ q₁)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
      ∃ a' b' : ℕ → Fin 2, (a', b') ∈ W₀ ∧ a' 0 = 0 ∧ b' 0 = 1 ∧
        holeShift (quasiGreedyBase p.1 p.2) (quasiLazyBase p.1 p.2) = holeShift a' b' := by
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW₀
  obtain ⟨U, hU, V, hV, hUV⟩ := hW₀
  obtain ⟨tU, ⟨a₀, NU, rfl⟩, ha₀_mem, htU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Fin 2)).mem_nhds_iff.mp hU
  obtain ⟨tV, ⟨b₀, NV, rfl⟩, hb₀_mem, htV⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Fin 2)).mem_nhds_iff.mp hV
  have hopen1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁), 1 < p.1 ∧ 1 < p.2 :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀, hq₁⟩
  filter_upwards [hopen1, eventually_greedy_perturbation_bound hq₀ hq₁ NU,
    eventually_lazy_perturbation_bound hq₀ hq₁ NV] with p ⟨hp1, hp2⟩ hpa hpb
  have hmem_U : ∀ x : ℕ → Fin 2, (∀ i < NU, x i = quasiGreedyBase q₀ q₁ i) → x ∈ U := fun x hx ↦
    htU (PiNat.mem_cylinder_iff.mpr fun i hi ↦
      (hx i hi).trans (PiNat.mem_cylinder_iff.mp ha₀_mem i hi))
  have hmem_V : ∀ y : ℕ → Fin 2, (∀ i < NV, y i = quasiLazyBase q₀ q₁ i) → y ∈ V := fun y hy ↦
    htV (PiNat.mem_cylinder_iff.mpr fun i hi ↦
      (hy i hi).trans (PiNat.mem_cylinder_iff.mp hb₀_mem i hi))
  rcases hpa with ha_pre | ⟨m, hm1, ha_per, ha_lt_sh, hsh_lt_bp, _⟩
  · rcases hpb with hb_pre | ⟨n, hn1, hb_per, hap_lt_sh, _, hsh_lt_b⟩
    · exact ⟨quasiGreedyBase p.1 p.2, quasiLazyBase p.1 p.2,
        hUV ⟨hmem_U _ ha_pre, hmem_V _ hb_pre⟩,
        quasiGreedyBase_zero p.1 p.2, quasiLazyBase_zero hp1 hp2, rfl⟩
    · refine ⟨quasiGreedyBase p.1 p.2, quasiLazyBase q₀ q₁,
        hUV ⟨hmem_U _ ha_pre, hmem_V _ fun _ _ ↦ rfl⟩,
        quasiGreedyBase_zero p.1 p.2, quasiLazyBase_zero hq₀ hq₁, ?_⟩
      rw [holeShift_eq_periodicWord_right hn1 hap_lt_sh hsh_lt_b, hb_per]
  · rcases hpb with hb_pre | ⟨n, hn1, hb_per, _, ha0_lt_sh, hsh_lt_b⟩
    · refine ⟨quasiGreedyBase q₀ q₁, quasiLazyBase p.1 p.2,
        hUV ⟨hmem_U _ fun _ _ ↦ rfl, hmem_V _ hb_pre⟩,
        quasiGreedyBase_zero q₀ q₁, quasiLazyBase_zero hp1 hp2, ?_⟩
      rw [holeShift_eq_periodicWord_left hm1 ha_lt_sh hsh_lt_bp, ha_per]
    · refine ⟨quasiGreedyBase q₀ q₁, quasiLazyBase q₀ q₁,
        hUV ⟨hmem_U _ fun _ _ ↦ rfl, hmem_V _ fun _ _ ↦ rfl⟩,
        quasiGreedyBase_zero q₀ q₁, quasiLazyBase_zero hq₀ hq₁, ?_⟩
      rw [holeShift_eq_periodicWord_left hm1 ha_lt_sh hsh_lt_bp, ha_per,
        holeShift_eq_periodicWord_right hn1 ha0_lt_sh hsh_lt_b, hb_per]

end Papers.arxiv_2509_04227
