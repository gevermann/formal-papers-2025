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

public import Papers.arxiv_2509_04227.QuasiGreedy

/-!
# Symbolic Univoque Set, Monotonicity, and Perturbation Dichotomy

This module formalizes the symbolic characterization of the univoque set $U_{q_0, q_1}$ via
quasi-greedy and quasi-lazy base sequences $\mathbf{a}_{q_0, q_1}$ and $\mathbf{b}_{q_0, q_1}$
in the overlap regime $q_1 \le q_0 / (q_0 - 1)$, strict monotonicity of $\pi_{q_0, q_1}$ on
$U_{q_0, q_1}$, base-monotonicity of $U_{q_0, q_1}$, non-overlap dichotomy $q_1 > q_0 / (q_0 - 1)$,
and the perturbation dichotomy for $(q_0, q_1)$ near a minimal period.

## Main declarations

- `DoubleBaseUnivoqueSeq`, `uniqueExpSeqs_eq_setOf`.
- `doubleBaseEval_strictMonoOn_uniqueExpSeqs`.
- `quasiGreedyBase_le_of_le`, `quasiLazyBase_le_of_le`,
  `univoque_base_mono`.
- `uniqueExpSeqs_eq_univ_of_gt`.
- `doubleBaseEval_quasiGreedyBase_lt_doubleBaseEval_quasiLazyBase`,
  `not_eventuallyZero_not_eventuallyOne_of_mem_uniqueExpSeqs_interior`.
- `doubleBase_perturbation_dichotomy`,
  `doubleBase_perturbation_dichotomy_lazy`.

## Source correspondence

- Source file: `uniquehd.tex`
  - Eq. `(1)` / Section 1 (`U_{q_0, q_1}`): `DoubleBaseUnivoqueSeq`, `uniqueExpSeqs_eq_setOf`.
  - Section 2 (`q_1 > q_0 / (q_0 - 1)`): `uniqueExpSeqs_eq_univ_of_gt`.
  - Proof of  (perturbation dichotomy around periodic / non-periodic orbits):
    `doubleBase_perturbation_dichotomy`, `doubleBase_perturbation_dichotomy_lazy`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SymbolicDynamics.FullShift

namespace Papers.arxiv_2509_04227

/-- Symbolic characterization predicate for `u ∈ U_{q₀, q₁}` in the overlap regime
`q₁ ≤ q₀ / (q₀ - 1)`:
for every `k : ℕ`, the shifted tail `shift k u` lies outside `[a_{q₀, q₁}, b_{q₀, q₁}]`, i.e.,
`toLex (shift k u) < toLex (quasiGreedyBase q₀ q₁)` or
`toLex (quasiLazyBase q₀ q₁) < toLex (shift k u)`. -/
def DoubleBaseUnivoqueSeq (q₀ q₁ : ℝ) (u : ℕ → Fin 2) : Prop :=
  ∀ k : ℕ,
    toLex (shift k u) < toLex (quasiGreedyBase q₀ q₁) ∨
      toLex (quasiLazyBase q₀ q₁) < toLex (shift k u)

theorem doubleBaseUnivoqueSeq_def (q₀ q₁ : ℝ) (u : ℕ → Fin 2) :
    DoubleBaseUnivoqueSeq q₀ q₁ u =
      ∀ k : ℕ,
        toLex (shift k u) < toLex (quasiGreedyBase q₀ q₁) ∨
          toLex (quasiLazyBase q₀ q₁) < toLex (shift k u) := rfl

/-- Positive witness: `0^\infty` always satisfies `DoubleBaseUnivoqueSeq` for `1 < q₀, 1 < q₁`. -/
theorem doubleBaseUnivoqueSeq_const_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    DoubleBaseUnivoqueSeq q₀ q₁ (fun _ ↦ 0) := by
  intro k
  left
  refine ⟨1, fun j hj ↦ ?_, ?_⟩
  · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simp [shift_apply, quasiGreedyBase_zero]
  · simp [shift_apply, quasiGreedyBase_one hq₀ hq₁]

/-- Negative witness: `10^\infty` fails `DoubleBaseUnivoqueSeq` for `1 < q₀, 1 < q₁`. -/
theorem not_doubleBaseUnivoqueSeq_one_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ¬ DoubleBaseUnivoqueSeq q₀ q₁ (PiNat.prependWord [1] (fun _ ↦ 0)) := by
  intro h
  have h0 := h 0
  have hp0 : PiNat.prependWord [(1 : Fin 2)] (fun _ ↦ 0) 0 = 1 :=
    PiNat.prependWord_apply_of_lt (w := [(1 : Fin 2)]) (n := 0) (by simp)
  have hp1 : PiNat.prependWord [(1 : Fin 2)] (fun _ ↦ 0) 1 = 0 :=
    PiNat.prependWord_apply_of_le (w := [(1 : Fin 2)]) (n := 1) (by simp)
  rcases h0 with hlt | hgt
  · rcases hlt with ⟨i, hi_pref, hi_lt⟩
    rcases i with _ | i
    · have hp0' : toLex (shift 0 (PiNat.prependWord [(1 : Fin 2)] fun _ ↦ 0)) 0 = 1 := hp0
      have ha0' : toLex (quasiGreedyBase q₀ q₁) 0 = 0 := quasiGreedyBase_zero q₀ q₁
      rw [hp0', ha0'] at hi_lt
      exact absurd hi_lt (by decide)
    · have hp := hi_pref 0 (Nat.zero_lt_succ i)
      have hp0' : toLex (shift 0 (PiNat.prependWord [(1 : Fin 2)] fun _ ↦ 0)) 0 = 1 := hp0
      have ha0' : toLex (quasiGreedyBase q₀ q₁) 0 = 0 := quasiGreedyBase_zero q₀ q₁
      rw [hp0', ha0'] at hp
      exact absurd hp (by decide)
  · rcases hgt with ⟨i, hi_pref, hi_lt⟩
    rcases i with _ | i
    · have hp0' : toLex (shift 0 (PiNat.prependWord [(1 : Fin 2)] fun _ ↦ 0)) 0 = 1 := hp0
      have hb0' : toLex (quasiLazyBase q₀ q₁) 0 = 1 := quasiLazyBase_zero hq₀ hq₁
      rw [hp0', hb0'] at hi_lt
      exact absurd hi_lt (by decide)
    · cases i with
      | zero =>
        have hp1' : toLex (shift 0 (PiNat.prependWord [(1 : Fin 2)] fun _ ↦ 0)) 1 = 0 := hp1
        have hb1' : toLex (quasiLazyBase q₀ q₁) 1 = 0 := quasiLazyBase_one hq₀ hq₁
        rw [hp1', hb1'] at hi_lt
        exact absurd hi_lt (by decide)
      | succ m =>
        have h10m : PiNat.prependWord [(1 : Fin 2)] (fun _ ↦ 0) (m + 1 + 1) = 0 :=
          PiNat.prependWord_apply_of_le (w := [(1 : Fin 2)]) (n := m + 1 + 1) (by simp)
        have h' : quasiLazyBase q₀ q₁ (m + 1 + 1) <
            PiNat.prependWord [(1 : Fin 2)] (fun _ ↦ 0) (m + 1 + 1) := by
          simpa [shift_zero] using hi_lt
        rw [h10m] at h'
        omega

/-- Bit-complement duality for `DoubleBaseUnivoqueSeq`. -/
theorem doubleBaseUnivoqueSeq_one_sub_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u : ℕ → Fin 2} :
    DoubleBaseUnivoqueSeq q₁ q₀ (fun n ↦ 1 - u n) ↔ DoubleBaseUnivoqueSeq q₀ q₁ u := by
  have hsub_a : (fun n ↦ 1 - quasiGreedyBase q₀ q₁ n) = quasiLazyBase q₁ q₀ := by
    ext1 n; exact (quasiLazyBase_eq_sub_quasiGreedyBase hq₁ hq₀ n).symm
  have hsub_b : (fun n ↦ 1 - quasiLazyBase q₀ q₁ n) = quasiGreedyBase q₁ q₀ := by
    ext1 n
    have h := quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ n
    omega
  refine forall_congr' fun k ↦ ?_
  have hsh : shift k (fun n ↦ 1 - u n) = fun m ↦ 1 - shift k u m := rfl
  rw [hsh, ← hsub_a, ← hsub_b, toLex_one_sub_lt_iff, toLex_one_sub_lt_iff, or_comm]

private lemma shift_eval_lt_of_doubleBaseUnivoqueSeq_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {u : ℕ → Fin 2} (hu : DoubleBaseUnivoqueSeq q₀ q₁ u) :
    ∀ k : ℕ, u k = 0 → doubleBaseEval q₀ q₁ (shift k u) < 1 / q₁ := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  set r := max q₀⁻¹ q₁⁻¹
  have hr0 : 0 < r := lt_of_lt_of_le (inv_pos.mpr hq₀_pos) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ hq₀) (inv_lt_one_of_one_lt₀ hq₁)
  have hstep :
      ∀ j : ℕ, u j = 0 → 1 / q₁ ≤ doubleBaseEval q₀ q₁ (shift j u) →
        ∃ m ≥ 1, u (j + m) = 0 ∧ 1 / q₁ < doubleBaseEval q₀ q₁ (shift (j + m) u) ∧
          (doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁) / r <
            doubleBaseEval q₀ q₁ (shift (j + m) u) - 1 / q₁ := by
    intro j hj0 hjge
    have hlt : toLex (shift j u) < toLex (quasiGreedyBase q₀ q₁) := by
      rcases hu j with hlt | hgt
      · exact hlt
      · exfalso
        rcases hgt with ⟨i, hi_pref, hi_lt⟩
        cases i with
        | zero =>
          have h0 : toLex (quasiLazyBase q₀ q₁) 0 = 1 := quasiLazyBase_zero hq₀ hq₁
          have h1 : toLex (shift j u) 0 = 0 := by simpa [shift_apply] using hj0
          rw [h0, h1] at hi_lt
          exact absurd hi_lt (by decide)
        | succ m =>
          have hp := hi_pref 0 (Nat.zero_lt_succ m)
          have h0 : toLex (quasiLazyBase q₀ q₁) 0 = 1 := quasiLazyBase_zero hq₀ hq₁
          have h1 : toLex (shift j u) 0 = 0 := by simpa [shift_apply] using hj0
          rw [h0, h1] at hp
          exact absurd hp (by decide)
    rcases hlt with ⟨m, hm_pref, hm_lt⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have h0 : toLex (shift j u) 0 = 0 := by simpa [shift_apply] using hj0
        have h1 : toLex (quasiGreedyBase q₀ q₁) 0 = 0 := quasiGreedyBase_zero q₀ q₁
        rw [h0, h1] at hm_lt
        exact absurd hm_lt (by decide)
      · exact hm_pos
    have hum0 : u (j + m) = 0 := by
      have hsm : shift j u m < quasiGreedyBase q₀ q₁ m := hm_lt
      simp only [shift_apply] at hsm
      omega
    have ham1 : quasiGreedyBase q₀ q₁ m = 1 := by
      have hsm : shift j u m < quasiGreedyBase q₀ q₁ m := hm_lt
      omega
    have horb_gt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) m := by
      by_contra! hle
      classical
      have h0 : quasiGreedyBase q₀ q₁ m = 0 := by
        rw [quasiGreedyBase_def, quasiGreedy_def]
        have hnot : ¬ (1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) m) := not_lt.mpr hle
        simp only [hnot, ↓reduceIte]
      rw [ham1] at h0
      exact absurd h0 (by decide)
    set w := List.ofFn (fun i : Fin m ↦ quasiGreedyBase q₀ q₁ i)
    have hw_u : List.ofFn (fun i : Fin m ↦ shift j u i) = w :=
      List.ext_getElem (by simp [w]) fun i hi _ ↦ by
        simp only [List.getElem_ofFn, w]
        exact hm_pref i (by simpa [w] using hi)
    have hshift_jm : shift m (shift j u) = shift (j + m) u := by
      ext1 s; simp [shift_apply, Nat.add_assoc]
    have heval_u := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ (shift j u) m
    rw [hw_u, hshift_jm] at heval_u
    have heval_a := wordEval_add_orbit_quasiGreedy hq₀ hq₁ (x := 1 / q₁) m
    have heval_a' : doubleBaseWordEval q₀ q₁ w +
        PiNat.wordWeight (baseInv q₀ q₁) w * quasiGreedyOrbit q₀ q₁ (1 / q₁) m = 1 / q₁ :=
      heval_a
    have hw_pos : 0 < PiNat.wordWeight (baseInv q₀ q₁) w :=
      PiNat.wordWeight_pos (baseInv_pos hq₀ hq₁) w
    have hw_le : PiNat.wordWeight (baseInv q₀ q₁) w ≤ r := by
      calc PiNat.wordWeight (baseInv q₀ q₁) w
          ≤ (Finset.univ.sup' Finset.univ_nonempty (baseInv q₀ q₁)) ^ w.length :=
            PiNat.wordWeight_le_pow_sup (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) w
        _ ≤ r ^ w.length := pow_le_pow_left₀
            ((baseInv_pos hq₀ hq₁ 0).le.trans (Finset.le_sup' _ (Finset.mem_univ 0)))
            ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ baseInv_le_max q₀ q₁ i) w.length
        _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le (by simpa [w] using hm1)
        _ = r := pow_one r
    have hdiff_eq : doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁ =
        PiNat.wordWeight (baseInv q₀ q₁) w *
          (doubleBaseEval q₀ q₁ (shift (j + m) u) - quasiGreedyOrbit q₀ q₁ (1 / q₁) m) := by
      linarith
    have hge_orb : quasiGreedyOrbit q₀ q₁ (1 / q₁) m ≤ doubleBaseEval q₀ q₁ (shift (j + m) u) := by
      have h0 : 0 ≤ PiNat.wordWeight (baseInv q₀ q₁) w *
          (doubleBaseEval q₀ q₁ (shift (j + m) u) - quasiGreedyOrbit q₀ q₁ (1 / q₁) m) := by
        linarith
      linarith [(mul_nonneg_iff_of_pos_left hw_pos).mp h0]
    refine ⟨m, hm1, hum0, horb_gt.trans_le hge_orb, ?_⟩
    have hdiv_le : (doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁) / r ≤
        (doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁) / PiNat.wordWeight (baseInv q₀ q₁) w :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hjge) hw_pos hw_le
    have hdiv_eq :
        (doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁) / PiNat.wordWeight (baseInv q₀ q₁) w =
          doubleBaseEval q₀ q₁ (shift (j + m) u) - quasiGreedyOrbit q₀ q₁ (1 / q₁) m := by
      rw [hdiff_eq, mul_div_cancel_left₀ _ hw_pos.ne']
    linarith
  intro k hk0
  by_contra! hkge
  obtain ⟨m₁, _, hm₁0, hm₁gt, _⟩ := hstep k hk0 hkge
  set j₁ := k + m₁
  set δ := doubleBaseEval q₀ q₁ (shift j₁ u) - 1 / q₁
  have hδ : 0 < δ := sub_pos.mpr hm₁gt
  have hchain : ∀ n : ℕ, ∃ j : ℕ, u j = 0 ∧
      δ / r ^ n ≤ doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁ := by
    intro n
    induction n with
    | zero => exact ⟨j₁, hm₁0, by simp [δ]⟩
    | succ n ih =>
      obtain ⟨j, hj0, hjle⟩ := ih
      have hjge : 1 / q₁ ≤ doubleBaseEval q₀ q₁ (shift j u) := by
        have hpos : 0 < δ / r ^ n := div_pos hδ (pow_pos hr0 n)
        linarith
      obtain ⟨m, _, hum0, _, hinc⟩ := hstep j hj0 hjge
      refine ⟨j + m, hum0, ?_⟩
      have hdiv : (δ / r ^ n) / r ≤ (doubleBaseEval q₀ q₁ (shift j u) - 1 / q₁) / r :=
        div_le_div_of_nonneg_right hjle hr0.le
      rw [div_div, ← pow_succ] at hdiv
      exact hdiv.trans hinc.le
  have htend : Tendsto (fun n : ℕ ↦ δ * (r⁻¹) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop hδ (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hr0).mpr hr1))
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (1 / (q₁ - 1) - 1 / q₁)).exists
  obtain ⟨j, _, hj⟩ := hchain n
  have hrew : δ / r ^ n = δ * (r⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]
  have hle_max := doubleBaseEval_le hq₀ hq₁ (shift j u)
  linarith

private lemma shift_eval_lt_of_doubleBaseUnivoqueSeq_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {u : ℕ → Fin 2} (hu : DoubleBaseUnivoqueSeq q₀ q₁ u) :
    ∀ k : ℕ, u k = 1 → 1 / (q₀ * (q₁ - 1)) < doubleBaseEval q₀ q₁ (shift k u) := by
  intro k hk1
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have hcomp_u := (doubleBaseUnivoqueSeq_one_sub_iff hq₀ hq₁).mpr hu
  have hk0 : (fun n ↦ 1 - u n) k = 0 := by simp [hk1]
  have hlt := shift_eval_lt_of_doubleBaseUnivoqueSeq_zero hq₁ hq₀ hcomp_u k hk0
  have hsh : shift k (fun n ↦ 1 - u n) = fun m ↦ 1 - shift k u m := rfl
  rw [hsh, doubleBaseEval_sub_one hq₀ hq₁ (shift k u), div_lt_div_iff₀ hq₀_sub hq₀_pos] at hlt
  rw [div_lt_iff₀ (mul_pos hq₀_pos hq₁_sub)]
  nlinarith

/-- Symbolic characterization of `uniqueExpSeqs q₀ q₁` in the overlap regime
`q₁ ≤ q₀ / (q₀ - 1)`. -/
theorem uniqueExpSeqs_eq_setOf {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    uniqueExpSeqs q₀ q₁ = {u : ℕ → Fin 2 | DoubleBaseUnivoqueSeq q₀ q₁ u} := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have h_zero_lt :
      ∀ {p₀ p₁ : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁) (hp : p₁ ≤ p₀ / (p₀ - 1))
        {v : ℕ → Fin 2}, v ∈ uniqueExpSeqs p₀ p₁ → v 0 = 0 →
        toLex v < toLex (quasiGreedyBase p₀ p₁) := by
    intro p₀ p₁ hp₀ hp₁ hp v hv hv0
    have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
    have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁
    have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
    have heval_lt : doubleBaseEval p₀ p₁ v < 1 / p₁ := by
      refine lt_of_le_of_ne ?_ ?_
      · by_contra! hgt
        have hrem : p₁ * doubleBaseEval p₀ p₁ v - 1 ∈ Icc 0 (1 / (p₁ - 1)) := by
          refine ⟨?_, ?_⟩
          · have h1 : 1 ≤ p₁ * doubleBaseEval p₀ p₁ v := by
              rw [one_div] at hgt
              exact (inv_le_iff_one_le_mul₀' hp₁_pos).mp hgt.le
            linarith
          · have hle : doubleBaseEval p₀ p₁ v ≤ 1 / (p₀ * (p₁ - 1)) := by
              rw [doubleBaseEval_eq_step hp₀ hp₁ v, hv0]
              simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
              rw [mul_comm p₀, ← div_div]
              exact div_le_div_of_nonneg_right (doubleBaseEval_le hp₀ hp₁ _) hp₀_pos.le
            have hdiv : doubleBaseEval p₀ p₁ v ≤ 1 / (p₁ - 1) :=
              hle.trans (one_div_le_one_div_of_le hp₁_sub (le_mul_of_one_le_left hp₁_sub.le hp₀.le))
            have hmul := mul_le_mul_of_nonneg_left hdiv hp₁_pos.le
            have hcalc : p₁ * (1 / (p₁ - 1)) - 1 = 1 / (p₁ - 1) := by field_simp; ring
            linarith
        set z := PiNat.prependWord [1] (quasiGreedy p₀ p₁ (p₁ * doubleBaseEval p₀ p₁ v - 1))
        have hz : doubleBaseEval p₀ p₁ z = doubleBaseEval p₀ p₁ v := by
          simp only [z]
          rw [doubleBaseEval_prependWord hp₀ hp₁, doubleBaseEval_quasiGreedy hp₀ hp₁ hp hrem]
          simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_one, Nat.cast_one,
            add_zero, baseVal_one, PiNat.wordWeight_cons, PiNat.wordWeight_nil, mul_one,
            baseInv_one]
          field_simp
          ring
        have heq := congrFun (hv z hz) 0
        have hz0 : z 0 = 1 :=
          PiNat.prependWord_apply_of_lt (w := [(1 : Fin 2)]) (n := 0) (by simp)
        rw [hv0, hz0] at heq
        exact absurd heq (by decide)
      · intro heq
        have hz : doubleBaseEval p₀ p₁ (PiNat.prependWord [1] (fun _ ↦ 0)) =
            doubleBaseEval p₀ p₁ v := by
          rw [doubleBaseEval_prependWord_one_zero, heq]
        have h0 := congrFun (hv _ hz) 0
        have hp0' : PiNat.prependWord [(1 : Fin 2)] (fun _ ↦ 0) 0 = 1 :=
          PiNat.prependWord_apply_of_lt (w := [(1 : Fin 2)]) (n := 0) (by simp)
        rw [hv0, hp0'] at h0
        exact absurd h0 (by decide)
    by_contra hle_lex
    have hle_lex' : toLex (quasiGreedyBase p₀ p₁) ≤ toLex v := le_of_not_gt hle_lex
    rcases eq_or_lt_of_le hle_lex' with heq | hlt
    · have heq' : v = quasiGreedyBase p₀ p₁ := (toLex_inj.mp heq).symm
      rw [heq', doubleBaseEval_quasiGreedyBase hp₀ hp₁ hp] at heval_lt
      exact lt_irrefl _ heval_lt
    · rcases hlt with ⟨m, hm_pref, hm_lt⟩
      have ham0 : quasiGreedyBase p₀ p₁ m = 0 := by
        have h := hm_lt
        change quasiGreedyBase p₀ p₁ m < v m at h
        omega
      have hvm1 : v m = 1 := by
        have h := hm_lt
        change quasiGreedyBase p₀ p₁ m < v m at h
        omega
      have horb_le : quasiGreedyOrbit p₀ p₁ (1 / p₁) m ≤ 1 / p₁ := by
        classical
        by_contra! hgt
        have h1 : quasiGreedyBase p₀ p₁ m = 1 := by
          rw [quasiGreedyBase_def, quasiGreedy_def]
          simp only [hgt, ↓reduceIte]
        rw [ham0] at h1
        exact absurd h1 (by decide)
      have hshift_ge : 1 / p₁ ≤ doubleBaseEval p₀ p₁ (shift m v) := by
        have h0 : shift m v 0 = 1 := by simpa [shift_apply] using hvm1
        rw [doubleBaseEval_eq_step hp₀ hp₁ (shift m v), h0]
        simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
        have hnn : 0 ≤ doubleBaseEval p₀ p₁ (shift 1 (shift m v)) :=
          doubleBaseEval_nonneg hp₀ hp₁ _
        have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval p₀ p₁ (shift 1 (shift m v)) := by linarith
        simpa [one_div] using div_le_div_of_nonneg_right hnum hp₁_pos.le
      set w := List.ofFn (fun i : Fin m ↦ quasiGreedyBase p₀ p₁ i)
      have hw_u : List.ofFn (fun i : Fin m ↦ v i) = w :=
        List.ext_getElem (by simp [w]) fun i hi _ ↦ by
          simp only [List.getElem_ofFn, w]
          exact (hm_pref i (by simpa [w] using hi)).symm
      have heval_u := doubleBaseEval_eq_wordEval_add_shift hp₀ hp₁ v m
      rw [hw_u] at heval_u
      have heval_a := wordEval_add_orbit_quasiGreedy hp₀ hp₁ (x := 1 / p₁) m
      have heval_a' : doubleBaseWordEval p₀ p₁ w +
          PiNat.wordWeight (baseInv p₀ p₁) w * quasiGreedyOrbit p₀ p₁ (1 / p₁) m = 1 / p₁ :=
        heval_a
      have hw_nn : 0 ≤ PiNat.wordWeight (baseInv p₀ p₁) w :=
        PiNat.wordWeight_nonneg (fun i ↦ (baseInv_pos hp₀ hp₁ i).le) w
      have hge_eval : 1 / p₁ ≤ doubleBaseEval p₀ p₁ v := by
        have hmul : PiNat.wordWeight (baseInv p₀ p₁) w * quasiGreedyOrbit p₀ p₁ (1 / p₁) m ≤
            PiNat.wordWeight (baseInv p₀ p₁) w * doubleBaseEval p₀ p₁ (shift m v) :=
          mul_le_mul_of_nonneg_left (horb_le.trans hshift_ge) hw_nn
        linarith
      exact heval_lt.not_ge hge_eval
  ext u
  rw [mem_uniqueExpSeqs_iff, mem_ofPred_eq]
  constructor
  · intro hu k
    have hsk : shift k u ∈ uniqueExpSeqs q₀ q₁ := shift_mem_uniqueExpSeqs hq₀ hq₁ hu k
    have h01 : u k = 0 ∨ u k = 1 := by omega
    rcases h01 with hk0 | hk1
    · exact Or.inl (h_zero_lt hq₀ hq₁ hq hsk (by simpa [shift_apply] using hk0))
    · right
      have hcomp_sk : (fun n ↦ 1 - u n) ∈ uniqueExpSeqs q₁ q₀ :=
        (one_sub_mem_uniqueExpSeqs_iff hq₀ hq₁).mpr hu
      have hsk1 := shift_mem_uniqueExpSeqs hq₁ hq₀ hcomp_sk k
      have hk0' : shift k (fun n ↦ 1 - u n) 0 = 0 := by simp [shift_apply, hk1]
      have hdual := h_zero_lt hq₁ hq₀
        ((base_overlap_iff hq₁).mpr (by linarith [(base_overlap_iff hq₀).mp hq])) hsk1 hk0'
      have hsub_a : (fun n ↦ 1 - quasiLazyBase q₀ q₁ n) = quasiGreedyBase q₁ q₀ := by
        ext1 n
        have h := quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ n
        omega
      have hsh : shift k (fun n ↦ 1 - u n) = fun m ↦ 1 - shift k u m := rfl
      rw [hsh, ← hsub_a, toLex_one_sub_lt_iff] at hdual
      exact hdual
  · intro hu v hv
    by_contra hne
    have hdiff : ∃ k : ℕ, (∀ j < k, u j = v j) ∧ u k ≠ v k := by
      have hk : ∃ n, u n ≠ v n := by
        by_contra! hall
        exact hne (funext hall).symm
      classical
      exact ⟨Nat.find hk, fun j hj ↦ not_ne_iff.mp (Nat.find_min hk hj), Nat.find_spec hk⟩
    obtain ⟨k, hpref, hk_ne⟩ := hdiff
    set w := List.ofFn (fun i : Fin k ↦ u i)
    have hw_v : List.ofFn (fun i : Fin k ↦ v i) = w :=
      List.ext_getElem (by simp [w]) fun i hi _ ↦ by
        simp only [List.getElem_ofFn, w]
        exact (hpref i (by simpa [w] using hi)).symm
    have hev_u := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ u k
    have hev_v := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ v k
    rw [hw_v] at hev_v
    have hw_pos : 0 < PiNat.wordWeight (baseInv q₀ q₁) w :=
      PiNat.wordWeight_pos (baseInv_pos hq₀ hq₁) w
    have hshift_eq : doubleBaseEval q₀ q₁ (shift k u) = doubleBaseEval q₀ q₁ (shift k v) := by
      have h0 : PiNat.wordWeight (baseInv q₀ q₁) w * doubleBaseEval q₀ q₁ (shift k u) =
          PiNat.wordWeight (baseInv q₀ q₁) w * doubleBaseEval q₀ q₁ (shift k v) := by
        linarith
      exact mul_left_cancel₀ hw_pos.ne' h0
    have h01 : u k = 0 ∨ u k = 1 := by omega
    rcases h01 with huk0 | huk1
    · have hvk1 : v k = 1 := by omega
      have hlt_u := shift_eval_lt_of_doubleBaseUnivoqueSeq_zero hq₀ hq₁ hu k huk0
      have hge_v : 1 / q₁ ≤ doubleBaseEval q₀ q₁ (shift k v) := by
        have h0 : shift k v 0 = 1 := by simpa [shift_apply] using hvk1
        rw [doubleBaseEval_eq_step hq₀ hq₁ (shift k v), h0]
        simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
        have hnn : 0 ≤ doubleBaseEval q₀ q₁ (shift 1 (shift k v)) :=
          doubleBaseEval_nonneg hq₀ hq₁ _
        have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval q₀ q₁ (shift 1 (shift k v)) := by linarith
        simpa [one_div] using div_le_div_of_nonneg_right hnum hq₁_pos.le
      linarith
    · have hvk0 : v k = 0 := by omega
      have hgt_u := shift_eval_lt_of_doubleBaseUnivoqueSeq_one hq₀ hq₁ hu k huk1
      have hle_v : doubleBaseEval q₀ q₁ (shift k v) ≤ 1 / (q₀ * (q₁ - 1)) := by
        have h0 : shift k v 0 = 0 := by simpa [shift_apply] using hvk0
        rw [doubleBaseEval_eq_step hq₀ hq₁ (shift k v), h0]
        simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
        rw [mul_comm q₀, ← div_div]
        exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀ hq₁ _) hq₀_pos.le
      linarith

/-- Strict monotonicity of `doubleBaseEval q₀ q₁` on `uniqueExpSeqs q₀ q₁` with respect to `toLex`
in the overlap regime `q₁ ≤ q₀ / (q₀ - 1)`. -/
theorem doubleBaseEval_strictMonoOn_uniqueExpSeqs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    StrictMonoOn (fun x : Lex (ℕ → Fin 2) ↦ doubleBaseEval q₀ q₁ (ofLex x))
      (ofLex ⁻¹' uniqueExpSeqs q₀ q₁) := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  intro x hx y hy hxy
  rcases hxy with ⟨k, hpref, hk⟩
  have hxk0 : ofLex x k = 0 := by
    have h := hk
    change ofLex x k < ofLex y k at h
    omega
  have hyk1 : ofLex y k = 1 := by
    have h := hk
    change ofLex x k < ofLex y k at h
    omega
  have hx_seq : DoubleBaseUnivoqueSeq q₀ q₁ (ofLex x) := by
    rwa [mem_preimage, uniqueExpSeqs_eq_setOf hq₀ hq₁ hq, mem_ofPred_eq] at hx
  have hy_seq : DoubleBaseUnivoqueSeq q₀ q₁ (ofLex y) := by
    rwa [mem_preimage, uniqueExpSeqs_eq_setOf hq₀ hq₁ hq, mem_ofPred_eq] at hy
  set w := List.ofFn (fun i : Fin k ↦ ofLex x i)
  have hwy : List.ofFn (fun i : Fin k ↦ ofLex y i) = w :=
    List.ext_getElem (by simp [w]) fun i hi _ ↦ by
      simp only [List.getElem_ofFn, w]
      exact (hpref i (by simpa [w] using hi)).symm
  have hev_x := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ (ofLex x) k
  have hev_y := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ (ofLex y) k
  rw [hwy] at hev_y
  have hw_pos : 0 < PiNat.wordWeight (baseInv q₀ q₁) w :=
    PiNat.wordWeight_pos (baseInv_pos hq₀ hq₁) w
  have hx_lt : doubleBaseEval q₀ q₁ (shift k (ofLex x)) < 1 / q₁ :=
    shift_eval_lt_of_doubleBaseUnivoqueSeq_zero hq₀ hq₁ hx_seq k hxk0
  have hy_ge : 1 / q₁ ≤ doubleBaseEval q₀ q₁ (shift k (ofLex y)) := by
    have h0 : shift k (ofLex y) 0 = 1 := by simpa [shift_apply] using hyk1
    rw [doubleBaseEval_eq_step hq₀ hq₁ (shift k (ofLex y)), h0]
    simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
    have hnn : 0 ≤ doubleBaseEval q₀ q₁ (shift 1 (shift k (ofLex y))) :=
      doubleBaseEval_nonneg hq₀ hq₁ _
    have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval q₀ q₁ (shift 1 (shift k (ofLex y))) := by linarith
    simpa [one_div] using div_le_div_of_nonneg_right hnum hq₁_pos.le
  dsimp only
  rw [hev_x, hev_y]
  nlinarith

/-- Monotonicity of `x ↦ quasiGreedy q₀ q₁ x` in `x` for all `1 < q₀, 1 < q₁`. -/
theorem quasiGreedy_mono_right {q₀ q₁ x y : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (hxy : x ≤ y) :
    toLex (quasiGreedy q₀ q₁ x) ≤ toLex (quasiGreedy q₀ q₁ y) := by
  by_contra! hlt
  rcases hlt with ⟨k, hpref, hk⟩
  have hxk1 : quasiGreedy q₀ q₁ x k = 1 := by
    have h := hk
    change quasiGreedy q₀ q₁ y k < quasiGreedy q₀ q₁ x k at h
    omega
  have hyk0 : quasiGreedy q₀ q₁ y k = 0 := by
    have h := hk
    change quasiGreedy q₀ q₁ y k < quasiGreedy q₀ q₁ x k at h
    omega
  have horb_le : ∀ j ≤ k, quasiGreedyOrbit q₀ q₁ x j ≤ quasiGreedyOrbit q₀ q₁ y j := by
    intro j hj
    induction j with
    | zero => simpa using hxy
    | succ j ih =>
      have hj_lt : j < k := Nat.lt_of_succ_le hj
      have hdigit : quasiGreedy q₀ q₁ x j = quasiGreedy q₀ q₁ y j := (hpref j hj_lt).symm
      rw [quasiGreedyOrbit_succ, quasiGreedyOrbit_succ, ← hdigit]
      have hih := ih hj_lt.le
      rcases (by omega : quasiGreedy q₀ q₁ x j = 0 ∨ quasiGreedy q₀ q₁ x j = 1) with h0 | h1
      · simp only [h0, expandingBranch_zero]
        exact mul_le_mul_of_nonneg_left hih (zero_lt_one.trans hq₀).le
      · simp only [h1, expandingBranch_one]
        linarith [mul_le_mul_of_nonneg_left hih (zero_lt_one.trans hq₁).le]
  have hgt_x : 1 / q₁ < quasiGreedyOrbit q₀ q₁ x k := by
    classical
    by_contra! hle
    have h0 : quasiGreedy q₀ q₁ x k = 0 := by
      rw [quasiGreedy_def]
      have hnot : ¬ (1 / q₁ < quasiGreedyOrbit q₀ q₁ x k) := not_lt.mpr hle
      simp only [hnot, ↓reduceIte]
    rw [hxk1] at h0
    exact absurd h0 (by decide)
  have hgt_y : 1 / q₁ < quasiGreedyOrbit q₀ q₁ y k := hgt_x.trans_le (horb_le k le_rfl)
  classical
  have hy1 : quasiGreedy q₀ q₁ y k = 1 := by
    rw [quasiGreedy_def]
    simp only [hgt_y, ↓reduceIte]
  rw [hyk0] at hy1
  exact absurd hy1 (by decide)

/-- Monotonicity of `quasiGreedyBase q₀ q₁` in `(q₀, q₁)` whenever `(q₀, q₁)` lies in the
overlap regime `q₁ ≤ q₀ / (q₀ - 1)`. -/
theorem quasiGreedyBase_le_of_le {q₀ q₁ q'₀ q'₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hq'₀ : 1 < q'₀) (hq'₁ : 1 < q'₁)
    (hle₀ : q₀ ≤ q'₀) (hle₁ : q₁ ≤ q'₁) :
    toLex (quasiGreedyBase q₀ q₁) ≤ toLex (quasiGreedyBase q'₀ q'₁) := by
  have ha0 : quasiGreedyBase q₀ q₁ 0 = 0 := quasiGreedyBase_zero q₀ q₁
  have ha1 : quasiGreedyBase q₀ q₁ 1 = 1 := quasiGreedyBase_one hq₀ hq₁
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq'₁_pos : 0 < q'₁ := zero_lt_one.trans hq'₁
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hterm_le : ∀ k : ℕ,
      q'₁ * (((quasiGreedyBase q₀ q₁ k).val : ℝ) /
        ∏ j ∈ Finset.range (k + 1), baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ j)) ≤
      q₁ * (((quasiGreedyBase q₀ q₁ k).val : ℝ) /
        ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j)) := by
    intro k
    rcases k with _ | _ | k
    · simp [ha0]
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, ha0, ha1,
        baseVal_zero, baseVal_one, Fin.val_one, Nat.cast_one]
      have h1' : q'₁ * (1 / (q'₀ * q'₁)) = 1 / q'₀ := by field_simp
      have h1 : q₁ * (1 / (q₀ * q₁)) = 1 / q₀ := by field_simp
      rw [h1', h1]
      exact one_div_le_one_div_of_le hq₀_pos hle₀
    · have hsplit' :
          ∏ j ∈ Finset.range (k + 3), baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ j) =
            q'₀ * q'₁ *
              ∏ j ∈ Finset.range (k + 1), baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (j + 2)) := by
        rw [Finset.prod_range_succ', Finset.prod_range_succ', ha0, ha1, baseVal_zero, baseVal_one]
        ring
      have hsplit :
          ∏ j ∈ Finset.range (k + 3), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) =
            q₀ * q₁ *
              ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)) := by
        rw [Finset.prod_range_succ', Finset.prod_range_succ', ha0, ha1, baseVal_zero, baseVal_one]
        ring
      rw [hsplit', hsplit]
      have hprod_le :
          ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)) ≤
            ∏ j ∈ Finset.range (k + 1), baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (j + 2)) := by
        have hprod_gen : ∀ n : ℕ,
            0 ≤ ∏ j ∈ Finset.range n, baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)) ∧
            ∏ j ∈ Finset.range n, baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)) ≤
              ∏ j ∈ Finset.range n, baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (j + 2)) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hterm_nn : 0 ≤ baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (n + 2)) :=
              (baseVal_pos hq₀_pos hq₁_pos _).le
            have hterm_le : baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (n + 2)) ≤
                baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (n + 2)) := by
              rcases (by omega : quasiGreedyBase q₀ q₁ (n + 2) = 0 ∨
                  quasiGreedyBase q₀ q₁ (n + 2) = 1) with h0 | h1
              · simpa [h0] using hle₀
              · simpa [h1] using hle₁
            exact ⟨mul_nonneg ih.1 hterm_nn,
              mul_le_mul ih.2 hterm_le hterm_nn
                (Finset.prod_nonneg fun j _ ↦
                  (baseVal_pos (zero_lt_one.trans hq'₀) (zero_lt_one.trans hq'₁) _).le)⟩
        exact (hprod_gen (k + 1)).2
      have hprod_pos :
          0 < ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)) :=
        Finset.prod_pos fun j _ ↦ baseVal_pos hq₀_pos hq₁_pos _
      have hfull_le :
          q₀ * ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)) ≤
            q'₀ * ∏ j ∈ Finset.range (k + 1), baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (j + 2)) :=
        mul_le_mul hle₀ hprod_le hprod_pos.le (zero_lt_one.trans hq'₀).le
      have hcancel' :
          q'₁ * (((quasiGreedyBase q₀ q₁ (k + 2)).val : ℝ) /
            (q'₀ * q'₁ *
              ∏ j ∈ Finset.range (k + 1), baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (j + 2)))) =
            ((quasiGreedyBase q₀ q₁ (k + 2)).val : ℝ) /
              (q'₀ * ∏ j ∈ Finset.range (k + 1),
                baseVal q'₀ q'₁ (quasiGreedyBase q₀ q₁ (j + 2))) := by
        field_simp
      have hcancel :
          q₁ * (((quasiGreedyBase q₀ q₁ (k + 2)).val : ℝ) /
            (q₀ * q₁ *
              ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2)))) =
            ((quasiGreedyBase q₀ q₁ (k + 2)).val : ℝ) /
              (q₀ * ∏ j ∈ Finset.range (k + 1),
                baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ (j + 2))) := by
        field_simp
      rw [hcancel', hcancel]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hq₀_pos hprod_pos) hfull_le
  have hmul_le :
      q'₁ * doubleBaseEval q'₀ q'₁ (quasiGreedyBase q₀ q₁) ≤
        q₁ * doubleBaseEval q₀ q₁ (quasiGreedyBase q₀ q₁) := by
    rw [doubleBaseEval_def, doubleBaseEval_def, ← tsum_mul_left, ← tsum_mul_left]
    exact ((summable_doubleBaseEval_term hq'₀ hq'₁ _).mul_left q'₁).tsum_le_tsum hterm_le
      ((summable_doubleBaseEval_term hq₀ hq₁ _).mul_left q₁)
  rw [doubleBaseEval_quasiGreedyBase hq₀ hq₁ hq, mul_one_div_cancel hq₁_pos.ne'] at hmul_le
  have heval_le : doubleBaseEval q'₀ q'₁ (quasiGreedyBase q₀ q₁) ≤ 1 / q'₁ := by
    rw [le_div_iff₀ hq'₁_pos, mul_comm]
    exact hmul_le
  refine (toLex_le_quasiGreedy hq'₀ hq'₁ rfl
      (not_eventuallyZero_quasiGreedyBase hq₀ hq₁ hq)).trans ?_
  exact quasiGreedy_mono_right hq'₀ hq'₁ heval_le

/-- Antitonicity of `quasiLazyBase q₀ q₁` in `(q₀, q₁)` whenever `(q₀, q₁)` lies in the
overlap regime `q₁ ≤ q₀ / (q₀ - 1)`. -/
theorem quasiLazyBase_le_of_le {q₀ q₁ q'₀ q'₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) (hq'₀ : 1 < q'₀) (hq'₁ : 1 < q'₁)
    (hle₀ : q₀ ≤ q'₀) (hle₁ : q₁ ≤ q'₁) :
    toLex (quasiLazyBase q'₀ q'₁) ≤ toLex (quasiLazyBase q₀ q₁) := by
  have hsub : (fun n ↦ 1 - quasiGreedyBase q₁ q₀ n) = quasiLazyBase q₀ q₁ := by
    ext1 n; exact (quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ n).symm
  have hsub' : (fun n ↦ 1 - quasiGreedyBase q'₁ q'₀ n) = quasiLazyBase q'₀ q'₁ := by
    ext1 n; exact (quasiLazyBase_eq_sub_quasiGreedyBase hq'₀ hq'₁ n).symm
  rw [← hsub, ← hsub', toLex_one_sub_le_iff]
  exact quasiGreedyBase_le_of_le hq₁ hq₀
    ((base_overlap_iff hq₁).mpr (by linarith [(base_overlap_iff hq₀).mp hq])) hq'₁ hq'₀ hle₁ hle₀

/-- Outside the overlap regime (`q₀ / (q₀ - 1) < q₁`), every binary sequence has a unique
`(q₀, q₁)`-expansion: `uniqueExpSeqs q₀ q₁ = univ`. -/
theorem uniqueExpSeqs_eq_univ_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₀ / (q₀ - 1) < q₁) :
    uniqueExpSeqs q₀ q₁ = univ := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have hgap : 1 / (q₀ * (q₁ - 1)) < 1 / q₁ := by
    rw [div_lt_div_iff₀ (mul_pos hq₀_pos hq₁_sub) hq₁_pos]
    rw [div_lt_iff₀ hq₀_sub] at hq
    nlinarith
  have hinj : Function.Injective (doubleBaseEval q₀ q₁) := by
    intro x y hxy
    have hshift : ∀ k : ℕ, doubleBaseEval q₀ q₁ (shift k x) = doubleBaseEval q₀ q₁ (shift k y) ∧
        x k = y k := by
      intro k
      induction k with
      | zero =>
        have hxy0 : doubleBaseEval q₀ q₁ (shift 0 x) = doubleBaseEval q₀ q₁ (shift 0 y) := by
          simpa using hxy
        refine ⟨hxy0, ?_⟩
        by_contra hne
        have hcase : (x 0 = 0 ∧ y 0 = 1) ∨ (x 0 = 1 ∧ y 0 = 0) := by omega
        rcases hcase with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
        · have hx_le : doubleBaseEval q₀ q₁ x ≤ 1 / (q₀ * (q₁ - 1)) := by
            rw [doubleBaseEval_eq_step hq₀ hq₁ x, hx0]
            simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
            rw [mul_comm q₀, ← div_div]
            exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀ hq₁ _) hq₀_pos.le
          have hy_ge : 1 / q₁ ≤ doubleBaseEval q₀ q₁ y := by
            rw [doubleBaseEval_eq_step hq₀ hq₁ y, hy0]
            simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
            have hnn : 0 ≤ doubleBaseEval q₀ q₁ (shift 1 y) := doubleBaseEval_nonneg hq₀ hq₁ _
            have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval q₀ q₁ (shift 1 y) := by linarith
            simpa [one_div] using div_le_div_of_nonneg_right hnum hq₁_pos.le
          linarith
        · have hy_le : doubleBaseEval q₀ q₁ y ≤ 1 / (q₀ * (q₁ - 1)) := by
            rw [doubleBaseEval_eq_step hq₀ hq₁ y, hy0]
            simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
            rw [mul_comm q₀, ← div_div]
            exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀ hq₁ _) hq₀_pos.le
          have hx_ge : 1 / q₁ ≤ doubleBaseEval q₀ q₁ x := by
            rw [doubleBaseEval_eq_step hq₀ hq₁ x, hx0]
            simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
            have hnn : 0 ≤ doubleBaseEval q₀ q₁ (shift 1 x) := doubleBaseEval_nonneg hq₀ hq₁ _
            have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval q₀ q₁ (shift 1 x) := by linarith
            simpa [one_div] using div_le_div_of_nonneg_right hnum hq₁_pos.le
          linarith
      | succ k ih =>
        have hsh_eq : doubleBaseEval q₀ q₁ (shift (k + 1) x) =
            doubleBaseEval q₀ q₁ (shift (k + 1) y) := by
          have hsx : shift 1 (shift k x) = shift (k + 1) x := by
            ext1 m; simp [shift_apply, Nat.add_assoc, Nat.add_comm 1 m]
          have hsy : shift 1 (shift k y) = shift (k + 1) y := by
            ext1 m; simp [shift_apply, Nat.add_assoc, Nat.add_comm 1 m]
          rw [← hsx, ← hsy, doubleBaseEval_shift_one_eq_expandingBranch hq₀ hq₁,
            doubleBaseEval_shift_one_eq_expandingBranch hq₀ hq₁, ih.1]
          have hx0 : shift k x 0 = x k := by simp [shift_apply]
          have hy0 : shift k y 0 = y k := by simp [shift_apply]
          rw [hx0, hy0, ih.2]
        refine ⟨hsh_eq, ?_⟩
        by_contra hne
        have hcase : (x (k + 1) = 0 ∧ y (k + 1) = 1) ∨ (x (k + 1) = 1 ∧ y (k + 1) = 0) := by
          omega
        rcases hcase with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
        · have hx_le : doubleBaseEval q₀ q₁ (shift (k + 1) x) ≤ 1 / (q₀ * (q₁ - 1)) := by
            have h0 : shift (k + 1) x 0 = 0 := by simpa [shift_apply] using hx0
            rw [doubleBaseEval_eq_step hq₀ hq₁ (shift (k + 1) x), h0]
            simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
            rw [mul_comm q₀, ← div_div]
            exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀ hq₁ _) hq₀_pos.le
          have hy_ge : 1 / q₁ ≤ doubleBaseEval q₀ q₁ (shift (k + 1) y) := by
            have h0 : shift (k + 1) y 0 = 1 := by simpa [shift_apply] using hy0
            rw [doubleBaseEval_eq_step hq₀ hq₁ (shift (k + 1) y), h0]
            simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
            have hnn : 0 ≤ doubleBaseEval q₀ q₁ (shift 1 (shift (k + 1) y)) :=
              doubleBaseEval_nonneg hq₀ hq₁ _
            have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval q₀ q₁ (shift 1 (shift (k + 1) y)) := by
              linarith
            simpa [one_div] using div_le_div_of_nonneg_right hnum hq₁_pos.le
          linarith
        · have hy_le : doubleBaseEval q₀ q₁ (shift (k + 1) y) ≤ 1 / (q₀ * (q₁ - 1)) := by
            have h0 : shift (k + 1) y 0 = 0 := by simpa [shift_apply] using hy0
            rw [doubleBaseEval_eq_step hq₀ hq₁ (shift (k + 1) y), h0]
            simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
            rw [mul_comm q₀, ← div_div]
            exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀ hq₁ _) hq₀_pos.le
          have hx_ge : 1 / q₁ ≤ doubleBaseEval q₀ q₁ (shift (k + 1) x) := by
            have h0 : shift (k + 1) x 0 = 1 := by simpa [shift_apply] using hx0
            rw [doubleBaseEval_eq_step hq₀ hq₁ (shift (k + 1) x), h0]
            simp only [Fin.val_one, Nat.cast_one, baseVal_one, one_div]
            have hnn : 0 ≤ doubleBaseEval q₀ q₁ (shift 1 (shift (k + 1) x)) :=
              doubleBaseEval_nonneg hq₀ hq₁ _
            have hnum : (1 : ℝ) ≤ 1 + doubleBaseEval q₀ q₁ (shift 1 (shift (k + 1) x)) := by
              linarith
            simpa [one_div] using div_le_div_of_nonneg_right hnum hq₁_pos.le
          linarith
    exact funext fun n ↦ (hshift n).2
  ext x
  exact ⟨fun _ ↦ trivial, fun _ y hy ↦ hinj hy⟩

/-- Monotonicity of the symbolic unique-expansion set `U_{q₀, q₁}` in `(q₀, q₁)` for all
`1 < q₀ ≤ q'₀` and `1 < q₁ ≤ q'₁`. -/
theorem univoque_base_mono {q₀ q₁ q'₀ q'₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq'₀ : 1 < q'₀) (hq'₁ : 1 < q'₁) (hle₀ : q₀ ≤ q'₀) (hle₁ : q₁ ≤ q'₁) :
    uniqueExpSeqs q₀ q₁ ⊆ uniqueExpSeqs q'₀ q'₁ := by
  rcases le_or_gt q'₁ (q'₀ / (q'₀ - 1)) with hle' | hgt'
  · have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
    have hq'₀_sub : 0 < q'₀ - 1 := sub_pos.mpr hq'₀
    have hq : q₁ ≤ q₀ / (q₀ - 1) := by
      have hdiv : q'₀ / (q'₀ - 1) ≤ q₀ / (q₀ - 1) := by
        rw [div_le_div_iff₀ hq'₀_sub hq₀_sub]
        nlinarith
      exact hle₁.trans (hle'.trans hdiv)
    rw [uniqueExpSeqs_eq_setOf hq₀ hq₁ hq, uniqueExpSeqs_eq_setOf hq'₀ hq'₁ hle']
    intro u hu k
    rcases hu k with hlt | hgt
    · exact Or.inl (hlt.trans_le (quasiGreedyBase_le_of_le hq₀ hq₁ hq hq'₀ hq'₁ hle₀ hle₁))
    · exact Or.inr ((quasiLazyBase_le_of_le hq₀ hq₁ hq hq'₀ hq'₁ hle₀ hle₁).trans_lt hgt)
  · rw [uniqueExpSeqs_eq_univ_of_gt hq'₀ hq'₁ hgt']
    exact subset_univ _

/-- Strict ordering $\pi_{q_0, q_1}(\mathbf{a}_{q_0, q_1}) < \pi_{q_0, q_1}(\mathbf{b}_{q_0, q_1})$
for $1 < q_0$, $1 < q_1$, and $q_1 < q_0 / (q_0 - 1)$. -/
theorem doubleBaseEval_quasiGreedyBase_lt_doubleBaseEval_quasiLazyBase {q₀ q₁ : ℝ}
    (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (hq : q₁ < q₀ / (q₀ - 1)) :
    doubleBaseEval q₀ q₁ (quasiGreedyBase q₀ q₁) <
      doubleBaseEval q₀ q₁ (quasiLazyBase q₀ q₁) := by
  rw [doubleBaseEval_quasiGreedyBase hq₀ hq₁ hq.le, doubleBaseEval_quasiLazyBase hq₀ hq₁ hq.le]
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  rw [div_lt_div_iff₀ hq₁_pos (mul_pos hq₀_pos hq₁_sub)]
  rw [lt_div_iff₀ hq₀_sub] at hq
  nlinarith

/-- In the strict overlap regime `q₁ < q₀ / (q₀ - 1)`, no interior sequence `u ∈ U_{q₀, q₁}`
(other than `0^\infty` and `1^\infty`) can end in `0^\infty` or `1^\infty`. -/
theorem not_eventuallyZero_not_eventuallyOne_of_mem_uniqueExpSeqs_interior {q₀ q₁ : ℝ}
    (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (hq : q₁ < q₀ / (q₀ - 1))
    {u : ℕ → Fin 2} (hu : u ∈ uniqueExpSeqs q₀ q₁)
    (hu0 : u ≠ fun _ ↦ 0) (hu1 : u ≠ fun _ ↦ 1) :
    ¬ EventuallyZero u ∧ ¬ EventuallyOne u := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have hu_spec : DoubleBaseUnivoqueSeq q₀ q₁ u := by
    rwa [uniqueExpSeqs_eq_setOf hq₀ hq₁ hq.le, mem_ofPred_eq] at hu
  have hno_ez : ∀ v : ℕ → Fin 2, v ∈ uniqueExpSeqs q₀ q₁ → v ≠ (fun _ ↦ 0) →
      ¬ EventuallyZero v := by
    intro v hv hv0 ⟨N, hN⟩
    have hpos : ∃ k, v k = 1 := by
      by_contra! hall
      exact hv0 (funext fun k ↦ by have := hall k; omega)
    let _ : DecidablePred (fun k ↦ v k = 1) := Classical.decPred _
    have hex_last : ∃ k : ℕ, v k = 1 ∧ ∀ m > k, v m = 0 := by
      have hfin : (Finset.filter (fun k ↦ v k = 1) (Finset.range N)).Nonempty := by
        obtain ⟨k, hk⟩ := hpos
        have hkN : k < N := by
          by_contra! hge
          have h0 := hN k hge
          rw [hk] at h0
          exact absurd h0 (by decide)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hk⟩⟩
      set k := (Finset.filter (fun j ↦ v j = 1) (Finset.range N)).max' hfin
      have hk_mem := Finset.max'_mem (Finset.filter (fun j ↦ v j = 1) (Finset.range N)) hfin
      rw [Finset.mem_filter] at hk_mem
      refine ⟨k, hk_mem.2, fun m hm ↦ ?_⟩
      by_cases hmN : m < N
      · by_contra hm1
        have hm_val : v m = 1 := by omega
        have hm_le := Finset.le_max' (Finset.filter (fun j ↦ v j = 1) (Finset.range N)) m
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hm_val⟩)
        omega
      · exact hN m (not_lt.mp hmN)
    obtain ⟨k, hk1, hk_after⟩ := hex_last
    have hv_spec : DoubleBaseUnivoqueSeq q₀ q₁ v := by
      rwa [uniqueExpSeqs_eq_setOf hq₀ hq₁ hq.le, mem_ofPred_eq] at hv
    have hgt := shift_eval_lt_of_doubleBaseUnivoqueSeq_one hq₀ hq₁ hv_spec k hk1
    have hsk_val : doubleBaseEval q₀ q₁ (shift k v) = 1 / q₁ := by
      have heq : shift k v = PiNat.prependWord [1] (fun _ ↦ 0) := by
        ext1 m
        rcases m with _ | m
        · simp [shift_apply, hk1, PiNat.prependWord_apply_of_lt (w := [(1 : Fin 2)]) (n := 0)]
        · have hm0 := hk_after (k + (m + 1)) (by omega)
          simp [shift_apply, hm0, PiNat.prependWord_apply_of_le (w := [(1 : Fin 2)]) (n := m + 1)]
      rw [heq, doubleBaseEval_prependWord_one_zero]
    have hgap : 1 / q₁ < 1 / (q₀ * (q₁ - 1)) := by
      rw [div_lt_div_iff₀ hq₁_pos (mul_pos hq₀_pos hq₁_sub)]
      rw [lt_div_iff₀ (sub_pos.mpr hq₀)] at hq
      nlinarith
    linarith
  refine ⟨hno_ez u hu hu0, fun hu_eo ↦ ?_⟩
  have hcomp_mem : (fun n ↦ 1 - u n) ∈ uniqueExpSeqs q₁ q₀ :=
    (one_sub_mem_uniqueExpSeqs_iff hq₀ hq₁).mpr hu
  have hcomp_ne0 : (fun n ↦ 1 - u n) ≠ fun _ ↦ 0 := by
    intro h
    apply hu1
    ext1 n
    have hn := congrFun h n
    omega
  have hq_sym : q₀ < q₁ / (q₁ - 1) := by
    rw [lt_div_iff₀ hq₁_sub]
    rw [lt_div_iff₀ (sub_pos.mpr hq₀)] at hq
    linarith
  have hno_ez' : ∀ v : ℕ → Fin 2, v ∈ uniqueExpSeqs q₁ q₀ → v ≠ (fun _ ↦ 0) →
      ¬ EventuallyZero v := by
    intro v hv hv0 ⟨N, hN⟩
    have hpos : ∃ k, v k = 1 := by
      by_contra! hall
      exact hv0 (funext fun k ↦ by have := hall k; omega)
    let _ : DecidablePred (fun k ↦ v k = 1) := Classical.decPred _
    have hex_last : ∃ k : ℕ, v k = 1 ∧ ∀ m > k, v m = 0 := by
      have hfin : (Finset.filter (fun k ↦ v k = 1) (Finset.range N)).Nonempty := by
        obtain ⟨k, hk⟩ := hpos
        have hkN : k < N := by
          by_contra! hge
          have h0 := hN k hge
          rw [hk] at h0
          exact absurd h0 (by decide)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hk⟩⟩
      set k := (Finset.filter (fun j ↦ v j = 1) (Finset.range N)).max' hfin
      have hk_mem := Finset.max'_mem (Finset.filter (fun j ↦ v j = 1) (Finset.range N)) hfin
      rw [Finset.mem_filter] at hk_mem
      refine ⟨k, hk_mem.2, fun m hm ↦ ?_⟩
      by_cases hmN : m < N
      · by_contra hm1
        have hm_val : v m = 1 := by omega
        have hm_le := Finset.le_max' (Finset.filter (fun j ↦ v j = 1) (Finset.range N)) m
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hm_val⟩)
        omega
      · exact hN m (not_lt.mp hmN)
    obtain ⟨k, hk1, hk_after⟩ := hex_last
    have hv_spec : DoubleBaseUnivoqueSeq q₁ q₀ v := by
      rwa [uniqueExpSeqs_eq_setOf hq₁ hq₀ hq_sym.le, mem_ofPred_eq] at hv
    have hgt := shift_eval_lt_of_doubleBaseUnivoqueSeq_one hq₁ hq₀ hv_spec k hk1
    have hsk_val : doubleBaseEval q₁ q₀ (shift k v) = 1 / q₀ := by
      have heq : shift k v = PiNat.prependWord [1] (fun _ ↦ 0) := by
        ext1 m
        rcases m with _ | m
        · simp [shift_apply, hk1, PiNat.prependWord_apply_of_lt (w := [(1 : Fin 2)]) (n := 0)]
        · have hm0 := hk_after (k + (m + 1)) (by omega)
          simp [shift_apply, hm0, PiNat.prependWord_apply_of_le (w := [(1 : Fin 2)]) (n := m + 1)]
      rw [heq, doubleBaseEval_prependWord_one_zero]
    have hgap : 1 / q₀ < 1 / (q₁ * (q₀ - 1)) := by
      rw [div_lt_div_iff₀ hq₀_pos (mul_pos hq₁_pos (sub_pos.mpr hq₀))]
      rw [lt_div_iff₀ (sub_pos.mpr hq₀)] at hq
      nlinarith
    linarith
  exact hno_ez' _ hcomp_mem hcomp_ne0 (eventuallyZero_one_sub_iff.mpr hu_eo)

/-- Perturbation dichotomy for `(q₀, q₁)` near `(q₀, q₁)`:
1. For `quasiGreedyBase q₀ q₁`: either `quasiGreedyOrbit q₀ q₁ (1 / q₁) (n + 1) ≠ 1 / q₁` for
   all `n ≥ 1` (in which case `(q'₀, q'₁) ↦ quasiGreedyBase q'₀ q'₁` is continuous at `(q₀, q₁)`),
   or `quasiGreedyBase q₀ q₁` is purely periodic `k ↦ a (k % m)` with `1 ≤ m` minimal.
2. Symmetrically for `quasiLazyBase q₀ q₁`: either
   `quasiLazyOrbit q₀ q₁ (1 / (q₀ * (q₁ - 1))) (n + 1) ≠ 1 / (q₀ * (q₁ - 1))` for all `n ≥ 1`
   (and `(q'₀, q'₁) ↦ quasiLazyBase q'₀ q'₁` is continuous at `(q₀, q₁)`), or `quasiLazyBase q₀ q₁`
   is purely periodic with `1 ≤ m` minimal. -/
theorem doubleBase_perturbation_dichotomy {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ((∀ n ≥ 1, quasiGreedyOrbit q₀ q₁ (1 / q₁) n ≠ 1 / q₁) ∧
        ContinuousAt (fun p : ℝ × ℝ ↦ quasiGreedyBase p.1 p.2) (q₀, q₁)) ∨
      (∃ m ≥ 1,
        (∀ k : ℕ, quasiGreedyBase q₀ q₁ k = quasiGreedyBase q₀ q₁ (k % m)) ∧
        ∀ m' ∈ Ico 1 m, ¬ ∀ k : ℕ, quasiGreedyBase q₀ q₁ k = quasiGreedyBase q₀ q₁ (k % m')) := by
  by_cases hhit : ∃ n ≥ 1, quasiGreedyOrbit q₀ q₁ (1 / q₁) n = 1 / q₁
  · right
    classical
    let m := Nat.find hhit
    have hm1 : 1 ≤ m := (Nat.find_spec hhit).1
    have hmeq : quasiGreedyOrbit q₀ q₁ (1 / q₁) m = 1 / q₁ := (Nat.find_spec hhit).2
    have hstep_m : ∀ k : ℕ, quasiGreedyOrbit q₀ q₁ (1 / q₁) (k + m) =
        quasiGreedyOrbit q₀ q₁ (1 / q₁) k := by
      intro k
      rw [quasiGreedyOrbit_def, quasiGreedyOrbit_def, add_comm k m, Function.iterate_add_apply]
      have hsub : (quasiGreedyStep q₀ q₁)^[m] (1 / q₁) = 1 / q₁ := by
        rw [← quasiGreedyOrbit_def]
        exact hmeq
      rw [← Function.iterate_add_apply, add_comm m k, Function.iterate_add_apply, hsub]
    have hper : ∀ k : ℕ, quasiGreedyBase q₀ q₁ k = quasiGreedyBase q₀ q₁ (k % m) := by
      intro k
      have hdiv := Nat.div_add_mod k m
      have hrec : ∀ q : ℕ,
          quasiGreedyBase q₀ q₁ (m * q + k % m) = quasiGreedyBase q₀ q₁ (k % m) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [mul_add, mul_one, add_assoc, add_comm m (k % m), ← add_assoc,
            quasiGreedyBase_def, quasiGreedy_def, hstep_m, ← quasiGreedy_def,
            ← quasiGreedyBase_def, ih]
      simpa [hdiv] using hrec (k / m)
    refine ⟨m, hm1, hper, fun m' hm' hper' ↦ ?_⟩
    have hm'_pos : 1 ≤ m' := hm'.1
    have hm'_lt : m' < m := hm'.2
    have hnot : quasiGreedyOrbit q₀ q₁ (1 / q₁) m' ≠ 1 / q₁ :=
      fun heq ↦ Nat.find_min hhit hm'_lt ⟨hm'_pos, heq⟩
    set w := List.ofFn (fun i : Fin m' ↦ quasiGreedyBase q₀ q₁ i)
    have hstep_block : ∀ n : ℕ,
        doubleBaseWordEval q₀ q₁ w +
          PiNat.wordWeight (baseInv q₀ q₁) w *
            quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m') =
          quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m') := by
      intro n
      have hiter : ∀ j ≤ m',
          doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i)) +
            PiNat.wordWeight (baseInv q₀ q₁)
                (List.ofFn (fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i)) *
              quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m' + j) =
            quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m') := by
        intro j _
        induction j with
        | zero => simp
        | succ j ihj =>
          have hcast :
              (List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i.castSucc) =
                List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i := rfl
          have hper_idx : quasiGreedyBase q₀ q₁ (n * m' + j) = quasiGreedyBase q₀ q₁ j := by
            rw [hper' (n * m' + j), hper' j, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
          rw [List.ofFn_succ', List.concat_eq_append, doubleBaseWordEval_append,
            PiNat.wordWeight_append, hcast, Fin.val_last, ← Nat.add_assoc,
            quasiGreedyOrbit_succ, ← quasiGreedyBase_def, hper_idx]
          simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, add_zero,
            PiNat.wordWeight_cons, PiNat.wordWeight_nil, mul_one, baseInv_def, expandingBranch_def]
          have hb : baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) ≠ 0 :=
            (baseVal_pos (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) _).ne'
          have hcancel :
              ((quasiGreedyBase q₀ q₁ j).val : ℝ) / baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) +
                (baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j))⁻¹ *
                  (baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) *
                      quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m' + j) -
                    ((quasiGreedyBase q₀ q₁ j).val : ℝ)) =
                quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m' + j) := by
            field_simp
            ring
          calc doubleBaseWordEval q₀ q₁ (List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i) +
                  PiNat.wordWeight (baseInv q₀ q₁)
                      (List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i) *
                    (((quasiGreedyBase q₀ q₁ j).val : ℝ) /
                      baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j)) +
                PiNat.wordWeight (baseInv q₀ q₁)
                    (List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i) *
                  (baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j))⁻¹ *
                  (baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) *
                      quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m' + j) -
                    ((quasiGreedyBase q₀ q₁ j).val : ℝ))
              = doubleBaseWordEval q₀ q₁ (List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i) +
                  PiNat.wordWeight (baseInv q₀ q₁)
                      (List.ofFn fun i : Fin j ↦ quasiGreedyBase q₀ q₁ i) *
                    (((quasiGreedyBase q₀ q₁ j).val : ℝ) /
                      baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) +
                      (baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j))⁻¹ *
                        (baseVal q₀ q₁ (quasiGreedyBase q₀ q₁ j) *
                            quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m' + j) -
                          ((quasiGreedyBase q₀ q₁ j).val : ℝ))) := by ring
            _ = quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m') := by
                rw [hcancel, ihj (Nat.le_of_succ_le ‹_›)]
      simpa [w, Nat.succ_mul] using hiter m' le_rfl
    have horb_nn : ∀ s : ℕ, 0 ≤ quasiGreedyOrbit q₀ q₁ (1 / q₁) s := by
      intro s
      induction s with
      | zero =>
        simp only [quasiGreedyOrbit_zero, one_div, inv_nonneg]
        exact (zero_lt_one.trans hq₁).le
      | succ s ih =>
        classical
        rw [quasiGreedyOrbit_succ, quasiGreedy_def]
        by_cases hgt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) s
        · simp only [hgt, ↓reduceIte, expandingBranch_one]
          have h1 : 1 < q₁ * quasiGreedyOrbit q₀ q₁ (1 / q₁) s :=
            (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hq₁)).mp (by simpa [one_div] using hgt)
          linarith
        · simp only [hgt, ↓reduceIte, expandingBranch_zero]
          exact mul_nonneg (zero_lt_one.trans hq₀).le ih
    have hbd : ∀ n : ℕ, quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m') ∈ Icc 0 (1 / q₁) := by
      intro n
      refine ⟨horb_nn (n * m'), ?_⟩
      classical
      by_contra! hgt
      have h1 : quasiGreedyBase q₀ q₁ (n * m') = 1 := by
        rw [quasiGreedyBase_def, quasiGreedy_def]
        simp only [hgt, ↓reduceIte]
      have h0 : quasiGreedyBase q₀ q₁ (n * m') = 0 := by
        rw [hper' (n * m'), Nat.mul_mod_left, quasiGreedyBase_zero]
      rw [h1] at h0
      exact absurd h0 (by decide)
    have hw_ne : w ≠ [] := by simp [w, Nat.ne_of_gt hm'_pos]
    have hw_pos : 0 < PiNat.wordWeight (baseInv q₀ q₁) w :=
      PiNat.wordWeight_pos (baseInv_pos hq₀ hq₁) w
    have hw_lt : PiNat.wordWeight (baseInv q₀ q₁) w < 1 :=
      PiNat.wordWeight_lt_one_of_ne_nil (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) hw_ne
    set Δ := |quasiGreedyOrbit q₀ q₁ (1 / q₁) m' - 1 / q₁|
    have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hnot)
    have hgrow : ∀ n : ℕ, Δ / (PiNat.wordWeight (baseInv q₀ q₁) w) ^ n =
        |quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m') -
          quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m')| := by
      intro n
      induction n with
      | zero => simp [Δ]
      | succ n ih =>
        have h1 := hstep_block n
        have h2 := hstep_block (n + 1)
        have hdiff_eq :
            PiNat.wordWeight (baseInv q₀ q₁) w *
                (quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 2) * m') -
                  quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m')) =
              quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m') -
                quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m') := by
          linarith
        have hpow : (PiNat.wordWeight (baseInv q₀ q₁) w) ^ (n + 1) =
            (PiNat.wordWeight (baseInv q₀ q₁) w) ^ n * PiNat.wordWeight (baseInv q₀ q₁) w :=
          pow_succ _ _
        rw [hpow, ← div_div, ih, ← hdiff_eq, abs_mul, abs_of_pos hw_pos,
          mul_div_cancel_left₀ _ hw_pos.ne']
    have htend : Tendsto (fun n : ℕ ↦ Δ * ((PiNat.wordWeight (baseInv q₀ q₁) w)⁻¹) ^ n)
        atTop atTop :=
      Tendsto.const_mul_atTop hΔ_pos
        (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hw_pos).mpr hw_lt))
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (1 / q₁)).exists
    have hrew : Δ / (PiNat.wordWeight (baseInv q₀ q₁) w) ^ n =
        Δ * ((PiNat.wordWeight (baseInv q₀ q₁) w)⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]
    have hg := hgrow n
    have hb1 := hbd (n + 1)
    have hb2 := hbd n
    have hdiff_le :
        |quasiGreedyOrbit q₀ q₁ (1 / q₁) ((n + 1) * m') -
            quasiGreedyOrbit q₀ q₁ (1 / q₁) (n * m')| ≤ 1 / q₁ :=
      abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
    linarith
  · left
    push Not at hhit
    refine ⟨hhit, ?_⟩
    rw [ContinuousAt, tendsto_nhds]
    intro s hs hmem
    obtain ⟨t, ⟨a₀, N, rfl⟩, ha₀, hts⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Fin 2)).mem_nhds_iff.mp
        (hs.mem_nhds hmem)
    have ha_eq : ∀ i < N, quasiGreedyBase q₀ q₁ i = a₀ i :=
      fun i hi ↦ PiNat.mem_cylinder_iff.mp ha₀ i hi
    have hcont_orb : ∀ n : ℕ, n < N →
        ContinuousAt (fun p : ℝ × ℝ ↦ quasiGreedyOrbit p.1 p.2 (1 / p.2) n) (q₀, q₁) ∧
          (∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
            quasiGreedyBase p.1 p.2 n = quasiGreedyBase q₀ q₁ n) := by
      intro n hn
      induction n with
      | zero =>
        refine ⟨?_, ?_⟩
        · have hfun : (fun p : ℝ × ℝ ↦ quasiGreedyOrbit p.1 p.2 (1 / p.2) 0) =
              fun p : ℝ × ℝ ↦ 1 / p.2 := funext fun _ ↦ rfl
          rw [hfun]
          exact continuousAt_const.div continuousAt_snd (zero_lt_one.trans hq₁).ne'
        · exact Eventually.of_forall fun p ↦ by
            rw [quasiGreedyBase_zero, quasiGreedyBase_zero]
      | succ n ih =>
        obtain ⟨ih_cont, ih_ev⟩ := ih (Nat.lt_of_succ_lt hn)
        have hstep_eq :
            ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
              quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1) =
                expandingBranch p.1 p.2 (quasiGreedyBase q₀ q₁ n)
                  (quasiGreedyOrbit p.1 p.2 (1 / p.2) n) := by
          filter_upwards [ih_ev] with p hp
          rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, hp]
        have hcont_exp :
            ContinuousAt (fun p : ℝ × ℝ ↦
              expandingBranch p.1 p.2 (quasiGreedyBase q₀ q₁ n)
                (quasiGreedyOrbit p.1 p.2 (1 / p.2) n)) (q₀, q₁) := by
          rcases (by omega : quasiGreedyBase q₀ q₁ n = 0 ∨ quasiGreedyBase q₀ q₁ n = 1) with
            h0 | h1
          · simp only [h0, expandingBranch_zero]
            exact continuousAt_fst.mul ih_cont
          · simp only [h1, expandingBranch_one]
            exact (continuousAt_snd.mul ih_cont).sub continuousAt_const
        have hcont_succ : ContinuousAt
            (fun p : ℝ × ℝ ↦ quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1)) (q₀, q₁) :=
          hcont_exp.congr_of_eventuallyEq hstep_eq
        refine ⟨hcont_succ, ?_⟩
        have hne_thresh : quasiGreedyOrbit q₀ q₁ (1 / q₁) (n + 1) ≠ 1 / q₁ :=
          hhit (n + 1) (Nat.le_add_left 1 n)
        have hcont_diff :
            ContinuousAt (fun p : ℝ × ℝ ↦
              quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1) - 1 / p.2) (q₀, q₁) :=
          hcont_succ.sub (continuousAt_const.div continuousAt_snd (zero_lt_one.trans hq₁).ne')
        rcases lt_or_gt_of_ne hne_thresh with hlt | hgt
        · have hmem' : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
              quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1) - 1 / p.2 < 0 :=
            hcont_diff.eventually (gt_mem_nhds (sub_neg.mpr hlt))
          filter_upwards [hmem'] with p hp
          classical
          have hnot_p : ¬ (1 / p.2 < quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1)) :=
            not_lt.mpr (sub_neg.mp hp).le
          have hnot_0 : ¬ (1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) (n + 1)) :=
            not_lt.mpr hlt.le
          rw [quasiGreedyBase_def, quasiGreedy_def, quasiGreedyBase_def, quasiGreedy_def]
          simp only [hnot_p, hnot_0, ↓reduceIte]
        · have hmem' : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
              0 < quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1) - 1 / p.2 :=
            hcont_diff.eventually (lt_mem_nhds (sub_pos.mpr hgt))
          filter_upwards [hmem'] with p hp
          classical
          have hgt_p : 1 / p.2 < quasiGreedyOrbit p.1 p.2 (1 / p.2) (n + 1) := sub_pos.mp hp
          rw [quasiGreedyBase_def, quasiGreedy_def, quasiGreedyBase_def, quasiGreedy_def]
          simp only [hgt_p, hgt, ↓reduceIte]
    have hall_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁),
        ∀ i ∈ Finset.range N, quasiGreedyBase p.1 p.2 i = quasiGreedyBase q₀ q₁ i := by
      rw [eventually_all_finset]
      intro i hi
      exact (hcont_orb i (Finset.mem_range.mp hi)).2
    filter_upwards [hall_ev] with p hp
    refine hts ?_
    rw [PiNat.mem_cylinder_iff]
    intro i hi
    dsimp only
    rw [hp i (Finset.mem_range.mpr hi), ha_eq i hi]

/-- Symmetric perturbation dichotomy for `quasiLazyBase q₀ q₁`: either the orbit of
`1 / (q₀ * (q₁ - 1))` never returns to `1 / (q₀ * (q₁ - 1))` (and `quasiLazyBase` is continuous
at `(q₀, q₁)`), or `quasiLazyBase q₀ q₁` is purely periodic with minimal period `m ≥ 1`. -/
theorem doubleBase_perturbation_dichotomy_lazy {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ((∀ n ≥ 1,
        quasiLazyOrbit q₀ q₁ (1 / (q₀ * (q₁ - 1))) n ≠ 1 / (q₀ * (q₁ - 1))) ∧
        ContinuousAt (fun p : ℝ × ℝ ↦ quasiLazyBase p.1 p.2) (q₀, q₁)) ∨
      (∃ m ≥ 1,
        (∀ k : ℕ, quasiLazyBase q₀ q₁ k = quasiLazyBase q₀ q₁ (k % m)) ∧
        ∀ m' ∈ Ico 1 m, ¬ ∀ k : ℕ, quasiLazyBase q₀ q₁ k = quasiLazyBase q₀ q₁ (k % m')) := by
  rcases doubleBase_perturbation_dichotomy hq₁ hq₀ with ⟨hno, hcont⟩ | ⟨m, hm1, hper, hmin⟩
  · left
    refine ⟨fun n hn heq ↦ hno n hn ?_, ?_⟩
    · have hconj := quasiLazyOrbit_eq_sub_quasiGreedyOrbit hq₀ hq₁
        (x := 1 / (q₀ * (q₁ - 1))) n
      have hq₀_pos : q₀ ≠ 0 := (zero_lt_one.trans hq₀).ne'
      have hq₀_sub : q₀ - 1 ≠ 0 := (sub_pos.mpr hq₀).ne'
      have hq₁_sub : q₁ - 1 ≠ 0 := (sub_pos.mpr hq₁).ne'
      have hbase : (1 - (q₁ - 1) * (1 / (q₀ * (q₁ - 1)))) / (q₀ - 1) = 1 / q₀ := by
        field_simp
      rw [heq, hbase] at hconj
      exact hconj.symm
    · have hcont' : Continuous (fun u : ℕ → Fin 2 ↦ fun k ↦ (1 : Fin 2) - u k) :=
        continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k)
      have hswap : ContinuousAt (fun p : ℝ × ℝ ↦ quasiGreedyBase p.2 p.1) (q₀, q₁) :=
        ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ quasiGreedyBase p.1 p.2) (f := Prod.swap)
          hcont (Continuous.continuousAt continuous_swap)
      have hgoal : ContinuousAt (fun p : ℝ × ℝ ↦ fun k ↦ 1 - quasiGreedyBase p.2 p.1 k) (q₀, q₁) :=
        hcont'.continuousAt.comp hswap
      refine hgoal.congr ?_
      have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 (q₀, q₁), 1 < p.1 ∧ 1 < p.2 :=
        (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀, hq₁⟩
      filter_upwards [hopen] with p hp
      ext1 k
      exact (quasiLazyBase_eq_sub_quasiGreedyBase hp.1 hp.2 k).symm
  · right
    refine ⟨m, hm1, fun k ↦ ?_, fun m' hm' hper' ↦ hmin m' hm' fun k ↦ ?_⟩
    · rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ k,
        quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ (k % m), hper k]
    · have h1 := hper' k
      rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ k,
        quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ (k % m')] at h1
      omega

end Papers.arxiv_2509_04227
