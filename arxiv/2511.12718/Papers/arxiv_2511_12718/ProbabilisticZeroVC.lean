module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12718.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Zero-VC Lower Bound for Two-Group Probabilistic Classes

Counterexample and minimax lower bound at $d = 0$, $Y = \mathrm{Fin}\,2$,
$\mathcal{G} = \{\emptyset\}$ showing that Theorem 9 of `arXiv:2511.12718v1` requires a remainder
of $o(\log N / N)$ rather than $o(1 / N)$ when group distributions are unknown, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.probabilistic_twoGroup_zero_vcDim_lower_bound`: explicit finite-sample
  lower bound $(\log 4 - 1) / N$ on `minimaxLooRegretReal` at $d = 0$ for every $N \ge 2$.
- `Papers.arxiv_2511_12718.not_probabilistic_twoGroup_littleO_inv_N_zero_vcDim`: genuine-carrier
  counterexample on $X = \mathbb{R}$, $Y = \mathrm{Fin}\,2$, $d = 0$,
  $\mathcal{G} = \{\emptyset\}$ refuting the $+ o(1 / N)$ remainder in Theorem 9.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/non_deterministic_hypothesis_classes.tex` (`\label{theorem_probabilistic_vc_dimension}`,
  lines 6–13).

## Formalization Notes

Clarifies the $+ o(1 / N)$ remainder in `\label{theorem_probabilistic_vc_dimension}` when
group distributions are unknown; see `Papers/arxiv_2511_12718/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real
open scoped BigOperators Topology

private lemma le_toReal_of_coe_le {z : EReal} {A B : ℝ} (hlo : (A : EReal) ≤ z)
    (hhi : z ≤ (B : EReal)) : A ≤ z.toReal := by
  cases z with | bot => simp at hlo | top => simp at hhi | coe r => exact_mod_cast hlo

/-! ### 4. Lower Bound at $d = 0$ Refuting $+ o(1 / N)$ for Unknown Group Distributions -/

private def binSimplex (p0 p1 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    StdSimplex ℝ (Fin 2) :=
  mkStdSimplex (fun j : Fin 2 ↦ if j = 0 then p0 else p1)
    (fun j ↦ by split_ifs <;> assumption) (by simp [Fin.sum_univ_two, hsum])

private lemma gibbs_two_neg_log {u v q0 q1 : ℝ} (hu : 0 < u) (hv : 0 < v) (hq0 : 0 < q0)
    (hq1 : 0 < q1) (hsum : q0 + q1 = 1) :
    -u * log (u / (u + v)) - v * log (v / (u + v)) ≤ u * (-log q0) + v * (-log q1) := by
  have huv := add_pos hu hv
  have h1 := log_le_sub_one_of_pos (div_pos hq0 (div_pos hu huv))
  have h2 := log_le_sub_one_of_pos (div_pos hq1 (div_pos hv huv))
  rw [log_div hq0.ne' (div_pos hu huv).ne', div_div_eq_mul_div] at h1
  rw [log_div hq1.ne' (div_pos hv huv).ne', div_div_eq_mul_div] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hu.le; have hm2 := mul_le_mul_of_nonneg_left h2 hv.le
  rw [show u * (q0 * (u + v) / u - 1) = q0 * (u + v) - u by field_simp [hu.ne']] at hm1
  rw [show v * (q1 * (u + v) / v - 1) = q1 * (u + v) - v by field_simp [hv.ne']] at hm2
  nlinarith [mul_add (q0 + q1) u v]

private lemma log_four_sub_one_pos : 0 < log 4 - 1 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
  have hsq : exp (0.5 : ℝ) ^ (2 : ℕ) < 2 ^ (2 : ℕ) := by
    rw [sq, ← exp_add]; norm_num; linarith [exp_one_lt_d9]
  linarith [log_lt_log (exp_pos (0.5 : ℝ))
    (by nlinarith [exp_pos (0.5 : ℝ)] : exp (0.5 : ℝ) < 2), log_exp (0.5 : ℝ)]

private lemma zeroVc_log_comb_ge {N : ℕ} (hN : 2 ≤ N) :
    2 * log 4 ≤ 2 * log (2 / (N : ℝ)) - 2 + (N : ℝ) *
      (-4 * log ((2 * N) / (2 * N + 1)) - (2 / N) * log (1 / (2 * N + 1))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hl4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hid : 2 * log (2 / (N : ℝ)) - 2 + (N : ℝ) *
      (-4 * log ((2 * N) / (2 * N + 1)) - (2 / N) * log (1 / (2 * N + 1))) =
      2 * log 4 + (4 * N + 2) * log ((2 * N + 1) / (2 * N)) - 2 := by
    rw [log_div two_ne_zero hN_pos.ne', log_div (by positivity) (by positivity),
      log_mul two_ne_zero hN_pos.ne', one_div, log_inv, log_div (by positivity) (by positivity),
      log_mul two_ne_zero hN_pos.ne', hl4]; field_simp [hN_pos.ne']; ring
  have hge2 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos
    (div_pos (by positivity : (0 : ℝ) < 2 * N + 1) (by positivity : (0 : ℝ) < 2 * N)))
    (show (0 : ℝ) ≤ 4 * N + 2 by positivity)
  rw [show (4 * (N : ℝ) + 2) * (1 - ((2 * (N : ℝ) + 1) / (2 * N))⁻¹) = 2 by
    field_simp [hN_pos.ne']; ring] at hge2; linarith

/-- Explicit finite-sample minimax lower bound at $d = 0$, $Y = \mathrm{Fin}\,2$, and
$\mathcal{G} = \{\emptyset\}$: for every $N \ge 2$ and $x : \mathrm{Fin}\,N \to X$,
`minimaxLooRegretReal x (twoGroupProbClass (Y := Fin 2) {∅}) ≥ (Real.log 4 - 1) / N`. -/
theorem probabilistic_twoGroup_zero_vcDim_lower_bound {N : ℕ} {X : Type*} (hN : 2 ≤ N)
    (x : Fin N → X) :
    0 < Real.log 4 - 1 ∧ (Real.log 4 - 1) / (N : ℝ) ≤
      minimaxLooRegretReal x (twoGroupProbClass (Y := Fin 2) ({∅} : Set (Set X))) := by
  refine ⟨log_four_sub_one_pos, ?_⟩
  let Θ := twoGroupProbClass (Y := Fin 2) ({∅} : Set (Set X))
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1_pos : (0 : ℝ) < N - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hNN1_pos := mul_pos hN_pos hN1_pos; let _ : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
  rw [minimaxLooRegretReal_def]
  refine le_toReal_of_coe_le ?_ (minimaxLooRegret_le_log_card hN1 x Θ)
  rw [minimaxLooRegret_def, le_iInf_iff]; intro q; by_contra hlt; push Not at hlt
  let y0 : Fin N → Fin 2 := fun _ ↦ 0
  let y1 : Fin N → Fin N → Fin 2 := fun a s ↦ if s = a then 1 else 0
  let y2 : Fin N → Fin N → Fin N → Fin 2 := fun a b s ↦ if s = a ∨ s = b then 1 else 0
  let qw (y : Fin N → Fin 2) (t : Fin N) (b : Fin 2) : ℝ :=
    (q (x t) (leaveOneOut (pairedSeq x y) t)).weights b
  let lq (y : Fin N → Fin 2) (t : Fin N) (b : Fin 2) : ℝ := -log (qw y t b)
  have hfin2 (p : StdSimplex ℝ (Fin 2)) : p.weights 0 + p.weights 1 = 1 := by
    have h := p.total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
  have hsum_lt (y : Fin N → Fin 2) (p : StdSimplex ℝ (Fin 2)) (hp : ∀ t, 0 < p.weights (y t)) :
      (∀ t, 0 < qw y t (y t)) ∧ ∑ t, log (p.weights (y t) / qw y t (y t)) < log 4 - 1 := by
    have hmem : (fun _ : X ↦ p) ∈ Θ :=
      mem_twoGroupProbClass_iff.mpr ⟨∅, Set.mem_singleton ∅, p, p, by ext; classical simp⟩
    have hlt_h : hypLooRegret x y (fun _ : X ↦ p) q < (((log 4 - 1) / N : ℝ) : EReal) := by
      refine lt_of_le_of_lt ((le_trans ?_ (le_iSup (fun y' ↦ looRegret x y' Θ q) y)).trans_eq
        (worstCaseLooRegret_def x Θ q).symm) hlt
      rw [looRegret_def]; exact le_sSup ⟨_, hmem, rfl⟩
    have hq : ∀ t, 0 < qw y t (y t) := fun t ↦ (eq_or_lt_of_le
      ((q (x t) _).weights_nonneg (y t))).elim (fun hz ↦ (not_top_lt (by
        rwa [hypLooRegret_eq_top_of_q_zero (by omega) x y _ q hp ⟨t, hz.symm⟩] at hlt_h)).elim) id
    refine ⟨hq, ?_⟩
    rw [hypLooRegret_eq_coe_of_pos (by omega) x y _ q hp hq, ← EReal.coe_mul,
      EReal.coe_lt_coe_iff] at hlt_h
    have hm := mul_lt_mul_of_pos_left hlt_h hN_pos
    rwa [mul_inv_cancel_left₀ hN_pos.ne', mul_div_cancel₀ _ hN_pos.ne'] at hm
  obtain ⟨hq0_pos, h0_lt⟩ := hsum_lt y0 (diracSimplex 0) (by simp [y0])
  let p1 := binSimplex (((N : ℝ) - 1) / N) (1 / N) (div_nonneg hN1_pos.le hN_pos.le)
    (by positivity) (by field_simp [hN_pos.ne']; ring)
  have hS1 (a) := hsum_lt (y1 a) p1 fun t ↦ by
    dsimp only [y1, p1, binSimplex]; rw [mkStdSimplex_weights_apply]; split_ifs <;> positivity
  let p2 : StdSimplex ℝ (Fin 2) := if hN3 : 3 ≤ N then binSimplex (((N : ℝ) - 2) / N) (2 / N)
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ N))) hN_pos.le)
    (by positivity) (by field_simp [hN_pos.ne']; ring) else diracSimplex 1
  have hS2 (a b) (hba : b ≠ a) := hsum_lt (y2 a b) p2 fun t ↦ by
    by_cases hN3 : 3 ≤ N
    · have : (0 : ℝ) < N - 2 := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
      dsimp only [p2, y2, binSimplex]; simp only [hN3, ↓reduceDIte, mkStdSimplex_weights_apply]
      split_ifs <;> positivity
    · have hm : t = a ∨ t = b := by
        have := t.2; have := a.2; have := b.2; have := Fin.val_ne_of_ne hba
        rw [Fin.ext_iff, Fin.ext_iff]; omega
      dsimp only [p2, y2]; simp [hN3, hm]
  have hqw_eq (y y' u) (h : ∀ v ≠ u, y v = y' v) (c) : qw y u c = qw y' u c :=
    congrArg (fun w ↦ (q (x u) w).weights c) (funext fun i ↦ by
      simp only [leaveOneOut_apply, pairedSeq_apply]
      exact congrArg (Prod.mk _) (h _ (Fin.ext_iff.not.mpr (by dsimp only; split_ifs <;> omega))))
  have hqw10 (a c) : qw (y1 a) a c = qw y0 a c := hqw_eq _ _ _ (fun _ hv ↦ by simp [y1, y0, hv]) c
  have hqw21 (a b c) : qw (y2 a b) b c = qw (y1 a) b c ∧ qw (y2 a b) a c = qw (y1 b) a c :=
    ⟨hqw_eq _ _ _ (fun _ hv ↦ by simp [y2, y1, hv]) c,
      hqw_eq _ _ _ (fun _ hv ↦ by simp [y2, y1, hv]) c⟩
  have hce (a : Fin N) : ((univ.erase a).card : ℝ) = (N : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, Nat.cast_sub hN1]; norm_num
  have href1 (a) : ∑ t, log (p1.weights (y1 a t) / qw (y1 a) t (y1 a t)) =
      log (1 / N) + (N - 1) * log ((N - 1) / N) + lq y0 a 1 +
        ∑ t ∈ univ.erase a, lq (y1 a) t 0 := by
    have hqa : 0 < qw y0 a 1 := by simpa [y1, hqw10 a] using (hS1 a).1 a
    rw [← add_sum_erase _ _ (mem_univ a), show log (p1.weights (y1 a a) / qw (y1 a) a (y1 a a)) =
        log (1 / N) + lq y0 a 1 by
      rw [show y1 a a = 1 by simp [y1], hqw10 a,
        show p1.weights 1 = 1 / N by simp [p1, binSimplex],
        log_div (by positivity) hqa.ne']; dsimp [lq]; ring,
      sum_congr rfl fun t ht ↦ show log (p1.weights (y1 a t) / qw (y1 a) t (y1 a t)) =
          log ((N - 1) / N) + lq (y1 a) t 0 by
        have hqt := (hS1 a).1 t; rw [show y1 a t = 0 by simp [y1, ne_of_mem_erase ht]] at hqt ⊢
        rw [show p1.weights 0 = (N - 1) / N by simp [p1, binSimplex],
          log_div (by positivity) hqt.ne']; dsimp [lq]; ring,
      sum_add_distrib, sum_const, nsmul_eq_mul, hce a]; ring
  have href2 (a b) (hb : b ∈ univ.erase a) : 2 * log (2 / N) - 2 + lq (y1 b) a 1 + lq (y1 a) b 1 ≤
      ∑ t, log (p2.weights (y2 a b t) / qw (y2 a b) t (y2 a b t)) := by
    have hba := ne_of_mem_erase hb
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hba, mem_univ b⟩)]
    have hp2_1 : p2.weights 1 = 2 / (N : ℝ) := by
      by_cases hN3 : 3 ≤ N; · simp [p2, hN3, binSimplex]
      · dsimp only [p2]
        rw [dite_eq_right hN3, diracSimplex_weights_self, show N = 2 by omega]; norm_num
    have htab (u y') (hq : 0 < qw y' u 1) (heq : qw (y2 a b) u 1 = qw y' u 1) (hy : y2 a b u = 1) :
        log (p2.weights (y2 a b u) / qw (y2 a b) u (y2 a b u)) = log (2 / N) + lq y' u 1 := by
      rw [hy, heq, hp2_1, log_div (by positivity) hq.ne']; dsimp [lq]; ring
    have ha := htab a (y1 b) (by simpa [y2, (hqw21 a b 1).2] using (hS2 a b hba).1 a)
      (hqw21 a b 1).2 (by simp [y2])
    have hb' := htab b (y1 a) (by simpa [y2, (hqw21 a b 1).1] using (hS2 a b hba).1 b)
      (hqw21 a b 1).1 (by simp [y2])
    have hrest : -2 ≤ ∑ t ∈ (univ.erase a).erase b,
        log (p2.weights (y2 a b t) / qw (y2 a b) t (y2 a b t)) := by
      by_cases hN3 : 3 ≤ N
      · have hN2 : (0 : ℝ) < N - 2 := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
        have hsg := card_nsmul_le_sum ((univ.erase a).erase b)
          (fun t ↦ log (p2.weights (y2 a b t) / qw (y2 a b) t (y2 a b t)))
          (log (((N : ℝ) - 2) / N)) fun t ht ↦ by
          have hqt := (hS2 a b hba).1 t; simp only [mem_erase] at ht
          rw [show y2 a b t = 0 by simp [y2, ht.1, ht.2.1]] at hqt ⊢
          rw [show p2.weights 0 = (N - 2) / N by simp [p2, hN3, binSimplex]]
          exact log_le_log (by positivity) ((le_div_iff₀ hqt).mpr (by
            nlinarith [stdSimplex_weights_le_one (q (x t) (leaveOneOut (pairedSeq x (y2 a b)) t)) 0,
              div_pos hN2 hN_pos]))
        have hcard2 : ((univ.erase a).erase b).card = N - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hba, mem_univ b⟩), card_erase_of_mem (mem_univ a),
            card_univ, Fintype.card_fin]; omega
        rw [nsmul_eq_mul, hcard2, Nat.cast_sub hN, show (2 : ℕ) = (2 : ℝ) from rfl] at hsg
        have hm := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hN2 hN_pos)) hN2.le
        rw [show ((N : ℝ) - 2) * (1 - (((N : ℝ) - 2) / N)⁻¹) = -2 by
          field_simp [hN2.ne', hN_pos.ne']; ring] at hm; linarith
      · have hem : (univ.erase a).erase b = ∅ := card_eq_zero.mp (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hba, mem_univ b⟩), card_erase_of_mem (mem_univ a),
            card_univ, Fintype.card_fin]; omega)
        rw [hem, sum_empty]; norm_num
    linarith
  have hdswap : (∑ a, ∑ b ∈ univ.erase a, lq (y1 b) a 1) =
      ∑ a, ∑ b ∈ univ.erase a, lq (y1 a) b 1 := by
    have hite (f : Fin N → Fin N → ℝ) : (∑ a, ∑ b ∈ univ.erase a, f a b) =
        ∑ a, ∑ b, if b = a then 0 else f a b := sum_congr rfl fun a _ ↦ by
      rw [← add_sum_erase _ _ (mem_univ a), ite_eq_left rfl, zero_add]
      exact sum_congr rfl fun b hb ↦ (ite_eq_right_iff.mpr (ne_of_mem_erase hb · |>.elim)).symm
    rw [hite, hite, sum_comm]; exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
      by_cases h : b = a <;> simp [h, Ne.symm]
  let S0 := ∑ t, log ((diracSimplex (0 : Fin 2)).weights (y0 t) / qw y0 t (y0 t))
  let S1 := ∑ a, ∑ t, log (p1.weights (y1 a t) / qw (y1 a) t (y1 a t))
  let S2 := ∑ a, ∑ b ∈ univ.erase a, ∑ t, log (p2.weights (y2 a b t) / qw (y2 a b) t (y2 a b t))
  have h1 : (2 / (N : ℝ)) * S1 < 2 * (log 4 - 1) := (mul_lt_mul_of_pos_left
    ((sum_lt_sum_of_nonempty univ_nonempty fun a _ ↦ (hS1 a).2).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
    (div_pos zero_lt_two hN_pos)).trans_eq (by field_simp [hN_pos.ne'])
  have h2 : (1 / ((N : ℝ) * (N - 1))) * S2 < log 4 - 1 := by
    have hne : ∀ a : Fin N, (univ.erase a).Nonempty := fun a ↦
      card_pos.mp (by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; omega)
    exact (mul_lt_mul_of_pos_left ((sum_lt_sum_of_nonempty univ_nonempty fun a _ ↦
      (sum_lt_sum_of_nonempty (hne a) fun b hb ↦ (hS2 a b (ne_of_mem_erase hb)).2).trans_eq
        (by rw [sum_const, nsmul_eq_mul, hce a])).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
      (div_pos zero_lt_one hNN1_pos)).trans_eq (by field_simp [hNN1_pos.ne'])
  have hS0 : S0 = ∑ t, lq y0 t 0 := sum_congr rfl fun t _ ↦ by simp [y0, lq]
  have hS1_eq : (2 / (N : ℝ)) * S1 = 2 * log (1 / N) + 2 * (N - 1) * log ((N - 1) / N) +
      (2 / N) * (∑ a, lq y0 a 1) + (2 / N) * ∑ a, ∑ b ∈ univ.erase a, lq (y1 a) b 0 := by
    rw [show S1 = N * (log (1 / N) + (N - 1) * log ((N - 1) / N)) + (∑ a, lq y0 a 1) +
        ∑ a, ∑ b ∈ univ.erase a, lq (y1 a) b 0 by
      dsimp only [S1]; simp_rw [href1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring]; field_simp [hN_pos.ne']
  have hS2_ge : 2 * log (2 / (N : ℝ)) - 2 + (2 / (N * (N - 1))) *
      ∑ a, ∑ b ∈ univ.erase a, lq (y1 a) b 1 ≤ (1 / (N * (N - 1))) * S2 := by
    have hsum2 := (univ : Finset (Fin N)).sum_le_sum fun a _ ↦ sum_le_sum fun b hb ↦ href2 a b hb
    simp_rw [sum_add_distrib] at hsum2; rw [hdswap] at hsum2
    simp_rw [sum_const, nsmul_eq_mul, hce] at hsum2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
    exact (mul_le_mul_of_nonneg_left hsum2 (div_nonneg zero_le_one hNN1_pos.le)).trans_eq'
      (by field_simp [hNN1_pos.ne']; ring)
  have hg0 : (N : ℝ) * (-4 * log ((2 * N) / (2 * N + 1)) - (2 / N) * log (1 / (2 * N + 1))) ≤
      4 * S0 + (2 / N) * ∑ a, lq y0 a 1 := by
    have h := (univ : Finset (Fin N)).sum_le_sum fun t _ ↦ by
      have hg := gibbs_two_neg_log zero_lt_four (div_pos zero_lt_two hN_pos)
        (by simpa [y0] using hq0_pos t) (by simpa [y1, hqw10 t] using (hS1 t).1 t) (hfin2 _)
      rwa [show (4 : ℝ) / (4 + 2 / N) = 2 * N / (2 * N + 1) by field_simp [hN_pos.ne']; ring,
        show (2 / (N : ℝ)) / (4 + 2 / N) = 1 / (2 * N + 1) by field_simp [hN_pos.ne']; ring] at hg
    rwa [sum_add_distrib, ← mul_sum, ← mul_sum, ← hS0, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
  have hg1 : -2 * (N - 1) * log ((N - 1) / N) - 2 * log (1 / N) ≤
      (2 / N) * (∑ a, ∑ b ∈ univ.erase a, lq (y1 a) b 0) +
      (2 / (N * (N - 1))) * (∑ a, ∑ b ∈ univ.erase a, lq (y1 a) b 1) := by
    have h := sum_le_sum fun (a : Fin N) (_ : a ∈ univ) ↦
      sum_le_sum fun (b : Fin N) (hb : b ∈ univ.erase a) ↦ by
        have hba := ne_of_mem_erase hb
        have hg := gibbs_two_neg_log (div_pos zero_lt_two hN_pos) (div_pos zero_lt_two hNN1_pos)
          (by simpa [y1, hba] using (hS1 a).1 b)
          (by simpa [y2, (hqw21 a b 1).1] using (hS2 a b hba).1 b) (hfin2 _)
        rwa [show (2 / (N : ℝ)) / (2 / N + 2 / (N * (N - 1))) = (N - 1) / N by
          field_simp [hN_pos.ne', hN1_pos.ne']; ring,
          show (2 / ((N : ℝ) * (N - 1))) / (2 / N + 2 / (N * (N - 1))) = 1 / N by
          field_simp [hN_pos.ne', hN1_pos.ne']; ring] at hg
    simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hce] at h
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rwa [show (N : ℝ) * ((N - 1) * (-(2 / (N : ℝ)) * log ((N - 1) / N) - (2 / (N * (N - 1))) *
        log (1 / N))) = -2 * (N - 1) * log ((N - 1) / N) - 2 * log (1 / N) by
      field_simp [hN_pos.ne', hN1_pos.ne']] at h
  have hl4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  linarith [h0_lt, h1, h2, hS1_eq, hS2_ge, hg0, hg1, zeroVc_log_comb_ge hN, log_two_lt_d9, hl4]

/-- Genuine-carrier counterexample refuting the literal `+ o(1 / N)` remainder in Theorem 9 when
group outcome distributions $p_0, p_1 \in \Delta_Y$ are unknown: on $X = \mathbb{R}$,
$Y = \mathrm{Fin}\,2$, $d = 0$, and $\mathcal{G} = \{\emptyset\}$, every $N \ge 2$ satisfies
`minimaxLooRegretReal ≥ (Real.log 4 - 1) / N`, so no `o(1 / N)` upper bound holds. -/
theorem not_probabilistic_twoGroup_littleO_inv_N_zero_vcDim :
    ({∅} : Set (Set ℝ)).Nonempty ∧ ProbabilityTheory.HasVCDimLe ({∅} : Set (Set ℝ)) 0 ∧
      (∀ N : ℕ, 2 ≤ N → Function.Injective (fun t : Fin N ↦ (t.1 : ℝ)) ∧
        (Real.log 4 - 1) / (N : ℝ) ≤ minimaxLooRegretReal (fun t : Fin N ↦ (t.1 : ℝ))
          (twoGroupProbClass (Y := Fin 2) ({∅} : Set (Set ℝ)))) ∧
      ¬ ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) ∧
        ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → ℝ, Function.Injective x →
          minimaxLooRegretReal x (twoGroupProbClass (Y := Fin 2) ({∅} : Set (Set ℝ))) ≤
            ((0 : ℕ) : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N := by
  have hinj : ∀ N : ℕ, Function.Injective (fun t : Fin N ↦ (t.1 : ℝ)) :=
    fun _ _ _ h ↦ Fin.ext (Nat.cast_injective h)
  refine ⟨Set.singleton_nonempty ∅, hasVCDimLe_singleton ∅ 0,
    fun N hN ↦ ⟨hinj N, (probabilistic_twoGroup_zero_vcDim_lower_bound hN _).2⟩, ?_⟩
  rintro ⟨r, hr_o, hr_le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hr_o.bound (half_pos log_four_sub_one_pos))
  let N := max N₀ 2; have hN2 : 2 ≤ N := le_max_right N₀ 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hr_bound := hN₀ N (le_max_left N₀ 2)
  simp only [Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hN_pos] at hr_bound
  have hlo := (probabilistic_twoGroup_zero_vcDim_lower_bound hN2 (fun t : Fin N ↦ (t.1 : ℝ))).2
  have hhi := hr_le N hN2 (fun t : Fin N ↦ (t.1 : ℝ)) (hinj N)
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add] at hhi
  linarith [half_lt_self (div_pos log_four_sub_one_pos hN_pos), le_abs_self (r N),
    show (log 4 - 1) / 2 * (N : ℝ)⁻¹ = ((log 4 - 1) / N) / 2 by ring]


end Papers.arxiv_2511_12718
