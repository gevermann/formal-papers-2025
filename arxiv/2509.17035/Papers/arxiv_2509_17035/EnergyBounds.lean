/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Lim, "Closed Walks Of Low Dimension
   And Twisted Moments On Self-Loop Graphs", arXiv:2509.17035, https://arxiv.org/abs/2509.17035.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17035.TwistedMomentInequalities

import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
import Papers.arxiv_2509_17035.ClosedFourWalks
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Self-Loop Graph Energy Lower Bounds and General Twisted-Moment Bounds

Formalization of Section 3 (Corollaries 3.7, 3.8, 3.9, and Theorem 3.10) of `arXiv:2509.17035`
(`v9-FINAL_21Sept_.tex`, dated `2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On
Self-Loop Graphs* by Johnny Lim): lower bounds for the self-loop graph energy $\mathcal{E}(G_S)$
in terms of $\mathcal{M}_2, \mathcal{M}_4$ (with equality on $(K_{a,b})_S$ at $\sigma = 0$ and
$\sigma = n$) and in terms of $4m / n$, lower bounds for $\mathcal{M}_3(G_S)$ and
$\mathcal{M}_4(G_S)$ in terms of $m$ and $n$, and the general four-parameter lower bound
$\mathcal{E}(G_S) \ge \mathcal{M}_r^2 / \sqrt{\mathcal{M}_s \mathcal{M}_t}$ for $4r = s + t + 2$.

## Main declarations

- **Full-loop invariance and `(2, 4)`-moment energy lower bound**:
  `selfLoopTwistedMoment_univ_eq_empty`, `selfLoopEnergy_univ_eq_energy`,
  `sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy`,
  `sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy_of_connected`,
  `two_mul_sqrt_two_mul_card_edgeFinset_le_energy`.
- **Equality on `(K_{a,b})_S` for `S = ∅` and `S = Finset.univ`**:
  `energy_completeBipartiteGraph`, `selfLoopTwistedMoment_completeBipartiteGraph_two_empty`,
  `selfLoopTwistedMoment_completeBipartiteGraph_two_univ`,
  `selfLoopTwistedMoment_completeBipartiteGraph_four_empty`,
  `selfLoopTwistedMoment_completeBipartiteGraph_four_univ`,
  `selfLoopEnergy_completeBipartiteGraph_eq_sqrt_empty`,
  `selfLoopEnergy_completeBipartiteGraph_eq_sqrt_univ`.
- **Rayleigh-quotient linear bound and `M_3, M_4` power lower bounds**:
  `four_mul_card_edgeFinset_div_card_le_selfLoopEnergy`,
  `four_mul_card_edgeFinset_div_card_le_selfLoopEnergy_of_connected`,
  `selfLoopTwistedMoment_three_ge_div`, `selfLoopTwistedMoment_three_ge_div_of_connected`,
  `selfLoopTwistedMoment_four_ge_div`, `selfLoopTwistedMoment_four_ge_div_of_connected`.
- **General `(r, s, t)` energy lower bound (`4r = s + t + 2`)**:
  `twistedMoment_sq_le_energy_mul_sqrt`, `selfLoopEnergy_ge_twistedMoment_sq_div_sqrt`,
  `selfLoopEnergy_ge_twistedMoment_sq_div_sqrt_of_connected`.
- **Concrete `[Nontrivial]` sanity checks**: witnesses on `(K_{2,3})_{univ}` and `(K_2)_∅`.

## Source correspondence

Corresponds to `v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`,
`v9-FINAL_21Sept_.tex`, dated `2025-09-21`):
- `\label{lb1}`, `\label{eq:lb1}` (Corollary 3.7, lines 1375–1406):
  `sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy`,
  `sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy_of_connected`,
  `two_mul_sqrt_two_mul_card_edgeFinset_le_energy`, `energy_completeBipartiteGraph`,
  `selfLoopEnergy_completeBipartiteGraph_eq_sqrt_empty`,
  `selfLoopEnergy_completeBipartiteGraph_eq_sqrt_univ`.
- `\label{Cor3.8}` (Corollary 3.8, lines 1409–1414, proved directly via Rayleigh quotient):
  `four_mul_card_edgeFinset_div_card_le_selfLoopEnergy`,
  `four_mul_card_edgeFinset_div_card_le_selfLoopEnergy_of_connected`.
- `\label{lb2}`, `\label{eq:lb2}` (Corollary 3.9, lines 1416–1433):
  `selfLoopTwistedMoment_three_ge_div`, `selfLoopTwistedMoment_three_ge_div_of_connected`,
  `selfLoopTwistedMoment_four_ge_div`, `selfLoopTwistedMoment_four_ge_div_of_connected`.
- Theorem 3.10 (lines 1437–1460): `twistedMoment_sq_le_energy_mul_sqrt`,
  `selfLoopEnergy_ge_twistedMoment_sq_div_sqrt`,
  `selfLoopEnergy_ge_twistedMoment_sq_div_sqrt_of_connected`.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2509_17035

open SimpleGraph Matrix

/-! ### 1. Full-Loop Spectral Moment Invariance and the `(2, 4)`-Moment Bound -/

section MomentTwoFourBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any nonempty finite vertex type, attaching loops at every vertex (`S = Finset.univ`) shifts
all adjacency eigenvalues by `+1` and shifts the mean `σ / n` by `+1`, so every twisted moment
coincides with the loopless twisted moment. -/
theorem selfLoopTwistedMoment_univ_eq_empty [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℝ) :
    selfLoopTwistedMoment G Finset.univ q = selfLoopTwistedMoment G ∅ q := by
  rw [selfLoopTwistedMoment_eq_sum, selfLoopTwistedMoment_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [selfLoopAdjEigenvalues_univ, selfLoopAdjEigenvalues_empty, Finset.card_univ, div_self hn0,
    Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, add_sub_cancel_right]

/-- On any nonempty finite vertex type, the full-loop self-loop energy `selfLoopEnergy G univ`
equals the ordinary graph energy `G.energy`. -/
@[simp]
theorem selfLoopEnergy_univ_eq_energy [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopEnergy G Finset.univ = G.energy := by
  rw [← selfLoopTwistedMoment_one, selfLoopTwistedMoment_univ_eq_empty, selfLoopTwistedMoment_one,
    selfLoopEnergy_empty]

omit [DecidableEq V] in
private lemma one_le_card_edgeFinset_of_connected' (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) : 1 ≤ #G.edgeFinset := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ x _ hadj _ =>
      exact Finset.card_pos.mpr ⟨s(u, x), G.mem_edgeFinset.mpr hadj⟩

/-- **Lower bound `E(G_S) ≥ √(M_2(G_S)^3 / M_4(G_S))`**: holds for every finite self-loop graph
`G_S` with at least one edge (`1 ≤ #G.edgeFinset`, ensuring `0 < M_4(G_S)`). -/
theorem sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (he : 1 ≤ #G.edgeFinset) :
    Real.sqrt (selfLoopTwistedMoment G S 2 ^ 3 / selfLoopTwistedMoment G S 4) ≤
      selfLoopEnergy G S := by
  have hM4_pos : 0 < selfLoopTwistedMoment G S 4 := selfLoopTwistedMoment_pos_real G S he 4
  have hM1_pos : 0 < selfLoopEnergy G S := selfLoopEnergy_pos G S he
  have hM2_pos : 0 < selfLoopTwistedMoment G S 2 := selfLoopTwistedMoment_two_pos G S he
  have hM3_pos : 0 < selfLoopTwistedMoment G S 3 := selfLoopTwistedMoment_pos_real G S he 3
  have hcs12 :
      selfLoopTwistedMoment G S 2 ^ 2 ≤
        selfLoopTwistedMoment G S 3 * selfLoopEnergy G S := by
    have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := (1 / 2 : ℝ)) (q := 2)
      (by norm_num) (by norm_num)
    rw [show 2 * (2 : ℝ) - 2 * (1 / 2 : ℝ) = 3 by norm_num,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, selfLoopTwistedMoment_one] at h
    exact h
  have hcs23 :
      selfLoopTwistedMoment G S 3 ^ 2 ≤
        selfLoopTwistedMoment G S 4 * selfLoopTwistedMoment G S 2 := by
    have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := (1 : ℝ)) (q := 3)
      zero_le_one (by norm_num)
    rw [show 2 * (3 : ℝ) - 2 * (1 : ℝ) = 4 by norm_num,
      show 2 * (1 : ℝ) = 2 by norm_num] at h
    exact h
  have hstep1 :
      selfLoopTwistedMoment G S 2 ^ 2 / selfLoopTwistedMoment G S 3 ≤
        selfLoopEnergy G S :=
    div_le_of_le_mul₀ hM3_pos.le hM1_pos.le (by linarith)
  have hstep2 :
      selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3 /
          selfLoopTwistedMoment G S 4 ≤
        selfLoopEnergy G S := by
    refine div_le_of_le_mul₀ hM4_pos.le hM1_pos.le ?_
    have hmul :
        (selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3) ^ 2 ≤
          (selfLoopEnergy G S * selfLoopTwistedMoment G S 4) ^ 2 := by
      calc
        (selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3) ^ 2
            = selfLoopTwistedMoment G S 2 ^ 2 * selfLoopTwistedMoment G S 3 ^ 2 := by ring
        _ ≤ (selfLoopTwistedMoment G S 3 * selfLoopEnergy G S) *
              (selfLoopTwistedMoment G S 4 * selfLoopTwistedMoment G S 2) :=
              mul_le_mul hcs12 hcs23 (sq_nonneg _)
                (mul_nonneg hM3_pos.le hM1_pos.le)
        _ = (selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3) *
              (selfLoopEnergy G S * selfLoopTwistedMoment G S 4) := by ring
        _ ≤ (selfLoopEnergy G S * selfLoopTwistedMoment G S 4) *
              (selfLoopEnergy G S * selfLoopTwistedMoment G S 4) := ?_
        _ = (selfLoopEnergy G S * selfLoopTwistedMoment G S 4) ^ 2 := by ring
      have hstep_sq :
          selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3 ≤
            selfLoopEnergy G S * selfLoopTwistedMoment G S 4 := by
        have h12 :
            selfLoopTwistedMoment G S 2 ^ 4 ≤
              (selfLoopTwistedMoment G S 3 * selfLoopEnergy G S) ^ 2 := by
          calc
            selfLoopTwistedMoment G S 2 ^ 4
                = (selfLoopTwistedMoment G S 2 ^ 2) ^ 2 := by ring
            _ ≤ (selfLoopTwistedMoment G S 3 * selfLoopEnergy G S) ^ 2 :=
                  pow_le_pow_left₀ (sq_nonneg _) hcs12 2
        nlinarith [sq_nonneg (selfLoopTwistedMoment G S 3),
          sq_nonneg (selfLoopEnergy G S * selfLoopTwistedMoment G S 4)]
      exact mul_le_mul_of_nonneg_right hstep_sq
        (mul_nonneg hM1_pos.le hM4_pos.le)
    nlinarith [mul_nonneg hM1_pos.le hM4_pos.le,
      mul_nonneg hM2_pos.le hM3_pos.le]
  have hsq :
      selfLoopTwistedMoment G S 2 ^ 3 / selfLoopTwistedMoment G S 4 ≤
        selfLoopEnergy G S ^ 2 := by
    have hid :
        selfLoopTwistedMoment G S 2 ^ 3 / selfLoopTwistedMoment G S 4 =
          (selfLoopTwistedMoment G S 2 ^ 2 / selfLoopTwistedMoment G S 3) *
            (selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3 /
              selfLoopTwistedMoment G S 4) := by
      field_simp
    have hmul :
        (selfLoopTwistedMoment G S 2 ^ 2 / selfLoopTwistedMoment G S 3) *
            (selfLoopTwistedMoment G S 2 * selfLoopTwistedMoment G S 3 /
              selfLoopTwistedMoment G S 4) ≤
          selfLoopEnergy G S * selfLoopEnergy G S :=
      mul_le_mul hstep1 hstep2 (div_nonneg (mul_nonneg hM2_pos.le hM3_pos.le) hM4_pos.le)
        hM1_pos.le
    rw [hid, sq (selfLoopEnergy G S)]
    exact hmul
  exact Real.sqrt_le_iff.mpr ⟨selfLoopEnergy_nonneg G S, hsq⟩

/-- Connected graph specialization of `sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy`
for `2 ≤ Fintype.card V`. -/
theorem sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy_of_connected
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Real.sqrt (selfLoopTwistedMoment G S 2 ^ 3 / selfLoopTwistedMoment G S 4) ≤
      selfLoopEnergy G S :=
  sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy G S
    (one_le_card_edgeFinset_of_connected' G hconn hn)

/-- **Loopless classical lower bound**: for any finite simple graph `G` with `1 ≤ #G.edgeFinset`,
`E(G) ≥ 2 * √2 * m * √(m / w_4^{cl}(G))`. -/
theorem two_mul_sqrt_two_mul_card_edgeFinset_le_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) :
    2 * Real.sqrt 2 * (#G.edgeFinset : ℝ) *
        Real.sqrt ((#G.edgeFinset : ℝ) / (selfLoopClosedWalkCount G ∅ 4 : ℝ)) ≤
      G.energy := by
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp he
  induction e using Sym2.ind with | _ u _ =>
  have : Nonempty V := ⟨u⟩
  have h := sqrt_twistedMoment_two_cube_div_four_le_selfLoopEnergy G ∅ he
  rw [selfLoopEnergy_empty, selfLoopTwistedMoment_two, selfLoopTwistedMoment_four] at h
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, sub_zero, mul_zero,
    zero_mul, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0)] at h
  have hm_nn : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
  have hw_nn : (0 : ℝ) ≤ selfLoopClosedWalkCount G ∅ 4 := Nat.cast_nonneg _
  have hprod :
      2 * Real.sqrt 2 * (#G.edgeFinset : ℝ) *
          Real.sqrt ((#G.edgeFinset : ℝ) / (selfLoopClosedWalkCount G ∅ 4 : ℝ)) =
        Real.sqrt ((2 * (#G.edgeFinset : ℝ)) ^ 3 / (selfLoopClosedWalkCount G ∅ 4 : ℝ)) := by
    have h2 : (2 * Real.sqrt 2 * (#G.edgeFinset : ℝ)) ^ 2 =
        8 * (#G.edgeFinset : ℝ) ^ 2 := by
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        (2 * Real.sqrt 2 * (#G.edgeFinset : ℝ)) ^ 2
            = 4 * Real.sqrt 2 ^ 2 * (#G.edgeFinset : ℝ) ^ 2 := by ring
        _ = 8 * (#G.edgeFinset : ℝ) ^ 2 := by rw [hs]; ring
    have hrew : (2 * (#G.edgeFinset : ℝ)) ^ 3 / (selfLoopClosedWalkCount G ∅ 4 : ℝ) =
        (2 * Real.sqrt 2 * (#G.edgeFinset : ℝ)) ^ 2 *
          ((#G.edgeFinset : ℝ) / (selfLoopClosedWalkCount G ∅ 4 : ℝ)) := by
      rw [h2]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hprod]
  exact h

end MomentTwoFourBound

/-! ### 2. Equality Case for $(K_{a,b})_S$ with $\sigma = 0$ and $\sigma = n$ -/

section CompleteBipartiteEquality

/-- Graph isomorphism between `completeBipartiteGraph (Fin a) (Fin b)` and
`completeMultipartiteGraphFin ![a, b]`. -/
private def completeBipartiteIsoMultipartite (a b : ℕ) :
    completeBipartiteGraph (Fin a) (Fin b) ≃g completeMultipartiteGraphFin ![a, b] where
  toFun
    | .inl i => ⟨0, i⟩
    | .inr j => ⟨1, j⟩
  invFun x := match x with
    | ⟨⟨0, _⟩, i⟩ => .inl i
    | ⟨⟨1, _⟩, j⟩ => .inr j
  left_inv x := by rcases x with i | j <;> rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, i⟩
    rcases k with _ | _ | k
    · rfl
    · rfl
    · omega
  map_rel_iff' := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j' <;> simp

/-- Exact graph energy of the complete bipartite graph `K_{a,b}` for `1 ≤ a, 1 ≤ b`:
`E(K_{a,b}) = 2 * √(a * b)`. -/
theorem energy_completeBipartiteGraph (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).energy = 2 * Real.sqrt ((a : ℝ) * b) := by
  have heq :
      (completeBipartiteGraph (Fin a) (Fin b)).energy =
        (completeMultipartiteGraphFin ![a, b]).energy :=
    (completeBipartiteIsoMultipartite a b).energy_eq
  rw [heq, ← (completeMultipartiteGraphFin ![a, b]).weightedEnergy_adjWeight_eq_energy,
    weightedEnergy_completeBipartiteFin ha hb adjWeight fun _ _ ↦ rfl, adjWeight_def]
  norm_num

/-- For all `a, b : ℕ`, `M_2((K_{a,b})_∅) = 2 * a * b`. -/
theorem selfLoopTwistedMoment_completeBipartiteGraph_two_empty (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) ∅ 2 =
      2 * (a : ℝ) * b := by
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    have hc : Fintype.card (Fin 0 ⊕ Fin 0) = 0 := by simp
    have : IsEmpty (Fin (Fintype.card (Fin 0 ⊕ Fin 0))) :=
      ⟨fun i ↦ by have h := i.isLt; omega⟩
    simp [selfLoopTwistedMoment_eq_sum]
  · have : Nonempty (Fin a ⊕ Fin b) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, ha⟩⟩
    rw [selfLoopTwistedMoment_two]
    have he := (card_edgeFinset_and_sum_sq_completeBipartiteGraph a b).1
    simp only [he, Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      add_zero, sub_zero, Nat.cast_mul]
    ring

/-- For `1 ≤ a`, `M_2((K_{a,b})_{univ}) = 2 * a * b`. -/
theorem selfLoopTwistedMoment_completeBipartiteGraph_two_univ (a b : ℕ) (ha : 1 ≤ a)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) Finset.univ 2 =
      2 * (a : ℝ) * b := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  rw [selfLoopTwistedMoment_univ_eq_empty]
  exact selfLoopTwistedMoment_completeBipartiteGraph_two_empty a b

/-- For all `a, b : ℕ`, `M_4((K_{a,b})_∅) = 2 * (a * b) ^ 2`. -/
theorem selfLoopTwistedMoment_completeBipartiteGraph_four_empty (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) ∅ 4 =
      2 * ((a : ℝ) * b) ^ 2 := by
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    have hc : Fintype.card (Fin 0 ⊕ Fin 0) = 0 := by simp
    have : IsEmpty (Fin (Fintype.card (Fin 0 ⊕ Fin 0))) :=
      ⟨fun i ↦ by have h := i.isLt; omega⟩
    simp [selfLoopTwistedMoment_eq_sum]
  · have : Nonempty (Fin a ⊕ Fin b) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, ha⟩⟩
    rw [selfLoopTwistedMoment_four]
    simp only [Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 4 ≠ 0),
      selfLoopClosedWalkCount_completeBipartiteGraph_four_empty]
    push_cast
    ring

/-- For `1 ≤ a`, `M_4((K_{a,b})_{univ}) = 2 * (a * b) ^ 2`. -/
theorem selfLoopTwistedMoment_completeBipartiteGraph_four_univ (a b : ℕ) (ha : 1 ≤ a)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) Finset.univ 4 =
      2 * ((a : ℝ) * b) ^ 2 := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  rw [selfLoopTwistedMoment_univ_eq_empty]
  exact selfLoopTwistedMoment_completeBipartiteGraph_four_empty a b

/-- Equality in the `(2, 4)`-moment energy lower bound for `(K_{a,b})_∅` (`1 ≤ a, 1 ≤ b`). -/
theorem selfLoopEnergy_completeBipartiteGraph_eq_sqrt_empty (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    selfLoopEnergy (completeBipartiteGraph (Fin a) (Fin b)) ∅ =
      Real.sqrt (selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) ∅ 2 ^ 3 /
        selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) ∅ 4) := by
  rw [selfLoopEnergy_empty, energy_completeBipartiteGraph a b ha hb,
    selfLoopTwistedMoment_completeBipartiteGraph_two_empty,
    selfLoopTwistedMoment_completeBipartiteGraph_four_empty]
  have hab : (0 : ℝ) < (a : ℝ) * b := by positivity
  have hid :
      (2 * (a : ℝ) * b) ^ 3 / (2 * ((a : ℝ) * b) ^ 2) = 4 * ((a : ℝ) * b) := by
    field_simp
    ring
  rw [hid, show (4 : ℝ) * ((a : ℝ) * b) = (2 : ℝ) ^ 2 * ((a : ℝ) * b) by ring,
    Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]

/-- Equality in the `(2, 4)`-moment energy lower bound for `(K_{a,b})_{univ}`
(`σ = n`, `1 ≤ a, 1 ≤ b`). -/
theorem selfLoopEnergy_completeBipartiteGraph_eq_sqrt_univ (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    selfLoopEnergy (completeBipartiteGraph (Fin a) (Fin b)) Finset.univ =
      Real.sqrt (selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) Finset.univ 2 ^ 3 /
        selfLoopTwistedMoment (completeBipartiteGraph (Fin a) (Fin b)) Finset.univ 4) := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  rw [selfLoopEnergy_univ_eq_energy, selfLoopTwistedMoment_univ_eq_empty,
    selfLoopTwistedMoment_univ_eq_empty, ← selfLoopEnergy_empty]
  exact selfLoopEnergy_completeBipartiteGraph_eq_sqrt_empty a b ha hb

end CompleteBipartiteEquality

/-! ### 3. Rayleigh-Quotient Linear Bound and Power Lower Bounds for $\mathcal{M}_3, \mathcal{M}_4$
-/

section RayleighAndMomentBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_sum_selfLoopAdjMatrix_real (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, selfLoopAdjMatrix G S ℝ u v = 2 * (#G.edgeFinset : ℝ) + S.card := by
  have hrow : ∀ u : V,
      ∑ v : V, selfLoopAdjMatrix G S ℝ u v =
        (G.degree u : ℝ) + (if u ∈ S then 1 else 0) := fun u ↦ by
    have hsplit := Finset.add_sum_erase (s := Finset.univ)
      (f := fun v ↦ selfLoopAdjMatrix G S ℝ u v) (a := u) (Finset.mem_univ u)
    rw [← hsplit, selfLoopAdjMatrix_apply_self]
    have hoff : ∑ v ∈ Finset.univ.erase u, selfLoopAdjMatrix G S ℝ u v = (G.degree u : ℝ) := by
      have heq : ∑ v ∈ Finset.univ.erase u, selfLoopAdjMatrix G S ℝ u v =
          ∑ v ∈ Finset.univ.erase u, if G.Adj u v then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        exact selfLoopAdjMatrix_apply_of_ne G S ℝ (Finset.mem_erase.mp hv).1.symm
      rw [heq]
      have htot : ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) =
          (if G.Adj u u then (1 : ℝ) else 0) +
            ∑ v ∈ Finset.univ.erase u, if G.Adj u v then (1 : ℝ) else 0 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)).symm
      simp only [G.loopless.irrefl u, ↓reduceIte, zero_add] at htot
      rw [← htot, Finset.sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    rw [hoff]
    ring
  simp_rw [hrow, Finset.sum_add_distrib]
  have hdeg : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hloop : ∑ u : V, (if u ∈ S then (1 : ℝ) else 0) = S.card := by
    simp [Finset.sum_ite_mem]
  rw [hdeg, hloop]

private lemma sum_sq_sum_eigenvectorUnitary (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    let hA := isHermitian_selfLoopAdjMatrix_real G S
    let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
    ∑ k : V, (∑ u : V, U u k) ^ 2 = (Fintype.card V : ℝ) := by
  intro hA U
  have hmul : U * Uᵀ = 1 := by
    have hstar : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hstar
  have h0 : ∑ k : V, (∑ u : V, U u k) ^ 2 = ∑ u : V, ∑ v : V, ∑ k : V, U u k * U v k := by
    have hterm : ∀ k : V, (∑ u : V, U u k) ^ 2 = ∑ u : V, ∑ v : V, U u k * U v k := fun k ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact Finset.sum_comm
  have hdiag : ∀ u v : V, ∑ k : V, U u k * U v k = if u = v then (1 : ℝ) else 0 := fun u v ↦ by
    have hij := congrArg (fun M : Matrix V V ℝ ↦ M u v) hmul
    simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  rw [h0]
  simp [hdiag]

/-- **Linear lower bound on self-loop energy**: for every nonempty finite self-loop graph `G_S`,
`4 * #G.edgeFinset / Fintype.card V ≤ selfLoopEnergy G S`. -/
theorem four_mul_card_edgeFinset_div_card_le_selfLoopEnergy [Nonempty V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] :
    4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) ≤ selfLoopEnergy G S := by
  let hA := isHermitian_selfLoopAdjMatrix_real G S
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hspec :
      ∑ u : V, ∑ v : V, selfLoopAdjMatrix G S ℝ u v =
        ∑ k : V, hA.eigenvalues k * (∑ u : V, U u k) ^ 2 := by
    have hentry : ∀ u v : V, selfLoopAdjMatrix G S ℝ u v =
        ∑ k : V, hA.eigenvalues k * (U u k * U v k) := fun u v ↦ by
      have h := hA.apply_eq_sum_eigenvalues u v
      simpa [U, RCLike.ofReal_real_eq_id, id_eq, star_trivial, mul_assoc] using h
    simp_rw [hentry]
    calc
      ∑ u : V, ∑ v : V, ∑ k : V, hA.eigenvalues k * (U u k * U v k)
          = ∑ u : V, ∑ k : V, ∑ v : V, hA.eigenvalues k * (U u k * U v k) := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ k : V, ∑ u : V, ∑ v : V, hA.eigenvalues k * (U u k * U v k) := Finset.sum_comm
      _ = ∑ k : V, hA.eigenvalues k * (∑ u : V, U u k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hle_lam0 : ∀ k : V, hA.eigenvalues k ≤ selfLoopAdjEigenvalues G S i0 := fun k ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hk : hA.eigenvalues k = selfLoopAdjEigenvalues G S (e.symm k) := by
      have h := (hA.eigenvalues_apply_equivOfCardEq (e.symm k)).symm
      rw [← selfLoopAdjEigenvalues_def] at h
      simpa [e] using h.symm
    rw [hk]
    exact (selfLoopAdjEigenvalues_antitone G S) (Fin.zero_le (e.symm k))
  have hray :
      2 * (#G.edgeFinset : ℝ) + S.card ≤
        selfLoopAdjEigenvalues G S i0 * (Fintype.card V : ℝ) := by
    calc
      2 * (#G.edgeFinset : ℝ) + S.card
          = ∑ u : V, ∑ v : V, selfLoopAdjMatrix G S ℝ u v :=
              (sum_sum_selfLoopAdjMatrix_real G S).symm
      _ = ∑ k : V, hA.eigenvalues k * (∑ u : V, U u k) ^ 2 := hspec
      _ ≤ ∑ k : V, selfLoopAdjEigenvalues G S i0 * (∑ u : V, U u k) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle_lam0 k) (sq_nonneg _)
      _ = selfLoopAdjEigenvalues G S i0 * ∑ k : V, (∑ u : V, U u k) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = selfLoopAdjEigenvalues G S i0 * (Fintype.card V : ℝ) := by
            rw [sum_sq_sum_eigenvectorUnitary G S]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hx0 :
      2 * (#G.edgeFinset : ℝ) / Fintype.card V ≤
        selfLoopAdjEigenvalues G S i0 - (S.card : ℝ) / Fintype.card V := by
    rw [div_le_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    linarith
  let x : Fin (Fintype.card V) → ℝ := fun i ↦
    selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V
  have hsum0 : ∑ i : Fin (Fintype.card V), x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sum_selfLoopAdjEigenvalues_eq_card, mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hsplit : x i0 + ∑ i ∈ Finset.univ.erase i0, x i = 0 := by
    simpa [Finset.add_sum_erase _ x (Finset.mem_univ i0)] using hsum0
  have h2x0 : 2 * x i0 = x i0 - ∑ i ∈ Finset.univ.erase i0, x i := by linarith
  have hE : 2 * x i0 ≤ selfLoopEnergy G S := by
    rw [selfLoopEnergy_def, ← Finset.add_sum_erase Finset.univ (fun i ↦ |x i|) (Finset.mem_univ i0)]
    have hrest : -∑ i ∈ Finset.univ.erase i0, x i ≤ ∑ i ∈ Finset.univ.erase i0, |x i| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ neg_le_abs (x i)
    linarith [le_abs_self (x i0)]
  calc
    4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)
        = 2 * (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) := by ring
    _ ≤ 2 * x i0 := mul_le_mul_of_nonneg_left hx0 (by norm_num)
    _ ≤ selfLoopEnergy G S := hE

/-- Connected graph specialization of `four_mul_card_edgeFinset_div_card_le_selfLoopEnergy`. -/
theorem four_mul_card_edgeFinset_div_card_le_selfLoopEnergy_of_connected (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] (hconn : G.Connected) :
    4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) ≤ selfLoopEnergy G S := by
  have : Nonempty V := hconn.nonempty
  exact four_mul_card_edgeFinset_div_card_le_selfLoopEnergy G S

/-- **Cubic-edge lower bound on the third twisted moment**:
`64 * m^3 / n^5 ≤ M_3(G_S)` for every nonempty finite self-loop graph `G_S`. -/
theorem selfLoopTwistedMoment_three_ge_div [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    64 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 5 ≤
      selfLoopTwistedMoment G S 3 := by
  by_cases he : 1 ≤ #G.edgeFinset
  · have hE_pos : 0 < selfLoopEnergy G S := selfLoopEnergy_pos G S he
    have hM2_pos : 0 < selfLoopTwistedMoment G S 2 := selfLoopTwistedMoment_two_pos G S he
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hE_lb := four_mul_card_edgeFinset_div_card_le_selfLoopEnergy G S
    have hM2_lb : selfLoopEnergy G S ^ 2 / Fintype.card V ≤ selfLoopTwistedMoment G S 2 := by
      simpa [selfLoopTwistedMoment_one] using
        selfLoopTwistedMoment_sq_div_card_le G S (q := 1) zero_le_one
    have hratio := selfLoopTwistedMoment_ratio_mono_step G S he 1
    simp only [Nat.cast_one] at hratio
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
      selfLoopTwistedMoment_one] at hratio
    have hM3_ge_M2 :
        selfLoopTwistedMoment G S 2 ^ 2 / selfLoopEnergy G S ≤ selfLoopTwistedMoment G S 3 := by
      rw [div_le_div_iff₀ hE_pos hM2_pos] at hratio
      rw [div_le_iff₀ hE_pos]
      linarith
    have hM3_ge_E :
        selfLoopEnergy G S ^ 3 / (Fintype.card V : ℝ) ^ 2 ≤ selfLoopTwistedMoment G S 3 := by
      have hsq : (selfLoopEnergy G S ^ 2 / Fintype.card V) ^ 2 ≤
          selfLoopTwistedMoment G S 2 ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM2_lb 2
      have hdiv :
          (selfLoopEnergy G S ^ 2 / Fintype.card V) ^ 2 / selfLoopEnergy G S ≤
            selfLoopTwistedMoment G S 2 ^ 2 / selfLoopEnergy G S :=
        div_le_div_of_nonneg_right hsq hE_pos.le
      have hid :
          (selfLoopEnergy G S ^ 2 / Fintype.card V) ^ 2 / selfLoopEnergy G S =
            selfLoopEnergy G S ^ 3 / (Fintype.card V : ℝ) ^ 2 := by
        field_simp
      rw [hid] at hdiv
      exact hdiv.trans hM3_ge_M2
    have hpow3 :
        (4 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 3 ≤ selfLoopEnergy G S ^ 3 :=
      pow_le_pow_left₀ (by positivity) hE_lb 3
    have hdiv3 :
        (4 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 3 / (Fintype.card V : ℝ) ^ 2 ≤
          selfLoopEnergy G S ^ 3 / (Fintype.card V : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hpow3 (sq_nonneg _)
    have hid3 :
        (4 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 3 / (Fintype.card V : ℝ) ^ 2 =
          64 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 5 := by
      field_simp
      ring
    rw [hid3] at hdiv3
    exact hdiv3.trans hM3_ge_E
  · have hm0 : #G.edgeFinset = 0 := by omega
    rw [hm0]
    simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div]
    exact selfLoopTwistedMoment_nonneg G S 3

/-- Connected graph specialization of `selfLoopTwistedMoment_three_ge_div`. -/
theorem selfLoopTwistedMoment_three_ge_div_of_connected (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    64 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 5 ≤
      selfLoopTwistedMoment G S 3 := by
  have : Nonempty V := hconn.nonempty
  exact selfLoopTwistedMoment_three_ge_div G S

/-- **Quartic-edge lower bound on the fourth twisted moment**:
`256 * m^4 / n^7 ≤ M_4(G_S)` for every nonempty finite self-loop graph `G_S`. -/
theorem selfLoopTwistedMoment_four_ge_div [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    256 * (#G.edgeFinset : ℝ) ^ 4 / (Fintype.card V : ℝ) ^ 7 ≤
      selfLoopTwistedMoment G S 4 := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hE_lb := four_mul_card_edgeFinset_div_card_le_selfLoopEnergy G S
  have hM4_lb : selfLoopEnergy G S ^ 4 / (Fintype.card V : ℝ) ^ 3 ≤
      selfLoopTwistedMoment G S 4 := by
    simpa [selfLoopTwistedMoment_one] using
      selfLoopTwistedMoment_pow_four_div_card_cube_le G S (q := 1) zero_le_one
  have hpow4 :
      (4 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 4 ≤ selfLoopEnergy G S ^ 4 :=
    pow_le_pow_left₀ (by positivity) hE_lb 4
  have hdiv4 :
      (4 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 4 / (Fintype.card V : ℝ) ^ 3 ≤
        selfLoopEnergy G S ^ 4 / (Fintype.card V : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right hpow4 (pow_nonneg hn_pos.le 3)
  have hid4 :
      (4 * (#G.edgeFinset : ℝ) / Fintype.card V) ^ 4 / (Fintype.card V : ℝ) ^ 3 =
        256 * (#G.edgeFinset : ℝ) ^ 4 / (Fintype.card V : ℝ) ^ 7 := by
    field_simp
    ring
  rw [hid4] at hdiv4
  exact hdiv4.trans hM4_lb

/-- Connected graph specialization of `selfLoopTwistedMoment_four_ge_div`. -/
theorem selfLoopTwistedMoment_four_ge_div_of_connected (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    256 * (#G.edgeFinset : ℝ) ^ 4 / (Fintype.card V : ℝ) ^ 7 ≤
      selfLoopTwistedMoment G S 4 := by
  have : Nonempty V := hconn.nonempty
  exact selfLoopTwistedMoment_four_ge_div G S

end RayleighAndMomentBounds

/-! ### 4. General `(r, s, t)` Energy Lower Bound (`4r = s + t + 2`) -/

section GeneralEnergyBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Product form of the `(r, s, t)` energy lower bound**: for any finite self-loop graph `G_S`
and any `r : ℝ` and `0 ≤ s, t` with `4 * r = s + t + 2`,
`M_r(G_S)^2 ≤ E(G_S) * √(M_s(G_S) * M_t(G_S))`. -/
theorem twistedMoment_sq_le_energy_mul_sqrt (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h4 : 4 * r = s + t + 2) :
    selfLoopTwistedMoment G S r ^ 2 ≤ selfLoopEnergy G S *
      Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) := by
  let k : ℝ := 2 * r - 1
  have h12_r : (1 / 2 : ℝ) ≤ r := by linarith
  have hk_eq : k = (s + t) / 2 := by dsimp [k]; linarith
  have h1 :
      selfLoopTwistedMoment G S r ^ 2 ≤
        selfLoopTwistedMoment G S k * selfLoopEnergy G S := by
    have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := (1 / 2 : ℝ)) (q := r)
      (by norm_num) h12_r
    rw [show 2 * r - 2 * (1 / 2 : ℝ) = k by dsimp [k]; ring,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, selfLoopTwistedMoment_one] at h
    exact h
  have h2 :
      selfLoopTwistedMoment G S k ^ 2 ≤
        selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t := by
    rcases le_total s t with hst | hts
    · have hpq : s / 2 ≤ k := by rw [hk_eq]; linarith
      have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := s / 2) (q := k)
        (by linarith) hpq
      rw [show 2 * k - 2 * (s / 2) = t by rw [hk_eq]; ring,
        show 2 * (s / 2) = s by ring, mul_comm] at h
      exact h
    · have hpq : t / 2 ≤ k := by rw [hk_eq]; linarith
      have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := t / 2) (q := k)
        (by linarith) hpq
      rw [show 2 * k - 2 * (t / 2) = s by rw [hk_eq]; ring,
        show 2 * (t / 2) = t by ring] at h
      exact h
  have hsqrt :
      selfLoopTwistedMoment G S k ≤
        Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) :=
    Real.le_sqrt_of_sq_le h2
  calc
    selfLoopTwistedMoment G S r ^ 2
        ≤ selfLoopTwistedMoment G S k * selfLoopEnergy G S := h1
    _ ≤ Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) *
          selfLoopEnergy G S :=
          mul_le_mul_of_nonneg_right hsqrt (selfLoopEnergy_nonneg G S)
    _ = selfLoopEnergy G S *
          Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) := mul_comm _ _

/-- **General `(r, s, t)` lower bound on self-loop energy**: for any finite self-loop graph `G_S`
with at least one edge (`1 ≤ #G.edgeFinset`) and any `r : ℝ` and `0 ≤ s, t` satisfying
`4 * r = s + t + 2` (which entails `1 / 2 ≤ r`),
`M_r(G_S)^2 / √(M_s(G_S) * M_t(G_S)) ≤ E(G_S)`. -/
theorem selfLoopEnergy_ge_twistedMoment_sq_div_sqrt (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (he : 1 ≤ #G.edgeFinset) {r s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h4 : 4 * r = s + t + 2) :
    selfLoopTwistedMoment G S r ^ 2 /
        Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) ≤
      selfLoopEnergy G S := by
  have hs_pos : 0 < selfLoopTwistedMoment G S s := selfLoopTwistedMoment_pos_real G S he s
  have ht_pos : 0 < selfLoopTwistedMoment G S t := selfLoopTwistedMoment_pos_real G S he t
  have hden_pos : 0 < Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) :=
    Real.sqrt_pos.mpr (mul_pos hs_pos ht_pos)
  exact (div_le_iff₀ hden_pos).mpr (twistedMoment_sq_le_energy_mul_sqrt G S hs ht h4)

/-- Connected graph specialization of `selfLoopEnergy_ge_twistedMoment_sq_div_sqrt` for
`2 ≤ Fintype.card V`. -/
theorem selfLoopEnergy_ge_twistedMoment_sq_div_sqrt_of_connected (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {r s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h4 : 4 * r = s + t + 2) :
    selfLoopTwistedMoment G S r ^ 2 /
        Real.sqrt (selfLoopTwistedMoment G S s * selfLoopTwistedMoment G S t) ≤
      selfLoopEnergy G S :=
  selfLoopEnergy_ge_twistedMoment_sq_div_sqrt G S
    (one_le_card_edgeFinset_of_connected' G hconn hn) hs ht h4

end GeneralEnergyBound

/-! ### 5. Concrete `[Nontrivial]` Sanity Checks -/

section Witnesses

/-- Joint intended-domain check of the self-loop energy lower bounds on `(K_{2,3})_{univ}`:
full-loop energy equals `2 * √6`, matching `√(M_2^3 / M_4)`, and exceeds `4 * m / n = 24 / 5`. -/
theorem selfLoopEnergy_completeBipartiteGraph_two_three_univ_witness :
    ∃ (_ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj),
      selfLoopEnergy (completeBipartiteGraph (Fin 2) (Fin 3)) Finset.univ = 2 * Real.sqrt 6 ∧
        4 * (#(completeBipartiteGraph (Fin 2) (Fin 3)).edgeFinset : ℝ) /
            (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) =
          24 / 5 ∧
        (24 / 5 : ℝ) ≤ selfLoopEnergy (completeBipartiteGraph (Fin 2) (Fin 3)) Finset.univ := by
  classical
  refine ⟨inferInstance, ?_⟩
  have hE :
      selfLoopEnergy (completeBipartiteGraph (Fin 2) (Fin 3)) Finset.univ = 2 * Real.sqrt 6 := by
    have : Nonempty (Fin 2 ⊕ Fin 3) := ⟨.inl 0⟩
    rw [selfLoopEnergy_univ_eq_energy, energy_completeBipartiteGraph 2 3 (by decide) (by decide)]
    norm_num
  have he : #(completeBipartiteGraph (Fin 2) (Fin 3)).edgeFinset = 6 := by
    simpa using (card_edgeFinset_and_sum_sq_completeBipartiteGraph 2 3).1
  have hrhs :
      4 * (#(completeBipartiteGraph (Fin 2) (Fin 3)).edgeFinset : ℝ) /
          (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) =
        24 / 5 := by
    rw [he, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hlb := four_mul_card_edgeFinset_div_card_le_selfLoopEnergy
    (completeBipartiteGraph (Fin 2) (Fin 3)) Finset.univ
  rw [hrhs] at hlb
  exact ⟨hE, hrhs, hlb⟩

/-- Concrete equality check for the `(r, s, t)` energy lower bound (`r = 1/2, s = 0, t = 0`,
`4*(1/2) = 0 + 0 + 2`) on `K_2` with no loops (`E(K_2) = 2`). -/
theorem selfLoopEnergy_top_fin_two_bounds_witness :
    selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ∅ = 2 ∧
      selfLoopTwistedMoment (⊤ : SimpleGraph (Fin 2)) ∅ (1 / 2) ^ 2 /
          Real.sqrt (selfLoopTwistedMoment (⊤ : SimpleGraph (Fin 2)) ∅ 0 *
            selfLoopTwistedMoment (⊤ : SimpleGraph (Fin 2)) ∅ 0) ≤
        selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ∅ := by
  have he1 : 1 ≤ #(⊤ : SimpleGraph (Fin 2)).edgeFinset := by decide
  have hE : selfLoopEnergy (⊤ : SimpleGraph (Fin 2)) ∅ = 2 := by
    rw [selfLoopEnergy_empty, energy_top (by decide : 1 ≤ 2)]
    norm_num
  exact ⟨hE, selfLoopEnergy_ge_twistedMoment_sq_div_sqrt (⊤ : SimpleGraph (Fin 2)) ∅ he1
    le_rfl le_rfl (by norm_num)⟩

end Witnesses

end Papers.arxiv_2509_17035
