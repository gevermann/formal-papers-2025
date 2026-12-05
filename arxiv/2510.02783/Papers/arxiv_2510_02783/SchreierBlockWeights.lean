module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02783.ConditionA
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Higher-Order Schreier Block Weights and Block Norms

Constructs normalized non-negative weight blocks on intervals $[M, M + L)$ whose intersection with
every $E \in S_\gamma$ ($\gamma < \omega_1$) has total weight at most $1 / (D + 1)$ (Beanland and
Chu, *Canad. J. Math.* **76** (2024), Theorem 1.11), together with the block-index decomposition
and block norms used in `BeanlandChuCounterexample.lean`.

## Main declarations

- `exists_schreier_block_weights`: inductive construction of normalized weight blocks for `S_γ`
  (`γ < ω₁`).

## Source correspondence

- `main.tex:235-241` (`\cite[Theorem 1.11]{Chu_1}`): `exists_schreier_block_weights`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set
open scoped ENNReal Ordinal Topology

namespace Papers.arxiv_2510_02783

section BlockWeights

private def padWeights (pad L' : ℕ) (w' : Fin L' → ℝ) : Fin (pad + L') → ℝ :=
  Fin.addCases (fun _ ↦ 0) w'

private lemma padWeights_of_lt {pad L' : ℕ} (w' : Fin L' → ℝ) (j : Fin (pad + L'))
    (hj : j.1 < pad) : padWeights pad L' w' j = 0 := by
  have heq : j = Fin.castAdd L' ⟨j.1, hj⟩ := Fin.ext rfl
  rw [heq, padWeights, Fin.addCases_left]

private lemma pad_block_weights {sys : ApproxSystem} {γ : Ordinal.{0}} {M pad D L' : ℕ}
    {w' : Fin L' → ℝ} (hw'_nn : ∀ i, 0 ≤ w' i) (hw'_sum : ∑ i, w' i = 1)
    (hw'_bound : ∀ E ∈ SchreierFamily sys γ,
      ∑ i : Fin L', (if (M + pad) + i.1 ∈ E then w' i else 0) ≤ 1 / ((D : ℝ) + 1)) :
    (∀ i, 0 ≤ padWeights pad L' w' i) ∧
    (∑ i, padWeights pad L' w' i = 1) ∧
    (∀ E ∈ SchreierFamily sys γ,
      ∑ i : Fin (pad + L'), (if M + i.1 ∈ E then padWeights pad L' w' i else 0) ≤
        1 / ((D : ℝ) + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun _ ↦ ?_) (fun j ↦ ?_) i
    · simp [padWeights]
    · simp [padWeights, hw'_nn j]
  · dsimp only [padWeights]
    rw [Fin.sum_univ_add]
    simp [hw'_sum]
  · intro E hE
    rw [Fin.sum_univ_add]
    have hleft : ∑ i : Fin pad,
        (if M + (Fin.castAdd L' i).1 ∈ E then padWeights pad L' w' (Fin.castAdd L' i) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [padWeights]
    have hright : ∑ j : Fin L',
        (if M + (Fin.natAdd pad j).1 ∈ E then padWeights pad L' w' (Fin.natAdd pad j) else 0) =
        ∑ j : Fin L', (if (M + pad) + j.1 ∈ E then w' j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [padWeights, Nat.add_assoc]
    rw [hleft, zero_add, hright]
    exact hw'_bound E hE

private lemma exists_schreier_block_weights_add_one (sys : ApproxSystem) {γ : Ordinal.{0}}
    (_hγ' : γ < ω₁)
    (ih : ∀ (M D : ℕ), ∃ (L : ℕ) (w : Fin L → ℝ), 1 ≤ L ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ E ∈ SchreierFamily sys γ,
        ∑ i : Fin L, (if M + i.1 ∈ E then w i else 0) ≤ 1 / ((D : ℝ) + 1)))
    (M D : ℕ) :
    ∃ (L : ℕ) (w : Fin L → ℝ), 1 ≤ L ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ E ∈ SchreierFamily sys (γ + 1),
        ∑ i : Fin L, (if M + i.1 ∈ E then w i else 0) ≤ 1 / ((D : ℝ) + 1)) := by
  let K : ℕ := 2 * (D + 1)
  have hK_pos : (0 : ℝ) < K := by dsimp only [K]; positivity
  let stepFn : ℕ → Σ L : ℕ, (Fin L → ℝ) := fun M_r ↦
    let D_r := (M_r + 1) * K
    let h := ih M_r D_r
    ⟨h.choose, h.choose_spec.choose⟩
  let blocks : ℕ → ℕ × (Σ L : ℕ, (Fin L → ℝ)) :=
    Nat.rec ⟨M, stepFn M⟩ fun _ prev ↦
      let M_next := prev.1 + prev.2.1
      ⟨M_next, stepFn M_next⟩
  have hblocks_spec : ∀ r : ℕ,
      1 ≤ (blocks r).2.1 ∧
      (∀ i, 0 ≤ (blocks r).2.2 i) ∧
      (∑ i, (blocks r).2.2 i = 1) ∧
      (∀ F ∈ SchreierFamily sys γ,
        ∑ i : Fin (blocks r).2.1, (if (blocks r).1 + i.1 ∈ F then (blocks r).2.2 i else 0) ≤
          1 / (((((blocks r).1 + 1) * K : ℕ) : ℝ) + 1)) := by
    intro r
    cases r with
    | zero =>
      dsimp only [blocks, stepFn]
      have h := (ih M ((M + 1) * K)).choose_spec.choose_spec
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    | succ r =>
      dsimp only [blocks, stepFn]
      set M_next := (blocks r).1 + (blocks r).2.1
      have h := (ih M_next ((M_next + 1) * K)).choose_spec.choose_spec
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hM_step : ∀ r : ℕ, (blocks (r + 1)).1 = (blocks r).1 + (blocks r).2.1 := fun _ ↦ rfl
  have hM_mono : Monotone (fun r ↦ (blocks r).1) := by
    refine monotone_nat_of_le_succ fun r ↦ ?_
    rw [hM_step]
    omega
  have hcat : ∀ m : ℕ, ∃ (L_m : ℕ) (w_m : Fin L_m → ℝ),
      L_m = (blocks m).1 - M ∧
      (∀ i, 0 ≤ w_m i) ∧
      (∑ i, w_m i = (m : ℝ)) ∧
      (∀ E ∈ SchreierFamily sys (γ + 1),
        ∑ i : Fin L_m, (if M + i.1 ∈ E then w_m i else 0) ≤
          1 + ((m : ℝ) / (K : ℝ))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun i ↦ Fin.elim0 i, by simp [blocks], fun i ↦ Fin.elim0 i, by simp, ?_⟩
      intro E _
      simp
    | succ m ih_m =>
      obtain ⟨L_m, w_m, hLm_eq, hwm_nn, hwm_sum, hwm_bnd⟩ := ih_m
      have hM_ge : M ≤ (blocks m).1 := hM_mono (Nat.zero_le m)
      have hLm_add : M + L_m = (blocks m).1 := by omega
      obtain ⟨hLr1, hwr_nn, hwr_sum, hwr_bnd⟩ := hblocks_spec m
      let L_next := L_m + (blocks m).2.1
      let w_next : Fin L_next → ℝ := Fin.addCases w_m (blocks m).2.2
      refine ⟨L_next, w_next, ?_, ?_, ?_, ?_⟩
      · rw [hM_step]; omega
      · intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [w_next] using hwm_nn j
        · simpa [w_next] using hwr_nn j
      · dsimp only [w_next, L_next]
        rw [Fin.sum_univ_add]
        simp [hwm_sum, hwr_sum]
      · intro E hE
        dsimp only [w_next, L_next]
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
        have hshift : ∀ j : Fin (blocks m).2.1, M + (L_m + j.1) = (blocks m).1 + j.1 := by
          intro j; omega
        simp_rw [hshift]
        by_cases hearlier : ∃ i : Fin L_m, M + i.1 ∈ E
        · obtain ⟨i₀, hi₀⟩ := hearlier
          have hE_step := hE
          rw [schreierFamily_add_one, mem_schreierStep_iff] at hE_step
          obtain ⟨k, Fs, hFs_mem, hk_le, _, rfl⟩ := hE_step
          obtain ⟨s₀, _, hs₀⟩ := Finset.mem_biUnion.mp hi₀
          have hk_le_M : k ≤ (blocks m).1 := by
            have h1 := hk_le s₀ (M + i₀.1) hs₀
            omega
          have hblock_m : ∑ j : Fin (blocks m).2.1,
              (if (blocks m).1 + j.1 ∈ Finset.univ.biUnion Fs then
                (blocks m).2.2 j else 0) ≤ 1 / (K : ℝ) := by
            have hpt : ∀ j : Fin (blocks m).2.1,
                (if (blocks m).1 + j.1 ∈ Finset.univ.biUnion Fs then
                  (blocks m).2.2 j else 0) ≤
                ∑ s : Fin k,
                  (if (blocks m).1 + j.1 ∈ Fs s then (blocks m).2.2 j else 0) := by
              intro j
              split_ifs with hj
              · rw [Finset.mem_biUnion] at hj
                obtain ⟨s, hs, hjs⟩ := hj
                exact (Finset.single_le_sum
                  (fun s' _ ↦ by split_ifs <;> [exact hwr_nn j; exact le_rfl]) hs).trans'
                  (by simp [hjs])
              · exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact hwr_nn j; exact le_rfl]
            calc ∑ j : Fin (blocks m).2.1,
                    (if (blocks m).1 + j.1 ∈ Finset.univ.biUnion Fs then
                      (blocks m).2.2 j else 0)
                ≤ ∑ j : Fin (blocks m).2.1, ∑ s : Fin k,
                    (if (blocks m).1 + j.1 ∈ Fs s then (blocks m).2.2 j else 0) :=
                  Finset.sum_le_sum fun j _ ↦ hpt j
              _ = ∑ s : Fin k, ∑ j : Fin (blocks m).2.1,
                    (if (blocks m).1 + j.1 ∈ Fs s then (blocks m).2.2 j else 0) :=
                  Finset.sum_comm
              _ ≤ ∑ _s : Fin k,
                    (1 / (((((blocks m).1 + 1) * K : ℕ) : ℝ) + 1)) :=
                  Finset.sum_le_sum fun s _ ↦ hwr_bnd (Fs s) (hFs_mem s)
              _ = (k : ℝ) * (1 / (((((blocks m).1 + 1) * K : ℕ) : ℝ) + 1)) := by
                  simp [nsmul_eq_mul]
              _ ≤ ((blocks m).1 : ℝ) * (1 / (((((blocks m).1 + 1) * K : ℕ) : ℝ) + 1)) := by
                  gcongr
              _ ≤ 1 / (K : ℝ) := by
                  have hpos1 : (0 : ℝ) < (((blocks m).1 + 1) * K : ℕ) + 1 := by positivity
                  rw [mul_one_div, div_le_div_iff₀ hpos1 hK_pos]
                  push_cast
                  nlinarith
          have h1 := hwm_bnd (Finset.univ.biUnion Fs) hE
          have hcast : ((m + 1 : ℕ) : ℝ) / (K : ℝ) = (m : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by
            push_cast; ring
          calc (∑ x : Fin L_m, if M + x.1 ∈ Finset.univ.biUnion Fs then w_m x else 0) +
                  (∑ x : Fin (blocks m).2.1,
                    if (blocks m).1 + x.1 ∈ Finset.univ.biUnion Fs then
                      (blocks m).2.2 x else 0)
              ≤ (1 + (m : ℝ) / (K : ℝ)) + 1 / (K : ℝ) := add_le_add h1 hblock_m
            _ = 1 + ((m + 1 : ℕ) : ℝ) / (K : ℝ) := by linarith
        · have hleft0 : ∑ i : Fin L_m, (if M + i.1 ∈ E then w_m i else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hnot : M + i.1 ∉ E := fun h ↦ hearlier ⟨i, h⟩
            simp [hnot]
          have hright1 : ∑ j : Fin (blocks m).2.1,
              (if (blocks m).1 + j.1 ∈ E then (blocks m).2.2 j else 0) ≤ 1 := by
            calc ∑ j : Fin (blocks m).2.1,
                    (if (blocks m).1 + j.1 ∈ E then (blocks m).2.2 j else 0)
                ≤ ∑ j : Fin (blocks m).2.1, (blocks m).2.2 j :=
                  Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hwr_nn j]
              _ = 1 := hwr_sum
          rw [hleft0, zero_add]
          have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
          linarith
  obtain ⟨L_K, w_K, hLK_eq, hwK_nn, hwK_sum, hwK_bnd⟩ := hcat K
  have hLK_pos : 1 ≤ L_K := by
    have h0 : M < (blocks K).1 := by
      have h1 : (blocks 0).1 < (blocks 1).1 := by
        change (blocks 0).1 < (blocks (0 + 1)).1
        rw [hM_step 0]
        have := (hblocks_spec 0).1
        omega
      have hK_ge1 : 1 ≤ K := by change 1 ≤ 2 * (D + 1); omega
      have h2 : (blocks 1).1 ≤ (blocks K).1 := hM_mono hK_ge1
      have hb0 : (blocks 0).1 = M := rfl
      omega
    omega
  refine ⟨L_K, fun i ↦ w_K i / (K : ℝ), hLK_pos,
    fun i ↦ div_nonneg (hwK_nn i) hK_pos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, hwK_sum]
    field_simp [hK_pos.ne']
  · intro E hE
    have hsum_div : ∑ i : Fin L_K, (if M + i.1 ∈ E then w_K i / (K : ℝ) else 0) =
        (∑ i : Fin L_K, (if M + i.1 ∈ E then w_K i else 0)) / (K : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_div]
    calc (∑ i : Fin L_K, (if M + i.1 ∈ E then w_K i else 0)) / (K : ℝ)
        ≤ (1 + (K : ℝ) / (K : ℝ)) / (K : ℝ) :=
          div_le_div_of_nonneg_right (hwK_bnd E hE) hK_pos.le
      _ = 1 / ((D : ℝ) + 1) := by
          dsimp only [K]
          push_cast
          field_simp [hK_pos.ne']
          ring

private lemma exists_schreier_block_weights_limit (sys : ApproxSystem) {γ : Ordinal.{0}}
    (hγ : γ < ω₁) (hlim : Order.IsSuccLimit γ)
    (ih : ∀ β < γ, β < ω₁ → ∀ (M D : ℕ), ∃ (L : ℕ) (w : Fin L → ℝ),
      1 ≤ L ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ E ∈ SchreierFamily sys β,
        ∑ i : Fin L, (if M + i.1 ∈ E then w i else 0) ≤ 1 / ((D : ℝ) + 1)))
    (M D : ℕ) :
    ∃ (L : ℕ) (w : Fin L → ℝ), 1 ≤ L ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ E ∈ SchreierFamily sys γ,
        ∑ i : Fin L, (if M + i.1 ∈ E then w i else 0) ≤ 1 / ((D : ℝ) + 1)) := by
  let K : ℕ := 2 * (D + 1)
  have hK_pos : (0 : ℝ) < K := by dsimp only [K]; positivity
  have hseq_lt : ∀ n : ℕ, sys.approx γ n < γ := fun n ↦ sys.approx_lt γ hlim n
  have hseq_ω₁ : ∀ n : ℕ, sys.approx γ n < ω₁ := fun n ↦ (hseq_lt n).trans hγ
  have hex_pad : ∀ M_r : ℕ, ∃ N_r : ℕ, M_r ≤ N_r ∧
      ∀ n < M_r, ∀ E ∈ SchreierFamily sys (sys.approx γ n),
        (∀ x ∈ E, N_r ≤ x) → E ∈ SchreierFamily sys (sys.approx γ M_r) := by
    intro M_r
    let thr : ℕ → ℕ := fun n ↦
      if h : n < M_r then
        ((isAlmostSubset_iff).mp (isAlmostSubset_schreierFamily sys (sys.approx γ M_r)
          (hseq_ω₁ M_r) (sys.approx γ n) (sys.strictMono γ hγ hlim h))).choose
      else 0
    refine ⟨max M_r ((Finset.range M_r).sup thr), le_max_left _ _, fun n hn E hE hmin ↦ ?_⟩
    have hspec := ((isAlmostSubset_iff).mp (isAlmostSubset_schreierFamily sys (sys.approx γ M_r)
      (hseq_ω₁ M_r) (sys.approx γ n) (sys.strictMono γ hγ hlim hn))).choose_spec
    refine hspec E hE fun x hx ↦ ?_
    have h1 : thr n ≤ (Finset.range M_r).sup thr :=
      Finset.le_sup (f := thr) (Finset.mem_range.mpr hn)
    have h2 : thr n = ((isAlmostSubset_iff).mp (isAlmostSubset_schreierFamily sys
      (sys.approx γ M_r) (hseq_ω₁ M_r) (sys.approx γ n)
      (sys.strictMono γ hγ hlim hn))).choose := by
      dsimp only [thr]; simp [hn]
    have h3 := hmin x hx
    omega
  let firstBlock : Σ L : ℕ, (Fin L → ℝ) :=
    let h := ih (sys.approx γ 0) (hseq_lt 0) (hseq_ω₁ 0) M K
    ⟨h.choose, h.choose_spec.choose⟩
  let succBlock : ℕ → Σ L : ℕ, (Fin L → ℝ) := fun M_next ↦
    let N_r := (hex_pad M_next).choose
    let pad := N_r - M_next
    let h := ih (sys.approx γ M_next) (hseq_lt M_next) (hseq_ω₁ M_next) (M_next + pad) K
    ⟨pad + h.choose, padWeights pad h.choose h.choose_spec.choose⟩
  let blocks : ℕ → ℕ × (Σ L : ℕ, (Fin L → ℝ)) :=
    Nat.rec ⟨M, firstBlock⟩ fun _ prev ↦
      let M_next := prev.1 + prev.2.1
      ⟨M_next, succBlock M_next⟩
  have hblocks_spec : ∀ r : ℕ,
      1 ≤ (blocks r).2.1 ∧
      (∀ i, 0 ≤ (blocks r).2.2 i) ∧
      (∑ i, (blocks r).2.2 i = 1) ∧
      (∀ E ∈ SchreierFamily sys (if r = 0 then sys.approx γ 0 else sys.approx γ (blocks r).1),
        ∑ i : Fin (blocks r).2.1, (if (blocks r).1 + i.1 ∈ E then (blocks r).2.2 i else 0) ≤
          1 / ((K : ℝ) + 1)) := by
    intro r
    cases r with
    | zero =>
      dsimp only [blocks, firstBlock]
      have h := (ih (sys.approx γ 0) (hseq_lt 0) (hseq_ω₁ 0) M K).choose_spec.choose_spec
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    | succ r =>
      dsimp only [blocks, succBlock]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      let M_next := (blocks r).1 + (blocks r).2.1
      let N_r := (hex_pad M_next).choose
      let pad := N_r - M_next
      have h := (ih (sys.approx γ M_next) (hseq_lt M_next) (hseq_ω₁ M_next)
        (M_next + pad) K).choose_spec.choose_spec
      have hp := pad_block_weights h.2.1 h.2.2.1 h.2.2.2
      exact ⟨by omega, hp.1, hp.2.1, hp.2.2⟩
  have hM_step : ∀ r : ℕ, (blocks (r + 1)).1 = (blocks r).1 + (blocks r).2.1 := fun _ ↦ rfl
  have hM_mono : Monotone (fun r ↦ (blocks r).1) := by
    refine monotone_nat_of_le_succ fun r ↦ ?_
    rw [hM_step]; omega
  have hcat : ∀ m : ℕ, ∃ (L_m : ℕ) (w_m : Fin L_m → ℝ),
      L_m = (blocks m).1 - M ∧
      (∀ i, 0 ≤ w_m i) ∧
      (∑ i, w_m i = (m : ℝ)) ∧
      (∀ E ∈ SchreierFamily sys γ,
        ∑ i : Fin L_m, (if M + i.1 ∈ E then w_m i else 0) ≤
          1 + ((m : ℝ) / (K : ℝ))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun i ↦ Fin.elim0 i, by simp [blocks], fun i ↦ Fin.elim0 i, by simp, ?_⟩
      intro E _
      simp
    | succ m ih_m =>
      obtain ⟨L_m, w_m, hLm_eq, hwm_nn, hwm_sum, hwm_bnd⟩ := ih_m
      have hM_ge : M ≤ (blocks m).1 := hM_mono (Nat.zero_le m)
      have hLm_add : M + L_m = (blocks m).1 := by omega
      obtain ⟨hLr1, hwr_nn, hwr_sum, hwr_bnd⟩ := hblocks_spec m
      let L_next := L_m + (blocks m).2.1
      let w_next : Fin L_next → ℝ := Fin.addCases w_m (blocks m).2.2
      refine ⟨L_next, w_next, ?_, ?_, ?_, ?_⟩
      · rw [hM_step]; omega
      · intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [w_next] using hwm_nn j
        · simpa [w_next] using hwr_nn j
      · dsimp only [w_next, L_next]
        rw [Fin.sum_univ_add]
        simp [hwm_sum, hwr_sum]
      · intro E hE
        dsimp only [w_next, L_next]
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
        have hshift : ∀ j : Fin (blocks m).2.1, M + (L_m + j.1) = (blocks m).1 + j.1 := by
          intro j; omega
        simp_rw [hshift]
        by_cases hearlier : ∃ i : Fin L_m, M + i.1 ∈ E
        · obtain ⟨i₀, hi₀⟩ := hearlier
          have hm_pos : 1 ≤ m := by
            by_contra hm0
            have hm_eq : m = 0 := by omega
            subst hm_eq
            have hL0 : L_m = 0 := by
              rw [hLm_eq]
              simp [blocks]
            exact Fin.elim0 (hL0 ▸ i₀)
          have hm_ne : m ≠ 0 := by omega
          have hE_lim := hE
          rw [schreierFamily_limit sys hlim] at hE_lim
          obtain ⟨n, hn_min, hnE⟩ := hE_lim
          have hn_lt : n < (blocks m).1 := by
            have hle := hn_min (M + i₀.1) hi₀
            omega
          let N_m := (hex_pad (blocks m).1).choose
          have hNm_ge : (blocks m).1 ≤ N_m := (hex_pad (blocks m).1).choose_spec.1
          let E_tail : Finset ℕ := E.filter (N_m ≤ ·)
          have hE_tail_mem : E_tail ∈ SchreierFamily sys (sys.approx γ (blocks m).1) :=
            (hex_pad (blocks m).1).choose_spec.2 n hn_lt E_tail
              ((isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys _))
                hnE (Finset.filter_subset _ _))
              (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          have hpad_zero : ∀ j : Fin (blocks m).2.1,
              (blocks m).1 + j.1 < N_m → (blocks m).2.2 j = 0 := by
            intro j hj_lt
            rcases m with _ | m'
            · exact absurd rfl hm_ne
            · have hstep_m' : (blocks (m' + 1)).1 = (blocks m').1 + (blocks m').2.1 := rfl
              have hj_pad : j.1 < (hex_pad ((blocks m').1 + (blocks m').2.1)).choose -
                  ((blocks m').1 + (blocks m').2.1) := by
                dsimp only [N_m] at hj_lt
                omega
              exact padWeights_of_lt _ _ hj_pad
          have hright_eq : ∑ j : Fin (blocks m).2.1,
              (if (blocks m).1 + j.1 ∈ E then (blocks m).2.2 j else 0) =
              ∑ j : Fin (blocks m).2.1,
                (if (blocks m).1 + j.1 ∈ E_tail then (blocks m).2.2 j else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj_ge : N_m ≤ (blocks m).1 + j.1
            · have hmem : (blocks m).1 + j.1 ∈ E ↔ (blocks m).1 + j.1 ∈ E_tail := by
                simp [E_tail, hj_ge]
              simp [hmem]
            · have h0 := hpad_zero j (by omega)
              simp [h0]
          have hblock_m : ∑ j : Fin (blocks m).2.1,
              (if (blocks m).1 + j.1 ∈ E then (blocks m).2.2 j else 0) ≤ 1 / (K : ℝ) := by
            rw [hright_eq]
            have hb := hwr_bnd E_tail (by simp [hm_ne, hE_tail_mem])
            calc ∑ j : Fin (blocks m).2.1,
                    (if (blocks m).1 + j.1 ∈ E_tail then (blocks m).2.2 j else 0)
                ≤ 1 / ((K : ℝ) + 1) := hb
              _ ≤ 1 / (K : ℝ) := by
                  gcongr
                  linarith
          have h1 := hwm_bnd E hE
          have hcast : ((m + 1 : ℕ) : ℝ) / (K : ℝ) = (m : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by
            push_cast; ring
          calc (∑ x : Fin L_m, if M + x.1 ∈ E then w_m x else 0) +
                  (∑ x : Fin (blocks m).2.1,
                    if (blocks m).1 + x.1 ∈ E then (blocks m).2.2 x else 0)
              ≤ (1 + (m : ℝ) / (K : ℝ)) + 1 / (K : ℝ) := add_le_add h1 hblock_m
            _ = 1 + ((m + 1 : ℕ) : ℝ) / (K : ℝ) := by linarith
        · have hleft0 : ∑ i : Fin L_m, (if M + i.1 ∈ E then w_m i else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hnot : M + i.1 ∉ E := fun h ↦ hearlier ⟨i, h⟩
            simp [hnot]
          have hright1 : ∑ j : Fin (blocks m).2.1,
              (if (blocks m).1 + j.1 ∈ E then (blocks m).2.2 j else 0) ≤ 1 := by
            calc ∑ j : Fin (blocks m).2.1,
                    (if (blocks m).1 + j.1 ∈ E then (blocks m).2.2 j else 0)
                ≤ ∑ j : Fin (blocks m).2.1, (blocks m).2.2 j :=
                  Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hwr_nn j]
              _ = 1 := hwr_sum
          rw [hleft0, zero_add]
          have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
          linarith
  obtain ⟨L_K, w_K, hLK_eq, hwK_nn, hwK_sum, hwK_bnd⟩ := hcat K
  have hLK_pos : 1 ≤ L_K := by
    have h0 : M < (blocks K).1 := by
      have h1 : (blocks 0).1 < (blocks 1).1 := by
        change (blocks 0).1 < (blocks (0 + 1)).1
        rw [hM_step 0]
        have := (hblocks_spec 0).1
        omega
      have hK_ge1 : 1 ≤ K := by change 1 ≤ 2 * (D + 1); omega
      have h2 : (blocks 1).1 ≤ (blocks K).1 := hM_mono hK_ge1
      have hb0 : (blocks 0).1 = M := rfl
      omega
    omega
  refine ⟨L_K, fun i ↦ w_K i / (K : ℝ), hLK_pos,
    fun i ↦ div_nonneg (hwK_nn i) hK_pos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, hwK_sum]
    field_simp [hK_pos.ne']
  · intro E hE
    have hsum_div : ∑ i : Fin L_K, (if M + i.1 ∈ E then w_K i / (K : ℝ) else 0) =
        (∑ i : Fin L_K, (if M + i.1 ∈ E then w_K i else 0)) / (K : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_div]
    calc (∑ i : Fin L_K, (if M + i.1 ∈ E then w_K i else 0)) / (K : ℝ)
        ≤ (1 + (K : ℝ) / (K : ℝ)) / (K : ℝ) :=
          div_le_div_of_nonneg_right (hwK_bnd E hE) hK_pos.le
      _ = 1 / ((D : ℝ) + 1) := by
          dsimp only [K]
          push_cast
          field_simp [hK_pos.ne']
          ring

/-- Block weight lemma (Beanland–Chu, *Canad. J. Math.* 76 (2024), Theorem 1.11): for every
`γ < ω₁`, `M : ℕ`, and `D : ℕ`, there exist `L ≥ 1` and a probability weight vector
`w : Fin L → ℝ` such that every `E ∈ SchreierFamily sys γ` captures at most `1 / (D + 1)` of the
total weight on `[M, M + L)`. -/
theorem exists_schreier_block_weights (sys : ApproxSystem) {γ : Ordinal.{0}} (hγ : γ < ω₁) :
    ∀ (M D : ℕ), ∃ (L : ℕ) (w : Fin L → ℝ), 1 ≤ L ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ E ∈ SchreierFamily sys γ,
        ∑ i : Fin L, (if M + i.1 ∈ E then w i else 0) ≤ 1 / ((D : ℝ) + 1)) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro M D
    have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    refine ⟨D + 1, fun _ ↦ 1 / ((D : ℝ) + 1), by omega, fun _ ↦ by positivity, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hD_pos.ne']
    · intro E hE
      rw [schreierFamily_zero, mem_schreierZero_iff] at hE
      let hit : Finset (Fin (D + 1)) := Finset.univ.filter (fun i ↦ M + i.1 ∈ E)
      have hcard_le : hit.card ≤ 1 := by
        have hinj : Set.InjOn (fun i : Fin (D + 1) ↦ M + i.1) (hit : Set (Fin (D + 1))) := by
          intro a _ b _ hab
          dsimp only at hab
          ext
          omega
        have hsub : hit.image (fun i : Fin (D + 1) ↦ M + i.1) ⊆ E := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        calc hit.card = (hit.image (fun i : Fin (D + 1) ↦ M + i.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ E.card := Finset.card_le_card hsub
          _ ≤ 1 := hE
      have hsum_eq : ∑ i : Fin (D + 1), (if M + i.1 ∈ E then 1 / ((D : ℝ) + 1) else 0) =
          (hit.card : ℝ) * (1 / ((D : ℝ) + 1)) := by
        rw [← Finset.sum_filter]
        simp [hit, nsmul_eq_mul]
      rw [hsum_eq]
      have hc : (hit.card : ℝ) ≤ (1 : ℕ) := Nat.cast_le.mpr hcard_le
      push_cast at hc
      calc (hit.card : ℝ) * (1 / ((D : ℝ) + 1))
          ≤ 1 * (1 / ((D : ℝ) + 1)) := by gcongr
        _ = 1 / ((D : ℝ) + 1) := one_mul _
  | add_one γ ih =>
    have hγ' : γ < ω₁ := (Order.lt_succ γ).trans hγ
    exact exists_schreier_block_weights_add_one sys hγ' (ih hγ')
  | limit γ hlim ih =>
    exact exists_schreier_block_weights_limit sys hγ hlim ih

end BlockWeights

end Papers.arxiv_2510_02783
