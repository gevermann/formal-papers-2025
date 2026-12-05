module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.ParitySampler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local 2D Grid Parity-Split State Preparation (for Theorem 2)

This module constructs `gridParitySplitCircuit L β : LayeredCircuit (Fin L × Fin L)`:
a strict disjoint-qubit, Manhattan-distance-1, depth-`4 * (L - 1)` circuit on the `L × L` square
grid that prepares the exact coherent even-parity Ising state from `|0⟩^{⊗ L²}` with zero ancillas
and zero postselection.

The construction runs in two nearest-neighbor stages:
1. `blockLineSplit L β L` embedded into column `0` (`col0Embed`): splits total even parity across
   the `L` rows in depth `2 * (L - 1)` using exact block weights `(L, (k + 1) * L)`.
2. `gridRowsParallel L β L`: runs `lineParitySplitCircuit L β` along all `L` rows in parallel via
   `zipLayers` in depth `2 * (L - 1)`.

Combined with `parityState_hadamard_amp_sq` on any free qubit, this directly powers Theorem 2
(local 2D Toric Code Gibbs sampling) in `ToricCode.lean`.

## Main definitions

* `Papers.arxiv_2511_10839.blockLineSplit`: 1D nearest-neighbor block-parity split circuit.
* `Papers.arxiv_2511_10839.gridParitySplitCircuit`: 2D Manhattan-distance-1 depth-`4(L-1)`
  parity-split circuit on `Fin L × Fin L`.

## Main results

* `Papers.arxiv_2511_10839.isValidLayeredCircuit_gridParitySplitCircuit`,
  `isLocalLayeredCircuit_gridParitySplitCircuit`, `depth_gridParitySplitCircuit_le`:
  validity, nearest-neighbor 2D locality, and `≤ 4 * (L - 1)` depth bound.
* `Papers.arxiv_2511_10839.gridParitySplitCircuit_apply_zeroState`: exact state preparation
  of the coherent even-parity Ising state on `Fin L × Fin L`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section BlockLineSplit

/-- 1D nearest-neighbor circuit on `Fin r` splitting a total parity `p` across `r` blocks of size
`L` (`W_{u_i}(L, β)` weights) in depth `2 * (r - 1)`. -/
noncomputable def blockLineSplit (L : ℕ) (β : ℝ) : (r : ℕ) → LayeredCircuit (Fin r)
  | 0 => []
  | 1 => []
  | k + 2 =>
    let f₂ : Fin (k + 1) ↪ Fin (k + 2) := ⟨Fin.succ, Fin.succ_injective _⟩
    let hne : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := fun h ↦ by
      simp only [Fin.ext_iff] at h; omega
    paritySplitStep ⟨0, by omega⟩ ⟨1, by omega⟩ hne L ((k + 1) * L) β ++
      LayeredCircuit.embed f₂ (blockLineSplit L β (k + 1))

theorem isValidLayeredCircuit_blockLineSplit (L : ℕ) (β : ℝ) (r : ℕ) :
    IsValidLayeredCircuit (blockLineSplit L β r) := by
  induction r with
  | zero => rw [blockLineSplit, isValidLayeredCircuit_iff]; intro _ h; cases h
  | succ r ih =>
    cases r with
    | zero => rw [blockLineSplit, isValidLayeredCircuit_iff]; intro _ h; cases h
    | succ k =>
      exact IsValidLayeredCircuit.append (isValidLayeredCircuit_paritySplitStep ..) (ih.embed _)

theorem depth_blockLineSplit (L : ℕ) (β : ℝ) (r : ℕ) :
    (blockLineSplit L β r).depth = 2 * (r - 1) := by
  induction r with
  | zero => simp [blockLineSplit]
  | succ r ih =>
    cases r with
    | zero => simp [blockLineSplit]
    | succ k =>
      rw [blockLineSplit, LayeredCircuit.depth_append, depth_paritySplitStep,
        LayeredCircuit.depth_embed, ih]
      omega

theorem isLocalLayeredCircuit_blockLineSplit (L : ℕ) (β : ℝ) (r : ℕ) :
    IsLocalLayeredCircuit (fun a b : Fin r ↦ Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ))) 1
      (blockLineSplit L β r) := by
  induction r with
  | zero => rw [blockLineSplit, isLocalLayeredCircuit_iff]; intro _ h; cases h
  | succ r ih =>
    cases r with
    | zero => rw [blockLineSplit, isLocalLayeredCircuit_iff]; intro _ h; cases h
    | succ k =>
      refine IsLocalLayeredCircuit.append
        (isLocalLayeredCircuit_paritySplitStep (fun a b ↦ by
          rw [← Int.natAbs_neg]; congr 1; ring) _
          (by change Int.natAbs ((0 : ℤ) - (1 : ℤ)) ≤ 1; decide) _ _ _)
        (ih.embed _ fun a b hab ↦ by simpa [Fin.val_succ] using hab)

/-- Exact matrix entry of `blockLineSplit L β r` on input `|p⟩_0 |0⟩_{>0}`. -/
theorem blockLineSplit_matrix_single {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) (β : ℝ)
    (p : Bool) (u : Fin r → Bool) :
    (blockLineSplit L β r).matrix u (Pi.single ⟨0, by omega⟩ p) =
      if ∑ i : Fin r, u i = p then
        (Real.sqrt ((∏ i : Fin r, isingParityWeight (u i) L β) /
          isingParityWeight p (r * L) β) : ℂ)
      else 0 := by
  induction r generalizing p with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      rw [blockLineSplit, LayeredCircuit.matrix_nil, Matrix.one_apply,
        Fin.sum_univ_one, Fin.prod_univ_one, show (0 + 1) * L = L by omega]
      have hsingle : (Pi.single (⟨0, by omega⟩ : Fin 1) p : Fin 1 → Bool) = fun _ ↦ p := by
        funext i; fin_cases i; exact Pi.single_eq_same (M := fun _ ↦ Bool) _ p
      rw [hsingle]
      have hiff : (u = fun _ ↦ p) ↔ u 0 = p :=
        ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      by_cases hu : u 0 = p
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hu)),
          ite_eq_left_of_eq_true _ _ (eq_true hu), hu,
          div_self (isingParityWeight_pos p hL β).ne', Real.sqrt_one, Complex.ofReal_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hu)),
          ite_eq_right_of_eq_false _ _ (eq_false hu)]
    | succ k =>
      let f₂ : Fin (k + 1) ↪ Fin (k + 2) := ⟨Fin.succ, Fin.succ_injective _⟩
      let hne : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := fun h ↦ by
        simp only [Fin.ext_iff] at h; omega
      let e₀ : Fin (k + 2) → Bool := Pi.single ⟨0, by omega⟩ p
      have he₀_a : e₀ ⟨0, by omega⟩ = p := Pi.single_eq_same (M := fun _ ↦ Bool) _ p
      have he₀_b : e₀ ⟨1, by omega⟩ = false :=
        Pi.single_eq_of_ne (M := fun _ ↦ Bool) hne.symm p
      have he₀_out : ∀ j : Fin (k + 2), j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → e₀ j = false :=
        fun j hj _ ↦ Pi.single_eq_of_ne (M := fun _ ↦ Bool) hj p
      rw [blockLineSplit, LayeredCircuit.matrix_append, Matrix.mul_apply]
      let p_tail : Bool := ∑ j : Fin (k + 1), u j.succ
      let w₀ : Fin (k + 2) → Bool := fun q ↦
        if q = ⟨0, by omega⟩ then u ⟨0, by omega⟩
        else if q = ⟨1, by omega⟩ then p_tail else false
      have hf₂_eq : ∀ q : Fin (k + 2), (∀ j : Fin (k + 1), f₂ j ≠ q) ↔ q = ⟨0, by omega⟩ := by
        intro q
        refine ⟨fun hq ↦ ?_, fun hq j hj ↦ ?_⟩
        · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
          · rfl
          · exact absurd rfl (hq j)
        · subst hq; exact Fin.succ_ne_zero j hj
      have hzero : ∀ w : Fin (k + 2) → Bool, w ≠ w₀ →
          (LayeredCircuit.embed f₂ (blockLineSplit L β (k + 1))).matrix u w *
            (paritySplitStep ⟨0, by omega⟩ ⟨1, by omega⟩ hne L ((k + 1) * L) β).matrix w e₀ =
              0 := by
        intro w hww₀
        rw [LayeredCircuit.embed_matrix_apply f₂,
          paritySplitStep_matrix_apply_of_false _ _ hne hL (Nat.mul_pos (by omega) hL) β he₀_b]
        by_cases h1 : ∀ q : Fin (k + 2), (∀ j : Fin (k + 1), f₂ j ≠ q) → u q = w q
        · by_cases h2 : (∀ j, j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → w j = e₀ j) ∧
              w ⟨0, by omega⟩ + w ⟨1, by omega⟩ = e₀ ⟨0, by omega⟩
          · have hw0 : w ⟨0, by omega⟩ = u ⟨0, by omega⟩ :=
              (h1 ⟨0, by omega⟩ ((hf₂_eq _).mpr rfl)).symm
            have hw_succ : w ∘ f₂ = Pi.single ⟨0, by omega⟩ (w ⟨1, by omega⟩) := by
              funext j; by_cases hj : j = ⟨0, by omega⟩
              · subst hj
                have hf0 : f₂ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; rfl
                rw [Function.comp_apply, hf0, Pi.single_eq_same (M := fun _ ↦ Bool)]
              · have hj0 : f₂ j ≠ ⟨0, by omega⟩ := Fin.succ_ne_zero j
                have hj1 : f₂ j ≠ ⟨1, by omega⟩ := fun h ↦ hj (Fin.ext (by
                  have hval : j.1 + 1 = 1 := congr_arg Fin.val h
                  change j.1 = 0; omega))
                rw [Function.comp_apply, h2.1 (f₂ j) hj0 hj1, he₀_out (f₂ j) hj0 hj1,
                  Pi.single_eq_of_ne (M := fun _ ↦ Bool) hj]
                rfl
            have hwt : w ⟨1, by omega⟩ ≠ p_tail := by
              intro hwt; apply hww₀; funext q
              by_cases hq0 : q = ⟨0, by omega⟩
              · subst hq0; simp only [w₀, ↓reduceIte, hw0]
              · by_cases hq1 : q = ⟨1, by omega⟩
                · subst hq1; simp only [w₀, hq0, ↓reduceIte, hwt]
                · simp only [w₀, hq0, hq1, ↓reduceIte, h2.1 q hq0 hq1, he₀_out q hq0 hq1]
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), hw_succ, ih (by omega) (w ⟨1, by omega⟩)]
            have hne_pt : ∑ j : Fin (k + 1), (u ∘ f₂) j ≠ w ⟨1, by omega⟩ := hwt.symm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne_pt), zero_mul]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
      rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ hzero w hw) (by simp)]
      rw [LayeredCircuit.embed_matrix_apply f₂,
        paritySplitStep_matrix_apply_of_false _ _ hne hL (Nat.mul_pos (by omega) hL) β he₀_b]
      have hA : ∀ q : Fin (k + 2), (∀ j : Fin (k + 1), f₂ j ≠ q) → u q = w₀ q := fun q hq ↦ by
        rw [(hf₂_eq q).mp hq]; simp only [w₀, ↓reduceIte]
      have hw₀_out : ∀ j : Fin (k + 2), j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → w₀ j = e₀ j :=
        fun j h0 h1 ↦ by simp only [w₀, h0, h1, ↓reduceIte, he₀_out j h0 h1]
      have hw₀_0 : w₀ ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by simp only [w₀, ↓reduceIte]
      have hw₀_1 : w₀ ⟨1, by omega⟩ = p_tail := by simp only [w₀, hne.symm, ↓reduceIte]
      have hw₀_succ : w₀ ∘ f₂ = Pi.single ⟨0, by omega⟩ p_tail := by
        funext j; by_cases hj : j = ⟨0, by omega⟩
        · subst hj
          have hf0 : f₂ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; rfl
          rw [Function.comp_apply, hf0, hw₀_1, Pi.single_eq_same (M := fun _ ↦ Bool)]
        · have hj0 : f₂ j ≠ ⟨0, by omega⟩ := Fin.succ_ne_zero j
          have hj1 : f₂ j ≠ ⟨1, by omega⟩ := fun h ↦ hj (Fin.ext (by
            have hval : j.1 + 1 = 1 := congr_arg Fin.val h
            change j.1 = 0; omega))
          rw [Function.comp_apply, Pi.single_eq_of_ne (M := fun _ ↦ Bool) hj]
          simp only [w₀, hj0, hj1, ↓reduceIte]; rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA), hw₀_succ, ih (by omega) p_tail,
        hw₀_0, hw₀_1, he₀_a]
      have hsum_eq : ∑ i : Fin (k + 2), u i = u ⟨0, by omega⟩ + p_tail := Fin.sum_univ_succ u
      have hprod_eq : ∏ i : Fin (k + 2), isingParityWeight (u i) L β =
          isingParityWeight (u ⟨0, by omega⟩) L β *
            ∏ j : Fin (k + 1), isingParityWeight ((u ∘ f₂) j) L β :=
        Fin.prod_univ_succ (fun i ↦ isingParityWeight (u i) L β)
      have hpt : ∑ j : Fin (k + 1), (u ∘ f₂) j = p_tail := rfl
      rw [hsum_eq, hprod_eq]
      by_cases hpar : u ⟨0, by omega⟩ + p_tail = p
      · simp only [hpt, hpar, and_true, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw₀_out)]
        rw [← Complex.ofReal_mul]
        congr 1
        have hW0 := isingParityWeight_pos (u ⟨0, by omega⟩) hL β
        have hWtail := isingParityWeight_pos p_tail (m := (k + 1) * L)
          (Nat.mul_pos (by omega) hL) β
        have hWtot := isingParityWeight_pos p (m := L + (k + 1) * L) (by omega) β
        have hprod_pos : 0 < ∏ j : Fin (k + 1), isingParityWeight ((u ∘ f₂) j) L β :=
          Finset.prod_pos fun j _ ↦ isingParityWeight_pos _ hL β
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        have hmul_eq : (k + 2) * L = L + (k + 1) * L := by ring
        rw [hmul_eq]
        field_simp [hWtail.ne', hWtot.ne']
      · simp only [hpar, and_false, ↓reduceIte, mul_zero]

end BlockLineSplit

section GridSampler

/-- Column-`0` embedding `Fin L ↪ Fin L × Fin L`. -/
def col0Embed (L : ℕ) (hL : 1 ≤ L) : Fin L ↪ Fin L × Fin L :=
  ⟨fun r ↦ (r, ⟨0, hL⟩), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Row-`r` embedding `Fin L ↪ Fin L × Fin L`. -/
def rowEmbed (L : ℕ) (r : Fin L) : Fin L ↪ Fin L × Fin L :=
  ⟨fun c ↦ (r, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Parallel execution of `lineParitySplitCircuit L β` on the first `k` rows of `Fin L × Fin L`. -/
noncomputable def gridRowsParallel (L : ℕ) (β : ℝ) : (k : ℕ) → k ≤ L →
    LayeredCircuit (Fin L × Fin L)
  | 0, _ => []
  | k + 1, hk =>
    zipLayers (gridRowsParallel L β k (by omega))
      (LayeredCircuit.embed (rowEmbed L ⟨k, hk⟩) (lineParitySplitCircuit L β))

private theorem support_gridRowsParallel_lt (L : ℕ) (β : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L) (M : GateLayer (Fin L × Fin L)),
      M ∈ gridRowsParallel L β k hk →
      ∀ g ∈ M, ∀ q ∈ g.support, q.1.1 < k := by
  intro k
  induction k with
  | zero => intro _ _ hM; cases hM
  | succ k ih =>
    intro hk M hM g hg q hq
    rw [gridRowsParallel] at hM
    rcases mem_zipLayers_support _ _ hM hg hq with ⟨A₁, h1, g₁, hg1, hq1⟩ | ⟨A₂, h2, g₂, hg2, hq2⟩
    · exact Nat.lt_succ_of_lt (ih (by omega) A₁ h1 g₁ hg1 q hq1)
    · obtain ⟨c, rfl⟩ := mem_embed_support (rowEmbed L ⟨k, hk⟩) _ h2 hg2 hq2
      change k < k + 1; omega

private theorem disjoint_gridRowsParallel_next (L : ℕ) (β : ℝ) (k : ℕ) (hk : k + 1 ≤ L) :
    ∀ L₁ ∈ gridRowsParallel L β k (by omega),
      ∀ L₂ ∈ LayeredCircuit.embed (rowEmbed L ⟨k, hk⟩) (lineParitySplitCircuit L β),
        ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
  intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  have hlt := support_gridRowsParallel_lt L β k (by omega) L₁ hL₁ g₁ hg₁ q hq1
  obtain ⟨c, rfl⟩ := mem_embed_support (rowEmbed L ⟨k, hk⟩) _ hL₂ hg₂ hq2
  change k < k at hlt
  omega

theorem isValidLayeredCircuit_gridRowsParallel (L : ℕ) (β : ℝ) (k : ℕ) (hk : k ≤ L) :
    IsValidLayeredCircuit (gridRowsParallel L β k hk) := by
  induction k with
  | zero => rw [gridRowsParallel, isValidLayeredCircuit_iff]; intro _ h; cases h
  | succ k ih =>
    exact isValidLayeredCircuit_zipLayers (ih (by omega))
      ((isValidLayeredCircuit_lineParitySplitCircuit L β).embed _)
      (disjoint_gridRowsParallel_next L β k hk)

theorem depth_gridRowsParallel_le (L : ℕ) (β : ℝ) (k : ℕ) (hk : k ≤ L) :
    (gridRowsParallel L β k hk).depth ≤ 2 * (L - 1) := by
  induction k with
  | zero => simp [gridRowsParallel]
  | succ k ih =>
    rw [gridRowsParallel, depth_zipLayers, LayeredCircuit.depth_embed, depth_lineParitySplitCircuit]
    exact max_le (ih (by omega)) le_rfl

theorem isLocalLayeredCircuit_gridRowsParallel (L : ℕ) (β : ℝ) (k : ℕ) (hk : k ≤ L) :
    IsLocalLayeredCircuit gridManhattanDist 1 (gridRowsParallel L β k hk) := by
  induction k with
  | zero => rw [gridRowsParallel, isLocalLayeredCircuit_iff]; intro _ h; cases h
  | succ k ih =>
    refine isLocalLayeredCircuit_zipLayers (ih (by omega))
      ((isLocalLayeredCircuit_lineParitySplitCircuit L β).embed (rowEmbed L ⟨k, hk⟩) fun a b h ↦ ?_)
    rw [gridManhattanDist_eq]
    change Int.natAbs ((k : ℤ) - (k : ℤ)) + Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 1
    simpa using h

/-- Exact matrix entry of `gridRowsParallel L β k hk`: product of the `lineParitySplitCircuit`
matrix entries over rows `r < k`, and identity on rows `r ≥ k`. -/
theorem gridRowsParallel_matrix_apply (L : ℕ) (β : ℝ) (k : ℕ) (hk : k ≤ L)
    (z w : Fin L × Fin L → Bool) :
    (gridRowsParallel L β k hk).matrix z w =
      if ∀ r : Fin L, k ≤ r.1 → ∀ c : Fin L, z (r, c) = w (r, c) then
        ∏ r : Fin k,
          (lineParitySplitCircuit L β).matrix
            (fun c ↦ z (⟨r.1, by omega⟩, c)) (fun c ↦ w (⟨r.1, by omega⟩, c))
      else 0 := by
  induction k generalizing z w with
  | zero =>
    rw [gridRowsParallel, LayeredCircuit.matrix_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    have hiff : (z = w) ↔ (∀ r : Fin L, 0 ≤ r.1 → ∀ c : Fin L, z (r, c) = w (r, c)) :=
      ⟨fun h r _ c ↦ congr_fun h (r, c), fun h ↦ funext fun ⟨r, c⟩ ↦ h r (Nat.zero_le _) c⟩
    by_cases h : z = w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
  | succ k ih =>
    rw [gridRowsParallel, matrix_zipLayers_of_disjoint (disjoint_gridRowsParallel_next L β k hk),
      Matrix.mul_apply]
    let rk : Fin L := ⟨k, hk⟩
    let u₀ : Fin L × Fin L → Bool := fun q ↦ if q.1 = rk then w q else z q
    have hnot_row : ∀ q : Fin L × Fin L, (∀ c : Fin L, rowEmbed L rk c ≠ q) ↔ q.1 ≠ rk := by
      intro ⟨r, c⟩
      refine ⟨fun h heq ↦ h c (Prod.ext heq.symm rfl), fun h c' hc' ↦ h ?_⟩
      exact (Prod.mk.inj hc').1.symm
    have hzero : ∀ u : Fin L × Fin L → Bool, u ≠ u₀ →
        (LayeredCircuit.embed (rowEmbed L rk) (lineParitySplitCircuit L β)).matrix z u *
          (gridRowsParallel L β k (by omega)).matrix u w = 0 := by
      intro u hu
      rw [LayeredCircuit.embed_matrix_apply (rowEmbed L rk), ih (by omega)]
      by_cases h1 : ∀ q : Fin L × Fin L, (∀ c : Fin L, rowEmbed L rk c ≠ q) → z q = u q
      · have h2 : ¬ ∀ r : Fin L, k ≤ r.1 → ∀ c : Fin L, u (r, c) = w (r, c) := by
          intro h2; apply hu; funext ⟨r, c⟩
          by_cases hr : r = rk
          · simp only [u₀, hr, ↓reduceIte]
            exact h2 rk le_rfl c
          · simp only [u₀, hr, ↓reduceIte]
            exact (h1 (r, c) ((hnot_row (r, c)).mpr hr)).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
    rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ hzero u hu) (by simp)]
    rw [LayeredCircuit.embed_matrix_apply (rowEmbed L rk), ih (by omega)]
    have h1 : ∀ q : Fin L × Fin L, (∀ c : Fin L, rowEmbed L rk c ≠ q) → z q = u₀ q := fun q hq ↦ by
      have hne := (hnot_row q).mp hq
      simp [u₀, hne]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have hcond_iff : (∀ r : Fin L, k ≤ r.1 → ∀ c : Fin L, u₀ (r, c) = w (r, c)) ↔
        (∀ r : Fin L, k + 1 ≤ r.1 → ∀ c : Fin L, z (r, c) = w (r, c)) := by
      constructor
      · intro h r hr c
        have hne : r ≠ rk := fun heq ↦ by
          have := congr_arg Fin.val heq; dsimp [rk] at this; omega
        have := h r (by omega) c
        simpa [u₀, hne] using this
      · intro h r hr c
        by_cases heq : r = rk
        · simp [u₀, heq]
        · have hgt : k + 1 ≤ r.1 := by
            by_contra hlt; apply heq; ext; dsimp [rk]; omega
          simpa [u₀, heq] using h r hgt c
    by_cases hcond : ∀ r : Fin L, k + 1 ≤ r.1 → ∀ c : Fin L, z (r, c) = w (r, c)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond_iff.mpr hcond)),
        ite_eq_left_of_eq_true _ _ (eq_true hcond), Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hne : (⟨r.1, by omega⟩ : Fin L) ≠ rk := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [rk] at this; omega
        have hu_eq : (fun c ↦ u₀ (⟨r.1, by omega⟩, c)) = fun c ↦ z (⟨r.1, by omega⟩, c) :=
          funext fun c ↦ by simp [u₀, hne]
        rw [hu_eq]; rfl
      · have hu_rk : u₀ ∘ rowEmbed L rk = fun c ↦ w (rk, c) :=
          funext fun c ↦ by change u₀ (rk, c) = w (rk, c); simp [u₀]
        rw [hu_rk]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond_iff.mp hcond)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond), mul_zero]

/-- Strict disjoint-qubit, Manhattan-distance-1, depth-`4 * (L - 1)` circuit on `Fin L × Fin L`
preparing the exact coherent even-parity Ising state from `zeroState (Fin L × Fin L)`. -/
noncomputable def gridParitySplitCircuit (L : ℕ) (β : ℝ) : LayeredCircuit (Fin L × Fin L) :=
  if hL : 1 ≤ L then
    LayeredCircuit.embed (col0Embed L hL) (blockLineSplit L β L) ++ gridRowsParallel L β L le_rfl
  else []

theorem isValidLayeredCircuit_gridParitySplitCircuit (L : ℕ) (β : ℝ) :
    IsValidLayeredCircuit (gridParitySplitCircuit L β) := by
  unfold gridParitySplitCircuit
  split_ifs with hL
  · exact IsValidLayeredCircuit.append
      ((isValidLayeredCircuit_blockLineSplit L β L).embed _)
      (isValidLayeredCircuit_gridRowsParallel L β L le_rfl)
  · rw [isValidLayeredCircuit_iff]; intro _ h; cases h

theorem depth_gridParitySplitCircuit_le (L : ℕ) (β : ℝ) :
    (gridParitySplitCircuit L β).depth ≤ 4 * (L - 1) := by
  unfold gridParitySplitCircuit
  split_ifs with hL
  · rw [LayeredCircuit.depth_append, LayeredCircuit.depth_embed, depth_blockLineSplit]
    have h2 := depth_gridRowsParallel_le L β L le_rfl
    omega
  · simp

theorem isLocalLayeredCircuit_gridParitySplitCircuit (L : ℕ) (β : ℝ) :
    IsLocalLayeredCircuit gridManhattanDist 1 (gridParitySplitCircuit L β) := by
  unfold gridParitySplitCircuit
  split_ifs with hL
  · refine IsLocalLayeredCircuit.append
      ((isLocalLayeredCircuit_blockLineSplit L β L).embed (col0Embed L hL) fun a b hab ↦ ?_)
      (isLocalLayeredCircuit_gridRowsParallel L β L le_rfl)
    rw [gridManhattanDist_eq]
    change Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) + Int.natAbs ((0 : ℤ) - (0 : ℤ)) ≤ 1
    simpa using hab
  · rw [isLocalLayeredCircuit_iff]; intro _ h; cases h

/-- Applying `gridParitySplitCircuit L β` to `zeroState (Fin L × Fin L)` prepares the exact
coherent even-parity Ising state on `Fin L × Fin L` for every `L ≥ 1` and `β : ℝ`. -/
theorem gridParitySplitCircuit_apply_zeroState {L : ℕ} (hL : 1 ≤ L) (β : ℝ)
    (z : Fin L × Fin L → Bool) :
    (unitaryEquiv (gridParitySplitCircuit L β).unitary (zeroState (Fin L × Fin L))).ofLp z =
      if ∑ q : Fin L × Fin L, z q = false then
        (Real.sqrt (Real.exp (β * ∑ q : Fin L × Fin L, signVal (z q)) /
          isingParityWeight false (Fintype.card (Fin L × Fin L)) β) : ℂ)
      else 0 := by
  rw [unitaryEquiv_apply_ofLp, LayeredCircuit.coe_unitary]
  let x₀ : Fin L × Fin L → Bool := fun _ ↦ false
  rw [Finset.sum_eq_single x₀
    (fun x _ hx ↦ by rw [zeroState_apply, ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero])
    (by simp)]
  rw [zeroState_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  rw [gridParitySplitCircuit, dite_eq_left hL, LayeredCircuit.matrix_append, Matrix.mul_apply]
  let prow : Fin L → Bool := fun r ↦ ∑ c : Fin L, z (r, c)
  let w₀ : Fin L × Fin L → Bool := fun q ↦ if q.2 = ⟨0, hL⟩ then prow q.1 else false
  have hnot_col0 : ∀ q : Fin L × Fin L, (∀ r : Fin L, col0Embed L hL r ≠ q) ↔ q.2 ≠ ⟨0, hL⟩ := by
    intro ⟨r, c⟩
    refine ⟨fun h heq ↦ h r (Prod.ext rfl heq.symm), fun h r' hr' ↦ h ?_⟩
    exact (Prod.mk.inj hr').2.symm
  have hx₀_col0 : x₀ ∘ col0Embed L hL = Pi.single ⟨0, hL⟩ false := by
    funext r; by_cases hr : r = ⟨0, hL⟩
    · subst hr; exact (Pi.single_eq_same (M := fun _ ↦ Bool) _ false).symm
    · exact (Pi.single_eq_of_ne (M := fun _ ↦ Bool) hr false).symm
  have hrows_all : ∀ w : Fin L × Fin L → Bool,
      (gridRowsParallel L β L le_rfl).matrix z w =
        ∏ r : Fin L, (lineParitySplitCircuit L β).matrix (fun c ↦ z (r, c)) (fun c ↦ w (r, c)) := by
    intro w
    rw [gridRowsParallel_matrix_apply L β L le_rfl]
    have hvac : ∀ r : Fin L, L ≤ r.1 → ∀ c : Fin L, z (r, c) = w (r, c) :=
      fun r hr ↦ absurd hr (not_le.mpr r.2)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hvac)]
  have hzero : ∀ w : Fin L × Fin L → Bool, w ≠ w₀ →
      (gridRowsParallel L β L le_rfl).matrix z w *
        (LayeredCircuit.embed (col0Embed L hL) (blockLineSplit L β L)).matrix w x₀ = 0 := by
    intro w hww₀
    rw [hrows_all w, LayeredCircuit.embed_matrix_apply (col0Embed L hL)]
    by_cases hcol : ∀ q : Fin L × Fin L, (∀ r : Fin L, col0Embed L hL r ≠ q) → w q = x₀ q
    · have hex : ∃ r : Fin L, w (r, ⟨0, hL⟩) ≠ prow r := by
        by_contra hall; push Not at hall
        apply hww₀; funext ⟨r, c⟩
        by_cases hc : c = ⟨0, hL⟩
        · subst hc; simp [w₀, hall r]
        · simp [w₀, hc, hcol (r, c) ((hnot_col0 (r, c)).mpr hc), x₀]
      obtain ⟨r₀, hr₀⟩ := hex
      have hw_r₀ : (fun c : Fin L ↦ w (r₀, c)) = Pi.single ⟨0, hL⟩ (w (r₀, ⟨0, hL⟩)) := by
        funext c; by_cases hc : c = ⟨0, hL⟩
        · subst hc; exact (Pi.single_eq_same (M := fun _ ↦ Bool) _ _).symm
        · rw [hcol (r₀, c) ((hnot_col0 (r₀, c)).mpr hc),
            Pi.single_eq_of_ne (M := fun _ ↦ Bool) hc]; rfl
      have hfac0 : (lineParitySplitCircuit L β).matrix (fun c ↦ z (r₀, c)) (fun c ↦ w (r₀, c)) =
          0 := by
        rw [hw_r₀, lineParitySplitCircuit_matrix_single hL β, parityState_apply]
        have hne : ∑ c : Fin L, z (r₀, c) ≠ w (r₀, ⟨0, hL⟩) := hr₀.symm
        exact ite_eq_right_of_eq_false _ _ (eq_false hne)
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hfac0, zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcol), mul_zero]
  rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ hzero w hw) (by simp)]
  rw [hrows_all w₀, LayeredCircuit.embed_matrix_apply (col0Embed L hL)]
  have hw₀_col : ∀ q : Fin L × Fin L, (∀ r : Fin L, col0Embed L hL r ≠ q) → w₀ q = x₀ q :=
    fun q hq ↦ by simp [w₀, x₀, (hnot_col0 q).mp hq]
  have hw₀_col0 : w₀ ∘ col0Embed L hL = prow :=
    funext fun r ↦ by change w₀ (r, ⟨0, hL⟩) = prow r; simp [w₀]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hw₀_col), hw₀_col0, hx₀_col0,
    blockLineSplit_matrix_single hL hL β false prow]
  have hrow_val : ∀ r : Fin L,
      (lineParitySplitCircuit L β).matrix (fun c ↦ z (r, c)) (fun c ↦ w₀ (r, c)) =
        (Real.sqrt (Real.exp (β * ∑ c : Fin L, signVal (z (r, c))) /
          isingParityWeight (prow r) L β) : ℂ) := by
    intro r
    have hwr : (fun c : Fin L ↦ w₀ (r, c)) = Pi.single ⟨0, hL⟩ (prow r) := by
      funext c; by_cases hc : c = ⟨0, hL⟩
      · subst hc; simp [w₀]
      · rw [Pi.single_eq_of_ne (M := fun _ ↦ Bool) hc]; simp [w₀, hc]; rfl
    rw [hwr, lineParitySplitCircuit_matrix_single hL β, parityState_apply,
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  simp_rw [hrow_val]
  have hpar_eq : ∑ q : Fin L × Fin L, z q = ∑ r : Fin L, prow r := Fintype.sum_prod_type z
  have hsign_eq : ∑ q : Fin L × Fin L, signVal (z q) =
      ∑ r : Fin L, ∑ c : Fin L, signVal (z (r, c)) := Fintype.sum_prod_type _
  have hcard : Fintype.card (Fin L × Fin L) = L * L := by simp
  rw [hpar_eq, hcard]
  by_cases hpar : ∑ r : Fin L, prow r = false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpar), ite_eq_left_of_eq_true _ _ (eq_true hpar)]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]
    congr 1
    have hWrow : ∀ r : Fin L, 0 < isingParityWeight (prow r) L β :=
      fun r ↦ isingParityWeight_pos (prow r) hL β
    have hWprod : 0 < ∏ r : Fin L, isingParityWeight (prow r) L β :=
      Finset.prod_pos fun r _ ↦ hWrow r
    have hWtot : 0 < isingParityWeight false (L * L) β :=
      isingParityWeight_pos false (Nat.mul_pos hL hL) β
    have hprod_sqrt : ∏ r : Fin L,
          Real.sqrt (Real.exp (β * ∑ c : Fin L, signVal (z (r, c))) /
            isingParityWeight (prow r) L β) =
        Real.sqrt (∏ r : Fin L,
          (Real.exp (β * ∑ c : Fin L, signVal (z (r, c))) /
            isingParityWeight (prow r) L β)) :=
      (Real.sqrt_prod Finset.univ fun r _ ↦ div_nonneg (Real.exp_pos _).le (hWrow r).le).symm
    rw [hprod_sqrt, ← Real.sqrt_mul (Finset.prod_nonneg fun r _ ↦
      div_nonneg (Real.exp_pos _).le (hWrow r).le)]
    congr 1
    rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← hsign_eq]
    field_simp [hWprod.ne', hWtot.ne']
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpar),
      ite_eq_right_of_eq_false _ _ (eq_false hpar), mul_zero]

end GridSampler

end Papers.arxiv_2511_10839
