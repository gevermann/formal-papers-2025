module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.ExactQFTCircuit
public import Papers.arxiv_2505_00701.LinearApproxQFT
public import Papers.arxiv_2505_00701.OptimisticCircuits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimistic QFT Circuits and Appendix A Equivalence (Section 3 & Appendix A)

This module constructs Algorithms 1 and 2 (`alg:oqft` and `alg:oqft-qft-only`), proves their
depth, gate-count, 2-qubit arity, and 1D nearest-neighbor (`LocalityRange 1`) bounds, and
establishes the exact Appendix A unitary equivalence between Algorithm 2 (with `QFT†` on
interior blocks `1 ≤ i ≤ B - 2`) and Algorithm 1.

## Main definitions

* `Papers.arxiv_2505_00701.optimisticQftCircuit`: Algorithm 1 (`alg:oqft`), the 5-stage
  optimistic QFT circuit of depth `≤ 16 * m` using `0` ancillas.
* `Papers.arxiv_2505_00701.optimisticQftNN1DCircuit`: Algorithm 2 (`alg:oqft-qft-only`), the
  3-stage QFT-only form achieving strict 1D nearest-neighbor `LocalityRange 1`, depth `≤ 20 * m`,
  gate count `≤ 10 * n * (2 * m + 1)`, `ArityBounded 2`, and `0` ancillas.
* `Papers.arxiv_2505_00701.optimisticQftAltAllBlocksUnitary`: the literal "all blocks" Step 2
  variant of Algorithm 2 (disproved against Algorithm 1 in `OptimisticQFT.lean`).

## Main results

* `Papers.arxiv_2505_00701.depth_optimisticQftNN1DCircuit_le`,
  `Papers.arxiv_2505_00701.gateCount_optimisticQftNN1DCircuit_le`,
  `Papers.arxiv_2505_00701.localityRange_optimisticQftNN1DCircuit`: resource and locality bounds.
* `Papers.arxiv_2505_00701.matrix_optimisticQftNN1DCircuit_eq_alg1`: Appendix A exact unitary
  equivalence between Algorithm 2 (interior `QFT†`) and Algorithm 1 for all `n, m ≥ 1`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Embedding Functoriality and Frobenius Invariance -/

section PlaceHelpers

/-- Composition of wire embeddings: `place e₂ (place e₁ U) = place (e₁.trans e₂) U`. -/
theorem place_place {n k l : ℕ} (e₁ : Fin l ↪ Fin k) (e₂ : Fin k ↪ Fin n) (U : Gate l) :
    place e₂ (place e₁ U) = place (e₁.trans e₂) U := by
  apply Subtype.ext; ext y x
  rw [place_apply, place_apply, place_apply]
  by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin k, e₂ i = j) → y j = x j
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ j : Fin k, (¬∃ i : Fin l, e₁ i = j) → (y ∘ e₂) j = (x ∘ e₂) j
    · rw [ite_eq_left h2]
      have hall : ∀ j : Fin n, (¬∃ i : Fin l, (e₁.trans e₂) i = j) → y j = x j := by
        intro j hj
        by_cases hex : ∃ a : Fin k, e₂ a = j
        · obtain ⟨a, rfl⟩ := hex
          exact h2 a fun ⟨i, hi⟩ => hj ⟨i, by simp [Function.Embedding.trans_apply, hi]⟩
        · exact h1 j hex
      rw [ite_eq_left hall]
      rfl
    · rw [ite_eq_right h2]
      have hnot : ¬∀ j : Fin n, (¬∃ i : Fin l, (e₁.trans e₂) i = j) → y j = x j := by
        intro hall; apply h2; intro a ha
        refine hall (e₂ a) fun ⟨i, hi⟩ => ha ⟨i, e₂.injective ?_⟩
        simpa [Function.Embedding.trans_apply] using hi
      rw [ite_eq_right hnot]
  · rw [ite_eq_right h1]
    have hnot : ¬∀ j : Fin n, (¬∃ i : Fin l, (e₁.trans e₂) i = j) → y j = x j := by
      intro hall; apply h1; intro j hj
      exact hall j fun ⟨i, hi⟩ => hj ⟨e₁ i, by simpa [Function.Embedding.trans_apply] using hi⟩
    rw [ite_eq_right hnot]

/-- `place e` preserves inverses: `(place e U)⁻¹ = place e U⁻¹`. -/
theorem place_inv {n k : ℕ} (e : Fin k ↪ Fin n) (U : Gate k) :
    (place e U)⁻¹ = place e U⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← place_mul, mul_inv_cancel]
  apply Subtype.ext; ext y x
  simp only [place_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    split_ifs with h1 h2
    · exfalso; apply hyx; funext j
      by_cases hex : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hex; exact congrFun h2 i
      · exact h1 j hex
    all_goals rfl

/-- `place e` is congruence-invariant under equal embeddings. -/
theorem place_congr_emb {n k : ℕ} {e₁ e₂ : Fin k ↪ Fin n} (he : ∀ i, e₁ i = e₂ i) (U : Gate k) :
    place e₁ U = place e₂ U := by
  have : e₁ = e₂ := by ext i; exact congrArg Fin.val (he i)
  rw [this]

/-- Embedding a `k`-qubit gate into `n` qubits preserves normalized squared Frobenius error! -/
theorem frobeniusErrorSq_place_eq {n k : ℕ} (e : Fin k ↪ Fin n) (U V : Gate k) :
    frobeniusErrorSq (unitaryEquiv (place e U)) (unitaryEquiv (place e V)) =
      frobeniusErrorSq (unitaryEquiv U) (unitaryEquiv V) := by
  rw [frobeniusErrorSq_unitaryEquiv_eq_sum, frobeniusErrorSq_unitaryEquiv_eq_sum]
  have hiff : ∀ u v : Fin n → Bool,
      (∀ j : Fin n, (¬∃ i : Fin k, e i = j) → u j = v j) ↔ AgreeOff e u v := fun u v => by
    unfold AgreeOff
    exact ⟨fun h j hj => h j fun ⟨i, hi⟩ => hj i hi, fun h j hj => h j fun i hi => hj ⟨i, hi⟩⟩
  have hcol : ∀ x : Fin n → Bool,
      ∑ y : Fin n → Bool,
          ‖(place e V : Matrix _ _ ℂ) y x - (place e U : Matrix _ _ ℂ) y x‖ ^ 2 =
        ∑ w : Fin k → Bool,
          ‖(V : Matrix _ _ ℂ) w (x ∘ e) - (U : Matrix _ _ ℂ) w (x ∘ e)‖ ^ 2 := fun x => by
    have hrew : ∀ y : Fin n → Bool,
        ‖(place e V : Matrix _ _ ℂ) y x - (place e U : Matrix _ _ ℂ) y x‖ ^ 2 =
        if AgreeOff e y x then
          ‖(V : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) - (U : Matrix _ _ ℂ) (y ∘ e) (x ∘ e)‖ ^ 2
        else 0 := fun y => by
      rw [place_apply, place_apply]
      by_cases h : AgreeOff e y x
      · simp only [ite_eq_left ((hiff y x).mpr h), ite_eq_left h]
      · simp only [ite_eq_right (fun h' => h ((hiff y x).mp h')), ite_eq_right h, sub_self,
          norm_zero, zero_pow two_ne_zero]
    simp_rw [hrew]
    exact sum_agreeOff_comp e x fun w =>
      ‖(V : Matrix _ _ ℂ) w (x ∘ e) - (U : Matrix _ _ ℂ) w (x ∘ e)‖ ^ 2
  simp_rw [hcol]
  -- Decompose `Fin n → Bool` into `(Fin k → Bool) × ({j : Fin n // ¬∃ i, e i = j} → Bool)`.
  let R := { j : Fin n // ¬∃ i : Fin k, e i = j }
  classical
  let splitEquiv : (Fin n → Bool) ≃ (Fin k → Bool) × (R → Bool) :=
    { toFun := fun x => (x ∘ e, fun r => x r.1)
      invFun := fun p j =>
        if h : ∃ i : Fin k, e i = j then p.1 (Classical.choose h) else p.2 ⟨j, h⟩
      left_inv := fun x => by
        funext j; dsimp only
        split_ifs with h
        · exact congrArg x (Classical.choose_spec h)
        · rfl
      right_inv := fun p => by
        ext
        · rename_i i
          have hex : ∃ a : Fin k, e a = e i := ⟨i, rfl⟩
          dsimp only [Function.comp_apply]
          rw [dite_eq_left hex]
          exact congrArg p.1 (e.injective (Classical.choose_spec hex))
        · rename_i r
          dsimp only
          rw [dite_eq_right r.2] }
  have hsum_split : ∑ x : Fin n → Bool,
      ∑ w : Fin k → Bool, ‖(V : Matrix _ _ ℂ) w (x ∘ e) - (U : Matrix _ _ ℂ) w (x ∘ e)‖ ^ 2 =
      (Fintype.card (R → Bool) : ℝ) *
        ∑ u : Fin k → Bool, ∑ w : Fin k → Bool,
          ‖(V : Matrix _ _ ℂ) w u - (U : Matrix _ _ ℂ) w u‖ ^ 2 := by
    rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hcomp : ∀ (u : Fin k → Bool) (r : R → Bool), splitEquiv.symm (u, r) ∘ e = u := fun u r =>
      congrArg Prod.fst (splitEquiv.apply_symm_apply (u, r))
    simp_rw [hcomp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_split]
  have hkn : k ≤ n := by
    have := Fintype.card_le_of_injective e e.injective
    simpa using this
  have hcardR : Fintype.card R = n - k := by
    have hdisj : Disjoint (Finset.univ.image e)
        (Finset.univ.filter fun j : Fin n => ¬∃ i, e i = j) := by
      rw [Finset.disjoint_left]; intro j hj₁ hj₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hj₁ hj₂
      exact hj₂ hj₁
    have hunion : Finset.univ.image e ∪ (Finset.univ.filter fun j : Fin n => ¬∃ i, e i = j) =
        Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter, iff_true]; exact em _
    have hsum_c : (Finset.univ.image e).card +
        (Finset.univ.filter fun j : Fin n => ¬∃ i, e i = j).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have himg : (Finset.univ.image e).card = k := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have hR : Fintype.card R = (Finset.univ.filter fun j : Fin n => ¬∃ i, e i = j).card :=
      Fintype.card_subtype _
    omega
  have hcardRfun : (Fintype.card (R → Bool) : ℝ) = ((2 ^ (n - k) : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, hcardR]
  have hpow : ((2 ^ n : ℕ) : ℝ) = ((2 ^ (n - k) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hkn]
  rw [hcardRfun, hpow, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by positivity))]

/-- Converting `place` with a `unitaryEquiv` product to `LinearIsometryEquiv.trans`. -/
theorem unitaryEquiv_mul {n : ℕ} (A B : Gate n) :
    unitaryEquiv (A * B) = (unitaryEquiv B).trans (unitaryEquiv A) := by
  ext x y
  change (Matrix.mulVec ((A * B : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x.ofLp) y =
    (Matrix.mulVec (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (Matrix.mulVec (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x.ofLp)) y
  rw [Submonoid.coe_mul, Matrix.mulVec_mulVec]

/-- Unitary invariance of `frobeniusErrorSq` on `Gate n` products (`L * U * R` vs `L * V * R`). -/
theorem frobeniusErrorSq_gate_mul_left_right {n : ℕ} (L U V R : Gate n) :
    frobeniusErrorSq (unitaryEquiv (L * U * R)) (unitaryEquiv (L * V * R)) =
      frobeniusErrorSq (unitaryEquiv U) (unitaryEquiv V) := by
  rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul,
    frobeniusErrorSq_trans_right, frobeniusErrorSq_trans_left]

end PlaceHelpers

/-! ### Block Commutation Rules and Embedded 2-Block Identity -/

section BlockAlgebra

/-- Disjointness of `blockQftUnitary n m i` and `blockQftUnitary n m j` for `i ≠ j`. -/
theorem blockQftUnitary_comm {n m i j : ℕ} (hij : i ≠ j) :
    blockQftUnitary n m i * blockQftUnitary n m j =
      blockQftUnitary n m j * blockQftUnitary n m i :=
  place_comm_of_disjoint (blockSliceEmb n m i) (blockSliceEmb n m j)
    (blockSliceEmb_disjoint hij) _ _

/-- Any two `blockPhaseUnitary` gates commute because both are diagonal in the computational
basis. -/
theorem blockPhaseUnitary_comm (n m i j : ℕ) :
    blockPhaseUnitary n m i * blockPhaseUnitary n m j =
      blockPhaseUnitary n m j * blockPhaseUnitary n m i := by
  have hdiag : ∀ k : ℕ, ∃ d : (Fin n → Bool) → ℂ,
      (blockPhaseUnitary n m k : Matrix _ _ ℂ) = Matrix.diagonal d := fun k => by
    refine ⟨fun x => (blockPhaseUnitary n m k : Matrix _ _ ℂ) x x, ?_⟩
    ext y x
    rw [Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx; rw [ite_eq_left rfl]
    · rw [ite_eq_right hyx]
      let e : Fin (blockSize n m k + blockSize n m (k + 1)) ↪ Fin n := adjPairEmb n m k
      have hP : (blockPhaseUnitary n m k : Matrix _ _ ℂ) y x =
          (place e (blockPhaseRot (blockSize n m k) (blockSize n m (k + 1))) : Matrix _ _ ℂ) y x :=
        rfl
      rw [hP, place_apply, blockPhaseRot_apply]
      split_ifs with h1 h2
      · exfalso; apply hyx; funext a
        by_cases ha : ∃ b, e b = a
        · obtain ⟨b, rfl⟩ := ha; exact congrFun h2 b
        · exact h1 a ha
      all_goals rfl
  obtain ⟨d₁, hd₁⟩ := hdiag i
  obtain ⟨d₂, hd₂⟩ := hdiag j
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hd₁, hd₂, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

/-- `blockSliceEmb n m i` is wire-disjoint from `adjPairEmb n m j` whenever `i ≠ j` and
`i ≠ j + 1`. -/
theorem blockSliceEmb_disjoint_adjPairEmb {n m i j : ℕ} (h1 : i ≠ j) (h2 : i ≠ j + 1)
    (a : Fin (blockSize n m i)) (b : Fin (adjPairSize n m j)) :
    blockSliceEmb n m i a ≠ adjPairEmb n m j b := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [blockSliceEmb_val, adjPairEmb_val] at hv
  have ha := a.isLt
  have hb := b.isLt
  have hbo_i := blockOffset_add_blockSize n m i
  have hbo_j := blockOffset_add_blockSize n m j
  have hbo_j1 := blockOffset_add_blockSize n m (j + 1)
  have hmono : ∀ u v : ℕ, u < v → blockOffset n m (u + 1) ≤ blockOffset n m v := fun u v huv =>
    min_le_min (Nat.mul_le_mul_right m huv) le_rfl
  have hsz_j := adjPairSize_eq_add n m j
  by_cases hlt : i < j
  · have := hmono i j hlt; omega
  · have hgt : j + 1 < i := by omega
    have := hmono (j + 1) i hgt; omega

/-- `blockQftUnitary n m i` commutes with `blockPhaseUnitary n m j` whenever `i ∉ {j, j + 1}`. -/
theorem blockQft_blockPhase_comm {n m i j : ℕ} (h1 : i ≠ j) (h2 : i ≠ j + 1) :
    blockQftUnitary n m i * blockPhaseUnitary n m j =
      blockPhaseUnitary n m j * blockQftUnitary n m i :=
  place_comm_of_disjoint (blockSliceEmb n m i) (adjPairEmb n m j)
    (blockSliceEmb_disjoint_adjPairEmb h1 h2) _ _

/-- Adjacent-pair embeddings are disjoint when `i + 1 < j` or `j + 1 < i`. -/
theorem adjPairEmb_disjoint {n m i j : ℕ} (h : i + 1 < j ∨ j + 1 < i)
    (a : Fin (adjPairSize n m i)) (b : Fin (adjPairSize n m j)) :
    adjPairEmb n m i a ≠ adjPairEmb n m j b := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [adjPairEmb_val] at hv
  have ha := a.isLt; have hb := b.isLt
  have hsz_i := adjPairSize_eq_add n m i
  have hsz_j := adjPairSize_eq_add n m j
  have hmono : ∀ u v : ℕ, u < v → blockOffset n m (u + 1) ≤ blockOffset n m v := fun u v huv =>
    min_le_min (Nat.mul_le_mul_right m huv) le_rfl
  rcases h with hlt | hgt
  · have h1 := blockOffset_add_blockSize n m i
    have h2 := blockOffset_add_blockSize n m (i + 1)
    have h3 := hmono (i + 1) j hlt; omega
  · have h1 := blockOffset_add_blockSize n m j
    have h2 := blockOffset_add_blockSize n m (j + 1)
    have h3 := hmono (j + 1) i hgt; omega

/-- If `u` and `v` commute in a group, then `u⁻¹` and `v` commute. -/
theorem inv_comm_of_comm {G : Type*} [Group G] {u v : G} (h : u * v = v * u) :
    u⁻¹ * v = v * u⁻¹ := by
  calc u⁻¹ * v = u⁻¹ * (v * u) * u⁻¹ := by simp [mul_assoc]
    _ = u⁻¹ * (u * v) * u⁻¹ := by rw [← h]
    _ = v * u⁻¹ := by simp

/-- **Embedded 2-block QFT identity (Appendix A)**:
`QFT_{s_i + s_{i+1}}` on adjacent blocks `(i, i + 1)` equals
`blockQftUnitary (i + 1) * blockPhaseUnitary i * blockQftUnitary i`. -/
theorem place_adjPair_qft_eq (n m i : ℕ) :
    place (adjPairEmb n m i) (qftBitRev (adjPairSize n m i)) =
      blockQftUnitary n m (i + 1) * blockPhaseUnitary n m i * blockQftUnitary n m i := by
  let e : Fin (blockSize n m i + blockSize n m (i + 1)) ↪ Fin n := adjPairEmb n m i
  have he_val : ∀ x : Fin (blockSize n m i + blockSize n m (i + 1)),
      (e x : ℕ) = x.val + blockOffset n m i := fun x =>
    blockEmb_apply_val (blockOffset n m i) (blockOffset_add_adjPairSize_le n m i) x
  change place e (qftBitRev (blockSize n m i + blockSize n m (i + 1))) = _
  rw [qftBitRev_add_eq (blockSize n m i) (blockSize n m (i + 1)), place_mul, place_mul,
    place_place, place_place]
  have hL : ∀ a : Fin (blockSize n m i),
      ((leftBlockEmb (blockSize n m i) (blockSize n m (i + 1))).trans e) a =
        blockSliceEmb n m i a := fun a => by
    apply Fin.ext
    simp [Function.Embedding.trans_apply, he_val, blockSliceEmb_val]
    omega
  have hR : ∀ b : Fin (blockSize n m (i + 1)),
      ((rightBlockEmb (blockSize n m i) (blockSize n m (i + 1))).trans e) b =
        blockSliceEmb n m (i + 1) b := fun b => by
    apply Fin.ext
    have hbo := blockOffset_add_blockSize n m i
    simp only [Function.Embedding.trans_apply, rightBlockEmb_apply, he_val, blockSliceEmb_val,
      Fin.val_natAdd]
    omega
  rw [place_congr_emb hL, place_congr_emb hR]
  rfl

end BlockAlgebra

/-! ### Parallel Block Stages and Algorithms 1 & 2 (`alg:oqft`, `alg:oqft-qft-only`) -/

section Algorithms

/-- Build a parallel layer applying a circuit family `F i` on `blockSliceEmb n m i` for all
indices `i ∈ idxs` (assumed pairwise distinct). -/
noncomputable def blockParallelCircuit (n m : ℕ) (idxs : List ℕ) (hnd : idxs.Nodup)
    (F : ∀ i : ℕ, LayeredCircuit (blockSize n m i)) : LayeredCircuit n :=
  LayeredCircuit.parallelList
    (idxs.map fun i => (F i).mapWires (blockSliceEmb n m i))
    (by
      rw [List.pairwise_map]
      exact hnd.imp fun {i j} hij =>
        LayeredCircuit.wiresDisjoint_mapWires (blockSliceEmb_disjoint hij) (F i) (F j))

private theorem depth_blockParallelCircuit_le (n m : ℕ) (idxs : List ℕ) (hnd : idxs.Nodup)
    (F : ∀ i : ℕ, LayeredCircuit (blockSize n m i)) {d : ℕ}
    (hd : ∀ i ∈ idxs, (F i).depth ≤ d) :
    (blockParallelCircuit n m idxs hnd F).depth ≤ d := by
  refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
  rw [List.mem_map] at hC; obtain ⟨i, hi, rfl⟩ := hC
  simpa [LayeredCircuit.depth_mapWires] using hd i hi

private theorem arityBounded_blockParallelCircuit (n m : ℕ) (idxs : List ℕ) (hnd : idxs.Nodup)
    (F : ∀ i : ℕ, LayeredCircuit (blockSize n m i)) {k : ℕ}
    (hk : ∀ i ∈ idxs, (F i).ArityBounded k) :
    (blockParallelCircuit n m idxs hnd F).ArityBounded k := by
  refine LayeredCircuit.arityBounded_parallelList _ _ fun C hC => ?_
  rw [List.mem_map] at hC; obtain ⟨i, hi, rfl⟩ := hC
  exact LayeredCircuit.arityBounded_mapWires _ (hk i hi)

private theorem localityRange_blockParallelCircuit (n m : ℕ) (idxs : List ℕ) (hnd : idxs.Nodup)
    (F : ∀ i : ℕ, LayeredCircuit (blockSize n m i)) {r : ℕ}
    (hr : ∀ i ∈ idxs, (F i).LocalityRange r) :
    (blockParallelCircuit n m idxs hnd F).LocalityRange r := by
  refine LayeredCircuit.localityRange_parallelList _ _ fun C hC => ?_
  rw [List.mem_map] at hC; obtain ⟨i, hi, rfl⟩ := hC
  exact LayeredCircuit.localityRange_mapWires_blockEmb _ (hr i hi)

private theorem gateCount_blockParallelCircuit (n m : ℕ) (idxs : List ℕ) (hnd : idxs.Nodup)
    (F : ∀ i : ℕ, LayeredCircuit (blockSize n m i)) :
    (blockParallelCircuit n m idxs hnd F).gateCount = (idxs.map fun i => (F i).gateCount).sum := by
  unfold blockParallelCircuit
  rw [LayeredCircuit.gateCount_parallelList, List.map_map]
  congr 1; refine List.map_congr_left fun i _ => LayeredCircuit.gateCount_mapWires _ _

/-- Matrix product of a parallel block circuit along pairwise distinct indices. -/
theorem matrix_blockParallelCircuit (n m : ℕ) (idxs : List ℕ) (hnd : idxs.Nodup)
    (F : ∀ i : ℕ, LayeredCircuit (blockSize n m i)) :
    (blockParallelCircuit n m idxs hnd F).matrix =
      (idxs.map fun i => place (blockSliceEmb n m i) (F i).matrix).reverse.prod := by
  unfold blockParallelCircuit
  rw [LayeredCircuit.matrix_parallelList, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  exact LayeredCircuit.matrix_mapWires (blockSliceEmb n m i) (F i)

/-- Build a parallel layer applying a circuit family `F i` on `adjPairEmb n m i` for indices
`i ∈ idxs` whose spacing is at least `2` (`∀ i j, i ≠ j → i + 1 < j ∨ j + 1 < i`). -/
noncomputable def pairParallelCircuit (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (F : ∀ i : ℕ, LayeredCircuit (adjPairSize n m i)) : LayeredCircuit n :=
  LayeredCircuit.parallelList
    (idxs.map fun i => (F i).mapWires (adjPairEmb n m i))
    (by
      rw [List.pairwise_map]
      exact hgap.imp fun {i j} hij =>
        LayeredCircuit.wiresDisjoint_mapWires (adjPairEmb_disjoint hij) (F i) (F j))

private theorem depth_pairParallelCircuit_le (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (F : ∀ i : ℕ, LayeredCircuit (adjPairSize n m i)) {d : ℕ}
    (hd : ∀ i ∈ idxs, (F i).depth ≤ d) :
    (pairParallelCircuit n m idxs hgap F).depth ≤ d := by
  refine LayeredCircuit.depth_parallelList_le _ _ fun C hC => ?_
  rw [List.mem_map] at hC; obtain ⟨i, hi, rfl⟩ := hC
  simpa [LayeredCircuit.depth_mapWires] using hd i hi

private theorem arityBounded_pairParallelCircuit (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (F : ∀ i : ℕ, LayeredCircuit (adjPairSize n m i)) {k : ℕ}
    (hk : ∀ i ∈ idxs, (F i).ArityBounded k) :
    (pairParallelCircuit n m idxs hgap F).ArityBounded k := by
  refine LayeredCircuit.arityBounded_parallelList _ _ fun C hC => ?_
  rw [List.mem_map] at hC; obtain ⟨i, hi, rfl⟩ := hC
  exact LayeredCircuit.arityBounded_mapWires _ (hk i hi)

private theorem localityRange_pairParallelCircuit (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (F : ∀ i : ℕ, LayeredCircuit (adjPairSize n m i)) {r : ℕ}
    (hr : ∀ i ∈ idxs, (F i).LocalityRange r) :
    (pairParallelCircuit n m idxs hgap F).LocalityRange r := by
  refine LayeredCircuit.localityRange_parallelList _ _ fun C hC => ?_
  rw [List.mem_map] at hC; obtain ⟨i, hi, rfl⟩ := hC
  exact LayeredCircuit.localityRange_mapWires_blockEmb _ (hr i hi)

private theorem gateCount_pairParallelCircuit (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (F : ∀ i : ℕ, LayeredCircuit (adjPairSize n m i)) :
    (pairParallelCircuit n m idxs hgap F).gateCount = (idxs.map fun i => (F i).gateCount).sum := by
  unfold pairParallelCircuit
  rw [LayeredCircuit.gateCount_parallelList, List.map_map]
  congr 1; refine List.map_congr_left fun i _ => LayeredCircuit.gateCount_mapWires _ _

private theorem matrix_pairParallelCircuit (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (F : ∀ i : ℕ, LayeredCircuit (adjPairSize n m i)) :
    (pairParallelCircuit n m idxs hgap F).matrix =
      (idxs.map fun i => place (adjPairEmb n m i) (F i).matrix).reverse.prod := by
  unfold pairParallelCircuit
  rw [LayeredCircuit.matrix_parallelList, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  exact LayeredCircuit.matrix_mapWires (adjPairEmb n m i) (F i)

/-- Even block indices `< B`. -/
@[expose] def evenBlockIdxs (B : ℕ) : List ℕ :=
  (List.range B).filter fun i => i % 2 = 0

/-- Filter characterization of `evenBlockIdxs`. -/
theorem evenBlockIdxs_eq_filter (B : ℕ) :
    evenBlockIdxs B = (List.range B).filter fun i => i % 2 = 0 := by rfl

/-- Odd block indices `< B`. -/
@[expose] def oddBlockIdxs (B : ℕ) : List ℕ :=
  (List.range B).filter fun i => i % 2 = 1

/-- Filter characterization of `oddBlockIdxs`. -/
theorem oddBlockIdxs_eq_filter (B : ℕ) :
    oddBlockIdxs B = (List.range B).filter fun i => i % 2 = 1 := by rfl

/-- Even pair indices `i` with `i + 1 < B`. -/
@[expose] def evenPairIdxs (B : ℕ) : List ℕ :=
  (List.range (B - 1)).filter fun i => i % 2 = 0

/-- Filter characterization of `evenPairIdxs`. -/
theorem evenPairIdxs_eq_filter (B : ℕ) :
    evenPairIdxs B = (List.range (B - 1)).filter fun i => i % 2 = 0 := by rfl

/-- Odd pair indices `i` with `i + 1 < B`. -/
@[expose] def oddPairIdxs (B : ℕ) : List ℕ :=
  (List.range (B - 1)).filter fun i => i % 2 = 1

/-- Filter characterization of `oddPairIdxs`. -/
theorem oddPairIdxs_eq_filter (B : ℕ) :
    oddPairIdxs B = (List.range (B - 1)).filter fun i => i % 2 = 1 := by rfl

/-- Interior block indices `1 ≤ i ≤ B - 2`. -/
@[expose] def interiorBlockIdxs (B : ℕ) : List ℕ :=
  (List.range (B - 1)).filter fun i => 1 ≤ i

/-- Filter characterization of `interiorBlockIdxs`. -/
theorem interiorBlockIdxs_eq_filter (B : ℕ) :
    interiorBlockIdxs B = (List.range (B - 1)).filter fun i => 1 ≤ i := by rfl

/-- Even block indices have no duplicates. -/
theorem evenBlockIdxs_nodup (B : ℕ) : (evenBlockIdxs B).Nodup :=
  List.nodup_range.filter _

/-- Interior block indices have no duplicates. -/
theorem interiorBlockIdxs_nodup (B : ℕ) : (interiorBlockIdxs B).Nodup :=
  List.nodup_range.filter _

/-- Even adjacent-pair start indices are pairwise separated by at least `2`. -/
theorem evenPairIdxs_gap (B : ℕ) :
    (evenPairIdxs B).Pairwise fun i j => i + 1 < j ∨ j + 1 < i := by
  unfold evenPairIdxs
  rw [List.pairwise_filter]
  exact List.pairwise_lt_range.imp fun {a b} hab ha hb => by
    simp only [decide_eq_true_eq] at ha hb; omega

/-- Odd adjacent-pair start indices are pairwise separated by at least `2`. -/
theorem oddPairIdxs_gap (B : ℕ) :
    (oddPairIdxs B).Pairwise fun i j => i + 1 < j ∨ j + 1 < i := by
  unfold oddPairIdxs
  rw [List.pairwise_filter]
  exact List.pairwise_lt_range.imp fun {a b} hab ha hb => by
    simp only [decide_eq_true_eq] at ha hb; omega

/-- Adjacent-block phase rotation circuit typed explicitly on `adjPairSize n m i` qubits. -/
@[expose] noncomputable def adjPairPhaseCircuit (n m i : ℕ) :
    LayeredCircuit (adjPairSize n m i) :=
  blockPhaseRotCircuit (blockSize n m i) (blockSize n m (i + 1))

private theorem depth_adjPairPhaseCircuit (n m i : ℕ) :
    (adjPairPhaseCircuit n m i).depth = blockSize n m i + blockSize n m (i + 1) :=
  depth_blockPhaseRotCircuit _ _

private theorem arityBounded_adjPairPhaseCircuit (n m i : ℕ) :
    (adjPairPhaseCircuit n m i).ArityBounded 2 :=
  arityBounded_blockPhaseRotCircuit _ _

private theorem matrix_adjPairPhaseCircuit (n m i : ℕ) :
    (adjPairPhaseCircuit n m i).matrix =
      blockPhaseRot (blockSize n m i) (blockSize n m (i + 1)) :=
  matrix_blockPhaseRotCircuit _ _

/-- Stage 1 & 5 of Algorithm 1: parallel `QFT` on all even-indexed blocks. -/
noncomputable def oqftEvenQftStage (n m : ℕ) : LayeredCircuit n :=
  blockParallelCircuit n m (evenBlockIdxs (numBlocks n m))
    (evenBlockIdxs_nodup _) (fun i => exactQftNN1DCircuit (blockSize n m i))

/-- Stage 2 of Algorithm 1: parallel adjacent-block phase rotations for all even `i`. -/
noncomputable def oqftEvenPhaseStage (n m : ℕ) : LayeredCircuit n :=
  pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
    (fun i => adjPairPhaseCircuit n m i)

/-- Stage 3 of Algorithm 1: parallel `QFT` on odd blocks and `QFT†` on even blocks. -/
noncomputable def oqftOddQftEvenInvStage (n m : ℕ) : LayeredCircuit n :=
  blockParallelCircuit n m (List.range (numBlocks n m)) List.nodup_range
    (fun i =>
      if i % 2 = 1 then exactQftNN1DCircuit (blockSize n m i)
      else (exactQftNN1DCircuit (blockSize n m i)).inv)

/-- Stage 4 of Algorithm 1: parallel adjacent-block phase rotations for all odd `i`. -/
noncomputable def oqftOddPhaseStage (n m : ℕ) : LayeredCircuit n :=
  pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
    (fun i => adjPairPhaseCircuit n m i)

/-- **Algorithm 1 (`alg:oqft`)**: the 5-stage optimistic quantum Fourier transform circuit on `n`
qubits with block size `m` (`0` ancillas, depth `≤ 16 * m`, `ArityBounded 2`). -/
noncomputable def optimisticQftCircuit (n m : ℕ) : LayeredCircuit n :=
  LayeredCircuit.concat
    [ oqftEvenQftStage n m
    , oqftEvenPhaseStage n m
    , oqftOddQftEvenInvStage n m
    , oqftOddPhaseStage n m
    , oqftEvenQftStage n m ]

/-- **Algorithm 2 (`alg:oqft-qft-only`, 1D nearest-neighbor form)**: 3-stage QFT-only optimistic
QFT circuit using `QFT_{s_i + s_{i+1}}` on even pairs, `QFT†_{s_i}` on interior blocks
`1 ≤ i ≤ B - 2`, and `QFT_{s_i + s_{i+1}}` on odd pairs (and a single `QFT_n` when `B = 1`).
Achieves strict `LocalityRange 1`, `depth ≤ 20 * m`, `ArityBounded 2`, and `0` ancillas. -/
@[expose] noncomputable def optimisticQftNN1DCircuit (n m : ℕ) : LayeredCircuit n :=
  if numBlocks n m ≤ 1 then
    exactQftNN1DCircuit n
  else
    LayeredCircuit.concat
      [ pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
          (fun i => exactQftNN1DCircuit (adjPairSize n m i))
      , blockParallelCircuit n m (interiorBlockIdxs (numBlocks n m)) (interiorBlockIdxs_nodup _)
          (fun i => (exactQftNN1DCircuit (blockSize n m i)).inv)
      , pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
          (fun i => exactQftNN1DCircuit (adjPairSize n m i)) ]

/-- Formula for `optimisticQftNN1DCircuit` when `numBlocks n m ≤ 1`. -/
theorem optimisticQftNN1DCircuit_of_le_one {n m : ℕ} (hB : numBlocks n m ≤ 1) :
    optimisticQftNN1DCircuit n m = exactQftNN1DCircuit n := by
  simp [optimisticQftNN1DCircuit, hB]

/-- Formula for `optimisticQftNN1DCircuit` when `¬numBlocks n m ≤ 1`. -/
theorem optimisticQftNN1DCircuit_of_gt_one {n m : ℕ} (hB : ¬numBlocks n m ≤ 1) :
    optimisticQftNN1DCircuit n m =
      LayeredCircuit.concat
        [ pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
            (fun i => exactQftNN1DCircuit (adjPairSize n m i))
        , blockParallelCircuit n m (interiorBlockIdxs (numBlocks n m)) (interiorBlockIdxs_nodup _)
            (fun i => (exactQftNN1DCircuit (blockSize n m i)).inv)
        , pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
            (fun i => exactQftNN1DCircuit (adjPairSize n m i)) ] := by
  simp [optimisticQftNN1DCircuit, hB]

/-- Literal "all blocks" Step 2 variant of Algorithm 2 (`alg:oqft-qft-only`, line 479 of
`main.tex`), where `QFT†` is applied to all blocks `0, ..., B - 1` including boundary blocks. -/
@[expose] noncomputable def optimisticQftAltAllBlocksUnitary (n m : ℕ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  let s1 := (pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
      (fun i => exactQftNN1DCircuit (adjPairSize n m i))).matrix
  let s2 := (blockParallelCircuit n m (List.range (numBlocks n m)) List.nodup_range
      (fun i => (exactQftNN1DCircuit (blockSize n m i)).inv)).matrix
  let s3 := (pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
      (fun i => exactQftNN1DCircuit (adjPairSize n m i))).matrix
  s3 * s2 * s1

/-- Explicit product form of `optimisticQftAltAllBlocksUnitary`. -/
theorem optimisticQftAltAllBlocksUnitary_eq_prod (n m : ℕ) :
    optimisticQftAltAllBlocksUnitary n m =
      (pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
        (fun i => exactQftNN1DCircuit (adjPairSize n m i))).matrix *
      (blockParallelCircuit n m (List.range (numBlocks n m)) List.nodup_range
        (fun i => (exactQftNN1DCircuit (blockSize n m i)).inv)).matrix *
      (pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
        (fun i => exactQftNN1DCircuit (adjPairSize n m i))).matrix := by rfl

private theorem le_of_numBlocks_le_one {n m : ℕ} (hm : 1 ≤ m) (hB : numBlocks n m ≤ 1) :
    n ≤ m := by
  by_contra hlt
  push Not at hlt
  have hge : 2 ≤ numBlocks n m := by
    rw [numBlocks_eq_div, Nat.le_div_iff_mul_le (by omega)]
    omega
  omega

private theorem sum_blockSize_sublist_le {n m : ℕ} (hm : 1 ≤ m) (idxs : List ℕ)
    (hnd : idxs.Nodup) (hsub : ∀ i ∈ idxs, i < numBlocks n m) :
    (idxs.map fun i => blockSize n m i).sum ≤ n := by
  have hfs : (idxs.map fun i => blockSize n m i).sum =
      ∑ i ∈ idxs.toFinset, blockSize n m i := by
    rw [List.sum_toFinset _ hnd]
  rw [hfs]
  have hsubF : idxs.toFinset ⊆ Finset.range (numBlocks n m) := by
    intro i hi
    exact Finset.mem_range.mpr (hsub i (List.mem_toFinset.mp hi))
  have hle : ∑ i ∈ idxs.toFinset, blockSize n m i ≤
      ∑ i ∈ Finset.range (numBlocks n m), blockSize n m i :=
    Finset.sum_le_sum_of_subset hsubF
  have htele : ∀ k : ℕ, ∑ i ∈ Finset.range k, blockSize n m i = blockOffset n m k := by
    intro k
    induction k with
    | zero => simp [blockOffset_eq_min]
    | succ k ih => rw [Finset.sum_range_succ, ih, blockOffset_add_blockSize]
  rw [htele, blockOffset_numBlocks hm] at hle
  exact hle

private theorem sum_adjPairSize_gap_le {n m : ℕ} (hm : 1 ≤ m) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i)
    (hsub : ∀ i ∈ idxs, i + 1 < numBlocks n m) :
    (idxs.map fun i => adjPairSize n m i).sum ≤ n := by
  have hnd1 : idxs.Nodup := hgap.imp fun {a b} h => by omega
  have hnd2 : (idxs.map (· + 1)).Nodup :=
    hnd1.map (fun _ _ h => Nat.succ.inj h)
  have hdisj : ∀ a ∈ idxs, a ∉ idxs.map (· + 1) := by
    clear hsub hnd1 hnd2
    induction idxs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hgap
      intro a ha ha'
      simp only [List.mem_cons, List.mem_map] at ha ha'
      rcases ha with rfl | hax <;> rcases ha' with ⟨b, rfl | hbx, hba⟩
      · omega
      · have := hx b hbx; omega
      · have := hx a hax; omega
      · exact ih hxs a hax (List.mem_map.mpr ⟨b, hbx, hba⟩)
  have hnd_all : (idxs ++ idxs.map (· + 1)).Nodup :=
    List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb => by
      intro h; subst h; exact hdisj a ha hb⟩
  have hsum_eq : (idxs.map fun i => adjPairSize n m i).sum =
      ((idxs ++ idxs.map (· + 1)).map fun i => blockSize n m i).sum := by
    rw [List.map_append, List.sum_append, List.map_map]
    clear hgap hsub hnd1 hnd2 hdisj hnd_all
    induction idxs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih]
      rw [adjPairSize_eq_add]
      omega
  rw [hsum_eq]
  refine sum_blockSize_sublist_le hm _ hnd_all fun i hi => ?_
  rcases List.mem_append.mp hi with hi | hi
  · have := hsub i hi; omega
  · rw [List.mem_map] at hi; obtain ⟨j, hj, rfl⟩ := hi; exact hsub j hj

/-- Depth bound for Algorithm 1 (`alg:oqft`): `depth ≤ 16 * m`. -/
theorem depth_optimisticQftCircuit_le {n m : ℕ} :
    (optimisticQftCircuit n m).depth ≤ 16 * m := by
  unfold optimisticQftCircuit oqftEvenQftStage oqftEvenPhaseStage oqftOddQftEvenInvStage
    oqftOddPhaseStage
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have h1 : (blockParallelCircuit n m (evenBlockIdxs (numBlocks n m))
      (evenBlockIdxs_nodup _) (fun i => exactQftNN1DCircuit (blockSize n m i))).depth ≤
      4 * m := by
    refine depth_blockParallelCircuit_le _ _ _ _ _ fun i _ => ?_
    rw [depth_exactQftNN1DCircuit]; have := blockSize_le n m i; omega
  have h2 : (pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
      (fun i => adjPairPhaseCircuit n m i)).depth ≤ 2 * m := by
    refine depth_pairParallelCircuit_le _ _ _ _ _ fun i _ => ?_
    rw [depth_adjPairPhaseCircuit]
    have ha := blockSize_le n m i; have hb := blockSize_le n m (i + 1); omega
  have h3 : (blockParallelCircuit n m (List.range (numBlocks n m)) List.nodup_range
      (fun i => if i % 2 = 1 then exactQftNN1DCircuit (blockSize n m i)
        else (exactQftNN1DCircuit (blockSize n m i)).inv)).depth ≤ 4 * m := by
    refine depth_blockParallelCircuit_le _ _ _ _ _ fun i _ => ?_
    split_ifs
    · rw [depth_exactQftNN1DCircuit]; have := blockSize_le n m i; omega
    · rw [LayeredCircuit.depth_inv, depth_exactQftNN1DCircuit]; have := blockSize_le n m i; omega
  have h4 : (pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
      (fun i => adjPairPhaseCircuit n m i)).depth ≤ 2 * m := by
    refine depth_pairParallelCircuit_le _ _ _ _ _ fun i _ => ?_
    rw [depth_adjPairPhaseCircuit]
    have ha := blockSize_le n m i; have hb := blockSize_le n m (i + 1); omega
  omega

/-- Algorithm 1 (`alg:oqft`) uses only 1- and 2-qubit gates (`ArityBounded 2`). -/
theorem arityBounded_optimisticQftCircuit (n m : ℕ) :
    (optimisticQftCircuit n m).ArityBounded 2 := by
  unfold optimisticQftCircuit oqftEvenQftStage oqftEvenPhaseStage oqftOddQftEvenInvStage
    oqftOddPhaseStage
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact arityBounded_blockParallelCircuit _ _ _ _ _ fun i _ => arityBounded_exactQftNN1DCircuit _
  · exact arityBounded_pairParallelCircuit _ _ _ _ _ fun i _ =>
      arityBounded_adjPairPhaseCircuit _ _ _
  · refine arityBounded_blockParallelCircuit _ _ _ _ _ fun i _ => ?_
    split_ifs
    · exact arityBounded_exactQftNN1DCircuit _
    · exact LayeredCircuit.arityBounded_inv (arityBounded_exactQftNN1DCircuit _)
  · exact arityBounded_pairParallelCircuit _ _ _ _ _ fun i _ =>
      arityBounded_adjPairPhaseCircuit _ _ _
  · exact arityBounded_blockParallelCircuit _ _ _ _ _ fun i _ => arityBounded_exactQftNN1DCircuit _

/-- Depth bound for Algorithm 2 (`alg:oqft-qft-only`): `depth ≤ 20 * m` for `m ≥ 1`. -/
theorem depth_optimisticQftNN1DCircuit_le {n m : ℕ} (hm : 1 ≤ m) :
    (optimisticQftNN1DCircuit n m).depth ≤ 20 * m := by
  unfold optimisticQftNN1DCircuit
  split_ifs with hB
  · rw [depth_exactQftNN1DCircuit]
    have hnm := le_of_numBlocks_le_one hm hB
    omega
  · simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have h1 : (pairParallelCircuit n m (evenPairIdxs (numBlocks n m)) (evenPairIdxs_gap _)
        (fun i => exactQftNN1DCircuit (adjPairSize n m i))).depth ≤ 8 * m := by
      refine depth_pairParallelCircuit_le _ _ _ _ _ fun i _ => ?_
      rw [depth_exactQftNN1DCircuit, adjPairSize_eq_add]
      have ha := blockSize_le n m i; have hb := blockSize_le n m (i + 1); omega
    have h2 : (blockParallelCircuit n m (interiorBlockIdxs (numBlocks n m))
        (interiorBlockIdxs_nodup _)
        (fun i => (exactQftNN1DCircuit (blockSize n m i)).inv)).depth ≤ 4 * m := by
      refine depth_blockParallelCircuit_le _ _ _ _ _ fun i _ => ?_
      rw [LayeredCircuit.depth_inv, depth_exactQftNN1DCircuit]
      have ha := blockSize_le n m i; omega
    have h3 : (pairParallelCircuit n m (oddPairIdxs (numBlocks n m)) (oddPairIdxs_gap _)
        (fun i => exactQftNN1DCircuit (adjPairSize n m i))).depth ≤ 8 * m := by
      refine depth_pairParallelCircuit_le _ _ _ _ _ fun i _ => ?_
      rw [depth_exactQftNN1DCircuit, adjPairSize_eq_add]
      have ha := blockSize_le n m i; have hb := blockSize_le n m (i + 1); omega
    omega

/-- Gate count bound for Algorithm 2 (`alg:oqft-qft-only`):
`gateCount ≤ 10 * n * (2 * m + 1)` for all `m ≥ 1`. -/
theorem gateCount_optimisticQftNN1DCircuit_le {n m : ℕ} (hm : 1 ≤ m) :
    (optimisticQftNN1DCircuit n m).gateCount ≤ 10 * n * (2 * m + 1) := by
  unfold optimisticQftNN1DCircuit
  split_ifs with hB
  · have hnm := le_of_numBlocks_le_one hm hB
    have hg := gateCount_exactQftNN1DCircuit_le n
    have hmul : 2 * n * n ≤ 2 * n * m := Nat.mul_le_mul_left (2 * n) hnm
    nlinarith
  · simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, gateCount_pairParallelCircuit, gateCount_blockParallelCircuit]
    have hpair_sum : ∀ (idxs : List ℕ) (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i),
        (∀ i ∈ idxs, i + 1 < numBlocks n m) →
        (idxs.map fun i => (exactQftNN1DCircuit (adjPairSize n m i)).gateCount).sum ≤
          (4 * m + 1) * n := by
      intro idxs hgap hsub
      have hterm : ∀ i ∈ idxs, (exactQftNN1DCircuit (adjPairSize n m i)).gateCount ≤
          (4 * m + 1) * adjPairSize n m i := fun i _ => by
        have hg := gateCount_exactQftNN1DCircuit_le (adjPairSize n m i)
        have hs : adjPairSize n m i ≤ 2 * m := by
          rw [adjPairSize_eq_add]
          have ha := blockSize_le n m i; have hb := blockSize_le n m (i + 1); omega
        nlinarith
      have hle_sum : (idxs.map fun i => (exactQftNN1DCircuit (adjPairSize n m i)).gateCount).sum ≤
          (idxs.map fun i => (4 * m + 1) * adjPairSize n m i).sum := by
        clear hgap hsub
        induction idxs with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hterm a List.mem_cons_self)
            (ih fun i hi => hterm i (List.mem_cons_of_mem a hi))
      have hfac : (idxs.map fun i => (4 * m + 1) * adjPairSize n m i).sum =
          (4 * m + 1) * (idxs.map fun i => adjPairSize n m i).sum := by
        clear hterm hle_sum hgap hsub
        induction idxs with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
      rw [hfac] at hle_sum
      exact hle_sum.trans (Nat.mul_le_mul_left _ (sum_adjPairSize_gap_le hm idxs hgap hsub))
    have h1 : ((evenPairIdxs (numBlocks n m)).map fun i =>
        (exactQftNN1DCircuit (adjPairSize n m i)).gateCount).sum ≤ (4 * m + 1) * n :=
      hpair_sum _ (evenPairIdxs_gap _) fun i hi => by
        unfold evenPairIdxs at hi
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi; omega
    have h3 : ((oddPairIdxs (numBlocks n m)).map fun i =>
        (exactQftNN1DCircuit (adjPairSize n m i)).gateCount).sum ≤ (4 * m + 1) * n :=
      hpair_sum _ (oddPairIdxs_gap _) fun i hi => by
        unfold oddPairIdxs at hi
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi; omega
    have h2 : ((interiorBlockIdxs (numBlocks n m)).map fun i =>
        ((exactQftNN1DCircuit (blockSize n m i)).inv).gateCount).sum ≤ (2 * m + 1) * n := by
      have hterm : ∀ i ∈ interiorBlockIdxs (numBlocks n m),
          ((exactQftNN1DCircuit (blockSize n m i)).inv).gateCount ≤
            (2 * m + 1) * blockSize n m i := fun i _ => by
        rw [LayeredCircuit.gateCount_inv]
        have hg := gateCount_exactQftNN1DCircuit_le (blockSize n m i)
        have hs := blockSize_le n m i
        nlinarith
      have hle_sum : ((interiorBlockIdxs (numBlocks n m)).map fun i =>
            ((exactQftNN1DCircuit (blockSize n m i)).inv).gateCount).sum ≤
          ((interiorBlockIdxs (numBlocks n m)).map fun i =>
            (2 * m + 1) * blockSize n m i).sum := by
        generalize interiorBlockIdxs (numBlocks n m) = ls at hterm ⊢
        induction ls with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hterm a List.mem_cons_self)
            (ih fun i hi => hterm i (List.mem_cons_of_mem a hi))
      have hfac : ((interiorBlockIdxs (numBlocks n m)).map fun i =>
            (2 * m + 1) * blockSize n m i).sum =
          (2 * m + 1) * ((interiorBlockIdxs (numBlocks n m)).map fun i => blockSize n m i).sum := by
        generalize interiorBlockIdxs (numBlocks n m) = ls
        induction ls with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
      rw [hfac] at hle_sum
      refine hle_sum.trans (Nat.mul_le_mul_left _ (sum_blockSize_sublist_le hm _
        (List.nodup_range.filter _) fun i hi => ?_))
      unfold interiorBlockIdxs at hi
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi; omega
    nlinarith

/-- Algorithm 2 (`alg:oqft-qft-only`) uses only 1- and 2-qubit gates (`ArityBounded 2`). -/
theorem arityBounded_optimisticQftNN1DCircuit (n m : ℕ) :
    (optimisticQftNN1DCircuit n m).ArityBounded 2 := by
  unfold optimisticQftNN1DCircuit
  split_ifs
  · exact arityBounded_exactQftNN1DCircuit n
  · refine LayeredCircuit.arityBounded_concat fun C hC => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact arityBounded_pairParallelCircuit _ _ _ _ _ fun i _ =>
        arityBounded_exactQftNN1DCircuit _
    · exact arityBounded_blockParallelCircuit _ _ _ _ _ fun i _ =>
        LayeredCircuit.arityBounded_inv (arityBounded_exactQftNN1DCircuit _)
    · exact arityBounded_pairParallelCircuit _ _ _ _ _ fun i _ =>
        arityBounded_exactQftNN1DCircuit _

/-- Algorithm 2 (`alg:oqft-qft-only`) is strictly 1D nearest-neighbor (`LocalityRange 1`). -/
theorem localityRange_optimisticQftNN1DCircuit (n m : ℕ) :
    (optimisticQftNN1DCircuit n m).LocalityRange 1 := by
  unfold optimisticQftNN1DCircuit
  split_ifs
  · exact localityRange_exactQftNN1DCircuit n
  · refine LayeredCircuit.localityRange_concat fun C hC => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact localityRange_pairParallelCircuit _ _ _ _ _ fun i _ =>
        localityRange_exactQftNN1DCircuit _
    · exact localityRange_blockParallelCircuit _ _ _ _ _ fun i _ =>
        LayeredCircuit.localityRange_inv (localityRange_exactQftNN1DCircuit _)
    · exact localityRange_pairParallelCircuit _ _ _ _ _ fun i _ =>
        localityRange_exactQftNN1DCircuit _

end Algorithms

/-! ### Appendix A Equivalence (`app:oqft-qft-only`) & Boundary Counterexample -/

section AppendixAEquivalence

/-- Product of a pairwise-commuting family `f : ℕ → G` over a list `L`. -/
@[expose] def prodComm {G : Type*} [Group G] (f : ℕ → G) (L : List ℕ) : G :=
  (L.map f).prod

/-- `prodComm` on the empty list is `1`. -/
theorem prodComm_nil {G : Type*} [Group G] (f : ℕ → G) : prodComm f [] = 1 := rfl

/-- `prodComm` on a cons cell splits off the head factor. -/
theorem prodComm_cons {G : Type*} [Group G] (f : ℕ → G) (a : ℕ) (L : List ℕ) :
    prodComm f (a :: L) = f a * prodComm f L := rfl

/-- `prodComm` is multiplicative under list append. -/
theorem prodComm_append {G : Type*} [Group G] (f : ℕ → G) (L₁ L₂ : List ℕ) :
    prodComm f (L₁ ++ L₂) = prodComm f L₁ * prodComm f L₂ := by
  simp [prodComm]

/-- An element commuting with every term in `L` commutes with `prodComm f L`. -/
theorem prodComm_comm_elem {G : Type*} [Group G] {f : ℕ → G} {x : G} {L : List ℕ}
    (h : ∀ a ∈ L, x * f a = f a * x) :
    x * prodComm f L = prodComm f L * x := by
  induction L with
  | nil => simp [prodComm]
  | cons a L ih =>
    rw [prodComm_cons, ← mul_assoc, h a List.mem_cons_self, mul_assoc,
      ih fun b hb => h b (List.mem_cons_of_mem a hb), ← mul_assoc]

/-- Pairwise-commuting families over `L₁` and `L₂` have commuting products. -/
theorem prodComm_comm {G : Type*} [Group G] {f g : ℕ → G} {L₁ L₂ : List ℕ}
    (h : ∀ a ∈ L₁, ∀ b ∈ L₂, f a * g b = g b * f a) :
    prodComm f L₁ * prodComm g L₂ = prodComm g L₂ * prodComm f L₁ := by
  induction L₁ with
  | nil => simp [prodComm]
  | cons a L₁ ih =>
    rw [prodComm_cons, mul_assoc,
      ih fun x hx b hb => h x (List.mem_cons_of_mem a hx) b hb,
      ← mul_assoc, prodComm_comm_elem (fun b hb => h a List.mem_cons_self b hb), mul_assoc]

/-- `prodComm` of a pairwise-commuting family is invariant under list reversal. -/
theorem prodComm_reverse {G : Type*} [Group G] {f : ℕ → G}
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List ℕ) :
    prodComm f L.reverse = prodComm f L := by
  induction L with
  | nil => simp [prodComm]
  | cons a L ih =>
    rw [List.reverse_cons, prodComm_append, ih, prodComm_cons, prodComm_cons, prodComm_nil,
      mul_one, prodComm_comm_elem fun b _ => hcomm a b]

/-- `prodComm` of a pairwise-commuting family is permutation-invariant. -/
theorem prodComm_perm {G : Type*} [Group G] {f : ℕ → G}
    (hcomm : ∀ a b, f a * f b = f b * f a) {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) :
    prodComm f L₁ = prodComm f L₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [prodComm_cons, prodComm_cons, ih]
  | swap x y L =>
    rw [prodComm_cons, prodComm_cons, prodComm_cons, prodComm_cons, ← mul_assoc, ← mul_assoc,
      hcomm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Multiplying `prodComm f L` by the inverse product cancels to `1`. -/
theorem prodComm_mul_inv {G : Type*} [Group G] {f : ℕ → G}
    (hcomm : ∀ a b, f a * f b = f b * f a) (L : List ℕ) :
    prodComm f L * prodComm (fun i => (f i)⁻¹) L = 1 := by
  induction L with
  | nil => simp [prodComm]
  | cons a L ih =>
    rw [prodComm_cons, prodComm_cons]
    have hc : prodComm f L * (f a)⁻¹ = (f a)⁻¹ * prodComm f L :=
      (prodComm_comm_elem fun b _ => inv_comm_of_comm (hcomm a b)).symm
    calc f a * prodComm f L * ((f a)⁻¹ * prodComm (fun i => (f i)⁻¹) L)
        = f a * (prodComm f L * (f a)⁻¹) * prodComm (fun i => (f i)⁻¹) L := by simp only [mul_assoc]
      _ = f a * ((f a)⁻¹ * prodComm f L) * prodComm (fun i => (f i)⁻¹) L := by rw [hc]
      _ = prodComm f L * prodComm (fun i => (f i)⁻¹) L := by simp
      _ = 1 := ih

/-- Any two block QFT unitaries (equal or distinct) commute. -/
theorem prodComm_blockQft_comm (n m : ℕ) (a b : ℕ) :
    blockQftUnitary n m a * blockQftUnitary n m b =
      blockQftUnitary n m b * blockQftUnitary n m a := by
  by_cases h : a = b
  · subst h; rfl
  · exact blockQftUnitary_comm h

/-- Any two inverse block QFT unitaries commute. -/
theorem prodComm_blockQftInv_comm (n m : ℕ) (a b : ℕ) :
    (blockQftUnitary n m a)⁻¹ * (blockQftUnitary n m b)⁻¹ =
      (blockQftUnitary n m b)⁻¹ * (blockQftUnitary n m a)⁻¹ := by
  have h1 := inv_comm_of_comm (prodComm_blockQft_comm n m a b)
  exact (inv_comm_of_comm h1.symm).symm

/-- Decomposition of a parallel layer of adjacent-pair QFTs into three commuting block layers. -/
theorem pairParallel_qft_matrix (n m : ℕ) (idxs : List ℕ)
    (hgap : idxs.Pairwise fun i j => i + 1 < j ∨ j + 1 < i) :
    (pairParallelCircuit n m idxs hgap
        (fun i => exactQftNN1DCircuit (adjPairSize n m i))).matrix =
      prodComm (blockQftUnitary n m) (idxs.map (· + 1)) *
        prodComm (blockPhaseUnitary n m) idxs *
        prodComm (blockQftUnitary n m) idxs := by
  rw [matrix_pairParallelCircuit]
  have hmap : (idxs.map fun i => place (adjPairEmb n m i)
        (exactQftNN1DCircuit (adjPairSize n m i)).matrix) =
      idxs.map fun i => blockQftUnitary n m (i + 1) * blockPhaseUnitary n m i *
        blockQftUnitary n m i := by
    refine List.map_congr_left fun i _ => ?_
    rw [matrix_exactQftNN1DCircuit, place_adjPair_qft_eq]
  rw [hmap]
  clear hmap
  induction idxs with
  | nil => simp [prodComm]
  | cons a L ih =>
    obtain ⟨haL, hL⟩ := List.pairwise_cons.mp hgap
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [ih hL, prodComm_cons, prodComm_cons, prodComm_cons]
    have hQa1_PL : blockQftUnitary n m (a + 1) * prodComm (blockPhaseUnitary n m) L =
        prodComm (blockPhaseUnitary n m) L * blockQftUnitary n m (a + 1) :=
      prodComm_comm_elem fun j hj =>
        blockQft_blockPhase_comm (by have := haL j hj; omega) (by have := haL j hj; omega)
    have hQa1_QL : blockQftUnitary n m (a + 1) * prodComm (blockQftUnitary n m) L =
        prodComm (blockQftUnitary n m) L * blockQftUnitary n m (a + 1) :=
      prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m _ _
    have hQa1_QL1 : blockQftUnitary n m (a + 1) * prodComm (blockQftUnitary n m) (L.map (· + 1)) =
        prodComm (blockQftUnitary n m) (L.map (· + 1)) * blockQftUnitary n m (a + 1) :=
      prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m _ _
    have hPa_QL : blockPhaseUnitary n m a * prodComm (blockQftUnitary n m) L =
        prodComm (blockQftUnitary n m) L * blockPhaseUnitary n m a :=
      prodComm_comm_elem fun j hj =>
        (blockQft_blockPhase_comm (by have := haL j hj; omega) (by have := haL j hj; omega)).symm
    have hPa_PL : blockPhaseUnitary n m a * prodComm (blockPhaseUnitary n m) L =
        prodComm (blockPhaseUnitary n m) L * blockPhaseUnitary n m a :=
      prodComm_comm_elem fun j _ => blockPhaseUnitary_comm n m a j
    calc prodComm (blockQftUnitary n m) (L.map (· + 1)) * prodComm (blockPhaseUnitary n m) L *
            prodComm (blockQftUnitary n m) L *
            (blockQftUnitary n m (a + 1) * blockPhaseUnitary n m a * blockQftUnitary n m a)
        = prodComm (blockQftUnitary n m) (L.map (· + 1)) * prodComm (blockPhaseUnitary n m) L *
            (prodComm (blockQftUnitary n m) L * blockQftUnitary n m (a + 1)) *
            blockPhaseUnitary n m a * blockQftUnitary n m a := by simp only [mul_assoc]
      _ = prodComm (blockQftUnitary n m) (L.map (· + 1)) *
            (prodComm (blockPhaseUnitary n m) L * blockQftUnitary n m (a + 1)) *
            (prodComm (blockQftUnitary n m) L * blockPhaseUnitary n m a) *
            blockQftUnitary n m a := by rw [← hQa1_QL]; simp only [mul_assoc]
      _ = (prodComm (blockQftUnitary n m) (L.map (· + 1)) * blockQftUnitary n m (a + 1)) *
            (prodComm (blockPhaseUnitary n m) L * blockPhaseUnitary n m a) *
            (prodComm (blockQftUnitary n m) L * blockQftUnitary n m a) := by
          rw [← hQa1_PL, ← hPa_QL]; simp only [mul_assoc]
      _ = blockQftUnitary n m (a + 1) * prodComm (blockQftUnitary n m) (L.map (· + 1)) *
            (blockPhaseUnitary n m a * prodComm (blockPhaseUnitary n m) L) *
            (blockQftUnitary n m a * prodComm (blockQftUnitary n m) L) := by
          rw [← hQa1_QL1, ← hPa_PL,
            ← prodComm_comm_elem (f := blockQftUnitary n m) (L := L)
              (fun j _ => prodComm_blockQft_comm n m a j)]

/-- Interior even block indices `1 ≤ j ≤ B - 2` with `j % 2 = 0`. -/
@[expose] def evenInteriorIdxs (B : ℕ) : List ℕ :=
  (interiorBlockIdxs B).filter fun i => i % 2 = 0

/-- Filter characterization of `evenInteriorIdxs`. -/
theorem evenInteriorIdxs_eq_filter (B : ℕ) :
    evenInteriorIdxs B = (interiorBlockIdxs B).filter fun i => i % 2 = 0 := by rfl

/-- Interior odd block indices `1 ≤ j ≤ B - 2` with `j % 2 = 1`. -/
@[expose] def oddInteriorIdxs (B : ℕ) : List ℕ :=
  (interiorBlockIdxs B).filter fun i => i % 2 = 1

/-- Explicit 6-layer normal form for Algorithm 1 (`optimisticQftCircuit`) when `B ≥ 2`. -/
theorem matrix_optimisticQftCircuit_eq (n m : ℕ) (hB : 2 ≤ numBlocks n m) :
    (optimisticQftCircuit n m).matrix =
      prodComm (blockQftUnitary n m) ((evenBlockIdxs (numBlocks n m)).filter (· ≠ 0)) *
        prodComm (blockPhaseUnitary n m) (oddPairIdxs (numBlocks n m)) *
        prodComm (blockQftUnitary n m) (oddBlockIdxs (numBlocks n m)) *
        prodComm (fun i => (blockQftUnitary n m i)⁻¹) (evenInteriorIdxs (numBlocks n m)) *
        prodComm (blockPhaseUnitary n m) (evenPairIdxs (numBlocks n m)) *
        prodComm (blockQftUnitary n m) (evenPairIdxs (numBlocks n m)) := by
  set B := numBlocks n m
  let Q := blockQftUnitary n m
  let Qinv : ℕ → Gate n := fun i => (blockQftUnitary n m i)⁻¹
  let P := blockPhaseUnitary n m
  -- Compute matrix of each of the 5 stages of `optimisticQftCircuit`.
  have hS1 : (oqftEvenQftStage n m).matrix = prodComm Q (evenBlockIdxs B) := by
    unfold oqftEvenQftStage
    rw [matrix_blockParallelCircuit]
    have hmap : ((evenBlockIdxs B).map fun i => place (blockSliceEmb n m i)
          (exactQftNN1DCircuit (blockSize n m i)).matrix) = (evenBlockIdxs B).map Q := by
      refine List.map_congr_left fun i _ => ?_
      rw [matrix_exactQftNN1DCircuit]; rfl
    rw [hmap, ← List.map_reverse]
    exact prodComm_reverse (prodComm_blockQft_comm n m) _
  have hS2 : (oqftEvenPhaseStage n m).matrix = prodComm P (evenPairIdxs B) := by
    unfold oqftEvenPhaseStage
    rw [matrix_pairParallelCircuit]
    have hmap : ((evenPairIdxs B).map fun i => place (adjPairEmb n m i)
          (adjPairPhaseCircuit n m i).matrix) =
        (evenPairIdxs B).map P := by
      refine List.map_congr_left fun i _ => ?_
      rw [matrix_adjPairPhaseCircuit]; rfl
    rw [hmap, ← List.map_reverse]
    exact prodComm_reverse (blockPhaseUnitary_comm n m) _
  have hS4 : (oqftOddPhaseStage n m).matrix = prodComm P (oddPairIdxs B) := by
    unfold oqftOddPhaseStage
    rw [matrix_pairParallelCircuit]
    have hmap : ((oddPairIdxs B).map fun i => place (adjPairEmb n m i)
          (adjPairPhaseCircuit n m i).matrix) =
        (oddPairIdxs B).map P := by
      refine List.map_congr_left fun i _ => ?_
      rw [matrix_adjPairPhaseCircuit]; rfl
    rw [hmap, ← List.map_reverse]
    exact prodComm_reverse (blockPhaseUnitary_comm n m) _
  have hS3 : (oqftOddQftEvenInvStage n m).matrix =
      prodComm Q (oddBlockIdxs B) * prodComm Qinv (evenBlockIdxs B) := by
    unfold oqftOddQftEvenInvStage
    rw [matrix_blockParallelCircuit]
    let f : ℕ → Gate n := fun i => if i % 2 = 1 then Q i else Qinv i
    have hmap : ((List.range B).map fun i => place (blockSliceEmb n m i)
          (if i % 2 = 1 then exactQftNN1DCircuit (blockSize n m i)
            else (exactQftNN1DCircuit (blockSize n m i)).inv).matrix) =
        (List.range B).map f := by
      refine List.map_congr_left fun i _ => ?_
      dsimp only [f]
      split_ifs with hi
      · rw [matrix_exactQftNN1DCircuit]; rfl
      · rw [LayeredCircuit.matrix_inv, matrix_exactQftNN1DCircuit, ← place_inv]; rfl
    have hf_comm : ∀ a b, f a * f b = f b * f a := fun a b => by
      dsimp only [f]
      split_ifs
      · exact prodComm_blockQft_comm n m a b
      · exact (inv_comm_of_comm (prodComm_blockQft_comm n m b a)).symm
      · exact inv_comm_of_comm (prodComm_blockQft_comm n m a b)
      · exact prodComm_blockQftInv_comm n m a b
    rw [hmap, ← List.map_reverse]
    change prodComm f (List.range B).reverse = _
    rw [prodComm_reverse hf_comm]
    have hperm : (List.range B).Perm (oddBlockIdxs B ++ evenBlockIdxs B) := by
      refine (List.perm_ext_iff_of_nodup List.nodup_range ?_).mpr fun x => ?_
      · refine List.nodup_append.mpr ⟨List.nodup_range.filter _, List.nodup_range.filter _, ?_⟩
        intro a ha b hb h; subst h
        simp only [oddBlockIdxs, evenBlockIdxs, List.mem_filter, decide_eq_true_eq] at ha hb
        omega
      · simp only [List.mem_append, oddBlockIdxs, evenBlockIdxs, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        omega
    rw [prodComm_perm hf_comm hperm, prodComm_append]
    congr 1
    · unfold prodComm; congr 1
      refine List.map_congr_left fun i hi => ?_
      simp only [oddBlockIdxs, List.mem_filter, decide_eq_true_eq] at hi
      simp [f, hi.2]
    · unfold prodComm; congr 1
      refine List.map_congr_left fun i hi => ?_
      simp only [evenBlockIdxs, List.mem_filter, decide_eq_true_eq] at hi
      simp [f, hi.2]
  -- Expand `optimisticQftCircuit.matrix` as `S5 * S4 * S3 * S2 * S1`.
  have hAlg1 : (optimisticQftCircuit n m).matrix =
      prodComm Q (evenBlockIdxs B) * prodComm P (oddPairIdxs B) *
        (prodComm Q (oddBlockIdxs B) * prodComm Qinv (evenBlockIdxs B)) *
        prodComm P (evenPairIdxs B) * prodComm Q (evenBlockIdxs B) := by
    unfold optimisticQftCircuit
    simp only [LayeredCircuit.matrix_concat, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_assoc, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hS1, hS2, hS3, hS4, mul_assoc]
  rw [hAlg1]
  -- Step A: cancel `Q 0` from Stage 5 against `Qinv 0` from Stage 3 across Stage 4 (`oddPairIdxs`).
  have hperm0 : (evenBlockIdxs B).Perm (0 :: (evenBlockIdxs B).filter (· ≠ 0)) := by
    refine (List.perm_ext_iff_of_nodup (evenBlockIdxs_nodup B) ?_).mpr fun x => ?_
    · refine List.nodup_cons.mpr ⟨?_, (evenBlockIdxs_nodup B).filter _⟩
      simp
    · simp only [evenBlockIdxs, List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq,
        ne_eq]
      omega
  have hQ0_Podd : Q 0 * prodComm P (oddPairIdxs B) = prodComm P (oddPairIdxs B) * Q 0 :=
    prodComm_comm_elem fun j hj => by
      simp only [oddPairIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      exact blockQft_blockPhase_comm (by omega) (by omega)
  have hQ0_Qodd : Q 0 * prodComm Q (oddBlockIdxs B) = prodComm Q (oddBlockIdxs B) * Q 0 :=
    prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m 0 j
  have hcancel0 :
      prodComm Q (evenBlockIdxs B) * prodComm P (oddPairIdxs B) *
          (prodComm Q (oddBlockIdxs B) * prodComm Qinv (evenBlockIdxs B)) =
        prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
          prodComm Q (oddBlockIdxs B) * prodComm Qinv ((evenBlockIdxs B).filter (· ≠ 0)) := by
    rw [prodComm_perm (prodComm_blockQft_comm n m) hperm0,
      prodComm_perm (prodComm_blockQftInv_comm n m) hperm0, prodComm_cons, prodComm_cons]
    have hcomm0 : Q 0 * prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) =
        prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * Q 0 :=
      prodComm_comm_elem fun j _ => prodComm_blockQft_comm n m 0 j
    calc Q 0 * prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
            (prodComm Q (oddBlockIdxs B) *
              (Qinv 0 * prodComm Qinv ((evenBlockIdxs B).filter (· ≠ 0))))
        = prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * (Q 0 * prodComm P (oddPairIdxs B)) *
            prodComm Q (oddBlockIdxs B) * Qinv 0 *
            prodComm Qinv ((evenBlockIdxs B).filter (· ≠ 0)) := by
          rw [hcomm0]; simp only [mul_assoc]
      _ = prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
            (Q 0 * prodComm Q (oddBlockIdxs B)) * Qinv 0 *
            prodComm Qinv ((evenBlockIdxs B).filter (· ≠ 0)) := by
          rw [hQ0_Podd]; simp only [mul_assoc]
      _ = prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
            prodComm Q (oddBlockIdxs B) * (Q 0 * Qinv 0) *
            prodComm Qinv ((evenBlockIdxs B).filter (· ≠ 0)) := by
          rw [hQ0_Qodd]; simp only [mul_assoc]
      _ = _ := by simp [Q, Qinv, mul_assoc]
  rw [hcancel0]
  -- Step B: if `B` is even, `(evenBlockIdxs B).filter (· ≠ 0) = evenInteriorIdxs B` and
  -- `evenBlockIdxs B = evenPairIdxs B`; if `B` is odd, cancel `Q (B - 1)` from Stage 1 against
  -- `Qinv (B - 1)` from Stage 3 across Stage 2 (`evenPairIdxs`)!
  by_cases hpar : B % 2 = 0
  · have hp1 : ((evenBlockIdxs B).filter (· ≠ 0)).Perm (evenInteriorIdxs B) := by
      refine (List.perm_ext_iff_of_nodup ((evenBlockIdxs_nodup B).filter _)
        ((interiorBlockIdxs_nodup B).filter _)).mpr fun x => ?_
      simp only [evenBlockIdxs, interiorBlockIdxs, List.mem_filter,
        List.mem_range, decide_eq_true_eq, ne_eq]
      omega
    have hp2 : (evenBlockIdxs B).Perm (evenPairIdxs B) := by
      refine (List.perm_ext_iff_of_nodup (evenBlockIdxs_nodup B)
        (List.nodup_range.filter _)).mpr fun x => ?_
      simp only [evenBlockIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    rw [prodComm_perm (prodComm_blockQftInv_comm n m) hp1,
      prodComm_perm (prodComm_blockQft_comm n m) hp2]
  · have hpermA : ((evenBlockIdxs B).filter (· ≠ 0)).Perm ((B - 1) :: evenInteriorIdxs B) := by
      refine (List.perm_ext_iff_of_nodup ((evenBlockIdxs_nodup B).filter _) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, (interiorBlockIdxs_nodup B).filter _⟩
        simp [evenInteriorIdxs, interiorBlockIdxs]
      · simp only [evenBlockIdxs, evenInteriorIdxs, interiorBlockIdxs, List.mem_cons,
          List.mem_filter, List.mem_range, decide_eq_true_eq, ne_eq]
        omega
    have hpermB : (evenBlockIdxs B).Perm ((B - 1) :: evenPairIdxs B) := by
      refine (List.perm_ext_iff_of_nodup (evenBlockIdxs_nodup B) ?_).mpr fun x => ?_
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_range.filter _⟩
        simp [evenPairIdxs]
      · simp only [evenBlockIdxs, evenPairIdxs, List.mem_cons, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        omega
    have hQB_Peven : prodComm P (evenPairIdxs B) * Q (B - 1) =
        Q (B - 1) * prodComm P (evenPairIdxs B) :=
      (prodComm_comm_elem fun j hj => by
        simp only [evenPairIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact blockQft_blockPhase_comm (by omega) (by omega)).symm
    have hQinv_comm : Qinv (B - 1) * prodComm Qinv (evenInteriorIdxs B) =
        prodComm Qinv (evenInteriorIdxs B) * Qinv (B - 1) :=
      prodComm_comm_elem fun j _ => prodComm_blockQftInv_comm n m (B - 1) j
    rw [prodComm_perm (prodComm_blockQftInv_comm n m) hpermA,
      prodComm_perm (prodComm_blockQft_comm n m) hpermB, prodComm_cons, prodComm_cons]
    calc prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
            prodComm Q (oddBlockIdxs B) * (Qinv (B - 1) * prodComm Qinv (evenInteriorIdxs B)) *
            prodComm P (evenPairIdxs B) * (Q (B - 1) * prodComm Q (evenPairIdxs B))
        = prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
            prodComm Q (oddBlockIdxs B) * prodComm Qinv (evenInteriorIdxs B) *
            (Qinv (B - 1) * (prodComm P (evenPairIdxs B) * Q (B - 1))) *
            prodComm Q (evenPairIdxs B) := by
          rw [hQinv_comm]; simp only [mul_assoc]
      _ = prodComm Q ((evenBlockIdxs B).filter (· ≠ 0)) * prodComm P (oddPairIdxs B) *
            prodComm Q (oddBlockIdxs B) * prodComm Qinv (evenInteriorIdxs B) *
            ((Qinv (B - 1) * Q (B - 1)) * prodComm P (evenPairIdxs B)) *
            prodComm Q (evenPairIdxs B) := by
          rw [hQB_Peven]; simp only [mul_assoc]
      _ = _ := by simp [P, Q, Qinv, mul_assoc]

/-- **Appendix A Equivalence (`app:oqft-qft-only`)**: For all `n` and `m ≥ 1`, Algorithm 2
(`optimisticQftNN1DCircuit`, with `QFT†` on interior blocks `1 ≤ i ≤ B - 2`) computes the exact
same unitary operator as Algorithm 1 (`optimisticQftCircuit`). -/
theorem matrix_optimisticQftNN1DCircuit_eq_alg1 {n m : ℕ} (hm : 1 ≤ m) :
    (optimisticQftNN1DCircuit n m).matrix = (optimisticQftCircuit n m).matrix := by
  set B := numBlocks n m
  by_cases hB : B ≤ 1
  · -- When `B ≤ 1`, `n ≤ m` so both circuits implement exact `qftBitRev n`!
    unfold optimisticQftNN1DCircuit
    rw [ite_eq_left hB, matrix_exactQftNN1DCircuit]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with hB0 | hB1
    · have hn0 : n = 0 := by
        by_contra hne
        have : 1 ≤ numBlocks n m := by
          rw [numBlocks_eq_div, Nat.le_div_iff_mul_le (by omega)]; omega
        omega
      subst hn0
      have hB0' : numBlocks 0 m = 0 := hB0
      apply Subtype.ext; ext y x
      have hy : y = x := funext fun i => i.elim0
      subst hy
      simp [optimisticQftCircuit, oqftEvenQftStage, oqftEvenPhaseStage, oqftOddQftEvenInvStage,
        oqftOddPhaseStage, blockParallelCircuit, pairParallelCircuit, evenBlockIdxs, evenPairIdxs,
        oddPairIdxs, hB0', LayeredCircuit.matrix_concat, LayeredCircuit.matrix_parallelList,
        qftBitRev_apply, bitsToNatBig_eq_sum, bitsToNatLittle_eq_sum]
    · have hnm := le_of_numBlocks_le_one hm hB
      have hsz0 : blockSize n m 0 = n := by
        rw [blockSize_eq_sub]; simp [min_eq_right hnm]
      have hQ0 : blockQftUnitary n m 0 = qftBitRev n := by
        apply Subtype.ext; ext y x
        have he : ∀ i : Fin (blockSize n m 0), (blockSliceEmb n m 0 i : ℕ) = i.val := fun i => by
          simp [blockSliceEmb_val, blockOffset_eq_min]
        rw [blockQftUnitary_eq_place, place_apply, ite_eq_left]
        · rw [qftBitRev_apply, qftBitRev_apply]
          have hbig : bitsToNatBig (x ∘ blockSliceEmb n m 0) = bitsToNatBig x := by
            rw [bitsToNatBig_eq_sum, bitsToNatBig_eq_sum]
            refine Finset.sum_bij (fun i _ => blockSliceEmb n m 0 i)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (blockSliceEmb n m 0).injective h)
              (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [he])⟩)
              (fun i _ => by simp only [Function.comp_apply, he, hsz0])
          have hlit : bitsToNatLittle (y ∘ blockSliceEmb n m 0) = bitsToNatLittle y := by
            rw [bitsToNatLittle_eq_sum, bitsToNatLittle_eq_sum]
            refine Finset.sum_bij (fun i _ => blockSliceEmb n m 0 i)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (blockSliceEmb n m 0).injective h)
              (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [he])⟩)
              (fun i _ => by simp only [Function.comp_apply, he])
          rw [hbig, hlit, hsz0]
        · intro j hj
          exfalso
          exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by simp [he])⟩
      have hB1' : numBlocks n m = 1 := hB1
      have hev : evenBlockIdxs (numBlocks n m) = [0] := by simp [evenBlockIdxs, hB1']
      have hep : evenPairIdxs (numBlocks n m) = [] := by simp [evenPairIdxs, hB1']
      have hop : oddPairIdxs (numBlocks n m) = [] := by simp [oddPairIdxs, hB1']
      have hrg : List.range (numBlocks n m) = [0] := by simp [hB1']
      unfold optimisticQftCircuit oqftEvenQftStage oqftEvenPhaseStage oqftOddQftEvenInvStage
        oqftOddPhaseStage
      simp only [LayeredCircuit.matrix_concat, matrix_blockParallelCircuit,
        matrix_pairParallelCircuit, hev, hep, hop, hrg, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, Nat.zero_mod, zero_ne_one, ↓reduceIte,
        LayeredCircuit.matrix_inv, matrix_exactQftNN1DCircuit, ← place_inv]
      change qftBitRev n = blockQftUnitary n m 0 * (blockQftUnitary n m 0)⁻¹ * blockQftUnitary n m 0
      rw [mul_inv_cancel, one_mul, hQ0]
  · -- Main case `B ≥ 2`: reduce both Algorithm 2 and Algorithm 1 to the same 6-layer normal form!
    have hB2 : 2 ≤ B := by omega
    rw [matrix_optimisticQftCircuit_eq n m hB2]
    unfold optimisticQftNN1DCircuit
    rw [ite_eq_right hB]
    simp only [LayeredCircuit.matrix_concat, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_assoc, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    rw [pairParallel_qft_matrix, pairParallel_qft_matrix, matrix_blockParallelCircuit]
    have hmid : ((interiorBlockIdxs B).map fun i => place (blockSliceEmb n m i)
          ((exactQftNN1DCircuit (blockSize n m i)).inv).matrix).reverse.prod =
        prodComm (fun i => (blockQftUnitary n m i)⁻¹) (interiorBlockIdxs B) := by
      have hmap : ((interiorBlockIdxs B).map fun i => place (blockSliceEmb n m i)
            ((exactQftNN1DCircuit (blockSize n m i)).inv).matrix) =
          (interiorBlockIdxs B).map (fun i => (blockQftUnitary n m i)⁻¹) := by
        refine List.map_congr_left fun i _ => ?_
        rw [LayeredCircuit.matrix_inv, matrix_exactQftNN1DCircuit, ← place_inv]; rfl
      rw [hmap, ← List.map_reverse]
      exact prodComm_reverse (prodComm_blockQftInv_comm n m) _
    rw [hmid]
    have hp_odd_succ : ((oddPairIdxs B).map (· + 1)).Perm ((evenBlockIdxs B).filter (· ≠ 0)) := by
      have hnd1 : ((oddPairIdxs B).map (· + 1)).Nodup :=
        (List.nodup_range.filter _).map fun _ _ h => Nat.succ.inj h
      refine (List.perm_ext_iff_of_nodup hnd1 ((evenBlockIdxs_nodup B).filter _)).mpr fun x => ?_
      simp only [oddPairIdxs, evenBlockIdxs, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, ne_eq]
      constructor
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; omega
      · rintro ⟨⟨hx1, hx2⟩, hx0⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    have hp_even_succ : ((evenPairIdxs B).map (· + 1)).Perm (oddBlockIdxs B) := by
      have hnd1 : ((evenPairIdxs B).map (· + 1)).Nodup :=
        (List.nodup_range.filter _).map fun _ _ h => Nat.succ.inj h
      refine (List.perm_ext_iff_of_nodup hnd1 (List.nodup_range.filter _)).mpr fun x => ?_
      simp only [evenPairIdxs, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      constructor
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; omega
      · rintro ⟨hx1, hx2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    have hp_odd_pair : (oddPairIdxs B).Perm (oddInteriorIdxs B) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
        ((interiorBlockIdxs_nodup B).filter _)).mpr fun x => ?_
      simp only [interiorBlockIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    have hp_int : (interiorBlockIdxs B).Perm (oddInteriorIdxs B ++ evenInteriorIdxs B) := by
      refine (List.perm_ext_iff_of_nodup (interiorBlockIdxs_nodup B) ?_).mpr fun x => ?_
      · refine List.nodup_append.mpr
          ⟨(interiorBlockIdxs_nodup B).filter _, (interiorBlockIdxs_nodup B).filter _, ?_⟩
        intro a ha b hb h; subst h
        simp only [oddInteriorIdxs, evenInteriorIdxs, List.mem_filter, decide_eq_true_eq] at ha hb
        omega
      · simp only [oddInteriorIdxs, evenInteriorIdxs, interiorBlockIdxs, List.mem_append,
          List.mem_filter, List.mem_range, decide_eq_true_eq]
        omega
    rw [prodComm_perm (prodComm_blockQft_comm n m) hp_odd_succ,
      prodComm_perm (prodComm_blockQft_comm n m) hp_even_succ,
      prodComm_perm (prodComm_blockQft_comm n m) hp_odd_pair,
      prodComm_perm (prodComm_blockQftInv_comm n m) hp_int, prodComm_append]
    have hgrp : ∀ {G : Type} [Group G] (a1 a2 a3 a4 a5 a6 a7 a8 : G),
        a3 * a4 = 1 → a5 * a6 = a6 * a5 →
        (a1 * a2 * a3) * ((a4 * a5) * (a6 * a7 * a8)) = a1 * a2 * a6 * a5 * a7 * a8 := by
      intro G _ a1 a2 a3 a4 a5 a6 a7 a8 h1 h2
      calc (a1 * a2 * a3) * ((a4 * a5) * (a6 * a7 * a8))
          = a1 * a2 * (a3 * a4) * (a5 * a6) * a7 * a8 := by simp only [mul_assoc]
        _ = a1 * a2 * a6 * a5 * a7 * a8 := by rw [h1, mul_one, h2]; simp only [mul_assoc]
    have hcomm_mid :
        prodComm (fun i => (blockQftUnitary n m i)⁻¹) (evenInteriorIdxs B) *
          prodComm (blockQftUnitary n m) (oddBlockIdxs B) =
        prodComm (blockQftUnitary n m) (oddBlockIdxs B) *
          prodComm (fun i => (blockQftUnitary n m i)⁻¹) (evenInteriorIdxs B) :=
      prodComm_comm fun a _ b _ => inv_comm_of_comm (prodComm_blockQft_comm n m a b)
    exact hgrp _ _ _ _ _ _ _ _ (prodComm_mul_inv (prodComm_blockQft_comm n m) _) hcomm_mid


end AppendixAEquivalence

end Papers.arxiv_2505_00701
