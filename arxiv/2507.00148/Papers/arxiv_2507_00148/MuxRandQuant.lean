module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.QueryModels
public import Papers.arxiv_2507_00148.MuxDepth
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized and Quantum `u`-Query Complexity of `MUX_n` (Lemma 4.6)

This module formalizes Lemma 4.6 (`lemm:muxRandQuant`) of *Sensitivity and Query Complexity under
Uncertainty* (`arXiv:2507.00148`): `R_u(MUX_n) = Θ(2^n)` and `Q_u(MUX_n) = Θ(2^{n/2})`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset Convexity
open scoped NNReal

/-! ## Section 4.2 (cont.): Lemma 4.6 (`lemm:muxRandQuant`) — `R_u(MUX_n)` and `Q_u(MUX_n)` -/

/-- `s_u(MUX_n) ≥ 2^n` (text preceding Theorem 4.5, L589): at all-`u` selectors and all-`1` data,
flipping any data bit to `0` flips `MUX̃_n` from `1` to `u`. -/
theorem muxFun_uSensitivity_ge (n : ℕ) : 2 ^ n ≤ uSensitivity (muxFun n) := by
  let x := mkMuxV (fun _ : Fin n => Cslib.Logic.Kleene.Value.unknown) (fun _ => .true)
  have hfx : hazardFreeExt (muxFun n) x = .true := by
    rw [hazardFreeExt_muxFun_eq]
    have hnot0 : ¬ ∀ s ∈ resolutions (fun _ : Fin n => Cslib.Logic.Kleene.Value.unknown),
        (Cslib.Logic.Kleene.Value.true : K3) = .false := by
      obtain ⟨s0, hs0⟩ := resolutions_nonempty (fun _ : Fin n => Cslib.Logic.Kleene.Value.unknown)
      intro h; have := h s0 hs0; cases this
    simp only [hnot0, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd (fun _ _ => trivial) h
  have hsub : (Finset.univ : Finset (Cslib.BitString n)).image
        (fun s => muxIdxEquiv n (Sum.inr s)) ⊆ uSensitiveCoords (muxFun n) x := by
    intro j hj
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .false, ?_⟩
    rw [hfx]
    have hupd : Function.update x (muxIdxEquiv n (Sum.inr s)) .false =
        mkMuxV (fun _ => .unknown) (fun r => if r = s then .false else .true) := by
      funext k
      by_cases hk : k = muxIdxEquiv n (Sum.inr s)
      · subst hk; simp [mkMuxV_apply]
      · simp only [Function.update_of_ne hk, x, mkMuxV_apply]
        cases hsym : (muxIdxEquiv n).symm k with
        | inl i => rfl
        | inr r =>
          have hrs : r ≠ s :=
            fun h => hk (by rw [← Equiv.apply_symm_apply (muxIdxEquiv n) k, hsym, h])
          simp [hrs]
    rw [hupd, hazardFreeExt_muxFun_eq]
    have hnot1 : ¬ ∀ r ∈ resolutions (fun _ : Fin n => Cslib.Logic.Kleene.Value.unknown),
        (if r = s then Cslib.Logic.Kleene.Value.false else Cslib.Logic.Kleene.Value.true) =
          .true := fun h => by
      have hs_res : s ∈ resolutions (fun _ : Fin n => Cslib.Logic.Kleene.Value.unknown) :=
        mem_resolutions_iff.mpr fun _ b hb =>
          absurd hb (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
      have := h s hs_res; simp at this
    simp only [hnot1, ↓reduceIte]; split_ifs <;> decide
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj ((muxIdxEquiv n).injective h)),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard.trans (Finset.le_sup (f := uSensitivityAt (muxFun n)) (Finset.mem_univ x))

/-- 4-stage unknown-count Grover `OR_N` search (`twice` applied to `orSearch`),
achieving error `≤ (9/16)^4 < 1/6` in `4 * orRange N = 16 * (Nat.sqrt N + 1)` queries. -/
private noncomputable def orSearch4 (N : ℕ) :=
  Cslib.Quantum.twice (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) (Cslib.Quantum.orSearch N)

private noncomputable def orSearch4Init (N : ℕ) :=
  Cslib.Quantum.twiceInit (Cslib.Quantum.orSearchInit N)

private noncomputable def orAccept4 (N : ℕ) := by
  classical
  exact Finset.univ.filter fun p : Fin N × Bool ×
      ((Unit × Fin (Cslib.Quantum.orRange N)) ×
        Cslib.Quantum.QueryBasis N (Unit × Fin (Cslib.Quantum.orRange N))) ×
      Cslib.Quantum.QueryBasis N
        ((Unit × Fin (Cslib.Quantum.orRange N)) ×
          Cslib.Quantum.QueryBasis N (Unit × Fin (Cslib.Quantum.orRange N))) =>
    (p.1, p.2.1, p.2.2.1) ∈ Cslib.Quantum.orAccept N ∨
      Cslib.Quantum.QueryBasis.equiv p.2.2.2 ∈ Cslib.Quantum.orAccept N

private theorem orSearch4_spec {N : ℕ} (hN : 0 < N) :
    ‖orSearch4Init N‖ = 1 ∧
      ∀ x : Fin N → Bool,
        (5 / 6 : ℝ) ≤ Cslib.Quantum.measureProb
          (Cslib.Quantum.run (orSearch4 N) (orSearch4Init N) x (4 * Cslib.Quantum.orRange N))
          (by
            classical
            exact Finset.univ.filter fun q =>
              decide (q ∈ orAccept4 N) = decide (∃ i, x i = true)) := by
  classical
  have hnorm : ‖orSearch4Init N‖ = 1 :=
    Cslib.Quantum.norm_twiceInit (Cslib.Quantum.norm_orSearchInit hN)
  refine ⟨hnorm, fun x => ?_⟩
  have h4 : 4 * Cslib.Quantum.orRange N =
      (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) +
        (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) := by ring
  rw [h4]
  have hprob := Cslib.Quantum.measureProb_run_twice (T :=
    Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)
    (U := Cslib.Quantum.orSearch N)
      (Cslib.Quantum.norm_orSearchInit hN) x (Cslib.Quantum.orAccept N)
  have hacc : Cslib.Quantum.measureProb
        (Cslib.Quantum.run (orSearch4 N) (orSearch4Init N) x
          ((Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) +
            (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)))
        (orAccept4 N) =
      1 - (1 - Cslib.Quantum.measureProb
        (Cslib.Quantum.run (Cslib.Quantum.orSearch N) (Cslib.Quantum.orSearchInit N) x
          (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N))
        (Cslib.Quantum.orAccept N)) ^ 2 := by
    rw [orSearch4, orSearch4Init, ← hprob]
    refine congrArg _ (Finset.ext fun ⟨i, b, w, q⟩ => by
      simp only [orAccept4, Finset.mem_filter, Finset.mem_univ, true_and])
  by_cases hx : ∃ i, x i = true
  · have hfilt : (Finset.univ.filter fun q => decide (q ∈ orAccept4 N) = decide (∃ i, x i = true)) =
        orAccept4 N := by ext q; simp [hx]
    rw [hfilt, hacc]
    have h2 := Cslib.Quantum.abs_measureProb_run_orSearch_sub_le hN x
    rw [Cslib.threshold_one_right,
      show decide (∃ i, x i = true) = true from decide_eq_true hx,
      Cslib.BitString.bitVal_true] at h2
    -- Even better: `orSearch` has `1 - (1 - a)^2` with `a ≥ 7/16`, so `1 - prob ≤ (9/16)^2`,
    -- hence `(1 - prob)^2 ≤ (9/16)^4 < 1/6`!
    -- Wait: from `|p - 1| ≤ 1/3` we only get `p ≥ 2/3` (`1 - p ≤ 1/3`, `(1-p)^2 ≤ 1/9 ≤ 1/6`!)!
    -- OH!! `(1/3)^2 = 1/9 ≤ 1/6`, so `1 - (1 - p)^2 ≥ 8/9 ≥ 5/6` DIRECTLY FROM
    -- `abs_measureProb_run_orSearch_sub_le`!
    have hge : 2 / 3 ≤ Cslib.Quantum.measureProb
        (Cslib.Quantum.run (Cslib.Quantum.orSearch N) (Cslib.Quantum.orSearchInit N) x
          (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)) (Cslib.Quantum.orAccept N) := by
      linarith [(abs_le.mp h2).1]
    have hle1 : Cslib.Quantum.measureProb
        (Cslib.Quantum.run (Cslib.Quantum.orSearch N) (Cslib.Quantum.orSearchInit N) x
          (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)) (Cslib.Quantum.orAccept N) ≤ 1 := by
      have hu := Cslib.Quantum.measureProb_le_measureProb_univ
        (Cslib.Quantum.run (Cslib.Quantum.orSearch N) (Cslib.Quantum.orSearchInit N) x
          (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)) (Cslib.Quantum.orAccept N)
      rwa [Cslib.Quantum.measureProb_univ, Cslib.Quantum.norm_run,
        Cslib.Quantum.norm_orSearchInit hN, one_pow] at hu
    have hsq : (1 - Cslib.Quantum.measureProb
        (Cslib.Quantum.run (Cslib.Quantum.orSearch N) (Cslib.Quantum.orSearchInit N) x
          (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)) (Cslib.Quantum.orAccept N)) ^ 2 ≤
        (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · -- `x` is all-zero: `orSearch` accepts with prob `0`, so `orSearch4` rejects with prob `1`.
    have hfilt : (Finset.univ.filter fun q =>
          decide (q ∈ orAccept4 N) = decide (∃ i, x i = true)) =
        Finset.univ.filter fun q => q ∉ orAccept4 N := by ext q; simp [hx]
    have h0 : Cslib.Quantum.measureProb
        (Cslib.Quantum.run (Cslib.Quantum.orSearch N) (Cslib.Quantum.orSearchInit N) x
          (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)) (Cslib.Quantum.orAccept N) = 0 := by
      rw [Cslib.Quantum.measureProb_run_orSearch hN]
      have ha0 : ∑ j ∈ Finset.range (Cslib.Quantum.orRange N),
          Real.sin ((2 * j + 1) * Cslib.Quantum.searchAngle N (Cslib.BitString.weight x)) ^ 2 =
            0 := by
        have hw : Cslib.BitString.weight x = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => fun h => hx ⟨i, h⟩)
        simp [hw, Cslib.Quantum.searchAngle_zero]
      simp [ha0]
    rw [h0] at hacc
    have hacc0 : Cslib.Quantum.measureProb
        (Cslib.Quantum.run (orSearch4 N) (orSearch4Init N) x
          ((Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) +
            (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N))) (orAccept4 N) = 0 := by
      linarith
    have hcompl : Cslib.Quantum.measureProb
          (Cslib.Quantum.run (orSearch4 N) (orSearch4Init N) x
            ((Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) +
              (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N))) (orAccept4 N) +
        Cslib.Quantum.measureProb
          (Cslib.Quantum.run (orSearch4 N) (orSearch4Init N) x
            ((Cslib.Quantum.orRange N + Cslib.Quantum.orRange N) +
              (Cslib.Quantum.orRange N + Cslib.Quantum.orRange N)))
          (Finset.univ.filter fun q => q ∉ orAccept4 N) = 1 := by
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, ← Finset.sum_union
        (Finset.disjoint_right.mpr fun q hq => (Finset.mem_filter.mp hq).2)]
      have hu : orAccept4 N ∪ (Finset.univ.filter fun q => q ∉ orAccept4 N) = Finset.univ := by
        ext q; simp [em]
      rw [hu, ← Cslib.Quantum.measureProb, Cslib.Quantum.measureProb_univ,
        Cslib.Quantum.norm_run, hnorm, one_pow]
    rw [hfilt]; linarith

private theorem muxRand_upper (n : ℕ) : uRandomizedComplexity (muxFun n) ≤ 2 ^ n + n := by
  obtain ⟨t, ht, htd⟩ := TernaryTree.exists_computes_depth_eq_uDepth (muxFun n)
  have hcomp : ∀ x, (StdSimplex.single t : RandomizedUTree (Fin (n + 2 ^ n)) K3).errorProb
      (fun s => s.eval x = hazardFreeExt (muxFun n) x) ≤ (1 / 3 : ℝ≥0) := fun x => by
    rw [StdSimplex.errorProb_eq_sum]
    have h0 : (StdSimplex.single t : RandomizedUTree (Fin (n + 2 ^ n)) K3).weights.sum
        (fun s w => w * if s.eval x = hazardFreeExt (muxFun n) x then (0 : ℝ) else 1) = 0 := by
      rw [StdSimplex.single, Finsupp.sum_single_index (by simp)]
      simp [ht x]
    rw [h0]
    norm_num
  have hle := (ternaryTreeRandomizedCost (Fin (n + 2 ^ n)) K3).simplexComplexity_le_maxCost
    (ε := 1 / 3) (R := fun x z => z = hazardFreeExt (muxFun n) x) hcomp
  rw [StdSimplex.maxCost_single] at hle
  change uRandomizedComplexity (muxFun n) ≤ t.depth at hle
  rw [htd, thm_muxdepth] at hle
  exact hle

private noncomputable def muxEM (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans
    (finCongr (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))

private noncomputable def muxEmbData (n : ℕ) : Fin (2 ^ n) ↪ Fin (n + 2 ^ n) :=
  ⟨fun m => muxIdxEquiv n (Sum.inr ((muxEM n).symm m)),
    fun _ _ h => (muxEM n).symm.injective (Sum.inr.inj ((muxIdxEquiv n).injective h))⟩

private noncomputable def muxEmbDataState (n : ℕ) {W : Type} [Fintype W] :
    Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (n + 2 ^ n) W where
  toFun ψ := WithLp.toLp 2 fun (k, c, w) =>
    match (muxIdxEquiv n).symm k with
    | Sum.inl _ => 0
    | Sum.inr s => ψ.ofLp (muxEM n s, c, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨k, c, w⟩
    simp only [WithLp.ofLp_add, Pi.add_apply]
    cases (muxIdxEquiv n).symm k <;> simp
  map_smul' r ψ := by
    ext ⟨k, c, w⟩
    simp only [WithLp.ofLp_smul, Pi.smul_apply]
    cases (muxIdxEquiv n).symm k <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (k, c, w) =>
        match (muxIdxEquiv n).symm k with
        | Sum.inl _ => 0
        | Sum.inr s => ψ.ofLp (muxEM n s, c, w) :
        Cslib.Quantum.State (n + 2 ^ n) W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Fintype.sum_equiv (muxIdxEquiv n) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, norm_zero, zero_pow two_ne_zero,
        Finset.sum_const_zero, zero_add]
      exact Fintype.sum_equiv (muxEM n) _ _ (fun _ => rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma muxEmbDataState_apply (n : ℕ) {W : Type} [Fintype W]
    (ψ : Cslib.Quantum.State (2 ^ n) W) (k : Fin (n + 2 ^ n)) (c : Bool) (w : W) :
    (muxEmbDataState n ψ).ofLp (k, c, w) =
      match (muxIdxEquiv n).symm k with
      | Sum.inl _ => 0
      | Sum.inr s => ψ.ofLp (muxEM n s, c, w) := rfl

private noncomputable def muxLiftDataIso (n : ℕ) {W : Type} [Fintype W]
    (U : Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W) :
    Cslib.Quantum.State (n + 2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (n + 2 ^ n) W where
  toFun ψ := WithLp.toLp 2 fun (k, c, w) =>
    match (muxIdxEquiv n).symm k with
    | Sum.inl _ => ψ.ofLp (k, c, w)
    | Sum.inr s =>
      (U (WithLp.toLp 2 fun (m, c', w') =>
        ψ.ofLp (muxEmbData n m, c', w'))).ofLp (muxEM n s, c, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨k, c, w⟩
    simp only [WithLp.ofLp_add, Pi.add_apply]
    cases (muxIdxEquiv n).symm k with
    | inl _ => rfl
    | inr s =>
      have ha : (WithLp.toLp 2 fun (m, c', w') =>
          ψ₁.ofLp (muxEmbData n m, c', w') + ψ₂.ofLp (muxEmbData n m, c', w') :
          Cslib.Quantum.State (2 ^ n) W) =
          (WithLp.toLp 2 fun (m, c', w') => ψ₁.ofLp (muxEmbData n m, c', w')) +
            (WithLp.toLp 2 fun (m, c', w') => ψ₂.ofLp (muxEmbData n m, c', w')) := by
        ext ⟨_, _, _⟩; rfl
      rw [ha, map_add]; rfl
  map_smul' r ψ := by
    ext ⟨k, c, w⟩
    simp only [WithLp.ofLp_smul, Pi.smul_apply]
    cases (muxIdxEquiv n).symm k with
    | inl _ => rfl
    | inr s =>
      have hs : (WithLp.toLp 2 fun (m, c', w') =>
          r • ψ.ofLp (muxEmbData n m, c', w') :
          Cslib.Quantum.State (2 ^ n) W) =
          r • (WithLp.toLp 2 fun (m, c', w') => ψ.ofLp (muxEmbData n m, c', w')) := by
        ext ⟨_, _, _⟩; rfl
      rw [hs, map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (k, c, w) =>
        match (muxIdxEquiv n).symm k with
        | Sum.inl _ => ψ.ofLp (k, c, w)
        | Sum.inr s =>
          (U (WithLp.toLp 2 fun (m, c', w') =>
            ψ.ofLp (muxEmbData n m, c', w'))).ofLp (muxEM n s, c, w) :
        Cslib.Quantum.State (n + 2 ^ n) W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      let ψM : Cslib.Quantum.State (2 ^ n) W := WithLp.toLp 2 fun (m, c', w') =>
        ψ.ofLp (muxEmbData n m, c', w')
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Fintype.sum_equiv (muxIdxEquiv n) _ _ (fun _ => rfl),
        ← Fintype.sum_equiv (muxIdxEquiv n) _ _ (fun _ => rfl),
        Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply]
      congr 1
      have hU := U.norm_map ψM
      have hUsq : ‖U ψM‖ ^ 2 = ‖ψM‖ ^ 2 := by rw [hU]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type] at hUsq
      rw [Fintype.sum_equiv (muxEM n)
        (fun s => ∑ p : Bool × W, ‖(U ψM).ofLp (muxEM n s, p.1, p.2)‖ ^ 2)
        (fun m => ∑ p : Bool × W, ‖(U ψM).ofLp (m, p.1, p.2)‖ ^ 2) (fun _ => rfl), hUsq]
      exact Fintype.sum_equiv (muxEM n).symm
        (fun m => ∑ p : Bool × W, ‖ψM.ofLp (m, p.1, p.2)‖ ^ 2)
        (fun s => ∑ p : Bool × W, ‖ψ.ofLp (muxIdxEquiv n (Sum.inr s), p.1, p.2)‖ ^ 2)
        (fun _ => rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma muxLiftDataIso_apply (n : ℕ) {W : Type} [Fintype W]
    (U : Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W)
    (ψ : Cslib.Quantum.State (n + 2 ^ n) W) (k : Fin (n + 2 ^ n)) (c : Bool) (w : W) :
    (muxLiftDataIso n U ψ).ofLp (k, c, w) =
      match (muxIdxEquiv n).symm k with
      | Sum.inl _ => ψ.ofLp (k, c, w)
      | Sum.inr s =>
        (U (WithLp.toLp 2 fun (m, c', w') =>
          ψ.ofLp (muxEmbData n m, c', w'))).ofLp (muxEM n s, c, w) := rfl

private theorem muxRunEmb (n : ℕ) {W : Type} [Fintype W]
    (U : ℕ → Cslib.Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ n) W)
    (ψ₀ : Cslib.Quantum.State (2 ^ n) W) (y : Fin (2 ^ n) → Bool) (t : ℕ) :
    Cslib.Quantum.run (fun s => muxLiftDataIso n (U s)) (muxEmbDataState n ψ₀)
        (fun k => match (muxIdxEquiv n).symm k with
          | Sum.inl _ => false | Sum.inr s => y (muxEM n s)) t =
      muxEmbDataState n (Cslib.Quantum.run U ψ₀ y t) := by
  induction t with
  | zero =>
    simp only [Cslib.Quantum.run]
    ext ⟨k, c, w⟩
    rw [muxLiftDataIso_apply]
    cases h : (muxIdxEquiv n).symm k with
    | inl _ => simp [muxEmbDataState_apply, h]
    | inr s =>
      conv_rhs => rw [muxEmbDataState_apply, h]
      dsimp only
      refine congrArg (fun (φ : Cslib.Quantum.State (2 ^ n) W) => φ.ofLp (muxEM n s, c, w))
        (congrArg (U 0) ?_)
      ext ⟨m, c', w'⟩
      rw [muxEmbDataState_apply]
      change (match (muxIdxEquiv n).symm (muxIdxEquiv n (Sum.inr ((muxEM n).symm m))) with
        | Sum.inl _ => 0 | Sum.inr s => ψ₀.ofLp (muxEM n s, c', w')) = ψ₀.ofLp (m, c', w')
      simp
  | succ t ih =>
    rw [Cslib.Quantum.run, Cslib.Quantum.run, ih]
    have hph : Cslib.Quantum.phaseOracle (fun k => match (muxIdxEquiv n).symm k with
          | Sum.inl _ => false | Sum.inr s => y (muxEM n s))
        (muxEmbDataState n (Cslib.Quantum.run U ψ₀ y t)) =
        muxEmbDataState n (Cslib.Quantum.phaseOracle y (Cslib.Quantum.run U ψ₀ y t)) := by
      ext ⟨k, c, w⟩
      cases h : (muxIdxEquiv n).symm k with
      | inl _ => simp [muxEmbDataState_apply, h]
      | inr s => simp [muxEmbDataState_apply, h]
    rw [hph]
    ext ⟨k, c, w⟩
    rw [muxLiftDataIso_apply]
    cases h : (muxIdxEquiv n).symm k with
    | inl _ => simp [muxEmbDataState_apply, h]
    | inr s =>
      conv_rhs => rw [muxEmbDataState_apply, h]
      dsimp only
      refine congrArg (fun (φ : Cslib.Quantum.State (2 ^ n) W) => φ.ofLp (muxEM n s, c, w))
        (congrArg (U (t + 1)) ?_)
      ext ⟨m, c', w'⟩
      rw [muxEmbDataState_apply]
      change (match (muxIdxEquiv n).symm (muxIdxEquiv n (Sum.inr ((muxEM n).symm m))) with
        | Sum.inl _ => 0
        | Sum.inr s =>
          (Cslib.Quantum.phaseOracle y (Cslib.Quantum.run U ψ₀ y t)).ofLp (muxEM n s, c', w')) =
        (Cslib.Quantum.phaseOracle y (Cslib.Quantum.run U ψ₀ y t)).ofLp (m, c', w')
      simp

private noncomputable def muxLiftBoth (n : ℕ) {Wpair : Type} [Fintype Wpair]
    (F : ℕ → (Fin n → ZMod 3) →
      Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3) Wpair →ₗᵢ[ℂ]
        Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3) Wpair) (r : ℕ) :
    Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3)
        (Wpair × (Fin n → ZMod 3) × (Fin (n + 2 ^ n) × ZMod 3)) →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3)
        (Wpair × (Fin n → ZMod 3) × (Fin (n + 2 ^ n) × ZMod 3)) where
  toFun ψ := WithLp.toLp 2 fun (i, v, wp, α, is, vs) =>
    (F r α (WithLp.toLp 2 fun (i', v', wp') => ψ.ofLp (i', v', wp', α, is, vs))).ofLp (i, v, wp)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, wp, α, is, vs⟩
    simp only [WithLp.ofLp_add, Pi.add_apply]
    have ha : (WithLp.toLp 2 fun (i', v', wp') =>
        ψ₁.ofLp (i', v', wp', α, is, vs) + ψ₂.ofLp (i', v', wp', α, is, vs) :
        Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3) Wpair) =
        (WithLp.toLp 2 fun (i', v', wp') => ψ₁.ofLp (i', v', wp', α, is, vs)) +
          (WithLp.toLp 2 fun (i', v', wp') => ψ₂.ofLp (i', v', wp', α, is, vs)) := by
      ext ⟨_, _, _⟩; rfl
    rw [ha, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨i, v, wp, α, is, vs⟩
    simp only [WithLp.ofLp_smul, Pi.smul_apply]
    have hs : (WithLp.toLp 2 fun (i', v', wp') =>
        c • ψ.ofLp (i', v', wp', α, is, vs) :
        Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3) Wpair) =
        c • (WithLp.toLp 2 fun (i', v', wp') => ψ.ofLp (i', v', wp', α, is, vs)) := by
      ext ⟨_, _, _⟩; rfl
    rw [hs, map_smul]; rfl
  norm_map' ψ := by
    let N := n + 2 ^ n
    let Wu := Wpair × (Fin n → ZMod 3) × (Fin N × ZMod 3)
    have hsq : ‖(WithLp.toLp 2 fun (i, v, wp, α, is, vs) =>
        (F r α (WithLp.toLp 2 fun (i', v', wp') =>
          ψ.ofLp (i', v', wp', α, is, vs))).ofLp (i, v, wp) :
        Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wu)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      let e : (Fin N × ZMod 3 × Wu) ≃
          ((Fin n → ZMod 3) × (Fin N × ZMod 3)) × (Fin N × ZMod 3 × Wpair) :=
        { toFun := fun (i, v, wp, α, is, vs) => ((α, is, vs), (i, v, wp))
          invFun := fun ((α, is, vs), (i, v, wp)) => (i, v, wp, α, is, vs)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let f1 : (Fin N × ZMod 3 × Wu) → ℝ := fun (i, v, wp, α, is, vs) =>
        ‖(F r α (WithLp.toLp 2 fun (i', v', wp') =>
          ψ.ofLp (i', v', wp', α, is, vs))).ofLp (i, v, wp)‖ ^ 2
      let g1 : ((Fin n → ZMod 3) × (Fin N × ZMod 3)) × (Fin N × ZMod 3 × Wpair) → ℝ :=
        fun ((α, is, vs), (i, v, wp)) =>
          ‖(F r α (WithLp.toLp 2 fun (i', v', wp') =>
            ψ.ofLp (i', v', wp', α, is, vs))).ofLp (i, v, wp)‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ p, f1 p = ∑ p, ‖ψ.ofLp p‖ ^ 2
      rw [Fintype.sum_equiv e f1 g1 (fun _ => rfl),
        Fintype.sum_equiv e (fun p => ‖ψ.ofLp p‖ ^ 2) (fun q => ‖ψ.ofLp (e.symm q)‖ ^ 2)
          (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨α, is, vs⟩
      let sl : Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wpair :=
        WithLp.toLp 2 fun (i', v', wp') => ψ.ofLp (i', v', wp', α, is, vs)
      have hF := (F r α).norm_map sl
      have hFsq : ‖F r α sl‖ ^ 2 = ‖sl‖ ^ 2 := by rw [hF]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hFsq
      exact hFsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma muxLiftBoth_apply (n : ℕ) {Wpair : Type} [Fintype Wpair]
    (F : ℕ → (Fin n → ZMod 3) →
      Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3) Wpair →ₗᵢ[ℂ]
        Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3) Wpair) (r : ℕ)
    (ψ : Cslib.Quantum.ValueState (Fin (n + 2 ^ n)) (ZMod 3)
      (Wpair × (Fin n → ZMod 3) × (Fin (n + 2 ^ n) × ZMod 3)))
    (i : Fin (n + 2 ^ n)) (v : ZMod 3) (wp : Wpair) (α : Fin n → ZMod 3)
    (is : Fin (n + 2 ^ n)) (vs : ZMod 3) :
    (muxLiftBoth n F r ψ).ofLp (i, v, wp, α, is, vs) =
      (F r α (WithLp.toLp 2 fun (i', v', wp') => ψ.ofLp (i', v', wp', α, is, vs))).ofLp
        (i, v, wp) := rfl

private theorem muxQuant_upper (n : ℕ) :
    uQuantumComplexity (muxFun n) ≤ n + 96 * (Nat.sqrt (2 ^ n) + 1) := by
    classical
  -- Quantum upper bound: read `n` selector bits into register `α`, then run two 4-stage
  -- Grover `OR_{2^n}` searches (for `∃ s ∈ Res(α), d_s ≠ 0` and `∃ s ∈ Res(α), d_s ≠ 1`),
  -- each simulated in `3 * 4 * orRange(2^n) = 48 * (⌊√(2^n)⌋ + 1)` value queries!
    let N := n + 2 ^ n
    have hNpos : 0 < N := by have := Nat.one_le_pow n 2 (by decide); omega
    let M := 2 ^ n
    have hMpos : 0 < M := Nat.one_le_pow n 2 (by decide)
    -- Step 1: deterministic `n`-query selector reader on `ValueState (Fin N) (ZMod 3) (Fin n → ZMod
    -- 3)`.
    let swapSel : (j : Fin n) → Equiv.Perm (Fin N × ZMod 3 × (Fin n → ZMod 3)) := fun j =>
      { toFun := fun (i, v, α) =>
          (if i = muxIdxEquiv n (Sum.inl j) then
              if h : j.val + 1 < n then muxIdxEquiv n (Sum.inl ⟨j.val + 1, h⟩) else i
           else if h : j.val + 1 < n then
             if i = muxIdxEquiv n (Sum.inl ⟨j.val + 1, h⟩) then muxIdxEquiv n (Sum.inl j) else i
           else i,
           α j, Function.update α j v)
        invFun := fun (i, v, α) =>
          (if i = muxIdxEquiv n (Sum.inl j) then
              if h : j.val + 1 < n then muxIdxEquiv n (Sum.inl ⟨j.val + 1, h⟩) else i
           else if h : j.val + 1 < n then
             if i = muxIdxEquiv n (Sum.inl ⟨j.val + 1, h⟩) then muxIdxEquiv n (Sum.inl j) else i
           else i,
           α j, Function.update α j v)
        left_inv := fun ⟨i, v, α⟩ => by
          refine Prod.ext ?_ (Prod.ext (by simp) (by funext k; by_cases hk : k = j <;> simp [hk]))
          by_cases hlt : j.val + 1 < n
          · simp only [hlt, ↓reduceDIte]
            by_cases h1 : i = muxIdxEquiv n (Sum.inl j)
            · subst h1
              have hne : muxIdxEquiv n (Sum.inl ⟨j.val + 1, hlt⟩) ≠ muxIdxEquiv n (Sum.inl j) := by
                intro h; have :=
                  Fin.ext_iff.mp (Sum.inl.inj ((muxIdxEquiv n).injective h)); simp at this
              simp [hne]
            · by_cases h2 : i = muxIdxEquiv n (Sum.inl ⟨j.val + 1, hlt⟩)
              · subst h2; simp
              · simp [h1, h2]
          · simp [hlt]
        right_inv := fun ⟨i, v, α⟩ => by
          refine Prod.ext ?_ (Prod.ext (by simp) (by funext k; by_cases hk : k = j <;> simp [hk]))
          by_cases hlt : j.val + 1 < n
          · simp only [hlt, ↓reduceDIte]
            by_cases h1 : i = muxIdxEquiv n (Sum.inl j)
            · subst h1
              have hne : muxIdxEquiv n (Sum.inl ⟨j.val + 1, hlt⟩) ≠ muxIdxEquiv n (Sum.inl j) := by
                intro h; have :=
                  Fin.ext_iff.mp (Sum.inl.inj ((muxIdxEquiv n).injective h)); simp at this
              simp [hne]
            · by_cases h2 : i = muxIdxEquiv n (Sum.inl ⟨j.val + 1, hlt⟩)
              · subst h2; simp
              · simp [h1, h2]
          · simp [hlt] }
    have hswapSel : ∀ (j : Fin n) (i : Fin N) (v : ZMod 3) (α : Fin n → ZMod 3),
        swapSel j (i, v, α) =
          (if i = muxIdxEquiv n (Sum.inl j) then
              if h : j.val + 1 < n then muxIdxEquiv n (Sum.inl ⟨j.val + 1, h⟩) else i
           else if h : j.val + 1 < n then
             if i = muxIdxEquiv n (Sum.inl ⟨j.val + 1, h⟩) then muxIdxEquiv n (Sum.inl j) else i
           else i,
           α j, Function.update α j v) := fun _ _ _ _ => rfl
    -- Step 2: lift `orSearch4 (2^n)` from `State (2^n) W4` to `State N W4` acting on data indices
    -- `Sum.inr s`!
    -- Even cleaner: build a single `ValueState (Fin N) (ZMod 3) W_big` algorithm that:
    -- (a) uses `valueSeq` to combine the `n`-query selector reader (`W_sel = Fin n → ZMod 3`)
    --     with a `96 * (√(2^n) + 1)`-query data-search algorithm (`W_data`), OR
    -- (b) notice `orSearch4` on `State M W4` can be lifted to `State N W4` on the `Sum.inr` sector
    --     with `σ_{b, α}(k, v)` controlled by a classical register `α : Fin n → ZMod 3`!
    -- Let `W4` be the workspace of `orSearch4 M`.
    let T4 := 4 * Cslib.Quantum.orRange M
    let W4 := ((Unit × Fin (Cslib.Quantum.orRange M)) ×
        Cslib.Quantum.QueryBasis M (Unit × Fin (Cslib.Quantum.orRange M))) ×
      Cslib.Quantum.QueryBasis M
        ((Unit × Fin (Cslib.Quantum.orRange M)) ×
          Cslib.Quantum.QueryBasis M (Unit × Fin (Cslib.Quantum.orRange M)))
    -- Lift `U : State M W4 →ₗᵢ State M W4` to `State N W4` via `Sum.inr : Fin M ↪ Fin N`.
    let eM := muxEM n
    let embDataState := muxEmbDataState n (W := W4)
    let liftDataIso := muxLiftDataIso n (W := W4)
    have hrun_emb := muxRunEmb n (orSearch4 M) (orSearch4Init M)
    -- Now combine selector reading (`n` queries) + two `simPhaseByValue` runs (`3 * T4` each)
    -- using `W_total := (Fin n → ZMod 3) × (Bool × W4)` and classical control on `α : Fin n → ZMod
    -- 3`!
    -- Even simpler: first run the selector reader (`n` queries) on `W_sel = Fin n → ZMod 3`,
    -- then run a classically-controlled `3 * T4 + 3 * T4`-query algorithm on `α`!
    -- Wait: to keep the workspace type uniform across all `t`, put `α : Fin n → ZMod 3` in the
    -- classical register of `W_big := ((Bool × W4) × (Fin N × ZMod 3 × Bool × W4)) × (Fin n → ZMod
    -- 3)`!
    let Wpair := (Bool × W4) × (Fin N × ZMod 3 × Bool × W4)
    let Wbig := Wpair × (Fin n → ZMod 3)
    -- On each fixed `α : Fin n → ZMod 3`, build the `3 * T4 + 3 * T4`-query algorithm on `Wpair`!
    let αK3 (α : Fin n → ZMod 3) : K3String n := fun i => k3EquivZMod3.symm (α i)
    let σ (b : Bool) (α : Fin n → ZMod 3) : Fin N → ZMod 3 → Bool := fun k v =>
      match (muxIdxEquiv n).symm k with
      | Sum.inl _ => false
      | Sum.inr s => decide (s ∈ resolutions (αK3 α) ∧ k3EquivZMod3.symm v ≠ .ofBool b)
    let Udata (b : Bool) (α : Fin n → ZMod 3) :=
      (simPhaseByValue (σ b α) (fun s => liftDataIso (orSearch4 M s))
        (embDataState (orSearch4Init M))).choose
    let hUdata (b : Bool) (α : Fin n → ZMod 3) :=
      (simPhaseByValue (σ b α) (fun s => liftDataIso (orSearch4 M s))
        (embDataState (orSearch4Init M))).choose_spec
    let ψdata : Cslib.Quantum.ValueState (Fin N) (ZMod 3) (Bool × W4) :=
      embedBoolToValue (embDataState (orSearch4Init M))
    have hψdata : ‖ψdata‖ = 1 :=
      (embedBoolToValue.norm_map _).trans ((embDataState.norm_map _).trans (orSearch4_spec hMpos).1)
    let Uboth (α : Fin n → ZMod 3) := valueSeq (3 * T4) (Udata false α) (Udata true α)
    let ψboth := valuePairInit ψdata ψdata
    have hψboth : ‖ψboth‖ = 1 := norm_valuePairInit hψdata hψdata
    -- Embed selector reading (`n` queries) before `Uboth` via a single `n + 6 * T4`-query algorithm
    -- on `ValueState (Fin N) (ZMod 3) (Wpair × (Fin n → ZMod 3))`!
    -- Wait: during the first `n` queries, `ψpair` sits untouched in `Wpair` (initialized to `ψboth`
    -- via a fixed basis state `p₀`? No! `ψboth` is ALREADY a unit state in `ValueState (Fin N)
    -- (ZMod 3) Wpair`,
    -- and we only need `Fin N × ZMod 3 × Wpair` to sit in the workspace during selector reading,
    -- then swap!).
    -- EVEN SIMPLER: use `valueControlled` on `α` for the second phase (`6 * T4` queries) and
    -- `valueSeq` with `n` queries? Look: `U_sel` has workspace `W_sel = Fin n → ZMod 3` (actually
    -- just embed `W_sel` and `Wpair` into `W_common = Wpair × (Fin n → ZMod 3)` — wait, `valueSeq`
    -- swaps `(i, v, w)` with `q = (i', v', w')`, so `α` wouldn't be passed to `Uboth` unless we
    -- copy `α` BEFORE swapping, which IS just a permutation on `W_common × (Fin N × ZMod 3 ×
    -- W_common)`!).
    -- Let's define `Wtot := Wpair × (Fin n → ZMod 3)` and do the `n`-query selector reader on
    -- `ValueState (Fin N) (ZMod 3) Wtot` (touching only `α`, leaving `Wpair` at a fixed dummy
    -- `w0`!),
    -- then at step `n` apply a unitary that prepares `ψboth` on `(i, v, Wpair)` while keeping `α`!
    -- CHECK THAT!!
    -- If `Wpair` is at a fixed basis element `w₀`, preparing `ψboth` from `ket (i_end, 0, w₀)` on
    -- `(Fin N × ZMod 3 × Wpair)` controlled by `α` is JUST ANY unitary mapping `ket (i_end, 0, w₀)
    -- ↦ ψboth`!
    -- Does such a unitary exist? YES: `LinearIsometryEquiv` / Householder reflection, OR EVEN
    -- SIMPLER:
    -- JUST PUT `(i, v, Wpair)` ALREADY IN STATE `ψboth` AT `t = 0`, AND READ SELECTORS IN `q_sel`!!
    -- WAIT A SECOND!!
    -- At `t = 0`, put the state in `ValueState (Fin N) (ZMod 3) (Wpair × (Fin n → ZMod 3))`? No,
    -- the oracle acts on the FIRST `(i, v)`! So at `t = 0` we initialize `(i, v, α)` to
    -- `ket (s_0, 0, 0)` and `q_pair : Fin N × ZMod 3 × Wpair` to `ψboth` (product state!).
    -- Wait: that's literally `valuePairInit` with `ψ₁ = ket (s_0, 0, 0)` (in `W_sel = Fin n → ZMod
    -- 3`)
    -- and `ψ₂ = ψboth` (in `Wpair`) — EXCEPT at `t = n`, instead of `valueSwapPerm` alone,
    -- we swap `(i, v, w_pair)` with `q_pair` WHILE COPYING `α` into the `α` register (Wait:
    -- `α` is ALREADY in `W_sel`, so we don't even swap `α` out — we just swap `(i, v)` with `(q.1,
    -- q.2.1)`
    -- and keep `w_pair = q.2.2` and `α` in place!!)!
    -- OH!! MY!! GOODNESS!!
    -- CHECK THAT PERMUTATION ON `(Fin N × ZMod 3 × (Fin n → ZMod 3)) × (Fin N × ZMod 3 × Wpair)`:
    -- `((i_sel, v_sel, α), (i_p, v_p, w_p)) ↦ ((i_p, v_p, (w_p, α)), (i_sel, v_sel))`!!
    -- IT'S LITERALLY JUST A REGROUPING OF THE SAME TUPLE `(i_sel, v_sel, α, i_p, v_p, w_p)`!!
    -- ZERO HOUSEHOLDER REFLECTIONS! ZERO EXTRA STATE! JUST A PURE `Equiv.Perm`!!
    let Wreg := (Fin n → ZMod 3) × (Fin N × ZMod 3 × Wpair)
    let regEquiv : (Fin N × ZMod 3 × Wreg) ≃ (Fin N × ZMod 3 × Wpair × (Fin n →
      ZMod 3)) × (Fin N × ZMod 3) :=
      { toFun := fun (i, v, α, ip, vp, wp) => ((ip, vp, wp, α), (i, v))
        invFun := fun ((ip, vp, wp, α), (i, v)) => (i, v, α, ip, vp, wp)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    -- Wait: `U_sel` runs for `t = 0 .. n` on `(i, v, α)` ignoring `(ip, vp, wp)`.
    -- Then at `t = n`, we permute `(i, v, α, ip, vp, wp)` into `(ip, vp, (wp, α, i, v))`!
    -- So the uniform workspace is `W_uni := (Fin n → ZMod 3) × (Fin N × ZMod 3 × Wpair)` for `t <
    -- n`
    -- and we only need ONE workspace type `W_u := Wpair × (Fin n → ZMod 3) × (Fin N × ZMod 3)`!
    -- Let's check:
    -- - State space: `ValueState (Fin N) (ZMod 3) (Wpair × (Fin n → ZMod 3) × (Fin N × ZMod 3))`.
    -- - Phase 1 (`t ≤ n`): act on `(i, v, α)` with `swapSel` (keeping `wp, ip, vp` untouched!).
    -- - At `t = n`: apply the involution `swapPhase : (i, v, wp, α, ip, vp) ↦ (ip, vp, wp, α, i,
    -- v)`!
    -- - Phase 2 (`t > n`): act on `(ip, vp, wp)` controlled by `α` via `Uboth α` (keeping `α, i, v`
    -- untouched!).
    -- THAT'S LITERALLY 100% ELEMENTARY! ZERO `W_1 ≠ W_2` ISSUES!
    let Wu := Wpair × (Fin n → ZMod 3) × (Fin N × ZMod 3)
    let swapPhase : Equiv.Perm (Fin N × ZMod 3 × Wu) :=
      { toFun := fun (i, v, wp, α, ip, vp) => (ip, vp, wp, α, i, v)
        invFun := fun (i, v, wp, α, ip, vp) => (ip, vp, wp, α, i, v)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let liftSel (e : Equiv.Perm (Fin N × ZMod 3 × (Fin n → ZMod 3))) :
        Equiv.Perm (Fin N × ZMod 3 × Wu) :=
      { toFun := fun (i, v, wp, α, ip, vp) =>
          let (i', v', α') := e (i, v, α)
          (i', v', wp, α', ip, vp)
        invFun := fun (i, v, wp, α, ip, vp) =>
          let (i', v', α') := e.symm (i, v, α)
          (i', v', wp, α', ip, vp)
        left_inv := fun ⟨i, v, wp, α, ip, vp⟩ => by simp
        right_inv := fun ⟨i, v, wp, α, ip, vp⟩ => by simp }
    let liftBoth := muxLiftBoth n (Wpair := Wpair)
    -- Define the full `n + 6 * T4`-query algorithm `Ufull` and initial state `ψfull`!
    let Ufull : ℕ → Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wu →ₗᵢ[ℂ]
        Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wu := fun t =>
      if ht0 : t = 0 then
        if n = 0 then (liftBoth (fun s α => Uboth α s) 0).comp
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapPhase).toLinearIsometry
        else LinearIsometry.id
      else if htn : t < n then
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (liftSel (swapSel ⟨t - 1, by omega⟩))).toLinearIsometry
      else if hteq : t = n then
        (liftBoth (fun s α => Uboth α s) 0).comp
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapPhase).toLinearIsometry.comp
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (liftSel (swapSel ⟨n - 1, by omega⟩))).toLinearIsometry)
      else liftBoth (fun s α => Uboth α s) (t - n)
    -- Wait: if `n = 0`, `MUX_0` has `1` data bit, so `Q_u(MUX_0) ≤ 1 ≤ 0 + 96 * (1 + 1)` trivially!
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (Nat.sInf_le (computesUQuantum_self (by norm_num : 0 < 0 +
      2 ^ 0) (muxFun 0))).trans (by omega)
    -- Now `0 < n`!
    let i0 : Fin N := muxIdxEquiv n (Sum.inl ⟨0, hn⟩)
    let ψfull : Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wu :=
      WithLp.toLp 2 fun (i, v, wp, α, ip, vp) =>
        if i = i0 ∧ v = 0 ∧ α = 0 then ψboth.ofLp (ip, vp, wp) else 0
    have hψfull_norm : ‖ψfull‖ = 1 := by
      have hsq : ‖ψfull‖ ^ 2 = 1 := by
        let e : (Fin N × ZMod 3 × Wu) ≃ (Fin N × ZMod 3 × (Fin n →
          ZMod 3)) × (Fin N × ZMod 3 × Wpair) :=
          { toFun := fun (i, v, wp, α, ip, vp) => ((i, v, α), (ip, vp, wp))
            invFun := fun ((i, v, α), (ip, vp, wp)) => (i, v, wp, α, ip, vp)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv e _ (fun p =>
          ‖if p.1 = (i0, 0, 0) then ψboth.ofLp p.2 else 0‖ ^ 2) (fun ⟨i, v, wp, α, ip, vp⟩ => by
            simp [ψfull, e, Prod.mk.injEq]), Fintype.sum_prod_type,
          Finset.sum_eq_single (i0, (0 : ZMod 3), (0 : Fin n → ZMod 3))]
        · simp only [↓reduceIte, ← EuclideanSpace.norm_sq_eq, hψboth, one_pow]
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg ψfull]
    -- Trace Phase 1 (`t ≤ n`): after `t < n` queries, `α` has read `x_0, ..., x_{t-1}` and `(ip,
    -- vp, wp)` is `ψboth`.
    let outFull : Fin N × ZMod 3 × Wu → K3 := fun (ip, _, ⟨⟨c1, w1⟩, q0⟩, _, _, _) =>
      let ans0 := decide ((eM
          ((muxIdxEquiv n).symm q0.1 |>.getRight?.getD (fun _ => false)),
          q0.2.2.1, q0.2.2.2) ∈ orAccept4 M)
      let ans1 := decide ((eM
          ((muxIdxEquiv n).symm ip |>.getRight?.getD (fun _ => false)),
          c1, w1) ∈ orAccept4 M)
      if !ans0 then .false else if !ans1 then .true else .unknown
    have hcompU : ComputesUQuantum (muxFun n) (n + (3 * T4 + 3 * T4)) := by
      refine ⟨Wu, inferInstance, Ufull, ψfull, outFull, hψfull_norm, fun z => ?_⟩
      let encZ : Fin N → ZMod 3 := fun k => k3EquivZMod3 (z k)
      let αZ : Fin n → ZMod 3 := fun j => encZ (muxIdxEquiv n (Sum.inl j))
      -- Phase 1 trace for `t < n`.
      have hph1 : ∀ (t : ℕ) (ht : t < n),
          Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) Ufull ψfull encZ t =
            WithLp.toLp 2 fun (i, v, wp, α, ip, vp) =>
              if i = muxIdxEquiv n (Sum.inl ⟨t, ht⟩) ∧ v = 0 ∧
                  α = (fun k : Fin n => if k.val < t then αZ k else 0)
              then ψboth.ofLp (ip, vp, wp) else 0 := by
        intro t
        induction t with
        | zero =>
          intro _
          simp only [Cslib.Quantum.runValue, Ufull, hn.ne', ↓reduceIte, ↓reduceDIte,
            LinearIsometry.id_apply]
          ext ⟨i, v, wp, α, ip, vp⟩
          simp [ψfull, i0, Pi.zero_def]
        | succ t ih =>
          intro ht
          rw [Cslib.Quantum.runValue, ih (by omega)]
          have hUt : Ufull (t + 1) = (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (liftSel (swapSel ⟨t, by omega⟩))).toLinearIsometry := by
            simp [Ufull, ht]
          rw [hUt]
          ext ⟨i, v, wp, α, ip, vp⟩
          simp only [LinearIsometryEquiv.coe_toLinearIsometry,
            LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
          -- Compute the preimage under `liftSel (swapSel ⟨t, _⟩)` and `addStep`.
          have hpre : ((liftSel (swapSel ⟨t, by omega⟩)).symm (i, v, wp, α, ip, vp)) =
              ((swapSel ⟨t, by omega⟩ (i, v, α)).1, (swapSel ⟨t, by omega⟩ (i, v, α)).2.1,
                wp, (swapSel ⟨t, by omega⟩ (i, v, α)).2.2, ip, vp) := rfl
          rw [hpre]
          simp only [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply]
          set j : Fin n := ⟨t, by omega⟩
          set j1 : Fin n := ⟨t + 1, ht⟩
          set α_prev : Fin n → ZMod 3 := fun k => if k.val < t then αZ k else 0
          set α_next : Fin n → ZMod 3 := fun k => if k.val < t + 1 then αZ k else 0
          -- Simplify `swapSel j (i, v, α)`:
          have hcond : ((swapSel j (i, v, α)).1 = muxIdxEquiv n (Sum.inl j) ∧
              (swapSel j (i, v, α)).2.1 - encZ (swapSel j (i, v, α)).1 = 0 ∧
              (swapSel j (i, v, α)).2.2 = α_prev) ↔
              (i = muxIdxEquiv n (Sum.inl j1) ∧ v = 0 ∧ α = α_next) := by
            have hj1 : j.val + 1 < n := ht
            have hne_jj1 : muxIdxEquiv n (Sum.inl j1) ≠ muxIdxEquiv n (Sum.inl j) := by
              intro h; have :=
                Fin.ext_iff.mp (Sum.inl.inj ((muxIdxEquiv n).injective h)); simp [j, j1] at this
            constructor
            · rintro ⟨h1, h2, h3⟩
              have hi_eq : i = muxIdxEquiv n (Sum.inl j1) := by
                rw [hswapSel] at h1; dsimp only at h1
                by_cases ha : i = muxIdxEquiv n (Sum.inl j)
                · simp only [ha, hj1, ↓reduceIte, ↓reduceDIte] at h1; exact absurd h1 hne_jj1
                · simp only [ha, hj1, ↓reduceIte, ↓reduceDIte] at h1
                  have hj1_eq : (⟨j.val + 1, hj1⟩ : Fin n) = j1 := rfl
                  rw [hj1_eq] at h1
                  by_cases hb : i = muxIdxEquiv n (Sum.inl j1)
                  · exact hb
                  · simp only [hb, ↓reduceIte] at h1; exact absurd h1 ha
              have hv_eq : v = 0 := by
                have := congrFun h3 j
                simpa [hswapSel, α_prev, j] using this
              have hα_eq : α = α_next := by
                funext k
                by_cases hkj : k = j
                · subst hkj
                  rw [h1] at h2
                  have h2' : α j - αZ j = 0 := by simpa [hswapSel, αZ] using h2
                  have : α j = αZ j := sub_eq_zero.mp h2'
                  simp [α_next, j, this]
                · have := congrFun h3 k
                  simp only [hswapSel, Function.update_of_ne hkj] at this
                  have hkne : k.val ≠ t := fun h => hkj (Fin.ext h)
                  simp only [α_prev, α_next] at this ⊢
                  by_cases hklt : k.val < t
                  · simp [hklt, show k.val < t + 1 by omega, this]
                  · simp [hklt, show ¬ k.val < t + 1 by omega, this]
              exact ⟨hi_eq, hv_eq, hα_eq⟩
            · rintro ⟨rfl, rfl, rfl⟩
              have hj1_eq : (⟨j.val + 1, hj1⟩ : Fin n) = j1 := rfl
              refine ⟨by simp [hswapSel, hj1, hj1_eq, hne_jj1], ?_, ?_⟩
              · simp [hswapSel, hj1, hj1_eq, hne_jj1, α_next, αZ, j]
              · funext k
                by_cases hkj : k = j
                · subst hkj; simp [hswapSel, α_prev, j]
                · have hkne : k.val ≠ t := fun h => hkj (Fin.ext h)
                  simp only [hswapSel, Function.update_of_ne hkj, α_prev, α_next]
                  by_cases hklt : k.val < t
                  · simp [hklt, show k.val < t + 1 by omega]
                  · simp [hklt, show ¬ k.val < t + 1 by omega]
          simp only [hcond]
      -- At `t = n`: after the `n`-th query + `swapSel` + `swapPhase` + `Uboth 0`, the state is
      -- `WithLp.toLp 2 fun (ip, vp, wp, α, is, vs) => if α = αZ ∧ is = i_last ∧ vs = 0 then (Uboth
      -- αZ 0 ψboth).ofLp (ip, vp, wp) else 0`!
      let iLast : Fin N := muxIdxEquiv n (Sum.inl ⟨n - 1, by omega⟩)
      have hph_n : Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) Ufull ψfull encZ n =
          WithLp.toLp 2 fun (ip, vp, wp, α, is, vs) =>
            if α = αZ ∧ is = iLast ∧ vs = 0 then
              (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V :=
                ZMod 3)) (Uboth αZ) ψboth encZ 0).ofLp
                (ip, vp, wp)
            else 0 := by
        have hrun_n : Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) Ufull ψfull
              encZ n =
            Ufull n (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) encZ
              (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) Ufull ψfull encZ
                (n - 1))) := by
          have hstep : ∀ (k : ℕ) (hk : k + 1 = n),
              Cslib.Quantum.runValue (Cslib.Quantum.addStep (V :=
                ZMod 3)) Ufull ψfull encZ (k + 1) =
              Ufull (k + 1) (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) encZ
                (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) Ufull ψfull encZ
                  k)) := fun _ _ => rfl
          have hns : (n - 1) + 1 = n := by omega
          simpa only [hns] using hstep (n - 1) hns
        rw [hrun_n, hph1 (n - 1) (by omega)]
        have hUn : Ufull n = (liftBoth (fun s α => Uboth α s) 0).comp
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapPhase).toLinearIsometry.comp
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
                (liftSel (swapSel ⟨n - 1, by omega⟩))).toLinearIsometry) := by
          have h1 : n ≠ 0 := hn.ne'
          simp [Ufull, h1]
        rw [hUn]
        -- First evaluate `swapPhase ∘ liftSel (swapSel ⟨n - 1, _⟩) ∘ valueOracle` on the `(n-1)`
        -- state!
        set j : Fin n := ⟨n - 1, by omega⟩
        have hmid : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapPhase).toLinearIsometry
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (liftSel (swapSel j))).toLinearIsometry
              (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) encZ
                (WithLp.toLp 2 fun (i, v, wp, α, ip, vp) =>
                  if i = iLast ∧ v = 0 ∧ α = (fun k : Fin n => if k.val < n - 1 then αZ k else 0)
                  then ψboth.ofLp (ip, vp, wp) else 0))) =
            WithLp.toLp 2 fun (ip, vp, wp, α, is, vs) =>
              if α = αZ ∧ is = iLast ∧ vs = 0 then ψboth.ofLp (ip, vp, wp) else 0 := by
          ext ⟨ip, vp, wp, α, is, vs⟩
          simp only [LinearIsometryEquiv.coe_toLinearIsometry,
            LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
          have hpre : (liftSel (swapSel j)).symm (swapPhase.symm (ip, vp, wp, α, is, vs)) =
              ((swapSel j (is, vs, α)).1, (swapSel j (is, vs, α)).2.1,
                wp, (swapSel j (is, vs, α)).2.2, ip, vp) := rfl
          rw [hpre]
          simp only [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply]
          have hcond : ((swapSel j (is, vs, α)).1 = iLast ∧
              (swapSel j (is, vs, α)).2.1 - encZ (swapSel j (is, vs, α)).1 = 0 ∧
              (swapSel j (is, vs, α)).2.2 = (fun k : Fin n => if k.val < n - 1 then αZ k else 0)) ↔
              (α = αZ ∧ is = iLast ∧ vs = 0) := by
            have hnotlt : ¬ (j.val + 1 < n) := by simp [j]; omega
            constructor
            · rintro ⟨h1, h2, h3⟩
              have his : is = iLast := by simpa [hswapSel, hnotlt] using h1
              have hvs : vs = 0 := by
                have := congrFun h3 j
                simpa [hswapSel, j] using this
              have hα : α = αZ := by
                funext k
                by_cases hkj : k = j
                · subst hkj
                  rw [h1] at h2
                  have h2' : α j - αZ j = 0 := by simpa [hswapSel, αZ, iLast, j] using h2
                  exact sub_eq_zero.mp h2'
                · have := congrFun h3 k
                  simp only [hswapSel] at this
                  rw [Function.update_of_ne hkj] at this
                  have hlt : k.val < n - 1 := by
                    have := k.isLt; have hne : k.val ≠ n - 1 := fun h => hkj (Fin.ext h); omega
                  simpa [hlt] using this
              exact ⟨hα, his, hvs⟩
            · rintro ⟨rfl, rfl, rfl⟩
              refine ⟨by simp [hswapSel, hnotlt], by simp [hswapSel, hnotlt, αZ, iLast, j], ?_⟩
              funext k
              by_cases hkj : k = j
              · subst hkj; simp [hswapSel, j]
              · have hlt : k.val < n - 1 := by
                  have := k.isLt; have hne : k.val ≠ n - 1 := fun h => hkj (Fin.ext h); omega
                simp [hswapSel, hkj, hlt]
          simp only [hcond]
        change (liftBoth (fun s α => Uboth α s) 0)
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapPhase).toLinearIsometry
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
                (liftSel (swapSel j))).toLinearIsometry _)) =
          _
        rw [hmid]
        ext ⟨ip, vp, wp, α, is, vs⟩
        simp only [liftBoth, Cslib.Quantum.runValue]
        rw [muxLiftBoth_apply]
        by_cases h : α = αZ ∧ is = iLast ∧ vs = 0
        · obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [true_and, ↓reduceIte]
          refine congrArg (fun (φ : Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wpair) =>
            φ.ofLp (ip, vp, wp)) (congrArg (Uboth αZ 0) ?_)
          ext ⟨i', v', wp'⟩; simp
        · simp only [h, ↓reduceIte]
          change ((Uboth α 0) 0).ofLp (ip, vp, wp) = 0
          rw [map_zero]; rfl
      -- Phase 2 trace for all `r`: `runValue Ufull (n + r)` stays concentrated on `α = αZ, is =
      -- iLast, vs = 0`!
      have hph2 : ∀ r : ℕ,
          Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) Ufull ψfull encZ (n + r) =
            WithLp.toLp 2 fun (ip, vp, wp, α, is, vs) =>
              if α = αZ ∧ is = iLast ∧ vs = 0 then
                (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V :=
                  ZMod 3)) (Uboth αZ) ψboth encZ r).ofLp
                  (ip, vp, wp)
              else 0 := by
        intro r
        induction r with
        | zero => simpa using hph_n
        | succ r ih =>
          rw [show n + (r + 1) = (n + r) + 1 by omega, Cslib.Quantum.runValue, ih]
          have hUr : Ufull (n + r + 1) = liftBoth (fun s α => Uboth α s) (r + 1) := by
            have h2 : ¬ (n + r + 1 < n) := by omega
            have h3 : n + r + 1 ≠ n := by omega
            have h4 : n + r + 1 - n = r + 1 := by omega
            simp [Ufull, h2, h3, h4]
          rw [hUr]
          ext ⟨ip, vp, wp, α, is, vs⟩
          simp only [liftBoth, Cslib.Quantum.runValue]
          rw [muxLiftBoth_apply]
          by_cases h : α = αZ ∧ is = iLast ∧ vs = 0
          · obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [true_and, ↓reduceIte]
            refine congrArg (fun (φ : Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wpair) =>
              φ.ofLp (ip, vp, wp)) (congrArg (Uboth αZ (r + 1)) ?_)
            ext ⟨i', v', wp'⟩
            simp [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply]
          · simp only [h, ↓reduceIte]
            have h0 : (WithLp.toLp 2 fun (i', v', wp') =>
                (Cslib.Quantum.valueOracle (Cslib.Quantum.addStep (V := ZMod 3)) encZ
                  (WithLp.toLp 2 fun (ip', vp', wp', α', is', vs') =>
                    if α' = αZ ∧ is' = iLast ∧ vs' = (0 : ZMod 3) then
                      (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) (Uboth αZ)
                        ψboth encZ r).ofLp (ip', vp', wp')
                    else 0)).ofLp (i', v', wp', α, is, vs) :
                Cslib.Quantum.ValueState (Fin N) (ZMod 3) Wpair) = 0 := by
              ext ⟨i', v', wp'⟩
              simp only [Cslib.Quantum.valueOracle_apply, Cslib.Quantum.addStep_apply]
              simp [h]
            rw [h0, map_zero]; rfl
      -- Evaluate success probability at `n + (3 * T4 + 3 * T4)`!
      rw [hph2 (3 * T4 + 3 * T4)]
      let yB (b : Bool) : Fin M → Bool := fun m =>
        let s := eM.symm m
        decide (s ∈ resolutions (αK3 αZ) ∧ z (muxIdxEquiv n (Sum.inr s)) ≠ .ofBool b)
      have hσ_eq : ∀ b : Bool, (fun k => σ b αZ k (encZ k)) =
          fun k => match (muxIdxEquiv n).symm k with
            | Sum.inl _ => false | Sum.inr s => yB b (eM s) := fun b => by
        funext k
        cases h : (muxIdxEquiv n).symm k with
        | inl _ => simp [σ, h]
        | inr s =>
          have hk : k = muxIdxEquiv n (Sum.inr s) := by rw [← h, Equiv.apply_symm_apply]
          simp [σ, yB, hk, encZ]
      let S_b (b : Bool) : Finset (Fin N × ZMod 3 × Bool × W4) :=
        Finset.univ.filter fun q =>
          q.2.1 = 0 ∧
            (∃ s : Fin n → Bool, q.1 = muxIdxEquiv n (Sum.inr s) ∧
              decide ((eM s, q.2.2.1, q.2.2.2) ∈ orAccept4 M) =
                decide (∃ m, yB b m = true))
      have hprob_b : ∀ b : Bool,
          (5 / 6 : ℝ) ≤ Cslib.Quantum.measureProb
            (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V :=
              ZMod 3)) (Udata b αZ) ψdata encZ (3 * T4))
            (S_b b) := fun b => by
        rw [hUdata b αZ encZ T4, hσ_eq b, hrun_emb (yB b) T4]
        refine (orSearch4_spec hMpos).2 (yB b) |>.trans ?_
        -- `measureProb (embedBoolToValue (embDataState ψ)) (S_b b) = measureProb ψ (accept_eq)`!
        let outB : Fin N × Bool × W4 → Bool := fun p =>
          match (muxIdxEquiv n).symm p.1 with
          | Sum.inl _ => !decide (∃ m, yB b m = true)
          | Sum.inr s => decide ((eM s, p.2.1, p.2.2) ∈ orAccept4 M)
        have hSb_eq : S_b b = Finset.univ.filter fun q : Fin N × ZMod 3 × Bool × W4 =>
            q.2.1 = 0 ∧ outB (q.1, q.2.2) = decide (∃ m, yB b m = true) := by
          ext q; simp only [S_b, outB, Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun _ => ?_
          cases hq : (muxIdxEquiv n).symm q.1 with
          | inl i =>
            constructor
            · rintro ⟨s, hs, _⟩
              have := congrArg (muxIdxEquiv n).symm hs
              rw [hq, Equiv.symm_apply_apply] at this; exact absurd this (by simp)
            · intro h; exact absurd h (by simp)
          | inr s =>
            constructor
            · rintro ⟨s', hs', ho⟩
              have := congrArg (muxIdxEquiv n).symm hs'
              rw [hq, Equiv.symm_apply_apply] at this
              cases this; exact ho
            · intro ho; exact ⟨s, by rw [← hq, Equiv.apply_symm_apply], ho⟩
        rw [hSb_eq, measureProb_embedBoolToValue]
        rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, Finset.sum_filter,
          Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        conv_rhs =>
          rw [← Fintype.sum_equiv (muxIdxEquiv n) _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have h0 : ∑ i : Fin n, ∑ p : Bool × W4,
            (if outB (muxIdxEquiv n (Sum.inl i), p) = decide (∃ m, yB b m = true)
              then ‖(embDataState (Cslib.Quantum.run (orSearch4 M) (orSearch4Init M)
                (yB b) T4)).ofLp (muxIdxEquiv n (Sum.inl i), p.1, p.2)‖ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => by
            simp [embDataState, muxEmbDataState_apply]
        rw [h0, zero_add]
        conv_rhs => rw [← Fintype.sum_equiv eM.symm _ _ (fun _ => rfl)]
        refine le_of_eq (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ⟨c, w⟩ _ => ?_)
        simp only [outB, Equiv.symm_apply_apply, Equiv.apply_symm_apply, eM]
        rw [muxEmbDataState_apply]
        simp [T4]
      -- Now connect `S_b false × S_b true` to `outFull = hazardFreeExt (muxFun n) z`!
      have hprod_ge : (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb
          (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V :=
            ZMod 3)) (Uboth αZ) ψboth encZ (3 * T4 + 3 * T4))
          (Finset.univ.filter fun p : Fin N × ZMod 3 × Wpair =>
            (p.1, p.2.1, p.2.2.1) ∈ S_b true ∧ p.2.2.2 ∈ S_b false) := by
        rw [measureProb_runValue_valueSeq]
        have h23 : (2 / 3 : ℝ) ≤ (5 / 6 : ℝ) * (5 / 6 : ℝ) := by norm_num
        exact h23.trans (mul_le_mul (hprob_b true) (hprob_b false) (by norm_num)
          (Cslib.Quantum.measureProb_nonneg _ _))
      refine hprod_ge.trans ?_
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, Finset.sum_filter,
        Finset.sum_filter]
      let e : (Fin N × ZMod 3 × Wu) ≃ ((Fin n →
        ZMod 3) × (Fin N × ZMod 3)) × (Fin N × ZMod 3 × Wpair) :=
        { toFun := fun (ip, vp, wp, α, is, vs) => ((α, is, vs), (ip, vp, wp))
          invFun := fun ((α, is, vs), (ip, vp, wp)) => (ip, vp, wp, α, is, vs)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e _ (fun q => if outFull (e.symm q) = hazardFreeExt (muxFun n) z
          then ‖if q.1 = (αZ, iLast, 0) then
            (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) (Uboth αZ) ψboth encZ
              (3 * T4 + 3 * T4)).ofLp q.2 else 0‖ ^ 2 else 0) (fun ⟨ip, vp, wp, α, is, vs⟩ => by
            simp [e, Prod.mk.injEq])]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (αZ, iLast, (0 : ZMod 3))]
      · refine Finset.sum_le_sum fun p _ => ?_
        simp only [↓reduceIte]
        by_cases h1 : (p.1, p.2.1, p.2.2.1) ∈ S_b true ∧ p.2.2.2 ∈ S_b false
        · by_cases h2 : outFull (e.symm ((αZ, iLast, (0 : ZMod 3)), p)) =
              hazardFreeExt (muxFun n) z
          · simp only [h1, h2, ↓reduceIte]; exact le_rfl
          · exfalso; apply h2
            have ⟨h1a, h1b⟩ := h1
            simp only [S_b, Finset.mem_filter, Finset.mem_univ, true_and] at h1a h1b
            obtain ⟨_, s1, hs1, ho1⟩ := h1a
            obtain ⟨_, s0, hs0, ho0⟩ := h1b
            have hαZ_eq : αK3 αZ = muxSelV z := by
              funext i; simp [αK3, αZ, encZ, muxSelV_apply]
            have hz_eq : z = mkMuxV (muxSelV z) (muxDataV z) := by
              funext k; have heq := (Equiv.apply_symm_apply (muxIdxEquiv n) k).symm
              conv_lhs => rw [heq]
              cases hsym : (muxIdxEquiv n).symm k <;> simp [mkMuxV_apply, muxSelV_apply,
                muxDataV_apply, hsym]
            have hfx : hazardFreeExt (muxFun n) z =
                if ¬ (∃ m, yB false m = true) then .false
                else if ¬ (∃ m, yB true m = true) then .true
                else .unknown := by
              conv_lhs => rw [hz_eq]
              rw [hazardFreeExt_muxFun_eq]
              have h0iff : (∀ s ∈ resolutions (muxSelV z), muxDataV z s = .false) ↔
                  ¬ ∃ m, yB false m = true := by
                simp only [yB, decide_eq_true_eq, not_exists, not_and, not_not, hαZ_eq,
                  muxDataV_apply]
                constructor
                · intro h m; exact h _
                · intro h s hs
                  simpa [Cslib.Logic.Kleene.Value.ofBool_false,
                    Cslib.Logic.Kleene.Value.ofBool_true] using h (eM s) (by simpa using hs)
              have h1iff : (∀ s ∈ resolutions (muxSelV z), muxDataV z s = .true) ↔
                  ¬ ∃ m, yB true m = true := by
                simp only [yB, decide_eq_true_eq, not_exists, not_and, not_not, hαZ_eq,
                  muxDataV_apply]
                constructor
                · intro h m; exact h _
                · intro h s hs
                  simpa [Cslib.Logic.Kleene.Value.ofBool_false,
                    Cslib.Logic.Kleene.Value.ofBool_true] using h (eM s) (by simpa using hs)
              simp [h0iff, h1iff]
            rw [hfx]
            have he_symm : e.symm ((αZ, iLast, (0 : ZMod 3)), p) =
                (p.1, p.2.1, p.2.2, αZ, iLast, 0) := rfl
            rw [he_symm]
            dsimp only [outFull]
            rw [hs0, hs1]
            simp only [Equiv.symm_apply_apply, Sum.getRight?_inr, Option.getD_some]
            have h0eq : ((eM s0, p.2.2.2.2.2) ∈ orAccept4 M) ↔ (∃ m, yB false m = true) := by
              simpa only [decide_eq_decide] using ho0
            have h1eq : ((eM s1, p.2.2.1) ∈ orAccept4 M) ↔ (∃ m, yB true m = true) := by
              simpa only [decide_eq_decide] using ho1
            simp only [h0eq, h1eq]
            by_cases h0 : ∃ m, yB false m = true <;>
              by_cases h1 : ∃ m, yB true m = true <;> simp [h0, h1]
        · by_cases h2 : outFull (e.symm ((αZ, iLast, (0 : ZMod 3)), p)) =
              hazardFreeExt (muxFun n) z
          · simp only [h1, h2, ↓reduceIte]; positivity
          · simp only [h1, h2, ↓reduceIte]; exact le_rfl
      · intro q _ hq; refine Finset.sum_eq_zero fun _ _ => by simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq_le : uQuantumComplexity (muxFun n) ≤ n + (3 * T4 + 3 * T4) := Nat.sInf_le hcompU
    have h96 : n + (3 * T4 + 3 * T4) = n + 96 * (Nat.sqrt (2 ^ n) + 1) := by
      dsimp [T4, M, Cslib.Quantum.orRange]; ring
    exact h96 ▸ hq_le

/-- **Lemma 4.6 (`lemm:muxRandQuant`) of `arXiv:2507.00148`**:
`R_u(MUX_n) = Θ(2^n)` and `Q_u(MUX_n) = Θ(2^{n/2})`:
- `2^n ≤ 10 * R_u(MUX_n)` and `R_u(MUX_n) ≤ 2^n + n`.
- `2^n ≤ 1225 * Q_u(MUX_n)^2` and `Q_u(MUX_n) ≤ n + 96 * (⌊√(2^n)⌋ + 1)` (hence `O(2^{n/2})`). -/
theorem lemm_muxRandQuant (n : ℕ) :
    (2 ^ n ≤ 10 * uRandomizedComplexity (muxFun n) ∧
      uRandomizedComplexity (muxFun n) ≤ 2 ^ n + n) ∧
    (2 ^ n ≤ 1225 * (uQuantumComplexity (muxFun n)) ^ 2 ∧
      uQuantumComplexity (muxFun n) ≤ n + 96 * (Nat.sqrt (2 ^ n) + 1)) := by
  have hsu : 2 ^ n ≤ uSensitivity (muxFun n) := muxFun_uSensitivity_ge n
  have hbs : uSensitivity (muxFun n) ≤ uBlockSensitivity (muxFun n) := (thm_sbscc (muxFun n)).2.1
  have ⟨hR, hQ⟩ := lem_unstable_randomized_quantum_bs (muxFun n)
  exact ⟨⟨(hsu.trans hbs).trans hR, muxRand_upper n⟩,
    ⟨(hsu.trans hbs).trans hQ, muxQuant_upper n⟩⟩

end Papers.arxiv_2507_00148
