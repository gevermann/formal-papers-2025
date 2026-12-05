module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.RothFiberBounds
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.JacobianSmoothBound

/-!
# Section 4 Main Dimension and Point-Counting Theorem (`thm_dim`)

This module proves Theorem 4.2 (`\label{thm: dim}`) in Section 4 of Zi Li Lim
(`arXiv:2501.04887v1`): when `P, Q, 1` are linearly independent over `ℚ`, the number of
`𝔽_p`-points of the 16-variable Roth variety for corners satisfies `rothVarietyCard P Q p ≤ C * p^6`
for every prime `p`.

## Main declarations

- `card_roth_gen_le`: Step 1 bound `|Y_gen(𝔽_p)| ≤ C * p^6`.
- `card_zPrime_gen_le`, `card_xFiber_le`, `card_zPrime_sp_le`: Step 2 and Step 4 bounds
  `|Z'_gen(𝔽_p)| ≤ C * p^5`, `|X_{a,b}(𝔽_p)| ≤ CX * p^3`, and `|Z'_sp(𝔽_p)| ≤ C * p^5`.
- `card_wFiber_le`, `card_roth_y910_le`: Step 8 bounds `|W_{a,b}(𝔽_p)| ≤ CW * p^4` and
  `|Y_{9,10}(𝔽_p)| ≤ C * p^6`.
- `thm_dim`: `∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], rothVarietyCard P Q p ≤ C * p ^ 6`.

## Source correspondence

Corresponds to Steps 1, 2, 4, 5, 6, 7, and 8 of Theorem 4.2 (`\label{thm: dim}`) in Section 4
of Zi Li Lim (`arXiv:2501.04887v1`, `main.tex` lines 806–1156).
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset
open scoped BigOperators

/-! ### 1. Generic smooth bounds and Step 4 (`X_{a, b}` and `Z'_sp`) -/

section SubvarietyEstimates

private lemma card_subtype_eq_filter_card {α : Type*} [Fintype α]
    (q : α → Prop) [DecidablePred q] :
    Nat.card {x : α // q x} = (Finset.univ.filter q).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Smooth generic locus bound on `Y_gen`: the locus of `rothVarietyFinset P Q p` where the 10×10
Jacobian determinant in `y₀, …, y₉` is nonzero has at most `C * p^6` points for all primes `p`. -/
theorem card_roth_gen_le (P Q : RatFunc ℚ) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      ((rothVarietyFinset P Q p).filter fun y ↦
        (rothJacMatrix (ratDerivEval P p) (ratDerivEval Q p)
          (fun i : Fin 10 ↦ y (Fin.castLE (by decide) i))).det ≠ 0).card ≤ C * p ^ 6 := by
  classical
  have hRank : ∀ (L : Type) [Field L] [CharZero L] (x : Fin 16 → L),
      (∀ j, MvPolynomial.aeval x (rothClearedPolys P Q j) = 0) →
      MvPolynomial.aeval x (rothOpenPoly P Q) ≠ 0 →
      10 ≤ (Matrix.of fun j i ↦
        MvPolynomial.aeval x (MvPolynomial.pderiv i (rothClearedPolys P Q j))).rank :=
    fun L _ _ x hz ho ↦ rank_rothClearedPolys_ge_ten P Q L x hz ho
  obtain ⟨C, hC⟩ := MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank
    16 10 10 (rothClearedPolys P Q) (rothOpenPoly P Q) hRank
  refine ⟨C, fun p _ ↦ ?_⟩
  have hsub : ((rothVarietyFinset P Q p).filter fun y ↦
      (rothJacMatrix (ratDerivEval P p) (ratDerivEval Q p)
        (fun i : Fin 10 ↦ y (Fin.castLE (by decide) i))).det ≠ 0).card ≤
      Nat.card {x : Fin 16 → ZMod p //
        (∀ j, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p))
          (rothClearedPolys P Q j)) = 0) ∧
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p))
          (rothOpenPoly P Q)) ≠ 0} := by
    rw [card_subtype_eq_filter_card]
    refine Finset.card_le_card fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, zmod_mem_rothOpen_of_det_ne hy.1 hy.2⟩
  simpa using hsub.trans (hC p)

/-- Smooth generic locus bound on `Z'_gen`: points `z ∈ zPrimeFinset P Q p` where `P'(z_k) ≠ 0`
on `{0, 3, 5, 6}` and `D(z₀, z₃, z₅) ≠ 0` number at most `C * p^5` for all primes `p`. -/
theorem card_zPrime_gen_le (P Q : RatFunc ℚ) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      ((zPrimeFinset P Q p).filter fun z ↦
        (∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0) ∧
        (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
          (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det ≠ 0).card ≤ C * p ^ 5 := by
  classical
  have hRank : ∀ (L : Type) [Field L] [CharZero L] (x : Fin 8 → L),
      (∀ j, MvPolynomial.aeval x (zPrimeClearedPolys P Q j) = 0) →
      MvPolynomial.aeval x (zPrimeOpenPoly P Q) ≠ 0 →
      3 ≤ (Matrix.of fun j i ↦
        MvPolynomial.aeval x (MvPolynomial.pderiv i (zPrimeClearedPolys P Q j))).rank :=
    fun L _ _ x hz ho ↦ rank_zPrimeClearedPolys_ge_three P Q L x hz ho
  obtain ⟨C, hC⟩ := MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank
    8 3 3 (zPrimeClearedPolys P Q) (zPrimeOpenPoly P Q) hRank
  refine ⟨C, fun p _ ↦ ?_⟩
  have hsub : ((zPrimeFinset P Q p).filter fun z ↦
      (∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0) ∧
      (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
        (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det ≠ 0).card ≤
      Nat.card {x : Fin 8 → ZMod p //
        (∀ j, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p))
          (zPrimeClearedPolys P Q j)) = 0) ∧
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p))
          (zPrimeOpenPoly P Q)) ≠ 0} := by
    rw [card_subtype_eq_filter_card]
    refine Finset.card_le_card fun z hz ↦ ?_
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, zmod_mem_zPrimeOpen_of_det_ne hz.1 hz.2.1 hz.2.2⟩
  simpa using hsub.trans (hC p)

/-- Uniform fiber bound on `X_{a, b}`: for primes `p` satisfying `LinearIndependent` on `P` and
`(jxClearedPoly P Q) mod p ≠ 0`, `|(xFiberFinset P Q p a b)| ≤ CX * p^3` uniformly in
`a, b : ZMod p`. -/
theorem card_xFiber_le (P Q : RatFunc ℚ) :
    ∃ CX : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p] →
      (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0 →
      ∀ a b : ZMod p, (xFiberFinset P Q p a b).card ≤ CX * p ^ 3 := by
  classical
  have hRank : ∀ (L : Type) [Field L] [CharZero L] (a : Fin 2 → L) (x : Fin 5 → L),
      (∀ j, MvPolynomial.aeval (Sum.elim a x) (xParamClearedPolys P Q j) = 0) →
      MvPolynomial.aeval (Sum.elim a x) (xParamOpenPoly P Q) ≠ 0 →
      2 ≤ (Matrix.of fun j i ↦
        MvPolynomial.aeval (Sum.elim a x)
          (MvPolynomial.pderiv (Sum.inr i) (xParamClearedPolys P Q j))).rank :=
    fun L _ _ a x hz ho ↦ rank_xParamClearedPolys_ge_two P Q L a x hz ho
  obtain ⟨CXgen, hCXgen⟩ := MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank_param
    2 5 2 2 (xParamClearedPolys P Q) (xParamOpenPoly P Q) hRank
  refine ⟨CXgen + (jxClearedPoly P Q).totalDegree * max (ratNum P).natDegree (ratDen P).natDegree,
    fun p _ hlinP hjx a b ↦ ?_⟩
  have hpart : (xFiberFinset P Q p a b).card ≤
      ((xFiberFinset P Q p a b).filter fun z ↦
        -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
          ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) ≠ 0).card +
      ((xFiberFinset P Q p a b).filter fun z ↦
        -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
          ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) = 0).card := by
    have hsub : xFiberFinset P Q p a b ⊆
        ((xFiberFinset P Q p a b).filter fun z ↦
          -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
            ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) ≠ 0) ∪
        ((xFiberFinset P Q p a b).filter fun z ↦
          -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
            ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) = 0) := fun z hz ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hdet : -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
          ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) = 0
      · exact Or.inr ⟨hz, hdet⟩
      · exact Or.inl ⟨hz, hdet⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hgen : ((xFiberFinset P Q p a b).filter fun z ↦
      -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
        ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) ≠ 0).card ≤ CXgen * p ^ 3 := by
    have hsub : ((xFiberFinset P Q p a b).filter fun z ↦
        -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
          ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) ≠ 0).card ≤
        Nat.card {x : Fin 5 → ZMod p //
          (∀ j, MvPolynomial.eval (Sum.elim ![a, b] x)
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (xParamClearedPolys P Q j)) = 0) ∧
          MvPolynomial.eval (Sum.elim ![a, b] x)
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (xParamOpenPoly P Q)) ≠ 0} := by
      rw [card_subtype_eq_filter_card]
      refine Finset.card_le_card fun z hz ↦ ?_
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, zmod_mem_xParamOpen_of_det_ne hz.1 hz.2⟩
    simpa using hsub.trans (hCXgen p ![a, b])
  have hsp := card_xFiber_sp_le hlinP hjx a b
  calc (xFiberFinset P Q p a b).card
      ≤ CXgen * p ^ 3 +
          (jxClearedPoly P Q).totalDegree * p ^ 3 *
            max (ratNum P).natDegree (ratDen P).natDegree := hpart.trans (add_le_add hgen hsp)
    _ = (CXgen + (jxClearedPoly P Q).totalDegree *
          max (ratNum P).natDegree (ratDen P).natDegree) * p ^ 3 := by ring

/-- Singular locus bound on `Z'_sp`: points `z ∈ zPrimeFinset P Q p` where `D(z₀, z₃, z₅) = 0`
and `P'(z_k) ≠ 0` for `k ∈ {0, 3, 5, 6}` number at most
`((d3ClearedPoly P Q).totalDegree * CX) * p^5`. -/
theorem card_zPrime_sp_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hd3 : (d3ClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0)
    (CX : ℕ) (hX : ∀ a b : ZMod p, (xFiberFinset P Q p a b).card ≤ CX * p ^ 3) :
    ((zPrimeFinset P Q p).filter fun z ↦
        (∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0) ∧
        (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
          (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det = 0).card ≤
      (d3ClearedPoly P Q).totalDegree * CX * p ^ 5 := by
  classical
  let S := (zPrimeFinset P Q p).filter fun z ↦
    (∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0) ∧
    (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
      (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det = 0
  let T3 : Finset (Fin 3 → ZMod p) := Finset.univ.filter fun u ↦
    (∀ k : Fin 3, ratNonPole P p (u k) ∧ ratNonPole Q p (u k) ∧
      ratDerivEval P p (u k) ≠ 0 ∧ ratDerivEval Q p (u k) ≠ 0) ∧
    (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p) (ratLogDerivREval P Q p) u).det = 0
  have hT3 : T3.card ≤ (d3ClearedPoly P Q).totalDegree * p ^ 2 := card_filter_d3_eq_zero_le hd3
  let proj : (Fin 8 → ZMod p) → Fin 3 → ZMod p := fun z ↦ ![z 0, z 3, z 5]
  have hproj : ∀ z ∈ S, proj z ∈ T3 := fun z hz ↦ by
    rw [Finset.mem_filter, mem_zPrimeFinset_iff, isOnZPrime_iff] at hz
    rcases hz with ⟨⟨hnp, _, _, _⟩, hdP, hdet⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_, hdet⟩
    fin_cases k
    · exact ⟨(hnp 0).1, (hnp 0).2.1, hdP 0 (by decide), (hnp 0).2.2⟩
    · exact ⟨(hnp 3).1, (hnp 3).2.1, hdP 3 (by decide), (hnp 3).2.2⟩
    · exact ⟨(hnp 5).1, (hnp 5).2.1, hdP 5 (by decide), (hnp 5).2.2⟩
  have hpart : S = T3.biUnion fun u ↦ S.filter fun z ↦ proj z = u := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hz ↦ ⟨proj z, hproj z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have hfib : ∀ u ∈ T3, (S.filter fun z ↦ proj z = u).card ≤ CX * p ^ 3 := fun u _ ↦ by
    let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
    let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
    let g : (Fin 8 → ZMod p) → Fin 5 → ZMod p := fun z ↦ ![z 1, z 2, z 4, z 6, z 7]
    refine (Finset.card_le_card_of_injOn g ?_ ?_).trans (hX a b)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter,
        mem_zPrimeFinset_iff, isOnZPrime_iff] at hz
      rcases hz with ⟨⟨⟨hnp, heqP, heqQ, _⟩, _, _⟩, hproju⟩
      have h0 : z 0 = u 0 := congrFun hproju 0
      have h3 : z 3 = u 1 := congrFun hproju 1
      have h5 : z 5 = u 2 := congrFun hproju 2
      have hf6 : (g z) 0 = z 1 ∧ (g z) 1 = z 2 ∧ (g z) 2 = z 4 ∧ (g z) 3 = z 6 ∧ (g z) 4 = z 7 :=
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
      refine ⟨fun k ↦ ?_, ?_, ?_⟩
      · fin_cases k
        · exact ⟨(hnp 1).1, (hnp 1).2.1⟩
        · exact ⟨(hnp 2).1, (hnp 2).2.1⟩
        · exact ⟨(hnp 4).1, (hnp 4).2.1⟩
        · exact ⟨(hnp 6).1, (hnp 6).2.1⟩
        · exact ⟨(hnp 7).1, (hnp 7).2.1⟩
      · rw [hf6.1, hf6.2.1, hf6.2.2.1, hf6.2.2.2.1, hf6.2.2.2.2]
        dsimp only [a]
        linear_combination heqP - congrArg (ratEval P p) h0 - congrArg (ratEval P p) h3 -
          congrArg (ratEval P p) h5
      · rw [hf6.1, hf6.2.1, hf6.2.2.1, hf6.2.2.2.1, hf6.2.2.2.2]
        dsimp only [b]
        linear_combination heqQ - congrArg (ratEval Q p) h0 - congrArg (ratEval Q p) h3 -
          congrArg (ratEval Q p) h5
    · intro z₁ hz₁ z₂ hz₂ hmap
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have hp12 : proj z₁ = proj z₂ := hz₁.2.trans hz₂.2.symm
      ext k
      fin_cases k
      · exact congrFun hp12 0
      · exact congrFun hmap 0
      · exact congrFun hmap 1
      · exact congrFun hp12 1
      · exact congrFun hmap 2
      · exact congrFun hp12 2
      · exact congrFun hmap 3
      · exact congrFun hmap 4
  calc S.card
      = (T3.biUnion fun u ↦ S.filter fun z ↦ proj z = u).card := congrArg Finset.card hpart
    _ ≤ ∑ u ∈ T3, (S.filter fun z ↦ proj z = u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ T3, CX * p ^ 3 := Finset.sum_le_sum hfib
    _ = T3.card * (CX * p ^ 3) := by simp
    _ ≤ ((d3ClearedPoly P Q).totalDegree * p ^ 2) * (CX * p ^ 3) :=
        Nat.mul_le_mul_right _ hT3
    _ = (d3ClearedPoly P Q).totalDegree * CX * p ^ 5 := by ring

/-- Uniform fiber bound for `W_{a, b}`: for primes `p` satisfying `LinearIndependent` on `P` and
`(jxClearedPoly P Q) mod p ≠ 0`, `(wFiberFinset P Q p a b).card ≤ CW * p^4` uniformly in
`a, b : ZMod p`. -/
theorem card_wFiber_le (P Q : RatFunc ℚ) :
    ∃ CW : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p] →
      (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0 →
      ∀ a b : ZMod p, (wFiberFinset P Q p a b).card ≤ CW * p ^ 4 := by
  classical
  have hRank : ∀ (L : Type) [Field L] [CharZero L] (a : Fin 2 → L) (x : Fin 6 → L),
      (∀ j, MvPolynomial.aeval (Sum.elim a x) (wParamClearedPolys P Q j) = 0) →
      MvPolynomial.aeval (Sum.elim a x) (wParamOpenPoly P Q) ≠ 0 →
      2 ≤ (Matrix.of fun j i ↦
        MvPolynomial.aeval (Sum.elim a x)
          (MvPolynomial.pderiv (Sum.inr i) (wParamClearedPolys P Q j))).rank :=
    fun L _ _ a x hz ho ↦ rank_wParamClearedPolys_ge_two P Q L a x hz ho
  obtain ⟨CWgen, hCWgen⟩ := MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank_param
    2 6 2 2 (wParamClearedPolys P Q) (wParamOpenPoly P Q) hRank
  refine ⟨CWgen + (jxClearedPoly P Q).totalDegree * max (ratNum P).natDegree (ratDen P).natDegree,
    fun p _ hlinP hjx a b ↦ ?_⟩
  have hpart : (wFiberFinset P Q p a b).card ≤
      ((wFiberFinset P Q p a b).filter fun w ↦
        -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
          ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) ≠ 0).card +
      ((wFiberFinset P Q p a b).filter fun w ↦
        -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
          ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) = 0).card := by
    have hsub : wFiberFinset P Q p a b ⊆
        ((wFiberFinset P Q p a b).filter fun w ↦
          -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
            ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) ≠ 0) ∪
        ((wFiberFinset P Q p a b).filter fun w ↦
          -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
            ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) = 0) := fun w hw ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hdet : -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
          ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) = 0
      · exact Or.inr ⟨hw, hdet⟩
      · exact Or.inl ⟨hw, hdet⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hgen : ((wFiberFinset P Q p a b).filter fun w ↦
      -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
        ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) ≠ 0).card ≤ CWgen * p ^ 4 := by
    have hsub : ((wFiberFinset P Q p a b).filter fun w ↦
        -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
          ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) ≠ 0).card ≤
        Nat.card {x : Fin 6 → ZMod p //
          (∀ j, MvPolynomial.eval (Sum.elim ![a, b] x)
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (wParamClearedPolys P Q j)) = 0) ∧
          MvPolynomial.eval (Sum.elim ![a, b] x)
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (wParamOpenPoly P Q)) ≠ 0} := by
      rw [card_subtype_eq_filter_card]
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, zmod_mem_wParamOpen_of_det_ne hw.1 hw.2⟩
    simpa using hsub.trans (hCWgen p ![a, b])
  have hsp := card_wFiber_sp_le hlinP hjx a b
  calc (wFiberFinset P Q p a b).card
      ≤ CWgen * p ^ 4 +
          (jxClearedPoly P Q).totalDegree * p ^ 4 *
            max (ratNum P).natDegree (ratDen P).natDegree := hpart.trans (add_le_add hgen hsp)
    _ = (CWgen + (jxClearedPoly P Q).totalDegree *
          max (ratNum P).natDegree (ratDen P).natDegree) * p ^ 4 := by ring

/-- Point-count bound on the Roth variety slice where `-P'(y₈) Q'(y₉) + Q'(y₈) P'(y₉) = 0`: for
good primes `p`, these points in `rothVarietyFinset P Q p` number at most `C * p^6`. -/
theorem card_roth_y910_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hlinQ : LinearIndependent (ZMod p) ![ratModNum Q p, ratModDen Q p])
    (hjx : (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0)
    (CW : ℕ) (hW : ∀ a b : ZMod p, (wFiberFinset P Q p a b).card ≤ CW * p ^ 4) :
    ((rothVarietyFinset P Q p).filter fun y ↦
        -ratDerivEval P p (y 8) * ratDerivEval Q p (y 9) +
          ratDerivEval Q p (y 8) * ratDerivEval P p (y 9) = 0).card ≤
      ((jxClearedPoly P Q).totalDegree * CW) * p ^ 6 *
        (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
        (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by
  classical
  let S := (rothVarietyFinset P Q p).filter fun y ↦
    -ratDerivEval P p (y 8) * ratDerivEval Q p (y 9) +
      ratDerivEval Q p (y 8) * ratDerivEval P p (y 9) = 0
  let T : Finset (Fin 8 → ZMod p) := S.image fun y k ↦ y (Fin.natAdd 8 k)
  let T0 : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u ↦
    ratNonPole P p u.1 ∧ ratNonPole Q p u.1 ∧ ratNonPole P p u.2 ∧ ratNonPole Q p u.2 ∧
      -ratDerivEval P p u.1 * ratDerivEval Q p u.2 +
        ratDerivEval Q p u.1 * ratDerivEval P p u.2 = 0
  have hT0 : T0.card ≤ (jxClearedPoly P Q).totalDegree * p := card_filter_jx_eq_zero_le hjx
  let proj : (Fin 8 → ZMod p) → ZMod p × ZMod p := fun z ↦ (z 0, z 1)
  have hproj : ∀ z ∈ T, proj z ∈ T0 := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter, mem_rothVarietyFinset_iff] at hy
    have hnp := hy.1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnp 8).1, (hnp 8).2,
      (hnp 9).1, (hnp 9).2, hy.2⟩
  have hpart : T = T0.biUnion fun u ↦ T.filter fun z ↦ proj z = u := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hz ↦ ⟨proj z, hproj z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have hfib : ∀ u ∈ T0, (T.filter fun z ↦ proj z = u).card ≤ CW * p ^ 4 := fun u _ ↦ by
    let a : ZMod p := -(ratEval P p u.1 - ratEval P p u.2)
    let b : ZMod p := -(ratEval Q p u.1 - ratEval Q p u.2)
    let g : (Fin 8 → ZMod p) → Fin 6 → ZMod p := fun z k ↦ z (k.succ.succ)
    refine (Finset.card_le_card_of_injOn g ?_ ?_).trans (hW a b)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hz
      rcases hz with ⟨⟨y, hy, rfl⟩, hproju⟩
      rw [Finset.mem_filter, mem_rothVarietyFinset_iff] at hy
      have hy8 : y 8 = u.1 := congrArg Prod.fst hproju
      have hy9 : y 9 = u.2 := congrArg Prod.snd hproju
      have hnp := hy.1.1
      rw [Finset.mem_coe, mem_wFiberFinset_iff, isOnWFiber_iff]
      refine ⟨fun k ↦ hnp _, ?_, ?_⟩
      · have heq := hy.1.2.2.2.2.2.2.2.2.2.1
        change -ratEval P p (y 10) + ratEval P p (y 11) - ratEval P p (y 12) +
            ratEval P p (y 13) + ratEval P p (y 14) - ratEval P p (y 15) = a
        dsimp only [a]
        linear_combination heq - congrArg (ratEval P p) hy8 + congrArg (ratEval P p) hy9
      · have heq := hy.1.2.2.2.2.2.2.2.2.2.2
        change -ratEval Q p (y 10) + ratEval Q p (y 11) - ratEval Q p (y 12) +
            ratEval Q p (y 13) + ratEval Q p (y 14) - ratEval Q p (y 15) = b
        dsimp only [b]
        linear_combination heq - congrArg (ratEval Q p) hy8 + congrArg (ratEval Q p) hy9
    · intro z₁ hz₁ z₂ hz₂ hmap
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have hp12 : proj z₁ = proj z₂ := hz₁.2.trans hz₂.2.symm
      ext k
      fin_cases k
      · exact congrArg Prod.fst hp12
      · exact congrArg Prod.snd hp12
      · exact congrFun hmap 0
      · exact congrFun hmap 1
      · exact congrFun hmap 2
      · exact congrFun hmap 3
      · exact congrFun hmap 4
      · exact congrFun hmap 5
  have hT_le : T.card ≤ (jxClearedPoly P Q).totalDegree * CW * p ^ 5 := by
    calc T.card
        = (T0.biUnion fun u ↦ T.filter fun z ↦ proj z = u).card := congrArg Finset.card hpart
      _ ≤ ∑ u ∈ T0, (T.filter fun z ↦ proj z = u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T0, CW * p ^ 4 := Finset.sum_le_sum hfib
      _ = T0.card * (CW * p ^ 4) := by simp
      _ ≤ ((jxClearedPoly P Q).totalDegree * p) * (CW * p ^ 4) := Nat.mul_le_mul_right _ hT0
      _ = (jxClearedPoly P Q).totalDegree * CW * p ^ 5 := by ring
  calc S.card
      ≤ T.card * p * (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
          (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 :=
        card_roth_of_last_eight_mem hlinP hlinQ S (Finset.filter_subset _ _) T
          fun y hy ↦ Finset.mem_image_of_mem _ hy
    _ ≤ ((jxClearedPoly P Q).totalDegree * CW * p ^ 5) * p *
          (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
          (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by gcongr
    _ = ((jxClearedPoly P Q).totalDegree * CW) * p ^ 6 *
          (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
          (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by ring

end SubvarietyEstimates

/-! ### 2. Main Section 4 theorem: Theorem 4.2 (`thm_dim`) -/

section MainDimTheorem

/-- Dimension and point-count bound for the Roth variety: if `P, Q, 1` are linearly independent
over `ℚ`, then `rothVarietyCard P Q p ≤ C * p ^ 6` for a positive constant `C` depending only on
`P, Q` and all primes `p`. -/
theorem thm_dim {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], rothVarietyCard P Q p ≤ C * p ^ 6 := by
  classical
  obtain ⟨M, hM, hgood⟩ := exists_goodPrime_modulus P Q hPQ
  obtain ⟨Cgen, hCgen⟩ := card_roth_gen_le P Q
  obtain ⟨CZgen, hCZgen⟩ := card_zPrime_gen_le P Q
  obtain ⟨CX, hCX⟩ := card_xFiber_le P Q
  obtain ⟨CW, hCW⟩ := card_wFiber_le P Q
  let KP : ℕ := max (ratNum P).natDegree (ratDen P).natDegree
  let KQ : ℕ := max (ratNum Q).natDegree (ratDen Q).natDegree
  let CZp : ℕ := CZgen + (d3ClearedPoly P Q).totalDegree * CX +
    16 * (ratDerivNum P).natDegree ^ 2 * KP
  let CZ : ℕ := CZp * KP ^ 4 * KQ ^ 3
  let CYi : ℕ := (ratDerivNum Q).natDegree * CX * KP ^ 4 * KQ ^ 3
  let CY910 : ℕ := (jxClearedPoly P Q).totalDegree * CW * KP ^ 4 * KQ ^ 3
  let Cgood : ℕ := Cgen + CZ + 8 * CYi + CY910
  refine ⟨max (max Cgood (M ^ 10)) 1, Nat.pos_of_ne_zero (by positivity), fun p _ ↦ ?_⟩
  by_cases hdvd : p ∣ M
  · have hp_le : p ≤ M := Nat.le_of_dvd hM hdvd
    have hcard_univ : rothVarietyCard P Q p ≤ p ^ 16 := by
      calc rothVarietyCard P Q p
          = (rothVarietyFinset P Q p).card := rfl
        _ ≤ (Finset.univ : Finset (Fin 16 → ZMod p)).card :=
            Finset.card_le_univ _
        _ = p ^ 16 := by simp
    have hp10 : p ^ 10 ≤ M ^ 10 := Nat.pow_le_pow_left hp_le 10
    calc rothVarietyCard P Q p
        ≤ p ^ 16 := hcard_univ
      _ = p ^ 10 * p ^ 6 := by ring
      _ ≤ M ^ 10 * p ^ 6 := Nat.mul_le_mul_right _ hp10
      _ ≤ max (max Cgood (M ^ 10)) 1 * p ^ 6 :=
          Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_left _ _))
  · rcases hgood p hdvd with
      ⟨_, _, hlinP, hlinQ, _, hdP, hdQ, _, _, hjx, hd3⟩
    let Y := rothVarietyFinset P Q p
    let Ygen := Y.filter fun y ↦
      (rothJacMatrix (ratDerivEval P p) (ratDerivEval Q p)
        (fun i : Fin 10 ↦ y (Fin.castLE (by decide) i))).det ≠ 0
    let YZ := Y.filter fun y ↦
      (∀ i : Fin 8, ratDerivEval Q p (y (Fin.castAdd 8 i)) ≠ 0) ∧
      (ratDerivEval P p (y 0) / ratDerivEval Q p (y 0)) *
          (ratDerivEval P p (y 3) / ratDerivEval Q p (y 3)) *
          (ratDerivEval P p (y 5) / ratDerivEval Q p (y 5)) *
          (ratDerivEval P p (y 6) / ratDerivEval Q p (y 6)) -
        (ratDerivEval P p (y 1) / ratDerivEval Q p (y 1)) *
          (ratDerivEval P p (y 2) / ratDerivEval Q p (y 2)) *
          (ratDerivEval P p (y 4) / ratDerivEval Q p (y 4)) *
          (ratDerivEval P p (y 7) / ratDerivEval Q p (y 7)) = 0
    let Yi (i : Fin 8) := Y.filter fun y ↦ ratDerivEval Q p (y (Fin.castAdd 8 i)) = 0
    let Y910 := Y.filter fun y ↦
      -ratDerivEval P p (y 8) * ratDerivEval Q p (y 9) +
        ratDerivEval Q p (y 8) * ratDerivEval P p (y 9) = 0
    have hY_cover : Y ⊆ Ygen ∪ YZ ∪ Finset.univ.biUnion Yi ∪ Y910 := by
      intro y hy
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
      by_cases hdet : (rothJacMatrix (ratDerivEval P p) (ratDerivEval Q p)
          (fun i : Fin 10 ↦ y (Fin.castLE (by decide) i))).det ≠ 0
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hy, hdet⟩)))
      · rw [not_not, prop_Jac] at hdet
        rcases mul_eq_zero.mp hdet with h8 | h2
        · by_cases hQ8 : ∀ i : Fin 8, ratDerivEval Q p (y (Fin.castAdd 8 i)) ≠ 0
          · have hyV := (mem_rothVarietyFinset_iff P Q p y).mp hy
            have hQ0 : ratDerivEval Q p (y 0) * ratDerivEval Q p (y 1) *
                ratDerivEval Q p (y 2) * ratDerivEval Q p (y 3) *
                ratDerivEval Q p (y 4) * ratDerivEval Q p (y 5) *
                ratDerivEval Q p (y 6) * ratDerivEval Q p (y 7) ≠ 0 := by
              refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero (hQ8 0) (hQ8 1)) (hQ8 2)) (hQ8 3)) (hQ8 4))
                (hQ8 5)) (hQ8 6)) (hQ8 7)
            have hR0 :
                (ratDerivEval P p (y 0) / ratDerivEval Q p (y 0)) *
                    (ratDerivEval P p (y 3) / ratDerivEval Q p (y 3)) *
                    (ratDerivEval P p (y 5) / ratDerivEval Q p (y 5)) *
                    (ratDerivEval P p (y 6) / ratDerivEval Q p (y 6)) -
                  (ratDerivEval P p (y 1) / ratDerivEval Q p (y 1)) *
                    (ratDerivEval P p (y 2) / ratDerivEval Q p (y 2)) *
                    (ratDerivEval P p (y 4) / ratDerivEval Q p (y 4)) *
                    (ratDerivEval P p (y 7) / ratDerivEval Q p (y 7)) = 0 := by
              have hq0 : ratDerivEval Q p (y 0) ≠ 0 := hQ8 0
              have hq1 : ratDerivEval Q p (y 1) ≠ 0 := hQ8 1
              have hq2 : ratDerivEval Q p (y 2) ≠ 0 := hQ8 2
              have hq3 : ratDerivEval Q p (y 3) ≠ 0 := hQ8 3
              have hq4 : ratDerivEval Q p (y 4) ≠ 0 := hQ8 4
              have hq5 : ratDerivEval Q p (y 5) ≠ 0 := hQ8 5
              have hq6 : ratDerivEval Q p (y 6) ≠ 0 := hQ8 6
              have hq7 : ratDerivEval Q p (y 7) ≠ 0 := hQ8 7
              field_simp [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]
              have h8' : ratDerivEval P p (y 0) * ratDerivEval Q p (y 1) *
                  ratDerivEval Q p (y 2) * ratDerivEval P p (y 3) *
                  ratDerivEval Q p (y 4) * ratDerivEval P p (y 5) *
                  ratDerivEval P p (y 6) * ratDerivEval Q p (y 7) -
                ratDerivEval Q p (y 0) * ratDerivEval P p (y 1) *
                  ratDerivEval P p (y 2) * ratDerivEval Q p (y 3) *
                  ratDerivEval P p (y 4) * ratDerivEval Q p (y 5) *
                  ratDerivEval Q p (y 6) * ratDerivEval P p (y 7) = 0 := by
                simpa [Fin.castLE] using h8
              linear_combination h8'
            exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hy, hQ8, hR0⟩)))
          · push Not at hQ8
            rcases hQ8 with ⟨i, hi⟩
            exact Or.inl (Or.inr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hy, hi⟩⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hy, by simpa [Fin.castLE] using h2⟩)
    have hYgen_card : Ygen.card ≤ Cgen * p ^ 6 := hCgen p
    have hZp_card : (zPrimeFinset P Q p).card ≤ CZp * p ^ 5 := by
      let Zp := zPrimeFinset P Q p
      let Zgen := Zp.filter fun z ↦
        (∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0) ∧
        (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
          (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det ≠ 0
      let Zsp := Zp.filter fun z ↦
        (∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0) ∧
        (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
          (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det = 0
      let Z0 := Zp.filter fun z ↦
        ∃ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) = 0
      have hZp_cov : Zp ⊆ Zgen ∪ Zsp ∪ Z0 := fun z hz ↦ by
        rw [Finset.mem_union, Finset.mem_union]
        by_cases hP4 : ∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0
        · by_cases hd : (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
              (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det = 0
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hz, hP4, hd⟩))
          · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hz, hP4, hd⟩))
        · push Not at hP4
          exact Or.inr (Finset.mem_filter.mpr ⟨hz, hP4⟩)
      have hZgen_c : Zgen.card ≤ CZgen * p ^ 5 := hCZgen p
      have hZsp_c : Zsp.card ≤ (d3ClearedPoly P Q).totalDegree * CX * p ^ 5 :=
        card_zPrime_sp_le hd3 CX (hCX p hlinP hjx)
      have hZ0_c : Z0.card ≤ 16 * (ratDerivNum P).natDegree ^ 2 * KP * p ^ 5 :=
        card_zPrime_derivZero_le hlinP hdP
      calc Zp.card
          ≤ (Zgen ∪ Zsp ∪ Z0).card := Finset.card_le_card hZp_cov
        _ ≤ Zgen.card + Zsp.card + Z0.card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ CZgen * p ^ 5 + (d3ClearedPoly P Q).totalDegree * CX * p ^ 5 +
              16 * (ratDerivNum P).natDegree ^ 2 * KP * p ^ 5 := by gcongr
        _ = CZp * p ^ 5 := by dsimp only [CZp]; ring
    have hYZ_card : YZ.card ≤ CZ * p ^ 6 := by
      have hsub_zPrime : ∀ y ∈ YZ, (fun k : Fin 8 ↦ y (Fin.castAdd 8 k)) ∈ zPrimeFinset P Q p := by
        intro y hy
        rw [Finset.mem_filter, mem_rothVarietyFinset_iff] at hy
        rcases hy with ⟨hyV, hQ8, hR0⟩
        have heqs := roth_first_eight_eqs ((mem_rothVarietyFinset_iff P Q p y).mpr hyV)
        rw [mem_zPrimeFinset_iff, isOnZPrime_iff]
        exact ⟨fun k ↦ ⟨(hyV.1 _).1, (hyV.1 _).2, hQ8 k⟩, heqs.1, heqs.2, hR0⟩
      calc YZ.card
          ≤ (zPrimeFinset P Q p).card * p * KP ^ 4 * KQ ^ 3 :=
            card_roth_of_first_eight_mem hlinP hlinQ YZ (Finset.filter_subset _ _)
              (zPrimeFinset P Q p) hsub_zPrime
        _ ≤ (CZp * p ^ 5) * p * KP ^ 4 * KQ ^ 3 := by gcongr
        _ = CZ * p ^ 6 := by dsimp only [CZ]; ring
    have hYi_card : ∀ i : Fin 8, (Yi i).card ≤ CYi * p ^ 6 := fun i ↦ by
      have h := card_roth_yi_zero_le hlinP hlinQ hdQ CX (hCX p hlinP hjx) i
      calc (Yi i).card
          ≤ (ratDerivNum Q).natDegree * CX * p ^ 6 * KP ^ 4 * KQ ^ 3 := h
        _ = CYi * p ^ 6 := by dsimp only [CYi]; ring
    have hYbi_card : (Finset.univ.biUnion Yi).card ≤ (8 * CYi) * p ^ 6 := by
      calc (Finset.univ.biUnion Yi).card
          ≤ ∑ i : Fin 8, (Yi i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 8, CYi * p ^ 6 := Finset.sum_le_sum fun i _ ↦ hYi_card i
        _ = (8 * CYi) * p ^ 6 := by simp [mul_assoc]
    have hY910_card : Y910.card ≤ CY910 * p ^ 6 := by
      have h := card_roth_y910_le hlinP hlinQ hjx CW (hCW p hlinP hjx)
      calc Y910.card
          ≤ ((jxClearedPoly P Q).totalDegree * CW) * p ^ 6 * KP ^ 4 * KQ ^ 3 := h
        _ = CY910 * p ^ 6 := by dsimp only [CY910]; ring
    calc rothVarietyCard P Q p
        = Y.card := rfl
      _ ≤ (Ygen ∪ YZ ∪ Finset.univ.biUnion Yi ∪ Y910).card := Finset.card_le_card hY_cover
      _ ≤ Ygen.card + YZ.card + (Finset.univ.biUnion Yi).card + Y910.card := by
          have c1 := Finset.card_union_le Ygen YZ
          have c2 := Finset.card_union_le (Ygen ∪ YZ) (Finset.univ.biUnion Yi)
          have c3 := Finset.card_union_le (Ygen ∪ YZ ∪ Finset.univ.biUnion Yi) Y910
          omega
      _ ≤ Cgen * p ^ 6 + CZ * p ^ 6 + (8 * CYi) * p ^ 6 + CY910 * p ^ 6 := by gcongr
      _ = Cgood * p ^ 6 := by dsimp only [Cgood]; ring
      _ ≤ max (max Cgood (M ^ 10)) 1 * p ^ 6 :=
          Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _))

end MainDimTheorem

end Papers.arxiv_2501_04887
